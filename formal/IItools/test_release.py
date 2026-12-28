"""Exercise the top-level verifier on small, isolated release layouts."""

from hashlib import sha256
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

RELEASE = Path(__file__).resolve().parents[2]


def write_manifest(folder, names):
    data = "".join(f"{sha256((folder/name).read_bytes()).hexdigest()}  {name}\n"
                   for name in names)
    (folder/"SHA256SUMS").write_text(data, encoding="utf-8")


def verify_fixture(root, missing=(), corrupt_formal=False, fetch=False):
    # The sentinel ends the positive control at the first toolchain boundary.
    # No test starts a build, downloads anything or edits the real package.
    formal = root/"formal"
    (formal/"tools").mkdir(parents=True)
    shutil.copyfile(RELEASE/"verify.sh", root/"verify.sh")
    (formal/"tools/lean-env.sh").write_text("echo TOOLCHAIN_REACHED\nexit 71\n")
    (root/"THEOREMS.md").write_text("Guide\n")
    (formal/"Source.lean").write_text("-- source\n")
    write_manifest(formal, ["Source.lean"])
    # Rehash the root after a stale formal digest. Only the inner check can catch it.
    if corrupt_formal:
        (formal/"Source.lean").write_text("-- edited source\n")
    write_manifest(root, ["THEOREMS.md", "formal/SHA256SUMS", "formal/Source.lean"])
    for name in missing:
        (root/name).unlink()
    args = ["bash", str(root/"verify.sh")]
    if fetch:
        args.append("--fetch")
    run = subprocess.run(args, cwd=root.parent, capture_output=True, text=True, timeout=10)
    reached = "TOOLCHAIN_REACHED" in run.stdout
    if not (missing or corrupt_formal):
        if run.returncode != 71 or not reached or "Formal source checksums verified." not in run.stdout:
            raise AssertionError(("intact fixture", run))
    elif not run.returncode or reached or "DARC II verification passed." in run.stdout:
        raise AssertionError(("invalid fixture reached toolchain", missing, corrupt_formal, run))
    else:
        expected = "Source.lean" if corrupt_formal else missing[0]
        if expected not in run.stdout + run.stderr:
            raise AssertionError(("unexpected failure", expected, run))


if __name__ == "__main__":
    with TemporaryDirectory(prefix="darc-check-") as name:
        root = Path(name)
        verify_fixture(root/"intact")
        verify_fixture(root/"root", ("SHA256SUMS",))
        verify_fixture(root/"inner", ("formal/SHA256SUMS",))
        verify_fixture(root/"both", ("SHA256SUMS", "formal/SHA256SUMS", "THEOREMS.md"))
        verify_fixture(root/"guide", ("THEOREMS.md",))
        verify_fixture(root/"stale", corrupt_formal=True)
        verify_fixture(root/"fetch", ("formal/SHA256SUMS",), fetch=True)
    print("Release checks: intact control and 6 incomplete or inconsistent layouts passed.")
