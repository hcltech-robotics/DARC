"""Check the hypotheses of the inherited Part I determinant demonstration."""

from pathlib import Path
import sys

# Keep the Part I implementation byte-identical to its published baseline.
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
try:
    from transport import covariance, joint_checks, scalar
finally:
    sys.path.pop(0)


def checked_joint(c, k, d, l, area):
    """Require a positive finite area ratio and four SPD 2 by 2 input forms.

    Inputs are lists of rows. K and L are the angular precision and the
    relief-corrected final precision. Agreement uses the Part I numerical
    tolerance, which has no statistical interpretation.
    """
    area = scalar(area)
    if area <= 0:
        raise ValueError("area must be strictly positive")
    forms = [covariance(matrix, 2) for matrix in (c, k, d, l)]
    return joint_checks(*forms, area)


def test_checked_joint():
    unit = [[1, 0], [0, 1]]
    k = [[1, 0], [0, 2]]
    if not all(item["agrees"] for item in checked_joint(unit, k, unit, k, 1).values()):
        raise AssertionError("identity excluded")
    for area in (-1, 0, float("nan"), float("inf")):
        try:
            checked_joint(unit, k, unit, k, area)
        except ValueError:
            continue
        raise AssertionError(("invalid area admitted", area))
    invalid = [
        [[-1, 0], [0, -1]],  # positive determinant alone is insufficient
        [[1, 1], [0, 1]],
        [[1, 0], [0, 0]],
        [[1, 0], [0, float("nan")]],
    ]
    for matrix in invalid:
        for index in range(4):
            args = [unit, k, unit, k]
            args[index] = matrix
            try:
                checked_joint(*args, 1)
            except ValueError:
                continue
            raise AssertionError(("invalid form admitted", matrix, index))
    print("Determinant wrapper: identity accepted, 4 invalid areas and 16 invalid forms rejected.")


if __name__ == "__main__":
    test_checked_joint()
