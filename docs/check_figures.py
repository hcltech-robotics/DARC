"""Check the standalone page or an explicitly supplied hosted edition."""

import argparse
from pathlib import Path

from playwright.sync_api import expect, sync_playwright


PAGE = Path(__file__).with_name("index.html").resolve().as_uri()


def summary_top(page):
    page.evaluate("() => document.fonts.ready.then(() => true)")
    return page.locator("#inference").bounding_box()["y"]


def check_copper(page):
    press = page.locator("#press")
    reading = press.locator(".press-reading")
    slider = press.get_by_role("slider")

    def choose(name):
        press.get_by_role("button", name=name, exact=True).click()

    # Compare the same instants in A and B without scroll driving the scene.
    expect(press.locator(".press-scroll")).to_have_attribute("aria-pressed", "false")
    for trial, bend, spacing, result, width in [
        ("A", "Upward arch", "953.1", "Passes", "112.7"),
        ("B", "Downward bow", "558.2", "Blocked", "86.6"),
    ]:
        choose("Trial " + trial)
        choose("Bend")
        expect(reading).to_have_text("Either bend fits the image")
        slider.fill("290")
        expect(slider).to_have_attribute("aria-valuetext", "29%, Flat sheet, wrists 860.0 mm apart")
        choose("Grips")
        expect(press.get_by_role("img")).to_have_accessible_name(
            f"Slit, end view. {bend}, wrists {spacing} mm apart."
        )
        choose("Fit")
        expect(reading).to_have_text(result)
        choose("Marks")
        expect(reading).to_have_text(width + "% of flat width")
        assert press.locator(".press-pin").bounding_box()["height"] <= page.viewport_size["height"]
        choose("Hide marks")
        expect(reading).to_have_text("Unmarked copper")
        choose("Show marks")
        expect(reading).to_have_text(width + "% of flat width")


def check_lines(layer, moving):
    expect(layer).to_have_css("opacity", "1")
    paths = layer.locator("path[d]")
    expect(paths).to_have_count(12)
    assert paths.evaluate_all("""paths => paths.every(path =>
        path.getTotalLength() > path.ownerSVGElement.clientWidth / 8
    )"""), "A field line is missing or too short"
    periods = layer.evaluate("""svg => svg.getAnimations({subtree: true})
        .map(animation => animation.effect.getTiming().duration)""")
    assert periods == ([3000] * 12 if moving else []), periods
    if moving:
        assert layer.evaluate("""svg => svg.getAnimations({subtree: true}).every(animation => {
            const pulse = animation.effect.target;
            const upper = pulse.getBBox().y < svg.clientHeight / 2;
            const initial = animation.currentTime;
            const offset = time => {
                animation.currentTime = time + animation.effect.getTiming().delay;
                return parseFloat(getComputedStyle(pulse).strokeDashoffset);
            };
            const start = offset(400);
            const travel = offset(1100) - start;
            animation.currentTime = initial;
            return upper ? travel > 0 : travel < 0;
        })"""), "The upper tracer should run backwards and the lower one forwards"


def check_reader(page):
    # The first request for a proof may load the table from the host.
    page.locator('header [data-show="proofs"]').click()
    expect(page.locator("#matches")).to_contain_text("of 971 theorems", timeout=15000)
    first = page.locator("#statement-list a").first
    name = first.get_attribute("data-proof")
    first.click()
    expect(page.locator("#declaration h2")).to_have_text(name)
    expect(page.locator("#source")).not_to_be_empty()
    page.keyboard.press("Escape")
    expect(page.locator("#proofs")).to_be_hidden()
    assert page.evaluate("document.querySelectorAll('#statement-list a').length") > 0


def check(browser, width, height, touch):
    options = dict(
        viewport={"width": width, "height": height},
        is_mobile=touch,
        has_touch=touch,
        device_scale_factor=3 if touch else 1,
    )
    still = browser.new_page(**options, java_script_enabled=False)
    still.goto(PAGE)
    image = still.locator(".bunny-stage img")
    expect(image).to_be_visible()
    assert image.evaluate("img => img.naturalWidth > 0")
    expect(still.locator("#bunny-measure")).to_be_disabled()
    for section in ("plain", "account", "abstract"):
        expect(still.locator("#" + section)).to_be_visible()
    assert still.locator('main a[data-proof]').first.get_attribute("href").startswith(
        "https://github.com/hcltech-robotics/DARC/blob/main/formal/"
    )
    top = summary_top(still)
    still.close()

    page = browser.new_page(**options, reduced_motion="reduce")
    errors = []
    page.on("pageerror", lambda error: errors.append(str(error)))
    page.goto(PAGE)
    expect(page.locator("#bunny-measure")).to_be_enabled()
    expect(page.locator(".bunny-stage img")).to_be_hidden()
    expect(page.locator(".bunny-stage canvas")).to_be_visible()
    assert abs(summary_top(page) - top) < 0.5, "Summary moved on bunny activation"
    check_reader(page)
    check_copper(page)

    koi = page.locator("#koi")
    koi.scroll_into_view_if_needed()
    compare = koi.get_by_role("button", name="Show comparison")
    graphs = koi.locator(".koi-history")
    values = koi.locator(".koi-stress strong")
    lines = koi.locator(".koi-tracers")
    field = koi.get_by_role("combobox", name="Surface lines")
    expect(koi).to_have_attribute("data-stage", "result")
    expect(compare).to_be_hidden()
    check_lines(lines, moving=False)
    page.emulate_media(reduced_motion="no-preference")
    expect(koi).to_have_attribute("data-stage", "swim")
    if touch:
        compare.tap()
    else:
        compare.press("Enter")
        expect(graphs).to_be_focused()
    expect(koi).to_have_attribute("data-stage", "result")
    expect(koi.locator(".koi-reflection")).to_have_text("1.16×")
    expect(values).to_have_text(["13.06", "2.20"])
    check_lines(lines, moving=True)
    stress = lines.locator("path").first.get_attribute("d")
    field.select_option("displacement")
    expect(lines.locator("path").first).not_to_have_attribute("d", stress)
    check_lines(lines, moving=True)
    field.select_option("off")
    expect(lines).to_have_css("opacity", "0")
    expect(koi.locator(".koi-key")).to_be_hidden()
    assert not lines.evaluate("svg => svg.getAnimations({subtree: true}).length")
    field.select_option("stress")
    check_lines(lines, moving=True)
    expect(values).to_have_text(["13.06", "2.20"])
    expect(graphs).to_have_attribute("data-active", "true")
    plots = graphs.locator(".koi-plot")
    expect(plots).to_have_count(2)
    for plot in plots.all():
        assert plot.evaluate("""plot => {
            const bottom = plot.getBoundingClientRect().bottom;
            const svg = plot.querySelector('svg');
            return svg.clientHeight > 0 && svg.getBoundingClientRect().bottom <= bottom + 0.5;
        }"""), "Graph extends below its grid row"
    graphs.press("Home")
    expect(values).to_have_text(["5.66", "5.66"])
    check_lines(lines, moving=False)
    graphs.press("End")
    expect(values).to_have_text(["13.06", "2.20"])
    koi.get_by_role("button", name="Replay").click()
    expect(koi).to_have_attribute("data-stage", "swim")
    expect(compare).to_be_visible()
    koi.get_by_role("button", name="Follow scroll").click()
    expect(compare).to_be_hidden()
    assert not errors, errors
    page.close()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--url", default=PAGE, help="URL of a staged or published copy")
    PAGE = parser.parse_args().url
    with sync_playwright() as pw:
        for engine in (pw.chromium, pw.webkit):
            browser = engine.launch()
            for size in [(1440, 900, False), (390, 844, True), (844, 390, True)]:
                print(engine.name, browser.version, *size[:2], flush=True)
                check(browser, *size)
            browser.close()
