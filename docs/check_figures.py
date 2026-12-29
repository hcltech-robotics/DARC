"""Optional browser checks for the two motion studies in the offline page."""

from pathlib import Path

from playwright.sync_api import expect, sync_playwright


PAGE = Path(__file__).with_name("index.html").resolve().as_uri()


def summary_top(page):
    page.evaluate("() => document.fonts.ready.then(() => true)")
    return page.locator("#inference").bounding_box()["y"]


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

    koi = page.locator("#koi")
    koi.scroll_into_view_if_needed()
    compare = koi.get_by_role("button", name="Show comparison")
    graphs = koi.locator(".koi-history")
    values = koi.locator(".koi-stress strong")
    expect(koi).to_have_attribute("data-stage", "result")
    expect(compare).to_be_hidden()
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
    with sync_playwright() as pw:
        for engine in (pw.chromium, pw.webkit):
            browser = engine.launch()
            for size in [(1440, 900, False), (390, 844, True), (844, 390, True)]:
                print(engine.name, browser.version, *size[:2], flush=True)
                check(browser, *size)
            browser.close()
