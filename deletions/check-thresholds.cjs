// Exercise every displayed round and both matching experiments without a browser.
// Run with Node.js. The HTML also checks the formulas on each recomputation.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const vm = require("node:vm");
const html = fs.readFileSync(path.join(__dirname, "thresholds.html"), "utf8");
const script = html.match(/<script>([\s\S]*?)<\/script>/)[1];
const elements = new Map();
const document = {
  getElementById(id) {
    if (!elements.has(id)) {
      assert.ok(html.includes('id="' + id + '"'));
      elements.set(id, {
        value: id === "r" ? 2 : 26,
        setAttribute() {},
        querySelector() { return { focus() {} }; }
      });
    }
    return elements.get(id);
  }
};
vm.runInNewContext(script, { document }, { filename: "thresholds.html" });
const el = id => document.getElementById(id);
assert.match(el("status").textContent, /26 vertices per tree/);
let count = 0;
for (const single of [false, true]) {
  el(single ? "solo" : "pair").onclick();
  el("minimum").onclick();
  for (let r = 1; r <= 3; r++) {
    el("r").value = r;
    el("r").onchange();
    assert.equal(el("trace").hidden, single || r === 1);
    for (let m = el("knob").min; m <= el("knob").max; m++) {
      el("knob").value = m;
      el("knob").oninput();
      for (let i = 0; i <= r + 2; i++) {
        el("steps").onclick({ target: { dataset: { i } } });
        for (const id of ["table", "diagram", "legend", "stats"]) {
          assert.doesNotMatch(el(id).innerHTML, /NaN|undefined|Infinity/);
        }
        assert.match(el("status").textContent, new RegExp("^Round " + i + "\\."));
        count++;
      }
    }
    if (!single && r >= 2) {
      for (let trial = 0; trial <= 50; trial++) {
        el("trace").onclick();
        const expected = r === 2 ? 18 : 74;
        assert.equal(el("legend").innerHTML.split("· " + expected + "</span>").length, 5);
        assert.doesNotMatch(el("diagram").innerHTML, /NaN|undefined|Infinity/);
      }
      el("steps").onclick({ target: { dataset: { i: r + 1 } } });
      assert.match(el("status").textContent, /No color/);
    }
  }
}
assert.equal(count, 630);
console.log("PASS: 630 round displays and 102 minimum-pair matchings");
