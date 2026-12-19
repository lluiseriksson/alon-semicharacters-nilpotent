#!/usr/bin/env python3
"""Verify exact parity between paper/main.tex tables, data/certificates.json, and lean/AuditAxioms.lean."""
import json
import re
import sys


def inv_to_tex(invs):
    if not invs:
        return "1"
    counts = []
    for x in invs:
        if counts and counts[-1][0] == x:
            counts[-1][1] += 1
        else:
            counts.append([x, 1])
    parts = [f"{v}^{{{c}}}" if c >= 10 else (f"{v}^{c}" if c > 1 else f"{v}") for v, c in counts]
    return "$" + ", ".join(parts) + "$"


def main():
    tex = open("paper/main.tex", "r", encoding="utf-8").read()
    # Check author spelling (no tilde)
    assert "Lluis Eriksson" in tex
    assert "Lluís" not in tex
    # Check single \documentclass
    assert tex.count(r"\documentclass") == 1
    # Check no em-dash / en-dash unicode chars
    assert "\u2014" not in tex, "em-dash found in main.tex"
    assert "\u2013" not in tex, "en-dash found in main.tex"

    # 1. Check Table 1 (SNF table) exact cell parity with data/certificates.json
    cert = json.load(open("data/certificates.json", "r", encoding="utf-8"))
    st = cert["snf_table"]
    key_order = [
        "D8_l2", "Q8_l2", "C4_o_Q8_l2", "2_+^{1+4}_l2", "2_-^{1+4}_l2",
        "nonsplit_64_l2", "3_+^{1+2}_l3", "3_-^{1+2}_l3", "C4_o_2_+^{1+4}_l2",
        "3_+^{1+4}", "3_-^{1+4}", "Z4^4_bilin_Z2", "Z4^4_bilin_Z4", "Z4^4_symp_Z4",
        "U4_F2_l2", "USp4_F3_l3", "USp4_F4_l2", "C2_wr_C4_l2", "C3_wr_C3_l3",
        "GL3_F2_l2", "GL3_F2_l3", "GL3_F2_l7", "SL2_F5_l2", "SL2_F7_l2", "SL2_F8_l2",
    ]
    m_snf = re.search(r"\\label\{tab:snf\}.*?\\midrule(.*?)\\bottomrule", tex, re.S)
    assert m_snf, "tab:snf not found"
    rows = [ln.strip() for ln in m_snf.group(1).strip().splitlines() if ln.strip().endswith(r"\\")]
    assert len(rows) == len(key_order), f"Expected {len(key_order)} SNF rows, got {len(rows)}"
    for key, row in zip(key_order, rows):
        cells = [c.strip() for c in row[:-2].split("&")]
        assert len(cells) == 5, f"Bad row {row}"
        rec = st[key]
        gl = rec.get("g_l", rec.get("group_order"))
        hl = rec.get("semichar_l_order", rec.get("semichar_order"))
        ratio = rec["ratio_int"]
        assert cells[1] == f"${gl}$", f"{key}: |G|_l mismatch {cells[1]} vs ${gl}$"
        assert cells[2] == f"${hl}$", f"{key}: |G_hat|_l mismatch {cells[2]} vs ${hl}$"
        assert cells[3] == f"${ratio}$", f"{key}: ratio mismatch {cells[3]} vs ${ratio}$"
        exp_inv = inv_to_tex(rec["inv_factors"])
        assert cells[4] == exp_inv, f"{key}: invs mismatch {cells[4]} vs {exp_inv}"

    # 2. Check Table 2 (Lean inventory) exact declaration parity with lean/AuditAxioms.lean
    audit = open("lean/AuditAxioms.lean", "r", encoding="utf-8").read()
    audit_decls = [
        ln.strip().split()[-1].removeprefix("AlonSemicharacters.")
        for ln in audit.splitlines()
        if ln.strip().startswith("#print axioms ")
    ]
    m_lean = re.search(r"\\label\{tab:lean\}.*?\\endfoot(.*?)\\end\{longtable\}", tex, re.S)
    assert m_lean, "tab:lean not found"
    lean_rows = [ln.strip() for ln in m_lean.group(1).strip().splitlines() if ln.strip().endswith(r"\\")]
    assert len(lean_rows) == len(audit_decls), f"Lean row count mismatch: {len(lean_rows)} vs {len(audit_decls)}"
    for d, row in zip(audit_decls, lean_rows):
        d_escaped = d.replace("_", r"\_")
        assert f"\\texttt{{{d_escaped}}}" in row, f"Missing declaration {d} in row {row}"

    print(f"TEX_PARITY_OK ({len(rows)} SNF rows, {len(lean_rows)} Lean declarations)")


if __name__ == "__main__":
    main()
