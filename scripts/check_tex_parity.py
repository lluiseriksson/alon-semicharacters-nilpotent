#!/usr/bin/env python3
"""Verify exact parity across paper/main.tex, data/certificates.json, lean/AuditAxioms.lean, and lean/audit_output.txt."""
import json
import os
import re


def inv_to_tex(invs):
    if not invs:
        return "1"
    counts = []
    for x in invs:
        if counts and counts[-1][0] == x:
            counts[-1][1] += 1
        else:
            counts.append([x, 1])
    parts = [
        f"{v}^{{{c}}}" if c >= 10 else (f"{v}^{c}" if c > 1 else f"{v}")
        for v, c in counts
    ]
    return "$" + ", ".join(parts) + "$"


def parse_audit_output(path):
    entries = []
    for raw in open(path, "r", encoding="utf-8"):
        ln = raw.strip()
        if not ln:
            continue
        m_none = re.fullmatch(r"'AlonSemicharacters\.([^']+)' does not depend on any axioms", ln)
        if m_none:
            entries.append((m_none.group(1), "none"))
            continue
        m_ax = re.fullmatch(r"'AlonSemicharacters\.([^']+)' depends on axioms: \[([^\]]+)\]", ln)
        if m_ax:
            entries.append((m_ax.group(1), m_ax.group(2).strip()))
            continue
        raise AssertionError(f"Unrecognized audit line: {ln}")
    return entries


def main():
    tex = open("paper/main.tex", "r", encoding="utf-8").read()

    # Basic hygiene and counter checks
    assert "Lluis Eriksson" in tex
    assert "Lluís" not in tex
    assert tex.count(r"\documentclass") == 1
    assert "\u2014" not in tex, "em-dash found in main.tex"
    assert "\u2013" not in tex, "en-dash found in main.tex"
    assert not re.search(r"\b[0-9a-f]{40}\b", tex), "hardcoded 40-hex commit SHA found in main.tex"

    # Definition must not share the theorem counter
    assert r"\newtheorem*{definition}{Definition}" in tex or r"\newtheorem{definition}{Definition}[section]" in tex, (
        "Definition environment shares theorem counter!"
    )
    assert r"\newtheorem{definition}[theorem]" not in tex, "Definition shares theorem counter!"

    # Forbidden overclaim checks in abstract/body
    m_abs = re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", tex, re.S)
    assert m_abs, "abstract not found"
    abs_txt = m_abs.group(1)
    for bad in ["without external citations", "completely self-contained analytical", "axiom-free"]:
        assert bad not in abs_txt.lower(), f"Forbidden phrase in abstract: {bad}"
    # Check verbatim common-intersection quantifier in abstract
    assert r"\exists\,K \le Z(S)" in abs_txt and r"L_1 \neq L_2 \implies L_1 \cap L_2 = K" in abs_txt

    # 1. Table 1 (SNF table) exact cell & LCS nilpotency-class parity
    cert = json.load(open("data/certificates.json", "r", encoding="utf-8"))
    st = cert["snf_table"]
    lcs = cert["lcs_checks"]
    key_order = [
        "D8_l2", "Q8_l2", "C4_o_Q8_l2", "2_+^{1+4}_l2", "2_-^{1+4}_l2",
        "nonsplit_64_l2", "3_+^{1+2}_l3", "3_-^{1+2}_l3", "C4_o_2_+^{1+4}_l2",
        "3_+^{1+4}", "3_-^{1+4}", "Z4^4_bilin_Z2", "Z4^4_bilin_Z4", "Z4^4_symp_Z4",
        "U4_F2_l2", "USp4_F3_l3", "USp4_F4_l2", "C2_wr_C4_l2", "C3_wr_C3_l3",
        "GL3_F2_l2", "GL3_F2_l3", "GL3_F2_l7", "SL2_F5_l2", "SL2_F7_l2", "SL2_F8_l2",
    ]
    class_map = {
        "U4_F2_l2": lcs["U4_F2"]["nilpotency_class"],
        "USp4_F3_l3": lcs["USp4_F3"]["nilpotency_class"],
        "USp4_F4_l2": lcs["USp4_F4"]["nilpotency_class"],
    }
    expected_labels = [
        "$D_8$, $l=2$",
        "$Q_8$, $l=2$",
        "$C_4 * Q_8$, $l=2$",
        "$2_{+}^{1+4}$, $l=2$",
        "$2_{-}^{1+4}$, $l=2$",
        "Non-split order $64$, $l=2$",
        "$3_{+}^{1+2}$, $l=3$",
        "$3_{-}^{1+2}$, $l=3$",
        "$C_4 * 2_{+}^{1+4}$, $l=2$",
        "$3_{+}^{1+4}$, $l=3$",
        "$3_{-}^{1+4}$, $l=3$",
        r"$(\ZZ/4\ZZ)^4 \times_B \ZZ/2\ZZ$, $l=2$",
        r"$(\ZZ/4\ZZ)^4 \times_B \ZZ/4\ZZ$, $l=2$",
        r"$(\ZZ/4\ZZ)^4 \times_{B_{\mathrm{symp}}} \ZZ/4\ZZ$, $l=2$",
        r"$U(4,\Ftwo)$, $l=2$ ($p<n$, class $3$)",
        r"$U(\mathrm{Sp}_4,\mathbb{F}_3)$, $l=3$ (class $3$)",
        r"$U(\mathrm{Sp}_4,\mathbb{F}_4)$, $l=2$ (class $2$)",
        r"$C_2 \wr C_4$, $l=2$",
        r"$C_3 \wr C_3$, $l=3$",
        r"$\mathrm{GL}_3(\Ftwo)$, $l=2$",
        r"$\mathrm{GL}_3(\Ftwo)$, $l=3$",
        r"$\mathrm{GL}_3(\Ftwo)$, $l=7$",
        r"$\mathrm{SL}_2(\mathbb{F}_5)$, $l=2$",
        r"$\mathrm{SL}_2(\mathbb{F}_7)$, $l=2$",
        r"$\mathrm{SL}_2(\mathbb{F}_8)$, $l=2$",
    ]
    assert len(expected_labels) == len(key_order)
    m_snf = re.search(r"\\label\{tab:snf\}.*?\\midrule(.*?)\\bottomrule", tex, re.S)
    assert m_snf, "tab:snf not found"
    rows = [ln.strip() for ln in m_snf.group(1).strip().splitlines() if ln.strip().endswith(r"\\")]
    assert len(rows) == len(key_order), f"Expected {len(key_order)} SNF rows, got {len(rows)}"
    for key, exp_lbl, row in zip(key_order, expected_labels, rows):
        cells = [c.strip() for c in row[:-2].split("&")]
        assert len(cells) == 5, f"Bad row {row}"
        assert cells[0] == exp_lbl, f"{key}: label mismatch {cells[0]!r} vs {exp_lbl!r}"
        rec = st[key]
        gl = rec.get("g_l", rec.get("group_order"))
        hl = rec.get("semichar_l_order", rec.get("semichar_order"))
        ratio = rec["ratio_int"]
        assert cells[1] == f"${gl}$", f"{key}: |G|_l mismatch {cells[1]} vs ${gl}$"
        assert cells[2] == f"${hl}$", f"{key}: |G_hat|_l mismatch {cells[2]} vs ${hl}$"
        assert cells[3] == f"${ratio}$", f"{key}: ratio mismatch {cells[3]} vs ${ratio}$"
        exp_inv = inv_to_tex(rec["inv_factors"])
        assert cells[4] == exp_inv, f"{key}: invs mismatch {cells[4]} vs {exp_inv}"
        if key in class_map:
            exp_cls = f"class ${class_map[key]}$"
            assert exp_cls in cells[0], f"{key}: class label mismatch in {cells[0]}, expected {exp_cls}"

    # 2. Table 2 (Lean inventory) exact declaration AND axiom parity + total theorem count
    audit = open("lean/AuditAxioms.lean", "r", encoding="utf-8").read()
    audit_decls = [
        ln.strip().split()[-1].removeprefix("AlonSemicharacters.")
        for ln in audit.splitlines()
        if ln.strip().startswith("#print axioms ")
    ]
    assert os.path.isfile("lean/audit_output.txt"), "lean/audit_output.txt missing"
    parsed_audit = parse_audit_output("lean/audit_output.txt")
    assert [d for d, _ in parsed_audit] == audit_decls, "audit_output.txt declarations do not match AuditAxioms.lean"

    lean_src = open("lean/AlonSemicharacters.lean", "r", encoding="utf-8").read()
    thm_count = len(re.findall(r"^theorem ", lean_src, re.M))
    assert f"contains ${thm_count}$ \\texttt{{theorem}} declarations" in tex, (
        f"Expected total theorem count {thm_count} in main.tex"
    )
    no_ax_count = sum(1 for _, ax in parsed_audit if ax == "none")
    assert f"Exactly ${no_ax_count}$ of these ${len(audit_decls)}$ declarations use no axioms at all" in tex, (
        f"Expected axiom-free count {no_ax_count} of {len(audit_decls)} in main.tex"
    )

    m_lean = re.search(r"\\label\{tab:lean\}.*?\\endfoot(.*?)\\end\{longtable\}", tex, re.S)
    assert m_lean, "tab:lean not found"
    lean_rows = [ln.strip() for ln in m_lean.group(1).strip().splitlines() if ln.strip().endswith(r"\\")]
    assert len(lean_rows) == len(parsed_audit), f"Lean row count mismatch: {len(lean_rows)} vs {len(parsed_audit)}"
    allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
    for (d, ax), row in zip(parsed_audit, lean_rows):
        cells = [c.strip() for c in row[:-2].split("&")]
        assert len(cells) == 2, f"Bad Lean row: {row}"
        d_escaped = d.replace("_", r"\_")
        assert cells[0] == f"\\texttt{{{d_escaped}}}", f"Decl mismatch: {cells[0]} vs {d_escaped}"
        exp_ax_cell = "none" if ax == "none" else f"\\texttt{{{ax}}}"
        assert cells[1] == exp_ax_cell, f"{d}: axiom mismatch {cells[1]} vs {exp_ax_cell}"
        if ax != "none":
            for a in [t.strip() for t in ax.split(",")]:
                assert a in allowed_axioms, f"Disallowed axiom {a} in {d}"

    # 3. Check pinned requirements.txt parity (bidirectional)
    reqs = [ln.strip() for ln in open("requirements.txt", "r", encoding="utf-8") if ln.strip()]
    m_req = re.search(r"\\texttt\{requirements\.txt\}:\s*([^)]+)\)", tex)
    assert m_req, "requirements.txt list not found in Appendix A"
    tex_reqs = re.findall(r"\\texttt\{([^}]+)\}", m_req.group(1))
    assert tex_reqs == reqs, f"Bidirectional requirements mismatch: {tex_reqs} vs {reqs}"

    print(f"TEX_PARITY_OK ({len(rows)} SNF rows, {len(lean_rows)}/{thm_count} Lean decls, {no_ax_count} axiom-free)")


if __name__ == "__main__":
    main()
