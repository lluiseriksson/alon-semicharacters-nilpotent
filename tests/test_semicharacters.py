import json
import os
import subprocess
import sys


def test_certificates_exist_and_valid():
    assert os.path.isfile("data/certificates.json")
    with open("data/certificates.json", "r", encoding="utf-8") as f:
        cert = json.load(f)
    assert cert["author"] == "Lluis Eriksson"
    assert len(cert["snf_table"]) >= 20
    for name, row in cert["snf_table"].items():
        ord_g = row.get("g_l", row.get("group_order"))
        ord_h = row.get("semichar_l_order", row.get("semichar_order"))
        assert ord_h % ord_g == 0, f"Divisibility failed for {name}"
        assert row["ratio_int"] == ord_h // ord_g


def test_thm11_cocycle_all_pairs():
    with open("data/certificates.json", "r", encoding="utf-8") as f:
        cert = json.load(f)
    for name in ["D8", "Q8", "C4_o_Q8", "2_+^{1+4}", "2_-^{1+4}", "nonsplit_64", "3_+^{1+2}", "3_-^{1+2}"]:
        row = cert["thm11_cocycle"][name]
        assert row["comm_pairs"] + row["noncomm_pairs"] == row["pairs_checked"]


def test_thm13_extraspecial_sharpness():
    with open("data/certificates.json", "r", encoding="utf-8") as f:
        cert = json.load(f)
    st = cert["snf_table"]
    assert st["2_+^{1+4}_l2"]["inv_factors"] == [2] * 5
    assert st["2_-^{1+4}_l2"]["inv_factors"] == [2] * 5
    assert st["3_+^{1+4}"]["inv_factors"] == [3] * 5
    assert st["3_-^{1+4}"]["inv_factors"] == [3, 3, 3, 9]
    assert st["D8_l2"]["inv_factors"] == [2, 2, 4]
    assert st["Q8_l2"]["inv_factors"] == [2, 2, 4]
    assert st["3_+^{1+2}_l3"]["inv_factors"] == [3] * 5
    assert st["3_-^{1+2}_l3"]["inv_factors"] == [3, 3, 3, 9]


def test_beyond_alon_orders_and_classes():
    with open("data/certificates.json", "r", encoding="utf-8") as f:
        cert = json.load(f)
    st = cert["snf_table"]
    assert st["U4_F2_l2"]["semichar_l_order"] == 4096
    assert st["USp4_F3_l3"]["group_order"] == 81
    assert st["USp4_F4_l2"]["group_order"] == 256
    assert st["Z4^4_bilin_Z2"]["semichar_order"] == 512
    assert st["Z4^4_bilin_Z4"]["semichar_order"] == 1024
    assert st["Z4^4_symp_Z4"]["inv_factors"] == [2, 2, 4, 4, 4, 4]


def test_zero_float_ast():
    r = subprocess.run(
        [sys.executable, "scripts/check_zero_float.py", "scripts/verify_zero_float.py"],
        capture_output=True,
        text=True,
        check=True,
    )
    assert "TOTAL_AST=(0, 0, 0)" in r.stdout


def test_baer_circle_verified():
    with open("data/certificates.json", "r", encoding="utf-8") as f:
        cert = json.load(f)
    for name in ["3_+^{1+2}", "3_-^{1+2}", "5_+^{1+2}"]:
        assert cert["thm12_baer"][name]["abelian_verified"] is True
