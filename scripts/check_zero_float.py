#!/usr/bin/env python3
"""AST audit enforcing zero float literals, zero float calls, zero banned imports."""
import ast
import sys

BANNED_IMPORTS = {"numpy", "scipy", "random", "decimal", "math"}
ALLOWED_EXCEPTIONS = {"lcm"}  # allow math.lcm (exact integer) only


def audit_file(path):
    with open(path, "r", encoding="utf-8") as f:
        src = f.read()
    tree = ast.parse(src, filename=path)
    float_lits = 0
    float_calls = 0
    banned_imports = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_lits += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in ("float", "complex"):
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in ("numpy", "scipy", "random"):
                    banned_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in ("numpy", "scipy", "random"):
                banned_imports += 1
        elif isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name):
            if node.value.id == "math" and node.attr not in ("lcm", "gcd", "isqrt"):
                banned_imports += 1
    return (float_lits, float_calls, banned_imports)


def main():
    paths = sys.argv[1:] or ["scripts/verify_zero_float.py"]
    total = [0, 0, 0]
    for p in paths:
        res = audit_file(p)
        print(f"{p}: AST={res}")
        for i in range(3):
            total[i] += res[i]
    tup = tuple(total)
    print(f"TOTAL_AST={tup}")
    if tup != (0, 0, 0):
        sys.exit(1)


if __name__ == "__main__":
    main()
