# Alon Semicharacters: Nilpotent Groups, Extraspecial Rigidity, and Sylow Reductions

Companion repository for the paper **"Semicharacters of Nilpotent Groups, Exact Rigidity of Extraspecial Groups, and Central-Intersection Sylow Reductions"** by **Lluis Eriksson** (MIT License).

Addresses **Gil Alon's Conjecture 1.1** (*Comm. Algebra* **43**(5), 2015, pp. 1771-1783, `arXiv:1112.6125v4`): for every finite group $G$, $|G|$ divides $|\widehat{G}|$, where $\widehat{G}$ is the abelian group of functions $f : G \to \mathbb{C}^*$ satisfying $f(ab) = f(a)f(b)$ on all commuting pairs $a, b \in G$.

## Contents

- `paper/main.tex` / `paper/main.pdf`: Full paper with self-contained proofs of Theorems 1.1, 1.2(a), 1.3, 1.4, and Theorem 1.2(b) (citing Lazard's correspondence).
- `lean/AlonSemicharacters.lean`: 40 Pure-Init Lean 4.36.0 declarations (zero Mathlib, zero `sorry`, zero `native_decide`, `-DwarningAsError=true`, `leanchecker --fresh`).
- `lean/AuditAxioms.lean`: Axiom audit printing exact axioms (`<= {propext, Classical.choice, Quot.sound}`).
- `scripts/verify_zero_float.py`: Deterministic zero-float exact verification script (`AST=(0,0,0)`) generating `data/certificates.json`.
- `scripts/hp_check.py`: Independent 50-digit `mpmath` evaluation of complex-valued semicharacters.
- `scripts/check_zero_float.py`: AST audit script.
- `scripts/check_tex_parity.py`: Exact table/declaration parity check between `paper/main.tex`, `data/certificates.json`, and `lean/AuditAxioms.lean`.
- `tests/test_semicharacters.py`: `pytest -W error` verification suite.
- `SHA256SUMS`: LF integrity manifest.

## Reproducibility

```bash
python3 scripts/check_zero_float.py scripts/verify_zero_float.py
python3 scripts/verify_zero_float.py
python3 scripts/hp_check.py
pytest -W error -v
python3 scripts/check_tex_parity.py
sha256sum -c SHA256SUMS
cd lean && lake build && lake env lean AuditAxioms.lean && lake env leanchecker --fresh AlonSemicharacters
```
