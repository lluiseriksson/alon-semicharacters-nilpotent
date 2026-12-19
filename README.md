# alon-semicharacters-nilpotent

Explicit structural realizations, exact rigidity of extraspecial groups, and exact central-intersection Sylow reductions for Gil Alon's semicharacter conjecture (*Comm. Algebra* **43**(5), 2015, pp. 1771-1783, arXiv:1112.6125v4).

**Author:** Lluis Eriksson

## Summary of Main Results

1. **Theorem 1.1 (Explicit Class-2 Cocycle Realization):** For every finite group $G$ of nilpotency class at most $2$, explicit normal-form cocycle construction of $H(G) \le \widehat{G}$ fitting into $1 \to \Hom(G/G', \mathbb{C}^*) \to H(G) \to \Hom(G', \mathbb{C}^*) \to 1$, proving $f|_{G'} = \Psi(f)^2$, identifying $H(G) \cong \Hom(D_2(G)^{\mathrm{ab}}, \mathbb{C}^*)$ (Okay 2015, arXiv:1404.3781), and giving $|H(G)| = |G| \mid |\widehat{G}|$.
2. **Theorem 1.2 (Baer Circle & Lazard Lie Ring Embeddings):** For odd-order class-2 groups, the classical Baer circle group $(G, \circ)$ satisfies $\Hom((G, \circ), \mathbb{C}^*) = H(G)$. For any finite $p$-group of nilpotency class $c < p$ (including $c \le 1$), invoking the classical Lazard Lie ring correspondence yields $\Hom((G, +), \mathbb{C}^*) \hookrightarrow \widehat{G}$ and $|G| \mid |\widehat{G}|$.
3. **Theorem 1.3 (Exact Structure and Rigidity of Extraspecial Groups):** Elementary defect proof of symplectic additivity rigidity (related to Delfosse et al. 2017 and Okay-Sheinbaum 2021) giving exact abelian group structures for all extraspecial $p$-groups of rank $m \ge 2$ ($|\widehat{G}| = |G| = p^{2m+1}$, matching Okay 2015) and a uniform analytical proof for all rank-$1$ extraspecial groups of order $p^3$ ($|\widehat{G}| = p^{p+2}$).
4. **Theorem 1.4 (Exact Central-Intersection Sylow $l$-Part Theorem):** Under the common-central-intersection hypothesis $\exists K \le Z(S)$ with $L_1 \cap L_2 = K$ for all distinct $L_1, L_2 \in \mathrm{Syl}_l(G)$, localization and Sylow conjugacy inside $N = \langle \mathrm{Syl}_l(G) \rangle$ yield the exact formula $|\widehat{G}[l^\infty]| = r(h/r)^{N_l(G)}$ and unconditional divisibility $|S|\,|S:K|^{N_l(G)-1} \mid |\widehat{G}[l^\infty]|$ whenever $|S| \mid |\widehat{S}|$.

## Verification Layers

- **Exact zero-float Python (`scripts/verify_zero_float.py`, AST `(0,0,0)`):** 25 exact SymPy `ZZ` Smith normal form certificates, lower central series orders (verifying $U(4,\mathbb{F}_2)$ class 3, $U(\mathrm{Sp}_4,\mathbb{F}_3)$ class 3, and $U(\mathrm{Sp}_4,\mathbb{F}_4)$ class 2), Sylow intersection distributions ($\mathrm{SL}_2(\mathbb{F}_5)$, $\mathrm{SL}_2(\mathbb{F}_8)$, $\mathrm{GL}_3(\mathbb{F}_2)$), exhaustive cocycle checks, Baer circle axioms, and 720-quadruple characteristic-2 checks.
- **50-digit floating-point consistency check (`scripts/hp_check.py`):** Separate `mpmath` complex evaluation sharing group constructors (threshold $10^{-45}$, observed max residual $2.457 \times 10^{-50}$).
- **Test suite (`tests/test_semicharacters.py`):** 8 pytest checks under `-W error`.
- **Pure-Init Lean 4.36.0 (`lean/AlonSemicharacters.lean`):** 79 total theorems (45 selected declarations audited in `lean/AuditAxioms.lean`, 22 using no axioms, all within `{propext, Classical.choice, Quot.sound}`), including the inductive derived-subgroup cocycle predicate `Class2Grp.InDerived`; compiles with `-DwarningAsError=true` and passes `lake env leanchecker --fresh`.
- **Parity & integrity:** `scripts/check_tex_parity.py` enforces exact cell, class-label, Lean declaration, Lean axiom, theorem-counter, and pinned-dependency parity; `SHA256SUMS` covers tracked artifacts (LF line endings for text files via `.gitattributes`).

## Reproducibility

```bash
pip install -r requirements.txt
python3 scripts/check_zero_float.py scripts/verify_zero_float.py
python3 scripts/verify_zero_float.py
python3 scripts/hp_check.py
pytest -W error -v
cd lean && lake build && lake env lean AuditAxioms.lean > audit_output.txt 2>&1 && \
    lake env leanchecker --fresh AlonSemicharacters && cd ..
python3 scripts/check_tex_parity.py
sha256sum -c SHA256SUMS
```

## License

MIT License. See `LICENSE`.
