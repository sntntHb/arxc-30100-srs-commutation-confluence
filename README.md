# ARXC-30100 — Formal Lean 4.36.0 Proof & Adversarial Trace Verifier for Confluence Modulo Commutation in String Rewriting Systems

[![Verify Lean 4 Proof & Adversarial Traces](https://github.com/sntntHb/arxc-30100-srs-commutation-confluence/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/arxc-30100-srs-commutation-confluence/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24695023.svg)](https://doi.org/10.5281/zenodo.24695023)

- **Zenodo Archive (`v1.0.0`):** `10.5281/zenodo.24695023` ([https://zenodo.org/records/24695023](https://zenodo.org/records/24695023))
- **Zenodo Concept DOI (all versions):** `10.5281/zenodo.24695022` ([https://doi.org/10.5281/zenodo.24695022](https://doi.org/10.5281/zenodo.24695022))
- **Unsolved Science PR:** [`Okidoki9903/unsolved-science#2781`](https://github.com/Okidoki9903/unsolved-science/pull/2781)

Machine-checked **Lean 4.36.0** core formalization ([`ARXC30100Problem18.lean`](ARXC30100Problem18.lean)) and deterministic adversarial trace verifier ([`verify_adversarial_traces.py`](verify_adversarial_traces.py)) addressing Assaf Kfoury's Open Problem 42 (Section 5.13, Problem 18(1) & 18(2), **ARXC-30100**):

> Assaf Kfoury, *"String Rewriting Systems: Brief Introduction and Sample of Open Problems"*, [arXiv:2608.19397v2](https://arxiv.org/abs/2608.19397) (2026), Section 5.13, Open Problem 42.

With attribution to Paliath Narendran & Friedrich Otto (1988), Marvin L. Minsky (1961), and merged PR [`Okidoki9903/unsolved-science#1347`](https://github.com/Okidoki9903/unsolved-science/pull/1347) (`k-sandhu`, Mathlib Turing-machine formalization of Part (1)).

---

## Summary of Formalized Results

All theorems are proved in pure Lean 4 core (`leanprover/lean4:v4.36.0`, 6,165 lines, zero external imports, zero `sorry`, audited across **1,278 declarations** using only standard axioms `propext`, `Classical.choice`, `Quot.sound`):

1. **Abstract Rewriting & Modulo Equivalence (`confluence_equivalences`, `modulo_newman_length_reducing`, `equivC_iff_blockEquiv`):**
   - Proves the 4-way equivalence $\mathrm{Confluent}(R \cup C) \iff \mathrm{ChurchRosser}(R \cup C) \iff \mathrm{ConfluentModC}(R, C) \iff \mathrm{UniqueNormalFormsModC}(R, C)$ for any finite strictly length-reducing $R$ and $C = \{ab \leftrightarrow ba\}$.
   - Characterizes $\equiv_C$ via matching non-$\{a,b\}$ separators and multiplicity-preserving $\{a,b\}$-blocks.
2. **Open Problem 42(2) — Syntactic Preservation & Four-Way Sharpness (`syntactic_preservation`, `sharpness_drop_*`):**
   - Proves that if $R$ is strictly length-reducing, confluent, `BoundaryIsolated`, and `MonochromaticAB`, then adjoining $C = \{ab \leftrightarrow ba\}$ preserves `UniqueNormalFormsModC` and `Confluent (R ++ commRules a b)`.
   - Provides four counterexamples (`sharpness_drop_boundary_no_a`, `_right_boundary`, `_left_boundary`, `_monochromatic`) proving that dropping any single condition breaks uniqueness of normal forms modulo $C$ (even when `a` does not appear in `R1 = [xb -> y1, bz -> y2, y1 z -> u, x y2 -> u]`).
3. **Anchored Bridge-Free Decidability (`bridge_free_bounded_counterexample`):**
   - Proves that every strictly length-reducing, `AnchoredRules`, `BridgeFree` SRS $R$ with $a \neq b$ that fails confluence modulo $C$ admits a non-joinable modulo-$C$ peak $(w_1, w_2, u, v)$ bounded by $|w_1| \le 2L^2 + 5L$ ($L = \mathrm{maxLhsLen}(R)$), establishing decidability of confluence modulo $C$ for this subclass.
4. **Open Problem 42(1) — Zero-Import 2-Counter Minsky Reduction (`buildSRS_comm_confluence_iff_not_halts`, `buildSRS_unModC_iff_not_halts`):**
   - Constructs a strictly length-reducing, `AnchoredRules` SRS `buildSRS M` (with a single non-sink bridge `{trig1Rule, trig2Rule}`) for any 2-counter Minsky machine `M` (`CounterMachine n`) via $2^x 3^y 5^t$ unary encoding with `.chk` lookahead verification ($D = 30$), proving $\mathrm{Confluent}(\mathrm{buildSRS}\ M \cup C) \iff \mathrm{UniqueNormalFormsModC}(\mathrm{buildSRS}\ M, C) \iff \neg \mathrm{Halts}(M)$, plus concrete 1-state halting and looping witnesses (`haltingMachine_not_confluent`, `loopingMachine_confluent`).

---

## Reproduce Locally

```bash
# 1. Compile Lean 4.36.0 proof (zero external dependencies)
lean ARXC30100Problem18.lean

# 2. Run deterministic adversarial trace verifier
python3 verify_adversarial_traces.py
```

## Files

- [`ARXC30100Problem18.lean`](ARXC30100Problem18.lean) — Self-contained Lean 4.36.0 core formalization (6,165 lines, 1,278 declarations, zero imports, standard axioms only)
- [`verify_adversarial_traces.py`](verify_adversarial_traces.py) — Deterministic verifier covering Part (2) sharpness counterexamples, $2L^2+5L$ bridge-free peak bound, Minsky structural invariants, unary rewriting traces, and `.chk` adversarial rejections
- [`trace_report.json`](trace_report.json) — Deterministic JSON output of `verify_adversarial_traces.py`
- [`paper/ARXC30100_Problem18.md`](paper/ARXC30100_Problem18.md) — Technical report & Lean theorem index
- [`paper/problem18_commutation_confluence.tex`](paper/problem18_commutation_confluence.tex) — Standalone LaTeX manuscript
- [`.github/workflows/verify.yml`](.github/workflows/verify.yml) — Automated CI (`Verify Lean 4 Proof & Adversarial Traces`: static scan + compile + nonce-signed axiom audit + Python adversarial trace verifier)
- [`CITATION.cff`](CITATION.cff) / [`.zenodo.json`](.zenodo.json) — Citation & Zenodo archival metadata
