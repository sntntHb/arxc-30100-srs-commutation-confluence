# ARXC-30100 — Formal Lean 4.36.0 Proof & Adversarial Trace Verifier for Confluence Modulo Commutation in String Rewriting Systems

[![Verify Lean 4 Proof & Adversarial Traces](https://github.com/sntntHb/arxc-30100-srs-commutation-confluence/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/arxc-30100-srs-commutation-confluence/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24716635.svg)](https://doi.org/10.5281/zenodo.24716635)

- **Zenodo Concept DOI (all versions):** `10.5281/zenodo.24695022` ([https://doi.org/10.5281/zenodo.24695022](https://doi.org/10.5281/zenodo.24695022))
- **Zenodo Archive (`v3.0.0`):** `10.5281/zenodo.24716635` ([https://zenodo.org/records/24716635](https://zenodo.org/records/24716635))
- **Unsolved Science PR:** [`Okidoki9903/unsolved-science#2781`](https://github.com/Okidoki9903/unsolved-science/pull/2781)

Standalone **zero-import Lean 4.36.0** (standard library only, no Mathlib) formalization ([`ARXC30100Problem18.lean`](ARXC30100Problem18.lean)) and deterministic adversarial trace verifier ([`verify_adversarial_traces.py`](verify_adversarial_traces.py)) resolving Assaf Kfoury's Open Problem 42 (Section 5.13, Problem 18(1) & 18(2), **ARXC-30100**):

> **Open Problem 42 (Kfoury, [arXiv:2608.19397v2](https://arxiv.org/abs/2608.19397), Section 5.13).** Let $R$ be a finite, strictly length-reducing SRS over $\Sigma$ that is confluent. Let $C = \{a\,b \leftrightarrow b\,a\}$ be a commutation rule for distinct letters $a, b \in \Sigma$, and let $R' = R \cup C$.
> 1. *Is it decidable whether the perturbed system $R'$ remains confluent modulo the equational theory induced by $C$?*
> 2. *Characterize precise syntactic conditions on the rules of $R$ under which the introduction of the single commutation rule $a\,b \leftrightarrow b\,a$ preserves the uniqueness of normal forms modulo $C$.*

With attribution to Paliath Narendran & Friedrich Otto (1988), Marvin L. Minsky (1961), and merged PR [`Okidoki9903/unsolved-science#1347`](https://github.com/Okidoki9903/unsolved-science/pull/1347) (`k-sandhu`, Mathlib Turing-machine formalization of Part (1)).

---

## Summary of Formalized Results

All theorems are proved in standalone **zero-import Lean 4.36.0** (`leanprover/lean4:v4.36.0`, 7,502 lines, zero `sorry`/`admit`/`axiom`/`native_decide`, audited across **1,373 declarations** using only standard axioms `propext`, `Classical.choice`, `Quot.sound`):

1. **Abstract Rewriting & Modulo Equivalence (`confluence_equivalences`, `modulo_newman_length_reducing`, `equivC_iff_blockEquiv`):**
   - Proves the 4-way equivalence $\mathrm{Confluent}(R \cup C) \iff \mathrm{ChurchRosser}(R \cup C) \iff \mathrm{ConfluentModC}(R, C) \iff \mathrm{UniqueNormalFormsModC}(R, C)$ for any finite strictly length-reducing $R$ and $C = \{ab \leftrightarrow ba\}$.
   - Characterizes $\equiv_C$ via matching non-$\{a,b\}$ separators and multiplicity-preserving $\{a,b\}$-blocks.
2. **Open Problem 42(2) — Complete 16-Profile IFF Dichotomy & $C$-Closed Extension (`polarized_preservation`, `syntactic_profile_dichotomy`, `cClosed_polarized_preservation`, `sharpness_drop_*`):**
   - Classifies **all $2^4 = 16$** boundary-letter profiles $(L_a, L_b, R_a, R_b)$ over general strictly length-reducing confluent anchored $\{a,b\}$-monochromatic SRSs: `syntactic_profile_dichotomy` proves that uniqueness of normal forms modulo $C$ holds universally **if and only if** $(L_a = \text{false} \land R_b = \text{false}) \lor (L_b = \text{false} \land R_a = \text{false})$ (**7 preserving profiles vs. 9 failing profiles**), generalized cleanly by `polarized_preservation` (`PolarizedAB a b` or `PolarizedAB b a`) via the canonical block sorter `sortAB`.
   - **Beyond `MonochromaticAB` (`BoundaryPolarizedAB`, `CClosedPolarizedAB`, `cClosed_polarized_preservation`, `cClosed_nonmono_example`):** Drops internal `MonochromaticAB` whenever every rule LHS satisfies `BoundaryPolarizedAB` and every rule $r \in R$ admits a $C$-canonical counterpart $r' \in R$ with $r'.\mathrm{lhs} = \mathrm{sortAB}(r.\mathrm{lhs})$ and $r.\mathrm{rhs} \equiv_C r'.\mathrm{rhs}$, witnessed concretely by `R_sym = [cabd -> ab, cbad -> ba]`.
   - Specializes to two-sided isolation (`syntactic_preservation` under `BoundaryIsolated` + `MonochromaticAB`) and provides **five** mechanized sharpness counterexamples (`sharpness_drop_anchored` for $R_0 = [aa \to d, ad \to d, da \to d, dd \to d]$, `sharpness_drop_boundary_no_a` for $R_1 = [xb \to y_1, bz \to y_2, y_1 z \to u, x y_2 \to u]$ with zero occurrences of $a$, `sharpness_drop_right_boundary`, `sharpness_drop_left_boundary`, and `sharpness_drop_monochromatic`).
3. **Safe-Unanchored & Anchored Bridge-Free Decidability (`bridge_free_safe_unanchored_bounded_counterexample`, `bridge_free_bounded_counterexample`):**
   - Generalizes `outer_left_extract` and the bounded counterexample theorem from `AnchoredRules` to `SafeUnanchoredRules` (`AllAB a b r.lhs → AllAB a b r.rhs`, permitting pure commutative-submonoid rules over $\{a,b\}$): every strictly length-reducing, `SafeUnanchoredRules`, `BridgeFree` SRS $R$ with $a \neq b$ that fails confluence modulo $C$ admits a non-joinable modulo-$C$ peak $(w_1, w_2, u, v)$ bounded by $|w_1| \le 2L^2 + 5L$ ($L = \mathrm{maxLhsLen}(R)$), establishing decidability of confluence modulo $C$ for this entire subclass (`bridge_free_bounded_counterexample` follows immediately as the anchored specialization).
4. **Open Problem 42(1) — Zero-Import 2-Counter Minsky Reduction (`open_problem_42_part1`, `buildSRS_comm_confluence_iff_not_halts`, `buildSRS_unModC_iff_not_halts`):**
   - Constructs a strictly length-reducing, `AnchoredRules` SRS `buildSRS M` (with a single non-sink bridge `{trig1Rule, trig2Rule}`) for any 2-counter Minsky machine `M` (`CounterMachine n`) via $2^x 3^y 5^t$ unary encoding with `.chk` lookahead verification ($D = 30$), proving $\mathrm{Confluent}(\mathrm{buildSRS}\ M \cup C) \iff \mathrm{ConfluentModC}(\mathrm{buildSRS}\ M, a, b) \iff \mathrm{UniqueNormalFormsModC}(\mathrm{buildSRS}\ M, C) \iff \neg \mathrm{Halts}(M)$, plus concrete 1-state halting and looping witnesses (`haltingMachine_not_confluent`, `loopingMachine_confluent`).

---

## Reproduce Locally

```bash
# 1. Compile Lean 4.36.0 proof (zero external dependencies)
lean ARXC30100Problem18.lean

# 2. Run deterministic adversarial trace verifier
python3 verify_adversarial_traces.py
```

## Files

- [`ARXC30100Problem18.lean`](ARXC30100Problem18.lean) — Self-contained zero-import Lean 4.36.0 formalization (7,502 lines, 1,373 declarations, standard axioms only)
- [`verify_adversarial_traces.py`](verify_adversarial_traces.py) — Deterministic verifier covering all 5 sharpness counterexamples (`R0`, `R1`, `R2`, `R2'`, `R3`), polarized preservation witnesses, `CClosedPolarizedAB` (`R_sym`), all 16 boundary profiles, $2L^2+5L$ bridge-free & `SafeUnanchoredRules` peak bounds, Minsky structural invariants, unary rewriting traces, and `.chk` adversarial rejections
- [`trace_report.json`](trace_report.json) — Deterministic JSON output of `verify_adversarial_traces.py`
- [`paper/ARXC30100_Problem18.md`](paper/ARXC30100_Problem18.md) — Technical report & Lean theorem index
- [`paper/problem18_commutation_confluence.tex`](paper/problem18_commutation_confluence.tex) — Standalone LaTeX manuscript
- [`.github/workflows/verify.yml`](.github/workflows/verify.yml) — Automated CI (`Verify Lean 4 Proof & Adversarial Traces`: static scan + compile + nonce-signed axiom audit + Python adversarial trace verifier)
- [`CITATION.cff`](CITATION.cff) / [`.zenodo.json`](.zenodo.json) — Citation & Zenodo archival metadata
