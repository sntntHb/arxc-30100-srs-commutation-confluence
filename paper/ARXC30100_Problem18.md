# ARXC-30100 — Open Problem 42 (Section 5.13, Problem 18(1) & 18(2)): Confluence and Uniqueness of Normal Forms Modulo a Single Commutation Rule

- **Problem ID**: `ARXC-30100`
- **Source**: Assaf Kfoury, *"String Rewriting Systems: Brief Introduction and Sample of Open Problems"*, [`arXiv:2608.19397v2`](https://arxiv.org/abs/2608.19397) (2026), Section 5.13, Open Problem 42 (Problem 18(1) & 18(2)):
  > Let $R$ be a finite, strictly length-reducing SRS over $\Sigma$ that is confluent. Let $C = \{a\,b \leftrightarrow b\,a\}$ be a commutation rule for distinct letters $a, b \in \Sigma$, and let $R' = R \cup C$.
  > 1. Is it decidable whether the perturbed system $R'$ remains confluent modulo the equational theory induced by $C$?
  > 2. Characterize precise syntactic conditions on the rules of $R$ under which the introduction of the single commutation rule $a\,b \leftrightarrow b\,a$ preserves the uniqueness of normal forms modulo $C$.
- **Standalone Archive & CI**:
  - GitHub Repository (`Verify Lean 4 Proof & Adversarial Traces`): [`sntntHb/arxc-30100-srs-commutation-confluence`](https://github.com/sntntHb/arxc-30100-srs-commutation-confluence)
  - Zenodo Version DOI (`v3.0.0`): [`10.5281/zenodo.24716635`](https://doi.org/10.5281/zenodo.24716635)
  - Zenodo Concept DOI (all versions): [`10.5281/zenodo.24695022`](https://doi.org/10.5281/zenodo.24695022)
- **Background & Attribution**:
  - Paliath Narendran & Friedrich Otto (1988), *"Preperfectness is undecidable for Thue systems containing only length-reducing rules and a single commutation rule"*, *Information Processing Letters* 29(3):125–130.
  - Marvin L. Minsky (1961), *"Recursive Unsolvability of Post's Problem of 'Tag' and Other Topics in Theory of Turing Machines"*, *Annals of Mathematics* 74(3):437–455.
  - Merged **PR #1347** (`k-sandhu`, merged `2026-11-30T17:08:38Z`) formalized **Part (1)** using a Turing-machine reduction in Lean 4 + Mathlib (`ConfluenceCommutationUndecidable.lean`). Note that `ARXC-30100/brean0-perm-sweeper-cubic-srs-bounds` addresses Open Problem 43 (Section 5.14), whereas this contribution supersedes `ARXC-30100/k-sandhu-problem18-undecidability` on Section 5.13 / Open Problem 42.
  - **What this contribution resolves**:
    1. **Complete formal resolution of Open Problem 42, Part (2)**: proves exact **16-profile if-and-only-if dichotomy** (`syntactic_profile_dichotomy` + `polarized_preservation`) classifying which syntactic boundary profiles of anchored monochromatic rules preserve uniqueness of normal forms modulo $C = \{ab \leftrightarrow ba\}$, its non-monochromatic **$C$-closed boundary-polarized extension** (`cClosed_polarized_preservation`, `BoundaryPolarizedAB`, `CClosedPolarizedAB`, witnessed by `R_sym = [cabd -> ab, cbad -> ba]`), **five** mechanized sharpness counterexamples (`sharpness_drop_anchored` + four boundary/monochromatic counterexamples), two-sided `syntactic_preservation`, and the generalized **safe-unanchored bridge-free decidability theorem** (`bridge_free_safe_unanchored_bounded_counterexample` + `bridge_free_bounded_counterexample`, $2L^2 + 5L$ peak bound) accommodating unanchored `{a, b}`-pure commutative-submonoid rules.
    2. **Independent zero-import Lean 4.36.0 (standard library only, no Mathlib) formalization of Part (1)** via a 2-counter Minsky machine reduction (`buildSRS` and bundled `open_problem_42_part1`), proving `(Sym.a : Sym n) ≠ Sym.b`, `StrictlyLengthReducing (buildSRS M)`, `Confluent (buildSRS M)`, `ConfluentModC (buildSRS M) Sym.a Sym.b ↔ ¬ Halts M`, `Confluent (buildSRS M ++ commRules Sym.a Sym.b) ↔ ¬ Halts M`, and `UniqueNormalFormsModC (buildSRS M) Sym.a Sym.b ↔ ¬ Halts M`, together with concrete 1-state halting and looping instances.

---

## Summary of Main Results

### 1. Abstract Rewriting & Block Equivalence Modulo Commutation (`Section 1` & `Section 2`)
For any finite SRS $R$ satisfying `StrictlyLengthReducing R` and commutation pair $C = \{ab \leftrightarrow ba\}$:
- **`confluence_equivalences`** (`ARXC30100Problem18.lean:310`): proves the four-way equivalence
  $$\text{Confluent}(R \cup C) \iff \text{ChurchRosser}(R \cup C) \iff \text{ConfluentModC}(R, C) \iff \text{UniqueNormalFormsModC}(R, C).$$
- **`modulo_newman_length_reducing`** (`ARXC30100Problem18.lean:400`): modulo Newman's lemma reducing confluence of $R \cup C$ to joinability of modulo-$C$ critical peaks $(w_1, w_2, u, v)$ with $u \leftarrow_R w_1 \equiv_C w_2 \to_R v$.
- **`equivC_iff_blockEquiv`** (`ARXC30100Problem18.lean:732`): block decomposition characterization showing $u \equiv_C v$ iff their sequences of non-$\{a,b\}$ separators match identically and each corresponding $\{a,b\}$-block preserves exact $a$- and $b$-multiplicities.

### 2. Open Problem 42(2) — Complete 16-Profile IFF Dichotomy, 5-Way Sharpness & Bridge-Free Decidability (`Section 3`)
- **Two-Sided Isolation (`syntactic_preservation`, line 950)**:
  If $R$ is strictly length-reducing, confluent, and every rule LHS satisfies `BoundaryIsolated a b r.lhs` and `MonochromaticAB a b r.lhs`, then introducing $C = \{ab \leftrightarrow ba\}$ preserves `UniqueNormalFormsModC R a b` and `Confluent (R ++ commRules a b)`.
- **Full Polarized Preservation (`PolarizedAB`, `polarized_preservation`, line 3158)**:
  Weakening two-sided isolation to a directed orientation (`PolarizedAB a b`: anchored $\neg\mathrm{AllAB}$, left boundary $\neq a$, right boundary $\neq b$, and `MonochromaticAB a b`; OR symmetrically `PolarizedAB b a`) still guarantees confluence of $R \cup C$ and uniqueness of normal forms modulo $C$ for arbitrary alphabets `α` (without even needing `a ≠ b` or `[DecidableEq α]`), proved via the canonical block sorter `sortAB`.
- **Exact 16-Profile IFF Dichotomy (`syntactic_profile_dichotomy`, line 3402)**:
  Over all $2^4 = 16$ boolean boundary profiles `(L_a, L_b, R_a, R_b)` on anchored `{a, b}`-monochromatic strictly length-reducing confluent SRSs, universal preservation of `UniqueNormalFormsModC` holds **if and only if**:
  $$(L_a = \text{false} \land R_b = \text{false}) \lor (L_b = \text{false} \land R_a = \text{false})$$
  (exactly **7** preserving profiles vs. **9** failing profiles).
- **$C$-Closed Boundary-Polarized Extension (`BoundaryPolarizedAB`, `CClosedPolarizedAB`, `cClosed_polarized_preservation`, `cClosed_nonmono_example`)**:
  Strictly generalizes `polarized_preservation` by dropping internal `MonochromaticAB`: if every rule LHS avoids `a` in its left outer `{a, b}`-block and avoids `b` in its right outer `{a, b}`-block (`BoundaryPolarizedAB`), and every rule $r \in R$ has a canonical representative $r' \in R$ with $r'.\mathrm{lhs} = \mathrm{sortAB}(r.\mathrm{lhs})$ and $r.\mathrm{rhs} \equiv_C r'.\mathrm{rhs}$, then $R \cup C$ preserves confluence and `UniqueNormalFormsModC`. Concrete witness `R_sym = [cabd → ab, cbad → ba]` (`cClosed_nonmono_example`) violates `MonochromaticAB` yet satisfies `CClosedPolarizedAB`.
- **Five-Way Sharpness (`sharpness_drop_*`)**:
  - `sharpness_drop_anchored` (`R0 = [aa → d, ad → d, da → d, dd → d]`): drops `¬ AllAB` (zero `b`, satisfies `MonochromaticAB`, diverges on `baa → bd` vs `db`).
  - `sharpness_drop_boundary_no_a` (`R1 = [xb → y1, bz → y2, y1 z → u, x y2 → u]`): drops `BoundaryIsolated` completely (zero `a`, diverges on `xbaz → y1 a z` vs `x a y2`).
  - `sharpness_drop_right_boundary` (`R2 = [ca → d, cb → e]`): drops only right boundary isolation.
  - `sharpness_drop_left_boundary` (`R2' = [ac → d, bc → e]`): drops only left boundary isolation.
  - `sharpness_drop_monochromatic` (`R3 = [cabd → e, cbad → f]`): satisfies full `BoundaryIsolated`, drops only `MonochromaticAB`.
- **Decidable Safe-Unanchored Bridge-Free Subclass (`bridge_free_safe_unanchored_bounded_counterexample`, `bridge_free_bounded_counterexample`)**:
  Generalizes `outer_left_extract` and the bounded counterexample theorem from `AnchoredRules` to `SafeUnanchoredRules` (`AllAB a b r.lhs → AllAB a b r.rhs`, accommodating pure commutative-submonoid rules over `{a, b}`): for any strictly length-reducing, `SafeUnanchoredRules`, `BridgeFree` SRS $R$ with $a \neq b$, non-confluence modulo $C$ witnesses a non-joinable modulo-$C$ peak $(w_1, w_2, u, v)$ with $|w_1| \le 2L^2 + 5L$ ($L = \mathrm{maxLhsLen}(R)$), making confluence modulo $C$ and `UniqueNormalFormsModC` decidable for all safe-unanchored (and anchored, via `bridge_free_bounded_counterexample`) bridge-free strictly length-reducing SRSs.

### 3. Open Problem 42(1) — Zero-Import 2-Counter Minsky Reduction (`Section 4`)
For any 2-counter Minsky machine $M$ (`CounterMachine n`), `buildSRS M` encodes machine configurations as $2^x 3^y 5^t$ in unary between boundary markers `L` and `R1, R2`, guarded by trigger rules `L1 L2 a → L (head R chk)` and `a R1 R2 → Z` and a lookahead pre-check sweep `chk` ($D = 30$) ensuring divisibility by $5^2$ and coprimality to $2, 3$ from `(M.init, 0, 0)`:
- `buildSRS_strictlyLengthReducing` & `buildSRS_anchored` — every rule is strictly length-reducing and contains a non-`{a, b}` symbol; among non-sink rules, only `{trig1Rule, trig2Rule}` form a single `a`-bridge.
- `buildSRS_confluent`: `buildSRS M` alone is always confluent.
- **`open_problem_42_part1`**, `buildSRS_comm_confluence_iff_not_halts`, `buildSRS_unModC_iff_not_halts`: proves the complete equivalence with `¬ Halts M`.
- Concrete 1-state witnesses: `haltingMachine_not_confluent` and `loopingMachine_confluent`.

---

## Theorem & Definition Index (`ARXC30100Problem18.lean`)

| Declaration | Role |
|---|---|
| `Step`, `Steps`, `Conv`, `Confluent`, `UniqueNormalFormsModC`, `ConfluentModC` | Abstract SRS & modulo-$C$ notions |
| `confluence_equivalences`, `newman_length_reducing`, `modulo_newman_length_reducing` | 4-way equivalence & modulo Newman's lemma |
| `BlockEquiv`, `equivC_iff_blockEquiv`, `equivC_mem_nonAB` | Canonical block equivalence modulo $\{ab \leftrightarrow ba\}$ |
| `MonochromaticAB`, `BoundaryIsolated`, `syntactic_preservation` | Two-sided isolation syntactic preservation theorem |
| `PolarizedAB`, `sortABBlock`, `sortAB`, `sortAB_append_polarized`, `polarized_preservation` | General polarized preservation covering all 7 valid profiles |
| `BoundaryPolarizedAB`, `CClosedPolarizedAB`, `cClosed_polarized_preservation`, `R_sym`, `cClosed_nonmono_example` | $C$-closed non-monochromatic extension & witness |
| `sharpness_drop_anchored`, `_boundary_no_a`, `_right_boundary`, `_left_boundary`, `_monochromatic` | 5 counterexamples proving sharpness of every syntactic condition |
| `MatchesProfile`, `ProfilePreserves`, `syntactic_profile_dichotomy` | Complete 16-profile if-and-only-if dichotomy (7 preserving vs 9 failing) |
| `HasBridge`, `BridgeFree`, `AnchoredRules`, `SafeUnanchoredRules`, `bridge_free_safe_unanchored_bounded_counterexample`, `bridge_free_bounded_counterexample` | Safe-unanchored bounded peak theorem ($|w_1| \le 2L^2 + 5L$) & decidability |
| `CounterMachine`, `Halts`, `buildSRS`, `buildSRS_strictlyLengthReducing`, `buildSRS_anchored`, `buildSRS_confluent` | 2-counter Minsky SRS reduction & base invariants |
| `buildSRS_not_confluent_of_halts`, `buildSRS_comm_confluent_of_not_halts` | Soundness & completeness of Minsky reduction |
| `buildSRS_comm_confluence_iff_not_halts`, `buildSRS_unModC_iff_not_halts`, `open_problem_42_part1` | Main & bundled Problem 18(1) equivalence theorems |
| `haltingMachine_not_confluent`, `loopingMachine_confluent` | Concrete 1-state halting & looping witnesses |

---

## Verification & Reproduction

All checks pass against `leanprover/lean4:v4.36.0` (7,502 lines, 0 external imports, 0 `sorry`):
- `python3 tools/lean_check.py ARXC30100Problem18.lean` -> `[PASS]`, `axiom audit passed on 1373 declarations: only propext, Classical.choice, Quot.sound`.
- `python3 verify_adversarial_traces.py --output trace_report.json` -> exit `0`, `all_criteria_passed: True` (`5` sharpness counterexamples, `3` polarized preservation witnesses, non-monochromatic `CClosedPolarizedAB` witness `R_sym`, all `16` boolean boundary profiles verified as `7` preserving / `9` refuted, safe-unanchored & anchored $2L^2+5L$ bridge-free peak checks, `4` Minsky machines, `32` `.chk` adversarial rejections).
