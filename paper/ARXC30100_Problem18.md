# ARXC-30100 — Open Problem 42 (Section 5.13, Problem 18(1) & 18(2)): Confluence and Uniqueness of Normal Forms Modulo a Single Commutation Rule

- **Problem ID**: `ARXC-30100`
- **Source**: Assaf Kfoury, *"String Rewriting Systems: Brief Introduction and Sample of Open Problems"*, [`arXiv:2608.19397v2`](https://arxiv.org/abs/2608.19397) (2026), Section 5.13, Open Problem 42 (Problem 18(1) & 18(2)).
- **Background & Attribution**:
  - Paliath Narendran & Friedrich Otto (1988), *"Preperfectness is undecidable for Thue systems containing only length-reducing rules and a single commutation rule"*, *Information Processing Letters* 29(3):125–130.
  - Marvin L. Minsky (1961), *"Recursive Unsolvability of Post's Problem of 'Tag' and Other Topics in Theory of Turing Machines"*, *Annals of Mathematics* 74(3):437–455.
  - Merged **PR #1347** (`k-sandhu`, merged `2026-11-30T17:08:38Z`) formalized **Part (1)** using a Turing-machine reduction in Lean 4 + Mathlib (`ConfluenceCommutationUndecidable.lean`).
  - **What this contribution adds**:
    1. **Complete formal resolution of Open Problem 42, Part (2)** (which remained open): exact syntactic sufficient conditions preserving uniqueness of normal forms modulo $C = \{ab \leftrightarrow ba\}$, four mechanized sharpness counterexamples proving every syntactic hypothesis is necessary, and a bounded-counterexample decidability theorem (`2L^2 + 5L` peak bound) for anchored bridge-free strictly length-reducing SRSs.
    2. **Independent pure Lean 4.36.0 core (zero-import) formalization of Part (1)** via a 2-counter Minsky machine reduction (`buildSRS`), proving `Confluent (buildSRS M ++ commRules Sym.a Sym.b) ↔ ¬ Halts M` and `UniqueNormalFormsModC (buildSRS M) Sym.a Sym.b ↔ ¬ Halts M`, together with concrete 1-state halting and looping instances.

---

## Summary of Main Results

### 1. Abstract Rewriting & Equivalence Theorem (`Section 1`)
For any finite SRS $R$ satisfying `StrictlyLengthReducing R` and commutation pair $C = \{ab \leftrightarrow ba\}$:
- **`confluence_equivalences`** (`ARXC30100Problem18.lean:310`): proves the four-way equivalence
  $$\text{Confluent}(R \cup C) \iff \text{ChurchRosser}(R \cup C) \iff \text{ConfluentModC}(R, C) \iff \text{UniqueNormalFormsModC}(R, C).$$
- **`modulo_newman_length_reducing`** (`ARXC30100Problem18.lean:400`): modulo Newman's lemma reducing confluence of $R \cup C$ to joinability of modulo-$C$ critical peaks $(w_1, w_2, u, v)$ with $u \leftarrow_R w_1 \equiv_C w_2 \to_R v$.
- **`equivC_iff_blockEquiv`** (`ARXC30100Problem18.lean:732`): block decomposition characterization showing $u \equiv_C v$ iff their sequences of non-$\{a,b\}$ separators match identically and each corresponding $\{a,b\}$-block preserves exact $a$- and $b$-multiplicities.

### 2. Open Problem 42(2) — Syntactic Characterization, Sharpness & Bridge-Free Decidability (`Section 3`)
- **Syntactic Preservation (`syntactic_preservation`, line 950)**:
  If $R$ is strictly length-reducing, confluent, and every rule LHS `r.lhs` satisfies both:
  1. `BoundaryIsolated a b r.lhs` (neither first nor last symbol of `r.lhs` is `a` or `b`), and
  2. `MonochromaticAB a b r.lhs` (no adjacent `[a, b]` or `[b, a]` factor occurs inside `r.lhs`),
  then introducing $C = \{ab \leftrightarrow ba\}$ preserves `UniqueNormalFormsModC R a b` and `Confluent (R ++ commRules a b)`.
- **Exact Four-Way Sharpness (`lines 1167–1402`)**:
  Dropping any single component breaks `UniqueNormalFormsModC` even for strictly length-reducing confluent 2-rule SRSs:
  - `sharpness_drop_boundary_no_a` (`R1 = [xb → y1, bz → y2, y1 z → u, x y2 → u]`, line 1167): drops `BoundaryIsolated` completely (`a` does not appear in `R1`).
  - `sharpness_drop_right_boundary` (`R2 = [ca → d, cb → e]`, line 1253): drops only right boundary isolation.
  - `sharpness_drop_left_boundary` (`R2' = [ac → d, bc → e]`, line 1293): drops only left boundary isolation.
  - `sharpness_drop_monochromatic` (`R3 = [cabd → e, cbad → f]`, line 1364): satisfies full `BoundaryIsolated`, drops only `MonochromaticAB`.
- **The `AnchoredRules` Finding & Decidable Bridge-Free Subclass**:
  We formalized `HasBridge R a b` (line 1409) and `BridgeFree R a b := ¬ HasBridge R a b` (line 1415).
  Requiring **`AnchoredRules R a b`** (`∀ r ∈ R, ¬ AllAB a b r.lhs`, line 1838) prevents all-`{a, b}` unanchored rules from pulling unboundedly many outer `{a, b}` letters, yielding:
  - **`bridge_free_bounded_counterexample`** (`ARXC30100Problem18.lean:1909`): For any strictly length-reducing, `AnchoredRules`, `BridgeFree` SRS $R$ with $a \neq b$, if $R \cup C$ is non-confluent then there exists a non-joinable modulo-$C$ peak $(w_1, w_2, u, v)$ with
    $$|w_1| \le 2 L^2 + 5 L \quad (L = \text{maxLhsLen}(R)).$$
  Because only finitely many words have length $\le 2L^2 + 5L$, confluence modulo $C$ (and hence `UniqueNormalFormsModC`) is decidable for all anchored, bridge-free, strictly length-reducing SRSs.

### 3. Open Problem 42(1) — Pure Lean 4 Core Undecidability Reduction (`Section 4`)
For any 2-counter Minsky machine $M$ (`CounterMachine n`), `buildSRS M` (line 2950) encodes machine configurations as $2^x 3^y 5^t$ in unary between boundary markers `L` and `R1, R2`, guarded by trigger rules `L1 L2 a → L (head R chk)` and `a R1 R2 → Z` and a lookahead pre-check sweep `chk` ($D = 30$) ensuring divisibility by $5^2$ and coprimality to $2, 3$ from `(M.init, 0, 0)`:
- `buildSRS_strictlyLengthReducing` (line 3124) & `buildSRS_anchored` (line 3158) — every rule is strictly length-reducing and contains a non-`{a, b}` symbol; among non-sink rules, only `{trig1Rule, trig2Rule}` form a single `a`-bridge.
- `buildSRS_confluent` (line 3834): `buildSRS M` alone is always confluent.
- `buildSRS_not_confluent_of_halts` (line 4731) & `buildSRS_comm_confluent_of_not_halts` (line 6066).
- **`buildSRS_comm_confluence_iff_not_halts`** (line 6113) & **`buildSRS_unModC_iff_not_halts`** (line 6122):
  $$\text{Confluent}(\text{buildSRS } M \cup C) \iff \text{UniqueNormalFormsModC}(\text{buildSRS } M, C) \iff \neg \text{Halts}(M).$$
- Concrete 1-state witnesses: `haltingMachine_not_confluent` (line 6135) and `loopingMachine_confluent` (line 6159).

---

## Theorem & Definition Index (`ARXC30100Problem18.lean`)

| Declaration | Line | Role |
|---|---:|---|
| `Step`, `Steps`, `Conv`, `Confluent`, `UniqueNormalFormsModC`, `ConfluentModC` | 38–92 | Abstract SRS & modulo-$C$ notions |
| `confluence_equivalences` | 310 | 4-way equivalence for strictly length-reducing $R$ |
| `newman_length_reducing`, `modulo_newman_length_reducing` | 357, 400 | Newman's lemma & modulo peak reduction |
| `BlockEquiv`, `equivC_iff_blockEquiv`, `equivC_mem_nonAB` | 502, 732, 756 | Canonical block equivalence modulo $\{ab \leftrightarrow ba\}$ |
| `MonochromaticAB`, `BoundaryIsolated`, `syntactic_preservation` | 797, 801, 950 | Problem 18(2) syntactic preservation theorem |
| `sharpness_drop_boundary_no_a`, `_right_boundary`, `_left_boundary`, `_monochromatic` | 1167–1364 | 4 counterexamples proving hypothesis necessity |
| `HasBridge`, `BridgeFree`, `AnchoredRules`, `bridge_free_bounded_counterexample` | 1409–1909 | Bounded peak theorem ($|w_1| \le 2L^2 + 5L$) & decidability |
| `CounterMachine`, `Halts`, `buildSRS`, `InBuildSRS` | 2735, 2779, 2950, 2974 | 2-counter Minsky SRS reduction |
| `buildSRS_strictlyLengthReducing`, `buildSRS_anchored`, `buildSRS_confluent` | 3124, 3158, 3834 | Length reduction, anchoring, and base confluence |
| `buildSRS_not_confluent_of_halts` | 4731 | Soundness of Minsky reduction |
| `overlap_same_rule`, `buildSRS_comm_confluent_of_not_halts` | 5407, 6066 | Completeness via separator & overlap analysis |
| `buildSRS_comm_confluence_iff_not_halts`, `buildSRS_unModC_iff_not_halts` | 6113, 6122 | Main Problem 18(1) equivalence theorems |
| `haltingMachine_not_confluent`, `loopingMachine_confluent` | 6135, 6159 | Concrete 1-state halting & looping witnesses |

---

## Executable Adversarial Trace Verification (`verify_adversarial_traces.py`)

Running `python3 verify_adversarial_traces.py --output trace_report.json` deterministically verifies all four criteria (`all_criteria_passed: true`, saved in [`../trace_report.json`](../trace_report.json)):
1. **Part (2) sharpness & bridge-free peak bound**: verifies `R1`, `R2`, `R2'`, `R3`, positive `BoundaryIsolated + MonochromaticAB` witness, `2L^2 + 5L` peak bound, and unanchored `AllAB` motivation.
2. **Minsky structural invariants**: verifies length reduction, `AnchoredRules`, exact single `a`-bridge, and non-`C` confluence across `haltingMachine`, `loopingMachine`, 7-state `allOpsHaltingMachine`, and `trickyLooping`.
3. **Unary & sweep-level adversarial traces**: verifies 1-state halting divergence, `0 <= v <= 400` looping collapse to `[Z]`, all 6 Minsky instruction transitions + spectator `m=7`, low-exponent `[Z]` rejection, 7-state all-ops trace, and 32 tricky `.chk` rejections.
4. **Attribution & scope**: records full citations (`arXiv:2608.19397v2`, Narendran & Otto 1988, Minsky 1961, PR #1347, PR #2781) and audited theorem coverage (`1,278` Lean declarations, standard axioms `[propext, Classical.choice, Quot.sound]` only).
