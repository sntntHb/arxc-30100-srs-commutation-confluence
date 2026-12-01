/-!
# ARXC-30100: Open Problem 42 (Problem 18) — Confluence of Strictly Length-Reducing SRSs with a Single Commutation Rule

Pure Lean 4.36.0 core formalization (zero imports, zero `sorry`/`admit`/`axiom`/`native_decide`,
standard axioms `propext`, `Classical.choice`, `Quot.sound` only).

References:
- Assaf Kfoury, "String Rewriting Systems: Brief Introduction and Sample of Open Problems",
  arXiv:2608.19397v2 (2026), Section 5.13, Open Problem 42 (Problem 18(1) & 18(2)).
- Paliath Narendran and Friedrich Otto, "Preperfectness is undecidable for Thue systems
  containing only length-reducing rules and a single commutation rule",
  Information Processing Letters 29(3):125–130 (1988).
- Marvin L. Minsky, "Recursive Unsolvability of Post's Problem of 'Tag' and Other Topics in
  Theory of Turing Machines", Annals of Mathematics 74(3):437–455 (1961).
- Prior PR #1347 (`k-sandhu`) formalized Part (1) via a Turing-machine reduction in Lean 4 + Mathlib;
  the present work resolves Part (2) completely and gives an independent pure-core proof of Part (1)
  with a single `a`-bridge pair demonstrating exact tightness of the bridge-free boundary.
-/

namespace ARXC30100P18

/-! ## Section 1: Abstract String Rewriting & Equivalence Theorem -/

section AbstractSRS

variable {α : Type}

/-- A string rewriting rule `lhs → rhs`. -/
structure Rule (α : Type) where
  lhs : List α
  rhs : List α
  deriving DecidableEq, Repr

/-- A finite string rewriting system (SRS) is a list of rules. -/
abbrev SRS (α : Type) := List (Rule α)

/-- Single rewrite step `u →_R v`. -/
inductive Step (R : SRS α) : List α → List α → Prop where
  | mk (p s : List α) (r : Rule α) (hr : r ∈ R) :
      Step R (p ++ r.lhs ++ s) (p ++ r.rhs ++ s)

/-- Reflexive-transitive closure `u →*_R v`. -/
inductive Steps (R : SRS α) : List α → List α → Prop where
  | refl (w : List α) : Steps R w w
  | tail {u v w : List α} : Steps R u v → Step R v w → Steps R u w

/-- Reflexive-symmetric-transitive closure `u ↔*_R v`. -/
inductive Conv (R : SRS α) : List α → List α → Prop where
  | refl (w : List α) : Conv R w w
  | step {u v : List α} : Step R u v → Conv R u v
  | symm {u v : List α} : Conv R u v → Conv R v u
  | trans {u v w : List α} : Conv R u v → Conv R v w → Conv R u w

/-- Joinability `u ↓_R v`. -/
def Joinable (R : SRS α) (u v : List α) : Prop :=
  ∃ w, Steps R u w ∧ Steps R v w

/-- Confluence. -/
def Confluent (R : SRS α) : Prop :=
  ∀ w u v, Steps R w u → Steps R w v → Joinable R u v

/-- Church-Rosser property. -/
def ChurchRosser (R : SRS α) : Prop :=
  ∀ u v, Conv R u v → Joinable R u v

/-- Local confluence. -/
def LocallyConfluent (R : SRS α) : Prop :=
  ∀ w u v, Step R w u → Step R w v → Joinable R u v

/-- Strict length-reduction. -/
def StrictlyLengthReducing (R : SRS α) : Prop :=
  ∀ r ∈ R, r.rhs.length < r.lhs.length

/-- Symmetric single commutation rule `ab ↔ ba`. -/
def commRules (a b : α) : SRS α :=
  [{ lhs := [a, b], rhs := [b, a] }, { lhs := [b, a], rhs := [a, b] }]

/-- Congruence induced by `ab ↔ ba`. -/
def EquivC (a b : α) (u v : List α) : Prop :=
  Steps (commRules a b) u v

/-- A word is irreducible modulo `C` if no `C`-equivalent word admits an `R`-step. -/
def IrreducibleModC (R : SRS α) (a b : α) (u : List α) : Prop :=
  ∀ u', EquivC a b u u' → ¬ ∃ v, Step R u' v

/-- Uniqueness of normal forms modulo `C`. -/
def UniqueNormalFormsModC (R : SRS α) (a b : α) : Prop :=
  ∀ u v, IrreducibleModC R a b u → IrreducibleModC R a b v →
    Conv (R ++ commRules a b) u v → EquivC a b u v

/-- Confluence modulo `C`. -/
def ConfluentModC (R : SRS α) (a b : α) : Prop :=
  ∀ w u v, Steps (R ++ commRules a b) w u → Steps (R ++ commRules a b) w v →
    ∃ x y, Steps (R ++ commRules a b) u x ∧ Steps (R ++ commRules a b) v y ∧ EquivC a b x y

/-! ### Basic closure and monotonicity lemmas -/

theorem steps_head {R : SRS α} {u v w : List α} (h1 : Step R u v) (h2 : Steps R v w) :
    Steps R u w := by
  induction h2 with
  | refl => exact Steps.tail (Steps.refl u) h1
  | tail _ hstep ih => exact Steps.tail ih hstep

theorem steps_trans {R : SRS α} {u v w : List α} (h1 : Steps R u v) (h2 : Steps R v w) :
    Steps R u w := by
  induction h2 with
  | refl => exact h1
  | tail _ hstep ih => exact Steps.tail ih hstep

theorem step_mono {R₁ R₂ : SRS α} (hsub : ∀ r ∈ R₁, r ∈ R₂) {u v : List α}
    (h : Step R₁ u v) : Step R₂ u v := by
  cases h with
  | mk p s r hr => exact Step.mk p s r (hsub r hr)

theorem steps_mono {R₁ R₂ : SRS α} (hsub : ∀ r ∈ R₁, r ∈ R₂) {u v : List α}
    (h : Steps R₁ u v) : Steps R₂ u v := by
  induction h with
  | refl => exact Steps.refl _
  | tail _ hs ih => exact Steps.tail ih (step_mono hsub hs)

theorem step_append_left {R : SRS α} (p : List α) {u v : List α} (h : Step R u v) :
    Step R (p ++ u) (p ++ v) := by
  cases h with
  | mk p' s' r hr =>
    have h1 : p ++ (p' ++ r.lhs ++ s') = (p ++ p') ++ r.lhs ++ s' := by
      simp [List.append_assoc]
    have h2 : p ++ (p' ++ r.rhs ++ s') = (p ++ p') ++ r.rhs ++ s' := by
      simp [List.append_assoc]
    rw [h1, h2]
    exact Step.mk (p ++ p') s' r hr

theorem step_append_right {R : SRS α} (s : List α) {u v : List α} (h : Step R u v) :
    Step R (u ++ s) (v ++ s) := by
  cases h with
  | mk p' s' r hr =>
    have h1 : (p' ++ r.lhs ++ s') ++ s = p' ++ r.lhs ++ (s' ++ s) := by
      simp [List.append_assoc]
    have h2 : (p' ++ r.rhs ++ s') ++ s = p' ++ r.rhs ++ (s' ++ s) := by
      simp [List.append_assoc]
    rw [h1, h2]
    exact Step.mk p' (s' ++ s) r hr

theorem steps_append_left {R : SRS α} (p : List α) {u v : List α} (h : Steps R u v) :
    Steps R (p ++ u) (p ++ v) := by
  induction h with
  | refl => exact Steps.refl _
  | tail _ hs ih => exact Steps.tail ih (step_append_left p hs)

theorem steps_append_right {R : SRS α} (s : List α) {u v : List α} (h : Steps R u v) :
    Steps R (u ++ s) (v ++ s) := by
  induction h with
  | refl => exact Steps.refl _
  | tail _ hs ih => exact Steps.tail ih (step_append_right s hs)

theorem steps_append {R : SRS α} {u₁ v₁ u₂ v₂ : List α}
    (h1 : Steps R u₁ v₁) (h2 : Steps R u₂ v₂) : Steps R (u₁ ++ u₂) (v₁ ++ v₂) :=
  steps_trans (steps_append_right u₂ h1) (steps_append_left v₁ h2)

theorem steps_to_conv {R : SRS α} {u v : List α} (h : Steps R u v) : Conv R u v := by
  induction h with
  | refl => exact Conv.refl _
  | tail _ hs ih => exact Conv.trans ih (Conv.step hs)

theorem step_comm_symm {a b : α} {u v : List α} (h : Step (commRules a b) u v) :
    Step (commRules a b) v u := by
  cases h with
  | mk p s r hr =>
    simp [commRules] at hr
    rcases hr with rfl | rfl
    · exact Step.mk p s { lhs := [b, a], rhs := [a, b] } (by simp [commRules])
    · exact Step.mk p s { lhs := [a, b], rhs := [b, a] } (by simp [commRules])

theorem equivC_refl (a b : α) (u : List α) : EquivC a b u u :=
  Steps.refl u

theorem equivC_symm {a b : α} {u v : List α} (h : EquivC a b u v) : EquivC a b v u := by
  induction h with
  | refl => exact Steps.refl _
  | tail _ hs ih => exact steps_head (step_comm_symm hs) ih

theorem equivC_trans {a b : α} {u v w : List α} (h1 : EquivC a b u v) (h2 : EquivC a b v w) :
    EquivC a b u w :=
  steps_trans h1 h2

theorem equivC_length {a b : α} {u v : List α} (h : EquivC a b u v) : u.length = v.length := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    cases hs with
    | mk p s r hr =>
      simp [commRules] at hr
      rcases hr with rfl | rfl <;> simp at ih ⊢ <;> omega

theorem equivC_append_left {a b : α} (p : List α) {u v : List α} (h : EquivC a b u v) :
    EquivC a b (p ++ u) (p ++ v) :=
  steps_append_left p h

theorem equivC_append_right {a b : α} (s : List α) {u v : List α} (h : EquivC a b u v) :
    EquivC a b (u ++ s) (v ++ s) :=
  steps_append_right s h

theorem equivC_append {a b : α} {u₁ v₁ u₂ v₂ : List α}
    (h1 : EquivC a b u₁ v₁) (h2 : EquivC a b u₂ v₂) : EquivC a b (u₁ ++ u₂) (v₁ ++ v₂) :=
  steps_append h1 h2

theorem equivC_to_stepsR' {R : SRS α} {a b : α} {u v : List α} (h : EquivC a b u v) :
    Steps (R ++ commRules a b) u v :=
  steps_mono (fun _ hr => List.mem_append_right R hr) h

theorem stepsR_to_stepsR' {R : SRS α} {a b : α} {u v : List α} (h : Steps R u v) :
    Steps (R ++ commRules a b) u v :=
  steps_mono (fun _ hr => List.mem_append_left (commRules a b) hr) h

theorem step_len_lt {R : SRS α} (hSLR : StrictlyLengthReducing R) {u v : List α}
    (h : Step R u v) : v.length < u.length := by
  cases h with
  | mk p s r hr =>
    have hlt := hSLR r hr
    simp only [List.length_append]
    omega

theorem stepR'_len_le {R : SRS α} {a b : α} (hSLR : StrictlyLengthReducing R) {u v : List α}
    (h : Step (R ++ commRules a b) u v) : v.length ≤ u.length := by
  cases h with
  | mk p s r hr =>
    rw [List.mem_append] at hr
    rcases hr with hr | hr
    · have hlt := hSLR r hr
      simp only [List.length_append]
      omega
    · simp [commRules] at hr
      rcases hr with rfl | rfl <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega

theorem stepsR'_len_le {R : SRS α} {a b : α} (hSLR : StrictlyLengthReducing R) {u v : List α}
    (h : Steps (R ++ commRules a b) u v) : v.length ≤ u.length := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ hs ih => exact Nat.le_trans (stepR'_len_le hSLR hs) ih

theorem stepR'_cases {R : SRS α} {a b : α} {u v : List α} (h : Step (R ++ commRules a b) u v) :
    Step R u v ∨ Step (commRules a b) u v := by
  cases h with
  | mk p s r hr =>
    rw [List.mem_append] at hr
    rcases hr with hr | hr
    · exact Or.inl (Step.mk p s r hr)
    · exact Or.inr (Step.mk p s r hr)

theorem stepR'_len_eq_comm {R : SRS α} {a b : α} (hSLR : StrictlyLengthReducing R) {u v : List α}
    (h : Step (R ++ commRules a b) u v) (hlen : u.length = v.length) :
    Step (commRules a b) u v := by
  rcases stepR'_cases h with hR | hC
  · have hlt := step_len_lt hSLR hR
    omega
  · exact hC

theorem stepsR'_len_eq_equivC {R : SRS α} {a b : α} (hSLR : StrictlyLengthReducing R)
    {u v : List α} (h : Steps (R ++ commRules a b) u v) (hlen : u.length = v.length) :
    EquivC a b u v := by
  induction h with
  | refl => exact equivC_refl a b _
  | tail h1 hs ih =>
    rename_i mid w'
    have hle1 := stepsR'_len_le hSLR h1
    have hle2 := stepR'_len_le hSLR hs
    have h1eq : u.length = mid.length := by omega
    have h2eq : mid.length = w'.length := by omega
    exact equivC_trans (ih h1eq) (Steps.tail (Steps.refl _) (stepR'_len_eq_comm hSLR hs h2eq))

theorem irreducibleModC_no_R'_strict {R : SRS α} {a b : α}
    {u v : List α} (hirr : IrreducibleModC R a b u) (h : Steps (R ++ commRules a b) u v) :
    EquivC a b u v := by
  induction h with
  | refl => exact equivC_refl a b _
  | tail _ hs ih =>
    have hC := ih
    rcases stepR'_cases hs with hR | hCstep
    · exfalso; exact hirr _ hC ⟨_, hR⟩
    · exact equivC_trans hC (Steps.tail (Steps.refl _) hCstep)

theorem exists_nf_modC {R : SRS α} (hSLR : StrictlyLengthReducing R) (a b : α) :
    ∀ n (w : List α), w.length ≤ n → ∃ nf, Steps (R ++ commRules a b) w nf ∧ IrreducibleModC R a b nf := by
  intro n
  induction n with
  | zero =>
    intro w hw
    have hlen : w.length = 0 := by omega
    refine ⟨w, Steps.refl w, ?_⟩
    intro u' hC ⟨v, hv⟩
    have hlt := step_len_lt hSLR hv
    have heq := equivC_length hC
    omega
  | succ n ih =>
    intro w hw
    by_cases hred : ∃ u' v, EquivC a b w u' ∧ Step R u' v
    · rcases hred with ⟨u', v, hC, hR⟩
      have hlen1 := equivC_length hC
      have hlt := step_len_lt hSLR hR
      have hvle : v.length ≤ n := by omega
      rcases ih v hvle with ⟨nf, hvnf, hirr⟩
      refine ⟨nf, ?_, hirr⟩
      have h1 : Steps (R ++ commRules a b) w u' := equivC_to_stepsR' hC
      have h2 : Steps (R ++ commRules a b) u' v := stepsR_to_stepsR' (Steps.tail (Steps.refl u') hR)
      exact steps_trans h1 (steps_trans h2 hvnf)
    · refine ⟨w, Steps.refl w, ?_⟩
      intro u' hC ⟨v, hv⟩
      exact hred ⟨u', v, hC, hv⟩

/-- Four-way equivalence of confluence notions for `R ++ commRules a b` when `R` is strictly length-reducing. -/
theorem confluence_equivalences {R : SRS α} (hSLR : StrictlyLengthReducing R) (a b : α) :
    (Confluent (R ++ commRules a b) ↔ ChurchRosser (R ++ commRules a b)) ∧
    (Confluent (R ++ commRules a b) ↔ ConfluentModC R a b) ∧
    (Confluent (R ++ commRules a b) ↔ UniqueNormalFormsModC R a b) := by
  have hCR : Confluent (R ++ commRules a b) ↔ ChurchRosser (R ++ commRules a b) := by
    constructor
    · intro hConf u v hconv
      induction hconv with
      | refl => exact ⟨_, Steps.refl _, Steps.refl _⟩
      | step hs => exact ⟨_, Steps.tail (Steps.refl _) hs, Steps.refl _⟩
      | symm _ ih =>
        rcases ih with ⟨w, h1, h2⟩
        exact ⟨w, h2, h1⟩
      | trans _ _ ih1 ih2 =>
        rcases ih1 with ⟨w1, h1, h2⟩
        rcases ih2 with ⟨w2, h3, h4⟩
        rcases hConf _ w1 w2 h2 h3 with ⟨w3, h5, h6⟩
        exact ⟨w3, steps_trans h1 h5, steps_trans h4 h6⟩
    · intro hCR w u v hu hv
      exact hCR u v (Conv.trans (Conv.symm (steps_to_conv hu)) (steps_to_conv hv))
  have hModC : Confluent (R ++ commRules a b) ↔ ConfluentModC R a b := by
    constructor
    · intro hConf w u v hu hv
      rcases hConf w u v hu hv with ⟨x, hx1, hx2⟩
      exact ⟨x, x, hx1, hx2, equivC_refl a b x⟩
    · intro hMod w u v hu hv
      rcases hMod w u v hu hv with ⟨x, y, hux, hvy, hxy⟩
      exact ⟨y, steps_trans hux (equivC_to_stepsR' hxy), hvy⟩
  have hUN : Confluent (R ++ commRules a b) ↔ UniqueNormalFormsModC R a b := by
    constructor
    · intro hConf u v hu hv hconv
      rcases hCR.mp hConf u v hconv with ⟨w, huw, hvw⟩
      have h1 := irreducibleModC_no_R'_strict hu huw
      have h2 := irreducibleModC_no_R'_strict hv hvw
      exact equivC_trans h1 (equivC_symm h2)
    · intro hUN w u v hu hv
      rcases exists_nf_modC hSLR a b u.length u (Nat.le_refl _) with ⟨nfu, hunfu, hirru⟩
      rcases exists_nf_modC hSLR a b v.length v (Nat.le_refl _) with ⟨nfv, hvnfv, hirrv⟩
      have hconv : Conv (R ++ commRules a b) nfu nfv := by
        have h1 : Conv (R ++ commRules a b) w nfu := steps_to_conv (steps_trans hu hunfu)
        have h2 : Conv (R ++ commRules a b) w nfv := steps_to_conv (steps_trans hv hvnfv)
        exact Conv.trans (Conv.symm h1) h2
      have hC := hUN nfu nfv hirru hirrv hconv
      exact ⟨nfv, steps_trans hunfu (equivC_to_stepsR' hC), hvnfv⟩
  exact ⟨hCR, hModC, hUN⟩

/-- Newman's Lemma for strictly length-reducing SRSs. -/
theorem newman_length_reducing {R : SRS α} (hSLR : StrictlyLengthReducing R)
    (hLC : LocallyConfluent R) : Confluent R := by
  have splitFirst : ∀ {x y : List α}, Steps R x y → x = y ∨ ∃ z, Step R x z ∧ Steps R z y := by
    intro x y hxy
    induction hxy with
    | refl => exact Or.inl rfl
    | tail _ hs ihxy =>
      rcases ihxy with rfl | ⟨z, hxz, hzy⟩
      · exact Or.inr ⟨_, hs, Steps.refl _⟩
      · exact Or.inr ⟨z, hxz, Steps.tail hzy hs⟩
  have hstrong : ∀ n (w u v : List α), w.length ≤ n → Steps R w u → Steps R w v → Joinable R u v := by
    intro n
    induction n with
    | zero =>
      intro w u v hw hu _
      rcases splitFirst hu with rfl | ⟨z, hz, _⟩
      · exact ⟨v, ‹_›, Steps.refl v⟩
      · have hlt := step_len_lt hSLR hz; omega
    | succ n ih =>
      intro w u v hw hu hv
      rcases splitFirst hu with rfl | ⟨u1, hwu1, hu1u⟩
      · exact ⟨v, hv, Steps.refl v⟩
      · rcases splitFirst hv with rfl | ⟨v1, hwv1, hv1v⟩
        · exact ⟨u, Steps.refl u, steps_head hwu1 hu1u⟩
        · rcases hLC w u1 v1 hwu1 hwv1 with ⟨z, hu1z, hv1z⟩
          have hu1len : u1.length ≤ n := by have hlt := step_len_lt hSLR hwu1; omega
          have hv1len : v1.length ≤ n := by have hlt := step_len_lt hSLR hwv1; omega
          rcases ih u1 u z hu1len hu1u hu1z with ⟨x, hux, hzx⟩
          rcases ih v1 z v hv1len hv1z hv1v with ⟨y, hzy, hvy⟩
          have hzlen : z.length ≤ n := by
            have hle : ∀ {a b : List α}, Steps R a b → b.length ≤ a.length := by
              intro a b hab
              induction hab with
              | refl => exact Nat.le_refl _
              | tail _ hs ihz => exact Nat.le_trans (Nat.le_of_lt (step_len_lt hSLR hs)) ihz
            have := hle hu1z
            omega
          rcases ih z x y hzlen hzx hzy with ⟨m, hxm, hym⟩
          exact ⟨m, steps_trans hux hxm, steps_trans hvy hym⟩
  intro w u v hu hv
  exact hstrong w.length w u v (Nat.le_refl _) hu hv

/-- Modulo Newman's Lemma for `R ++ commRules a b` when `R` is strictly length-reducing. -/
theorem modulo_newman_length_reducing {R : SRS α} (hSLR : StrictlyLengthReducing R) (a b : α)
    (hPeaks : ∀ w1 w2 u v, Step R w1 u → EquivC a b w1 w2 → Step R w2 v →
      Joinable (R ++ commRules a b) u v) :
    Confluent (R ++ commRules a b) := by
  have splitR : ∀ {x y : List α}, Steps (R ++ commRules a b) x y →
      EquivC a b x y ∨ ∃ z1 z2, EquivC a b x z1 ∧ Step R z1 z2 ∧ Steps (R ++ commRules a b) z2 y := by
    intro x y hxy
    induction hxy with
    | refl => exact Or.inl (equivC_refl a b _)
    | tail _ hs ihxy =>
      rcases ihxy with hCx | ⟨z1, z2, h1, hR, h2⟩
      · rcases stepR'_cases hs with hR | hC
        · exact Or.inr ⟨_, _, hCx, hR, Steps.refl _⟩
        · exact Or.inl (equivC_trans hCx (Steps.tail (Steps.refl _) hC))
      · exact Or.inr ⟨z1, z2, h1, hR, Steps.tail h2 hs⟩
  have hstrong : ∀ n (w1 w2 u v : List α), w1.length ≤ n → EquivC a b w1 w2 →
      Steps (R ++ commRules a b) w1 u → Steps (R ++ commRules a b) w2 v →
      Joinable (R ++ commRules a b) u v := by
    intro n
    induction n with
    | zero =>
      intro w1 w2 u v hw1 hC hu hv
      rcases splitR hu with hCu | ⟨z1, z2, h1, hR, _⟩
      · exact ⟨v, steps_trans (equivC_to_stepsR' (equivC_trans (equivC_symm hCu) hC)) hv, Steps.refl v⟩
      · have heq := equivC_length h1
        have hlt := step_len_lt hSLR hR
        omega
    | succ n ih =>
      intro w1 w2 u v hw1 hC hu hv
      rcases splitR hu with hCu | ⟨u1, u2, hwu1, hu1u2, hu2u⟩
      · exact ⟨v, steps_trans (equivC_to_stepsR' (equivC_trans (equivC_symm hCu) hC)) hv, Steps.refl v⟩
      · rcases splitR hv with hCv | ⟨v1, v2, hwv1, hv1v2, hv2v⟩
        · exact ⟨u, Steps.refl u, steps_trans (equivC_to_stepsR' (equivC_trans (equivC_symm hCv) (equivC_symm hC))) hu⟩
        · have hu1v1 : EquivC a b u1 v1 := equivC_trans (equivC_symm hwu1) (equivC_trans hC hwv1)
          rcases hPeaks u1 v1 u2 v2 hu1u2 hu1v1 hv1v2 with ⟨m, hu2m, hv2m⟩
          have hu2len : u2.length ≤ n := by
            have h1 := equivC_length hwu1
            have h2 := step_len_lt hSLR hu1u2
            omega
          have hv2len : v2.length ≤ n := by
            have h1 := equivC_length hC
            have h2 := equivC_length hwv1
            have h3 := step_len_lt hSLR hv1v2
            omega
          have hmlen : m.length ≤ n := by
            have h1 := stepsR'_len_le hSLR hu2m
            omega
          rcases ih u2 u2 u m hu2len (equivC_refl a b u2) hu2u hu2m with ⟨x, hux, hmx⟩
          rcases ih v2 v2 m v hv2len (equivC_refl a b v2) hv2m hv2v with ⟨y, hmy, hvy⟩
          rcases ih m m x y hmlen (equivC_refl a b m) hmx hmy with ⟨z, hxz, hyz⟩
          exact ⟨z, steps_trans hux hxz, steps_trans hvy hyz⟩
  intro w u v hu hv
  exact hstrong w.length w w u v (Nat.le_refl _) (equivC_refl a b w) hu hv

end AbstractSRS

/-! ## Section 2: Block Decomposition Characterization of `EquivC a b` -/

section BlockDecomp

variable {α : Type} [DecidableEq α]

/-- Pointwise relation on two lists (replacing `List.Forall₂` in pure core). -/
inductive ListRel {β γ : Type} (R : β → γ → Prop) : List β → List γ → Prop where
  | nil : ListRel R [] []
  | cons {x y xs ys} : R x y → ListRel R xs ys → ListRel R (x :: xs) (y :: ys)

theorem listRel_refl_mem {β : Type} {R : β → β → Prop} (l : List β) (hrefl : ∀ x ∈ l, R x x) :
    ListRel R l l := by
  induction l with
  | nil => exact ListRel.nil
  | cons x xs ih =>
    exact ListRel.cons (hrefl x (by simp)) (ih (fun y hy => hrefl y (by simp [hy])))

theorem listRel_length {β γ : Type} {R : β → γ → Prop} {l1 : List β} {l2 : List γ}
    (h : ListRel R l1 l2) : l1.length = l2.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Predicate for `{a, b}` letters. -/
def isAB (a b x : α) : Bool := (x == a) || (x == b)

/-- A word in `{a, b}^*`. -/
def AllAB (a b : α) (w : List α) : Prop := ∀ x ∈ w, x = a ∨ x = b

/-- Two `{a, b}`-words have the same multiset of `a` and `b`. -/
def ABEquiv (a b : α) (x y : List α) : Prop :=
  AllAB a b x ∧ AllAB a b y ∧ x.count a = y.count a ∧ x.count b = y.count b

/-- Canonical block representation: initial `{a, b}`-block plus list of `(non-{a,b} separator, {a, b}-block)`. -/
def splitBlocksAux (a b : α) : List α → List α × List (α × List α)
  | [] => ([], [])
  | x :: xs =>
    let (head, rest) := splitBlocksAux a b xs
    if isAB a b x then (x :: head, rest)
    else ([], (x, head) :: rest)

def reassemble : List α × List (α × List α) → List α
  | (b0, rest) => b0 ++ rest.foldr (fun (c, blk) acc => c :: blk ++ acc) []

/-- Pairwise `{a, b}`-block equivalence with identical non-`{a, b}` separators. -/
def BlockEquiv (a b : α) (w1 w2 : List α) : Prop :=
  let p1 := splitBlocksAux a b w1
  let p2 := splitBlocksAux a b w2
  ABEquiv a b p1.1 p2.1 ∧
  ListRel (fun q1 q2 => q1.1 = q2.1 ∧ ABEquiv a b q1.2 q2.2) p1.2 p2.2

theorem isAB_true_iff {a b x : α} : isAB a b x = true ↔ x = a ∨ x = b := by
  simp [isAB]

theorem isAB_false_iff {a b x : α} : isAB a b x = false ↔ x ≠ a ∧ x ≠ b := by
  simp [isAB]

theorem reassemble_splitBlocksAux (a b : α) (w : List α) :
    reassemble (splitBlocksAux a b w) = w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    simp only [splitBlocksAux]
    cases h : isAB a b x
    · simp only [Bool.false_eq_true, ↓reduceIte, reassemble, List.nil_append, List.foldr_cons]
      simpa [reassemble] using congrArg (x :: ·) ih
    · simp only [↓reduceIte, reassemble, List.cons_append]
      simpa [reassemble] using congrArg (x :: ·) ih

theorem splitBlocksAux_allAB (a b : α) (w : List α) :
    AllAB a b (splitBlocksAux a b w).1 ∧
    ∀ p ∈ (splitBlocksAux a b w).2, isAB a b p.1 = false ∧ AllAB a b p.2 := by
  induction w with
  | nil =>
    simp [splitBlocksAux, AllAB]
  | cons x xs ih =>
    rcases ih with ⟨ih1, ih2⟩
    simp only [splitBlocksAux]
    cases h : isAB a b x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨by intro z hz; simp at hz, ?_⟩
      intro p hp
      simp at hp
      rcases hp with rfl | hp
      · exact ⟨h, ih1⟩
      · exact ih2 p hp
    · simp only [↓reduceIte]
      refine ⟨?_, ih2⟩
      intro z hz
      simp at hz
      rcases hz with rfl | hz
      · exact isAB_true_iff.mp h
      · exact ih1 z hz

theorem splitBlocksAux_append_sep (a b : α) (u : List α) (c : α) (hc : isAB a b c = false)
    (v : List α) :
    splitBlocksAux a b (u ++ c :: v) =
      let bu := splitBlocksAux a b u
      let bv := splitBlocksAux a b v
      (bu.1, bu.2 ++ (c, bv.1) :: bv.2) := by
  induction u with
  | nil =>
    simp [splitBlocksAux, hc]
  | cons x xs ih =>
    simp only [List.cons_append, splitBlocksAux, ih]
    cases hx : isAB a b x <;> simp

theorem count_append_eq {x : α} (u v : List α) :
    (u ++ v).count x = u.count x + v.count x := by
  induction u with
  | nil => simp
  | cons y ys ih =>
    simp only [List.cons_append, List.count_cons, ih]
    omega

theorem count_cons_eq_self (x : α) (xs : List α) : (x :: xs).count x = xs.count x + 1 := by
  simp

theorem count_cons_ne {x y : α} (hne : x ≠ y) (xs : List α) :
    (y :: xs).count x = xs.count x := by
  simp [List.count_cons, beq_false_of_ne (Ne.symm hne)]

theorem ab_bubble_to_canonical (a b : α) (hab : a ≠ b) :
    ∀ (w : List α), AllAB a b w →
      EquivC a b w (List.replicate (w.count a) a ++ List.replicate (w.count b) b) := by
  intro w hw
  induction w with
  | nil => simp [EquivC, Steps.refl]
  | cons x xs ih =>
    have hx : x = a ∨ x = b := hw x (by simp)
    have hxs : AllAB a b xs := fun z hz => hw z (by simp [hz])
    have ih' := ih hxs
    rcases hx with hxa | hxb
    · rw [hxa]
      rw [count_cons_eq_self a xs, count_cons_ne (Ne.symm hab) xs, List.replicate_succ, List.cons_append]
      exact equivC_append_left [a] ih'
    · rw [hxb]
      rw [count_cons_ne hab xs, count_cons_eq_self b xs]
      have h1 : EquivC a b (b :: xs) (b :: (List.replicate (xs.count a) a ++ List.replicate (xs.count b) b)) :=
        equivC_append_left [b] ih'
      have push_b : ∀ k, EquivC a b (b :: (List.replicate k a ++ List.replicate (xs.count b) b))
          (List.replicate k a ++ [b] ++ List.replicate (xs.count b) b) := by
        intro k
        induction k with
        | zero => simp [EquivC, Steps.refl]
        | succ k ihk =>
          rw [List.replicate_succ, List.cons_append, List.cons_append]
          have hs : Step (commRules a b)
              (b :: a :: (List.replicate k a ++ List.replicate (xs.count b) b))
              (a :: b :: (List.replicate k a ++ List.replicate (xs.count b) b)) := by
            simpa [List.cons_append] using
              (Step.mk [] (List.replicate k a ++ List.replicate (xs.count b) b)
                { lhs := [b, a], rhs := [a, b] } (by simp [commRules]))
          exact equivC_trans (Steps.tail (Steps.refl _) hs) (equivC_append_left [a] ihk)
      have h2 := push_b (xs.count a)
      have h3 : List.replicate (xs.count a) a ++ [b] ++ List.replicate (xs.count b) b =
          List.replicate (xs.count a) a ++ List.replicate (xs.count b + 1) b := by
        simp [List.append_assoc, List.replicate_succ]
      rw [h3] at h2
      exact equivC_trans h1 h2

theorem equivC_count_ab (a b : α) {u v : List α} (hC : EquivC a b u v) :
    u.count a = v.count a ∧ u.count b = v.count b := by
  induction hC with
  | refl => exact ⟨rfl, rfl⟩
  | tail _ hs ih =>
    rcases ih with ⟨iha, ihb⟩
    cases hs with
    | mk p s r hr =>
      simp [commRules] at hr
      rcases hr with rfl | rfl <;> constructor <;>
        simp only [count_append_eq, List.count_cons, List.count_nil] at * <;> omega

theorem abEquiv_iff_equivC (a b : α) (hab : a ≠ b) (u v : List α)
    (hu : AllAB a b u) (hv : AllAB a b v) :
    ABEquiv a b u v ↔ EquivC a b u v := by
  constructor
  · intro ⟨_, _, hca, hcb⟩
    have h1 := ab_bubble_to_canonical a b hab u hu
    have h2 := ab_bubble_to_canonical a b hab v hv
    rw [hca, hcb] at h1
    exact equivC_trans h1 (equivC_symm h2)
  · intro hC
    exact ⟨hu, hv, equivC_count_ab a b hC⟩

theorem abEquiv_refl (a b : α) (x : List α) (hx : AllAB a b x) : ABEquiv a b x x :=
  ⟨hx, hx, rfl, rfl⟩

theorem blockEquiv_refl (a b : α) (w : List α) : BlockEquiv a b w w := by
  simp only [BlockEquiv]
  have h := splitBlocksAux_allAB a b w
  refine ⟨abEquiv_refl a b _ h.1, ?_⟩
  apply listRel_refl_mem
  intro p hp
  exact ⟨rfl, abEquiv_refl a b p.2 (h.2 p hp).2⟩

theorem abEquiv_append {a b : α} {u1 v1 u2 v2 : List α}
    (h1 : ABEquiv a b u1 v1) (h2 : ABEquiv a b u2 v2) :
    ABEquiv a b (u1 ++ u2) (v1 ++ v2) := by
  rcases h1 with ⟨hu1, hv1, ha1, hb1⟩
  rcases h2 with ⟨hu2, hv2, ha2, hb2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · exact hu1 x hx
    · exact hu2 x hx
  · intro x hx
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · exact hv1 x hx
    · exact hv2 x hx
  · simp [ha1, ha2]
  · simp [hb1, hb2]

theorem step_comm_preserves_blockEquiv (a b : α) {u v : List α}
    (hstep : Step (commRules a b) u v) : BlockEquiv a b u v := by
  cases hstep with
  | mk p s r hr =>
    have hr_ab : ABEquiv a b r.lhs r.rhs := by
      simp [commRules] at hr
      rcases hr with rfl | rfl
      · refine ⟨by intro z hz; simp at hz; exact hz, by intro z hz; simp at hz; exact hz.symm, ?_, ?_⟩ <;>
          simp only [List.count_cons, List.count_nil] <;> by_cases h : a = b <;> simp [h, beq_false_of_ne] <;> omega
      · refine ⟨by intro z hz; simp at hz; exact hz.symm, by intro z hz; simp at hz; exact hz, ?_, ?_⟩ <;>
          simp only [List.count_cons, List.count_nil] <;> by_cases h : a = b <;> simp [h, beq_false_of_ne] <;> omega
    induction p with
    | nil =>
      simp only [List.nil_append]
      have split_ab_prefix : ∀ (pre suf : List α), AllAB a b pre →
          splitBlocksAux a b (pre ++ suf) =
            (pre ++ (splitBlocksAux a b suf).1, (splitBlocksAux a b suf).2) := by
        intro pre suf hpre
        induction pre with
        | nil => simp
        | cons x xs ih =>
          have hx : isAB a b x = true := isAB_true_iff.mpr (hpre x (by simp))
          have hxs : AllAB a b xs := fun z hz => hpre z (by simp [hz])
          simp [splitBlocksAux, hx, ih hxs]
      simp only [BlockEquiv, split_ab_prefix r.lhs s hr_ab.1, split_ab_prefix r.rhs s hr_ab.2.1]
      have hs := splitBlocksAux_allAB a b s
      refine ⟨abEquiv_append hr_ab (abEquiv_refl a b _ hs.1), ?_⟩
      apply listRel_refl_mem
      intro q hq
      exact ⟨rfl, abEquiv_refl a b q.2 (hs.2 q hq).2⟩
    | cons x xs ih =>
      simp only [List.cons_append, BlockEquiv, splitBlocksAux]
      simp only [BlockEquiv] at ih
      rcases ih with ⟨hb0, hfor⟩
      cases hx : isAB a b x
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨abEquiv_refl a b [] (by intro z hz; simp at hz), ?_⟩
        exact ListRel.cons ⟨rfl, hb0⟩ hfor
      · simp only [↓reduceIte]
        have hxab : AllAB a b [x] := fun z hz => by simp at hz; subst hz; exact isAB_true_iff.mp hx
        refine ⟨abEquiv_append (abEquiv_refl a b [x] hxab) hb0, hfor⟩

theorem blockEquiv_trans (a b : α) {u v w : List α}
    (h1 : BlockEquiv a b u v) (h2 : BlockEquiv a b v w) : BlockEquiv a b u w := by
  simp only [BlockEquiv] at h1 h2 ⊢
  rcases h1 with ⟨hb1, hf1⟩
  rcases h2 with ⟨hb2, hf2⟩
  refine ⟨⟨hb1.1, hb2.2.1, hb1.2.2.1.trans hb2.2.2.1, hb1.2.2.2.trans hb2.2.2.2⟩, ?_⟩
  clear hb1 hb2
  generalize (splitBlocksAux a b u).2 = l1 at hf1 ⊢
  generalize (splitBlocksAux a b v).2 = l2 at hf1 hf2
  generalize (splitBlocksAux a b w).2 = l3 at hf2 ⊢
  induction hf1 generalizing l3 with
  | nil => cases hf2; exact ListRel.nil
  | cons hab _ ih =>
    cases hf2 with
    | cons hbc htl =>
      refine ListRel.cons ⟨hab.1.trans hbc.1, ?_⟩ (ih _ htl)
      exact ⟨hab.2.1, hbc.2.2.1, hab.2.2.2.1.trans hbc.2.2.2.1, hab.2.2.2.2.trans hbc.2.2.2.2⟩

theorem equivC_iff_blockEquiv (a b : α) (hab : a ≠ b) (u v : List α) :
    EquivC a b u v ↔ BlockEquiv a b u v := by
  constructor
  · intro hC
    induction hC with
    | refl => exact blockEquiv_refl a b _
    | tail _ hs ih => exact blockEquiv_trans a b ih (step_comm_preserves_blockEquiv a b hs)
  · intro hB
    rw [← reassemble_splitBlocksAux a b u, ← reassemble_splitBlocksAux a b v]
    simp only [BlockEquiv] at hB
    rcases hB with ⟨hb0, hfor⟩
    simp only [reassemble]
    apply equivC_append
    · exact (abEquiv_iff_equivC a b hab _ _ hb0.1 hb0.2.1).mp hb0
    · generalize (splitBlocksAux a b u).2 = l1 at hfor
      generalize (splitBlocksAux a b v).2 = l2 at hfor
      induction hfor with
      | nil => exact equivC_refl a b []
      | cons hp _ ih =>
        simp only [List.foldr_cons]
        rcases hp with ⟨hc, hblk⟩
        rw [hc]
        exact equivC_append_left [_] (equivC_append ((abEquiv_iff_equivC a b hab _ _ hblk.1 hblk.2.1).mp hblk) ih)

theorem equivC_mem_nonAB {a b c : α} (hc : isAB a b c = false) {u v : List α}
    (hC : EquivC a b u v) : c ∈ u ↔ c ∈ v := by
  have check_step : ∀ {x y : List α}, Step (commRules a b) x y → (c ∈ x ↔ c ∈ y) := by
    intro x y hstep
    cases hstep with
    | mk p s r hr =>
      have hc_ab : c ≠ a ∧ c ≠ b := isAB_false_iff.mp hc
      simp [commRules] at hr
      rcases hr with rfl | rfl <;>
        simp [List.mem_append, hc_ab.1, hc_ab.2]
  induction hC with
  | refl => rfl
  | tail _ hs ih => exact ih.trans (check_step hs)

end BlockDecomp

/-! ## Section 3: Open Problem 42(2) — Syntactic Preservation, Sharpness & Bridge-Free Decidability -/

section Problem18Part2

theorem list_append_eq_cases {α : Type} :
    ∀ (a1 b1 a2 b2 : List α), a1 ++ b1 = a2 ++ b2 →
      (∃ d, a2 = a1 ++ d ∧ b1 = d ++ b2) ∨ (∃ d, a1 = a2 ++ d ∧ b2 = d ++ b1) := by
  intro a1
  induction a1 with
  | nil =>
    intro b1 a2 b2 h
    exact Or.inl ⟨a2, rfl, by simpa using h⟩
  | cons x xs ih =>
    intro b1 a2 b2 h
    cases a2 with
    | nil =>
      exact Or.inr ⟨x :: xs, rfl, by simpa using h.symm⟩
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, htail⟩
      rcases ih b1 ys b2 htail with ⟨d, rfl, rfl⟩ | ⟨d, rfl, rfl⟩
      · exact Or.inl ⟨d, rfl, rfl⟩
      · exact Or.inr ⟨d, rfl, rfl⟩

/-- No adjacent `ab` or `ba` factor inside `l`. -/
def MonochromaticAB {α : Type} (a b : α) (l : List α) : Prop :=
  (∀ p s, l ≠ p ++ [a, b] ++ s) ∧ (∀ p s, l ≠ p ++ [b, a] ++ s)

/-- Neither the first nor the last letter of `l` is `a` or `b`. -/
def BoundaryIsolated {α : Type} (a b : α) (l : List α) : Prop :=
  (∀ x t, l = x :: t → x ≠ a ∧ x ≠ b) ∧ (∀ init x, l = init ++ [x] → x ≠ a ∧ x ≠ b)

theorem step_comm_past_isolated {α : Type} {a b : α} {l : List α}
    (hne : l ≠ []) (hBI : BoundaryIsolated a b l) (hMono : MonochromaticAB a b l)
    {p s w2 : List α} (hstep : Step (commRules a b) (p ++ l ++ s) w2) :
    ∃ p' s', w2 = p' ++ l ++ s' ∧ EquivC a b p p' ∧ EquivC a b s s' := by
  generalize hw1 : p ++ l ++ s = w1 at hstep
  cases hstep with
  | mk q1 q2 r hr =>
    have hswap : ∃ x y, r = { lhs := [x, y], rhs := [y, x] } ∧ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
      simp [commRules] at hr
      rcases hr with rfl | rfl
      · exact ⟨a, b, rfl, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨b, a, rfl, Or.inr ⟨rfl, rfl⟩⟩
    rcases hswap with ⟨x, y, rfl, hxy⟩
    have hxab : x = a ∨ x = b := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    have hyab : y = a ∨ y = b := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    have heq : p ++ (l ++ s) = q1 ++ ([x, y] ++ q2) := by
      simpa [List.append_assoc] using hw1
    rcases list_append_eq_cases p (l ++ s) q1 ([x, y] ++ q2) heq with
      ⟨d, rfl, h1⟩ | ⟨d, rfl, h1⟩
    · -- q1 = p ++ d, l ++ s = d ++ [x, y] ++ q2
      rcases list_append_eq_cases d ([x, y] ++ q2) l s h1.symm with
        ⟨e, rfl, he2⟩ | ⟨e, rfl, he2⟩
      · -- l = d ++ e, e ++ s = [x, y] ++ q2
        cases e with
        | nil =>
          simp only [List.append_nil, List.nil_append] at he2 ⊢
          subst he2
          refine ⟨p, [y, x] ++ q2, by simp [List.append_assoc], equivC_refl a b _, ?_⟩
          have hs : Step (commRules a b) ([] ++ [x, y] ++ q2) ([] ++ [y, x] ++ q2) :=
            Step.mk [] q2 { lhs := [x, y], rhs := [y, x] } (by
              rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [commRules])
          exact Steps.tail (Steps.refl _) hs
        | cons z zs =>
          cases zs with
          | nil =>
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at he2
            rcases he2 with ⟨rfl, _⟩
            have hlast := hBI.2 d x rfl
            rcases hxab with rfl | rfl <;> simp at hlast
          | cons z2 zs2 =>
            simp only [List.cons_append, List.cons.injEq] at he2
            rcases he2 with ⟨rfl, rfl, _⟩
            exfalso
            rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hMono.1 d zs2 (by simp [List.append_assoc])
            · exact hMono.2 d zs2 (by simp [List.append_assoc])
      · -- d = l ++ e, s = e ++ ([x, y] ++ q2)
        refine ⟨p, e ++ [y, x] ++ q2, ?_, equivC_refl a b _, ?_⟩
        · simp [List.append_assoc]
        · rw [he2]
          have hs : Step (commRules a b) (e ++ [x, y] ++ q2) (e ++ [y, x] ++ q2) :=
            Step.mk e q2 { lhs := [x, y], rhs := [y, x] } (by
              rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [commRules])
          unfold EquivC
          simpa [List.append_assoc] using Steps.tail (Steps.refl _) hs
    · -- p = q1 ++ d, [x, y] ++ q2 = d ++ (l ++ s)
      cases d with
      | nil =>
        simp only [List.nil_append] at h1 ⊢
        cases l with
        | nil => exact absurd rfl hne
        | cons z zs =>
          cases zs with
          | nil =>
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at h1
            rcases h1 with ⟨rfl, _⟩
            have hfirst := hBI.1 x [] rfl
            rcases hxab with rfl | rfl <;> simp at hfirst
          | cons z2 zs2 =>
            simp only [List.cons_append, List.cons.injEq] at h1
            rcases h1 with ⟨rfl, rfl, _⟩
            exfalso
            rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hMono.1 [] zs2 rfl
            · exact hMono.2 [] zs2 rfl
      | cons d0 ds =>
        cases ds with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at h1
          rcases h1 with ⟨rfl, h1'⟩
          cases l with
          | nil => exact absurd rfl hne
          | cons z zs =>
            simp only [List.cons_append, List.cons.injEq] at h1'
            rcases h1' with ⟨rfl, _⟩
            have hfirst := hBI.1 y zs rfl
            rcases hyab with rfl | rfl <;> simp at hfirst
        | cons d1 ds' =>
          simp only [List.cons_append, List.cons.injEq] at h1
          rcases h1 with ⟨rfl, rfl, rfl⟩
          refine ⟨q1 ++ [y, x] ++ ds', s, by simp [List.append_assoc], ?_, equivC_refl a b _⟩
          have hs : Step (commRules a b) (q1 ++ [x, y] ++ ds') (q1 ++ [y, x] ++ ds') :=
            Step.mk q1 ds' { lhs := [x, y], rhs := [y, x] } (by
              rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [commRules])
          unfold EquivC
          simpa [List.append_assoc] using Steps.tail (Steps.refl _) hs

theorem equivC_past_isolated {α : Type} {a b : α} {l : List α}
    (hne : l ≠ []) (hBI : BoundaryIsolated a b l) (hMono : MonochromaticAB a b l)
    {p s w2 : List α} (hC : EquivC a b (p ++ l ++ s) w2) :
    ∃ p' s', w2 = p' ++ l ++ s' ∧ EquivC a b p p' ∧ EquivC a b s s' := by
  have hgen : ∀ w1 w2, EquivC a b w1 w2 →
      ∀ p s, w1 = p ++ l ++ s → ∃ p' s', w2 = p' ++ l ++ s' ∧ EquivC a b p p' ∧ EquivC a b s s' := by
    intro w1 w2 hC'
    induction hC' with
    | refl =>
      intro p s hw
      exact ⟨p, s, hw, equivC_refl a b p, equivC_refl a b s⟩
    | tail _ hs ih =>
      intro p s hw
      rcases ih p s hw with ⟨p1, s1, hmid, hp1, hs1⟩
      rw [hmid] at hs
      rcases step_comm_past_isolated hne hBI hMono hs with ⟨p2, s2, h2, hp2, hs2⟩
      exact ⟨p2, s2, h2, equivC_trans hp1 hp2, equivC_trans hs1 hs2⟩
  exact hgen _ _ hC p s rfl

theorem stepR_commute_equivC_of_isolated {α : Type} {R : SRS α} (hSLR : StrictlyLengthReducing R)
    (a b : α) (hIso : ∀ r ∈ R, BoundaryIsolated a b r.lhs ∧ MonochromaticAB a b r.lhs)
    {w1 w2 u : List α} (hR : Step R w1 u) (hC : EquivC a b w1 w2) :
    ∃ v, Step R w2 v ∧ EquivC a b u v := by
  cases hR with
  | mk p s r hr =>
    have hne : r.lhs ≠ [] := by
      intro hnil
      have hlt := hSLR r hr
      simp [hnil] at hlt
    have hri := hIso r hr
    rcases equivC_past_isolated hne hri.1 hri.2 hC with ⟨p', s', rfl, hp, hs⟩
    refine ⟨p' ++ r.rhs ++ s', Step.mk p' s' r hr, ?_⟩
    exact equivC_append (equivC_append_right r.rhs hp) hs

theorem stepsR_commute_equivC_of_isolated {α : Type} {R : SRS α} (hSLR : StrictlyLengthReducing R)
    (a b : α) (hIso : ∀ r ∈ R, BoundaryIsolated a b r.lhs ∧ MonochromaticAB a b r.lhs)
    {w1 w2 u : List α} (hRs : Steps R w1 u) (hC : EquivC a b w1 w2) :
    ∃ v, Steps R w2 v ∧ EquivC a b u v := by
  induction hRs generalizing w2 with
  | refl => exact ⟨w2, Steps.refl w2, hC⟩
  | tail _ hstep ih =>
    rcases ih hC with ⟨v1, hw2v1, hmidC⟩
    rcases stepR_commute_equivC_of_isolated hSLR a b hIso hstep hmidC with ⟨v2, hv1v2, huv2⟩
    exact ⟨v2, Steps.tail hw2v1 hv1v2, huv2⟩

/-- **Open Problem 42(2) — Syntactic Preservation Theorem**:
If `R` is strictly length-reducing and confluent, and every rule LHS in `R` is both
boundary-isolated and monochromatic in `{a, b}`, then `R ∪ {ab ↔ ba}` is confluent
and has unique normal forms modulo `C`. -/
theorem syntactic_preservation {α : Type} {R : SRS α}
    (hSLR : StrictlyLengthReducing R) (hConf : Confluent R) (a b : α)
    (hIso : ∀ r ∈ R, BoundaryIsolated a b r.lhs ∧ MonochromaticAB a b r.lhs) :
    Confluent (R ++ commRules a b) ∧ UniqueNormalFormsModC R a b := by
  have hModConf : Confluent (R ++ commRules a b) := by
    apply modulo_newman_length_reducing hSLR a b
    intro w1 w2 u v hR1 hC hR2
    rcases stepR_commute_equivC_of_isolated hSLR a b hIso hR2 (equivC_symm hC) with ⟨v', hR2', hvv'⟩
    rcases hConf w1 u v' (Steps.tail (Steps.refl w1) hR1) (Steps.tail (Steps.refl w1) hR2') with
      ⟨m, hum, hv'm⟩
    rcases stepsR_commute_equivC_of_isolated hSLR a b hIso hv'm (equivC_symm hvv') with
      ⟨m', hvm', hmm'⟩
    exact ⟨m', steps_trans (stepsR_to_stepsR' hum) (equivC_to_stepsR' hmm'), stepsR_to_stepsR' hvm'⟩
  exact ⟨hModConf, (confluence_equivalences hSLR a b).2.2.mp hModConf⟩

/-- Generic overlap classification for two `Step R` steps from the same word `w`. -/
theorem step_pair_disjoint_or_overlap {α : Type} {R : SRS α} {w u v : List α}
    (hu : Step R w u) (hv : Step R w v) :
    Joinable R u v ∨
    ∃ p1 d s1 s2 r1 r2, r1 ∈ R ∧ r2 ∈ R ∧ d.length < r1.lhs.length ∧
      (d ≠ [] ∨ r1 ≠ r2) ∧
      w = p1 ++ r1.lhs ++ s1 ∧
      ((u = p1 ++ r1.rhs ++ s1 ∧ v = (p1 ++ d) ++ r2.rhs ++ s2) ∨
       (v = p1 ++ r1.rhs ++ s1 ∧ u = (p1 ++ d) ++ r2.rhs ++ s2)) ∧
      r1.lhs ++ s1 = d ++ r2.lhs ++ s2 := by
  generalize hwu : w = wu at hu
  generalize hwv : w = wv at hv
  cases hu with
  | mk p1 s1 r1 hr1 =>
    cases hv with
    | mk p2 s2 r2 hr2 =>
      have heq : p1 ++ (r1.lhs ++ s1) = p2 ++ (r2.lhs ++ s2) := by
        simpa [List.append_assoc] using hwu.symm.trans hwv
      rcases list_append_eq_cases p1 (r1.lhs ++ s1) p2 (r2.lhs ++ s2) heq with
        ⟨d, hp2, h1⟩ | ⟨d, hp1, h1⟩
      · by_cases hd : r1.lhs.length ≤ d.length
        · rcases list_append_eq_cases d (r2.lhs ++ s2) r1.lhs s1 h1.symm with
            ⟨e, hdl, _⟩ | ⟨e, rfl, hs1⟩
          · have hlen : d.length + e.length = r1.lhs.length := by
              simpa [List.length_append] using congrArg List.length hdl.symm
            have hdnil : e = [] := by
              cases e with
              | nil => rfl
              | cons _ _ => simp at hlen; omega
            subst hdnil
            simp only [List.append_nil] at hdl
            subst hdl
            have hs1' : s1 = r2.lhs ++ s2 := by simpa using h1
            left
            refine ⟨p1 ++ r1.rhs ++ r2.rhs ++ s2, ?_, ?_⟩
            · rw [hs1']
              simpa [List.append_assoc] using
                Steps.tail (Steps.refl _) (Step.mk (p1 ++ r1.rhs) s2 r2 hr2)
            · rw [hp2]
              simpa [List.append_assoc] using
                Steps.tail (Steps.refl _) (Step.mk p1 (r2.rhs ++ s2) r1 hr1)
          · left
            refine ⟨p1 ++ r1.rhs ++ e ++ r2.rhs ++ s2, ?_, ?_⟩
            · rw [hs1]
              simpa [List.append_assoc] using
                Steps.tail (Steps.refl _) (Step.mk (p1 ++ r1.rhs ++ e) s2 r2 hr2)
            · rw [hp2]
              simpa [List.append_assoc] using
                Steps.tail (Steps.refl _) (Step.mk p1 (e ++ r2.rhs ++ s2) r1 hr1)
        · have hdlt : d.length < r1.lhs.length := Nat.lt_of_not_le hd
          by_cases hsame : d = [] ∧ r1 = r2
          · rcases hsame with ⟨rfl, rfl⟩
            simp only [List.nil_append] at h1 hp2
            have hs12 : s1 = s2 := List.append_cancel_left h1
            subst hs12; subst hp2
            exact Or.inl ⟨p1 ++ r1.rhs ++ s1, Steps.refl _, by simpa [List.append_assoc] using Steps.refl _⟩
          · right
            have hne : d ≠ [] ∨ r1 ≠ r2 := by
              by_cases hd0 : d = []
              · exact Or.inr (fun he => hsame ⟨hd0, he⟩)
              · exact Or.inl hd0
            refine ⟨p1, d, s1, s2, r1, r2, hr1, hr2, hdlt, hne,
              rfl,
              Or.inl ⟨rfl, by rw [hp2]⟩,
              by simpa [List.append_assoc] using h1⟩
      · by_cases hd : r2.lhs.length ≤ d.length
        · rcases list_append_eq_cases d (r1.lhs ++ s1) r2.lhs s2 h1.symm with
            ⟨e, hdl, _⟩ | ⟨e, rfl, hs2⟩
          · have hlen : d.length + e.length = r2.lhs.length := by
              simpa [List.length_append] using congrArg List.length hdl.symm
            have hdnil : e = [] := by
              cases e with
              | nil => rfl
              | cons _ _ => simp at hlen; omega
            subst hdnil
            simp only [List.append_nil] at hdl
            subst hdl
            have hs2' : s2 = r1.lhs ++ s1 := by simpa using h1
            left
            refine ⟨p2 ++ r2.rhs ++ r1.rhs ++ s1, ?_, ?_⟩
            · rw [hp1]
              simpa [List.append_assoc] using
                Steps.tail (Steps.refl _) (Step.mk p2 (r1.rhs ++ s1) r2 hr2)
            · rw [hs2']
              simpa [List.append_assoc] using
                Steps.tail (Steps.refl _) (Step.mk (p2 ++ r2.rhs) s1 r1 hr1)
          · left
            refine ⟨p2 ++ r2.rhs ++ e ++ r1.rhs ++ s1, ?_, ?_⟩
            · rw [hp1]
              simpa [List.append_assoc] using
                Steps.tail (Steps.refl _) (Step.mk p2 (e ++ r1.rhs ++ s1) r2 hr2)
            · rw [hs2]
              simpa [List.append_assoc] using
                Steps.tail (Steps.refl _) (Step.mk (p2 ++ r2.rhs ++ e) s1 r1 hr1)
        · have hdlt : d.length < r2.lhs.length := Nat.lt_of_not_le hd
          by_cases hsame : d = [] ∧ r2 = r1
          · rcases hsame with ⟨rfl, rfl⟩
            simp only [List.nil_append] at h1 hp1
            have hs21 : s2 = s1 := List.append_cancel_left h1
            subst hs21; subst hp1
            exact Or.inl ⟨p2 ++ r2.rhs ++ s2, by simpa [List.append_assoc] using Steps.refl _, Steps.refl _⟩
          · right
            have hne : d ≠ [] ∨ r2 ≠ r1 := by
              by_cases hd0 : d = []
              · exact Or.inr (fun he => hsame ⟨hd0, he⟩)
              · exact Or.inl hd0
            refine ⟨p2, d, s2, s1, r2, r1, hr2, hr1, hdlt, hne,
              by simpa [List.append_assoc] using heq,
              Or.inr ⟨rfl, by rw [hp1]⟩,
              by simpa [List.append_assoc] using h1⟩

/-! ### Four Sharpness Counterexamples for Open Problem 42(2) -/

/-- Alphabet 1: drops `BoundaryIsolated` completely; `a` does not appear in `R1`. -/
inductive S1 where
  | a | b | x | y1 | y2 | z | u
  deriving DecidableEq, Repr

def R1 : SRS S1 :=
  [ { lhs := [.x, .b], rhs := [.y1] },
    { lhs := [.b, .z], rhs := [.y2] },
    { lhs := [.y1, .z], rhs := [.u] },
    { lhs := [.x, .y2], rhs := [.u] } ]

theorem equivC_eq_of_mono {α : Type} {a b : α} {w0 w' : List α}
    (hMono : MonochromaticAB a b w0) (hC : EquivC a b w0 w') : w' = w0 := by
  induction hC with
  | refl => rfl
  | tail _ hs ih =>
    rw [ih] at hs
    generalize h : w0 = w at hs
    cases hs with
    | mk p s r hr =>
      simp [commRules] at hr
      rcases hr with rfl | rfl
      · exfalso; exact hMono.1 p s (by simpa using h)
      · exfalso; exact hMono.2 p s (by simpa using h)

theorem R1_slr : StrictlyLengthReducing R1 := by
  intro r hr
  simp [R1] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> decide

theorem R1_confluent : Confluent R1 := by
  apply newman_length_reducing R1_slr
  intro w u v hu hv
  rcases step_pair_disjoint_or_overlap hu hv with hjoin | ⟨p1, d, s1, s2, r1, r2, hr1, hr2, hdlt, hne, _, huv, heq⟩
  · exact hjoin
  · have joinSym : ∀ w1 w2, Joinable R1 w1 w2 → Joinable R1 w2 w1 := by
      intro w1 w2 ⟨m, hm1, hm2⟩; exact ⟨m, hm2, hm1⟩
    have checkCase : Joinable R1 (p1 ++ r1.rhs ++ s1) ((p1 ++ d) ++ r2.rhs ++ s2) := by
      simp [R1] at hr1 hr2
      rcases hr1 with rfl | rfl | rfl | rfl <;> rcases hr2 with rfl | rfl | rfl | rfl <;>
        (cases d with
        | nil =>
          simp only [List.nil_append, List.cons_append] at heq
          first | (simp at heq; done) | (exfalso; rcases hne with hne | hne <;> exact absurd rfl hne)
        | cons d0 ds =>
          cases ds with
          | nil =>
            simp only [List.cons_append, List.nil_append] at heq
            first
            | (rcases heq with ⟨rfl, rfl⟩
               refine ⟨p1 ++ [.u] ++ s2, ?_, ?_⟩
               · simpa [List.append_assoc] using Steps.tail (Steps.refl _) (Step.mk p1 s2 { lhs := [.y1, .z], rhs := [.u] } (by simp [R1]))
               · simpa [List.append_assoc] using Steps.tail (Steps.refl _) (Step.mk p1 s2 { lhs := [.x, .y2], rhs := [.u] } (by simp [R1])))
            | (simp at heq; done)
          | cons d1 ds' => simp at hdlt; omega)
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact checkCase
    · exact joinSym _ _ checkCase

theorem R1_no_step_y1az {v : List S1} : ¬ Step R1 [.y1, .a, .z] v := by
  intro h
  generalize hw : [S1.y1, S1.a, S1.z] = w at h
  cases h with
  | mk p s r hr =>
    simp [R1] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      (cases p with
      | nil => simp at hw
      | cons _ p1 => cases p1 with
        | nil => simp at hw
        | cons _ p2 => cases p2 with
          | nil => simp at hw
          | cons _ p3 => simp at hw)

theorem R1_no_step_xay2 {v : List S1} : ¬ Step R1 [.x, .a, .y2] v := by
  intro h
  generalize hw : [S1.x, S1.a, S1.y2] = w at h
  cases h with
  | mk p s r hr =>
    simp [R1] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      (cases p with
      | nil => simp at hw
      | cons _ p1 => cases p1 with
        | nil => simp at hw
        | cons _ p2 => cases p2 with
          | nil => simp at hw
          | cons _ p3 => simp at hw)

theorem sharpness_drop_boundary_no_a :
    StrictlyLengthReducing R1 ∧ Confluent R1 ∧
    (∀ r ∈ R1, S1.a ∉ r.lhs ∧ S1.a ∉ r.rhs) ∧
    ¬ UniqueNormalFormsModC R1 S1.a S1.b := by
  refine ⟨R1_slr, R1_confluent, ?_, ?_⟩
  · intro r hr; simp [R1] at hr; rcases hr with rfl | rfl | rfl | rfl <;> simp
  · intro hUN
    have mono1 : MonochromaticAB S1.a S1.b [.y1, .a, .z] := by
      constructor <;> intro p s h <;> cases p with
      | nil => simp at h
      | cons _ p1 => cases p1 with | nil => simp at h | cons _ p2 => cases p2 with | nil => simp at h | cons _ _ => simp at h
    have mono2 : MonochromaticAB S1.a S1.b [.x, .a, .y2] := by
      constructor <;> intro p s h <;> cases p with
      | nil => simp at h
      | cons _ p1 => cases p1 with | nil => simp at h | cons _ p2 => cases p2 with | nil => simp at h | cons _ _ => simp at h
    have irr1 : IrreducibleModC R1 S1.a S1.b [.y1, .a, .z] := by
      intro w' hC ⟨v, hv⟩
      rw [equivC_eq_of_mono mono1 hC] at hv
      exact R1_no_step_y1az hv
    have irr2 : IrreducibleModC R1 S1.a S1.b [.x, .a, .y2] := by
      intro w' hC ⟨v, hv⟩
      rw [equivC_eq_of_mono mono2 hC] at hv
      exact R1_no_step_xay2 hv
    have hs1 : Step (R1 ++ commRules S1.a S1.b) [S1.x, .b, .a, .z] [.y1, .a, .z] :=
      Step.mk [] [.a, .z] { lhs := [S1.x, .b], rhs := [.y1] } (by simp [R1])
    have hsC : Step (R1 ++ commRules S1.a S1.b) [S1.x, .b, .a, .z] [.x, .a, .b, .z] :=
      Step.mk [.x] [.z] { lhs := [S1.b, .a], rhs := [.a, .b] } (by simp [commRules])
    have hs2 : Step (R1 ++ commRules S1.a S1.b) [S1.x, .a, .b, .z] [.x, .a, .y2] :=
      Step.mk [.x, .a] [] { lhs := [S1.b, .z], rhs := [.y2] } (by simp [R1])
    have hconv : Conv (R1 ++ commRules S1.a S1.b) [S1.y1, .a, .z] [.x, .a, .y2] :=
      Conv.trans (Conv.symm (Conv.step hs1)) (Conv.trans (Conv.step hsC) (Conv.step hs2))
    have hC := hUN [S1.y1, .a, .z] [.x, .a, .y2] irr1 irr2 hconv
    have heq := equivC_eq_of_mono mono1 hC
    simp at heq

/-- Alphabet 2: drops only one side of `BoundaryIsolated` (`R2` right, `R2'` left). -/
inductive S2 where
  | a | b | c | d | e
  deriving DecidableEq, Repr

def R2 : SRS S2 :=
  [ { lhs := [.c, .a], rhs := [.d] },
    { lhs := [.c, .b], rhs := [.e] } ]

def R2' : SRS S2 :=
  [ { lhs := [.a, .c], rhs := [.d] },
    { lhs := [.b, .c], rhs := [.e] } ]

theorem R2_slr : StrictlyLengthReducing R2 := by
  intro r hr; simp [R2] at hr; rcases hr with rfl | rfl <;> decide

theorem R2'_slr : StrictlyLengthReducing R2' := by
  intro r hr; simp [R2'] at hr; rcases hr with rfl | rfl <;> decide

theorem R2_confluent : Confluent R2 := by
  apply newman_length_reducing R2_slr
  intro w u v hu hv
  rcases step_pair_disjoint_or_overlap hu hv with hjoin | ⟨_, d, _, _, r1, r2, hr1, hr2, hdlt, hne, _, _, heq⟩
  · exact hjoin
  · simp [R2] at hr1 hr2
    rcases hr1 with rfl | rfl <;> rcases hr2 with rfl | rfl <;>
      cases d with
      | nil =>
        simp only [List.nil_append, List.cons_append] at heq
        first | (simp at heq; done) | (exfalso; rcases hne with hne | hne <;> exact absurd rfl hne)
      | cons _ ds =>
        cases ds with
        | nil => simp at heq
        | cons _ _ => simp at hdlt; omega

theorem R2'_confluent : Confluent R2' := by
  apply newman_length_reducing R2'_slr
  intro w u v hu hv
  rcases step_pair_disjoint_or_overlap hu hv with hjoin | ⟨_, d, _, _, r1, r2, hr1, hr2, hdlt, hne, _, _, heq⟩
  · exact hjoin
  · simp [R2'] at hr1 hr2
    rcases hr1 with rfl | rfl <;> rcases hr2 with rfl | rfl <;>
      cases d with
      | nil =>
        simp only [List.nil_append, List.cons_append] at heq
        first | (simp at heq; done) | (exfalso; rcases hne with hne | hne <;> exact absurd rfl hne)
      | cons _ ds =>
        cases ds with
        | nil => simp at heq
        | cons _ _ => simp at hdlt; omega

theorem sharpness_drop_right_boundary :
    StrictlyLengthReducing R2 ∧ Confluent R2 ∧
    (∀ r ∈ R2, (∀ x t, r.lhs = x :: t → x ≠ S2.a ∧ x ≠ S2.b) ∧ MonochromaticAB S2.a S2.b r.lhs) ∧
    ¬ UniqueNormalFormsModC R2 S2.a S2.b := by
  refine ⟨R2_slr, R2_confluent, ?_, ?_⟩
  · intro r hr; simp [R2] at hr; rcases hr with rfl | rfl <;> refine ⟨?_, ?_⟩
    · intro x t h; simp at h; rcases h with ⟨rfl, _⟩; simp
    · constructor <;> intro p s h <;> cases p with | nil => simp at h | cons _ p1 => cases p1 with | nil => simp at h | cons _ _ => simp at h
    · intro x t h; simp at h; rcases h with ⟨rfl, _⟩; simp
    · constructor <;> intro p s h <;> cases p with | nil => simp at h | cons _ p1 => cases p1 with | nil => simp at h | cons _ _ => simp at h
  · intro hUN
    have mono1 : MonochromaticAB S2.a S2.b [.d, .b] := by
      constructor <;> intro p s h <;> cases p with | nil => simp at h | cons _ p1 => cases p1 with | nil => simp at h | cons _ _ => simp at h
    have mono2 : MonochromaticAB S2.a S2.b [.e, .a] := by
      constructor <;> intro p s h <;> cases p with | nil => simp at h | cons _ p1 => cases p1 with | nil => simp at h | cons _ _ => simp at h
    have irr1 : IrreducibleModC R2 S2.a S2.b [.d, .b] := by
      intro w' hC ⟨v, hv⟩
      rw [equivC_eq_of_mono mono1 hC] at hv
      generalize hw : [S2.d, S2.b] = w at hv
      cases hv with | mk p s r hr =>
        simp [R2] at hr
        rcases hr with rfl | rfl <;> cases p with | nil => simp at hw | cons _ p1 => cases p1 with | nil => simp at hw | cons _ _ => simp at hw
    have irr2 : IrreducibleModC R2 S2.a S2.b [.e, .a] := by
      intro w' hC ⟨v, hv⟩
      rw [equivC_eq_of_mono mono2 hC] at hv
      generalize hw : [S2.e, S2.a] = w at hv
      cases hv with | mk p s r hr =>
        simp [R2] at hr
        rcases hr with rfl | rfl <;> cases p with | nil => simp at hw | cons _ p1 => cases p1 with | nil => simp at hw | cons _ _ => simp at hw
    have hs1 : Step (R2 ++ commRules S2.a S2.b) [S2.c, .a, .b] [.d, .b] :=
      Step.mk [] [.b] { lhs := [S2.c, .a], rhs := [.d] } (by simp [R2])
    have hsC : Step (R2 ++ commRules S2.a S2.b) [S2.c, .a, .b] [.c, .b, .a] :=
      Step.mk [.c] [] { lhs := [S2.a, .b], rhs := [.b, .a] } (by simp [commRules])
    have hs2 : Step (R2 ++ commRules S2.a S2.b) [S2.c, .b, .a] [.e, .a] :=
      Step.mk [] [.a] { lhs := [S2.c, .b], rhs := [.e] } (by simp [R2])
    have hconv : Conv (R2 ++ commRules S2.a S2.b) [S2.d, .b] [.e, .a] :=
      Conv.trans (Conv.symm (Conv.step hs1)) (Conv.trans (Conv.step hsC) (Conv.step hs2))
    have heq := equivC_eq_of_mono mono1 (hUN [S2.d, .b] [.e, .a] irr1 irr2 hconv)
    simp at heq

theorem sharpness_drop_left_boundary :
    StrictlyLengthReducing R2' ∧ Confluent R2' ∧
    (∀ r ∈ R2', (∀ init x, r.lhs = init ++ [x] → x ≠ S2.a ∧ x ≠ S2.b) ∧ MonochromaticAB S2.a S2.b r.lhs) ∧
    ¬ UniqueNormalFormsModC R2' S2.a S2.b := by
  refine ⟨R2'_slr, R2'_confluent, ?_, ?_⟩
  · intro r hr; simp [R2'] at hr; rcases hr with rfl | rfl <;> refine ⟨?_, ?_⟩
    · intro init x h; cases init with | nil => simp at h | cons _ t => cases t with | nil => simp at h; rcases h with ⟨_, rfl⟩; simp | cons _ _ => simp at h
    · constructor <;> intro p s h <;> cases p with | nil => simp at h | cons _ p1 => cases p1 with | nil => simp at h | cons _ _ => simp at h
    · intro init x h; cases init with | nil => simp at h | cons _ t => cases t with | nil => simp at h; rcases h with ⟨_, rfl⟩; simp | cons _ _ => simp at h
    · constructor <;> intro p s h <;> cases p with | nil => simp at h | cons _ p1 => cases p1 with | nil => simp at h | cons _ _ => simp at h
  · intro hUN
    have mono1 : MonochromaticAB S2.a S2.b [.a, .e] := by
      constructor <;> intro p s h <;> cases p with | nil => simp at h | cons _ p1 => cases p1 with | nil => simp at h | cons _ _ => simp at h
    have mono2 : MonochromaticAB S2.a S2.b [.b, .d] := by
      constructor <;> intro p s h <;> cases p with | nil => simp at h | cons _ p1 => cases p1 with | nil => simp at h | cons _ _ => simp at h
    have irr1 : IrreducibleModC R2' S2.a S2.b [.a, .e] := by
      intro w' hC ⟨v, hv⟩
      rw [equivC_eq_of_mono mono1 hC] at hv
      generalize hw : [S2.a, S2.e] = w at hv
      cases hv with | mk p s r hr =>
        simp [R2'] at hr
        rcases hr with rfl | rfl <;> cases p with | nil => simp at hw | cons _ p1 => cases p1 with | nil => simp at hw | cons _ _ => simp at hw
    have irr2 : IrreducibleModC R2' S2.a S2.b [.b, .d] := by
      intro w' hC ⟨v, hv⟩
      rw [equivC_eq_of_mono mono2 hC] at hv
      generalize hw : [S2.b, S2.d] = w at hv
      cases hv with | mk p s r hr =>
        simp [R2'] at hr
        rcases hr with rfl | rfl <;> cases p with | nil => simp at hw | cons _ p1 => cases p1 with | nil => simp at hw | cons _ _ => simp at hw
    have hs1 : Step (R2' ++ commRules S2.a S2.b) [S2.a, .b, .c] [.a, .e] :=
      Step.mk [.a] [] { lhs := [S2.b, .c], rhs := [.e] } (by simp [R2'])
    have hsC : Step (R2' ++ commRules S2.a S2.b) [S2.a, .b, .c] [.b, .a, .c] :=
      Step.mk [] [.c] { lhs := [S2.a, .b], rhs := [.b, .a] } (by simp [commRules])
    have hs2 : Step (R2' ++ commRules S2.a S2.b) [S2.b, .a, .c] [.b, .d] :=
      Step.mk [.b] [] { lhs := [S2.a, .c], rhs := [.d] } (by simp [R2'])
    have hconv : Conv (R2' ++ commRules S2.a S2.b) [S2.a, .e] [.b, .d] :=
      Conv.trans (Conv.symm (Conv.step hs1)) (Conv.trans (Conv.step hsC) (Conv.step hs2))
    have heq := equivC_eq_of_mono mono1 (hUN [S2.a, .e] [.b, .d] irr1 irr2 hconv)
    simp at heq

/-- Alphabet 3: satisfies full `BoundaryIsolated` and drops only `MonochromaticAB`. -/
inductive S3 where
  | a | b | c | d | e | f
  deriving DecidableEq, Repr

def R3 : SRS S3 :=
  [ { lhs := [.c, .a, .b, .d], rhs := [.e] },
    { lhs := [.c, .b, .a, .d], rhs := [.f] } ]

theorem R3_slr : StrictlyLengthReducing R3 := by
  intro r hr; simp [R3] at hr; rcases hr with rfl | rfl <;> decide

theorem R3_confluent : Confluent R3 := by
  apply newman_length_reducing R3_slr
  intro w u v hu hv
  rcases step_pair_disjoint_or_overlap hu hv with hjoin | ⟨_, d, _, _, r1, r2, hr1, hr2, hdlt, hne, _, _, heq⟩
  · exact hjoin
  · simp [R3] at hr1 hr2
    rcases hr1 with rfl | rfl <;> rcases hr2 with rfl | rfl <;>
      cases d with
      | nil =>
        simp only [List.nil_append, List.cons_append] at heq
        first | (simp at heq; done) | (exfalso; rcases hne with hne | hne <;> exact absurd rfl hne)
      | cons _ d1 => cases d1 with
        | nil => simp at heq
        | cons _ d2 => cases d2 with
          | nil => simp at heq
          | cons _ d3 => cases d3 with
            | nil => simp at heq
            | cons _ _ => simp at hdlt; omega

theorem sharpness_drop_monochromatic :
    StrictlyLengthReducing R3 ∧ Confluent R3 ∧
    (∀ r ∈ R3, BoundaryIsolated S3.a S3.b r.lhs) ∧
    ¬ UniqueNormalFormsModC R3 S3.a S3.b := by
  refine ⟨R3_slr, R3_confluent, ?_, ?_⟩
  · intro r hr; simp [R3] at hr; rcases hr with rfl | rfl <;> refine ⟨?_, ?_⟩
    · intro x t h; simp at h; rcases h with ⟨rfl, _⟩; simp
    · intro init x h; cases init with | nil => simp at h | cons _ t1 => cases t1 with | nil => simp at h | cons _ t2 => cases t2 with | nil => simp at h | cons _ t3 => cases t3 with | nil => simp at h; rcases h with ⟨_, _, _, rfl⟩; simp | cons _ _ => simp at h
    · intro x t h; simp at h; rcases h with ⟨rfl, _⟩; simp
    · intro init x h; cases init with | nil => simp at h | cons _ t1 => cases t1 with | nil => simp at h | cons _ t2 => cases t2 with | nil => simp at h | cons _ t3 => cases t3 with | nil => simp at h; rcases h with ⟨_, _, _, rfl⟩; simp | cons _ _ => simp at h
  · intro hUN
    have mono1 : MonochromaticAB S3.a S3.b [.e] := by
      constructor <;> intro p s h <;> cases p with | nil => simp at h | cons _ _ => simp at h
    have mono2 : MonochromaticAB S3.a S3.b [.f] := by
      constructor <;> intro p s h <;> cases p with | nil => simp at h | cons _ _ => simp at h
    have irr1 : IrreducibleModC R3 S3.a S3.b [.e] := by
      intro w' hC ⟨v, hv⟩
      rw [equivC_eq_of_mono mono1 hC] at hv
      generalize hw : [S3.e] = w at hv
      cases hv with | mk p s r hr =>
        simp [R3] at hr
        rcases hr with rfl | rfl <;> cases p with | nil => simp at hw | cons _ _ => simp at hw
    have irr2 : IrreducibleModC R3 S3.a S3.b [.f] := by
      intro w' hC ⟨v, hv⟩
      rw [equivC_eq_of_mono mono2 hC] at hv
      generalize hw : [S3.f] = w at hv
      cases hv with | mk p s r hr =>
        simp [R3] at hr
        rcases hr with rfl | rfl <;> cases p with | nil => simp at hw | cons _ _ => simp at hw
    have hs1 : Step (R3 ++ commRules S3.a S3.b) [S3.c, .a, .b, .d] [.e] :=
      Step.mk [] [] { lhs := [S3.c, .a, .b, .d], rhs := [.e] } (by simp [R3])
    have hsC : Step (R3 ++ commRules S3.a S3.b) [S3.c, .a, .b, .d] [.c, .b, .a, .d] :=
      Step.mk [.c] [.d] { lhs := [S3.a, .b], rhs := [.b, .a] } (by simp [commRules])
    have hs2 : Step (R3 ++ commRules S3.a S3.b) [S3.c, .b, .a, .d] [.f] :=
      Step.mk [] [] { lhs := [S3.c, .b, .a, .d], rhs := [.f] } (by simp [R3])
    have hconv : Conv (R3 ++ commRules S3.a S3.b) [S3.e] [.f] :=
      Conv.trans (Conv.symm (Conv.step hs1)) (Conv.trans (Conv.step hsC) (Conv.step hs2))
    have heq := equivC_eq_of_mono mono1 (hUN [S3.e] [.f] irr1 irr2 hconv)
    simp at heq

/-! ### Bridge-Free Bounded-Counterexample Decidability Theorem -/

/-- Two rules form a bridge across `{a, b}` if `r1` ends in a non-empty `{a, b}`-suffix
anchored by a non-`{a, b}` letter `c1`, `r2` starts with a non-empty `{a, b}`-prefix
anchored by a non-`{a, b}` letter `c2`, and `u1, u2` share at least one of `a` or `b`. -/
def HasBridge {α : Type} (R : SRS α) (a b : α) : Prop :=
  ∃ r1 ∈ R, ∃ r2 ∈ R, ∃ c1 c2 : α, c1 ≠ a ∧ c1 ≠ b ∧ c2 ≠ a ∧ c2 ≠ b ∧
  ∃ α1 β2 u1 u2 : List α, AllAB a b u1 ∧ AllAB a b u2 ∧ u1 ≠ [] ∧ u2 ≠ [] ∧
  r1.lhs = α1 ++ [c1] ++ u1 ∧ r2.lhs = u2 ++ [c2] ++ β2 ∧
  ((a ∈ u1 ∧ a ∈ u2) ∨ (b ∈ u1 ∧ b ∈ u2))

def BridgeFree {α : Type} (R : SRS α) (a b : α) : Prop :=
  ¬ HasBridge R a b

def maxLhsLen {α : Type} (R : SRS α) : Nat :=
  R.foldl (fun m r => max m r.lhs.length) 0

theorem mem_le_maxLhsLen {α : Type} (R : SRS α) :
    ∀ r ∈ R, r.lhs.length ≤ maxLhsLen R := by
  have hgen : ∀ (xs : SRS α) (init : Nat),
      init ≤ xs.foldl (fun m r => max m r.lhs.length) init ∧
      ∀ r ∈ xs, r.lhs.length ≤ xs.foldl (fun m r => max m r.lhs.length) init := by
    intro xs
    induction xs with
    | nil =>
      intro init
      exact ⟨Nat.le_refl _, fun _ h => by simp at h⟩
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons]
      have h1 := ih (max init x.lhs.length)
      refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1.1, ?_⟩
      intro r hr
      simp at hr
      rcases hr with rfl | hr
      · exact Nat.le_trans (Nat.le_max_right _ _) h1.1
      · exact h1.2 r hr
  intro r hr
  exact (hgen R 0).2 r hr

theorem well_order_nat (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m < n, ¬ P m := by
  have hstrong : ∀ k n, n ≤ k → P n → ∃ m, P m ∧ ∀ j < m, ¬ P j := by
    intro k
    induction k with
    | zero =>
      intro n hn hPn
      have : n = 0 := by omega
      subst this
      exact ⟨0, hPn, fun j hj => by omega⟩
    | succ k ih =>
      intro n hn hPn
      by_cases hex : ∃ m ≤ k, P m
      · rcases hex with ⟨m, hmk, hPm⟩
        exact ih m hmk hPm
      · refine ⟨n, hPn, ?_⟩
        intro j hj hPj
        have hjk : j ≤ k := by omega
        exact hex ⟨j, hjk, hPj⟩
  rcases h with ⟨n, hPn⟩
  exact hstrong n n (Nat.le_refl _) hPn

theorem equivC_reverse {α : Type} {a b : α} {u v : List α} :
    EquivC a b u v ↔ EquivC a b u.reverse v.reverse := by
  have step_rev : ∀ {x y : List α}, Step (commRules a b) x y → Step (commRules a b) x.reverse y.reverse := by
    intro x y h
    cases h with
    | mk p s r hr =>
      simp only [List.reverse_append]
      simp [commRules] at hr
      rcases hr with rfl | rfl
      · simpa [List.append_assoc] using
          Step.mk s.reverse p.reverse { lhs := [b, a], rhs := [a, b] } (by simp [commRules])
      · simpa [List.append_assoc] using
          Step.mk s.reverse p.reverse { lhs := [a, b], rhs := [b, a] } (by simp [commRules])
  have fwd : ∀ {x y : List α}, EquivC a b x y → EquivC a b x.reverse y.reverse := by
    intro x y h
    induction h with
    | refl => exact equivC_refl a b _
    | tail _ hs ih => exact Steps.tail ih (step_rev hs)
  constructor
  · exact fwd
  · intro h
    rw [← List.reverse_reverse u, ← List.reverse_reverse v]
    exact fwd h

theorem equivC_cancel_left {α : Type} [DecidableEq α] (a b : α) (hab : a ≠ b)
    (x : α) (u v : List α) (h : EquivC a b (x :: u) (x :: v)) : EquivC a b u v := by
  have hB := (equivC_iff_blockEquiv a b hab (x :: u) (x :: v)).mp h
  rw [equivC_iff_blockEquiv a b hab]
  simp only [BlockEquiv, splitBlocksAux] at hB ⊢
  cases hx : isAB a b x
  · simp only [hx, Bool.false_eq_true, ↓reduceIte] at hB
    rcases hB with ⟨_, hrel⟩
    cases hrel with
    | cons h1 htl => exact ⟨h1.2, htl⟩
  · simp only [hx, ↓reduceIte] at hB
    rcases hB with ⟨⟨hu1, hv1, hca, hcb⟩, hrel⟩
    refine ⟨⟨fun z hz => hu1 z (by simp [hz]), fun z hz => hv1 z (by simp [hz]), ?_, ?_⟩, hrel⟩ <;>
      simp [List.count_cons] at hca hcb <;> omega

theorem equivC_cancel_right {α : Type} [DecidableEq α] (a b : α) (hab : a ≠ b)
    (x : α) (u v : List α) (h : EquivC a b (u ++ [x]) (v ++ [x])) : EquivC a b u v := by
  have hr := equivC_reverse.mp h
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append] at hr
  exact equivC_reverse.mpr (equivC_cancel_left a b hab x u.reverse v.reverse hr)

theorem ab_split_of_counts_le {α : Type} [DecidableEq α] (a b : α) (hab : a ≠ b)
    (u blk : List α) (hu : AllAB a b u) (hblk : AllAB a b blk)
    (hca : u.count a ≤ blk.count a) (hcb : u.count b ≤ blk.count b) :
    ∃ rem, AllAB a b rem ∧ EquivC a b blk (u ++ rem) ∧ EquivC a b blk (rem ++ u) := by
  let rem := List.replicate (blk.count a - u.count a) a ++ List.replicate (blk.count b - u.count b) b
  have hrem : AllAB a b rem := by
    intro z hz
    simp only [rem, List.mem_append, List.mem_replicate] at hz
    rcases hz with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  have ha_rem : rem.count a = blk.count a - u.count a := by
    simp [rem, List.count_replicate, beq_false_of_ne (Ne.symm hab)]
  have hb_rem : rem.count b = blk.count b - u.count b := by
    simp [rem, List.count_replicate, beq_false_of_ne hab]
  have hu_rem : AllAB a b (u ++ rem) := fun z hz => by
    rw [List.mem_append] at hz
    rcases hz with hz | hz
    · exact hu z hz
    · exact hrem z hz
  have hrem_u : AllAB a b (rem ++ u) := fun z hz => by
    rw [List.mem_append] at hz
    rcases hz with hz | hz
    · exact hrem z hz
    · exact hu z hz
  refine ⟨rem, hrem, ?_, ?_⟩
  · exact (abEquiv_iff_equivC a b hab blk (u ++ rem) hblk hu_rem).mp
      ⟨hblk, hu_rem, by rw [count_append_eq, ha_rem]; omega, by rw [count_append_eq, hb_rem]; omega⟩
  · exact (abEquiv_iff_equivC a b hab blk (rem ++ u) hblk hrem_u).mp
      ⟨hblk, hrem_u, by rw [count_append_eq, ha_rem]; omega, by rw [count_append_eq, hb_rem]; omega⟩

/-- Number of non-`{a, b}` separator letters in a word. -/
def nonABCount {α : Type} [DecidableEq α] (a b : α) (w : List α) : Nat :=
  (w.filter (fun x => !isAB a b x)).length

theorem nonABCount_append {α : Type} [DecidableEq α] (a b : α) (u v : List α) :
    nonABCount a b (u ++ v) = nonABCount a b u + nonABCount a b v := by
  simp [nonABCount, List.filter_append, List.length_append]

theorem nonABCount_le_length {α : Type} [DecidableEq α] (a b : α) (w : List α) :
    nonABCount a b w ≤ w.length := by
  simp [nonABCount, List.length_filter_le]

theorem nonABCount_eq_splitBlocksAux {α : Type} [DecidableEq α] (a b : α) (w : List α) :
    nonABCount a b w = (splitBlocksAux a b w).2.length := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    cases hx : isAB a b x <;>
      simp [nonABCount, splitBlocksAux, hx] at ih ⊢ <;> omega

theorem equivC_nonABCount {α : Type} [DecidableEq α] (a b : α) (hab : a ≠ b) {u v : List α}
    (h : EquivC a b u v) : nonABCount a b u = nonABCount a b v := by
  rw [nonABCount_eq_splitBlocksAux, nonABCount_eq_splitBlocksAux]
  have hB := (equivC_iff_blockEquiv a b hab u v).mp h
  exact listRel_length hB.2

theorem allAB_of_nonABCount_zero {α : Type} [DecidableEq α] {a b : α} {w : List α}
    (h : nonABCount a b w = 0) : AllAB a b w := by
  intro x hx
  apply Classical.byContradiction
  intro hnab
  have h1 : isAB a b x = false := isAB_false_iff.mpr (by simpa [not_or] using hnab)
  have hmem : x ∈ w.filter (fun z => !isAB a b z) := by
    rw [List.mem_filter]; exact ⟨hx, by simp [h1]⟩
  have hfil : w.filter (fun z => !isAB a b z) = [] := by
    apply List.eq_nil_of_length_eq_zero
    exact h
  rw [hfil] at hmem
  simp at hmem

theorem split_first_nonAB {α : Type} [DecidableEq α] {a b : α} {w : List α}
    (hpos : 0 < nonABCount a b w) :
    ∃ pre c suf, AllAB a b pre ∧ isAB a b c = false ∧ w = pre ++ [c] ++ suf := by
  induction w with
  | nil => simp [nonABCount] at hpos
  | cons x xs ih =>
    cases hx : isAB a b x
    · exact ⟨[], x, xs, fun _ h => by simp at h, hx, rfl⟩
    · have hxs : 0 < nonABCount a b xs := by
        simp only [nonABCount, List.filter_cons, hx, Bool.not_true] at hpos
        exact hpos
      rcases ih hxs with ⟨pre, c, suf, hpre, hc, rfl⟩
      refine ⟨x :: pre, c, suf, ?_, hc, rfl⟩
      intro z hz
      simp at hz
      rcases hz with rfl | hz
      · exact isAB_true_iff.mp hx
      · exact hpre z hz

theorem split_last_nonAB {α : Type} [DecidableEq α] {a b : α} {w : List α}
    (hpos : 0 < nonABCount a b w) :
    ∃ pre c suf, isAB a b c = false ∧ AllAB a b suf ∧ w = pre ++ [c] ++ suf := by
  have hrev : 0 < nonABCount a b w.reverse := by
    simpa [nonABCount, List.filter_reverse] using hpos
  rcases split_first_nonAB hrev with ⟨pre, c, suf, hpre, hc, heq⟩
  have hw := congrArg List.reverse heq
  rw [List.reverse_reverse] at hw
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.append_assoc] at hw
  refine ⟨suf.reverse, c, pre.reverse, hc, ?_, by simpa [List.append_assoc] using hw⟩
  intro z hz
  exact hpre z (by simpa using hz)

theorem split_nth_nonAB {α : Type} [DecidableEq α] {a b : α} :
    ∀ (k : Nat) (w : List α), k < nonABCount a b w →
      ∃ pre c suf, nonABCount a b pre = k ∧ isAB a b c = false ∧ w = pre ++ [c] ++ suf := by
  intro k
  induction k with
  | zero =>
    intro w hk
    rcases split_first_nonAB hk with ⟨pre, c, suf, hpre, hc, rfl⟩
    refine ⟨pre, c, suf, ?_, hc, rfl⟩
    apply Classical.byContradiction
    intro hnz
    have hpos : 0 < nonABCount a b pre := Nat.pos_of_ne_zero hnz
    rcases split_first_nonAB hpos with ⟨p0, c0, s0, _, hc0, rfl⟩
    have hmem : c0 ∈ p0 ++ [c0] ++ s0 := by simp
    have hc0ab := hpre c0 hmem
    have := isAB_false_iff.mp hc0
    rcases hc0ab with rfl | rfl <;> simp at this
  | succ k ih =>
    intro w hk
    have h0 : 0 < nonABCount a b w := by omega
    rcases split_first_nonAB h0 with ⟨p0, c0, s0, hp0, hc0, rfl⟩
    have hp0_zero : nonABCount a b p0 = 0 := by
      apply Classical.byContradiction
      intro hnz
      have hpos : 0 < nonABCount a b p0 := Nat.pos_of_ne_zero hnz
      rcases split_first_nonAB hpos with ⟨_, c', _, _, hc', heq⟩
      have hmem : c' ∈ p0 := by rw [heq]; simp
      have := isAB_false_iff.mp hc'
      rcases hp0 c' hmem with rfl | rfl <;> simp at this
    have hs0_gt : k < nonABCount a b s0 := by
      simp only [nonABCount_append, hp0_zero, Nat.zero_add] at hk
      have hc0_cnt : nonABCount a b [c0] = 1 := by simp [nonABCount, hc0]
      omega
    rcases ih s0 hs0_gt with ⟨pre, c, suf, hcnt, hc, rfl⟩
    refine ⟨p0 ++ [c0] ++ pre, c, suf, ?_, hc, by simp [List.append_assoc]⟩
    have hc0_cnt : nonABCount a b [c0] = 1 := by simp [nonABCount, hc0]
    simp only [nonABCount_append, hp0_zero, hc0_cnt, hcnt]
    omega

theorem equivC_split_at_nonAB {α : Type} [DecidableEq α] (a b : α) (hab : a ≠ b)
    {u1 v1 u2 v2 : List α} {c1 c2 : α} (hc1 : isAB a b c1 = false) (hc2 : isAB a b c2 = false)
    (hcnt : nonABCount a b u1 = nonABCount a b u2)
    (hC : EquivC a b (u1 ++ c1 :: v1) (u2 ++ c2 :: v2)) :
    EquivC a b u1 u2 ∧ c1 = c2 ∧ EquivC a b v1 v2 := by
  have hB := (equivC_iff_blockEquiv a b hab _ _).mp hC
  simp only [BlockEquiv, splitBlocksAux_append_sep a b u1 c1 hc1 v1,
    splitBlocksAux_append_sep a b u2 c2 hc2 v2] at hB
  rcases hB with ⟨hb0, hrel⟩
  have hlen : (splitBlocksAux a b u1).2.length = (splitBlocksAux a b u2).2.length := by
    rw [← nonABCount_eq_splitBlocksAux, ← nonABCount_eq_splitBlocksAux, hcnt]
  have splitRel : ∀ {l1 l2 : List (α × List α)} {p1 p2 : α × List α} {t1 t2 : List (α × List α)},
      l1.length = l2.length →
      ListRel (fun q1 q2 => q1.1 = q2.1 ∧ ABEquiv a b q1.2 q2.2) (l1 ++ p1 :: t1) (l2 ++ p2 :: t2) →
      ListRel (fun q1 q2 => q1.1 = q2.1 ∧ ABEquiv a b q1.2 q2.2) l1 l2 ∧
      (p1.1 = p2.1 ∧ ABEquiv a b p1.2 p2.2) ∧
      ListRel (fun q1 q2 => q1.1 = q2.1 ∧ ABEquiv a b q1.2 q2.2) t1 t2 := by
    intro l1
    induction l1 with
    | nil =>
      intro l2 p1 p2 t1 t2 hl hr
      cases l2 with
      | nil =>
        cases hr with
        | cons hp ht => exact ⟨ListRel.nil, hp, ht⟩
      | cons _ _ => simp at hl
    | cons x xs ih =>
      intro l2 p1 p2 t1 t2 hl hr
      cases l2 with
      | nil => simp at hl
      | cons y ys =>
        cases hr with
        | cons hxy hrest =>
          rcases ih (by simp at hl; exact hl) hrest with ⟨hl12, hp, ht⟩
          exact ⟨ListRel.cons hxy hl12, hp, ht⟩
  rcases splitRel hlen hrel with ⟨hrel_u, ⟨hc, hbv⟩, hrel_v⟩
  refine ⟨?_, hc, ?_⟩
  · exact (equivC_iff_blockEquiv a b hab u1 u2).mpr ⟨hb0, hrel_u⟩
  · exact (equivC_iff_blockEquiv a b hab v1 v2).mpr ⟨hbv, hrel_v⟩

theorem equivC_allAB_of_left {α : Type} [DecidableEq α] {a b : α} (hab : a ≠ b)
    {u v : List α} (hu : AllAB a b u) (hC : EquivC a b u v) : AllAB a b v := by
  apply allAB_of_nonABCount_zero
  rw [← equivC_nonABCount a b hab hC]
  apply Classical.byContradiction
  intro hnz
  rcases split_first_nonAB (Nat.pos_of_ne_zero hnz) with ⟨_, c, _, _, hc, heq⟩
  have hmem : c ∈ u := by rw [heq]; simp
  have := isAB_false_iff.mp hc
  rcases hu c hmem with rfl | rfl <;> simp at this

theorem allAB_length_eq_count {α : Type} [DecidableEq α] {a b : α} (hab : a ≠ b)
    {w : List α} (hw : AllAB a b w) : w.length = w.count a + w.count b := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    have hx := hw x (by simp)
    have hxs := ih (fun z hz => hw z (by simp [hz]))
    rcases hx with rfl | rfl
    · rw [List.length_cons, count_cons_eq_self, count_cons_ne (Ne.symm hab), hxs]; omega
    · rw [List.length_cons, count_cons_ne hab, count_cons_eq_self, hxs]; omega

theorem equivC_blocks_bound_sum {α : Type} [DecidableEq α] (a b : α)
    (L : Nat) (w : List α)
    (hN : nonABCount a b w ≤ 2 * L)
    (hb0 : (splitBlocksAux a b w).1.length ≤ 2 * L)
    (hlast : ∀ c blk, (splitBlocksAux a b w).2 ≠ [] →
      (splitBlocksAux a b w).2.getLast? = some (c, blk) → blk.length ≤ 2 * L)
    (hmid : ∀ i (hi : i + 1 < (splitBlocksAux a b w).2.length),
      ((splitBlocksAux a b w).2[i]).2.length ≤ L) :
    w.length ≤ 2 * L * L + 5 * L := by
  have hw : w = reassemble (splitBlocksAux a b w) := (reassemble_splitBlocksAux a b w).symm
  rw [hw]
  simp only [reassemble, List.length_append]
  have hlen : ∀ (rest : List (α × List α)),
      (∀ i (hi : i + 1 < rest.length), rest[i].2.length ≤ L) →
      (rest ≠ [] → ∀ p, rest.getLast? = some p → p.2.length ≤ 2 * L) →
      (rest.foldr (fun (c, blk) acc => c :: blk ++ acc) []).length ≤
        rest.length + (if rest.length = 0 then 0 else (rest.length - 1) * L + 2 * L) := by
    intro rest
    induction rest with
    | nil =>
      intro _ _
      simp
    | cons p rest ih =>
      intro hm hl
      cases rest with
      | nil =>
        simp only [List.foldr_cons, List.foldr_nil, List.length_cons, List.length_nil,
          List.length_append, Nat.zero_add, Nat.sub_self, Nat.zero_mul]
        have h10 : (1 : Nat) ≠ 0 := by omega
        simp only [h10, ↓reduceIte]
        have hp : p.2.length ≤ 2 * L := hl (by simp) p (by simp)
        omega
      | cons q qs =>
        have hih := ih
          (fun i hi => hm (i + 1) (by simp only [List.length_cons] at hi ⊢; omega))
          (fun _ p' hp' => hl (by simp) p' (by simpa using hp'))
        have hpL : p.2.length ≤ L := hm 0 (by simp)
        simp only [List.foldr_cons, List.length_cons, List.length_append] at hih ⊢
        have hpos : qs.length + 1 ≠ 0 := by omega
        simp only [hpos, ↓reduceIte] at hih
        have hpos2 : qs.length + 1 + 1 ≠ 0 := by omega
        simp only [hpos2, ↓reduceIte]
        have hmul : (qs.length + 1 + 1 - 1) * L = L + (qs.length + 1 - 1) * L := by
          simp only [Nat.add_sub_cancel, Nat.succ_mul]
          omega
        omega
  have hrest := hlen (splitBlocksAux a b w).2 hmid (fun hne p hp => hlast p.1 p.2 hne hp)
  rw [← nonABCount_eq_splitBlocksAux] at hrest
  cases hN0 : nonABCount a b w with
  | zero =>
    rw [hN0] at hrest
    simp only [↓reduceIte] at hrest
    omega
  | succ m =>
    rw [hN0] at hrest
    have hm_ne : m + 1 ≠ 0 := by omega
    simp only [hm_ne, ↓reduceIte, Nat.add_sub_cancel] at hrest
    have hmle : m ≤ 2 * L - 1 := by omega
    have hmul : m * L ≤ (2 * L - 1) * L := Nat.mul_le_mul_right L hmle
    have h2L : 1 ≤ 2 * L := by omega
    have hL2 : (2 * L - 1) * L + L = 2 * L * L := by
      calc (2 * L - 1) * L + L = (2 * L - 1 + 1) * L := by rw [Nat.add_mul, Nat.one_mul]
      _ = 2 * L * L := by rw [Nat.sub_add_cancel h2L]
    omega

theorem splitBlocksAux_allAB_eq {α : Type} [DecidableEq α] (a b : α) (w : List α)
    (hw : AllAB a b w) : splitBlocksAux a b w = (w, []) := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    have hx : isAB a b x = true := isAB_true_iff.mpr (hw x (by simp))
    have hxs : AllAB a b xs := fun z hz => hw z (by simp [hz])
    simp [splitBlocksAux, hx, ih hxs]

theorem splitBlocksAux_get_ith {α : Type} [DecidableEq α] (a b : α) (w pre blk suf : List α)
    (ck ck1 : α) (hck : isAB a b ck = false) (hck1 : isAB a b ck1 = false)
    (hblk : AllAB a b blk) (i : Nat) (hpre : nonABCount a b pre = i)
    (hw : w = pre ++ [ck] ++ blk ++ [ck1] ++ suf) :
    ∃ hi : i + 1 < (splitBlocksAux a b w).2.length,
      (splitBlocksAux a b w).2[i] = (ck, blk) := by
  have hw' : w = pre ++ ck :: (blk ++ ck1 :: suf) := by
    rw [hw]; simp [List.append_assoc]
  subst hw'
  simp only [splitBlocksAux_append_sep a b pre ck hck (blk ++ ck1 :: suf),
    splitBlocksAux_append_sep a b blk ck1 hck1 suf, splitBlocksAux_allAB_eq a b blk hblk]
  have hlen : (splitBlocksAux a b pre).2.length = i := by
    rw [← nonABCount_eq_splitBlocksAux, hpre]
  have hi : i + 1 < ((splitBlocksAux a b pre).2 ++ (ck, blk) :: (ck1, (splitBlocksAux a b suf).1) :: (splitBlocksAux a b suf).2).length := by
    simp [hlen]
  refine ⟨hi, ?_⟩
  have hget : ∀ (l1 l2 : List (α × List α)) (x : α × List α),
      (l1 ++ x :: l2)[l1.length]'(by simp) = x := by
    intro l1 l2 x
    induction l1 with
    | nil => simp
    | cons _ _ ih => simp [ih]
  simp [hlen]

theorem step_reverse_iff {α : Type} {R : SRS α} {u v : List α} :
    Step R u v ↔
      Step (R.map (fun r => { lhs := r.lhs.reverse, rhs := r.rhs.reverse })) u.reverse v.reverse := by
  constructor
  · intro h
    cases h with
    | mk p s r hr =>
      simpa [List.reverse_append, List.append_assoc] using
        Step.mk s.reverse p.reverse { lhs := r.lhs.reverse, rhs := r.rhs.reverse }
          (List.mem_map.mpr ⟨r, hr, rfl⟩)
  · intro h
    generalize hur : u.reverse = ur at h
    generalize hvr : v.reverse = vr at h
    cases h with
    | mk p s r' hr' =>
      rcases List.mem_map.mp hr' with ⟨r, hr, heqr⟩
      subst heqr
      have hu : u = s.reverse ++ r.lhs ++ p.reverse := by
        have := congrArg List.reverse hur
        simpa [List.reverse_append, List.append_assoc] using this
      have hv : v = s.reverse ++ r.rhs ++ p.reverse := by
        have := congrArg List.reverse hvr
        simpa [List.reverse_append, List.append_assoc] using this
      rw [hu, hv]
      exact Step.mk s.reverse p.reverse r hr

/-- Every rule in `R` contains at least one non-`{a, b}` anchor letter on its LHS. -/
def AnchoredRules {α : Type} (R : SRS α) (a b : α) : Prop :=
  ∀ r ∈ R, ¬ AllAB a b r.lhs

/-- Every rule in `R` either contains a non-`{a, b}` anchor letter on its LHS,
or its RHS is also purely over `{a, b}` (allowing safe commutative-submonoid rules). -/
def SafeUnanchoredRules {α : Type} (R : SRS α) (a b : α) : Prop :=
  ∀ r ∈ R, AllAB a b r.lhs → AllAB a b r.rhs

theorem anchoredRules_safe {α : Type} {R : SRS α} {a b : α} (hAnc : AnchoredRules R a b) :
    SafeUnanchoredRules R a b :=
  fun r hr hAll => False.elim (hAnc r hr hAll)

theorem outer_left_extract {α : Type} [DecidableEq α] (a b : α) (hab : a ≠ b)
    (R : SRS α) (hSafe : SafeUnanchoredRules R a b) (q t : List α) (rl : Rule α) (hrl : rl ∈ R) :
    ∃ u0, AllAB a b u0 ∧ u0.length ≤ rl.lhs.length ∧
      (∀ x, (x = a ∨ x = b) → (splitBlocksAux a b (q ++ rl.lhs ++ t)).1.count x > u0.count x →
        ∃ w' u', Step R w' u' ∧ EquivC a b (q ++ rl.lhs ++ t) (x :: w') ∧ EquivC a b (q ++ rl.rhs ++ t) (x :: u')) := by
  by_cases hq : 0 < nonABCount a b q
  · rcases split_first_nonAB hq with ⟨pre, c, post, hpre, hc, hqeq⟩
    have hsp : (splitBlocksAux a b (q ++ rl.lhs ++ t)).1 = pre := by
      have h1 : q ++ rl.lhs ++ t = pre ++ c :: (post ++ rl.lhs ++ t) := by
        rw [hqeq]; simp [List.append_assoc]
      rw [h1, splitBlocksAux_append_sep a b pre c hc, splitBlocksAux_allAB_eq a b pre hpre]
    refine ⟨[], fun _ h => by simp at h, by simp, ?_⟩
    intro x hx hgt
    rw [hsp] at hgt
    have h1x : AllAB a b [x] := fun z hz => by simp at hz; subst hz; exact hx
    have hcnt : [x].count a ≤ pre.count a ∧ [x].count b ≤ pre.count b := by
      rcases hx with rfl | rfl <;> simp [hab, Ne.symm hab, List.count_nil] at hgt ⊢ <;> omega
    rcases ab_split_of_counts_le a b hab [x] pre h1x hpre hcnt.1 hcnt.2 with ⟨rem, _, hremC, _⟩
    refine ⟨rem ++ [c] ++ post ++ rl.lhs ++ t, rem ++ [c] ++ post ++ rl.rhs ++ t,
      by simpa [List.append_assoc] using Step.mk (rem ++ [c] ++ post) t rl hrl, ?_, ?_⟩
    · rw [hqeq]
      simpa [List.append_assoc] using equivC_append_right ([c] ++ post ++ rl.lhs ++ t) hremC
    · rw [hqeq]
      simpa [List.append_assoc] using equivC_append_right ([c] ++ post ++ rl.rhs ++ t) hremC
  · have hq0 : nonABCount a b q = 0 := Nat.eq_zero_of_not_pos hq
    have hqAB : AllAB a b q := allAB_of_nonABCount_zero hq0
    by_cases hrl_nab : 0 < nonABCount a b rl.lhs
    · rcases split_first_nonAB hrl_nab with ⟨u0, c, r_suf, hu0, hc, hrleq⟩
      have hu0_len : u0.length ≤ rl.lhs.length := by
        rw [hrleq]; simp [List.length_append]
      have hsp : (splitBlocksAux a b (q ++ rl.lhs ++ t)).1 = q ++ u0 := by
        have h1 : q ++ rl.lhs ++ t = (q ++ u0) ++ c :: (r_suf ++ t) := by
          rw [hrleq]; simp [List.append_assoc]
        have hqu0 : AllAB a b (q ++ u0) := fun z hz => by
          rw [List.mem_append] at hz; rcases hz with hz | hz; exact hqAB z hz; exact hu0 z hz
        rw [h1, splitBlocksAux_append_sep a b (q ++ u0) c hc, splitBlocksAux_allAB_eq a b (q ++ u0) hqu0]
      refine ⟨u0, hu0, hu0_len, ?_⟩
      intro x hx hgt
      rw [hsp, count_append_eq] at hgt
      have hqx : 0 < q.count x := by omega
      have h1x : AllAB a b [x] := fun z hz => by simp at hz; subst hz; exact hx
      have hcnt : [x].count a ≤ q.count a ∧ [x].count b ≤ q.count b := by
        cases hx with
        | inl hxa =>
          subst hxa
          have h1 : [x].count x = 1 := by simp
          have h2 : [x].count b = 0 := by simp [hab]
          rw [h1, h2]; omega
        | inr hxb =>
          subst hxb
          have h1 : [x].count a = 0 := by simp [Ne.symm hab]
          have h2 : [x].count x = 1 := by simp
          rw [h1, h2]; omega
      rcases ab_split_of_counts_le a b hab [x] q h1x hqAB hcnt.1 hcnt.2 with ⟨rem, _, hremC, _⟩
      refine ⟨rem ++ rl.lhs ++ t, rem ++ rl.rhs ++ t, Step.mk rem t rl hrl, ?_, ?_⟩
      · simpa [List.append_assoc] using equivC_append_right (rl.lhs ++ t) hremC
      · simpa [List.append_assoc] using equivC_append_right (rl.rhs ++ t) hremC
    · have hrl_0 : nonABCount a b rl.lhs = 0 := Nat.eq_zero_of_not_pos hrl_nab
      have hrl_AB : AllAB a b rl.lhs := allAB_of_nonABCount_zero hrl_0
      have hrhs_AB : AllAB a b rl.rhs := hSafe rl hrl hrl_AB
      have hqrl_AB : AllAB a b (q ++ rl.lhs) := fun z hz => by
        rw [List.mem_append] at hz; rcases hz with hz | hz; exact hqAB z hz; exact hrl_AB z hz
      have hsplit_t : ∃ t0 t_tail, AllAB a b t0 ∧ t = t0 ++ t_tail ∧
          (splitBlocksAux a b (q ++ rl.lhs ++ t)).1 = q ++ rl.lhs ++ t0 := by
        by_cases ht : 0 < nonABCount a b t
        · rcases split_first_nonAB ht with ⟨t0, ct, tpost, ht0, hct, hteq⟩
          refine ⟨t0, ct :: tpost, ht0, by simpa [List.append_assoc] using hteq, ?_⟩
          have h1 : q ++ rl.lhs ++ t = (q ++ rl.lhs ++ t0) ++ ct :: tpost := by
            rw [hteq]; simp [List.append_assoc]
          have hall : AllAB a b (q ++ rl.lhs ++ t0) := fun z hz => by
            rw [List.mem_append] at hz; rcases hz with hz | hz; exact hqrl_AB z hz; exact ht0 z hz
          rw [h1, splitBlocksAux_append_sep a b (q ++ rl.lhs ++ t0) ct hct,
              splitBlocksAux_allAB_eq a b (q ++ rl.lhs ++ t0) hall]
        · have htAB : AllAB a b t := allAB_of_nonABCount_zero (Nat.eq_zero_of_not_pos ht)
          refine ⟨t, [], htAB, (List.append_nil t).symm, ?_⟩
          have hall : AllAB a b (q ++ rl.lhs ++ t) := fun z hz => by
            rw [List.mem_append] at hz; rcases hz with hz | hz; exact hqrl_AB z hz; exact htAB z hz
          exact congrArg Prod.fst (splitBlocksAux_allAB_eq a b (q ++ rl.lhs ++ t) hall)
      rcases hsplit_t with ⟨t0, t_tail, ht0_AB, ht_eq, hsp⟩
      refine ⟨rl.lhs, hrl_AB, Nat.le_refl _, ?_⟩
      intro x hx hgt
      rw [hsp, count_append_eq, count_append_eq] at hgt
      have h1x : AllAB a b [x] := fun z hz => by simp at hz; subst hz; exact hx
      by_cases hqx_pos : 0 < q.count x
      · have hcnt : [x].count a ≤ q.count a ∧ [x].count b ≤ q.count b := by
          cases hx with
          | inl hxa =>
            subst hxa
            have h1 : [x].count x = 1 := by simp
            have h2 : [x].count b = 0 := by simp [hab]
            rw [h1, h2]; omega
          | inr hxb =>
            subst hxb
            have h1 : [x].count a = 0 := by simp [Ne.symm hab]
            have h2 : [x].count x = 1 := by simp
            rw [h1, h2]; omega
        rcases ab_split_of_counts_le a b hab [x] q h1x hqAB hcnt.1 hcnt.2 with ⟨rem, _, hremC, _⟩
        refine ⟨rem ++ rl.lhs ++ t, rem ++ rl.rhs ++ t, Step.mk rem t rl hrl, ?_, ?_⟩
        · simpa [List.append_assoc] using equivC_append_right (rl.lhs ++ t) hremC
        · simpa [List.append_assoc] using equivC_append_right (rl.rhs ++ t) hremC
      · have ht0x_pos : 0 < t0.count x := by omega
        have hcnt : [x].count a ≤ t0.count a ∧ [x].count b ≤ t0.count b := by
          cases hx with
          | inl hxa =>
            subst hxa
            have h1 : [x].count x = 1 := by simp
            have h2 : [x].count b = 0 := by simp [hab]
            rw [h1, h2]; omega
          | inr hxb =>
            subst hxb
            have h1 : [x].count a = 0 := by simp [Ne.symm hab]
            have h2 : [x].count x = 1 := by simp
            rw [h1, h2]; omega
        rcases ab_split_of_counts_le a b hab [x] t0 h1x ht0_AB hcnt.1 hcnt.2 with ⟨rem, _, hremC_front, _⟩
        have hqrl_rhs_AB : AllAB a b (q ++ rl.rhs) := fun z hz => by
          rw [List.mem_append] at hz; rcases hz with hz | hz; exact hqAB z hz; exact hrhs_AB z hz
        have comm_left : ∀ {pre : List α}, AllAB a b pre → EquivC a b (pre ++ [x]) ([x] ++ pre) := by
          intro pre hpre_AB
          have h1 : AllAB a b (pre ++ [x]) := fun z hz => by
            rw [List.mem_append] at hz; rcases hz with hz | hz; exact hpre_AB z hz; exact h1x z hz
          have h2 : AllAB a b ([x] ++ pre) := fun z hz => by
            rw [List.mem_append] at hz; rcases hz with hz | hz; exact h1x z hz; exact hpre_AB z hz
          exact (abEquiv_iff_equivC a b hab _ _ h1 h2).mp
            ⟨h1, h2, by rw [count_append_eq, count_append_eq, Nat.add_comm],
                     by rw [count_append_eq, count_append_eq, Nat.add_comm]⟩
        refine ⟨q ++ rl.lhs ++ rem ++ t_tail, q ++ rl.rhs ++ rem ++ t_tail,
          by simpa [List.append_assoc] using Step.mk q (rem ++ t_tail) rl hrl, ?_, ?_⟩
        · have hstep1 : EquivC a b (q ++ rl.lhs ++ t) ((q ++ rl.lhs ++ [x]) ++ (rem ++ t_tail)) := by
            rw [ht_eq]
            simpa [List.append_assoc] using
              equivC_append_left (q ++ rl.lhs) (equivC_append_right t_tail hremC_front)
          have hstep2 : EquivC a b ((q ++ rl.lhs ++ [x]) ++ (rem ++ t_tail))
              (x :: (q ++ rl.lhs ++ rem ++ t_tail)) := by
            simpa [List.append_assoc] using equivC_append_right (rem ++ t_tail) (comm_left hqrl_AB)
          exact equivC_trans hstep1 hstep2
        · have hstep1 : EquivC a b (q ++ rl.rhs ++ t) ((q ++ rl.rhs ++ [x]) ++ (rem ++ t_tail)) := by
            rw [ht_eq]
            simpa [List.append_assoc] using
              equivC_append_left (q ++ rl.rhs) (equivC_append_right t_tail hremC_front)
          have hstep2 : EquivC a b ((q ++ rl.rhs ++ [x]) ++ (rem ++ t_tail))
              (x :: (q ++ rl.rhs ++ rem ++ t_tail)) := by
            simpa [List.append_assoc] using equivC_append_right (rem ++ t_tail) (comm_left hqrl_rhs_AB)
          exact equivC_trans hstep1 hstep2

/-- **Open Problem 42(2) — Safe-Unanchored Bridge-Free Bounded-Counterexample Theorem**:
For any strictly length-reducing, safe-unanchored (`AllAB a b r.lhs → AllAB a b r.rhs`),
bridge-free SRS `R` with `a ≠ b`, if `R ∪ {ab ↔ ba}` is non-confluent, then there exists a
non-joinable modulo-`C` peak `(w1, w2, u, v)` of total length at most `2 * L^2 + 5 * L`,
where `L = maxLhsLen R`. Consequently, confluence modulo `{ab ↔ ba}` (and uniqueness of
normal forms modulo `C`) is decidable for all safe-unanchored bridge-free strictly
length-reducing SRSs, including systems with commutative-submonoid rules over `{a, b}`. -/
theorem bridge_free_safe_unanchored_bounded_counterexample {α : Type} [DecidableEq α] {R : SRS α}
    (hSLR : StrictlyLengthReducing R) (a b : α) (hab : a ≠ b)
    (hSafe : SafeUnanchoredRules R a b) (hBF : BridgeFree R a b)
    (hNC : ¬ Confluent (R ++ commRules a b)) :
    ∃ w1 w2 u v, Step R w1 u ∧ EquivC a b w1 w2 ∧ Step R w2 v ∧
      ¬ Joinable (R ++ commRules a b) u v ∧
      w1.length ≤ 2 * maxLhsLen R * maxLhsLen R + 5 * maxLhsLen R := by
  let Bad (n : Nat) : Prop :=
    ∃ w1 w2 u v, w1.length = n ∧ Step R w1 u ∧ EquivC a b w1 w2 ∧ Step R w2 v ∧
      ¬ Joinable (R ++ commRules a b) u v
  have hex : ∃ n, Bad n := by
    apply Classical.byContradiction
    intro hno
    apply hNC
    apply modulo_newman_length_reducing hSLR a b
    intro w1 w2 u v h1 hC h2
    apply Classical.byContradiction
    intro hnj
    exact hno ⟨w1.length, w1, w2, u, v, rfl, h1, hC, h2, hnj⟩
  rcases well_order_nat Bad hex with ⟨nmin, ⟨w1, w2, u, v, hw1len, hu, hC, hv, hnj⟩, hmin⟩
  have no_shorter : ∀ w1' w2' u' v', w1'.length < nmin →
      Step R w1' u' → EquivC a b w1' w2' → Step R w2' v' →
      Joinable (R ++ commRules a b) u' v' := by
    intro w1' w2' u' v' hlt h1' hC' h2'
    apply Classical.byContradiction
    intro hnj'
    exact hmin w1'.length hlt ⟨w1', w2', u', v', rfl, h1', hC', h2', hnj'⟩
  cases hu with
  | mk p1 s1 r1 hr1 =>
    cases hv with
    | mk p2 s2 r2 hr2 =>
      have peel_left : ∀ (x : α) (w1' w2' u' v' : List α),
          Step R w1' u' → Step R w2' v' →
          EquivC a b (p1 ++ r1.lhs ++ s1) (x :: w1') →
          EquivC a b (p1 ++ r1.rhs ++ s1) (x :: u') →
          EquivC a b (p2 ++ r2.lhs ++ s2) (x :: w2') →
          EquivC a b (p2 ++ r2.rhs ++ s2) (x :: v') → False := by
        intro x w1' w2' u' v' h1' h2' hc1 hc1u hc2 hc2v
        have hC' : EquivC a b w1' w2' :=
          equivC_cancel_left a b hab x w1' w2' (equivC_trans (equivC_symm hc1) (equivC_trans hC hc2))
        have hlt : w1'.length < nmin := by
          have := equivC_length hc1; simp only [List.length_cons] at this; rw [← hw1len]; omega
        rcases no_shorter w1' w2' u' v' hlt h1' hC' h2' with ⟨m, hm1, hm2⟩
        apply hnj
        refine ⟨x :: m, ?_, ?_⟩
        · exact steps_trans (equivC_to_stepsR' hc1u) (steps_append_left [x] hm1)
        · exact steps_trans (equivC_to_stepsR' hc2v) (steps_append_left [x] hm2)
      have peel_right : ∀ (x : α) (w1' w2' u' v' : List α),
          Step R w1' u' → Step R w2' v' →
          EquivC a b (p1 ++ r1.lhs ++ s1) (w1' ++ [x]) →
          EquivC a b (p1 ++ r1.rhs ++ s1) (u' ++ [x]) →
          EquivC a b (p2 ++ r2.lhs ++ s2) (w2' ++ [x]) →
          EquivC a b (p2 ++ r2.rhs ++ s2) (v' ++ [x]) → False := by
        intro x w1' w2' u' v' h1' h2' hc1 hc1u hc2 hc2v
        have hC' : EquivC a b w1' w2' :=
          equivC_cancel_right a b hab x w1' w2' (equivC_trans (equivC_symm hc1) (equivC_trans hC hc2))
        have hlt : w1'.length < nmin := by
          have := equivC_length hc1; rw [hw1len] at this; simp only [List.length_append, List.length_cons, List.length_nil] at this; omega
        rcases no_shorter w1' w2' u' v' hlt h1' hC' h2' with ⟨m, hm1, hm2⟩
        apply hnj
        refine ⟨m ++ [x], ?_, ?_⟩
        · exact steps_trans (equivC_to_stepsR' hc1u) (steps_append_right [x] hm1)
        · exact steps_trans (equivC_to_stepsR' hc2v) (steps_append_right [x] hm2)
      let i1 := nonABCount a b p1
      let k1 := nonABCount a b r1.lhs
      let j1 := i1 + k1
      let i2 := nonABCount a b p2
      let k2 := nonABCount a b r2.lhs
      let j2 := i2 + k2
      let N := nonABCount a b (p1 ++ r1.lhs ++ s1)
      have hN2 : N = nonABCount a b (p2 ++ r2.lhs ++ s2) := equivC_nonABCount a b hab hC
      have hN1_sum : N = j1 + nonABCount a b s1 := by
        simp [N, j1, i1, k1, nonABCount_append, Nat.add_assoc]
      have hN2_sum : N = j2 + nonABCount a b s2 := by
        rw [hN2]; simp [j2, i2, k2, nonABCount_append, Nat.add_assoc]
      have hL1 : r1.lhs.length ≤ maxLhsLen R := mem_le_maxLhsLen R r1 hr1
      have hL2 : r2.lhs.length ≤ maxLhsLen R := mem_le_maxLhsLen R r2 hr2
      have hk1L : k1 ≤ maxLhsLen R := Nat.le_trans (nonABCount_le_length a b r1.lhs) hL1
      have hk2L : k2 ≤ maxLhsLen R := Nat.le_trans (nonABCount_le_length a b r2.lhs) hL2
      -- 1. Left outer separator peeling: i1 = 0 ∨ i2 = 0
      have hi_zero : i1 = 0 ∨ i2 = 0 := by
        apply Classical.byContradiction
        intro hnot
        have hi1 : 0 < i1 := Nat.pos_of_ne_zero (fun h => hnot (Or.inl h))
        have hi2 : 0 < i2 := Nat.pos_of_ne_zero (fun h => hnot (Or.inr h))
        rcases split_first_nonAB hi1 with ⟨pre1, c1, post1, hpre1, hc1, hp1⟩
        rcases split_first_nonAB hi2 with ⟨pre2, c2, post2, hpre2, hc2, hp2⟩
        have hC_split : EquivC a b (pre1 ++ c1 :: (post1 ++ r1.lhs ++ s1))
            (pre2 ++ c2 :: (post2 ++ r2.lhs ++ s2)) := by
          simpa [hp1, hp2, List.append_assoc] using hC
        have hp1_0 : nonABCount a b pre1 = 0 := by
          apply Classical.byContradiction
          intro hnz
          rcases split_first_nonAB (Nat.pos_of_ne_zero hnz) with ⟨_, cx, _, _, hcx, heq⟩
          have hmem : cx ∈ pre1 := by rw [heq]; simp
          have := isAB_false_iff.mp hcx
          rcases hpre1 cx hmem with rfl | rfl <;> simp at this
        have hp2_0 : nonABCount a b pre2 = 0 := by
          apply Classical.byContradiction
          intro hnz
          rcases split_first_nonAB (Nat.pos_of_ne_zero hnz) with ⟨_, cx, _, _, hcx, heq⟩
          have hmem : cx ∈ pre2 := by rw [heq]; simp
          have := isAB_false_iff.mp hcx
          rcases hpre2 cx hmem with rfl | rfl <;> simp at this
        rcases equivC_split_at_nonAB a b hab hc1 hc2 (by omega) hC_split with ⟨hpreC, rfl, hrestC⟩
        cases pre1 with
        | nil =>
          have hlen2 : pre2.length = 0 := (equivC_length hpreC).symm
          have hpre2_nil : pre2 = [] := List.eq_nil_of_length_eq_zero hlen2
          subst hpre2_nil
          apply peel_left c1 (post1 ++ r1.lhs ++ s1) (post2 ++ r2.lhs ++ s2)
            (post1 ++ r1.rhs ++ s1) (post2 ++ r2.rhs ++ s2)
            (Step.mk post1 s1 r1 hr1) (Step.mk post2 s2 r2 hr2)
          · rw [hp1]; simp [List.append_assoc]; exact equivC_refl a b _
          · rw [hp1]; simp [List.append_assoc]; exact equivC_refl a b _
          · rw [hp2]; simp [List.append_assoc]; exact equivC_refl a b _
          · rw [hp2]; simp [List.append_assoc]; exact equivC_refl a b _
        | cons x xs =>
          have hxab : x = a ∨ x = b := hpre1 x (by simp)
          have h1x : AllAB a b [x] := fun z hz => by simp at hz; subst hz; exact hxab
          have hc1x : [x].count a ≤ pre2.count a ∧ [x].count b ≤ pre2.count b := by
            have hcnt := equivC_count_ab a b hpreC
            rw [← hcnt.1, ← hcnt.2]
            simp only [List.count_cons, List.count_nil]
            rcases hxab with rfl | rfl <;> simp [hab, Ne.symm hab] <;> omega
          rcases ab_split_of_counts_le a b hab [x] pre2 h1x hpre2 hc1x.1 hc1x.2 with
            ⟨rem2, _, hrem2C, _⟩
          apply peel_left x (xs ++ [c1] ++ post1 ++ r1.lhs ++ s1)
            (rem2 ++ [c1] ++ post2 ++ r2.lhs ++ s2)
            (xs ++ [c1] ++ post1 ++ r1.rhs ++ s1)
            (rem2 ++ [c1] ++ post2 ++ r2.rhs ++ s2)
            (by simpa [List.append_assoc] using Step.mk (xs ++ [c1] ++ post1) s1 r1 hr1)
            (by simpa [List.append_assoc] using Step.mk (rem2 ++ [c1] ++ post2) s2 r2 hr2)
          · rw [hp1]; simp [List.append_assoc]; exact equivC_refl a b _
          · rw [hp1]; simp [List.append_assoc]; exact equivC_refl a b _
          · rw [hp2]
            simpa [List.append_assoc] using equivC_append_right ([c1] ++ post2 ++ r2.lhs ++ s2) hrem2C
          · rw [hp2]
            simpa [List.append_assoc] using equivC_append_right ([c1] ++ post2 ++ r2.rhs ++ s2) hrem2C
      -- 2. Right outer separator peeling: j1 = N ∨ j2 = N
      have hj_N : j1 = N ∨ j2 = N := by
        apply Classical.byContradiction
        intro hnot
        have hs1_pos : 0 < nonABCount a b s1 := by omega
        have hs2_pos : 0 < nonABCount a b s2 := by omega
        rcases split_last_nonAB hs1_pos with ⟨pre1, c1, suf1, hc1, hsuf1, hs1⟩
        rcases split_last_nonAB hs2_pos with ⟨pre2, c2, suf2, hc2, hsuf2, hs2⟩
        have hsuf1_0 : nonABCount a b suf1 = 0 := by
          apply Classical.byContradiction
          intro hnz
          rcases split_first_nonAB (Nat.pos_of_ne_zero hnz) with ⟨_, cx, _, _, hcx, heq⟩
          have hmem : cx ∈ suf1 := by rw [heq]; simp
          have := isAB_false_iff.mp hcx
          rcases hsuf1 cx hmem with rfl | rfl <;> simp at this
        have hsuf2_0 : nonABCount a b suf2 = 0 := by
          apply Classical.byContradiction
          intro hnz
          rcases split_first_nonAB (Nat.pos_of_ne_zero hnz) with ⟨_, cx, _, _, hcx, heq⟩
          have hmem : cx ∈ suf2 := by rw [heq]; simp
          have := isAB_false_iff.mp hcx
          rcases hsuf2 cx hmem with rfl | rfl <;> simp at this
        have hC_split : EquivC a b ((p1 ++ r1.lhs ++ pre1) ++ c1 :: suf1)
            ((p2 ++ r2.lhs ++ pre2) ++ c2 :: suf2) := by
          simpa [hs1, hs2, List.append_assoc] using hC
        have hcnt_left : nonABCount a b (p1 ++ r1.lhs ++ pre1) = nonABCount a b (p2 ++ r2.lhs ++ pre2) := by
          have h1 : N = nonABCount a b (p1 ++ r1.lhs ++ pre1) + 1 + 0 := by
            rw [hN1_sum, hs1, ← hsuf1_0]; simp [nonABCount, hc1, j1, i1, k1]; omega
          have h2 : N = nonABCount a b (p2 ++ r2.lhs ++ pre2) + 1 + 0 := by
            rw [hN2_sum, hs2, ← hsuf2_0]; simp [nonABCount, hc2, j2, i2, k2]; omega
          omega
        rcases equivC_split_at_nonAB a b hab hc1 hc2 hcnt_left hC_split with ⟨_, rfl, hsufC⟩
        cases hrev1 : suf1.reverse with
        | nil =>
          have hsuf1_nil : suf1 = [] := List.reverse_eq_nil_iff.mp hrev1
          have hlen2 : suf2.length = 0 := (equivC_length hsufC).symm.trans (by simp [hsuf1_nil])
          have hsuf2_nil : suf2 = [] := List.eq_nil_of_length_eq_zero hlen2
          subst hsuf1_nil; subst hsuf2_nil
          apply peel_right c1 (p1 ++ r1.lhs ++ pre1) (p2 ++ r2.lhs ++ pre2)
            (p1 ++ r1.rhs ++ pre1) (p2 ++ r2.rhs ++ pre2)
            (Step.mk p1 pre1 r1 hr1) (Step.mk p2 pre2 r2 hr2)
          · rw [hs1]; simp [List.append_assoc]; exact equivC_refl a b _
          · rw [hs1]; simp [List.append_assoc]; exact equivC_refl a b _
          · rw [hs2]; simp [List.append_assoc]; exact equivC_refl a b _
          · rw [hs2]; simp [List.append_assoc]; exact equivC_refl a b _
        | cons x xs =>
          have hx_mem : x ∈ suf1 := by
            rw [← List.mem_reverse, hrev1]; simp
          have hsuf1_eq : suf1 = xs.reverse ++ [x] := by
            simpa [List.reverse_cons] using congrArg List.reverse hrev1
          have hxab : x = a ∨ x = b := hsuf1 x hx_mem
          have h1x : AllAB a b [x] := fun z hz => by simp at hz; subst hz; exact hxab
          have hc1x : [x].count a ≤ suf2.count a ∧ [x].count b ≤ suf2.count b := by
            have hcnt := equivC_count_ab a b hsufC
            rw [← hcnt.1, ← hcnt.2, hsuf1_eq, count_append_eq]
            simp only [List.count_cons, List.count_nil]
            rcases hxab with rfl | rfl <;> simp [hab, Ne.symm hab] <;> omega
          rcases ab_split_of_counts_le a b hab [x] suf2 h1x hsuf2 hc1x.1 hc1x.2 with
            ⟨rem2, _, _, hrem2C⟩
          apply peel_right x (p1 ++ r1.lhs ++ pre1 ++ [c1] ++ xs.reverse)
            (p2 ++ r2.lhs ++ pre2 ++ [c1] ++ rem2)
            (p1 ++ r1.rhs ++ pre1 ++ [c1] ++ xs.reverse)
            (p2 ++ r2.rhs ++ pre2 ++ [c1] ++ rem2)
            (by simpa [List.append_assoc] using Step.mk p1 (pre1 ++ [c1] ++ xs.reverse) r1 hr1)
            (by simpa [List.append_assoc] using Step.mk p2 (pre2 ++ [c1] ++ rem2) r2 hr2)
          · rw [hs1, hsuf1_eq]; simp [List.append_assoc]; exact equivC_refl a b _
          · rw [hs1, hsuf1_eq]; simp [List.append_assoc]; exact equivC_refl a b _
          · rw [hs2]
            simpa [List.append_assoc] using equivC_append_left (p2 ++ r2.lhs ++ pre2 ++ [c1]) hrem2C
          · rw [hs2]
            simpa [List.append_assoc] using equivC_append_left (p2 ++ r2.rhs ++ pre2 ++ [c1]) hrem2C
      -- 3. Disjoint separator intervals (j1 < i2 or j2 < i1) are impossible
      have hdisj_sep : ¬ (j1 < i2) ∧ ¬ (j2 < i1) := by
        have one_dir : ∀ (q1 t1 : List α) (rl1 : Rule α) (hrl1 : rl1 ∈ R)
            (q2 t2 : List α) (rl2 : Rule α) (hrl2 : rl2 ∈ R),
            EquivC a b (q1 ++ rl1.lhs ++ t1) (q2 ++ rl2.lhs ++ t2) →
            nonABCount a b q1 + nonABCount a b rl1.lhs < nonABCount a b q2 →
            Joinable (R ++ commRules a b) (q1 ++ rl1.rhs ++ t1) (q2 ++ rl2.rhs ++ t2) := by
          intro q1 t1 rl1 hrl1 q2 t2 rl2 hrl2 hC12 hlt
          let k := nonABCount a b q1 + nonABCount a b rl1.lhs
          have hk_lt : k < nonABCount a b (q1 ++ rl1.lhs ++ t1) := by
            have htot : nonABCount a b (q1 ++ rl1.lhs ++ t1) = nonABCount a b (q2 ++ rl2.lhs ++ t2) :=
              equivC_nonABCount a b hab hC12
            rw [htot]
            simp only [nonABCount_append]
            omega
          have hk_lt2 : k < nonABCount a b q2 := hlt
          rcases split_nth_nonAB k (q1 ++ rl1.lhs ++ t1) hk_lt with ⟨pre1, c1, suf1, hcnt1, hc1, heq1⟩
          rcases split_nth_nonAB k q2 hk_lt2 with ⟨pre2, c2, suf2, hcnt2, hc2, heq2⟩
          have hC_sep : EquivC a b (pre1 ++ c1 :: suf1) (pre2 ++ c2 :: (suf2 ++ rl2.lhs ++ t2)) := by
            have h1' : q1 ++ rl1.lhs ++ t1 = pre1 ++ c1 :: suf1 := by simpa [List.append_assoc] using heq1
            have h2' : q2 ++ rl2.lhs ++ t2 = pre2 ++ c2 :: (suf2 ++ rl2.lhs ++ t2) := by
              rw [heq2]; simp [List.append_assoc]
            rw [← h1', ← h2']
            exact hC12
          rcases equivC_split_at_nonAB a b hab hc1 hc2 (by omega) hC_sep with ⟨hpreC, rfl, hsufC⟩
          rcases list_append_eq_cases (q1 ++ rl1.lhs) t1 pre1 (c1 :: suf1) (by simpa [List.append_assoc] using heq1) with
            ⟨rem1, hpre1_eq, ht1_eq⟩ | ⟨rem1, hq1_eq, hcsuf⟩
          · refine ⟨(q1 ++ rl1.rhs ++ rem1) ++ [c1] ++ (suf2 ++ rl2.rhs ++ t2), ?_, ?_⟩
            · have hU : q1 ++ rl1.rhs ++ t1 = (q1 ++ rl1.rhs ++ rem1) ++ [c1] ++ suf1 := by
                rw [ht1_eq]; simp [List.append_assoc]
              rw [hU]
              exact steps_trans
                (equivC_to_stepsR' (equivC_append_left ((q1 ++ rl1.rhs ++ rem1) ++ [c1]) hsufC))
                (stepsR_to_stepsR' (Steps.tail (Steps.refl _) (by
                  simpa [List.append_assoc] using Step.mk (q1 ++ rl1.rhs ++ rem1 ++ [c1] ++ suf2) t2 rl2 hrl2)))
            · have hV : q2 ++ rl2.rhs ++ t2 = pre2 ++ [c1] ++ (suf2 ++ rl2.rhs ++ t2) := by
                rw [heq2]; simp [List.append_assoc]
              have hpC' : EquivC a b pre2 (q1 ++ rl1.lhs ++ rem1) := by
                simpa [hpre1_eq, List.append_assoc] using equivC_symm hpreC
              rw [hV]
              exact steps_trans
                (equivC_to_stepsR' (by simpa [List.append_assoc] using equivC_append_right ([c1] ++ (suf2 ++ rl2.rhs ++ t2)) hpC'))
                (stepsR_to_stepsR' (Steps.tail (Steps.refl _) (by
                  simpa [List.append_assoc] using Step.mk q1 (rem1 ++ [c1] ++ (suf2 ++ rl2.rhs ++ t2)) rl1 hrl1)))
          · cases rem1 with
            | nil =>
              simp only [List.append_nil, List.nil_append] at hq1_eq hcsuf
              refine ⟨(q1 ++ rl1.rhs) ++ [c1] ++ (suf2 ++ rl2.rhs ++ t2), ?_, ?_⟩
              · rw [← hcsuf]
                simpa [List.append_assoc] using steps_trans
                  (equivC_to_stepsR' (equivC_append_left ((q1 ++ rl1.rhs) ++ [c1]) hsufC))
                  (stepsR_to_stepsR' (Steps.tail (Steps.refl _) (by
                    simpa [List.append_assoc] using Step.mk (q1 ++ rl1.rhs ++ [c1] ++ suf2) t2 rl2 hrl2)))
              · have hV : q2 ++ rl2.rhs ++ t2 = pre2 ++ [c1] ++ (suf2 ++ rl2.rhs ++ t2) := by
                  rw [heq2]; simp [List.append_assoc]
                have hpC' : EquivC a b pre2 (q1 ++ rl1.lhs) := by
                  simpa [hq1_eq, List.append_assoc] using equivC_symm hpreC
                rw [hV]
                exact steps_trans
                  (equivC_to_stepsR' (by simpa [List.append_assoc] using equivC_append_right ([c1] ++ (suf2 ++ rl2.rhs ++ t2)) hpC'))
                  (stepsR_to_stepsR' (Steps.tail (Steps.refl _) (by
                    simpa [List.append_assoc] using Step.mk q1 ([c1] ++ (suf2 ++ rl2.rhs ++ t2)) rl1 hrl1)))
            | cons z zs =>
              simp only [List.cons_append, List.cons.injEq] at hcsuf
              rcases hcsuf with ⟨rfl, _⟩
              have hk' : nonABCount a b (q1 ++ rl1.lhs) = k + nonABCount a b (c1 :: zs) := by
                rw [hq1_eq, nonABCount_append, hcnt1]
              have hc1_cnt : 0 < nonABCount a b (c1 :: zs) := by
                simp [nonABCount, hc1]
              simp only [nonABCount_append] at hk'
              omega
        constructor
        · intro hlt; exact hnj (one_dir p1 s1 r1 hr1 p2 s2 r2 hr2 hC hlt)
        · intro hlt
          have ⟨m, hm1, hm2⟩ := one_dir p2 s2 r2 hr2 p1 s1 r1 hr1 (equivC_symm hC) hlt
          exact hnj ⟨m, hm2, hm1⟩
      -- Hence N ≤ 2 * maxLhsLen R
      have hN_le : N ≤ 2 * maxLhsLen R := by
        rcases hi_zero with hi1 | hi2 <;> rcases hj_N with hj1 | hj2
        · omega
        · have : i2 ≤ j1 := Nat.le_of_not_lt hdisj_sep.1
          omega
        · have : i1 ≤ j2 := Nat.le_of_not_lt hdisj_sep.2
          omega
        · omega
      -- 4a. Left outer block bound: |B0| ≤ 2 * maxLhsLen R
      have hb0_le : (splitBlocksAux a b (p1 ++ r1.lhs ++ s1)).1.length ≤ 2 * maxLhsLen R := by
        rcases outer_left_extract a b hab R hSafe p1 s1 r1 hr1 with ⟨u1, hu1, hu1_len, hpeel1⟩
        rcases outer_left_extract a b hab R hSafe p2 s2 r2 hr2 with ⟨u2, hu2, hu2_len, hpeel2⟩
        let B0 := (splitBlocksAux a b (p1 ++ r1.lhs ++ s1)).1
        let B0' := (splitBlocksAux a b (p2 ++ r2.lhs ++ s2)).1
        have hB0_eq : ABEquiv a b B0 B0' := ((equivC_iff_blockEquiv a b hab _ _).mp hC).1
        have hB0_all : AllAB a b B0 := hB0_eq.1
        have hca_le : B0.count a ≤ u1.count a + u2.count a := by
          apply Classical.byContradiction
          intro hgt
          have h1 : B0.count a > u1.count a := by omega
          have h2 : B0'.count a > u2.count a := by rw [← hB0_eq.2.2.1]; omega
          rcases hpeel1 a (Or.inl rfl) h1 with ⟨w1', u', hs1', hc1w, hc1u⟩
          rcases hpeel2 a (Or.inl rfl) h2 with ⟨w2', v', hs2', hc2w, hc2v⟩
          exact peel_left a w1' w2' u' v' hs1' hs2' hc1w hc1u hc2w hc2v
        have hcb_le : B0.count b ≤ u1.count b + u2.count b := by
          apply Classical.byContradiction
          intro hgt
          have h1 : B0.count b > u1.count b := by omega
          have h2 : B0'.count b > u2.count b := by rw [← hB0_eq.2.2.2]; omega
          rcases hpeel1 b (Or.inr rfl) h1 with ⟨w1', u', hs1', hc1w, hc1u⟩
          rcases hpeel2 b (Or.inr rfl) h2 with ⟨w2', v', hs2', hc2w, hc2v⟩
          exact peel_left b w1' w2' u' v' hs1' hs2' hc1w hc1u hc2w hc2v
        have hlenB0 := allAB_length_eq_count hab hB0_all
        have hlenU1 := allAB_length_eq_count hab hu1
        have hlenU2 := allAB_length_eq_count hab hu2
        change B0.length ≤ 2 * maxLhsLen R
        omega
      -- 4b. Right outer block bound: |B_N| ≤ 2 * maxLhsLen R via reversal
      have hlast_le : ∀ c blk, (splitBlocksAux a b (p1 ++ r1.lhs ++ s1)).2 ≠ [] →
          (splitBlocksAux a b (p1 ++ r1.lhs ++ s1)).2.getLast? = some (c, blk) →
          blk.length ≤ 2 * maxLhsLen R := by
        intro c blk hne hlast
        have hN_pos : 0 < N := by
          change 0 < nonABCount a b (p1 ++ r1.lhs ++ s1)
          rw [nonABCount_eq_splitBlocksAux]
          cases hlst : (splitBlocksAux a b (p1 ++ r1.lhs ++ s1)).2 with
          | nil => exact absurd hlst hne
          | cons _ _ => simp
        rcases split_last_nonAB hN_pos with ⟨pre, c', suf, hc', hsuf, hw1_split⟩
        have hsp2 : (splitBlocksAux a b (p1 ++ r1.lhs ++ s1)).2 = (splitBlocksAux a b pre).2 ++ [(c', suf)] := by
          have h1 : p1 ++ r1.lhs ++ s1 = pre ++ c' :: suf := by simpa [List.append_assoc] using hw1_split
          rw [h1, splitBlocksAux_append_sep a b pre c' hc' suf, splitBlocksAux_allAB_eq a b suf hsuf]
        have hgetlast : ((splitBlocksAux a b pre).2 ++ [(c', suf)]).getLast? = some (c', suf) := by
          simp [List.getLast?_append]
        rw [hsp2, hgetlast] at hlast
        have hblk_eq : blk = suf := by
          cases hlast; rfl
        subst hblk_eq
        let revRule := fun (r : Rule α) => ({ lhs := r.lhs.reverse, rhs := r.rhs.reverse } : Rule α)
        let R_rev := R.map revRule
        have hSafe_rev : SafeUnanchoredRules R_rev a b := by
          intro r' hr' hAB
          rcases List.mem_map.mp hr' with ⟨r, hr, rfl⟩
          have hr_rhs : AllAB a b r.rhs := hSafe r hr (fun z hz => hAB z (by simp [revRule, hz]))
          intro z hz
          exact hr_rhs z (by simpa [revRule] using hz)
        have hr1_rev : revRule r1 ∈ R_rev := List.mem_map.mpr ⟨r1, hr1, rfl⟩
        have hr2_rev : revRule r2 ∈ R_rev := List.mem_map.mpr ⟨r2, hr2, rfl⟩
        have hw1_rev : (p1 ++ r1.lhs ++ s1).reverse = s1.reverse ++ (revRule r1).lhs ++ p1.reverse := by
          simp [revRule, List.reverse_append, List.append_assoc]
        have hw2_rev : (p2 ++ r2.lhs ++ s2).reverse = s2.reverse ++ (revRule r2).lhs ++ p2.reverse := by
          simp [revRule, List.reverse_append, List.append_assoc]
        have hu_rev : (p1 ++ r1.rhs ++ s1).reverse = s1.reverse ++ (revRule r1).rhs ++ p1.reverse := by
          simp [revRule, List.reverse_append, List.append_assoc]
        have hv_rev : (p2 ++ r2.rhs ++ s2).reverse = s2.reverse ++ (revRule r2).rhs ++ p2.reverse := by
          simp [revRule, List.reverse_append, List.append_assoc]
        have hC_rev : EquivC a b (s1.reverse ++ (revRule r1).lhs ++ p1.reverse)
            (s2.reverse ++ (revRule r2).lhs ++ p2.reverse) := by
          rw [← hw1_rev, ← hw2_rev]
          exact equivC_reverse.mp hC
        have hB0_rev_eq : (splitBlocksAux a b (s1.reverse ++ (revRule r1).lhs ++ p1.reverse)).1 = blk.reverse := by
          have h1 : s1.reverse ++ (revRule r1).lhs ++ p1.reverse = blk.reverse ++ c' :: pre.reverse := by
            rw [← hw1_rev, hw1_split]
            simp [List.reverse_append, List.append_assoc]
          have hblk_rev : AllAB a b blk.reverse := fun z hz => hsuf z (by simpa using hz)
          rw [h1, splitBlocksAux_append_sep a b blk.reverse c' hc' pre.reverse]
          exact congrArg Prod.fst (splitBlocksAux_allAB_eq a b blk.reverse hblk_rev)
        rcases outer_left_extract a b hab R_rev hSafe_rev s1.reverse p1.reverse (revRule r1) hr1_rev with
          ⟨u1, hu1, hu1_len, hpeel1⟩
        rcases outer_left_extract a b hab R_rev hSafe_rev s2.reverse p2.reverse (revRule r2) hr2_rev with
          ⟨u2, hu2, hu2_len, hpeel2⟩
        let B0r := (splitBlocksAux a b (s1.reverse ++ (revRule r1).lhs ++ p1.reverse)).1
        let B0r' := (splitBlocksAux a b (s2.reverse ++ (revRule r2).lhs ++ p2.reverse)).1
        have hB0r_eq : ABEquiv a b B0r B0r' := ((equivC_iff_blockEquiv a b hab _ _).mp hC_rev).1
        have hpeel_contra : ∀ x, (x = a ∨ x = b) → B0r.count x > u1.count x → B0r'.count x > u2.count x → False := by
          intro x hx h1 h2
          rcases hpeel1 x hx h1 with ⟨w1', u', hs1', hc1w, hc1u⟩
          rcases hpeel2 x hx h2 with ⟨w2', v', hs2', hc2w, hc2v⟩
          have hs1_fwd : Step R w1'.reverse u'.reverse :=
            (@step_reverse_iff α R w1'.reverse u'.reverse).mpr (by simpa [R_rev, revRule] using hs1')
          have hs2_fwd : Step R w2'.reverse v'.reverse :=
            (@step_reverse_iff α R w2'.reverse v'.reverse).mpr (by simpa [R_rev, revRule] using hs2')
          have hc1w_fwd : EquivC a b (p1 ++ r1.lhs ++ s1) (w1'.reverse ++ [x]) :=
            (@equivC_reverse α a b (p1 ++ r1.lhs ++ s1) (w1'.reverse ++ [x])).mpr (by simpa [hw1_rev] using hc1w)
          have hc1u_fwd : EquivC a b (p1 ++ r1.rhs ++ s1) (u'.reverse ++ [x]) :=
            (@equivC_reverse α a b (p1 ++ r1.rhs ++ s1) (u'.reverse ++ [x])).mpr (by simpa [hu_rev] using hc1u)
          have hc2w_fwd : EquivC a b (p2 ++ r2.lhs ++ s2) (w2'.reverse ++ [x]) :=
            (@equivC_reverse α a b (p2 ++ r2.lhs ++ s2) (w2'.reverse ++ [x])).mpr (by simpa [hw2_rev] using hc2w)
          have hc2v_fwd : EquivC a b (p2 ++ r2.rhs ++ s2) (v'.reverse ++ [x]) :=
            (@equivC_reverse α a b (p2 ++ r2.rhs ++ s2) (v'.reverse ++ [x])).mpr (by simpa [hv_rev] using hc2v)
          exact peel_right x w1'.reverse w2'.reverse u'.reverse v'.reverse
            hs1_fwd hs2_fwd hc1w_fwd hc1u_fwd hc2w_fwd hc2v_fwd
        have hca_le : B0r.count a ≤ u1.count a + u2.count a := by
          apply Classical.byContradiction
          intro hgt
          exact hpeel_contra a (Or.inl rfl) (by omega) (by rw [← hB0r_eq.2.2.1]; omega)
        have hcb_le : B0r.count b ≤ u1.count b + u2.count b := by
          apply Classical.byContradiction
          intro hgt
          exact hpeel_contra b (Or.inr rfl) (by omega) (by rw [← hB0r_eq.2.2.2]; omega)
        have hsuf_all : AllAB a b B0r := hB0r_eq.1
        have hlenB0r := allAB_length_eq_count hab hsuf_all
        have hlenU1 := allAB_length_eq_count hab hu1
        have hlenU2 := allAB_length_eq_count hab hu2
        have hlen_rev : B0r.length = blk.length := by
          change (splitBlocksAux a b (s1.reverse ++ (revRule r1).lhs ++ p1.reverse)).1.length = blk.length
          rw [hB0_rev_eq, List.length_reverse]
        have hu1L : u1.length ≤ maxLhsLen R := by
          have : (revRule r1).lhs.length = r1.lhs.length := List.length_reverse
          omega
        have hu2L : u2.length ≤ maxLhsLen R := by
          have : (revRule r2).lhs.length = r2.lhs.length := List.length_reverse
          omega
        omega
      -- 4c. Interior block bound: |B_k| ≤ maxLhsLen R for 0 < k < N
      have hmid_le : ∀ i (hi : i + 1 < (splitBlocksAux a b (p1 ++ r1.lhs ++ s1)).2.length),
          ((splitBlocksAux a b (p1 ++ r1.lhs ++ s1)).2[i]).2.length ≤ maxLhsLen R := by
        intro i hi
        have hN_hi : i + 1 < N := by
          change i + 1 < nonABCount a b (p1 ++ r1.lhs ++ s1)
          rw [nonABCount_eq_splitBlocksAux]; exact hi
        have hi_lt : i < N := by omega
        rcases split_nth_nonAB i (p1 ++ r1.lhs ++ s1) hi_lt with ⟨pre1, ck, mid1, hpre1_cnt, hck, hw1_mid⟩
        have hmid1_pos : 0 < nonABCount a b mid1 := by
          have h1 : N = nonABCount a b pre1 + 1 + nonABCount a b mid1 := by
            change nonABCount a b (p1 ++ r1.lhs ++ s1) = nonABCount a b pre1 + 1 + nonABCount a b mid1
            rw [hw1_mid]; simp [nonABCount, hck]; omega
          omega
        rcases split_first_nonAB hmid1_pos with ⟨blk, ck1, suf1, hblk, hck1, hmid1_eq⟩
        have hw1_blk : p1 ++ r1.lhs ++ s1 = pre1 ++ [ck] ++ blk ++ [ck1] ++ suf1 := by
          rw [hw1_mid, hmid1_eq]; simp [List.append_assoc]
        rcases splitBlocksAux_get_ith a b (p1 ++ r1.lhs ++ s1) pre1 blk suf1 ck ck1 hck hck1 hblk i hpre1_cnt hw1_blk with
          ⟨hi', hget_eq⟩
        have hblk_get : ((splitBlocksAux a b (p1 ++ r1.lhs ++ s1)).2[i]).2 = blk := by
          simpa using congrArg Prod.snd hget_eq
        rw [hblk_get]
        -- Helper: if pre ++ [c] ++ ... = q ++ t with nonABCount q ≤ nonABCount pre, then pre = q ++ d
        have prefix_before_sep : ∀ (pre suf q t : List α) (c : α),
            isAB a b c = false → pre ++ [c] ++ suf = q ++ t → nonABCount a b q ≤ nonABCount a b pre →
            ∃ d, pre = q ++ d ∧ d ++ [c] ++ suf = t := by
          intro pre suf q t c hc heq hle
          rcases list_append_eq_cases pre ([c] ++ suf) q t (by simpa [List.append_assoc] using heq) with
            ⟨d, hq, ht⟩ | ⟨d, hpre, ht⟩
          · cases d with
            | nil => exact ⟨[], by simp [hq], by simpa using ht⟩
            | cons z zs =>
              simp only [List.cons_append] at ht
              have hcnt : nonABCount a b q = nonABCount a b pre + nonABCount a b (z :: zs) := by
                rw [hq, nonABCount_append]
              cases ht
              have hpos : 0 < nonABCount a b (c :: zs) := by simp [nonABCount, hc]
              omega
          · exact ⟨d, hpre, by simpa [List.append_assoc] using ht.symm⟩
        -- Helper: if q ++ t = pre ++ [c] ++ suf with nonABCount pre < nonABCount q, then q = pre ++ [c] ++ d
        have prefix_past_sep : ∀ (pre suf q t : List α) (c : α),
            isAB a b c = false → q ++ t = pre ++ [c] ++ suf → nonABCount a b pre < nonABCount a b q →
            ∃ d, q = pre ++ [c] ++ d ∧ d ++ t = suf := by
          intro pre suf q t c hc heq hlt
          rcases list_append_eq_cases q t pre ([c] ++ suf) (by simpa [List.append_assoc] using heq) with
            ⟨d, hpre, ht⟩ | ⟨d, hq, ht⟩
          · have : nonABCount a b pre = nonABCount a b q + nonABCount a b d := by
              rw [hpre, nonABCount_append]
            omega
          · cases d with
            | nil =>
              have : nonABCount a b q = nonABCount a b pre := by rw [hq]; simp
              omega
            | cons z zs =>
              simp only [List.cons_append, List.cons.injEq] at ht
              rcases ht with ⟨rfl, ht'⟩
              exact ⟨zs, by rw [hq]; simp [List.append_assoc], ht'.symm⟩
        let k := i + 1
        by_cases hinside1 : i1 < k ∧ k < j1
        · rcases prefix_before_sep pre1 (blk ++ [ck1] ++ suf1) p1 (r1.lhs ++ s1) ck hck
            (by simpa [List.append_assoc] using hw1_blk.symm) (by omega) with ⟨d1, hpre1_d1, hd1⟩
          have hblk0 : nonABCount a b blk = 0 := by
            apply Classical.byContradiction
            intro hnz
            rcases split_first_nonAB (Nat.pos_of_ne_zero hnz) with ⟨_, cx, _, _, hcx, heq⟩
            have hmem : cx ∈ blk := by rw [heq]; simp
            have := isAB_false_iff.mp hcx
            rcases hblk cx hmem with rfl | rfl <;> simp at this
          have hpre_cnt : nonABCount a b (pre1 ++ [ck] ++ blk) = i + 1 := by
            rw [nonABCount_append, nonABCount_append, hpre1_cnt, hblk0]
            simp [nonABCount, hck]
          have hlt_sep : nonABCount a b (pre1 ++ [ck] ++ blk) < nonABCount a b (p1 ++ r1.lhs) := by
            have : nonABCount a b (p1 ++ r1.lhs) = j1 := by simp [j1, i1, k1, nonABCount_append]
            omega
          rcases prefix_past_sep (pre1 ++ [ck] ++ blk) suf1 (p1 ++ r1.lhs) s1 ck1 hck1
            (by simpa [List.append_assoc] using hw1_blk) hlt_sep with ⟨d2, hp1r1, _⟩
          have hjoin_lhs : (pre1 ++ [ck] ++ blk) ++ [ck1] ++ d2 = p1 ++ d1 ++ [ck] ++ blk ++ [ck1] ++ d2 := by
            rw [hpre1_d1]
          rw [hjoin_lhs] at hp1r1
          have hr1_eq : r1.lhs = d1 ++ [ck] ++ blk ++ [ck1] ++ d2 := by
            have h : p1 ++ r1.lhs = p1 ++ (d1 ++ [ck] ++ blk ++ [ck1] ++ d2) := by
              simpa [List.append_assoc] using hp1r1
            simpa [List.append_assoc] using List.append_cancel_left h
          have hle1 : blk.length ≤ r1.lhs.length := by
            rw [hr1_eq]; simp [List.length_append]; omega
          exact Nat.le_trans hle1 hL1
        · -- Split w2 at positions i and i+1
          have hi_lt2 : i < nonABCount a b (p2 ++ r2.lhs ++ s2) := by rw [← hN2]; exact hi_lt
          rcases split_nth_nonAB i (p2 ++ r2.lhs ++ s2) hi_lt2 with ⟨pre2, ck', mid2, hpre2_cnt, hck', hw2_mid⟩
          have hC_mid : EquivC a b (pre1 ++ ck :: (blk ++ [ck1] ++ suf1)) (pre2 ++ ck' :: mid2) := by
            have h1 : p1 ++ r1.lhs ++ s1 = pre1 ++ ck :: (blk ++ [ck1] ++ suf1) := by
              rw [hw1_blk]; simp [List.append_assoc]
            have h2 : p2 ++ r2.lhs ++ s2 = pre2 ++ ck' :: mid2 := by
              rw [hw2_mid]; simp [List.append_assoc]
            rw [← h1, ← h2]; exact hC
          rcases equivC_split_at_nonAB a b hab hck hck' (by omega) hC_mid with ⟨_, rfl, hmidC⟩
          have hmid2_pos : 0 < nonABCount a b mid2 := by
            rw [← equivC_nonABCount a b hab hmidC]
            simp [nonABCount, hck1]; omega
          rcases split_first_nonAB hmid2_pos with ⟨blk', ck1', suf2, hblk', hck1', hmid2_eq⟩
          have hblk'_0 : nonABCount a b blk' = 0 := by
            apply Classical.byContradiction
            intro hnz
            rcases split_first_nonAB (Nat.pos_of_ne_zero hnz) with ⟨_, cx, _, _, hcx, heq⟩
            have hmem : cx ∈ blk' := by rw [heq]; simp
            have := isAB_false_iff.mp hcx
            rcases hblk' cx hmem with rfl | rfl <;> simp at this
          have hblk_0 : nonABCount a b blk = 0 := by
            apply Classical.byContradiction
            intro hnz
            rcases split_first_nonAB (Nat.pos_of_ne_zero hnz) with ⟨_, cx, _, _, hcx, heq⟩
            have hmem : cx ∈ blk := by rw [heq]; simp
            have := isAB_false_iff.mp hcx
            rcases hblk cx hmem with rfl | rfl <;> simp at this
          have hmidC' : EquivC a b (blk ++ ck1 :: suf1) (blk' ++ ck1' :: suf2) := by
            simpa [hmid2_eq, List.append_assoc] using hmidC
          rcases equivC_split_at_nonAB a b hab hck1 hck1' (by omega) hmidC' with ⟨hblkC, rfl, _⟩
          have hw2_blk : p2 ++ r2.lhs ++ s2 = pre2 ++ [ck] ++ blk' ++ [ck1] ++ suf2 := by
            rw [hw2_mid, hmid2_eq]; simp [List.append_assoc]
          have hlen_blk : blk.length = blk'.length := equivC_length hblkC
          by_cases hinside2 : i2 < k ∧ k < j2
          · rcases prefix_before_sep pre2 (blk' ++ [ck1] ++ suf2) p2 (r2.lhs ++ s2) ck hck
              (by simpa [List.append_assoc] using hw2_blk.symm) (by omega) with ⟨d1, hpre2_d1, _⟩
            have hpre_cnt : nonABCount a b (pre2 ++ [ck] ++ blk') = i + 1 := by
              rw [nonABCount_append, nonABCount_append, hpre2_cnt, hblk'_0]
              simp [nonABCount, hck]
            have hlt_sep : nonABCount a b (pre2 ++ [ck] ++ blk') < nonABCount a b (p2 ++ r2.lhs) := by
              have : nonABCount a b (p2 ++ r2.lhs) = j2 := by simp [j2, i2, k2, nonABCount_append]
              omega
            rcases prefix_past_sep (pre2 ++ [ck] ++ blk') suf2 (p2 ++ r2.lhs) s2 ck1 hck1
              (by simpa [List.append_assoc] using hw2_blk) hlt_sep with ⟨d2, hp2r2, _⟩
            have hjoin_lhs : (pre2 ++ [ck] ++ blk') ++ [ck1] ++ d2 = p2 ++ d1 ++ [ck] ++ blk' ++ [ck1] ++ d2 := by
              rw [hpre2_d1]
            rw [hjoin_lhs] at hp2r2
            have hr2_eq : r2.lhs = d1 ++ [ck] ++ blk' ++ [ck1] ++ d2 := by
              have h : p2 ++ r2.lhs = p2 ++ (d1 ++ [ck] ++ blk' ++ [ck1] ++ d2) := by
                simpa [List.append_assoc] using hp2r2
              simpa [List.append_assoc] using List.append_cancel_left h
            have hle2 : blk'.length ≤ r2.lhs.length := by
              rw [hr2_eq]; simp [List.length_append]; omega
            omega
          · -- Bridge case: either (j1 = k ∧ i2 = k) or (j2 = k ∧ i1 = k)
            have bridge_case : ∀ (q1 t1 : List α) (rl1 : Rule α) (hrl1 : rl1 ∈ R)
                (q2 t2 : List α) (rl2 : Rule α) (hrl2 : rl2 ∈ R)
                (pr1 bl1 sf1 pr2 bl2 sf2 : List α),
                AllAB a b bl1 → AllAB a b bl2 →
                q1 ++ rl1.lhs ++ t1 = pr1 ++ [ck] ++ bl1 ++ [ck1] ++ sf1 →
                q2 ++ rl2.lhs ++ t2 = pr2 ++ [ck] ++ bl2 ++ [ck1] ++ sf2 →
                nonABCount a b pr1 = i → nonABCount a b pr2 = i →
                EquivC a b pr1 pr2 → EquivC a b bl1 bl2 → EquivC a b sf1 sf2 →
                nonABCount a b q1 = 0 → nonABCount a b q1 + nonABCount a b rl1.lhs = k →
                nonABCount a b q2 = k → nonABCount a b q2 + nonABCount a b rl2.lhs = N →
                Joinable (R ++ commRules a b) (q1 ++ rl1.rhs ++ t1) (q2 ++ rl2.rhs ++ t2) := by
              intro q1 t1 rl1 hrl1 q2 t2 rl2 hrl2 pr1 bl1 sf1 pr2 bl2 sf2 hbl1 hbl2
                hq1_w hq2_w hpr1_cnt hpr2_cnt hprC hblC hsfC hq1_0 hj1_k hi2_k hj2_N
              have hbl1_0 : nonABCount a b bl1 = 0 := by
                apply Classical.byContradiction
                intro hnz
                rcases split_first_nonAB (Nat.pos_of_ne_zero hnz) with ⟨_, cx, _, _, hcx, heq⟩
                have hmem : cx ∈ bl1 := by rw [heq]; simp
                have := isAB_false_iff.mp hcx
                rcases hbl1 cx hmem with rfl | rfl <;> simp at this
              have hbl2_0 : nonABCount a b bl2 = 0 := by
                apply Classical.byContradiction
                intro hnz
                rcases split_first_nonAB (Nat.pos_of_ne_zero hnz) with ⟨_, cx, _, _, hcx, heq⟩
                have hmem : cx ∈ bl2 := by rw [heq]; simp
                have := isAB_false_iff.mp hcx
                rcases hbl2 cx hmem with rfl | rfl <;> simp at this
              -- q1 is prefix of pr1; q1 ++ rl1.lhs stops inside bl1
              rcases prefix_before_sep pr1 (bl1 ++ [ck1] ++ sf1) q1 (rl1.lhs ++ t1) ck hck
                (by simpa [List.append_assoc] using hq1_w.symm) (by omega) with ⟨α1, hpr1_eq, hα1⟩
              have hq1r1_gt : nonABCount a b pr1 < nonABCount a b (q1 ++ rl1.lhs) := by
                simp [nonABCount_append] at hj1_k ⊢; omega
              rcases prefix_past_sep pr1 (bl1 ++ [ck1] ++ sf1) (q1 ++ rl1.lhs) t1 ck hck
                (by simpa [List.append_assoc] using hq1_w) hq1r1_gt with ⟨u1, hu1_eq, ht1_eq⟩
              have hu1_bl1 : nonABCount a b u1 = 0 := by
                have hcnt : nonABCount a b (q1 ++ rl1.lhs) = nonABCount a b pr1 + 1 + nonABCount a b u1 := by
                  rw [hu1_eq]; simp [nonABCount, hck]; omega
                simp [nonABCount_append] at hj1_k hcnt
                omega
              have hu1_AB : AllAB a b u1 := allAB_of_nonABCount_zero hu1_bl1
              -- Compare u1 ++ t1 = bl1 ++ [ck1] ++ sf1 with u1
              have hbl1_cnt : nonABCount a b u1 ≤ nonABCount a b bl1 := by omega
              rcases prefix_before_sep bl1 sf1 u1 t1 ck1 hck1
                (by simpa [List.append_assoc] using ht1_eq.symm) hbl1_cnt with ⟨rem1, hbl1_eq, hsf1_eq⟩
              have hrem1_AB : AllAB a b rem1 := fun z hz => hbl1 z (by rw [hbl1_eq]; simp [hz])
              have hr1_decomp : rl1.lhs = α1 ++ [ck] ++ u1 := by
                have h1 : q1 ++ rl1.lhs = q1 ++ (α1 ++ [ck] ++ u1) := by
                  simpa [List.append_assoc] using (by rw [hpr1_eq] at hu1_eq; exact hu1_eq : q1 ++ rl1.lhs = (q1 ++ α1) ++ [ck] ++ u1)
                exact List.append_cancel_left h1
              -- Symmetrically for q2, rl2.lhs: pr2 ++ [ck] ++ rem2 = q2, bl2 = rem2 ++ u2, rl2.lhs = u2 ++ [ck1] ++ β2
              have hpr2_lt : nonABCount a b pr2 < nonABCount a b q2 := by omega
              rcases prefix_past_sep pr2 (bl2 ++ [ck1] ++ sf2) q2 (rl2.lhs ++ t2) ck hck
                (by simpa [List.append_assoc] using hq2_w) hpr2_lt with ⟨rem2, hq2_eq, hrem2_eq⟩
              have hrem2_0 : nonABCount a b rem2 = 0 := by
                have hcnt : nonABCount a b q2 = nonABCount a b pr2 + 1 + nonABCount a b rem2 := by
                  rw [hq2_eq]; simp [nonABCount, hck]; omega
                omega
              have hrem2_AB : AllAB a b rem2 := allAB_of_nonABCount_zero hrem2_0
              rcases list_append_eq_cases bl2 ([ck1] ++ sf2) rem2 (rl2.lhs ++ t2)
                (by simpa [List.append_assoc] using hrem2_eq.symm) with
                ⟨u2, hrem2_bl2, hrl2t2⟩ | ⟨u2, hbl2_rem2, hrl2t2⟩
              · have hu2_0 : nonABCount a b u2 = 0 := by
                  have hcnt : nonABCount a b rem2 = nonABCount a b bl2 + nonABCount a b u2 := by
                    rw [hrem2_bl2, nonABCount_append]
                  omega
                cases u2 with
                | nil =>
                  simp only [List.append_nil, List.nil_append] at hrem2_bl2 hrl2t2
                  have hU : q1 ++ rl1.rhs ++ t1 = (q1 ++ rl1.rhs ++ rem1) ++ ([ck1] ++ sf1) := by
                    rw [← hsf1_eq]; simp [List.append_assoc]
                  have hV : q2 ++ rl2.rhs ++ t2 = pr2 ++ [ck] ++ bl2 ++ rl2.rhs ++ t2 := by
                    rw [hq2_eq, ← hrem2_bl2]
                  have hpr_bl : EquivC a b (pr1 ++ [ck] ++ (u1 ++ rem1)) (pr2 ++ [ck] ++ bl2) := by
                    rw [← hbl1_eq]
                    simpa [List.append_assoc] using equivC_append hprC (equivC_append_left [ck] hblC)
                  have hpr_bl' : EquivC a b (q1 ++ rl1.lhs ++ rem1) (pr2 ++ [ck] ++ bl2) := by
                    have : q1 ++ rl1.lhs ++ rem1 = pr1 ++ [ck] ++ (u1 ++ rem1) := by
                      rw [hu1_eq]; simp [List.append_assoc]
                    rw [this]; exact hpr_bl
                  refine ⟨(q1 ++ rl1.rhs ++ rem1) ++ (rl2.rhs ++ t2), ?_, ?_⟩
                  · rw [hU]
                    have htailC : EquivC a b ([ck1] ++ sf1) (rl2.lhs ++ t2) := by
                      rw [← hrl2t2]; exact equivC_append_left [ck1] hsfC
                    exact steps_trans
                      (equivC_to_stepsR' (by simpa [List.append_assoc] using equivC_append_left (q1 ++ rl1.rhs ++ rem1) htailC))
                      (stepsR_to_stepsR' (Steps.tail (Steps.refl _) (by
                        simpa [List.append_assoc] using Step.mk (q1 ++ rl1.rhs ++ rem1) t2 rl2 hrl2)))
                  · rw [hV]
                    exact steps_trans
                      (equivC_to_stepsR' (by simpa [List.append_assoc] using equivC_append_right (rl2.rhs ++ t2) (equivC_symm hpr_bl')))
                      (stepsR_to_stepsR' (Steps.tail (Steps.refl _) (by
                        simpa [List.append_assoc] using Step.mk q1 (rem1 ++ rl2.rhs ++ t2) rl1 hrl1)))
                | cons z zs =>
                  simp only [List.cons_append, List.cons.injEq] at hrl2t2
                  rcases hrl2t2 with ⟨rfl, _⟩
                  have hpos : 0 < nonABCount a b (ck1 :: zs) := by simp [nonABCount, hck1]
                  have hcnt : nonABCount a b rem2 = nonABCount a b bl2 + nonABCount a b (ck1 :: zs) := by
                    rw [hrem2_bl2, nonABCount_append]
                  omega
              · have hu2_AB : AllAB a b u2 := fun z hz => hbl2 z (by rw [hbl2_rem2]; simp [hz])
                have hgt2 : nonABCount a b u2 < nonABCount a b rl2.lhs := by
                  have hrl2_pos : 0 < nonABCount a b rl2.lhs := by omega
                  have hu2_0 : nonABCount a b u2 = 0 := by
                    have hcnt : nonABCount a b bl2 = nonABCount a b rem2 + nonABCount a b u2 := by
                      rw [hbl2_rem2, nonABCount_append]
                    omega
                  omega
                rcases prefix_past_sep u2 sf2 rl2.lhs t2 ck1 hck1
                  (by simpa [List.append_assoc] using hrl2t2) hgt2 with ⟨β2, hrl2_eq, ht2_eq⟩
                have hr2_decomp : rl2.lhs = u2 ++ [ck1] ++ β2 := hrl2_eq
                by_cases hfit : u1.count a + u2.count a ≤ bl1.count a ∧ u1.count b + u2.count b ≤ bl1.count b
                · have hrem1_fit : u2.count a ≤ rem1.count a ∧ u2.count b ≤ rem1.count b := by
                    have h1 := count_append_eq (x := a) u1 rem1
                    have h2 := count_append_eq (x := b) u1 rem1
                    rw [← hbl1_eq] at h1 h2
                    omega
                  rcases ab_split_of_counts_le a b hab u2 rem1 hu2_AB hrem1_AB hrem1_fit.1 hrem1_fit.2 with
                    ⟨mid, hmid_AB, _, hrem1_mid_u2⟩
                  have hbl_3 : EquivC a b bl2 (u1 ++ mid ++ u2) := by
                    have h1 : EquivC a b bl1 (u1 ++ mid ++ u2) := by
                      rw [hbl1_eq]
                      simpa [List.append_assoc] using equivC_append_left u1 hrem1_mid_u2
                    exact equivC_trans (equivC_symm hblC) h1
                  have hU : q1 ++ rl1.rhs ++ t1 = (q1 ++ rl1.rhs) ++ rem1 ++ [ck1] ++ sf1 := by
                    rw [← hsf1_eq]; simp [List.append_assoc]
                  have hV : q2 ++ rl2.rhs ++ t2 = (pr2 ++ [ck] ++ rem2) ++ rl2.rhs ++ t2 := by
                    rw [hq2_eq]
                  refine ⟨(q1 ++ rl1.rhs ++ mid) ++ (rl2.rhs ++ t2), ?_, ?_⟩
                  · have hstepC : EquivC a b ((q1 ++ rl1.rhs) ++ rem1 ++ [ck1] ++ sf1)
                        ((q1 ++ rl1.rhs) ++ (mid ++ u2) ++ [ck1] ++ sf2) := by
                      simpa [List.append_assoc] using equivC_append_left (q1 ++ rl1.rhs)
                        (equivC_append hrem1_mid_u2 (equivC_append_left [ck1] hsfC))
                    have hstepR : Step R ((q1 ++ rl1.rhs) ++ (mid ++ u2) ++ [ck1] ++ sf2)
                        ((q1 ++ rl1.rhs ++ mid) ++ (rl2.rhs ++ t2)) := by
                      have heq_l : (q1 ++ rl1.rhs) ++ (mid ++ u2) ++ [ck1] ++ sf2 =
                          (q1 ++ rl1.rhs ++ mid) ++ rl2.lhs ++ t2 := by
                        rw [hr2_decomp, ← ht2_eq]; simp [List.append_assoc]
                      rw [heq_l]
                      simpa [List.append_assoc] using Step.mk (q1 ++ rl1.rhs ++ mid) t2 rl2 hrl2
                    rw [hU]
                    exact steps_trans (equivC_to_stepsR' hstepC) (stepsR_to_stepsR' (Steps.tail (Steps.refl _) hstepR))
                  · have hstepC : EquivC a b ((pr2 ++ [ck] ++ rem2) ++ rl2.rhs ++ t2)
                        ((pr1 ++ [ck] ++ u1 ++ mid) ++ rl2.rhs ++ t2) := by
                      have hbl_rem : EquivC a b (u1 ++ mid) rem2 := by
                        refine (abEquiv_iff_equivC a b hab (u1 ++ mid) rem2 ?_ hrem2_AB).mp ⟨?_, hrem2_AB, ?_, ?_⟩
                        · intro z hz; rw [List.mem_append] at hz; rcases hz with hz | hz; exact hu1_AB z hz; exact hmid_AB z hz
                        · intro z hz; rw [List.mem_append] at hz; rcases hz with hz | hz; exact hu1_AB z hz; exact hmid_AB z hz
                        · have hc1 := equivC_count_ab a b hbl_3
                          have hc2 : bl2.count a = rem2.count a + u2.count a := by rw [hbl2_rem2, count_append_eq]
                          simp only [count_append_eq] at hc1 ⊢; omega
                        · have hc1 := equivC_count_ab a b hbl_3
                          have hc2 : bl2.count b = rem2.count b + u2.count b := by rw [hbl2_rem2, count_append_eq]
                          simp only [count_append_eq] at hc1 ⊢; omega
                      simpa [List.append_assoc] using
                        equivC_append_right (rl2.rhs ++ t2)
                          (equivC_symm (equivC_append hprC (equivC_append_left [ck] hbl_rem)))
                    have hstepR : Step R ((pr1 ++ [ck] ++ u1 ++ mid) ++ rl2.rhs ++ t2)
                        ((q1 ++ rl1.rhs ++ mid) ++ (rl2.rhs ++ t2)) := by
                      have heq_l : (pr1 ++ [ck] ++ u1 ++ mid) ++ rl2.rhs ++ t2 =
                          q1 ++ rl1.lhs ++ (mid ++ rl2.rhs ++ t2) := by
                        rw [← hu1_eq]; simp [List.append_assoc]
                      rw [heq_l]
                      simpa [List.append_assoc] using Step.mk q1 (mid ++ rl2.rhs ++ t2) rl1 hrl1
                    rw [hV]
                    exact steps_trans (equivC_to_stepsR' hstepC) (stepsR_to_stepsR' (Steps.tail (Steps.refl _) hstepR))
                · -- Otherwise we have a bridge!
                  exfalso
                  apply hBF
                  have hcnt_bl := equivC_count_ab a b hblC
                  have hu1_le_a : u1.count a ≤ bl1.count a := by rw [hbl1_eq, count_append_eq]; omega
                  have hu1_le_b : u1.count b ≤ bl1.count b := by rw [hbl1_eq, count_append_eq]; omega
                  have hu2_le_a : u2.count a ≤ bl1.count a := by rw [hcnt_bl.1, hbl2_rem2, count_append_eq]; omega
                  have hu2_le_b : u2.count b ≤ bl1.count b := by rw [hcnt_bl.2, hbl2_rem2, count_append_eq]; omega
                  have hshare : (a ∈ u1 ∧ a ∈ u2) ∨ (b ∈ u1 ∧ b ∈ u2) := by
                    by_cases hgt_a : u1.count a + u2.count a > bl1.count a
                    · left
                      have ha1 : 0 < u1.count a := by omega
                      have ha2 : 0 < u2.count a := by omega
                      exact ⟨List.count_pos_iff.mp ha1, List.count_pos_iff.mp ha2⟩
                    · right
                      have hgt_b : u1.count b + u2.count b > bl1.count b := by omega
                      have hb1 : 0 < u1.count b := by omega
                      have hb2 : 0 < u2.count b := by omega
                      exact ⟨List.count_pos_iff.mp hb1, List.count_pos_iff.mp hb2⟩
                  have hu1_ne : u1 ≠ [] := by
                    intro hnil; subst hnil
                    rcases hshare with ⟨hm, _⟩ | ⟨hm, _⟩ <;> simp at hm
                  have hu2_ne : u2 ≠ [] := by
                    intro hnil; subst hnil
                    rcases hshare with ⟨_, hm⟩ | ⟨_, hm⟩ <;> simp at hm
                  have hck_nab := isAB_false_iff.mp hck
                  have hck1_nab := isAB_false_iff.mp hck1
                  exact ⟨rl1, hrl1, rl2, hrl2, ck, ck1, hck_nab.1, hck_nab.2, hck1_nab.1, hck1_nab.2,
                    α1, β2, u1, u2, hu1_AB, hu2_AB, hu1_ne, hu2_ne, hr1_decomp, hr2_decomp, hshare⟩
            -- Now prove we MUST be in (j1 = k ∧ i2 = k) or (j2 = k ∧ i1 = k)
            have hcases_k : (j1 = k ∧ i2 = k) ∨ (j2 = k ∧ i1 = k) := by
              have h1 : ¬ (i1 < k ∧ k < j1) := hinside1
              have h2 : ¬ (i2 < k ∧ k < j2) := hinside2
              have h3 : i1 = 0 ∨ i2 = 0 := hi_zero
              have h4 : j1 = N ∨ j2 = N := hj_N
              have h5 : ¬ (j1 < i2) := hdisj_sep.1
              have h6 : ¬ (j2 < i1) := hdisj_sep.2
              omega
            exfalso
            -- Prove pre1 ~_C pre2 and suf1 ~_C suf2
            have hpr_suf : EquivC a b pre1 pre2 ∧ EquivC a b suf1 suf2 := by
              have hC_pre : EquivC a b (pre1 ++ ck :: (blk ++ [ck1] ++ suf1))
                  (pre2 ++ ck :: (blk' ++ [ck1] ++ suf2)) := by
                have h1 : p1 ++ r1.lhs ++ s1 = pre1 ++ ck :: (blk ++ [ck1] ++ suf1) := by
                  rw [hw1_blk]; simp [List.append_assoc]
                have h2 : p2 ++ r2.lhs ++ s2 = pre2 ++ ck :: (blk' ++ [ck1] ++ suf2) := by
                  rw [hw2_blk]; simp [List.append_assoc]
                rw [← h1, ← h2]; exact hC
              rcases equivC_split_at_nonAB a b hab hck hck (by omega) hC_pre with ⟨hprC, _, hmid'⟩
              have hmid'' : EquivC a b (blk ++ ck1 :: suf1) (blk' ++ ck1 :: suf2) := by
                simpa [List.append_assoc] using hmid'
              rcases equivC_split_at_nonAB a b hab hck1 hck1 (by omega) hmid'' with ⟨_, _, hsfC⟩
              exact ⟨hprC, hsfC⟩
            rcases hcases_k with ⟨hj1k, hi2k⟩ | ⟨hj2k, hi1k⟩
            · have hi10 : i1 = 0 := by rcases hi_zero with h | h; exact h; omega
              have hj2N : j2 = N := by rcases hj_N with h | h; omega; exact h
              exact hnj (bridge_case p1 s1 r1 hr1 p2 s2 r2 hr2 pre1 blk suf1 pre2 blk' suf2
                hblk hblk' hw1_blk hw2_blk hpre1_cnt hpre2_cnt hpr_suf.1 hblkC hpr_suf.2
                hi10 hj1k hi2k hj2N)
            · have hi20 : i2 = 0 := by rcases hi_zero with h | h; omega; exact h
              have hj1N : j1 = N := by rcases hj_N with h | h; exact h; omega
              have hjoin := bridge_case p2 s2 r2 hr2 p1 s1 r1 hr1 pre2 blk' suf2 pre1 blk suf1
                hblk' hblk hw2_blk hw1_blk hpre2_cnt hpre1_cnt (equivC_symm hpr_suf.1)
                (equivC_symm hblkC) (equivC_symm hpr_suf.2) hi20 hj2k hi1k hj1N
              rcases hjoin with ⟨m, hm1, hm2⟩
              exact hnj ⟨m, hm2, hm1⟩
      refine ⟨p1 ++ r1.lhs ++ s1, p2 ++ r2.lhs ++ s2, p1 ++ r1.rhs ++ s1, p2 ++ r2.rhs ++ s2,
        Step.mk p1 s1 r1 hr1, hC, Step.mk p2 s2 r2 hr2, hnj, ?_⟩
      exact equivC_blocks_bound_sum a b (maxLhsLen R) (p1 ++ r1.lhs ++ s1) hN_le hb0_le hlast_le hmid_le

/-- Anchored specialization of `bridge_free_safe_unanchored_bounded_counterexample`. -/
theorem bridge_free_bounded_counterexample {α : Type} [DecidableEq α] {R : SRS α}
    (hSLR : StrictlyLengthReducing R) (a b : α) (hab : a ≠ b)
    (hAnc : AnchoredRules R a b) (hBF : BridgeFree R a b)
    (hNC : ¬ Confluent (R ++ commRules a b)) :
    ∃ w1 w2 u v, Step R w1 u ∧ EquivC a b w1 w2 ∧ Step R w2 v ∧
      ¬ Joinable (R ++ commRules a b) u v ∧
      w1.length ≤ 2 * maxLhsLen R * maxLhsLen R + 5 * maxLhsLen R :=
  bridge_free_safe_unanchored_bounded_counterexample hSLR a b hab
    (anchoredRules_safe hAnc) hBF hNC

/-! ### Complete 16-Profile Syntactic Characterization (Open Problem 42(2)) -/

/-- Polarized syntactic profile: `l` is anchored (`¬ AllAB a b l`), avoids `a` on its left
boundary, avoids `b` on its right boundary, and has no adjacent `[a, b]` or `[b, a]`. -/
def PolarizedAB {α : Type} (a b : α) (l : List α) : Prop :=
  ¬ AllAB a b l ∧
  (∀ x t, l = x :: t → x ≠ a) ∧
  (∀ init x, l = init ++ [x] → x ≠ b) ∧
  MonochromaticAB a b l

/-- Canonical `{a, b}`-block sorter placing all `a`s before all `b`s. -/
def sortABBlock {α : Type} [DecidableEq α] (a b : α) (blk : List α) : List α :=
  List.replicate (blk.count a) a ++ List.replicate (blk.count b) b

/-- Canonical word normalizer modulo `C = {ab ↔ ba}`: sorts every `{a, b}`-block as `a^* b^*`. -/
def sortAB {α : Type} [DecidableEq α] (a b : α) (w : List α) : List α :=
  let (b0, rest) := splitBlocksAux a b w
  reassemble (sortABBlock a b b0, rest.map (fun (c, blk) => (c, sortABBlock a b blk)))

private theorem replicate_add {α : Type} (x : α) (m n : Nat) :
    List.replicate (m + n) x = List.replicate m x ++ List.replicate n x := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

private theorem count_replicate_self {α : Type} [DecidableEq α] (x : α) (k : Nat) :
    (List.replicate k x).count x = k := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, count_cons_eq_self, ih]

private theorem count_replicate_ne {α : Type} [DecidableEq α] {x y : α} (h : x ≠ y) (k : Nat) :
    (List.replicate k y).count x = 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, count_cons_ne h, ih]

theorem sortABBlock_abEquiv {α : Type} [DecidableEq α] {a b : α} (hab : a ≠ b)
    {blk : List α} (hAll : AllAB a b blk) :
    ABEquiv a b blk (sortABBlock a b blk) := by
  unfold sortABBlock ABEquiv
  refine ⟨hAll, ?_, ?_, ?_⟩
  · intro x hx
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · left; exact (List.mem_replicate.mp hx).2
    · right; exact (List.mem_replicate.mp hx).2
  · rw [count_append_eq, count_replicate_self, count_replicate_ne hab]; omega
  · rw [count_append_eq, count_replicate_ne (Ne.symm hab), count_replicate_self]; omega

theorem sortAB_equivC {α : Type} [DecidableEq α] {a b : α} (hab : a ≠ b) (w : List α) :
    EquivC a b w (sortAB a b w) := by
  have hs := splitBlocksAux_allAB a b w
  have hblk0 := sortABBlock_abEquiv hab hs.1
  have hC0 : EquivC a b (splitBlocksAux a b w).1 (sortABBlock a b (splitBlocksAux a b w).1) :=
    (abEquiv_iff_equivC a b hab _ _ hs.1 hblk0.2.1).mp hblk0
  have hCrest : ∀ (rest : List (α × List α)),
      (∀ p ∈ rest, AllAB a b p.2) →
      EquivC a b
        (rest.foldr (fun (c, blk) acc => c :: blk ++ acc) [])
        ((rest.map (fun (c, blk) => (c, sortABBlock a b blk))).foldr
          (fun (c, blk) acc => c :: blk ++ acc) []) := by
    intro rest hrest
    induction rest with
    | nil => exact equivC_refl a b []
    | cons p ps ih =>
      rcases p with ⟨c, blk⟩
      have hpa : AllAB a b blk := hrest (c, blk) (by simp)
      have hpps : ∀ q ∈ ps, AllAB a b q.2 := fun q hq => hrest q (by simp [hq])
      have hbc := sortABBlock_abEquiv hab hpa
      have hC1 : EquivC a b blk (sortABBlock a b blk) :=
        (abEquiv_iff_equivC a b hab _ _ hpa hbc.2.1).mp hbc
      simp only [List.map_cons, List.foldr_cons]
      exact equivC_append_left [c] (equivC_append hC1 (ih hpps))
  have hfull : EquivC a b (reassemble (splitBlocksAux a b w)) (sortAB a b w) := by
    simpa [reassemble, sortAB] using equivC_append hC0 (hCrest _ (fun p hp => (hs.2 p hp).2))
  simpa [reassemble_splitBlocksAux] using hfull

theorem sortAB_eq_of_equivC {α : Type} [DecidableEq α] {a b : α} (hab : a ≠ b)
    {w1 w2 : List α} (hC : EquivC a b w1 w2) :
    sortAB a b w1 = sortAB a b w2 := by
  have hB : BlockEquiv a b w1 w2 := (equivC_iff_blockEquiv a b hab w1 w2).mp hC
  simp only [BlockEquiv] at hB
  have hblk_eq : ∀ {u v : List α}, ABEquiv a b u v → sortABBlock a b u = sortABBlock a b v := by
    intro u v huv
    simp only [sortABBlock, huv.2.2.1, huv.2.2.2]
  have hmap : ∀ {l1 l2 : List (α × List α)},
      ListRel (fun q1 q2 => q1.1 = q2.1 ∧ ABEquiv a b q1.2 q2.2) l1 l2 →
      l1.map (fun (c, blk) => (c, sortABBlock a b blk)) =
        l2.map (fun (c, blk) => (c, sortABBlock a b blk)) := by
    intro l1 l2 hrel
    induction hrel with
    | nil => rfl
    | cons hq _ ih =>
      simp only [List.map_cons, hq.1, hblk_eq hq.2, ih]
  unfold sortAB
  dsimp only
  rw [hblk_eq hB.1, hmap hB.2]

private theorem reassemble_append_sep {α : Type} (b0 b1 : List α) (c : α)
    (l1 l2 : List (α × List α)) :
    reassemble (b0, l1 ++ (c, b1) :: l2) =
      reassemble (b0, l1) ++ [c] ++ reassemble (b1, l2) := by
  have hfold : ∀ l1 : List (α × List α),
      (l1 ++ (c, b1) :: l2).foldr (fun (c, blk) acc => c :: blk ++ acc) [] =
        l1.foldr (fun (c, blk) acc => c :: blk ++ acc) [] ++ [c] ++ b1 ++
          l2.foldr (fun (c, blk) acc => c :: blk ++ acc) [] := by
    intro l
    induction l with
    | nil => simp
    | cons p ps ih =>
      simp only [List.cons_append, List.foldr_cons] at ih ⊢
      rw [ih]
      simp only [List.append_assoc]
  unfold reassemble
  dsimp only
  rw [hfold l1]
  simp only [List.append_assoc]

theorem sortAB_append_sep {α : Type} [DecidableEq α] (a b c : α)
    (hc : isAB a b c = false) (u v : List α) :
    sortAB a b (u ++ c :: v) = sortAB a b u ++ [c] ++ sortAB a b v := by
  unfold sortAB
  rw [splitBlocksAux_append_sep a b u c hc v]
  dsimp only
  rw [List.map_append, List.map_cons]
  exact reassemble_append_sep _ _ c _ _

theorem allAB_mono_dichotomy {α : Type} [DecidableEq α] (a b : α) (hab : a ≠ b) :
    ∀ blk : List α, AllAB a b blk → MonochromaticAB a b blk →
      blk = List.replicate blk.length a ∨ blk = List.replicate blk.length b := by
  intro blk
  induction blk with
  | nil => intro _ _; exact Or.inl rfl
  | cons x xs ih =>
    intro hAll hMono
    have hxsAll : AllAB a b xs := fun z hz => hAll z (by simp [hz])
    have hxsMono : MonochromaticAB a b xs :=
      ⟨fun p s h => hMono.1 (x :: p) s (by simpa [List.cons_append] using congrArg (x :: ·) h),
       fun p s h => hMono.2 (x :: p) s (by simpa [List.cons_append] using congrArg (x :: ·) h)⟩
    rcases hAll x (by simp) with rfl | rfl
    · rcases ih hxsAll hxsMono with hxs | hxs
      · left; rw [List.length_cons, List.replicate_succ, ← hxs]
      · cases xs with
        | nil => left; rfl
        | cons y ys =>
          simp only [List.length_cons, List.replicate_succ, List.cons.injEq] at hxs
          exfalso; exact hMono.1 [] ys (by simp [hxs.1])
    · rcases ih hxsAll hxsMono with hxs | hxs
      · cases xs with
        | nil => right; rfl
        | cons y ys =>
          simp only [List.length_cons, List.replicate_succ, List.cons.injEq] at hxs
          exfalso; exact hMono.2 [] ys (by simp [hxs.1])
      · right; rw [List.length_cons, List.replicate_succ, ← hxs]

theorem sortABBlock_eq_of_mono {α : Type} [DecidableEq α] {a b : α} (hab : a ≠ b)
    {blk : List α} (hAll : AllAB a b blk) (hMono : MonochromaticAB a b blk) :
    sortABBlock a b blk = blk := by
  rcases allAB_mono_dichotomy a b hab blk hAll hMono with h | h
  · generalize hL : blk.length = L at h
    subst h
    unfold sortABBlock
    rw [count_replicate_self, count_replicate_ne (Ne.symm hab), List.replicate_zero, List.append_nil]
  · generalize hL : blk.length = L at h
    subst h
    unfold sortABBlock
    rw [count_replicate_ne hab, count_replicate_self, List.replicate_zero, List.nil_append]

theorem sortAB_eq_of_mono {α : Type} [DecidableEq α] {a b : α} (hab : a ≠ b)
    {w : List α} (hMono : MonochromaticAB a b w) :
    sortAB a b w = w := by
  have hs := splitBlocksAux_allAB a b w
  have mono_sub : ∀ p u s, w = p ++ u ++ s → MonochromaticAB a b u := by
    intro p u s h
    refine ⟨fun q1 q2 hu => hMono.1 (p ++ q1) (q2 ++ s) ?_,
            fun q1 q2 hu => hMono.2 (p ++ q1) (q2 ++ s) ?_⟩
    · rw [h, hu]; simp only [List.append_assoc]
    · rw [h, hu]; simp only [List.append_assoc]
  have hw_eq : w = reassemble (splitBlocksAux a b w) := (reassemble_splitBlocksAux a b w).symm
  have h0_sub : ∃ s, w = (splitBlocksAux a b w).1 ++ s := by
    refine ⟨((splitBlocksAux a b w).2).foldr (fun (c, blk) acc => c :: blk ++ acc) [], ?_⟩
    exact hw_eq
  rcases h0_sub with ⟨s0, hs0⟩
  have h0_mono : MonochromaticAB a b (splitBlocksAux a b w).1 :=
    mono_sub [] _ s0 (by simpa using hs0)
  have hrest_mono : ∀ (rest : List (α × List α)),
      (∀ q ∈ rest, AllAB a b q.2) →
      (∃ pre, w = pre ++ rest.foldr (fun (c, blk) acc => c :: blk ++ acc) []) →
      rest.map (fun (c, blk) => (c, sortABBlock a b blk)) = rest := by
    intro rest hall ⟨pre, hpre⟩
    induction rest generalizing pre with
    | nil => rfl
    | cons p ps ih =>
      rcases p with ⟨c, blk⟩
      simp only [List.foldr_cons] at hpre
      have hbm : MonochromaticAB a b blk :=
        mono_sub (pre ++ [c]) blk (ps.foldr (fun (c, blk) acc => c :: blk ++ acc) [])
          (by simpa [List.append_assoc] using hpre)
      have hba : AllAB a b blk := hall (c, blk) (by simp)
      have hps : ps.map (fun (c, blk) => (c, sortABBlock a b blk)) = ps :=
        ih (fun q hq => hall q (by simp [hq])) (pre ++ [c] ++ blk)
          (by simpa [List.append_assoc] using hpre)
      simp only [List.map_cons, sortABBlock_eq_of_mono hab hba hbm, hps]
  have hrest_ex : ∃ pre, w = pre ++ (splitBlocksAux a b w).2.foldr (fun (c, blk) acc => c :: blk ++ acc) [] :=
    ⟨(splitBlocksAux a b w).1, hw_eq⟩
  unfold sortAB
  dsimp only
  rw [sortABBlock_eq_of_mono hab hs.1 h0_mono,
      hrest_mono _ (fun q hq => (hs.2 q hq).2) hrest_ex]
  exact reassemble_splitBlocksAux a b w

theorem sortABBlock_append_replicate_b {α : Type} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (blk : List α) (j : Nat) :
    sortABBlock a b (blk ++ List.replicate j b) = sortABBlock a b blk ++ List.replicate j b := by
  unfold sortABBlock
  rw [count_append_eq, count_append_eq, count_replicate_ne hab, Nat.add_zero,
      count_replicate_self, replicate_add, List.append_assoc]

theorem sortABBlock_replicate_a_append {α : Type} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (blk : List α) (k : Nat) :
    sortABBlock a b (List.replicate k a ++ blk) = List.replicate k a ++ sortABBlock a b blk := by
  unfold sortABBlock
  rw [count_append_eq, count_append_eq, count_replicate_self,
      count_replicate_ne (Ne.symm hab), Nat.zero_add,
      replicate_add, List.append_assoc]

theorem sortAB_append_replicate_b {α : Type} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (p : List α) (j : Nat) :
    sortAB a b (p ++ List.replicate j b) = sortAB a b p ++ List.replicate j b := by
  by_cases hp : 0 < nonABCount a b p
  · rcases split_last_nonAB hp with ⟨p0, c, pend, hc, hpend, hpeq⟩
    have hap : AllAB a b (pend ++ List.replicate j b) := by
      intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact hpend x hx
      · right; exact (List.mem_replicate.mp hx).2
    have hsort_tail : sortAB a b (pend ++ List.replicate j b) = sortAB a b pend ++ List.replicate j b := by
      unfold sortAB
      rw [splitBlocksAux_allAB_eq a b _ hap, splitBlocksAux_allAB_eq a b _ hpend]
      dsimp only [reassemble]
      simp only [List.map_nil, List.foldr_nil, List.append_nil]
      exact sortABBlock_append_replicate_b hab pend j
    rw [hpeq]
    have h1 : p0 ++ [c] ++ pend ++ List.replicate j b = p0 ++ c :: (pend ++ List.replicate j b) := by
      simp [List.append_assoc]
    have h2 : p0 ++ [c] ++ pend = p0 ++ c :: pend := by simp [List.append_assoc]
    rw [h1, sortAB_append_sep a b c hc, hsort_tail, h2, sortAB_append_sep a b c hc]
    simp only [List.append_assoc]
  · have hp0 : nonABCount a b p = 0 := Nat.eq_zero_of_not_pos hp
    have hpAB : AllAB a b p := allAB_of_nonABCount_zero hp0
    have hap : AllAB a b (p ++ List.replicate j b) := by
      intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact hpAB x hx
      · right; exact (List.mem_replicate.mp hx).2
    unfold sortAB
    rw [splitBlocksAux_allAB_eq a b _ hap, splitBlocksAux_allAB_eq a b _ hpAB]
    dsimp only [reassemble]
    simp only [List.map_nil, List.foldr_nil, List.append_nil]
    exact sortABBlock_append_replicate_b hab p j

theorem sortAB_replicate_a_append {α : Type} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (s : List α) (k : Nat) :
    sortAB a b (List.replicate k a ++ s) = List.replicate k a ++ sortAB a b s := by
  by_cases hs : 0 < nonABCount a b s
  · rcases split_first_nonAB hs with ⟨sbeg, c, s0, hsbeg, hc, hseq⟩
    have has : AllAB a b (List.replicate k a ++ sbeg) := by
      intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · left; exact (List.mem_replicate.mp hx).2
      · exact hsbeg x hx
    have hsort_head : sortAB a b (List.replicate k a ++ sbeg) = List.replicate k a ++ sortAB a b sbeg := by
      unfold sortAB
      rw [splitBlocksAux_allAB_eq a b _ has, splitBlocksAux_allAB_eq a b _ hsbeg]
      dsimp only [reassemble]
      simp only [List.map_nil, List.foldr_nil, List.append_nil]
      exact sortABBlock_replicate_a_append hab sbeg k
    rw [hseq]
    have h1 : List.replicate k a ++ (sbeg ++ [c] ++ s0) = (List.replicate k a ++ sbeg) ++ c :: s0 := by
      simp [List.append_assoc]
    have h2 : sbeg ++ [c] ++ s0 = sbeg ++ c :: s0 := by simp [List.append_assoc]
    rw [h1, sortAB_append_sep a b c hc, hsort_head, h2, sortAB_append_sep a b c hc]
    simp only [List.append_assoc]
  · have hs0 : nonABCount a b s = 0 := Nat.eq_zero_of_not_pos hs
    have hsAB : AllAB a b s := allAB_of_nonABCount_zero hs0
    have has : AllAB a b (List.replicate k a ++ s) := by
      intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · left; exact (List.mem_replicate.mp hx).2
      · exact hsAB x hx
    unfold sortAB
    rw [splitBlocksAux_allAB_eq a b _ has, splitBlocksAux_allAB_eq a b _ hsAB]
    dsimp only [reassemble]
    simp only [List.map_nil, List.foldr_nil, List.append_nil]
    exact sortABBlock_replicate_a_append hab s k

theorem polarizedAB_decomp {α : Type} [DecidableEq α] {a b : α} (hab : a ≠ b) {l : List α}
    (hPol : PolarizedAB a b l) :
    ∃ j k core, l = List.replicate j b ++ core ++ List.replicate k a ∧
      core ≠ [] ∧ BoundaryIsolated a b core ∧ MonochromaticAB a b core := by
  rcases hPol with ⟨hNotAll, hNoLeftA, hNoRightB, hMono⟩
  have hpos : 0 < nonABCount a b l := by
    apply Classical.byContradiction
    intro hle
    exact hNotAll (allAB_of_nonABCount_zero (Nat.eq_zero_of_not_pos hle))
  rcases split_first_nonAB hpos with ⟨pre, c1, rest1, hpre, hc1, hl1⟩
  have mono_sub : ∀ p u s, l = p ++ u ++ s → MonochromaticAB a b u := by
    intro p u s h
    refine ⟨fun q1 q2 hu => hMono.1 (p ++ q1) (q2 ++ s) ?_,
            fun q1 q2 hu => hMono.2 (p ++ q1) (q2 ++ s) ?_⟩
    · rw [h, hu]; simp only [List.append_assoc]
    · rw [h, hu]; simp only [List.append_assoc]
  have hpreMono := mono_sub [] pre (c1 :: rest1) (by simpa using hl1)
  have hpre_b : ∃ j, pre = List.replicate j b := by
    rcases allAB_mono_dichotomy a b hab pre hpre hpreMono with ha | hb
    · cases hlen : pre.length with
      | zero => exact ⟨0, List.length_eq_zero_iff.mp hlen⟩
      | succ m =>
        rw [hlen, List.replicate_succ] at ha
        exfalso; exact hNoLeftA a (List.replicate m a ++ c1 :: rest1)
          (by rw [hl1, ha]; simp [List.cons_append]) rfl
    · exact ⟨pre.length, hb⟩
  rcases hpre_b with ⟨j, rfl⟩
  have hpos_rest : 0 < nonABCount a b (c1 :: rest1) := by
    have h1 : nonABCount a b [c1] = 1 := by simp [nonABCount, hc1]
    have h2 : nonABCount a b (c1 :: rest1) = nonABCount a b [c1] + nonABCount a b rest1 :=
      nonABCount_append a b [c1] rest1
    omega
  rcases split_last_nonAB hpos_rest with ⟨mid_init, c2, suf, hc2, hsuf, hl2⟩
  have hl_full : l = List.replicate j b ++ (mid_init ++ [c2]) ++ suf := by
    calc l = List.replicate j b ++ [c1] ++ rest1 := hl1
      _ = List.replicate j b ++ (c1 :: rest1) := by simp [List.append_assoc]
      _ = List.replicate j b ++ (mid_init ++ [c2] ++ suf) := by rw [hl2]
      _ = List.replicate j b ++ (mid_init ++ [c2]) ++ suf := by simp [List.append_assoc]
  have hsufMono := mono_sub (List.replicate j b ++ (mid_init ++ [c2])) suf []
    (by simpa [List.append_assoc] using hl_full)
  have hsuf_a : ∃ k, suf = List.replicate k a := by
    rcases allAB_mono_dichotomy a b hab suf hsuf hsufMono with ha | hb
    · exact ⟨suf.length, ha⟩
    · cases hlen : suf.length with
      | zero => exact ⟨0, List.length_eq_zero_iff.mp hlen⟩
      | succ m =>
        exfalso
        rw [hlen] at hb
        have hrep : List.replicate (m + 1) b = List.replicate m b ++ [b] := replicate_add b m 1
        have hl_end : l = (List.replicate j b ++ (mid_init ++ [c2]) ++ List.replicate m b) ++ [b] := by
          rw [hl_full, hb, hrep]; simp only [List.append_assoc]
        exact hNoRightB _ b hl_end rfl
  rcases hsuf_a with ⟨k, rfl⟩
  have hcore_ne : mid_init ++ [c2] ≠ [] := by simp
  have hcore_BI : BoundaryIsolated a b (mid_init ++ [c2]) := by
    refine ⟨?_, ?_⟩
    · intro x t hx
      have heq : x :: t ++ List.replicate k a = c1 :: rest1 := by
        calc x :: t ++ List.replicate k a = (mid_init ++ [c2]) ++ List.replicate k a := by rw [hx]
          _ = mid_init ++ [c2] ++ List.replicate k a := by simp [List.append_assoc]
          _ = c1 :: rest1 := hl2.symm
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, _⟩
      exact isAB_false_iff.mp hc1
    · intro init x hx
      have hlen : mid_init.length = init.length := by
        have hl := congrArg List.length hx
        simp at hl
        exact hl
      have hx2 : c2 = x := by
        simpa using (List.append_inj hx hlen).2
      subst hx2
      exact isAB_false_iff.mp hc2
  have hcore_mono := mono_sub (List.replicate j b) (mid_init ++ [c2]) (List.replicate k a)
    (by simpa [List.append_assoc] using hl_full)
  exact ⟨j, k, mid_init ++ [c2], hl_full, hcore_ne, hcore_BI, hcore_mono⟩

theorem sortAB_append_polarized {α : Type} [DecidableEq α] {a b : α} (hab : a ≠ b)
    {l : List α} (hPol : PolarizedAB a b l) (p s : List α) :
    sortAB a b (p ++ l ++ s) = sortAB a b p ++ l ++ sortAB a b s := by
  rcases polarizedAB_decomp hab hPol with ⟨j, k, core, rfl, hne, hBI, hMono⟩
  have h_rev : ∃ core_pre c2, core = core_pre ++ [c2] ∧ c2 ≠ a ∧ c2 ≠ b := by
    have ⟨u, x, hux⟩ : ∃ u x, core = u ++ [x] := by
      cases hr : core.reverse with
      | nil => exact absurd (List.reverse_eq_nil_iff.mp hr) hne
      | cons x xs =>
        refine ⟨xs.reverse, x, ?_⟩
        have := congrArg List.reverse hr
        simpa [List.reverse_reverse, List.reverse_cons] using this
    rcases hBI.2 u x hux with ⟨hxa, hxb⟩
    exact ⟨u, x, hux, hxa, hxb⟩
  rcases h_rev with ⟨core_pre, c2, hcore_eq, hc2a, hc2b⟩
  have hc2 : isAB a b c2 = false := isAB_false_iff.mpr ⟨hc2a, hc2b⟩
  have hleft_core : sortAB a b (p ++ List.replicate j b ++ core_pre) =
      sortAB a b p ++ List.replicate j b ++ core_pre := by
    cases core_pre with
    | nil =>
      simpa using sortAB_append_replicate_b hab p j
    | cons c1 mid =>
      have hc1_ab := hBI.1 c1 (mid ++ [c2]) (by rw [hcore_eq]; simp [List.cons_append])
      have hc1 : isAB a b c1 = false := isAB_false_iff.mpr hc1_ab
      have hmid_mono : MonochromaticAB a b mid := by
        refine ⟨fun q1 q2 hm => hMono.1 (c1 :: q1) (q2 ++ [c2]) ?_,
                fun q1 q2 hm => hMono.2 (c1 :: q1) (q2 ++ [c2]) ?_⟩
        · rw [hcore_eq, hm]; simp [List.cons_append, List.append_assoc]
        · rw [hcore_eq, hm]; simp [List.cons_append, List.append_assoc]
      calc sortAB a b (p ++ List.replicate j b ++ c1 :: mid)
          = sortAB a b (p ++ List.replicate j b) ++ [c1] ++ sortAB a b mid :=
              sortAB_append_sep a b c1 hc1 (p ++ List.replicate j b) mid
        _ = (sortAB a b p ++ List.replicate j b) ++ [c1] ++ mid := by
              rw [sortAB_append_replicate_b hab p j, sortAB_eq_of_mono hab hmid_mono]
        _ = sortAB a b p ++ List.replicate j b ++ (c1 :: mid) := by
              simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hcore_eq]
  calc sortAB a b (p ++ (List.replicate j b ++ (core_pre ++ [c2]) ++ List.replicate k a) ++ s)
      = sortAB a b ((p ++ List.replicate j b ++ core_pre) ++ c2 :: (List.replicate k a ++ s)) := by
          simp only [List.append_assoc, List.cons_append, List.nil_append]
    _ = sortAB a b (p ++ List.replicate j b ++ core_pre) ++ [c2] ++ sortAB a b (List.replicate k a ++ s) :=
          sortAB_append_sep a b c2 hc2 _ _
    _ = (sortAB a b p ++ List.replicate j b ++ core_pre) ++ [c2] ++ (List.replicate k a ++ sortAB a b s) := by
          rw [hleft_core, sortAB_replicate_a_append hab s k]
    _ = sortAB a b p ++ (List.replicate j b ++ (core_pre ++ [c2]) ++ List.replicate k a) ++ sortAB a b s := by
          simp only [List.append_assoc]

private theorem commRules_swap {α : Type} (a b : α) {u v : List α}
    (h : Step (commRules b a) u v) : Step (commRules a b) u v := by
  cases h with
  | mk p s r hr =>
    simp [commRules] at hr
    rcases hr with rfl | rfl
    · exact Step.mk p s { lhs := [b, a], rhs := [a, b] } (by simp [commRules])
    · exact Step.mk p s { lhs := [a, b], rhs := [b, a] } (by simp [commRules])

private theorem steps_comm_swap {α : Type} (R : SRS α) (a b : α) {u v : List α}
    (h : Steps (R ++ commRules b a) u v) : Steps (R ++ commRules a b) u v := by
  induction h with
  | refl => exact Steps.refl _
  | tail _ hs ih =>
    cases hs with
    | mk p s r hr =>
      simp only [List.mem_append] at hr
      rcases hr with hr | hr
      · exact Steps.tail ih (Step.mk p s r (List.mem_append.mpr (Or.inl hr)))
      · simp only [commRules, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact Steps.tail ih (Step.mk p s { lhs := [b, a], rhs := [a, b] }
            (List.mem_append.mpr (Or.inr (by simp [commRules]))))
        · exact Steps.tail ih (Step.mk p s { lhs := [a, b], rhs := [b, a] }
            (List.mem_append.mpr (Or.inr (by simp [commRules]))))

/-- **Open Problem 42(2) — Full Polarized Preservation Theorem**:
Covers all 7 preserving boundary profiles (either every rule LHS is `PolarizedAB a b` or
every rule LHS is `PolarizedAB b a`), without assuming `[DecidableEq α]` or `a ≠ b`. -/
theorem polarized_preservation {α : Type} {R : SRS α}
    (hSLR : StrictlyLengthReducing R) (hConf : Confluent R) (a b : α)
    (hPol : (∀ r ∈ R, PolarizedAB a b r.lhs) ∨ (∀ r ∈ R, PolarizedAB b a r.lhs)) :
    Confluent (R ++ commRules a b) ∧ UniqueNormalFormsModC R a b := by
  classical
  have helper : ∀ (x y : α), (∀ r ∈ R, PolarizedAB x y r.lhs) →
      Confluent (R ++ commRules x y) ∧ UniqueNormalFormsModC R x y := by
    intro x y hP
    by_cases hxy : x = y
    · subst hxy
      have step_self : ∀ {u v : List α}, Step (R ++ commRules x x) u v → u = v ∨ Step R u v := by
        intro u v hs
        cases hs with
        | mk p s r hr =>
          simp [List.mem_append, commRules] at hr
          rcases hr with hr | rfl
          · exact Or.inr (Step.mk p s r hr)
          · exact Or.inl rfl
      have steps_to_R : ∀ {u v : List α}, Steps (R ++ commRules x x) u v → Steps R u v := by
        intro u v hs
        induction hs with
        | refl => exact Steps.refl _
        | tail _ st ih =>
          rcases step_self st with rfl | hR
          · exact ih
          · exact Steps.tail ih hR
      have hConfMod : Confluent (R ++ commRules x x) := by
        intro w u v hu hv
        rcases hConf w u v (steps_to_R hu) (steps_to_R hv) with ⟨m, hum, hvm⟩
        exact ⟨m, stepsR_to_stepsR' hum, stepsR_to_stepsR' hvm⟩
      exact ⟨hConfMod, (confluence_equivalences hSLR x x).2.2.mp hConfMod⟩
    · have hConfMod : Confluent (R ++ commRules x y) := by
        apply modulo_newman_length_reducing hSLR x y
        intro w1 w2 u v h1 hC h2
        cases h1 with
        | mk p1 s1 r1 hr1 =>
          cases h2 with
          | mk p2 s2 r2 hr2 =>
            let wStar := sortAB x y (p1 ++ r1.lhs ++ s1)
            have hw1 : wStar = sortAB x y p1 ++ r1.lhs ++ sortAB x y s1 :=
              sortAB_append_polarized hxy (hP r1 hr1) p1 s1
            have hw2_eq : wStar = sortAB x y (p2 ++ r2.lhs ++ s2) :=
              sortAB_eq_of_equivC hxy hC
            have hw2 : wStar = sortAB x y p2 ++ r2.lhs ++ sortAB x y s2 :=
              hw2_eq.trans (sortAB_append_polarized hxy (hP r2 hr2) p2 s2)
            let uStar := sortAB x y p1 ++ r1.rhs ++ sortAB x y s1
            let vStar := sortAB x y p2 ++ r2.rhs ++ sortAB x y s2
            have hsu : Step R wStar uStar := by
              rw [hw1]; exact Step.mk (sortAB x y p1) (sortAB x y s1) r1 hr1
            have hsv : Step R wStar vStar := by
              rw [hw2]; exact Step.mk (sortAB x y p2) (sortAB x y s2) r2 hr2
            rcases hConf wStar uStar vStar (Steps.tail (Steps.refl _) hsu) (Steps.tail (Steps.refl _) hsv) with
              ⟨m, hum, hvm⟩
            have hCu : EquivC x y (p1 ++ r1.rhs ++ s1) uStar :=
              equivC_append (equivC_append_right r1.rhs (sortAB_equivC hxy p1)) (sortAB_equivC hxy s1)
            have hCv : EquivC x y (p2 ++ r2.rhs ++ s2) vStar :=
              equivC_append (equivC_append_right r2.rhs (sortAB_equivC hxy p2)) (sortAB_equivC hxy s2)
            exact ⟨m, steps_trans (equivC_to_stepsR' hCu) (stepsR_to_stepsR' hum),
              steps_trans (equivC_to_stepsR' hCv) (stepsR_to_stepsR' hvm)⟩
      exact ⟨hConfMod, (confluence_equivalences hSLR x y).2.2.mp hConfMod⟩
  rcases hPol with hPolAB | hPolBA
  · exact helper a b hPolAB
  · have hBA := (helper b a hPolBA).1
    have hConfAB : Confluent (R ++ commRules a b) := by
      intro w u v hu hv
      rcases hBA w u v (steps_comm_swap R b a hu) (steps_comm_swap R b a hv) with ⟨m, hum, hvm⟩
      exact ⟨m, steps_comm_swap R a b hum, steps_comm_swap R a b hvm⟩
    exact ⟨hConfAB, (confluence_equivalences hSLR a b).2.2.mp hConfAB⟩

/-- Alphabet 0: drops `AnchoredRules` (`aa → d`, `ad → d`, `da → d`, `dd → d`);
contains zero occurrences of `b` and satisfies `MonochromaticAB`, yet breaks `UniqueNormalFormsModC`. -/
inductive S0 where
  | a | b | d
  deriving DecidableEq, Repr

def R0 : SRS S0 :=
  [ { lhs := [.a, .a], rhs := [.d] },
    { lhs := [.a, .d], rhs := [.d] },
    { lhs := [.d, .a], rhs := [.d] },
    { lhs := [.d, .d], rhs := [.d] } ]

theorem R0_slr : StrictlyLengthReducing R0 := by
  intro r hr; simp [R0] at hr; rcases hr with rfl | rfl | rfl | rfl <;> decide

theorem R0_confluent : Confluent R0 := by
  apply newman_length_reducing R0_slr
  intro w u v hu hv
  rcases step_pair_disjoint_or_overlap hu hv with hjoin | ⟨p, d, s1, s2, r1, r2, hr1, hr2, hdlt, _, h1, h2, heq⟩
  · exact hjoin
  · simp [R0] at hr1 hr2
    have hlen1 : r1.lhs.length = 2 := by rcases hr1 with rfl | rfl | rfl | rfl <;> rfl
    have hlen2 : r2.lhs.length = 2 := by rcases hr2 with rfl | rfl | rfl | rfl <;> rfl
    have hrhs1 : r1.rhs = [S0.d] := by rcases hr1 with rfl | rfl | rfl | rfl <;> rfl
    have hrhs2 : r2.rhs = [S0.d] := by rcases hr2 with rfl | rfl | rfl | rfl <;> rfl
    have r0_dz : ∀ z : S0, z = S0.a ∨ z = S0.d → Step R0 [S0.d, z] [S0.d] := by
      intro z hz
      rcases hz with rfl | rfl
      · exact Step.mk [] [] { lhs := [S0.d, S0.a], rhs := [S0.d] } (by simp [R0])
      · exact Step.mk [] [] { lhs := [S0.d, S0.d], rhs := [S0.d] } (by simp [R0])
    have r0_xd : ∀ x : S0, x = S0.a ∨ x = S0.d → Step R0 [x, S0.d] [S0.d] := by
      intro x hx
      rcases hx with rfl | rfl
      · exact Step.mk [] [] { lhs := [S0.a, S0.d], rhs := [S0.d] } (by simp [R0])
      · exact Step.mk [] [] { lhs := [S0.d, S0.d], rhs := [S0.d] } (by simp [R0])
    have hlhs1_ad : ∀ z ∈ r1.lhs, z = S0.a ∨ z = S0.d := by
      intro z hz
      rcases hr1 with rfl | rfl | rfl | rfl <;> simp at hz <;> rcases hz with rfl | rfl <;> simp
    have hlhs2_ad : ∀ z ∈ r2.lhs, z = S0.a ∨ z = S0.d := by
      intro z hz
      rcases hr2 with rfl | rfl | rfl | rfl <;> simp at hz <;> rcases hz with rfl | rfl <;> simp
    have joinSym : ∀ x y : List S0, Joinable R0 x y → Joinable R0 y x := by
      rintro x y ⟨m, hm1, hm2⟩; exact ⟨m, hm2, hm1⟩
    cases d with
    | nil =>
      simp only [List.nil_append] at heq
      have hr_eq : r1.lhs = r2.lhs := by
        cases h10 : r1.lhs with
        | nil => simp [h10] at hlen1
        | cons a1 t1 =>
          cases t1 with
          | nil => simp [h10] at hlen1
          | cons b1 t1' =>
            cases t1' with
            | cons _ _ => simp [h10] at hlen1
            | nil =>
              cases h20 : r2.lhs with
              | nil => simp [h20] at hlen2
              | cons a2 t2 =>
                cases t2 with
                | nil => simp [h20] at hlen2
                | cons b2 t2' =>
                  cases t2' with
                  | cons _ _ => simp [h20] at hlen2
                  | nil =>
                    rw [h10, h20] at heq
                    simp only [List.cons_append, List.cons.injEq] at heq
                    simp [heq.1, heq.2.1]
      have hs12 : s1 = s2 := by
        rw [hr_eq] at heq
        exact List.append_cancel_left heq
      have checkCase : Joinable R0 (p ++ r1.rhs ++ s1) (p ++ [] ++ r2.rhs ++ s2) := by
        rw [hrhs1, hrhs2, hs12]
        exact ⟨p ++ [S0.d] ++ s2, Steps.refl _, by simpa using Steps.refl (p ++ [S0.d] ++ s2)⟩
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact checkCase
      · exact joinSym _ _ checkCase
    | cons d0 ds =>
      cases ds with
      | nil =>
        cases h20 : r2.lhs with
        | nil => simp [h20] at hlen2
        | cons x2 t2 =>
          cases t2 with
          | nil => simp [h20] at hlen2
          | cons y2 t2' =>
            cases t2' with
            | cons _ _ => simp [h20] at hlen2
            | nil =>
              cases h10 : r1.lhs with
              | nil => simp [h10] at hlen1
              | cons x1 t1 =>
                cases t1 with
                | nil => simp [h10] at hlen1
                | cons y1 t1' =>
                  cases t1' with
                  | cons _ _ => simp [h10] at hlen1
                  | nil =>
                    rw [h10, h20] at heq
                    simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
                    rcases heq with ⟨rfl, hy1, hs12⟩
                    have hx1_ad : x1 = S0.a ∨ x1 = S0.d := hlhs1_ad x1 (by simp [h10])
                    have hy2_ad : y2 = S0.a ∨ y2 = S0.d := hlhs2_ad y2 (by simp [h20])
                    have hs1_eq : s1 = y2 :: s2 := hs12
                    have checkCase : Joinable R0 (p ++ r1.rhs ++ s1) (p ++ [x1] ++ r2.rhs ++ s2) := by
                      rw [hrhs1, hrhs2, hs1_eq]
                      refine ⟨p ++ [S0.d] ++ s2, ?_, ?_⟩
                      · simpa [List.append_assoc, List.cons_append] using
                          Steps.tail (Steps.refl _) (by simpa [List.append_assoc] using step_append_left p (step_append_right s2 (r0_dz y2 hy2_ad)))
                      · simpa [List.append_assoc, List.cons_append] using
                          Steps.tail (Steps.refl _) (by simpa [List.append_assoc] using step_append_left p (step_append_right s2 (r0_xd x1 hx1_ad)))
                    rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact checkCase
                    · exact joinSym _ _ checkCase
      | cons _ _ => rw [hlen1] at hdlt; simp at hdlt; omega

/-- Sharpness 5: dropping `AnchoredRules` (`¬ AllAB a b r.lhs`) breaks `UniqueNormalFormsModC`,
even when `R` is strictly length-reducing, confluent, `b`-free, and `MonochromaticAB`. -/
theorem sharpness_drop_anchored :
    StrictlyLengthReducing R0 ∧ Confluent R0 ∧
    (∀ r ∈ R0, S0.b ∉ r.lhs ∧ S0.b ∉ r.rhs) ∧
    (∀ r ∈ R0, MonochromaticAB S0.a S0.b r.lhs) ∧
    ¬ UniqueNormalFormsModC R0 S0.a S0.b := by
  refine ⟨R0_slr, R0_confluent, ?_, ?_, ?_⟩
  · intro r hr; simp [R0] at hr; rcases hr with rfl | rfl | rfl | rfl <;> simp
  · intro r hr; simp [R0] at hr; rcases hr with rfl | rfl | rfl | rfl <;>
      exact ⟨fun p s h => by cases p with | nil => simp at h | cons _ p1 => cases p1 with | nil => simp at h | cons _ _ => simp at h,
             fun p s h => by cases p with | nil => simp at h | cons _ p1 => cases p1 with | nil => simp at h | cons _ _ => simp at h⟩
  · intro hUN
    have mono1 : MonochromaticAB S0.a S0.b [.b, .d] := by
      constructor <;> intro p s h <;> cases p with | nil => simp at h | cons _ p1 => cases p1 with | nil => simp at h | cons _ _ => simp at h
    have mono2 : MonochromaticAB S0.a S0.b [.d, .b] := by
      constructor <;> intro p s h <;> cases p with | nil => simp at h | cons _ p1 => cases p1 with | nil => simp at h | cons _ _ => simp at h
    have irr1 : IrreducibleModC R0 S0.a S0.b [.b, .d] := by
      intro w' hC ⟨v, hv⟩
      rw [equivC_eq_of_mono mono1 hC] at hv
      generalize hw : [S0.b, S0.d] = w at hv
      cases hv with | mk p s r hr =>
        simp [R0] at hr
        rcases hr with rfl | rfl | rfl | rfl <;>
          cases p with | nil => simp at hw | cons _ p1 => cases p1 with | nil => simp at hw | cons _ _ => simp at hw
    have irr2 : IrreducibleModC R0 S0.a S0.b [.d, .b] := by
      intro w' hC ⟨v, hv⟩
      rw [equivC_eq_of_mono mono2 hC] at hv
      generalize hw : [S0.d, S0.b] = w at hv
      cases hv with | mk p s r hr =>
        simp [R0] at hr
        rcases hr with rfl | rfl | rfl | rfl <;>
          cases p with | nil => simp at hw | cons _ p1 => cases p1 with | nil => simp at hw | cons _ _ => simp at hw
    have hs1 : Step (R0 ++ commRules S0.a S0.b) [S0.b, .a, .a] [.b, .d] :=
      Step.mk [S0.b] [] { lhs := [S0.a, S0.a], rhs := [S0.d] } (by simp [R0])
    have hsC : Step (R0 ++ commRules S0.a S0.b) [S0.b, .a, .a] [.a, .b, .a] :=
      Step.mk [] [S0.a] { lhs := [S0.b, S0.a], rhs := [S0.a, S0.b] } (by simp [commRules])
    have hsC2 : Step (R0 ++ commRules S0.a S0.b) [S0.a, .b, .a] [.a, .a, .b] :=
      Step.mk [S0.a] [] { lhs := [S0.b, S0.a], rhs := [S0.a, S0.b] } (by simp [commRules])
    have hs2 : Step (R0 ++ commRules S0.a S0.b) [S0.a, .a, .b] [.d, .b] :=
      Step.mk [] [S0.b] { lhs := [S0.a, S0.a], rhs := [S0.d] } (by simp [R0])
    have hconv : Conv (R0 ++ commRules S0.a S0.b) [S0.b, .d] [.d, .b] :=
      Conv.trans (Conv.symm (Conv.step hs1))
        (Conv.trans (Conv.step hsC) (Conv.trans (Conv.step hsC2) (Conv.step hs2)))
    have heq := equivC_eq_of_mono mono1 (hUN [S0.b, .d] [.d, .b] irr1 irr2 hconv)
    simp at heq

/-- Boundary profile `(L_a, L_b, R_a, R_b)` permitting `a` / `b` on the left / right boundaries
of anchored monochromatic rules. -/
def MatchesProfile {α : Type} (a b : α) (L_a L_b R_a R_b : Bool) (R : SRS α) : Prop :=
  ∀ r ∈ R, ¬ AllAB a b r.lhs ∧ MonochromaticAB a b r.lhs ∧
    (L_a = false → ∀ x t, r.lhs = x :: t → x ≠ a) ∧
    (L_b = false → ∀ x t, r.lhs = x :: t → x ≠ b) ∧
    (R_a = false → ∀ init x, r.lhs = init ++ [x] → x ≠ a) ∧
    (R_b = false → ∀ init x, r.lhs = init ++ [x] → x ≠ b)

def ProfilePreserves (L_a L_b R_a R_b : Bool) : Prop :=
  ∀ (α : Type) (a b : α) (R : SRS α),
    StrictlyLengthReducing R → Confluent R → MatchesProfile a b L_a L_b R_a R_b R →
    UniqueNormalFormsModC R a b

/-- **Open Problem 42(2) — Exact 16-Profile If-and-Only-If Dichotomy**:
Among all `2^4 = 16` boundary profiles `(L_a, L_b, R_a, R_b)` for strictly length-reducing,
confluent, anchored, `{a, b}`-monochromatic SRSs, uniqueness of normal forms modulo `{ab ↔ ba}`
holds universally if and only if `(L_a = false ∧ R_b = false) ∨ (L_b = false ∧ R_a = false)`
(exactly 7 preserving profiles vs. 9 failing profiles). -/
theorem syntactic_profile_dichotomy (L_a L_b R_a R_b : Bool) :
    ProfilePreserves L_a L_b R_a R_b ↔
      ((L_a = false ∧ R_b = false) ∨ (L_b = false ∧ R_a = false)) := by
  constructor
  · intro hProf
    apply Classical.byContradiction
    intro hBad
    have hcases : (L_a = true ∧ L_b = true) ∨ (R_a = true ∧ R_b = true) ∨
        (L_b = true ∧ R_b = true) ∨ (L_a = true ∧ R_a = true) := by
      cases L_a <;> cases L_b <;> cases R_a <;> cases R_b <;> simp at hBad <;> simp
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · apply sharpness_drop_left_boundary.2.2.2
      apply hProf S2 S2.a S2.b R2' R2'_slr R2'_confluent
      intro r hr
      have hr2 := sharpness_drop_left_boundary.2.2.1 r hr
      have hr_nab : ¬ AllAB S2.a S2.b r.lhs := by
        intro hAll
        simp [R2'] at hr
        rcases hr with rfl | rfl
        · have := hAll S2.c (by simp); simp at this
        · have := hAll S2.c (by simp); simp at this
      exact ⟨hr_nab, hr2.2, fun h => by contradiction, fun h => by contradiction,
        fun _ init x hx => (hr2.1 init x hx).1, fun _ init x hx => (hr2.1 init x hx).2⟩
    · apply sharpness_drop_right_boundary.2.2.2
      apply hProf S2 S2.a S2.b R2 R2_slr R2_confluent
      intro r hr
      have hr2 := sharpness_drop_right_boundary.2.2.1 r hr
      have hr_nab : ¬ AllAB S2.a S2.b r.lhs := by
        intro hAll
        simp [R2] at hr
        rcases hr with rfl | rfl
        · have := hAll S2.c (by simp); simp at this
        · have := hAll S2.c (by simp); simp at this
      exact ⟨hr_nab, hr2.2, fun _ x t hx => (hr2.1 x t hx).1,
        fun _ x t hx => (hr2.1 x t hx).2, fun h => by contradiction, fun h => by contradiction⟩
    · apply sharpness_drop_boundary_no_a.2.2.2
      apply hProf S1 S1.a S1.b R1 R1_slr R1_confluent
      intro r hr
      have hr_no_a := sharpness_drop_boundary_no_a.2.2.1 r hr
      have hr_nab : ¬ AllAB S1.a S1.b r.lhs := by
        intro hAll
        simp [R1] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · have := hAll S1.x (by simp); simp at this
        · have := hAll S1.z (by simp); simp at this
        · have := hAll S1.y1 (by simp); simp at this
        · have := hAll S1.x (by simp); simp at this
      have hr_mono : MonochromaticAB S1.a S1.b r.lhs :=
        ⟨fun p s heq => hr_no_a.1 (by rw [heq]; simp),
         fun p s heq => hr_no_a.1 (by rw [heq]; simp)⟩
      exact ⟨hr_nab, hr_mono, fun _ hd t hx hxa => hr_no_a.1 (by rw [hx, hxa]; simp),
        fun h => by contradiction,
        fun _ init lst hx hxa => hr_no_a.1 (by rw [hx, hxa]; simp),
        fun h => by contradiction⟩
    · have hUN_swap : ¬ UniqueNormalFormsModC R1 S1.b S1.a := by
        intro hUN
        apply sharpness_drop_boundary_no_a.2.2.2
        have hCR := (confluence_equivalences R1_slr S1.b S1.a).2.2.mpr hUN
        have hConfAB : Confluent (R1 ++ commRules S1.a S1.b) := by
          intro w u v hu hv
          rcases hCR w u v (steps_comm_swap R1 S1.b S1.a hu) (steps_comm_swap R1 S1.b S1.a hv) with ⟨m, hum, hvm⟩
          exact ⟨m, steps_comm_swap R1 S1.a S1.b hum, steps_comm_swap R1 S1.a S1.b hvm⟩
        exact (confluence_equivalences R1_slr S1.a S1.b).2.2.mp hConfAB
      apply hUN_swap
      apply hProf S1 S1.b S1.a R1 R1_slr R1_confluent
      intro r hr
      have hr_no_a := sharpness_drop_boundary_no_a.2.2.1 r hr
      have hr_nab : ¬ AllAB S1.b S1.a r.lhs := by
        intro hAll
        simp [R1] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · have := hAll S1.x (by simp); simp at this
        · have := hAll S1.z (by simp); simp at this
        · have := hAll S1.y1 (by simp); simp at this
        · have := hAll S1.x (by simp); simp at this
      have hr_mono : MonochromaticAB S1.b S1.a r.lhs :=
        ⟨fun p s heq => hr_no_a.1 (by rw [heq]; simp),
         fun p s heq => hr_no_a.1 (by rw [heq]; simp)⟩
      exact ⟨hr_nab, hr_mono, fun h => by contradiction,
        fun _ hd t hx hxa => hr_no_a.1 (by rw [hx, hxa]; simp),
        fun h => by contradiction,
        fun _ init lst hx hxa => hr_no_a.1 (by rw [hx, hxa]; simp)⟩
  · intro hCond α a b R hSLR hConf hMatch
    rcases hCond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine (polarized_preservation hSLR hConf a b (Or.inl ?_)).2
      intro r hr
      rcases hMatch r hr with ⟨h1, h2, h3, _, _, h6⟩
      exact ⟨h1, h3 rfl, h6 rfl, h2⟩
    · refine (polarized_preservation hSLR hConf a b (Or.inr ?_)).2
      intro r hr
      rcases hMatch r hr with ⟨h1, h2, _, h4, h5, _⟩
      have h1' : ¬ AllAB b a r.lhs := fun h => h1 (fun x hx => (h x hx).symm)
      have h2' : MonochromaticAB b a r.lhs := ⟨h2.2, h2.1⟩
      exact ⟨h1', h4 rfl, h5 rfl, h2'⟩

/-! ### C-Closed Boundary-Polarized Preservation (Beyond MonochromaticAB) -/

/-- Boundary-only polarized syntactic profile (dropping internal `MonochromaticAB`):
`l` is anchored (`¬ AllAB a b l`), contains no `a` in its left outer `{a, b}`-block,
and contains no `b` in its right outer `{a, b}`-block. -/
def BoundaryPolarizedAB {α : Type} (a b : α) (l : List α) : Prop :=
  ¬ AllAB a b l ∧
  (∀ pre x suf, AllAB a b pre → l = pre ++ x :: suf → x ≠ a) ∧
  (∀ init x suf, AllAB a b suf → l = init ++ x :: suf → x ≠ b)

theorem polarizedAB_to_boundaryPolarizedAB {α : Type} [DecidableEq α] {a b : α} (hab : a ≠ b)
    {l : List α} (hPol : PolarizedAB a b l) : BoundaryPolarizedAB a b l := by
  rcases polarizedAB_decomp hab hPol with ⟨j, k, core, hl_eq, hne, hBI, _⟩
  have hcore_split : ∃ c1 mid, core = c1 :: mid ∧ c1 ≠ a ∧ c1 ≠ b := by
    cases core with
    | nil => exact absurd rfl hne
    | cons c1 mid =>
      have hc1 := hBI.1 c1 mid rfl
      exact ⟨c1, mid, rfl, hc1.1, hc1.2⟩
  rcases hcore_split with ⟨c1, mid, hcore_c1, hc1a, hc1b⟩
  have hcore_rev : ∃ mid' c2, core = mid' ++ [c2] ∧ c2 ≠ a ∧ c2 ≠ b := by
    cases hr : core.reverse with
    | nil => exact absurd (List.reverse_eq_nil_iff.mp hr) hne
    | cons c2 xs =>
      have hux : core = xs.reverse ++ [c2] := by
        have := congrArg List.reverse hr
        simpa [List.reverse_reverse, List.reverse_cons] using this
      have hc2 := hBI.2 xs.reverse c2 hux
      exact ⟨xs.reverse, c2, hux, hc2.1, hc2.2⟩
  rcases hcore_rev with ⟨mid', c2, hcore_c2, hc2a, hc2b⟩
  have no_bad_before_sep : ∀ (xb yg cs : α) (hxy : xb ≠ yg) (hcsa : cs ≠ a) (hcsb : cs ≠ b)
      (p1 p2 s1 s2 : List α),
      AllAB a b p1 → (∀ z ∈ p2, z = yg) → (xb = a ∨ xb = b) →
      p1 ++ xb :: s1 = p2 ++ cs :: s2 → False := by
    intro xb yg cs hxy hcsa hcsb p1
    induction p1 with
    | nil =>
      intro p2 s1 s2 _ hp2 hxb heq
      cases p2 with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at heq
        rcases hxb with rfl | rfl
        · exact hcsa heq.1.symm
        · exact hcsb heq.1.symm
      | cons w ws =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
        exact hxy (heq.1.trans (hp2 w (by simp)))
    | cons z zs ih =>
      intro p2 s1 s2 hz hp2 hxb heq
      cases p2 with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
        rcases hz z (by simp) with hza | hzb
        · exact hcsa (heq.1.symm.trans hza)
        · exact hcsb (heq.1.symm.trans hzb)
      | cons w ws =>
        simp only [List.cons_append, List.cons.injEq] at heq
        exact ih ws s1 s2 (fun u hu => hz u (by simp [hu]))
          (fun u hu => hp2 u (by simp [hu])) hxb heq.2
  refine ⟨hPol.1, ?_, ?_⟩
  · intro pre x suf hpre heq hxa
    rw [hxa] at heq
    exact no_bad_before_sep a b c1 hab hc1a hc1b pre (List.replicate j b) suf (mid ++ List.replicate k a)
      hpre (fun z hz => (List.mem_replicate.mp hz).2) (Or.inl rfl)
      (by rw [← heq, hl_eq, hcore_c1]; simp [List.append_assoc])
  · intro init x suf hsuf heq hxb
    rw [hxb] at heq
    have hrev : suf.reverse ++ b :: init.reverse =
        (List.replicate k a).reverse ++ c2 :: (mid'.reverse ++ (List.replicate j b).reverse) := by
      have h1 : init ++ b :: suf = (List.replicate j b ++ mid') ++ c2 :: List.replicate k a := by
        rw [← heq, hl_eq, hcore_c2]; simp [List.append_assoc]
      have h2 := congrArg List.reverse h1
      simpa [List.reverse_append, List.append_assoc] using h2
    exact no_bad_before_sep b a c2 (Ne.symm hab) hc2a hc2b suf.reverse (List.replicate k a).reverse
      init.reverse (mid'.reverse ++ (List.replicate j b).reverse)
      (fun z hz => hsuf z (by simpa using hz))
      (fun z hz => (List.mem_replicate.mp (by simpa using hz)).2) (Or.inr rfl) hrev

theorem boundaryPolarizedAB_decomp {α : Type} [DecidableEq α] {a b : α} (_hab : a ≠ b)
    {l : List α} (hBP : BoundaryPolarizedAB a b l) :
    ∃ j k core, l = List.replicate j b ++ core ++ List.replicate k a ∧
      core ≠ [] ∧ BoundaryIsolated a b core := by
  rcases hBP with ⟨hNotAll, hNoOuterA, hNoOuterB⟩
  have hpos : 0 < nonABCount a b l := by
    apply Classical.byContradiction
    intro hle
    exact hNotAll (allAB_of_nonABCount_zero (Nat.eq_zero_of_not_pos hle))
  rcases split_first_nonAB hpos with ⟨pre, c1, rest1, hpre, hc1, hl1⟩
  have pre_eq_rep_b : ∀ base w : List α, AllAB a b base → AllAB a b w →
      (∀ p x s, AllAB a b p → base ++ w = p ++ x :: s → x ≠ a) →
      w = List.replicate w.length b := by
    intro base w
    induction w generalizing base with
    | nil => intro _ _ _; rfl
    | cons y ys ih =>
      intro hbase hyys hnoA
      have hy : y = a ∨ y = b := hyys y (by simp)
      have hys : AllAB a b ys := fun z hz => hyys z (by simp [hz])
      have hya_ne : y ≠ a := hnoA base y ys hbase (by simp)
      have hyb : y = b := by
        rcases hy with hya | hyb
        · exact absurd hya hya_ne
        · exact hyb
      have hbase' : AllAB a b (base ++ [b]) := fun z hz => by
        rw [List.mem_append] at hz
        rcases hz with hz | hz
        · exact hbase z hz
        · simp at hz; exact Or.inr hz
      have hys_rep := ih (base ++ [b]) hbase' hys (fun p x s hp heq =>
        hnoA p x s hp (by simpa [hyb, List.append_assoc] using heq))
      rw [hyb, List.length_cons, List.replicate_succ, ← hys_rep]
  have hpre_eq : pre = List.replicate pre.length b :=
    pre_eq_rep_b [] pre (fun _ h => by simp at h) hpre (fun p x s hp heq =>
      hNoOuterA p x (s ++ [c1] ++ rest1) hp (by rw [hl1]; simpa [List.append_assoc] using congrArg (· ++ [c1] ++ rest1) heq))
  let j := pre.length
  have hl1' : l = List.replicate j b ++ [c1] ++ rest1 := by
    rw [hl1, hpre_eq]
  have hpos_rest : 0 < nonABCount a b (c1 :: rest1) := by
    have h1 : nonABCount a b [c1] = 1 := by simp [nonABCount, hc1]
    have h2 : nonABCount a b (c1 :: rest1) = nonABCount a b [c1] + nonABCount a b rest1 :=
      nonABCount_append a b [c1] rest1
    omega
  rcases split_last_nonAB hpos_rest with ⟨mid_init, c2, suf, hc2, hsuf, hl2⟩
  have hl_full : l = List.replicate j b ++ (mid_init ++ [c2]) ++ suf := by
    calc l = List.replicate j b ++ [c1] ++ rest1 := hl1'
      _ = List.replicate j b ++ (c1 :: rest1) := by simp [List.append_assoc]
      _ = List.replicate j b ++ (mid_init ++ [c2] ++ suf) := by rw [hl2]
      _ = List.replicate j b ++ (mid_init ++ [c2]) ++ suf := by simp [List.append_assoc]
  have suf_eq_rep_a : ∀ base w : List α, AllAB a b w →
      (∀ init x s2, AllAB a b s2 → base ++ w = init ++ x :: s2 → x ≠ b) →
      w = List.replicate w.length a := by
    intro base w
    induction w generalizing base with
    | nil => intro _ _; rfl
    | cons y ys ih =>
      intro hyys hnoB
      have hy : y = a ∨ y = b := hyys y (by simp)
      have hys : AllAB a b ys := fun z hz => hyys z (by simp [hz])
      have hyb_ne : y ≠ b := hnoB base y ys hys (by simp)
      have hya : y = a := by
        rcases hy with hya | hyb
        · exact hya
        · exact absurd hyb hyb_ne
      have hys_rep := ih (base ++ [a]) hys (fun init x s2 hs2 heq =>
        hnoB init x s2 hs2 (by simpa [hya, List.append_assoc] using heq))
      rw [hya, List.length_cons, List.replicate_succ, ← hys_rep]
  have hsuf_eq : suf = List.replicate suf.length a :=
    suf_eq_rep_a (List.replicate j b ++ (mid_init ++ [c2])) suf hsuf (fun init x s2 hs2 heq =>
      hNoOuterB init x s2 hs2 (by rw [hl_full]; exact heq))
  let k := suf.length
  have hl_full' : l = List.replicate j b ++ (mid_init ++ [c2]) ++ List.replicate k a := by
    rw [hl_full, hsuf_eq]
  have hcore_ne : mid_init ++ [c2] ≠ [] := by simp
  have hcore_BI : BoundaryIsolated a b (mid_init ++ [c2]) := by
    refine ⟨?_, ?_⟩
    · intro x t hx
      have heq : x :: t ++ List.replicate k a = c1 :: rest1 := by
        calc x :: t ++ List.replicate k a = (mid_init ++ [c2]) ++ List.replicate k a := by rw [hx]
          _ = mid_init ++ [c2] ++ List.replicate k a := by simp [List.append_assoc]
          _ = mid_init ++ [c2] ++ suf := by rw [← hsuf_eq]
          _ = c1 :: rest1 := hl2.symm
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, _⟩
      exact isAB_false_iff.mp hc1
    · intro init x hx
      have hlen : mid_init.length = init.length := by
        have hl := congrArg List.length hx
        simp at hl
        exact hl
      have hx2 : c2 = x := by
        simpa using (List.append_inj hx hlen).2
      subst hx2
      exact isAB_false_iff.mp hc2
  exact ⟨j, k, mid_init ++ [c2], hl_full', hcore_ne, hcore_BI⟩

theorem sortAB_append_boundaryPolarized {α : Type} [DecidableEq α] {a b : α} (hab : a ≠ b)
    {l : List α} (hBP : BoundaryPolarizedAB a b l) (p s : List α) :
    sortAB a b (p ++ l ++ s) = sortAB a b p ++ sortAB a b l ++ sortAB a b s := by
  rcases boundaryPolarizedAB_decomp hab hBP with ⟨j, k, core, hl_eq, hne, hBI⟩
  have h_rev : ∃ core_pre c2, core = core_pre ++ [c2] ∧ c2 ≠ a ∧ c2 ≠ b := by
    have ⟨u, x, hux⟩ : ∃ u x, core = u ++ [x] := by
      cases hr : core.reverse with
      | nil => exact absurd (List.reverse_eq_nil_iff.mp hr) hne
      | cons x xs =>
        refine ⟨xs.reverse, x, ?_⟩
        have := congrArg List.reverse hr
        simpa [List.reverse_reverse, List.reverse_cons] using this
    rcases hBI.2 u x hux with ⟨hxa, hxb⟩
    exact ⟨u, x, hux, hxa, hxb⟩
  rcases h_rev with ⟨core_pre, c2, hcore_eq, hc2a, hc2b⟩
  have hc2 : isAB a b c2 = false := isAB_false_iff.mpr ⟨hc2a, hc2b⟩
  have hsort_nil : sortAB a b ([] : List α) = [] := rfl
  have hsort_gen : ∀ u v : List α,
      sortAB a b (u ++ (List.replicate j b ++ core ++ List.replicate k a) ++ v) =
        sortAB a b u ++ (List.replicate j b ++ sortAB a b core ++ List.replicate k a) ++ sortAB a b v := by
    intro u v
    cases core_pre with
    | nil =>
      have hc : core = [c2] := hcore_eq
      have hsort_c2 : sortAB a b [c2] = [c2] := by
        have h1 : [c2] = ([] : List α) ++ c2 :: [] := rfl
        rw [h1, sortAB_append_sep a b c2 hc2 [] [], hsort_nil]
        rfl
      rw [hc]
      calc sortAB a b (u ++ (List.replicate j b ++ [c2] ++ List.replicate k a) ++ v)
          = sortAB a b ((u ++ List.replicate j b) ++ c2 :: (List.replicate k a ++ v)) := by
              simp only [List.append_assoc, List.cons_append, List.nil_append]
        _ = sortAB a b (u ++ List.replicate j b) ++ [c2] ++ sortAB a b (List.replicate k a ++ v) :=
              sortAB_append_sep a b c2 hc2 _ _
        _ = (sortAB a b u ++ List.replicate j b) ++ [c2] ++ (List.replicate k a ++ sortAB a b v) := by
              rw [sortAB_append_replicate_b hab u j, sortAB_replicate_a_append hab v k]
        _ = sortAB a b u ++ (List.replicate j b ++ sortAB a b [c2] ++ List.replicate k a) ++ sortAB a b v := by
              rw [hsort_c2]; simp only [List.append_assoc]
    | cons c1 mid =>
      have hc1_ab := hBI.1 c1 (mid ++ [c2]) (by rw [hcore_eq]; simp [List.cons_append])
      have hc1 : isAB a b c1 = false := isAB_false_iff.mpr hc1_ab
      have hsort_core : sortAB a b core = [c1] ++ sortAB a b mid ++ [c2] := by
        have h1 : core = ([] : List α) ++ c1 :: (mid ++ [c2]) := by
          simpa [List.cons_append] using hcore_eq
        rw [h1, sortAB_append_sep a b c1 hc1 [] (mid ++ [c2]), hsort_nil, List.nil_append]
        have h2 : mid ++ [c2] = mid ++ c2 :: [] := rfl
        rw [h2, sortAB_append_sep a b c2 hc2 mid [], hsort_nil, List.append_nil]
        simp only [List.append_assoc]
      calc sortAB a b (u ++ (List.replicate j b ++ core ++ List.replicate k a) ++ v)
          = sortAB a b ((u ++ List.replicate j b ++ c1 :: mid) ++ c2 :: (List.replicate k a ++ v)) := by
              rw [hcore_eq]; simp only [List.append_assoc, List.cons_append, List.nil_append]
        _ = sortAB a b ((u ++ List.replicate j b) ++ c1 :: mid) ++ [c2] ++ sortAB a b (List.replicate k a ++ v) := by
              simpa [List.append_assoc] using sortAB_append_sep a b c2 hc2 (u ++ List.replicate j b ++ c1 :: mid) (List.replicate k a ++ v)
        _ = (sortAB a b u ++ List.replicate j b ++ [c1] ++ sortAB a b mid) ++ [c2] ++
              (List.replicate k a ++ sortAB a b v) := by
              rw [sortAB_append_sep a b c1 hc1 (u ++ List.replicate j b) mid,
                  sortAB_append_replicate_b hab u j, sortAB_replicate_a_append hab v k]
        _ = sortAB a b u ++ (List.replicate j b ++ sortAB a b core ++ List.replicate k a) ++ sortAB a b v := by
              rw [hsort_core]; simp only [List.append_assoc]
  have hsort_l : sortAB a b l = List.replicate j b ++ sortAB a b core ++ List.replicate k a := by
    have h0 := hsort_gen [] []
    rw [← hl_eq] at h0
    simpa [hsort_nil] using h0
  have hres := hsort_gen p s
  rw [← hl_eq, ← hsort_l] at hres
  exact hres

/-- `C`-closed boundary-polarized condition: every rule LHS satisfies `BoundaryPolarizedAB a b`,
and every rule `r ∈ R` has a `C`-canonical representative `r' ∈ R` whose LHS equals
`sortAB a b r.lhs` and whose RHS is `C`-equivalent to `r.rhs`. -/
def CClosedPolarizedAB {α : Type} [DecidableEq α] (R : SRS α) (a b : α) : Prop :=
  (∀ r ∈ R, BoundaryPolarizedAB a b r.lhs) ∧
  (∀ r ∈ R, ∃ r' ∈ R, r'.lhs = sortAB a b r.lhs ∧ EquivC a b r.rhs r'.rhs)

/-- **Open Problem 42(2) — `C`-Closed Polarized Preservation Theorem**:
Strictly generalizes `polarized_preservation` by dropping internal `MonochromaticAB`:
if `R` is strictly length-reducing, confluent, and `CClosedPolarizedAB R a b`
(or `CClosedPolarizedAB R b a`), then `R ∪ {ab ↔ ba}` is confluent and `R` has
unique normal forms modulo `C`. -/
theorem cClosed_polarized_preservation {α : Type} [DecidableEq α] {R : SRS α}
    (hSLR : StrictlyLengthReducing R) (hConf : Confluent R) (a b : α)
    (hClosed : CClosedPolarizedAB R a b ∨ CClosedPolarizedAB R b a) :
    Confluent (R ++ commRules a b) ∧ UniqueNormalFormsModC R a b := by
  have helper : ∀ (x y : α), CClosedPolarizedAB R x y →
      Confluent (R ++ commRules x y) ∧ UniqueNormalFormsModC R x y := by
    intro x y hCXY
    by_cases hxy : x = y
    · subst hxy
      have step_self : ∀ {u v : List α}, Step (R ++ commRules x x) u v → u = v ∨ Step R u v := by
        intro u v hs
        cases hs with
        | mk p s r hr =>
          simp [List.mem_append, commRules] at hr
          rcases hr with hr | rfl
          · exact Or.inr (Step.mk p s r hr)
          · exact Or.inl rfl
      have steps_to_R : ∀ {u v : List α}, Steps (R ++ commRules x x) u v → Steps R u v := by
        intro u v hs
        induction hs with
        | refl => exact Steps.refl _
        | tail _ st ih =>
          rcases step_self st with rfl | hR
          · exact ih
          · exact Steps.tail ih hR
      have hConfMod : Confluent (R ++ commRules x x) := by
        intro w u v hu hv
        rcases hConf w u v (steps_to_R hu) (steps_to_R hv) with ⟨m, hum, hvm⟩
        exact ⟨m, stepsR_to_stepsR' hum, stepsR_to_stepsR' hvm⟩
      exact ⟨hConfMod, (confluence_equivalences hSLR x x).2.2.mp hConfMod⟩
    · have hConfMod : Confluent (R ++ commRules x y) := by
        apply modulo_newman_length_reducing hSLR x y
        intro w1 w2 u v h1 hC h2
        cases h1 with
        | mk p1 s1 r1 hr1 =>
          cases h2 with
          | mk p2 s2 r2 hr2 =>
            rcases hCXY.2 r1 hr1 with ⟨r1', hr1', hlhs1, hrhs1⟩
            rcases hCXY.2 r2 hr2 with ⟨r2', hr2', hlhs2, hrhs2⟩
            let wStar := sortAB x y (p1 ++ r1.lhs ++ s1)
            have hw1 : wStar = sortAB x y p1 ++ r1'.lhs ++ sortAB x y s1 := by
              rw [show wStar = sortAB x y (p1 ++ r1.lhs ++ s1) from rfl,
                  sortAB_append_boundaryPolarized hxy (hCXY.1 r1 hr1) p1 s1, ← hlhs1]
            have hw2_eq : wStar = sortAB x y (p2 ++ r2.lhs ++ s2) :=
              sortAB_eq_of_equivC hxy hC
            have hw2 : wStar = sortAB x y p2 ++ r2'.lhs ++ sortAB x y s2 := by
              rw [hw2_eq, sortAB_append_boundaryPolarized hxy (hCXY.1 r2 hr2) p2 s2, ← hlhs2]
            let uStar := sortAB x y p1 ++ r1'.rhs ++ sortAB x y s1
            let vStar := sortAB x y p2 ++ r2'.rhs ++ sortAB x y s2
            have hsu : Step R wStar uStar := by
              rw [hw1]; exact Step.mk (sortAB x y p1) (sortAB x y s1) r1' hr1'
            have hsv : Step R wStar vStar := by
              rw [hw2]; exact Step.mk (sortAB x y p2) (sortAB x y s2) r2' hr2'
            rcases hConf wStar uStar vStar (Steps.tail (Steps.refl _) hsu) (Steps.tail (Steps.refl _) hsv) with
              ⟨m, hum, hvm⟩
            have hCu : EquivC x y (p1 ++ r1.rhs ++ s1) uStar :=
              equivC_append (equivC_append (sortAB_equivC hxy p1) hrhs1) (sortAB_equivC hxy s1)
            have hCv : EquivC x y (p2 ++ r2.rhs ++ s2) vStar :=
              equivC_append (equivC_append (sortAB_equivC hxy p2) hrhs2) (sortAB_equivC hxy s2)
            exact ⟨m, steps_trans (equivC_to_stepsR' hCu) (stepsR_to_stepsR' hum),
              steps_trans (equivC_to_stepsR' hCv) (stepsR_to_stepsR' hvm)⟩
      exact ⟨hConfMod, (confluence_equivalences hSLR x y).2.2.mp hConfMod⟩
  rcases hClosed with hCAB | hCBA
  · exact helper a b hCAB
  · have hBA := (helper b a hCBA).1
    have hConfAB : Confluent (R ++ commRules a b) := by
      intro w u v hu hv
      rcases hBA w u v (steps_comm_swap R b a hu) (steps_comm_swap R b a hv) with ⟨m, hum, hvm⟩
      exact ⟨m, steps_comm_swap R a b hum, steps_comm_swap R a b hvm⟩
    exact ⟨hConfAB, (confluence_equivalences hSLR a b).2.2.mp hConfAB⟩

/-- Non-monochromatic `C`-closed boundary-polarized witness on `S3`:
`{cabd → ab, cbad → ba}` fails `MonochromaticAB` yet preserves `Confluent (R ++ C)`
and `UniqueNormalFormsModC R S3.a S3.b` by `cClosed_polarized_preservation`. -/
def R_sym : SRS S3 :=
  [ { lhs := [.c, .a, .b, .d], rhs := [.a, .b] },
    { lhs := [.c, .b, .a, .d], rhs := [.b, .a] } ]

theorem R_sym_slr : StrictlyLengthReducing R_sym := by
  intro r hr; simp [R_sym] at hr; rcases hr with rfl | rfl <;> decide

theorem R_sym_confluent : Confluent R_sym := by
  apply newman_length_reducing R_sym_slr
  intro w u v hu hv
  rcases step_pair_disjoint_or_overlap hu hv with hjoin | ⟨_, d, _, _, r1, r2, hr1, hr2, hdlt, hne, _, _, heq⟩
  · exact hjoin
  · simp [R_sym] at hr1 hr2
    rcases hr1 with rfl | rfl <;> rcases hr2 with rfl | rfl <;>
      cases d with
      | nil =>
        simp only [List.nil_append, List.cons_append] at heq
        first | (simp at heq; done) | (exfalso; rcases hne with hne | hne <;> exact absurd rfl hne)
      | cons _ d1 => cases d1 with
        | nil => simp at heq
        | cons _ d2 => cases d2 with
          | nil => simp at heq
          | cons _ d3 => cases d3 with
            | nil => simp at heq
            | cons _ _ => simp at hdlt; omega

theorem cClosed_nonmono_example :
    StrictlyLengthReducing R_sym ∧ Confluent R_sym ∧
    CClosedPolarizedAB R_sym S3.a S3.b ∧
    (∃ r ∈ R_sym, ¬ MonochromaticAB S3.a S3.b r.lhs) ∧
    Confluent (R_sym ++ commRules S3.a S3.b) ∧
    UniqueNormalFormsModC R_sym S3.a S3.b := by
  have check_cabd : ∀ y1 y2 : S3, BoundaryPolarizedAB S3.a S3.b [S3.c, y1, y2, S3.d] := by
    intro y1 y2
    refine ⟨fun h => by have := h S3.c (by simp); simp at this, ?_, ?_⟩
    · intro pre x suf hpre heq hxa
      cases pre with
      | nil => simp at heq; exact absurd (heq.1.trans hxa) (by decide)
      | cons y ys =>
        simp at heq
        rcases heq with ⟨rfl, _⟩
        have := hpre S3.c (by simp); simp at this
    · intro init x suf hsuf heq hxb
      cases init with
      | nil => simp at heq; exact absurd (heq.1.trans hxb) (by decide)
      | cons _ t1 => cases t1 with
        | nil =>
          simp at heq
          have hd : S3.d ∈ suf := by rw [← heq.2.2]; simp
          have := hsuf S3.d hd; simp at this
        | cons _ t2 => cases t2 with
          | nil =>
            simp at heq
            have hd : S3.d ∈ suf := by rw [← heq.2.2.2]; simp
            have := hsuf S3.d hd; simp at this
          | cons _ t3 => cases t3 with
            | nil =>
              simp at heq
              exact absurd (heq.2.2.2.1.trans hxb) (by decide)
            | cons _ _ => simp at heq
  have hClosed : CClosedPolarizedAB R_sym S3.a S3.b := by
    refine ⟨?_, ?_⟩
    · intro r hr
      simp [R_sym] at hr
      rcases hr with rfl | rfl
      · exact check_cabd S3.a S3.b
      · exact check_cabd S3.b S3.a
    · intro r hr
      simp [R_sym] at hr
      rcases hr with rfl | rfl
      · refine ⟨{ lhs := [.c, .a, .b, .d], rhs := [.a, .b] }, by simp [R_sym], ?_,
          equivC_refl _ _ _⟩
        decide
      · refine ⟨{ lhs := [.c, .a, .b, .d], rhs := [.a, .b] }, by simp [R_sym], ?_, ?_⟩
        · decide
        · exact Steps.tail (Steps.refl _)
            (Step.mk ([] : List S3) [] { lhs := [S3.b, .a], rhs := [S3.a, .b] } (by simp [commRules]))
  have hNonMono : ∃ r ∈ R_sym, ¬ MonochromaticAB S3.a S3.b r.lhs := by
    refine ⟨{ lhs := [.c, .a, .b, .d], rhs := [.a, .b] }, by simp [R_sym], ?_⟩
    intro hm
    exact hm.1 [.c] [.d] rfl
  have hPres := cClosed_polarized_preservation R_sym_slr R_sym_confluent S3.a S3.b (Or.inl hClosed)
  exact ⟨R_sym_slr, R_sym_confluent, hClosed, hNonMono, hPres.1, hPres.2⟩

end Problem18Part2

/-!
## 4. Open Problem 42(1): Undecidability of Confluence Modulo `{ab ↔ ba}`

We construct, for any deterministic 2-counter Minsky machine `M`, a finite,
strictly length-reducing, anchored, confluent SRS `buildSRS M` over a finite
alphabet `Sym n` such that:
- `Confluent (buildSRS M ++ commRules Sym.a Sym.b) ↔ ¬ M.Halts`
- `UniqueNormalFormsModC (buildSRS M) Sym.a Sym.b ↔ ¬ M.Halts`.
-/

section Problem18Part1

/-- Two counters of a Minsky register machine. -/
inductive Counter where
  | c1
  | c2
  deriving DecidableEq, Repr

/-- Deterministic 2-counter machine instructions over `n` states (`Fin n`). -/
inductive Instr (n : Nat) where
  | inc (c : Counter) (next : Fin n)
  | dec (c : Counter) (pos zero : Fin n)
  | halt
  deriving DecidableEq, Repr

/-- A 2-counter Minsky machine with `n` states. -/
structure CounterMachine (n : Nat) where
  prog : Fin n → Instr n
  init : Fin n

/-- Machine configuration: control state and counter values `(c1, c2)`. -/
structure Config (n : Nat) where
  state : Fin n
  c1 : Nat
  c2 : Nat
  deriving DecidableEq, Repr

/-- Single deterministic transition step (`none` at `.halt`). -/
def stepMachine {n : Nat} (M : CounterMachine n) (cfg : Config n) : Option (Config n) :=
  match M.prog cfg.state with
  | .halt => none
  | .inc .c1 q' => some ⟨q', cfg.c1 + 1, cfg.c2⟩
  | .inc .c2 q' => some ⟨q', cfg.c1, cfg.c2 + 1⟩
  | .dec .c1 qp qz =>
    if cfg.c1 = 0 then some ⟨qz, 0, cfg.c2⟩ else some ⟨qp, cfg.c1 - 1, cfg.c2⟩
  | .dec .c2 qp qz =>
    if cfg.c2 = 0 then some ⟨qz, cfg.c1, 0⟩ else some ⟨qp, cfg.c1, cfg.c2 - 1⟩

/-- Execute `k` steps of `M` starting from `cfg`. -/
def runMachine {n : Nat} (M : CounterMachine n) : Nat → Config n → Option (Config n)
  | 0, cfg => some cfg
  | k + 1, cfg =>
    match stepMachine M cfg with
    | none => none
    | some cfg' => runMachine M k cfg'

theorem runMachine_add {n : Nat} (M : CounterMachine n) (k1 k2 : Nat) (cfg : Config n) :
    runMachine M (k1 + k2) cfg =
      match runMachine M k1 cfg with
      | none => none
      | some cfg' => runMachine M k2 cfg' := by
  induction k1 generalizing cfg with
  | zero => simp [runMachine]
  | succ k ih =>
    simp only [Nat.succ_add, runMachine]
    cases stepMachine M cfg with
    | none => rfl
    | some cfg' => exact ih cfg'

/-- `M` halts starting from `(M.init, 0, 0)`. -/
def Halts {n : Nat} (M : CounterMachine n) : Prop :=
  ∃ k cfg, runMachine M k ⟨M.init, 0, 0⟩ = some cfg ∧ M.prog cfg.state = .halt

/-- Sweep direction of the Turing/Minsky head on the unary tape. -/
inductive Dir where
  | R
  | L
  deriving DecidableEq, Repr

/-- Simulation phases for dividing/multiplying `m * 2^x * 3^y * 5^t`. -/
inductive Phase (n : Nat) where
  | chk
  | main (q : Fin n)
  | ret1 (q : Fin n)
  | ret2 (q : Fin n)
  | ret3 (q : Fin n)
  deriving DecidableEq, Repr

/-- Finite alphabet for the Minsky reduction SRS. -/
inductive Sym (n : Nat) where
  | a
  | b
  | c
  | L1
  | L2
  | L
  | R1
  | R2
  | Z
  | head (d : Dir) (p : Phase n)
  deriving DecidableEq, Repr

def allFin : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (allFin n).map Fin.succ

theorem mem_allFin {n : Nat} (i : Fin n) : i ∈ allFin n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rcases i with ⟨v, hv⟩
    cases v with
    | zero => simp [allFin]
    | succ k =>
      simp only [allFin, List.mem_cons, List.mem_map]
      right
      refine ⟨⟨k, Nat.lt_of_succ_lt_succ hv⟩, ih ⟨k, Nat.lt_of_succ_lt_succ hv⟩, ?_⟩
      rfl

def allPhases (n : Nat) : List (Phase n) :=
  .chk ::
    ((allFin n).map Phase.main ++
     (allFin n).map Phase.ret1 ++
     (allFin n).map Phase.ret2 ++
     (allFin n).map Phase.ret3)

theorem mem_allPhases {n : Nat} (p : Phase n) : p ∈ allPhases n := by
  cases p with
  | chk => simp [allPhases]
  | main q => simp [allPhases, mem_allFin q]
  | ret1 q => simp [allPhases, mem_allFin q]
  | ret2 q => simp [allPhases, mem_allFin q]
  | ret3 q => simp [allPhases, mem_allFin q]

def allSyms (n : Nat) : List (Sym n) :=
  [.a, .b, .c, .L1, .L2, .L, .R1, .R2, .Z] ++
    (allPhases n).map (Sym.head .R) ++
    (allPhases n).map (Sym.head .L)

theorem mem_allSyms {n : Nat} (x : Sym n) : x ∈ allSyms n := by
  cases x with
  | a => simp [allSyms]
  | b => simp [allSyms]
  | c => simp [allSyms]
  | L1 => simp [allSyms]
  | L2 => simp [allSyms]
  | L => simp [allSyms]
  | R1 => simp [allSyms]
  | R2 => simp [allSyms]
  | Z => simp [allSyms]
  | head d p =>
    cases d <;> simp [allSyms, mem_allPhases p]

def rangeLe : Nat → List Nat
  | 0 => [0]
  | k + 1 => rangeLe k ++ [k + 1]

theorem mem_rangeLe_iff {r k : Nat} : r ∈ rangeLe k ↔ r ≤ k := by
  induction k with
  | zero => simp [rangeLe]
  | succ k ih =>
    simp only [rangeLe, List.mem_append, List.mem_singleton, ih]
    omega

/-- Right-sweep specification: `none` for phases without right sweep (or halt: handled separately as `EndR 0`). -/
def rightSpec {n : Nat} (M : CounterMachine n) : Phase n → Option (Nat × Nat × (Nat → Option (Nat × Phase n)))
  | .chk => some (30, 6, fun r =>
      if r = 5 then some (1, .ret1 M.init)
      else if r = 25 then some (5, .ret1 M.init)
      else none)
  | .main q => match M.prog q with
      | .inc .c1 q' => some (5, 2, fun r => if r = 5 then some (2, .ret1 q') else none)
      | .inc .c2 q' => some (5, 3, fun r => if r = 5 then some (3, .ret1 q') else none)
      | .dec .c1 qp qz => some (10, 2, fun r =>
          if r = 10 then some (2, .ret2 qp)
          else if r = 5 then some (1, .ret1 qz)
          else none)
      | .dec .c2 qp qz => some (15, 3, fun r =>
          if r = 15 then some (3, .ret3 qp)
          else if r = 5 then some (1, .ret1 qz)
          else if r = 10 then some (2, .ret1 qz)
          else none)
      | .halt => none
  | .ret1 _ => none
  | .ret2 _ => none
  | .ret3 _ => none

/-- Left-sweep specification: `none` for right-sweep phases. -/
def leftSpec {n : Nat} : Phase n → Option (Nat × Nat × (Nat → Option (Nat × Phase n)))
  | .ret1 q' => some (5, 1, fun r => if r = 5 then some (1, .main q') else none)
  | .ret2 q' => some (10, 1, fun r => if r = 10 then some (1, .main q') else none)
  | .ret3 q' => some (15, 1, fun r => if r = 15 then some (1, .main q') else none)
  | _ => none

def sinkLRule {n : Nat} (x : Sym n) : Rule (Sym n) :=
  { lhs := [.Z, x], rhs := [.Z] }

def sinkRRule {n : Nat} (x : Sym n) : Rule (Sym n) :=
  { lhs := [x, .Z], rhs := [.Z] }

def trig1Rule {n : Nat} : Rule (Sym n) :=
  { lhs := [.L1, .L2, .a], rhs := [.L, .head .R .chk] }

def trig2Rule {n : Nat} : Rule (Sym n) :=
  { lhs := [.a, .R1, .R2], rhs := [.Z] }

def bulkRRule {n : Nat} (p : Phase n) (D m : Nat) : Rule (Sym n) :=
  { lhs := [.head .R p] ++ List.replicate (D + 1) .b
  , rhs := List.replicate m .c ++ [.head .R p, .b] }

def endRRule {n : Nat} (p : Phase n) (r : Nat) (act : Option (Nat × Phase n)) : Rule (Sym n) :=
  { lhs := [.head .R p] ++ List.replicate r .b ++ [.R1, .R2]
  , rhs := match act with
      | some (k, p') => List.replicate k .c ++ [.head .L p', .R1, .R2]
      | none => [.Z] }

def bulkLRule {n : Nat} (p : Phase n) (D m : Nat) : Rule (Sym n) :=
  { lhs := List.replicate (D + 1) .c ++ [.head .L p]
  , rhs := [.c, .head .L p] ++ List.replicate m .b }

def endLRule {n : Nat} (p : Phase n) (r : Nat) (act : Option (Nat × Phase n)) : Rule (Sym n) :=
  { lhs := [.L] ++ List.replicate r .c ++ [.head .L p]
  , rhs := match act with
      | some (k, p') => [.L, .head .R p'] ++ List.replicate k .b
      | none => [.Z] }

def phaseRules {n : Nat} (M : CounterMachine n) (p : Phase n) : SRS (Sym n) :=
  (match rightSpec M p with
    | some (D, m, endFn) =>
        bulkRRule p D m :: (rangeLe D).map (fun r => endRRule p r (endFn r))
    | none =>
        match p with
        | .main q => match M.prog q with
            | .halt => [endRRule p 0 none]
            | _ => []
        | _ => []) ++
  (match leftSpec p with
    | some (D, m, endFn) =>
        bulkLRule p D m :: (rangeLe D).map (fun r => endLRule p r (endFn r))
    | none => [])

def buildSRS {n : Nat} (M : CounterMachine n) : SRS (Sym n) :=
  (allSyms n).map sinkLRule ++
  (allSyms n).map sinkRRule ++
  [trig1Rule, trig2Rule] ++
  ((allPhases n).map (phaseRules M)).flatten

theorem rep_add {α : Type} (n k : Nat) (x : α) :
    List.replicate (n + k) x = List.replicate n x ++ List.replicate k x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

theorem mem_rep {α : Type} {n : Nat} {x y : α} :
    y ∈ List.replicate n x → y = x := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.mem_cons]
    rintro (rfl | h)
    · rfl
    · exact ih h

/-- Inductive characterization of every rule in `buildSRS M`. -/
inductive InBuildSRS {n : Nat} (M : CounterMachine n) : Rule (Sym n) → Prop where
  | sinkL (x : Sym n) : InBuildSRS M (sinkLRule x)
  | sinkR (x : Sym n) : InBuildSRS M (sinkRRule x)
  | trig1 : InBuildSRS M trig1Rule
  | trig2 : InBuildSRS M trig2Rule
  | bulkR (p : Phase n) (D m : Nat) (endFn : Nat → Option (Nat × Phase n))
      (h : rightSpec M p = some (D, m, endFn)) :
      InBuildSRS M (bulkRRule p D m)
  | endR (p : Phase n) (D m : Nat) (endFn : Nat → Option (Nat × Phase n))
      (h : rightSpec M p = some (D, m, endFn)) (r : Nat) (hr : r ≤ D) :
      InBuildSRS M (endRRule p r (endFn r))
  | haltEndR (q : Fin n) (hq : M.prog q = .halt) :
      InBuildSRS M (endRRule (.main q) 0 none)
  | bulkL (p : Phase n) (D m : Nat) (endFn : Nat → Option (Nat × Phase n))
      (h : leftSpec p = some (D, m, endFn)) :
      InBuildSRS M (bulkLRule p D m)
  | endL (p : Phase n) (D m : Nat) (endFn : Nat → Option (Nat × Phase n))
      (h : leftSpec p = some (D, m, endFn)) (r : Nat) (hr : r ≤ D) :
      InBuildSRS M (endLRule p r (endFn r))

theorem mem_flatten_iff {α : Type} {x : α} {ls : List (List α)} :
    x ∈ ls.flatten ↔ ∃ l ∈ ls, x ∈ l := by
  induction ls with
  | nil => simp
  | cons l ls ih => simp [List.flatten, ih]

theorem mem_buildSRS_iff {n : Nat} (M : CounterMachine n) (rule : Rule (Sym n)) :
    rule ∈ buildSRS M ↔ InBuildSRS M rule := by
  constructor
  · intro hr
    simp only [buildSRS, List.mem_append, List.mem_map, List.mem_cons, List.mem_nil_iff,
      or_false, List.mem_flatten] at hr
    rcases hr with (((⟨x, _, rfl⟩ | ⟨x, _, rfl⟩) | (rfl | rfl)) | ⟨pr, ⟨p, _, rfl⟩, hpr⟩)
    · exact InBuildSRS.sinkL x
    · exact InBuildSRS.sinkR x
    · exact InBuildSRS.trig1
    · exact InBuildSRS.trig2
    · simp only [phaseRules, List.mem_append] at hpr
      rcases hpr with hR | hL
      · cases hrs : rightSpec M p with
        | some spec =>
          rcases spec with ⟨D, m, endFn⟩
          rw [hrs] at hR
          simp only [List.mem_cons, List.mem_map, mem_rangeLe_iff] at hR
          rcases hR with rfl | ⟨r, hr, rfl⟩
          · exact InBuildSRS.bulkR p D m endFn hrs
          · exact InBuildSRS.endR p D m endFn hrs r hr
        | none =>
          rw [hrs] at hR
          cases p with
          | main q =>
            cases hpq : M.prog q with
            | halt =>
              simp only [hpq, List.mem_singleton] at hR
              subst hR
              exact InBuildSRS.haltEndR q hpq
            | inc _ _ => simp [hpq] at hR
            | dec _ _ _ => simp [hpq] at hR
          | chk => simp at hR
          | ret1 _ => simp at hR
          | ret2 _ => simp at hR
          | ret3 _ => simp at hR
      · cases hls : leftSpec p with
        | some spec =>
          rcases spec with ⟨D, m, endFn⟩
          rw [hls] at hL
          simp only [List.mem_cons, List.mem_map, mem_rangeLe_iff] at hL
          rcases hL with rfl | ⟨r, hr, rfl⟩
          · exact InBuildSRS.bulkL p D m endFn hls
          · exact InBuildSRS.endL p D m endFn hls r hr
        | none =>
          rw [hls] at hL
          simp at hL
  · intro hin
    simp only [buildSRS, List.mem_append, List.mem_map, List.mem_cons, List.mem_nil_iff, or_false]
    cases hin with
    | sinkL x => left; left; left; exact ⟨x, mem_allSyms x, rfl⟩
    | sinkR x => left; left; right; exact ⟨x, mem_allSyms x, rfl⟩
    | trig1 => left; right; left; rfl
    | trig2 => left; right; right; rfl
    | bulkR p D m endFn h =>
      right
      refine List.mem_flatten.mpr ⟨phaseRules M p, List.mem_map.mpr ⟨p, mem_allPhases p, rfl⟩, ?_⟩
      simp [phaseRules, h]
    | endR p D m endFn h r hr =>
      right
      refine List.mem_flatten.mpr ⟨phaseRules M p, List.mem_map.mpr ⟨p, mem_allPhases p, rfl⟩, ?_⟩
      simp only [phaseRules, h, List.mem_append, List.mem_cons, List.mem_map, mem_rangeLe_iff]
      left; right; exact ⟨r, hr, rfl⟩
    | haltEndR q hq =>
      right
      refine List.mem_flatten.mpr ⟨phaseRules M (.main q), List.mem_map.mpr ⟨.main q, mem_allPhases (.main q), rfl⟩, ?_⟩
      simp [phaseRules, rightSpec, hq]
    | bulkL p D m endFn h =>
      right
      refine List.mem_flatten.mpr ⟨phaseRules M p, List.mem_map.mpr ⟨p, mem_allPhases p, rfl⟩, ?_⟩
      simp [phaseRules, h]
    | endL p D m endFn h r hr =>
      right
      refine List.mem_flatten.mpr ⟨phaseRules M p, List.mem_map.mpr ⟨p, mem_allPhases p, rfl⟩, ?_⟩
      simp only [phaseRules, h, List.mem_append, List.mem_cons, List.mem_map, mem_rangeLe_iff]
      right; right; exact ⟨r, hr, rfl⟩

theorem rightSpec_valid {n : Nat} (M : CounterMachine n) {p : Phase n}
    {D m : Nat} {endFn : Nat → Option (Nat × Phase n)}
    (h : rightSpec M p = some (D, m, endFn)) :
    m < D ∧ (∀ r k p', r ≤ D → endFn r = some (k, p') → k < r) := by
  cases p with
  | chk =>
    simp only [rightSpec, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, hfn⟩
    refine ⟨by omega, fun r k p' _ hk => ?_⟩
    subst hfn
    dsimp only at hk
    split at hk <;> try (split at hk <;> cases hk <;> omega)
    cases hk; omega
  | main q =>
    cases hq : M.prog q with
    | inc c q' =>
      cases c <;> simp only [rightSpec, hq, Option.some.injEq, Prod.mk.injEq] at h <;>
        rcases h with ⟨rfl, rfl, hfn⟩ <;> subst hfn <;>
        exact ⟨by omega, fun r k p' _ hk => by dsimp only at hk; split at hk <;> cases hk <;> omega⟩
    | dec c qp qz =>
      cases c <;> simp only [rightSpec, hq, Option.some.injEq, Prod.mk.injEq] at h <;>
        rcases h with ⟨rfl, rfl, hfn⟩ <;> subst hfn
      · refine ⟨by omega, fun r k p' _ hk => ?_⟩
        dsimp only at hk
        split at hk
        · cases hk; omega
        · split at hk <;> cases hk <;> omega
      · refine ⟨by omega, fun r k p' _ hk => ?_⟩
        dsimp only at hk
        split at hk
        · cases hk; omega
        · split at hk
          · cases hk; omega
          · split at hk <;> cases hk <;> omega
    | halt => simp [rightSpec, hq] at h
  | ret1 _ => simp [rightSpec] at h
  | ret2 _ => simp [rightSpec] at h
  | ret3 _ => simp [rightSpec] at h

theorem leftSpec_valid {n : Nat} {p : Phase n}
    {D m : Nat} {endFn : Nat → Option (Nat × Phase n)}
    (h : leftSpec p = some (D, m, endFn)) :
    m < D ∧ (∀ r k p', r ≤ D → endFn r = some (k, p') → k < r) := by
  cases p <;> simp only [leftSpec, Option.some.injEq, Prod.mk.injEq] at h <;>
    rcases h with ⟨rfl, rfl, hfn⟩ <;> subst hfn <;>
    exact ⟨by omega, fun r k p' _ hk => by dsimp only at hk; split at hk <;> cases hk <;> omega⟩

theorem buildSRS_strictlyLengthReducing {n : Nat} (M : CounterMachine n) :
    StrictlyLengthReducing (buildSRS M) := by
  intro rule hmem
  rcases (mem_buildSRS_iff M rule).mp hmem with
    x | x | _ | _ | ⟨p, D, m, endFn, h⟩ | ⟨p, D, m, endFn, h, r, hr⟩ | ⟨q, _hq⟩ |
    ⟨p, D, m, endFn, h⟩ | ⟨p, D, m, endFn, h, r, hr⟩
  · simp [sinkLRule]
  · simp [sinkRRule]
  · simp [trig1Rule]
  · simp [trig2Rule]
  · have := (rightSpec_valid M h).1
    simp [bulkRRule, List.length_append, List.length_replicate]
    omega
  · have := (rightSpec_valid M h).2 r
    simp only [endRRule, List.length_append, List.length_cons, List.length_nil, List.length_replicate]
    cases hact : endFn r with
    | none => simp only [List.length_cons, List.length_nil]; omega
    | some kp =>
      rcases kp with ⟨k, p'⟩
      have hkr := this k p' hr hact
      simp [List.length_replicate]; omega
  · simp [endRRule]
  · have := (leftSpec_valid h).1
    simp [bulkLRule, List.length_append, List.length_replicate]
    omega
  · have := (leftSpec_valid h).2 r
    simp only [endLRule, List.length_append, List.length_cons, List.length_nil, List.length_replicate]
    cases hact : endFn r with
    | none => simp; omega
    | some kp =>
      rcases kp with ⟨k, p'⟩
      have hkr := this k p' hr hact
      simp [List.length_replicate]; omega

theorem buildSRS_anchored {n : Nat} (M : CounterMachine n) :
    AnchoredRules (buildSRS M) Sym.a Sym.b := by
  intro rule hmem hAB
  rcases (mem_buildSRS_iff M rule).mp hmem with
    x | x | _ | _ | ⟨p, D, m, endFn, h⟩ | ⟨p, D, m, endFn, h, r, hr⟩ | ⟨q, hq⟩ |
    ⟨p, D, m, endFn, h⟩ | ⟨p, D, m, endFn, h, r, hr⟩
  · have := hAB .Z (by simp [sinkLRule]); rcases this with h1 | h1 <;> cases h1
  · have := hAB .Z (by simp [sinkRRule]); rcases this with h1 | h1 <;> cases h1
  · have := hAB .L1 (by simp [trig1Rule]); rcases this with h1 | h1 <;> cases h1
  · have := hAB .R1 (by simp [trig2Rule]); rcases this with h1 | h1 <;> cases h1
  · have := hAB (.head .R p) (by simp [bulkRRule]); rcases this with h1 | h1 <;> cases h1
  · have := hAB (.head .R p) (by simp [endRRule]); rcases this with h1 | h1 <;> cases h1
  · have := hAB (.head .R (.main q)) (by simp [endRRule]); rcases this with h1 | h1 <;> cases h1
  · have := hAB (.head .L p) (by simp [bulkLRule]); rcases this with h1 | h1 <;> cases h1
  · have := hAB .L (by simp [endLRule]); rcases this with h1 | h1 <;> cases h1

def isSinkRule {n : Nat} (r : Rule (Sym n)) : Prop :=
  Sym.Z ∈ r.lhs

theorem sink_step_has_Z {n : Nat} {M : CounterMachine n} {r : Rule (Sym n)}
    (hr : InBuildSRS M r) (hz : isSinkRule r) : r.rhs = [.Z] := by
  cases hr with
  | sinkL x => rfl
  | sinkR x => rfl
  | trig1 => simp [isSinkRule, trig1Rule] at hz
  | trig2 => simp [isSinkRule, trig2Rule] at hz
  | bulkR p D m endFn _ => simp [isSinkRule, bulkRRule] at hz
  | endR p D m endFn _ ret _ => simp [isSinkRule, endRRule] at hz
  | haltEndR q _ => simp [isSinkRule, endRRule] at hz
  | bulkL p D m endFn _ => simp [isSinkRule, bulkLRule] at hz
  | endL p D m endFn _ ret _ => simp [isSinkRule, endLRule] at hz

theorem mem_Z_reduces_to_Z {n : Nat} (M : CounterMachine n) {w : List (Sym n)}
    (hZ : Sym.Z ∈ w) : Steps (buildSRS M) w [.Z] := by
  rcases List.append_of_mem hZ with ⟨pre, suf, rfl⟩
  have h1 : Steps (buildSRS M) (pre ++ .Z :: suf) (pre ++ [.Z]) := by
    clear hZ
    induction suf with
    | nil => exact Steps.refl _
    | cons x xs ih =>
      have hs : Step (buildSRS M) (pre ++ .Z :: x :: xs) (pre ++ .Z :: xs) := by
        simpa [sinkLRule, List.append_assoc] using Step.mk pre xs (sinkLRule x) ((mem_buildSRS_iff M _).mpr (.sinkL x))
      exact steps_trans (Steps.tail (Steps.refl _) hs) ih
  have h2 : Steps (buildSRS M) (pre ++ [.Z]) [.Z] := by
    have : ∀ (pr pre' : List (Sym n)), pre'.reverse = pr → Steps (buildSRS M) (pre' ++ [.Z]) [.Z] := by
      intro pr
      induction pr with
      | nil =>
        intro pre' hp
        rw [List.reverse_eq_nil_iff.mp hp]
        exact Steps.refl _
      | cons x xs ih =>
        intro pre' hp
        have hrev : pre' = xs.reverse ++ [x] := by
          have := congrArg List.reverse hp
          simpa [List.reverse_cons] using this
        rw [hrev]
        have hs : Step (buildSRS M) (xs.reverse ++ [x] ++ [.Z]) (xs.reverse ++ [.Z]) := by
          simpa [sinkRRule, List.append_assoc] using Step.mk xs.reverse [] (sinkRRule x) ((mem_buildSRS_iff M _).mpr (.sinkR x))
        exact steps_trans (Steps.tail (Steps.refl _) hs) (ih xs.reverse (List.reverse_reverse xs))
    exact this pre.reverse pre rfl
  exact steps_trans h1 h2

theorem mem_Z_preserved_step {n : Nat} (M : CounterMachine n) {u v : List (Sym n)}
    (hZ : Sym.Z ∈ u) (hs : Step (buildSRS M) u v) : Sym.Z ∈ v := by
  cases hs with
  | mk p s r hr =>
    simp only [List.mem_append] at hZ ⊢
    rcases hZ with (hZ | hZ) | hZ
    · left; left; exact hZ
    · left; right
      rw [sink_step_has_Z ((mem_buildSRS_iff M r).mp hr) hZ]
      simp
    · right; exact hZ

theorem mem_Z_preserved_comm {n : Nat} {u v : List (Sym n)}
    (hZ : Sym.Z ∈ u) (hs : Step (commRules (Sym.a : Sym n) .b) u v) : Sym.Z ∈ v := by
  cases hs with
  | mk p s r hr =>
    simp only [commRules, List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl <;>
      · simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hZ ⊢
        rcases hZ with (hZ | (hZ | hZ)) | hZ
        · left; left; exact hZ
        · cases hZ
        · cases hZ
        · right; exact hZ

theorem rep_split_eq {α : Type} {x : α} :
    ∀ {k m : Nat} {t1 t2 : List α},
      List.replicate k x ++ t1 = List.replicate m x ++ t2 →
      (t1 = [] ∨ ∃ y t1', t1 = y :: t1' ∧ y ≠ x) →
      (t2 = [] ∨ ∃ z t2', t2 = z :: t2' ∧ z ≠ x) →
      k = m ∧ t1 = t2 := by
  intro k
  induction k with
  | zero =>
    intro m t1 t2 heq ht1 ht2
    cases m with
    | zero => exact ⟨rfl, heq⟩
    | succ m' =>
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at heq
      rcases ht1 with rfl | ⟨y, t1', rfl, hy⟩
      · cases heq
      · simp only [List.cons.injEq] at heq
        exact absurd heq.1 hy
  | succ k ih =>
    intro m t1 t2 heq ht1 ht2
    cases m with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at heq
      rcases ht2 with rfl | ⟨z, t2', rfl, hz⟩
      · cases heq
      · simp only [List.cons.injEq] at heq
        exact absurd heq.1.symm hz
    | succ m' =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at heq
      have := ih heq.2 ht1 ht2
      exact ⟨congrArg Nat.succ this.1, this.2⟩

theorem rightSpec_D_pos {n : Nat} {M : CounterMachine n} {p : Phase n}
    {D m : Nat} {endFn : Nat → Option (Nat × Phase n)}
    (h : rightSpec M p = some (D, m, endFn)) : 0 < D := by
  have := (rightSpec_valid M h).1; omega

theorem leftSpec_D_pos {n : Nat} {p : Phase n}
    {D m : Nat} {endFn : Nat → Option (Nat × Phase n)}
    (h : leftSpec p = some (D, m, endFn)) : 0 < D := by
  have := (leftSpec_valid h).1; omega

theorem nonSink_no_Z {n : Nat} {M : CounterMachine n} {r : Rule (Sym n)}
    (_hr : InBuildSRS M r) (hnz : ¬ isSinkRule r) : Sym.Z ∉ r.lhs := hnz

theorem nonSink_head_mem {n : Nat} {M : CounterMachine n} {r : Rule (Sym n)}
    (hr : InBuildSRS M r) (hnz : ¬ isSinkRule r) :
    match r.lhs with
    | [] => False
    | x :: _ =>
      (x = .L1 ∧ r = trig1Rule) ∨
      (x = .a ∧ r = trig2Rule) ∨
      (∃ p, x = .head .R p ∧
        ((∃ D m endFn, rightSpec M p = some (D, m, endFn) ∧
            (r = bulkRRule p D m ∨ ∃ ret ≤ D, r = endRRule p ret (endFn ret))) ∨
         (∃ q, p = .main q ∧ M.prog q = .halt ∧ r = endRRule p 0 none))) ∨
      (∃ D m p endFn, leftSpec p = some (D, m, endFn) ∧ x = .c ∧ r = bulkLRule p D m) ∨
      (∃ D m p endFn ret, leftSpec p = some (D, m, endFn) ∧ ret ≤ D ∧ x = .L ∧ r = endLRule p ret (endFn ret)) := by
  cases hr with
  | sinkL x => exact absurd (by simp [isSinkRule, sinkLRule]) hnz
  | sinkR x => exact absurd (by simp [isSinkRule, sinkRRule]) hnz
  | trig1 => left; exact ⟨rfl, rfl⟩
  | trig2 => right; left; exact ⟨rfl, rfl⟩
  | bulkR p D m endFn h =>
    right; right; left
    exact ⟨p, rfl, Or.inl ⟨D, m, endFn, h, Or.inl rfl⟩⟩
  | endR p D m endFn h ret hret =>
    right; right; left
    exact ⟨p, rfl, Or.inl ⟨D, m, endFn, h, Or.inr ⟨ret, hret, rfl⟩⟩⟩
  | haltEndR q hq =>
    right; right; left
    exact ⟨.main q, rfl, Or.inr ⟨q, rfl, hq, rfl⟩⟩
  | bulkL p D m endFn h =>
    right; right; right; left
    have hD := leftSpec_D_pos h
    cases D with
    | zero => omega
    | succ D' => exact ⟨D' + 1, m, p, endFn, h, rfl, rfl⟩
  | endL p D m endFn h ret hret =>
    right; right; right; right
    exact ⟨D, m, p, endFn, ret, h, hret, rfl, rfl⟩

theorem rep_le_of_append_eq {α : Type} {x z : α} (hzx : z ≠ x) :
    ∀ {k m : Nat} {suf t : List α},
      List.replicate k x ++ suf = List.replicate m x ++ z :: t → k ≤ m := by
  intro k
  induction k with
  | zero => intro _ _ _ _; exact Nat.zero_le _
  | succ k ih =>
    intro m suf t heq
    cases m with
    | zero =>
      simp only [List.replicate_zero, List.replicate_succ, List.cons_append, List.nil_append, List.cons.injEq] at heq
      exact absurd heq.1.symm hzx
    | succ m' =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at heq
      exact Nat.succ_le_succ (ih heq.2)

theorem nonSink_head_choices {n : Nat} {M : CounterMachine n} {r : Rule (Sym n)}
    (hr : InBuildSRS M r) (hnz : ¬ isSinkRule r) :
    ∃ x xs, r.lhs = x :: xs ∧
      (x = .L1 ∨ x = .a ∨ (∃ p, x = .head .R p) ∨ x = .c ∨ x = .L) := by
  have hm := nonSink_head_mem hr hnz
  cases hl : r.lhs with
  | nil => rw [hl] at hm; exact False.elim hm
  | cons x xs =>
    rw [hl] at hm
    refine ⟨x, xs, rfl, ?_⟩
    rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨p, rfl, _⟩ | ⟨_, _, _, _, _, rfl, _⟩ | ⟨_, _, _, _, _, _, _, rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨p, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

theorem nonSink_no_sub_trig {n : Nat} (M : CounterMachine n) {r : Rule (Sym n)}
    (hr : InBuildSRS M r) (hnz : ¬ isSinkRule r) :
    2 ≤ r.lhs.length ∧ (r.lhs.length = 2 → ∃ p, r.lhs = [.L, .head .L p]) := by
  cases hr with
  | sinkL _ => exact absurd (by simp [isSinkRule, sinkLRule]) hnz
  | sinkR _ => exact absurd (by simp [isSinkRule, sinkRRule]) hnz
  | trig1 => simp [trig1Rule]
  | trig2 => simp [trig2Rule]
  | bulkR p D m endFn h =>
    have := rightSpec_D_pos h
    simp [bulkRRule, List.length_replicate]; omega
  | endR p D m endFn h ret _ =>
    simp [endRRule, List.length_replicate]
  | haltEndR q hq => simp [endRRule]
  | bulkL p D m endFn h =>
    have := leftSpec_D_pos h
    simp [bulkLRule, List.length_replicate]; omega
  | endL p D m endFn h ret _ =>
    simp only [endLRule, List.length_append, List.length_cons, List.length_nil, List.length_replicate]
    refine ⟨by omega, fun hlen => ?_⟩
    have hr0 : ret = 0 := by omega
    subst hr0
    exact ⟨p, by simp⟩

theorem nonSink_inside_eq {n : Nat} (M : CounterMachine n)
    {r1 r2 : Rule (Sym n)} (hr1 : InBuildSRS M r1) (hr2 : InBuildSRS M r2)
    (hnz1 : ¬ isSinkRule r1) (hnz2 : ¬ isSinkRule r2)
    {d suf : List (Sym n)} (heq : d ++ r1.lhs ++ suf = r2.lhs) :
    r1 = r2 ∧ d = [] ∧ suf = [] := by
  cases hd : d with
  | nil =>
    simp only [hd, List.nil_append] at heq
    cases hr1 with
    | sinkL _ => exact absurd (by simp [isSinkRule, sinkLRule]) hnz1
    | sinkR _ => exact absurd (by simp [isSinkRule, sinkRRule]) hnz1
    | trig1 =>
      cases hr2 with
      | bulkL p2 D2 m2 endFn2 h2 =>
        have hD := leftSpec_D_pos h2
        cases D2 with | zero => omega | succ _ => simp [trig1Rule, bulkLRule, List.replicate_succ] at heq
      | _ => simp_all [isSinkRule, sinkLRule, sinkRRule, trig1Rule, trig2Rule, bulkRRule, endRRule, endLRule]
    | trig2 =>
      cases hr2 with
      | bulkL p2 D2 m2 endFn2 h2 =>
        have hD := leftSpec_D_pos h2
        cases D2 with | zero => omega | succ _ => simp [trig2Rule, bulkLRule, List.replicate_succ] at heq
      | _ => simp_all [isSinkRule, sinkLRule, sinkRRule, trig1Rule, trig2Rule, bulkRRule, endRRule, endLRule]
    | bulkR p1 D1 m1 endFn1 h1 =>
      cases hr2 with
      | sinkL _ => exact absurd (by simp [isSinkRule, sinkLRule]) hnz2
      | sinkR _ => exact absurd (by simp [isSinkRule, sinkRRule]) hnz2
      | bulkR p2 D2 m2 endFn2 h2 =>
        simp only [bulkRRule, List.append_assoc, List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨hp, hrep⟩
        cases hp
        rw [h1] at h2; cases h2
        have hlen := congrArg List.length hrep
        simp only [List.length_append, List.length_replicate, List.length_nil, Nat.zero_add] at hlen
        have hsuf : suf = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hsuf; exact ⟨rfl, rfl, rfl⟩
      | endR p2 D2 m2 endFn2 h2 r2 hr2le =>
        simp only [bulkRRule, endRRule, List.cons_append, List.cons.injEq, List.append_assoc] at heq
        rcases heq with ⟨hp, hrep⟩
        cases hp
        rw [h1] at h2; cases h2
        have hle := rep_le_of_append_eq (x := Sym.b) (z := Sym.R1) (by intro h; cases h) hrep
        omega
      | haltEndR q hq =>
        simp only [bulkRRule, endRRule, List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨hp, _⟩
        cases hp
        simp [rightSpec, hq] at h1
      | bulkL p2 D2 m2 endFn2 h2 =>
        have hD := leftSpec_D_pos h2
        cases D2 with
        | zero => omega
        | succ D2' => simp [bulkRRule, bulkLRule, List.replicate_succ] at heq
      | _ => simp [bulkRRule, trig1Rule, trig2Rule, endLRule] at heq
    | endR p1 D1 m1 endFn1 h1 r1 hr1le =>
      cases hr2 with
      | sinkL _ => exact absurd (by simp [isSinkRule, sinkLRule]) hnz2
      | sinkR _ => exact absurd (by simp [isSinkRule, sinkRRule]) hnz2
      | bulkR p2 D2 m2 endFn2 h2 =>
        simp only [endRRule, bulkRRule, List.cons_append, List.nil_append, List.cons.injEq, List.append_assoc] at heq
        rcases heq with ⟨hp, hrep⟩
        cases hp
        have hmem : (Sym.R1 : Sym n) ∈ List.replicate (D2 + 1) Sym.b := by
          have hcongr := congrArg (fun l => (Sym.R1 : Sym n) ∈ l) hrep
          simp at hcongr
        cases mem_rep hmem
      | endR p2 D2 m2 endFn2 h2 r2 hr2le =>
        simp only [endRRule, List.cons_append, List.cons.injEq, List.append_assoc] at heq
        rcases heq with ⟨hp, hrep⟩
        cases hp
        rw [h1] at h2; cases h2
        have hsp := rep_split_eq hrep (Or.inr ⟨.R1, .R2 :: suf, rfl, by intro h; cases h⟩)
          (Or.inr ⟨.R1, [.R2], rfl, by intro h; cases h⟩)
        rcases hsp with ⟨rfl, htail⟩
        simp only [List.cons.injEq] at htail
        exact ⟨rfl, rfl, htail.2.2⟩
      | haltEndR q hq =>
        simp only [endRRule, List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨hp, _⟩
        cases hp
        simp [rightSpec, hq] at h1
      | bulkL p2 D2 m2 endFn2 h2 =>
        have hD := leftSpec_D_pos h2
        cases D2 with
        | zero => omega
        | succ D2' => simp [endRRule, bulkLRule, List.replicate_succ] at heq
      | _ => simp [endRRule, trig1Rule, trig2Rule, endLRule] at heq
    | haltEndR q1 hq1 =>
      cases hr2 with
      | sinkL _ => exact absurd (by simp [isSinkRule, sinkLRule]) hnz2
      | sinkR _ => exact absurd (by simp [isSinkRule, sinkRRule]) hnz2
      | bulkR p2 D2 m2 endFn2 h2 =>
        simp only [endRRule, bulkRRule, List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨hp, _⟩
        cases hp
        simp [rightSpec, hq1] at h2
      | endR p2 D2 m2 endFn2 h2 r2 _ =>
        simp only [endRRule, List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨hp, _⟩
        cases hp
        simp [rightSpec, hq1] at h2
      | haltEndR q2 hq2 =>
        simp only [endRRule, List.replicate_zero, List.nil_append, List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨hpeq, htail⟩
        cases hpeq
        exact ⟨rfl, rfl, htail.2.2⟩
      | bulkL p2 D2 m2 endFn2 h2 =>
        have hD := leftSpec_D_pos h2
        cases D2 with
        | zero => omega
        | succ D2' => simp [endRRule, bulkLRule, List.replicate_succ] at heq
      | _ => simp [endRRule, trig1Rule, trig2Rule, endLRule] at heq
    | bulkL p1 D1 m1 endFn1 h1 =>
      have hD1 := leftSpec_D_pos h1
      cases hr2 with
      | sinkL _ => exact absurd (by simp [isSinkRule, sinkLRule]) hnz2
      | sinkR _ => exact absurd (by simp [isSinkRule, sinkRRule]) hnz2
      | trig1 => cases D1 with | zero => omega | succ _ => simp [bulkLRule, trig1Rule, List.replicate_succ] at heq
      | trig2 => cases D1 with | zero => omega | succ _ => simp [bulkLRule, trig2Rule, List.replicate_succ] at heq
      | bulkR _ _ _ _ _ => cases D1 with | zero => omega | succ _ => simp [bulkLRule, bulkRRule, List.replicate_succ] at heq
      | endR _ _ _ _ _ _ _ => cases D1 with | zero => omega | succ _ => simp [bulkLRule, endRRule, List.replicate_succ] at heq
      | haltEndR _ _ => cases D1 with | zero => omega | succ _ => simp [bulkLRule, endRRule, List.replicate_succ] at heq
      | endL _ _ _ _ _ _ _ => cases D1 with | zero => omega | succ _ => simp [bulkLRule, endLRule, List.replicate_succ] at heq
      | bulkL p2 D2 m2 endFn2 h2 =>
        simp only [bulkLRule, List.cons_append, List.append_assoc] at heq
        have hsp := rep_split_eq heq (Or.inr ⟨.head .L p1, suf, rfl, by intro h; cases h⟩)
          (Or.inr ⟨.head .L p2, [], rfl, by intro h; cases h⟩)
        rcases hsp with ⟨hDeq, htail⟩
        simp only [List.cons.injEq] at htail
        rcases htail with ⟨hpeq, hsuf⟩
        cases hpeq
        rw [h1] at h2; cases h2
        subst hsuf
        exact ⟨rfl, rfl, rfl⟩
    | endL p1 D1 m1 endFn1 h1 r1 hr1le =>
      cases hr2 with
      | sinkL _ => exact absurd (by simp [isSinkRule, sinkLRule]) hnz2
      | sinkR _ => exact absurd (by simp [isSinkRule, sinkRRule]) hnz2
      | bulkL p2 D2 m2 endFn2 h2 =>
        have hD2 := leftSpec_D_pos h2
        cases D2 with | zero => omega | succ _ => simp [endLRule, bulkLRule, List.replicate_succ] at heq
      | endL p2 D2 m2 endFn2 h2 r2 hr2le =>
        simp only [endLRule, List.cons_append, List.cons.injEq, List.append_assoc] at heq
        have hsp := rep_split_eq heq.2 (Or.inr ⟨.head .L p1, suf, rfl, by intro h; cases h⟩)
          (Or.inr ⟨.head .L p2, [], rfl, by intro h; cases h⟩)
        rcases hsp with ⟨hreq, htail⟩
        simp only [List.cons.injEq] at htail
        rcases htail with ⟨hpeq, hsuf⟩
        cases hpeq
        rw [h1] at h2; cases h2
        subst hreq hsuf
        exact ⟨rfl, rfl, rfl⟩
      | _ => simp [endLRule, trig1Rule, trig2Rule, bulkRRule, endRRule] at heq
  | cons x xs =>
    exfalso
    rcases nonSink_head_choices hr1 hnz1 with ⟨y, ys, hr1l, hy⟩
    have hlen1 := nonSink_no_sub_trig M hr1 hnz1
    cases hr2 with
    | sinkL _ => exact absurd (by simp [isSinkRule, sinkLRule]) hnz2
    | sinkR _ => exact absurd (by simp [isSinkRule, sinkRRule]) hnz2
    | trig1 =>
      simp only [trig1Rule, hd, List.append_assoc, List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, heq'⟩
      have hlen_tot : (xs ++ (r1.lhs ++ suf)).length = 2 := by rw [heq']; simp
      simp only [List.length_append] at hlen_tot
      have hx0 : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hsuf0 : suf = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hx0 hsuf0
      have hr1_2 : r1.lhs.length = 2 := by omega
      rcases hlen1.2 hr1_2 with ⟨p, hp⟩
      rw [hp] at heq'
      simp at heq'
    | trig2 =>
      simp only [trig2Rule, hd, List.append_assoc, List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, heq'⟩
      have hlen_tot : (xs ++ (r1.lhs ++ suf)).length = 2 := by rw [heq']; simp
      simp only [List.length_append] at hlen_tot
      have hx0 : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hsuf0 : suf = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hx0 hsuf0
      have hr1_2 : r1.lhs.length = 2 := by omega
      rcases hlen1.2 hr1_2 with ⟨p, hp⟩
      rw [hp] at heq'
      simp at heq'
    | bulkR p D m endFn h =>
      simp only [bulkRRule, hd, List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, heq'⟩
      have hymem : y ∈ List.replicate (D + 1) Sym.b := by
        rw [← heq', hr1l]; simp
      have hyb := mem_rep hymem
      subst hyb
      rcases hy with h | h | ⟨p, h⟩ | h | h <;> cases h
    | endR p D m endFn h ret hret =>
      simp only [endRRule, hd, List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, heq'⟩
      have hymem : y ∈ List.replicate ret Sym.b ++ [.R1, .R2] := by
        rw [← heq', hr1l]; simp
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hymem
      rcases hymem with hyb | (rfl | rfl)
      · have := mem_rep hyb; subst this; rcases hy with h | h | ⟨p, h⟩ | h | h <;> cases h
      · rcases hy with h | h | ⟨p, h⟩ | h | h <;> cases h
      · rcases hy with h | h | ⟨p, h⟩ | h | h <;> cases h
    | haltEndR q hq =>
      simp only [endRRule, hd, List.replicate_zero, List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, heq'⟩
      have hymem : y ∈ [.R1, .R2] := by rw [← heq', hr1l]; simp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hymem
      rcases hymem with rfl | rfl <;> (rcases hy with h | h | ⟨p, h⟩ | h | h <;> cases h)
    | bulkL p2 D2 m2 endFn2 h2 =>
      have hD2 := leftSpec_D_pos h2
      simp only [bulkLRule, hd, List.append_assoc, List.cons_append] at heq
      have hymem : y ∈ List.replicate (D2 + 1) Sym.c ++ [.head .L p2] := by
        rw [← heq, hr1l]; simp
      have hyc : y = .c := by
        simp only [List.mem_append, List.mem_singleton] at hymem
        rcases hymem with hy' | rfl
        · exact mem_rep hy'
        · rcases hy with h | h | ⟨_, h⟩ | h | h <;> cases h
      subst hyc
      have hm1 := nonSink_head_mem hr1 hnz1
      rw [hr1l] at hm1
      rcases hm1 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ |
          ⟨D1, m1, p1, endFn1, hl1, _, rfl⟩ | ⟨_, _, _, _, _, _, _, h1, _⟩
      · cases h1
      · cases h1
      · cases h1
      · have hmemL : Sym.head .L p1 ∈ List.replicate (D2 + 1) Sym.c ++ [.head .L p2] := by
          rw [← heq]; simp [bulkLRule]
        simp only [List.mem_append, List.mem_singleton] at hmemL
        rcases hmemL with hc | hpeq
        · cases mem_rep hc
        · cases hpeq
          rw [hl1] at h2; cases h2
          have hlen := congrArg List.length heq
          simp [bulkLRule, List.length_append, List.length_replicate] at hlen
          omega
      · cases h1
    | endL p2 D2 m2 endFn2 h2 ret hret =>
      simp only [endLRule, hd, List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, heq'⟩
      have hymem : y ∈ List.replicate ret Sym.c ++ [.head .L p2] := by
        rw [← heq', hr1l]; simp
      have hyc : y = .c := by
        simp only [List.mem_append, List.mem_singleton] at hymem
        rcases hymem with hy' | rfl
        · exact mem_rep hy'
        · rcases hy with h | h | ⟨_, h⟩ | h | h <;> cases h
      subst hyc
      have hm1 := nonSink_head_mem hr1 hnz1
      rw [hr1l] at hm1
      rcases hm1 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ |
          ⟨D1, m1, p1, endFn1, hl1, _, rfl⟩ | ⟨_, _, _, _, _, _, _, h1, _⟩
      · cases h1
      · cases h1
      · cases h1
      · have hmemL : Sym.head .L p1 ∈ List.replicate ret Sym.c ++ [.head .L p2] := by
          rw [← heq']; simp [bulkLRule]
        simp only [List.mem_append, List.mem_singleton] at hmemL
        rcases hmemL with hc | hpeq
        · cases mem_rep hc
        · cases hpeq
          rw [hl1] at h2; cases h2
          have hlen := congrArg List.length heq'
          simp [bulkLRule, List.length_append, List.length_replicate] at hlen
          omega
      · cases h1

theorem mem_tail_of_append_cons {α : Type} {a b : α} {xs d pre ys : List α}
    (h : d ++ pre = a :: xs) (hd : d ≠ []) (hp : pre = b :: ys) : b ∈ xs := by
  cases d with
  | nil => exact absurd rfl hd
  | cons z zs =>
    simp only [List.cons_append, List.cons.injEq] at h
    rw [← h.2, hp]; simp

theorem last_of_append_eq {α : Type} {l d pre : List α} {x : α}
    (hp : pre ≠ []) (h : d ++ pre = l ++ [x]) : x ∈ pre := by
  have hrev := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at hrev
  cases hr : pre.reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.mp hr) hp
  | cons z zs =>
    rw [hr, List.cons_append, List.cons.injEq] at hrev
    have hz : z ∈ pre.reverse := by rw [hr]; simp
    exact List.mem_reverse.mp (hrev.1 ▸ hz)

theorem nonSink_boundary_join {n : Nat} (M : CounterMachine n)
    {r1 r2 : Rule (Sym n)} (hr1 : InBuildSRS M r1) (hr2 : InBuildSRS M r2)
    (hnz1 : ¬ isSinkRule r1) (hnz2 : ¬ isSinkRule r2)
    {d pre suf : List (Sym n)} (hd : d ≠ []) (hp : pre ≠ []) (hs : suf ≠ [])
    (h2 : r2.lhs = d ++ pre) (h1 : r1.lhs = pre ++ suf) :
    Joinable (buildSRS M) (r2.rhs ++ suf) (d ++ r1.rhs) := by
  rcases nonSink_head_choices hr1 hnz1 with ⟨y, ys, hr1l, hy⟩
  have hpre_head : ∃ ys', pre = y :: ys' := by
    cases hpre : pre with
    | nil => exact absurd hpre hp
    | cons z zs =>
      rw [hpre, hr1l, List.cons_append, List.cons.injEq] at h1
      exact ⟨zs, by rw [h1.1]⟩
  rcases hpre_head with ⟨ys', hpre_eq⟩
  cases hr2 with
  | sinkL _ => exact absurd (by simp [isSinkRule, sinkLRule]) hnz2
  | sinkR _ => exact absurd (by simp [isSinkRule, sinkRRule]) hnz2
  | trig2 =>
    have hymem : y ∈ [Sym.R1, Sym.R2] := mem_tail_of_append_cons h2.symm hd hpre_eq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hymem
    rcases hymem with rfl | rfl <;> (rcases hy with h | h | ⟨_, h⟩ | h | h <;> cases h)
  | bulkR p D m endFn _ =>
    have hymem : y ∈ List.replicate (D + 1) Sym.b := mem_tail_of_append_cons h2.symm hd hpre_eq
    have hyb := mem_rep hymem; subst hyb
    rcases hy with h | h | ⟨_, h⟩ | h | h <;> cases h
  | endR p D m endFn _ ret _ =>
    have hymem : y ∈ List.replicate ret Sym.b ++ [.R1, .R2] := mem_tail_of_append_cons h2.symm hd hpre_eq
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hymem
    rcases hymem with hyb | (rfl | rfl)
    · have := mem_rep hyb; subst this; rcases hy with h | h | ⟨_, h⟩ | h | h <;> cases h
    · rcases hy with h | h | ⟨_, h⟩ | h | h <;> cases h
    · rcases hy with h | h | ⟨_, h⟩ | h | h <;> cases h
  | haltEndR q _ =>
    have hymem : y ∈ [Sym.R1, Sym.R2] := mem_tail_of_append_cons h2.symm hd hpre_eq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hymem
    rcases hymem with rfl | rfl <;> (rcases hy with h | h | ⟨_, h⟩ | h | h <;> cases h)
  | bulkL p2 D2 m2 endFn2 _ =>
    exfalso
    have hlast : Sym.head .L p2 ∈ pre := last_of_append_eq hp (by simpa [bulkLRule] using h2.symm)
    have hr1_mem : Sym.head .L p2 ∈ r1.lhs := by rw [h1]; simp [hlast]
    have hyc : y = .c := by
      have hm := mem_tail_of_append_cons (a := .c) (xs := List.replicate D2 .c ++ [.head .L p2])
        (by
          have hD := leftSpec_D_pos (by assumption : leftSpec p2 = _)
          cases D2 with | zero => omega | succ D2' => simpa [bulkLRule, List.replicate_succ] using h2.symm)
        hd hpre_eq
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with h' | rfl
      · exact mem_rep h'
      · rcases hy with h | h | ⟨_, h⟩ | h | h <;> cases h
    subst hyc
    have hm1 := nonSink_head_mem hr1 hnz1
    rw [hr1l] at hm1
    rcases hm1 with ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, h', _⟩ |
        ⟨D1, m1, p1, endFn1, hl1, _, rfl⟩ | ⟨_, _, _, _, _, _, _, h', _⟩
    all_goals try (cases h')
    have hpre_lt : pre.length < D1 + 2 := by
      have := congrArg List.length h1
      simp only [bulkLRule, List.length_append, List.length_cons, List.length_nil, List.length_replicate] at this
      cases hs_l : suf with | nil => exact absurd hs_l hs | cons _ _ => simp [hs_l] at this; omega
    have hmem_c : Sym.head .L p2 ∈ List.replicate (D1 + 1) Sym.c := by
      have hlen : pre.length ≤ D1 + 1 := by omega
      have h1' : List.replicate (D1 + 1) Sym.c ++ [Sym.head .L p1] = pre ++ suf := by
        simpa [bulkLRule] using h1
      have : ∀ (k : Nat) (x z : Sym n) (l1 l2 : List (Sym n)),
          z ∈ l1 → l1.length ≤ k → List.replicate k x ++ l2 = l1 ++ suf → z = x := by
        intro k x z l1 l2 hz hle heq'
        induction k generalizing l1 with
        | zero =>
          cases l1 with | nil => cases hz | cons _ _ => simp at hle
        | succ k ih =>
          cases l1 with
          | nil => cases hz
          | cons w ws =>
            simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at heq'
            simp only [List.mem_cons] at hz
            rcases hz with rfl | hz'
            · exact heq'.1.symm
            · exact ih ws hz' (by simp at hle; omega) heq'.2
      cases this (D1 + 1) Sym.c (Sym.head .L p2) pre ([Sym.head .L p1] : List (Sym n)) hlast hlen h1'
    exact absurd (mem_rep hmem_c) (by intro h; cases h)
  | endL p2 D2 m2 endFn2 _ ret _ =>
    exfalso
    have h2' : d ++ pre = ([.L] ++ List.replicate ret Sym.c) ++ [.head .L p2] := by
      simpa [endLRule, List.append_assoc] using h2.symm
    have hlast : Sym.head .L p2 ∈ pre := last_of_append_eq hp h2'
    have hyc : y = .c := by
      have hm := mem_tail_of_append_cons (a := .L) (xs := List.replicate ret Sym.c ++ [.head .L p2])
        (by simpa [endLRule] using h2.symm) hd hpre_eq
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with h' | rfl
      · exact mem_rep h'
      · rcases hy with h | h | ⟨_, h⟩ | h | h <;> cases h
    subst hyc
    have hm1 := nonSink_head_mem hr1 hnz1
    rw [hr1l] at hm1
    rcases hm1 with ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, h', _⟩ |
        ⟨D1, m1, p1, endFn1, hl1, _, rfl⟩ | ⟨_, _, _, _, _, _, _, h', _⟩
    all_goals try (cases h')
    have hlen : pre.length ≤ D1 + 1 := by
      have := congrArg List.length h1
      simp only [bulkLRule, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at this
      cases hs_l : suf with | nil => exact absurd hs_l hs | cons _ _ => simp [hs_l] at this; omega
    have h1' : List.replicate (D1 + 1) Sym.c ++ [.head .L p1] = pre ++ suf := by
      simpa [bulkLRule] using h1
    have haux : ∀ (k : Nat) (x z : Sym n) (l1 l2 : List (Sym n)),
        z ∈ l1 → l1.length ≤ k → List.replicate k x ++ l2 = l1 ++ suf → z = x := by
      intro k x z l1 l2 hz hle heq'
      induction k generalizing l1 with
      | zero => cases l1 with | nil => cases hz | cons _ _ => simp at hle
      | succ k ih =>
        cases l1 with
        | nil => cases hz
        | cons w ws =>
          simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at heq'
          simp only [List.mem_cons] at hz
          rcases hz with rfl | hz'
          · exact heq'.1.symm
          · exact ih ws hz' (by simp at hle; omega) heq'.2
    cases haux (D1 + 1) Sym.c (Sym.head .L p2) pre ([Sym.head .L p1] : List (Sym n)) hlast hlen h1'
  | trig1 =>
    have hymem : y ∈ [Sym.L2, Sym.a] := mem_tail_of_append_cons h2.symm hd hpre_eq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hymem
    rcases hymem with rfl | rfl
    · rcases hy with h | h | ⟨_, h⟩ | h | h <;> cases h
    · have hm1 := nonSink_head_mem hr1 hnz1
      rw [hr1l] at hm1
      rcases hm1 with ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨_, h', _⟩ |
          ⟨_, _, _, _, _, h', _⟩ | ⟨_, _, _, _, _, _, _, h', _⟩
      all_goals try (cases h')
      simp only [trig1Rule] at h2
      have hd_eq : d = [.L1, .L2] := by
        cases d with
        | nil => exact absurd rfl hd
        | cons x1 xs1 =>
          simp only [List.cons_append, hpre_eq, List.cons.injEq] at h2
          rcases h2 with ⟨rfl, h2'⟩
          cases xs1 with
          | nil => simp at h2'
          | cons x2 xs2 =>
            simp only [List.cons_append, List.cons.injEq] at h2'
            rcases h2' with ⟨rfl, h2''⟩
            cases xs2 with
            | nil => rfl
            | cons x3 xs3 => simp at h2''
      subst hd_eq
      simp only [hpre_eq, List.cons_append, List.cons.injEq] at h2
      have hys0 : ys' = [] := by
        have ht := h2.2.2
        simp only [List.nil_append, List.cons.injEq, true_and] at ht
        exact ht.symm
      subst hys0
      simp only [trig2Rule, hpre_eq, List.cons_append, List.cons.injEq] at h1
      have hsuf : suf = [.R1, .R2] := h1.2.symm
      subst hsuf
      refine ⟨[.Z], ?_, ?_⟩
      · have hs1 : Step (buildSRS M) ([.L, .head .R .chk] ++ [.R1, .R2]) [.L, .Z] := by
          simpa [endRRule, rightSpec] using
            Step.mk [.L] [] (endRRule .chk 0 (if (0 : Nat) = 5 then some (1, .ret1 M.init) else if (0 : Nat) = 25 then some (5, .ret1 M.init) else none))
              ((mem_buildSRS_iff M _).mpr (.endR .chk 30 6 _ rfl 0 (by omega)))
        exact steps_trans (Steps.tail (Steps.refl _) hs1) (mem_Z_reduces_to_Z M (by simp))
      · exact mem_Z_reduces_to_Z M (by simp [trig2Rule])

theorem buildSRS_confluent {n : Nat} (M : CounterMachine n) : Confluent (buildSRS M) := by
  apply newman_length_reducing (buildSRS_strictlyLengthReducing M)
  intro w u v hu hv
  by_cases hZw : Sym.Z ∈ w
  · refine ⟨[.Z], mem_Z_reduces_to_Z M (mem_Z_preserved_step M hZw hu),
      mem_Z_reduces_to_Z M (mem_Z_preserved_step M hZw hv)⟩
  · have hstep_noZ : ∀ {p s : List (Sym n)} {r : Rule (Sym n)},
        w = p ++ r.lhs ++ s → InBuildSRS M r → ¬ isSinkRule r := by
      intro p s r hw _ hzs
      apply hZw
      rw [hw]; simp only [List.mem_append]; exact Or.inl (Or.inr hzs)
    rcases step_pair_disjoint_or_overlap hu hv with
      hjoin | ⟨p1, d, s1, s2, r1, r2, hr1, hr2, hd_lt, _, hw1, huv, heq⟩
    · exact hjoin
    · have hi1 := (mem_buildSRS_iff M r1).mp hr1
      have hi2 := (mem_buildSRS_iff M r2).mp hr2
      have hnz1 := hstep_noZ hw1 hi1
      have hw2 : w = (p1 ++ d) ++ r2.lhs ++ s2 := by
        have h' : p1 ++ r1.lhs ++ s1 = (p1 ++ d) ++ r2.lhs ++ s2 := by
          simpa [List.append_assoc] using congrArg (fun t => p1 ++ t) heq
        exact hw1.trans h'
      have hnz2 := hstep_noZ hw2 hi2
      rcases list_append_eq_cases r1.lhs s1 d (r2.lhs ++ s2) (by
          simpa [List.append_assoc] using heq) with
        ⟨e, hd_e, _⟩ | ⟨pre, h1l, hpre⟩
      · exfalso
        have := congrArg List.length hd_e
        simp only [List.length_append] at this
        omega
      · have hp_ne : pre ≠ [] := by
          intro hnil; subst hnil; simp at h1l
          have := congrArg List.length h1l; omega
        rcases list_append_eq_cases pre s1 r2.lhs s2 hpre.symm with
          ⟨suf, h2l, hs1_eq⟩ | ⟨suf, hpre_eq, hs2_eq⟩
        · by_cases hd0 : d = []
          · subst hd0
            simp only [List.nil_append] at h1l
            have heq_in : ([] : List (Sym n)) ++ r1.lhs ++ suf = r2.lhs := by
              simp [h1l, h2l]
            rcases nonSink_inside_eq M hi1 hi2 hnz1 hnz2 heq_in with ⟨rfl, _, rfl⟩
            simp only [List.nil_append] at hs1_eq
            subst hs1_eq
            simp only [List.append_nil] at huv
            rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨_, Steps.refl _, Steps.refl _⟩
          · by_cases hs0 : suf = []
            · subst hs0
              simp only [List.append_nil] at h2l
              have heq_in : d ++ r2.lhs ++ ([] : List (Sym n)) = r1.lhs := by
                simp [h1l, h2l]
              rcases nonSink_inside_eq M hi2 hi1 hnz2 hnz1 heq_in with ⟨_, hd_nil, _⟩
              exact absurd hd_nil hd0
            · rcases nonSink_boundary_join M hi2 hi1 hnz2 hnz1 hd0 hp_ne hs0 h1l h2l with ⟨m, hm1, hm2⟩
              have hu1 : Joinable (buildSRS M) (p1 ++ r1.rhs ++ s1) ((p1 ++ d) ++ r2.rhs ++ s2) := by
                refine ⟨p1 ++ m ++ s2, ?_, ?_⟩
                · have : p1 ++ r1.rhs ++ s1 = p1 ++ (r1.rhs ++ suf) ++ s2 := by
                    rw [hs1_eq]; simp [List.append_assoc]
                  rw [this]
                  simpa [List.append_assoc] using steps_append_left p1 (steps_append_right s2 hm1)
                · simpa [List.append_assoc] using steps_append_left p1 (steps_append_right s2 hm2)
              rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hu1
              · rcases hu1 with ⟨m', hm1', hm2'⟩
                exact ⟨m', hm2', hm1'⟩
        · have heq_in : d ++ r2.lhs ++ suf = r1.lhs := by
            rw [h1l, hpre_eq]; simp [List.append_assoc]
          rcases nonSink_inside_eq M hi2 hi1 hnz2 hnz1 heq_in with ⟨rfl, hd_nil, hsuf_nil⟩
          subst hd_nil hsuf_nil
          simp only [List.nil_append] at hs2_eq
          subst hs2_eq
          simp only [List.append_nil] at huv
          rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨_, Steps.refl _, Steps.refl _⟩

theorem bulkR_steps {n : Nat} (M : CounterMachine n) {p : Phase n}
    {D m : Nat} {endFn : Nat → Option (Nat × Phase n)}
    (hspec : rightSpec M p = some (D, m, endFn)) :
    ∀ (q c0 r : Nat), 1 ≤ r →
      Steps (buildSRS M)
        (List.replicate c0 .c ++ [.head .R p] ++ List.replicate (D * q + r) .b ++ [.R1, .R2])
        (List.replicate (c0 + m * q) .c ++ [.head .R p] ++ List.replicate r .b ++ [.R1, .R2]) := by
  intro q
  induction q with
  | zero =>
    intro c0 r _; simp; exact Steps.refl _
  | succ q ih =>
    intro c0 r hr
    have heq_b : D * (q + 1) + r = (D + 1) + (D * q + (r - 1)) := by rw [Nat.mul_succ]; omega
    have heq_b2 : 1 + (D * q + (r - 1)) = D * q + r := by omega
    have hstep1 : Step (buildSRS M)
        (List.replicate c0 .c ++ [.head .R p] ++ List.replicate (D * (q + 1) + r) .b ++ [.R1, .R2])
        (List.replicate (c0 + m) .c ++ [.head .R p] ++ List.replicate (D * q + r) .b ++ [.R1, .R2]) := by
      have hL : List.replicate c0 .c ++ [.head .R p] ++ List.replicate (D * (q + 1) + r) .b ++ [.R1, .R2] =
          List.replicate c0 .c ++ (bulkRRule p D m).lhs ++ (List.replicate (D * q + (r - 1)) .b ++ [.R1, .R2]) := by
        rw [heq_b]; simp only [bulkRRule, rep_add, List.append_assoc]
      have hR : List.replicate (c0 + m) .c ++ [.head .R p] ++ List.replicate (D * q + r) .b ++ [.R1, .R2] =
          List.replicate c0 .c ++ (bulkRRule p D m).rhs ++ (List.replicate (D * q + (r - 1)) .b ++ [.R1, .R2]) := by
        rw [← heq_b2]; simp only [bulkRRule, rep_add, List.replicate_one, List.append_assoc, List.cons_append, List.nil_append]
      rw [hL, hR]
      exact Step.mk _ _ _ ((mem_buildSRS_iff M _).mpr (.bulkR p D m endFn hspec))
    have hrest := ih (c0 + m) r hr
    have hc : c0 + m + m * q = c0 + m * (q + 1) := by rw [Nat.mul_succ]; omega
    rw [hc] at hrest
    exact steps_head hstep1 hrest

theorem sweepR_steps_pos {n : Nat} (M : CounterMachine n) {p : Phase n}
    {D m : Nat} {endFn : Nat → Option (Nat × Phase n)}
    (hspec : rightSpec M p = some (D, m, endFn))
    {q r : Nat} (hr1 : 1 ≤ r) (hrD : r ≤ D) :
    Steps (buildSRS M)
      ([.L, .head .R p] ++ List.replicate (D * q + r) .b ++ [.R1, .R2])
      (match endFn r with
        | some (k, p') => [.L] ++ List.replicate (m * q + k) .c ++ [.head .L p', .R1, .R2]
        | none => [.Z]) := by
  have hbulk := steps_append_left [Sym.L] (bulkR_steps M hspec q 0 r hr1)
  simp only [Nat.zero_add, List.append_assoc] at hbulk
  have hlast : Steps (buildSRS M)
      ([.L] ++ (List.replicate (m * q) .c ++ ([.head .R p] ++ (List.replicate r .b ++ [.R1, .R2]))))
      (match endFn r with
        | some (k, p') => [.L] ++ List.replicate (m * q + k) .c ++ [.head .L p', .R1, .R2]
        | none => [.Z]) := by
    have hstep := Step.mk ([.L] ++ List.replicate (m * q) .c) ([] : List (Sym n))
      (endRRule p r (endFn r)) ((mem_buildSRS_iff M _).mpr (.endR p D m endFn hspec r hrD))
    cases hact : endFn r with
    | some kp =>
      rcases kp with ⟨k, p'⟩
      rw [hact] at hstep
      have h1 : [.L] ++ (List.replicate (m * q) .c ++ ([.head .R p] ++ (List.replicate r .b ++ [.R1, .R2]))) =
          ([.L] ++ List.replicate (m * q) .c) ++ (endRRule p r (some (k, p'))).lhs ++ [] := by
        simp [endRRule]
      have h2 : [.L] ++ List.replicate (m * q + k) .c ++ [.head .L p', .R1, .R2] =
          ([.L] ++ List.replicate (m * q) .c) ++ (endRRule p r (some (k, p'))).rhs ++ [] := by
        simp only [endRRule, List.append_assoc, List.append_nil]
        rw [rep_add (m * q) k, List.append_assoc]
      dsimp only
      rw [h1, h2]
      exact Steps.tail (Steps.refl _) hstep
    | none =>
      rw [hact] at hstep
      have h1 : [.L] ++ (List.replicate (m * q) .c ++ ([.head .R p] ++ (List.replicate r .b ++ [.R1, .R2]))) =
          ([.L] ++ List.replicate (m * q) .c) ++ (endRRule p r none).lhs ++ [] := by
        simp [endRRule]
      have h2 : ([.L] ++ List.replicate (m * q) .c) ++ (endRRule p r none).rhs ++ [] =
          [.L] ++ List.replicate (m * q) .c ++ [.Z] := by
        simp [endRRule]
      rw [h1]
      exact steps_trans (Steps.tail (Steps.refl _) hstep) (mem_Z_reduces_to_Z M (by rw [h2]; simp))
  exact steps_trans (by simpa [List.append_assoc] using hbulk) hlast

theorem sweepR_zero_to_Z {n : Nat} (M : CounterMachine n) {p : Phase n}
    {D m : Nat} {endFn : Nat → Option (Nat × Phase n)}
    (hspec : rightSpec M p = some (D, m, endFn)) (h0 : endFn 0 = none) :
    Steps (buildSRS M) [.L, .head .R p, .R1, .R2] [.Z] := by
  have hstep := Step.mk [Sym.L] ([] : List (Sym n)) (endRRule p 0 (endFn 0))
    ((mem_buildSRS_iff M _).mpr (.endR p D m endFn hspec 0 (Nat.zero_le _)))
  simp [endRRule, h0] at hstep
  exact steps_trans (Steps.tail (Steps.refl _) hstep) (mem_Z_reduces_to_Z M (by simp))

theorem bulkL_steps {n : Nat} (M : CounterMachine n) {p : Phase n}
    {D m : Nat} {endFn : Nat → Option (Nat × Phase n)}
    (hspec : leftSpec p = some (D, m, endFn)) :
    ∀ (q b0 r : Nat), 1 ≤ r →
      Steps (buildSRS M)
        ([.L] ++ List.replicate (D * q + r) .c ++ [.head .L p] ++ List.replicate b0 .b ++ [.R1, .R2])
        ([.L] ++ List.replicate r .c ++ [.head .L p] ++ List.replicate (m * q + b0) .b ++ [.R1, .R2]) := by
  intro q
  induction q with
  | zero =>
    intro b0 r _; simp; exact Steps.refl _
  | succ q ih =>
    intro b0 r hr
    have heq_c : D * (q + 1) + r = (D * q + (r - 1)) + (D + 1) := by rw [Nat.mul_succ]; omega
    have heq_c2 : (D * q + (r - 1)) + 1 = D * q + r := by omega
    have hstep1 : Step (buildSRS M)
        ([.L] ++ List.replicate (D * (q + 1) + r) .c ++ [.head .L p] ++ List.replicate b0 .b ++ [.R1, .R2])
        ([.L] ++ List.replicate (D * q + r) .c ++ [.head .L p] ++ List.replicate (m + b0) .b ++ [.R1, .R2]) := by
      have hL : [.L] ++ List.replicate (D * (q + 1) + r) .c ++ [.head .L p] ++ List.replicate b0 .b ++ [.R1, .R2] =
          ([.L] ++ List.replicate (D * q + (r - 1)) .c) ++ (bulkLRule p D m).lhs ++ (List.replicate b0 .b ++ [.R1, .R2]) := by
        rw [heq_c]; simp only [bulkLRule, rep_add, List.append_assoc]
      have hR : [.L] ++ List.replicate (D * q + r) .c ++ [.head .L p] ++ List.replicate (m + b0) .b ++ [.R1, .R2] =
          ([.L] ++ List.replicate (D * q + (r - 1)) .c) ++ (bulkLRule p D m).rhs ++ (List.replicate b0 .b ++ [.R1, .R2]) := by
        rw [← heq_c2]; simp only [bulkLRule, rep_add, List.replicate_one, List.append_assoc, List.cons_append, List.nil_append]
      rw [hL, hR]
      exact Step.mk _ _ _ ((mem_buildSRS_iff M _).mpr (.bulkL p D m endFn hspec))
    have hrest := ih (m + b0) r hr
    have hb : m * q + (m + b0) = m * (q + 1) + b0 := by rw [Nat.mul_succ]; omega
    rw [hb] at hrest
    exact steps_head hstep1 hrest

theorem sweepL_steps_pos {n : Nat} (M : CounterMachine n) {p : Phase n}
    {D m : Nat} {endFn : Nat → Option (Nat × Phase n)}
    (hspec : leftSpec p = some (D, m, endFn))
    {q r : Nat} (hr1 : 1 ≤ r) (hrD : r ≤ D) :
    Steps (buildSRS M)
      ([.L] ++ List.replicate (D * q + r) .c ++ [.head .L p, .R1, .R2])
      (match endFn r with
        | some (k, p') => [.L, .head .R p'] ++ List.replicate (k + m * q) .b ++ [.R1, .R2]
        | none => [.Z]) := by
  have hbulk : Steps (buildSRS M)
      ([.L] ++ List.replicate (D * q + r) .c ++ [.head .L p, .R1, .R2])
      ([.L] ++ List.replicate r .c ++ [.head .L p] ++ List.replicate (m * q) .b ++ [.R1, .R2]) := by
    simpa [List.append_assoc] using bulkL_steps M hspec q 0 r hr1
  have hlast : Steps (buildSRS M)
      ([.L] ++ List.replicate r .c ++ [.head .L p] ++ List.replicate (m * q) .b ++ [.R1, .R2])
      (match endFn r with
        | some (k, p') => [.L, .head .R p'] ++ List.replicate (k + m * q) .b ++ [.R1, .R2]
        | none => [.Z]) := by
    have hstep := Step.mk ([] : List (Sym n)) (List.replicate (m * q) .b ++ [.R1, .R2])
      (endLRule p r (endFn r)) ((mem_buildSRS_iff M _).mpr (.endL p D m endFn hspec r hrD))
    cases hact : endFn r with
    | some kp =>
      rcases kp with ⟨k, p'⟩
      rw [hact] at hstep
      have h1 : [.L] ++ List.replicate r .c ++ [.head .L p] ++ List.replicate (m * q) .b ++ [.R1, .R2] =
          [] ++ (endLRule p r (some (k, p'))).lhs ++ (List.replicate (m * q) .b ++ [.R1, .R2]) := by
        simp [endLRule, List.append_assoc]
      have h2 : [.L, .head .R p'] ++ List.replicate (k + m * q) .b ++ [.R1, .R2] =
          [] ++ (endLRule p r (some (k, p'))).rhs ++ (List.replicate (m * q) .b ++ [.R1, .R2]) := by
        simp only [endLRule, List.append_assoc, List.nil_append]
        rw [rep_add k (m * q), List.append_assoc]
      dsimp only
      rw [h1, h2]
      exact Steps.tail (Steps.refl _) hstep
    | none =>
      rw [hact] at hstep
      have h1 : [.L] ++ List.replicate r .c ++ [.head .L p] ++ List.replicate (m * q) .b ++ [.R1, .R2] =
          [] ++ (endLRule p r none).lhs ++ (List.replicate (m * q) .b ++ [.R1, .R2]) := by
        simp [endLRule]
      have h2 : [] ++ (endLRule p r none).rhs ++ (List.replicate (m * q) .b ++ [.R1, .R2]) =
          [.Z] ++ List.replicate (m * q) .b ++ [.R1, .R2] := by
        simp [endLRule]
      dsimp only
      rw [h1]
      exact steps_trans (Steps.tail (Steps.refl _) hstep) (mem_Z_reduces_to_Z M (by rw [h2]; simp))
  exact steps_trans hbulk hlast

theorem strong_ind_nat (P : Nat → Prop) (h : ∀ n, (∀ m, m < n → P m) → P n) (n : Nat) : P n := by
  have : ∀ k, ∀ m, m < k → P m := by
    intro k
    induction k with
    | zero => intro m hm; omega
    | succ k ih =>
      intro m hm
      by_cases hlt : m < k
      · exact ih m hlt
      · have heq : m = k := by omega
        subst heq
        exact h m ih
  exact this (n + 1) n (Nat.lt_succ_self n)

theorem div_pos_rem {v D : Nat} (hv : 0 < v) (hD : 0 < D) :
    ∃ q r, 1 ≤ r ∧ r ≤ D ∧ v = D * q + r := by
  let q := (v - 1) / D
  let r := (v - 1) % D + 1
  have hr1 : 1 ≤ r := by omega
  have hrD : r ≤ D := by have := Nat.mod_lt (v - 1) hD; omega
  have heq : v = D * q + r := by
    dsimp only [q, r]
    have := Nat.div_add_mod (v - 1) D
    omega
  exact ⟨q, r, hr1, hrD, heq⟩

theorem factor_2_3_5 : ∀ v : Nat, 0 < v →
    ∃ m x y t : Nat, v = m * (2 ^ x * 3 ^ y * 5 ^ t) ∧ 0 < m ∧
      m % 2 ≠ 0 ∧ m % 3 ≠ 0 ∧ m % 5 ≠ 0 := by
  intro v
  induction v using strong_ind_nat with
  | h v ih =>
    intro hv
    by_cases h2 : v % 2 = 0
    · have hv' : v / 2 < v := by omega
      have hvpos : 0 < v / 2 := by omega
      rcases ih (v / 2) hv' hvpos with ⟨m, x, y, t, heq, hm0, hm2, hm3, hm5⟩
      refine ⟨m, x + 1, y, t, ?_, hm0, hm2, hm3, hm5⟩
      have h2eq : v = 2 * (v / 2) := by omega
      rw [h2eq, heq, Nat.pow_succ]
      ac_rfl
    · by_cases h3 : v % 3 = 0
      · have hv' : v / 3 < v := by omega
        have hvpos : 0 < v / 3 := by omega
        rcases ih (v / 3) hv' hvpos with ⟨m, x, y, t, heq, hm0, hm2, hm3, hm5⟩
        refine ⟨m, x, y + 1, t, ?_, hm0, hm2, hm3, hm5⟩
        have h3eq : v = 3 * (v / 3) := by omega
        rw [h3eq, heq, Nat.pow_succ]
        ac_rfl
      · by_cases h5 : v % 5 = 0
        · have hv' : v / 5 < v := by omega
          have hvpos : 0 < v / 5 := by omega
          rcases ih (v / 5) hv' hvpos with ⟨m, x, y, t, heq, hm0, hm2, hm3, hm5⟩
          refine ⟨m, x, y, t + 1, ?_, hm0, hm2, hm3, hm5⟩
          have h5eq : v = 5 * (v / 5) := by omega
          rw [h5eq, heq, Nat.pow_succ]
          ac_rfl
        · refine ⟨v, 0, 0, 0, by simp, hv, h2, h3, h5⟩

theorem mod_mul_ne_zero_2 {a b : Nat} (ha : a % 2 ≠ 0) (hb : b % 2 ≠ 0) : (a * b) % 2 ≠ 0 := by
  have hfin : ∀ (x y : Fin 2), x.val ≠ 0 → y.val ≠ 0 → (x.val * y.val) % 2 ≠ 0 := by decide
  rw [Nat.mul_mod]
  exact hfin ⟨a % 2, Nat.mod_lt a (by decide)⟩ ⟨b % 2, Nat.mod_lt b (by decide)⟩ ha hb

theorem mod_mul_ne_zero_3 {a b : Nat} (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0) : (a * b) % 3 ≠ 0 := by
  have hfin : ∀ (x y : Fin 3), x.val ≠ 0 → y.val ≠ 0 → (x.val * y.val) % 3 ≠ 0 := by decide
  rw [Nat.mul_mod]
  exact hfin ⟨a % 3, Nat.mod_lt a (by decide)⟩ ⟨b % 3, Nat.mod_lt b (by decide)⟩ ha hb

theorem mod_mul_ne_zero_5 {a b : Nat} (ha : a % 5 ≠ 0) (hb : b % 5 ≠ 0) : (a * b) % 5 ≠ 0 := by
  have hfin : ∀ (x y : Fin 5), x.val ≠ 0 → y.val ≠ 0 → (x.val * y.val) % 5 ≠ 0 := by decide
  rw [Nat.mul_mod]
  exact hfin ⟨a % 5, Nat.mod_lt a (by decide)⟩ ⟨b % 5, Nat.mod_lt b (by decide)⟩ ha hb

theorem pow_pos_of_pos {b k : Nat} (hb : 0 < b) : 0 < b ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih hb

theorem pow_mod_ne_zero_2 {a k : Nat} (ha : a % 2 ≠ 0) : (a ^ k) % 2 ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ]; exact mod_mul_ne_zero_2 ih ha

theorem pow_mod_ne_zero_3 {a k : Nat} (ha : a % 3 ≠ 0) : (a ^ k) % 3 ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ]; exact mod_mul_ne_zero_3 ih ha

theorem pow_mod_ne_zero_5 {a k : Nat} (ha : a % 5 ≠ 0) : (a ^ k) % 5 ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ]; exact mod_mul_ne_zero_5 ih ha

theorem pow_dvd_mod_zero {p k : Nat} (_hp : 0 < p) (hk : 0 < k) : (p ^ k) % p = 0 := by
  cases k with
  | zero => omega
  | succ k' => rw [Nat.pow_succ, Nat.mul_mod_left]

theorem factor_pos {m x y t : Nat} (hm : 0 < m) : 0 < m * (2 ^ x * 3 ^ y * 5 ^ t) :=
  Nat.mul_pos hm (Nat.mul_pos (Nat.mul_pos (pow_pos_of_pos (by decide)) (pow_pos_of_pos (by decide)))
    (pow_pos_of_pos (by decide)))

theorem factor_mod2_iff {m x y t : Nat} (hm2 : m % 2 ≠ 0) :
    (m * (2 ^ x * 3 ^ y * 5 ^ t)) % 2 = 0 ↔ 0 < x := by
  cases x with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul, Nat.lt_irrefl, iff_false]
    exact mod_mul_ne_zero_2 hm2 (mod_mul_ne_zero_2 (pow_mod_ne_zero_2 (by decide)) (pow_mod_ne_zero_2 (by decide)))
  | succ x' =>
    simp only [Nat.zero_lt_succ, iff_true]
    rw [Nat.pow_succ]
    have : m * (2 ^ x' * 2 * 3 ^ y * 5 ^ t) = 2 * (m * (2 ^ x' * 3 ^ y * 5 ^ t)) := by ac_rfl
    rw [this, Nat.mul_mod_right]

theorem factor_mod3_iff {m x y t : Nat} (hm3 : m % 3 ≠ 0) :
    (m * (2 ^ x * 3 ^ y * 5 ^ t)) % 3 = 0 ↔ 0 < y := by
  cases y with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one, Nat.lt_irrefl, iff_false]
    exact mod_mul_ne_zero_3 hm3 (mod_mul_ne_zero_3 (pow_mod_ne_zero_3 (by decide)) (pow_mod_ne_zero_3 (by decide)))
  | succ y' =>
    simp only [Nat.zero_lt_succ, iff_true]
    rw [Nat.pow_succ]
    have : m * (2 ^ x * (3 ^ y' * 3) * 5 ^ t) = 3 * (m * (2 ^ x * 3 ^ y' * 5 ^ t)) := by ac_rfl
    rw [this, Nat.mul_mod_right]

theorem factor_mod5_iff {m x y t : Nat} (hm5 : m % 5 ≠ 0) :
    (m * (2 ^ x * 3 ^ y * 5 ^ t)) % 5 = 0 ↔ 0 < t := by
  cases t with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one, Nat.lt_irrefl, iff_false]
    exact mod_mul_ne_zero_5 hm5 (mod_mul_ne_zero_5 (pow_mod_ne_zero_5 (by decide)) (pow_mod_ne_zero_5 (by decide)))
  | succ t' =>
    simp only [Nat.zero_lt_succ, iff_true]
    rw [Nat.pow_succ]
    have : m * (2 ^ x * 3 ^ y * (5 ^ t' * 5)) = 5 * (m * (2 ^ x * 3 ^ y * 5 ^ t')) := by ac_rfl
    rw [this, Nat.mul_mod_right]

theorem chk_to_init_steps {n : Nat} (M : CounterMachine n) (m t' : Nat)
    (hm0 : 0 < m) (hm2 : m % 2 ≠ 0) (hm3 : m % 3 ≠ 0) (hm5 : m % 5 ≠ 0) :
    Steps (buildSRS M)
      ([.L, .head .R .chk] ++ List.replicate (m * 5 ^ (t' + 2)) .b ++ [.R1, .R2])
      ([.L, .head .R (.main M.init)] ++ List.replicate (m * 5 ^ t') .b ++ [.R1, .R2]) := by
  let v := m * (2 ^ 0 * 3 ^ 0 * 5 ^ (t' + 2))
  have hv_eq : v = m * 5 ^ (t' + 2) := by simp [v]
  have hvpos : 0 < v := factor_pos hm0
  rcases div_pos_rem hvpos (by decide : 0 < 30) with ⟨q, r, hr1, hr30, hdiv⟩
  have hm2v : v % 2 ≠ 0 := by intro h; have := (factor_mod2_iff (m := m) (x := 0) (y := 0) (t := t' + 2) hm2).mp h; omega
  have hm3v : v % 3 ≠ 0 := by intro h; have := (factor_mod3_iff (m := m) (x := 0) (y := 0) (t := t' + 2) hm3).mp h; omega
  have hm5v : v % 5 = 0 := (factor_mod5_iff hm5).mpr (by omega)
  have hr_cases : r = 5 ∨ r = 25 := by omega
  have hv_5 : v = 5 * (m * 5 ^ (t' + 1)) := by
    rw [hv_eq, Nat.pow_succ]; ac_rfl
  have hchk := sweepR_steps_pos M (p := .chk) (D := 30) (m := 6) rfl (q := q) hr1 hr30
  have hmid : Steps (buildSRS M)
      ([.L, .head .R .chk] ++ List.replicate (m * 5 ^ (t' + 2)) .b ++ [.R1, .R2])
      ([.L] ++ List.replicate (m * 5 ^ (t' + 1)) .c ++ [.head .L (.ret1 M.init), .R1, .R2]) := by
    rcases hr_cases with rfl | rfl
    · simp at hchk
      have hq : 6 * q + 1 = m * 5 ^ (t' + 1) := by omega
      rw [← hdiv, hv_eq] at hchk
      rw [hq] at hchk
      exact hchk
    · simp at hchk
      have hq : 6 * q + 5 = m * 5 ^ (t' + 1) := by omega
      rw [← hdiv, hv_eq] at hchk
      rw [hq] at hchk
      exact hchk
  let v1 := m * 5 ^ (t' + 1)
  have hv1pos : 0 < v1 := Nat.mul_pos hm0 (pow_pos_of_pos (by decide))
  have hv1_5 : v1 = 5 * (m * 5 ^ t') := by
    dsimp [v1]; rw [Nat.pow_succ]; ac_rfl
  let q1 := m * 5 ^ t' - 1
  have hdiv1 : v1 = 5 * q1 + 5 := by
    have hp1 : 0 < m * 5 ^ t' := Nat.mul_pos hm0 (pow_pos_of_pos (by decide))
    omega
  have hret := sweepL_steps_pos M (p := .ret1 M.init) (D := 5) (m := 1) rfl (q := q1) (r := 5) (by omega) (by omega)
  simp only [↓reduceIte] at hret
  have hq1' : 1 + 1 * q1 = m * 5 ^ t' := by
    have hp1 : 0 < m * 5 ^ t' := Nat.mul_pos hm0 (pow_pos_of_pos (by decide))
    omega
  rw [← hdiv1] at hret
  rw [hq1'] at hret
  exact steps_trans hmid hret

theorem chk_bad_to_Z {n : Nat} (M : CounterMachine n) (v : Nat)
    (hbad : ∀ m t', m % 2 ≠ 0 → m % 3 ≠ 0 → m % 5 ≠ 0 → v ≠ m * 5 ^ (t' + 2)) :
    Steps (buildSRS M) ([.L, .head .R .chk] ++ List.replicate v .b ++ [.R1, .R2]) [.Z] := by
  cases v with
  | zero => exact sweepR_zero_to_Z M (p := .chk) rfl rfl
  | succ v' =>
    have hvpos : 0 < v' + 1 := Nat.zero_lt_succ v'
    rcases factor_2_3_5 (v' + 1) hvpos with ⟨m, x, y, t, heq, hm0, hm2, hm3, hm5⟩
    rcases div_pos_rem hvpos (by decide : 0 < 30) with ⟨q, r, hr1, hr30, hdiv⟩
    by_cases hcond : (v' + 1) % 2 = 0 ∨ (v' + 1) % 3 = 0 ∨ (v' + 1) % 5 ≠ 0
    · have hnot : r ≠ 5 ∧ r ≠ 25 := by omega
      have hchk := sweepR_steps_pos M (p := .chk) (D := 30) (m := 6) rfl (q := q) hr1 hr30
      have hnone : (if r = 5 then some (1, Phase.ret1 M.init) else if r = 25 then some (5, Phase.ret1 M.init) else none) = none := by
        simp [hnot.1, hnot.2]
      rw [hnone] at hchk
      rw [← hdiv] at hchk
      exact hchk
    · have hx0 : x = 0 := by
        have : ¬ (v' + 1) % 2 = 0 := fun h => hcond (Or.inl h)
        rw [heq, factor_mod2_iff hm2] at this; omega
      have hy0 : y = 0 := by
        have : ¬ (v' + 1) % 3 = 0 := fun h => hcond (Or.inr (Or.inl h))
        rw [heq, factor_mod3_iff hm3] at this; omega
      have htpos : 0 < t := by
        have : (v' + 1) % 5 = 0 := Classical.byContradiction fun h => hcond (Or.inr (Or.inr h))
        rw [heq, factor_mod5_iff hm5] at this; exact this
      have ht1 : t = 1 := by
        cases t with
        | zero => omega
        | succ t' =>
          cases t' with
          | zero => rfl
          | succ t'' =>
            exfalso
            apply hbad m t'' hm2 hm3 hm5
            rw [heq, hx0, hy0]; simp
      subst hx0 hy0 ht1
      simp only [Nat.pow_zero, Nat.one_mul, Nat.pow_one] at heq
      have hr_cases : r = 5 ∨ r = 25 := by omega
      have hchk := sweepR_steps_pos M (p := .chk) (D := 30) (m := 6) rfl (q := q) hr1 hr30
      have hmid : Steps (buildSRS M)
          ([.L, .head .R .chk] ++ List.replicate (v' + 1) .b ++ [.R1, .R2])
          ([.L] ++ List.replicate m .c ++ [.head .L (.ret1 M.init), .R1, .R2]) := by
        rcases hr_cases with rfl | rfl
        · simp at hchk
          have hq : 6 * q + 1 = m := by omega
          rw [← hdiv, hq] at hchk; exact hchk
        · simp at hchk
          have hq : 6 * q + 5 = m := by omega
          rw [← hdiv, hq] at hchk; exact hchk
      rcases div_pos_rem hm0 (by decide : 0 < 5) with ⟨qm, rm, hrm1, hrm5, hdivm⟩
      have hrm_ne : rm ≠ 5 := by omega
      have hret := sweepL_steps_pos M (p := .ret1 M.init) (D := 5) (m := 1) rfl (q := qm) hrm1 hrm5
      have hnone : (if rm = 5 then some (1, Phase.main M.init) else none) = none := by simp [hrm_ne]
      rw [hnone, ← hdivm] at hret
      exact steps_trans hmid hret

theorem sim_step_ge2 {n : Nat} (M : CounterMachine n) {q : Fin n} {x y t' m : Nat}
    (hm0 : 0 < m) (hm2 : m % 2 ≠ 0) (hm3 : m % 3 ≠ 0) (hm5 : m % 5 ≠ 0)
    {cfg' : Config n} (hstep : stepMachine M ⟨q, x, y⟩ = some cfg') :
    Steps (buildSRS M)
      ([.L, .head .R (.main q)] ++ List.replicate (m * (2 ^ x * 3 ^ y * 5 ^ (t' + 2))) .b ++ [.R1, .R2])
      ([.L, .head .R (.main cfg'.state)] ++ List.replicate (m * (2 ^ cfg'.c1 * 3 ^ cfg'.c2 * 5 ^ t')) .b ++ [.R1, .R2]) := by
  let v := m * (2 ^ x * 3 ^ y * 5 ^ (t' + 2))
  have hvpos : 0 < v := factor_pos hm0
  have hv5 : v % 5 = 0 := (factor_mod5_iff hm5).mpr (by omega)
  cases hprog : M.prog q with
  | halt => simp [stepMachine, hprog] at hstep
  | inc c q' =>
    cases c with
    | c1 =>
      simp [stepMachine, hprog] at hstep; subst hstep
      have hspec : rightSpec M (.main q) = some (5, 2, fun r => if r = 5 then some (2, .ret1 q') else none) := by
        simp [rightSpec, hprog]
      have hv_5 : v = 5 * (m * (2 ^ x * 3 ^ y * 5 ^ (t' + 1))) := by
        dsimp [v]; rw [Nat.pow_succ 5 (t' + 1)]; ac_rfl
      let q_div := m * (2 ^ x * 3 ^ y * 5 ^ (t' + 1)) - 1
      have hp_pos : 0 < m * (2 ^ x * 3 ^ y * 5 ^ (t' + 1)) := factor_pos hm0
      have hdiv : v = 5 * q_div + 5 := by omega
      have h1 := sweepR_steps_pos M hspec (q := q_div) (r := 5) (by omega) (by omega)
      simp at h1
      have h2q : 2 * q_div + 2 = m * (2 ^ (x + 1) * 3 ^ y * 5 ^ (t' + 1)) := by
        have heq : 2 * (m * (2 ^ x * 3 ^ y * 5 ^ (t' + 1))) = m * (2 ^ (x + 1) * 3 ^ y * 5 ^ (t' + 1)) := by
          rw [Nat.pow_succ 2 x]; ac_rfl
        omega
      rw [← hdiv, h2q] at h1
      let v1 := m * (2 ^ (x + 1) * 3 ^ y * 5 ^ (t' + 1))
      have hp_pos1 : 0 < m * (2 ^ (x + 1) * 3 ^ y * 5 ^ t') := factor_pos hm0
      let q1 := m * (2 ^ (x + 1) * 3 ^ y * 5 ^ t') - 1
      have hdiv1 : v1 = 5 * q1 + 5 := by
        have : v1 = 5 * (m * (2 ^ (x + 1) * 3 ^ y * 5 ^ t')) := by
          dsimp [v1]; rw [Nat.pow_succ 5 t']; ac_rfl
        omega
      have h2 := sweepL_steps_pos M (p := .ret1 q') (D := 5) (m := 1) rfl (q := q1) (r := 5) (by omega) (by omega)
      simp at h2
      have h2b : 1 + q1 = m * (2 ^ (x + 1) * 3 ^ y * 5 ^ t') := by omega
      rw [← hdiv1, h2b] at h2
      exact steps_trans h1 h2
    | c2 =>
      simp [stepMachine, hprog] at hstep; subst hstep
      have hspec : rightSpec M (.main q) = some (5, 3, fun r => if r = 5 then some (3, .ret1 q') else none) := by
        simp [rightSpec, hprog]
      have hv_5 : v = 5 * (m * (2 ^ x * 3 ^ y * 5 ^ (t' + 1))) := by
        dsimp [v]; rw [Nat.pow_succ 5 (t' + 1)]; ac_rfl
      let q_div := m * (2 ^ x * 3 ^ y * 5 ^ (t' + 1)) - 1
      have hp_pos : 0 < m * (2 ^ x * 3 ^ y * 5 ^ (t' + 1)) := factor_pos hm0
      have hdiv : v = 5 * q_div + 5 := by omega
      have h1 := sweepR_steps_pos M hspec (q := q_div) (r := 5) (by omega) (by omega)
      simp at h1
      have h2q : 3 * q_div + 3 = m * (2 ^ x * 3 ^ (y + 1) * 5 ^ (t' + 1)) := by
        have heq : 3 * (m * (2 ^ x * 3 ^ y * 5 ^ (t' + 1))) = m * (2 ^ x * 3 ^ (y + 1) * 5 ^ (t' + 1)) := by
          rw [Nat.pow_succ 3 y]; ac_rfl
        omega
      rw [← hdiv, h2q] at h1
      let v1 := m * (2 ^ x * 3 ^ (y + 1) * 5 ^ (t' + 1))
      have hp_pos1 : 0 < m * (2 ^ x * 3 ^ (y + 1) * 5 ^ t') := factor_pos hm0
      let q1 := m * (2 ^ x * 3 ^ (y + 1) * 5 ^ t') - 1
      have hdiv1 : v1 = 5 * q1 + 5 := by
        have : v1 = 5 * (m * (2 ^ x * 3 ^ (y + 1) * 5 ^ t')) := by
          dsimp [v1]; rw [Nat.pow_succ 5 t']; ac_rfl
        omega
      have h2 := sweepL_steps_pos M (p := .ret1 q') (D := 5) (m := 1) rfl (q := q1) (r := 5) (by omega) (by omega)
      simp at h2
      have h2b : 1 + q1 = m * (2 ^ x * 3 ^ (y + 1) * 5 ^ t') := by omega
      rw [← hdiv1, h2b] at h2
      exact steps_trans h1 h2
  | dec c qp qz =>
    cases c with
    | c1 =>
      have hspec : rightSpec M (.main q) = some (10, 2, fun r =>
          if r = 10 then some (2, .ret2 qp) else if r = 5 then some (1, .ret1 qz) else none) := by
        simp [rightSpec, hprog]
      rcases div_pos_rem hvpos (by decide : 0 < 10) with ⟨q_div, r, hr1, hr10, hdiv⟩
      cases x with
      | zero =>
        simp [stepMachine, hprog] at hstep; subst hstep
        have hm2v : v % 2 ≠ 0 := by intro h; have := (factor_mod2_iff (m := m) (x := 0) (y := y) (t := t' + 2) hm2).mp h; omega
        have hr5 : r = 5 := by omega
        subst hr5
        have h1 := sweepR_steps_pos M hspec (q := q_div) (r := 5) (by omega) (by omega)
        simp at h1
        have hv_5 : v = 5 * (m * (2 ^ 0 * 3 ^ y * 5 ^ (t' + 1))) := by
          dsimp [v]; rw [Nat.pow_succ 5 (t' + 1)]; ac_rfl
        have h2q : 2 * q_div + 1 = m * (2 ^ 0 * 3 ^ y * 5 ^ (t' + 1)) := by omega
        rw [← hdiv, h2q] at h1
        let v1 := m * (2 ^ 0 * 3 ^ y * 5 ^ (t' + 1))
        have hp_pos1 : 0 < m * (2 ^ 0 * 3 ^ y * 5 ^ t') := factor_pos hm0
        let q1 := m * (2 ^ 0 * 3 ^ y * 5 ^ t') - 1
        have hdiv1 : v1 = 5 * q1 + 5 := by
          have : v1 = 5 * (m * (2 ^ 0 * 3 ^ y * 5 ^ t')) := by
            dsimp [v1]; rw [Nat.pow_succ 5 t']; ac_rfl
          omega
        have h2 := sweepL_steps_pos M (p := .ret1 qz) (D := 5) (m := 1) rfl (q := q1) (r := 5) (by omega) (by omega)
        simp at h2
        have h2b : 1 + q1 = m * (2 ^ 0 * 3 ^ y * 5 ^ t') := by omega
        rw [← hdiv1, h2b] at h2
        exact steps_trans h1 h2
      | succ x' =>
        simp [stepMachine, hprog] at hstep; subst hstep
        have hv2 : v % 2 = 0 := (factor_mod2_iff hm2).mpr (by omega)
        have hr10_eq : r = 10 := by omega
        subst hr10_eq
        have h1 := sweepR_steps_pos M hspec (q := q_div) (r := 10) (by omega) (by omega)
        simp at h1
        have hv_5 : v = 5 * (m * (2 ^ (x' + 1) * 3 ^ y * 5 ^ (t' + 1))) := by
          dsimp [v]; rw [Nat.pow_succ 5 (t' + 1)]; ac_rfl
        have h2q : 2 * q_div + 2 = m * (2 ^ (x' + 1) * 3 ^ y * 5 ^ (t' + 1)) := by omega
        rw [← hdiv, h2q] at h1
        let v1 := m * (2 ^ (x' + 1) * 3 ^ y * 5 ^ (t' + 1))
        have hp_pos1 : 0 < m * (2 ^ x' * 3 ^ y * 5 ^ t') := factor_pos hm0
        let q1 := m * (2 ^ x' * 3 ^ y * 5 ^ t') - 1
        have hdiv1 : v1 = 10 * q1 + 10 := by
          have : v1 = 10 * (m * (2 ^ x' * 3 ^ y * 5 ^ t')) := by
            have h10 : (10 : Nat) = 2 * 5 := rfl
            dsimp [v1]; rw [Nat.pow_succ 2 x', Nat.pow_succ 5 t', h10]; ac_rfl
          omega
        have h2 := sweepL_steps_pos M (p := .ret2 qp) (D := 10) (m := 1) rfl (q := q1) (r := 10) (by omega) (by omega)
        simp at h2
        have h2b : 1 + q1 = m * (2 ^ x' * 3 ^ y * 5 ^ t') := by omega
        rw [← hdiv1, h2b] at h2
        exact steps_trans h1 h2
    | c2 =>
      have hspec : rightSpec M (.main q) = some (15, 3, fun r =>
          if r = 15 then some (3, .ret3 qp) else if r = 5 then some (1, .ret1 qz) else if r = 10 then some (2, .ret1 qz) else none) := by
        simp [rightSpec, hprog]
      rcases div_pos_rem hvpos (by decide : 0 < 15) with ⟨q_div, r, hr1, hr15, hdiv⟩
      cases y with
      | zero =>
        simp [stepMachine, hprog] at hstep; subst hstep
        have hm3v : v % 3 ≠ 0 := by intro h; have := (factor_mod3_iff (m := m) (x := x) (y := 0) (t := t' + 2) hm3).mp h; omega
        have hr510 : r = 5 ∨ r = 10 := by omega
        have hv_5 : v = 5 * (m * (2 ^ x * 3 ^ 0 * 5 ^ (t' + 1))) := by
          dsimp [v]; rw [Nat.pow_succ 5 (t' + 1)]; ac_rfl
        have h1_res : Steps (buildSRS M)
            ([.L, .head .R (.main q)] ++ List.replicate v .b ++ [.R1, .R2])
            ([.L] ++ List.replicate (m * (2 ^ x * 3 ^ 0 * 5 ^ (t' + 1))) .c ++ [.head .L (.ret1 qz), .R1, .R2]) := by
          have h1 := sweepR_steps_pos M hspec (q := q_div) (r := r) hr1 hr15
          rcases hr510 with rfl | rfl
          · simp at h1
            have h3q : 3 * q_div + 1 = m * (2 ^ x * 3 ^ 0 * 5 ^ (t' + 1)) := by omega
            rw [← hdiv, h3q] at h1; exact h1
          · simp at h1
            have h3q : 3 * q_div + 2 = m * (2 ^ x * 3 ^ 0 * 5 ^ (t' + 1)) := by omega
            rw [← hdiv, h3q] at h1; exact h1
        let v1 := m * (2 ^ x * 3 ^ 0 * 5 ^ (t' + 1))
        have hp_pos1 : 0 < m * (2 ^ x * 3 ^ 0 * 5 ^ t') := factor_pos hm0
        let q1 := m * (2 ^ x * 3 ^ 0 * 5 ^ t') - 1
        have hdiv1 : v1 = 5 * q1 + 5 := by
          have : v1 = 5 * (m * (2 ^ x * 3 ^ 0 * 5 ^ t')) := by
            dsimp [v1]; rw [Nat.pow_succ 5 t']; ac_rfl
          omega
        have h2 := sweepL_steps_pos M (p := .ret1 qz) (D := 5) (m := 1) rfl (q := q1) (r := 5) (by omega) (by omega)
        simp at h2
        have h2b : 1 + q1 = m * (2 ^ x * 3 ^ 0 * 5 ^ t') := by omega
        rw [← hdiv1, h2b] at h2
        exact steps_trans h1_res h2
      | succ y' =>
        simp [stepMachine, hprog] at hstep; subst hstep
        have hv3 : v % 3 = 0 := (factor_mod3_iff hm3).mpr (by omega)
        have hr15_eq : r = 15 := by omega
        subst hr15_eq
        have h1 := sweepR_steps_pos M hspec (q := q_div) (r := 15) (by omega) (by omega)
        simp at h1
        have hv_5 : v = 5 * (m * (2 ^ x * 3 ^ (y' + 1) * 5 ^ (t' + 1))) := by
          dsimp [v]; rw [Nat.pow_succ 5 (t' + 1)]; ac_rfl
        have h3q : 3 * q_div + 3 = m * (2 ^ x * 3 ^ (y' + 1) * 5 ^ (t' + 1)) := by omega
        rw [← hdiv, h3q] at h1
        let v1 := m * (2 ^ x * 3 ^ (y' + 1) * 5 ^ (t' + 1))
        have hp_pos1 : 0 < m * (2 ^ x * 3 ^ y' * 5 ^ t') := factor_pos hm0
        let q1 := m * (2 ^ x * 3 ^ y' * 5 ^ t') - 1
        have hdiv1 : v1 = 15 * q1 + 15 := by
          have : v1 = 15 * (m * (2 ^ x * 3 ^ y' * 5 ^ t')) := by
            have h15 : (15 : Nat) = 3 * 5 := rfl
            dsimp [v1]; rw [Nat.pow_succ 3 y', Nat.pow_succ 5 t', h15]; ac_rfl
          omega
        have h2 := sweepL_steps_pos M (p := .ret3 qp) (D := 15) (m := 1) rfl (q := q1) (r := 15) (by omega) (by omega)
        simp at h2
        have h2b : 1 + q1 = m * (2 ^ x * 3 ^ y' * 5 ^ t') := by omega
        rw [← hdiv1, h2b] at h2
        exact steps_trans h1 h2

theorem rightSpec_main_none_of_not_dvd5 {n : Nat} (M : CounterMachine n) {q : Fin n}
    {D m : Nat} {endFn : Nat → Option (Nat × Phase n)}
    (hspec : rightSpec M (.main q) = some (D, m, endFn)) {r : Nat} (hr5 : r % 5 ≠ 0) :
    endFn r = none := by
  cases hprog : M.prog q with
  | halt => simp [rightSpec, hprog] at hspec
  | inc c q' =>
    cases c with
    | c1 =>
      simp [rightSpec, hprog] at hspec
      rcases hspec with ⟨rfl, rfl, rfl⟩; dsimp only
      have hne : r ≠ 5 := by omega
      simp [hne]
    | c2 =>
      simp [rightSpec, hprog] at hspec
      rcases hspec with ⟨rfl, rfl, rfl⟩; dsimp only
      have hne : r ≠ 5 := by omega
      simp [hne]
  | dec c qp qz =>
    cases c with
    | c1 =>
      simp [rightSpec, hprog] at hspec
      rcases hspec with ⟨rfl, rfl, rfl⟩; dsimp only
      have h5 : r ≠ 5 := by omega
      have h10 : r ≠ 10 := by omega
      simp [h5, h10]
    | c2 =>
      simp [rightSpec, hprog] at hspec
      rcases hspec with ⟨rfl, rfl, rfl⟩; dsimp only
      have h5 : r ≠ 5 := by omega
      have h10 : r ≠ 10 := by omega
      have h15 : r ≠ 15 := by omega
      simp [h5, h10, h15]

theorem leftSpec_none_of_not_dvd5 {n : Nat} {p : Phase n}
    {D m : Nat} {endFn : Nat → Option (Nat × Phase n)}
    (hspec : leftSpec p = some (D, m, endFn)) {r : Nat} (hr5 : r % 5 ≠ 0) :
    endFn r = none := by
  cases p <;> simp [leftSpec] at hspec
  · rcases hspec with ⟨rfl, rfl, rfl⟩
    dsimp only
    have hne : r ≠ 5 := by omega
    simp [hne]
  · rcases hspec with ⟨rfl, rfl, rfl⟩
    dsimp only
    have hne : r ≠ 10 := by omega
    simp [hne]
  · rcases hspec with ⟨rfl, rfl, rfl⟩
    dsimp only
    have hne : r ≠ 15 := by omega
    simp [hne]

theorem sim_step_lt2_to_Z {n : Nat} (M : CounterMachine n) {q : Fin n} {x y t m : Nat}
    (ht : t < 2) (hnh : M.prog q ≠ .halt)
    (hm0 : 0 < m) (hm2 : m % 2 ≠ 0) (hm3 : m % 3 ≠ 0) (hm5 : m % 5 ≠ 0) :
    Steps (buildSRS M)
      ([.L, .head .R (.main q)] ++ List.replicate (m * (2 ^ x * 3 ^ y * 5 ^ t)) .b ++ [.R1, .R2])
      [.Z] := by
  let v := m * (2 ^ x * 3 ^ y * 5 ^ t)
  have hvpos : 0 < v := factor_pos hm0
  have left_to_Z : ∀ (pL : Phase n) (DL mL : Nat) (endL : Nat → Option (Nat × Phase n))
      (x1 y1 : Nat),
      leftSpec pL = some (DL, mL, endL) →
      Steps (buildSRS M)
        ([.L] ++ List.replicate (m * (2 ^ x1 * 3 ^ y1 * 5 ^ 0)) .c ++ [.head .L pL, .R1, .R2]) [.Z] := by
    intro pL DL mL endL x1 y1 hspL
    let v1 := m * (2 ^ x1 * 3 ^ y1 * 5 ^ 0)
    have hv1pos : 0 < v1 := factor_pos hm0
    have hv1_5 : v1 % 5 ≠ 0 := by
      intro h; have := (factor_mod5_iff (m := m) (x := x1) (y := y1) (t := 0) hm5).mp h; omega
    have hDL := leftSpec_D_pos hspL
    rcases div_pos_rem hv1pos hDL with ⟨qL, rL, hrL1, hrLD, hdivL⟩
    have hrL5 : rL % 5 ≠ 0 := by
      cases pL <;> simp [leftSpec] at hspL
      · rcases hspL with ⟨rfl, _, _⟩; omega
      · rcases hspL with ⟨rfl, _, _⟩; omega
      · rcases hspL with ⟨rfl, _, _⟩; omega
    have hnoneL := leftSpec_none_of_not_dvd5 hspL hrL5
    have hL := sweepL_steps_pos M hspL (q := qL) hrL1 hrLD
    simp only [hnoneL] at hL
    rw [← hdivL] at hL
    exact hL
  cases t with
  | zero =>
    have hv5 : v % 5 ≠ 0 := by
      intro h; have := (factor_mod5_iff (m := m) (x := x) (y := y) (t := 0) hm5).mp h; omega
    cases hspec : rightSpec M (.main q) with
    | none =>
      cases hprog : M.prog q with
      | halt => exact absurd hprog hnh
      | inc c _ => cases c <;> simp [rightSpec, hprog] at hspec
      | dec c _ _ => cases c <;> simp [rightSpec, hprog] at hspec
    | some sp =>
      rcases sp with ⟨D, mR, endR⟩
      have hD := rightSpec_D_pos hspec
      rcases div_pos_rem hvpos hD with ⟨q_div, r, hr1, hrD, hdiv⟩
      have hr5 : r % 5 ≠ 0 := by
        cases hprog : M.prog q with
        | halt => simp [rightSpec, hprog] at hspec
        | inc c q' =>
          cases c <;> simp [rightSpec, hprog] at hspec <;> rcases hspec with ⟨rfl, _⟩ <;> omega
        | dec c qp qz =>
          cases c <;> simp [rightSpec, hprog] at hspec <;> rcases hspec with ⟨rfl, _⟩ <;> omega
      have hnone := rightSpec_main_none_of_not_dvd5 M hspec hr5
      have hR := sweepR_steps_pos M hspec (q := q_div) hr1 hrD
      simp only [hnone] at hR
      rw [← hdiv] at hR
      exact hR
  | succ t' =>
    have ht0 : t' = 0 := by omega
    subst ht0
    cases hprog : M.prog q with
    | halt => exact absurd hprog hnh
    | inc c q' =>
      cases c with
      | c1 =>
        have hspec : rightSpec M (.main q) = some (5, 2, fun r => if r = 5 then some (2, .ret1 q') else none) := by
          simp [rightSpec, hprog]
        let q_div := m * (2 ^ x * 3 ^ y * 5 ^ 0) - 1
        have hp_pos : 0 < m * (2 ^ x * 3 ^ y * 5 ^ 0) := factor_pos hm0
        have hdiv : v = 5 * q_div + 5 := by
          have : v = 5 * (m * (2 ^ x * 3 ^ y * 5 ^ 0)) := by
            dsimp [v]; simp only [Nat.mul_one]; ac_rfl
          omega
        have h1 := sweepR_steps_pos M hspec (q := q_div) (r := 5) (by omega) (by omega)
        simp at h1
        have h2q : 2 * q_div + 2 = m * (2 ^ (x + 1) * 3 ^ y * 5 ^ 0) := by
          have : 2 * (m * (2 ^ x * 3 ^ y * 5 ^ 0)) = m * (2 ^ (x + 1) * 3 ^ y * 5 ^ 0) := by
            rw [Nat.pow_succ 2 x]; ac_rfl
          omega
        rw [← hdiv, h2q] at h1
        exact steps_trans h1 (left_to_Z (.ret1 q') 5 1 _ (x + 1) y rfl)
      | c2 =>
        have hspec : rightSpec M (.main q) = some (5, 3, fun r => if r = 5 then some (3, .ret1 q') else none) := by
          simp [rightSpec, hprog]
        let q_div := m * (2 ^ x * 3 ^ y * 5 ^ 0) - 1
        have hp_pos : 0 < m * (2 ^ x * 3 ^ y * 5 ^ 0) := factor_pos hm0
        have hdiv : v = 5 * q_div + 5 := by
          have : v = 5 * (m * (2 ^ x * 3 ^ y * 5 ^ 0)) := by
            dsimp [v]; simp only [Nat.mul_one]; ac_rfl
          omega
        have h1 := sweepR_steps_pos M hspec (q := q_div) (r := 5) (by omega) (by omega)
        simp at h1
        have h2q : 3 * q_div + 3 = m * (2 ^ x * 3 ^ (y + 1) * 5 ^ 0) := by
          have : 3 * (m * (2 ^ x * 3 ^ y * 5 ^ 0)) = m * (2 ^ x * 3 ^ (y + 1) * 5 ^ 0) := by
            rw [Nat.pow_succ 3 y]; ac_rfl
          omega
        rw [← hdiv, h2q] at h1
        exact steps_trans h1 (left_to_Z (.ret1 q') 5 1 _ x (y + 1) rfl)
    | dec c qp qz =>
      cases c with
      | c1 =>
        have hspec : rightSpec M (.main q) = some (10, 2, fun r =>
            if r = 10 then some (2, .ret2 qp) else if r = 5 then some (1, .ret1 qz) else none) := by
          simp [rightSpec, hprog]
        rcases div_pos_rem hvpos (by decide : 0 < 10) with ⟨q_div, r, hr1, hr10, hdiv⟩
        have hv5 : v % 5 = 0 := (factor_mod5_iff hm5).mpr (by omega)
        have h2 : v = 5 * (m * (2 ^ x * 3 ^ y * 5 ^ 0)) := by
          dsimp [v]; simp only [Nat.mul_one]; ac_rfl
        cases x with
        | zero =>
          have hm2v : v % 2 ≠ 0 := by
            intro h; have := (factor_mod2_iff (m := m) (x := 0) (y := y) (t := 1) hm2).mp h; omega
          have hr5 : r = 5 := by omega
          subst hr5
          have h1 := sweepR_steps_pos M hspec (q := q_div) (r := 5) (by omega) (by omega)
          simp at h1
          have h2q : 2 * q_div + 1 = m * (2 ^ 0 * 3 ^ y * 5 ^ 0) := by omega
          rw [← hdiv, h2q] at h1
          exact steps_trans h1 (left_to_Z (.ret1 qz) 5 1 _ 0 y rfl)
        | succ x' =>
          have hv2 : v % 2 = 0 := (factor_mod2_iff hm2).mpr (by omega)
          have hr10_eq : r = 10 := by omega
          subst hr10_eq
          have h1 := sweepR_steps_pos M hspec (q := q_div) (r := 10) (by omega) (by omega)
          simp at h1
          have h2q : 2 * q_div + 2 = m * (2 ^ (x' + 1) * 3 ^ y * 5 ^ 0) := by omega
          rw [← hdiv, h2q] at h1
          exact steps_trans h1 (left_to_Z (.ret2 qp) 10 1 _ (x' + 1) y rfl)
      | c2 =>
        have hspec : rightSpec M (.main q) = some (15, 3, fun r =>
            if r = 15 then some (3, .ret3 qp) else if r = 5 then some (1, .ret1 qz) else if r = 10 then some (2, .ret1 qz) else none) := by
          simp [rightSpec, hprog]
        rcases div_pos_rem hvpos (by decide : 0 < 15) with ⟨q_div, r, hr1, hr15, hdiv⟩
        have hv5 : v % 5 = 0 := (factor_mod5_iff hm5).mpr (by omega)
        have h2 : v = 5 * (m * (2 ^ x * 3 ^ y * 5 ^ 0)) := by
          dsimp [v]; simp only [Nat.mul_one]; ac_rfl
        cases y with
        | zero =>
          have hm3v : v % 3 ≠ 0 := by
            intro h; have := (factor_mod3_iff (m := m) (x := x) (y := 0) (t := 1) hm3).mp h; omega
          have hr510 : r = 5 ∨ r = 10 := by omega
          have h1 := sweepR_steps_pos M hspec (q := q_div) (r := r) hr1 hr15
          rcases hr510 with rfl | rfl
          · simp at h1
            have h3q : 3 * q_div + 1 = m * (2 ^ x * 3 ^ 0 * 5 ^ 0) := by omega
            rw [← hdiv, h3q] at h1
            exact steps_trans h1 (left_to_Z (.ret1 qz) 5 1 _ x 0 rfl)
          · simp at h1
            have h3q : 3 * q_div + 2 = m * (2 ^ x * 3 ^ 0 * 5 ^ 0) := by omega
            rw [← hdiv, h3q] at h1
            exact steps_trans h1 (left_to_Z (.ret1 qz) 5 1 _ x 0 rfl)
        | succ y' =>
          have hv3 : v % 3 = 0 := (factor_mod3_iff hm3).mpr (by omega)
          have hr15_eq : r = 15 := by omega
          subst hr15_eq
          have h1 := sweepR_steps_pos M hspec (q := q_div) (r := 15) (by omega) (by omega)
          simp at h1
          have h3q : 3 * q_div + 3 = m * (2 ^ x * 3 ^ (y' + 1) * 5 ^ 0) := by omega
          rw [← hdiv, h3q] at h1
          exact steps_trans h1 (left_to_Z (.ret3 qp) 15 1 _ x (y' + 1) rfl)

theorem sim_run {n : Nat} (M : CounterMachine n) :
    ∀ (k : Nat) (cfg cfg' : Config n) (m extra : Nat),
      0 < m → m % 2 ≠ 0 → m % 3 ≠ 0 → m % 5 ≠ 0 →
      runMachine M k cfg = some cfg' →
      Steps (buildSRS M)
        ([.L, .head .R (.main cfg.state)] ++ List.replicate (m * (2 ^ cfg.c1 * 3 ^ cfg.c2 * 5 ^ (2 * k + extra))) .b ++ [.R1, .R2])
        ([.L, .head .R (.main cfg'.state)] ++ List.replicate (m * (2 ^ cfg'.c1 * 3 ^ cfg'.c2 * 5 ^ extra)) .b ++ [.R1, .R2]) := by
  intro k
  induction k with
  | zero =>
    intro cfg cfg' m extra _ _ _ _ hrun
    simp [runMachine] at hrun; cases hrun; simp only [Nat.mul_zero, Nat.zero_add]; exact Steps.refl _
  | succ k ih =>
    intro cfg cfg' m extra hm0 hm2 hm3 hm5 hrun
    simp only [runMachine] at hrun
    cases hs : stepMachine M cfg with
    | none => rw [hs] at hrun; simp at hrun
    | some cfg1 =>
      rw [hs] at hrun
      have hexp : 2 * (k + 1) + extra = (2 * k + extra) + 2 := by omega
      rw [hexp]
      have h1 := sim_step_ge2 M (t' := 2 * k + extra) hm0 hm2 hm3 hm5 hs
      exact steps_trans h1 (ih cfg1 cfg' m extra hm0 hm2 hm3 hm5 hrun)

theorem buildSRS_not_confluent_of_halts {n : Nat} (M : CounterMachine n)
    (hH : Halts M) : ¬ Confluent (buildSRS M ++ commRules Sym.a Sym.b) := by
  rcases hH with ⟨k, cfgH, hrun, hprog⟩
  let n0 := 5 ^ (2 * k + 4)
  let w0 : List (Sym n) := [.L1, .L2, .a] ++ List.replicate n0 .b ++ [.R1, .R2]
  let u : List (Sym n) := [.L, .head .R (.main cfgH.state)] ++
    List.replicate (1 * (2 ^ cfgH.c1 * 3 ^ cfgH.c2 * 5 ^ 2)) .b ++ [.R1, .R2]
  have hu_steps : Steps (buildSRS M) w0 u := by
    have htrig : Step (buildSRS M) w0 ([.L, .head .R .chk] ++ List.replicate n0 .b ++ [.R1, .R2]) := by
      simpa [w0, trig1Rule, List.append_assoc] using
        Step.mk ([] : List (Sym n)) (List.replicate n0 .b ++ [.R1, .R2]) trig1Rule ((mem_buildSRS_iff M _).mpr .trig1)
    have hchk : Steps (buildSRS M) ([.L, .head .R .chk] ++ List.replicate (1 * 5 ^ ((2 * k + 2) + 2)) .b ++ [.R1, .R2])
        ([.L, .head .R (.main M.init)] ++ List.replicate (1 * 5 ^ (2 * k + 2)) .b ++ [.R1, .R2]) :=
      chk_to_init_steps M 1 (2 * k + 2) (by decide) (by decide) (by decide) (by decide)
    have hchk' : Steps (buildSRS M) ([.L, .head .R .chk] ++ List.replicate n0 .b ++ [.R1, .R2])
        ([.L, .head .R (.main M.init)] ++ List.replicate (1 * (2 ^ 0 * 3 ^ 0 * 5 ^ (2 * k + 2))) .b ++ [.R1, .R2]) := by
      simpa [n0] using hchk
    have hsim := sim_run M k ⟨M.init, 0, 0⟩ cfgH 1 2 (by decide) (by decide) (by decide) (by decide) hrun
    exact steps_head htrig (steps_trans hchk' hsim)
  have hz_steps : Steps (buildSRS M ++ commRules Sym.a Sym.b) w0 [.Z] := by
    let w0' : List (Sym n) := [.L1, .L2] ++ List.replicate n0 .b ++ [.a, .R1, .R2]
    have hC : EquivC Sym.a Sym.b w0 w0' := by
      have ha : EquivC (Sym.a : Sym n) .b ([.a] ++ List.replicate n0 .b) (List.replicate n0 .b ++ [.a]) := by
        refine (abEquiv_iff_equivC Sym.a Sym.b (by intro h; cases h) _ _
          (fun z hz => by simp at hz; rcases hz with rfl | ⟨_, rfl⟩; exact Or.inl rfl; exact Or.inr rfl)
          (fun z hz => by simp at hz; rcases hz with ⟨_, rfl⟩ | rfl; exact Or.inr rfl; exact Or.inl rfl)).mp ?_
        refine ⟨fun z hz => by simp at hz; rcases hz with rfl | ⟨_, rfl⟩; exact Or.inl rfl; exact Or.inr rfl,
          fun z hz => by simp at hz; rcases hz with ⟨_, rfl⟩ | rfl; exact Or.inr rfl; exact Or.inl rfl,
          ?_, ?_⟩ <;> simp
      simpa [w0, w0', List.append_assoc] using equivC_append_left [.L1, .L2] (equivC_append_right [.R1, .R2] ha)
    have hT2 : Step (buildSRS M) w0' ([.L1, .L2] ++ List.replicate n0 .b ++ [.Z]) := by
      have hs := Step.mk ([.L1, .L2] ++ List.replicate n0 .b) ([] : List (Sym n)) trig2Rule ((mem_buildSRS_iff M _).mpr .trig2)
      simp only [trig2Rule, List.append_nil] at hs
      exact hs
    have hZ : Steps (buildSRS M) w0' [.Z] :=
      steps_head hT2 (mem_Z_reduces_to_Z M (by simp))
    exact steps_trans (equivC_to_stepsR' hC) (stepsR_to_stepsR' hZ)
  have hu_irr : ∀ w', ¬ Step (buildSRS M ++ commRules Sym.a Sym.b) u w' := by
    intro w' hs
    generalize hu_eq : u = w at hs
    cases hs with
    | mk p s r hr =>
      simp only [List.mem_append] at hr
      rcases hr with hr | hrc
      · rcases (mem_buildSRS_iff M r).mp hr with
          x | x | _ | _ | ⟨p', D, m, endFn, hsp⟩ | ⟨p', D, m, endFn, hsp, ret, hret⟩ | ⟨q', hq'⟩ |
          ⟨p', D, m, endFn, hsp⟩ | ⟨p', D, m, endFn, hsp, ret, hret⟩
        · have hz : (Sym.Z : Sym n) ∈ u := by rw [hu_eq]; simp [sinkLRule]
          simp [u] at hz
        · have hz : (Sym.Z : Sym n) ∈ u := by rw [hu_eq]; simp [sinkRRule]
          simp [u] at hz
        · have hl : (Sym.L1 : Sym n) ∈ u := by rw [hu_eq]; simp [trig1Rule]
          simp [u] at hl
        · have ha : (Sym.a : Sym n) ∈ u := by rw [hu_eq]; simp [trig2Rule]
          simp [u] at ha
        · have hh : (Sym.head .R p' : Sym n) ∈ u := by rw [hu_eq]; simp [bulkRRule]
          simp only [u, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hh
          rcases hh with ((h | h) | h) | (h | h) <;> try cases h
          · simp [rightSpec, hprog] at hsp
          · cases mem_rep h
        · have hh : (Sym.head .R p' : Sym n) ∈ u := by rw [hu_eq]; simp [endRRule]
          simp only [u, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hh
          rcases hh with ((h | h) | h) | (h | h) <;> try cases h
          · simp [rightSpec, hprog] at hsp
          · cases mem_rep h
        · have hcnt_pos : 0 < 1 * (2 ^ cfgH.c1 * 3 ^ cfgH.c2 * 5 ^ 2) := factor_pos (by decide)
          have hrep_ne : ∃ cnt, 1 * (2 ^ cfgH.c1 * 3 ^ cfgH.c2 * 5 ^ 2) = cnt + 1 :=
            ⟨1 * (2 ^ cfgH.c1 * 3 ^ cfgH.c2 * 5 ^ 2) - 1, by omega⟩
          rcases hrep_ne with ⟨cnt, hcnt⟩
          have hu_exp : u = [.L, .head .R (.main cfgH.state)] ++ (.b :: List.replicate cnt .b) ++ [.R1, .R2] := by
            simp only [u, hcnt, List.replicate_succ]
          rw [hu_exp] at hu_eq
          simp only [endRRule, List.replicate_zero] at hu_eq
          cases p with
          | nil => simp at hu_eq
          | cons x xs =>
            simp only [List.cons_append, List.cons.injEq] at hu_eq
            cases xs with
            | nil => simp at hu_eq
            | cons y ys =>
              simp only [List.cons_append, List.cons.injEq] at hu_eq
              have hhmem : (Sym.head .R (.main q') : Sym n) ∈
                  [] ++ Sym.b :: List.replicate cnt Sym.b ++ [Sym.R1, Sym.R2] := by
                rw [hu_eq.2.2]; simp
              simp only [List.nil_append, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hhmem
              rcases hhmem with (h | h) | (h | h)
              · cases h
              · cases mem_rep h
              · cases h
              · cases h
        · have hh : (Sym.head .L p' : Sym n) ∈ u := by rw [hu_eq]; simp [bulkLRule]
          simp [u] at hh
        · have hh : (Sym.head .L p' : Sym n) ∈ u := by rw [hu_eq]; simp [endLRule]
          simp [u] at hh
      · simp only [commRules, List.mem_cons, List.mem_nil_iff, or_false] at hrc
        have ha : (Sym.a : Sym n) ∈ u := by
          rcases hrc with rfl | rfl <;> (rw [hu_eq]; simp)
        simp [u] at ha
  intro hconf
  have hconv : Conv (buildSRS M ++ commRules Sym.a Sym.b) u [.Z] :=
    Conv.trans (Conv.symm (steps_to_conv (stepsR_to_stepsR' hu_steps))) (steps_to_conv hz_steps)
  rcases (confluence_equivalences (buildSRS_strictlyLengthReducing M) Sym.a Sym.b).1.mp hconf u [.Z] hconv with ⟨m, hm1, hm2⟩
  have hm1_eq : m = u := by
    clear hm2
    induction hm1 with
    | refl => rfl
    | tail _ hs ih =>
      subst ih
      exact absurd hs (hu_irr _)
  have hm2_eq : m = [.Z] := by
    clear hm1 hm1_eq
    induction hm2 with
    | refl => rfl
    | tail _ hs ih =>
      exfalso
      subst ih
      generalize hz_eq : ([Sym.Z] : List (Sym n)) = z at hs
      cases hs with
      | mk p s r hr =>
        have hlen := congrArg List.length hz_eq
        simp only [List.length_cons, List.length_nil, List.length_append] at hlen
        have h2 : 2 ≤ r.lhs.length := by
          simp only [List.mem_append, commRules, List.mem_cons, List.mem_nil_iff, or_false] at hr
          rcases hr with hr | (rfl | rfl)
          · rcases (mem_buildSRS_iff M r).mp hr with
              x | x | _ | _ | ⟨_, D, _, _, hsp⟩ | ⟨_, _, _, _, _, _, _⟩ | ⟨_, _⟩ |
              ⟨_, D, _, _, hsp⟩ | ⟨_, _, _, _, _, _, _⟩ <;>
              simp [sinkLRule, sinkRRule, trig1Rule, trig2Rule, bulkRRule, endRRule, bulkLRule, endLRule, List.length_replicate] <;>
              omega
          · simp
          · simp
        omega
  have hu_len : u.length = 1 := by rw [← hm1_eq, hm2_eq]; rfl
  simp only [u, List.length_append, List.length_cons, List.length_nil, List.length_replicate] at hu_len
  omega

theorem stepMachine_some_of_ne_halt {n : Nat} (M : CounterMachine n) (cfg : Config n)
    (hnh : M.prog cfg.state ≠ .halt) : ∃ cfg', stepMachine M cfg = some cfg' := by
  cases hp : M.prog cfg.state with
  | halt => exact absurd hp hnh
  | inc c q' =>
    cases c
    · exact ⟨⟨q', cfg.c1 + 1, cfg.c2⟩, by simp [stepMachine, hp]⟩
    · exact ⟨⟨q', cfg.c1, cfg.c2 + 1⟩, by simp [stepMachine, hp]⟩
  | dec c qp qz =>
    cases c with
    | c1 =>
      by_cases hz : cfg.c1 = 0
      · exact ⟨⟨qz, 0, cfg.c2⟩, by simp [stepMachine, hp, hz]⟩
      · exact ⟨⟨qp, cfg.c1 - 1, cfg.c2⟩, by simp [stepMachine, hp, hz]⟩
    | c2 =>
      by_cases hz : cfg.c2 = 0
      · exact ⟨⟨qz, cfg.c1, 0⟩, by simp [stepMachine, hp, hz]⟩
      · exact ⟨⟨qp, cfg.c1, cfg.c2 - 1⟩, by simp [stepMachine, hp, hz]⟩

theorem buildSRS_reduces_to_Z_of_not_halts {n : Nat} (M : CounterMachine n)
    (hnH : ¬ Halts M) (v : Nat) :
    Steps (buildSRS M) ([.L, .head .R .chk] ++ List.replicate v .b ++ [.R1, .R2]) [.Z] := by
  have hmain : ∀ (qt t : Nat), t ≤ 2 * qt + 1 →
      ∀ (k : Nat) (cfg : Config n) (m : Nat),
        0 < m → m % 2 ≠ 0 → m % 3 ≠ 0 → m % 5 ≠ 0 →
        runMachine M k ⟨M.init, 0, 0⟩ = some cfg →
        Steps (buildSRS M)
          ([.L, .head .R (.main cfg.state)] ++ List.replicate (m * (2 ^ cfg.c1 * 3 ^ cfg.c2 * 5 ^ t)) .b ++ [.R1, .R2])
          [.Z] := by
    intro qt
    induction qt with
    | zero =>
      intro t ht k cfg m hm0 hm2 hm3 hm5 hrun
      have hnh : M.prog cfg.state ≠ .halt := fun h => hnH ⟨k, cfg, hrun, h⟩
      exact sim_step_lt2_to_Z M (by omega) hnh hm0 hm2 hm3 hm5
    | succ qt ih =>
      intro t ht k cfg m hm0 hm2 hm3 hm5 hrun
      have hnh : M.prog cfg.state ≠ .halt := fun h => hnH ⟨k, cfg, hrun, h⟩
      by_cases hlt : t < 2
      · exact sim_step_lt2_to_Z M hlt hnh hm0 hm2 hm3 hm5
      · have ht2 : ∃ t', t = t' + 2 := ⟨t - 2, by omega⟩
        rcases ht2 with ⟨t', rfl⟩
        rcases stepMachine_some_of_ne_halt M cfg hnh with ⟨cfg', hs⟩
        have hrun' : runMachine M (k + 1) ⟨M.init, 0, 0⟩ = some cfg' := by
          rw [runMachine_add, hrun]; simp [runMachine, hs]
        have hstep := sim_step_ge2 M (t' := t') hm0 hm2 hm3 hm5 hs
        exact steps_trans hstep (ih t' (by omega) (k + 1) cfg' m hm0 hm2 hm3 hm5 hrun')
  by_cases hgood : ∃ m t', m % 2 ≠ 0 ∧ m % 3 ≠ 0 ∧ m % 5 ≠ 0 ∧ v = m * 5 ^ (t' + 2)
  · rcases hgood with ⟨m, t', hm2, hm3, hm5, rfl⟩
    have hm0 : 0 < m := by omega
    have h1 := chk_to_init_steps M m t' hm0 hm2 hm3 hm5
    have h2 := hmain (t' / 2 + 1) t' (by omega) 0 ⟨M.init, 0, 0⟩ m hm0 hm2 hm3 hm5 rfl
    simp only [Nat.pow_zero, Nat.one_mul] at h2
    exact steps_trans h1 h2
  · apply chk_bad_to_Z M v
    intro m t' hm2 hm3 hm5 heq
    exact hgood ⟨m, t', hm2, hm3, hm5, heq⟩

/-! ### Part B2: Completeness (`¬ Halts M → Confluent (buildSRS M ++ commRules Sym.a Sym.b)`) and Main Part (1) Equivalence -/

theorem equivC_cancel_left_list {α : Type} [DecidableEq α] (a b : α) (hab : a ≠ b) :
    ∀ (l u v : List α), EquivC a b (l ++ u) (l ++ v) → EquivC a b u v
  | [], _, _, h => h
  | x :: xs, u, v, h => equivC_cancel_left_list a b hab xs u v (equivC_cancel_left a b hab x (xs ++ u) (xs ++ v) h)

theorem equivC_cancel_right_list {α : Type} [DecidableEq α] (a b : α) (hab : a ≠ b)
    (l u v : List α) (h : EquivC a b (u ++ l) (v ++ l)) : EquivC a b u v := by
  have hr := equivC_reverse.mp h
  simp only [List.reverse_append] at hr
  exact equivC_reverse.mpr (equivC_cancel_left_list a b hab l.reverse u.reverse v.reverse hr)

theorem nonABCount_eq_zero_of_allAB {α : Type} [DecidableEq α] {a b : α} {w : List α}
    (hw : AllAB a b w) : nonABCount a b w = 0 := by
  induction w with
  | nil => simp [nonABCount]
  | cons x xs ih =>
    have hx : isAB a b x = true := isAB_true_iff.mpr (hw x (by simp))
    have hxs := ih (fun z hz => hw z (by simp [hz]))
    simp only [nonABCount, List.filter_cons, hx, Bool.not_true] at hxs ⊢
    exact hxs

theorem equivC_block_between {α : Type} [DecidableEq α] (a b : α) (hab : a ≠ b)
    {pre1 pre2 blk1 blk2 suf1 suf2 : List α} {c1 d1 c2 d2 : α}
    (hc1 : isAB a b c1 = false) (hd1 : isAB a b d1 = false)
    (hc2 : isAB a b c2 = false) (hd2 : isAB a b d2 = false)
    (hblk1 : AllAB a b blk1) (hblk2 : AllAB a b blk2)
    (hcnt : nonABCount a b pre1 = nonABCount a b pre2)
    (hC : EquivC a b (pre1 ++ c1 :: (blk1 ++ d1 :: suf1)) (pre2 ++ c2 :: (blk2 ++ d2 :: suf2))) :
    EquivC a b blk1 blk2 := by
  have h1 := (equivC_split_at_nonAB a b hab hc1 hc2 hcnt hC).2.2
  have hblk_cnt : nonABCount a b blk1 = nonABCount a b blk2 := by
    rw [nonABCount_eq_zero_of_allAB hblk1, nonABCount_eq_zero_of_allAB hblk2]
  exact (equivC_split_at_nonAB a b hab hd1 hd2 hblk_cnt h1).1

def nonABFilter {α : Type} [DecidableEq α] (a b : α) (w : List α) : List α :=
  w.filter (fun x => !isAB a b x)

theorem nonABFilter_append {α : Type} [DecidableEq α] (a b : α) (u v : List α) :
    nonABFilter a b (u ++ v) = nonABFilter a b u ++ nonABFilter a b v := by
  simp [nonABFilter, List.filter_append]

theorem nonABFilter_length {α : Type} [DecidableEq α] (a b : α) (w : List α) :
    (nonABFilter a b w).length = nonABCount a b w := rfl

theorem equivC_nonABFilter {α : Type} [DecidableEq α] (a b : α) {u v : List α}
    (h : EquivC a b u v) : nonABFilter a b u = nonABFilter a b v := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    rw [ih]
    cases hs with
    | mk p s r hr =>
      simp only [nonABFilter, List.filter_append]
      congr 1; congr 1
      simp only [commRules, List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl <;> simp [isAB]

theorem getElem?_append_eq_left {β : Type} (u v : List β) (i : Nat) (hi : i < u.length) :
    (u ++ v)[i]? = u[i]? := by
  induction u generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih i' (by simp at hi; omega)

theorem getElem?_append_eq_right {β : Type} (u v : List β) (i : Nat) (hle : u.length ≤ i) :
    (u ++ v)[i]? = v[i - u.length]? := by
  induction u generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp at hle
    | succ i' =>
      have h1 : xs.length ≤ i' := by simp at hle; omega
      simpa [List.cons_append, Nat.succ_sub_succ_eq_sub] using ih i' h1

theorem mem_of_getElem?_eq_some {β : Type} :
    ∀ {l : List β} {i : Nat} {x : β}, l[i]? = some x → x ∈ l
  | [], _, _, h => by simp at h
  | y :: ys, 0, x, h => by simp at h; subst h; exact List.mem_cons.mpr (Or.inl rfl)
  | y :: ys, i + 1, x, h => by
    simp only [List.getElem?_cons_succ] at h
    exact List.mem_cons.mpr (Or.inr (mem_of_getElem?_eq_some h))

theorem exists_getElem?_of_lt {β : Type} :
    ∀ {l : List β} {i : Nat}, i < l.length → ∃ x, l[i]? = some x := by
  intro l
  induction l with
  | nil => intro _ h; simp at h
  | cons y ys ih =>
    intro i h
    cases i with
    | zero => exact ⟨y, rfl⟩
    | succ i' => exact ih (by simp only [List.length_cons] at h; omega)

theorem nonABFilter_get?_append {α : Type} [DecidableEq α] (a b : α)
    {p1 m1 s1 p2 m2 s2 : List α}
    (hEq : nonABFilter a b (p1 ++ m1 ++ s1) = nonABFilter a b (p2 ++ m2 ++ s2))
    (idx : Nat)
    (h1a : nonABCount a b p1 ≤ idx) (h1b : idx < nonABCount a b p1 + nonABCount a b m1)
    (h2a : nonABCount a b p2 ≤ idx) (h2b : idx < nonABCount a b p2 + nonABCount a b m2) :
    (nonABFilter a b m1)[idx - nonABCount a b p1]? =
    (nonABFilter a b m2)[idx - nonABCount a b p2]? := by
  have hl1 : (nonABFilter a b p1).length ≤ idx := by rw [nonABFilter_length]; exact h1a
  have hm1 : idx - (nonABFilter a b p1).length < (nonABFilter a b m1).length := by
    rw [nonABFilter_length, nonABFilter_length]; omega
  have hl2 : (nonABFilter a b p2).length ≤ idx := by rw [nonABFilter_length]; exact h2a
  have hm2 : idx - (nonABFilter a b p2).length < (nonABFilter a b m2).length := by
    rw [nonABFilter_length, nonABFilter_length]; omega
  have heq1 : (nonABFilter a b (p1 ++ m1 ++ s1))[idx]? =
      (nonABFilter a b m1)[idx - nonABCount a b p1]? := by
    simp only [nonABFilter_append, List.append_assoc]
    rw [getElem?_append_eq_right (nonABFilter a b p1) _ idx hl1]
    exact getElem?_append_eq_left (nonABFilter a b m1) (nonABFilter a b s1) _ hm1
  have heq2 : (nonABFilter a b (p2 ++ m2 ++ s2))[idx]? =
      (nonABFilter a b m2)[idx - nonABCount a b p2]? := by
    simp only [nonABFilter_append, List.append_assoc]
    rw [getElem?_append_eq_right (nonABFilter a b p2) _ idx hl2]
    exact getElem?_append_eq_left (nonABFilter a b m2) (nonABFilter a b s2) _ hm2
  rw [← heq1, ← heq2, hEq]

theorem allAB_eq_replicate_b_of_count_a_zero {n : Nat} {w : List (Sym n)}
    (hw : AllAB Sym.a Sym.b w) (ha0 : w.count Sym.a = 0) :
    w = List.replicate w.length Sym.b := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    have hx := hw x (by simp)
    rcases hx with rfl | rfl
    · simp at ha0
    · have hxs : xs.count Sym.a = 0 := by simp at ha0; exact ha0
      have ih' := ih (fun z hz => hw z (by simp [hz])) hxs
      rw [List.length_cons, List.replicate_succ]
      exact congrArg (Sym.b :: ·) ih'

theorem joinable_of_sep_lt {n : Nat} (M : CounterMachine n)
    {p1 s1 p2 s2 : List (Sym n)} {r1 r2 : Rule (Sym n)}
    (hr1 : r1 ∈ buildSRS M) (hr2 : r2 ∈ buildSRS M)
    (hC : EquivC Sym.a Sym.b (p1 ++ r1.lhs ++ s1) (p2 ++ r2.lhs ++ s2))
    (hlt : nonABCount Sym.a Sym.b p1 + nonABCount Sym.a Sym.b r1.lhs < nonABCount Sym.a Sym.b p2) :
    Joinable (buildSRS M ++ commRules Sym.a Sym.b) (p1 ++ r1.rhs ++ s1) (p2 ++ r2.rhs ++ s2) := by
  have hab : (Sym.a : Sym n) ≠ .b := fun h => by cases h
  let k := nonABCount Sym.a Sym.b p1 + nonABCount Sym.a Sym.b r1.lhs
  have hk_lt : k < nonABCount Sym.a Sym.b (p1 ++ r1.lhs ++ s1) := by
    have htot := equivC_nonABCount Sym.a Sym.b hab hC
    rw [htot]
    simp only [nonABCount_append]
    omega
  rcases split_nth_nonAB k (p1 ++ r1.lhs ++ s1) hk_lt with ⟨pre1, c1, suf1, hcnt1, hc1, heq1⟩
  rcases split_nth_nonAB k p2 hlt with ⟨pre2, c2, suf2, hcnt2, hc2, heq2⟩
  have hC_sep : EquivC Sym.a Sym.b (pre1 ++ c1 :: suf1) (pre2 ++ c2 :: (suf2 ++ r2.lhs ++ s2)) := by
    have h1' : p1 ++ r1.lhs ++ s1 = pre1 ++ c1 :: suf1 := by simpa [List.append_assoc] using heq1
    have h2' : p2 ++ r2.lhs ++ s2 = pre2 ++ c2 :: (suf2 ++ r2.lhs ++ s2) := by
      rw [heq2]; simp [List.append_assoc]
    rw [← h1', ← h2']; exact hC
  rcases equivC_split_at_nonAB Sym.a Sym.b hab hc1 hc2 (by omega) hC_sep with ⟨hpreC, rfl, hsufC⟩
  rcases list_append_eq_cases (p1 ++ r1.lhs) s1 pre1 (c1 :: suf1) (by simpa [List.append_assoc] using heq1) with
    ⟨rem1, hpre1_eq, hs1_eq⟩ | ⟨rem1, hp1_eq, hcsuf⟩
  · refine ⟨(p1 ++ r1.rhs ++ rem1) ++ [c1] ++ (suf2 ++ r2.rhs ++ s2), ?_, ?_⟩
    · have hU : p1 ++ r1.rhs ++ s1 = (p1 ++ r1.rhs ++ rem1) ++ [c1] ++ suf1 := by
        rw [hs1_eq]; simp [List.append_assoc]
      rw [hU]
      exact steps_trans
        (equivC_to_stepsR' (equivC_append_left ((p1 ++ r1.rhs ++ rem1) ++ [c1]) hsufC))
        (stepsR_to_stepsR' (Steps.tail (Steps.refl _) (by
          simpa [List.append_assoc] using Step.mk (p1 ++ r1.rhs ++ rem1 ++ [c1] ++ suf2) s2 r2 hr2)))
    · have hV : p2 ++ r2.rhs ++ s2 = pre2 ++ [c1] ++ (suf2 ++ r2.rhs ++ s2) := by
        rw [heq2]; simp [List.append_assoc]
      have hpC' : EquivC Sym.a Sym.b pre2 (p1 ++ r1.lhs ++ rem1) := by
        simpa [hpre1_eq, List.append_assoc] using equivC_symm hpreC
      rw [hV]
      exact steps_trans
        (equivC_to_stepsR' (by simpa [List.append_assoc] using equivC_append_right ([c1] ++ (suf2 ++ r2.rhs ++ s2)) hpC'))
        (stepsR_to_stepsR' (Steps.tail (Steps.refl _) (by
          simpa [List.append_assoc] using Step.mk p1 (rem1 ++ [c1] ++ (suf2 ++ r2.rhs ++ s2)) r1 hr1)))
  · cases rem1 with
    | nil =>
      simp only [List.append_nil, List.nil_append] at hp1_eq hcsuf
      refine ⟨(p1 ++ r1.rhs) ++ [c1] ++ (suf2 ++ r2.rhs ++ s2), ?_, ?_⟩
      · rw [← hcsuf]
        simpa [List.append_assoc] using steps_trans
          (equivC_to_stepsR' (equivC_append_left ((p1 ++ r1.rhs) ++ [c1]) hsufC))
          (stepsR_to_stepsR' (Steps.tail (Steps.refl _) (by
            simpa [List.append_assoc] using Step.mk (p1 ++ r1.rhs ++ [c1] ++ suf2) s2 r2 hr2)))
      · have hV : p2 ++ r2.rhs ++ s2 = pre2 ++ [c1] ++ (suf2 ++ r2.rhs ++ s2) := by
          rw [heq2]; simp [List.append_assoc]
        have hpC' : EquivC Sym.a Sym.b pre2 (p1 ++ r1.lhs) := by
          simpa [hp1_eq, List.append_assoc] using equivC_symm hpreC
        rw [hV]
        exact steps_trans
          (equivC_to_stepsR' (by simpa [List.append_assoc] using equivC_append_right ([c1] ++ (suf2 ++ r2.rhs ++ s2)) hpC'))
          (stepsR_to_stepsR' (Steps.tail (Steps.refl _) (by
            simpa [List.append_assoc] using Step.mk p1 ([c1] ++ (suf2 ++ r2.rhs ++ s2)) r1 hr1)))
    | cons z zs =>
      simp only [List.cons_append, List.cons.injEq] at hcsuf
      rcases hcsuf with ⟨rfl, _⟩
      have hk' : nonABCount Sym.a Sym.b (p1 ++ r1.lhs) = k + nonABCount Sym.a Sym.b (c1 :: zs) := by
        rw [hp1_eq, nonABCount_append, hcnt1]
      have hc1_cnt : 0 < nonABCount Sym.a Sym.b (c1 :: zs) := by simp [nonABCount, hc1]
      simp only [nonABCount_append] at hk'
      omega

theorem nonSink_split_right {n : Nat} {M : CounterMachine n} {r : Rule (Sym n)}
    (hr : InBuildSRS M r) (hnz : ¬ isSinkRule r) :
    ∃ rpre c1 trail1, isAB Sym.a Sym.b c1 = false ∧ AllAB Sym.a Sym.b trail1 ∧
      r.lhs = rpre ++ [c1] ++ trail1 ∧
      (trail1.count Sym.a = 0 ∨ (r = trig1Rule ∧ rpre = [.L1] ∧ c1 = .L2 ∧ trail1 = [.a])) := by
  cases hr with
  | sinkL _ => exact absurd (by simp [isSinkRule, sinkLRule]) hnz
  | sinkR _ => exact absurd (by simp [isSinkRule, sinkRRule]) hnz
  | trig1 =>
    refine ⟨[.L1], .L2, [.a], by simp [isAB], fun z hz => by simp at hz; exact Or.inl hz,
      by simp [trig1Rule], Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
  | trig2 =>
    refine ⟨[.a, .R1], .R2, [], by simp [isAB], fun _ hz => by simp at hz,
      by simp [trig2Rule], Or.inl (by simp)⟩
  | bulkR p D m _ h =>
    refine ⟨[], .head .R p, List.replicate (D + 1) .b, by simp [isAB],
      fun z hz => Or.inr (mem_rep hz), by simp [bulkRRule], Or.inl ?_⟩
    simp [List.count_replicate]
  | endR p D m endFn _ ret _ =>
    refine ⟨[.head .R p] ++ List.replicate ret .b ++ [.R1], .R2, [], by simp [isAB],
      fun _ hz => by simp at hz, by simp [endRRule, List.append_assoc], Or.inl (by simp)⟩
  | haltEndR q _ =>
    refine ⟨[.head .R (.main q), .R1], .R2, [], by simp [isAB],
      fun _ hz => by simp at hz, by simp [endRRule], Or.inl (by simp)⟩
  | bulkL p D m _ h =>
    refine ⟨List.replicate (D + 1) .c, .head .L p, [], by simp [isAB],
      fun _ hz => by simp at hz, by simp [bulkLRule], Or.inl (by simp)⟩
  | endL p D m endFn _ ret _ =>
    refine ⟨[.L] ++ List.replicate ret .c, .head .L p, [], by simp [isAB],
      fun _ hz => by simp at hz, by simp [endLRule], Or.inl (by simp)⟩

theorem nonSink_split_left {n : Nat} {M : CounterMachine n} {r : Rule (Sym n)}
    (hr : InBuildSRS M r) (hnz : ¬ isSinkRule r) :
    ∃ lead2 c2 rsuf, AllAB Sym.a Sym.b lead2 ∧ isAB Sym.a Sym.b c2 = false ∧
      r.lhs = lead2 ++ [c2] ++ rsuf ∧
      (lead2 = [] ∨ (r = trig2Rule ∧ lead2 = [.a] ∧ c2 = .R1 ∧ rsuf = [.R2])) := by
  cases hr with
  | sinkL _ => exact absurd (by simp [isSinkRule, sinkLRule]) hnz
  | sinkR _ => exact absurd (by simp [isSinkRule, sinkRRule]) hnz
  | trig1 =>
    refine ⟨[], .L1, [.L2, .a], fun _ hz => by simp at hz, by simp [isAB],
      by simp [trig1Rule], Or.inl rfl⟩
  | trig2 =>
    refine ⟨[.a], .R1, [.R2], fun z hz => by simp at hz; exact Or.inl hz, by simp [isAB],
      by simp [trig2Rule], Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
  | bulkR p D m _ h =>
    refine ⟨[], .head .R p, List.replicate (D + 1) .b, fun _ hz => by simp at hz,
      by simp [isAB], by simp [bulkRRule], Or.inl rfl⟩
  | endR p D m endFn _ ret _ =>
    refine ⟨[], .head .R p, List.replicate ret .b ++ [.R1, .R2], fun _ hz => by simp at hz,
      by simp [isAB], by simp [endRRule], Or.inl rfl⟩
  | haltEndR q _ =>
    refine ⟨[], .head .R (.main q), [.R1, .R2], fun _ hz => by simp at hz,
      by simp [isAB], by simp [endRRule], Or.inl rfl⟩
  | bulkL p D m _ h =>
    have hD := leftSpec_D_pos h
    cases D with
    | zero => omega
    | succ D' =>
      refine ⟨[], .c, List.replicate (D' + 1) .c ++ [.head .L p], fun _ hz => by simp at hz,
        by simp [isAB], by simp [bulkLRule, List.replicate_succ], Or.inl rfl⟩
  | endL p D m endFn _ ret _ =>
    refine ⟨[], .L, List.replicate ret .c ++ [.head .L p], fun _ hz => by simp at hz,
      by simp [isAB], by simp [endLRule], Or.inl rfl⟩

theorem joinable_of_sep_adj {n : Nat} (M : CounterMachine n) (hnH : ¬ Halts M)
    {p1 s1 p2 s2 : List (Sym n)} {r1 r2 : Rule (Sym n)}
    (hr1 : InBuildSRS M r1) (hr2 : InBuildSRS M r2)
    (hnz1 : ¬ isSinkRule r1) (hnz2 : ¬ isSinkRule r2)
    (hC : EquivC Sym.a Sym.b (p1 ++ r1.lhs ++ s1) (p2 ++ r2.lhs ++ s2))
    (hadj : nonABCount Sym.a Sym.b p1 + nonABCount Sym.a Sym.b r1.lhs = nonABCount Sym.a Sym.b p2) :
    Joinable (buildSRS M ++ commRules Sym.a Sym.b) (p1 ++ r1.rhs ++ s1) (p2 ++ r2.rhs ++ s2) := by
  have hab : (Sym.a : Sym n) ≠ .b := fun h => by cases h
  have hr1_mem := (mem_buildSRS_iff M r1).mpr hr1
  have hr2_mem := (mem_buildSRS_iff M r2).mpr hr2
  have hr2_nab : 0 < nonABCount Sym.a Sym.b r2.lhs := by
    apply Classical.byContradiction
    intro hle
    exact buildSRS_anchored M r2 hr2_mem (allAB_of_nonABCount_zero (Nat.eq_zero_of_not_pos hle))
  have hs1_pos : 0 < nonABCount Sym.a Sym.b s1 := by
    have htot := equivC_nonABCount Sym.a Sym.b hab hC
    simp only [nonABCount_append] at htot
    omega
  rcases split_first_nonAB hs1_pos with ⟨s1_ab, c1', s1_rest, hs1_ab, hc1', hs1_eq⟩
  rcases nonSink_split_right hr1 hnz1 with ⟨r1_pre, c1, trail1, hc1, htrail1, hr1_eq, htrail1_a⟩
  rcases nonSink_split_left hr2 hnz2 with ⟨lead2, c2, r2_suf, hlead2, hc2, hr2_eq, hlead2_spec⟩
  have hp2_pos : 0 < nonABCount Sym.a Sym.b p2 := by
    have hr1_nab : 0 < nonABCount Sym.a Sym.b r1.lhs := by
      apply Classical.byContradiction
      intro hle
      exact buildSRS_anchored M r1 hr1_mem (allAB_of_nonABCount_zero (Nat.eq_zero_of_not_pos hle))
    omega
  rcases split_last_nonAB hp2_pos with ⟨p2_rest, c2', p2_ab, hc2', hp2_ab, hp2_eq⟩
  have hP1_cnt : nonABCount Sym.a Sym.b (p1 ++ r1_pre) = nonABCount Sym.a Sym.b p2_rest := by
    have hc1_cnt : nonABCount Sym.a Sym.b [c1] = 1 := by simp [nonABCount, hc1]
    have hc2'_cnt : nonABCount Sym.a Sym.b [c2'] = 1 := by simp [nonABCount, hc2']
    have h1 : nonABCount Sym.a Sym.b p1 + nonABCount Sym.a Sym.b r1.lhs =
        nonABCount Sym.a Sym.b (p1 ++ r1_pre) + 1 := by
      rw [hr1_eq]; simp only [nonABCount_append, hc1_cnt, nonABCount_eq_zero_of_allAB htrail1]; omega
    have h2 : nonABCount Sym.a Sym.b p2 = nonABCount Sym.a Sym.b p2_rest + 1 := by
      rw [hp2_eq]; simp only [nonABCount_append, hc2'_cnt, nonABCount_eq_zero_of_allAB hp2_ab]
    omega
  have hC1 : EquivC Sym.a Sym.b ((p1 ++ r1_pre) ++ c1 :: (trail1 ++ s1_ab ++ c1' :: s1_rest))
      (p2_rest ++ c2' :: (p2_ab ++ lead2 ++ c2 :: (r2_suf ++ s2))) := by
    have hl : p1 ++ r1.lhs ++ s1 = (p1 ++ r1_pre) ++ c1 :: (trail1 ++ s1_ab ++ c1' :: s1_rest) := by
      rw [hr1_eq, hs1_eq]; simp [List.append_assoc]
    have hr' : p2 ++ r2.lhs ++ s2 = p2_rest ++ c2' :: (p2_ab ++ lead2 ++ c2 :: (r2_suf ++ s2)) := by
      rw [hp2_eq, hr2_eq]; simp [List.append_assoc]
    rw [← hl, ← hr']; exact hC
  rcases equivC_split_at_nonAB Sym.a Sym.b hab hc1 hc2' hP1_cnt hC1 with ⟨hP, rfl, hRest⟩
  have hMid_all1 : AllAB Sym.a Sym.b (trail1 ++ s1_ab) := fun z hz => by
    rw [List.mem_append] at hz; rcases hz with hz | hz; exact htrail1 z hz; exact hs1_ab z hz
  have hMid_all2 : AllAB Sym.a Sym.b (p2_ab ++ lead2) := fun z hz => by
    rw [List.mem_append] at hz; rcases hz with hz | hz; exact hp2_ab z hz; exact hlead2 z hz
  have hMid_cnt : nonABCount Sym.a Sym.b (trail1 ++ s1_ab) = nonABCount Sym.a Sym.b (p2_ab ++ lead2) := by
    rw [nonABCount_eq_zero_of_allAB hMid_all1, nonABCount_eq_zero_of_allAB hMid_all2]
  rcases equivC_split_at_nonAB Sym.a Sym.b hab hc1' hc2 hMid_cnt hRest with ⟨hBlk, rfl, hS⟩
  by_cases hfit : lead2.count Sym.a ≤ s1_ab.count Sym.a ∧ lead2.count Sym.b ≤ s1_ab.count Sym.b
  · rcases ab_split_of_counts_le Sym.a Sym.b hab lead2 s1_ab hlead2 hs1_ab hfit.1 hfit.2 with
      ⟨rem, _, _, hs1_split⟩
    have hBlk' : EquivC Sym.a Sym.b ((trail1 ++ rem) ++ lead2) (p2_ab ++ lead2) := by
      have h1 : EquivC Sym.a Sym.b (trail1 ++ s1_ab) ((trail1 ++ rem) ++ lead2) := by
        simpa [List.append_assoc] using equivC_append_left trail1 hs1_split
      exact equivC_trans (equivC_symm h1) hBlk
    have hRem : EquivC Sym.a Sym.b (trail1 ++ rem) p2_ab :=
      equivC_cancel_right_list Sym.a Sym.b hab lead2 (trail1 ++ rem) p2_ab hBlk'
    let target := p1 ++ r1.rhs ++ rem ++ r2.rhs ++ s2
    refine ⟨target, ?_, ?_⟩
    · have hU_C : EquivC Sym.a Sym.b (p1 ++ r1.rhs ++ s1) ((p1 ++ r1.rhs ++ rem) ++ r2.lhs ++ s2) := by
        have h1 : p1 ++ r1.rhs ++ s1 = (p1 ++ r1.rhs) ++ s1_ab ++ [c1'] ++ s1_rest := by
          rw [hs1_eq]; simp [List.append_assoc]
        have h2 : (p1 ++ r1.rhs ++ rem) ++ r2.lhs ++ s2 =
            (p1 ++ r1.rhs) ++ (rem ++ lead2) ++ [c1'] ++ (r2_suf ++ s2) := by
          rw [hr2_eq]; simp [List.append_assoc]
        rw [h1, h2]
        simpa [List.append_assoc] using equivC_append (equivC_append_left (p1 ++ r1.rhs) hs1_split)
          (equivC_append_left [c1'] hS)
      exact steps_trans (equivC_to_stepsR' hU_C) (stepsR_to_stepsR' (Steps.tail (Steps.refl _) (by
        simpa [target, List.append_assoc] using Step.mk (p1 ++ r1.rhs ++ rem) s2 r2 hr2_mem)))
    · have hV_C : EquivC Sym.a Sym.b (p2 ++ r2.rhs ++ s2) (p1 ++ r1.lhs ++ (rem ++ r2.rhs ++ s2)) := by
        have h1 : p2 ++ r2.rhs ++ s2 = (p2_rest ++ [c1] ++ p2_ab) ++ (r2.rhs ++ s2) := by
          rw [hp2_eq]; simp [List.append_assoc]
        have h2 : p1 ++ r1.lhs ++ (rem ++ r2.rhs ++ s2) =
            ((p1 ++ r1_pre) ++ [c1] ++ (trail1 ++ rem)) ++ (r2.rhs ++ s2) := by
          rw [hr1_eq]; simp [List.append_assoc]
        rw [h1, h2]
        exact equivC_append_right (r2.rhs ++ s2)
          (equivC_append (equivC_append_right [c1] (equivC_symm hP)) (equivC_symm hRem))
      exact steps_trans (equivC_to_stepsR' hV_C) (stepsR_to_stepsR' (Steps.tail (Steps.refl _) (by
        simpa [target, List.append_assoc] using Step.mk p1 (rem ++ r2.rhs ++ s2) r1 hr1_mem)))
  · rcases hlead2_spec with rfl | ⟨rfl, rfl, hceq, rfl⟩
    · exfalso; apply hfit; simp
    · have hs1_a0 : s1_ab.count Sym.a = 0 := by
        have : ¬ (1 ≤ s1_ab.count Sym.a ∧ 0 ≤ s1_ab.count Sym.b) := by simpa using hfit
        omega
      have ha_cnt := (equivC_count_ab Sym.a Sym.b hBlk).1
      simp [hs1_a0] at ha_cnt
      have htr_a : trail1.count Sym.a ≠ 0 := by omega
      rcases htrail1_a with h0 | ⟨rfl, rfl, hceq1, rfl⟩
      · exact absurd h0 htr_a
      · have hs1_ab_rep : s1_ab = List.replicate s1_ab.length Sym.b :=
          allAB_eq_replicate_b_of_count_a_zero hs1_ab hs1_a0
        have hr2_pos_s : 0 < nonABCount Sym.a Sym.b s1_rest := by
          rw [equivC_nonABCount Sym.a Sym.b hab hS]
          simp only [nonABCount_append]
          have hR2 : nonABCount (Sym.a : Sym n) .b [.R2] = 1 := by simp [nonABCount, isAB]
          omega
        rcases split_first_nonAB hr2_pos_s with ⟨mid_ab, d, s1_tail, hmid_ab, hd, hs1_rest_eq⟩
        have hS' : EquivC Sym.a Sym.b (mid_ab ++ d :: s1_tail) ([] ++ Sym.R2 :: s2) := by
          simpa [hs1_rest_eq] using hS
        have hmid_cnt : nonABCount Sym.a Sym.b mid_ab = nonABCount Sym.a Sym.b ([] : List (Sym n)) := by
          rw [nonABCount_eq_zero_of_allAB hmid_ab]; rfl
        rcases equivC_split_at_nonAB Sym.a Sym.b hab hd (by simp [isAB]) hmid_cnt hS' with ⟨hmid_C, rfl, _⟩
        have hmid_nil : mid_ab = [] := List.eq_nil_of_length_eq_zero (equivC_length hmid_C)
        subst hmid_nil
        have hu_eq : p1 ++ trig1Rule.rhs ++ s1 =
            p1 ++ ([.L, .head .R .chk] ++ List.replicate s1_ab.length .b ++ [.R1, .R2]) ++ s1_tail := by
          rw [hs1_eq, hs1_rest_eq, hs1_ab_rep, hceq]
          simp [trig1Rule, List.append_assoc]
        have huZ : Steps (buildSRS M) (p1 ++ trig1Rule.rhs ++ s1) (p1 ++ [.Z] ++ s1_tail) := by
          rw [hu_eq]
          exact steps_append (steps_append_left p1 (buildSRS_reduces_to_Z_of_not_halts M hnH s1_ab.length))
            (Steps.refl s1_tail)
        have huZ' : Steps (buildSRS M) (p1 ++ trig1Rule.rhs ++ s1) [.Z] :=
          steps_trans huZ (mem_Z_reduces_to_Z M (by simp))
        have hvZ : Steps (buildSRS M) (p2 ++ trig2Rule.rhs ++ s2) [.Z] :=
          mem_Z_reduces_to_Z M (by simp [trig2Rule])
        exact ⟨[.Z], stepsR_to_stepsR' huZ', stepsR_to_stepsR' hvZ⟩

def symGroup {n : Nat} : Sym n → Nat
  | .L1 => 1
  | .L2 => 1
  | .c => 2
  | .L => 2
  | .head .L _ => 2
  | .R1 => 3
  | .R2 => 3
  | .head .R _ => 3
  | _ => 0

def ruleGroup {n : Nat} (r : Rule (Sym n)) : Nat :=
  match r.lhs with
  | .L1 :: _ => 1
  | .c :: _ => 2
  | .L :: _ => 2
  | .a :: _ => 3
  | .head .R _ :: _ => 3
  | _ => 0

theorem nonABFilter_rep_b {n : Nat} (k : Nat) :
    nonABFilter (Sym.a : Sym n) .b (List.replicate k .b) = [] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [nonABFilter, List.replicate_succ, List.filter_cons]
    have hb : (!isAB (Sym.a : Sym n) .b .b) = false := rfl
    rw [hb]
    exact ih

theorem nonABFilter_rep_c {n : Nat} (k : Nat) :
    nonABFilter (Sym.a : Sym n) .b (List.replicate k .c) = List.replicate k .c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [nonABFilter, List.replicate_succ, List.filter_cons]
    have hc : (!isAB (Sym.a : Sym n) .b .c) = true := rfl
    rw [hc]
    exact congrArg (Sym.c :: ·) ih

theorem nonSink_filter_spec {n : Nat} {M : CounterMachine n} {r : Rule (Sym n)}
    (hr : InBuildSRS M r) (hnz : ¬ isSinkRule r) :
    ∀ x ∈ nonABFilter Sym.a Sym.b r.lhs, symGroup x = ruleGroup r := by
  cases hr with
  | sinkL _ => exact absurd (by simp [isSinkRule, sinkLRule]) hnz
  | sinkR _ => exact absurd (by simp [isSinkRule, sinkRRule]) hnz
  | trig1 =>
    intro x hx; simp [trig1Rule, nonABFilter, isAB] at hx
    rcases hx with rfl | rfl <;> rfl
  | trig2 =>
    intro x hx; simp [trig2Rule, nonABFilter, isAB] at hx
    rcases hx with rfl | rfl <;> rfl
  | bulkR p D m _ _ =>
    intro x hx
    simp only [bulkRRule, nonABFilter_append, nonABFilter_rep_b] at hx
    simp [nonABFilter, isAB] at hx
    subst hx; rfl
  | endR p D m endFn _ ret _ =>
    intro x hx
    simp only [endRRule, nonABFilter_append, nonABFilter_rep_b] at hx
    simp [nonABFilter, isAB] at hx
    rcases hx with rfl | (rfl | rfl) <;> simp [symGroup, ruleGroup, endRRule]
  | haltEndR q _ =>
    intro x hx
    simp [endRRule, nonABFilter, isAB] at hx
    rcases hx with rfl | (rfl | rfl) <;> simp [symGroup, ruleGroup, endRRule]
  | bulkL p D m _ h =>
    have hD := leftSpec_D_pos h
    cases D with
    | zero => omega
    | succ D' =>
      intro x hx
      simp only [bulkLRule, nonABFilter_append, nonABFilter_rep_c, List.mem_append] at hx
      rcases hx with hx | hx
      · rw [mem_rep hx]; rfl
      · simp [nonABFilter, isAB] at hx; subst hx; rfl
  | endL p D m endFn _ ret _ =>
    intro x hx
    simp only [endLRule, nonABFilter_append, nonABFilter_rep_c] at hx
    have hL : nonABFilter (Sym.a : Sym n) .b [.L] = [.L] := by simp [nonABFilter, isAB]
    have hhead : nonABFilter (Sym.a : Sym n) .b [.head .L p] = [.head .L p] := by simp [nonABFilter, isAB]
    rw [hL, hhead] at hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with (rfl | h) | rfl
    · rfl
    · rw [mem_rep h]; rfl
    · rfl

theorem overlap_same_rule {n : Nat} (M : CounterMachine n)
    {p1 s1 p2 s2 : List (Sym n)} {r1 r2 : Rule (Sym n)}
    (hr1 : InBuildSRS M r1) (hr2 : InBuildSRS M r2)
    (hnz1 : ¬ isSinkRule r1) (hnz2 : ¬ isSinkRule r2)
    (hC : EquivC Sym.a Sym.b (p1 ++ r1.lhs ++ s1) (p2 ++ r2.lhs ++ s2))
    (hov1 : nonABCount Sym.a Sym.b p1 < nonABCount Sym.a Sym.b p2 + nonABCount Sym.a Sym.b r2.lhs)
    (hov2 : nonABCount Sym.a Sym.b p2 < nonABCount Sym.a Sym.b p1 + nonABCount Sym.a Sym.b r1.lhs) :
    r1 = r2 ∧ nonABCount Sym.a Sym.b p1 = nonABCount Sym.a Sym.b p2 := by
  have hab : (Sym.a : Sym n) ≠ .b := fun h => by cases h
  have hF := equivC_nonABFilter Sym.a Sym.b hC
  let i1 := nonABCount Sym.a Sym.b p1
  let i2 := nonABCount Sym.a Sym.b p2
  let k1 := nonABCount Sym.a Sym.b r1.lhs
  let k2 := nonABCount Sym.a Sym.b r2.lhs
  let idx := max i1 i2
  have hk1_pos : 0 < k1 := by
    apply Classical.byContradiction; intro hle
    exact buildSRS_anchored M r1 ((mem_buildSRS_iff M r1).mpr hr1) (allAB_of_nonABCount_zero (Nat.eq_zero_of_not_pos hle))
  have hk2_pos : 0 < k2 := by
    apply Classical.byContradiction; intro hle
    exact buildSRS_anchored M r2 ((mem_buildSRS_iff M r2).mpr hr2) (allAB_of_nonABCount_zero (Nat.eq_zero_of_not_pos hle))
  have h1a : i1 ≤ idx := Nat.le_max_left _ _
  have h2a : i2 ≤ idx := Nat.le_max_right _ _
  have h1b : idx < i1 + k1 := by dsimp only [idx, i1, i2, k1, k2] at *; omega
  have h2b : idx < i2 + k2 := by dsimp only [idx, i1, i2, k1, k2] at *; omega
  have hmid := nonABFilter_get?_append Sym.a Sym.b hF idx h1a h1b h2a h2b
  have hlt_x : idx - i1 < (nonABFilter Sym.a Sym.b r1.lhs).length := by
    rw [nonABFilter_length]; exact Nat.sub_lt_left_of_lt_add h1a h1b
  rcases exists_getElem?_of_lt hlt_x with ⟨x0, hx0⟩
  have hy0 : (nonABFilter Sym.a Sym.b r2.lhs)[idx - i2]? = some x0 := hmid ▸ hx0
  have hgrp_eq : ruleGroup r1 = ruleGroup r2 := by
    rw [← nonSink_filter_spec hr1 hnz1 x0 (mem_of_getElem?_eq_some hx0),
        ← nonSink_filter_spec hr2 hnz2 x0 (mem_of_getElem?_eq_some hy0)]
  -- Helper: `trig2` cannot overlap `bulkR`
  have trig2_vs_bulkR_contra : ∀ (pa sa pb sb : List (Sym n)) (p : Phase n) (D m : Nat),
      nonABFilter Sym.a Sym.b (pa ++ trig2Rule.lhs ++ sa) =
        nonABFilter Sym.a Sym.b (pb ++ (bulkRRule p D m).lhs ++ sb) →
      nonABCount Sym.a Sym.b pa < nonABCount Sym.a Sym.b pb + 1 →
      nonABCount Sym.a Sym.b pb < nonABCount Sym.a Sym.b pa + 2 → False := by
    intro pa sa pb sb p D m hFeq h12 h21
    have hF1 : nonABFilter (Sym.a : Sym n) .b trig2Rule.lhs = [.R1, .R2] := by simp [trig2Rule, nonABFilter, isAB]
    have hF2 : nonABFilter (Sym.a : Sym n) .b (bulkRRule p D m).lhs = [.head .R p] := by
      simp only [bulkRRule, nonABFilter_append, nonABFilter_rep_b]; simp [nonABFilter, isAB]
    have hk1' : nonABCount (Sym.a : Sym n) .b trig2Rule.lhs = 2 := by rw [← nonABFilter_length, hF1]; rfl
    have hk2' : nonABCount (Sym.a : Sym n) .b (bulkRRule p D m).lhs = 1 := by rw [← nonABFilter_length, hF2]; rfl
    let ia := nonABCount Sym.a Sym.b pa
    let ib := nonABCount Sym.a Sym.b pb
    have hga := nonABFilter_get?_append Sym.a Sym.b hFeq ib (by omega) (by rw [hk1']; omega)
      (Nat.le_refl _) (by rw [hk2']; omega)
    rw [hF1, hF2, Nat.sub_self] at hga
    have hmem : Sym.head .R p ∈ ([Sym.R1, Sym.R2] : List (Sym n)) := mem_of_getElem?_eq_some hga
    simp at hmem
  -- Helper: `trig2` vs `endR`/`haltEndR`
  have trig2_vs_endR_contra : ∀ (pa sa pb sb : List (Sym n)) (p : Phase n) (ret : Nat)
      (rB : Rule (Sym n)),
      rB.lhs = [.head .R p] ++ List.replicate ret .b ++ [.R1, .R2] →
      EquivC Sym.a Sym.b (pa ++ trig2Rule.lhs ++ sa) (pb ++ rB.lhs ++ sb) →
      nonABCount Sym.a Sym.b pa < nonABCount Sym.a Sym.b pb + 3 →
      nonABCount Sym.a Sym.b pb < nonABCount Sym.a Sym.b pa + 2 → False := by
    intro pa sa pb sb p ret rB hrB hCEq h12 h21
    have hF1 : nonABFilter (Sym.a : Sym n) .b trig2Rule.lhs = [.R1, .R2] := by simp [trig2Rule, nonABFilter, isAB]
    have hF2 : nonABFilter (Sym.a : Sym n) .b rB.lhs = [.head .R p, .R1, .R2] := by
      rw [hrB]; simp only [nonABFilter_append, nonABFilter_rep_b]; simp [nonABFilter, isAB]
    have hk1' : nonABCount (Sym.a : Sym n) .b trig2Rule.lhs = 2 := by rw [← nonABFilter_length, hF1]; rfl
    have hk2' : nonABCount (Sym.a : Sym n) .b rB.lhs = 3 := by rw [← nonABFilter_length, hF2]; rfl
    let ia := nonABCount Sym.a Sym.b pa
    let ib := nonABCount Sym.a Sym.b pb
    have hFeq := equivC_nonABFilter Sym.a Sym.b hCEq
    have hpos : ia = ib + 1 := by
      by_cases hle : ia ≤ ib
      · have hga := nonABFilter_get?_append Sym.a Sym.b hFeq ib hle (by rw [hk1']; omega)
          (Nat.le_refl _) (by rw [hk2']; omega)
        rw [hF1, hF2, Nat.sub_self] at hga
        have hmem : Sym.head .R p ∈ ([Sym.R1, Sym.R2] : List (Sym n)) := mem_of_getElem?_eq_some hga
        simp at hmem
      · have hga := nonABFilter_get?_append Sym.a Sym.b hFeq ia (Nat.le_refl _) (by rw [hk1']; omega)
          (by omega) (by rw [hk2']; omega)
        rw [hF1, hF2, Nat.sub_self] at hga
        have hia0 : ia - ib < 3 := by omega
        have hcases : ia - ib = 0 ∨ ia - ib = 1 ∨ ia - ib = 2 := by omega
        rcases hcases with h | h | h
        · rw [h] at hga; simp at hga
        · omega
        · rw [h] at hga; simp at hga
    have hpa_pos : 0 < ia := by omega
    rcases split_last_nonAB hpa_pos with ⟨pa_pre, c_a, pa_ab, hc_a, hpa_ab, hpa_eq⟩
    have hc_a_cnt : nonABCount Sym.a Sym.b [c_a] = 1 := by simp [nonABCount, hc_a]
    have hcnt_pre : nonABCount Sym.a Sym.b pa_pre = ib := by
      have : ia = nonABCount Sym.a Sym.b pa_pre + 1 := by
        change nonABCount Sym.a Sym.b pa = nonABCount Sym.a Sym.b pa_pre + 1
        rw [hpa_eq]; simp only [nonABCount_append, hc_a_cnt, nonABCount_eq_zero_of_allAB hpa_ab]
      omega
    have hC1 : EquivC Sym.a Sym.b (pa_pre ++ c_a :: ((pa_ab ++ [.a]) ++ .R1 :: (.R2 :: sa)))
        (pb ++ (.head .R p) :: (List.replicate ret .b ++ .R1 :: (.R2 :: sb))) := by
      have hl : pa ++ trig2Rule.lhs ++ sa = pa_pre ++ c_a :: ((pa_ab ++ [.a]) ++ .R1 :: (.R2 :: sa)) := by
        rw [hpa_eq]; simp [trig2Rule, List.append_assoc]
      have hr' : pb ++ rB.lhs ++ sb = pb ++ (.head .R p) :: (List.replicate ret .b ++ .R1 :: (.R2 :: sb)) := by
        rw [hrB]; simp [List.append_assoc]
      rw [← hl, ← hr']; exact hCEq
    have hblk := equivC_block_between Sym.a Sym.b hab hc_a (by simp [isAB]) (by simp [isAB]) (by simp [isAB])
      (fun z hz => by
        rw [List.mem_append] at hz; rcases hz with hz | hz; exact hpa_ab z hz; simp at hz; exact Or.inl hz)
      (fun z hz => Or.inr (mem_rep hz))
      hcnt_pre hC1
    have hc_a_eq := (equivC_count_ab Sym.a Sym.b hblk).1
    simp [List.count_replicate] at hc_a_eq
  -- Helper: right-sweep rules start with unique `.head .R p`
  have headR_start_match : ∀ (pa sa pb sb : List (Sym n)) (rA rB : Rule (Sym n)) (pA pB : Phase n)
      (tailA tailB : List (Sym n)),
      (∀ z ∈ tailA, ∀ q, z ≠ .head .R q) →
      (∀ z ∈ tailB, ∀ q, z ≠ .head .R q) →
      nonABFilter Sym.a Sym.b rA.lhs = .head .R pA :: tailA →
      nonABFilter Sym.a Sym.b rB.lhs = .head .R pB :: tailB →
      nonABFilter Sym.a Sym.b (pa ++ rA.lhs ++ sa) = nonABFilter Sym.a Sym.b (pb ++ rB.lhs ++ sb) →
      nonABCount Sym.a Sym.b pa < nonABCount Sym.a Sym.b pb + nonABCount Sym.a Sym.b rB.lhs →
      nonABCount Sym.a Sym.b pb < nonABCount Sym.a Sym.b pa + nonABCount Sym.a Sym.b rA.lhs →
      pA = pB ∧ nonABCount Sym.a Sym.b pa = nonABCount Sym.a Sym.b pb := by
    intro pa sa pb sb rA rB pA pB tailA tailB hnoA hnoB hFA hFB hFeq hAB hBA
    let ia := nonABCount Sym.a Sym.b pa
    let ib := nonABCount Sym.a Sym.b pb
    have hka : nonABCount Sym.a Sym.b rA.lhs = tailA.length + 1 := by
      rw [← nonABFilter_length, hFA]; simp
    have hkb : nonABCount Sym.a Sym.b rB.lhs = tailB.length + 1 := by
      rw [← nonABFilter_length, hFB]; simp
    let mx := max ia ib
    have hga := nonABFilter_get?_append Sym.a Sym.b hFeq mx (Nat.le_max_left _ _) (by simp only [mx]; omega)
      (Nat.le_max_right _ _) (by simp only [mx]; omega)
    rw [hFA, hFB] at hga
    by_cases hle : ia ≤ ib
    · have hmx : mx = ib := Nat.max_eq_right hle
      rw [hmx, Nat.sub_self] at hga
      cases hd : ib - ia with
      | zero =>
        rw [hd] at hga; simp only [List.getElem?_cons_zero, Option.some.injEq] at hga
        cases hga; exact ⟨rfl, by omega⟩
      | succ d =>
        rw [hd] at hga; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hga
        exact absurd rfl (hnoA _ (mem_of_getElem?_eq_some hga) pB)
    · have hmx : mx = ia := Nat.max_eq_left (by omega)
      rw [hmx, Nat.sub_self] at hga
      cases hd : ia - ib with
      | zero => omega
      | succ d =>
        rw [hd] at hga; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hga
        exact absurd rfl (hnoB _ (mem_of_getElem?_eq_some hga.symm) pA)
  -- Helper: `bulkR` vs `endR` contradiction
  have bulkR_vs_endR_contra : ∀ (pa sa pb sb : List (Sym n)) (p : Phase n) (D m ret : Nat)
      (rB : Rule (Sym n)),
      rB.lhs = [.head .R p] ++ List.replicate ret .b ++ [.R1, .R2] →
      ret ≤ D →
      EquivC Sym.a Sym.b (pa ++ (bulkRRule p D m).lhs ++ sa) (pb ++ rB.lhs ++ sb) →
      nonABCount Sym.a Sym.b pa = nonABCount Sym.a Sym.b pb → False := by
    intro pa sa pb sb p D m ret rB hrB hret hCEq hpos
    have hk_a : nonABCount Sym.a Sym.b (bulkRRule p D m).lhs = 1 := by
      rw [← nonABFilter_length]; simp only [bulkRRule, nonABFilter_append, nonABFilter_rep_b]
      simp [nonABFilter, isAB]
    have hk_b : nonABCount Sym.a Sym.b rB.lhs = 3 := by
      rw [← nonABFilter_length, hrB]; simp only [nonABFilter_append, nonABFilter_rep_b]
      simp [nonABFilter, isAB]
    have hsa_pos : 0 < nonABCount Sym.a Sym.b sa := by
      have htot := equivC_nonABCount Sym.a Sym.b hab hCEq
      simp only [nonABCount_append, hk_a, hk_b] at htot
      omega
    rcases split_first_nonAB hsa_pos with ⟨sa_ab, c_a, sa_rest, hsa_ab, hc_a, hsa_eq⟩
    have hC1 : EquivC Sym.a Sym.b (pa ++ (.head .R p) :: ((List.replicate (D + 1) .b ++ sa_ab) ++ c_a :: sa_rest))
        (pb ++ (.head .R p) :: (List.replicate ret .b ++ .R1 :: (.R2 :: sb))) := by
      have hl : pa ++ (bulkRRule p D m).lhs ++ sa =
          pa ++ (.head .R p) :: ((List.replicate (D + 1) .b ++ sa_ab) ++ c_a :: sa_rest) := by
        rw [hsa_eq]; simp [bulkRRule, List.append_assoc]
      have hr' : pb ++ rB.lhs ++ sb = pb ++ (.head .R p) :: (List.replicate ret .b ++ .R1 :: (.R2 :: sb)) := by
        rw [hrB]; simp [List.append_assoc]
      rw [← hl, ← hr']; exact hCEq
    have hblk := equivC_block_between Sym.a Sym.b hab (by simp [isAB]) hc_a (by simp [isAB]) (by simp [isAB])
      (fun z hz => by
        rw [List.mem_append] at hz; rcases hz with hz | hz; exact Or.inr (mem_rep hz); exact hsa_ab z hz)
      (fun z hz => Or.inr (mem_rep hz))
      hpos hC1
    have hc_b_eq := (equivC_count_ab Sym.a Sym.b hblk).2
    simp only [count_append_eq] at hc_b_eq
    simp at hc_b_eq
    omega
  -- Helper: left-sweep rules end with unique `.head .L p`
  have headL_end_match : ∀ (pa sa pb sb : List (Sym n)) (rA rB : Rule (Sym n)) (pA pB : Phase n)
      (prefA prefB : List (Sym n)),
      (∀ z ∈ prefA, ∀ q, z ≠ .head .L q) →
      (∀ z ∈ prefB, ∀ q, z ≠ .head .L q) →
      nonABFilter Sym.a Sym.b rA.lhs = prefA ++ [.head .L pA] →
      nonABFilter Sym.a Sym.b rB.lhs = prefB ++ [.head .L pB] →
      nonABFilter Sym.a Sym.b (pa ++ rA.lhs ++ sa) = nonABFilter Sym.a Sym.b (pb ++ rB.lhs ++ sb) →
      nonABCount Sym.a Sym.b pa < nonABCount Sym.a Sym.b pb + nonABCount Sym.a Sym.b rB.lhs →
      nonABCount Sym.a Sym.b pb < nonABCount Sym.a Sym.b pa + nonABCount Sym.a Sym.b rA.lhs →
      pA = pB ∧ nonABCount Sym.a Sym.b pa + prefA.length = nonABCount Sym.a Sym.b pb + prefB.length := by
    intro pa sa pb sb rA rB pA pB prefA prefB hnoA hnoB hFA hFB hFeq hAB hBA
    let ia := nonABCount Sym.a Sym.b pa
    let ib := nonABCount Sym.a Sym.b pb
    have hka : nonABCount Sym.a Sym.b rA.lhs = prefA.length + 1 := by
      rw [← nonABFilter_length, hFA]; simp [List.length_append]
    have hkb : nonABCount Sym.a Sym.b rB.lhs = prefB.length + 1 := by
      rw [← nonABFilter_length, hFB]; simp [List.length_append]
    let jdx := min (ia + prefA.length) (ib + prefB.length)
    have hga := nonABFilter_get?_append Sym.a Sym.b hFeq jdx (by omega) (by rw [hka]; omega)
      (by omega) (by rw [hkb]; omega)
    rw [hFA, hFB] at hga
    by_cases hle : ia + prefA.length ≤ ib + prefB.length
    · have hj : jdx = ia + prefA.length := Nat.min_eq_left hle
      have hA_val : (prefA ++ [Sym.head .L pA])[jdx - ia]? = some (.head .L pA) := by
        rw [getElem?_append_eq_right prefA [.head .L pA] (jdx - ia) (by omega)]
        simp [hj]
      rw [hA_val] at hga
      by_cases hlt : jdx - ib < prefB.length
      · rw [getElem?_append_eq_left prefB [.head .L pB] (jdx - ib) hlt] at hga
        exact absurd rfl (hnoB _ (mem_of_getElem?_eq_some hga.symm) pA)
      · have heq_len : ia + prefA.length = ib + prefB.length := by omega
        rw [getElem?_append_eq_right prefB [.head .L pB] (jdx - ib) (by omega)] at hga
        have hidx0 : jdx - ib - prefB.length = 0 := by omega
        simp only [hidx0, List.getElem?_cons_zero, Option.some.injEq] at hga
        cases hga; exact ⟨rfl, heq_len⟩
    · have hj : jdx = ib + prefB.length := Nat.min_eq_right (by omega)
      have hB_val : (prefB ++ [Sym.head .L pB])[jdx - ib]? = some (.head .L pB) := by
        rw [getElem?_append_eq_right prefB [.head .L pB] (jdx - ib) (by omega)]
        simp [hj]
      rw [hB_val] at hga
      have hlt : jdx - ia < prefA.length := by omega
      rw [getElem?_append_eq_left prefA [.head .L pA] (jdx - ia) hlt] at hga
      exact absurd rfl (hnoA _ (mem_of_getElem?_eq_some hga) pB)
  -- Helper: `bulkL` vs `endL` contradiction
  have bulkL_vs_endL_contra : ∀ (pa sa pb sb : List (Sym n)) (p1 p2 : Phase n)
      (D1 m1 D2 m2 ret2 : Nat) (endFn1 endFn2 : Nat → Option (Nat × Phase n)),
      leftSpec p1 = some (D1, m1, endFn1) → leftSpec p2 = some (D2, m2, endFn2) → ret2 ≤ D2 →
      nonABFilter Sym.a Sym.b (pa ++ (bulkLRule p1 D1 m1).lhs ++ sa) =
        nonABFilter Sym.a Sym.b (pb ++ (endLRule p2 ret2 (endFn2 ret2)).lhs ++ sb) →
      nonABCount Sym.a Sym.b pa < nonABCount Sym.a Sym.b pb + nonABCount Sym.a Sym.b (endLRule p2 ret2 (endFn2 ret2)).lhs →
      nonABCount Sym.a Sym.b pb < nonABCount Sym.a Sym.b pa + nonABCount Sym.a Sym.b (bulkLRule p1 D1 m1).lhs → False := by
    intro pa sa pb sb p1 p2 D1 m1 D2 m2 ret2 endFn1 endFn2 hl1 hl2 hret2 hFeq h12 h21
    have hFA : nonABFilter (Sym.a : Sym n) .b (bulkLRule p1 D1 m1).lhs = List.replicate (D1 + 1) .c ++ [.head .L p1] := by
      rw [bulkLRule, nonABFilter_append, nonABFilter_rep_c]; simp [nonABFilter, isAB]
    have hFB : nonABFilter (Sym.a : Sym n) .b (endLRule p2 ret2 (endFn2 ret2)).lhs =
        ([.L] ++ List.replicate ret2 .c) ++ [.head .L p2] := by
      simp only [endLRule, nonABFilter_append, nonABFilter_rep_c]
      simp [nonABFilter, isAB]
    have hm := headL_end_match pa sa pb sb (bulkLRule p1 D1 m1) (endLRule p2 ret2 (endFn2 ret2)) p1 p2
      (List.replicate (D1 + 1) .c) ([.L] ++ List.replicate ret2 .c)
      (fun z hz q h => by cases h; cases mem_rep hz)
      (fun z hz q h => by
        simp only [List.mem_append, List.mem_singleton] at hz
        rcases hz with rfl | hz
        · cases h
        · cases h; cases mem_rep hz)
      hFA hFB hFeq h12 h21
    rcases hm with ⟨rfl, hpos⟩
    rw [hl1] at hl2; cases hl2
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate] at hpos
    have hle : nonABCount Sym.a Sym.b pa ≤ nonABCount Sym.a Sym.b pb := by omega
    have hka : nonABCount Sym.a Sym.b (bulkLRule p1 D1 m1).lhs = D1 + 2 := by
      rw [← nonABFilter_length, hFA]; simp [List.length_replicate]
    have hkb : nonABCount Sym.a Sym.b (endLRule p1 ret2 (endFn1 ret2)).lhs = ret2 + 2 := by
      rw [← nonABFilter_length, hFB]; simp [List.length_replicate]
    have hga := nonABFilter_get?_append Sym.a Sym.b hFeq (nonABCount Sym.a Sym.b pb) hle (by omega)
      (Nat.le_refl _) (by rw [hkb]; omega)
    rw [hFA, hFB, Nat.sub_self] at hga
    simp only [List.cons_append, List.nil_append, List.getElem?_cons_zero] at hga
    have hm1 : (Sym.L : Sym n) ∈ List.replicate (D1 + 1) .c ++ [.head .L p1] := mem_of_getElem?_eq_some hga
    simp only [List.mem_append, List.mem_singleton] at hm1
    rcases hm1 with h | h
    · cases mem_rep h
    · cases h
  -- Case dispatch across all `hr1, hr2`
  cases hr1 with
  | sinkL _ => exact absurd (by simp [isSinkRule, sinkLRule]) hnz1
  | sinkR _ => exact absurd (by simp [isSinkRule, sinkRRule]) hnz1
  | trig1 =>
    cases hr2 with
    | sinkL _ => exact absurd (by simp [isSinkRule, sinkLRule]) hnz2
    | sinkR _ => exact absurd (by simp [isSinkRule, sinkRRule]) hnz2
    | trig1 =>
      have hF1 : nonABFilter (Sym.a : Sym n) .b trig1Rule.lhs = [.L1, .L2] := by simp [trig1Rule, nonABFilter, isAB]
      rw [hF1] at hmid
      have hieq : i1 = i2 := by
        by_cases hle : i1 ≤ i2
        · have hmx : idx = i2 := Nat.max_eq_right hle
          dsimp only [k1] at h1b
          have hi_lt : i2 - i1 < 2 := by rw [← nonABFilter_length, hF1] at h1b; simp only [List.length_cons, List.length_nil] at h1b; omega
          rw [hmx, Nat.sub_self] at hmid
          cases hd : i2 - i1 with
          | zero => omega
          | succ d =>
            rw [hd] at hmid; have hd0 : d = 0 := by omega
            subst hd0; simp at hmid
        · have hmx : idx = i1 := Nat.max_eq_left (by omega)
          dsimp only [k2] at h2b
          have hi_lt : i1 - i2 < 2 := by rw [← nonABFilter_length, hF1] at h2b; simp only [List.length_cons, List.length_nil] at h2b; omega
          rw [hmx, Nat.sub_self] at hmid
          cases hd : i1 - i2 with
          | zero => omega
          | succ d =>
            rw [hd] at hmid; have hd0 : d = 0 := by omega
            subst hd0; simp at hmid
      exact ⟨rfl, hieq⟩
    | bulkR _ _ _ _ _ => simp [ruleGroup, trig1Rule, bulkRRule] at hgrp_eq
    | endR _ _ _ _ _ _ _ => simp [ruleGroup, trig1Rule, endRRule] at hgrp_eq
    | haltEndR _ _ => simp [ruleGroup, trig1Rule, endRRule] at hgrp_eq
    | trig2 => simp [ruleGroup, trig1Rule, trig2Rule] at hgrp_eq
    | bulkL _ D2 _ _ h2 =>
      have hD2 := leftSpec_D_pos h2
      cases D2 with | zero => omega | succ _ => simp [ruleGroup, trig1Rule, bulkLRule, List.replicate_succ] at hgrp_eq
    | endL _ _ _ _ _ _ _ => simp [ruleGroup, trig1Rule, endLRule] at hgrp_eq
  | trig2 =>
    have hk1_t2 : k1 = 2 := by
      rw [show k1 = (nonABFilter Sym.a Sym.b trig2Rule.lhs).length from (nonABFilter_length _ _ _).symm]
      simp [trig2Rule, nonABFilter, isAB]
    cases hr2 with
    | sinkL _ => exact absurd (by simp [isSinkRule, sinkLRule]) hnz2
    | sinkR _ => exact absurd (by simp [isSinkRule, sinkRRule]) hnz2
    | trig1 => simp [ruleGroup, trig2Rule, trig1Rule] at hgrp_eq
    | trig2 =>
      have hF1 : nonABFilter (Sym.a : Sym n) .b trig2Rule.lhs = [.R1, .R2] := by simp [trig2Rule, nonABFilter, isAB]
      rw [hF1] at hmid
      have hieq : i1 = i2 := by
        by_cases hle : i1 ≤ i2
        · have hmx : idx = i2 := Nat.max_eq_right hle
          dsimp only [k1] at h1b
          have hi_lt : i2 - i1 < 2 := by rw [← nonABFilter_length, hF1] at h1b; simp only [List.length_cons, List.length_nil] at h1b; omega
          rw [hmx, Nat.sub_self] at hmid
          cases hd : i2 - i1 with
          | zero => omega
          | succ d =>
            rw [hd] at hmid; have : d = 0 := by omega
            subst this; simp at hmid
        · have hmx : idx = i1 := Nat.max_eq_left (by omega)
          dsimp only [k2] at h2b
          have hi_lt : i1 - i2 < 2 := by rw [← nonABFilter_length, hF1] at h2b; simp only [List.length_cons, List.length_nil] at h2b; omega
          rw [hmx, Nat.sub_self] at hmid
          cases hd : i1 - i2 with
          | zero => omega
          | succ d =>
            rw [hd] at hmid; have : d = 0 := by omega
            subst this; simp at hmid
      exact ⟨rfl, hieq⟩
    | bulkR ph2 D2 m2 _ _ =>
      have hk2_br : k2 = 1 := by
        rw [show k2 = (nonABFilter Sym.a Sym.b (bulkRRule ph2 D2 m2).lhs).length from (nonABFilter_length _ _ _).symm]
        simp only [bulkRRule, nonABFilter_append, nonABFilter_rep_b]; simp [nonABFilter, isAB]
      exact False.elim (trig2_vs_bulkR_contra p1 s1 p2 s2 ph2 D2 m2 hF (by omega) (by omega))
    | endR ph2 D2 m2 endFn2 _ ret2 _ =>
      have hk2_er : k2 = 3 := by
        rw [show k2 = (nonABFilter Sym.a Sym.b (endRRule ph2 ret2 (endFn2 ret2)).lhs).length from (nonABFilter_length _ _ _).symm]
        simp only [endRRule, nonABFilter_append, nonABFilter_rep_b]; simp [nonABFilter, isAB]
      exact False.elim (trig2_vs_endR_contra p1 s1 p2 s2 ph2 ret2 (endRRule ph2 ret2 (endFn2 ret2)) rfl hC (by omega) (by omega))
    | haltEndR q2 _ =>
      have hk2_he : k2 = 3 := by
        rw [show k2 = (nonABFilter Sym.a Sym.b (endRRule (.main q2) 0 none).lhs).length from (nonABFilter_length _ _ _).symm]
        simp [endRRule, nonABFilter, isAB]
      exact False.elim (trig2_vs_endR_contra p1 s1 p2 s2 (.main q2) 0 (endRRule (.main q2) 0 none) (by simp [endRRule]) hC (by omega) (by omega))
    | bulkL _ D2 _ _ h2 =>
      have hD2 := leftSpec_D_pos h2
      cases D2 with | zero => omega | succ _ => simp [ruleGroup, trig2Rule, bulkLRule, List.replicate_succ] at hgrp_eq
    | endL _ _ _ _ _ _ _ => simp [ruleGroup, trig2Rule, endLRule] at hgrp_eq
  | bulkR ph1 D1 m1 endFn1 h1 =>
    have hF1 : nonABFilter (Sym.a : Sym n) .b (bulkRRule ph1 D1 m1).lhs = [.head .R ph1] ++ [] := by
      simp only [bulkRRule, nonABFilter_append, nonABFilter_rep_b]; simp [nonABFilter, isAB]
    have hk1_br : k1 = 1 := by
      rw [show k1 = (nonABFilter Sym.a Sym.b (bulkRRule ph1 D1 m1).lhs).length from (nonABFilter_length _ _ _).symm, hF1]; rfl
    cases hr2 with
    | sinkL _ => exact absurd (by simp [isSinkRule, sinkLRule]) hnz2
    | sinkR _ => exact absurd (by simp [isSinkRule, sinkRRule]) hnz2
    | trig1 => simp [ruleGroup, bulkRRule, trig1Rule] at hgrp_eq
    | trig2 =>
      have hk2_t2 : k2 = 2 := by
        rw [show k2 = (nonABFilter Sym.a Sym.b trig2Rule.lhs).length from (nonABFilter_length _ _ _).symm]
        simp [trig2Rule, nonABFilter, isAB]
      exact False.elim (trig2_vs_bulkR_contra p2 s2 p1 s1 ph1 D1 m1 hF.symm (by omega) (by omega))
    | bulkR ph2 D2 m2 endFn2 h2 =>
      have hF2 : nonABFilter (Sym.a : Sym n) .b (bulkRRule ph2 D2 m2).lhs = [.head .R ph2] ++ [] := by
        simp only [bulkRRule, nonABFilter_append, nonABFilter_rep_b]; simp [nonABFilter, isAB]
      have hm := headR_start_match p1 s1 p2 s2 (bulkRRule ph1 D1 m1) (bulkRRule ph2 D2 m2) ph1 ph2 [] []
        (fun _ hz => by simp at hz) (fun _ hz => by simp at hz) hF1 hF2 hF hov1 hov2
      rcases hm with ⟨rfl, hieq⟩
      rw [h1] at h2; cases h2
      exact ⟨rfl, hieq⟩
    | endR ph2 D2 m2 endFn2 h2 ret2 hret2 =>
      have hF2 : nonABFilter (Sym.a : Sym n) .b (endRRule ph2 ret2 (endFn2 ret2)).lhs = [.head .R ph2] ++ [.R1, .R2] := by
        simp only [endRRule, nonABFilter_append, nonABFilter_rep_b]; simp [nonABFilter, isAB]
      have hm := headR_start_match p1 s1 p2 s2 (bulkRRule ph1 D1 m1) (endRRule ph2 ret2 (endFn2 ret2)) ph1 ph2 [] [.R1, .R2]
        (fun _ hz => by simp at hz) (fun z hz q h => by simp at hz; rcases hz with rfl | rfl <;> cases h)
        hF1 hF2 hF hov1 hov2
      rcases hm with ⟨rfl, hieq⟩
      rw [h1] at h2; cases h2
      exact False.elim (bulkR_vs_endR_contra p1 s1 p2 s2 ph1 D1 m1 ret2 (endRRule ph1 ret2 (endFn1 ret2)) rfl hret2 hC hieq)
    | haltEndR q2 hq2 =>
      have hF2 : nonABFilter (Sym.a : Sym n) .b (endRRule (.main q2) 0 none).lhs = [.head .R (.main q2)] ++ [.R1, .R2] := by
        simp [endRRule, nonABFilter, isAB]
      have hm := headR_start_match p1 s1 p2 s2 (bulkRRule ph1 D1 m1) (endRRule (.main q2) 0 none) ph1 (.main q2) [] [.R1, .R2]
        (fun _ hz => by simp at hz) (fun z hz q h => by simp at hz; rcases hz with rfl | rfl <;> cases h)
        hF1 hF2 hF hov1 hov2
      rcases hm with ⟨rfl, _⟩
      simp [rightSpec, hq2] at h1
    | bulkL _ D2 _ _ h2 =>
      have hD2 := leftSpec_D_pos h2
      cases D2 with | zero => omega | succ _ => simp [ruleGroup, bulkRRule, bulkLRule, List.replicate_succ] at hgrp_eq
    | endL _ _ _ _ _ _ _ => simp [ruleGroup, bulkRRule, endLRule] at hgrp_eq
  | endR ph1 D1 m1 endFn1 h1 ret1 hret1 =>
    have hF1 : nonABFilter (Sym.a : Sym n) .b (endRRule ph1 ret1 (endFn1 ret1)).lhs = [.head .R ph1] ++ [.R1, .R2] := by
      simp only [endRRule, nonABFilter_append, nonABFilter_rep_b]; simp [nonABFilter, isAB]
    have hk1_er : k1 = 3 := by
      rw [show k1 = (nonABFilter Sym.a Sym.b (endRRule ph1 ret1 (endFn1 ret1)).lhs).length from (nonABFilter_length _ _ _).symm, hF1]; rfl
    cases hr2 with
    | sinkL _ => exact absurd (by simp [isSinkRule, sinkLRule]) hnz2
    | sinkR _ => exact absurd (by simp [isSinkRule, sinkRRule]) hnz2
    | trig1 => simp [ruleGroup, endRRule, trig1Rule] at hgrp_eq
    | trig2 =>
      have hk2_t2 : k2 = 2 := by
        rw [show k2 = (nonABFilter Sym.a Sym.b trig2Rule.lhs).length from (nonABFilter_length _ _ _).symm]
        simp [trig2Rule, nonABFilter, isAB]
      exact False.elim (trig2_vs_endR_contra p2 s2 p1 s1 ph1 ret1 (endRRule ph1 ret1 (endFn1 ret1)) rfl (equivC_symm hC) (by omega) (by omega))
    | bulkR ph2 D2 m2 endFn2 h2 =>
      have hF2 : nonABFilter (Sym.a : Sym n) .b (bulkRRule ph2 D2 m2).lhs = [.head .R ph2] ++ [] := by
        simp only [bulkRRule, nonABFilter_append, nonABFilter_rep_b]; simp [nonABFilter, isAB]
      have hm := headR_start_match p1 s1 p2 s2 (endRRule ph1 ret1 (endFn1 ret1)) (bulkRRule ph2 D2 m2) ph1 ph2 [.R1, .R2] []
        (fun z hz q h => by simp at hz; rcases hz with rfl | rfl <;> cases h) (fun _ hz => by simp at hz)
        hF1 hF2 hF hov1 hov2
      rcases hm with ⟨rfl, hieq⟩
      rw [h1] at h2; cases h2
      exact False.elim (bulkR_vs_endR_contra p2 s2 p1 s1 ph1 D1 m1 ret1 (endRRule ph1 ret1 (endFn1 ret1)) rfl hret1 (equivC_symm hC) hieq.symm)
    | endR ph2 D2 m2 endFn2 h2 ret2 hret2 =>
      have hF2 : nonABFilter (Sym.a : Sym n) .b (endRRule ph2 ret2 (endFn2 ret2)).lhs = [.head .R ph2] ++ [.R1, .R2] := by
        simp only [endRRule, nonABFilter_append, nonABFilter_rep_b]; simp [nonABFilter, isAB]
      have hm := headR_start_match p1 s1 p2 s2 (endRRule ph1 ret1 (endFn1 ret1)) (endRRule ph2 ret2 (endFn2 ret2)) ph1 ph2 [.R1, .R2] [.R1, .R2]
        (fun z hz q h => by simp at hz; rcases hz with rfl | rfl <;> cases h)
        (fun z hz q h => by simp at hz; rcases hz with rfl | rfl <;> cases h)
        hF1 hF2 hF hov1 hov2
      rcases hm with ⟨rfl, hieq⟩
      rw [h1] at h2; cases h2
      have hC1 : EquivC Sym.a Sym.b (p1 ++ (.head .R ph1) :: (List.replicate ret1 .b ++ .R1 :: (.R2 :: s1)))
          (p2 ++ (.head .R ph1) :: (List.replicate ret2 .b ++ .R1 :: (.R2 :: s2))) := by
        simpa [endRRule, List.append_assoc] using hC
      have hblk := equivC_block_between Sym.a Sym.b hab (by simp [isAB]) (by simp [isAB]) (by simp [isAB]) (by simp [isAB])
        (fun z hz => Or.inr (mem_rep hz)) (fun z hz => Or.inr (mem_rep hz)) hieq hC1
      have hc_b := (equivC_count_ab Sym.a Sym.b hblk).2
      simp at hc_b
      subst hc_b
      exact ⟨rfl, hieq⟩
    | haltEndR q2 hq2 =>
      have hF2 : nonABFilter (Sym.a : Sym n) .b (endRRule (.main q2) 0 none).lhs = [.head .R (.main q2)] ++ [.R1, .R2] := by
        simp [endRRule, nonABFilter, isAB]
      have hm := headR_start_match p1 s1 p2 s2 (endRRule ph1 ret1 (endFn1 ret1)) (endRRule (.main q2) 0 none) ph1 (.main q2) [.R1, .R2] [.R1, .R2]
        (fun z hz q h => by simp at hz; rcases hz with rfl | rfl <;> cases h)
        (fun z hz q h => by simp at hz; rcases hz with rfl | rfl <;> cases h)
        hF1 hF2 hF hov1 hov2
      rcases hm with ⟨rfl, _⟩
      simp [rightSpec, hq2] at h1
    | bulkL _ D2 _ _ h2 =>
      have hD2 := leftSpec_D_pos h2
      cases D2 with | zero => omega | succ _ => simp [ruleGroup, endRRule, bulkLRule, List.replicate_succ] at hgrp_eq
    | endL _ _ _ _ _ _ _ => simp [ruleGroup, endRRule, endLRule] at hgrp_eq
  | haltEndR q1 hq1 =>
    have hF1 : nonABFilter (Sym.a : Sym n) .b (endRRule (.main q1) 0 none).lhs = [.head .R (.main q1)] ++ [.R1, .R2] := by
      simp [endRRule, nonABFilter, isAB]
    have hk1_he : k1 = 3 := by
      rw [show k1 = (nonABFilter Sym.a Sym.b (endRRule (.main q1) 0 none).lhs).length from (nonABFilter_length _ _ _).symm, hF1]; rfl
    cases hr2 with
    | sinkL _ => exact absurd (by simp [isSinkRule, sinkLRule]) hnz2
    | sinkR _ => exact absurd (by simp [isSinkRule, sinkRRule]) hnz2
    | trig1 => simp [ruleGroup, endRRule, trig1Rule] at hgrp_eq
    | trig2 =>
      have hk2_t2 : k2 = 2 := by
        rw [show k2 = (nonABFilter Sym.a Sym.b trig2Rule.lhs).length from (nonABFilter_length _ _ _).symm]
        simp [trig2Rule, nonABFilter, isAB]
      exact False.elim (trig2_vs_endR_contra p2 s2 p1 s1 (.main q1) 0 (endRRule (.main q1) 0 none) (by simp [endRRule]) (equivC_symm hC) (by omega) (by omega))
    | bulkR ph2 D2 m2 endFn2 h2 =>
      have hF2 : nonABFilter (Sym.a : Sym n) .b (bulkRRule ph2 D2 m2).lhs = [.head .R ph2] ++ [] := by
        simp only [bulkRRule, nonABFilter_append, nonABFilter_rep_b]; simp [nonABFilter, isAB]
      have hm := headR_start_match p1 s1 p2 s2 (endRRule (.main q1) 0 none) (bulkRRule ph2 D2 m2) (.main q1) ph2 [.R1, .R2] []
        (fun z hz q h => by simp at hz; rcases hz with rfl | rfl <;> cases h) (fun _ hz => by simp at hz)
        hF1 hF2 hF hov1 hov2
      rcases hm with ⟨hp_eq, _⟩
      cases hp_eq
      simp [rightSpec, hq1] at h2
    | endR ph2 D2 m2 endFn2 h2 ret2 hret2 =>
      have hF2 : nonABFilter (Sym.a : Sym n) .b (endRRule ph2 ret2 (endFn2 ret2)).lhs = [.head .R ph2] ++ [.R1, .R2] := by
        simp only [endRRule, nonABFilter_append, nonABFilter_rep_b]; simp [nonABFilter, isAB]
      have hm := headR_start_match p1 s1 p2 s2 (endRRule (.main q1) 0 none) (endRRule ph2 ret2 (endFn2 ret2)) (.main q1) ph2 [.R1, .R2] [.R1, .R2]
        (fun z hz q h => by simp at hz; rcases hz with rfl | rfl <;> cases h)
        (fun z hz q h => by simp at hz; rcases hz with rfl | rfl <;> cases h)
        hF1 hF2 hF hov1 hov2
      rcases hm with ⟨hp_eq, _⟩
      cases hp_eq
      simp [rightSpec, hq1] at h2
    | haltEndR q2 hq2 =>
      have hF2 : nonABFilter (Sym.a : Sym n) .b (endRRule (.main q2) 0 none).lhs = [.head .R (.main q2)] ++ [.R1, .R2] := by
        simp [endRRule, nonABFilter, isAB]
      have hm := headR_start_match p1 s1 p2 s2 (endRRule (.main q1) 0 none) (endRRule (.main q2) 0 none) (.main q1) (.main q2) [.R1, .R2] [.R1, .R2]
        (fun z hz q h => by simp at hz; rcases hz with rfl | rfl <;> cases h)
        (fun z hz q h => by simp at hz; rcases hz with rfl | rfl <;> cases h)
        hF1 hF2 hF hov1 hov2
      rcases hm with ⟨hp_eq, hieq⟩
      cases hp_eq
      exact ⟨rfl, hieq⟩
    | bulkL _ D2 _ _ h2 =>
      have hD2 := leftSpec_D_pos h2
      cases D2 with | zero => omega | succ _ => simp [ruleGroup, endRRule, bulkLRule, List.replicate_succ] at hgrp_eq
    | endL _ _ _ _ _ _ _ => simp [ruleGroup, endRRule, endLRule] at hgrp_eq
  | bulkL ph1 D1 m1 endFn1 h1 =>
    have hD1 := leftSpec_D_pos h1
    have hF1 : nonABFilter (Sym.a : Sym n) .b (bulkLRule ph1 D1 m1).lhs = List.replicate (D1 + 1) .c ++ [.head .L ph1] := by
      rw [bulkLRule, nonABFilter_append, nonABFilter_rep_c]; simp [nonABFilter, isAB]
    cases hr2 with
    | sinkL _ => exact absurd (by simp [isSinkRule, sinkLRule]) hnz2
    | sinkR _ => exact absurd (by simp [isSinkRule, sinkRRule]) hnz2
    | trig1 => cases D1 with | zero => omega | succ _ => simp [ruleGroup, bulkLRule, List.replicate_succ, trig1Rule] at hgrp_eq
    | trig2 => cases D1 with | zero => omega | succ _ => simp [ruleGroup, bulkLRule, List.replicate_succ, trig2Rule] at hgrp_eq
    | bulkR _ _ _ _ _ => cases D1 with | zero => omega | succ _ => simp [ruleGroup, bulkLRule, List.replicate_succ, bulkRRule] at hgrp_eq
    | endR _ _ _ _ _ _ _ => cases D1 with | zero => omega | succ _ => simp [ruleGroup, bulkLRule, List.replicate_succ, endRRule] at hgrp_eq
    | haltEndR _ _ => cases D1 with | zero => omega | succ _ => simp [ruleGroup, bulkLRule, List.replicate_succ, endRRule] at hgrp_eq
    | bulkL ph2 D2 m2 endFn2 h2 =>
      have hF2 : nonABFilter (Sym.a : Sym n) .b (bulkLRule ph2 D2 m2).lhs = List.replicate (D2 + 1) .c ++ [.head .L ph2] := by
        rw [bulkLRule, nonABFilter_append, nonABFilter_rep_c]; simp [nonABFilter, isAB]
      have hm := headL_end_match p1 s1 p2 s2 (bulkLRule ph1 D1 m1) (bulkLRule ph2 D2 m2) ph1 ph2
        (List.replicate (D1 + 1) .c) (List.replicate (D2 + 1) .c)
        (fun z hz q h => by cases h; cases mem_rep hz)
        (fun z hz q h => by cases h; cases mem_rep hz)
        hF1 hF2 hF hov1 hov2
      rcases hm with ⟨rfl, hpos⟩
      rw [h1] at h2; cases h2
      simp only [List.length_replicate] at hpos
      exact ⟨rfl, by omega⟩
    | endL ph2 D2 m2 endFn2 h2 ret2 hret2 =>
      exact False.elim (bulkL_vs_endL_contra p1 s1 p2 s2 ph1 ph2 D1 m1 D2 m2 ret2 endFn1 endFn2 h1 h2 hret2 hF hov1 hov2)
  | endL ph1 D1 m1 endFn1 h1 ret1 hret1 =>
    have hF1 : nonABFilter (Sym.a : Sym n) .b (endLRule ph1 ret1 (endFn1 ret1)).lhs = ([.L] ++ List.replicate ret1 .c) ++ [.head .L ph1] := by
      simp only [endLRule, nonABFilter_append, nonABFilter_rep_c]
      simp [nonABFilter, isAB]
    cases hr2 with
    | sinkL _ => exact absurd (by simp [isSinkRule, sinkLRule]) hnz2
    | sinkR _ => exact absurd (by simp [isSinkRule, sinkRRule]) hnz2
    | trig1 => simp [ruleGroup, endLRule, trig1Rule] at hgrp_eq
    | trig2 => simp [ruleGroup, endLRule, trig2Rule] at hgrp_eq
    | bulkR _ _ _ _ _ => simp [ruleGroup, endLRule, bulkRRule] at hgrp_eq
    | endR _ _ _ _ _ _ _ => simp [ruleGroup, endLRule, endRRule] at hgrp_eq
    | haltEndR _ _ => simp [ruleGroup, endLRule, endRRule] at hgrp_eq
    | bulkL ph2 D2 m2 endFn2 h2 =>
      exact False.elim (bulkL_vs_endL_contra p2 s2 p1 s1 ph2 ph1 D2 m2 D1 m1 ret1 endFn2 endFn1 h2 h1 hret1 hF.symm hov2 hov1)
    | endL ph2 D2 m2 endFn2 h2 ret2 hret2 =>
      have hF2 : nonABFilter (Sym.a : Sym n) .b (endLRule ph2 ret2 (endFn2 ret2)).lhs = ([.L] ++ List.replicate ret2 .c) ++ [.head .L ph2] := by
        simp only [endLRule, nonABFilter_append, nonABFilter_rep_c]
        simp [nonABFilter, isAB]
      have hm := headL_end_match p1 s1 p2 s2 (endLRule ph1 ret1 (endFn1 ret1)) (endLRule ph2 ret2 (endFn2 ret2)) ph1 ph2
        ([.L] ++ List.replicate ret1 .c) ([.L] ++ List.replicate ret2 .c)
        (fun z hz q h => by simp only [List.mem_append, List.mem_singleton] at hz; rcases hz with rfl | hz; cases h; cases h; cases mem_rep hz)
        (fun z hz q h => by simp only [List.mem_append, List.mem_singleton] at hz; rcases hz with rfl | hz; cases h; cases h; cases mem_rep hz)
        hF1 hF2 hF hov1 hov2
      rcases hm with ⟨rfl, hpos⟩
      rw [h1] at h2; cases h2
      have hieq : i1 = i2 := by
        by_cases hle : i1 ≤ i2
        · have hmx : idx = i2 := Nat.max_eq_right hle
          have hga := hmid
          rw [hF1, hF2, hmx, Nat.sub_self] at hga
          simp only [List.cons_append, List.nil_append, List.getElem?_cons_zero] at hga
          cases hd : i2 - i1 with
          | zero => omega
          | succ d =>
            rw [hd, List.getElem?_cons_succ] at hga
            have hmem : (Sym.L : Sym n) ∈ List.replicate ret1 .c ++ [.head .L ph1] := mem_of_getElem?_eq_some hga
            simp only [List.mem_append, List.mem_singleton] at hmem
            rcases hmem with h | h
            · cases mem_rep h
            · cases h
        · have hmx : idx = i1 := Nat.max_eq_left (by omega)
          have hga := hmid
          rw [hF1, hF2, hmx, Nat.sub_self] at hga
          simp only [List.cons_append, List.nil_append, List.getElem?_cons_zero] at hga
          cases hd : i1 - i2 with
          | zero => omega
          | succ d =>
            rw [hd, List.getElem?_cons_succ] at hga
            have hmem : (Sym.L : Sym n) ∈ List.replicate ret2 .c ++ [.head .L ph1] := mem_of_getElem?_eq_some hga.symm
            simp only [List.mem_append, List.mem_singleton] at hmem
            rcases hmem with h | h
            · cases mem_rep h
            · cases h
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate] at hpos
      have hreq : ret1 = ret2 := by omega
      subst hreq
      exact ⟨rfl, hieq⟩

theorem joinable_of_same_rule_same_pos {n : Nat} (M : CounterMachine n)
    {p1 s1 p2 s2 : List (Sym n)} {r : Rule (Sym n)}
    (hr : InBuildSRS M r) (hnz : ¬ isSinkRule r)
    (hC : EquivC Sym.a Sym.b (p1 ++ r.lhs ++ s1) (p2 ++ r.lhs ++ s2))
    (hpos : nonABCount Sym.a Sym.b p1 = nonABCount Sym.a Sym.b p2) :
    Joinable (buildSRS M ++ commRules Sym.a Sym.b) (p1 ++ r.rhs ++ s1) (p2 ++ r.rhs ++ s2) := by
  have hab : (Sym.a : Sym n) ≠ .b := fun h => by cases h
  cases hr with
  | sinkL _ => exact absurd (by simp [isSinkRule, sinkLRule]) hnz
  | sinkR _ => exact absurd (by simp [isSinkRule, sinkRRule]) hnz
  | trig2 =>
    exact ⟨[.Z],
      stepsR_to_stepsR' (mem_Z_reduces_to_Z M (by simp [trig2Rule])),
      stepsR_to_stepsR' (mem_Z_reduces_to_Z M (by simp [trig2Rule]))⟩
  | haltEndR q hq =>
    exact ⟨[.Z],
      stepsR_to_stepsR' (mem_Z_reduces_to_Z M (by simp [endRRule])),
      stepsR_to_stepsR' (mem_Z_reduces_to_Z M (by simp [endRRule]))⟩
  | trig1 =>
    have hsplit : EquivC Sym.a Sym.b (p1 ++ Sym.L1 :: ([.L2, .a] ++ s1)) (p2 ++ Sym.L1 :: ([.L2, .a] ++ s2)) := by
      simpa [trig1Rule, List.append_assoc] using hC
    rcases equivC_split_at_nonAB Sym.a Sym.b hab (by simp [isAB]) (by simp [isAB]) hpos hsplit with ⟨hP, _, hRest⟩
    have hS : EquivC Sym.a Sym.b s1 s2 :=
      equivC_cancel_left_list Sym.a Sym.b hab [.L2, .a] s1 s2 hRest
    exact ⟨p2 ++ trig1Rule.rhs ++ s2,
      equivC_to_stepsR' (equivC_append (equivC_append_right trig1Rule.rhs hP) hS),
      Steps.refl _⟩
  | bulkR p D m _ h =>
    have hsplit : EquivC Sym.a Sym.b (p1 ++ (Sym.head .R p) :: (List.replicate (D + 1) .b ++ s1))
        (p2 ++ (Sym.head .R p) :: (List.replicate (D + 1) .b ++ s2)) := by
      simpa [bulkRRule, List.append_assoc] using hC
    rcases equivC_split_at_nonAB Sym.a Sym.b hab (by simp [isAB]) (by simp [isAB]) hpos hsplit with ⟨hP, _, hRest⟩
    have hS : EquivC Sym.a Sym.b s1 s2 :=
      equivC_cancel_left_list Sym.a Sym.b hab (List.replicate (D + 1) .b) s1 s2 hRest
    exact ⟨p2 ++ (bulkRRule p D m).rhs ++ s2,
      equivC_to_stepsR' (equivC_append (equivC_append_right _ hP) hS),
      Steps.refl _⟩
  | endR p D m endFn h ret hret =>
    have hsplit : EquivC Sym.a Sym.b (p1 ++ (Sym.head .R p) :: ((List.replicate ret .b ++ [.R1, .R2]) ++ s1))
        (p2 ++ (Sym.head .R p) :: ((List.replicate ret .b ++ [.R1, .R2]) ++ s2)) := by
      simpa [endRRule, List.append_assoc] using hC
    rcases equivC_split_at_nonAB Sym.a Sym.b hab (by simp [isAB]) (by simp [isAB]) hpos hsplit with ⟨hP, _, hRest⟩
    have hS : EquivC Sym.a Sym.b s1 s2 :=
      equivC_cancel_left_list Sym.a Sym.b hab (List.replicate ret .b ++ [.R1, .R2]) s1 s2 hRest
    exact ⟨p2 ++ (endRRule p ret (endFn ret)).rhs ++ s2,
      equivC_to_stepsR' (equivC_append (equivC_append_right _ hP) hS),
      Steps.refl _⟩
  | bulkL p D m endFn h =>
    have hD := leftSpec_D_pos h
    cases D with
    | zero => omega
    | succ D' =>
      have hsplit : EquivC Sym.a Sym.b (p1 ++ Sym.c :: ((List.replicate (D' + 1) .c ++ [.head .L p]) ++ s1))
          (p2 ++ Sym.c :: ((List.replicate (D' + 1) .c ++ [.head .L p]) ++ s2)) := by
        simpa [bulkLRule, List.replicate_succ, List.append_assoc] using hC
      rcases equivC_split_at_nonAB Sym.a Sym.b hab (by simp [isAB]) (by simp [isAB]) hpos hsplit with ⟨hP, _, hRest⟩
      have hS : EquivC Sym.a Sym.b s1 s2 :=
        equivC_cancel_left_list Sym.a Sym.b hab (List.replicate (D' + 1) .c ++ [.head .L p]) s1 s2 hRest
      exact ⟨p2 ++ (bulkLRule p (D' + 1) m).rhs ++ s2,
        equivC_to_stepsR' (equivC_append (equivC_append_right _ hP) hS),
        Steps.refl _⟩
  | endL p D m endFn h ret hret =>
    have hsplit : EquivC Sym.a Sym.b (p1 ++ Sym.L :: ((List.replicate ret .c ++ [.head .L p]) ++ s1))
        (p2 ++ Sym.L :: ((List.replicate ret .c ++ [.head .L p]) ++ s2)) := by
      simpa [endLRule, List.append_assoc] using hC
    rcases equivC_split_at_nonAB Sym.a Sym.b hab (by simp [isAB]) (by simp [isAB]) hpos hsplit with ⟨hP, _, hRest⟩
    have hS : EquivC Sym.a Sym.b s1 s2 :=
      equivC_cancel_left_list Sym.a Sym.b hab (List.replicate ret .c ++ [.head .L p]) s1 s2 hRest
    exact ⟨p2 ++ (endLRule p ret (endFn ret)).rhs ++ s2,
      equivC_to_stepsR' (equivC_append (equivC_append_right _ hP) hS),
      Steps.refl _⟩

/-- **Completeness of Minsky Reduction (Part 1)**:
If `M` never halts from `(M.init, 0, 0)`, then `buildSRS M ∪ {ab ↔ ba}` is confluent. -/
theorem buildSRS_comm_confluent_of_not_halts {n : Nat} (M : CounterMachine n)
    (hnH : ¬ Halts M) : Confluent (buildSRS M ++ commRules Sym.a Sym.b) := by
  apply modulo_newman_length_reducing (buildSRS_strictlyLengthReducing M) Sym.a Sym.b
  intro w1 w2 u v hu hC hv
  cases hu with
  | mk p1 s1 r1 hr1 =>
    cases hv with
    | mk p2 s2 r2 hr2 =>
      have hin1 := (mem_buildSRS_iff M r1).mp hr1
      have hin2 := (mem_buildSRS_iff M r2).mp hr2
      by_cases hsink : isSinkRule r1 ∨ isSinkRule r2
      · have hw1_Z : Sym.Z ∈ p1 ++ r1.lhs ++ s1 := by
          rcases hsink with h1 | h2
          · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr h1)))
          · have hw2_Z : Sym.Z ∈ p2 ++ r2.lhs ++ s2 :=
              List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr h2)))
            exact (equivC_mem_nonAB (a := Sym.a) (b := Sym.b) (by simp [isAB]) hC).mpr hw2_Z
        have hw2_Z : Sym.Z ∈ p2 ++ r2.lhs ++ s2 :=
          (equivC_mem_nonAB (a := Sym.a) (b := Sym.b) (by simp [isAB]) hC).mp hw1_Z
        have hu_Z := mem_Z_preserved_step M hw1_Z (Step.mk p1 s1 r1 hr1)
        have hv_Z := mem_Z_preserved_step M hw2_Z (Step.mk p2 s2 r2 hr2)
        exact ⟨[.Z], stepsR_to_stepsR' (mem_Z_reduces_to_Z M hu_Z), stepsR_to_stepsR' (mem_Z_reduces_to_Z M hv_Z)⟩
      · have hnz1 : ¬ isSinkRule r1 := fun h => hsink (Or.inl h)
        have hnz2 : ¬ isSinkRule r2 := fun h => hsink (Or.inr h)
        let i1 := nonABCount Sym.a Sym.b p1
        let k1 := nonABCount Sym.a Sym.b r1.lhs
        let j1 := i1 + k1
        let i2 := nonABCount Sym.a Sym.b p2
        let k2 := nonABCount Sym.a Sym.b r2.lhs
        let j2 := i2 + k2
        by_cases h12_lt : j1 < i2
        · exact joinable_of_sep_lt M hr1 hr2 hC h12_lt
        · by_cases h21_lt : j2 < i1
          · rcases joinable_of_sep_lt M hr2 hr1 (equivC_symm hC) h21_lt with ⟨m, hm2, hm1⟩
            exact ⟨m, hm1, hm2⟩
          · by_cases h12_eq : j1 = i2
            · exact joinable_of_sep_adj M hnH hin1 hin2 hnz1 hnz2 hC h12_eq
            · by_cases h21_eq : j2 = i1
              · rcases joinable_of_sep_adj M hnH hin2 hin1 hnz2 hnz1 (equivC_symm hC) h21_eq with ⟨m, hm2, hm1⟩
                exact ⟨m, hm1, hm2⟩
              · have hov1 : i1 < j2 := by omega
                have hov2 : i2 < j1 := by omega
                rcases overlap_same_rule M hin1 hin2 hnz1 hnz2 hC hov1 hov2 with ⟨rfl, hpos⟩
                exact joinable_of_same_rule_same_pos M hin1 hnz1 hC hpos

/-- **Open Problem 42(1) — Reduction Theorem (Confluence Form)**:
A 2-counter Minsky machine `M` does not halt iff `buildSRS M ∪ {ab ↔ ba}` is confluent. -/
theorem buildSRS_comm_confluence_iff_not_halts {n : Nat} (M : CounterMachine n) :
    Confluent (buildSRS M ++ commRules Sym.a Sym.b) ↔ ¬ Halts M := by
  constructor
  · intro hconf hH
    exact buildSRS_not_confluent_of_halts M hH hconf
  · exact buildSRS_comm_confluent_of_not_halts M

/-- **Open Problem 42(1) — Reduction Theorem (Uniqueness of Normal Forms Modulo `C`)**:
A 2-counter Minsky machine `M` does not halt iff `buildSRS M` preserves uniqueness of normal forms modulo `C = {ab ↔ ba}`. -/
theorem buildSRS_unModC_iff_not_halts {n : Nat} (M : CounterMachine n) :
    UniqueNormalFormsModC (buildSRS M) Sym.a Sym.b ↔ ¬ Halts M := by
  have heqv := (confluence_equivalences (buildSRS_strictlyLengthReducing M) Sym.a Sym.b).2.2
  exact heqv.symm.trans (buildSRS_comm_confluence_iff_not_halts M)

/-- **Open Problem 42(1) — Complete Bundled Equivalence Theorem**:
Packages distinct commutation letters `a ≠ b`, strict length-reduction and base confluence
of `buildSRS M`, and full equivalence of confluence modulo `C`, confluence of `buildSRS M ∪ C`,
and uniqueness of normal forms modulo `C` with `¬ Halts M`. -/
theorem open_problem_42_part1 {n : Nat} (M : CounterMachine n) :
    (Sym.a : Sym n) ≠ Sym.b ∧
    StrictlyLengthReducing (buildSRS M) ∧
    Confluent (buildSRS M) ∧
    (ConfluentModC (buildSRS M) Sym.a Sym.b ↔ ¬ Halts M) ∧
    (Confluent (buildSRS M ++ commRules Sym.a Sym.b) ↔ ¬ Halts M) ∧
    (UniqueNormalFormsModC (buildSRS M) Sym.a Sym.b ↔ ¬ Halts M) := by
  have hne : (Sym.a : Sym n) ≠ Sym.b := by simp
  have hSLR := buildSRS_strictlyLengthReducing M
  have hConf := buildSRS_confluent M
  have hComm := buildSRS_comm_confluence_iff_not_halts M
  have heqvs := confluence_equivalences hSLR Sym.a Sym.b
  have hModC : ConfluentModC (buildSRS M) Sym.a Sym.b ↔ ¬ Halts M :=
    heqvs.2.1.symm.trans hComm
  have hUN : UniqueNormalFormsModC (buildSRS M) Sym.a Sym.b ↔ ¬ Halts M :=
    buildSRS_unModC_iff_not_halts M
  exact ⟨hne, hSLR, hConf, hModC, hComm, hUN⟩

/-! ### Concrete 1-State Minsky Sanity Instances -/

def haltingMachine : CounterMachine 1 :=
  { prog := fun _ => .halt, init := 0 }

theorem haltingMachine_halts : Halts haltingMachine :=
  ⟨0, ⟨0, 0, 0⟩, rfl, rfl⟩

theorem haltingMachine_not_confluent :
    ¬ Confluent (buildSRS haltingMachine ++ commRules Sym.a Sym.b) :=
  buildSRS_not_confluent_of_halts haltingMachine haltingMachine_halts

def loopingMachine : CounterMachine 1 :=
  { prog := fun _ => .dec .c1 0 0, init := 0 }

theorem loopingMachine_not_halts : ¬ Halts loopingMachine := by
  have hrun : ∀ k, runMachine loopingMachine k ⟨loopingMachine.init, 0, 0⟩ = some ⟨0, 0, 0⟩ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      show (match stepMachine loopingMachine ⟨loopingMachine.init, 0, 0⟩ with
        | none => none
        | some cfg' => runMachine loopingMachine k cfg') = some ⟨0, 0, 0⟩
      have hs : stepMachine loopingMachine ⟨loopingMachine.init, 0, 0⟩ = some ⟨loopingMachine.init, 0, 0⟩ := rfl
      rw [hs]
      exact ih
  rintro ⟨k, cfg, h1, h2⟩
  rw [hrun k] at h1
  cases h1
  cases h2

theorem loopingMachine_confluent :
    Confluent (buildSRS loopingMachine ++ commRules Sym.a Sym.b) :=
  buildSRS_comm_confluent_of_not_halts loopingMachine loopingMachine_not_halts

end Problem18Part1

end ARXC30100P18
