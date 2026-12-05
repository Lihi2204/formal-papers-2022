module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianluca De Marco, Dariusz R. Kowalski,
   Grzegorz Stachowiak, "Deterministic non-adaptive contention resolution on a shared channel",
   arXiv:2209.13423 (v1), https://arxiv.org/abs/2209.13423v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2209_13423.CanonicalWakeUp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
# Finite Product-Bernoulli Schedules and Adapted Round-Sliced Concentration

This module develops finite product-Bernoulli schedule distributions and round-sliced conditional
expectation / supermartingale concentration inequalities for Sections 2 and 4 of De Marco,
Kowalski, and Stachowiak (`arXiv:2209.13423v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2209_13423.prodBernoulliWeight`, `Papers.arxiv_2209_13423.prodExpect`,
  `Papers.arxiv_2209_13423.prodProb`, `Papers.arxiv_2209_13423.condProdProb`: finite product
  Bernoulli probability mass, expectation, event probability, and conditional probability on
  `(ι → Bool)`.
* `Papers.arxiv_2209_13423.exists_of_prodProb_lt_one`: probabilistic-method existence principle
  when the failure event has probability strictly less than `1`.
* `Papers.arxiv_2209_13423.DependsBefore`, `Papers.arxiv_2209_13423.DependsLe`,
  `Papers.arxiv_2209_13423.avgCoords`: coordinate-time filtration predicates and partial
  coordinate resampling operator.
* `Papers.arxiv_2209_13423.avgCoords_stationSuccess_eq`,
  `Papers.arxiv_2209_13423.avgCoords_totalSuccess_eq`: exact single-round conditional success
  probabilities on fresh round-`t` coordinates, matching `stationRoundSuccessProb` and
  `totalRoundSuccessProb`.
* `Papers.arxiv_2209_13423.prodProb_adapted_zero_succ_le_pow`,
  `Papers.arxiv_2209_13423.prodProb_adapted_le_succ_le_exp`: unified adapted round-sliced
  multiplicative concentration bounds for zero-success and at-most-`k`-success events.

## Source correspondence

* `\label{def:sched}`, `\label{schedack}`: `prodBernoulliWeight`, `prodProb`,
  `condProdProb`, `exists_of_prodProb_lt_one`.
* `\label{lemma:neg}`, `\label{probP}`:
  `avgCoords_stationSuccess_eq`, `avgCoords_totalSuccess_eq`,
  `prodProb_adapted_zero_succ_le_pow`, `prodProb_adapted_le_succ_le_exp`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2209_13423

/-! ### Finite product-Bernoulli weights, expectations, and probabilities -/

/-- Product Bernoulli probability weight on `(ι → Bool)` with coordinate probabilities `p`. -/
def prodBernoulliWeight {ι : Type*} [Fintype ι] (p : ι → ℝ) (ω : ι → Bool) : ℝ :=
  ∏ x : ι, if ω x then p x else 1 - p x

theorem prodBernoulliWeight_def {ι : Type*} [Fintype ι] (p : ι → ℝ) (ω : ι → Bool) :
    prodBernoulliWeight p ω = ∏ x : ι, if ω x then p x else 1 - p x := by rfl

/-- Nonnegativity of `prodBernoulliWeight` when `p x ∈ [0, 1]`. -/
theorem prodBernoulliWeight_nonneg {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1) (ω : ι → Bool) :
    0 ≤ prodBernoulliWeight p ω := by
  rw [prodBernoulliWeight_def]
  refine Finset.prod_nonneg fun x _ ↦ ?_
  cases ω x <;> simp [hp0 x]
  linarith [hp1 x]

/-- Total probability mass of `prodBernoulliWeight p` over `ι → Bool` equals `1`. -/
theorem sum_prodBernoulliWeight_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) :
    (∑ ω : ι → Bool, prodBernoulliWeight p ω) = 1 := by
  simp only [prodBernoulliWeight_def]
  refine (Fintype.prod_sum (fun (x : ι) (b : Bool) ↦ if b then p x else 1 - p x)).symm.trans ?_
  exact Finset.prod_eq_one fun x _ ↦ by simp

/-- Expectation of `f : (ι → Bool) → ℝ` under `prodBernoulliWeight p`. -/
def prodExpect {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ ω : ι → Bool, prodBernoulliWeight p ω * f ω

theorem prodExpect_def {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (f : (ι → Bool) → ℝ) :
    prodExpect p f = ∑ ω : ι → Bool, prodBernoulliWeight p ω * f ω := by rfl

/-- Pointwise congruence for `prodExpect`. -/
theorem prodExpect_congr {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    {f g : (ι → Bool) → ℝ} (h : ∀ ω, f ω = g ω) :
    prodExpect p f = prodExpect p g := by
  rw [prodExpect_def, prodExpect_def]
  exact Finset.sum_congr rfl fun ω _ ↦ by rw [h ω]

/-- Monotonicity of `prodExpect` when `p x ∈ [0, 1]`. -/
theorem prodExpect_mono {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1) {f g : (ι → Bool) → ℝ}
    (hfg : ∀ ω, f ω ≤ g ω) :
    prodExpect p f ≤ prodExpect p g := by
  rw [prodExpect_def, prodExpect_def]
  exact Finset.sum_le_sum fun ω _ ↦
    mul_le_mul_of_nonneg_left (hfg ω) (prodBernoulliWeight_nonneg hp0 hp1 ω)

/-- Pulling a constant factor out of `prodExpect`. -/
theorem prodExpect_const_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (c : ℝ)
    (f : (ι → Bool) → ℝ) :
    prodExpect p (fun ω ↦ c * f ω) = c * prodExpect p f := by
  rw [prodExpect_def, prodExpect_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Probability of a decidable event `E` under `prodBernoulliWeight p`. -/
def prodProb {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (E : (ι → Bool) → Prop)
    [DecidablePred E] : ℝ :=
  ∑ ω : ι → Bool, if E ω then prodBernoulliWeight p ω else 0

theorem prodProb_def {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (E : (ι → Bool) → Prop)
    [DecidablePred E] :
    prodProb p E = ∑ ω : ι → Bool, if E ω then prodBernoulliWeight p ω else 0 := by rfl

/-- Pointwise equivalence congruence for `prodProb` across arbitrary `DecidablePred` instances. -/
theorem prodProb_congr {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    {E F : (ι → Bool) → Prop} {instE : DecidablePred E} [instF : DecidablePred F]
    (h : ∀ ω, E ω ↔ F ω) :
    @prodProb ι _ _ p E instE = @prodProb ι _ _ p F instF := by
  rw [prodProb_def, prodProb_def]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hE : E ω
  · simp [hE, (h ω).mp hE]
  · simp [hE, (h ω).not.mp hE]

private lemma prodProb_congr_inst {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    {E : (ι → Bool) → Prop} {inst₁ inst₂ : DecidablePred E} :
    @prodProb ι _ _ p E inst₁ = @prodProb ι _ _ p E inst₂ := by
  rw [prodProb_def, prodProb_def]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hE : E ω <;> simp [hE]

/-- Probability of the trivial event `True` equals `1`. -/
@[simp, grind =]
theorem prodProb_true {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) :
    prodProb p (fun _ ↦ True) = 1 := by
  rw [prodProb_def]
  simp [sum_prodBernoulliWeight_eq_one]

/-- `prodProb` expressed via `prodExpect` of a `0`–`1` indicator. -/
theorem prodProb_eq_prodExpect {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (E : (ι → Bool) → Prop) {inst : DecidablePred E} :
    @prodProb ι _ _ p E inst = prodExpect p (fun ω ↦ @ite ℝ (E ω) (inst ω) 1 0) := by
  rw [prodProb_def, prodExpect_def]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases h : E ω <;> simp [h]

/-- Nonnegativity of `prodProb` when `p x ∈ [0, 1]`. -/
theorem prodProb_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1) (E : (ι → Bool) → Prop) {inst : DecidablePred E} :
    0 ≤ @prodProb ι _ _ p E inst := by
  rw [prodProb_def]
  refine Finset.sum_nonneg fun ω _ ↦ ?_
  by_cases h : E ω <;> simp [h, prodBernoulliWeight_nonneg hp0 hp1 ω]

/-- Upper bound `prodProb p E ≤ 1` when `p x ∈ [0, 1]`. -/
theorem prodProb_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1) (E : (ι → Bool) → Prop) {inst : DecidablePred E} :
    @prodProb ι _ _ p E inst ≤ 1 := by
  rw [prodProb_def, ← sum_prodBernoulliWeight_eq_one p]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  by_cases h : E ω <;> simp [h, prodBernoulliWeight_nonneg hp0 hp1 ω]

/-- Complement identity `prodProb p (fun ω ↦ ¬ E ω) = 1 - prodProb p E` across any `DecidablePred`
instances. -/
theorem prodProb_not {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (E : (ι → Bool) → Prop) [instE : DecidablePred E] {inst : DecidablePred (fun ω ↦ ¬ E ω)} :
    @prodProb ι _ _ p (fun ω ↦ ¬ E ω) inst = 1 - @prodProb ι _ _ p E instE := by
  have hsum : @prodProb ι _ _ p E instE + @prodProb ι _ _ p (fun ω ↦ ¬ E ω) inst = 1 := by
    rw [prodProb_def, prodProb_def, ← Finset.sum_add_distrib, ← sum_prodBernoulliWeight_eq_one p]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases h : E ω <;> simp [h]
  linarith

/-- Monotonicity of `prodProb` with respect to event implication. -/
theorem prodProb_mono {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1) {E F : (ι → Bool) → Prop}
    {instE : DecidablePred E} {instF : DecidablePred F} (hEF : ∀ ω, E ω → F ω) :
    @prodProb ι _ _ p E instE ≤ @prodProb ι _ _ p F instF := by
  rw [prodProb_def, prodProb_def]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  by_cases hE : E ω
  · simp [hE, hEF ω hE]
  · by_cases hF : F ω <;> simp [hE, hF, prodBernoulliWeight_nonneg hp0 hp1 ω]

/-- Binary union bound for `prodProb` across any `DecidablePred` instances. -/
theorem prodProb_or_le {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1) (E F : (ι → Bool) → Prop)
    {instE : DecidablePred E} {instF : DecidablePred F}
    {inst : DecidablePred (fun ω ↦ E ω ∨ F ω)} :
    @prodProb ι _ _ p (fun ω ↦ E ω ∨ F ω) inst ≤
      @prodProb ι _ _ p E instE + @prodProb ι _ _ p F instF := by
  rw [prodProb_def, prodProb_def, prodProb_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  have hw := prodBernoulliWeight_nonneg hp0 hp1 ω
  by_cases hE : E ω <;> by_cases hF : F ω <;> simp [hE, hF]; linarith

/-- Finite union bound for `prodProb` over `S : Finset α` across any `DecidablePred` instance on the
existential event. -/
theorem prodProb_exists_finset_le {α ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1) (S : Finset α)
    (E : α → (ι → Bool) → Prop) [∀ a, DecidablePred (E a)]
    {inst : DecidablePred (fun ω ↦ ∃ a ∈ S, E a ω)} :
    @prodProb ι _ _ p (fun ω ↦ ∃ a ∈ S, E a ω) inst ≤ ∑ a ∈ S, prodProb p (E a) := by
  have haux : ∀ T : Finset α,
      prodProb p (fun ω ↦ ∃ a ∈ T, E a ω) ≤ ∑ a ∈ T, prodProb p (E a) := by
    classical
    intro T
    induction T using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, prodProb_def]
      simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have heq : prodProb p (fun ω ↦ ∃ b ∈ insert a s, E b ω) =
          prodProb p (fun ω ↦ E a ω ∨ ∃ b ∈ s, E b ω) :=
        prodProb_congr p fun ω ↦ by simp only [Finset.mem_insert, exists_eq_or_imp]
      rw [heq]
      exact (prodProb_or_le hp0 hp1 _ _).trans (add_le_add_right ih _)
  exact (prodProb_congr_inst p).le.trans (haux S)

/-- Probabilistic-method principle: if the failure probability `prodProb p (fun ω ↦ ¬ P ω)` is
strictly less than `1`, there exists `ω : ι → Bool` satisfying `P ω`. -/
theorem exists_of_prodProb_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (P : (ι → Bool) → Prop) {inst : DecidablePred (fun ω ↦ ¬ P ω)}
    (hbad : @prodProb ι _ _ p (fun ω ↦ ¬ P ω) inst < 1) :
    ∃ ω : ι → Bool, P ω := by
  by_contra hnone
  push Not at hnone
  have h1 : @prodProb ι _ _ p (fun ω ↦ ¬ P ω) inst = 1 := by
    rw [prodProb_def, ← sum_prodBernoulliWeight_eq_one p]
    exact Finset.sum_congr rfl fun ω _ ↦ by simp [hnone ω]
  linarith

/-- Conditional probability `Pr(E | G)` under `prodBernoulliWeight p`, guarded to `0` when
`prodProb p G = 0`. -/
noncomputable def condProdProb {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (E G : (ι → Bool) → Prop) [DecidablePred E] [DecidablePred G] : ℝ :=
  if prodProb p G = 0 then 0 else prodProb p (fun ω ↦ G ω ∧ E ω) / prodProb p G

theorem condProdProb_def {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (E G : (ι → Bool) → Prop) [DecidablePred E] [DecidablePred G] :
    condProdProb p E G =
      if prodProb p G = 0 then 0 else prodProb p (fun ω ↦ G ω ∧ E ω) / prodProb p G := by rfl

/-- Bounding `prodProb p (G ∧ E) ≤ B * prodProb p G` (`0 ≤ B`) gives `condProdProb p E G ≤ B`. -/
theorem condProdProb_le_of_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1) {E G : (ι → Bool) → Prop}
    [DecidablePred E] [DecidablePred G] {inst : DecidablePred (fun ω ↦ G ω ∧ E ω)}
    {B : ℝ} (hB : 0 ≤ B)
    (hle : @prodProb ι _ _ p (fun ω ↦ G ω ∧ E ω) inst ≤ B * prodProb p G) :
    condProdProb p E G ≤ B := by
  rw [condProdProb_def]
  split_ifs with h0
  · exact hB
  · have hpos : 0 < prodProb p G := lt_of_le_of_ne (prodProb_nonneg hp0 hp1 G) (Ne.symm h0)
    exact (div_le_iff₀ hpos).mpr ((prodProb_congr_inst p).le.trans hle)

/-! ### Partial coordinate resampling and single-round conditional probabilities -/

private def subWeight {ι : Type*} (p : ι → ℝ) (C : Finset ι) (ω : ι → Bool) : ℝ :=
  ∏ x ∈ C, if ω x then p x else 1 - p x

private lemma subWeight_nonneg {ι : Type*} {p : ι → ℝ} (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1)
    (C : Finset ι) (ω : ι → Bool) : 0 ≤ subWeight p C ω := by
  dsimp [subWeight]
  refine Finset.prod_nonneg fun x _ ↦ ?_
  cases ω x <;> simp [hp0 x]
  linarith [hp1 x]

private def coordSlice {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Finset ι)
    (ω : ι → Bool) : Finset (ι → Bool) :=
  Fintype.piFinset fun x : ι ↦ if x ∈ C then Finset.univ else {ω x}

private lemma mem_coordSlice_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Finset ι)
    (ω σ : ι → Bool) :
    σ ∈ coordSlice C ω ↔ ∀ x, x ∉ C → σ x = ω x := by
  dsimp [coordSlice]
  rw [Fintype.mem_piFinset]
  refine forall_congr' fun x ↦ ?_
  by_cases hx : x ∈ C <;> simp [hx]

private lemma sum_coordSlice_subWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (C : Finset ι) (ω : ι → Bool) :
    (∑ σ ∈ coordSlice C ω, subWeight p C σ) = 1 := by
  dsimp [coordSlice, subWeight]
  let f : ι → Bool → ℝ := fun x b ↦ if x ∈ C then (if b then p x else 1 - p x) else 1
  have hprod :
      (∑ σ ∈ Fintype.piFinset (fun x : ι ↦ if x ∈ C then Finset.univ else {ω x}),
        ∏ x : ι, f x (σ x)) = 1 := by
    rw [← Finset.prod_univ_sum]
    refine Finset.prod_eq_one fun x _ ↦ ?_
    by_cases hx : x ∈ C <;> simp [f, hx]
  refine (Finset.sum_congr rfl fun σ _ ↦ ?_).trans hprod
  dsimp [f]
  rw [← Finset.prod_filter (p := fun x : ι ↦ x ∈ C)]
  have hf : (Finset.univ : Finset ι).filter (fun x ↦ x ∈ C) = C := by ext x; simp
  rw [hf]

/-- Average `f : (ι → Bool) → ℝ` over the coordinates in `C` under `p`, keeping all coordinates
outside `C` fixed at `ω`. -/
def avgCoords {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (C : Finset ι)
    (f : (ι → Bool) → ℝ) (ω : ι → Bool) : ℝ :=
  ∑ σ ∈ Fintype.piFinset (fun x : ι ↦ if x ∈ C then Finset.univ else {ω x}),
    (∏ x ∈ C, if σ x then p x else 1 - p x) * f σ

theorem avgCoords_def {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (C : Finset ι)
    (f : (ι → Bool) → ℝ) (ω : ι → Bool) :
    avgCoords p C f ω =
      ∑ σ ∈ Fintype.piFinset (fun x : ι ↦ if x ∈ C then Finset.univ else {ω x}),
        (∏ x ∈ C, if σ x then p x else 1 - p x) * f σ := by rfl

/-- Slice-local function congruence for `avgCoords p C`. -/
theorem avgCoords_congr_fun {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (C : Finset ι) {f g : (ι → Bool) → ℝ} {ω : ι → Bool}
    (h : ∀ σ, (∀ x, x ∉ C → σ x = ω x) → f σ = g σ) :
    avgCoords p C f ω = avgCoords p C g ω := by
  rw [avgCoords_def, avgCoords_def]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  rw [h σ ((mem_coordSlice_iff C ω σ).mp hσ)]

/-- Slice-local indicator congruence for `avgCoords p C` across arbitrary `DecidablePred`
instances. -/
theorem avgCoords_ite_congr {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (C : Finset ι) {E F : (ι → Bool) → Prop} [DecidablePred E] [DecidablePred F]
    {ω : ι → Bool} (h : ∀ σ, (∀ x, x ∉ C → σ x = ω x) → (E σ ↔ F σ)) :
    avgCoords p C (fun σ ↦ if E σ then 1 else 0) ω =
      avgCoords p C (fun σ ↦ if F σ then 1 else 0) ω := by
  refine avgCoords_congr_fun p C fun σ hσ ↦ ?_
  by_cases hE : E σ
  · simp [hE, (h σ hσ).mp hE]
  · simp [hE, (h σ hσ).not.mp hE]

/-- `avgCoords p C f` depends only on coordinates outside `C`. -/
theorem avgCoords_congr_outside {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (C : Finset ι) (f : (ι → Bool) → ℝ) {ω₁ ω₂ : ι → Bool}
    (h : ∀ x, x ∉ C → ω₁ x = ω₂ x) :
    avgCoords p C f ω₁ = avgCoords p C f ω₂ := by
  rw [avgCoords_def, avgCoords_def]
  have hslice : (Fintype.piFinset fun x : ι ↦ if x ∈ C then Finset.univ else {ω₁ x}) =
      (Fintype.piFinset fun x : ι ↦ if x ∈ C then Finset.univ else {ω₂ x}) := by
    congr 1; ext x; by_cases hx : x ∈ C <;> simp [hx, h x]
  rw [hslice]

/-- Tower property `prodExpect p (avgCoords p C f) = prodExpect p f`. -/
theorem prodExpect_avgCoords {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (C : Finset ι) (f : (ι → Bool) → ℝ) :
    prodExpect p (avgCoords p C f) = prodExpect p f := by
  rw [prodExpect_def, prodExpect_def]
  simp_rw [avgCoords_def]
  have hsplit : ∀ τ : ι → Bool,
      prodBernoulliWeight p τ = subWeight p C τ * subWeight p (Finset.univ \ C) τ := fun τ ↦ by
    rw [prodBernoulliWeight_def]
    dsimp [subWeight]
    have h := Finset.prod_filter_mul_prod_filter_not Finset.univ (fun x : ι ↦ x ∈ C)
      (fun x ↦ if τ x then p x else 1 - p x)
    have hf1 : (Finset.univ : Finset ι).filter (fun x ↦ x ∈ C) = C := by ext x; simp
    have hf2 : (Finset.univ : Finset ι).filter (fun x ↦ ¬ x ∈ C) = Finset.univ \ C := by
      ext x; simp
    rw [hf1, hf2] at h
    exact h.symm
  have hterm : ∀ (ω σ : ι → Bool), σ ∈ coordSlice C ω →
      prodBernoulliWeight p ω * (subWeight p C σ * f σ) =
        prodBernoulliWeight p σ * f σ * subWeight p C ω := by
    intro ω σ hσ
    have h_out : subWeight p (Finset.univ \ C) ω = subWeight p (Finset.univ \ C) σ := by
      dsimp [subWeight]
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      rw [(mem_coordSlice_iff C ω σ).mp hσ x (Finset.mem_sdiff.mp hx).2]
    rw [hsplit ω, hsplit σ, h_out]; ring
  calc
    ∑ ω : ι → Bool, prodBernoulliWeight p ω *
        ∑ σ ∈ coordSlice C ω, subWeight p C σ * f σ
        = ∑ ω : ι → Bool, ∑ σ ∈ coordSlice C ω,
            prodBernoulliWeight p σ * f σ * subWeight p C ω := by
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun σ hσ ↦ hterm ω σ hσ
    _ = ∑ ω : ι → Bool, ∑ σ : ι → Bool,
          if σ ∈ coordSlice C ω then prodBernoulliWeight p σ * f σ * subWeight p C ω else 0 := by
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          symm
          rw [← Finset.sum_filter]
          have hf : Finset.univ.filter (fun σ ↦ σ ∈ coordSlice C ω) = coordSlice C ω := by
            ext σ; simp
          rw [hf]
    _ = ∑ σ : ι → Bool, ∑ ω : ι → Bool,
          if ω ∈ coordSlice C σ then prodBernoulliWeight p σ * f σ * subWeight p C ω else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun ω _ ↦ ?_
          have hsymm : σ ∈ coordSlice C ω ↔ ω ∈ coordSlice C σ := by
            rw [mem_coordSlice_iff, mem_coordSlice_iff]
            exact forall_congr' fun x ↦ imp_congr_right fun _ ↦ eq_comm
          simp [hsymm]
    _ = ∑ σ : ι → Bool, prodBernoulliWeight p σ * f σ *
          ∑ ω ∈ coordSlice C σ, subWeight p C ω := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [Finset.mul_sum, ← Finset.sum_filter]
          have hf : Finset.univ.filter (fun ω ↦ ω ∈ coordSlice C σ) = coordSlice C σ := by
            ext ω; simp
          rw [hf]
    _ = ∑ σ : ι → Bool, prodBernoulliWeight p σ * f σ := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [sum_coordSlice_subWeight p C σ, mul_one]

/-- Factors depending only on coordinates outside `C` pull out of `avgCoords p C`. -/
theorem avgCoords_mul_left {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (C : Finset ι)
    {g : (ι → Bool) → ℝ} (hg : ∀ ⦃ω₁ ω₂ : ι → Bool⦄, (∀ x, x ∉ C → ω₁ x = ω₂ x) → g ω₁ = g ω₂)
    (f : (ι → Bool) → ℝ) (ω : ι → Bool) :
    avgCoords p C (fun σ ↦ g σ * f σ) ω = g ω * avgCoords p C f ω := by
  rw [avgCoords_def, avgCoords_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  have hg_eq : g σ = g ω := hg ((mem_coordSlice_iff C ω σ).mp hσ)
  rw [hg_eq]; ring

/-- Averaging a constant over `C` returns that constant. -/
@[simp]
theorem avgCoords_const {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (C : Finset ι)
    (c : ℝ) (ω : ι → Bool) :
    avgCoords p C (fun _ ↦ c) ω = c := by
  rw [avgCoords_def]
  calc (∑ σ ∈ coordSlice C ω, subWeight p C σ * c)
      = (∑ σ ∈ coordSlice C ω, subWeight p C σ) * c := (Finset.sum_mul _ _ _).symm
    _ = c := by rw [sum_coordSlice_subWeight, one_mul]

/-- Linearity (`add`) of `avgCoords`. -/
theorem avgCoords_add {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (C : Finset ι)
    (f g : (ι → Bool) → ℝ) (ω : ι → Bool) :
    avgCoords p C (fun σ ↦ f σ + g σ) ω = avgCoords p C f ω + avgCoords p C g ω := by
  rw [avgCoords_def, avgCoords_def, avgCoords_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Monotonicity of `avgCoords` when `p x ∈ [0, 1]`. -/
theorem avgCoords_mono {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1) (C : Finset ι)
    {f g : (ι → Bool) → ℝ} (hfg : ∀ σ, f σ ≤ g σ) (ω : ι → Bool) :
    avgCoords p C f ω ≤ avgCoords p C g ω := by
  rw [avgCoords_def, avgCoords_def]
  exact Finset.sum_le_sum fun σ _ ↦
    mul_le_mul_of_nonneg_left (hfg σ) (subWeight_nonneg hp0 hp1 C σ)

private lemma avgCoords_cylinder_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    {C S : Finset ι} (hSC : S ⊆ C) (target : ι → Bool) (ω : ι → Bool) :
    avgCoords p C (fun σ ↦ if ∀ x ∈ S, σ x = target x then 1 else 0) ω =
      ∏ x ∈ S, if target x then p x else 1 - p x := by
  rw [avgCoords_def]
  let subSlice := Fintype.piFinset fun x : ι ↦
    if x ∈ S then {target x} else if x ∈ C then Finset.univ else {ω x}
  have hfilter :
      (coordSlice C ω).filter (fun σ ↦ ∀ x ∈ S, σ x = target x) = subSlice := by
    ext σ
    simp only [Finset.mem_filter, mem_coordSlice_iff, subSlice, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hout, hin⟩ x
      by_cases hxS : x ∈ S
      · simp [hxS, hin x hxS]
      · by_cases hxC : x ∈ C <;> simp [hxS, hxC, hout x]
    · intro h
      refine ⟨fun x hxC ↦ ?_, fun x hxS ↦ ?_⟩
      · have hxS : x ∉ S := fun hx ↦ hxC (hSC hx)
        simpa [hxS, hxC] using h x
      · simpa [hxS] using h x
  have hsum_eq :
      (∑ σ ∈ coordSlice C ω, subWeight p C σ *
        (if ∀ x ∈ S, σ x = target x then 1 else 0)) =
        ∑ σ ∈ subSlice, subWeight p C σ := by
    rw [← hfilter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases h : ∀ x ∈ S, σ x = target x <;> simp [h]
  change (∑ σ ∈ coordSlice C ω, subWeight p C σ *
    (if ∀ x ∈ S, σ x = target x then 1 else 0)) = _
  rw [hsum_eq]
  have hsplit : ∀ σ ∈ subSlice,
      subWeight p C σ =
        (∏ x ∈ S, if target x then p x else 1 - p x) * subWeight p (C \ S) σ := by
    intro σ hσ
    dsimp [subWeight]
    rw [← Finset.prod_sdiff hSC, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun x hxS ↦ ?_
    have htarget : σ x = target x := by
      have hx := Fintype.mem_piFinset.mp hσ x
      simpa [hxS] using hx
    rw [htarget]
  rw [Finset.sum_congr rfl hsplit, ← Finset.mul_sum]
  have hrest : (∑ σ ∈ subSlice, subWeight p (C \ S) σ) = 1 := by
    dsimp [subSlice, subWeight]
    let f : ι → Bool → ℝ := fun x b ↦ if x ∈ C \ S then (if b then p x else 1 - p x) else 1
    have hprod :
        (∑ σ ∈ Fintype.piFinset (fun x : ι ↦
            if x ∈ S then {target x} else if x ∈ C then Finset.univ else {ω x}),
          ∏ x : ι, f x (σ x)) = 1 := by
      rw [← Finset.prod_univ_sum]
      refine Finset.prod_eq_one fun x _ ↦ ?_
      by_cases hxS : x ∈ S
      · simp [f, hxS]
      · by_cases hxC : x ∈ C <;> simp [f, hxS, hxC]
    refine (Finset.sum_congr rfl fun σ _ ↦ ?_).trans hprod
    dsimp [f]
    rw [← Finset.prod_filter (p := fun x : ι ↦ x ∈ C \ S)]
    have hf : (Finset.univ : Finset ι).filter (fun x ↦ x ∈ C \ S) = C \ S := by ext x; simp
    rw [hf]
  rw [hrest, mul_one]

/-- Single-round conditional station success identity: when `coord : α → ι` is injective on `V` and
maps `V` into `C`, averaging the indicator that `σ (coord v) = true` and `σ (coord w) = false` for
all `w ∈ V.erase v` over `C` evaluates to `stationRoundSuccessProb V (p ∘ coord) v`. -/
theorem avgCoords_stationSuccess_eq {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) {C : Finset ι} {V : Finset α} {coord : α → ι}
    (hinj : Set.InjOn coord V) (hVC : ∀ u ∈ V, coord u ∈ C) {v : α} (hv : v ∈ V)
    (ω : ι → Bool) :
    avgCoords p C (fun σ ↦
      if σ (coord v) = true ∧ ∀ w ∈ V.erase v, σ (coord w) = false then 1 else 0) ω =
      stationRoundSuccessProb V (fun u ↦ p (coord u)) v := by
  let S : Finset ι := V.image coord
  have hSC : S ⊆ C := Finset.image_subset_iff.mpr hVC
  let target : ι → Bool := fun x ↦ decide (x = coord v)
  have hev : ∀ σ : ι → Bool,
      (σ (coord v) = true ∧ ∀ w ∈ V.erase v, σ (coord w) = false) ↔
        ∀ x ∈ S, σ x = target x := by
    intro σ
    simp only [S, Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    constructor
    · rintro ⟨hv_true, hw_false⟩ u hu
      by_cases huv : u = v
      · subst huv; simp [target, hv_true]
      · have hne : coord u ≠ coord v := fun heq ↦ huv (hinj hu hv heq)
        simp [target, hne, hw_false u (Finset.mem_erase.mpr ⟨huv, hu⟩)]
    · intro hall
      refine ⟨by simpa [target] using hall v hv, fun w hw ↦ ?_⟩
      rcases Finset.mem_erase.mp hw with ⟨hwv, hwV⟩
      have hne : coord w ≠ coord v := fun heq ↦ hwv (hinj hwV hv heq)
      simpa [target, hne] using hall w hwV
  have hcongr : (fun σ : ι → Bool ↦
      if σ (coord v) = true ∧ ∀ w ∈ V.erase v, σ (coord w) = false then (1 : ℝ) else 0) =
      (fun σ ↦ if ∀ x ∈ S, σ x = target x then 1 else 0) := by
    ext σ
    exact if_congr (hev σ) rfl rfl
  rw [hcongr, avgCoords_cylinder_eq p hSC target ω, stationRoundSuccessProb_of_mem _ hv]
  dsimp [S]
  rw [Finset.prod_image hinj, ← Finset.mul_prod_erase V _ hv]
  congr 1
  · simp [target]
  · refine Finset.prod_congr rfl fun w hw ↦ ?_
    rcases Finset.mem_erase.mp hw with ⟨hwv, hwV⟩
    have hne : coord w ≠ coord v := fun heq ↦ hwv (hinj hwV hv heq)
    simp [target, hne]

/-- Single-round conditional total success identity: when `coord : α → ι` is injective on `V` and
maps `V` into `C`, averaging the indicator that a unique `v ∈ V` has `σ (coord v) = true` over `C`
evaluates to `totalRoundSuccessProb V (p ∘ coord)`. -/
theorem avgCoords_totalSuccess_eq {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) {C : Finset ι} {V : Finset α} {coord : α → ι}
    (hinj : Set.InjOn coord V) (hVC : ∀ u ∈ V, coord u ∈ C) (ω : ι → Bool) :
    avgCoords p C (fun σ ↦
      if ∃ v ∈ V, σ (coord v) = true ∧ ∀ w ∈ V.erase v, σ (coord w) = false then 1 else 0) ω =
      totalRoundSuccessProb V (fun u ↦ p (coord u)) := by
  have hind : ∀ σ : ι → Bool,
      (if ∃ v ∈ V, σ (coord v) = true ∧ ∀ w ∈ V.erase v, σ (coord w) = false then (1 : ℝ)
        else 0) =
        ∑ v ∈ V, if σ (coord v) = true ∧ ∀ w ∈ V.erase v, σ (coord w) = false then 1 else 0 := by
    intro σ
    by_cases hex : ∃ v ∈ V, σ (coord v) = true ∧ ∀ w ∈ V.erase v, σ (coord w) = false
    · simp only [hex, ↓reduceIte]
      rcases hex with ⟨v₀, hv₀, hv₀_true, hw₀⟩
      rw [Finset.sum_eq_single v₀]
      · split_ifs with h₀
        · rfl
        · exact False.elim (h₀ ⟨hv₀_true, hw₀⟩)
      · intro v hv hne
        have hfalse : σ (coord v) = false := hw₀ v (Finset.mem_erase.mpr ⟨hne, hv⟩)
        simp [hfalse]
      · intro hv₀'; exact False.elim (hv₀' hv₀)
    · simp only [hex, ↓reduceIte]; symm
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hnot : ¬ (σ (coord v) = true ∧ ∀ w ∈ V.erase v, σ (coord w) = false) :=
        fun h ↦ hex ⟨v, hv, h⟩
      simp only [hnot, ↓reduceIte]
  have hfun : (fun σ : ι → Bool ↦
      if ∃ v ∈ V, σ (coord v) = true ∧ ∀ w ∈ V.erase v, σ (coord w) = false then (1 : ℝ)
        else 0) =
      (fun σ ↦ ∑ v ∈ V,
        if σ (coord v) = true ∧ ∀ w ∈ V.erase v, σ (coord w) = false then 1 else 0) := by
    ext σ; exact hind σ
  rw [hfun, avgCoords_def, totalRoundSuccessProb_def]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [← avgCoords_def]
  exact avgCoords_stationSuccess_eq p hinj hVC hv ω

/-- `DecidablePred`-polymorphic single-round conditional station success identity for any event `E`
equivalent on `coordSlice C ω` to `σ (coord v) = true ∧ ∀ w ∈ V.erase v, σ (coord w) = false`. -/
theorem avgCoords_ite_stationSuccess_eq {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) {C : Finset ι} {V : Finset α} {coord : α → ι}
    (hinj : Set.InjOn coord V) (hVC : ∀ u ∈ V, coord u ∈ C) {v : α} (hv : v ∈ V)
    {E : (ι → Bool) → Prop} {instE : DecidablePred E} {ω : ι → Bool}
    (hE : ∀ σ, (∀ x, x ∉ C → σ x = ω x) →
      (E σ ↔ σ (coord v) = true ∧ ∀ w ∈ V.erase v, σ (coord w) = false)) :
    avgCoords p C (fun σ ↦ @ite ℝ (E σ) (instE σ) 1 0) ω =
      stationRoundSuccessProb V (fun u ↦ p (coord u)) v :=
  (avgCoords_congr_fun p C fun σ hσ ↦ if_congr (hE σ hσ) rfl rfl).trans
    (avgCoords_stationSuccess_eq p hinj hVC hv ω)

/-- `DecidablePred`-polymorphic single-round conditional total success identity for any event `E`
equivalent on `coordSlice C ω` to
`∃ v ∈ V, σ (coord v) = true ∧ ∀ w ∈ V.erase v, σ (coord w) = false`. -/
theorem avgCoords_ite_totalSuccess_eq {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) {C : Finset ι} {V : Finset α} {coord : α → ι}
    (hinj : Set.InjOn coord V) (hVC : ∀ u ∈ V, coord u ∈ C)
    {E : (ι → Bool) → Prop} {instE : DecidablePred E} {ω : ι → Bool}
    (hE : ∀ σ, (∀ x, x ∉ C → σ x = ω x) →
      (E σ ↔ ∃ v ∈ V, σ (coord v) = true ∧ ∀ w ∈ V.erase v, σ (coord w) = false)) :
    avgCoords p C (fun σ ↦ @ite ℝ (E σ) (instE σ) 1 0) ω =
      totalRoundSuccessProb V (fun u ↦ p (coord u)) :=
  (avgCoords_congr_fun p C fun σ hσ ↦ if_congr (hE σ hσ) rfl rfl).trans
    (avgCoords_totalSuccess_eq p hinj hVC ω)

/-! ### Adapted round-sliced supermartingale concentration -/

/-- `f` depends only on coordinates with `coordTime x < t`. -/
def DependsBefore {ι α : Type*} (coordTime : ι → ℕ) (t : ℕ) (f : (ι → Bool) → α) : Prop :=
  ∀ ⦃ω₁ ω₂ : ι → Bool⦄, (∀ x, coordTime x < t → ω₁ x = ω₂ x) → f ω₁ = f ω₂

theorem DependsBefore_def {ι α : Type*} (coordTime : ι → ℕ) (t : ℕ) (f : (ι → Bool) → α) :
    DependsBefore coordTime t f =
      (∀ ⦃ω₁ ω₂ : ι → Bool⦄, (∀ x, coordTime x < t → ω₁ x = ω₂ x) → f ω₁ = f ω₂) := by rfl

@[simp, grind =]
theorem dependsBefore_iff {ι α : Type*} (coordTime : ι → ℕ) (t : ℕ) (f : (ι → Bool) → α) :
    DependsBefore coordTime t f ↔
      ∀ ⦃ω₁ ω₂ : ι → Bool⦄, (∀ x, coordTime x < t → ω₁ x = ω₂ x) → f ω₁ = f ω₂ := by rfl

/-- Constant functions satisfy `DependsBefore` at every round `t`. -/
theorem dependsBefore_const {ι α : Type*} (coordTime : ι → ℕ) (t : ℕ) (a : α) :
    DependsBefore coordTime t (fun _ ↦ a) :=
  fun _ _ _ ↦ rfl

/-- `f` depends only on coordinates with `coordTime x ≤ t`. -/
def DependsLe {ι α : Type*} (coordTime : ι → ℕ) (t : ℕ) (f : (ι → Bool) → α) : Prop :=
  ∀ ⦃ω₁ ω₂ : ι → Bool⦄, (∀ x, coordTime x ≤ t → ω₁ x = ω₂ x) → f ω₁ = f ω₂

theorem DependsLe_def {ι α : Type*} (coordTime : ι → ℕ) (t : ℕ) (f : (ι → Bool) → α) :
    DependsLe coordTime t f =
      (∀ ⦃ω₁ ω₂ : ι → Bool⦄, (∀ x, coordTime x ≤ t → ω₁ x = ω₂ x) → f ω₁ = f ω₂) := by rfl

@[simp, grind =]
theorem dependsLe_iff {ι α : Type*} (coordTime : ι → ℕ) (t : ℕ) (f : (ι → Bool) → α) :
    DependsLe coordTime t f ↔
      ∀ ⦃ω₁ ω₂ : ι → Bool⦄, (∀ x, coordTime x ≤ t → ω₁ x = ω₂ x) → f ω₁ = f ω₂ := by rfl

/-- Constant functions satisfy `DependsLe` at every round `t`. -/
theorem dependsLe_const {ι α : Type*} (coordTime : ι → ℕ) (t : ℕ) (a : α) :
    DependsLe coordTime t (fun _ ↦ a) :=
  fun _ _ _ ↦ rfl

/-- Monotonicity of `DependsBefore` in the round threshold `t`. -/
theorem DependsBefore.mono {ι α : Type*} {coordTime : ι → ℕ} {t₁ t₂ : ℕ}
    {f : (ι → Bool) → α} (ht : t₁ ≤ t₂) (hf : DependsBefore coordTime t₁ f) :
    DependsBefore coordTime t₂ f :=
  fun _ _ h ↦ hf fun x hx ↦ h x (lt_of_lt_of_le hx ht)

/-- `DependsLe coordTime t₁ f` implies `DependsBefore coordTime t₂ f` whenever `t₁ < t₂`. -/
theorem DependsLe.dependsBefore_of_lt {ι α : Type*} {coordTime : ι → ℕ} {t₁ t₂ : ℕ}
    {f : (ι → Bool) → α} (ht : t₁ < t₂) (hf : DependsLe coordTime t₁ f) :
    DependsBefore coordTime t₂ f :=
  fun _ _ h ↦ hf fun x hx ↦ h x (lt_of_le_of_lt hx ht)

private def stepWeight {ι : Type*} (α p₀ : ℝ) (A E : (ι → Bool) → Prop)
    [DecidablePred A] [DecidablePred E] (ω : ι → Bool) : ℝ :=
  if A ω then (if E ω then α else 1) else 1 - (1 - α) * p₀

private lemma stepWeight_nonneg {ι : Type*} {α p₀ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hp₀1 : p₀ ≤ 1) (A E : (ι → Bool) → Prop) [DecidablePred A] [DecidablePred E]
    (ω : ι → Bool) : 0 ≤ stepWeight α p₀ A E ω := by
  dsimp [stepWeight]
  split_ifs
  · exact hα0
  · norm_num
  · nlinarith

private lemma avgCoords_stepWeight_le {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1) (coordTime : ι → ℕ) (t : ℕ)
    {α p₀ : ℝ} (hα1 : α ≤ 1) {A E : (ι → Bool) → Prop} [DecidablePred A] [DecidablePred E]
    (hA : DependsBefore coordTime t (fun ω ↦ decide (A ω)))
    (hcond : ∀ ω, A ω → p₀ ≤ avgCoords p (Finset.univ.filter fun x ↦ coordTime x = t)
      (fun σ ↦ if E σ then 1 else 0) ω)
    (ω : ι → Bool) :
    avgCoords p (Finset.univ.filter fun x ↦ coordTime x ≥ t) (stepWeight α p₀ A E) ω ≤
      1 - (1 - α) * p₀ := by
  let C_ge := Finset.univ.filter fun x : ι ↦ coordTime x ≥ t
  let C_eq := Finset.univ.filter fun x : ι ↦ coordTime x = t
  have hA_eq : ∀ σ, (∀ x, x ∉ C_ge → σ x = ω x) → (A σ ↔ A ω) := by
    intro σ hσ
    have hdec := hA (ω₁ := σ) (ω₂ := ω) fun x hx ↦ hσ x (by simp [C_ge]; omega)
    exact decide_eq_decide.mp hdec
  by_cases hAw : A ω
  · have hrew : avgCoords p C_ge (stepWeight α p₀ A E) ω =
        avgCoords p C_ge (fun σ ↦ 1 - (1 - α) * (if E σ then 1 else 0)) ω := by
      rw [avgCoords_def, avgCoords_def]
      refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      have hAs : A σ := (hA_eq σ ((mem_coordSlice_iff C_ge ω σ).mp hσ)).mpr hAw
      dsimp [stepWeight]
      by_cases hEs : E σ <;> simp [hAs, hEs]
    change avgCoords p C_ge (stepWeight α p₀ A E) ω ≤ _
    rw [hrew]
    have htower_step : ∀ σ ∈ coordSlice C_ge ω,
        p₀ ≤ avgCoords p C_eq (fun τ ↦ if E τ then 1 else 0) σ := by
      intro σ hσ
      exact hcond σ ((hA_eq σ ((mem_coordSlice_iff C_ge ω σ).mp hσ)).mpr hAw)
    have hsub : C_eq ⊆ C_ge := fun x hx ↦ by
      simp only [C_eq, C_ge, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; omega
    have havg_E : p₀ ≤ avgCoords p C_ge (fun σ ↦ if E σ then 1 else 0) ω := by
      have hidem : avgCoords p C_ge (fun σ ↦ if E σ then 1 else 0) ω =
          avgCoords p C_ge (avgCoords p C_eq (fun τ ↦ if E τ then 1 else 0)) ω := by
        rw [avgCoords_def, avgCoords_def]
        simp_rw [avgCoords_def]
        have hsplit_ge : ∀ τ : ι → Bool,
            subWeight p C_ge τ = subWeight p C_eq τ * subWeight p (C_ge \ C_eq) τ := fun τ ↦ by
          dsimp [subWeight]
          rw [← Finset.prod_sdiff hsub, mul_comm]
        calc
          ∑ σ ∈ coordSlice C_ge ω, subWeight p C_ge σ * (if E σ then 1 else 0)
              = ∑ τ ∈ coordSlice C_ge ω, (subWeight p C_ge τ * (if E τ then 1 else 0)) *
                  ∑ σ ∈ coordSlice C_eq τ, subWeight p C_eq σ := by
                refine Finset.sum_congr rfl fun τ _ ↦ ?_
                rw [sum_coordSlice_subWeight, mul_one]
          _ = ∑ τ ∈ coordSlice C_ge ω, ∑ σ ∈ coordSlice C_eq τ,
                subWeight p C_ge σ * (subWeight p C_eq τ * (if E τ then 1 else 0)) := by
                refine Finset.sum_congr rfl fun τ _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun σ hσ ↦ ?_
                have hrest : subWeight p (C_ge \ C_eq) τ = subWeight p (C_ge \ C_eq) σ := by
                  dsimp [subWeight]
                  refine Finset.prod_congr rfl fun x hx ↦ ?_
                  rw [(mem_coordSlice_iff C_eq τ σ).mp hσ x (Finset.mem_sdiff.mp hx).2]
                rw [hsplit_ge τ, hsplit_ge σ, hrest]; ring
          _ = ∑ σ ∈ coordSlice C_ge ω, subWeight p C_ge σ *
                ∑ τ ∈ coordSlice C_eq σ, subWeight p C_eq τ * (if E τ then 1 else 0) := by
                have hmem_sub : ∀ {a b : ι → Bool},
                    a ∈ coordSlice C_ge ω → b ∈ coordSlice C_eq a → b ∈ coordSlice C_ge ω := by
                  intro a b ha hb
                  rw [mem_coordSlice_iff] at ha hb ⊢
                  intro x hx
                  exact (hb x fun hxeq ↦ hx (hsub hxeq)).trans (ha x hx)
                simp_rw [Finset.mul_sum]
                trans ∑ τ ∈ coordSlice C_ge ω, ∑ σ ∈ coordSlice C_ge ω,
                    if σ ∈ coordSlice C_eq τ then
                      subWeight p C_ge σ * (subWeight p C_eq τ * (if E τ then 1 else 0)) else 0
                · refine Finset.sum_congr rfl fun τ hτ ↦ ?_
                  rw [← Finset.sum_filter]
                  have hf : (coordSlice C_ge ω).filter (fun σ ↦ σ ∈ coordSlice C_eq τ) =
                      coordSlice C_eq τ := by
                    ext σ; simp only [Finset.mem_filter, and_iff_right_iff_imp]
                    exact hmem_sub hτ
                  rw [hf]
                · rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
                  rw [← Finset.sum_filter]
                  have hsymm : ∀ τ, σ ∈ coordSlice C_eq τ ↔ τ ∈ coordSlice C_eq σ := fun τ ↦ by
                    rw [mem_coordSlice_iff, mem_coordSlice_iff]
                    exact forall_congr' fun x ↦ imp_congr_right fun _ ↦ eq_comm
                  simp_rw [hsymm]
                  have hf : (coordSlice C_ge ω).filter (fun τ ↦ τ ∈ coordSlice C_eq σ) =
                      coordSlice C_eq σ := by
                    ext τ; simp only [Finset.mem_filter, and_iff_right_iff_imp]
                    exact hmem_sub hσ
                  rw [hf]
      rw [hidem, avgCoords_def]
      calc p₀ = (∑ σ ∈ coordSlice C_ge ω, subWeight p C_ge σ) * p₀ := by
            rw [sum_coordSlice_subWeight, one_mul]
        _ = ∑ σ ∈ coordSlice C_ge ω, subWeight p C_ge σ * p₀ := Finset.sum_mul _ _ _
        _ ≤ ∑ σ ∈ coordSlice C_ge ω,
              subWeight p C_ge σ * avgCoords p C_eq (fun τ ↦ if E τ then 1 else 0) σ := by
            refine Finset.sum_le_sum fun σ hσ ↦
              mul_le_mul_of_nonneg_left (htower_step σ hσ) (subWeight_nonneg hp0 hp1 C_ge σ)
    have hlin : avgCoords p C_ge (fun σ ↦ 1 - (1 - α) * (if E σ then 1 else 0)) ω =
        1 - (1 - α) * avgCoords p C_ge (fun σ ↦ if E σ then 1 else 0) ω := by
      rw [avgCoords_def, avgCoords_def]
      calc ∑ σ ∈ coordSlice C_ge ω,
            subWeight p C_ge σ * (1 - (1 - α) * (if E σ then 1 else 0))
          = (∑ σ ∈ coordSlice C_ge ω, subWeight p C_ge σ) -
              (1 - α) * ∑ σ ∈ coordSlice C_ge ω, subWeight p C_ge σ * (if E σ then 1 else 0) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 1 - (1 - α) * ∑ σ ∈ coordSlice C_ge ω,
              subWeight p C_ge σ * (if E σ then 1 else 0) := by
            rw [sum_coordSlice_subWeight]
    rw [hlin]
    nlinarith
  · have hrew : avgCoords p C_ge (stepWeight α p₀ A E) ω = 1 - (1 - α) * p₀ := by
      rw [avgCoords_def]
      calc ∑ σ ∈ coordSlice C_ge ω, subWeight p C_ge σ * stepWeight α p₀ A E σ
          = ∑ σ ∈ coordSlice C_ge ω, subWeight p C_ge σ * (1 - (1 - α) * p₀) := by
            refine Finset.sum_congr rfl fun σ hσ ↦ ?_
            have hAs : ¬ A σ := fun hs ↦ hAw ((hA_eq σ ((mem_coordSlice_iff C_ge ω σ).mp hσ)).mp hs)
            dsimp [stepWeight]; simp [hAs]
        _ = (∑ σ ∈ coordSlice C_ge ω, subWeight p C_ge σ) * (1 - (1 - α) * p₀) :=
            (Finset.sum_mul _ _ _).symm
        _ = 1 - (1 - α) * p₀ := by rw [sum_coordSlice_subWeight, one_mul]
    exact le_of_eq hrew

private lemma prodExpect_prod_stepWeight_le {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1) (coordTime : ι → ℕ)
    {α p₀ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hp₀1 : p₀ ≤ 1)
    {G₀ : (ι → Bool) → Prop} [DecidablePred G₀] :
    ∀ (M : ℕ) (t : ℕ → ℕ) (A E : ℕ → (ι → Bool) → Prop)
      [∀ s, DecidablePred (A s)] [∀ s, DecidablePred (E s)],
      (∀ s, s + 1 < M → t s < t (s + 1)) →
      (0 < M → DependsBefore coordTime (t 0) (fun ω ↦ decide (G₀ ω))) →
      (∀ s < M, DependsBefore coordTime (t s) (fun ω ↦ decide (A s ω))) →
      (∀ s < M, DependsLe coordTime (t s) (fun ω ↦ decide (E s ω))) →
      (∀ s < M, ∀ ω, A s ω →
        p₀ ≤ avgCoords p (Finset.univ.filter fun x ↦ coordTime x = t s)
          (fun σ ↦ if E s σ then 1 else 0) ω) →
      prodExpect p (fun ω ↦ (if G₀ ω then 1 else 0) *
        ∏ s ∈ Finset.range M, stepWeight α p₀ (A s) (E s) ω) ≤
        (1 - (1 - α) * p₀) ^ M * prodProb p G₀
  | 0, _, _, _, _, _, _, _, _, _, _ => by
    simp [prodProb_eq_prodExpect]
  | M + 1, t, A, E, _, _, ht_mono, hG₀, hA, hE, hcond => by
    have ht_le_last : ∀ s < M, t s < t M := by
      have haux : ∀ m ≤ M, ∀ s < m, t s < t m := by
        intro m hm
        induction m with
        | zero => intro s hs; omega
        | succ m ih =>
          intro s hs
          rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
          · exact (ih (by omega) s hlt).trans (ht_mono m (by omega))
          · subst heq; exact ht_mono s (by omega)
      exact haux M le_rfl
    let C_last := Finset.univ.filter fun x : ι ↦ coordTime x ≥ t M
    let prefixFun : (ι → Bool) → ℝ := fun ω ↦
      (if G₀ ω then 1 else 0) * ∏ s ∈ Finset.range M, stepWeight α p₀ (A s) (E s) ω
    have hprefix_nonneg : ∀ ω, 0 ≤ prefixFun ω := fun ω ↦ by
      refine mul_nonneg (by by_cases h : G₀ ω <;> simp [h])
        (Finset.prod_nonneg fun s _ ↦ stepWeight_nonneg hα0 hα1 hp₀1 (A s) (E s) ω)
    have hprefix_out : ∀ ⦃ω₁ ω₂ : ι → Bool⦄,
        (∀ x, x ∉ C_last → ω₁ x = ω₂ x) → prefixFun ω₁ = prefixFun ω₂ := by
      intro ω₁ ω₂ hout
      have hlt_M : ∀ x, coordTime x < t M → ω₁ x = ω₂ x := fun x hx ↦
        hout x (by simp [C_last]; omega)
      have hG_eq : (if G₀ ω₁ then (1 : ℝ) else 0) = (if G₀ ω₂ then 1 else 0) := by
        have ht0_le : t 0 ≤ t M := by
          rcases Nat.eq_zero_or_pos M with rfl | hMpos
          · exact le_rfl
          · exact (ht_le_last 0 hMpos).le
        have hdec := (hG₀ (Nat.succ_pos M)).mono ht0_le hlt_M
        have hiff : G₀ ω₁ ↔ G₀ ω₂ := decide_eq_decide.mp hdec
        simp [hiff]
      dsimp [prefixFun]
      rw [hG_eq]
      congr 1
      refine Finset.prod_congr rfl fun s hs ↦ ?_
      have hsM : s < M := Finset.mem_range.mp hs
      have hts : t s < t M := ht_le_last s hsM
      have hA_eq : A s ω₁ ↔ A s ω₂ := by
        have hdec := (hA s (Nat.lt_succ_of_lt hsM)).mono hts.le hlt_M
        exact decide_eq_decide.mp hdec
      have hE_eq : E s ω₁ ↔ E s ω₂ := by
        have hdec := ((hE s (Nat.lt_succ_of_lt hsM)).dependsBefore_of_lt hts) hlt_M
        exact decide_eq_decide.mp hdec
      dsimp [stepWeight]
      by_cases hAs : A s ω₂ <;> by_cases hEs : E s ω₂ <;> simp [hA_eq, hE_eq, hAs, hEs]
    have hprod_split : (fun ω ↦ (if G₀ ω then 1 else 0) *
        ∏ s ∈ Finset.range (M + 1), stepWeight α p₀ (A s) (E s) ω) =
        (fun ω ↦ prefixFun ω * stepWeight α p₀ (A M) (E M) ω) := by
      ext ω; rw [Finset.prod_range_succ, ← mul_assoc]
    rw [hprod_split, ← prodExpect_avgCoords p C_last]
    have hpoint : ∀ ω,
        avgCoords p C_last (fun σ ↦ prefixFun σ * stepWeight α p₀ (A M) (E M) σ) ω ≤
          (1 - (1 - α) * p₀) * prefixFun ω := by
      intro ω
      rw [avgCoords_mul_left p C_last hprefix_out, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (avgCoords_stepWeight_le hp0 hp1 coordTime (t M) hα1
          (hA M (Nat.lt_succ_self M)) (hcond M (Nat.lt_succ_self M)) ω)
        (hprefix_nonneg ω)
    have hexp_le := (prodExpect_mono hp0 hp1 hpoint).trans_eq
      (prodExpect_const_mul p (1 - (1 - α) * p₀) prefixFun)
    have hbase_nn : 0 ≤ 1 - (1 - α) * p₀ := by nlinarith
    have ih := prodExpect_prod_stepWeight_le hp0 hp1 coordTime hα0 hα1 hp₀1 M t A E
      (fun s hs ↦ ht_mono s (Nat.lt_succ_of_lt hs))
      (fun _ ↦ hG₀ (Nat.succ_pos M))
      (fun s hs ↦ hA s (Nat.lt_succ_of_lt hs))
      (fun s hs ↦ hE s (Nat.lt_succ_of_lt hs))
      (fun s hs ↦ hcond s (Nat.lt_succ_of_lt hs))
    calc prodExpect p (avgCoords p C_last
          (fun σ ↦ prefixFun σ * stepWeight α p₀ (A M) (E M) σ))
        ≤ (1 - (1 - α) * p₀) * prodExpect p prefixFun := hexp_le
      _ ≤ (1 - (1 - α) * p₀) * ((1 - (1 - α) * p₀) ^ M * prodProb p G₀) :=
          mul_le_mul_of_nonneg_left ih hbase_nn
      _ = (1 - (1 - α) * p₀) ^ (M + 1) * prodProb p G₀ := by rw [pow_succ']; ring

/-- **Adapted zero-success probability bound**: across `M` strictly increasing global rounds
`t 0 < t 1 < ⋯ < t (M - 1)`, if `A s` depends only on coordinates before `t s`, `E s` depends only
on coordinates up to `t s`, and conditional on coordinates before `t s` the round-`t s` success
probability is at least `q₀ ∈ [0, 1)` whenever `A s` holds, then the probability that a
`DependsBefore (t 0)` event `G₀` occurs together with at least `L₀` active rounds `A s` and zero
successes `A s ∧ E s` is at most `(1 - q₀) ^ L₀ * prodProb p G₀`. -/
theorem prodProb_adapted_zero_succ_le_pow {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1) (coordTime : ι → ℕ)
    {M L₀ : ℕ} {q₀ : ℝ} (hq₀0 : 0 ≤ q₀) (hq₀1 : q₀ < 1)
    {G₀ : (ι → Bool) → Prop} [DecidablePred G₀]
    (t : ℕ → ℕ) (A E : ℕ → (ι → Bool) → Prop)
    [∀ s, DecidablePred (A s)] [∀ s, DecidablePred (E s)]
    (ht_mono : ∀ s, s + 1 < M → t s < t (s + 1))
    (hG₀ : 0 < M → DependsBefore coordTime (t 0) (fun ω ↦ decide (G₀ ω)))
    (hA : ∀ s < M, DependsBefore coordTime (t s) (fun ω ↦ decide (A s ω)))
    (hE : ∀ s < M, DependsLe coordTime (t s) (fun ω ↦ decide (E s ω)))
    (hcond : ∀ s < M, ∀ ω, A s ω →
      q₀ ≤ avgCoords p (Finset.univ.filter fun x ↦ coordTime x = t s)
        (fun σ ↦ if E s σ then 1 else 0) ω) :
    prodProb p (fun ω ↦
      G₀ ω ∧ L₀ ≤ ((Finset.range M).filter fun s ↦ A s ω).card ∧
        ∀ s < M, A s ω → ¬ E s ω) ≤
      (1 - q₀) ^ L₀ * prodProb p G₀ := by
  by_cases hLM : L₀ ≤ M
  · have hstep := prodExpect_prod_stepWeight_le hp0 hp1 coordTime (α := 0) (p₀ := q₀)
      le_rfl zero_le_one hq₀1.le (G₀ := G₀) M t A E ht_mono hG₀ hA hE hcond
    simp only [sub_zero, one_mul] at hstep
    have hbase_pos : 0 < 1 - q₀ := by linarith
    have hbase_le1 : 1 - q₀ ≤ 1 := by linarith
    let Bad : (ι → Bool) → Prop := fun ω ↦
      G₀ ω ∧ L₀ ≤ ((Finset.range M).filter fun s ↦ A s ω).card ∧
        ∀ s < M, A s ω → ¬ E s ω
    have hpoint : ∀ ω,
        (1 - q₀) ^ (M - L₀) * (if Bad ω then 1 else 0) ≤
          (if G₀ ω then 1 else 0) *
            ∏ s ∈ Finset.range M, stepWeight 0 q₀ (A s) (E s) ω := by
      intro ω
      by_cases hbad : Bad ω
      · rcases hbad with ⟨hG, hcardA, hnoE⟩
        have hb : Bad ω := ⟨hG, hcardA, hnoE⟩
        simp only [hb, hG, ↓reduceIte, mul_one, one_mul]
        have hprod_eq : (∏ s ∈ Finset.range M, stepWeight 0 q₀ (A s) (E s) ω) =
            (1 - q₀) ^ ((Finset.range M).filter fun s ↦ ¬ A s ω).card := by
          rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range M) (fun s ↦ A s ω)]
          have h1 : (∏ s ∈ (Finset.range M).filter (fun s ↦ A s ω),
              stepWeight 0 q₀ (A s) (E s) ω) = 1 := by
            refine Finset.prod_eq_one fun s hs ↦ ?_
            rcases Finset.mem_filter.mp hs with ⟨hsM, hAs⟩
            have hnotE := hnoE s (Finset.mem_range.mp hsM) hAs
            dsimp [stepWeight]; simp [hAs, hnotE]
          have h2 : (∏ s ∈ (Finset.range M).filter (fun s ↦ ¬ A s ω),
              stepWeight 0 q₀ (A s) (E s) ω) =
              (1 - q₀) ^ ((Finset.range M).filter fun s ↦ ¬ A s ω).card := by
            calc (∏ s ∈ (Finset.range M).filter (fun s ↦ ¬ A s ω),
                  stepWeight 0 q₀ (A s) (E s) ω)
                = ∏ _s ∈ (Finset.range M).filter (fun s ↦ ¬ A s ω), (1 - q₀) := by
                  refine Finset.prod_congr rfl fun s hs ↦ ?_
                  have hnotA := (Finset.mem_filter.mp hs).2
                  dsimp [stepWeight]; simp [hnotA]
              _ = (1 - q₀) ^ ((Finset.range M).filter fun s ↦ ¬ A s ω).card := by simp
          rw [h1, one_mul, h2]
        rw [hprod_eq]
        have hpart := Finset.card_filter_add_card_filter_not (s := Finset.range M) (fun s ↦ A s ω)
        rw [Finset.card_range] at hpart
        exact pow_le_pow_of_le_one hbase_pos.le hbase_le1 (by omega)
      · simp only [hbad, ↓reduceIte, mul_zero]
        exact mul_nonneg (by by_cases h : G₀ ω <;> simp [h])
          (Finset.prod_nonneg fun s _ ↦ stepWeight_nonneg le_rfl zero_le_one hq₀1.le _ _ ω)
    have hmul_le : (1 - q₀) ^ (M - L₀) * prodProb p Bad ≤ (1 - q₀) ^ M * prodProb p G₀ := by
      rw [prodProb_eq_prodExpect, ← prodExpect_const_mul]
      exact (prodExpect_mono hp0 hp1 hpoint).trans hstep
    have hpow_split : (1 - q₀) ^ M = (1 - q₀) ^ (M - L₀) * (1 - q₀) ^ L₀ := by
      rw [← pow_add, Nat.sub_add_cancel hLM]
    rw [hpow_split, mul_assoc] at hmul_le
    exact le_of_mul_le_mul_left hmul_le (pow_pos hbase_pos (M - L₀))
  · have hempty : prodProb p (fun ω ↦
        G₀ ω ∧ L₀ ≤ ((Finset.range M).filter fun s ↦ A s ω).card ∧
          ∀ s < M, A s ω → ¬ E s ω) = 0 := by
      rw [prodProb_def]
      refine Finset.sum_eq_zero fun ω _ ↦ ?_
      have hle : ((Finset.range M).filter fun s ↦ A s ω).card ≤ M :=
        (Finset.card_filter_le _ _).trans (by simp)
      have hfalse : ¬ (G₀ ω ∧ L₀ ≤ ((Finset.range M).filter fun s ↦ A s ω).card ∧
          ∀ s < M, A s ω → ¬ E s ω) := fun h ↦ by have := h.2.1; omega
      simp [hfalse]
    rw [hempty]
    exact mul_nonneg (pow_nonneg (by linarith) L₀) (prodProb_nonneg hp0 hp1 G₀)

private lemma two_lt_exp_three_div_four : (2 : ℝ) ≤ Real.exp (3 / 4) := by
  have h1 : (23 / 20 : ℝ) ≤ Real.exp (3 / 20) := by
    linarith [Real.add_one_le_exp (3 / 20 : ℝ)]
  calc (2 : ℝ) ≤ (23 / 20 : ℝ) ^ 5 := by norm_num
    _ ≤ (Real.exp (3 / 20)) ^ 5 := pow_le_pow_left₀ (by norm_num) h1 5
    _ = Real.exp (3 / 4) := by rw [← Real.exp_nat_mul]; norm_num

/-- **Adapted at-most-`k`-successes Chernoff bound**: across `M` strictly increasing global rounds
`t 0 < t 1 < ⋯ < t (M - 1)`, if `A s` depends only on coordinates before `t s`, `E s` depends only
on coordinates up to `t s`, conditional on coordinates before `t s` the round-`t s` success
probability is at least `p₀ ∈ [0, 1]` whenever `A s` holds, and `k ≤ p₀ * L₀ / 2`, then the
probability that `G₀` (`DependsBefore (t 0)`) holds together with at least `L₀` active rounds `A s`
and at most `k` successes `A s ∧ E s` is at most `exp (- p₀ * L₀ / 8) * prodProb p G₀`. -/
theorem prodProb_adapted_le_succ_le_exp {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1) (coordTime : ι → ℕ)
    {M L₀ k : ℕ} {p₀ : ℝ} (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ ≤ 1)
    (hk_mu : (k : ℝ) ≤ p₀ * (L₀ : ℝ) / 2)
    {G₀ : (ι → Bool) → Prop} [DecidablePred G₀]
    (t : ℕ → ℕ) (A E : ℕ → (ι → Bool) → Prop)
    [∀ s, DecidablePred (A s)] [∀ s, DecidablePred (E s)]
    (ht_mono : ∀ s, s + 1 < M → t s < t (s + 1))
    (hG₀ : 0 < M → DependsBefore coordTime (t 0) (fun ω ↦ decide (G₀ ω)))
    (hA : ∀ s < M, DependsBefore coordTime (t s) (fun ω ↦ decide (A s ω)))
    (hE : ∀ s < M, DependsLe coordTime (t s) (fun ω ↦ decide (E s ω)))
    (hcond : ∀ s < M, ∀ ω, A s ω →
      p₀ ≤ avgCoords p (Finset.univ.filter fun x ↦ coordTime x = t s)
        (fun σ ↦ if E s σ then 1 else 0) ω) :
    prodProb p (fun ω ↦
      G₀ ω ∧ L₀ ≤ ((Finset.range M).filter fun s ↦ A s ω).card ∧
        ((Finset.range M).filter fun s ↦ A s ω ∧ E s ω).card ≤ k) ≤
      Real.exp (-p₀ * (L₀ : ℝ) / 8) * prodProb p G₀ := by
  by_cases hLM : L₀ ≤ M
  · have hstep := prodExpect_prod_stepWeight_le hp0 hp1 coordTime (α := 1 / 2) (p₀ := p₀)
      (by norm_num) (by norm_num) hp₀1 (G₀ := G₀) M t A E ht_mono hG₀ hA hE hcond
    have h1_half : (1 : ℝ) - (1 - 1 / 2) * p₀ = 1 - p₀ / 2 := by ring
    rw [h1_half] at hstep
    have hbase_pos : 0 < 1 - p₀ / 2 := by linarith
    have hbase_le1 : 1 - p₀ / 2 ≤ 1 := by linarith
    let Bad : (ι → Bool) → Prop := fun ω ↦
      G₀ ω ∧ L₀ ≤ ((Finset.range M).filter fun s ↦ A s ω).card ∧
        ((Finset.range M).filter fun s ↦ A s ω ∧ E s ω).card ≤ k
    have hpoint : ∀ ω,
        (1 / 2 : ℝ) ^ k * (1 - p₀ / 2) ^ (M - L₀) * (if Bad ω then 1 else 0) ≤
          (if G₀ ω then 1 else 0) *
            ∏ s ∈ Finset.range M, stepWeight (1 / 2) p₀ (A s) (E s) ω := by
      intro ω
      by_cases hbad : Bad ω
      · rcases hbad with ⟨hG, hcardA, hcardE⟩
        have hb : Bad ω := ⟨hG, hcardA, hcardE⟩
        simp only [hb, hG, ↓reduceIte, mul_one, one_mul]
        rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range M) (fun s ↦ A s ω)]
        have h_inA : (∏ s ∈ (Finset.range M).filter (fun s ↦ A s ω),
            stepWeight (1 / 2) p₀ (A s) (E s) ω) ≥ (1 / 2 : ℝ) ^ k := by
          let S_A := (Finset.range M).filter (fun s ↦ A s ω)
          rw [← Finset.prod_filter_mul_prod_filter_not S_A (fun s ↦ E s ω)]
          have h_AE : S_A.filter (fun s ↦ E s ω) =
              (Finset.range M).filter (fun s ↦ A s ω ∧ E s ω) := by
            ext s; simp [S_A, and_assoc]
          have h1 : (∏ s ∈ S_A.filter (fun s ↦ E s ω),
              stepWeight (1 / 2) p₀ (A s) (E s) ω) =
              (1 / 2 : ℝ) ^ ((Finset.range M).filter fun s ↦ A s ω ∧ E s ω).card := by
            rw [h_AE]
            calc (∏ s ∈ (Finset.range M).filter (fun s ↦ A s ω ∧ E s ω),
                  stepWeight (1 / 2) p₀ (A s) (E s) ω)
                = ∏ _s ∈ (Finset.range M).filter (fun s ↦ A s ω ∧ E s ω), (1 / 2 : ℝ) := by
                  refine Finset.prod_congr rfl fun s hs ↦ ?_
                  rcases (Finset.mem_filter.mp hs).2 with ⟨hAs, hEs⟩
                  dsimp [stepWeight]; simp [hAs, hEs]
              _ = _ := by simp
          have h2 : (∏ s ∈ S_A.filter (fun s ↦ ¬ E s ω),
              stepWeight (1 / 2) p₀ (A s) (E s) ω) = 1 := by
            refine Finset.prod_eq_one fun s hs ↦ ?_
            rcases Finset.mem_filter.mp hs with ⟨hsA, hnotE⟩
            have hAs := (Finset.mem_filter.mp hsA).2
            dsimp [stepWeight]; simp [hAs, hnotE]
          rw [h1, h2, mul_one]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hcardE
        have h_notA : (∏ s ∈ (Finset.range M).filter (fun s ↦ ¬ A s ω),
            stepWeight (1 / 2) p₀ (A s) (E s) ω) ≥ (1 - p₀ / 2) ^ (M - L₀) := by
          have heq : (∏ s ∈ (Finset.range M).filter (fun s ↦ ¬ A s ω),
              stepWeight (1 / 2) p₀ (A s) (E s) ω) =
              (1 - p₀ / 2) ^ ((Finset.range M).filter fun s ↦ ¬ A s ω).card := by
            calc (∏ s ∈ (Finset.range M).filter (fun s ↦ ¬ A s ω),
                  stepWeight (1 / 2) p₀ (A s) (E s) ω)
                = ∏ _s ∈ (Finset.range M).filter (fun s ↦ ¬ A s ω), (1 - p₀ / 2) := by
                  refine Finset.prod_congr rfl fun s hs ↦ ?_
                  have hnotA := (Finset.mem_filter.mp hs).2
                  dsimp [stepWeight]; simp [hnotA]; ring
              _ = _ := by simp
          rw [heq]
          have hpart := Finset.card_filter_add_card_filter_not (s := Finset.range M) (fun s ↦ A s ω)
          rw [Finset.card_range] at hpart
          exact pow_le_pow_of_le_one hbase_pos.le hbase_le1 (by omega)
        have h_inA_nn : 0 ≤ ∏ s ∈ (Finset.range M).filter (fun s ↦ A s ω),
            stepWeight (1 / 2) p₀ (A s) (E s) ω :=
          le_trans (pow_nonneg (by norm_num) k) h_inA
        exact mul_le_mul h_inA h_notA (pow_nonneg hbase_pos.le _) h_inA_nn
      · simp only [hbad, ↓reduceIte, mul_zero]
        exact mul_nonneg (by by_cases h : G₀ ω <;> simp [h])
          (Finset.prod_nonneg fun s _ ↦
            stepWeight_nonneg (by norm_num) (by norm_num) hp₀1 _ _ ω)
    have hmul_le :
        (1 / 2 : ℝ) ^ k * (1 - p₀ / 2) ^ (M - L₀) * prodProb p Bad ≤
          (1 - p₀ / 2) ^ M * prodProb p G₀ := by
      rw [prodProb_eq_prodExpect, ← prodExpect_const_mul]
      exact (prodExpect_mono hp0 hp1 hpoint).trans hstep
    have hpow_split : (1 - p₀ / 2) ^ M = (1 - p₀ / 2) ^ (M - L₀) * (1 - p₀ / 2) ^ L₀ := by
      rw [← pow_add, Nat.sub_add_cancel hLM]
    rw [hpow_split] at hmul_le
    have hcancel : (1 / 2 : ℝ) ^ k * prodProb p Bad ≤ (1 - p₀ / 2) ^ L₀ * prodProb p G₀ := by
      have hpos : 0 < (1 - p₀ / 2) ^ (M - L₀) := pow_pos hbase_pos _
      have hrew : (1 - p₀ / 2) ^ (M - L₀) * ((1 / 2 : ℝ) ^ k * prodProb p Bad) ≤
          (1 - p₀ / 2) ^ (M - L₀) * ((1 - p₀ / 2) ^ L₀ * prodProb p G₀) := by
        linarith
      exact le_of_mul_le_mul_left hrew hpos
    have hbound_prob : prodProb p Bad ≤ 2 ^ k * (1 - p₀ / 2) ^ L₀ * prodProb p G₀ := by
      have hinv : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by
        rw [← mul_pow]; norm_num
      have hmul := mul_le_mul_of_nonneg_left hcancel (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k)
      calc prodProb p Bad = (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k * prodProb p Bad := by
            rw [hinv, one_mul]
        _ = (2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ k * prodProb p Bad) := by ring
        _ ≤ (2 : ℝ) ^ k * ((1 - p₀ / 2) ^ L₀ * prodProb p G₀) := hmul
        _ = 2 ^ k * (1 - p₀ / 2) ^ L₀ * prodProb p G₀ := by ring
    refine hbound_prob.trans (mul_le_mul_of_nonneg_right ?_ (prodProb_nonneg hp0 hp1 G₀))
    have h2_pow : (2 : ℝ) ^ k ≤ Real.exp ((3 / 4 : ℝ) * (k : ℝ)) := by
      calc (2 : ℝ) ^ k ≤ (Real.exp (3 / 4)) ^ k :=
            pow_le_pow_left₀ (by norm_num) two_lt_exp_three_div_four k
        _ = Real.exp ((3 / 4 : ℝ) * (k : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have h1_pow : (1 - p₀ / 2) ^ L₀ ≤ Real.exp (-(p₀ / 2) * (L₀ : ℝ)) := by
      have hle : 1 - p₀ / 2 ≤ Real.exp (-(p₀ / 2)) := by
        linarith [Real.add_one_le_exp (-(p₀ / 2))]
      calc (1 - p₀ / 2) ^ L₀ ≤ (Real.exp (-(p₀ / 2))) ^ L₀ :=
            pow_le_pow_left₀ hbase_pos.le hle L₀
        _ = Real.exp (-(p₀ / 2) * (L₀ : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    calc (2 : ℝ) ^ k * (1 - p₀ / 2) ^ L₀
        ≤ Real.exp ((3 / 4 : ℝ) * (k : ℝ)) * Real.exp (-(p₀ / 2) * (L₀ : ℝ)) :=
          mul_le_mul h2_pow h1_pow (pow_nonneg hbase_pos.le L₀) (Real.exp_nonneg _)
      _ = Real.exp ((3 / 4 : ℝ) * (k : ℝ) + -(p₀ / 2) * (L₀ : ℝ)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-p₀ * (L₀ : ℝ) / 8) := Real.exp_le_exp.mpr (by linarith)
  · have hempty : prodProb p (fun ω ↦
        G₀ ω ∧ L₀ ≤ ((Finset.range M).filter fun s ↦ A s ω).card ∧
          ((Finset.range M).filter fun s ↦ A s ω ∧ E s ω).card ≤ k) = 0 := by
      rw [prodProb_def]
      refine Finset.sum_eq_zero fun ω _ ↦ ?_
      have hle : ((Finset.range M).filter fun s ↦ A s ω).card ≤ M :=
        (Finset.card_filter_le _ _).trans (by simp)
      have hfalse : ¬ (G₀ ω ∧ L₀ ≤ ((Finset.range M).filter fun s ↦ A s ω).card ∧
          ((Finset.range M).filter fun s ↦ A s ω ∧ E s ω).card ≤ k) := fun h ↦ by
        have := h.2.1; omega
      simp [hfalse]
    rw [hempty]
    exact mul_nonneg (Real.exp_nonneg _) (prodProb_nonneg hp0 hp1 G₀)

end Papers.arxiv_2209_13423
end
