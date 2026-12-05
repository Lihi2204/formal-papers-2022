module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Salez, "Universality of cutoff for
   exclusion with reservoirs", arXiv:2201.03463, https://arxiv.org/abs/2201.03463, DOI:
   https://doi.org/10.1214/22-aop1600. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.InteractingParticleSystem.JumpGenerator
public import PaperLib.Probability.MarkovProcess.ContinuousMixing
public import PaperLib.Probability.MarkovProcess.ReversibleSpectralGap
public import PaperLib.Probability.MixingCutoff.Continuous
public import Papers.arxiv_2201_03463.NetworkSpectrum
public import Papers.arxiv_2201_03463.Perturbation

/-!
# Exclusion Process with Reservoirs: Generator, Reversibility, and Mixing Times

Formalizes Section 1.1 and the deterministic graphical-step core of Section 3.1 of Justin Salez,
*Universality of cutoff for exclusion with reservoirs* (`arXiv:2201.03463`,
`draft.tex`, lines 177–204 and 515–545):

1. **Configuration updates**: `swapCfg` ($x^{i \leftrightarrow j}$), `setCfg` ($x^{i, b}$),
   commutation with `perturbMap`, and product Bernoulli invariance/detailed balance.
2. **Exclusion generator, reversibility, semigroup, and mixing times**: `exclRate`,
   `exclGenerator`, `exclOp`, `exclGenerator_mulVec_apply`, `isMarkovGenerator_exclGenerator`,
   `isReversibleGenerator_exclGenerator`, `exclSemigroup`, `exclTransition`, and the discrepancy
   profiles and mixing times (`exclMixTime`, `exclSepMixTime`, `exclKlMixTime`, `exclL2MixTime`,
   `exclLinfMixTime`).
3. **Deterministic graphical transition map**: `GraphEvent`, `graphicalStep`, `graphicalFold`,
   `graphicalFold_perturbMap`, `graphClockRate`, `eventDist`, `boolBitDist`, and
   `sum_eventDist_boolBitDist_graphicalStep` matching `Matrix.uniformizedChain`.

## Main declarations

- `swapCfg`, `setCfg`, `swapCfg_perturbMap`, `setCfg_perturbMap`, `bernoulliProdDist_swapCfg`,
  `mul_bernoulliProdDist_setCfg`.
- `exclRate`, `exclGenerator`, `exclOp`, `exclGenerator_mulVec_apply`,
  `isMarkovGenerator_exclGenerator`, `isReversibleGenerator_exclGenerator`, `exclSemigroup`,
  `exclTransition`, `exclMaxTvDist`, `exclMixTime`, `exclMaxSepDist`, `exclMaxKlDiv`,
  `exclMaxL2Div`, `exclMaxLinfDiv`, `exclSepMixTime`, `exclKlMixTime`, `exclL2MixTime`,
  `exclLinfMixTime`.
- `GraphEvent`, `graphEventEquiv`, `graphicalStep`, `graphicalStep_perturbMap`, `graphicalFold`,
  `graphicalFold_perturbMap`, `graphClockRate`, `eventDist`, `boolBitDist`,
  `sum_eventDist_boolBitDist_graphicalStep`.

## Source correspondence

- `draft.tex` (`arXiv:2201.03463`):
  - Section 1.1 (`lines 177–204`, `\label{def:mixing}`): `swapCfg`, `setCfg`, `exclRate`,
    `exclGenerator`, `exclOp`, `exclGenerator_mulVec_apply`, `isMarkovGenerator_exclGenerator`,
    `isReversibleGenerator_exclGenerator`, `exclSemigroup`, `exclTransition`, `exclMaxTvDist`,
    `exclMixTime`, `exclSepMixTime`, `exclKlMixTime`, `exclL2MixTime`, `exclLinfMixTime`.
  - Section 3.1 (`lines 515–545`, `\label{def:X}`, `\label{perturbation}`): `GraphEvent`,
    `graphicalStep`, `graphicalStep_perturbMap`, `graphicalFold`, `graphicalFold_perturbMap`,
    `graphClockRate`, `eventDist`, `boolBitDist`, `sum_eventDist_boolBitDist_graphicalStep`.

-/

@[expose] public section

namespace Papers.arxiv_2201_03463

noncomputable section

open scoped BigOperators Matrix NNReal ENNReal Topology
open Filter Finset ProbabilityTheory

/-! ### 1. Configuration updates and Bernoulli detailed balance -/

section ConfigurationUpdates

variable {V : Type*} [DecidableEq V]

/-- Exchange the coordinates `i` and `j` of a binary configuration `x : V → Bool` (`x^{i ↔ j}`). -/
def swapCfg (i j : V) (x : V → Bool) : V → Bool := x ∘ Equiv.swap i j

/-- Definitional expansion of `swapCfg`. -/
theorem swapCfg_def (i j : V) (x : V → Bool) : swapCfg i j x = x ∘ Equiv.swap i j := rfl

/-- Coordinate evaluation of `swapCfg i j x`. -/
@[simp, grind =]
theorem swapCfg_apply (i j k : V) (x : V → Bool) :
    swapCfg i j x k = if k = i then x j else if k = j then x i else x k := by
  simp only [swapCfg, Function.comp_apply, Equiv.swap_apply_def]
  split_ifs <;> rfl

/-- Swapping a site with itself leaves the configuration unchanged. -/
@[simp, grind =]
theorem swapCfg_self (i : V) (x : V → Bool) : swapCfg i i x = x := by
  ext k; simp only [swapCfg_apply]; split_ifs with h <;> simp [h]

/-- Symmetry of `swapCfg` in its two site arguments. -/
theorem swapCfg_comm (i j : V) (x : V → Bool) : swapCfg i j x = swapCfg j i x := by
  ext k; simp [swapCfg, Equiv.swap_comm]

/-- `swapCfg i j` is an involution on `V → Bool`. -/
@[simp, grind =]
theorem swapCfg_involutive (i j : V) (x : V → Bool) : swapCfg i j (swapCfg i j x) = x := by
  ext k; simp [swapCfg]

/-- Equivalence `swapCfg i j x = y ↔ x = swapCfg i j y`. -/
theorem swapCfg_eq_iff (i j : V) (x y : V → Bool) : swapCfg i j x = y ↔ x = swapCfg i j y :=
  ⟨fun h ↦ by rw [← h, swapCfg_involutive], fun h ↦ by rw [h, swapCfg_involutive]⟩

/-- Reset coordinate `i` of a binary configuration `x : V → Bool` to `b : Bool` (`x^{i, b}`). -/
def setCfg (i : V) (b : Bool) (x : V → Bool) : V → Bool := Function.update x i b

/-- Definitional expansion of `setCfg`. -/
theorem setCfg_def (i : V) (b : Bool) (x : V → Bool) : setCfg i b x = Function.update x i b := rfl

/-- Evaluation of `setCfg i b x` at the updated site `i`. -/
@[simp, grind =]
theorem setCfg_apply_self (i : V) (b : Bool) (x : V → Bool) : setCfg i b x i = b := by
  simp [setCfg]

/-- Evaluation of `setCfg i b x` at any site `k ≠ i`. -/
@[simp, grind =]
theorem setCfg_apply_of_ne {i k : V} (h : k ≠ i) (b : Bool) (x : V → Bool) :
    setCfg i b x k = x k := by
  simp [setCfg, h]

/-- Idempotence of updating the same coordinate twice. -/
@[simp, grind =]
theorem setCfg_idem (i : V) (b₁ b₂ : Bool) (x : V → Bool) :
    setCfg i b₂ (setCfg i b₁ x) = setCfg i b₂ x := by
  simp [setCfg]

/-- Updating site `i` to its existing value `x i` leaves `x` unchanged. -/
@[simp, grind =]
theorem setCfg_eq_self (i : V) (x : V → Bool) : setCfg i (x i) x = x := by
  simp [setCfg]

/-- `swapCfg i j` commutes with `perturbMap`. -/
theorem swapCfg_perturbMap (i j : V) (xStar y z : V → Bool) :
    swapCfg i j (perturbMap xStar y z) =
      perturbMap (swapCfg i j xStar) (swapCfg i j y) (swapCfg i j z) := by
  ext k; simp [swapCfg]

/-- Single-site `setCfg` identity for `perturbMap` when `z` is simultaneously cleared at `i`. -/
theorem setCfg_perturbMap (i : V) (b : Bool) (xStar y z : V → Bool) :
    setCfg i b (perturbMap xStar y z) =
      perturbMap (setCfg i b xStar) (setCfg i false y) (setCfg i false z) := by
  ext k; by_cases hk : k = i <;> simp [hk]

/-- Product Bernoulli measure `bernoulliProdDist V ρ` is invariant under coordinate swaps. -/
theorem bernoulliProdDist_swapCfg [Fintype V] (ρ : ℝ) (i j : V) (x : V → Bool) :
    bernoulliProdDist V ρ (swapCfg i j x) = bernoulliProdDist V ρ x := by
  simp only [bernoulliProdDist_apply, swapCfg]
  exact Fintype.prod_equiv (Equiv.swap i j) _ _ fun _ ↦ rfl

/-- Detailed-balance ratio identity for single-site resampling under `bernoulliProdDist V ρ`. -/
theorem mul_bernoulliProdDist_setCfg [Fintype V] (ρ : ℝ) (i : V) {x y : V → Bool}
    (hx : x i = false) (hy : y = setCfg i true x) :
    ρ * bernoulliProdDist V ρ x = (1 - ρ) * bernoulliProdDist V ρ y := by
  have hx_prod := Finset.mul_prod_erase Finset.univ
    (fun k : V ↦ if x k then ρ else 1 - ρ) (Finset.mem_univ i)
  have hy_prod := Finset.mul_prod_erase Finset.univ
    (fun k : V ↦ if y k then ρ else 1 - ρ) (Finset.mem_univ i)
  have herase :
      (∏ k ∈ Finset.univ.erase i, if y k then ρ else 1 - ρ) =
        ∏ k ∈ Finset.univ.erase i, if x k then ρ else 1 - ρ :=
    Finset.prod_congr rfl fun k hk ↦ by
      rw [hy, setCfg_apply_of_ne (Finset.ne_of_mem_erase hk)]
  have hyi : y i = true := by rw [hy, setCfg_apply_self]
  rw [bernoulliProdDist_apply, bernoulliProdDist_apply, ← hx_prod, ← hy_prod, hx, hyi, herase]
  simp only [Bool.false_eq_true, ↓reduceIte]
  ring

end ConfigurationUpdates

/-! ### 2. Exclusion generator, reversibility, semigroup, and mixing times -/

section GeneratorAndMixing

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Jump rate kernel `exclRate G ρ x y` of the exclusion process with reservoir density `ρ` on
network `G`. -/
def exclRate (G : ReservoirNetwork V) (ρ : ℝ) (x y : V → Bool) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, G.c i j * (if swapCfg i j x = y then 1 else 0) +
    ∑ i : V, G.κ i *
      (ρ * (if setCfg i true x = y then 1 else 0) +
        (1 - ρ) * (if setCfg i false x = y then 1 else 0))

/-- Definitional expansion of `exclRate`. -/
theorem exclRate_def (G : ReservoirNetwork V) (ρ : ℝ) (x y : V → Bool) :
    exclRate G ρ x y =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, G.c i j * (if swapCfg i j x = y then 1 else 0) +
        ∑ i : V, G.κ i *
          (ρ * (if setCfg i true x = y then 1 else 0) +
            (1 - ρ) * (if setCfg i false x = y then 1 else 0)) := rfl

/-- When `0 ≤ ρ ∧ ρ ≤ 1`, `exclRate G ρ` is nonnegative everywhere. -/
theorem exclRate_nonneg (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (x y : V → Bool) : 0 ≤ exclRate G ρ x y := by
  rw [exclRate_def]
  refine add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (G.c_nonneg i j) (by split_ifs <;> norm_num)))
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (G.κ_nonneg i) (add_nonneg
      (mul_nonneg h0 (by split_ifs <;> norm_num))
      (mul_nonneg (sub_nonneg.mpr h1) (by split_ifs <;> norm_num))))

/-- Infinitesimal generator matrix `exclGenerator G ρ` (`\mathcal{L}`) of the exclusion process
with reservoir density `ρ` on `G`. -/
def exclGenerator (G : ReservoirNetwork V) (ρ : ℝ) : Matrix (V → Bool) (V → Bool) ℝ :=
  ProbabilityTheory.jumpRateMatrix (exclRate G ρ)

/-- Definitional expansion of `exclGenerator`. -/
theorem exclGenerator_def (G : ReservoirNetwork V) (ρ : ℝ) :
    exclGenerator G ρ = ProbabilityTheory.jumpRateMatrix (exclRate G ρ) := rfl

/-- Observable action `(exclOp G ρ f) x` matching equation (1) of Section 1.1:
`(1/2) ∑_{i,j} c(i,j)[f(x^{i↔j}) - f(x)] + ∑_i κ(i)[ρ f(x^{i,1}) + (1-ρ) f(x^{i,0}) - f(x)]`. -/
def exclOp (G : ReservoirNetwork V) (ρ : ℝ) (f : (V → Bool) → ℝ) (x : V → Bool) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, G.c i j * (f (swapCfg i j x) - f x) +
    ∑ i : V, G.κ i * (ρ * f (setCfg i true x) + (1 - ρ) * f (setCfg i false x) - f x)

/-- Definitional expansion of `exclOp`. -/
theorem exclOp_def (G : ReservoirNetwork V) (ρ : ℝ) (f : (V → Bool) → ℝ) (x : V → Bool) :
    exclOp G ρ f x =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, G.c i j * (f (swapCfg i j x) - f x) +
        ∑ i : V, G.κ i *
          (ρ * f (setCfg i true x) + (1 - ρ) * f (setCfg i false x) - f x) := rfl

/-- Matrix-vector action of `exclGenerator G ρ` coincides with `exclOp G ρ`. -/
theorem exclGenerator_mulVec_apply (G : ReservoirNetwork V) (ρ : ℝ) (f : (V → Bool) → ℝ)
    (x : V → Bool) :
    (exclGenerator G ρ *ᵥ f) x = exclOp G ρ f x := by
  rw [exclGenerator_def, ProbabilityTheory.jumpRateMatrix_mulVec,
    ProbabilityTheory.jumpGenerator_apply, exclOp_def]
  have hterm (y : V → Bool) :
      exclRate G ρ x y * (f y - f x) =
        (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
            (if y = swapCfg i j x then G.c i j * (f (swapCfg i j x) - f x) else 0) +
          ∑ i : V,
            ((if y = setCfg i true x then G.κ i * ρ * (f (setCfg i true x) - f x) else 0) +
             (if y = setCfg i false x then
                G.κ i * (1 - ρ) * (f (setCfg i false x) - f x) else 0)) := by
    rw [exclRate_def, add_mul, mul_assoc, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h : swapCfg i j x = y
      · subst h; simp
      · simp [h, Ne.symm h]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h1 : setCfg i true x = y <;> by_cases h0 : setCfg i false x = y
      · exfalso
        have htf := congrFun (h1.trans h0.symm) i
        simp at htf
      · subst h1; simp [h0, Ne.symm h0]
      · subst h0; simp [h1, Ne.symm h1]
      · simp [h1, h0, Ne.symm h1, Ne.symm h0]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  · congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by simp
  · rw [Finset.sum_comm (f := fun y i ↦
        if y = setCfg i true x then G.κ i * ρ * (f (setCfg i true x) - f x) else 0),
      Finset.sum_comm (f := fun y i ↦
        if y = setCfg i false x then G.κ i * (1 - ρ) * (f (setCfg i false x) - f x) else 0),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring

/-- For `0 ≤ ρ ≤ 1`, `exclGenerator G ρ` is a Markov generator. -/
theorem isMarkovGenerator_exclGenerator (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 ≤ ρ)
    (h1 : ρ ≤ 1) : (exclGenerator G ρ).IsMarkovGenerator :=
  (Matrix.isMarkovGenerator_jumpRateMatrix_iff (exclRate G ρ)).mpr
    (hasNonnegOffDiag_of_nonneg (exclRate_nonneg G h0 h1))

private lemma exclRate_detailed_balance (G : ReservoirNetwork V) (ρ : ℝ) {x y : V → Bool}
    (hxy : x ≠ y) :
    bernoulliProdDist V ρ x * exclRate G ρ x y = bernoulliProdDist V ρ y * exclRate G ρ y x := by
  set π := bernoulliProdDist V ρ
  have hswap (i j : V) :
      π x * (G.c i j * (if swapCfg i j x = y then 1 else 0)) =
        π y * (G.c i j * (if swapCfg i j y = x then 1 else 0)) := by
    by_cases h : swapCfg i j x = y
    · have h' : swapCfg i j y = x := ((swapCfg_eq_iff i j x y).mp h).symm
      have hpi : π y = π x := by rw [← h]; exact bernoulliProdDist_swapCfg ρ i j x
      simp [h, h', hpi]
    · have h' : swapCfg i j y ≠ x := fun hc ↦ h ((swapCfg_eq_iff i j x y).mpr hc.symm)
      simp [h, h']
  have hres (i : V) :
      π x * (G.κ i * (ρ * (if setCfg i true x = y then 1 else 0) +
          (1 - ρ) * (if setCfg i false x = y then 1 else 0))) =
        π y * (G.κ i * (ρ * (if setCfg i true y = x then 1 else 0) +
          (1 - ρ) * (if setCfg i false y = x then 1 else 0))) := by
    by_cases hrest : ∀ k : V, k ≠ i → x k = y k
    · cases hx : x i <;> cases hy : y i
      · exfalso; apply hxy; ext k; by_cases hk : k = i
        · subst hk; rw [hx, hy]
        · exact hrest k hk
      · have hy_eq : y = setCfg i true x := by
          ext k; by_cases hk : k = i
          · subst hk; simp [hy]
          · simp [hk, (hrest k hk).symm]
        have hx_eq : x = setCfg i false y := by
          ext k; by_cases hk : k = i
          · subst hk; simp [hx]
          · simp [hk, hrest k hk]
        have h1 : setCfg i false x ≠ y := fun hc ↦ by
          have := congrFun hc i; simp [hy] at this
        have h2 : setCfg i true y ≠ x := fun hc ↦ by
          have := congrFun hc i; simp [hx] at this
        simp only [hy_eq.symm, hx_eq.symm, ↓reduceIte, h1, h2, mul_one, mul_zero, add_zero,
          zero_add]
        have hbal := mul_bernoulliProdDist_setCfg ρ i hx hy_eq
        change π x * (G.κ i * ρ) = π y * (G.κ i * (1 - ρ))
        linear_combination G.κ i * hbal
      · have hx_eq : x = setCfg i true y := by
          ext k; by_cases hk : k = i
          · subst hk; simp [hx]
          · simp [hk, hrest k hk]
        have hy_eq : y = setCfg i false x := by
          ext k; by_cases hk : k = i
          · subst hk; simp [hy]
          · simp [hk, (hrest k hk).symm]
        have h1 : setCfg i true x ≠ y := fun hc ↦ by
          have := congrFun hc i; simp [hy] at this
        have h2 : setCfg i false y ≠ x := fun hc ↦ by
          have := congrFun hc i; simp [hx] at this
        simp only [hy_eq.symm, hx_eq.symm, ↓reduceIte, h1, h2, mul_one, mul_zero, add_zero,
          zero_add]
        have hbal := mul_bernoulliProdDist_setCfg ρ i hy hx_eq
        change π x * (G.κ i * (1 - ρ)) = π y * (G.κ i * ρ)
        linear_combination -(G.κ i * hbal)
      · exfalso; apply hxy; ext k; by_cases hk : k = i
        · subst hk; rw [hx, hy]
        · exact hrest k hk
    · push Not at hrest
      obtain ⟨k, hki, hk_ne⟩ := hrest
      have h1 : setCfg i true x ≠ y := fun hc ↦ hk_ne (by simpa [hki] using congrFun hc k)
      have h2 : setCfg i false x ≠ y := fun hc ↦ hk_ne (by simpa [hki] using congrFun hc k)
      have h3 : setCfg i true y ≠ x := fun hc ↦ hk_ne (by simpa [hki] using (congrFun hc k).symm)
      have h4 : setCfg i false y ≠ x := fun hc ↦ hk_ne (by simpa [hki] using (congrFun hc k).symm)
      simp [h1, h2, h3, h4]
  rw [exclRate_def, exclRate_def, mul_add, mul_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [mul_left_comm (π x), mul_left_comm (π y)]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hswap i j
  · rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hres i

/-- For `0 ≤ ρ ≤ 1`, `exclGenerator G ρ` is reversible with respect to `bernoulliProdDist V ρ`. -/
theorem isReversibleGenerator_exclGenerator (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 ≤ ρ)
    (h1 : ρ ≤ 1) : (exclGenerator G ρ).IsReversibleGenerator (bernoulliProdDist V ρ) := by
  refine ⟨isMarkovGenerator_exclGenerator G h0 h1, isProbDist_bernoulliProdDist h0 h1,
    fun x y ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; rfl
  · rw [exclGenerator_def, ProbabilityTheory.jumpRateMatrix_of_ne _ hxy,
      ProbabilityTheory.jumpRateMatrix_of_ne _ (Ne.symm hxy)]
    exact exclRate_detailed_balance G ρ hxy

/-- Stationarity `bernoulliProdDist V ρ ᵥ* exclGenerator G ρ = 0` for `0 ≤ ρ ≤ 1`. -/
theorem vecMul_bernoulliProdDist_exclGenerator (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 ≤ ρ)
    (h1 : ρ ≤ 1) : bernoulliProdDist V ρ ᵥ* exclGenerator G ρ = 0 :=
  (isReversibleGenerator_exclGenerator G h0 h1).vecMul_eq_zero

/-- Continuous-time Markov semigroup `P_t = exp(t • L)` of the exclusion process with reservoirs. -/
def exclSemigroup (G : ReservoirNetwork V) (ρ t : ℝ) : Matrix (V → Bool) (V → Bool) ℝ :=
  NormedSpace.exp (t • exclGenerator G ρ)

/-- Definitional expansion of `exclSemigroup`. -/
theorem exclSemigroup_def (G : ReservoirNetwork V) (ρ t : ℝ) :
    exclSemigroup G ρ t = NormedSpace.exp (t • exclGenerator G ρ) := rfl

/-- Transition distribution `P_t(x, ·)` starting from initial configuration `x : V → Bool`. -/
def exclTransition (G : ReservoirNetwork V) (ρ t : ℝ) (x : V → Bool) : (V → Bool) → ℝ :=
  exclSemigroup G ρ t x

/-- Definitional expansion of `exclTransition`. -/
theorem exclTransition_def (G : ReservoirNetwork V) (ρ t : ℝ) (x : V → Bool) :
    exclTransition G ρ t x = exclSemigroup G ρ t x := rfl

/-- `exclTransition G ρ t x` equals `Pi.single x 1 ᵥ* exclSemigroup G ρ t`. -/
theorem exclTransition_eq_vecMul_single (G : ReservoirNetwork V) (ρ t : ℝ) (x : V → Bool) :
    exclTransition G ρ t x = Pi.single x (1 : ℝ) ᵥ* exclSemigroup G ρ t := by
  ext y; simp [exclTransition_def, Matrix.vecMul, dotProduct, Pi.single_apply]

/-- For `0 ≤ ρ ≤ 1` and `0 ≤ t`, `exclTransition G ρ t x` is a probability distribution. -/
theorem isProbDist_exclTransition (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (x : V → Bool) :
    IsProbDist (exclTransition G ρ t x) := by
  have hS := Matrix.isStochasticMatrix_exp_smul (isMarkovGenerator_exclGenerator G h0 h1) ht
  exact ⟨hS.nonneg x, hS.row_sum x⟩

/-- Worst-case total-variation distance `max_{x} ‖P_t(x, ·) - π‖_{TV}` at time `t`. -/
def exclMaxTvDist (G : ReservoirNetwork V) (ρ t : ℝ) : ℝ :=
  (exclGenerator G ρ).ctmcMaxTvDist (bernoulliProdDist V ρ) t

/-- Definitional expansion of `exclMaxTvDist`. -/
theorem exclMaxTvDist_def (G : ReservoirNetwork V) (ρ t : ℝ) :
    exclMaxTvDist G ρ t = (exclGenerator G ρ).ctmcMaxTvDist (bernoulliProdDist V ρ) t := rfl

/-- `exclMaxTvDist G ρ t` equals
`sup'_x tvDistVec (exclTransition G ρ t x) (bernoulliProdDist V ρ)`. -/
theorem exclMaxTvDist_eq_sup' (G : ReservoirNetwork V) (ρ t : ℝ) :
    exclMaxTvDist G ρ t =
      Finset.univ.sup' Finset.univ_nonempty
        (fun x : V → Bool ↦ tvDistVec (exclTransition G ρ t x) (bernoulliProdDist V ρ)) :=
  (exclGenerator G ρ).ctmcMaxTvDist_eq_sup' (bernoulliProdDist V ρ) t

/-- Total-variation mixing time `t_mix(ε)` of the exclusion process with reservoirs
(`\label{def:mixing}`). -/
def exclMixTime (G : ReservoirNetwork V) (ρ ε : ℝ) : ℝ :=
  (exclGenerator G ρ).ctmcMixingTime (bernoulliProdDist V ρ) ε

/-- Definitional expansion of `exclMixTime`. -/
theorem exclMixTime_def (G : ReservoirNetwork V) (ρ ε : ℝ) :
    exclMixTime G ρ ε = (exclGenerator G ρ).ctmcMixingTime (bernoulliProdDist V ρ) ε := rfl

/-- Bridge between `exclMixTime` and `contProfileMixingTime (exclMaxTvDist G ρ)`. -/
theorem exclMixTime_eq_contProfileMixingTime (G : ReservoirNetwork V) (ρ ε : ℝ) :
    exclMixTime G ρ ε = contProfileMixingTime (exclMaxTvDist G ρ) ε :=
  (contProfileMixingTime_ctmcMaxTvDist (exclGenerator G ρ) (bernoulliProdDist V ρ) ε).symm

/-- Worst-case separation discrepancy `max_x sep(P_t(x, ·), π)` at time `t`. -/
def exclMaxSepDist (G : ReservoirNetwork V) (ρ t : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun x : V → Bool ↦ sepDistVec (exclTransition G ρ t x) (bernoulliProdDist V ρ))

/-- Definitional expansion of `exclMaxSepDist`. -/
theorem exclMaxSepDist_def (G : ReservoirNetwork V) (ρ t : ℝ) :
    exclMaxSepDist G ρ t =
      Finset.univ.sup' Finset.univ_nonempty
        (fun x : V → Bool ↦ sepDistVec (exclTransition G ρ t x) (bernoulliProdDist V ρ)) := rfl

/-- Worst-case Kullback–Leibler divergence `max_x d_KL(P_t(x, ·) || π)` at time `t`. -/
def exclMaxKlDiv (G : ReservoirNetwork V) (ρ t : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun x : V → Bool ↦ klDivVec (exclTransition G ρ t x) (bernoulliProdDist V ρ))

/-- Definitional expansion of `exclMaxKlDiv`. -/
theorem exclMaxKlDiv_def (G : ReservoirNetwork V) (ρ t : ℝ) :
    exclMaxKlDiv G ρ t =
      Finset.univ.sup' Finset.univ_nonempty
        (fun x : V → Bool ↦ klDivVec (exclTransition G ρ t x) (bernoulliProdDist V ρ)) := rfl

/-- Worst-case $L^2(\pi)$ Hilbert norm `max_x ‖P_t(x, ·)/π - 1‖_{L^2(π)}` at time `t`. -/
def exclMaxL2Div (G : ReservoirNetwork V) (ρ t : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun x : V → Bool ↦ l2DivVec (exclTransition G ρ t x) (bernoulliProdDist V ρ))

/-- Definitional expansion of `exclMaxL2Div`. -/
theorem exclMaxL2Div_def (G : ReservoirNetwork V) (ρ t : ℝ) :
    exclMaxL2Div G ρ t =
      Finset.univ.sup' Finset.univ_nonempty
        (fun x : V → Bool ↦ l2DivVec (exclTransition G ρ t x) (bernoulliProdDist V ρ)) := rfl

/-- Worst-case $\ell^\infty(\pi)$ supremum norm `max_x ‖P_t(x, ·)/π - 1‖_∞` at time `t`. -/
def exclMaxLinfDiv (G : ReservoirNetwork V) (ρ t : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun x : V → Bool ↦ linfDivVec (exclTransition G ρ t x) (bernoulliProdDist V ρ))

/-- Definitional expansion of `exclMaxLinfDiv`. -/
theorem exclMaxLinfDiv_def (G : ReservoirNetwork V) (ρ t : ℝ) :
    exclMaxLinfDiv G ρ t =
      Finset.univ.sup' Finset.univ_nonempty
        (fun x : V → Bool ↦ linfDivVec (exclTransition G ρ t x) (bernoulliProdDist V ρ)) := rfl

/-- Separation-distance mixing time `t_mix^{sep}(ε)` of the exclusion process with reservoirs. -/
def exclSepMixTime (G : ReservoirNetwork V) (ρ ε : ℝ) : ℝ :=
  contProfileMixingTime (exclMaxSepDist G ρ) ε

/-- Definitional expansion of `exclSepMixTime`. -/
theorem exclSepMixTime_def (G : ReservoirNetwork V) (ρ ε : ℝ) :
    exclSepMixTime G ρ ε = contProfileMixingTime (exclMaxSepDist G ρ) ε := rfl

/-- Relative-entropy mixing time `t_mix^{KL}(ε)` of the exclusion process with reservoirs. -/
def exclKlMixTime (G : ReservoirNetwork V) (ρ ε : ℝ) : ℝ :=
  contProfileMixingTime (exclMaxKlDiv G ρ) ε

/-- Definitional expansion of `exclKlMixTime`. -/
theorem exclKlMixTime_def (G : ReservoirNetwork V) (ρ ε : ℝ) :
    exclKlMixTime G ρ ε = contProfileMixingTime (exclMaxKlDiv G ρ) ε := rfl

/-- $L^2(\pi)$-mixing time `t_mix^{L^2}(ε)` of the exclusion process with reservoirs. -/
def exclL2MixTime (G : ReservoirNetwork V) (ρ ε : ℝ) : ℝ :=
  contProfileMixingTime (exclMaxL2Div G ρ) ε

/-- Definitional expansion of `exclL2MixTime`. -/
theorem exclL2MixTime_def (G : ReservoirNetwork V) (ρ ε : ℝ) :
    exclL2MixTime G ρ ε = contProfileMixingTime (exclMaxL2Div G ρ) ε := rfl

/-- Supremum-norm mixing time `t_mix^{∞}(ε)` of the exclusion process with reservoirs. -/
def exclLinfMixTime (G : ReservoirNetwork V) (ρ ε : ℝ) : ℝ :=
  contProfileMixingTime (exclMaxLinfDiv G ρ) ε

/-- Definitional expansion of `exclLinfMixTime`. -/
theorem exclLinfMixTime_def (G : ReservoirNetwork V) (ρ ε : ℝ) :
    exclLinfMixTime G ρ ε = contProfileMixingTime (exclMaxLinfDiv G ρ) ε := rfl

end GeneratorAndMixing

/-! ### 3. Deterministic graphical transition map and uniformized step -/

section DeterministicGraphical

/-- Elementary graphical clock events on vertex set `V`: an exchange between `(i, j)`, a
resampling at `i`, or an idle uniformization mark. -/
inductive GraphEvent (V : Type*) where
  | swap : V → V → GraphEvent V
  | resample : V → GraphEvent V
  | idle : GraphEvent V
  deriving DecidableEq

/-- Equivalence between `GraphEvent V` and `(V × V) ⊕ V ⊕ Unit`. -/
def graphEventEquiv (V : Type*) : GraphEvent V ≃ (V × V) ⊕ V ⊕ Unit where
  toFun
    | .swap i j => Sum.inl (i, j)
    | .resample i => Sum.inr (Sum.inl i)
    | .idle => Sum.inr (Sum.inr ())
  invFun
    | Sum.inl (i, j) => .swap i j
    | Sum.inr (Sum.inl i) => .resample i
    | Sum.inr (Sum.inr ()) => .idle
  left_inv e := by cases e <;> rfl
  right_inv s := by rcases s with ⟨i, j⟩ | i | ⟨⟩ <;> rfl

instance instFintypeGraphEvent (V : Type*) [Fintype V] : Fintype (GraphEvent V) :=
  Fintype.ofEquiv _ (graphEventEquiv V).symm

/-- Single graphical transition map `graphicalStep e u x` applying clock event `e` with fresh
Bernoulli bit `u`. -/
def graphicalStep {V : Type*} [DecidableEq V] (e : GraphEvent V) (u : Bool)
    (x : V → Bool) : V → Bool :=
  match e with
  | .swap i j => swapCfg i j x
  | .resample i => setCfg i u x
  | .idle => x

@[simp, grind =]
theorem graphicalStep_swap {V : Type*} [DecidableEq V] (i j : V) (u : Bool) (x : V → Bool) :
    graphicalStep (.swap i j) u x = swapCfg i j x := rfl

@[simp, grind =]
theorem graphicalStep_resample {V : Type*} [DecidableEq V] (i : V) (u : Bool) (x : V → Bool) :
    graphicalStep (.resample i) u x = setCfg i u x := rfl

@[simp, grind =]
theorem graphicalStep_idle {V : Type*} [DecidableEq V] (u : Bool) (x : V → Bool) :
    graphicalStep .idle u x = x := rfl

/-- Pointwise preservation of `perturbMap` under `graphicalStep`. -/
theorem graphicalStep_perturbMap {V : Type*} [DecidableEq V] (e : GraphEvent V) (u : Bool)
    (xStar y z : V → Bool) :
    graphicalStep e u (perturbMap xStar y z) =
      perturbMap (graphicalStep e u xStar) (graphicalStep e false y)
        (graphicalStep e false z) := by
  cases e with
  | swap i j => exact swapCfg_perturbMap i j xStar y z
  | resample i => exact setCfg_perturbMap i u xStar y z
  | idle => rfl

/-- The all-zero configuration `fun _ ↦ false` is fixed by `graphicalStep e false`. -/
@[simp, grind =]
theorem graphicalStep_false_const_false {V : Type*} [DecidableEq V] (e : GraphEvent V) :
    graphicalStep e false (fun _ : V ↦ false) = fun _ : V ↦ false := by
  cases e with
  | swap i j => ext k; simp [graphicalStep]
  | resample i => ext k; by_cases hk : k = i <;> simp [graphicalStep, hk]
  | idle => rfl

/-- Multi-step deterministic trajectory map `graphicalFold e u n x` applying the first `n` clock
events `(e 0, u 0), …, (e (n - 1), u (n - 1))` to initial state `x`. -/
def graphicalFold {V : Type*} [DecidableEq V] (e : ℕ → GraphEvent V) (u : ℕ → Bool) :
    ℕ → (V → Bool) → (V → Bool)
  | 0, x => x
  | n + 1, x =>
      graphicalFold (fun k ↦ e (k + 1)) (fun k ↦ u (k + 1)) n (graphicalStep (e 0) (u 0) x)

/-- Base step `graphicalFold e u 0 x = x`. -/
@[simp, grind =]
theorem graphicalFold_zero {V : Type*} [DecidableEq V] (e : ℕ → GraphEvent V) (u : ℕ → Bool)
    (x : V → Bool) : graphicalFold e u 0 x = x := rfl

/-- Recursive step of `graphicalFold`. -/
@[simp, grind =]
theorem graphicalFold_succ {V : Type*} [DecidableEq V] (e : ℕ → GraphEvent V) (u : ℕ → Bool)
    (n : ℕ) (x : V → Bool) :
    graphicalFold e u (n + 1) x =
      graphicalFold (fun k ↦ e (k + 1)) (fun k ↦ u (k + 1)) n (graphicalStep (e 0) (u 0) x) := rfl

/-- Multi-step preservation of `perturbMap` under `graphicalFold`. -/
theorem graphicalFold_perturbMap_general {V : Type*} [DecidableEq V] (e : ℕ → GraphEvent V)
    (u : ℕ → Bool) (n : ℕ) (xStar y z : V → Bool) :
    graphicalFold e u n (perturbMap xStar y z) =
      perturbMap (graphicalFold e u n xStar)
        (graphicalFold e (fun _ ↦ false) n y)
        (graphicalFold e (fun _ ↦ false) n z) := by
  induction n generalizing e u xStar y z with
  | zero => rfl
  | succ n ih =>
    simp only [graphicalFold_succ]
    rw [graphicalStep_perturbMap (e 0) (u 0) xStar y z]
    exact ih (fun k ↦ e (k + 1)) (fun k ↦ u (k + 1)) _ _ _

/-- Deterministic pathwise perturbation identity for `graphicalFold`. -/
theorem graphicalFold_perturbMap {V : Type*} [DecidableEq V] (e : ℕ → GraphEvent V)
    (u : ℕ → Bool) (n : ℕ) (xStar x : V → Bool) :
    graphicalFold e u n x =
      perturbMap (graphicalFold e u n xStar)
        (graphicalFold e (fun _ ↦ false) n x)
        (graphicalFold e (fun _ ↦ false) n (fun _ ↦ true)) := by
  have hinit : perturbMap xStar x (fun _ ↦ true) = x := by ext i; simp [perturbMap_apply]
  simpa [hinit] using graphicalFold_perturbMap_general e u n xStar x (fun _ ↦ true)

/-- The all-zero configuration is absorbing under `graphicalFold e (fun _ ↦ false)`. -/
@[simp, grind =]
theorem graphicalFold_false_const_false {V : Type*} [DecidableEq V] (e : ℕ → GraphEvent V)
    (n : ℕ) : graphicalFold e (fun _ ↦ false) n (fun _ : V ↦ false) = fun _ : V ↦ false := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih => simp [graphicalFold_succ, ih]

/-- Monotonicity of absorption at `fun _ ↦ false` along `graphicalFold`. -/
theorem graphicalFold_false_eq_of_le {V : Type*} [DecidableEq V] (e : ℕ → GraphEvent V)
    {m n : ℕ} (hmn : m ≤ n) {z : V → Bool}
    (hm : graphicalFold e (fun _ ↦ false) m z = fun _ ↦ false) :
    graphicalFold e (fun _ ↦ false) n z = fun _ ↦ false := by
  induction m generalizing e n z with
  | zero =>
    rw [graphicalFold_zero] at hm; subst hm; exact graphicalFold_false_const_false e n
  | succ m ih =>
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact ih (fun k ↦ e (k + 1)) (Nat.le_of_succ_le_succ hmn) hm

/-- Total uniformization clock rate `Λ_G = (1/2) ∑_{i,j} c(i,j) + ∑_i κ(i) + 1 > 0`. -/
def graphClockRate {V : Type*} [Fintype V] (G : ReservoirNetwork V) : ℝ≥0 :=
  ⟨(1 / 2 : ℝ) * ∑ i : V, ∑ j : V, G.c i j + ∑ i : V, G.κ i + 1, by
    have hc : 0 ≤ ∑ i : V, ∑ j : V, G.c i j :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ G.c_nonneg i j
    have hk : 0 ≤ ∑ i : V, G.κ i := Finset.sum_nonneg fun i _ ↦ G.κ_nonneg i
    linarith⟩

/-- Positivity of `graphClockRate G` as a real number. -/
theorem graphClockRate_pos {V : Type*} [Fintype V] (G : ReservoirNetwork V) :
    0 < (graphClockRate G : ℝ) := by
  change 0 < (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, G.c i j + ∑ i : V, G.κ i + 1
  have hc : 0 ≤ ∑ i : V, ∑ j : V, G.c i j :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ G.c_nonneg i j
  have hk : 0 ≤ ∑ i : V, G.κ i := Finset.sum_nonneg fun i _ ↦ G.κ_nonneg i
  linarith

private lemma sum_exclRate_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : ReservoirNetwork V) (ρ : ℝ) (x : V → Bool) :
    ∑ z : V → Bool, exclRate G ρ x z = (graphClockRate G : ℝ) - 1 := by
  simp_rw [exclRate_def, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcomm1 : ∑ z : V → Bool, ∑ i : V, ∑ j : V,
      G.c i j * (if swapCfg i j x = z then (1 : ℝ) else 0) =
      ∑ i : V, ∑ j : V, G.c i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum]
    simp
  have hcomm2 : ∑ z : V → Bool, ∑ i : V, G.κ i *
      (ρ * (if setCfg i true x = z then (1 : ℝ) else 0) +
        (1 - ρ) * (if setCfg i false x = z then (1 : ℝ) else 0)) =
      ∑ i : V, G.κ i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simp
  rw [hcomm1, hcomm2]
  change (1 / 2 : ℝ) * _ + _ = ((1 / 2 : ℝ) * _ + _ + 1) - 1
  ring

/-- Departure-rate dominance: every state's departure rate in `exclGenerator G ρ` is bounded by
`graphClockRate G`. -/
theorem departureRate_exclGenerator_le_graphClockRate {V : Type*} [Fintype V] [DecidableEq V]
    (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (x : V → Bool) :
    Matrix.departureRate (exclGenerator G ρ) x ≤ (graphClockRate G : ℝ) := by
  have hdiag : Matrix.departureRate (exclGenerator G ρ) x =
      ∑ z ∈ Finset.univ.erase x, exclRate G ρ x z := by
    rw [Matrix.departureRate_def, exclGenerator_def]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    exact ProbabilityTheory.jumpRateMatrix_of_ne _ (Finset.ne_of_mem_erase hz).symm
  rw [hdiag]
  have herase : exclRate G ρ x x + ∑ z ∈ Finset.univ.erase x, exclRate G ρ x z =
      (graphClockRate G : ℝ) - 1 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    exact sum_exclRate_eq G ρ x
  linarith [exclRate_nonneg G h0 h1 x x]

/-- Clock-mark probability distribution `eventDist G` on `GraphEvent V`. -/
def eventDist {V : Type*} [Fintype V] (G : ReservoirNetwork V) : GraphEvent V → ℝ
  | .swap i j => (1 / 2 : ℝ) * G.c i j / (graphClockRate G : ℝ)
  | .resample i => G.κ i / (graphClockRate G : ℝ)
  | .idle => 1 / (graphClockRate G : ℝ)

private lemma sum_graphEvent {V : Type*} [Fintype V] (f : GraphEvent V → ℝ) :
    ∑ e : GraphEvent V, f e =
      (∑ i : V, ∑ j : V, f (.swap i j)) + (∑ i : V, f (.resample i)) + f .idle := by
  rw [Fintype.sum_equiv (graphEventEquiv V) f
    (fun s ↦ f ((graphEventEquiv V).symm s)) (fun e ↦ by simp)]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique,
    graphEventEquiv, Equiv.coe_fn_symm_mk]
  ring

/-- `eventDist G` is a probability distribution on `GraphEvent V`. -/
theorem isProbDist_eventDist {V : Type*} [Fintype V] (G : ReservoirNetwork V) :
    IsProbDist (eventDist G) := by
  have hΛ : 0 < (graphClockRate G : ℝ) := graphClockRate_pos G
  refine isProbDist_iff.mpr ⟨fun e ↦ ?_, ?_⟩
  · cases e with
    | swap i j => exact div_nonneg (mul_nonneg (by norm_num) (G.c_nonneg i j)) hΛ.le
    | resample i => exact div_nonneg (G.κ_nonneg i) hΛ.le
    | idle => exact div_nonneg zero_le_one hΛ.le
  · rw [sum_graphEvent]; simp only [eventDist, ← Finset.sum_div, ← Finset.mul_sum, ← add_div]
    exact div_self hΛ.ne'

/-- Single-bit `Bernoulli(ρ)` distribution on `Bool`. -/
def boolBitDist (ρ : ℝ) (b : Bool) : ℝ := if b then ρ else 1 - ρ

/-- Definitional expansion of `boolBitDist`. -/
theorem boolBitDist_def (ρ : ℝ) (b : Bool) : boolBitDist ρ b = if b then ρ else 1 - ρ := rfl

@[simp, grind =]
theorem boolBitDist_true (ρ : ℝ) : boolBitDist ρ true = ρ := rfl

@[simp, grind =]
theorem boolBitDist_false (ρ : ℝ) : boolBitDist ρ false = 1 - ρ := rfl

/-- For `0 ≤ ρ ≤ 1`, `boolBitDist ρ` is a probability distribution on `Bool`. -/
theorem isProbDist_boolBitDist {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    IsProbDist (boolBitDist ρ) := by
  refine isProbDist_iff.mpr ⟨fun b ↦ ?_, ?_⟩
  · cases b <;> simp [boolBitDist, h0, sub_nonneg.mpr h1]
  · rw [Fintype.sum_bool]; simp [boolBitDist]

/-- One-step transition expectation of `graphicalStep` matches `Matrix.uniformizedChain`. -/
theorem sum_eventDist_boolBitDist_graphicalStep {V : Type*} [Fintype V] [DecidableEq V]
    (G : ReservoirNetwork V) (ρ : ℝ) (x y : V → Bool) :
    ∑ e : GraphEvent V, ∑ b : Bool,
        eventDist G e * boolBitDist ρ b * (if graphicalStep e b x = y then 1 else 0) =
      Matrix.uniformizedChain (exclGenerator G ρ) (graphClockRate G : ℝ) x y := by
  have hΛ : 0 < (graphClockRate G : ℝ) := graphClockRate_pos G
  have hexp :
      ∑ e : GraphEvent V, ∑ b : Bool,
          eventDist G e * boolBitDist ρ b * (if graphicalStep e b x = y then 1 else 0) =
        (exclRate G ρ x y + (if x = y then 1 else 0)) / (graphClockRate G : ℝ) := by
    rw [sum_graphEvent]
    have hsw (i j : V) :
        ∑ b : Bool, eventDist G (.swap i j) * boolBitDist ρ b *
            (if graphicalStep (.swap i j) b x = y then 1 else 0) =
          ((1 / 2 : ℝ) * G.c i j * (if swapCfg i j x = y then 1 else 0)) /
            (graphClockRate G : ℝ) := by
      rw [Fintype.sum_bool]
      by_cases h : swapCfg i j x = y
      · simp [eventDist, boolBitDist, graphicalStep, h]; ring
      · simp [eventDist, boolBitDist, graphicalStep, h]
    have hre (i : V) :
        ∑ b : Bool, eventDist G (.resample i) * boolBitDist ρ b *
            (if graphicalStep (.resample i) b x = y then 1 else 0) =
          (G.κ i * (ρ * (if setCfg i true x = y then 1 else 0) +
            (1 - ρ) * (if setCfg i false x = y then 1 else 0))) / (graphClockRate G : ℝ) := by
      rw [Fintype.sum_bool]
      by_cases h1 : setCfg i true x = y <;> by_cases h0 : setCfg i false x = y <;>
        simp [eventDist, boolBitDist, graphicalStep, h1, h0] <;> ring
    have hid :
        ∑ b : Bool, eventDist G .idle * boolBitDist ρ b *
            (if graphicalStep .idle b x = y then 1 else 0) =
          (if x = y then (1 : ℝ) else 0) / (graphClockRate G : ℝ) := by
      rw [Fintype.sum_bool]
      by_cases h : x = y
      · simp [eventDist, boolBitDist, graphicalStep, h]; ring
      · simp [eventDist, boolBitDist, graphicalStep, h]
    simp_rw [hsw, hre, hid, ← Finset.sum_div, ← add_div, exclRate_def]
    congr 1; congr 1; congr 1
    simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [hexp, Matrix.uniformizedChain_apply]
  by_cases hxy : x = y
  · subst hxy
    have hdiag : exclGenerator G ρ x x = -∑ z ∈ Finset.univ.erase x, exclRate G ρ x z := by
      rw [exclGenerator_def, ProbabilityTheory.jumpRateMatrix_diag]
    have herase : exclRate G ρ x x + ∑ z ∈ Finset.univ.erase x, exclRate G ρ x z =
        (graphClockRate G : ℝ) - 1 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ x)]
      exact sum_exclRate_eq G ρ x
    simp only [↓reduceIte, Matrix.one_apply, hdiag]
    field_simp [hΛ.ne']; linarith
  · have hoff : exclGenerator G ρ x y = exclRate G ρ x y := by
      rw [exclGenerator_def, ProbabilityTheory.jumpRateMatrix_of_ne _ hxy]
    simp only [hxy, ↓reduceIte, add_zero, Matrix.one_apply, hoff, zero_add]
    ring

end DeterministicGraphical

end

end Papers.arxiv_2201_03463
