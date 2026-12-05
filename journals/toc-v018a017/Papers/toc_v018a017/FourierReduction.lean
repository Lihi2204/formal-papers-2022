module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyu Wu, "A Stochastic Calculus Approach
   to the Oracle Separation of BQP and PH", toc-v018a017, DOI:
   https://doi.org/10.4086/toc.2022.v018a017. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.Circuit.FourierSpectrum
public import PaperLib.Probability.StochasticCalculus.DynkinFormula
public import Papers.toc_v018a017.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reduction to the level-2 Fourier L1 weight (Section 4)

This module formalizes Section 4 of Wu (Theory of Computing 2022, `doi:10.4086/toc.2022.v018a017`):
* **Proposition 4.2** (`prop_4_2_round_eval`, `prop_4_2_rounded_expectation`): multilinear rounding
  from `[-1, 1]^ι` to `{±1}^ι` preserves expectations of multilinear extensions.
* **Equations (8)–(9) & Lemma 4.3** (`lemma_4_3_second_partial`): expressing second mixed partial
  derivatives of the multilinear extension at `x ∈ [-r, r]^ι` via the centered random restriction
  distribution `R_x`.
* **Theorem 4.4 (repaired)** (`thm_4_4_general`, `thm_4_4_repaired`): bounding
  `|E[f(B_τ)] - E[f(U)]| ≤ (1 - r)⁻² ε γ L` on `[-r, r]^ι` (`≤ 4 ε γ L` at `r = 1/2`), together
  with explicit counterexamples to the factor-of-2 drop at line 280 (`N = 2`, `x₁ x₂`) and the
  intermediate bound at line 277 (`N = 7`, `2 · AND₇ - 1` at `(1/2, ..., 1/2)`).
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory PaperLib PaperLib.Probability PaperLib.Computability
open Cslib Cslib.BitString
open scoped BigOperators NNReal ENNReal Matrix

namespace Papers.toc_v018a017

/-! ### Proposition 4.2: Multilinear rounding from `[-1, 1]^ι` to `{±1}^ι` -/

section MultilinearRounding

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coordinatewise independent rounding probability of bitstring `b : ι → Bool` from a continuous
point `x ∈ [-1, 1]^ι`: coordinate `i` rounds to `b i` (representing `signVal (b i) ∈ {±1}`) with
probability `(1 + signVal (b i) * x_i) / 2`. -/
def roundProb (x : EuclideanSpace ℝ ι) (b : ι → Bool) : ℝ :=
  ∏ i : ι, (1 + signVal (b i) * x.ofLp i) / 2

omit [DecidableEq ι] in
theorem roundProb_nonneg {x : EuclideanSpace ℝ ι} (hx : x ∈ closedCube ι 1) (b : ι → Bool) :
    0 ≤ roundProb x b := by
  unfold roundProb
  refine prod_nonneg fun i _ ↦ ?_
  have hi : |x.ofLp i| ≤ 1 := mem_closedCube_iff.1 hx i
  have h1 : -1 ≤ x.ofLp i ∧ x.ofLp i ≤ 1 := abs_le.1 hi
  cases b i <;> simp [signVal] <;> linarith

theorem sum_roundProb (x : EuclideanSpace ℝ ι) :
    ∑ b : ι → Bool, roundProb x b = 1 := by
  let w : ι → Bool → ℝ := fun i c ↦ (1 + signVal c * x.ofLp i) / 2
  have hrew : ∑ b : ι → Bool, roundProb x b = ∑ b : ι → Bool, ∏ i : ι, w i (b i) := rfl
  rw [hrew, ← Fintype.prod_sum w]
  refine prod_eq_one fun i _ ↦ ?_
  rw [Fintype.sum_bool]
  simp [w, signVal]
  ring

omit [DecidableEq ι] in
theorem roundProb_le_one {x : EuclideanSpace ℝ ι} (hx : x ∈ closedCube ι 1) (b : ι → Bool) :
    roundProb x b ≤ 1 := by
  classical
  calc roundProb x b
      ≤ ∑ c : ι → Bool, roundProb x c :=
        single_le_sum (fun c _ ↦ roundProb_nonneg hx c) (mem_univ b)
    _ = 1 := sum_roundProb x

private lemma sum_roundProb_mul_chi (x : EuclideanSpace ℝ ι) (S : Finset ι) :
    ∑ b : ι → Bool, roundProb x b * chi ℝ S b = ∏ i ∈ S, x.ofLp i := by
  let w : ι → Bool → ℝ := fun i c ↦
    ((1 + signVal c * x.ofLp i) / 2) * if i ∈ S then signVal c else 1
  have hterm (b : ι → Bool) : roundProb x b * chi ℝ S b = ∏ i : ι, w i (b i) := by
    unfold roundProb
    rw [chi_eq_prod_signVal, ← univ_inter S, ← prod_ite_mem univ S (fun i ↦ signVal (b i)),
      ← prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum w, ← univ_inter S, ← prod_ite_mem univ S (fun i ↦ x.ofLp i)]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_bool]
  by_cases hi : i ∈ S
  · simp [w, hi, signVal]; ring
  · simp [w, hi, signVal]; ring

/-- **Proposition 4.2 (pointwise multilinear rounding)**: rounding each coordinate of
`x ∈ [-1, 1]^ι` independently to `±1` with expectation `x_i` yields `multilinearEval f x`. -/
theorem prop_4_2_round_eval (f : (ι → Bool) → ℝ) (x : EuclideanSpace ℝ ι) :
    ∑ b : ι → Bool, roundProb x b * f b = multilinearEval f x := by
  have hexp (b : ι → Bool) : f b = ∑ S : Finset ι, fourierCoeff f S * chi ℝ S b :=
    (sum_fourierCoeff_mul_chi f b).symm
  simp_rw [hexp, mul_sum]
  rw [sum_comm, multilinearEval_eq_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  have hfac : ∑ b : ι → Bool, roundProb x b * (fourierCoeff f S * chi ℝ S b) =
      fourierCoeff f S * ∑ b : ι → Bool, roundProb x b * chi ℝ S b := by
    rw [mul_sum]
    refine sum_congr rfl fun b _ ↦ by ring
  rw [hfac, sum_roundProb_mul_chi]

/-- Induced discrete distribution on `ι → Bool` obtained by independently rounding a random vector
`X : Ω → EuclideanSpace ℝ ι` supported in `[-1, 1]^ι`. -/
def roundedProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ ι) (b : ι → Bool) : ℝ :=
  ∫ ω, roundProb (X ω) b ∂P

omit [DecidableEq ι] in
theorem continuous_roundProb (b : ι → Bool) :
    Continuous (fun x : EuclideanSpace ℝ ι ↦ roundProb x b) := by
  unfold roundProb
  have hprod (S : Finset ι) :
      Continuous (fun x : EuclideanSpace ℝ ι ↦ ∏ i ∈ S, (1 + signVal (b i) * x.ofLp i) / 2) := by
    classical
    induction S using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      have heq : (fun x : EuclideanSpace ℝ ι ↦
            ∏ i ∈ insert a s, (1 + signVal (b i) * x.ofLp i) / 2) =
          fun x ↦ ((1 + signVal (b a) * x.ofLp a) / 2) *
            ∏ i ∈ s, (1 + signVal (b i) * x.ofLp i) / 2 := by
        funext x; exact prod_insert ha
      rw [heq]
      exact ((continuous_const.add
        (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) a).continuous)).div_const 2).mul ih
  exact hprod univ

omit [DecidableEq ι] in
theorem integrable_roundProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ ι} (hX : Measurable X)
    (hcube : ∀ ω, X ω ∈ closedCube ι 1) (b : ι → Bool) :
    Integrable (fun ω ↦ roundProb (X ω) b) P := by
  classical
  refine Integrable.of_bound
    ((continuous_roundProb b).measurable.comp hX).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (roundProb_nonneg (hcube ω) b)]
  exact roundProb_le_one (hcube ω) b

omit [DecidableEq ι] in
theorem roundedProb_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} (hcube : ∀ ω, X ω ∈ closedCube ι 1) (b : ι → Bool) :
    0 ≤ roundedProb P X b :=
  integral_nonneg fun ω ↦ roundProb_nonneg (hcube ω) b

private lemma integrable_finset_sum_real {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset α) (g : α → Ω → ℝ) (hg : ∀ a ∈ s, Integrable (g a) P) :
    Integrable (fun ω ↦ ∑ a ∈ s, g a ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have heq : (fun ω ↦ ∑ x ∈ insert a t, g x ω) = fun ω ↦ g a ω + ∑ x ∈ t, g x ω := by
      funext ω; exact sum_insert ha
    rw [heq]
    exact (hg a (mem_insert_self a t)).add (ih fun x hx ↦ hg x (mem_insert_of_mem hx))

private lemma integral_finset_sum_real {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset α) (g : α → Ω → ℝ) (hg : ∀ a ∈ s, Integrable (g a) P) :
    ∫ ω, ∑ a ∈ s, g a ω ∂P = ∑ a ∈ s, ∫ ω, g a ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have heq : (fun ω ↦ ∑ x ∈ insert a t, g x ω) = fun ω ↦ g a ω + ∑ x ∈ t, g x ω := by
      funext ω; exact sum_insert ha
    rw [heq, integral_add (hg a (mem_insert_self a t))
        (integrable_finset_sum_real t g fun x hx ↦ hg x (mem_insert_of_mem hx)),
      ih fun x hx ↦ hg x (mem_insert_of_mem hx), sum_insert ha]

theorem sum_roundedProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ ι} (hX : Measurable X)
    (hcube : ∀ ω, X ω ∈ closedCube ι 1) :
    ∑ b : ι → Bool, roundedProb P X b = 1 := by
  unfold roundedProb
  rw [← integral_finset_sum_real univ _ fun b _ ↦ integrable_roundProb hX hcube b]
  simp_rw [sum_roundProb]
  simp

/-- **Proposition 4.2 (distributional expectation identity)**: for any measurable random vector
`X` taking values in `[-1, 1]^ι`, the expectation of `f` under the rounded distribution
`roundedProb P X` equals `E[multilinearEval f X]`. -/
theorem prop_4_2_rounded_expectation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ ι} (hX : Measurable X)
    (hcube : ∀ ω, X ω ∈ closedCube ι 1) (f : (ι → Bool) → ℝ) :
    ∑ b : ι → Bool, roundedProb P X b * f b = ∫ ω, multilinearEval f (X ω) ∂P := by
  unfold roundedProb
  have hint (b : ι → Bool) : Integrable (fun ω ↦ roundProb (X ω) b * f b) P :=
    (integrable_roundProb hX hcube b).mul_const (f b)
  calc ∑ b : ι → Bool, (∫ ω, roundProb (X ω) b ∂P) * f b
      = ∑ b : ι → Bool, ∫ ω, roundProb (X ω) b * f b ∂P := by
        refine sum_congr rfl fun b _ ↦ (integral_mul_const _ _).symm
    _ = ∫ ω, ∑ b : ι → Bool, roundProb (X ω) b * f b ∂P :=
        (integral_finset_sum_real univ _ fun b _ ↦ hint b).symm
    _ = ∫ ω, multilinearEval f (X ω) ∂P := by
        simp_rw [prop_4_2_round_eval]

end MultilinearRounding

/-! ### Equations (8)–(9) & Lemma 4.3: Centered random restriction representation -/

section CenteredRestriction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Probability weight of a partial assignment `ρ` under the `x`-centered random restriction
distribution `R_{x, r}` for `x ∈ [-r, r]^ι` (`0 ≤ r < 1`): each coordinate `i` stays free (`none`)
with probability `1 - r`, is fixed to `false` (`+1`) with probability `(r + x_i) / 2`, and is fixed
to `true` (`-1`) with probability `(r - x_i) / 2`. At `r = 1 / 2`, this matches `R_x` of
Lemma 4.3 (`1/2`, `1/4 + x_i/2`, `1/4 - x_i/2`). -/
def centeredRestrictWeight (x : EuclideanSpace ℝ ι) (r : ℝ) (ρ : PartialAssignment ι) : ℝ :=
  ∏ i : ι, match ρ i with
    | none => 1 - r
    | some false => (r + x.ofLp i) / 2
    | some true => (r - x.ofLp i) / 2

omit [DecidableEq ι] in
theorem centeredRestrictWeight_nonneg {x : EuclideanSpace ℝ ι} {r : ℝ}
    (hx : x ∈ closedCube ι r) (hr : r ≤ 1) (ρ : PartialAssignment ι) :
    0 ≤ centeredRestrictWeight x r ρ := by
  unfold centeredRestrictWeight
  refine prod_nonneg fun i _ ↦ ?_
  have hi : -r ≤ x.ofLp i ∧ x.ofLp i ≤ r := abs_le.1 (mem_closedCube_iff.1 hx i)
  cases ρ i with
  | none => linarith
  | some b => cases b <;> linarith

theorem sum_centeredRestrictWeight (x : EuclideanSpace ℝ ι) (r : ℝ) :
    ∑ ρ : PartialAssignment ι, centeredRestrictWeight x r ρ = 1 := by
  let w : ι → Option Bool → ℝ := fun i o ↦ match o with
    | none => 1 - r
    | some false => (r + x.ofLp i) / 2
    | some true => (r - x.ofLp i) / 2
  have hrew : ∑ ρ : PartialAssignment ι, centeredRestrictWeight x r ρ =
      ∑ ρ : ι → Option Bool, ∏ i : ι, w i (ρ i) := rfl
  rw [hrew, ← Fintype.prod_sum w]
  refine prod_eq_one fun i _ ↦ ?_
  rw [Fintype.sum_option, Fintype.sum_bool]
  simp [w]
  ring

private lemma sum_centeredRestrictWeight_mul_chi (x : EuclideanSpace ℝ ι) (r : ℝ)
    (U : Finset ι) (b : ι → Bool) :
    ∑ ρ : PartialAssignment ι, centeredRestrictWeight x r ρ * chi ℝ U (ρ.fill b) =
      ∏ i ∈ U, ((1 - r) * signVal (b i) + x.ofLp i) := by
  let w : ι → Option Bool → ℝ := fun i o ↦ match o with
    | none => (1 - r) * if i ∈ U then signVal (b i) else 1
    | some false => ((r + x.ofLp i) / 2) * if i ∈ U then signVal false else 1
    | some true => ((r - x.ofLp i) / 2) * if i ∈ U then signVal true else 1
  have hterm (ρ : PartialAssignment ι) :
      centeredRestrictWeight x r ρ * chi ℝ U (ρ.fill b) = ∏ i : ι, w i (ρ i) := by
    unfold centeredRestrictWeight
    rw [chi_eq_prod_signVal, ← univ_inter U, ← prod_ite_mem univ U (fun i ↦ signVal (ρ.fill b i)),
      ← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    cases hρ : ρ i with
    | none => simp [w, PartialAssignment.fill, hρ]
    | some c => cases c <;> simp [w, PartialAssignment.fill, hρ]
  have hrew : ∑ ρ : PartialAssignment ι, centeredRestrictWeight x r ρ * chi ℝ U (ρ.fill b) =
      ∑ ρ : ι → Option Bool, ∏ i : ι, w i (ρ i) :=
    sum_congr rfl fun ρ _ ↦ hterm ρ
  rw [hrew, ← Fintype.prod_sum w, ← univ_inter U,
    ← prod_ite_mem univ U (fun i ↦ (1 - r) * signVal (b i) + x.ofLp i)]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_option, Fintype.sum_bool]
  by_cases hi : i ∈ U
  · simp [w, hi, signVal]; ring
  · simp [w, hi]; ring

private lemma expect_prod_affine_mul_chi_pair (x : EuclideanSpace ℝ ι) (r : ℝ)
    (U : Finset ι) {i j : ι} (hij : i ≠ j) :
    𝔼 b : ι → Bool, (∏ k ∈ U, ((1 - r) * signVal (b k) + x.ofLp k)) * chi ℝ {i, j} b =
      if i ∈ U ∧ j ∈ U then (1 - r) ^ 2 * ∏ k ∈ (U.erase i).erase j, x.ofLp k else 0 := by
  let g : ι → Bool → ℝ := fun k c ↦
    (if k ∈ U then (1 - r) * signVal c + x.ofLp k else 1) *
      (if k ∈ ({i, j} : Finset ι) then signVal c else 1)
  have hterm (b : ι → Bool) :
      (∏ k ∈ U, ((1 - r) * signVal (b k) + x.ofLp k)) * chi ℝ {i, j} b = ∏ k : ι, g k (b k) := by
    rw [← univ_inter U, ← prod_ite_mem univ U (fun k ↦ (1 - r) * signVal (b k) + x.ofLp k),
      chi_eq_prod_signVal, ← univ_inter ({i, j} : Finset ι),
      ← prod_ite_mem univ ({i, j} : Finset ι) (fun k ↦ signVal (b k)), ← prod_mul_distrib]
  simp_rw [hterm]
  have hexp_prod : 𝔼 b : ι → Bool, ∏ k : ι, g k (b k) =
      ∏ k : ι, ((g k false + g k true) / 2) := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool,
      ← Fintype.prod_sum g]
    have hcard : ((2 ^ Fintype.card ι : ℕ) : ℝ) = ∏ _k : ι, (2 : ℝ) := by
      simp [Nat.cast_pow]
    rw [hcard, ← prod_div_distrib]
    refine prod_congr rfl fun k _ ↦ ?_
    rw [Fintype.sum_bool, add_comm]
  rw [hexp_prod]
  have hfactor (k : ι) : (g k false + g k true) / 2 =
      if k ∈ ({i, j} : Finset ι) then (if k ∈ U then 1 - r else 0)
      else (if k ∈ U then x.ofLp k else 1) := by
    by_cases hk1 : k ∈ ({i, j} : Finset ι) <;> by_cases hk2 : k ∈ U <;>
      simp only [g, hk1, hk2, ↓reduceIte, signVal_false, signVal_true] <;> ring
  simp_rw [hfactor]
  by_cases hU : i ∈ U ∧ j ∈ U
  · rw [ite_eq_left hU]
    have hiU : i ∈ U := hU.1
    have hjU : j ∈ U := hU.2
    have hsplit : ∏ k : ι, (if k ∈ ({i, j} : Finset ι) then (if k ∈ U then 1 - r else 0)
        else (if k ∈ U then x.ofLp k else 1)) =
      (1 - r) * ((1 - r) * ∏ k ∈ (univ.erase i).erase j, if k ∈ U then x.ofLp k else 1) := by
      rw [← mul_prod_erase univ _ (mem_univ i)]
      have hi_mem : i ∈ ({i, j} : Finset ι) := by simp
      simp only [hi_mem, ↓reduceIte, hiU]
      congr 1
      have hj_er : j ∈ univ.erase i := mem_erase.2 ⟨hij.symm, mem_univ j⟩
      rw [← mul_prod_erase (univ.erase i) _ hj_er]
      have hj_mem : j ∈ ({i, j} : Finset ι) := by simp
      simp only [hj_mem, ↓reduceIte, hjU]
      congr 1
      refine prod_congr rfl fun k hk ↦ ?_
      have hkj : k ≠ j := ne_of_mem_erase hk
      have hki : k ≠ i := ne_of_mem_erase (mem_of_mem_erase hk)
      have hk_not : k ∉ ({i, j} : Finset ι) := by simp [hki, hkj]
      simp [hk_not]
    rw [hsplit]
    have her : (∏ k ∈ (univ.erase i).erase j, if k ∈ U then x.ofLp k else 1) =
        ∏ k ∈ (U.erase i).erase j, x.ofLp k := by
      rw [prod_ite_mem]
      congr 1
      ext k
      simp only [mem_inter, mem_erase, mem_univ, and_true]
      tauto
    rw [her]
    ring
  · rw [ite_eq_right hU]
    rw [not_and_or] at hU
    rcases hU with hiU | hjU
    · refine prod_eq_zero (mem_univ i) ?_
      simp [hiU]
    · refine prod_eq_zero (mem_univ j) ?_
      simp [hjU]

/-- **Lemma 4.3 (random restriction identity for second partial derivatives)**:
for any `f : (ι → Bool) → ℝ`, any `x : EuclideanSpace ℝ ι`, any `r : ℝ`, and distinct coordinates
`i ≠ j`,
`E_{ρ ~ R_{x, r}}[fourierCoeff (f ∘ ρ.fill) {i, j}] = (1 - r)^2 * ∂_{ij} (multilinearEval f) x`.
In particular, at `r = 1 / 2`, `∂_{ij} f(x) = 4 · E_{ρ ~ R_x}[f̂_ρ({i, j})]`. -/
theorem lemma_4_3_second_partial (f : (ι → Bool) → ℝ) (x : EuclideanSpace ℝ ι) (r : ℝ)
    {i j : ι} (hij : i ≠ j) :
    ∑ ρ : PartialAssignment ι,
        centeredRestrictWeight x r ρ * fourierCoeff (fun b ↦ f (ρ.fill b)) {i, j} =
      (1 - r) ^ 2 * multilinearPartial₂ f i j x := by
  have hstep : ∑ ρ : PartialAssignment ι,
        centeredRestrictWeight x r ρ * fourierCoeff (fun b ↦ f (ρ.fill b)) {i, j} =
      𝔼 b : ι → Bool,
        (∑ ρ : PartialAssignment ι, centeredRestrictWeight x r ρ * f (ρ.fill b)) *
          chi ℝ {i, j} b := by
    calc ∑ ρ, centeredRestrictWeight x r ρ * fourierCoeff (fun b ↦ f (ρ.fill b)) {i, j}
        = ∑ ρ, 𝔼 b : ι → Bool, centeredRestrictWeight x r ρ * (f (ρ.fill b) * chi ℝ {i, j} b) := by
          refine sum_congr rfl fun ρ _ ↦ by rw [fourierCoeff, mul_expect]
      _ = 𝔼 b : ι → Bool, ∑ ρ, centeredRestrictWeight x r ρ * (f (ρ.fill b) * chi ℝ {i, j} b) :=
          (expect_sum_comm _ _ _).symm
      _ = 𝔼 b : ι → Bool, (∑ ρ, centeredRestrictWeight x r ρ * f (ρ.fill b)) * chi ℝ {i, j} b := by
          refine expect_congr rfl fun b _ ↦ ?_
          rw [sum_mul]
          refine sum_congr rfl fun ρ _ ↦ by ring
  rw [hstep]
  have hinner (b : ι → Bool) :
      ∑ ρ : PartialAssignment ι, centeredRestrictWeight x r ρ * f (ρ.fill b) =
        ∑ U : Finset ι, fourierCoeff f U * ∏ k ∈ U, ((1 - r) * signVal (b k) + x.ofLp k) := by
    have hexp (ρ : PartialAssignment ι) :
        f (ρ.fill b) = ∑ U : Finset ι, fourierCoeff f U * chi ℝ U (ρ.fill b) :=
      (sum_fourierCoeff_mul_chi f (ρ.fill b)).symm
    simp_rw [hexp, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun U _ ↦ ?_
    rw [show (∑ ρ, centeredRestrictWeight x r ρ * (fourierCoeff f U * chi ℝ U (ρ.fill b))) =
        fourierCoeff f U * ∑ ρ, centeredRestrictWeight x r ρ * chi ℝ U (ρ.fill b) by
      rw [mul_sum]; refine sum_congr rfl fun ρ _ ↦ by ring]
    rw [sum_centeredRestrictWeight_mul_chi]
  simp_rw [hinner, sum_mul, expect_sum_comm]
  have hterm (U : Finset ι) :
      𝔼 b : ι → Bool,
          fourierCoeff f U * (∏ k ∈ U, ((1 - r) * signVal (b k) + x.ofLp k)) * chi ℝ {i, j} b =
        if i ∈ U ∧ j ∈ U then
          (1 - r) ^ 2 * (fourierCoeff f U * ∏ k ∈ (U.erase i).erase j, x.ofLp k)
        else 0 := by
    rw [show (𝔼 b : ι → Bool, fourierCoeff f U * (∏ k ∈ U, ((1 - r) * signVal (b k) + x.ofLp k)) *
        chi ℝ {i, j} b) = fourierCoeff f U * 𝔼 b : ι → Bool,
          (∏ k ∈ U, ((1 - r) * signVal (b k) + x.ofLp k)) * chi ℝ {i, j} b by
      rw [mul_expect]; refine expect_congr rfl fun b _ ↦ by ring]
    rw [expect_prod_affine_mul_chi_pair x r U hij]
    split_ifs <;> ring
  simp_rw [hterm, ← sum_filter, ← mul_sum]
  rw [multilinearPartial₂_eq_sum]

/-- Double sum over ordered distinct pairs `(i, j)` of `|ĝ({i, j})|` equals `2 * fourierL1 g 2`. -/
theorem sum_offdiag_abs_fourierCoeff_pair (g : (ι → Bool) → ℝ) :
    ∑ i : ι, ∑ j : ι, (if i ≠ j then |fourierCoeff g {i, j}| else 0) = 2 * fourierL1 g 2 := by
  rw [fourierL1_eq_sum]
  have hlhs : ∑ i : ι, ∑ j : ι, (if i ≠ j then |fourierCoeff g {i, j}| else 0) =
      ∑ p ∈ univ.filter (fun p : ι × ι ↦ p.1 ≠ p.2), |fourierCoeff g {p.1, p.2}| := by
    rw [← sum_product', sum_filter]
    rfl
  rw [hlhs]
  have hfib : ∑ p ∈ univ.filter (fun p : ι × ι ↦ p.1 ≠ p.2), |fourierCoeff g {p.1, p.2}| =
      ∑ S ∈ univ.filter (fun S : Finset ι ↦ #S = 2),
        ∑ p ∈ (univ.filter (fun p : ι × ι ↦ p.1 ≠ p.2)).filter (fun p ↦ ({p.1, p.2} : Finset ι) =
          S),
          |fourierCoeff g {p.1, p.2}| := by
    refine (sum_fiberwise_of_maps_to (fun p hp ↦ ?_) _).symm
    rw [mem_filter] at hp ⊢
    exact ⟨mem_univ _, card_pair hp.2⟩
  rw [hfib, mul_sum]
  refine sum_congr rfl fun S hS ↦ ?_
  have hScard : #S = 2 := (mem_filter.1 hS).2
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hScard
  have hset : (univ.filter (fun p : ι × ι ↦ p.1 ≠ p.2)).filter
      (fun p ↦ ({p.1, p.2} : Finset ι) = {a, b}) = {(a, b), (b, a)} := by
    ext ⟨u, v⟩
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨huv, heq⟩
      have hu : u ∈ ({a, b} : Finset ι) := heq ▸ by simp
      have hv : v ∈ ({a, b} : Finset ι) := heq ▸ by simp
      simp only [mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl huv
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl huv
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨hab, rfl⟩
      · exact ⟨hab.symm, pair_comm _ _⟩
  rw [hset, sum_pair (by intro h; exact hab (Prod.mk.inj h).1), pair_comm b a]
  ring

/-- Pointwise bound on the Brownian generator of `multilinearEval f` inside the cube `[-r, r]^ι`
(`0 ≤ r < 1`): if `|K i j| ≤ γ` for `i ≠ j` and `fourierL1 (f ∘ ρ.fill) 2 ≤ L` for all `ρ`, then
`|brownianGenerator K (multilinearEval f) x| ≤ (1 - r)⁻² * γ * L`. -/
theorem abs_brownianGenerator_multilinearEval_le {K : Matrix ι ι ℝ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hK : ∀ i j, i ≠ j → |K i j| ≤ γ) {f : (ι → Bool) → ℝ} {L : ℝ}
    (hL : ∀ ρ : PartialAssignment ι, fourierL1 (fun b ↦ f (ρ.fill b)) 2 ≤ L)
    {r : ℝ} (hr1 : r < 1) {x : EuclideanSpace ℝ ι} (hx : x ∈ closedCube ι r) :
    |brownianGenerator K (multilinearEval f) x| ≤ ((1 - r) ^ 2)⁻¹ * γ * L := by
  have h1mr : 0 < 1 - r := sub_pos.2 hr1
  have h1mr_sq : 0 < (1 - r) ^ 2 := sq_pos_of_pos h1mr
  have hgen : brownianGenerator K (multilinearEval f) x =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
        if i ≠ j then K i j * multilinearPartial₂ f i j x else 0 := by
    rw [brownianGenerator_eq_sum]
    congr 1
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_right (not_not.2 rfl), fderiv_fderiv_multilinearEval_basisFun_self, mul_zero]
    · rw [ite_eq_left hij, fderiv_fderiv_multilinearEval_basisFun_ne f x hij]
  rw [hgen, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hsum_abs : |∑ i : ι, ∑ j : ι, if i ≠ j then K i j * multilinearPartial₂ f i j x else 0| ≤
      γ * ∑ i : ι, ∑ j : ι, if i ≠ j then |multilinearPartial₂ f i j x| else 0 := by
    calc |∑ i : ι, ∑ j : ι, if i ≠ j then K i j * multilinearPartial₂ f i j x else 0|
        ≤ ∑ i : ι, |∑ j : ι, if i ≠ j then K i j * multilinearPartial₂ f i j x else 0| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, ∑ j : ι, |if i ≠ j then K i j * multilinearPartial₂ f i j x else 0| :=
          sum_le_sum fun i _ ↦ abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, ∑ j : ι, γ * (if i ≠ j then |multilinearPartial₂ f i j x| else 0) := by
          refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
          split_ifs with hij
          · rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hK i j hij) (abs_nonneg _)
          · simp
      _ = γ * ∑ i : ι, ∑ j : ι, if i ≠ j then |multilinearPartial₂ f i j x| else 0 := by
          simp_rw [← mul_sum]
  have hpart_bound :
      (1 - r) ^ 2 * ∑ i : ι, ∑ j : ι, (if i ≠ j then |multilinearPartial₂ f i j x| else 0) ≤
        2 * L := by
    have hpt (i j : ι) :
        (1 - r) ^ 2 * (if i ≠ j then |multilinearPartial₂ f i j x| else 0) ≤
          ∑ ρ : PartialAssignment ι, centeredRestrictWeight x r ρ *
            if i ≠ j then |fourierCoeff (fun b ↦ f (ρ.fill b)) {i, j}| else 0 := by
      split_ifs with hij
      · rw [← abs_of_pos h1mr_sq, ← abs_mul, ← lemma_4_3_second_partial f x r hij]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ρ _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (centeredRestrictWeight_nonneg hx hr1.le ρ)]
      · simp
    calc (1 - r) ^ 2 * ∑ i : ι, ∑ j : ι, (if i ≠ j then |multilinearPartial₂ f i j x| else 0)
        = ∑ i : ι, ∑ j : ι, (1 - r) ^ 2 * (if i ≠ j then |multilinearPartial₂ f i j x| else 0) := by
          simp_rw [mul_sum]
      _ ≤ ∑ i : ι, ∑ j : ι, ∑ ρ : PartialAssignment ι, centeredRestrictWeight x r ρ *
            (if i ≠ j then |fourierCoeff (fun b ↦ f (ρ.fill b)) {i, j}| else 0) :=
          sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ hpt i j
      _ = ∑ ρ : PartialAssignment ι, centeredRestrictWeight x r ρ *
            (∑ i : ι, ∑ j : ι,
              if i ≠ j then |fourierCoeff (fun b ↦ f (ρ.fill b)) {i, j}| else 0) := by
          trans ∑ i : ι, ∑ ρ : PartialAssignment ι, ∑ j : ι, centeredRestrictWeight x r ρ *
              (if i ≠ j then |fourierCoeff (fun b ↦ f (ρ.fill b)) {i, j}| else 0)
          · exact sum_congr rfl fun i _ ↦ sum_comm
          · rw [sum_comm]
            refine sum_congr rfl fun ρ _ ↦ ?_
            simp_rw [mul_sum]
      _ = ∑ ρ : PartialAssignment ι, centeredRestrictWeight x r ρ *
            (2 * fourierL1 (fun b ↦ f (ρ.fill b)) 2) := by
          refine sum_congr rfl fun ρ _ ↦ by rw [sum_offdiag_abs_fourierCoeff_pair]
      _ ≤ ∑ ρ : PartialAssignment ι, centeredRestrictWeight x r ρ * (2 * L) := by
          refine sum_le_sum fun ρ _ ↦ mul_le_mul_of_nonneg_left
            (by linarith [hL ρ]) (centeredRestrictWeight_nonneg hx hr1.le ρ)
      _ = 2 * L := by
          rw [← sum_mul, sum_centeredRestrictWeight, one_mul]
  have hdiv : ∑ i : ι, ∑ j : ι, (if i ≠ j then |multilinearPartial₂ f i j x| else 0) ≤
      ((1 - r) ^ 2)⁻¹ * (2 * L) := by
    rw [← div_eq_inv_mul, le_div_iff₀' h1mr_sq]
    exact hpart_bound
  have hmul := mul_le_mul_of_nonneg_left hdiv hγ
  calc (1 / 2 : ℝ) * |∑ i : ι, ∑ j : ι, if i ≠ j then K i j * multilinearPartial₂ f i j x else 0|
      ≤ (1 / 2 : ℝ) * (γ * ∑ i : ι, ∑ j : ι, if i ≠ j then |multilinearPartial₂ f i j x| else 0) :=
        mul_le_mul_of_nonneg_left hsum_abs (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (γ * (((1 - r) ^ 2)⁻¹ * (2 * L))) :=
        mul_le_mul_of_nonneg_left hmul (by norm_num)
    _ = ((1 - r) ^ 2)⁻¹ * γ * L := by ring

/-! ### Theorem 4.4 (repaired): Bounded-box distinguishing advantage via level-2 Fourier L1 -/

/-- **Theorem 4.4 (general box radius `0 ≤ r < 1`)**: for any continuous filtered Brownian motion
`B` with covariance matrix `K` having `|K i j| ≤ γ` for `i ≠ j`, stopping time
`τ = cubeExitTime B ε r`, and function `f : (ι → Bool) → ℝ` satisfying
`fourierL1 (f ∘ ρ.fill) 2 ≤ L` for all partial assignments `ρ`,
`|E[multilinearEval f (B_τ)] - E[f(U)]| ≤ (1 - r)⁻² * ε * γ * L`. -/
theorem thm_4_4_general {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ ι} {K : Matrix ι ι ℝ} {P : Measure Ω}
    (hB : IsFilteredBrownian ℱ B K P) (hcont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ B t ω))
    (h0 : ∀ ω, B 0 ω = 0)
    {γ : ℝ} (hγ : 0 ≤ γ) (hK : ∀ i j, i ≠ j → |K i j| ≤ γ)
    {f : (ι → Bool) → ℝ} {L : ℝ}
    (hL : ∀ ρ : PartialAssignment ι, fourierL1 (fun b ↦ f (ρ.fill b)) 2 ≤ L)
    (ε : ℝ≥0) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    |∫ ω, multilinearEval f (stoppedValue B (cubeExitTime B ε r) ω) ∂P -
        𝔼 b : ι → Bool, f b| ≤
      ((1 - r) ^ 2)⁻¹ * (ε : ℝ) * γ * L := by
  have hP := hB.isProbabilityMeasure
  have hτ : IsStoppingTime ℱ (cubeExitTime B ε r) :=
    isStoppingTime_cubeExitTime hB.adapted hcont ε r
  have hb : ∀ ω, cubeExitTime B ε r ω ≤ ε := cubeExitTime_le B ε r
  have hbound : ∀ ω, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ cubeExitTime B ε r ω →
      ‖B s ω‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * r :=
    fun ω s hs ↦ norm_le_of_le_cubeExitTime hcont h0 hr0 hs
  have hdyn := hB.dynkin_formula_of_contDiff_of_stopped_bounded hcont
    (contDiff_multilinearEval f 2) hτ hb hbound
  rw [← multilinearEval_zero f, hdyn, add_sub_cancel_left]
  have hL_nn : 0 ≤ L := (fourierL1_nonneg _ 2).trans (hL PartialAssignment.empty)
  set C : ℝ := ((1 - r) ^ 2)⁻¹ * γ * L
  have hC_nn : 0 ≤ C := by
    have h1mr : 0 < 1 - r := sub_pos.2 hr1
    positivity
  have hpt (ω : Ω) :
      |∫ u in (0 : ℝ)..((cubeExitTime B ε r ω).untopA : ℝ),
          brownianGenerator K (multilinearEval f) (B u.toNNReal ω)| ≤
        (ε : ℝ) * C := by
    set Tω : ℝ≥0 := (cubeExitTime B ε r ω).untopA
    have hTω_eq : (Tω : WithTop ℝ≥0) = cubeExitTime B ε r ω := by
      cases hT : cubeExitTime B ε r ω with
      | top => exact absurd (hT ▸ hb ω) (not_le.2 (WithTop.coe_lt_top ε))
      | coe r₀ =>
        have h1 : Tω = r₀ := by dsimp [Tω]; rw [hT]; rfl
        rw [h1]
    have hTω_le : (Tω : ℝ) ≤ (ε : ℝ) := by
      exact_mod_cast WithTop.coe_le_coe.1 (hTω_eq.le.trans (hb ω))
    have hTω_nn : (0 : ℝ) ≤ (Tω : ℝ) := Tω.2
    have hgen_le : ∀ u ∈ Set.Icc (0 : ℝ) (Tω : ℝ),
        |brownianGenerator K (multilinearEval f) (B u.toNNReal ω)| ≤ C := by
      intro u hu
      have hu_le : (u.toNNReal : WithTop ℝ≥0) ≤ cubeExitTime B ε r ω := by
        rw [← hTω_eq, WithTop.coe_le_coe]
        exact Real.toNNReal_le_iff_le_coe.2 hu.2
      have hcube : B u.toNNReal ω ∈ closedCube ι r :=
        mem_closedCube_iff.2 fun i ↦ abs_coord_le_of_le_cubeExitTime hcont h0 hr0 hu_le i
      exact abs_brownianGenerator_multilinearEval_le hγ hK hL hr1 hcube
    have hcont_u : Continuous (fun u : ℝ ↦ brownianGenerator K (multilinearEval f) (B u.toNNReal ω))
      :=
      (continuous_brownianGenerator (contDiff_multilinearEval f 2)).comp
        ((hcont ω).comp continuous_real_toNNReal)
    calc |∫ u in (0 : ℝ)..(Tω : ℝ),
            brownianGenerator K (multilinearEval f) (B u.toNNReal ω)|
        ≤ ∫ u in (0 : ℝ)..(Tω : ℝ),
            |brownianGenerator K (multilinearEval f) (B u.toNNReal ω)| := by
          rw [← Real.norm_eq_abs]
          exact (intervalIntegral.norm_integral_le_integral_norm hTω_nn).trans_eq
            (by simp_rw [Real.norm_eq_abs])
      _ ≤ ∫ _u in (0 : ℝ)..(Tω : ℝ), C := by
          refine intervalIntegral.integral_mono_on hTω_nn
            (hcont_u.abs.intervalIntegrable 0 (Tω : ℝ)) intervalIntegrable_const hgen_le
      _ = (Tω : ℝ) * C := by simp
      _ ≤ (ε : ℝ) * C := mul_le_mul_of_nonneg_right hTω_le hC_nn
  calc |∫ ω, (∫ u in (0 : ℝ)..((cubeExitTime B ε r ω).untopA : ℝ),
            brownianGenerator K (multilinearEval f) (B u.toNNReal ω)) ∂P|
      ≤ ∫ ω, |∫ u in (0 : ℝ)..((cubeExitTime B ε r ω).untopA : ℝ),
            brownianGenerator K (multilinearEval f) (B u.toNNReal ω)| ∂P := by
        rw [← Real.norm_eq_abs]
        exact (norm_integral_le_integral_norm _).trans_eq (by simp_rw [Real.norm_eq_abs])
    _ ≤ ∫ _ω, (ε : ℝ) * C ∂P := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall hpt)
    _ = ((1 - r) ^ 2)⁻¹ * (ε : ℝ) * γ * L := by
        simp [C]; ring

/-- **Theorem 4.4 (repaired at `r = 1 / 2`)**: on the cube `[-1/2, 1/2]^ι`,
`|E[multilinearEval f (B_τ)] - E[f(U)]| ≤ 4 * ε * γ * L`. -/
theorem thm_4_4_repaired {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ ι} {K : Matrix ι ι ℝ} {P : Measure Ω}
    (hB : IsFilteredBrownian ℱ B K P) (hcont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ B t ω))
    (h0 : ∀ ω, B 0 ω = 0)
    {γ : ℝ} (hγ : 0 ≤ γ) (hK : ∀ i j, i ≠ j → |K i j| ≤ γ)
    {f : (ι → Bool) → ℝ} {L : ℝ}
    (hL : ∀ ρ : PartialAssignment ι, fourierL1 (fun b ↦ f (ρ.fill b)) 2 ≤ L)
    (ε : ℝ≥0) :
    |∫ ω, multilinearEval f (stoppedValue B (cubeExitTime B ε (1 / 2)) ω) ∂P -
        𝔼 b : ι → Bool, f b| ≤
      4 * (ε : ℝ) * γ * L := by
  have h := thm_4_4_general hB hcont h0 hγ hK hL ε (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hconst : ((1 - (1 / 2 : ℝ)) ^ 2)⁻¹ = 4 := by norm_num
  rwa [hconst] at h

end CenteredRestriction

/-! ### Counterexamples to intermediate inequalities in Theorem 4.4 (`paper.md:277, 280`) -/

section Counterexamples

/-- Counterexample to the step at `paper.md:280` claiming
`∑_{i ≠ j} |∂_{ij} f(0)| ≤ ∑_{|S|=2} |f̂(S)|`: for `N = 2` and
`f(b) = signVal (b 0) * signVal (b 1)`,
the ordered sum equals `2` while `fourierL1 f 2 = 1`. -/
theorem counterexample_thm_4_4_line280 :
    let f : (Fin 2 → Bool) → ℝ := fun b ↦ signVal (b 0) * signVal (b 1)
    (∑ i : Fin 2, ∑ j : Fin 2, if i ≠ j then |multilinearPartial₂ f i j 0| else 0) = 2 ∧
      fourierL1 f 2 = 1 ∧
      fourierL1 f 2 <
        ∑ i : Fin 2, ∑ j : Fin 2, if i ≠ j then |multilinearPartial₂ f i j 0| else 0 := by
  intro f
  have hf_chi : f = chi ℝ (univ : Finset (Fin 2)) := by
    funext b
    rw [chi_eq_prod_signVal, Fin.prod_univ_two]
  have hf_coeff (S : Finset (Fin 2)) : fourierCoeff f S = if S = univ then 1 else 0 := by
    rw [hf_chi, fourierCoeff, expect_chi_mul_chi]
    by_cases h : S = univ <;> simp [h, eq_comm]
  have hp01 : multilinearPartial₂ f 0 1 0 = 1 := by
    rw [multilinearPartial₂_eq_sum]
    have hfilt : (univ.filter fun S : Finset (Fin 2) ↦ (0 : Fin 2) ∈ S ∧ (1 : Fin 2) ∈ S) =
        {univ} := by
      ext S
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro ⟨h0, h1⟩; ext x; fin_cases x <;> simp [h0, h1]
      · rintro rfl; exact ⟨mem_univ 0, mem_univ 1⟩
    rw [hfilt, sum_singleton, hf_coeff univ, ite_eq_left rfl, one_mul]
    have hemp : ((univ : Finset (Fin 2)).erase 0).erase 1 = ∅ := by decide
    rw [hemp, prod_empty]
  have hp10 : multilinearPartial₂ f 1 0 0 = 1 := by
    rw [multilinearPartial₂_eq_sum]
    have hfilt : (univ.filter fun S : Finset (Fin 2) ↦ (1 : Fin 2) ∈ S ∧ (0 : Fin 2) ∈ S) =
        {univ} := by
      ext S
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro ⟨h1, h0⟩; ext x; fin_cases x <;> simp [h0, h1]
      · rintro rfl; exact ⟨mem_univ 1, mem_univ 0⟩
    rw [hfilt, sum_singleton, hf_coeff univ, ite_eq_left rfl, one_mul]
    have hemp : ((univ : Finset (Fin 2)).erase 1).erase 0 = ∅ := by decide
    rw [hemp, prod_empty]
  have hsum : (∑ i : Fin 2, ∑ j : Fin 2, if i ≠ j then |multilinearPartial₂ f i j 0| else 0) =
    2 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [hp01, hp10]
    norm_num
  have hl1 : fourierL1 f 2 = 1 := by
    rw [fourierL1_eq_sum]
    have hfilt : (univ.filter fun S : Finset (Fin 2) ↦ #S = 2) = {univ} := by
      ext S
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h ↦ eq_univ_of_card S (by simpa using h), fun h ↦ by simp [h]⟩
    rw [hfilt, sum_singleton, hf_coeff univ, ite_eq_left rfl, abs_one]
  exact ⟨hsum, hl1, by linarith⟩

/-- Counterexample to the intermediate inequality
`(1/2) sup_{x ∈ [-1/2, 1/2]^N} ∑_{i ≠ j} |∂_{ij} f(x)| ≤ 2 L` derived across lines 277–283 of
`paper.md`: for `N = 7` and `f(b) = 2 · 1_{b = false} - 1` (the `{-1, 1}`-valued `AND₇`), every
restriction `ρ` satisfies `fourierL1 (f ∘ ρ.fill) 2 ≤ 3 / 4`, yet at
`x = (1/2, ..., 1/2) ∈ [-1/2, 1/2]^7`,
`(1/2) ∑_{i ≠ j} |∂_{ij} f(x)| = 5103 / 2048 > 3 / 2 = 2 * (3 / 4)`. -/
theorem counterexample_thm_4_4_line277 :
    let f : (Fin 7 → Bool) → ℝ := fun b ↦ if ∀ i : Fin 7, b i = false then 1 else -1
    let x : EuclideanSpace ℝ (Fin 7) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
    x ∈ closedCube (Fin 7) (1 / 2) ∧
    (∀ ρ : PartialAssignment (Fin 7), fourierL1 (fun b ↦ f (ρ.fill b)) 2 ≤ 3 / 4) ∧
    (1 / 2 : ℝ) * (∑ i : Fin 7, ∑ j : Fin 7, if i ≠ j then |multilinearPartial₂ f i j x| else 0) =
      5103 / 2048 ∧
    2 * (3 / 4 : ℝ) <
      (1 / 2 : ℝ) * (∑ i : Fin 7, ∑ j : Fin 7, if i ≠
        j then |multilinearPartial₂ f i j x| else 0) := by
  intro f x
  have hx_cube : x ∈ closedCube (Fin 7) (1 / 2) := mem_closedCube_iff.2 fun i ↦ by
    change |(1 / 2 : ℝ)| ≤ 1 / 2; norm_num
  -- Explicit formula for Fourier coefficients of `f ∘ ρ.fill` for any partial assignment `ρ`:
  have hf_eq (b : Fin 7 → Bool) :
      f b = -1 + 2 * ∏ k : Fin 7, (1 + signVal (b k)) / 2 := by
    by_cases hall : ∀ i : Fin 7, b i = false
    · have hprod : ∏ k : Fin 7, (1 + signVal (b k)) / 2 = 1 :=
        prod_eq_one fun k _ ↦ by simp [hall k, signVal]
      rw [hprod]
      simp [f, hall]
      ring
    · push Not at hall
      obtain ⟨k₀, hk₀⟩ := hall
      have hk₀t : b k₀ = true := by cases h : b k₀ <;> simp_all
      have hprod : ∏ k : Fin 7, (1 + signVal (b k)) / 2 = 0 :=
        prod_eq_zero (mem_univ k₀) (by simp [hk₀t, signVal])
      have hne : ¬ ∀ i : Fin 7, b i = false := fun h ↦ hk₀ (h k₀)
      simp [f, hne, hprod]
  -- Fourier coefficient of `b ↦ ∏ k ∈ A, (1 + signVal (b k)) / 2` at any `S`:
  have hfc_prod (A S : Finset (Fin 7)) :
      fourierCoeff (fun b : Fin 7 → Bool ↦ ∏ k ∈ A, (1 + signVal (b k)) / 2) S =
        if S ⊆ A then (1 / 2 : ℝ) ^ #A else 0 := by
    have hmul : (fun b : Fin 7 → Bool ↦ ∏ k ∈ A, (1 + signVal (b k)) / 2) =
        fun b ↦ (1 / 2 : ℝ) ^ #A * ∑ T ∈ A.powerset, chi ℝ T b := by
      funext b
      have h1 : ∏ k ∈ A, (1 + signVal (b k)) / 2 =
          (1 / 2 : ℝ) ^ #A * ∏ k ∈ A, (1 + signVal (b k)) := by
        simp_rw [div_eq_mul_inv]
        rw [prod_mul_distrib, prod_const, mul_comm]
        ring
      rw [h1, prod_one_add]
      congr 1
      refine sum_congr rfl fun T _ ↦ (chi_eq_prod_signVal T b).symm
    rw [hmul, fourierCoeff]
    have hstep : 𝔼 b : Fin 7 → Bool, ((1 / 2 : ℝ) ^ #A * ∑ T ∈ A.powerset, chi ℝ T b) * chi ℝ S b =
        (1 / 2 : ℝ) ^ #A * ∑ T ∈ A.powerset, 𝔼 b : Fin 7 → Bool, chi ℝ T b * chi ℝ S b := by
      simp_rw [mul_assoc, sum_mul]
      rw [← mul_expect, expect_sum_comm]
    rw [hstep]
    simp_rw [expect_chi_mul_chi]
    by_cases hSA : S ⊆ A
    · rw [ite_eq_left hSA, sum_eq_single S]
      · simp
      · intro T _ hTS; simp [hTS]
      · intro h; exact absurd (mem_powerset.2 hSA) h
    · rw [ite_eq_right hSA]
      have h0 : ∑ T ∈ A.powerset, (if T = S then (1 : ℝ) else 0) = 0 :=
        sum_eq_zero fun T hT ↦ by
          have hne : T ≠ S := fun h ↦ hSA (h ▸ mem_powerset.1 hT)
          simp [hne]
      rw [h0, mul_zero]
  have hL_bound (ρ : PartialAssignment (Fin 7)) :
      fourierL1 (fun b ↦ f (ρ.fill b)) 2 ≤ 3 / 4 := by
    by_cases htrue : ∃ k : Fin 7, ρ k = some true
    · obtain ⟨k₀, hk₀⟩ := htrue
      have hconst : (fun b ↦ f (ρ.fill b)) = fun _ ↦ -1 := by
        funext b
        have hnot : ¬ ∀ i : Fin 7, ρ.fill b i = false := fun h ↦ by
          have := h k₀
          simp [PartialAssignment.fill, hk₀] at this
        simp [f, hnot]
      rw [hconst, fourierL1_const]
      norm_num
    · push Not at htrue
      have hfill_eq : (fun b : Fin 7 → Bool ↦ f (ρ.fill b)) =
          fun b ↦ -1 + 2 * ∏ k ∈ ρ.free, (1 + signVal (b k)) / 2 := by
        funext b
        rw [hf_eq (ρ.fill b)]
        congr 2
        rw [← prod_filter_mul_prod_filter_not univ (fun k : Fin 7 ↦ k ∈ ρ.free)]
        have h1 : (univ.filter fun k : Fin 7 ↦ k ∈ ρ.free) = ρ.free := by ext k; simp
        have hfree_eq : ∏ k ∈ ρ.free, (1 + signVal (ρ.fill b k)) / 2 =
            ∏ k ∈ ρ.free, (1 + signVal (b k)) / 2 := by
          refine prod_congr rfl fun k hk ↦ ?_
          simp [PartialAssignment.fill, PartialAssignment.mem_free.1 hk]
        have hfix_one : ∏ k ∈ univ.filter (fun k : Fin 7 ↦ k ∉ ρ.free),
            (1 + signVal (ρ.fill b k)) / 2 = 1 := by
          refine prod_eq_one fun k hk ↦ ?_
          have hnf : ρ k ≠ none := by
            have := (mem_filter.1 hk).2
            rwa [PartialAssignment.mem_free] at this
          cases hρk : ρ k with
          | none => exact absurd hρk hnf
          | some c =>
            cases c
            · simp [PartialAssignment.fill, hρk, signVal]
            · exact absurd hρk (htrue k)
        rw [h1, hfree_eq, hfix_one, mul_one]
      rw [hfill_eq]
      have hfc_ρ (S : Finset (Fin 7)) (hS : #S = 2) :
          fourierCoeff (fun b ↦ -1 + 2 * ∏ k ∈ ρ.free, (1 + signVal (b k)) / 2) S =
            if S ⊆ ρ.free then 2 * (1 / 2 : ℝ) ^ #ρ.free else 0 := by
        have hne : S ≠ ∅ := by intro h0; rw [h0, card_empty] at hS; omega
        have hadd : fourierCoeff (fun b ↦ -1 + 2 * ∏ k ∈ ρ.free, (1 + signVal (b k)) / 2) S =
            fourierCoeff (fun _ : Fin 7 → Bool ↦ (-1 : ℝ)) S +
              2 * fourierCoeff (fun b ↦ ∏ k ∈ ρ.free, (1 + signVal (b k)) / 2) S := by
          simp only [fourierCoeff, add_mul, mul_assoc]
          rw [expect_add_distrib, ← mul_expect, ← mul_expect]
        rw [hadd, fourierCoeff_const, ite_eq_right hne, zero_add, hfc_prod]
        split_ifs <;> ring
      rw [fourierL1_eq_sum]
      have hsum_eq : ∑ S with #S = 2,
            |fourierCoeff (fun b ↦ -1 + 2 * ∏ k ∈ ρ.free, (1 + signVal (b k)) / 2) S| =
          (Nat.choose #ρ.free 2 : ℝ) * (2 * (1 / 2 : ℝ) ^ #ρ.free) := by
        have hrew : ∀ S ∈ univ.filter (fun S : Finset (Fin 7) ↦ #S = 2),
            |fourierCoeff (fun b ↦ -1 + 2 * ∏ k ∈ ρ.free, (1 + signVal (b k)) / 2) S| =
              if S ⊆ ρ.free then 2 * (1 / 2 : ℝ) ^ #ρ.free else 0 := by
          intro S hS
          rw [hfc_ρ S (mem_filter.1 hS).2]
          split_ifs
          · exact abs_of_nonneg (by positivity)
          · exact abs_zero
        rw [sum_congr rfl hrew, ← sum_filter, sum_const, nsmul_eq_mul]
        congr 1
        have hsub : ((univ.filter fun S : Finset (Fin 7) ↦ #S = 2).filter fun S ↦ S ⊆ ρ.free) =
            ρ.free.powersetCard 2 := by
          ext S
          simp only [mem_filter, mem_univ, true_and, mem_powersetCard]
          tauto
        rw [hsub, card_powersetCard]
      rw [hsum_eq]
      have hm_le : #ρ.free ≤ 7 := (card_le_univ _).trans_eq (by simp)
      set m : ℕ := #ρ.free
      interval_cases m <;> norm_num [Nat.choose]
  -- Now evaluate `(1/2) * ∑_{i ≠ j} |∂_{ij} f(1/2, ..., 1/2)| = 5103 / 2048`:
  have hfc_f (S : Finset (Fin 7)) (hS : S ≠ ∅) :
      fourierCoeff f S = 2 * (1 / 2 : ℝ) ^ 7 := by
    have hfun : f = fun b ↦ -1 + 2 * ∏ k ∈ (univ : Finset (Fin 7)), (1 + signVal (b k)) / 2 :=
      funext hf_eq
    rw [hfun]
    have hadd : fourierCoeff (fun b ↦ -1 + 2 * ∏ k ∈ (univ : Finset (Fin 7)),
          (1 + signVal (b k)) / 2) S =
        fourierCoeff (fun _ : Fin 7 → Bool ↦ (-1 : ℝ)) S +
          2 * fourierCoeff (fun b ↦ ∏ k ∈ (univ : Finset (Fin 7)), (1 + signVal (b k)) / 2) S := by
      simp only [fourierCoeff, add_mul, mul_assoc]
      rw [expect_add_distrib, ← mul_expect, ← mul_expect]
    rw [hadd, fourierCoeff_const, ite_eq_right hS, zero_add, hfc_prod, ite_eq_left (subset_univ S)]
    simp
  have hp_val (i j : Fin 7) (hij : i ≠ j) :
      multilinearPartial₂ f i j x = 2 * (1 / 2 : ℝ) ^ 7 * (3 / 2 : ℝ) ^ 5 := by
    rw [multilinearPartial₂_eq_sum]
    have hrew : ∀ S ∈ univ.filter (fun S : Finset (Fin 7) ↦ i ∈ S ∧ j ∈ S),
        fourierCoeff f S * ∏ k ∈ (S.erase i).erase j, x.ofLp k =
          2 * (1 / 2 : ℝ) ^ 7 * (1 / 2 : ℝ) ^ #((S.erase i).erase j) := by
      intro S hS
      have hiS : i ∈ S := (mem_filter.1 hS).2.1
      have hne : S ≠ ∅ := nonempty_iff_ne_empty.1 ⟨i, hiS⟩
      rw [hfc_f S hne]
      congr 1
      have hx_eq : ∀ k ∈ (S.erase i).erase j, x.ofLp k = (1 / 2 : ℝ) := fun _ _ ↦ rfl
      rw [prod_congr rfl hx_eq, prod_const]
    rw [sum_congr rfl hrew, ← mul_sum]
    congr 1
    let R : Finset (Fin 7) := (univ.erase i).erase j
    have hR_card : #R = 5 := by
      have hj_er : j ∈ (univ : Finset (Fin 7)).erase i := mem_erase.2 ⟨hij.symm, mem_univ j⟩
      rw [show R = (univ.erase i).erase j from rfl, card_erase_of_mem hj_er,
        card_erase_of_mem (mem_univ i)]
      simp
    have hbij : ∑ S ∈ univ.filter (fun S : Finset (Fin 7) ↦ i ∈ S ∧ j ∈ S),
          (1 / 2 : ℝ) ^ #((S.erase i).erase j) =
        ∑ T ∈ R.powerset, (1 / 2 : ℝ) ^ #T := by
      refine sum_bij (fun S _ ↦ (S.erase i).erase j) (fun S _ ↦ ?_) (fun S₁ h₁ S₂ h₂ heq ↦ ?_)
        (fun T hT ↦ ?_) (fun _ _ ↦ rfl)
      · rw [mem_powerset]
        intro k hk
        exact mem_erase.2 ⟨ne_of_mem_erase hk, mem_erase.2 ⟨ne_of_mem_erase (mem_of_mem_erase hk),
          mem_univ k⟩⟩
      · obtain ⟨hi₁, hj₁⟩ := (mem_filter.1 h₁).2
        obtain ⟨hi₂, hj₂⟩ := (mem_filter.1 h₂).2
        ext k
        by_cases hki : k = i
        · subst hki; simp [hi₁, hi₂]
        · by_cases hkj : k = j
          · subst hkj; simp [hj₁, hj₂]
          · have hmem := Finset.ext_iff.1 heq k
            simpa [mem_erase, hki, hkj] using hmem
      · refine ⟨insert i (insert j T), ?_, ?_⟩
        · simp
        · have hTR : T ⊆ R := mem_powerset.1 hT
          have hiT : i ∉ T := fun h ↦ by
            have := hTR h; simp [R] at this
          have hjT : j ∉ T := fun h ↦ by
            have := hTR h; simp [R] at this
          ext k
          simp only [mem_erase, mem_insert]
          by_cases hkj : k = j
          · subst hkj; simp [hjT]
          · by_cases hki : k = i
            · subst hki; simp [hiT]
            · simp [hki, hkj]
    rw [hbij]
    have hpow : ∑ T ∈ R.powerset, (1 / 2 : ℝ) ^ #T = (1 + (1 / 2 : ℝ)) ^ #R := by
      have h1 := prod_one_add (s := R) (f := fun _ : Fin 7 ↦ (1 / 2 : ℝ))
      simp only [prod_const] at h1
      exact h1.symm
    rw [hpow, hR_card]
    norm_num
  have hsum_val :
      (1 / 2 : ℝ) * (∑ i : Fin 7, ∑ j : Fin 7, if i ≠ j then |multilinearPartial₂ f i j x| else 0) =
        5103 / 2048 := by
    have hinner (i : Fin 7) :
        ∑ j : Fin 7, (if i ≠ j then |multilinearPartial₂ f i j x| else 0) =
          6 * (2 * (1 / 2 : ℝ) ^ 7 * (3 / 2 : ℝ) ^ 5) := by
      have hrew : ∀ j : Fin 7, (if i ≠ j then |multilinearPartial₂ f i j x| else 0) =
          if j ∈ (univ : Finset (Fin 7)).erase i then
            2 * (1 / 2 : ℝ) ^ 7 * (3 / 2 : ℝ) ^ 5 else 0 := by
        intro j
        by_cases hij : i = j
        · subst hij; simp
        · have hmem : j ∈ (univ : Finset (Fin 7)).erase i := mem_erase.2 ⟨Ne.symm hij, mem_univ j⟩
          rw [ite_eq_left hij, ite_eq_left hmem, hp_val i j hij, abs_of_nonneg (by positivity)]
      simp_rw [hrew]
      rw [← sum_filter, show (univ.filter fun j : Fin 7 ↦ j ∈ (univ : Finset (Fin 7)).erase i) =
          (univ : Finset (Fin 7)).erase i by ext j; simp, sum_const, card_erase_of_mem (mem_univ i)]
      simp [nsmul_eq_mul]
    simp_rw [hinner, sum_const, card_univ, Fintype.card_fin]
    norm_num
  exact ⟨hx_cube, hL_bound, hsum_val, by rw [hsum_val]; norm_num⟩

end Counterexamples

end Papers.toc_v018a017
