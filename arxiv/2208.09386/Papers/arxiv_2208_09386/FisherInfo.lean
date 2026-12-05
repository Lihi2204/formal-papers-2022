module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Górecki, Alberto Riccardi, Lorenzo
   Maccone, "Quantum metrology of noisy spreading channels", arXiv:2208.09386,
   https://arxiv.org/abs/2208.09386, DOI: https://doi.org/10.1103/PhysRevLett.129.240503.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Fisher Information, Cramér–Rao Bound, and Self-Projection Asymptotics

This module formalizes the classical estimation-theoretic results used throughout
Górecki–Riccardi–Maccone, *Quantum metrology of noisy spreading channels*
(`arXiv:2208.09386`, `main.tex`):

* Classical Fisher information for finite-outcome statistical models (`classicalFisherInfo`) and
  for continuous densities on `ℝ` (`continuousFisherInfo`).
* The Cramér–Rao lower bound and its `M`-repetition i.i.d. scaling (`cramer_rao_variance`,
  `cramer_rao_rmse_iid`; `main.tex:242–245`).
* Convexity of classical Fisher information under discrete and continuous mixtures
  (`classicalFisherInfo_mixture_le`, `continuousFisherInfo_integral_le`; `main.tex:319, 924–927`).
* Binary self-projection Fisher information (`binaryFisherInfo`), its exact `O(α)` asymptotic
  convergence `F_C(α) = F₀ + O(α)` (`binaryFisherInfo_sub_isBigO`,
  `binaryFisherInfo_sub_isBigO_of_contDiff`; `main.tex:260–287`), and its collapse to `0` under
  symmetric readout noise (`tendsto_noisyBinaryFisherInfo_zero`; `main.tex:289–305`).
* Unique maximization of the binomial likelihood at the empirical frequency
  (`binomialLikelihood_le_at_empirical`, `binomialLikelihood_lt_of_ne`;
  `main.tex:409–413, 711–713`).
-/

public section

namespace Papers.arxiv_2208_09386

open Filter Finset MeasureTheory Asymptotics
open scoped Topology

/-! ### Classical Fisher information on finite outcome spaces -/

/-- Classical Fisher information `F_C(p, α) = ∑ i, (p' i α)² / p i α` of a parameter-dependent
probability family `p : ι → ℝ → ℝ` at parameter value `α`. Terms with `p i α = 0` contribute `0`
via Lean's division convention (`0 / 0 = 0`), matching the standard restriction to the support. -/
noncomputable def classicalFisherInfo {ι : Type*} [Fintype ι]
    (p : ι → ℝ → ℝ) (α : ℝ) : ℝ :=
  ∑ i : ι, (deriv (p i) α) ^ 2 / p i α

/-- Sum formula for `classicalFisherInfo`. -/
theorem classicalFisherInfo_eq_sum {ι : Type*} [Fintype ι]
    (p : ι → ℝ → ℝ) (α : ℝ) :
    classicalFisherInfo p α = ∑ i : ι, (deriv (p i) α) ^ 2 / p i α := by rfl

/-- Classical Fisher information is nonnegative when all outcome probabilities are nonnegative. -/
theorem classicalFisherInfo_nonneg {ι : Type*} [Fintype ι]
    {p : ι → ℝ → ℝ} {α : ℝ} (hp : ∀ i, 0 ≤ p i α) :
    0 ≤ classicalFisherInfo p α := by
  refine Finset.sum_nonneg fun i _ ↦ ?_
  exact div_nonneg (sq_nonneg _) (hp i)

/-- Classical Fisher information of a binary measurement with success probability `p₀(α)` and
failure probability `1 - p₀(α)`. -/
noncomputable def binaryFisherInfo (p₀ : ℝ → ℝ) (α : ℝ) : ℝ :=
  (deriv p₀ α) ^ 2 / p₀ α + (deriv (fun t ↦ 1 - p₀ t) α) ^ 2 / (1 - p₀ α)

/-- Two-term formula for `binaryFisherInfo`. -/
theorem binaryFisherInfo_eq_add (p₀ : ℝ → ℝ) (α : ℝ) :
    binaryFisherInfo p₀ α =
      (deriv p₀ α) ^ 2 / p₀ α + (deriv (fun t ↦ 1 - p₀ t) α) ^ 2 / (1 - p₀ α) := by rfl

/-- `binaryFisherInfo` agrees with `classicalFisherInfo` on `Fin 2`. -/
theorem binaryFisherInfo_eq_classicalFisherInfo (p₀ : ℝ → ℝ) (α : ℝ) :
    binaryFisherInfo p₀ α =
      classicalFisherInfo (fun i : Fin 2 ↦ if i = 0 then p₀ else fun t ↦ 1 - p₀ t) α := by
  simp [binaryFisherInfo, classicalFisherInfo, Fin.sum_univ_two]

/-- Rewriting the binary Fisher information in terms of `p₁(α) = 1 - p₀(α)`
(`main.tex:281–284`). -/
theorem binaryFisherInfo_eq_div_mul {p₀ : ℝ → ℝ} {α : ℝ}
    (hdiff : DifferentiableAt ℝ p₀ α) (h0 : p₀ α ≠ 0) (h1 : 1 - p₀ α ≠ 0) :
    binaryFisherInfo p₀ α = (deriv (fun t ↦ 1 - p₀ t) α) ^ 2 / ((1 - p₀ α) * p₀ α) := by
  have hd : deriv (fun t ↦ 1 - p₀ t) α = -deriv p₀ α := by
    have h := (hasDerivAt_const α (1 : ℝ)).fun_sub hdiff.hasDerivAt
    rw [h.deriv, zero_sub]
  unfold binaryFisherInfo
  rw [hd]
  field_simp
  ring

/-! ### Cramér–Rao bound and i.i.d. `M`-repetition additivity (`main.tex:242–245`) -/

/-- If a nonnegative function vanishes at `α`, its derivative at `α` is `0`. -/
private lemma deriv_eq_zero_of_nonneg_of_eq_zero {f : ℝ → ℝ} {α : ℝ}
    (hf : ∀ t, 0 ≤ f t) (h0 : f α = 0) : deriv f α = 0 := by
  have hmin : IsLocalMin f α := Filter.Eventually.of_forall fun t ↦ by rw [h0]; exact hf t
  exact hmin.deriv_eq_zero

/-- **Finite-outcome Cramér–Rao inequality (variance form)** (`main.tex:242–245`).
For any family of probability distributions `p : ι → ℝ → ℝ` differentiable at `α` and any
unbiased estimator `T : ι → ℝ` (satisfying `∑ i, T i * p i t = t` near `α`), the variance
`∑ i, (T i - α)² * p i α` satisfies `1 ≤ Var(T) * F_C(p, α)`. -/
theorem one_le_variance_mul_classicalFisherInfo {ι : Type*} [Fintype ι]
    {p : ι → ℝ → ℝ} {T : ι → ℝ} {α : ℝ}
    (hp_nonneg : ∀ i t, 0 ≤ p i t)
    (hp_sum : ∀ᶠ t in 𝓝 α, ∑ i : ι, p i t = 1)
    (hp_diff : ∀ i, DifferentiableAt ℝ (p i) α)
    (hunbiased : ∀ᶠ t in 𝓝 α, ∑ i : ι, T i * p i t = t) :
    1 ≤ (∑ i : ι, (T i - α) ^ 2 * p i α) * classicalFisherInfo p α := by
  have hsum_deriv : ∑ i : ι, deriv (p i) α = 0 := by
    have h1 : HasDerivAt (fun t ↦ ∑ i : ι, p i t) (∑ i : ι, deriv (p i) α) α :=
      HasDerivAt.fun_sum fun i _ ↦ (hp_diff i).hasDerivAt
    have h2 : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 α := hasDerivAt_const α 1
    exact h1.unique (h2.congr_of_eventuallyEq hp_sum)
  have hest_deriv : ∑ i : ι, T i * deriv (p i) α = 1 := by
    have h1 : HasDerivAt (fun t ↦ ∑ i : ι, T i * p i t)
        (∑ i : ι, T i * deriv (p i) α) α :=
      HasDerivAt.fun_sum fun i _ ↦ (hp_diff i).hasDerivAt.const_mul (T i)
    have h2 : HasDerivAt (fun t : ℝ ↦ t) 1 α := hasDerivAt_id α
    exact h1.unique (h2.congr_of_eventuallyEq hunbiased)
  have hcentered : ∑ i : ι, (T i - α) * deriv (p i) α = 1 := by
    have hsub : ∑ i : ι, (T i - α) * deriv (p i) α =
        (∑ i : ι, T i * deriv (p i) α) - α * (∑ i : ι, deriv (p i) α) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsub, hest_deriv, hsum_deriv, mul_zero, sub_zero]
  let a : ι → ℝ := fun i ↦ (T i - α) * Real.sqrt (p i α)
  let b : ι → ℝ := fun i ↦ deriv (p i) α / Real.sqrt (p i α)
  have hab : ∀ i : ι, a i * b i = (T i - α) * deriv (p i) α := by
    intro i
    dsimp only [a, b]
    by_cases hpi : p i α = 0
    · have hdp : deriv (p i) α = 0 := deriv_eq_zero_of_nonneg_of_eq_zero (hp_nonneg i) hpi
      simp [hpi, hdp]
    · have hpos : 0 < Real.sqrt (p i α) :=
        Real.sqrt_pos.mpr (lt_of_le_of_ne (hp_nonneg i α) (Ne.symm hpi))
      field_simp [hpos.ne']
  have ha_sq : ∑ i : ι, (a i) ^ 2 = ∑ i : ι, (T i - α) ^ 2 * p i α := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [a]
    rw [mul_pow, Real.sq_sqrt (hp_nonneg i α)]
  have hb_sq : ∑ i : ι, (b i) ^ 2 = classicalFisherInfo p α := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [b]
    rw [div_pow, Real.sq_sqrt (hp_nonneg i α)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) a b
  rw [Finset.sum_congr rfl fun i _ ↦ hab i, hcentered, one_pow, ha_sq, hb_sq] at hcs
  exact hcs

/-- **Cramér–Rao variance lower bound** (`main.tex:242–245`):
`Var(T) ≥ 1 / F_C(p, α)` whenever `F_C(p, α) > 0`. -/
theorem cramer_rao_variance {ι : Type*} [Fintype ι]
    {p : ι → ℝ → ℝ} {T : ι → ℝ} {α : ℝ}
    (hp_nonneg : ∀ i t, 0 ≤ p i t)
    (hp_sum : ∀ᶠ t in 𝓝 α, ∑ i : ι, p i t = 1)
    (hp_diff : ∀ i, DifferentiableAt ℝ (p i) α)
    (hunbiased : ∀ᶠ t in 𝓝 α, ∑ i : ι, T i * p i t = t)
    (hF : 0 < classicalFisherInfo p α) :
    (classicalFisherInfo p α)⁻¹ ≤ ∑ i : ι, (T i - α) ^ 2 * p i α := by
  have h := one_le_variance_mul_classicalFisherInfo hp_nonneg hp_sum hp_diff hunbiased
  exact (inv_le_iff_one_le_mul₀ hF).mpr h

/-- The `M`-fold i.i.d. product distribution `p^{(M)}(x | α) = ∏ k : Fin M, p (x k) α`. -/
def iidDist {ι : Type*} (M : ℕ) (p : ι → ℝ → ℝ) (x : Fin M → ι) (α : ℝ) : ℝ :=
  ∏ k : Fin M, p (x k) α

/-- Product formula for `iidDist`. -/
theorem iidDist_eq_prod {ι : Type*} (M : ℕ) (p : ι → ℝ → ℝ) (x : Fin M → ι) (α : ℝ) :
    iidDist M p x α = ∏ k : Fin M, p (x k) α := by rfl

/-- Additivity of classical Fisher information for `M` independent identical repetitions:
`F_C(p^{(M)}, α) = M * F_C(p, α)` (`main.tex:242–245`). -/
theorem classicalFisherInfo_iid {ι : Type*} [Fintype ι]
    (M : ℕ) {p : ι → ℝ → ℝ} {α : ℝ}
    (hp_nonneg : ∀ i t, 0 ≤ p i t)
    (hp_sum : ∑ i : ι, p i α = 1)
    (hp_sum_deriv : ∑ i : ι, deriv (p i) α = 0)
    (hp_diff : ∀ i, DifferentiableAt ℝ (p i) α) :
    classicalFisherInfo (iidDist M p) α = (M : ℝ) * classicalFisherInfo p α := by
  classical
  have hderiv_iid (x : Fin M → ι) :
      deriv (iidDist M p x) α =
        ∑ k : Fin M, deriv (p (x k)) α * ∏ j ∈ Finset.univ.erase k, p (x j) α := by
    have h := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin M)))
      (f := fun k t ↦ p (x k) t) (x := α) (fun k _ ↦ (hp_diff (x k)).hasDerivAt)
    have heq : (fun t ↦ ∏ k : Fin M, p (x k) t) = iidDist M p x := rfl
    rw [heq] at h
    simpa only [smul_eq_mul, mul_comm] using h.deriv
  have hterm (x : Fin M → ι) :
      (deriv (iidDist M p x) α) ^ 2 / iidDist M p x α =
        if ∀ k : Fin M, p (x k) α ≠ 0 then
          (∑ k : Fin M, deriv (p (x k)) α / p (x k) α) ^ 2 * iidDist M p x α
        else 0 := by
    split_ifs with hnz
    · have hprod_ne : iidDist M p x α ≠ 0 := by
        unfold iidDist
        exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ hnz k
      have hratio : deriv (iidDist M p x) α =
          (∑ k : Fin M, deriv (p (x k)) α / p (x k) α) * iidDist M p x α := by
        rw [hderiv_iid, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hsplit : iidDist M p x α =
            p (x k) α * ∏ j ∈ Finset.univ.erase k, p (x j) α := by
          unfold iidDist
          exact (Finset.mul_prod_erase Finset.univ (fun j ↦ p (x j) α) (Finset.mem_univ k)).symm
        rw [hsplit]
        have hk : p (x k) α ≠ 0 := hnz k
        field_simp
      rw [hratio]
      field_simp
    · push Not at hnz
      obtain ⟨k₀, hk₀⟩ := hnz
      have hprod_zero : iidDist M p x α = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k₀) hk₀
      simp [hprod_zero]
  let score : ι → ℝ := fun i ↦ deriv (p i) α / p i α
  have hscore_mul (i : ι) : score i * p i α = deriv (p i) α := by
    dsimp only [score]
    by_cases hi : p i α = 0
    · rw [hi, mul_zero, deriv_eq_zero_of_nonneg_of_eq_zero (hp_nonneg i) hi]
    · exact div_mul_cancel₀ _ hi
  have hscore_sq_mul (i : ι) : (score i) ^ 2 * p i α = (deriv (p i) α) ^ 2 / p i α := by
    dsimp only [score]
    by_cases hi : p i α = 0
    · simp [hi]
    · field_simp
  have hterm_all (x : Fin M → ι) :
      (deriv (iidDist M p x) α) ^ 2 / iidDist M p x α =
        ∑ k : Fin M, ∑ l : Fin M, score (x k) * score (x l) * iidDist M p x α := by
    rw [hterm]
    split_ifs with hnz
    · rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul]
    · push Not at hnz
      obtain ⟨k₀, hk₀⟩ := hnz
      have hprod_zero : iidDist M p x α = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k₀) hk₀
      simp [hprod_zero]
  unfold classicalFisherInfo
  simp_rw [hterm_all]
  rw [Finset.sum_comm]
  trans ∑ k : Fin M, ∑ l : Fin M, ∑ x : Fin M → ι,
      score (x k) * score (x l) * iidDist M p x α
  · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
  have hinner (k l : Fin M) :
      (∑ x : Fin M → ι, score (x k) * score (x l) * iidDist M p x α) =
        if k = l then ∑ i : ι, (deriv (p i) α) ^ 2 / p i α else 0 := by
    let g : Fin M → ι → ℝ := fun j i ↦
      (if j = k then score i else 1) * (if j = l then score i else 1) * p i α
    have hfact (x : Fin M → ι) :
        score (x k) * score (x l) * iidDist M p x α = ∏ j : Fin M, g j (x j) := by
      dsimp only [g, iidDist]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      simp [Finset.prod_ite_eq']
    simp_rw [hfact]
    rw [← Fintype.prod_sum g]
    split_ifs with hkl
    · subst hkl
      have hval (j : Fin M) :
          (∑ i : ι, g j i) =
            if j = k then ∑ i : ι, (deriv (p i) α) ^ 2 / p i α else 1 := by
        dsimp only [g]
        split_ifs with hjk
        · subst hjk
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simpa [sq] using hscore_sq_mul i
        · simpa using hp_sum
      simp_rw [hval]
      simp
    · refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      dsimp only [g]
      have hne : k ≠ l := hkl
      simp only [ite_true, hne, ite_false, mul_one]
      simp_rw [hscore_mul]
      exact hp_sum_deriv
  simp_rw [hinner]
  simp

/-- **Cramér–Rao RMSE bound for `M` i.i.d. repetitions** (`main.tex:242–245`):
`√(Var(T)) ≥ 1 / (√M * √(F_C(p, α)))` for any unbiased estimator `T : (Fin M → ι) → ℝ`. -/
theorem cramer_rao_rmse_iid {ι : Type*} [Fintype ι]
    {M : ℕ} (hM : 0 < M) {p : ι → ℝ → ℝ} {T : (Fin M → ι) → ℝ} {α : ℝ}
    (hp_nonneg : ∀ i t, 0 ≤ p i t)
    (hp_sum : ∀ᶠ t in 𝓝 α, ∑ i : ι, p i t = 1)
    (hp_diff : ∀ i, DifferentiableAt ℝ (p i) α)
    (hunbiased : ∀ᶠ t in 𝓝 α, ∑ x : Fin M → ι, T x * iidDist M p x t = t)
    (hF : 0 < classicalFisherInfo p α) :
    1 / (Real.sqrt M * Real.sqrt (classicalFisherInfo p α)) ≤
      Real.sqrt (∑ x : Fin M → ι, (T x - α) ^ 2 * iidDist M p x α) := by
  have hiid_nonneg : ∀ x t, 0 ≤ iidDist M p x t := fun x t ↦
    Finset.prod_nonneg fun k _ ↦ hp_nonneg (x k) t
  have hiid_sum : ∀ᶠ t in 𝓝 α, ∑ x : Fin M → ι, iidDist M p x t = 1 := by
    filter_upwards [hp_sum] with t ht
    unfold iidDist
    rw [← Fintype.prod_sum (fun (_ : Fin M) (i : ι) ↦ p i t)]
    simp [ht]
  have hiid_diff : ∀ x, DifferentiableAt ℝ (iidDist M p x) α := fun x ↦
    DifferentiableAt.fun_finsetProd fun k _ ↦ hp_diff (x k)
  have hsum_at : ∑ i : ι, p i α = 1 := hp_sum.self_of_nhds
  have hsum_deriv : ∑ i : ι, deriv (p i) α = 0 := by
    have h1 : HasDerivAt (fun t ↦ ∑ i : ι, p i t) (∑ i : ι, deriv (p i) α) α :=
      HasDerivAt.fun_sum fun i _ ↦ (hp_diff i).hasDerivAt
    have h2 : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 α := hasDerivAt_const α 1
    exact h1.unique (h2.congr_of_eventuallyEq hp_sum)
  have hF_iid : classicalFisherInfo (iidDist M p) α = (M : ℝ) * classicalFisherInfo p α :=
    classicalFisherInfo_iid M hp_nonneg hsum_at hsum_deriv hp_diff
  have hF_iid_pos : 0 < classicalFisherInfo (iidDist M p) α := by
    rw [hF_iid]
    exact mul_pos (Nat.cast_pos.mpr hM) hF
  have hvar := cramer_rao_variance hiid_nonneg hiid_sum hiid_diff hunbiased hF_iid_pos
  rw [hF_iid] at hvar
  have hsqrt := Real.sqrt_le_sqrt hvar
  rw [Real.sqrt_inv, Real.sqrt_mul (Nat.cast_nonneg M), ← one_div] at hsqrt
  exact hsqrt

/-! ### Convexity of classical Fisher information (`main.tex:319, 924–927`) -/

/-- Elementary Sedrakyan / Engel inequality for integrals: for nonnegative `a` and arbitrary `b`
with `b² / a` integrable and `b(x) = 0` whenever `a(x) = 0`,
`(∫ b)² / (∫ a) ≤ ∫ b² / a`. -/
theorem sq_integral_div_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a b : Ω → ℝ}
    (ha_nonneg : ∀ ω, 0 ≤ a ω)
    (ha_int : Integrable a μ)
    (hb_int : Integrable b μ)
    (hratio_int : Integrable (fun ω ↦ (b ω) ^ 2 / a ω) μ)
    (hzero : ∀ ω, a ω = 0 → b ω = 0) :
    (∫ ω, b ω ∂μ) ^ 2 / (∫ ω, a ω ∂μ) ≤ ∫ ω, (b ω) ^ 2 / a ω ∂μ := by
  set A := ∫ ω, a ω ∂μ
  set B := ∫ ω, b ω ∂μ
  set C := ∫ ω, (b ω) ^ 2 / a ω ∂μ
  have hA_nonneg : 0 ≤ A := integral_nonneg ha_nonneg
  have hC_nonneg : 0 ≤ C := integral_nonneg fun ω ↦ div_nonneg (sq_nonneg _) (ha_nonneg ω)
  by_cases hA0 : A = 0
  · rw [hA0, div_zero]
    exact hC_nonneg
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nonneg (Ne.symm hA0)
    have hquad (t : ℝ) : 0 ≤ t ^ 2 * A - 2 * t * B + C := by
      have hpt : ∀ ω, 0 ≤ t ^ 2 * a ω - 2 * t * b ω + (b ω) ^ 2 / a ω := by
        intro ω
        by_cases ha : a ω = 0
        · simp [ha, hzero ω ha]
        · have ha_pos : 0 < a ω := lt_of_le_of_ne (ha_nonneg ω) (Ne.symm ha)
          have hid : t ^ 2 * a ω - 2 * t * b ω + (b ω) ^ 2 / a ω =
              (t * a ω - b ω) ^ 2 / a ω := by
            field_simp
            ring
          rw [hid]
          exact div_nonneg (sq_nonneg _) ha_pos.le
      have hint1 : Integrable (fun ω ↦ t ^ 2 * a ω - 2 * t * b ω) μ :=
        (ha_int.const_mul (t ^ 2)).sub (hb_int.const_mul (2 * t))
      have hint : 0 ≤ ∫ ω, (t ^ 2 * a ω - 2 * t * b ω + (b ω) ^ 2 / a ω) ∂μ :=
        integral_nonneg (μ := μ) hpt
      rw [integral_add hint1 hratio_int,
        integral_sub (ha_int.const_mul (t ^ 2)) (hb_int.const_mul (2 * t)),
        integral_const_mul, integral_const_mul] at hint
      exact hint
    have hspec := hquad (B / A)
    have hsimp : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by
      field_simp
      ring
    linarith

/-- Convexity of finite-outcome classical Fisher information under continuous probability mixtures
(`main.tex:319`). -/
theorem classicalFisherInfo_mixture_le {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} {p : Ω → ι → ℝ → ℝ} {α : ℝ}
    (hp_nonneg : ∀ ω i t, 0 ≤ p ω i t)
    (hp_int : ∀ i, Integrable (fun ω ↦ p ω i α) μ)
    (hdp_int : ∀ i, Integrable (fun ω ↦ deriv (p ω i) α) μ)
    (hratio_int : ∀ i, Integrable (fun ω ↦ (deriv (p ω i) α) ^ 2 / p ω i α) μ)
    (hderiv_int : ∀ i,
      deriv (fun t ↦ ∫ ω, p ω i t ∂μ) α = ∫ ω, deriv (p ω i) α ∂μ) :
    classicalFisherInfo (fun i t ↦ ∫ ω, p ω i t ∂μ) α ≤
      ∫ ω, classicalFisherInfo (p ω) α ∂μ := by
  unfold classicalFisherInfo
  rw [integral_finsetSum _ fun i _ ↦ hratio_int i]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [hderiv_int i]
  exact sq_integral_div_integral_le (fun ω ↦ hp_nonneg ω i α) (hp_int i) (hdp_int i)
    (hratio_int i) (fun ω h0 ↦ deriv_eq_zero_of_nonneg_of_eq_zero (hp_nonneg ω i) h0)

/-- Classical Fisher information of a continuous probability density `p(x | α)` on `ℝ`:
`F_C(p, α) = ∫ x, (∂_α p(x | α))² / p(x | α)` (`main.tex:943–945`). -/
noncomputable def continuousFisherInfo (p : ℝ → ℝ → ℝ) (α : ℝ) : ℝ :=
  ∫ x : ℝ, (deriv (p x) α) ^ 2 / p x α

/-- Integral formula for `continuousFisherInfo`. -/
theorem continuousFisherInfo_eq_integral (p : ℝ → ℝ → ℝ) (α : ℝ) :
    continuousFisherInfo p α = ∫ x : ℝ, (deriv (p x) α) ^ 2 / p x α := by rfl

/-- Convexity of continuous classical Fisher information under mixing over a parameter `φ`
(`main.tex:924–927`). -/
theorem continuousFisherInfo_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SFinite μ] {p : Ω → ℝ → ℝ → ℝ} {α : ℝ}
    (hp_nonneg : ∀ ω x t, 0 ≤ p ω x t)
    (hp_int : ∀ x, Integrable (fun ω ↦ p ω x α) μ)
    (hdp_int : ∀ x, Integrable (fun ω ↦ deriv (p ω x) α) μ)
    (hderiv_int : ∀ x, deriv (fun t ↦ ∫ ω, p ω x t ∂μ) α = ∫ ω, deriv (p ω x) α ∂μ)
    (hmix_int : Integrable (fun x ↦
      (deriv (fun t ↦ ∫ ω, p ω x t ∂μ) α) ^ 2 / ∫ ω, p ω x α ∂μ) volume)
    (hprod_int : Integrable (fun q : ℝ × Ω ↦ (deriv (p q.2 q.1) α) ^ 2 / p q.2 q.1 α)
      (volume.prod μ)) :
    continuousFisherInfo (fun x t ↦ ∫ ω, p ω x t ∂μ) α ≤
      ∫ ω, continuousFisherInfo (p ω) α ∂μ := by
  unfold continuousFisherInfo
  have hinner_int : ∀ᵐ x ∂volume, Integrable (fun ω ↦ (deriv (p ω x) α) ^ 2 / p ω x α) μ :=
    hprod_int.prod_right_ae
  have hpt : ∀ᵐ x ∂volume,
      (deriv (fun t ↦ ∫ ω, p ω x t ∂μ) α) ^ 2 / (∫ ω, p ω x α ∂μ) ≤
        ∫ ω, (deriv (p ω x) α) ^ 2 / p ω x α ∂μ := by
    filter_upwards [hinner_int] with x hx
    rw [hderiv_int x]
    exact sq_integral_div_integral_le (fun ω ↦ hp_nonneg ω x α) (hp_int x) (hdp_int x) hx
      (fun ω h0 ↦ deriv_eq_zero_of_nonneg_of_eq_zero (hp_nonneg ω x) h0)
  calc
    ∫ x : ℝ, (deriv (fun t ↦ ∫ ω, p ω x t ∂μ) α) ^ 2 / (∫ ω, p ω x α ∂μ)
      ≤ ∫ x : ℝ, ∫ ω, (deriv (p ω x) α) ^ 2 / p ω x α ∂μ :=
        integral_mono_ae hmix_int hprod_int.integral_prod_left hpt
    _ = ∫ ω, ∫ x : ℝ, (deriv (p ω x) α) ^ 2 / p ω x α ∂volume ∂μ :=
        integral_integral_swap hprod_int

/-! ### Self-projection binary Fisher information asymptotics (`main.tex:260–305`) -/

/-- **Asymptotic optimality of self-projection measurement** (`main.tex:260–287`).
If the survival probability `p₀(α) = Tr(ρ_α |ψ⟩⟨ψ|)` satisfies the quadratic Bures expansion
`p₀(α) = 1 - (1/4) F₀ α² + O(α³)` and derivative expansion `p₀'(α) = -(1/2) F₀ α + O(α²)` as
`α → 0⁺` with `F₀ > 0`, then the binary classical Fisher information of `{|ψ⟩⟨ψ|, I - |ψ⟩⟨ψ|}`
satisfies `F_C(α) = F₀ + O(α)` as `α → 0⁺`. -/
theorem binaryFisherInfo_sub_isBigO {p₀ : ℝ → ℝ} {F₀ : ℝ} (hF : 0 < F₀)
    (hdiff : ∀ᶠ α in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ p₀ α)
    (hp₀ : (fun α ↦ p₀ α - (1 - F₀ / 4 * α ^ 2)) =O[𝓝[>] (0 : ℝ)] fun α ↦ α ^ 3)
    (hdp₀ : (fun α ↦ deriv p₀ α - (-(F₀ / 2) * α)) =O[𝓝[>] (0 : ℝ)] fun α ↦ α ^ 2) :
    (fun α ↦ binaryFisherInfo p₀ α - F₀) =O[𝓝[>] (0 : ℝ)] id := by
  rw [Asymptotics.isBigO_iff] at hp₀ hdp₀ ⊢
  obtain ⟨C₁, hC₁⟩ := hp₀
  obtain ⟨C₂, hC₂⟩ := hdp₀
  have hC₁_nonneg : 0 ≤ C₁ := by
    obtain ⟨α, hα, hαpos⟩ := (hC₁.and self_mem_nhdsWithin).exists
    have hpos : 0 < ‖α ^ 3‖ := by rw [Real.norm_eq_abs]; exact abs_pos.mpr (pow_pos hαpos 3).ne'
    exact nonneg_of_mul_nonneg_left (le_trans (norm_nonneg _) hα) hpos
  have hC₂_nonneg : 0 ≤ C₂ := by
    obtain ⟨α, hα, hαpos⟩ := (hC₂.and self_mem_nhdsWithin).exists
    have hpos : 0 < ‖α ^ 2‖ := by rw [Real.norm_eq_abs]; exact abs_pos.mpr (pow_pos hαpos 2).ne'
    exact nonneg_of_mul_nonneg_left (le_trans (norm_nonneg _) hα) hpos
  let δ₁ := F₀ / (8 * (C₁ + 1))
  let δ₂ := Real.sqrt (1 / (F₀ + 1))
  have hsmall₁ : ∀ᶠ α in 𝓝[>] (0 : ℝ), α < δ₁ :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT (show (0 : ℝ) < δ₁ by positivity)) fun _ h ↦ h.2
  have hsmall₂ : ∀ᶠ α in 𝓝[>] (0 : ℝ), α < δ₂ :=
    Filter.mem_of_superset
      (Ioo_mem_nhdsGT (show (0 : ℝ) < δ₂ from Real.sqrt_pos.mpr (by positivity)))
      fun _ h ↦ h.2
  have hsmall₃ : ∀ᶠ α in 𝓝[>] (0 : ℝ), α < 1 :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)) fun _ h ↦ h.2
  let K : ℝ := (16 / F₀) * (F₀ * C₂ + C₂ ^ 2 + F₀ * C₁ + F₀ ^ 3)
  refine ⟨K, ?_⟩
  filter_upwards [hdiff, hC₁, hC₂, self_mem_nhdsWithin, hsmall₁, hsmall₂, hsmall₃] with
    α hdiffα h₁ h₂ hαpos hlt₁ hlt₂ hlt₃
  have hα_pos : 0 < α := hαpos
  simp only [Real.norm_eq_abs, abs_of_pos hα_pos, abs_of_pos (pow_pos hα_pos 2),
    abs_of_pos (pow_pos hα_pos 3), id_eq] at h₁ h₂ ⊢
  set u := p₀ α - (1 - F₀ / 4 * α ^ 2)
  set v := deriv p₀ α - -(F₀ / 2) * α
  have hp₁_eq : 1 - p₀ α = F₀ / 4 * α ^ 2 - u := by dsimp only [u]; ring
  have hp₀_eq : p₀ α = 1 - (F₀ / 4 * α ^ 2 - u) := by dsimp only [u]; ring
  have hdp_eq : deriv p₀ α = -(F₀ / 2) * α + v := by dsimp only [v]; ring
  have hu_lt : |u| ≤ F₀ / 8 * α ^ 2 := by
    have hC₁α : C₁ * α ≤ F₀ / 8 := by
      have h3 : (C₁ + 1) * δ₁ = F₀ / 8 := by dsimp only [δ₁]; field_simp
      nlinarith
    calc |u| ≤ C₁ * α ^ 3 := h₁
      _ = (C₁ * α) * α ^ 2 := by ring
      _ ≤ (F₀ / 8) * α ^ 2 := by nlinarith [sq_nonneg α]
  have hp₁_lb : F₀ / 8 * α ^ 2 ≤ 1 - p₀ α := by
    rw [hp₁_eq]; linarith [(abs_le.mp hu_lt).2]
  have hp₁_ub : 1 - p₀ α ≤ 3 / 8 * (F₀ * α ^ 2) := by
    rw [hp₁_eq]; linarith [(abs_le.mp hu_lt).1]
  have hp₁_pos : 0 < 1 - p₀ α := lt_of_lt_of_le (by positivity) hp₁_lb
  have hα_sq_lt : α ^ 2 < 1 / (F₀ + 1) := by
    calc α ^ 2 < δ₂ ^ 2 := by nlinarith
      _ = 1 / (F₀ + 1) := Real.sq_sqrt (by positivity)
  have hFα_sq : F₀ * α ^ 2 < 1 := by
    have hlt : F₀ * (1 / (F₀ + 1)) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]; linarith
    nlinarith
  have hp₀_lb : (1 / 2 : ℝ) ≤ p₀ α := by
    rw [hp₀_eq]; linarith
  have hp₀_pos : 0 < p₀ α := lt_of_lt_of_le (by norm_num) hp₀_lb
  rw [binaryFisherInfo_eq_div_mul hdiffα hp₀_pos.ne' hp₁_pos.ne']
  have hd_sub : deriv (fun t ↦ 1 - p₀ t) α = -deriv p₀ α := by
    have h := (hasDerivAt_const α (1 : ℝ)).fun_sub hdiffα.hasDerivAt
    rw [h.deriv, zero_sub]
  rw [hd_sub, neg_sq]
  have hden_pos : 0 < (1 - p₀ α) * p₀ α := mul_pos hp₁_pos hp₀_pos
  have hden_lb : F₀ / 16 * α ^ 2 ≤ (1 - p₀ α) * p₀ α := by nlinarith
  have hnum_eq : (deriv p₀ α) ^ 2 - (1 - p₀ α) * p₀ α * F₀ =
      -F₀ * α * v + v ^ 2 + F₀ * u + F₀ * (1 - p₀ α) ^ 2 := by
    rw [hdp_eq, hp₀_eq]; ring
  rw [div_sub' hden_pos.ne', abs_div, abs_of_pos hden_pos, hnum_eq]
  have hpow4 : α ^ 4 ≤ α ^ 3 := by
    have hle : α ^ 3 * α ≤ α ^ 3 * 1 := mul_le_mul_of_nonneg_left hlt₃.le (pow_nonneg hα_pos.le 3)
    linarith [show α ^ 4 = α ^ 3 * α by ring]
  have ht1 : |-F₀ * α * v| ≤ F₀ * C₂ * α ^ 3 := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos hF, abs_of_pos hα_pos]
    calc F₀ * α * |v| ≤ F₀ * α * (C₂ * α ^ 2) :=
          mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = F₀ * C₂ * α ^ 3 := by ring
  have ht2 : |v ^ 2| ≤ C₂ ^ 2 * α ^ 3 := by
    rw [abs_pow]
    calc |v| ^ 2 ≤ (C₂ * α ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg v) h₂ 2
      _ = C₂ ^ 2 * α ^ 4 := by ring
      _ ≤ C₂ ^ 2 * α ^ 3 := mul_le_mul_of_nonneg_left hpow4 (sq_nonneg C₂)
  have ht3 : |F₀ * u| ≤ F₀ * C₁ * α ^ 3 := by
    rw [abs_mul, abs_of_pos hF]
    calc F₀ * |u| ≤ F₀ * (C₁ * α ^ 3) := mul_le_mul_of_nonneg_left h₁ hF.le
      _ = F₀ * C₁ * α ^ 3 := by ring
  have ht4 : |F₀ * (1 - p₀ α) ^ 2| ≤ F₀ ^ 3 * α ^ 3 := by
    rw [abs_of_pos (mul_pos hF (sq_pos_of_pos hp₁_pos))]
    have hsq : (1 - p₀ α) ^ 2 ≤ (3 / 8 * (F₀ * α ^ 2)) ^ 2 :=
      pow_le_pow_left₀ hp₁_pos.le hp₁_ub 2
    calc F₀ * (1 - p₀ α) ^ 2 ≤ F₀ * (3 / 8 * (F₀ * α ^ 2)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hF.le
      _ = (9 / 64 : ℝ) * F₀ ^ 3 * α ^ 4 := by ring
      _ ≤ 1 * F₀ ^ 3 * α ^ 3 := by
          have h1' : (9 / 64 : ℝ) * F₀ ^ 3 ≤ 1 * F₀ ^ 3 :=
            mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hF.le 3)
          exact mul_le_mul h1' hpow4 (pow_nonneg hα_pos.le 4) (by positivity)
      _ = F₀ ^ 3 * α ^ 3 := by ring
  have hnum_ub : |-F₀ * α * v + v ^ 2 + F₀ * u + F₀ * (1 - p₀ α) ^ 2| ≤
      (F₀ * C₂ + C₂ ^ 2 + F₀ * C₁ + F₀ ^ 3) * α ^ 3 := by
    have htri := abs_add_le (-F₀ * α * v + v ^ 2 + F₀ * u) (F₀ * (1 - p₀ α) ^ 2)
    have htri2 := abs_add_le (-F₀ * α * v + v ^ 2) (F₀ * u)
    have htri3 := abs_add_le (-F₀ * α * v) (v ^ 2)
    linarith
  calc |-F₀ * α * v + v ^ 2 + F₀ * u + F₀ * (1 - p₀ α) ^ 2| / ((1 - p₀ α) * p₀ α)
      ≤ ((F₀ * C₂ + C₂ ^ 2 + F₀ * C₁ + F₀ ^ 3) * α ^ 3) / (F₀ / 16 * α ^ 2) :=
        div_le_div₀ (by positivity) hnum_ub (by positivity) hden_lb
    _ = K * α := by
        dsimp only [K]
        field_simp

/-- Corollary for `C³` survival probabilities: if `p₀` is `C³` on a neighborhood of `0` with
`p₀(0) = 1`, `p₀'(0) = 0`, `p₀''(0) = -F₀ / 2` (`F₀ > 0`), then the self-projection binary Fisher
information satisfies `F_C(α) = F₀ + O(α)` as `α → 0⁺` (`main.tex:260–287`). -/
theorem binaryFisherInfo_sub_isBigO_of_contDiff {p₀ : ℝ → ℝ} {F₀ : ℝ} (hF : 0 < F₀)
    (hsmooth : ContDiffAt ℝ 3 p₀ 0)
    (h0 : p₀ 0 = 1)
    (h1 : deriv p₀ 0 = 0)
    (h2 : deriv (deriv p₀) 0 = -(F₀ / 2)) :
    (fun α ↦ binaryFisherInfo p₀ α - F₀) =O[𝓝[>] (0 : ℝ)] id := by
  obtain ⟨u, hu_mem, hcd_u⟩ := hsmooth.contDiffOn (by decide : (3 : WithTop ℕ∞) ≤ 3) (by simp)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hu_mem
  have hcd : ContDiffOn ℝ 3 p₀ (Metric.ball (0 : ℝ) r) := hcd_u.mono hr_sub
  have hmem : Metric.ball (0 : ℝ) r ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hr_pos
  have hdiff : ∀ᶠ α in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ p₀ α := by
    refine nhdsWithin_le_nhds ?_
    filter_upwards [hmem] with α hα
    exact (hcd.differentiableOn (by decide)).differentiableAt (Metric.isOpen_ball.mem_nhds hα)
  let δ := r / 2
  have hδ : 0 < δ := half_pos hr_pos
  have hIcc_sub : Set.Icc (0 : ℝ) δ ⊆ Metric.ball (0 : ℝ) r := fun x hx ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    have hx2 : x ≤ r / 2 := hx.2
    linarith
  have hcd_Icc : ContDiffOn ℝ 3 p₀ (Set.Icc 0 δ) := hcd.mono hIcc_sub
  have hcont3 : ContinuousOn (iteratedDerivWithin 3 p₀ (Set.Icc 0 δ)) (Set.Icc 0 δ) :=
    hcd_Icc.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hδ)
  obtain ⟨M₃, hM₃⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont3
  have hp₀_bigO : (fun α ↦ p₀ α - (1 - F₀ / 4 * α ^ 2)) =O[𝓝[>] (0 : ℝ)] fun α ↦ α ^ 3 := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨M₃ / 2, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hδ] with α hα
    have hα_pos : 0 < α := hα.1
    have hα_mem : α ∈ Set.Icc (0 : ℝ) δ := ⟨hα.1.le, hα.2.le⟩
    have htaylor := taylor_mean_remainder_bound (f := p₀) (a := 0) (b := δ) (n := 2) (C := M₃)
      hcd_Icc hα_mem hM₃
    have heval : taylorWithinEval p₀ 2 (Set.Icc 0 δ) 0 α = 1 - F₀ / 4 * α ^ 2 := by
      simp only [taylorWithinEval_succ, taylor_within_zero_eval, sub_zero, Nat.factorial_zero,
        Nat.factorial_one, Nat.cast_zero, Nat.cast_one, zero_add, mul_one, inv_one, one_mul,
        pow_one, smul_eq_mul]
      have hd1 : iteratedDerivWithin 1 p₀ (Set.Icc 0 δ) 0 = 0 := by
        rw [iteratedDerivWithin_one,
          ((hcd.differentiableOn (by decide)).differentiableAt
            (Metric.isOpen_ball.mem_nhds
              (Metric.mem_ball_self hr_pos))).hasDerivAt.hasDerivWithinAt.derivWithin
            ((uniqueDiffOn_Icc hδ) 0 (Set.left_mem_Icc.mpr hδ.le)), h1]
      have hd2 : iteratedDerivWithin 2 p₀ (Set.Icc 0 δ) 0 = -(F₀ / 2) := by
        have hderiv_eq : Set.EqOn (derivWithin p₀ (Set.Icc 0 δ)) (deriv p₀) (Set.Icc 0 δ) := by
          intro x hx
          exact ((hcd.differentiableOn (by decide)).differentiableAt
            (Metric.isOpen_ball.mem_nhds (hIcc_sub hx))).hasDerivAt.hasDerivWithinAt.derivWithin
            ((uniqueDiffOn_Icc hδ) x hx)
        rw [iteratedDerivWithin_succ, iteratedDerivWithin_one,
          derivWithin_congr hderiv_eq (hderiv_eq (Set.left_mem_Icc.mpr hδ.le))]
        have hdiff_d : DifferentiableAt ℝ (deriv p₀) 0 := by
          have h1' : ContDiffOn ℝ 2 (deriv p₀) (Metric.ball 0 r) :=
            hcd.deriv_of_isOpen Metric.isOpen_ball (m := 2) (by decide)
          exact (h1'.differentiableOn (by decide)).differentiableAt
            (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos))
        rw [hdiff_d.hasDerivAt.hasDerivWithinAt.derivWithin
          ((uniqueDiffOn_Icc hδ) 0 (Set.left_mem_Icc.mpr hδ.le)), h2]
      rw [h0, hd1, hd2]
      ring
    rw [heval] at htaylor
    simpa only [sub_zero, Nat.factorial_two, Nat.cast_ofNat, Real.norm_eq_abs,
      abs_of_pos (pow_pos hα_pos 3), div_mul_eq_mul_div] using htaylor
  have hdp₀_bigO : (fun α ↦ deriv p₀ α - (-(F₀ / 2) * α)) =O[𝓝[>] (0 : ℝ)] fun α ↦ α ^ 2 := by
    have hcd_d : ContDiffOn ℝ 2 (deriv p₀) (Metric.ball 0 r) :=
      hcd.deriv_of_isOpen Metric.isOpen_ball (m := 2) (by decide)
    have hcd_d_Icc : ContDiffOn ℝ 2 (deriv p₀) (Set.Icc 0 δ) := hcd_d.mono hIcc_sub
    have hcont2 : ContinuousOn (iteratedDerivWithin 2 (deriv p₀) (Set.Icc 0 δ)) (Set.Icc 0 δ) :=
      hcd_d_Icc.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hδ)
    obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont2
    rw [Asymptotics.isBigO_iff]
    refine ⟨M₂, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hδ] with α hα
    have hα_pos : 0 < α := hα.1
    have hα_mem : α ∈ Set.Icc (0 : ℝ) δ := ⟨hα.1.le, hα.2.le⟩
    have htaylor := taylor_mean_remainder_bound (f := deriv p₀) (a := 0) (b := δ) (n := 1) (C := M₂)
      hcd_d_Icc hα_mem hM₂
    have heval : taylorWithinEval (deriv p₀) 1 (Set.Icc 0 δ) 0 α = -(F₀ / 2) * α := by
      simp only [taylorWithinEval_succ, taylor_within_zero_eval, sub_zero, Nat.factorial_zero,
        Nat.cast_zero, Nat.cast_one, zero_add, mul_one, inv_one, one_mul, pow_one, smul_eq_mul]
      have hd1 : iteratedDerivWithin 1 (deriv p₀) (Set.Icc 0 δ) 0 = -(F₀ / 2) := by
        rw [iteratedDerivWithin_one,
          ((hcd_d.differentiableOn (by decide)).differentiableAt
            (Metric.isOpen_ball.mem_nhds
              (Metric.mem_ball_self hr_pos))).hasDerivAt.hasDerivWithinAt.derivWithin
            ((uniqueDiffOn_Icc hδ) 0 (Set.left_mem_Icc.mpr hδ.le)), h2]
      rw [h1, hd1]
      ring
    rw [heval] at htaylor
    simpa only [sub_zero, Nat.factorial_one, Nat.cast_one, div_one, Real.norm_eq_abs,
      abs_of_pos (pow_pos hα_pos 2)] using htaylor
  exact binaryFisherInfo_sub_isBigO hF hdiff hp₀_bigO hdp₀_bigO

/-- Symmetric readout noise transforms binary probabilities `p₀ ↦ (1 - ε) p₀ + ε / 2`
(`main.tex:293–299`). -/
noncomputable def noisyProb (ε : ℝ) (p₀ : ℝ → ℝ) (α : ℝ) : ℝ :=
  (1 - ε) * p₀ α + ε / 2

/-- **Collapse of self-projection Fisher information under readout noise** (`main.tex:293–299`).
For any fixed readout-noise strength `ε ∈ (0, 1)`, if `p₀(α) → 1` and `p₀'(α) → 0` as `α → 0⁺`,
then the noisy binary Fisher information tends to `0` as `α → 0⁺`. -/
theorem tendsto_noisyBinaryFisherInfo_zero {p₀ : ℝ → ℝ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hdiff : ∀ᶠ α in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ p₀ α)
    (hp₀ : Tendsto p₀ (𝓝[>] (0 : ℝ)) (𝓝 1))
    (hdp₀ : Tendsto (deriv p₀) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (binaryFisherInfo (noisyProb ε p₀)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hq : Tendsto (noisyProb ε p₀) (𝓝[>] (0 : ℝ)) (𝓝 (1 - ε / 2)) := by
    have h := (hp₀.const_mul (1 - ε)).add_const (ε / 2)
    have hval : (1 - ε) * 1 + ε / 2 = 1 - ε / 2 := by ring
    rw [hval] at h
    exact h
  have h1q : Tendsto (fun α ↦ 1 - noisyProb ε p₀ α) (𝓝[>] (0 : ℝ)) (𝓝 (ε / 2)) := by
    have h := hq.const_sub 1
    have hval : 1 - (1 - ε / 2) = ε / 2 := by ring
    rw [hval] at h
    exact h
  have hdq : Tendsto (deriv (noisyProb ε p₀)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have heq : deriv (noisyProb ε p₀) =ᶠ[𝓝[>] (0 : ℝ)] fun α ↦ (1 - ε) * deriv p₀ α := by
      filter_upwards [hdiff] with α hα
      have h := (hα.hasDerivAt.const_mul (1 - ε)).add_const (ε / 2)
      exact h.deriv
    have hlim : Tendsto (fun α ↦ (1 - ε) * deriv p₀ α) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hdp₀.const_mul (1 - ε)
    exact hlim.congr' heq.symm
  have hd1q : Tendsto (deriv (fun t ↦ 1 - noisyProb ε p₀ t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have heq : deriv (fun t ↦ 1 - noisyProb ε p₀ t) =ᶠ[𝓝[>] (0 : ℝ)]
        fun α ↦ -((1 - ε) * deriv p₀ α) := by
      filter_upwards [hdiff] with α hα
      have h := (hasDerivAt_const α (1 : ℝ)).fun_sub
        ((hα.hasDerivAt.const_mul (1 - ε)).add_const (ε / 2))
      rw [show (fun t ↦ 1 - noisyProb ε p₀ t) = fun t ↦ 1 - ((1 - ε) * p₀ t + ε / 2) from rfl,
        h.deriv, zero_sub]
    have hlim : Tendsto (fun α ↦ -((1 - ε) * deriv p₀ α)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (hdp₀.const_mul (1 - ε)).neg
    exact hlim.congr' heq.symm
  have ht1 : Tendsto (fun α ↦ (deriv (noisyProb ε p₀) α) ^ 2 / noisyProb ε p₀ α)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (hdq.pow 2).div hq (by linarith)
    rw [zero_pow two_ne_zero, zero_div] at h
    exact h
  have ht2 : Tendsto (fun α ↦ (deriv (fun t ↦ 1 - noisyProb ε p₀ t) α) ^ 2 /
      (1 - noisyProb ε p₀ α)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (hd1q.pow 2).div h1q (by linarith)
    rw [zero_pow two_ne_zero, zero_div] at h
    exact h
  have hsum := ht1.add ht2
  rw [add_zero] at hsum
  exact hsum

/-! ### Binomial maximum-likelihood optimality (`main.tex:409–413, 711–713`) -/

/-- Unnormalized binomial likelihood `p ^ k₀ * (1 - p) ^ k₁` for observing `k₀` outcomes of `0`
and `k₁` outcomes of `1`. -/
def binomialLikelihood (k₀ k₁ : ℕ) (p : ℝ) : ℝ :=
  p ^ k₀ * (1 - p) ^ k₁

/-- Maximum-likelihood inequality for binomial observations (`main.tex:409–413, 711–713`):
for `k₀ + k₁ > 0` and any `p ∈ [0, 1]`, `p ^ k₀ * (1 - p) ^ k₁` is maximized at the empirical
frequency `p̂ = k₀ / (k₀ + k₁)`. -/
theorem binomialLikelihood_le_at_empirical {k₀ k₁ : ℕ} (hk : 0 < k₀ + k₁)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomialLikelihood k₀ k₁ p ≤ binomialLikelihood k₀ k₁ ((k₀ : ℝ) / ((k₀ + k₁ : ℕ) : ℝ)) := by
  unfold binomialLikelihood
  set N : ℝ := ((k₀ + k₁ : ℕ) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr hk
  have hN_eq : N = (k₀ : ℝ) + (k₁ : ℝ) := by dsimp only [N]; push_cast; rfl
  rcases Nat.eq_zero_or_pos k₀ with rfl | hk₀
  · simp only [pow_zero, one_mul, Nat.cast_zero, zero_div, sub_zero, one_pow]
    exact pow_le_one₀ (by linarith) (by linarith)
  · rcases Nat.eq_zero_or_pos k₁ with rfl | hk₁
    · have hk₀_ne : (k₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk₀.ne'
      have hdiv : (k₀ : ℝ) / N = 1 := by
        rw [hN_eq, Nat.cast_zero, add_zero, div_self hk₀_ne]
      simp only [pow_zero, mul_one, hdiv, one_pow]
      exact pow_le_one₀ hp0 hp1
    · have hk₀_pos : (0 : ℝ) < k₀ := Nat.cast_pos.mpr hk₀
      have hk₁_pos : (0 : ℝ) < k₁ := Nat.cast_pos.mpr hk₁
      have h1 : 1 - (k₀ : ℝ) / N = (k₁ : ℝ) / N := by
        rw [hN_eq]; field_simp; ring
      rw [h1]
      have hrat0 : 0 < (k₀ : ℝ) / N := div_pos hk₀_pos hN_pos
      have hrat1 : 0 < (k₁ : ℝ) / N := div_pos hk₁_pos hN_pos
      have hw : (k₀ : ℝ) / N + (k₁ : ℝ) / N = 1 := by
        rw [← add_div, ← hN_eq, div_self hN_pos.ne']
      have ham := Real.geom_mean_le_arith_mean2_weighted
        (w₁ := (k₀ : ℝ) / N) (w₂ := (k₁ : ℝ) / N)
        (p₁ := p / ((k₀ : ℝ) / N)) (p₂ := (1 - p) / ((k₁ : ℝ) / N))
        hrat0.le hrat1.le (div_nonneg hp0 hrat0.le) (div_nonneg (by linarith) hrat1.le) hw
      have hrhs : (k₀ : ℝ) / N * (p / ((k₀ : ℝ) / N)) +
          (k₁ : ℝ) / N * ((1 - p) / ((k₁ : ℝ) / N)) = 1 := by
        rw [mul_div_cancel₀ _ hrat0.ne', mul_div_cancel₀ _ hrat1.ne']
        ring
      rw [hrhs] at ham
      have hpow := Real.rpow_le_rpow (by positivity) ham hN_pos.le
      rw [Real.one_rpow, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (div_nonneg hp0 hrat0.le),
        ← Real.rpow_mul (div_nonneg (by linarith) hrat1.le),
        div_mul_cancel₀ _ hN_pos.ne', div_mul_cancel₀ _ hN_pos.ne',
        Real.rpow_natCast, Real.rpow_natCast] at hpow
      have hden_pos : 0 < ((k₀ : ℝ) / N) ^ k₀ * ((k₁ : ℝ) / N) ^ k₁ := by positivity
      have hmul := mul_le_mul_of_nonneg_right hpow hden_pos.le
      have hsimp : (p / ((k₀ : ℝ) / N)) ^ k₀ * ((1 - p) / ((k₁ : ℝ) / N)) ^ k₁ *
          (((k₀ : ℝ) / N) ^ k₀ * ((k₁ : ℝ) / N) ^ k₁) = p ^ k₀ * (1 - p) ^ k₁ := by
        rw [div_pow p, div_pow (1 - p)]
        field_simp
      linarith

/-- Strict uniqueness of the binomial maximum-likelihood maximizer (`main.tex:409–413, 711–713`):
for `k₀ + k₁ > 0` and any `p ∈ [0, 1]` with `p ≠ k₀ / (k₀ + k₁)`, the binomial likelihood at `p`
is strictly smaller than at the empirical frequency `k₀ / (k₀ + k₁)`. -/
theorem binomialLikelihood_lt_of_ne {k₀ k₁ : ℕ} (hk : 0 < k₀ + k₁)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hne : p ≠ (k₀ : ℝ) / ((k₀ + k₁ : ℕ) : ℝ)) :
    binomialLikelihood k₀ k₁ p < binomialLikelihood k₀ k₁ ((k₀ : ℝ) / ((k₀ + k₁ : ℕ) : ℝ)) := by
  unfold binomialLikelihood
  set N : ℝ := ((k₀ + k₁ : ℕ) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr hk
  have hN_eq : N = (k₀ : ℝ) + (k₁ : ℝ) := by dsimp only [N]; push_cast; rfl
  rcases Nat.eq_zero_or_pos k₀ with rfl | hk₀
  · simp only [Nat.cast_zero, zero_div] at hne
    have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hne)
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_div, sub_zero, one_pow]
    have hk₁ : 0 < k₁ := by omega
    exact pow_lt_one₀ (by linarith) (by linarith) hk₁.ne'
  · rcases Nat.eq_zero_or_pos k₁ with rfl | hk₁
    · have hk₀_ne : (k₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk₀.ne'
      have hdiv : (k₀ : ℝ) / N = 1 := by
        rw [hN_eq, Nat.cast_zero, add_zero, div_self hk₀_ne]
      rw [hdiv] at hne ⊢
      have hp_lt : p < 1 := lt_of_le_of_ne hp1 hne
      simp only [pow_zero, mul_one, one_pow]
      exact pow_lt_one₀ hp0 hp_lt hk₀.ne'
    · have hk₀_pos : (0 : ℝ) < k₀ := Nat.cast_pos.mpr hk₀
      have hk₁_pos : (0 : ℝ) < k₁ := Nat.cast_pos.mpr hk₁
      have h1 : 1 - (k₀ : ℝ) / N = (k₁ : ℝ) / N := by
        rw [hN_eq]; field_simp; ring
      rw [h1]
      have hrat0 : 0 < (k₀ : ℝ) / N := div_pos hk₀_pos hN_pos
      have hrat1 : 0 < (k₁ : ℝ) / N := div_pos hk₁_pos hN_pos
      have hden_pos : 0 < ((k₀ : ℝ) / N) ^ k₀ * ((k₁ : ℝ) / N) ^ k₁ := by positivity
      rcases eq_or_lt_of_le hp0 with rfl | hp_pos
      · rw [zero_pow hk₀.ne', zero_mul]; exact hden_pos
      rcases eq_or_lt_of_le hp1 with rfl | hp_lt
      · rw [sub_self, zero_pow hk₁.ne', mul_zero]; exact hden_pos
      -- Strictly positive `p ∈ (0, 1)`: use `Real.log x < x - 1` for `x ≠ 1`.
      have h1mp_pos : 0 < 1 - p := by linarith
      have hx_pos : 0 < p / ((k₀ : ℝ) / N) := div_pos hp_pos hrat0
      have hy_pos : 0 < (1 - p) / ((k₁ : ℝ) / N) := div_pos h1mp_pos hrat1
      have hx_ne : p / ((k₀ : ℝ) / N) ≠ 1 := by
        intro h; exact hne ((div_eq_one_iff_eq hrat0.ne').mp h)
      have hlogx : Real.log (p / ((k₀ : ℝ) / N)) < p / ((k₀ : ℝ) / N) - 1 :=
        Real.log_lt_sub_one_of_pos hx_pos hx_ne
      have hlogy : Real.log ((1 - p) / ((k₁ : ℝ) / N)) ≤ (1 - p) / ((k₁ : ℝ) / N) - 1 :=
        Real.log_le_sub_one_of_pos hy_pos
      have hsum_log :
          (k₀ : ℝ) * Real.log (p / ((k₀ : ℝ) / N)) +
            (k₁ : ℝ) * Real.log ((1 - p) / ((k₁ : ℝ) / N)) < 0 := by
        have hlin : (k₀ : ℝ) * (p / ((k₀ : ℝ) / N) - 1) +
            (k₁ : ℝ) * ((1 - p) / ((k₁ : ℝ) / N) - 1) = 0 := by
          have hk0N : (k₀ : ℝ) * (p / ((k₀ : ℝ) / N)) = N * p := by field_simp
          have hk1N : (k₁ : ℝ) * ((1 - p) / ((k₁ : ℝ) / N)) = N * (1 - p) := by field_simp
          linarith
        nlinarith
      have hexp_lt :
          Real.exp ((k₀ : ℝ) * Real.log (p / ((k₀ : ℝ) / N)) +
            (k₁ : ℝ) * Real.log ((1 - p) / ((k₁ : ℝ) / N))) < 1 := by
        simpa [Real.exp_zero] using Real.exp_lt_exp.mpr hsum_log
      have hexp_eq :
          Real.exp ((k₀ : ℝ) * Real.log (p / ((k₀ : ℝ) / N)) +
            (k₁ : ℝ) * Real.log ((1 - p) / ((k₁ : ℝ) / N))) =
          (p ^ k₀ * (1 - p) ^ k₁) / (((k₀ : ℝ) / N) ^ k₀ * ((k₁ : ℝ) / N) ^ k₁) := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hx_pos,
          Real.exp_log hy_pos, div_pow p, div_pow (1 - p)]
        field_simp
      rw [hexp_eq, div_lt_one hden_pos] at hexp_lt
      exact hexp_lt

end Papers.arxiv_2208_09386
