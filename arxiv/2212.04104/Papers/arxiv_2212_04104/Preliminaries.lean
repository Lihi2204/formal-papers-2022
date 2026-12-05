module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiheng Wei, Linlin Zhao, Kai Cao, Jinde
   Cao, "Some useful inequalities for nabla tempered fractional calculus", arXiv:2212.04104,
   https://arxiv.org/abs/2212.04104. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.DiscreteFractional.CaputoDifference
public import PaperLib.Analysis.DiscreteFractional.CesaroKernel
public import PaperLib.Analysis.DiscreteFractional.FactorialPower
public import PaperLib.Analysis.DiscreteFractional.RiemannLiouville
public import PaperLib.Analysis.SpecialFunctions.GammaBinomial

/-!
# Classical and Tempered Nabla Fractional Calculus Operators

This module formalizes the foundational definitions, composition identities, and tempered operator
equivalences for nabla tempered fractional calculus (`arXiv:2212.04104v1`, Section 2).

## Main declarations

* `Papers.arxiv_2212_04104.nablaDiff`, `Papers.arxiv_2212_04104.glNabla`,
  `Papers.arxiv_2212_04104.rlNabla`, `Papers.arxiv_2212_04104.caputoNabla`:
  classical integer-order nabla, Grünwald--Letnikov, Riemann--Liouville, and Caputo differences on
  vector-valued sequences `ℝ → E`.
* `Papers.arxiv_2212_04104.rlNabla_glNabla_neg`,
  `Papers.arxiv_2212_04104.caputoNabla_glNabla_neg`,
  `Papers.arxiv_2212_04104.glNabla_neg_rlNabla_eq_self`,
  `Papers.arxiv_2212_04104.glNabla_neg_rlNabla`,
  `Papers.arxiv_2212_04104.glNabla_neg_caputoNabla`:
  left- and right-composition (fundamental theorem) identities between Grünwald--Letnikov sums and
  Riemann--Liouville / Caputo differences.
* `Papers.arxiv_2212_04104.temperedNablaDiff`, `Papers.arxiv_2212_04104.temperedGLNabla`,
  `Papers.arxiv_2212_04104.temperedRLNabla`, `Papers.arxiv_2212_04104.temperedCaputoNabla`,
  `Papers.arxiv_2212_04104.expTemperingWeight`, `Papers.arxiv_2212_04104.expTemperedNablaDiff`,
  `Papers.arxiv_2212_04104.expTemperedGLNabla`, `Papers.arxiv_2212_04104.expTemperedRLNabla`,
  `Papers.arxiv_2212_04104.expTemperedCaputoNabla`:
  weight-tempered nabla fractional operators, their factorization identities, scale invariance, and
  discrete exponential tempering specialization.
* `Papers.arxiv_2212_04104.sameSignOn_discreteRay_iff`,
  `Papers.arxiv_2212_04104.div_pos_of_sameSignOn_discreteRay`:
  same-sign weight characterizations along discrete rays.

## Source correspondence

* `tran-l-template.tex` (`arXiv:2212.04104v1`):
  - `\label{Section2}`, `\label{Eq2.1}`: `nablaDiff`, `nablaDiff_eq_sum_choose`,
    `nablaDiff_eq_sum_gammaChoose`.
  - `\label{Eq2.2}`, `\label{Eq2.3}`: `glNabla`, `glNabla_zero_order`, `glNabla_eq_sum_gammaChoose`,
    `glNabla_eq_sum_gamma_div`, `glNabla_eq_sum_risingPow`, `glNabla_eq_raySum_risingPow`,
    `glNabla_natCast_ne_nablaDiff`.
  - `\label{Eq2.4}`, `\label{Eq2.5}`: `rlNabla`, `caputoNabla`, `rlNabla_of_mem_Ioo`,
    `caputoNabla_of_mem_Ioo`, `rlNabla_eq_glNabla`.
  - `\label{Lemma2.1}`, `\label{Eq2.8}`:
    `rlNabla_glNabla_neg`, `caputoNabla_glNabla_neg`, `glNabla_neg_rlNabla_eq_self`,
    `glNabla_neg_rlNabla`, `glNabla_neg_caputoNabla`,
    `glNabla_neg_caputoNabla_of_mem_Ioo_zero_one`.
  - `\label{Eq2.9}`,
    `\label{Eq2.14}`: `temperedGLNabla`, `temperedNablaDiff`, `temperedRLNabla`,
    `temperedCaputoNabla`, `expTemperingWeight`, `expTemperedNablaDiff`, `expTemperedGLNabla`,
    `expTemperedRLNabla`, `expTemperedCaputoNabla`,
    `temperedRLNabla_eq_temperedNablaDiff_temperedGLNabla`,
    `temperedCaputoNabla_eq_temperedGLNabla_temperedNablaDiff`.
  - `\label{Lemma2.2}`, `\label{Eq2.15}`: `temperedNablaDiff_const_mul_weight`,
    `temperedGLNabla_const_mul_weight`, `temperedGLNabla_neg_const_mul_weight`,
    `temperedRLNabla_const_mul_weight`, `temperedCaputoNabla_const_mul_weight`,
    `tempered_scale_invariance`, `sameSignOn_discreteRay_iff`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2212_04104

/-! ### Classical Nabla, Grünwald--Letnikov, Riemann--Liouville, and Caputo Operators -/

private lemma sub_natCast_mem_discreteRay {x₀ : ℝ} {m i : ℕ} (hi : i ≤ m) :
    x₀ + (m : ℝ) - (i : ℝ) ∈ DiscreteFractional.discreteRay x₀ := by
  rw [DiscreteFractional.mem_discreteRay_iff]; refine ⟨m - i, ?_⟩; rw [Nat.cast_sub hi]; ring

section NablaDiffGroup

variable {E : Type*} [AddCommGroup E]

/-- The `n`-th backward (nabla) difference `(∇^n x)(k) = ((backwardDiff 1)^[n] x)(k)`. -/
def nablaDiff (n : ℕ) (x : ℝ → E) (k : ℝ) : E := (backwardDiff (1 : ℝ))^[n] x k

theorem nablaDiff_def (n : ℕ) (x : ℝ → E) (k : ℝ) :
    nablaDiff n x k = (backwardDiff (1 : ℝ))^[n] x k := by rfl

@[simp, grind =] theorem nablaDiff_zero (x : ℝ → E) (k : ℝ) : nablaDiff 0 x k = x k := by rfl

@[simp, grind =] theorem nablaDiff_one (x : ℝ → E) (k : ℝ) :
    nablaDiff 1 x k = x k - x (k - 1) := by rfl

theorem nablaDiff_succ (n : ℕ) (x : ℝ → E) (k : ℝ) :
    nablaDiff (n + 1) x k = nablaDiff n x k - nablaDiff n x (k - 1) := by
  rw [nablaDiff_def, Function.iterate_succ_apply', backwardDiff_apply]; rfl

theorem nablaDiff_add (n : ℕ) (x y : ℝ → E) (k : ℝ) :
    nablaDiff n (fun j ↦ x j + y j) k = nablaDiff n x k + nablaDiff n y k := by
  change (backwardDiff (1 : ℝ))^[n] (x + y) k = _; rw [backwardDiff_iter_add]; rfl

theorem nablaDiff_neg (n : ℕ) (x : ℝ → E) (k : ℝ) :
    nablaDiff n (fun j ↦ -x j) k = -nablaDiff n x k := by
  change (backwardDiff (1 : ℝ))^[n] (-x) k = _; rw [backwardDiff_iter_neg]; rfl

theorem nablaDiff_sub (n : ℕ) (x y : ℝ → E) (k : ℝ) :
    nablaDiff n (fun j ↦ x j - y j) k = nablaDiff n x k - nablaDiff n y k := by
  change (backwardDiff (1 : ℝ))^[n] (x - y) k = _; rw [backwardDiff_iter_sub]; rfl

@[simp] theorem nablaDiff_zero_fun (n : ℕ) (k : ℝ) :
    nablaDiff n (fun _ : ℝ ↦ (0 : E)) k = 0 := by
  change (backwardDiff (1 : ℝ))^[n] (0 : ℝ → E) k = 0; rw [backwardDiff_iter_zero]; rfl

/-- Positive-order nabla differences annihilate constant functions. -/
theorem nablaDiff_const {n : ℕ} (hn : 1 ≤ n) (c : E) (k : ℝ) :
    nablaDiff n (fun _ : ℝ ↦ c) k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [nablaDiff_def, backwardDiff_iter_succ_const]; rfl

/-- Local stencil congruence for `nablaDiff n`. -/
theorem nablaDiff_congr {n : ℕ} {x y : ℝ → E} {k : ℝ}
    (h : ∀ i ≤ n, x (k - (i : ℝ)) = y (k - (i : ℝ))) :
    nablaDiff n x k = nablaDiff n y k := by
  rw [nablaDiff_def, nablaDiff_def, backwardDiff_iter_eq_sum_range, backwardDiff_iter_eq_sum_range]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [nsmul_one, h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

end NablaDiffGroup

section NablaDiffModule

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Alternating natural binomial sum expansion of `nablaDiff n x k`. -/
theorem nablaDiff_eq_sum_choose (n : ℕ) (x : ℝ → E) (k : ℝ) :
    nablaDiff n x k =
      ∑ i ∈ Finset.range (n + 1), ((-1 : ℝ) ^ i * (n.choose i : ℝ)) • x (k - (i : ℝ)) := by
  rw [nablaDiff_def, backwardDiff_iter_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcast : ((-1 : ℤ) ^ i * (n.choose i : ℤ) : ℤ) • x (k - i • (1 : ℝ)) =
      (((-1 : ℤ) ^ i * (n.choose i : ℤ) : ℤ) : ℝ) • x (k - (i : ℝ)) := by
    rw [Int.cast_smul_eq_zsmul ℝ, nsmul_one]
  rw [hcast]; push_cast; rfl

/-- Generalized Gamma-binomial sum expansion of `nablaDiff n x k`. -/
theorem nablaDiff_eq_sum_gammaChoose (n : ℕ) (x : ℝ → E) (k : ℝ) :
    nablaDiff n x k =
      ∑ i ∈ Finset.range (n + 1),
        ((-1 : ℝ) ^ i * Real.gammaChoose (n : ℝ) (i : ℝ)) • x (k - (i : ℝ)) := by
  rw [nablaDiff_eq_sum_choose]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.gammaChoose_natCast]

theorem nablaDiff_smul (n : ℕ) (c : ℝ) (x : ℝ → E) (k : ℝ) :
    nablaDiff n (fun j ↦ c • x j) k = c • nablaDiff n x k := by
  change (backwardDiff (1 : ℝ))^[n] (c • x) k = _; rw [backwardDiff_iter_smul]; rfl

/-- Any `ℝ`-linear map commutes with `nablaDiff`. -/
theorem LinearMap.map_nablaDiff (L : E →ₗ[ℝ] F) (n : ℕ) (x : ℝ → E) (k : ℝ) :
    L (nablaDiff n x k) = nablaDiff n (fun j ↦ L (x j)) k := by
  rw [nablaDiff_eq_sum_choose, nablaDiff_eq_sum_choose, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ L.map_smul _ _

end NablaDiffModule

section GLNabla

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The `α`-th Grünwald--Letnikov nabla difference/sum starting at basepoint `a : ℝ`, defined on
vector-valued sequences `x : ℝ → E` via `Ring.choose α i` for `a + 1 ≤ k` and `0` otherwise. -/
noncomputable def glNabla (a α : ℝ) (x : ℝ → E) (k : ℝ) : E :=
  if a + 1 ≤ k then
    ∑ i ∈ Finset.range (Nat.floor (k - (a + 1)) + 1),
      ((-1 : ℝ) ^ i * Ring.choose α i) • x (k - (i : ℝ))
  else 0

theorem glNabla_def (a α : ℝ) (x : ℝ → E) (k : ℝ) :
    glNabla a α x k =
      if a + 1 ≤ k then
        ∑ i ∈ Finset.range (Nat.floor (k - (a + 1)) + 1),
          ((-1 : ℝ) ^ i * Ring.choose α i) • x (k - (i : ℝ))
      else 0 := by rfl

@[simp] theorem glNabla_of_lt {a α k : ℝ} (hk : k < a + 1) (x : ℝ → E) :
    glNabla a α x k = 0 := by
  rw [glNabla_def, ite_eq_right_iff.mpr fun hle ↦ absurd hk (not_lt.mpr hle)]

theorem glNabla_of_le_base {a α k : ℝ} (hk : k ≤ a) (x : ℝ → E) :
    glNabla a α x k = 0 := glNabla_of_lt (by linarith) x

theorem glNabla_add_natCast (a α : ℝ) (x : ℝ → E) (m : ℕ) :
    glNabla a α x (a + 1 + (m : ℝ)) =
      ∑ i ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ i * Ring.choose α i) • x (a + 1 + (m : ℝ) - (i : ℝ)) := by
  have hle : a + 1 ≤ a + 1 + (m : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg m)
  rw [glNabla_def, ite_eq_left_iff.mpr fun h ↦ absurd hle h, add_sub_cancel_left,
    Nat.floor_natCast]

@[simp, grind =] theorem glNabla_at_succ (a α : ℝ) (x : ℝ → E) :
    glNabla a α x (a + 1) = x (a + 1) := by simpa using glNabla_add_natCast a α x 0

/-- At order `α = 0`, `glNabla a 0 x k = x k` for every `k ≥ a + 1`. -/
@[simp, grind =] theorem glNabla_zero_order {a k : ℝ} (hk : a + 1 ≤ k) (x : ℝ → E) :
    glNabla a 0 x k = x k := by
  rw [glNabla_def, ite_eq_left_iff.mpr fun h ↦ absurd hk h, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi0; obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0; simp
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0

theorem glNabla_add (a α : ℝ) (x y : ℝ → E) (k : ℝ) :
    glNabla a α (fun j ↦ x j + y j) k = glNabla a α x k + glNabla a α y k := by
  by_cases hk : a + 1 ≤ k
  · simp [glNabla_def, hk, smul_add, Finset.sum_add_distrib]
  · simp [glNabla_of_lt (lt_of_not_ge hk)]

theorem glNabla_neg (a α : ℝ) (x : ℝ → E) (k : ℝ) :
    glNabla a α (fun j ↦ -x j) k = -glNabla a α x k := by
  by_cases hk : a + 1 ≤ k
  · simp [glNabla_def, hk, Finset.sum_neg_distrib]
  · simp [glNabla_of_lt (lt_of_not_ge hk)]

theorem glNabla_sub (a α : ℝ) (x y : ℝ → E) (k : ℝ) :
    glNabla a α (fun j ↦ x j - y j) k = glNabla a α x k - glNabla a α y k := by
  by_cases hk : a + 1 ≤ k
  · simp [glNabla_def, hk, smul_sub, Finset.sum_sub_distrib]
  · simp [glNabla_of_lt (lt_of_not_ge hk)]

theorem glNabla_smul (a α c : ℝ) (x : ℝ → E) (k : ℝ) :
    glNabla a α (fun j ↦ c • x j) k = c • glNabla a α x k := by
  by_cases hk : a + 1 ≤ k
  · rw [glNabla_def, glNabla_def, ite_eq_left_iff.mpr fun h ↦ absurd hk h,
      ite_eq_left_iff.mpr fun h ↦ absurd hk h, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _
  · simp [glNabla_of_lt (lt_of_not_ge hk)]

@[simp] theorem glNabla_zero_fun (a α k : ℝ) :
    glNabla a α (fun _ : ℝ ↦ (0 : E)) k = 0 := by
  by_cases hk : a + 1 ≤ k <;> simp [glNabla_def, hk]

theorem glNabla_congr {a α k : ℝ} (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    {x y : ℝ → E}
    (h : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → x j = y j) :
    glNabla a α x k = glNabla a α y k := by
  obtain ⟨m, rfl⟩ := DiscreteFractional.eq_add_natCast_of_mem_discreteRay hk
  rw [glNabla_add_natCast, glNabla_add_natCast]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hile : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hjle : a + 1 + (m : ℝ) - (i : ℝ) ≤ a + 1 + (m : ℝ) := by
    have := Nat.cast_nonneg (α := ℝ) i; linarith
  rw [h _ (sub_natCast_mem_discreteRay hile) hjle]

theorem map_glNabla (L : E →ₗ[ℝ] F) (a α : ℝ) (x : ℝ → E) (k : ℝ) :
    L (glNabla a α x k) = glNabla a α (fun j ↦ L (x j)) k := by
  by_cases hk : a + 1 ≤ k
  · rw [glNabla_def, glNabla_def, ite_eq_left_iff.mpr fun h ↦ absurd hk h,
      ite_eq_left_iff.mpr fun h ↦ absurd hk h, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ L.map_smul _ _
  · simp [glNabla_of_lt (lt_of_not_ge hk)]

private lemma neg_one_pow_mul_ringChoose_eq_cesaroKernel (α : ℝ) (i : ℕ) :
    (-1 : ℝ) ^ i * Ring.choose α i = DiscreteFractional.cesaroKernel (-α) i := by
  have h := Ring.choose_neg' (-α) i; rw [neg_neg] at h
  have hz : (Int.negOnePow i • Ring.multichoose (-α) i : ℝ) =
      (-1 : ℝ) ^ i * DiscreteFractional.cesaroKernel (-α) i := by
    rw [Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast,
      DiscreteFractional.cesaroKernel_apply]
  rw [h, hz, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- Exact bridge from `glNabla` on `discreteRay (a + 1)` to `DiscreteFractional.cesaroFracSum`. -/
theorem glNabla_add_natCast_eq_cesaroFracSum (a α : ℝ) (x : ℝ → E) (m : ℕ) :
    glNabla a α x (a + 1 + (m : ℝ)) =
      DiscreteFractional.cesaroFracSum (-α) (fun j : ℕ ↦ x (a + 1 + (j : ℝ))) m := by
  rw [glNabla_add_natCast, DiscreteFractional.cesaroFracSum_def,
    ← Finset.sum_range_reflect
      (fun j ↦ DiscreteFractional.cesaroKernel (-α) (m - j) • x (a + 1 + (j : ℝ))) (m + 1)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hile : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Nat.add_sub_cancel, Nat.sub_sub_self hile, neg_one_pow_mul_ringChoose_eq_cesaroKernel,
    Nat.cast_sub hile]
  congr 2; ring

/-- Semigroup law for `glNabla` along `discreteRay (a + 1)`. -/
theorem glNabla_glNabla {a α β k : ℝ} (x : ℝ → E)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) :
    glNabla a α (glNabla a β x) k = glNabla a (α + β) x k := by
  obtain ⟨m, rfl⟩ := DiscreteFractional.eq_add_natCast_of_mem_discreteRay hk
  rw [glNabla_add_natCast_eq_cesaroFracSum, glNabla_add_natCast_eq_cesaroFracSum]
  have hfun : (fun j : ℕ ↦ glNabla a β x (a + 1 + (j : ℝ))) =
      DiscreteFractional.cesaroFracSum (-β) (fun j : ℕ ↦ x (a + 1 + (j : ℝ))) :=
    funext (glNabla_add_natCast_eq_cesaroFracSum a β x)
  rw [hfun, DiscreteFractional.cesaroFracSum_cesaroFracSum, neg_add]

/-- Continuity of `α ↦ glNabla a α x k` in topological vector spaces along `discreteRay (a + 1)`. -/
theorem continuous_glNabla_order [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {a k : ℝ} (x : ℝ → E) (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) :
    Continuous (fun α : ℝ ↦ glNabla a α x k) := by
  obtain ⟨m, rfl⟩ := DiscreteFractional.eq_add_natCast_of_mem_discreteRay hk
  have heq : (fun α : ℝ ↦ glNabla a α x (a + 1 + (m : ℝ))) =
      (fun ν : ℝ ↦ DiscreteFractional.cesaroFracSum ν (fun j : ℕ ↦ x (a + 1 + (j : ℝ))) m) ∘
        Neg.neg := funext fun α ↦ glNabla_add_natCast_eq_cesaroFracSum a α x m
  rw [heq]
  exact (DiscreteFractional.continuous_cesaroFracSum _ m).comp continuous_neg

private lemma ringChoose_eq_gammaChoose {α : ℝ} (hα : Real.Gamma (α + 1) ≠ 0) (i : ℕ) :
    Ring.choose α i = Real.gammaChoose α (i : ℝ) := by
  by_cases hsub : Real.Gamma (α - (i : ℝ) + 1) = 0
  · obtain ⟨r, hr⟩ := (Real.Gamma_eq_zero_iff (α - (i : ℝ) + 1)).mp hsub
    by_cases hir : r + 1 ≤ i
    · have hα_eq : α = ((i - r - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; linarith
      rw [hα_eq, Ring.choose_natCast, Real.gammaChoose_natCast,
        Nat.choose_eq_zero_of_lt (by omega)]
    · exfalso
      have hα_neg : α + 1 = -((r - i : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; linarith
      exact hα (hα_neg ▸ Real.Gamma_neg_nat_eq_zero (r - i))
  · have hces := DiscreteFractional.cesaroKernel_eq_gammaChoose hsub i
    rw [Ring.choose, ← DiscreteFractional.cesaroKernel_apply, hces]
    congr 1; ring

/-- Generalized Gamma-binomial representation of `glNabla` when `Γ(α + 1) ≠ 0`. -/
theorem glNabla_eq_sum_gammaChoose {a α k : ℝ} (hα : Real.Gamma (α + 1) ≠ 0)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) (x : ℝ → E) :
    glNabla a α x k =
      ∑ i ∈ Finset.range (Nat.floor (k - (a + 1)) + 1),
        ((-1 : ℝ) ^ i * Real.gammaChoose α (i : ℝ)) • x (k - (i : ℝ)) := by
  have hle : a + 1 ≤ k := DiscreteFractional.le_of_mem_discreteRay hk
  rw [glNabla_def, ite_eq_left_iff.mpr fun h ↦ absurd hle h]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [ringChoose_eq_gammaChoose hα i]

/-- Gamma-quotient representation of `glNabla` when `Γ(-α) ≠ 0` and `k ∈ discreteRay (a + 1)`. -/
theorem glNabla_eq_sum_gamma_div {a α k : ℝ} (hα : Real.Gamma (-α) ≠ 0)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) (x : ℝ → E) :
    glNabla a α x k =
      ∑ i ∈ Finset.range (Nat.floor (k - (a + 1)) + 1),
        (Real.Gamma ((i : ℝ) - α) / (Real.Gamma ((i : ℝ) + 1) * Real.Gamma (-α))) •
          x (k - (i : ℝ)) := by
  have hle : a + 1 ≤ k := DiscreteFractional.le_of_mem_discreteRay hk
  rw [glNabla_def, ite_eq_left_iff.mpr fun h ↦ absurd hle h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [neg_one_pow_mul_ringChoose_eq_cesaroKernel, DiscreteFractional.cesaroKernel_eq_gamma_div hα i]
  congr 1; rw [show -α + (i : ℝ) = (i : ℝ) - α by ring, mul_comm (Real.Gamma (-α))]

/-- Rising-factorial kernel sum representation of `glNabla` when `Γ(-α) ≠ 0`. -/
theorem glNabla_eq_sum_risingPow {a α k : ℝ} (hα : Real.Gamma (-α) ≠ 0)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) (x : ℝ → E) :
    glNabla a α x k =
      ∑ i ∈ Finset.range (Nat.floor (k - (a + 1)) + 1),
        (Real.risingPow ((i : ℝ) + 1) (-α - 1) / Real.Gamma (-α)) • x (k - (i : ℝ)) := by
  rw [glNabla_eq_sum_gamma_div hα hk]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.risingPow_def, show ((i : ℝ) + 1) + (-α - 1) = (i : ℝ) - α by ring, div_div]

/-- Ray-sum representation of `glNabla` along `discreteRay (a + 1)` when `Γ(-α) ≠ 0`. -/
theorem glNabla_eq_raySum_risingPow {a α k : ℝ} (hα : Real.Gamma (-α) ≠ 0)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) (x : ℝ → E) :
    glNabla a α x k =
      (Real.Gamma (-α))⁻¹ •
        DiscreteFractional.raySum (a + 1) k
          (fun j ↦ Real.risingPow (k - j + 1) (-α - 1) • x j) := by
  obtain ⟨m, rfl⟩ := DiscreteFractional.eq_add_natCast_of_mem_discreteRay hk
  have hmem : a + 1 + (m : ℝ) ∈ DiscreteFractional.discreteRay (a + 1) :=
    DiscreteFractional.add_natCast_mem_discreteRay (a + 1) m
  rw [glNabla_eq_sum_risingPow hα hmem, add_sub_cancel_left, Nat.floor_natCast,
    DiscreteFractional.raySum_add_natCast, Finset.smul_sum,
    ← Finset.sum_range_reflect
      (fun j ↦ (Real.Gamma (-α))⁻¹ •
        (Real.risingPow (a + 1 + (m : ℝ) - (a + 1 + (j : ℝ)) + 1) (-α - 1) •
          x (a + 1 + (j : ℝ)))) (m + 1)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hile : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Nat.add_sub_cancel, smul_smul, div_eq_inv_mul]
  have harg1 : (i : ℝ) + 1 = a + 1 + (m : ℝ) - (a + 1 + ((m - i : ℕ) : ℝ)) + 1 := by
    rw [Nat.cast_sub hile]; ring
  have harg2 : a + 1 + (m : ℝ) - (i : ℝ) = a + 1 + ((m - i : ℕ) : ℝ) := by
    rw [Nat.cast_sub hile]; ring
  rw [harg1, harg2]

/-- Below `a + 1`, both `glNabla a α x k` and its rising-power ray-sum formula vanish. -/
theorem glNabla_eq_raySum_risingPow_of_lt {a α k : ℝ} (hk : k < a + 1) (x : ℝ → E) :
    glNabla a α x k =
      (Real.Gamma (-α))⁻¹ •
        DiscreteFractional.raySum (a + 1) k
          (fun j ↦ Real.risingPow (k - j + 1) (-α - 1) • x j) := by
  rw [glNabla_of_lt hk, DiscreteFractional.raySum_of_lt hk, smul_zero]

/-- Scalar bridge identifying `glNabla a (-α) x k` with `DiscreteFractional.nablaFracSum a α x k`.
-/
theorem glNabla_neg_eq_nablaFracSum {a α k : ℝ} (hα : Real.Gamma α ≠ 0)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) (x : ℝ → ℝ) :
    glNabla a (-α) x k = DiscreteFractional.nablaFracSum a α x k := by
  have hneg : Real.Gamma (- -α) ≠ 0 := by simpa using hα
  rw [glNabla_eq_raySum_risingPow hneg hk, neg_neg, DiscreteFractional.nablaFracSum_def]
  congr 1; refine DiscreteFractional.raySum_congr fun j _ _ ↦ ?_
  rw [smul_eq_mul, show k - (j - 1) = k - j + 1 by ring]

/-- Witness showing `glNabla` at positive integer order `α = 1` differs from `nablaDiff 1`. -/
theorem glNabla_natCast_ne_nablaDiff :
    glNabla 0 1 (fun _ : ℝ ↦ (1 : ℝ)) 1 ≠ nablaDiff 1 (fun _ : ℝ ↦ (1 : ℝ)) 1 := by
  have hgl : glNabla 0 1 (fun _ : ℝ ↦ (1 : ℝ)) 1 = 1 := by
    simpa using glNabla_at_succ 0 1 (fun _ : ℝ ↦ (1 : ℝ))
  rw [hgl, nablaDiff_const le_rfl (1 : ℝ) 1]
  exact one_ne_zero

end GLNabla

/-! ### Riemann--Liouville and Caputo Nabla Fractional Differences -/

section RLCaputo

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The `α`-th Riemann--Liouville nabla fractional difference starting at `a : ℝ`. -/
noncomputable def rlNabla (a α : ℝ) (x : ℝ → E) (k : ℝ) : E :=
  let n := Nat.floor α + 1
  nablaDiff n (glNabla a (α - (n : ℝ)) x) k

/-- The `α`-th Caputo nabla fractional difference starting at `a : ℝ`. -/
noncomputable def caputoNabla (a α : ℝ) (x : ℝ → E) (k : ℝ) : E :=
  let n := Nat.floor α + 1
  glNabla a (α - (n : ℝ)) (nablaDiff n x) k

theorem rlNabla_def (a α : ℝ) (x : ℝ → E) (k : ℝ) :
    rlNabla a α x k =
      let n := Nat.floor α + 1
      nablaDiff n (glNabla a (α - (n : ℝ)) x) k := by rfl

theorem caputoNabla_def (a α : ℝ) (x : ℝ → E) (k : ℝ) :
    caputoNabla a α x k =
      let n := Nat.floor α + 1
      glNabla a (α - (n : ℝ)) (nablaDiff n x) k := by rfl

private lemma floor_add_one_eq_of_mem_Ioo {n : ℕ} {α : ℝ} (hn : 1 ≤ n)
    (hlo : (n : ℝ) - 1 < α) (hhi : α < (n : ℝ)) : Nat.floor α + 1 = n := by
  have hnn : 0 ≤ α := by have : (1 : ℝ) ≤ (n : ℝ) := (by exact_mod_cast hn); linarith
  have hfl : Nat.floor α = n - 1 := (Nat.floor_eq_iff hnn).mpr
    ⟨by rw [Nat.cast_sub hn, Nat.cast_one]; exact hlo.le,
     by rw [Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]; exact hhi⟩
  omega

/-- For `1 ≤ n` and `n - 1 < α < n`, `rlNabla a α x k = nablaDiff n (glNabla a (α - n) x) k`. -/
theorem rlNabla_of_mem_Ioo {n : ℕ} {a α : ℝ} (hn : 1 ≤ n) (hlo : (n : ℝ) - 1 < α)
    (hhi : α < (n : ℝ)) (x : ℝ → E) (k : ℝ) :
    rlNabla a α x k = nablaDiff n (glNabla a (α - (n : ℝ)) x) k := by
  rw [rlNabla_def]; dsimp only; rw [floor_add_one_eq_of_mem_Ioo hn hlo hhi]

/-- For `1 ≤ n` and `n - 1 < α < n`, `caputoNabla a α x k = glNabla a (α - n) (nablaDiff n x) k`.
-/
theorem caputoNabla_of_mem_Ioo {n : ℕ} {a α : ℝ} (hn : 1 ≤ n) (hlo : (n : ℝ) - 1 < α)
    (hhi : α < (n : ℝ)) (x : ℝ → E) (k : ℝ) :
    caputoNabla a α x k = glNabla a (α - (n : ℝ)) (nablaDiff n x) k := by
  rw [caputoNabla_def]; dsimp only; rw [floor_add_one_eq_of_mem_Ioo hn hlo hhi]

theorem rlNabla_of_lt_one {a α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) (x : ℝ → E) (k : ℝ) :
    rlNabla a α x k = nablaDiff 1 (glNabla a (α - 1) x) k := by
  have hfl : Nat.floor α = 0 := (Nat.floor_eq_iff h0).mpr ⟨by simpa using h0, by simpa using h1⟩
  rw [rlNabla_def]; dsimp only; rw [hfl]; simp

theorem caputoNabla_of_lt_one {a α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) (x : ℝ → E) (k : ℝ) :
    caputoNabla a α x k = glNabla a (α - 1) (nablaDiff 1 x) k := by
  have hfl : Nat.floor α = 0 := (Nat.floor_eq_iff h0).mpr ⟨by simpa using h0, by simpa using h1⟩
  rw [caputoNabla_def]; dsimp only; rw [hfl]; simp

theorem rlNabla_add (a α : ℝ) (x y : ℝ → E) (k : ℝ) :
    rlNabla a α (fun j ↦ x j + y j) k = rlNabla a α x k + rlNabla a α y k := by
  rw [rlNabla_def, rlNabla_def, rlNabla_def]; dsimp only
  rw [funext (glNabla_add a _ x y), nablaDiff_add]

theorem rlNabla_neg (a α : ℝ) (x : ℝ → E) (k : ℝ) :
    rlNabla a α (fun j ↦ -x j) k = -rlNabla a α x k := by
  rw [rlNabla_def, rlNabla_def]; dsimp only; rw [funext (glNabla_neg a _ x), nablaDiff_neg]

theorem rlNabla_sub (a α : ℝ) (x y : ℝ → E) (k : ℝ) :
    rlNabla a α (fun j ↦ x j - y j) k = rlNabla a α x k - rlNabla a α y k := by
  rw [rlNabla_def, rlNabla_def, rlNabla_def]; dsimp only
  rw [funext (glNabla_sub a _ x y), nablaDiff_sub]

theorem rlNabla_smul (a α c : ℝ) (x : ℝ → E) (k : ℝ) :
    rlNabla a α (fun j ↦ c • x j) k = c • rlNabla a α x k := by
  rw [rlNabla_def, rlNabla_def]; dsimp only; rw [funext (glNabla_smul a _ c x), nablaDiff_smul]

@[simp] theorem rlNabla_zero_fun (a α k : ℝ) : rlNabla a α (fun _ : ℝ ↦ (0 : E)) k = 0 := by
  rw [rlNabla_def]; dsimp only; rw [funext (glNabla_zero_fun a _), nablaDiff_zero_fun]

theorem caputoNabla_add (a α : ℝ) (x y : ℝ → E) (k : ℝ) :
    caputoNabla a α (fun j ↦ x j + y j) k = caputoNabla a α x k + caputoNabla a α y k := by
  rw [caputoNabla_def, caputoNabla_def, caputoNabla_def]; dsimp only
  rw [funext (nablaDiff_add _ x y), glNabla_add]

theorem caputoNabla_neg (a α : ℝ) (x : ℝ → E) (k : ℝ) :
    caputoNabla a α (fun j ↦ -x j) k = -caputoNabla a α x k := by
  rw [caputoNabla_def, caputoNabla_def]; dsimp only; rw [funext (nablaDiff_neg _ x), glNabla_neg]

theorem caputoNabla_sub (a α : ℝ) (x y : ℝ → E) (k : ℝ) :
    caputoNabla a α (fun j ↦ x j - y j) k = caputoNabla a α x k - caputoNabla a α y k := by
  rw [caputoNabla_def, caputoNabla_def, caputoNabla_def]; dsimp only
  rw [funext (nablaDiff_sub _ x y), glNabla_sub]

theorem caputoNabla_smul (a α c : ℝ) (x : ℝ → E) (k : ℝ) :
    caputoNabla a α (fun j ↦ c • x j) k = c • caputoNabla a α x k := by
  rw [caputoNabla_def, caputoNabla_def]; dsimp only
  rw [funext (nablaDiff_smul _ c x), glNabla_smul]

@[simp] theorem caputoNabla_zero_fun (a α k : ℝ) :
    caputoNabla a α (fun _ : ℝ ↦ (0 : E)) k = 0 := by
  rw [caputoNabla_def]; dsimp only; rw [funext (nablaDiff_zero_fun _), glNabla_zero_fun]

theorem rlNabla_congr {a α k : ℝ} (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    {x y : ℝ → E}
    (h : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → x j = y j) :
    rlNabla a α x k = rlNabla a α y k := by
  rw [rlNabla_def, rlNabla_def]; dsimp only
  refine nablaDiff_congr fun i _ ↦ ?_
  by_cases hki : a + 1 ≤ k - (i : ℝ)
  · obtain ⟨m, rfl⟩ := DiscreteFractional.eq_add_natCast_of_mem_discreteRay hk
    have hle_m : i ≤ m := by exact_mod_cast (show (i : ℝ) ≤ (m : ℝ) by linarith)
    exact glNabla_congr (sub_natCast_mem_discreteRay hle_m) fun j hj hjle ↦
      h j hj (hjle.trans (by have := Nat.cast_nonneg (α := ℝ) i; linarith))
  · rw [glNabla_of_lt (lt_of_not_ge hki), glNabla_of_lt (lt_of_not_ge hki)]

theorem caputoNabla_congr {a α k : ℝ} (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    {x y : ℝ → E}
    (h : ∀ j ∈ DiscreteFractional.discreteRay (a + 1 - ((Nat.floor α + 1 : ℕ) : ℝ)),
      j ≤ k → x j = y j) :
    caputoNabla a α x k = caputoNabla a α y k := by
  rw [caputoNabla_def, caputoNabla_def]; dsimp only
  refine glNabla_congr hk fun j hj hjle ↦ nablaDiff_congr fun i hi ↦ ?_
  obtain ⟨r, rfl⟩ := DiscreteFractional.eq_add_natCast_of_mem_discreteRay hj
  have hmem : a + 1 + (r : ℝ) - (i : ℝ) ∈
      DiscreteFractional.discreteRay (a + 1 - ((Nat.floor α + 1 : ℕ) : ℝ)) := by
    rw [DiscreteFractional.mem_discreteRay_iff]
    refine ⟨r + (Nat.floor α + 1 - i), ?_⟩
    have hsub : ((Nat.floor α + 1 - i : ℕ) : ℝ) = ((Nat.floor α + 1 : ℕ) : ℝ) - (i : ℝ) :=
      Nat.cast_sub hi
    rw [Nat.cast_add r, hsub]; push_cast; ring
  exact h _ hmem (by have := Nat.cast_nonneg (α := ℝ) i; linarith)

theorem map_rlNabla (L : E →ₗ[ℝ] F) (a α : ℝ) (x : ℝ → E) (k : ℝ) :
    L (rlNabla a α x k) = rlNabla a α (fun j ↦ L (x j)) k := by
  rw [rlNabla_def, rlNabla_def]; dsimp only; rw [LinearMap.map_nablaDiff]
  exact nablaDiff_congr fun i _ ↦ map_glNabla L a _ x (k - (i : ℝ))

theorem map_caputoNabla (L : E →ₗ[ℝ] F) (a α : ℝ) (x : ℝ → E) (k : ℝ) :
    L (caputoNabla a α x k) = caputoNabla a α (fun j ↦ L (x j)) k := by
  rw [caputoNabla_def, caputoNabla_def]; dsimp only
  rw [map_glNabla, funext (LinearMap.map_nablaDiff L (Nat.floor α + 1) x)]

theorem rlNabla_of_le_base {a α k : ℝ} (hk : k ≤ a) (x : ℝ → E) :
    rlNabla a α x k = 0 := by
  rw [rlNabla_def]; dsimp only
  have hc : nablaDiff (Nat.floor α + 1) (glNabla a (α - ((Nat.floor α + 1 : ℕ) : ℝ)) x) k =
      nablaDiff (Nat.floor α + 1) (fun _ ↦ (0 : E)) k :=
    nablaDiff_congr fun i _ ↦ glNabla_of_lt (by have := Nat.cast_nonneg (α := ℝ) i; linarith) x
  rw [hc, nablaDiff_zero_fun]

/-- Scalar bridge identifying `rlNabla` with `DiscreteFractional.nablaRLDiff`. -/
theorem rlNabla_eq_nablaRLDiff {n : ℕ} {a α k : ℝ} (hn : 1 ≤ n) (hlo : (n : ℝ) - 1 < α)
    (hhi : α < (n : ℝ)) (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) (x : ℝ → ℝ) :
    rlNabla a α x k = DiscreteFractional.nablaRLDiff a α x k := by
  rw [rlNabla_of_mem_Ioo hn hlo hhi, DiscreteFractional.nablaRLDiff_def]; dsimp only
  rw [floor_add_one_eq_of_mem_Ioo hn hlo hhi, ← nablaDiff_def]
  refine nablaDiff_congr fun i _ ↦ ?_
  by_cases hki : a + 1 ≤ k - (i : ℝ)
  · obtain ⟨m, rfl⟩ := DiscreteFractional.eq_add_natCast_of_mem_discreteRay hk
    have hle_m : i ≤ m := by exact_mod_cast (show (i : ℝ) ≤ (m : ℝ) by linarith)
    have hG : Real.Gamma ((n : ℝ) - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    rw [show α - (n : ℝ) = -((n : ℝ) - α) by ring]
    exact glNabla_neg_eq_nablaFracSum hG (sub_natCast_mem_discreteRay hle_m) x
  · have hle_a : k - (i : ℝ) ≤ a := by
      obtain ⟨m, rfl⟩ := DiscreteFractional.eq_add_natCast_of_mem_discreteRay hk
      have hgt : m < i := by
        by_contra hmi; push Not at hmi
        have hcast : (i : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hmi
        linarith
      have hcast : (m : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
      linarith
    rw [glNabla_of_le_base hle_a, DiscreteFractional.nablaFracSum_of_le a _ x hle_a]

/-- Scalar bridge identifying `caputoNabla` with `DiscreteFractional.nablaCaputoDiff`. -/
theorem caputoNabla_eq_nablaCaputoDiff {n : ℕ} {a α k : ℝ} (hn : 1 ≤ n) (hlo : (n : ℝ) - 1 < α)
    (hhi : α < (n : ℝ)) (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) (x : ℝ → ℝ) :
    caputoNabla a α x k = DiscreteFractional.nablaCaputoDiff a α x k := by
  rw [caputoNabla_of_mem_Ioo hn hlo hhi, DiscreteFractional.nablaCaputoDiff_def]; dsimp only
  rw [floor_add_one_eq_of_mem_Ioo hn hlo hhi]
  have hG : Real.Gamma ((n : ℝ) - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [show α - (n : ℝ) = -((n : ℝ) - α) by ring, glNabla_neg_eq_nablaFracSum hG hk]; rfl

private lemma cesaroFracSum_neg_one_succ (f : ℕ → E) (r : ℕ) :
    DiscreteFractional.cesaroFracSum (-1) f (r + 1) = f (r + 1) - f r := by
  rw [DiscreteFractional.cesaroFracSum_def, Finset.sum_range_succ, Nat.sub_self,
    DiscreteFractional.cesaroKernel_zero_right, one_smul, Finset.sum_range_succ]
  have hzero :
      ∑ j ∈ Finset.range r, DiscreteFractional.cesaroKernel (-1) (r + 1 - j) • f j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hjlt : j < r := Finset.mem_range.mp hj
      rw [DiscreteFractional.cesaroKernel_neg_one]
      split_ifs <;> first | omega | exact zero_smul ℝ (f j)
  rw [hzero, zero_add, Nat.add_sub_cancel_left, DiscreteFractional.cesaroKernel_neg_one]
  simp [sub_eq_add_neg, add_comm]

private lemma nablaDiff_one_glNabla {a β k : ℝ} (x : ℝ → E)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) :
    nablaDiff 1 (glNabla a β x) k = glNabla a (β + 1) x k := by
  obtain ⟨m, rfl⟩ := DiscreteFractional.eq_add_natCast_of_mem_discreteRay hk
  cases m with
  | zero =>
    rw [Nat.cast_zero, add_zero, nablaDiff_one, glNabla_at_succ, glNabla_at_succ,
      add_sub_cancel_right, glNabla_of_le_base le_rfl, sub_zero]
  | succ r =>
    have hsub : a + 1 + ((r + 1 : ℕ) : ℝ) - 1 = a + 1 + (r : ℝ) := by push_cast; ring
    rw [nablaDiff_one, hsub, glNabla_add_natCast_eq_cesaroFracSum,
      glNabla_add_natCast_eq_cesaroFracSum, glNabla_add_natCast_eq_cesaroFracSum,
      show -(β + 1) = (-1 : ℝ) + -β by ring,
      ← DiscreteFractional.cesaroFracSum_cesaroFracSum (-1) (-β) _ (r + 1),
      cesaroFracSum_neg_one_succ]

private lemma nablaDiff_glNabla {a β k : ℝ} (n : ℕ) (x : ℝ → E)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) :
    nablaDiff n (glNabla a β x) k = glNabla a (β + (n : ℝ)) x k := by
  induction n generalizing β k with
  | zero => simp [nablaDiff_zero]
  | succ n ih =>
    have hfun : nablaDiff (n + 1) (glNabla a β x) k =
        nablaDiff n (nablaDiff 1 (glNabla a β x)) k := by
      rw [nablaDiff_def, nablaDiff_def, Function.iterate_succ_apply]; rfl
    have hcongr : nablaDiff n (nablaDiff 1 (glNabla a β x)) k =
        nablaDiff n (glNabla a (β + 1) x) k := by
      refine nablaDiff_congr fun i _ ↦ ?_
      by_cases hki : a + 1 ≤ k - (i : ℝ)
      · obtain ⟨m, rfl⟩ := DiscreteFractional.eq_add_natCast_of_mem_discreteRay hk
        have hle_m : i ≤ m := by exact_mod_cast (show (i : ℝ) ≤ (m : ℝ) by linarith)
        exact nablaDiff_one_glNabla x (sub_natCast_mem_discreteRay hle_m)
      · have hle_a : k - (i : ℝ) ≤ a := by
          obtain ⟨m, rfl⟩ := DiscreteFractional.eq_add_natCast_of_mem_discreteRay hk
          have hgt : m < i := by
            by_contra hmi; push Not at hmi
            have hcast : (i : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hmi
            linarith
          have hcast : (m : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
          linarith
        rw [nablaDiff_one, glNabla_of_lt (by linarith), glNabla_of_lt (by linarith), sub_self,
          glNabla_of_lt (by linarith)]
    rw [hfun, hcongr, ih (β := β + 1) hk]; push_cast; ring_nf

/-- Coincidence of `rlNabla` and `glNabla` for `1 ≤ n`, `n - 1 < α < n`, and
`k ∈ discreteRay (a + 1)`. -/
theorem rlNabla_eq_glNabla {n : ℕ} {a α k : ℝ} (hn : 1 ≤ n) (hlo : (n : ℝ) - 1 < α)
    (hhi : α < (n : ℝ)) (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) (x : ℝ → E) :
    rlNabla a α x k = glNabla a α x k := by
  rw [rlNabla_of_mem_Ioo hn hlo hhi, nablaDiff_glNabla n x hk, sub_add_cancel]

/-! ### Composition Laws (Fundamental Theorem Identities) -/

/-- Left-inverse property of `rlNabla a α` on `glNabla a (-α)` along `discreteRay (a + 1)`. -/
theorem rlNabla_glNabla_neg {n : ℕ} {a α k : ℝ} (hn : 1 ≤ n) (hlo : (n : ℝ) - 1 < α)
    (hhi : α < (n : ℝ)) (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) (x : ℝ → E) :
    rlNabla a α (glNabla a (-α) x) k = x k := by
  rw [rlNabla_eq_glNabla hn hlo hhi hk, glNabla_glNabla x hk, add_neg_cancel,
    glNabla_zero_order (DiscreteFractional.le_of_mem_discreteRay hk)]

/-- Left-inverse property of `caputoNabla a α` on `glNabla a (-α)` along `discreteRay (a + 1)`. -/
theorem caputoNabla_glNabla_neg {n : ℕ} {a α k : ℝ} (hn : 1 ≤ n) (hlo : (n : ℝ) - 1 < α)
    (hhi : α < (n : ℝ)) (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) (x : ℝ → E) :
    caputoNabla a α (glNabla a (-α) x) k = x k := by
  rw [caputoNabla_of_mem_Ioo hn hlo hhi]
  have hc : glNabla a (α - (n : ℝ)) (nablaDiff n (glNabla a (-α) x)) k =
      glNabla a (α - (n : ℝ)) (glNabla a (-α + (n : ℝ)) x) k :=
    glNabla_congr hk fun j hj _ ↦ nablaDiff_glNabla n x hj
  rw [hc, glNabla_glNabla x hk, show α - (n : ℝ) + (-α + (n : ℝ)) = 0 by ring,
    glNabla_zero_order (DiscreteFractional.le_of_mem_discreteRay hk)]

/-- Two-sided inverse identity `glNabla a (-α) (rlNabla a α x) k = x k` along `discreteRay (a + 1)`.
-/
theorem glNabla_neg_rlNabla_eq_self {n : ℕ} {a α k : ℝ} (hn : 1 ≤ n) (hlo : (n : ℝ) - 1 < α)
    (hhi : α < (n : ℝ)) (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) (x : ℝ → E) :
    glNabla a (-α) (rlNabla a α x) k = x k := by
  have hc : glNabla a (-α) (rlNabla a α x) k = glNabla a (-α) (glNabla a α x) k :=
    glNabla_congr hk fun j hj _ ↦ rlNabla_eq_glNabla hn hlo hhi hj x
  rw [hc, glNabla_glNabla x hk, neg_add_cancel,
    glNabla_zero_order (DiscreteFractional.le_of_mem_discreteRay hk)]

/-- Fundamental composition formula for `glNabla a (-α)` of `rlNabla a α x` with boundary sum at
`a` (each boundary term `rlNabla a (α - i - 1) x a` vanishes identically since `a < a + 1`). -/
theorem glNabla_neg_rlNabla {n : ℕ} {a α k : ℝ} (hn : 1 ≤ n) (hlo : (n : ℝ) - 1 < α)
    (hhi : α < (n : ℝ)) (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) (x : ℝ → E) :
    glNabla a (-α) (rlNabla a α x) k =
      x k -
        ∑ i ∈ Finset.range n,
          (Real.risingPow (k - a) (α - (i : ℝ) - 1) / Real.Gamma (α - (i : ℝ))) •
            rlNabla a (α - (i : ℝ) - 1) x a := by
  have hzero : ∑ i ∈ Finset.range n,
      (Real.risingPow (k - a) (α - (i : ℝ) - 1) / Real.Gamma (α - (i : ℝ))) •
        rlNabla a (α - (i : ℝ) - 1) x a = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [rlNabla_of_le_base le_rfl, smul_zero]
  rw [hzero, sub_zero, glNabla_neg_rlNabla_eq_self hn hlo hhi hk x]

private lemma glNabla_neg_one_nablaDiff_one {a k : ℝ}
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) (y : ℝ → E) :
    glNabla a (-1) (nablaDiff 1 y) k = y k - y a := by
  obtain ⟨m, rfl⟩ := DiscreteFractional.eq_add_natCast_of_mem_discreteRay hk
  rw [glNabla_add_natCast_eq_cesaroFracSum, neg_neg, DiscreteFractional.cesaroFracSum_one_order]
  have hc : ∑ j ∈ Finset.range (m + 1), nablaDiff 1 y (a + 1 + (j : ℝ)) =
      ∑ j ∈ Finset.range (m + 1), (y (a + ((j + 1 : ℕ) : ℝ)) - y (a + (j : ℝ))) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [nablaDiff_one]; push_cast; ring_nf
  rw [hc, Finset.sum_range_sub (fun j ↦ y (a + (j : ℝ))) (m + 1)]; push_cast; ring_nf

private lemma glNabla_neg_one_risingPow_div_factorial {a k : ℝ} (i : ℕ)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) :
    glNabla a (-1) (fun j ↦ Real.risingPow (j - a) (i : ℝ) / (Nat.factorial i : ℝ)) k =
      Real.risingPow (k - a) ((i + 1 : ℕ) : ℝ) / (Nat.factorial (i + 1) : ℝ) := by
  have hG1 : Real.Gamma (1 : ℝ) ≠ 0 := by norm_num
  have hGi : Real.Gamma ((i : ℝ) + 1) ≠ 0 := by
    rw [Real.Gamma_nat_eq_factorial]; exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hGi1 : Real.Gamma ((i : ℝ) + 1 + 1) ≠ 0 := by
    rw [show (i : ℝ) + 1 + 1 = ((i + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (i + 1))
  rw [glNabla_neg_eq_nablaFracSum hG1 hk]
  have hc : DiscreteFractional.nablaFracSum a 1
      (fun j ↦ Real.risingPow (j - a) (i : ℝ) / (Nat.factorial i : ℝ)) k =
      DiscreteFractional.nablaFracSum a 1
        (fun j ↦ Real.risingPow (j - a) (i : ℝ) / Real.Gamma ((i : ℝ) + 1)) k :=
    DiscreteFractional.nablaFracSum_congr fun _ _ _ ↦ by rw [Real.Gamma_nat_eq_factorial]
  rw [hc, DiscreteFractional.nablaFracSum_risingPow_div_Gamma_of_Gamma_ne_zero hG1 hGi hGi1 hk,
    show (i : ℝ) + 1 + 1 = ((i + 1 : ℕ) : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial,
    show (1 : ℝ) + (i : ℝ) = ((i + 1 : ℕ) : ℝ) by push_cast; ring]

private lemma glNabla_neg_natCast_const {a k : ℝ} (n : ℕ)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) (v : E) :
    glNabla a (-(n : ℝ)) (fun _ ↦ v) k =
      (Real.risingPow (k - a) (n : ℝ) / (Nat.factorial n : ℝ)) • v := by
  induction n generalizing k with
  | zero =>
    have hk0 : 0 < k - a := by have := DiscreteFractional.le_of_mem_discreteRay hk; linarith
    rw [Nat.cast_zero, neg_zero, glNabla_zero_order (DiscreteFractional.le_of_mem_discreteRay hk),
      Real.risingPow_zero _ (Real.Gamma_pos_of_pos hk0).ne', Nat.factorial_zero, Nat.cast_one,
      div_one, one_smul]
  | succ m ihm =>
    rw [show -((m + 1 : ℕ) : ℝ) = (-1 : ℝ) + -(m : ℝ) by push_cast; ring, ← glNabla_glNabla _ hk]
    have hc : glNabla a (-1) (glNabla a (-(m : ℝ)) (fun _ ↦ v)) k =
        glNabla a (-1) (fun j ↦ (Real.risingPow (j - a) (m : ℝ) / (Nat.factorial m : ℝ)) • v) k :=
      glNabla_congr hk fun j hj _ ↦ ihm hj
    have hmap := map_glNabla (LinearMap.toSpanSingleton ℝ E v) a (-1)
      (fun j ↦ Real.risingPow (j - a) (m : ℝ) / (Nat.factorial m : ℝ)) k
    simp only [LinearMap.toSpanSingleton_apply] at hmap
    rw [hc, ← hmap, glNabla_neg_one_risingPow_div_factorial m hk]

private lemma glNabla_neg_natCast_nablaDiff {a k : ℝ} (n : ℕ)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) (x : ℝ → E) :
    glNabla a (-(n : ℝ)) (nablaDiff n x) k =
      x k - ∑ i ∈ Finset.range n,
        (Real.risingPow (k - a) (i : ℝ) / (Nat.factorial i : ℝ)) • nablaDiff i x a := by
  induction n generalizing k with
  | zero =>
    rw [Nat.cast_zero, neg_zero, Finset.range_zero, Finset.sum_empty, sub_zero,
      glNabla_zero_order (DiscreteFractional.le_of_mem_discreteRay hk), nablaDiff_zero]
  | succ n ih =>
    have hstep : nablaDiff (n + 1) x = nablaDiff 1 (nablaDiff n x) :=
      funext fun j ↦ by rw [nablaDiff_succ, nablaDiff_one]
    rw [hstep, show -((n + 1 : ℕ) : ℝ) = -(n : ℝ) + (-1 : ℝ) by push_cast; ring,
      ← glNabla_glNabla _ hk]
    have hc : glNabla a (-(n : ℝ)) (glNabla a (-1) (nablaDiff 1 (nablaDiff n x))) k =
        glNabla a (-(n : ℝ)) (fun j ↦ nablaDiff n x j - nablaDiff n x a) k :=
      glNabla_congr hk fun j hj _ ↦ glNabla_neg_one_nablaDiff_one hj (nablaDiff n x)
    rw [hc, glNabla_sub, ih hk, glNabla_neg_natCast_const n hk (nablaDiff n x a),
      Finset.sum_range_succ, sub_sub]

/-- Discrete fractional Taylor / Newton series identity for `glNabla a (-α)` of `caputoNabla a α x`
along `discreteRay (a + 1)` when `1 ≤ n` and `n - 1 < α < n`. -/
theorem glNabla_neg_caputoNabla {n : ℕ} {a α k : ℝ} (hn : 1 ≤ n) (hlo : (n : ℝ) - 1 < α)
    (hhi : α < (n : ℝ)) (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) (x : ℝ → E) :
    glNabla a (-α) (caputoNabla a α x) k =
      x k -
        ∑ i ∈ Finset.range n,
          (Real.risingPow (k - a) (i : ℝ) / (Nat.factorial i : ℝ)) • nablaDiff i x a := by
  have hfun : caputoNabla a α x = glNabla a (α - (n : ℝ)) (nablaDiff n x) :=
    funext (caputoNabla_of_mem_Ioo hn hlo hhi x)
  rw [hfun, glNabla_glNabla _ hk, show -α + (α - (n : ℝ)) = -(n : ℝ) by ring,
    glNabla_neg_natCast_nablaDiff n hk x]

/-- Order-`(0, 1)` Fundamental Theorem of Calculus for `caputoNabla`. -/
theorem glNabla_neg_caputoNabla_of_mem_Ioo_zero_one {a α k : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) (x : ℝ → E) :
    glNabla a (-α) (caputoNabla a α x) k = x k - x a := by
  have h := glNabla_neg_caputoNabla (n := 1) le_rfl (by norm_num; exact h0) (by simpa using h1) hk x
  have hk0 : 0 < k - a := by have := DiscreteFractional.le_of_mem_discreteRay hk; linarith
  rw [h, Finset.sum_range_one, Nat.cast_zero,
    Real.risingPow_zero _ (Real.Gamma_pos_of_pos hk0).ne', Nat.factorial_zero, Nat.cast_one,
    div_one, one_smul, nablaDiff_zero]

end RLCaputo

/-! ### Tempered Nabla Fractional Operators and Scale Invariance -/

section TemperedOperators

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The `n`-th `w`-tempered nabla difference `(∇^{n, w} x)(k) = (w k)⁻¹ • ∇^n (w • x)(k)`. -/
noncomputable def temperedNablaDiff (n : ℕ) (w : ℝ → ℝ) (x : ℝ → E) (k : ℝ) : E :=
  (w k)⁻¹ • nablaDiff n (fun j ↦ w j • x j) k

/-- The `α`-th `w`-tempered Grünwald--Letnikov nabla difference/sum starting at `a : ℝ`. -/
noncomputable def temperedGLNabla (a α : ℝ) (w : ℝ → ℝ) (x : ℝ → E) (k : ℝ) : E :=
  (w k)⁻¹ • glNabla a α (fun j ↦ w j • x j) k

/-- The `α`-th `w`-tempered Riemann--Liouville nabla fractional difference starting at `a : ℝ`. -/
noncomputable def temperedRLNabla (a α : ℝ) (w : ℝ → ℝ) (x : ℝ → E) (k : ℝ) : E :=
  (w k)⁻¹ • rlNabla a α (fun j ↦ w j • x j) k

/-- The `α`-th `w`-tempered Caputo nabla fractional difference starting at `a : ℝ`. -/
noncomputable def temperedCaputoNabla (a α : ℝ) (w : ℝ → ℝ) (x : ℝ → E) (k : ℝ) : E :=
  (w k)⁻¹ • caputoNabla a α (fun j ↦ w j • x j) k

theorem temperedNablaDiff_def (n : ℕ) (w : ℝ → ℝ) (x : ℝ → E) (k : ℝ) :
    temperedNablaDiff n w x k = (w k)⁻¹ • nablaDiff n (fun j ↦ w j • x j) k := by rfl

theorem temperedGLNabla_def (a α : ℝ) (w : ℝ → ℝ) (x : ℝ → E) (k : ℝ) :
    temperedGLNabla a α w x k = (w k)⁻¹ • glNabla a α (fun j ↦ w j • x j) k := by rfl

theorem temperedRLNabla_def (a α : ℝ) (w : ℝ → ℝ) (x : ℝ → E) (k : ℝ) :
    temperedRLNabla a α w x k = (w k)⁻¹ • rlNabla a α (fun j ↦ w j • x j) k := by rfl

theorem temperedCaputoNabla_def (a α : ℝ) (w : ℝ → ℝ) (x : ℝ → E) (k : ℝ) :
    temperedCaputoNabla a α w x k = (w k)⁻¹ • caputoNabla a α (fun j ↦ w j • x j) k := by rfl

theorem temperedNablaDiff_add (n : ℕ) (w : ℝ → ℝ) (x y : ℝ → E) (k : ℝ) :
    temperedNablaDiff n w (fun j ↦ x j + y j) k =
      temperedNablaDiff n w x k + temperedNablaDiff n w y k := by
  simp only [temperedNablaDiff_def, smul_add]; rw [nablaDiff_add, smul_add]

theorem temperedNablaDiff_neg (n : ℕ) (w : ℝ → ℝ) (x : ℝ → E) (k : ℝ) :
    temperedNablaDiff n w (fun j ↦ -x j) k = -temperedNablaDiff n w x k := by
  simp only [temperedNablaDiff_def, smul_neg]; rw [nablaDiff_neg, smul_neg]

theorem temperedNablaDiff_sub (n : ℕ) (w : ℝ → ℝ) (x y : ℝ → E) (k : ℝ) :
    temperedNablaDiff n w (fun j ↦ x j - y j) k =
      temperedNablaDiff n w x k - temperedNablaDiff n w y k := by
  simp only [temperedNablaDiff_def, smul_sub]; rw [nablaDiff_sub, smul_sub]

theorem temperedNablaDiff_smul (n : ℕ) (w : ℝ → ℝ) (c : ℝ) (x : ℝ → E) (k : ℝ) :
    temperedNablaDiff n w (fun j ↦ c • x j) k = c • temperedNablaDiff n w x k := by
  simp only [temperedNablaDiff_def]
  rw [show (fun j ↦ w j • c • x j) = fun j ↦ c • (w j • x j) from funext fun _ ↦ smul_comm _ _ _,
    nablaDiff_smul, smul_comm]

@[simp] theorem temperedNablaDiff_zero_fun (n : ℕ) (w : ℝ → ℝ) (k : ℝ) :
    temperedNablaDiff n w (fun _ : ℝ ↦ (0 : E)) k = 0 := by simp [temperedNablaDiff_def]

theorem temperedGLNabla_add (a α : ℝ) (w : ℝ → ℝ) (x y : ℝ → E) (k : ℝ) :
    temperedGLNabla a α w (fun j ↦ x j + y j) k =
      temperedGLNabla a α w x k + temperedGLNabla a α w y k := by
  simp only [temperedGLNabla_def, smul_add]; rw [glNabla_add, smul_add]

theorem temperedGLNabla_neg (a α : ℝ) (w : ℝ → ℝ) (x : ℝ → E) (k : ℝ) :
    temperedGLNabla a α w (fun j ↦ -x j) k = -temperedGLNabla a α w x k := by
  simp only [temperedGLNabla_def, smul_neg]; rw [glNabla_neg, smul_neg]

theorem temperedGLNabla_sub (a α : ℝ) (w : ℝ → ℝ) (x y : ℝ → E) (k : ℝ) :
    temperedGLNabla a α w (fun j ↦ x j - y j) k =
      temperedGLNabla a α w x k - temperedGLNabla a α w y k := by
  simp only [temperedGLNabla_def, smul_sub]; rw [glNabla_sub, smul_sub]

theorem temperedGLNabla_smul (a α : ℝ) (w : ℝ → ℝ) (c : ℝ) (x : ℝ → E) (k : ℝ) :
    temperedGLNabla a α w (fun j ↦ c • x j) k = c • temperedGLNabla a α w x k := by
  simp only [temperedGLNabla_def]
  rw [show (fun j ↦ w j • c • x j) = fun j ↦ c • (w j • x j) from funext fun _ ↦ smul_comm _ _ _,
    glNabla_smul, smul_comm]

@[simp] theorem temperedGLNabla_zero_fun (a α : ℝ) (w : ℝ → ℝ) (k : ℝ) :
    temperedGLNabla a α w (fun _ : ℝ ↦ (0 : E)) k = 0 := by simp [temperedGLNabla_def]

theorem temperedRLNabla_add (a α : ℝ) (w : ℝ → ℝ) (x y : ℝ → E) (k : ℝ) :
    temperedRLNabla a α w (fun j ↦ x j + y j) k =
      temperedRLNabla a α w x k + temperedRLNabla a α w y k := by
  simp only [temperedRLNabla_def, smul_add]; rw [rlNabla_add, smul_add]

theorem temperedRLNabla_neg (a α : ℝ) (w : ℝ → ℝ) (x : ℝ → E) (k : ℝ) :
    temperedRLNabla a α w (fun j ↦ -x j) k = -temperedRLNabla a α w x k := by
  simp only [temperedRLNabla_def, smul_neg]; rw [rlNabla_neg, smul_neg]

theorem temperedRLNabla_sub (a α : ℝ) (w : ℝ → ℝ) (x y : ℝ → E) (k : ℝ) :
    temperedRLNabla a α w (fun j ↦ x j - y j) k =
      temperedRLNabla a α w x k - temperedRLNabla a α w y k := by
  simp only [temperedRLNabla_def, smul_sub]; rw [rlNabla_sub, smul_sub]

theorem temperedRLNabla_smul (a α : ℝ) (w : ℝ → ℝ) (c : ℝ) (x : ℝ → E) (k : ℝ) :
    temperedRLNabla a α w (fun j ↦ c • x j) k = c • temperedRLNabla a α w x k := by
  simp only [temperedRLNabla_def]
  rw [show (fun j ↦ w j • c • x j) = fun j ↦ c • (w j • x j) from funext fun _ ↦ smul_comm _ _ _,
    rlNabla_smul, smul_comm]

@[simp] theorem temperedRLNabla_zero_fun (a α : ℝ) (w : ℝ → ℝ) (k : ℝ) :
    temperedRLNabla a α w (fun _ : ℝ ↦ (0 : E)) k = 0 := by simp [temperedRLNabla_def]

theorem temperedCaputoNabla_add (a α : ℝ) (w : ℝ → ℝ) (x y : ℝ → E) (k : ℝ) :
    temperedCaputoNabla a α w (fun j ↦ x j + y j) k =
      temperedCaputoNabla a α w x k + temperedCaputoNabla a α w y k := by
  simp only [temperedCaputoNabla_def, smul_add]; rw [caputoNabla_add, smul_add]

theorem temperedCaputoNabla_neg (a α : ℝ) (w : ℝ → ℝ) (x : ℝ → E) (k : ℝ) :
    temperedCaputoNabla a α w (fun j ↦ -x j) k = -temperedCaputoNabla a α w x k := by
  simp only [temperedCaputoNabla_def, smul_neg]; rw [caputoNabla_neg, smul_neg]

theorem temperedCaputoNabla_sub (a α : ℝ) (w : ℝ → ℝ) (x y : ℝ → E) (k : ℝ) :
    temperedCaputoNabla a α w (fun j ↦ x j - y j) k =
      temperedCaputoNabla a α w x k - temperedCaputoNabla a α w y k := by
  simp only [temperedCaputoNabla_def, smul_sub]; rw [caputoNabla_sub, smul_sub]

theorem temperedCaputoNabla_smul (a α : ℝ) (w : ℝ → ℝ) (c : ℝ) (x : ℝ → E) (k : ℝ) :
    temperedCaputoNabla a α w (fun j ↦ c • x j) k = c • temperedCaputoNabla a α w x k := by
  simp only [temperedCaputoNabla_def]
  rw [show (fun j ↦ w j • c • x j) = fun j ↦ c • (w j • x j) from funext fun _ ↦ smul_comm _ _ _,
    caputoNabla_smul, smul_comm]

@[simp] theorem temperedCaputoNabla_zero_fun (a α : ℝ) (w : ℝ → ℝ) (k : ℝ) :
    temperedCaputoNabla a α w (fun _ : ℝ ↦ (0 : E)) k = 0 := by simp [temperedCaputoNabla_def]

theorem temperedNablaDiff_congr {n : ℕ} {w₁ w₂ : ℝ → ℝ} {x y : ℝ → E} {k : ℝ}
    (hwk : w₁ k = w₂ k)
    (h : ∀ i ≤ n, w₁ (k - (i : ℝ)) • x (k - (i : ℝ)) = w₂ (k - (i : ℝ)) • y (k - (i : ℝ))) :
    temperedNablaDiff n w₁ x k = temperedNablaDiff n w₂ y k := by
  rw [temperedNablaDiff_def, temperedNablaDiff_def, hwk]
  exact congrArg _ (nablaDiff_congr (x := fun j ↦ w₁ j • x j) (y := fun j ↦ w₂ j • y j) h)

theorem temperedGLNabla_congr {a α k : ℝ} (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    {w₁ w₂ : ℝ → ℝ} {x y : ℝ → E}
    (hw : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → w₁ j = w₂ j)
    (hx : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → x j = y j) :
    temperedGLNabla a α w₁ x k = temperedGLNabla a α w₂ y k := by
  rw [temperedGLNabla_def, temperedGLNabla_def, hw k hk le_rfl]
  exact congrArg _ (glNabla_congr hk fun j hj hjle ↦ by rw [hw j hj hjle, hx j hj hjle])

theorem temperedRLNabla_congr {a α k : ℝ} (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    {w₁ w₂ : ℝ → ℝ} {x y : ℝ → E}
    (hw : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → w₁ j = w₂ j)
    (hx : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → x j = y j) :
    temperedRLNabla a α w₁ x k = temperedRLNabla a α w₂ y k := by
  rw [temperedRLNabla_def, temperedRLNabla_def, hw k hk le_rfl]
  exact congrArg _ (rlNabla_congr hk fun j hj hjle ↦ by rw [hw j hj hjle, hx j hj hjle])

theorem temperedCaputoNabla_congr {a α k : ℝ} (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    {w₁ w₂ : ℝ → ℝ} {x y : ℝ → E}
    (hw : ∀ j ∈ DiscreteFractional.discreteRay (a + 1 - ((Nat.floor α + 1 : ℕ) : ℝ)),
      j ≤ k → w₁ j = w₂ j)
    (hx : ∀ j ∈ DiscreteFractional.discreteRay (a + 1 - ((Nat.floor α + 1 : ℕ) : ℝ)),
      j ≤ k → x j = y j) :
    temperedCaputoNabla a α w₁ x k = temperedCaputoNabla a α w₂ y k := by
  have hsub : DiscreteFractional.discreteRay (a + 1) ⊆
      DiscreteFractional.discreteRay (a + 1 - ((Nat.floor α + 1 : ℕ) : ℝ)) := by
    nth_rw 1 [show a + 1 = (a + 1 - ((Nat.floor α + 1 : ℕ) : ℝ)) + ((Nat.floor α + 1 : ℕ) : ℝ) by
      ring]
    exact DiscreteFractional.discreteRay_add_natCast_subset _ _
  rw [temperedCaputoNabla_def, temperedCaputoNabla_def, hw k (hsub hk) le_rfl]
  exact congrArg _ (caputoNabla_congr hk fun j hj hjle ↦ by rw [hw j hj hjle, hx j hj hjle])

theorem map_temperedGLNabla (L : E →ₗ[ℝ] F) (a α : ℝ) (w : ℝ → ℝ) (x : ℝ → E) (k : ℝ) :
    L (temperedGLNabla a α w x k) = temperedGLNabla a α w (fun j ↦ L (x j)) k := by
  rw [temperedGLNabla_def, temperedGLNabla_def, L.map_smul, map_glNabla]; simp only [L.map_smul]

theorem map_temperedRLNabla (L : E →ₗ[ℝ] F) (a α : ℝ) (w : ℝ → ℝ) (x : ℝ → E) (k : ℝ) :
    L (temperedRLNabla a α w x k) = temperedRLNabla a α w (fun j ↦ L (x j)) k := by
  rw [temperedRLNabla_def, temperedRLNabla_def, L.map_smul, map_rlNabla]; simp only [L.map_smul]

theorem map_temperedCaputoNabla (L : E →ₗ[ℝ] F) (a α : ℝ) (w : ℝ → ℝ) (x : ℝ → E) (k : ℝ) :
    L (temperedCaputoNabla a α w x k) = temperedCaputoNabla a α w (fun j ↦ L (x j)) k := by
  rw [temperedCaputoNabla_def, temperedCaputoNabla_def, L.map_smul, map_caputoNabla]
  simp only [L.map_smul]

@[simp] theorem temperedGLNabla_at_succ {a α : ℝ} {w : ℝ → ℝ} (hw : w (a + 1) ≠ 0) (x : ℝ → E) :
    temperedGLNabla a α w x (a + 1) = x (a + 1) := by
  rw [temperedGLNabla_def, glNabla_at_succ, inv_smul_smul₀ hw]

/-- Coincidence of `temperedRLNabla` and `temperedGLNabla` for `1 ≤ n` and `n - 1 < α < n`. -/
theorem temperedRLNabla_eq_temperedGLNabla {n : ℕ} {a α k : ℝ} (hn : 1 ≤ n)
    (hlo : (n : ℝ) - 1 < α) (hhi : α < (n : ℝ))
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) (w : ℝ → ℝ) (x : ℝ → E) :
    temperedRLNabla a α w x k = temperedGLNabla a α w x k := by
  rw [temperedRLNabla_def, temperedGLNabla_def, rlNabla_eq_glNabla hn hlo hhi hk]

@[simp] theorem temperedRLNabla_at_succ {a α : ℝ} {w : ℝ → ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hw : w (a + 1) ≠ 0) (x : ℝ → E) :
    temperedRLNabla a α w x (a + 1) = x (a + 1) := by
  rw [temperedRLNabla_eq_temperedGLNabla (n := 1) le_rfl (by norm_num; exact h0)
      (by simpa using h1) (DiscreteFractional.self_mem_discreteRay (a + 1)),
    temperedGLNabla_at_succ hw]

/-- Evaluation of `temperedCaputoNabla` at the initial step `a + 1` for `0 < α < 1`. -/
theorem temperedCaputoNabla_at_succ {a α : ℝ} {w : ℝ → ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hw : w (a + 1) ≠ 0) (x : ℝ → E) :
    temperedCaputoNabla a α w x (a + 1) = x (a + 1) - (w a / w (a + 1)) • x a := by
  rw [temperedCaputoNabla_def, caputoNabla_of_lt_one h0.le h1, glNabla_at_succ, nablaDiff_one,
    add_sub_cancel_right, smul_sub, inv_smul_smul₀ hw, smul_smul, inv_mul_eq_div]

/-- Discrete exponential tempering weight `w(k) = (1 - λ)^{⌊k - a⌋}`. -/
noncomputable def expTemperingWeight (a lam k : ℝ) : ℝ := (1 - lam) ^ Int.floor (k - a)

/-- Exponentially `λ`-tempered `n`-th nabla difference starting at `a : ℝ`. -/
noncomputable def expTemperedNablaDiff (a : ℝ) (n : ℕ) (lam : ℝ) (x : ℝ → E) (k : ℝ) : E :=
  temperedNablaDiff n (expTemperingWeight a lam) x k

/-- Exponentially `λ`-tempered Grünwald--Letnikov nabla difference/sum starting at `a : ℝ`. -/
noncomputable def expTemperedGLNabla (a α lam : ℝ) (x : ℝ → E) (k : ℝ) : E :=
  temperedGLNabla a α (expTemperingWeight a lam) x k

/-- Exponentially `λ`-tempered Riemann--Liouville nabla difference starting at `a : ℝ`. -/
noncomputable def expTemperedRLNabla (a α lam : ℝ) (x : ℝ → E) (k : ℝ) : E :=
  temperedRLNabla a α (expTemperingWeight a lam) x k

/-- Exponentially `λ`-tempered Caputo nabla difference starting at `a : ℝ`. -/
noncomputable def expTemperedCaputoNabla (a α lam : ℝ) (x : ℝ → E) (k : ℝ) : E :=
  temperedCaputoNabla a α (expTemperingWeight a lam) x k

theorem expTemperingWeight_def (a lam k : ℝ) :
    expTemperingWeight a lam k = (1 - lam) ^ Int.floor (k - a) := by rfl

theorem expTemperedNablaDiff_def (a : ℝ) (n : ℕ) (lam : ℝ) (x : ℝ → E) (k : ℝ) :
    expTemperedNablaDiff a n lam x k = temperedNablaDiff n (expTemperingWeight a lam) x k := by rfl

theorem expTemperedGLNabla_def (a α lam : ℝ) (x : ℝ → E) (k : ℝ) :
    expTemperedGLNabla a α lam x k = temperedGLNabla a α (expTemperingWeight a lam) x k := by rfl

theorem expTemperedRLNabla_def (a α lam : ℝ) (x : ℝ → E) (k : ℝ) :
    expTemperedRLNabla a α lam x k = temperedRLNabla a α (expTemperingWeight a lam) x k := by rfl

theorem expTemperedCaputoNabla_def (a α lam : ℝ) (x : ℝ → E) (k : ℝ) :
    expTemperedCaputoNabla a α lam x k =
      temperedCaputoNabla a α (expTemperingWeight a lam) x k := by rfl

@[simp, grind =] theorem expTemperingWeight_add_intCast (a lam : ℝ) (m : ℤ) :
    expTemperingWeight a lam (a + (m : ℝ)) = (1 - lam) ^ m := by
  rw [expTemperingWeight_def, add_sub_cancel_left, Int.floor_intCast]

/-- Factorization of `temperedRLNabla` as `temperedNablaDiff n w (temperedGLNabla a (α - n) w x)`.
-/
theorem temperedRLNabla_eq_temperedNablaDiff_temperedGLNabla {n : ℕ} {a α k : ℝ}
    {w : ℝ → ℝ} (hn : 1 ≤ n) (hlo : (n : ℝ) - 1 < α) (hhi : α < (n : ℝ))
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hw : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → w j ≠ 0) (x : ℝ → E) :
    temperedRLNabla a α w x k =
      temperedNablaDiff n w (temperedGLNabla a (α - (n : ℝ)) w x) k := by
  rw [temperedRLNabla_def, rlNabla_of_mem_Ioo hn hlo hhi, temperedNablaDiff_def]
  congr 1; refine nablaDiff_congr fun i _ ↦ ?_; rw [temperedGLNabla_def]
  by_cases hki : a + 1 ≤ k - (i : ℝ)
  · obtain ⟨m, rfl⟩ := DiscreteFractional.eq_add_natCast_of_mem_discreteRay hk
    have hle_m : i ≤ m := by exact_mod_cast (show (i : ℝ) ≤ (m : ℝ) by linarith)
    have hle_ki : a + 1 + (m : ℝ) - (i : ℝ) ≤ a + 1 + (m : ℝ) := by
      have := Nat.cast_nonneg (α := ℝ) i; linarith
    rw [smul_inv_smul₀ (hw _ (sub_natCast_mem_discreteRay hle_m) hle_ki)]
  · rw [glNabla_of_lt (lt_of_not_ge hki), smul_zero, smul_zero]

/-- Factorization of `temperedCaputoNabla` into `temperedGLNabla` composed with
`temperedNablaDiff`. -/
theorem temperedCaputoNabla_eq_temperedGLNabla_temperedNablaDiff {n : ℕ} {a α k : ℝ}
    {w : ℝ → ℝ} (hn : 1 ≤ n) (hlo : (n : ℝ) - 1 < α) (hhi : α < (n : ℝ))
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hw : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → w j ≠ 0) (x : ℝ → E) :
    temperedCaputoNabla a α w x k =
      temperedGLNabla a (α - (n : ℝ)) w (temperedNablaDiff n w x) k := by
  rw [temperedCaputoNabla_def, caputoNabla_of_mem_Ioo hn hlo hhi, temperedGLNabla_def]
  congr 1; refine glNabla_congr hk fun j hj hjle ↦ ?_
  rw [temperedNablaDiff_def, smul_inv_smul₀ (hw j hj hjle)]

private lemma inv_mul_smul_cancel {c d : ℝ} (hc : c ≠ 0) (v : E) :
    (c * d)⁻¹ • (c • v) = d⁻¹ • v := by
  rw [mul_inv, smul_smul, show c⁻¹ * d⁻¹ * c = d⁻¹ * (c⁻¹ * c) by ring, inv_mul_cancel₀ hc,
    mul_one]

/-- Scale invariance of `temperedNablaDiff` under multiplying the tempering weight by `c ≠ 0`. -/
theorem temperedNablaDiff_const_mul_weight (n : ℕ) {c : ℝ} (hc : c ≠ 0) (w : ℝ → ℝ)
    (x : ℝ → E) (k : ℝ) :
    temperedNablaDiff n w x k = temperedNablaDiff n (fun j ↦ c * w j) x k := by
  rw [temperedNablaDiff_def, temperedNablaDiff_def,
    show (fun j ↦ (c * w j) • x j) = fun j ↦ c • (w j • x j) from funext fun _ ↦ mul_smul c _ _,
    nablaDiff_smul, inv_mul_smul_cancel hc]

/-- Scale invariance of `temperedGLNabla` under multiplying the tempering weight by `c ≠ 0`. -/
theorem temperedGLNabla_const_mul_weight (a α : ℝ) {c : ℝ} (hc : c ≠ 0) (w : ℝ → ℝ)
    (x : ℝ → E) (k : ℝ) :
    temperedGLNabla a α w x k = temperedGLNabla a α (fun j ↦ c * w j) x k := by
  rw [temperedGLNabla_def, temperedGLNabla_def,
    show (fun j ↦ (c * w j) • x j) = fun j ↦ c • (w j • x j) from funext fun _ ↦ mul_smul c _ _,
    glNabla_smul, inv_mul_smul_cancel hc]

/-- Scale invariance of `temperedGLNabla` of negated order `-α` under multiplying `w` by `c ≠ 0`. -/
theorem temperedGLNabla_neg_const_mul_weight (a α : ℝ) {c : ℝ} (hc : c ≠ 0) (w : ℝ → ℝ)
    (x : ℝ → E) (k : ℝ) :
    temperedGLNabla a (-α) w x k = temperedGLNabla a (-α) (fun j ↦ c * w j) x k :=
  temperedGLNabla_const_mul_weight a (-α) hc w x k

/-- Scale invariance of `temperedRLNabla` under multiplying the tempering weight by `c ≠ 0`. -/
theorem temperedRLNabla_const_mul_weight (a α : ℝ) {c : ℝ} (hc : c ≠ 0) (w : ℝ → ℝ)
    (x : ℝ → E) (k : ℝ) :
    temperedRLNabla a α w x k = temperedRLNabla a α (fun j ↦ c * w j) x k := by
  rw [temperedRLNabla_def, temperedRLNabla_def,
    show (fun j ↦ (c * w j) • x j) = fun j ↦ c • (w j • x j) from funext fun _ ↦ mul_smul c _ _,
    rlNabla_smul, inv_mul_smul_cancel hc]

/-- Scale invariance of `temperedCaputoNabla` under multiplying the tempering weight by `c ≠ 0`. -/
theorem temperedCaputoNabla_const_mul_weight (a α : ℝ) {c : ℝ} (hc : c ≠ 0) (w : ℝ → ℝ)
    (x : ℝ → E) (k : ℝ) :
    temperedCaputoNabla a α w x k = temperedCaputoNabla a α (fun j ↦ c * w j) x k := by
  rw [temperedCaputoNabla_def, temperedCaputoNabla_def,
    show (fun j ↦ (c * w j) • x j) = fun j ↦ c • (w j • x j) from funext fun _ ↦ mul_smul c _ _,
    caputoNabla_smul, inv_mul_smul_cancel hc]

/-- Bundled scale invariance of all five tempered nabla operators under nonzero scalar rescaling. -/
theorem tempered_scale_invariance (n : ℕ) (a α k : ℝ) {ρ lam : ℝ} (hρ : ρ ≠ 0) (hlam : lam ≠ 0)
    (w : ℝ → ℝ) (x : ℝ → E) :
    temperedNablaDiff n w x k = temperedNablaDiff n (fun j ↦ ρ * w j) x k ∧
      temperedGLNabla a α w x k = temperedGLNabla a α (fun j ↦ lam * w j) x k ∧
      temperedGLNabla a (-α) w x k = temperedGLNabla a (-α) (fun j ↦ lam * w j) x k ∧
      temperedRLNabla a α w x k = temperedRLNabla a α (fun j ↦ lam * w j) x k ∧
      temperedCaputoNabla a α w x k = temperedCaputoNabla a α (fun j ↦ lam * w j) x k :=
  ⟨temperedNablaDiff_const_mul_weight n hρ w x k,
    temperedGLNabla_const_mul_weight a α hlam w x k,
    temperedGLNabla_neg_const_mul_weight a α hlam w x k,
    temperedRLNabla_const_mul_weight a α hlam w x k,
    temperedCaputoNabla_const_mul_weight a α hlam w x k⟩

/-- Tempered order-`(0, 1)` Fundamental Theorem of Calculus. -/
theorem temperedGLNabla_neg_temperedCaputoNabla {a α k : ℝ} {w : ℝ → ℝ} (h0 : 0 < α)
    (h1 : α < 1) (hk : k ∈ DiscreteFractional.discreteRay (a + 1))
    (hw : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → w j ≠ 0) (x : ℝ → E) :
    temperedGLNabla a (-α) w (temperedCaputoNabla a α w x) k = x k - (w a / w k) • x a := by
  rw [temperedGLNabla_def]
  have hc : glNabla a (-α) (fun j ↦ w j • temperedCaputoNabla a α w x j) k =
      glNabla a (-α) (caputoNabla a α (fun j ↦ w j • x j)) k :=
    glNabla_congr hk fun j hj hjle ↦ by rw [temperedCaputoNabla_def, smul_inv_smul₀ (hw j hj hjle)]
  rw [hc, glNabla_neg_caputoNabla_of_mem_Ioo_zero_one h0 h1 hk, smul_sub,
    inv_smul_smul₀ (hw k hk le_rfl), smul_smul, inv_mul_eq_div]

end TemperedOperators

section WeightSign

/-- A tempering weight `w` is nonvanishing on `discreteRay a` with `w a / w k > 0` for all
`k ∈ discreteRay (a + 1)` iff `w > 0` everywhere on `discreteRay a` or `w < 0` everywhere on
`discreteRay a`. -/
theorem sameSignOn_discreteRay_iff {a : ℝ} {w : ℝ → ℝ} :
    ((∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0) ∧
        ∀ k ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w k) ↔
      (∀ j ∈ DiscreteFractional.discreteRay a, 0 < w j) ∨
        ∀ j ∈ DiscreteFractional.discreteRay a, w j < 0 := by
  constructor
  · rintro ⟨hne, hdiv⟩
    rcases lt_or_gt_of_ne (hne a (DiscreteFractional.self_mem_discreteRay a)) with hneg | hpos
    · right; intro j hj
      obtain ⟨m, rfl⟩ := DiscreteFractional.eq_add_natCast_of_mem_discreteRay hj
      cases m with
      | zero => simpa using hneg
      | succ r =>
        have hmem : a + ((r + 1 : ℕ) : ℝ) ∈ DiscreteFractional.discreteRay (a + 1) :=
          ⟨r, by push_cast; ring⟩
        have hquot := hdiv _ hmem
        by_contra hge; push Not at hge
        have hwj_pos : 0 < w (a + ((r + 1 : ℕ) : ℝ)) := lt_of_le_of_ne hge
          (hne _ (DiscreteFractional.add_natCast_mem_discreteRay a (r + 1))).symm
        linarith [div_neg_of_neg_of_pos hneg hwj_pos]
    · left; intro j hj
      obtain ⟨m, rfl⟩ := DiscreteFractional.eq_add_natCast_of_mem_discreteRay hj
      cases m with
      | zero => simpa using hpos
      | succ r =>
        have hmem : a + ((r + 1 : ℕ) : ℝ) ∈ DiscreteFractional.discreteRay (a + 1) :=
          ⟨r, by push_cast; ring⟩
        have hquot := hdiv _ hmem
        by_contra hle; push Not at hle
        have hwj_neg : w (a + ((r + 1 : ℕ) : ℝ)) < 0 := lt_of_le_of_ne hle
          (hne _ (DiscreteFractional.add_natCast_mem_discreteRay a (r + 1)))
        linarith [div_neg_of_pos_of_neg hpos hwj_neg]
  · rintro (hpos | hneg)
    · exact ⟨fun j hj ↦ (hpos j hj).ne', fun k hk ↦ div_pos
        (hpos a (DiscreteFractional.self_mem_discreteRay a))
        (hpos k (DiscreteFractional.discreteRay_add_one_subset a hk))⟩
    · exact ⟨fun j hj ↦ (hneg j hj).ne, fun k hk ↦ div_pos_of_neg_of_neg
        (hneg a (DiscreteFractional.self_mem_discreteRay a))
        (hneg k (DiscreteFractional.discreteRay_add_one_subset a hk))⟩

/-- Pairwise positivity `0 < w j / w k` on `discreteRay a` under same-sign conditions. -/
theorem div_pos_of_sameSignOn_discreteRay {a : ℝ} {w : ℝ → ℝ}
    (hne : ∀ j ∈ DiscreteFractional.discreteRay a, w j ≠ 0)
    (hdiv : ∀ k ∈ DiscreteFractional.discreteRay (a + 1), 0 < w a / w k)
    {j k : ℝ} (hj : j ∈ DiscreteFractional.discreteRay a)
    (hk : k ∈ DiscreteFractional.discreteRay a) :
    0 < w j / w k := by
  rcases sameSignOn_discreteRay_iff.mp ⟨hne, hdiv⟩ with hpos | hneg
  · exact div_pos (hpos j hj) (hpos k hk)
  · exact div_pos_of_neg_of_neg (hneg j hj) (hneg k hk)

end WeightSign

end Papers.arxiv_2212_04104
