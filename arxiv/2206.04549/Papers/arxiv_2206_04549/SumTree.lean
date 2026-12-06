module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishesh Jain, Ashwin Sah, Mehtaab Sawhney,
   "Spencer's theorem in nearly input-sparsity time", arXiv:2206.04549 (v1),
   https://arxiv.org/abs/2206.04549. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_04549.RandAlg

import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# Low-Regret Online Mirror Descent, Importance Estimator, and Dynamic Sum-Tree

This module formalizes the algorithmic subroutines for Section 5 of `arXiv:2206.04549v1` under
standard Lean axioms: coordinatewise projected online mirror descent (`lraProj`, `lraStep`,
`lra_low_regret`), the unbiased clipped $\ell_2$-importance coordinate estimator (`distL2`,
`coordEstimator`, `clipReal`, `clippedEstVal`), the dynamic binary sum-tree sampler (`SumTree`,
`SumTree.init`, `SumTree.mult`, `SumTree.sample`), and finite-support sequential supermartingale
concentration (`pmfExpect`, `runSteps`, `prob_runSteps_ge_le`).

## Formalization Notes

In Lemma 5.2 (`lem:low-regret`, `main.tex:586-610`), `lra_low_regret` uses the intended online
mirror descent update `lraIter` (`main.tex:601-602`, used at `main.tex:667`) and the corrected
minimization regret sign on $\sum_{t < \ell} \langle v_t, x_t - x \rangle$ (cf. `Errata.lean`).
-/

public section

open scoped NNReal ENNReal

namespace Papers.arxiv_2206_04549

/-! ### Section 1: Online Mirror Descent Low-Regret Algorithm -/
section LowRegretAlgorithm

/-- Coordinatewise Euclidean projection onto $[-1/\sqrt{n}, 1/\sqrt{n}]^n$. -/
noncomputable def lraProj (n : ℕ) (y : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ max (-(1 / √(n : ℝ))) (min (1 / √(n : ℝ)) (y j))
lemma lraProj_def (n : ℕ) (y : Fin n → ℝ) :
    lraProj n y = fun j ↦ max (-(1 / √(n : ℝ))) (min (1 / √(n : ℝ)) (y j)) := by rfl
@[simp, grind =] lemma lraProj_apply (n : ℕ) (y : Fin n → ℝ) (j : Fin n) :
    lraProj n y j = max (-(1 / √(n : ℝ))) (min (1 / √(n : ℝ)) (y j)) := by rfl
lemma abs_lraProj_le (n : ℕ) (y : Fin n → ℝ) (j : Fin n) : |lraProj n y j| ≤ 1 / √(n : ℝ) := by
  have hb : 0 ≤ 1 / √(n : ℝ) := one_div_nonneg.mpr (Real.sqrt_nonneg _)
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- One step of projected online mirror descent on $[-1/\sqrt{n}, 1/\sqrt{n}]^n$. -/
noncomputable def lraStep (n : ℕ) (η : ℝ) (x v : Fin n → ℝ) : Fin n → ℝ :=
  lraProj n (fun j ↦ x j - η * v j)
lemma lraStep_def (n : ℕ) (η : ℝ) (x v : Fin n → ℝ) :
    lraStep n η x v = lraProj n (fun j ↦ x j - η * v j) := by rfl
@[simp, grind =] lemma lraStep_apply (n : ℕ) (η : ℝ) (x v : Fin n → ℝ) (j : Fin n) :
    lraStep n η x v j = max (-(1 / √(n : ℝ))) (min (1 / √(n : ℝ)) (x j - η * v j)) := by rfl
/-- Operation count $4n$ for one `lraStep` update. -/
def lraStepOps (n : ℕ) : ℕ := 4 * n
lemma lraStepOps_def (n : ℕ) : lraStepOps n = 4 * n := by rfl

/-- Coordinatewise projection contraction on `ℝ`. -/
lemma proj_pythagorean_real {b x y : ℝ} (hb : 0 ≤ b) (hx : |x| ≤ b) :
    (x - max (-b) (min b y)) ^ 2 + (max (-b) (min b y) - y) ^ 2 ≤ (x - y) ^ 2 := by
  have hx' := abs_le.mp hx; rcases lt_or_ge y (-b) with hy1 | hy1
  · rw [min_eq_right (by linarith), max_eq_left hy1.le]; nlinarith
  · rcases le_or_gt y b with hy2 | hy2
    · rw [min_eq_right hy2, max_eq_right hy1]; nlinarith
    · rw [min_eq_left hy2.le, max_eq_right (by linarith)]; nlinarith

/-- Euclidean projection contraction onto $[-1/\sqrt{n}, 1/\sqrt{n}]^n$. -/
theorem lraProj_pythagorean {n : ℕ} {x : Fin n → ℝ} (hx : ∀ j, |x j| ≤ 1 / √(n : ℝ))
    (y : Fin n → ℝ) :
    vecL2NormSq (x - lraProj n y) + vecL2NormSq (lraProj n y - y) ≤ vecL2NormSq (x - y) := by
  simp only [vecL2NormSq_apply, Pi.sub_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦
    proj_pythagorean_real (one_div_nonneg.mpr (Real.sqrt_nonneg _)) (hx j)

/-- One-step mirror-descent inequality for `lraStep`. -/
lemma lraStep_one_step_aux {n : ℕ} {η : ℝ} {x : Fin n → ℝ}
    (hx : ∀ j, |x j| ≤ 1 / √(n : ℝ)) (z v : Fin n → ℝ) :
    η * (dotProd v z - dotProd v x) ≤ (1 / 2) * (vecL2NormSq (x - z) -
      vecL2NormSq (x - lraStep n η z v)) + (η ^ 2 / 2) * vecL2NormSq v := by
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
    show η * (v j * z j - v j * x j) ≤ (1 / 2) * ((x j - z j) ^ 2 -
        (x j - lraStep n η z v j) ^ 2) + (η ^ 2 / 2) * (v j) ^ 2 by
      have hpj := proj_pythagorean_real (one_div_nonneg.mpr (Real.sqrt_nonneg _))
        (hx j) (y := z j - η * v j)
      rw [lraStep_apply]; nlinarith [hpj]
  simp only [dotProd_apply, vecL2NormSq_apply, Pi.sub_apply, ← Finset.sum_sub_distrib,
    Finset.mul_sum, ← Finset.sum_add_distrib] at hsum ⊢; exact hsum

/-- Iterates generated by `lraStep` starting from `0`. -/
noncomputable def lraIter (n : ℕ) (η : ℝ) (v : ℕ → Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => 0
  | t + 1 => lraStep n η (lraIter n η v t) (v t)
@[simp] lemma lraIter_zero (n : ℕ) (η : ℝ) (v : ℕ → Fin n → ℝ) : lraIter n η v 0 = 0 := by rfl
@[simp] lemma lraIter_succ (n : ℕ) (η : ℝ) (v : ℕ → Fin n → ℝ) (t : ℕ) :
    lraIter n η v (t + 1) = lraStep n η (lraIter n η v t) (v t) := by rfl

lemma vecL2NormSq_le_one_of_abs_le_inv_sqrt {n : ℕ} (hn : 1 ≤ n)
    {x : Fin n → ℝ} (hx : ∀ j, |x j| ≤ 1 / √(n : ℝ)) : vecL2NormSq x ≤ 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  refine (Finset.sum_le_sum fun j _ ↦ by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (x j)) (hx j) 2).trans_eq ?_
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne']

lemma lraStep_vecL2NormSq_le_one {n : ℕ} (hn : 1 ≤ n) (η : ℝ) (x v : Fin n → ℝ) :
    vecL2NormSq (lraStep n η x v) ≤ 1 :=
  vecL2NormSq_le_one_of_abs_le_inv_sqrt hn (abs_lraProj_le n _)

/-- **Lemma 5.2 (`lem:low-regret`)**: Online mirror descent on $[-1/\sqrt{n}, 1/\sqrt{n}]^n$
with step size $\eta = \sqrt{2/T}$ achieves average regret at most $\sqrt{2/T}$. -/
theorem lra_low_regret {n T : ℕ} (hn : 1 ≤ n) (hT : 1 ≤ T) (v : ℕ → Fin n → ℝ)
    (hv : ∀ t < T, vecL2Norm (v t) ≤ 1) {ℓ : ℕ} (hℓ : ℓ ≤ T) {x : Fin n → ℝ}
    (hx : ∀ j, |x j| ≤ 1 / √(n : ℝ)) :
    (1 / (T : ℝ)) * (∑ t ∈ Finset.range ℓ, dotProd (v t) (lraIter n (√(2 / (T : ℝ))) v t) -
      ∑ t ∈ Finset.range ℓ, dotProd (v t) x) ≤ √(2 / (T : ℝ)) := by
  set η : ℝ := √(2 / (T : ℝ)); have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (div_pos zero_lt_two hT_pos)
  have hη_sq : η ^ 2 = 2 / (T : ℝ) := Real.sq_sqrt (div_nonneg zero_le_two hT_pos.le)
  have h1 := Finset.sum_le_sum fun t (_ : t ∈ Finset.range ℓ) ↦
    lraStep_one_step_aux (η := η) hx (lraIter n η v t) (v t)
  simp_rw [← lraIter_succ] at h1
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, show ∑ t ∈ Finset.range ℓ,
      (vecL2NormSq (x - lraIter n η v t) - vecL2NormSq (x - lraIter n η v (t + 1))) =
      vecL2NormSq x - vecL2NormSq (x - lraIter n η v ℓ) by
      simpa using Finset.sum_range_sub' (fun t ↦ vecL2NormSq (x - lraIter n η v t)) ℓ] at h1
  have hv_sum : ∑ t ∈ Finset.range ℓ, vecL2NormSq (v t) ≤ (T : ℝ) :=
    (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun t ht ↦ by
      have h := pow_le_pow_left₀ (vecL2Norm_nonneg (v t))
        (hv t (lt_of_lt_of_le (Finset.mem_range.mp ht) hℓ)) 2
      rwa [vecL2Norm_apply, Real.sq_sqrt (vecL2NormSq_nonneg (v t)), one_pow] at h).trans
      (by simp [Nat.cast_le.mpr hℓ])
  have hx_norm := vecL2NormSq_le_one_of_abs_le_inv_sqrt hn hx
  have h3 := mul_le_mul_of_nonneg_left hv_sum (div_nonneg (sq_nonneg η) zero_le_two)
  have hrhs : 1 / 2 + (η ^ 2 / 2) * (T : ℝ) = (3 / 2 : ℝ) := by
    rw [hη_sq]; field_simp [hT_pos.ne']; ring
  rw [one_div, inv_mul_le_iff₀ hT_pos, ← mul_le_mul_iff_of_pos_left hη_pos]
  have hmul : η * ((T : ℝ) * η) = 2 := by
    rw [show η * ((T : ℝ) * η) = (T : ℝ) * η ^ 2 by ring, hη_sq]; field_simp [hT_pos.ne']
  linarith [vecL2NormSq_nonneg (x - lraIter n η v ℓ)]
end LowRegretAlgorithm

/-! ### Section 2: Unbiased Coordinate Inner-Product Estimator -/
section CoordinateEstimator

/-- Weight function on `Option (Fin n)` assigning $x_j^2$ to `some j` and $1 - \|x\|_2^2$ to
`none`. -/
noncomputable def distL2Weight {n : ℕ} (x : Fin n → ℝ) (hx : vecL2NormSq x ≤ 1) :
    Option (Fin n) → ℝ≥0
  | none => ⟨1 - vecL2NormSq x, sub_nonneg.mpr hx⟩
  | some j => ⟨(x j) ^ 2, sq_nonneg (x j)⟩
lemma distL2Weight_sum {n : ℕ} (x : Fin n → ℝ) (hx : vecL2NormSq x ≤ 1) :
    ∑ o : Option (Fin n), (distL2Weight x hx o : ℝ≥0∞) = 1 := by
  have hreal : ∑ o : Option (Fin n), (distL2Weight x hx o : ℝ) = 1 := by
    rw [Fintype.sum_option]; change (1 - vecL2NormSq x) + ∑ j : Fin n, (x j) ^ 2 = 1
    rw [vecL2NormSq_apply]; ring
  rw [← ENNReal.ofReal_one, ← hreal, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ NNReal.coe_nonneg _)]
  exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.ofReal_coe_nnreal.symm

/-- Importance distribution $\mathrm{Dist}(x, \ell_2)$ on `Option (Fin n)`. -/
noncomputable def distL2 {n : ℕ} (x : Fin n → ℝ) (hx : vecL2NormSq x ≤ 1) :
    PMF (Option (Fin n)) :=
  PMF.ofFintype (fun o ↦ (distL2Weight x hx o : ℝ≥0∞)) (distL2Weight_sum x hx)
@[simp] lemma distL2_apply_none {n : ℕ} (x : Fin n → ℝ) (hx : vecL2NormSq x ≤ 1) :
    (distL2 x hx none).toReal = 1 - vecL2NormSq x := by rfl
@[simp] lemma distL2_apply_some {n : ℕ} (x : Fin n → ℝ) (hx : vecL2NormSq x ≤ 1) (j : Fin n) :
    (distL2 x hx (some j)).toReal = (x j) ^ 2 := by rfl
/-- Total probability mass of `distL2` equals `1`. -/
lemma sum_distL2_toReal {n : ℕ} (x : Fin n → ℝ) (hx : vecL2NormSq x ≤ 1) :
    ∑ o : Option (Fin n), (distL2 x hx o).toReal = 1 := by
  rw [Fintype.sum_option]; simp [vecL2NormSq_apply]

/-- Raw single-coordinate importance estimate $v_j / x_j$ on `some j`. -/
noncomputable def rawEstVal {n : ℕ} (x v : Fin n → ℝ) : Option (Fin n) → ℝ
  | none => 0
  | some j => if x j = 0 then 0 else v j / x j
@[simp] lemma rawEstVal_none {n : ℕ} (x v : Fin n → ℝ) : rawEstVal x v none = 0 := by rfl
@[simp] lemma rawEstVal_some {n : ℕ} (x v : Fin n → ℝ) (j : Fin n) :
    rawEstVal x v (some j) = if x j = 0 then 0 else v j / x j := by rfl
/-- Single-coordinate unbiased inner-product estimator $\mathrm{Est}(x, v)$. -/
noncomputable def coordEstimator {n : ℕ} (x v : Fin n → ℝ) (hx : vecL2NormSq x ≤ 1) : PMF ℝ :=
  (distL2 x hx).map (rawEstVal x v)

private lemma tsum_pmf_map_mul {α β : Type*} [Fintype α] (p : PMF α) (g : α → β) (φ : β → ℝ) :
    ∑' y : β, (p.map g y).toReal * φ y = ∑ a : α, (p a).toReal * φ (g a) := by
  classical
  have hterm : ∀ y : β, (p.map g y).toReal * φ y =
      ∑ a : α, if y = g a then (p a).toReal * φ (g a) else 0 := fun y ↦ by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ ↦ by
        by_cases hya : y = g a <;> simp [hya, PMF.apply_ne_top p a]), Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦
      if hya : y = g a then by subst hya; simp else by simp [hya]
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum (fun a _ ↦ summable_of_ne_finset_zero (s := {g a}) fun y hy ↦ by
    rw [ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_singleton.mpr h) hy])]
  exact Finset.sum_congr rfl fun a _ ↦ tsum_ite_eq (g a) _

private lemma sum_distL2_rawEstVal {n : ℕ} (x v : Fin n → ℝ) (hx : vecL2NormSq x ≤ 1) :
    ∑ o : Option (Fin n), (distL2 x hx o).toReal * rawEstVal x v o = dotProd x v := by
  rw [Fintype.sum_option, distL2_apply_none, rawEstVal_none, mul_zero, zero_add, dotProd_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [distL2_apply_some, rawEstVal_some]; by_cases hxj : x j = 0 <;> simp [hxj]; field_simp [hxj]

private lemma sum_distL2_rawEstVal_sq_le {n : ℕ} (x v : Fin n → ℝ) (hx : vecL2NormSq x ≤ 1) :
    ∑ o : Option (Fin n), (distL2 x hx o).toReal * (rawEstVal x v o) ^ 2 ≤ vecL2NormSq v := by
  rw [Fintype.sum_option, distL2_apply_none, rawEstVal_none, sq, mul_zero, mul_zero, zero_add,
    vecL2NormSq_apply]
  refine Finset.sum_le_sum fun j _ ↦ ?_; rw [distL2_apply_some, rawEstVal_some]
  by_cases hxj : x j = 0
  · simp [hxj, sq_nonneg (v j)]
  · simp only [hxj, ↓reduceIte]; exact le_of_eq (by field_simp [hxj])

/-- **Lemma 5.3 (`clm:estimate`, expectation)**: $\mathbb{E}[\mathrm{Est}(x, v)] = \langle x, v
\rangle$. -/
theorem coordEstimator_expectation {n : ℕ} (x v : Fin n → ℝ) (hx : vecL2NormSq x ≤ 1) :
    ∑' r : ℝ, (coordEstimator x v hx r).toReal * r = dotProd x v :=
  (tsum_pmf_map_mul (distL2 x hx) (rawEstVal x v) id).trans (sum_distL2_rawEstVal x v hx)

/-- **Lemma 5.3 (`clm:estimate`, second moment)**:
$\mathbb{E}[\mathrm{Est}(x, v)^2] \le \|v\|_2^2 \le 1$. -/
theorem coordEstimator_secondMoment_le_one {n : ℕ} (x v : Fin n → ℝ)
    (hx : vecL2NormSq x ≤ 1) (hv : vecL2Norm v ≤ 1) :
    ∑' r : ℝ, (coordEstimator x v hx r).toReal * r ^ 2 ≤ 1 := by
  rw [coordEstimator, tsum_pmf_map_mul (distL2 x hx) (rawEstVal x v) (fun r ↦ r ^ 2)]
  have h := pow_le_pow_left₀ (vecL2Norm_nonneg v) hv 2
  rw [vecL2Norm_apply, Real.sq_sqrt (vecL2NormSq_nonneg v), one_pow] at h
  exact (sum_distL2_rawEstVal_sq_le x v hx).trans h

/-- Symmetric truncation $\mathrm{clip}(z, c) = \max(-c, \min(c, z))$. -/
def clipReal (c z : ℝ) : ℝ := max (-c) (min c z)
lemma clipReal_def (c z : ℝ) : clipReal c z = max (-c) (min c z) := by rfl
lemma abs_clipReal_le {c : ℝ} (_hc : 0 ≤ c) (z : ℝ) : |clipReal c z| ≤ c :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
lemma sq_clipReal_le_sq {c : ℝ} (_hc : 0 ≤ c) (z : ℝ) : (clipReal c z) ^ 2 ≤ z ^ 2 := by
  have habs : |clipReal c z| ≤ |z| := abs_le.mpr
    ⟨le_max_of_le_right (le_min (by linarith [abs_nonneg z]) (neg_abs_le z)),
     max_le (by linarith [abs_nonneg z]) (le_trans (min_le_right _ _) (le_abs_self z))⟩
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
lemma abs_clipReal_sub_le_sq_div {c : ℝ} (hc : 0 < c) (z : ℝ) :
    |clipReal c z - z| ≤ z ^ 2 / c := by
  dsimp [clipReal]; rcases lt_or_ge z (-c) with hz1 | hz1
  · rw [min_eq_right (by linarith), max_eq_left hz1.le, abs_of_nonneg (by linarith),
      le_div_iff₀ hc]; nlinarith
  · rcases le_or_gt z c with hz2 | hz2
    · rw [min_eq_right hz2, max_eq_right hz1, sub_self, abs_zero]
      exact div_nonneg (sq_nonneg z) hc.le
    · rw [min_eq_left hz2.le, max_eq_right (by linarith), abs_of_nonpos (by linarith),
        le_div_iff₀ hc]; nlinarith

/-- Clipped coordinate estimator value $\mathrm{clip}(\mathrm{Est}(x, v), c)$. -/
noncomputable def clippedEstVal {n : ℕ} (c : ℝ) (x v : Fin n → ℝ) (o : Option (Fin n)) : ℝ :=
  clipReal c (rawEstVal x v o)
@[simp] lemma clippedEstVal_none {n : ℕ} (c : ℝ) (x v : Fin n → ℝ) :
    clippedEstVal c x v none = clipReal c 0 := by rfl
@[simp] lemma clippedEstVal_some {n : ℕ} (c : ℝ) (x v : Fin n → ℝ) (j : Fin n) :
    clippedEstVal c x v (some j) = clipReal c (if x j = 0 then 0 else v j / x j) := by rfl
lemma abs_clippedEstVal_le {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (x v : Fin n → ℝ)
    (o : Option (Fin n)) : |clippedEstVal c x v o| ≤ c := abs_clipReal_le hc _

lemma sum_distL2_clippedEstVal_sq_le_one {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (x v : Fin n → ℝ) (hx : vecL2NormSq x ≤ 1) (hv : vecL2Norm v ≤ 1) :
    ∑ o : Option (Fin n), (distL2 x hx o).toReal * (clippedEstVal c x v o) ^ 2 ≤ 1 := by
  have h2 := coordEstimator_secondMoment_le_one x v hx hv
  rw [coordEstimator, tsum_pmf_map_mul (distL2 x hx) (rawEstVal x v) (fun r ↦ r ^ 2)] at h2
  exact (Finset.sum_le_sum fun o _ ↦
    mul_le_mul_of_nonneg_left (sq_clipReal_le_sq hc _) ENNReal.toReal_nonneg).trans h2

lemma abs_sum_distL2_clippedEstVal_sub_le {n : ℕ} {c : ℝ} (hc : 0 < c)
    (x v : Fin n → ℝ) (hx : vecL2NormSq x ≤ 1) (hv : vecL2Norm v ≤ 1) :
    |∑ o : Option (Fin n), (distL2 x hx o).toReal * clippedEstVal c x v o - dotProd x v| ≤
      1 / c := by
  rw [← sum_distL2_rawEstVal x v hx, ← Finset.sum_sub_distrib]
  have h2 := coordEstimator_secondMoment_le_one x v hx hv
  rw [coordEstimator, tsum_pmf_map_mul (distL2 x hx) (rawEstVal x v) (fun r ↦ r ^ 2)] at h2
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun o _ ↦ ?_).trans
    ((Finset.sum_div _ _ _).symm.trans_le (div_le_div_of_nonneg_right h2 hc.le)))
  rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, ← mul_div_assoc']
  exact mul_le_mul_of_nonneg_left (abs_clipReal_sub_le_sq_div hc _) ENNReal.toReal_nonneg
end CoordinateEstimator

/-! ### Section 3: Dynamic Binary Sum-Tree Sampler -/
section SumTreeSection

/-- Binary tree storing nonnegative weights at leaves and subtree sums at internal nodes. -/
inductive SumTree : Type
  | leaf (w : ℝ≥0) : SumTree
  | node (total : ℝ≥0) (leftSize : ℕ) (left right : SumTree) : SumTree

namespace SumTree
/-- Number of leaves stored in a `SumTree`. -/
def size : SumTree → ℕ | leaf _ => 1 | node _ _ l r => l.size + r.size
lemma size_pos : ∀ t : SumTree, 1 ≤ t.size
  | leaf _ => le_rfl
  | node _ _ l r => by simp only [size]; have := l.size_pos; have := r.size_pos; omega
/-- Total weight cached at the root of a `SumTree`. -/
def totalWeight : SumTree → ℝ≥0 | leaf w => w | node total _ _ _ => total
/-- Leaf weight at 0-based index `i`, returning `0` out of bounds. -/
def weight : SumTree → ℕ → ℝ≥0
  | leaf w, i => if i = 0 then w else 0
  | node _ ls l r, i => if i < ls then l.weight i else r.weight (i - ls)
/-- Height of a `SumTree` (0 for a leaf). -/
def height : SumTree → ℕ | leaf _ => 0 | node _ _ l r => max l.height r.height + 1
/-- Well-formedness invariant asserting cached subtree sums and left-subtree sizes match. -/
def WellFormed : SumTree → Prop
  | leaf _ => True
  | node total ls l r => total = l.totalWeight + r.totalWeight ∧ ls = l.size ∧
      l.WellFormed ∧ r.WellFormed

lemma sum_weight_eq_totalWeight :
    ∀ {t : SumTree}, t.WellFormed → ∑ i ∈ Finset.range t.size, t.weight i = t.totalWeight
  | leaf w, _ => by simp [size, weight, totalWeight]
  | node total ls l r, ⟨htot, hls, hl, hr⟩ => by
    simp only [size, totalWeight, weight]
    rw [Finset.sum_range_add, Finset.sum_congr rfl (fun i hi ↦ ite_eq_left_iff.mpr fun h ↦
        absurd (hls ▸ Finset.mem_range.mp hi) h),
      Finset.sum_congr rfl (fun i _ ↦ (ite_eq_right_iff.mpr fun h ↦ by omega).trans
        (by rw [show l.size + i - ls = i by omega])),
      sum_weight_eq_totalWeight hl, sum_weight_eq_totalWeight hr, htot]

/-- Bottom-up balanced initialization of a `SumTree` on `v : Fin n → ℝ≥0`. -/
def init : (n : ℕ) → (Fin n → ℝ≥0) → SumTree
  | 0, _ => leaf 0
  | 1, v => leaf (v ⟨0, by omega⟩)
  | n + 2, v =>
    let m := n + 2; let mid := m / 2
    let l := init mid (fun i ↦ v ⟨i.1, by omega⟩)
    let r := init (m - mid) (fun i ↦ v ⟨mid + i.1, by omega⟩)
    node (l.totalWeight + r.totalWeight) mid l r
/-- Operation count for `SumTree.init` on `n` elements. -/
def initOps : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => initOps ((n + 2) / 2) + initOps ((n + 2) - (n + 2) / 2) + 2

lemma initOps_le (n : ℕ) : initOps n ≤ 4 * n := by
  by_cases hn0 : n = 0
  · subst hn0; simp [initOps]
  · have haux : ∀ m : ℕ, 1 ≤ m → initOps m ≤ 4 * m - 2 := fun m ↦ by
      induction m using Nat.strong_induction_on with
      | ind m ih => match m with
        | 0 => intro hm; omega
        | 1 => intro _; simp [initOps]
        | k + 2 =>
          intro _; have := ih ((k + 2) / 2) (Nat.div_lt_self (by omega) (by omega)) (by omega)
          have := ih ((k + 2) - (k + 2) / 2) (by omega) (by omega); rw [initOps]; omega
    have := haux n (Nat.one_le_iff_ne_zero.mpr hn0); omega

lemma init_size : ∀ {n : ℕ} (_ : 1 ≤ n) (v : Fin n → ℝ≥0), (init n v).size = n
  | 0, hn, _ => by omega | 1, _, _ => by simp [init, size]
  | _ + 2, _, _ => by
    rw [init]; simp only [size]; rw [init_size (by omega), init_size (by omega)]; omega
lemma init_wellFormed : ∀ (n : ℕ) (v : Fin n → ℝ≥0), (init n v).WellFormed
  | 0, _ | 1, _ => by rw [init]; trivial
  | _ + 2, _ => by
    rw [init]
    exact ⟨rfl, (init_size (by omega) _).symm, init_wellFormed _ _, init_wellFormed _ _⟩
lemma init_weight : ∀ {n : ℕ} (v : Fin n → ℝ≥0) (i : Fin n), (init n v).weight i.1 = v i
  | 0, _, i => Fin.elim0 i | 1, v, i => by fin_cases i; simp [init, weight]
  | n + 2, v, i => by
    let m := n + 2; let mid := m / 2; rw [init]; simp only [weight]; split_ifs with hi
    · rw [init_weight (fun k : Fin mid ↦ v ⟨k.1, by omega⟩) ⟨i.1, hi⟩]
    · rw [init_weight (fun k : Fin (m - mid) ↦ v ⟨mid + k.1, by omega⟩) ⟨i.1 - mid, by omega⟩]
      congr 1; ext; dsimp [mid]; omega
private lemma init_height_le_of_le_two_pow :
    ∀ {h n : ℕ}, 1 ≤ n → n ≤ 2 ^ h → ∀ v : Fin n → ℝ≥0, (init n v).height ≤ h
  | 0, 1, _, _, _ | _ + 1, 1, _, _, _ => by simp [init, height]
  | 0, _ + 2, _, hn2, _ => by simp at hn2
  | h + 1, k + 2, _, hn2, v => by
    have hp : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
    rw [init]; simp only [height]
    have h1 := init_height_le_of_le_two_pow (h := h) (n := (k + 2) / 2)
      (by omega) (by omega) (fun i ↦ v ⟨i.1, by omega⟩)
    have h2 := init_height_le_of_le_two_pow (h := h) (n := (k + 2) - (k + 2) / 2)
      (by omega) (by omega) (fun i ↦ v ⟨(k + 2) / 2 + i.1, by omega⟩)
    omega
lemma init_height_le (n : ℕ) (v : Fin n → ℝ≥0) : (init n v).height ≤ Nat.log2 n + 1 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [init, height]
  · exact init_height_le_of_le_two_pow (Nat.one_le_iff_ne_zero.mpr hn0) Nat.lt_log2_self.le v

/-- Pointwise multiplicative update of leaf `i` by factor `τ` along a single root-to-leaf path. -/
def mult : SumTree → ℕ → ℝ≥0 → SumTree
  | leaf w, i, τ => if i = 0 then leaf (τ * w) else leaf w
  | node _ ls l r, i, τ =>
    if i < ls then let l' := l.mult i τ; node (l'.totalWeight + r.totalWeight) ls l' r
    else let r' := r.mult (i - ls) τ; node (l.totalWeight + r'.totalWeight) ls l r'
/-- Operation count for `SumTree.mult` along one root-to-leaf path. -/
def multOps : SumTree → ℕ → ℕ
  | leaf _, _ => 1
  | node _ ls l r, i => if i < ls then l.multOps i + 2 else r.multOps (i - ls) + 2
lemma mult_size : ∀ (t : SumTree) (i : ℕ) (τ : ℝ≥0), (t.mult i τ).size = t.size
  | leaf _, _, _ => by dsimp [mult]; split_ifs <;> rfl
  | node _ _ _ _, _, _ => by dsimp [mult, size]; split_ifs <;> simp [size, mult_size]
lemma mult_height : ∀ (t : SumTree) (i : ℕ) (τ : ℝ≥0), (t.mult i τ).height = t.height
  | leaf _, _, _ => by dsimp [mult]; split_ifs <;> rfl
  | node _ _ _ _, _, _ => by dsimp [mult, height]; split_ifs <;> simp [height, mult_height]
lemma mult_wellFormed :
    ∀ {t : SumTree}, t.WellFormed → ∀ (i : ℕ) (τ : ℝ≥0), (t.mult i τ).WellFormed
  | leaf _, _, _, _ => by dsimp [mult]; split_ifs <;> trivial
  | node _ ls l r, ⟨_, hls, hl, hr⟩, i, τ => by
    dsimp [mult]; split_ifs
    · exact ⟨rfl, hls.trans (mult_size l i τ).symm, mult_wellFormed hl i τ, hr⟩
    · exact ⟨rfl, hls, hl, mult_wellFormed hr (i - ls) τ⟩
lemma multOps_le : ∀ (t : SumTree) (i : ℕ), t.multOps i ≤ 4 * (t.height + 1)
  | leaf _, _ => by simp [multOps, height]
  | node _ ls l r, i => by
    dsimp [multOps, height]; split_ifs
    · have := l.multOps_le i; have := le_max_left l.height r.height; omega
    · have := r.multOps_le (i - ls); have := le_max_right l.height r.height; omega
lemma mult_weight : ∀ (t : SumTree) (i j : ℕ) (τ : ℝ≥0),
    (t.mult i τ).weight j = if j = i then τ * t.weight i else t.weight j
  | leaf w, i, j, τ => by
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
      simp [mult, weight, hi, hj, show j = i ↔ i = j from eq_comm, Ne.symm]
  | node _ ls l r, i, j, τ => by
    by_cases hi : i < ls <;> by_cases hj : j < ls
    · simp [mult, weight, hi, hj, mult_weight l i j τ]
    · simp [mult, weight, hi, hj, show j ≠ i by omega]
    · simp [mult, weight, hi, hj, show j ≠ i by omega]
    · simp [mult, weight, hi, hj, show j - ls = i - ls ↔ j = i by omega,
        mult_weight r (i - ls) (j - ls) τ]

/-- Biased coin flip returning `true` with probability `p ≤ 1`. -/
noncomputable def coinFlip (p : ℝ≥0) (hp : p ≤ 1) : RandAlg Bool where
  dist := PMF.ofFintype (fun b : Bool ↦ if b then (p : ℝ≥0∞) else 1 - (p : ℝ≥0∞)) (by
    rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]
    exact add_tsub_cancel_of_le (ENNReal.coe_le_one_iff.mpr hp))
  maxOps := 2
@[simp] private lemma coinFlip_dist_true (p : ℝ≥0) (hp : p ≤ 1) :
    (coinFlip p hp).dist true = (p : ℝ≥0∞) := by simp [coinFlip]
@[simp] private lemma coinFlip_dist_false (p : ℝ≥0) (hp : p ≤ 1) :
    (coinFlip p hp).dist false = 1 - (p : ℝ≥0∞) := by simp [coinFlip]

/-- Top-down exact sampling from a `SumTree` in $O(\mathrm{height})$ operations. -/
noncomputable def sample : SumTree → RandAlg ℕ
  | leaf _ => RandAlg.pure 0
  | node total ls l r =>
    if total = 0 then RandAlg.pure 0
    else (coinFlip (min 1 (l.totalWeight / total)) (min_le_left _ _)).bind fun b ↦
      if b then l.sample else r.sample.map (· + ls) 1

lemma sample_maxOps_le : ∀ t : SumTree, t.sample.maxOps ≤ 4 * (t.height + 1)
  | leaf _ => by simp [sample, height]
  | node _ _ l r => by
    rw [sample, height]; split_ifs; · simp
    · refine (RandAlg.bind_maxOps_le _ _ (4 * (max l.height r.height + 1) + 1)
          fun b _ ↦ ?_).trans (by simp only [coinFlip]; omega)
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, RandAlg.map_maxOps]
      · exact Nat.add_le_add_right (r.sample_maxOps_le.trans
          (Nat.mul_le_mul_left 4 (Nat.succ_le_succ (le_max_right _ _)))) 1
      · exact (l.sample_maxOps_le.trans
          (Nat.mul_le_mul_left 4 (Nat.succ_le_succ (le_max_left _ _)))).trans (Nat.le_succ _)

lemma sample_support_finite : ∀ t : SumTree, t.sample.dist.support.Finite
  | leaf _ => by rw [sample, RandAlg.pure_dist, PMF.support_pure]; exact Set.finite_singleton 0
  | node _ _ l r => by
    rw [sample]; split_ifs
    · rw [RandAlg.pure_dist, PMF.support_pure]; exact Set.finite_singleton 0
    · rw [RandAlg.bind_dist, PMF.support_bind]; refine (Set.toFinite _).biUnion fun b _ ↦ ?_
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, RandAlg.map_dist, PMF.support_map]
      · exact (sample_support_finite r).image _
      · exact sample_support_finite l

lemma sample_dist_eq_zero_of_ge :
    ∀ {t : SumTree}, t.WellFormed → ∀ {i : ℕ}, t.size ≤ i → t.sample.dist i = 0
  | leaf _, _, i, hi => by simp only [size] at hi; simp [sample, show i ≠ 0 by omega]
  | node _ ls l r, ⟨_, hls, hl, hr⟩, i, hi => by
    simp only [size] at hi; rw [sample]; split_ifs
    · simp only [RandAlg.pure_dist, PMF.pure_apply]
      have := l.size_pos; have := r.size_pos; simp [show i ≠ 0 by omega]
    · rw [RandAlg.bind_dist, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, RandAlg.map_dist]
      have h1 : l.sample.dist i = 0 := sample_dist_eq_zero_of_ge hl (by omega)
      have h2 : r.sample.dist.map (· + ls) i = 0 := by
        rw [PMF.map_apply]; refine (tsum_congr fun k ↦ ?_).trans tsum_zero
        split_ifs with hk
        · exact sample_dist_eq_zero_of_ge hr (by omega)
        · rfl
      simp [h1, h2]

private lemma weight_eq_zero_of_totalWeight_eq_zero {t : SumTree} (hwf : t.WellFormed)
    (h0 : t.totalWeight = 0) {i : ℕ} (hi : i < t.size) : t.weight i = 0 := by
  have hsum := sum_weight_eq_totalWeight hwf; rw [h0] at hsum
  exact le_antisymm
    (hsum ▸ Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_range.mpr hi)) zero_le

/-- **Lemma 5.4 (`lem:eff-sample`, exact sampling distribution)**: For any well-formed `SumTree`
with positive total weight, `t.sample` outputs index `i < t.size` with probability
`t.weight i / t.totalWeight`. -/
theorem sample_dist_toReal :
    ∀ {t : SumTree}, t.WellFormed → 0 < t.totalWeight → ∀ {i : ℕ}, i < t.size →
      (t.sample.dist i).toReal = (t.weight i : ℝ) / (t.totalWeight : ℝ)
  | leaf w, _, hw, i, hi => by
    simp only [size, totalWeight] at hi hw; obtain rfl : i = 0 := by omega
    simp [sample, weight, totalWeight, div_self (NNReal.coe_ne_zero.mpr hw.ne')]
  | node total ls l r, ⟨htot, hls, hl, hr⟩, hpos, i, hi => by
    simp only [totalWeight, size] at hpos hi
    have htot_r : (0 : ℝ) < (total : ℝ) := NNReal.coe_pos.mpr hpos
    have hle1 : l.totalWeight / total ≤ 1 := by
      rw [← NNReal.coe_le_coe, NNReal.coe_div, NNReal.coe_one, div_le_one htot_r, htot,
        NNReal.coe_add]; linarith [NNReal.coe_nonneg r.totalWeight]
    set p : ℝ≥0 := min 1 (l.totalWeight / total)
    have hp_eq : p = l.totalWeight / total := min_eq_right hle1
    have hdist : (node total ls l r).sample.dist i =
        (p : ℝ≥0∞) * l.sample.dist i + (1 - (p : ℝ≥0∞)) * r.sample.dist.map (· + ls) i := by
      rw [sample, ite_eq_right_iff.mpr (fun h ↦ absurd h hpos.ne'), RandAlg.bind_dist,
        PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
      simp [coinFlip_dist_true, coinFlip_dist_false, p]
    rw [hdist]; by_cases hilt : i < ls
    · rw [show r.sample.dist.map (· + ls) i = 0 by
          rw [PMF.map_apply]; refine (tsum_congr fun k ↦ ?_).trans tsum_zero
          simp only [ite_eq_right_iff]; intro h; omega,
        mul_zero, add_zero, ENNReal.toReal_mul, ENNReal.coe_toReal]
      simp only [weight, hilt, ↓reduceIte, totalWeight]
      rcases eq_or_ne l.totalWeight 0 with hl0 | hl_ne
      · simp [hp_eq, hl0, weight_eq_zero_of_totalWeight_eq_zero hl hl0 (hls ▸ hilt)]
      · rw [sample_dist_toReal hl (pos_iff_ne_zero.mpr hl_ne) (hls ▸ hilt), hp_eq, NNReal.coe_div]
        field_simp [NNReal.coe_ne_zero.mpr hl_ne, htot_r.ne']
    · have h1m : (1 - (p : ℝ≥0∞)).toReal = (r.totalWeight : ℝ) / (total : ℝ) := by
        rw [ENNReal.toReal_sub_of_le (ENNReal.coe_le_one_iff.mpr (min_le_left _ _))
          ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.coe_toReal]; change 1 - (p : ℝ) = _
        have : (total : ℝ) = (l.totalWeight : ℝ) + (r.totalWeight : ℝ) := by
          rw [htot, NNReal.coe_add]
        rw [hp_eq, NNReal.coe_div]; field_simp [htot_r.ne']; linarith
      rw [sample_dist_eq_zero_of_ge hl (by omega), mul_zero, zero_add,
        show r.sample.dist.map (· + ls) i = r.sample.dist (i - ls) by
          rw [PMF.map_apply, tsum_eq_single (i - ls)]
          · simp [show i - ls + ls = i by omega]
          · intro k hne; simp only [ite_eq_right_iff]; intro hk; exact absurd (by omega) hne,
        ENNReal.toReal_mul, h1m]
      have hir : i - ls < r.size := by omega
      change ((r.totalWeight : ℝ) / (total : ℝ)) * (r.sample.dist (i - ls)).toReal =
        ((if i < ls then l.weight i else r.weight (i - ls) : ℝ≥0) : ℝ) / (total : ℝ)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hilt)]
      rcases eq_or_ne r.totalWeight 0 with hr0 | hr_ne
      · rw [hr0, weight_eq_zero_of_totalWeight_eq_zero hr hr0 hir]; simp
      · rw [sample_dist_toReal hr (pos_iff_ne_zero.mpr hr_ne) hir]
        field_simp [NNReal.coe_ne_zero.mpr hr_ne, htot_r.ne']
end SumTree
end SumTreeSection

/-! ### Section 4: Finite-Support Expectation and Sequential Supermartingale Bound -/
section SupermartingaleConcentration

/-- Expectation of `f : α → ℝ` under a finitely supported `p : PMF α`. -/
noncomputable def pmfExpect {α : Type*} (p : PMF α) (hp : p.support.Finite) (f : α → ℝ) : ℝ :=
  ∑ x ∈ hp.toFinset, (p x).toReal * f x

private lemma pmf_zero_of_notMem {α : Type*} (p : PMF α) (hp : p.support.Finite)
    {x : α} (hx : x ∉ hp.toFinset) : p x = 0 := by
  by_contra h; exact hx (hp.mem_toFinset.mpr ((PMF.mem_support_iff p x).mpr h))

/-- Re-index `pmfExpect` over any finite superset of the support. -/
lemma pmfExpect_eq_of_subset {α : Type*} (p : PMF α) (hp : p.support.Finite)
    {S : Finset α} (hS : p.support ⊆ (S : Set α)) (f : α → ℝ) :
    pmfExpect p hp f = ∑ x ∈ S, (p x).toReal * f x :=
  Finset.sum_subset (fun _ hx ↦ hS (hp.mem_toFinset.mp hx))
    fun _ _ hx ↦ by simp [pmf_zero_of_notMem p hp hx]

/-- Expectation of `f` under `p.map g`. -/
lemma pmfExpect_map {α β : Type*} (p : PMF α) (hp : p.support.Finite) (g : α → β)
    (f : β → ℝ) :
    pmfExpect (p.map g) (PMF.support_map g p ▸ hp.image g) f =
      pmfExpect p hp (fun x ↦ f (g x)) := by
  classical
  rw [pmfExpect_eq_of_subset _ _ (S := hp.toFinset.image g) (by
    rw [PMF.support_map]; rintro _ ⟨x, hx, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, hp.mem_toFinset.mpr hx, rfl⟩))]
  have h1 : ∀ y ∈ hp.toFinset.image g, (p.map g y).toReal * f y =
      ∑ x ∈ hp.toFinset, if y = g x then (p x).toReal * f (g x) else 0 := fun y _ ↦ by
    rw [PMF.map_apply, tsum_eq_sum (s := hp.toFinset)
        (fun x hx ↦ by simp [pmf_zero_of_notMem p hp hx]),
      ENNReal.toReal_sum (fun x _ ↦ by by_cases h : y = g x <;> simp [h, PMF.apply_ne_top p x]),
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ ↦
      if h : y = g x then by subst h; simp else by simp [h]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]; refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.sum_eq_single (g x) (fun _ _ hy ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hy)
    (fun hnot ↦ absurd (Finset.mem_image_of_mem g hx) hnot)]; simp

/-- Tower property for `pmfExpect` under `p.bind q`. -/
lemma pmfExpect_bind {α β : Type*} (p : PMF α) (hp : p.support.Finite)
    (q : α → PMF β) (hq : ∀ x, (q x).support.Finite) (f : β → ℝ) :
    pmfExpect (p.bind q) (PMF.support_bind p q ▸ hp.biUnion (fun x _ ↦ hq x)) f =
      pmfExpect p hp (fun x ↦ pmfExpect (q x) (hq x) f) := by
  classical
  let S : Finset β := hp.toFinset.biUnion fun x ↦ (hq x).toFinset
  rw [pmfExpect_eq_of_subset _ _ (S := S) (by
    intro y hy; rw [PMF.mem_support_bind_iff] at hy; rcases hy with ⟨x, hxp, hyq⟩
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨x, hp.mem_toFinset.mpr hxp, (hq x).mem_toFinset.mpr hyq⟩))]
  have h1 : ∀ y ∈ S, (p.bind q y).toReal * f y =
      ∑ x ∈ hp.toFinset, (p x).toReal * ((q x y).toReal * f y) := fun y _ ↦ by
    rw [PMF.bind_apply, tsum_eq_sum (s := hp.toFinset)
        (fun x hx ↦ by simp [pmf_zero_of_notMem p hp hx]),
      ENNReal.toReal_sum (fun x _ ↦
        ENNReal.mul_ne_top (PMF.apply_ne_top p x) (PMF.apply_ne_top (q x) y)), Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [ENNReal.toReal_mul, mul_assoc]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]; refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [← Finset.mul_sum]; congr 1
  exact (pmfExpect_eq_of_subset (q x) (hq x) (fun y hy ↦
    Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨x, hx, (hq x).mem_toFinset.mpr hy⟩)) f).symm

private lemma prob_ge_le_exp_mul_pmfExpect {α : Type*} (a : RandAlg α)
    (ha : a.dist.support.Finite) (f : α → ℝ) {lam : ℝ} (hlam : 0 < lam) (B : ℝ) :
    a.prob (fun x ↦ B ≤ f x) ≤
      Real.exp (-lam * B) * pmfExpect a.dist ha (fun x ↦ Real.exp (lam * f x)) := by
  classical
  rw [RandAlg.prob_def, PMF.toOuterMeasure_apply, tsum_eq_sum (s := ha.toFinset)
      (fun x hx ↦ by simp [pmf_zero_of_notMem a.dist ha hx]),
    ENNReal.toReal_sum (fun x _ ↦ by
      by_cases h : B ≤ f x
      · rw [Set.indicator_of_mem h]; exact PMF.apply_ne_top a.dist x
      · rw [Set.indicator_of_notMem h]; exact ENNReal.zero_ne_top),
    pmfExpect, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_; by_cases h : B ≤ f x
  · rw [Set.indicator_of_mem h]
    exact (le_mul_of_one_le_right ENNReal.toReal_nonneg
      (Real.one_le_exp (mul_nonneg hlam.le (sub_nonneg.mpr h)))).trans_eq
      (by rw [mul_sub, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]; ring)
  · rw [Set.indicator_of_notMem h, ENNReal.toReal_zero]; positivity

/-- Sequential execution of `k` Markovian randomized steps accumulating a scalar payoff/error. -/
noncomputable def runSteps {σ : Type*} (step : σ → RandAlg (σ × ℝ)) : ℕ → σ → RandAlg (σ × ℝ)
  | 0, s => RandAlg.pure (s, 0)
  | k + 1, s => (step s).bind fun p ↦ (runSteps step k p.1).map (fun q ↦ (q.1, p.2 + q.2)) 0
@[simp] lemma runSteps_zero {σ : Type*} (step : σ → RandAlg (σ × ℝ)) (s : σ) :
    runSteps step 0 s = RandAlg.pure (s, 0) := by rfl
@[simp] lemma runSteps_succ {σ : Type*} (step : σ → RandAlg (σ × ℝ)) (k : ℕ) (s : σ) :
    runSteps step (k + 1) s =
      (step s).bind fun p ↦ (runSteps step k p.1).map (fun q ↦ (q.1, p.2 + q.2)) 0 := by rfl

private lemma runSteps_support_finite {σ : Type*} (step : σ → RandAlg (σ × ℝ))
    (hfin : ∀ s, (step s).dist.support.Finite) :
    ∀ (k : ℕ) (s : σ), (runSteps step k s).dist.support.Finite
  | 0, _ => by rw [runSteps, RandAlg.pure_dist, PMF.support_pure]; exact Set.finite_singleton _
  | k + 1, s => by
    rw [runSteps, RandAlg.bind_dist, PMF.support_bind]
    exact (hfin s).biUnion fun p _ ↦
      PMF.support_map _ _ ▸ (runSteps_support_finite step hfin k p.1).image _

private lemma pmfExpect_runSteps_exp_le {σ : Type*} (step : σ → RandAlg (σ × ℝ))
    (hfin : ∀ s, (step s).dist.support.Finite) (Inv : σ → Prop) {lam μ : ℝ}
    (hsupp : ∀ s, Inv s → ∀ p ∈ (step s).dist.support, Inv p.1)
    (hmgf :
      ∀ s, Inv s → pmfExpect (step s).dist (hfin s) (fun p ↦ Real.exp (lam * p.2)) ≤ Real.exp μ) :
    ∀ (k : ℕ) (s : σ), Inv s →
      pmfExpect (runSteps step k s).dist (runSteps_support_finite step hfin k s)
          (fun q ↦ Real.exp (lam * q.2)) ≤ Real.exp ((k : ℝ) * μ)
  | 0, s, _ => by
    simp only [runSteps, RandAlg.pure_dist]
    rw [pmfExpect_eq_of_subset _ _ (S := {(s, 0)}) (by simp [PMF.support_pure])]; simp
  | k + 1, s, hs => by
    simp only [runSteps, RandAlg.bind_dist, RandAlg.map_dist]
    rw [pmfExpect_bind (step s).dist (hfin s) _
      (fun p ↦ PMF.support_map _ _ ▸ (runSteps_support_finite step hfin k p.1).image _)]
    have hsum : pmfExpect (step s).dist (hfin s) (fun p ↦ pmfExpect
          ((runSteps step k p.1).dist.map (fun q ↦ (q.1, p.2 + q.2)))
          (PMF.support_map _ _ ▸ (runSteps_support_finite step hfin k p.1).image _)
          (fun q ↦ Real.exp (lam * q.2))) ≤
        pmfExpect (step s).dist (hfin s) (fun p ↦ Real.exp (lam * p.2)) *
          Real.exp ((k : ℝ) * μ) := by
      change ∑ p ∈ (hfin s).toFinset, ((step s).dist p).toReal * _ ≤
        (∑ p ∈ (hfin s).toFinset, ((step s).dist p).toReal * Real.exp (lam * p.2)) * _
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun p hp ↦ ?_
      rw [pmfExpect_map (runSteps step k p.1).dist (runSteps_support_finite step hfin k p.1) _ _,
        show pmfExpect (runSteps step k p.1).dist (runSteps_support_finite step hfin k p.1)
            (fun q ↦ Real.exp (lam * (p.2 + q.2))) = Real.exp (lam * p.2) *
            pmfExpect (runSteps step k p.1).dist (runSteps_support_finite step hfin k p.1)
              (fun q ↦ Real.exp (lam * q.2)) by
          simp only [pmfExpect, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_add, Real.exp_add]; ring, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (pmfExpect_runSteps_exp_le step hfin Inv hsupp hmgf k p.1
        (hsupp s hs p ((hfin s).mem_toFinset.mp hp)))
        (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
    exact hsum.trans ((mul_le_mul_of_nonneg_right (hmgf s hs) (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add, Nat.cast_add, Nat.cast_one]; congr 1; ring))

/-- Supermartingale Chernoff tail bound for `runSteps`. -/
theorem prob_runSteps_ge_le {σ : Type*} (step : σ → RandAlg (σ × ℝ))
    (hfin : ∀ s, (step s).dist.support.Finite) (Inv : σ → Prop) {lam μ : ℝ} (hlam : 0 < lam)
    (hsupp : ∀ s, Inv s → ∀ p ∈ (step s).dist.support, Inv p.1)
    (hmgf :
      ∀ s, Inv s → pmfExpect (step s).dist (hfin s) (fun p ↦ Real.exp (lam * p.2)) ≤ Real.exp μ)
    (k : ℕ) (s : σ) (hs : Inv s) (B : ℝ) :
    (runSteps step k s).prob (fun q ↦ B ≤ q.2) ≤ Real.exp (-lam * B + (k : ℝ) * μ) :=
  (prob_ge_le_exp_mul_pmfExpect _ _ _ hlam B).trans
    ((mul_le_mul_of_nonneg_left (pmfExpect_runSteps_exp_le step hfin Inv hsupp hmgf k s hs)
      (Real.exp_pos _).le).trans_eq (Real.exp_add _ _).symm)

/-- Quadratic MGF bound for a bounded variable with nonpositive mean. -/
lemma mgf_le_exp_of_bounds {α : Type*} (S : Finset α) (w X : α → ℝ)
    (hw0 : ∀ a ∈ S, 0 ≤ w a) (hw1 : ∑ a ∈ S, w a = 1) {lam V : ℝ} (hlam : 0 < lam)
    (hub : ∀ a ∈ S, lam * X a ≤ 1 / 2) (hmean : ∑ a ∈ S, w a * X a ≤ 0)
    (hvar : ∑ a ∈ S, w a * (X a) ^ 2 ≤ V) :
    ∑ a ∈ S, w a * Real.exp (lam * X a) ≤ Real.exp (lam ^ 2 * V) := by
  have h1 : ∑ a ∈ S, w a * Real.exp (lam * X a) ≤
      ∑ a ∈ S, w a * (1 + lam * X a + lam ^ 2 * (X a) ^ 2) :=
    Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left (by
      have hexp := Real.exp_le_one_add_add_sq_div_of_le (hub a ha) (by norm_num) (by norm_num)
      have hrew : (lam * X a) ^ 2 / (2 * (1 - 1 / 2 / 3)) = (3 / 5 : ℝ) * (lam ^ 2 * (X a) ^ 2) :=
        by ring
      have : 0 ≤ lam ^ 2 * (X a) ^ 2 := by positivity
      linarith) (hw0 a ha)
  have h2 : ∑ a ∈ S, w a * (1 + lam * X a + lam ^ 2 * (X a) ^ 2) =
      (∑ a ∈ S, w a) + lam * (∑ a ∈ S, w a * X a) + lam ^ 2 * (∑ a ∈ S, w a * (X a) ^ 2) := by
    simp only [mul_add, mul_one, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; · congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h3 := mul_le_mul_of_nonneg_left hvar (sq_nonneg lam)
  have h4 := mul_nonpos_of_nonneg_of_nonpos hlam.le hmean
  linarith [Real.add_one_le_exp (lam ^ 2 * V)]
end SupermartingaleConcentration

attribute [nolint defsWithUnderscore] lraProj lraStep lraStepOps lraIter rawEstVal
attribute [nolint defsWithUnderscore] clipReal clippedEstVal coordEstimator distL2Weight
attribute [nolint defsWithUnderscore] distL2 SumTree.height SumTree.size SumTree.totalWeight
attribute [nolint defsWithUnderscore] SumTree.weight SumTree.WellFormed SumTree.init
attribute [nolint defsWithUnderscore] SumTree.initOps SumTree.mult SumTree.multOps SumTree.coinFlip
attribute [nolint defsWithUnderscore] SumTree.sample pmfExpect runSteps

end Papers.arxiv_2206_04549
