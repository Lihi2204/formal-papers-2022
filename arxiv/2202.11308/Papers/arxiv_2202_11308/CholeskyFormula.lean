module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian-Guo Liu, Zibu Liu, "Convergence of
   Oja's online principal component flow", arXiv:2202.11308, https://arxiv.org/abs/2202.11308.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2202_11308.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Cholesky Representation Formula for Oja's Flow

Formalization of Section 5.2.1 and Appendix 6.2.3 (Lemma 5.1, ) of
Jian-Guo Liu and Zibu Liu, *Convergence of Oja's online principal component flow*
(`arXiv:2202.11308`), proving `Q(t) = exp(t A) Q₀ G(t)` with upper-triangular `G(t)` satisfying
`G(t) G(t)ᵀ = Q₀ᵀ exp(-2 t A) Q₀`.

## Source correspondence

- Section 5.2.1 & Lemma 5.1 (, `\eqref{def:f}`,
  `\eqref{eq:Giteration}`, `\eqref{eq:reprformula}`, `\eqref{eq:representation}`,
  `\eqref{eq:G}`): `ojaColumnNormFactor`, `ojaFactorG`,
  `col_exp_neg_smul_mul_eq_sum_ojaFactorG`, `ojaFactorG_representation`,
  `ojaFactorG_mul_transpose`, `ojaFactorG_inv_transpose_mul_inv`,
  `eq_of_isUpperTriangular_mul_transpose_self_eq`, `eq_ojaFactorG_of_mul_transpose_eq`,
  `ojaFactorG_zero_zero_eq`, `col_zero_eq_smul_exp_mulVec`.

## Formalization Notes

- `\eqref{eq:Giteration}` (line 1361) prints `g_{j,l}(s)` instead of `g_{l,j}(s)` (`l ≤ j < k`);
  `ojaFactorG` uses the true upper-triangular `g_{l,j}(s)`.
-/

public section

noncomputable section

open Matrix Filter Topology
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace BigOperators NNReal

namespace Papers.arxiv_2202_11308

section CholeskyRepresentation

variable {n : ℕ}

/-- Integrating factor `f_k(t) = exp(∫ s in 0..t, q_k(s) · A q_k(s))` from `\eqref{def:f}`. -/
def ojaColumnNormFactor (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : ℝ → Matrix (Fin n) (Fin n) ℝ) (k : Fin n) (t : ℝ) : ℝ :=
  Real.exp (∫ s in (0 : ℝ)..t, (Q s).col k ⬝ᵥ (A *ᵥ (Q s).col k))
theorem ojaColumnNormFactor_def (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : ℝ → Matrix (Fin n) (Fin n) ℝ) (k : Fin n) (t : ℝ) :
    ojaColumnNormFactor A Q k t =
      Real.exp (∫ s in (0 : ℝ)..t, (Q s).col k ⬝ᵥ (A *ᵥ (Q s).col k)) := by rfl
@[simp] theorem ojaColumnNormFactor_zero (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : ℝ → Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    ojaColumnNormFactor A Q k 0 = 1 := by simp [ojaColumnNormFactor_def]
theorem ojaColumnNormFactor_pos (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : ℝ → Matrix (Fin n) (Fin n) ℝ) (k : Fin n) (t : ℝ) :
    0 < ojaColumnNormFactor A Q k t := Real.exp_pos _
theorem ojaColumnNormFactor_ne_zero (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : ℝ → Matrix (Fin n) (Fin n) ℝ) (k : Fin n) (t : ℝ) :
    ojaColumnNormFactor A Q k t ≠ 0 := (ojaColumnNormFactor_pos A Q k t).ne'

private lemma continuousOn_sum_finset {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {s : Set α} (S : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ S, ContinuousOn (f i) s) : ContinuousOn (fun x ↦ ∑ i ∈ S, f i x) s :=
  (Finset.sum_induction f (fun g ↦ ContinuousOn g s) (fun _ _ ha hb ↦ ha.add hb)
    continuousOn_const hf).congr fun x _ ↦ (Finset.sum_apply x S f).symm
private lemma continuousOn_rayleigh_col (A : Matrix (Fin n) (Fin n) ℝ)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} {s : Set ℝ} (hQ : ContinuousOn Q s) (j k : Fin n) :
    ContinuousOn (fun t ↦ (Q t).col j ⬝ᵥ (A *ᵥ (Q t).col k)) s := by
  have hE (r c : Fin n) := (continuous_matrixEntry r c).comp_continuousOn hQ
  simp only [dotProduct, Matrix.mulVec, Matrix.col_apply]
  exact continuousOn_sum_finset Finset.univ fun i _ ↦ (hE i j).mul
    (continuousOn_sum_finset Finset.univ fun m _ ↦ continuousOn_const.mul (hE m k))
private def nonnegExt (f : ℝ → ℝ) (t : ℝ) : ℝ := if 0 ≤ t then f t else f 0
private lemma continuous_nonnegExt {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) :
    Continuous (nonnegExt f) :=
  continuous_if_le continuous_const continuous_id hf continuousOn_const fun _ ht ↦ by rw [ht]
private lemma intervalIntegral_nonnegExt {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, f s = ∫ s in (0 : ℝ)..t, nonnegExt f s := by
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    fun _ hs ↦ (ite_eq_left_iff.mpr fun h ↦ absurd hs.1.le h).symm

/-- Continuity of `ojaColumnNormFactor A Q k` on `[0, ∞)` when `Q` is continuous on `[0, ∞)`. -/
theorem continuousOn_ojaColumnNormFactor (A : Matrix (Fin n) (Fin n) ℝ)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} (hQ : ContinuousOn Q (Set.Ici 0)) (k : Fin n) :
    ContinuousOn (ojaColumnNormFactor A Q k) (Set.Ici 0) :=
  (Real.continuous_exp.comp (intervalIntegral.continuous_primitive
    (fun a b ↦ (continuous_nonnegExt (continuousOn_rayleigh_col A hQ k k)).intervalIntegrable a b)
    0)).continuousOn.congr fun _ ht ↦ congrArg Real.exp (intervalIntegral_nonnegExt ht)

/-- Derivative of `ojaColumnNormFactor A Q k` on `(0, ∞)` when `Q` is continuous on `[0, ∞)`. -/
theorem hasDerivAt_ojaColumnNormFactor_of_pos (A : Matrix (Fin n) (Fin n) ℝ)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} (hQ : ContinuousOn Q (Set.Ici 0)) (k : Fin n)
    {t : ℝ} (ht : 0 < t) : HasDerivAt (ojaColumnNormFactor A Q k)
      (((Q t).col k ⬝ᵥ (A *ᵥ (Q t).col k)) * ojaColumnNormFactor A Q k t) t := by
  let g (s : ℝ) := (Q s).col k ⬝ᵥ (A *ᵥ (Q s).col k)
  have hg := continuous_nonnegExt (continuousOn_rayleigh_col A hQ k k)
  have hprim : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, nonnegExt g s) (g t) t := by
    simpa [nonnegExt, ht.le] using intervalIntegral.integral_hasDerivAt_right
      (hg.intervalIntegrable 0 t) (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  refine (hprim.exp.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact congrArg Real.exp (intervalIntegral_nonnegExt hu.le))).congr_deriv ?_
  rw [ojaColumnNormFactor_def, mul_comm]; congr 2; exact (intervalIntegral_nonnegExt ht.le).symm

/-- Derivative of `ojaColumnNormFactor A Q k` at all `t : ℝ` when `Q` is continuous on `ℝ`. -/
theorem hasDerivAt_ojaColumnNormFactor (A : Matrix (Fin n) (Fin n) ℝ)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} (hQ : Continuous Q) (k : Fin n) (t : ℝ) :
    HasDerivAt (ojaColumnNormFactor A Q k)
      (((Q t).col k ⬝ᵥ (A *ᵥ (Q t).col k)) * ojaColumnNormFactor A Q k t) t := by
  have hc : Continuous fun s ↦ (Q s).col k ⬝ᵥ (A *ᵥ (Q s).col k) :=
    continuousOn_univ.mp (continuousOn_rayleigh_col A hQ.continuousOn k k)
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).exp.congr_deriv (by rw [mul_comm]; rfl)

private def ojaFactorGEntry (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : ℝ → Matrix (Fin n) (Fin n) ℝ) : ℕ → Fin n → ℝ → ℝ
  | k, l, t => if hk : k < n then let kf : Fin n := ⟨k, hk⟩
      if l = kf then 1 / ojaColumnNormFactor A Q kf t
      else if l < kf then -2 * ∫ s in (0 : ℝ)..t,
        (ojaColumnNormFactor A Q kf s / ojaColumnNormFactor A Q kf t) * ∑ j : Fin n,
          if _ : j.1 < k then if l ≤ j then
            ojaFactorGEntry A Q j.1 l s * ((Q s).col j ⬝ᵥ (A *ᵥ (Q s).col kf))
          else 0 else 0
      else 0 else 0
termination_by k => k
decreasing_by assumption

/-- Upper-triangular factor `G(t)` from `\eqref{eq:Giteration}` (`Q(t) = exp(t A) Q₀ G(t)`). -/
def ojaFactorG (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun l k ↦ ojaFactorGEntry A Q k.1 l t
@[simp] theorem ojaFactorG_diag (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (k : Fin n) :
    ojaFactorG A Q t k k = 1 / ojaColumnNormFactor A Q k t := by
  rw [ojaFactorG, Matrix.of_apply, ojaFactorGEntry]; simp only [k.isLt, ↓reduceDIte, ↓reduceIte]
@[simp] theorem ojaFactorG_apply_of_lt (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) {l k : Fin n} (hkl : k < l) :
    ojaFactorG A Q t l k = 0 := by
  rw [ojaFactorG, Matrix.of_apply, ojaFactorGEntry]
  simp only [k.isLt, ↓reduceDIte, hkl.ne', not_lt_of_gt hkl, ↓reduceIte]
theorem ojaFactorG_apply_lt (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) {l k : Fin n} (hlk : l < k) :
    ojaFactorG A Q t l k = -2 * ∫ s in (0 : ℝ)..t,
      (ojaColumnNormFactor A Q k s / ojaColumnNormFactor A Q k t) *
        ∑ j ∈ Finset.Ico l k, ojaFactorG A Q s l j * ((Q s).col j ⬝ᵥ (A *ᵥ (Q s).col k)) := by
  rw [ojaFactorG, Matrix.of_apply, ojaFactorGEntry]
  simp only [k.isLt, ↓reduceDIte, hlk.ne, ↓reduceIte, hlk]; congr 2; ext s; congr 1
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.Ico l k))]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases Finset.mem_Ico.mp hj with ⟨hlj, hjk⟩; simp [Fin.lt_def.mp hjk, hlj, ojaFactorG]
  · intro j _ hnj; by_cases hjk : j.1 < k.1
    · simp [hjk, show ¬ l ≤ j from fun h ↦ hnj (Finset.mem_Ico.mpr ⟨h, Fin.lt_def.mpr hjk⟩)]
    · simp [hjk]
theorem ojaFactorG_def (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : ojaFactorG A Q t = Matrix.of fun l k ↦
      if l = k then 1 / ojaColumnNormFactor A Q k t
      else if l < k then -2 * ∫ s in (0 : ℝ)..t,
        (ojaColumnNormFactor A Q k s / ojaColumnNormFactor A Q k t) *
          ∑ j ∈ Finset.Ico l k, ojaFactorG A Q s l j * ((Q s).col j ⬝ᵥ (A *ᵥ (Q s).col k))
      else 0 := by
  ext l k; rcases lt_trichotomy l k with h | rfl | h
  · simp [ojaFactorG_apply_lt A Q t h, h.ne, h]
  · simp
  · simp [ojaFactorG_apply_of_lt A Q t h, h.ne', h.not_gt]
@[simp] theorem ojaFactorG_zero (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : ℝ → Matrix (Fin n) (Fin n) ℝ) : ojaFactorG A Q 0 = 1 := by
  ext l k; rcases lt_trichotomy l k with h | rfl | h
  · simp [ojaFactorG_apply_lt A Q 0 h, Matrix.one_apply_ne h.ne]
  · simp
  · simp [ojaFactorG_apply_of_lt A Q 0 h, Matrix.one_apply_ne h.ne']
/-- `ojaFactorG A Q t` is upper triangular (`BlockTriangular id`). -/
theorem ojaFactorG_isUpperTriangular (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    (ojaFactorG A Q t).BlockTriangular id := fun _ _ h ↦ ojaFactorG_apply_of_lt A Q t h
/-- Diagonal entries of `ojaFactorG A Q t` are strictly positive. -/
theorem ojaFactorG_diag_pos (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (k : Fin n) :
    0 < ojaFactorG A Q t k k := by
  rw [ojaFactorG_diag]; exact one_div_pos.mpr (ojaColumnNormFactor_pos A Q k t)
private lemma isUnit_det_of_upperTri_pos {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.BlockTriangular id) (hd : ∀ i, 0 < G i i) : IsUnit G.det := by
  rw [Matrix.det_of_isUpperTriangular hG, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ (hd k).ne'
/-- `ojaFactorG A Q t` has unit determinant (hence is invertible). -/
theorem isUnit_det_ojaFactorG (A : Matrix (Fin n) (Fin n) ℝ)
    (Q : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : IsUnit (ojaFactorG A Q t).det :=
  isUnit_det_of_upperTri_pos (ojaFactorG_isUpperTriangular A Q t) (ojaFactorG_diag_pos A Q t)

private lemma continuousOn_ojaFactorG_entry (A : Matrix (Fin n) (Fin n) ℝ)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} (hQ : ContinuousOn Q (Set.Ici 0)) :
    ∀ (k : ℕ) (l : Fin n), ContinuousOn (fun t ↦ ojaFactorGEntry A Q k l t) (Set.Ici 0) :=
  fun k ↦ Nat.strong_induction_on k fun k ih l ↦ by
    by_cases hk : k < n
    · let kf : Fin n := ⟨k, hk⟩
      rcases lt_trichotomy l kf with hlt | rfl | hgt
      · let φ (s : ℝ) : ℝ := ojaColumnNormFactor A Q kf s * ∑ j : Fin n, if _ : j.1 < k then
          if l ≤ j then ojaFactorGEntry A Q j.1 l s * ((Q s).col j ⬝ᵥ (A *ᵥ (Q s).col kf))
          else 0 else 0
        have hφ : ContinuousOn φ (Set.Ici 0) := (continuousOn_ojaColumnNormFactor A hQ kf).mul
          (continuousOn_sum_finset Finset.univ fun j _ ↦ by
            split_ifs with hj _
            · exact (ih j.1 hj l).mul (continuousOn_rayleigh_col A hQ j kf)
            · exact continuousOn_const
            · exact continuousOn_const)
        have hint := intervalIntegral.continuous_primitive (μ := MeasureTheory.volume)
          (fun a b ↦ (continuous_nonnegExt hφ).intervalIntegrable a b) 0
        refine (((continuousOn_const (c := (-2 : ℝ))).div (continuousOn_ojaColumnNormFactor A hQ kf)
          fun t _ ↦ ojaColumnNormFactor_ne_zero A Q kf t).mul hint.continuousOn).congr
          fun t ht ↦ ?_
        rw [ojaFactorGEntry]; simp only [hk, ↓reduceDIte]
        change (if l = kf then _ else if l < kf then _ else 0) = _
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
        simp only [Pi.mul_apply, Pi.div_apply]
        rw [← intervalIntegral_nonnegExt ht, ← intervalIntegral.integral_const_mul (-2 : ℝ),
          ← intervalIntegral.integral_const_mul (-2 / ojaColumnNormFactor A Q kf t)]
        exact intervalIntegral.integral_congr fun s _ ↦ by
          dsimp only [φ]; rw [div_eq_mul_inv, div_eq_mul_inv]; ring
      · exact ((continuousOn_const (c := (1 : ℝ))).div (continuousOn_ojaColumnNormFactor A hQ kf)
          fun t _ ↦ ojaColumnNormFactor_ne_zero A Q kf t).congr fun t _ ↦ by
          rw [ojaFactorGEntry]; simp [hk, kf]
      · exact (continuousOn_const (c := (0 : ℝ))).congr fun t _ ↦ by
          rw [ojaFactorGEntry]; simp [hk, kf, hgt.ne', hgt.not_gt]
    · exact (continuousOn_const (c := (0 : ℝ))).congr fun t _ ↦ by
        rw [ojaFactorGEntry]; simp [hk]

/-- Matrix differential equation `\eqref{6.21}`:
`\frac{d}{dt}(exp(-t A) Q(t)) = -(exp(-t A) Q(t)) T(A, Q(t))`. -/
theorem hasDerivAt_exp_neg_smul_mul (A : Matrix (Fin n) (Fin n) ℝ)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} {t : ℝ} (hQ : HasDerivAt Q (ojaFlowField A (Q t)) t)
    (hmem : Q t ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    HasDerivAt (fun s ↦ NormedSpace.exp (-s • A) * Q s)
      (-(NormedSpace.exp (-t • A) * Q t) * ojaUpperTri A (Q t)) t := by
  have hexp (r c : Fin n) : HasDerivAt (fun s ↦ NormedSpace.exp (-s • A) r c)
      ((-(NormedSpace.exp (-t • A) * A)) r c) t :=
    let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
      ⟨⟨⟨fun M ↦ M r c, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, continuous_matrixEntry r c⟩
    ((L.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_exp_smul_const (𝕂 := ℝ) A (-t)).scomp t
      (hasDerivAt_neg t))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by rw [neg_one_smul]; rfl)
  exact (show -(NormedSpace.exp (-t • A) * A) * Q t +
      NormedSpace.exp (-t • A) * (A * Q t - Q t * ojaUpperTri A (Q t)) =
      -(NormedSpace.exp (-t • A) * Q t) * ojaUpperTri A (Q t) by
    simp only [Matrix.neg_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel) ▸
    hasDerivAt_matrix_mul (hasDerivAt_matrix_iff.mpr hexp)
      (by rwa [← ojaFlowField_eq_sub_mul_ojaUpperTri A hmem])

private lemma col_mul_ojaUpperTri (A Q X : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    (X * ojaUpperTri A Q).col k = (Q.col k ⬝ᵥ (A *ᵥ Q.col k)) • X.col k +
      (2 : ℝ) • ∑ j ∈ Finset.Iio k, (Q.col j ⬝ᵥ (A *ᵥ Q.col k)) • X.col j := by
  have hqAq (j : Fin n) : (Qᵀ * A * Q) j k = Q.col j ⬝ᵥ (A *ᵥ Q.col k) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
      Matrix.col_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
  ext r; simp only [Matrix.col_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    Matrix.mul_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    show X r k * ojaUpperTri A Q k k = (Q.col k ⬝ᵥ (A *ᵥ Q.col k)) * X r k by
      simp [ojaUpperTri_apply, hqAq, mul_comm]]
  congr 1; rw [← Finset.sum_subset fun j hj ↦
      Finset.mem_erase.mpr ⟨ne_of_lt (Finset.mem_Iio.mp hj), Finset.mem_univ j⟩]
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj ↦ by
      simp only [ojaUpperTri_apply, Finset.mem_Iio.mp hj, ↓reduceIte, hqAq]; ring
  · exact fun j hj hnj ↦ by
      simp [ojaUpperTri_apply, (Finset.mem_erase.mp hj).1,
        show ¬ j < k from fun h ↦ hnj (Finset.mem_Iio.mpr h)]
private lemma sum_Iio_swap_ojaFactorG {α : Type*} [AddCommMonoid α] [Module ℝ α]
    (k : Fin n) (c : Fin n → ℝ) (g : Fin n → Fin n → ℝ) (v : Fin n → α) :
    (∑ j ∈ Finset.Iio k, ∑ l ∈ Finset.Iic j, (c j * g l j) • v l) =
      ∑ l ∈ Finset.Iio k, (∑ j ∈ Finset.Ico l k, g l j * c j) • v l := by
  have hswap : (∑ j ∈ Finset.Iio k, ∑ l ∈ Finset.Iic j, (c j * g l j) • v l) =
      ∑ l ∈ Finset.Iio k, ∑ j ∈ Finset.Ico l k, (c j * g l j) • v l := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    exact Finset.sum_bij (fun p _ ↦ (⟨p.2, p.1⟩ : Σ _ : Fin n, Fin n))
      (fun ⟨_, _⟩ hp ↦ by simp only [Finset.mem_sigma, Finset.mem_Iio, Finset.mem_Iic,
        Finset.mem_Ico] at hp ⊢; exact ⟨lt_of_le_of_lt hp.2 hp.1, hp.2, hp.1⟩)
      (by rintro ⟨_, _⟩ _ ⟨_, _⟩ _ h; cases h; rfl)
      (fun ⟨l, j⟩ hp ↦ by simp only [Finset.mem_sigma, Finset.mem_Iio, Finset.mem_Ico] at hp
                          exact ⟨⟨j, l⟩, by simp [hp.2.1, hp.2.2], rfl⟩) (fun _ _ ↦ rfl)
  rw [hswap]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_smul]; exact congrArg (· • v l) (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)
private lemma intervalIntegral_finset_sum {ι α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    (s : Finset ι) {f : ι → ℝ → α} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hsub := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj); simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      ((by ext t; simp : (fun t ↦ ∑ j ∈ s, f j t) = ∑ j ∈ s, f j) ▸
        IntervalIntegrable.sum s hsub), ih hsub]

/-- Componentwise representation `\eqref{eq:reprformula}`:
`(exp(-t A) * Q(t)).col k = ∑ l ≤ k, ojaFactorG A Q t l k • Q₀.col l` for `t ≥ 0`. -/
theorem col_exp_neg_smul_mul_eq_sum_ojaFactorG {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} (h0 : Q 0 = Q₀)
    (hQ : ∀ t ≥ 0, HasDerivAt Q (ojaFlowField A (Q t)) t) :
    ∀ (k : Fin n) {t : ℝ}, 0 ≤ t → (NormedSpace.exp (-t • A) * Q t).col k =
      ∑ l ∈ Finset.Iic k, ojaFactorG A Q t l k • Q₀.col l := by
  have hcontQ : ContinuousOn Q (Set.Ici 0) := fun s hs ↦ (hQ s hs).continuousAt.continuousWithinAt
  have hmem (s) (hs : 0 ≤ s) := mem_orthogonalGroup_of_hasDerivAt_ojaFlowField hA (h0 ▸ hQ₀) hQ s hs
  let x (k : Fin n) (s : ℝ) : Fin n → ℝ := (NormedSpace.exp (-s • A) * Q s).col k
  have hx_cont (k : Fin n) : ContinuousOn (x k) (Set.Ici 0) :=
    ((continuous_apply k).comp continuous_matrixTranspose).comp_continuousOn
      (((NormedSpace.exp_continuous.comp (continuous_neg.smul continuous_const)).continuousOn).mul
        hcontQ)
  have hclaim : ∀ m (k : Fin n), k.1 = m → ∀ {t : ℝ}, 0 ≤ t →
      x k t = ∑ l ∈ Finset.Iic k, ojaFactorG A Q t l k • Q₀.col l := fun m ↦
    Nat.strong_induction_on m fun m ih k hk t ht ↦ by
      rcases eq_or_lt_of_le ht with rfl | hpos
      · simp only [x, neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mul, h0,
          ojaFactorG_zero]
        rw [Finset.sum_eq_single k (fun _ _ h ↦ by simp [Matrix.one_apply_ne h]) (by simp)]; simp
      · let y (s : ℝ) : Fin n → ℝ := ojaColumnNormFactor A Q k s • x k s
        have hy_cont : ContinuousOn y (Set.Icc 0 t) :=
          ((continuousOn_ojaColumnNormFactor A hcontQ k).mono Set.Icc_subset_Ici_self).smul
            ((hx_cont k).mono Set.Icc_subset_Ici_self)
        have hy_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt y (∑ l ∈ Finset.Iio k,
            (-2 * ojaColumnNormFactor A Q k s * ∑ j ∈ Finset.Ico l k,
              ojaFactorG A Q s l j * ((Q s).col j ⬝ᵥ (A *ᵥ (Q s).col k))) • Q₀.col l) s := by
          intro s hs
          refine ((hasDerivAt_ojaColumnNormFactor_of_pos A hcontQ k hs.1).smul
            (hasDerivAt_pi.mpr fun r ↦ (hasDerivAt_matrix_iff.mp
              (hasDerivAt_exp_neg_smul_mul A (hQ s hs.1.le) (hmem s hs.1.le))) r k)).congr_deriv
            ?_
          rw [show (ojaColumnNormFactor A Q k s • fun r ↦ (-(NormedSpace.exp (-s • A) * Q s) *
                ojaUpperTri A (Q s)) r k) + (((Q s).col k ⬝ᵥ (A *ᵥ (Q s).col k)) *
                ojaColumnNormFactor A Q k s) • (fun r ↦ (NormedSpace.exp (-s • A) * Q s) r k) =
              (-2 * ojaColumnNormFactor A Q k s) •
                ∑ j ∈ Finset.Iio k, ((Q s).col j ⬝ᵥ (A *ᵥ (Q s).col k)) • x j s by
            ext r; have hc := congrFun (col_mul_ojaUpperTri A (Q s)
              (NormedSpace.exp (-s • A) * Q s) k) r
            simp only [Matrix.neg_mul, Matrix.neg_apply, Matrix.col_apply, Pi.add_apply,
              Pi.smul_apply, smul_eq_mul, Finset.sum_apply, x] at hc ⊢; rw [hc]; ring]
          rw [Finset.sum_congr rfl fun j hj ↦ congrArg (((Q s).col j ⬝ᵥ (A *ᵥ (Q s).col k)) • ·)
            (ih j.1 (hk ▸ Fin.lt_def.mp (Finset.mem_Iio.mp hj)) j rfl hs.1.le)]
          simp_rw [Finset.smul_sum, smul_smul]; rw [sum_Iio_swap_ojaFactorG]
          refine Finset.sum_congr rfl fun l _ ↦ congrArg (· • Q₀.col l) ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        have hint_cont (l : Fin n) : ContinuousOn (fun s ↦
            (-2 * ojaColumnNormFactor A Q k s * ∑ j ∈ Finset.Ico l k,
              ojaFactorG A Q s l j * ((Q s).col j ⬝ᵥ (A *ᵥ (Q s).col k))) • Q₀.col l)
            (Set.Icc 0 t) :=
          ((continuousOn_const.mul ((continuousOn_ojaColumnNormFactor A hcontQ k).mono
            Set.Icc_subset_Ici_self)).mul (continuousOn_sum_finset (Finset.Ico l k) fun j _ ↦
            ((continuousOn_ojaFactorG_entry A hcontQ j.1 l).mono Set.Icc_subset_Ici_self).mul
              ((continuousOn_rayleigh_col A hcontQ j k).mono Set.Icc_subset_Ici_self))).smul
            continuousOn_const
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hy_cont hy_deriv
          ((continuousOn_sum_finset (Finset.Iio k) fun l _ ↦ hint_cont l).intervalIntegrable_of_Icc
            ht)
        rw [show y 0 = Q₀.col k by simp [y, x, h0, NormedSpace.exp_zero],
          intervalIntegral_finset_sum (Finset.Iio k)
            fun l _ ↦ (hint_cont l).intervalIntegrable_of_Icc ht] at hftc
        have hinv := congrArg ((ojaColumnNormFactor A Q k t)⁻¹ • ·) (eq_add_of_sub_eq' hftc.symm)
        rw [inv_smul_smul₀ (ojaColumnNormFactor_ne_zero A Q k t) _, smul_add,
          Finset.smul_sum] at hinv
        rw [hinv, show Finset.Iic k = insert k (Finset.Iio k) from by
            ext z; simp [Finset.mem_Iic, le_iff_lt_or_eq], Finset.sum_insert (by simp)]
        congr 1
        · simp [ojaFactorG_diag, one_div]
        · exact Finset.sum_congr rfl fun l hl ↦ by
            rw [intervalIntegral.integral_smul_const (𝕜 := ℝ), smul_smul,
              ojaFactorG_apply_lt A Q t (Finset.mem_Iio.mp hl),
              ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
            exact congrArg (· • Q₀.col l) (intervalIntegral.integral_congr fun s _ ↦ by
              simp only [div_eq_mul_inv]; ring)
  exact fun k _ ht ↦ hclaim k.1 k rfl ht

private lemma exp_smul_mul_exp_neg_smul (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    NormedSpace.exp (t • A) * NormedSpace.exp (-t • A) = 1 := by
  rw [← Matrix.exp_add_of_commute (t • A) (-t • A) (by simp [Commute, SemiconjBy])]; simp

/-- **Lemma 5.1 (, part 1)**:
`Q(t) = exp(t A) Q₀ G(t)` for `t ≥ 0`. -/
theorem ojaFactorG_representation {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} (h0 : Q 0 = Q₀)
    (hQ : ∀ t ≥ 0, HasDerivAt Q (ojaFlowField A (Q t)) t) {t : ℝ} (ht : 0 ≤ t) :
    Q t = NormedSpace.exp (t • A) * Q₀ * ojaFactorG A Q t := by
  have hexp_mul : NormedSpace.exp (-t • A) * Q t = Q₀ * ojaFactorG A Q t := by
    ext r k; have hc := congrFun (col_exp_neg_smul_mul_eq_sum_ojaFactorG hA hQ₀ h0 hQ k ht) r
    simp only [Matrix.col_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hc
    rw [hc, Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ (Finset.Iic k))]
    · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    · exact fun l _ h ↦ by simp [ojaFactorG_apply_of_lt A Q t (lt_of_not_ge (by simpa using h))]
  simpa only [← Matrix.mul_assoc, exp_smul_mul_exp_neg_smul, Matrix.one_mul] using
    congrArg (NormedSpace.exp (t • A) * ·) hexp_mul

/-- **Lemma 5.1 (, part 2, `\eqref{eq:G}`)**:
`G(t) G(t)ᵀ = Q₀ᵀ exp(-2t A) Q₀` for all `t ≥ 0`. -/
theorem ojaFactorG_mul_transpose {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} (h0 : Q 0 = Q₀)
    (hQ : ∀ t ≥ 0, HasDerivAt Q (ojaFlowField A (Q t)) t) {t : ℝ} (ht : 0 ≤ t) :
    ojaFactorG A Q t * (ojaFactorG A Q t)ᵀ = Q₀ᵀ * NormedSpace.exp ((-2 * t) • A) * Q₀ := by
  have hinv := exp_smul_mul_exp_neg_smul A (-t); rw [neg_neg] at hinv
  have hG : ojaFactorG A Q t = Q₀ᵀ * NormedSpace.exp (-t • A) * Q t := by
    rw [ojaFactorG_representation hA hQ₀ h0 hQ ht]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (NormedSpace.exp (-t • A)), hinv, Matrix.one_mul, ← Matrix.mul_assoc Q₀ᵀ,
      (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ₀, Matrix.one_mul]
  have h2t : NormedSpace.exp (-t • A) * NormedSpace.exp (-t • A) =
      NormedSpace.exp ((-2 * t) • A) := by
    rw [← Matrix.exp_add_of_commute (-t • A) (-t • A) (Commute.refl _), ← add_smul]
    exact congrArg (fun c : ℝ ↦ NormedSpace.exp (c • A)) (by ring)
  rw [hG, Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose,
    (Matrix.IsSymm.exp (hA.smul (-t))).eq]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Q t), (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp
    (mem_orthogonalGroup_of_hasDerivAt_ojaFlowField hA (h0 ▸ hQ₀) hQ t ht), Matrix.one_mul,
    ← Matrix.mul_assoc (NormedSpace.exp (-t • A)), h2t, ← Matrix.mul_assoc]

private lemma mul_transpose_inv_mul_self {G : Matrix (Fin n) (Fin n) ℝ} (hGu : IsUnit G.det) :
    ((Gᵀ)⁻¹ * G⁻¹) * (G * Gᵀ) = 1 ∧ (G * Gᵀ) * ((Gᵀ)⁻¹ * G⁻¹) = 1 :=
  have hGtu : IsUnit Gᵀ.det := by simpa [Matrix.det_transpose] using hGu
  ⟨by simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc G⁻¹, Matrix.nonsing_inv_mul G hGu,
      Matrix.one_mul, Matrix.nonsing_inv_mul Gᵀ hGtu],
   by simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Gᵀ, Matrix.mul_nonsing_inv Gᵀ hGtu,
      Matrix.one_mul, Matrix.mul_nonsing_inv G hGu]⟩

/-- Cholesky identity `(782)`: `((G(t)ᵀ)⁻¹ * G(t)⁻¹) = Q₀ᵀ exp(2t A) Q₀`. -/
theorem ojaFactorG_inv_transpose_mul_inv {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} (h0 : Q 0 = Q₀)
    (hQ : ∀ t ≥ 0, HasDerivAt Q (ojaFlowField A (Q t)) t) {t : ℝ} (ht : 0 ≤ t) :
    ((ojaFactorG A Q t)ᵀ)⁻¹ * (ojaFactorG A Q t)⁻¹ =
      Q₀ᵀ * NormedSpace.exp ((2 * t) • A) * Q₀ := by
  let G := ojaFactorG A Q t
  have hright : (G * Gᵀ) * (Q₀ᵀ * NormedSpace.exp ((2 * t) • A) * Q₀) = 1 := by
    have hexp := exp_smul_mul_exp_neg_smul A (-2 * t); rw [show -(-2 * t) = 2 * t by ring] at hexp
    rw [ojaFactorG_mul_transpose hA hQ₀ h0 hQ ht]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q₀, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ₀, Matrix.one_mul,
      ← Matrix.mul_assoc (NormedSpace.exp ((-2 * t) • A)), hexp, Matrix.one_mul,
      (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ₀]
  calc (Gᵀ)⁻¹ * G⁻¹ = ((Gᵀ)⁻¹ * G⁻¹ * (G * Gᵀ)) * (Q₀ᵀ * NormedSpace.exp ((2 * t) • A) * Q₀) := by
        rw [Matrix.mul_assoc, hright, Matrix.mul_one]
    _ = Q₀ᵀ * NormedSpace.exp ((2 * t) • A) * Q₀ := by
        rw [(mul_transpose_inv_mul_self (isUnit_det_ojaFactorG A Q t)).1, Matrix.one_mul]

/-- Uniqueness of upper-triangular Cholesky decomposition: any two upper-triangular matrices
`G₁, G₂` with positive diagonal entries satisfying `G₁ * G₁ᵀ = G₂ * G₂ᵀ` are equal. -/
theorem eq_of_isUpperTriangular_mul_transpose_self_eq {G₁ G₂ : Matrix (Fin n) (Fin n) ℝ}
    (h1 : G₁.BlockTriangular id) (h2 : G₂.BlockTriangular id)
    (h1d : ∀ i, 0 < G₁ i i) (h2d : ∀ i, 0 < G₂ i i) (heq : G₁ * G₁ᵀ = G₂ * G₂ᵀ) : G₁ = G₂ := by
  have h1u := isUnit_det_of_upperTri_pos h1 h1d; have h2u := isUnit_det_of_upperTri_pos h2 h2d
  have hinv_eq : (G₁ᵀ)⁻¹ * ((G₁ᵀ)⁻¹)ᵀ = (G₂ᵀ)⁻¹ * ((G₂ᵀ)⁻¹)ᵀ := by
    rw [Matrix.transpose_nonsing_inv, transpose_transpose, Matrix.transpose_nonsing_inv,
      transpose_transpose]
    calc (G₁ᵀ)⁻¹ * G₁⁻¹ = ((G₂ᵀ)⁻¹ * G₂⁻¹ * (G₂ * G₂ᵀ)) * ((G₁ᵀ)⁻¹ * G₁⁻¹) := by
          rw [(mul_transpose_inv_mul_self h2u).1, Matrix.one_mul]
      _ = ((G₂ᵀ)⁻¹ * G₂⁻¹) * ((G₁ * G₁ᵀ) * ((G₁ᵀ)⁻¹ * G₁⁻¹)) := by
          rw [heq]; simp only [Matrix.mul_assoc]
      _ = (G₂ᵀ)⁻¹ * G₂⁻¹ := by rw [(mul_transpose_inv_mul_self h1u).2, Matrix.mul_one]
  have htri (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.BlockTriangular id) (hGu : IsUnit G.det)
      (hd : ∀ i, 0 < G i i) : ((Gᵀ)⁻¹).IsLowerTriangular ∧ ∀ i, 0 < ((Gᵀ)⁻¹) i i := by
    have hGtu : IsUnit Gᵀ.det := by simpa [Matrix.det_transpose] using hGu
    let _ : Invertible Gᵀ := Matrix.invertibleOfIsUnitDet Gᵀ hGtu
    have hlinv := Matrix.blockTriangular_inv_of_blockTriangular hG.transpose
    refine ⟨hlinv, fun i ↦ ?_⟩
    have hmul : ((Gᵀ)⁻¹ * Gᵀ) i i = 1 := by rw [Matrix.nonsing_inv_mul Gᵀ hGtu, Matrix.one_apply_eq]
    rw [Matrix.mul_apply_diag_of_isLowerTriangular hlinv hG.transpose] at hmul
    nlinarith [hd i, Matrix.transpose_apply G i i]
  rcases htri G₁ h1 h1u h1d with ⟨hl1, hd1⟩; rcases htri G₂ h2 h2u h2d with ⟨hl2, hd2⟩
  exact Matrix.transpose_injective <| by
    rw [← Matrix.nonsing_inv_nonsing_inv G₁ᵀ (by simpa [Matrix.det_transpose] using h1u),
      ← Matrix.nonsing_inv_nonsing_inv G₂ᵀ (by simpa [Matrix.det_transpose] using h2u)]
    exact congrArg (·⁻¹) (Matrix.IsLowerTriangular.eq_of_mul_transpose_self_eq hl1 hl2 hd1 hd2
      hinv_eq)

/-- Unique characterization of `ojaFactorG A Q t` via `\eqref{eq:G}`. -/
theorem eq_ojaFactorG_of_mul_transpose_eq {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} (h0 : Q 0 = Q₀)
    (hQ : ∀ t ≥ 0, HasDerivAt Q (ojaFlowField A (Q t)) t) {t : ℝ} (ht : 0 ≤ t)
    {G : Matrix (Fin n) (Fin n) ℝ} (hGtri : G.BlockTriangular id) (hGdiag : ∀ i, 0 < G i i)
    (hG : G * Gᵀ = Q₀ᵀ * NormedSpace.exp ((-2 * t) • A) * Q₀) : G = ojaFactorG A Q t :=
  eq_of_isUpperTriangular_mul_transpose_self_eq hGtri (ojaFactorG_isUpperTriangular A Q t)
    hGdiag (ojaFactorG_diag_pos A Q t) (hG.trans (ojaFactorG_mul_transpose hA hQ₀ h0 hQ ht).symm)

private lemma col_zero_eq_diag_smul_exp [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} (h0 : Q 0 = Q₀)
    (hQ : ∀ t ≥ 0, HasDerivAt Q (ojaFlowField A (Q t)) t) {t : ℝ} (ht : 0 ≤ t) :
    (Q t).col 0 = ojaFactorG A Q t 0 0 • (NormedSpace.exp (t • A) *ᵥ Q₀.col 0) := by
  ext r; have hr := congrFun (congrFun (ojaFactorG_representation hA hQ₀ h0 hQ ht) r) 0
  simp only [Matrix.col_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.mulVec,
    dotProduct] at hr ⊢
  rw [hr, Finset.sum_eq_single 0 (fun l _ hl0 ↦ by
    simp [ojaFactorG_apply_of_lt A Q t (Fin.pos_iff_ne_zero.mpr hl0)]) (by simp)]; ring

/-- Explicit first-column formula `g_{0,0}(t) = 1 / ‖exp(t A) q_{0,0}‖_2` for `[NeZero n]`. -/
theorem ojaFactorG_zero_zero_eq [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} (h0 : Q 0 = Q₀)
    (hQ : ∀ t ≥ 0, HasDerivAt Q (ojaFlowField A (Q t)) t) {t : ℝ} (ht : 0 ≤ t) :
    ojaFactorG A Q t 0 0 = 1 / Real.sqrt ((NormedSpace.exp (t • A) *ᵥ Q₀.col 0) ⬝ᵥ
      (NormedSpace.exp (t • A) *ᵥ Q₀.col 0)) := by
  have hnorm1 : (Q t).col 0 ⬝ᵥ (Q t).col 0 = 1 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.col_apply] using
      congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp
        (mem_orthogonalGroup_of_hasDerivAt_ojaFlowField hA (h0 ▸ hQ₀) hQ t ht)) 0) 0
  let v := NormedSpace.exp (t • A) *ᵥ Q₀.col 0
  have hnorm_v : (ojaFactorG A Q t 0 0) ^ 2 * (v ⬝ᵥ v) = 1 := by
    rw [col_zero_eq_diag_smul_exp hA hQ₀ h0 hQ ht, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul] at hnorm1; linarith
  have hsq : (ojaFactorG A Q t 0 0 * Real.sqrt (v ⬝ᵥ v)) ^ 2 = 1 := by
    rw [mul_pow, Real.sq_sqrt (show 0 ≤ v ⬝ᵥ v from Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)]
    exact hnorm_v
  have hprod : ojaFactorG A Q t 0 0 * Real.sqrt (v ⬝ᵥ v) = 1 :=
    (sq_eq_one_iff.mp hsq).elim id fun h ↦ by
      linarith [mul_nonneg (ojaFactorG_diag_pos A Q t 0).le (Real.sqrt_nonneg (v ⬝ᵥ v))]
  exact eq_one_div_of_mul_eq_one_left (mul_comm _ (Real.sqrt (v ⬝ᵥ v)) ▸ hprod)

/-- Explicit first-column formula `q_0(t) = (exp(t A) q_{0,0}) / ‖exp(t A) q_{0,0}‖_2`. -/
theorem col_zero_eq_smul_exp_mulVec [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} (h0 : Q 0 = Q₀)
    (hQ : ∀ t ≥ 0, HasDerivAt Q (ojaFlowField A (Q t)) t) {t : ℝ} (ht : 0 ≤ t) :
    (Q t).col 0 = (1 / Real.sqrt ((NormedSpace.exp (t • A) *ᵥ Q₀.col 0) ⬝ᵥ
      (NormedSpace.exp (t • A) *ᵥ Q₀.col 0))) • (NormedSpace.exp (t • A) *ᵥ Q₀.col 0) := by
  rw [col_zero_eq_diag_smul_exp hA hQ₀ h0 hQ ht, ojaFactorG_zero_zero_eq hA hQ₀ h0 hQ ht]

end CholeskyRepresentation

end Papers.arxiv_2202_11308
