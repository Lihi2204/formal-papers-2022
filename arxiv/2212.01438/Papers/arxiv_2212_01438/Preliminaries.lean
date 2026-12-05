/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Morozov, Matvey Smirnov, Nikolai
   Zamarashkin, "On the optimal rank-1 approximation of matrices in the Chebyshev norm",
   arXiv:2212.01438, https://arxiv.org/abs/2212.01438, DOI:
   https://doi.org/10.1016/j.laa.2023.09.007. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Basic.Real.Sign
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix

/-!
# Preliminaries on Alternating Minimization in the Chebyshev Norm

This module formalizes the preliminary definitions, characterizations, and analytical properties
of the alternating minimization method for rank-1 matrix approximation in the elementwise
Chebyshev norm (`prelim.tex`, lines 1–246).

## Main declarations

* `Matrix.IsChebyshevVec`, `Matrix.chebyshevVecSet`, `Matrix.IsAlternanceFree`:
  Chebyshev vectors, the open dense set $\mathrm{Ch}_n$, and alternance-free vectors.
* `Matrix.existsUnique_chebyshev_scalar_approx`, `Matrix.chebyshevMu`,
  `Matrix.eq_chebyshevMu_iff_exists_alternance`, `Matrix.continuousOn_chebyshevMu`:
  existence, strict uniqueness, alternance characterization, scaling, and joint continuity of
  $\mu(a, v)$.
* `Matrix.maxAbsIdx`, `Matrix.chebyshevGap`,
  `Matrix.forall_chebyshevMu_ne_zero_iff_isAlternanceFree`,
  `Matrix.preserve_chebyshev_sign_and_bounds`:
  dominant index $\chi(a)$, gap $\delta(a)$, equivalence with alternance-freeness, sign identity,
  and two-sided magnitude bounds.
* `Matrix.chebyshevPhi`, `Matrix.chebyshevPsi`, `Matrix.PreservesChebyshev`,
  `Matrix.preservesChebyshevSet`, `Matrix.preservesChebyshev_iff_row_col_isAlternanceFree`,
  `Matrix.isOpen_preservesChebyshevSet`, `Matrix.volume_compl_preservesChebyshevSet`,
  `Matrix.dense_preservesChebyshevSet`:
  row and column Chebyshev minimization maps and genericity of $\mathrm{PC}_{m,n}$.
* `Matrix.altMinV`, `Matrix.altMinU`, `Matrix.IsAltMinSeq`, `Matrix.vecAmplitude`,
  `Matrix.rowMinGap`, `Matrix.colMinGap`, `Matrix.altMinEnergy`,
  `Matrix.upperSemicontinuousOn_altMinEnergy`, `Matrix.benchmarkMatrix3`:
  alternating minimization sequences, residual monotonicity, product and amplitude bounds, scalar
  homogeneity, limiting energy $E(A, v)$, upper semicontinuity, and a nonsingular $3 \times 3$
  benchmark matrix in $\mathrm{PC}_{3,3}$.

## Source correspondence

*  (`prelim.tex:24–37`):
  `Matrix.existsUnique_chebyshev_scalar_approx`, `Matrix.eq_chebyshevMu_iff_exists_alternance`.
* Chebyshev and alternance-free vectors, $\mu(a, v)$, $\chi(a)$, $\delta(a)$ (`prelim.tex:41–53`):
  `Matrix.IsChebyshevVec`, `Matrix.chebyshevVecSet`, `Matrix.IsAlternanceFree`,
  `Matrix.chebyshevMu`, `Matrix.continuousOn_chebyshevMu`, `Matrix.maxAbsIdx`,
  `Matrix.chebyshevGap`.
*  (`prelim.tex:55–66`):
  `Matrix.forall_chebyshevMu_ne_zero_iff_isAlternanceFree`,
  `Matrix.sign_chebyshevMu_eq`, `Matrix.chebyshevGap_div_two_norm_le_abs_chebyshevMu`,
  `Matrix.abs_chebyshevMu_le_two_norm_div_norm`, `Matrix.preserve_chebyshev_sign_and_bounds`.
* Alternating minimization maps $\phi, \psi$, sequences, and $\mathrm{PC}_{m,n}$
  (`prelim.tex:176–207`):
  `Matrix.chebyshevPhi`, `Matrix.chebyshevPsi`,
  `Matrix.norm_sub_vecMulVec_chebyshevPhi_eq_sInf`,
  `Matrix.norm_sub_vecMulVec_chebyshevPsi_eq_sInf`, `Matrix.PreservesChebyshev`,
  `Matrix.preservesChebyshevSet`, `Matrix.altMinV`, `Matrix.altMinU`, `Matrix.IsAltMinSeq`,
  `Matrix.PreservesChebyshev.exists_isAltMinSeq`,
  `Matrix.preservesChebyshev_iff_row_col_isAlternanceFree`, `Matrix.isOpen_preservesChebyshevSet`,
  `Matrix.volume_compl_preservesChebyshevSet`, `Matrix.dense_preservesChebyshevSet`.
*  (`prelim.tex:211–219`):
  `Matrix.norm_sub_altMinV_le_prev`, `Matrix.norm_sub_altMinU_succ_le`,
  `Matrix.PreservesChebyshev.norm_sub_altMin_chain`,
  `Matrix.norm_altMinU_mul_norm_altMinV_sub_one_le`, `Matrix.norm_altMinU_mul_norm_altMinV_le`,
  `Matrix.vecAmplitude_altMinU_le`, `Matrix.vecAmplitude_altMinV_le`,
  `Matrix.altMinV_smul`, `Matrix.altMinU_smul`, `Matrix.IsAltMinSeq.smul_eq`.
*  (`prelim.tex:234–241`):
  `Matrix.altMinEnergy_nonneg`, `Matrix.altMinEnergy_smul`,
  `Matrix.altMinEnergy_chebyshevPsi_chebyshevPhi`, `Matrix.altMinEnergy_altMinV`,
  `Matrix.upperSemicontinuousOn_altMinEnergy`.

## Formalization Notes

None. The standing global convention $m > 1$ and $n > 1$ stated in `prelim.tex:23` is recorded
explicitly as `(hm : 1 < m)` and `(hn : 1 < n)` wherever needed.
-/

public section

namespace Papers.arxiv_2212_01438

open Matrix
open scoped Matrix Matrix.Norms.Elementwise

namespace Matrix

/-! ### Part 1: Chebyshev and alternance-free vectors -/

section Vectors

variable {n : ℕ}

private lemma abs_apply_le_norm (v : Fin n → ℝ) (i : Fin n) : |v i| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i

private lemma exists_abs_eq_norm (hn : 0 < n) (v : Fin n → ℝ) : ∃ i : Fin n, |v i| = ‖v‖ := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' hne (fun j : Fin n ↦ ‖v j‖₊)
  exact ⟨i, by rw [Pi.norm_def, ← Finset.sup'_eq_sup hne, hi]; exact (Real.norm_eq_abs _).symm⟩

/-- A vector `v : Fin n → ℝ` is *Chebyshev* if every coordinate of `v` is nonzero. -/
def IsChebyshevVec (v : Fin n → ℝ) : Prop := ∀ i : Fin n, v i ≠ 0

theorem isChebyshevVec_def (v : Fin n → ℝ) : IsChebyshevVec v ↔ ∀ i : Fin n, v i ≠ 0 := Iff.rfl

/-- The set $\mathrm{Ch}_n$ of all Chebyshev vectors in `Fin n → ℝ`. -/
def chebyshevVecSet (n : ℕ) : Set (Fin n → ℝ) := {v | IsChebyshevVec v}

@[simp, grind =]
theorem mem_chebyshevVecSet_iff {v : Fin n → ℝ} : v ∈ chebyshevVecSet n ↔ IsChebyshevVec v :=
  Iff.rfl

theorem IsChebyshevVec.apply_ne_zero {v : Fin n → ℝ} (hv : IsChebyshevVec v) (i : Fin n) :
    v i ≠ 0 := hv i

theorem IsChebyshevVec.ne_zero (hn : 0 < n) {v : Fin n → ℝ} (hv : IsChebyshevVec v) : v ≠ 0 :=
  fun h ↦ hv ⟨0, hn⟩ (by simp [h])

theorem IsChebyshevVec.norm_pos (hn : 0 < n) {v : Fin n → ℝ} (hv : IsChebyshevVec v) : 0 < ‖v‖ :=
  norm_pos_iff.mpr (hv.ne_zero hn)

theorem IsChebyshevVec.smul {c : ℝ} (hc : c ≠ 0) {v : Fin n → ℝ} (hv : IsChebyshevVec v) :
    IsChebyshevVec (c • v) := fun i ↦ mul_ne_zero hc (hv i)

theorem IsChebyshevVec.neg {v : Fin n → ℝ} (hv : IsChebyshevVec v) : IsChebyshevVec (-v) :=
  fun i ↦ neg_ne_zero.mpr (hv i)

@[simp]
theorem isChebyshevVec_neg_iff {v : Fin n → ℝ} : IsChebyshevVec (-v) ↔ IsChebyshevVec v :=
  ⟨fun h ↦ neg_neg v ▸ h.neg, IsChebyshevVec.neg⟩

/-- The set of Chebyshev vectors in `Fin n → ℝ` is open. -/
theorem isOpen_chebyshevVecSet (n : ℕ) : IsOpen (chebyshevVecSet n) := by
  have h : chebyshevVecSet n = ⋂ i : Fin n, {v : Fin n → ℝ | v i ≠ 0} := by
    ext v; simp [IsChebyshevVec]
  exact h ▸ isOpen_iInter_of_finite fun i ↦ isOpen_ne.preimage (continuous_apply i)

/-- The set of Chebyshev vectors in `Fin n → ℝ` is dense. -/
theorem dense_chebyshevVecSet (n : ℕ) : Dense (chebyshevVecSet n) := by
  rw [Metric.dense_iff]
  intro v ε hε
  refine ⟨fun i ↦ if v i = 0 then ε / 2 else v i, ?_, fun i ↦ ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hε]
    intro i; simp only [Pi.sub_apply, Real.norm_eq_abs]
    split_ifs with hi
    · simp [hi, abs_of_pos (half_pos hε), half_lt_self hε]
    · simp [hε]
  · dsimp only; split_ifs with hi <;> [linarith; exact hi]

/-- A vector `v : Fin n → ℝ` is *alternance-free* if there is a unique coordinate at which `|v i|`
attains `‖v‖`. -/
def IsAlternanceFree (v : Fin n → ℝ) : Prop := ∃! i : Fin n, |v i| = ‖v‖

theorem isAlternanceFree_def (v : Fin n → ℝ) : IsAlternanceFree v ↔ ∃! i : Fin n, |v i| = ‖v‖ :=
  Iff.rfl

theorem IsAlternanceFree.ne_zero (hn : 1 < n) {v : Fin n → ℝ} (hv : IsAlternanceFree v) :
    v ≠ 0 := by
  rintro rfl; obtain ⟨i, -, hi⟩ := hv
  have h01 : (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ :=
    (hi ⟨0, by omega⟩ (by simp)).trans (hi ⟨1, by omega⟩ (by simp)).symm
  simp at h01

theorem IsAlternanceFree.norm_pos (hn : 1 < n) {v : Fin n → ℝ} (hv : IsAlternanceFree v) :
    0 < ‖v‖ := norm_pos_iff.mpr (hv.ne_zero hn)

/-! ### Part 2: One-vector Chebyshev approximation -/

private def HasScalarAlternance (a v : Fin n → ℝ) (u : ℝ) : Prop :=
  ∃ i j : Fin n, i ≠ j ∧ |a i - u * v i| = ‖a - u • v‖ ∧ |a j - u * v j| = ‖a - u • v‖ ∧
    Real.sign (v i * (a i - u * v i)) = -Real.sign (v j * (a j - u * v j))

private lemma bddBelow_norm_sub_smul (a v : Fin n → ℝ) :
    BddBelow ((fun u : ℝ ↦ ‖a - u • v‖) '' Set.univ) :=
  ⟨0, by rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _⟩

private lemma mul_neg_of_sign_eq_neg_sign {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hs : Real.sign x = -Real.sign y) : x * y < 0 := by
  rcases lt_or_gt_of_ne hx with hx_lt | hx_gt <;> rcases lt_or_gt_of_ne hy with hy_lt | hy_gt
  · rw [Real.sign_of_neg hx_lt, Real.sign_of_neg hy_lt] at hs; norm_num at hs
  · exact mul_neg_of_neg_of_pos hx_lt hy_gt
  · exact mul_neg_of_pos_of_neg hx_gt hy_lt
  · rw [Real.sign_of_pos hx_gt, Real.sign_of_pos hy_gt] at hs; norm_num at hs

private lemma norm_sub_lt_of_hasScalarAlternance {a v : Fin n → ℝ} (hv : IsChebyshevVec v)
    {u w : ℝ} (hAlt : HasScalarAlternance a v u) (hw : w ≠ u) :
    ‖a - u • v‖ < ‖a - w • v‖ := by
  obtain ⟨i, j, -, hi, hj, hsign⟩ := hAlt
  set R := ‖a - u • v‖
  have hd : u - w ≠ 0 := sub_ne_zero.mpr hw.symm
  rcases eq_or_lt_of_le (norm_nonneg (a - u • v)) with hR0 | hRpos
  · have hri : a i - u * v i = 0 := abs_eq_zero.mp (hi.trans hR0.symm)
    have hpos : 0 < |a i - w * v i| := by
      have hid : a i - w * v i = (u - w) * v i := by linarith
      exact hid ▸ abs_pos.mpr (mul_ne_zero hd (hv i))
    exact (hR0 ▸ hpos).trans_le (abs_apply_le_norm (a - w • v) i)
  · have hri_ne : a i - u * v i ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hi; linarith
    have hrj_ne : a j - u * v j ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hj; linarith
    have hopp := mul_neg_of_sign_eq_neg_sign (mul_ne_zero (hv i) hri_ne)
      (mul_ne_zero (hv j) hrj_ne) hsign
    obtain ⟨k, hkR, hkpos⟩ : ∃ k : Fin n, |a k - u * v k| = R ∧
        0 < (u - w) * (v k * (a k - u * v k)) := by
      rcases lt_or_gt_of_ne hd with hd_neg | hd_pos <;>
        rcases lt_or_gt_of_ne (mul_ne_zero (hv i) hri_ne) with hneg | hpos
      · exact ⟨i, hi, mul_pos_of_neg_of_neg hd_neg hneg⟩
      · exact ⟨j, hj, mul_pos_of_neg_of_neg hd_neg (by nlinarith)⟩
      · exact ⟨j, hj, mul_pos hd_pos (by nlinarith)⟩
      · exact ⟨i, hi, mul_pos hd_pos hpos⟩
    have hsq : (a k - u * v k) ^ 2 < (a k - w * v k) ^ 2 := by
      have hid : a k - w * v k = (a k - u * v k) + (u - w) * v k := by ring
      rw [hid]; nlinarith [sq_nonneg ((u - w) * v k)]
    exact (hkR ▸ sq_lt_sq.mp hsq).trans_le (abs_apply_le_norm (a - w • v) k)

private lemma hasScalarAlternance_of_forall_norm_le (hn : 1 < n) {a v : Fin n → ℝ}
    (hv : IsChebyshevVec v) {u : ℝ} (hmin : ∀ w : ℝ, ‖a - u • v‖ ≤ ‖a - w • v‖) :
    HasScalarAlternance a v u := by
  set R := ‖a - u • v‖
  rcases eq_or_lt_of_le (norm_nonneg (a - u • v)) with hR0 | hRpos
  · have hz : ∀ k : Fin n, a k - u * v k = 0 := fun k ↦
      abs_eq_zero.mp (le_antisymm ((abs_apply_le_norm (a - u • v) k).trans hR0.symm.le)
        (abs_nonneg _))
    exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp, by simp [hz, ← hR0], by simp [hz, ← hR0],
      by simp [hz]⟩
  · obtain ⟨i₀, hi₀⟩ := exists_abs_eq_norm (by omega) (a - u • v)
    have hri₀ : a i₀ - u * v i₀ ≠ 0 := fun h0 ↦ by
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h0, abs_zero] at hi₀; linarith
    set s := Real.sign (v i₀ * (a i₀ - u * v i₀))
    have hs_dich := Real.sign_apply_eq_of_ne_zero _ (mul_ne_zero (hv i₀) hri₀)
    have hs_sq : s ^ 2 = 1 := by rcases hs_dich with hs | hs <;> simp [s, hs]
    have habs_s : |s| = 1 := by rcases hs_dich with hs | hs <;> simp [s, hs]
    by_contra hno
    have hall : ∀ j : Fin n, |a j - u * v j| = R → Real.sign (v j * (a j - u * v j)) = s := by
      intro j hj
      have hrj : a j - u * v j ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hj; linarith
      rcases Real.sign_apply_eq_of_ne_zero _ (mul_ne_zero (hv j) hrj) with hjs | hjs <;>
        rcases hs_dich with his | his
      · simp [s, his, hjs]
      · exact False.elim (hno ⟨i₀, j, fun h ↦ by subst h; linarith, hi₀, hj, by simp [his, hjs]⟩)
      · exact False.elim (hno ⟨i₀, j, fun h ↦ by subst h; linarith, hi₀, hj, by simp [his, hjs]⟩)
      · simp [s, his, hjs]
    have hv_pos : 0 < ‖v‖ := hv.norm_pos (by omega)
    let T : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ |a k - u * v k| < R
    obtain ⟨ε, hε_pos, hεR, hεT⟩ :
        ∃ ε : ℝ, 0 < ε ∧ ε * ‖v‖ < R ∧ ∀ k ∈ T, |a k - u * v k| + ε * ‖v‖ < R := by
      by_cases hT : T.Nonempty
      · set g := T.inf' hT fun k ↦ R - |a k - u * v k|
        have hg : 0 < g := (Finset.lt_inf'_iff _).mpr fun k hk ↦ by
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hk; linarith
        have h1 : min R g / (2 * ‖v‖) * ‖v‖ = min R g / 2 := by field_simp [hv_pos.ne']
        refine ⟨min R g / (2 * ‖v‖), div_pos (lt_min hRpos hg) (by positivity),
          by linarith [min_le_left R g], fun k hk ↦ ?_⟩
        linarith [min_le_right R g, Finset.inf'_le (fun j ↦ R - |a j - u * v j|) hk]
      · refine ⟨R / (2 * ‖v‖), div_pos hRpos (by positivity), ?_, fun k hk ↦ (hT ⟨k, hk⟩).elim⟩
        have h1 : R / (2 * ‖v‖) * ‖v‖ = R / 2 := by field_simp [hv_pos.ne']
        linarith
    have hlt : ‖a - (u + ε * s) • v‖ < R := by
      rw [pi_norm_lt_iff hRpos]
      intro k
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
      have hid : a k - (u + ε * s) * v k = (a k - u * v k) - ε * s * v k := by ring
      rw [hid]
      have hle : |a k - u * v k| ≤ R := by
        simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using abs_apply_le_norm (a - u • v) k
      rcases eq_or_lt_of_le hle with hk_eq | hk_lt
      · have hpos : 0 < s * (v k * (a k - u * v k)) := by
          rw [← hall k hk_eq]
          exact Real.sign_mul_pos_of_ne_zero _ (mul_ne_zero (hv k) fun h0 ↦ by
            rw [h0, abs_zero] at hk_eq; linarith)
        have hprod : s * v k * (a k - u * v k) = |v k| * R := by
          have habs : |s * (v k * (a k - u * v k))| = |v k| * R := by
            rw [abs_mul, abs_mul, habs_s, one_mul, hk_eq]
          linarith [abs_of_pos hpos]
        have hstep : ε * |v k| < R :=
          (mul_le_mul_of_nonneg_left (abs_apply_le_norm v k) hε_pos.le).trans_lt hεR
        have hsq : ((a k - u * v k) - ε * s * v k) ^ 2 < R ^ 2 := by
          have h1 : (a k - u * v k) ^ 2 = R ^ 2 := by rw [← sq_abs, hk_eq]
          have h2 : (ε * s * v k) ^ 2 = ε ^ 2 * |v k| ^ 2 := by
            calc (ε * s * v k) ^ 2 = ε ^ 2 * s ^ 2 * v k ^ 2 := by ring
              _ = ε ^ 2 * |v k| ^ 2 := by rw [hs_sq, mul_one, sq_abs]
          nlinarith [mul_pos hε_pos (abs_pos.mpr (hv k))]
        exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hsq hRpos.le)
      · have hkT : k ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_lt⟩
        have hbd : |ε * s * v k| ≤ ε * ‖v‖ := by
          rw [abs_mul, abs_mul, abs_of_pos hε_pos, habs_s, mul_one]
          exact mul_le_mul_of_nonneg_left (abs_apply_le_norm v k) hε_pos.le
        linarith [abs_sub (a k - u * v k) (ε * s * v k), hεT k hkT]
    exact absurd (hmin (u + ε * s)) (not_le.mpr hlt)

private lemma exists_chebyshev_scalar_minimizer (hn : 1 < n) (a : Fin n → ℝ)
    {v : Fin n → ℝ} (hv : IsChebyshevVec v) :
    ∃ t : ℝ, ∀ u : ℝ, ‖a - t • v‖ ≤ ‖a - u • v‖ := by
  have hv_pos : 0 < ‖v‖ := hv.norm_pos (by omega)
  set M := 2 * ‖a‖ / ‖v‖
  have hM : 0 ≤ M := div_nonneg (mul_nonneg zero_le_two (norm_nonneg a)) hv_pos.le
  obtain ⟨t, -, ht_min⟩ := isCompact_Icc.exists_isMinOn (s := Set.Icc (-M) M)
    ⟨0, neg_nonpos.mpr hM, hM⟩
    (Continuous.continuousOn (f := fun u : ℝ ↦ ‖a - u • v‖) (by fun_prop))
  refine ⟨t, fun u ↦ ?_⟩
  by_cases hu : u ∈ Set.Icc (-M) M
  · exact ht_min hu
  · have hu_abs : M < |u| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
      rcases hu with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · exact h2.trans_le (le_abs_self u)
    have hmul : 2 * ‖a‖ < |u| * ‖v‖ := (div_lt_iff₀ hv_pos).mp hu_abs
    have ht0 : ‖a - t • v‖ ≤ ‖a‖ := by simpa using (ht_min ⟨neg_nonpos.mpr hM, hM⟩)
    have hrev : ‖u • v‖ - ‖a‖ ≤ ‖a - u • v‖ := norm_sub_rev a (u • v) ▸ norm_sub_norm_le _ _
    rw [norm_smul, Real.norm_eq_abs] at hrev
    linarith

/-- For `1 < n` and a Chebyshev vector `v : Fin n → ℝ`, there exists a unique scalar `t : ℝ`
minimizing `u ↦ ‖a - u • v‖`. -/
theorem existsUnique_chebyshev_scalar_approx (hn : 1 < n) (a : Fin n → ℝ)
    {v : Fin n → ℝ} (hv : IsChebyshevVec v) :
    ∃! t : ℝ, ‖a - t • v‖ = sInf ((fun u : ℝ ↦ ‖a - u • v‖) '' Set.univ) := by
  obtain ⟨t, ht⟩ := exists_chebyshev_scalar_minimizer hn a hv
  have ht_sInf : ‖a - t • v‖ = sInf ((fun u : ℝ ↦ ‖a - u • v‖) '' Set.univ) :=
    le_antisymm (le_csInf ⟨_, ⟨t, Set.mem_univ t, rfl⟩⟩ (by rintro _ ⟨u, -, rfl⟩; exact ht u))
      (csInf_le (bddBelow_norm_sub_smul a v) ⟨t, Set.mem_univ t, rfl⟩)
  have hAlt := hasScalarAlternance_of_forall_norm_le hn hv ht
  refine ⟨t, ht_sInf, fun u hu ↦ by_contra fun hne ↦ ?_⟩
  linarith [norm_sub_lt_of_hasScalarAlternance hv hAlt hne]

/-- The optimal Chebyshev scalar multiplier $\mu(a, v)$ minimizing `u ↦ ‖a - u • v‖` when
`1 < n` and `v` is a Chebyshev vector, and `0` outside that domain. -/
noncomputable def chebyshevMu (a v : Fin n → ℝ) : ℝ :=
  @dite ℝ (1 < n ∧ IsChebyshevVec v) (Classical.propDecidable _)
    (fun h ↦ (existsUnique_chebyshev_scalar_approx h.1 a h.2).choose) (fun _ ↦ 0)

theorem chebyshevMu_def (a v : Fin n → ℝ) :
    chebyshevMu a v = @dite ℝ (1 < n ∧ IsChebyshevVec v) (Classical.propDecidable _)
      (fun h ↦ (existsUnique_chebyshev_scalar_approx h.1 a h.2).choose) (fun _ ↦ 0) := by rfl

theorem norm_sub_chebyshevMu_smul_eq_sInf (hn : 1 < n) (a : Fin n → ℝ)
    {v : Fin n → ℝ} (hv : IsChebyshevVec v) :
    ‖a - chebyshevMu a v • v‖ = sInf ((fun u : ℝ ↦ ‖a - u • v‖) '' Set.univ) := by
  have h : 1 < n ∧ IsChebyshevVec v := ⟨hn, hv⟩
  have heq : chebyshevMu a v = (existsUnique_chebyshev_scalar_approx h.1 a h.2).choose := by
    simp [chebyshevMu, h]
  exact heq ▸ (existsUnique_chebyshev_scalar_approx h.1 a h.2).choose_spec.1

theorem norm_sub_chebyshevMu_smul_le (hn : 1 < n) (a : Fin n → ℝ)
    {v : Fin n → ℝ} (hv : IsChebyshevVec v) (u : ℝ) :
    ‖a - chebyshevMu a v • v‖ ≤ ‖a - u • v‖ := by
  rw [norm_sub_chebyshevMu_smul_eq_sInf hn a hv]
  exact csInf_le (bddBelow_norm_sub_smul a v) ⟨u, Set.mem_univ u, rfl⟩

theorem eq_chebyshevMu_iff_norm_eq_sInf (hn : 1 < n) (a : Fin n → ℝ)
    {v : Fin n → ℝ} (hv : IsChebyshevVec v) (u : ℝ) :
    u = chebyshevMu a v ↔ ‖a - u • v‖ = sInf ((fun t : ℝ ↦ ‖a - t • v‖) '' Set.univ) := by
  have h : 1 < n ∧ IsChebyshevVec v := ⟨hn, hv⟩
  have heq : chebyshevMu a v = (existsUnique_chebyshev_scalar_approx h.1 a h.2).choose := by
    simp [chebyshevMu, h]
  refine ⟨fun hu ↦ hu ▸ norm_sub_chebyshevMu_smul_eq_sInf hn a hv, fun hu ↦ ?_⟩
  exact heq ▸ (existsUnique_chebyshev_scalar_approx h.1 a h.2).choose_spec.2 u hu

theorem eq_chebyshevMu_iff_forall_norm_le (hn : 1 < n) (a : Fin n → ℝ)
    {v : Fin n → ℝ} (hv : IsChebyshevVec v) (u : ℝ) :
    u = chebyshevMu a v ↔ ∀ w : ℝ, ‖a - u • v‖ ≤ ‖a - w • v‖ := by
  rw [eq_chebyshevMu_iff_norm_eq_sInf hn a hv]
  refine ⟨fun hu w ↦ hu ▸ csInf_le (bddBelow_norm_sub_smul a v) ⟨w, Set.mem_univ w, rfl⟩,
    fun hle ↦ le_antisymm ?_ (csInf_le (bddBelow_norm_sub_smul a v) ⟨u, Set.mem_univ u, rfl⟩)⟩
  exact le_csInf ⟨_, ⟨u, Set.mem_univ u, rfl⟩⟩ (by rintro _ ⟨w, -, rfl⟩; exact hle w)

/-- Strict uniqueness of the scalar Chebyshev minimizer: for any `u ≠ chebyshevMu a v`, the
residual norm at `chebyshevMu a v` is strictly smaller than at `u`. -/
theorem norm_sub_chebyshevMu_smul_lt_of_ne (hn : 1 < n) (a : Fin n → ℝ)
    {v : Fin n → ℝ} (hv : IsChebyshevVec v) {u : ℝ} (hu : u ≠ chebyshevMu a v) :
    ‖a - chebyshevMu a v • v‖ < ‖a - u • v‖ :=
  norm_sub_lt_of_hasScalarAlternance hv
    (hasScalarAlternance_of_forall_norm_le hn hv (norm_sub_chebyshevMu_smul_le hn a hv)) hu

/-- One-dimensional alternance characterization of `chebyshevMu a v`: for `1 < n` and Chebyshev
`v`, `u = chebyshevMu a v` holds if and only if two distinct coordinates attain `‖a - u • v‖`
with opposite signs of `v_k (a_k - u v_k)`. -/
theorem eq_chebyshevMu_iff_exists_alternance (hn : 1 < n) (a : Fin n → ℝ)
    {v : Fin n → ℝ} (hv : IsChebyshevVec v) (u : ℝ) :
    u = chebyshevMu a v ↔
      ∃ i j : Fin n, i ≠ j ∧ |a i - u * v i| = ‖a - u • v‖ ∧ |a j - u * v j| = ‖a - u • v‖ ∧
        Real.sign (v i * (a i - u * v i)) = -Real.sign (v j * (a j - u * v j)) := by
  rw [eq_chebyshevMu_iff_forall_norm_le hn a hv]
  refine ⟨hasScalarAlternance_of_forall_norm_le hn hv, fun hAlt w ↦ ?_⟩
  exact if hw : w = u then hw ▸ le_rfl else (norm_sub_lt_of_hasScalarAlternance hv hAlt hw).le

theorem exists_alternance_chebyshevMu (hn : 1 < n) (a : Fin n → ℝ)
    {v : Fin n → ℝ} (hv : IsChebyshevVec v) :
    ∃ i j : Fin n, i ≠ j ∧
      |a i - chebyshevMu a v * v i| = ‖a - chebyshevMu a v • v‖ ∧
      |a j - chebyshevMu a v * v j| = ‖a - chebyshevMu a v • v‖ ∧
      Real.sign (v i * (a i - chebyshevMu a v * v i)) =
        -Real.sign (v j * (a j - chebyshevMu a v * v j)) :=
  (eq_chebyshevMu_iff_exists_alternance hn a hv (chebyshevMu a v)).mp rfl

/-- Scaling the second argument of `chebyshevMu` by `c ≠ 0` scales the optimal multiplier by
`c⁻¹`. -/
theorem chebyshevMu_smul_right (a v : Fin n → ℝ) {c : ℝ} (hc : c ≠ 0) :
    chebyshevMu a (c • v) = c⁻¹ * chebyshevMu a v := by
  by_cases h : 1 < n ∧ IsChebyshevVec v
  · obtain ⟨hn, hv⟩ := h
    symm
    rw [eq_chebyshevMu_iff_forall_norm_le hn a (hv.smul hc)]
    intro w
    have h1 : (c⁻¹ * chebyshevMu a v) • (c • v) = chebyshevMu a v • v := by
      rw [smul_smul]; congr 1; field_simp
    rw [h1, smul_smul]
    exact norm_sub_chebyshevMu_smul_le hn a hv (w * c)
  · have hc' : ¬ (1 < n ∧ IsChebyshevVec (c • v)) := fun ⟨hn, hcv⟩ ↦
      h ⟨hn, by simpa [inv_smul_smul₀ hc] using hcv.smul (inv_ne_zero hc)⟩
    have h1 : chebyshevMu a v = 0 := by simp [chebyshevMu, h]
    have h2 : chebyshevMu a (c • v) = 0 := by simp [chebyshevMu, hc']
    rw [h1, h2, mul_zero]

@[simp]
theorem chebyshevMu_neg_right (a v : Fin n → ℝ) : chebyshevMu a (-v) = -chebyshevMu a v := by
  simpa using chebyshevMu_smul_right a v (c := -1) (by norm_num)

/-- Upper bound `|chebyshevMu a v| ≤ 2 * ‖a‖ / ‖v‖` for `1 < n` and Chebyshev `v`. -/
theorem abs_chebyshevMu_le_two_norm_div_norm (hn : 1 < n) (a : Fin n → ℝ)
    {v : Fin n → ℝ} (hv : IsChebyshevVec v) : |chebyshevMu a v| ≤ 2 * ‖a‖ / ‖v‖ := by
  have hv_pos : 0 < ‖v‖ := hv.norm_pos (by omega)
  rw [le_div_iff₀ hv_pos]
  have h0 : ‖a - chebyshevMu a v • v‖ ≤ ‖a‖ := by
    simpa using norm_sub_chebyshevMu_smul_le hn a hv 0
  have hrev : ‖chebyshevMu a v • v‖ - ‖a‖ ≤ ‖a - chebyshevMu a v • v‖ :=
    norm_sub_rev a _ ▸ norm_sub_norm_le _ _
  rw [norm_smul, Real.norm_eq_abs] at hrev
  linarith

/-- Joint continuity of `(a, v) ↦ chebyshevMu a v` on `Set.univ ×ˢ chebyshevVecSet n` for
`1 < n`. -/
theorem continuousOn_chebyshevMu (hn : 1 < n) :
    ContinuousOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ chebyshevMu p.1 p.2)
      (Set.univ ×ˢ chebyshevVecSet n) := by
  have hOpen : IsOpen ((Set.univ : Set (Fin n → ℝ)) ×ˢ chebyshevVecSet n) :=
    IsOpen.prod isOpen_univ (isOpen_chebyshevVecSet n)
  rw [hOpen.continuousOn_iff]
  rintro ⟨a, v⟩ ⟨-, hv⟩
  rw [mem_chebyshevVecSet_iff] at hv
  rw [ContinuousAt]
  have hv_pos : 0 < ‖v‖ := hv.norm_pos (by omega)
  set M := 2 * (‖a‖ + 1) / (‖v‖ / 2)
  have hEvCheb : ∀ᶠ p : (Fin n → ℝ) × (Fin n → ℝ) in nhds (a, v), IsChebyshevVec p.2 :=
    ((isOpen_chebyshevVecSet n).preimage continuous_snd).mem_nhds hv
  have hEvA : ∀ᶠ p : (Fin n → ℝ) × (Fin n → ℝ) in nhds (a, v), ‖p.1‖ < ‖a‖ + 1 :=
    (isOpen_Iio.preimage continuous_fst.norm).mem_nhds (lt_add_one ‖a‖)
  have hEvV : ∀ᶠ p : (Fin n → ℝ) × (Fin n → ℝ) in nhds (a, v), ‖v‖ / 2 < ‖p.2‖ :=
    (isOpen_Ioi.preimage continuous_snd.norm).mem_nhds (half_lt_self hv_pos)
  refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt (s := Set.Icc (-M) M) ?_ ?_
  · filter_upwards [hEvCheb, hEvA, hEvV] with p hp_cheb hp_a hp_v
    exact abs_le.mp ((abs_chebyshevMu_le_two_norm_div_norm hn p.1 hp_cheb).trans
      (div_le_div₀ (by positivity) (by linarith) (half_pos hv_pos) hp_v.le))
  · intro t _ ht
    rw [eq_chebyshevMu_iff_forall_norm_le hn a hv]
    intro u
    set g : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun p ↦ chebyshevMu p.1 p.2
    let F := nhds (a, v) ⊓ Filter.comap g (nhds t)
    have hNeBot : Filter.NeBot F := by
      rwa [MapClusterPt, ClusterPt, inf_comm, ← Filter.push_pull, Filter.map_neBot_iff] at ht
    have hp1 : Filter.Tendsto Prod.fst F (nhds a) :=
      (continuous_fst.tendsto (a, v)).mono_left inf_le_left
    have hp2 : Filter.Tendsto Prod.snd F (nhds v) :=
      (continuous_snd.tendsto (a, v)).mono_left inf_le_left
    have hg_tendsto : Filter.Tendsto g F (nhds t) := Filter.tendsto_comap.mono_left inf_le_right
    exact le_of_tendsto_of_tendsto (hp1.sub (hg_tendsto.smul hp2)).norm
      (hp1.sub (hp2.const_smul u)).norm
      ((hEvCheb.filter_mono inf_le_left).mono fun p hp ↦
        norm_sub_chebyshevMu_smul_le hn p.1 hp u)

/-! ### Part 3: Dominant index $\chi(a)$, gap $\delta(a)$, and preservation characterization -/

/-- The dominant coordinate index $\chi(a)$ of `a : Fin n → ℝ` (`[NeZero n]`): when `a` is
alternance-free, `maxAbsIdx a` is the unique coordinate `i` with `|a i| = ‖a‖`. -/
noncomputable def maxAbsIdx [NeZero n] (a : Fin n → ℝ) : Fin n :=
  @dite (Fin n) (IsAlternanceFree a) (Classical.propDecidable _)
    (fun h ↦ ((isAlternanceFree_def a).mp h).choose) (fun _ ↦ ⟨0, NeZero.pos n⟩)

theorem maxAbsIdx_def [NeZero n] (a : Fin n → ℝ) :
    maxAbsIdx a = @dite (Fin n) (IsAlternanceFree a) (Classical.propDecidable _)
      (fun h ↦ ((isAlternanceFree_def a).mp h).choose) (fun _ ↦ ⟨0, NeZero.pos n⟩) := by rfl

theorem IsAlternanceFree.maxAbsIdx_eq_choose [NeZero n] {a : Fin n → ℝ}
    (ha : IsAlternanceFree a) : maxAbsIdx a = ((isAlternanceFree_def a).mp ha).choose := by
  simp [maxAbsIdx, ha]

theorem IsAlternanceFree.abs_maxAbsIdx_eq_norm [NeZero n] {a : Fin n → ℝ}
    (ha : IsAlternanceFree a) : |a (maxAbsIdx a)| = ‖a‖ := by
  rw [IsAlternanceFree.maxAbsIdx_eq_choose ha]
  exact ((isAlternanceFree_def a).mp ha).choose_spec.1

theorem IsAlternanceFree.abs_eq_norm_iff [NeZero n] {a : Fin n → ℝ}
    (ha : IsAlternanceFree a) (j : Fin n) : |a j| = ‖a‖ ↔ j = maxAbsIdx a :=
  ⟨fun hj ↦ (IsAlternanceFree.maxAbsIdx_eq_choose ha).symm ▸
    ((isAlternanceFree_def a).mp ha).choose_spec.2 j hj,
    fun hj ↦ hj ▸ ha.abs_maxAbsIdx_eq_norm⟩

theorem IsAlternanceFree.abs_lt_of_ne [NeZero n] {a : Fin n → ℝ}
    (ha : IsAlternanceFree a) {j : Fin n} (hj : j ≠ maxAbsIdx a) :
    |a j| < |a (maxAbsIdx a)| := by
  rw [ha.abs_maxAbsIdx_eq_norm]
  exact lt_of_le_of_ne (abs_apply_le_norm a j) (mt (ha.abs_eq_norm_iff j).mp hj)

theorem IsAlternanceFree.apply_maxAbsIdx_ne_zero [NeZero n] (hn : 1 < n) {a : Fin n → ℝ}
    (ha : IsAlternanceFree a) : a (maxAbsIdx a) ≠ 0 := fun h0 ↦ by
  have hpos := ha.norm_pos hn
  rw [← ha.abs_maxAbsIdx_eq_norm, h0, abs_zero] at hpos
  exact lt_irrefl 0 hpos

theorem erase_maxAbsIdx_nonempty [NeZero n] (hn : 1 < n) (a : Fin n → ℝ) :
    (Finset.univ.erase (maxAbsIdx a)).Nonempty :=
  Finset.card_pos.mp (by simp; omega)

/-- The Chebyshev gap $\delta(a) = \|a\|_\infty - \max_{j \ne \chi(a)} |a_j|$ of `a : Fin n → ℝ`
(equal to `0` when `n ≤ 1`). -/
noncomputable def chebyshevGap (a : Fin n → ℝ) : ℝ :=
  if hn : 0 < n then
    have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    if h : (Finset.univ.erase (maxAbsIdx a)).Nonempty then
      ‖a‖ - (Finset.univ.erase (maxAbsIdx a)).sup' h (fun j ↦ |a j|)
    else 0
  else 0

theorem chebyshevGap_def (a : Fin n → ℝ) :
    chebyshevGap a =
      if hn : 0 < n then
        have : NeZero n := ⟨Nat.ne_of_gt hn⟩
        if h : (Finset.univ.erase (maxAbsIdx a)).Nonempty then
          ‖a‖ - (Finset.univ.erase (maxAbsIdx a)).sup' h (fun j ↦ |a j|)
        else 0
      else 0 := by rfl

theorem chebyshevGap_eq_sub_sup' [NeZero n] (a : Fin n → ℝ)
    (h : (Finset.univ.erase (maxAbsIdx a)).Nonempty) :
    chebyshevGap a = ‖a‖ - (Finset.univ.erase (maxAbsIdx a)).sup' h (fun j ↦ |a j|) := by
  have hn : 0 < n := NeZero.pos n
  simp [chebyshevGap, hn, h]

theorem IsAlternanceFree.chebyshevGap_pos (hn : 1 < n) {a : Fin n → ℝ}
    (ha : IsAlternanceFree a) : 0 < chebyshevGap a := by
  have : NeZero n := ⟨by omega⟩
  rw [chebyshevGap_eq_sub_sup' a (erase_maxAbsIdx_nonempty hn a), sub_pos, Finset.sup'_lt_iff]
  exact fun j hj ↦ ha.abs_maxAbsIdx_eq_norm ▸ ha.abs_lt_of_ne (Finset.ne_of_mem_erase hj)

theorem chebyshevGap_le_abs_maxAbsIdx_sub [NeZero n] (hn : 1 < n) {a : Fin n → ℝ}
    (ha : IsAlternanceFree a) {j : Fin n} (hj : j ≠ maxAbsIdx a) :
    chebyshevGap a ≤ |a (maxAbsIdx a)| - |a j| := by
  rw [chebyshevGap_eq_sub_sup' a (erase_maxAbsIdx_nonempty hn a), ha.abs_maxAbsIdx_eq_norm]
  linarith [Finset.le_sup' (fun k : Fin n ↦ |a k|) (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)]

/-- For `1 < n`, `chebyshevMu a v ≠ 0` holds for every Chebyshev vector `v` if and only if `a` is
alternance-free. -/
theorem forall_chebyshevMu_ne_zero_iff_isAlternanceFree (hn : 1 < n) (a : Fin n → ℝ) :
    (∀ v : Fin n → ℝ, IsChebyshevVec v → chebyshevMu a v ≠ 0) ↔ IsAlternanceFree a := by
  constructor
  · intro hall
    obtain ⟨i, hi⟩ := exists_abs_eq_norm (by omega) a
    refine ⟨i, hi, fun j (hj : |a j| = ‖a‖) ↦ by_contra fun hji ↦ ?_⟩
    rcases eq_or_lt_of_le (norm_nonneg a) with ha0 | hapos
    · let v : Fin n → ℝ := fun _ ↦ 1
      have hv : IsChebyshevVec v := fun _ ↦ one_ne_zero
      have hai : a i = 0 := abs_eq_zero.mp (hi.trans ha0.symm)
      have haj : a j = 0 := abs_eq_zero.mp (hj.trans ha0.symm)
      have h0 : (0 : ℝ) = chebyshevMu a v :=
        (eq_chebyshevMu_iff_exists_alternance hn a hv 0).mpr
          ⟨i, j, Ne.symm hji, by simp [hi], by simp [hj], by simp [hai, haj]⟩
      exact hall v hv h0.symm
    · have hai_ne : a i ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hi; linarith
      have haj_ne : a j ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hj; linarith
      let v : Fin n → ℝ := fun k ↦ if k = i then a i else if k = j then -a j else 1
      have hv : IsChebyshevVec v := fun k ↦ by
        dsimp only [v]
        split_ifs <;> [exact hai_ne; exact neg_ne_zero.mpr haj_ne; exact one_ne_zero]
      have h0 : (0 : ℝ) = chebyshevMu a v := by
        rw [eq_chebyshevMu_iff_exists_alternance hn a hv 0]
        refine ⟨i, j, Ne.symm hji, by simp [hi], by simp [hj], ?_⟩
        have hvi : v i = a i := by simp [v]
        have hvj : v j = -a j := by simp [v, hji]
        rw [zero_mul, sub_zero, zero_mul, sub_zero, hvi, hvj, neg_mul,
          Real.sign_of_pos (mul_self_pos.mpr hai_ne),
          Real.sign_of_neg (neg_lt_zero.mpr (mul_self_pos.mpr haj_ne)), neg_neg]
      exact hall v hv h0.symm
  · intro ha v hv hmu0
    obtain ⟨i, j, hij, hi, hj, -⟩ := exists_alternance_chebyshevMu hn a hv
    rw [hmu0, zero_mul, sub_zero, zero_smul, sub_zero] at hi hj
    obtain ⟨k, -, hk⟩ := ha
    exact hij ((hk i hi).trans (hk j hj).symm)

private lemma sign_eq_sign_of_mul_pos {x y : ℝ} (hxy : 0 < x * y) : Real.sign x = Real.sign y := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, Real.sign_of_neg (by nlinarith)]
  · simp at hxy
  · rw [Real.sign_of_pos hx, Real.sign_of_pos (by nlinarith)]

/-- For `1 < n`, alternance-free `a`, and Chebyshev `v`, `Real.sign (chebyshevMu a v)` equals
`Real.sign (a (maxAbsIdx a) * v (maxAbsIdx a))`. -/
theorem sign_chebyshevMu_eq [NeZero n] (hn : 1 < n) {a v : Fin n → ℝ}
    (ha : IsAlternanceFree a) (hv : IsChebyshevVec v) :
    Real.sign (chebyshevMu a v) = Real.sign (a (maxAbsIdx a) * v (maxAbsIdx a)) := by
  have hmu_ne := (forall_chebyshevMu_ne_zero_iff_isAlternanceFree hn a).mpr ha v hv
  have hlt : ‖a - chebyshevMu a v • v‖ < ‖a‖ := by
    simpa using norm_sub_chebyshevMu_smul_lt_of_ne hn a hv hmu_ne.symm
  set i₀ := maxAbsIdx a
  have habs_lt : |a i₀ - chebyshevMu a v * v i₀| < |a i₀| :=
    (abs_apply_le_norm (a - chebyshevMu a v • v) i₀).trans_lt
      (hlt.trans_eq ha.abs_maxAbsIdx_eq_norm.symm)
  have hsq : (a i₀ - chebyshevMu a v * v i₀) ^ 2 < (a i₀) ^ 2 := sq_lt_sq.mpr habs_lt
  exact sign_eq_sign_of_mul_pos (by nlinarith [sq_nonneg (chebyshevMu a v * v i₀)])

/-- Lower bound `chebyshevGap a / (2 * ‖v‖) ≤ |chebyshevMu a v|` for `1 < n`, alternance-free `a`,
and Chebyshev `v`. -/
theorem chebyshevGap_div_two_norm_le_abs_chebyshevMu (hn : 1 < n) {a v : Fin n → ℝ}
    (ha : IsAlternanceFree a) (hv : IsChebyshevVec v) :
    chebyshevGap a / (2 * ‖v‖) ≤ |chebyshevMu a v| := by
  have : NeZero n := ⟨by omega⟩
  have hv_pos : 0 < ‖v‖ := hv.norm_pos (by omega)
  rw [div_le_iff₀ (by positivity)]
  obtain ⟨i, j, hij, hi, hj, -⟩ := exists_alternance_chebyshevMu hn a hv
  obtain ⟨k, hk_ne, hk_eq⟩ : ∃ k : Fin n, k ≠ maxAbsIdx a ∧
      |a k - chebyshevMu a v * v k| = ‖a - chebyshevMu a v • v‖ :=
    if hi_eq : i = maxAbsIdx a then ⟨j, fun hj_eq ↦ hij (hi_eq.trans hj_eq.symm), hj⟩
    else ⟨i, hi_eq, hi⟩
  set i₀ := maxAbsIdx a
  set t := chebyshevMu a v
  have hcmp : |a i₀ - t * v i₀| ≤ |a k - t * v k| := hk_eq ▸ abs_apply_le_norm (a - t • v) i₀
  have hlow : |a i₀| - |t| * |v i₀| ≤ |a i₀ - t * v i₀| := by
    simpa only [abs_mul] using abs_sub_abs_le_abs_sub (a i₀) (t * v i₀)
  have hhigh : |a k - t * v k| ≤ |a k| + |t| * |v k| := by
    simpa only [abs_mul] using abs_sub (a k) (t * v k)
  nlinarith [chebyshevGap_le_abs_maxAbsIdx_sub hn ha hk_ne, abs_apply_le_norm v i₀,
    abs_apply_le_norm v k, abs_nonneg t]

/-- Combined sign identity and two-sided magnitude bounds for `chebyshevMu a v` when `1 < n`,
`a` is alternance-free, and `v` is Chebyshev. -/
theorem preserve_chebyshev_sign_and_bounds [NeZero n] (hn : 1 < n) {a v : Fin n → ℝ}
    (ha : IsAlternanceFree a) (hv : IsChebyshevVec v) :
    Real.sign (chebyshevMu a v) = Real.sign (a (maxAbsIdx a) * v (maxAbsIdx a)) ∧
      chebyshevGap a / (2 * ‖v‖) ≤ |chebyshevMu a v| ∧
      |chebyshevMu a v| ≤ 2 * ‖a‖ / ‖v‖ :=
  ⟨sign_chebyshevMu_eq hn ha hv, chebyshevGap_div_two_norm_le_abs_chebyshevMu hn ha hv,
    abs_chebyshevMu_le_two_norm_div_norm hn a hv⟩

end Vectors

/-! ### Part 4: Alternating minimization maps $\phi, \psi$, $\mathrm{PC}_{m,n}$, and genericity -/

section Matrices

variable {m n : ℕ}

/-- Row-wise Chebyshev minimization operator $\phi(A, v)$ with coordinates
`i ↦ chebyshevMu (A i) v`. -/
noncomputable def chebyshevPhi (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) : Fin m → ℝ :=
  fun i ↦ chebyshevMu (A i) v

/-- Column-wise Chebyshev minimization operator $\psi(A, u)$ with coordinates
`j ↦ chebyshevMu (Aᵀ j) u`. -/
noncomputable def chebyshevPsi (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) : Fin n → ℝ :=
  fun j ↦ chebyshevMu (Aᵀ j) u

theorem chebyshevPhi_def (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    chebyshevPhi A v = fun i ↦ chebyshevMu (A i) v := by rfl

theorem chebyshevPsi_def (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) :
    chebyshevPsi A u = fun j ↦ chebyshevMu (Aᵀ j) u := by rfl

@[simp, grind =]
theorem chebyshevPhi_apply (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) (i : Fin m) :
    chebyshevPhi A v i = chebyshevMu (A i) v := by rfl

@[simp, grind =]
theorem chebyshevPsi_apply (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (j : Fin n) :
    chebyshevPsi A u j = chebyshevMu (Aᵀ j) u := by rfl

@[grind =]
theorem chebyshevPsi_eq_chebyshevPhi_transpose (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) :
    chebyshevPsi A u = chebyshevPhi Aᵀ u := by rfl

private lemma row_sub_vecMulVec (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ)
    (i : Fin m) : (A - vecMulVec u v) i = A i - u i • v := by ext j; simp [vecMulVec_apply]

theorem norm_sub_vecMulVec_chebyshevPhi_le (hn : 1 < n) (A : Matrix (Fin m) (Fin n) ℝ)
    {v : Fin n → ℝ} (hv : IsChebyshevVec v) (u : Fin m → ℝ) :
    ‖A - vecMulVec (chebyshevPhi A v) v‖ ≤ ‖A - vecMulVec u v‖ := by
  rw [Matrix.norm_def, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  rw [row_sub_vecMulVec, chebyshevPhi_apply]
  refine (norm_sub_chebyshevMu_smul_le hn (A i) hv (u i)).trans ?_
  rw [← row_sub_vecMulVec, Matrix.norm_def]
  exact norm_le_pi_norm (fun k ↦ (A - vecMulVec u v) k) i

/-- For `1 < n` and Chebyshev `v`, `‖A - vecMulVec (chebyshevPhi A v) v‖` equals the infimum of
`‖A - vecMulVec u v‖` over `u : Fin m → ℝ`. -/
theorem norm_sub_vecMulVec_chebyshevPhi_eq_sInf (hn : 1 < n) (A : Matrix (Fin m) (Fin n) ℝ)
    {v : Fin n → ℝ} (hv : IsChebyshevVec v) :
    ‖A - vecMulVec (chebyshevPhi A v) v‖ =
      sInf ((fun u : Fin m → ℝ ↦ ‖A - vecMulVec u v‖) '' Set.univ) :=
  le_antisymm
    (le_csInf ⟨_, ⟨chebyshevPhi A v, Set.mem_univ _, rfl⟩⟩
      (by rintro _ ⟨u, -, rfl⟩; exact norm_sub_vecMulVec_chebyshevPhi_le hn A hv u))
    (csInf_le ⟨0, by rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _⟩
      ⟨chebyshevPhi A v, Set.mem_univ _, rfl⟩)

theorem norm_sub_vecMulVec_chebyshevPsi_le (hm : 1 < m) (A : Matrix (Fin m) (Fin n) ℝ)
    {u : Fin m → ℝ} (hu : IsChebyshevVec u) (v : Fin n → ℝ) :
    ‖A - vecMulVec u (chebyshevPsi A u)‖ ≤ ‖A - vecMulVec u v‖ := by
  rw [← norm_transpose (A - vecMulVec u (chebyshevPsi A u)),
    ← norm_transpose (A - vecMulVec u v), transpose_sub, transpose_sub,
    transpose_vecMulVec, transpose_vecMulVec, chebyshevPsi_eq_chebyshevPhi_transpose]
  exact norm_sub_vecMulVec_chebyshevPhi_le hm Aᵀ hu v

/-- For `1 < m` and Chebyshev `u`, `‖A - vecMulVec u (chebyshevPsi A u)‖` equals the infimum of
`‖A - vecMulVec u v‖` over `v : Fin n → ℝ`. -/
theorem norm_sub_vecMulVec_chebyshevPsi_eq_sInf (hm : 1 < m) (A : Matrix (Fin m) (Fin n) ℝ)
    {u : Fin m → ℝ} (hu : IsChebyshevVec u) :
    ‖A - vecMulVec u (chebyshevPsi A u)‖ =
      sInf ((fun v : Fin n → ℝ ↦ ‖A - vecMulVec u v‖) '' Set.univ) :=
  le_antisymm
    (le_csInf ⟨_, ⟨chebyshevPsi A u, Set.mem_univ _, rfl⟩⟩
      (by rintro _ ⟨v, -, rfl⟩; exact norm_sub_vecMulVec_chebyshevPsi_le hm A hu v))
    (csInf_le ⟨0, by rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _⟩
      ⟨chebyshevPsi A u, Set.mem_univ _, rfl⟩)

theorem chebyshevPhi_smul_right (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ)
    {c : ℝ} (hc : c ≠ 0) : chebyshevPhi A (c • v) = c⁻¹ • chebyshevPhi A v := by
  ext i; exact chebyshevMu_smul_right (A i) v hc

@[simp]
theorem chebyshevPhi_neg_right (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    chebyshevPhi A (-v) = -chebyshevPhi A v := by ext i; exact chebyshevMu_neg_right (A i) v

theorem chebyshevPsi_smul_right (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ)
    {c : ℝ} (hc : c ≠ 0) : chebyshevPsi A (c • u) = c⁻¹ • chebyshevPsi A u := by
  ext j; exact chebyshevMu_smul_right (Aᵀ j) u hc

@[simp]
theorem chebyshevPsi_neg_right (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) :
    chebyshevPsi A (-u) = -chebyshevPsi A u := by ext j; exact chebyshevMu_neg_right (Aᵀ j) u

/-- Continuity of `chebyshevPhi A` on `chebyshevVecSet n` when `1 < n`. -/
theorem continuousOn_chebyshevPhi (hn : 1 < n) (A : Matrix (Fin m) (Fin n) ℝ) :
    ContinuousOn (chebyshevPhi A) (chebyshevVecSet n) := by
  rw [continuousOn_pi]
  intro i
  exact (continuousOn_chebyshevMu hn).comp
    (Continuous.continuousOn (f := fun v : Fin n → ℝ ↦ (A i, v)) (by fun_prop))
    (fun v hv ↦ ⟨Set.mem_univ (A i), hv⟩)

/-- Continuity of `chebyshevPsi A` on `chebyshevVecSet m` when `1 < m`. -/
theorem continuousOn_chebyshevPsi (hm : 1 < m) (A : Matrix (Fin m) (Fin n) ℝ) :
    ContinuousOn (chebyshevPsi A) (chebyshevVecSet m) := by
  rw [funext (chebyshevPsi_eq_chebyshevPhi_transpose A)]
  exact continuousOn_chebyshevPhi hm Aᵀ

/-- A matrix `A : Matrix (Fin m) (Fin n) ℝ` *preserves Chebyshev systems* if both `chebyshevPhi A`
and `chebyshevPsi A` map Chebyshev vectors to Chebyshev vectors. -/
def PreservesChebyshev (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  (∀ v : Fin n → ℝ, IsChebyshevVec v → IsChebyshevVec (chebyshevPhi A v)) ∧
    (∀ u : Fin m → ℝ, IsChebyshevVec u → IsChebyshevVec (chebyshevPsi A u))

theorem preservesChebyshev_def (A : Matrix (Fin m) (Fin n) ℝ) :
    PreservesChebyshev A ↔
      (∀ v : Fin n → ℝ, IsChebyshevVec v → IsChebyshevVec (chebyshevPhi A v)) ∧
        (∀ u : Fin m → ℝ, IsChebyshevVec u → IsChebyshevVec (chebyshevPsi A u)) := Iff.rfl

/-- The set $\mathrm{PC}_{m,n}$ of all `m × n` real matrices that preserve Chebyshev systems. -/
def preservesChebyshevSet (m n : ℕ) : Set (Matrix (Fin m) (Fin n) ℝ) := {A | PreservesChebyshev A}

@[simp, grind =]
theorem mem_preservesChebyshevSet_iff {A : Matrix (Fin m) (Fin n) ℝ} :
    A ∈ preservesChebyshevSet m n ↔ PreservesChebyshev A := Iff.rfl

theorem PreservesChebyshev.chebyshevPhi {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A)
    {v : Fin n → ℝ} (hv : IsChebyshevVec v) : IsChebyshevVec (Matrix.chebyshevPhi A v) :=
  hA.1 v hv

theorem PreservesChebyshev.chebyshevPsi {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A)
    {u : Fin m → ℝ} (hu : IsChebyshevVec u) : IsChebyshevVec (Matrix.chebyshevPsi A u) :=
  hA.2 u hu

@[simp]
theorem preservesChebyshev_transpose_iff {A : Matrix (Fin m) (Fin n) ℝ} :
    PreservesChebyshev Aᵀ ↔ PreservesChebyshev A := by
  simp only [preservesChebyshev_def, chebyshevPsi_eq_chebyshevPhi_transpose, transpose_transpose,
    and_comm]

/-- For `1 < m` and `1 < n`, a matrix `A` preserves Chebyshev systems if and only if all of its
rows and columns are alternance-free. -/
theorem preservesChebyshev_iff_row_col_isAlternanceFree (hm : 1 < m) (hn : 1 < n)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    PreservesChebyshev A ↔
      (∀ i : Fin m, IsAlternanceFree (A i)) ∧ (∀ j : Fin n, IsAlternanceFree (Aᵀ j)) := by
  rw [preservesChebyshev_def]
  have hrow : (∀ v : Fin n → ℝ, IsChebyshevVec v → IsChebyshevVec (chebyshevPhi A v)) ↔
      ∀ i : Fin m, IsAlternanceFree (A i) := by
    simp only [IsChebyshevVec, chebyshevPhi_apply,
      ← forall_chebyshevMu_ne_zero_iff_isAlternanceFree hn]
    exact ⟨fun h i v hv ↦ h v hv i, fun h v hv i ↦ h i v hv⟩
  have hcol : (∀ u : Fin m → ℝ, IsChebyshevVec u → IsChebyshevVec (chebyshevPsi A u)) ↔
      ∀ j : Fin n, IsAlternanceFree (Aᵀ j) := by
    simp only [IsChebyshevVec, chebyshevPsi_apply,
      ← forall_chebyshevMu_ne_zero_iff_isAlternanceFree hm]
    exact ⟨fun h j u hu ↦ h u hu j, fun h u hu j ↦ h j u hu⟩
  rw [hrow, hcol]

theorem PreservesChebyshev.row_isAlternanceFree (hn : 1 < n) {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : PreservesChebyshev A) (i : Fin m) : IsAlternanceFree (A i) :=
  (forall_chebyshevMu_ne_zero_iff_isAlternanceFree hn (A i)).mp fun v hv ↦ hA.1 v hv i

theorem PreservesChebyshev.col_isAlternanceFree (hm : 1 < m) {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : PreservesChebyshev A) (j : Fin n) : IsAlternanceFree (Aᵀ j) :=
  (forall_chebyshevMu_ne_zero_iff_isAlternanceFree hm (Aᵀ j)).mp fun u hu ↦ hA.2 u hu j

private lemma isAlternanceFree_iff_exists_forall_abs_lt {k : ℕ} (v : Fin k → ℝ) :
    IsAlternanceFree v ↔ ∃ i : Fin k, ∀ j : Fin k, j ≠ i → |v j| < |v i| := by
  constructor
  · intro hv
    have : NeZero k := ⟨by rintro rfl; obtain ⟨i, -⟩ := hv; exact Fin.elim0 i⟩
    exact ⟨maxAbsIdx v, fun j hj ↦ hv.abs_lt_of_ne hj⟩
  · rintro ⟨i, hi⟩
    have hnorm : |v i| = ‖v‖ := by
      refine le_antisymm (abs_apply_le_norm v i) ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr ?_)
      intro j; rw [Real.norm_eq_abs]
      exact if hji : j = i then hji ▸ le_rfl else (hi j hji).le
    exact ⟨i, hnorm, fun j hj ↦ by_contra fun hji ↦ (hi j hji).ne (hj.trans hnorm.symm)⟩

private lemma isOpen_setOf_isAlternanceFree (k : ℕ) :
    IsOpen {v : Fin k → ℝ | IsAlternanceFree v} := by
  have heq : {v : Fin k → ℝ | IsAlternanceFree v} =
      ⋃ i : Fin k, ⋂ (j : Fin k) (_ : j ≠ i), {v : Fin k → ℝ | |v j| < |v i|} := by
    ext v; simp [isAlternanceFree_iff_exists_forall_abs_lt]
  rw [heq]
  exact isOpen_iUnion fun i ↦ isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun _ ↦
    isOpen_lt (continuous_abs.comp (continuous_apply j)) (continuous_abs.comp (continuous_apply i))

/-- For `1 < m` and `1 < n`, the set $\mathrm{PC}_{m,n}$ of matrices preserving Chebyshev systems
is open. -/
theorem isOpen_preservesChebyshevSet (hm : 1 < m) (hn : 1 < n) :
    IsOpen (preservesChebyshevSet m n) := by
  have heq : preservesChebyshevSet m n =
      (⋂ i : Fin m, (fun A : Matrix (Fin m) (Fin n) ℝ ↦ A i) ⁻¹' {v | IsAlternanceFree v}) ∩
        (⋂ j : Fin n, (fun A : Matrix (Fin m) (Fin n) ℝ ↦ Aᵀ j) ⁻¹' {v | IsAlternanceFree v}) := by
    ext A; simp [preservesChebyshev_iff_row_col_isAlternanceFree hm hn]
  rw [heq]
  refine IsOpen.inter
    (isOpen_iInter_of_finite fun i ↦ (isOpen_setOf_isAlternanceFree n).preimage ?_)
    (isOpen_iInter_of_finite fun j ↦ (isOpen_setOf_isAlternanceFree m).preimage ?_)
  · exact continuous_pi fun j ↦ (continuous_apply j).comp (continuous_apply i)
  · exact continuous_pi fun i ↦ (continuous_apply j).comp (continuous_apply i)

private lemma volume_coord_hyperplane_eq_zero (x y : Fin n × Fin m) (hxy : x ≠ y) (s : ℝ) :
    MeasureTheory.volume {A : Matrix (Fin m) (Fin n) ℝ | A x.2 x.1 + s * A y.2 y.1 = 0} = 0 := by
  let e := TauCeti.matrixVecMeasurableEquiv (m := Fin m) (n := Fin n) (α := ℝ) 2
  let L : EuclideanSpace ℝ (Fin n × Fin m) →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ w.ofLp x + s * w.ofLp y
      map_add' := fun u v ↦ by simp; ring
      map_smul' := fun c u ↦ by simp; ring }
  have hker_ne_top : LinearMap.ker L ≠ ⊤ := by
    intro htop
    let w : EuclideanSpace ℝ (Fin n × Fin m) := WithLp.toLp 2 fun z ↦ if z = x then (1 : ℝ) else 0
    have hw : w ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at hw
    have hval : L w = 1 := by simp [L, w, hxy.symm]
    linarith
  have hvol_ker : MeasureTheory.volume (LinearMap.ker L : Set (EuclideanSpace ℝ (Fin n × Fin m))) =
      0 := MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume _ hker_ne_top
  have hclosed : IsClosed (LinearMap.ker L : Set (EuclideanSpace ℝ (Fin n × Fin m))) := by
    change IsClosed (L ⁻¹' {0})
    refine isClosed_singleton.preimage ?_
    change Continuous fun w : EuclideanSpace ℝ (Fin n × Fin m) ↦ w.ofLp x + s * w.ofLp y
    fun_prop
  have hpre : {A : Matrix (Fin m) (Fin n) ℝ | A x.2 x.1 + s * A y.2 y.1 = 0} =
      e ⁻¹' (LinearMap.ker L : Set (EuclideanSpace ℝ (Fin n × Fin m))) := by
    ext A; simp [e, L, Matrix.vec]
  rw [hpre, TauCeti.volume_preserving_matrixVecMeasurableEquiv.measure_preimage
    hclosed.measurableSet.nullMeasurableSet]
  exact hvol_ker

private lemma exists_pair_of_not_isAlternanceFree {k : ℕ} (hk : 1 < k) {v : Fin k → ℝ}
    (hv : ¬ IsAlternanceFree v) :
    ∃ a b : Fin k, a ≠ b ∧ ∃ s : Bool, v a + (if s then (1 : ℝ) else -1) * v b = 0 := by
  obtain ⟨a, ha⟩ := exists_abs_eq_norm (by omega) v
  obtain ⟨b, hba, hb⟩ : ∃ b : Fin k, b ≠ a ∧ |v b| = ‖v‖ := by
    by_contra hno; push Not at hno
    exact hv ⟨a, ha, fun b hb ↦ by_contra fun hne ↦ hno b hne hb⟩
  refine ⟨a, b, hba.symm, ?_⟩
  rcases abs_eq_abs.mp (ha.trans hb.symm) with heq | hneg
  · exact ⟨false, by simp only [Bool.false_eq_true, ↓reduceIte]; linarith⟩
  · exact ⟨true, by simp only [↓reduceIte]; linarith⟩

/-- For `1 < m` and `1 < n`, the complement of `preservesChebyshevSet m n` has Lebesgue measure
zero. -/
theorem volume_compl_preservesChebyshevSet (hm : 1 < m) (hn : 1 < n) :
    MeasureTheory.volume (preservesChebyshevSet m n)ᶜ = 0 := by
  let U : Set (Matrix (Fin m) (Fin n) ℝ) :=
    ⋃ (x : Fin n × Fin m) (y : Fin n × Fin m) (_ : x ≠ y) (b : Bool),
      {A : Matrix (Fin m) (Fin n) ℝ | A x.2 x.1 + (if b then (1 : ℝ) else -1) * A y.2 y.1 = 0}
  have hsub : (preservesChebyshevSet m n)ᶜ ⊆ U := by
    intro A hA
    rw [Set.mem_compl_iff, mem_preservesChebyshevSet_iff,
      preservesChebyshev_iff_row_col_isAlternanceFree hm hn, not_and_or] at hA
    rcases hA with hrow | hcol
    · push Not at hrow; obtain ⟨i, hi⟩ := hrow
      obtain ⟨j₁, j₂, hj, b, hb⟩ := exists_pair_of_not_isAlternanceFree hn hi
      exact Set.mem_iUnion.mpr ⟨(j₁, i), Set.mem_iUnion.mpr ⟨(j₂, i),
        Set.mem_iUnion.mpr ⟨fun h ↦ hj (Prod.mk.inj h).1, Set.mem_iUnion.mpr ⟨b, hb⟩⟩⟩⟩
    · push Not at hcol; obtain ⟨j, hj⟩ := hcol
      obtain ⟨i₁, i₂, hi, b, hb⟩ := exists_pair_of_not_isAlternanceFree hm hj
      exact Set.mem_iUnion.mpr ⟨(j, i₁), Set.mem_iUnion.mpr ⟨(j, i₂),
        Set.mem_iUnion.mpr ⟨fun h ↦ hi (Prod.mk.inj h).2, Set.mem_iUnion.mpr ⟨b, hb⟩⟩⟩⟩
  refine MeasureTheory.measure_mono_null hsub ?_
  exact MeasureTheory.measure_iUnion_null fun x ↦ MeasureTheory.measure_iUnion_null fun y ↦
    MeasureTheory.measure_iUnion_null fun hxy ↦ MeasureTheory.measure_iUnion_null fun b ↦
      volume_coord_hyperplane_eq_zero x y hxy (if b then 1 else -1)

/-- For `1 < m` and `1 < n`, the set `preservesChebyshevSet m n` is dense in
`Matrix (Fin m) (Fin n) ℝ`. -/
theorem dense_preservesChebyshevSet (hm : 1 < m) (hn : 1 < n) :
    Dense (preservesChebyshevSet m n) := by
  rw [dense_iff_inter_open]
  intro U hU ⟨A₀, hA₀⟩
  by_contra hEmpty
  rw [Set.not_nonempty_iff_eq_empty] at hEmpty
  have hsub : U ⊆ (preservesChebyshevSet m n)ᶜ :=
    Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr hEmpty)
  have hvolU : MeasureTheory.volume U = 0 :=
    MeasureTheory.measure_mono_null hsub (volume_compl_preservesChebyshevSet hm hn)
  let e := TauCeti.matrixVecMeasurableEquiv (m := Fin m) (n := Fin n) (α := ℝ) 2
  have hcont : Continuous e.symm := by
    have heq : (e.symm : EuclideanSpace ℝ (Fin n × Fin m) → Matrix (Fin m) (Fin n) ℝ) =
        fun x ↦ Matrix.of fun i j ↦ x.ofLp (j, i) := funext fun x ↦ by simp [e]
    rw [heq]; fun_prop
  have hOpenV : IsOpen (e.symm ⁻¹' U) := hU.preimage hcont
  have hpos : MeasureTheory.volume (e.symm ⁻¹' U) ≠ 0 :=
    hOpenV.measure_ne_zero _ ⟨e A₀, by simpa using hA₀⟩
  have heqU : U = e ⁻¹' (e.symm ⁻¹' U) := by ext A; simp
  rw [heqU, TauCeti.volume_preserving_matrixVecMeasurableEquiv.measure_preimage
    hOpenV.measurableSet.nullMeasurableSet] at hvolU
  exact hpos hvolU

/-! ### Part 5: Alternating minimization sequences, amplitude, and limit energy -/

/-- Canonical sequence `v^{(k)}` (`k ∈ ℕ`) generated by alternating minimization for `A` starting
from `v₀`. -/
noncomputable def altMinV (A : Matrix (Fin m) (Fin n) ℝ) (v₀ : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => v₀
  | k + 1 => chebyshevPsi A (chebyshevPhi A (altMinV A v₀ k))

/-- Canonical sequence `u^{(k)}` generated by alternating minimization for `A` starting from `v₀`,
indexed so that `altMinU A v₀ k = chebyshevPhi A (altMinV A v₀ (k - 1))` for `k ≥ 1`. -/
noncomputable def altMinU (A : Matrix (Fin m) (Fin n) ℝ) (v₀ : Fin n → ℝ) (k : ℕ) : Fin m → ℝ :=
  chebyshevPhi A (altMinV A v₀ (k - 1))

@[simp, grind =]
theorem altMinV_zero (A : Matrix (Fin m) (Fin n) ℝ) (v₀ : Fin n → ℝ) : altMinV A v₀ 0 = v₀ := by
  rfl

@[simp, grind =]
theorem altMinU_succ (A : Matrix (Fin m) (Fin n) ℝ) (v₀ : Fin n → ℝ) (k : ℕ) :
    altMinU A v₀ (k + 1) = chebyshevPhi A (altMinV A v₀ k) := by rfl

@[simp, grind =]
theorem altMinV_succ (A : Matrix (Fin m) (Fin n) ℝ) (v₀ : Fin n → ℝ) (k : ℕ) :
    altMinV A v₀ (k + 1) = chebyshevPsi A (altMinU A v₀ (k + 1)) := by rfl

theorem altMinU_def (A : Matrix (Fin m) (Fin n) ℝ) (v₀ : Fin n → ℝ) (k : ℕ) :
    altMinU A v₀ k = chebyshevPhi A (altMinV A v₀ (k - 1)) := by rfl

theorem altMinV_eq_chebyshevPsi (A : Matrix (Fin m) (Fin n) ℝ) (v₀ : Fin n → ℝ) {k : ℕ}
    (hk : 1 ≤ k) : altMinV A v₀ k = chebyshevPsi A (altMinU A v₀ k) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

theorem PreservesChebyshev.isChebyshevVec_altMinV {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : PreservesChebyshev A) {v₀ : Fin n → ℝ} (hv₀ : IsChebyshevVec v₀) (k : ℕ) :
    IsChebyshevVec (altMinV A v₀ k) := by
  induction k with
  | zero => exact hv₀
  | succ _ ih => exact hA.chebyshevPsi (hA.chebyshevPhi ih)

theorem PreservesChebyshev.isChebyshevVec_altMinU {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : PreservesChebyshev A) {v₀ : Fin n → ℝ} (hv₀ : IsChebyshevVec v₀) (k : ℕ) :
    IsChebyshevVec (altMinU A v₀ k) :=
  hA.chebyshevPhi (hA.isChebyshevVec_altMinV hv₀ (k - 1))

/-- Predicate asserting that `(uSeq, vSeq)` is obtained by the alternating minimization method for
`A` and initial vector `v₀` across `k ≥ 1`. -/
def IsAltMinSeq (A : Matrix (Fin m) (Fin n) ℝ) (v₀ : Fin n → ℝ)
    (uSeq : ℕ → Fin m → ℝ) (vSeq : ℕ → Fin n → ℝ) : Prop :=
  vSeq 0 = v₀ ∧ ∀ k ≥ 1, IsChebyshevVec (uSeq k) ∧ IsChebyshevVec (vSeq k) ∧
    uSeq k = chebyshevPhi A (vSeq (k - 1)) ∧ vSeq k = chebyshevPsi A (uSeq k)

theorem isAltMinSeq_def (A : Matrix (Fin m) (Fin n) ℝ) (v₀ : Fin n → ℝ)
    (uSeq : ℕ → Fin m → ℝ) (vSeq : ℕ → Fin n → ℝ) :
    IsAltMinSeq A v₀ uSeq vSeq ↔ vSeq 0 = v₀ ∧ ∀ k ≥ 1, IsChebyshevVec (uSeq k) ∧
      IsChebyshevVec (vSeq k) ∧ uSeq k = chebyshevPhi A (vSeq (k - 1)) ∧
        vSeq k = chebyshevPsi A (uSeq k) := Iff.rfl

theorem PreservesChebyshev.isAltMinSeq_altMinU_altMinV {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : PreservesChebyshev A) {v₀ : Fin n → ℝ} (hv₀ : IsChebyshevVec v₀) :
    IsAltMinSeq A v₀ (altMinU A v₀) (altMinV A v₀) :=
  ⟨by rfl, fun k hk ↦ ⟨hA.isChebyshevVec_altMinU hv₀ k, hA.isChebyshevVec_altMinV hv₀ k,
    by rfl, altMinV_eq_chebyshevPsi A v₀ hk⟩⟩

theorem IsAltMinSeq.vSeq_eq_altMinV {A : Matrix (Fin m) (Fin n) ℝ} {v₀ : Fin n → ℝ}
    {uSeq : ℕ → Fin m → ℝ} {vSeq : ℕ → Fin n → ℝ} (h : IsAltMinSeq A v₀ uSeq vSeq) :
    vSeq = altMinV A v₀ := by
  ext k i; induction k generalizing i with
  | zero => rw [h.1, altMinV_zero]
  | succ k ih =>
    obtain ⟨-, -, hu, hv⟩ := h.2 (k + 1) (by omega)
    rw [hv, hu, Nat.add_sub_cancel, funext ih, altMinV_succ, altMinU_succ]

theorem IsAltMinSeq.uSeq_eq_altMinU {A : Matrix (Fin m) (Fin n) ℝ} {v₀ : Fin n → ℝ}
    {uSeq : ℕ → Fin m → ℝ} {vSeq : ℕ → Fin n → ℝ} (h : IsAltMinSeq A v₀ uSeq vSeq)
    {k : ℕ} (hk : 1 ≤ k) : uSeq k = altMinU A v₀ k := by
  rw [(h.2 k hk).2.2.1, h.vSeq_eq_altMinV, altMinU_def]

/-- Existence and uniqueness of the alternating minimization sequences for `A ∈ PC_{m,n}` and
initial vector `v₀ ∈ Ch_n`. -/
theorem PreservesChebyshev.exists_isAltMinSeq {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : PreservesChebyshev A) {v₀ : Fin n → ℝ} (hv₀ : IsChebyshevVec v₀) :
    ∃ uSeq vSeq, IsAltMinSeq A v₀ uSeq vSeq ∧
      ∀ uSeq' vSeq', IsAltMinSeq A v₀ uSeq' vSeq' →
        vSeq' = vSeq ∧ ∀ k ≥ 1, uSeq' k = uSeq k :=
  ⟨altMinU A v₀, altMinV A v₀, hA.isAltMinSeq_altMinU_altMinV hv₀,
    fun _ _ h' ↦ ⟨h'.vSeq_eq_altMinV, fun _ hk ↦ h'.uSeq_eq_altMinU hk⟩⟩

/-- The *amplitude* $\mathrm{am}(v) = \|v\|_\infty / \min_i |v_i|$ of `v : Fin n → ℝ` (equal to `0`
when `n = 0`). -/
noncomputable def vecAmplitude (v : Fin n → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then ‖v‖ / Finset.univ.inf' h (fun i ↦ |v i|)
  else 0

theorem vecAmplitude_def (v : Fin n → ℝ) :
    vecAmplitude v = if h : (Finset.univ : Finset (Fin n)).Nonempty then
      ‖v‖ / Finset.univ.inf' h (fun i ↦ |v i|) else 0 := by rfl

theorem vecAmplitude_eq_div_inf' (v : Fin n → ℝ) (h : (Finset.univ : Finset (Fin n)).Nonempty) :
    vecAmplitude v = ‖v‖ / Finset.univ.inf' h (fun i ↦ |v i|) := by simp [vecAmplitude, h]

private lemma IsChebyshevVec.inf'_abs_pos {v : Fin n → ℝ} (hv : IsChebyshevVec v)
    (h : (Finset.univ : Finset (Fin n)).Nonempty) : 0 < Finset.univ.inf' h (fun i ↦ |v i|) :=
  (Finset.lt_inf'_iff _).mpr fun i _ ↦ abs_pos.mpr (hv i)

theorem vecAmplitude_pos (hn : 0 < n) {v : Fin n → ℝ} (hv : IsChebyshevVec v) :
    0 < vecAmplitude v := by
  have h : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact vecAmplitude_eq_div_inf' v h ▸ div_pos (hv.norm_pos hn) (hv.inf'_abs_pos h)

theorem one_le_vecAmplitude (hn : 0 < n) {v : Fin n → ℝ} (hv : IsChebyshevVec v) :
    1 ≤ vecAmplitude v := by
  have h : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rw [vecAmplitude_eq_div_inf' v h, one_le_div (hv.inf'_abs_pos h)]
  exact (Finset.inf'_le (fun i : Fin n ↦ |v i|) (Finset.mem_univ ⟨0, hn⟩)).trans
    (abs_apply_le_norm v ⟨0, hn⟩)

theorem abs_apply_ge_norm_div_vecAmplitude (hn : 0 < n) {v : Fin n → ℝ}
    (hv : IsChebyshevVec v) (i : Fin n) : ‖v‖ / vecAmplitude v ≤ |v i| := by
  have h : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rw [vecAmplitude_eq_div_inf' v h, div_div_cancel₀ (hv.norm_pos hn).ne']
  exact Finset.inf'_le (fun j : Fin n ↦ |v j|) (Finset.mem_univ i)

/-- Scaling a vector by a nonzero scalar preserves its amplitude. -/
theorem vecAmplitude_smul {c : ℝ} (hc : c ≠ 0) (v : Fin n → ℝ) :
    vecAmplitude (c • v) = vecAmplitude v := by
  by_cases h : (Finset.univ : Finset (Fin n)).Nonempty
  · rw [vecAmplitude_eq_div_inf' (c • v) h, vecAmplitude_eq_div_inf' v h, norm_smul,
      Real.norm_eq_abs]
    have hc_pos : 0 < |c| := abs_pos.mpr hc
    have hinf : Finset.univ.inf' h (fun i ↦ |(c • v) i|) =
        |c| * Finset.univ.inf' h (fun i ↦ |v i|) := by
      apply le_antisymm
      · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' h (fun i : Fin n ↦ |v i|)
        have hle := Finset.inf'_le (fun i : Fin n ↦ |(c • v) i|) (Finset.mem_univ i₀)
        simpa only [hi₀, Pi.smul_apply, smul_eq_mul, abs_mul] using hle
      · rw [Finset.le_inf'_iff]; intro i _; simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ i)) hc_pos.le
    rw [hinf, mul_div_mul_left _ _ hc_pos.ne']
  · simp [vecAmplitude_def, h]

@[simp]
theorem vecAmplitude_neg (v : Fin n → ℝ) : vecAmplitude (-v) = vecAmplitude v := by
  simpa using vecAmplitude_smul (c := -1) (by norm_num) v

/-- Minimum Chebyshev gap $\delta_r = \min_i \delta(a^i)$ across all rows of `A` (equal to `0` when
`m = 0`). -/
noncomputable def rowMinGap (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin m)).Nonempty then
    Finset.univ.inf' h (fun i ↦ chebyshevGap (A i)) else 0

/-- Minimum Chebyshev gap $\delta_c = \min_j \delta(a_j)$ across all columns of `A` (equal to `0`
when `n = 0`). -/
noncomputable def colMinGap (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then
    Finset.univ.inf' h (fun j ↦ chebyshevGap (Aᵀ j)) else 0

theorem rowMinGap_def (A : Matrix (Fin m) (Fin n) ℝ) :
    rowMinGap A = if h : (Finset.univ : Finset (Fin m)).Nonempty then
      Finset.univ.inf' h (fun i ↦ chebyshevGap (A i)) else 0 := by rfl

theorem colMinGap_def (A : Matrix (Fin m) (Fin n) ℝ) :
    colMinGap A = if h : (Finset.univ : Finset (Fin n)).Nonempty then
      Finset.univ.inf' h (fun j ↦ chebyshevGap (Aᵀ j)) else 0 := by rfl

@[simp]
theorem colMinGap_eq_rowMinGap_transpose (A : Matrix (Fin m) (Fin n) ℝ) :
    colMinGap A = rowMinGap Aᵀ := by rfl

theorem rowMinGap_le_chebyshevGap (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rowMinGap A ≤ chebyshevGap (A i) := by
  have h : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i, Finset.mem_univ i⟩
  simp only [rowMinGap, h, ↓reduceDIte]
  exact Finset.inf'_le (fun k : Fin m ↦ chebyshevGap (A k)) (Finset.mem_univ i)

theorem colMinGap_le_chebyshevGap (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    colMinGap A ≤ chebyshevGap (Aᵀ j) := rowMinGap_le_chebyshevGap Aᵀ j

theorem PreservesChebyshev.rowMinGap_pos (hm : 1 < m) (hn : 1 < n) {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : PreservesChebyshev A) : 0 < rowMinGap A := by
  have h : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  simp only [rowMinGap, h, ↓reduceDIte, Finset.lt_inf'_iff]
  exact fun i _ ↦ (hA.row_isAlternanceFree hn i).chebyshevGap_pos hn

theorem PreservesChebyshev.colMinGap_pos (hm : 1 < m) (hn : 1 < n) {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : PreservesChebyshev A) : 0 < colMinGap A :=
  (preservesChebyshev_transpose_iff.mpr hA).rowMinGap_pos hn hm

/-- Column-update residual decrease: for `1 < m`, `A ∈ PC_{m,n}`, `v₀ ∈ Ch_n`, and `1 ≤ k`,
`‖A - u^{(k)} (v^{(k)})^T‖ ≤ ‖A - u^{(k)} (v^{(k-1)})^T‖`. -/
theorem norm_sub_altMinV_le_prev (hm : 1 < m) {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : PreservesChebyshev A) {v₀ : Fin n → ℝ} (hv₀ : IsChebyshevVec v₀) {k : ℕ} (hk : 1 ≤ k) :
    ‖A - vecMulVec (altMinU A v₀ k) (altMinV A v₀ k)‖ ≤
      ‖A - vecMulVec (altMinU A v₀ k) (altMinV A v₀ (k - 1))‖ := by
  rw [altMinV_eq_chebyshevPsi A v₀ hk]
  exact norm_sub_vecMulVec_chebyshevPsi_le hm A (hA.isChebyshevVec_altMinU hv₀ k)
    (altMinV A v₀ (k - 1))

/-- Row-update residual decrease: for `1 < n`, `A ∈ PC_{m,n}`, and `v₀ ∈ Ch_n`,
`‖A - u^{(k+1)} (v^{(k)})^T‖ ≤ ‖A - u^{(k)} (v^{(k)})^T‖`. -/
theorem norm_sub_altMinU_succ_le (hn : 1 < n) {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : PreservesChebyshev A) {v₀ : Fin n → ℝ} (hv₀ : IsChebyshevVec v₀) (k : ℕ) :
    ‖A - vecMulVec (altMinU A v₀ (k + 1)) (altMinV A v₀ k)‖ ≤
      ‖A - vecMulVec (altMinU A v₀ k) (altMinV A v₀ k)‖ :=
  norm_sub_vecMulVec_chebyshevPhi_le hn A (hA.isChebyshevVec_altMinV hv₀ k) (altMinU A v₀ k)

/-- Combined two-step monotonicity of residual norms along alternating minimization iterates for
`1 ≤ k`. -/
theorem PreservesChebyshev.norm_sub_altMin_chain (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {v₀ : Fin n → ℝ}
    (hv₀ : IsChebyshevVec v₀) {k : ℕ} (hk : 1 ≤ k) :
    ‖A - vecMulVec (altMinU A v₀ (k + 1)) (altMinV A v₀ k)‖ ≤
        ‖A - vecMulVec (altMinU A v₀ k) (altMinV A v₀ k)‖ ∧
      ‖A - vecMulVec (altMinU A v₀ k) (altMinV A v₀ k)‖ ≤
        ‖A - vecMulVec (altMinU A v₀ k) (altMinV A v₀ (k - 1))‖ :=
  ⟨norm_sub_altMinU_succ_le hn hA hv₀ k, norm_sub_altMinV_le_prev hm hA hv₀ hk⟩

private lemma norm_chebyshevPhi_mul_norm_le (hn : 1 < n) (A : Matrix (Fin m) (Fin n) ℝ)
    {v : Fin n → ℝ} (hv : IsChebyshevVec v) : ‖chebyshevPhi A v‖ * ‖v‖ ≤ 2 * ‖A‖ := by
  have hv_pos : 0 < ‖v‖ := hv.norm_pos (by omega)
  rw [← le_div_iff₀ hv_pos, pi_norm_le_iff_of_nonneg
    (div_nonneg (mul_nonneg zero_le_two (norm_nonneg A)) hv_pos.le)]
  intro i; rw [Real.norm_eq_abs, chebyshevPhi_apply]
  exact (abs_chebyshevMu_le_two_norm_div_norm hn (A i) hv).trans
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun k ↦ A k) i) zero_le_two) hv_pos.le)

private lemma vecAmplitude_chebyshevPhi_le (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {v : Fin n → ℝ}
    (hv : IsChebyshevVec v) : vecAmplitude (chebyshevPhi A v) ≤ 4 * ‖A‖ / rowMinGap A := by
  have hv_pos : 0 < ‖v‖ := hv.norm_pos (by omega)
  have hgap_pos : 0 < rowMinGap A := hA.rowMinGap_pos hm hn
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  rw [vecAmplitude_eq_div_inf' (chebyshevPhi A v) hne]
  have hinf_ge : rowMinGap A / (2 * ‖v‖) ≤
      Finset.univ.inf' hne (fun i ↦ |chebyshevPhi A v i|) :=
    Finset.le_inf' hne _ fun i _ ↦
      (div_le_div_of_nonneg_right (rowMinGap_le_chebyshevGap A i) (by positivity)).trans
        (chebyshevGap_div_two_norm_le_abs_chebyshevMu hn (hA.row_isAlternanceFree hn i) hv)
  have hnorm_le : ‖chebyshevPhi A v‖ ≤ 2 * ‖A‖ / ‖v‖ :=
    (le_div_iff₀ hv_pos).mpr (norm_chebyshevPhi_mul_norm_le hn A hv)
  calc ‖chebyshevPhi A v‖ / Finset.univ.inf' hne (fun i ↦ |chebyshevPhi A v i|)
      ≤ (2 * ‖A‖ / ‖v‖) / (rowMinGap A / (2 * ‖v‖)) :=
        div_le_div₀ (div_nonneg (mul_nonneg zero_le_two (norm_nonneg A)) hv_pos.le)
          hnorm_le (div_pos hgap_pos (by positivity)) hinf_ge
    _ = 4 * ‖A‖ / rowMinGap A := by field_simp [hv_pos.ne', hgap_pos.ne']; ring

/-- Product bound `‖u^{(k)}‖ * ‖v^{(k-1)}‖ ≤ 2 * ‖A‖` for `1 < n`, `A ∈ PC_{m,n}`, and
`v₀ ∈ Ch_n`. -/
theorem norm_altMinU_mul_norm_altMinV_sub_one_le (hn : 1 < n) {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : PreservesChebyshev A) {v₀ : Fin n → ℝ} (hv₀ : IsChebyshevVec v₀) (k : ℕ) :
    ‖altMinU A v₀ k‖ * ‖altMinV A v₀ (k - 1)‖ ≤ 2 * ‖A‖ :=
  norm_chebyshevPhi_mul_norm_le hn A (hA.isChebyshevVec_altMinV hv₀ (k - 1))

/-- Product bound `‖u^{(k)}‖ * ‖v^{(k)}‖ ≤ 2 * ‖A‖` for `1 < m`, `A ∈ PC_{m,n}`, `v₀ ∈ Ch_n`,
and `1 ≤ k`. -/
theorem norm_altMinU_mul_norm_altMinV_le (hm : 1 < m) {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : PreservesChebyshev A) {v₀ : Fin n → ℝ} (hv₀ : IsChebyshevVec v₀) {k : ℕ} (hk : 1 ≤ k) :
    ‖altMinU A v₀ k‖ * ‖altMinV A v₀ k‖ ≤ 2 * ‖A‖ := by
  rw [mul_comm, altMinV_eq_chebyshevPsi A v₀ hk, chebyshevPsi_eq_chebyshevPhi_transpose,
    ← norm_transpose A]
  exact norm_chebyshevPhi_mul_norm_le hm Aᵀ (hA.isChebyshevVec_altMinU hv₀ k)

/-- Amplitude bound `vecAmplitude (u^{(k)}) ≤ 4 * ‖A‖ / rowMinGap A` for `1 < m`, `1 < n`,
`A ∈ PC_{m,n}`, and `v₀ ∈ Ch_n`. -/
theorem vecAmplitude_altMinU_le (hm : 1 < m) (hn : 1 < n) {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : PreservesChebyshev A) {v₀ : Fin n → ℝ} (hv₀ : IsChebyshevVec v₀) (k : ℕ) :
    vecAmplitude (altMinU A v₀ k) ≤ 4 * ‖A‖ / rowMinGap A :=
  vecAmplitude_chebyshevPhi_le hm hn hA (hA.isChebyshevVec_altMinV hv₀ (k - 1))

/-- Amplitude bound `vecAmplitude (v^{(k)}) ≤ 4 * ‖A‖ / colMinGap A` for `1 < m`, `1 < n`,
`A ∈ PC_{m,n}`, `v₀ ∈ Ch_n`, and `1 ≤ k`. -/
theorem vecAmplitude_altMinV_le (hm : 1 < m) (hn : 1 < n) {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : PreservesChebyshev A) {v₀ : Fin n → ℝ} (hv₀ : IsChebyshevVec v₀) {k : ℕ} (hk : 1 ≤ k) :
    vecAmplitude (altMinV A v₀ k) ≤ 4 * ‖A‖ / colMinGap A := by
  rw [altMinV_eq_chebyshevPsi A v₀ hk, chebyshevPsi_eq_chebyshevPhi_transpose,
    colMinGap_eq_rowMinGap_transpose, ← norm_transpose A]
  exact vecAmplitude_chebyshevPhi_le hn hm (preservesChebyshev_transpose_iff.mpr hA)
    (hA.isChebyshevVec_altMinU hv₀ k)

/-- Scaling the initial vector `v₀` by `c ≠ 0` scales every iterate `altMinV A v₀ k` by `c`. -/
theorem altMinV_smul (A : Matrix (Fin m) (Fin n) ℝ) (v₀ : Fin n → ℝ) {c : ℝ} (hc : c ≠ 0)
    (k : ℕ) : altMinV A (c • v₀) k = c • altMinV A v₀ k := by
  induction k with
  | zero => rfl
  | succ _ ih =>
    rw [altMinV_succ, altMinU_succ, ih, chebyshevPhi_smul_right A _ hc,
      chebyshevPsi_smul_right A _ (inv_ne_zero hc), inv_inv, altMinV_succ, altMinU_succ]

@[simp]
theorem altMinV_neg (A : Matrix (Fin m) (Fin n) ℝ) (v₀ : Fin n → ℝ) (k : ℕ) :
    altMinV A (-v₀) k = -altMinV A v₀ k := by
  simpa using altMinV_smul A v₀ (c := -1) (by norm_num) k

/-- Scaling the initial vector `v₀` by `c ≠ 0` scales every iterate `altMinU A v₀ k` by `c⁻¹`. -/
theorem altMinU_smul (A : Matrix (Fin m) (Fin n) ℝ) (v₀ : Fin n → ℝ) {c : ℝ} (hc : c ≠ 0)
    (k : ℕ) : altMinU A (c • v₀) k = c⁻¹ • altMinU A v₀ k := by
  rw [altMinU_def, altMinV_smul A v₀ hc (k - 1), chebyshevPhi_smul_right A _ hc, altMinU_def]

@[simp]
theorem altMinU_neg (A : Matrix (Fin m) (Fin n) ℝ) (v₀ : Fin n → ℝ) (k : ℕ) :
    altMinU A (-v₀) k = -altMinU A v₀ k := by
  simpa using altMinU_smul A v₀ (c := -1) (by norm_num) k

/-- Nonzero scalar homogeneity for arbitrary sequences satisfying `IsAltMinSeq`. -/
theorem IsAltMinSeq.smul_eq {A : Matrix (Fin m) (Fin n) ℝ} {v₀ : Fin n → ℝ}
    {uSeq uSeq' : ℕ → Fin m → ℝ} {vSeq vSeq' : ℕ → Fin n → ℝ} {c : ℝ} (hc : c ≠ 0)
    (h : IsAltMinSeq A v₀ uSeq vSeq) (h' : IsAltMinSeq A (c • v₀) uSeq' vSeq') :
    (∀ k : ℕ, vSeq' k = c • vSeq k) ∧ ∀ k ≥ 1, uSeq' k = c⁻¹ • uSeq k :=
  ⟨fun k ↦ by rw [h'.vSeq_eq_altMinV, h.vSeq_eq_altMinV, altMinV_smul A v₀ hc k],
    fun k hk ↦ by rw [h'.uSeq_eq_altMinU hk, h.uSeq_eq_altMinU hk, altMinU_smul A v₀ hc k]⟩

/-- The limiting alternating minimization energy
$E(A, v) = \inf_{k \ge 1} \|A - u^{(k)} (v^{(k)})^T\|_C$. -/
noncomputable def altMinEnergy (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) : ℝ :=
  sInf (Set.range fun k : ℕ ↦ ‖A - vecMulVec (altMinU A v (k + 1)) (altMinV A v (k + 1))‖)

theorem altMinEnergy_def (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    altMinEnergy A v =
      sInf (Set.range fun k : ℕ ↦ ‖A - vecMulVec (altMinU A v (k + 1)) (altMinV A v (k + 1))‖) := by
  rfl

private lemma bddBelow_range_altMin (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    BddBelow (Set.range fun k : ℕ ↦ ‖A - vecMulVec (altMinU A v (k + 1)) (altMinV A v (k + 1))‖) :=
  ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩

theorem antitone_norm_sub_altMin (hm : 1 < m) (hn : 1 < n) {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : PreservesChebyshev A) {v : Fin n → ℝ} (hv : IsChebyshevVec v) :
    Antitone (fun k : ℕ ↦ ‖A - vecMulVec (altMinU A v (k + 1)) (altMinV A v (k + 1))‖) :=
  antitone_nat_of_succ_le fun k ↦ (norm_sub_altMinV_le_prev hm hA hv (k := k + 2) (by omega)).trans
    (norm_sub_altMinU_succ_le hn hA hv (k + 1))

/-- For `1 < m`, `1 < n`, `A ∈ PC_{m,n}`, and `v ∈ Ch_n`, the residual sequence converges to
`altMinEnergy A v` as `k → ∞`. -/
theorem tendsto_norm_sub_altMin_atTop (hm : 1 < m) (hn : 1 < n) {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : PreservesChebyshev A) {v : Fin n → ℝ} (hv : IsChebyshevVec v) :
    Filter.Tendsto (fun k : ℕ ↦ ‖A - vecMulVec (altMinU A v (k + 1)) (altMinV A v (k + 1))‖)
      Filter.atTop (nhds (altMinEnergy A v)) := by
  rw [altMinEnergy_def, sInf_range]
  exact tendsto_atTop_ciInf (antitone_norm_sub_altMin hm hn hA hv) (bddBelow_range_altMin A v)

theorem altMinEnergy_le_norm_sub_altMin (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) (k : ℕ) :
    altMinEnergy A v ≤ ‖A - vecMulVec (altMinU A v (k + 1)) (altMinV A v (k + 1))‖ :=
  csInf_le (bddBelow_range_altMin A v) ⟨k, rfl⟩

theorem altMinEnergy_le_norm_sub_chebyshevPhi (hm : 1 < m) {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : PreservesChebyshev A) {v : Fin n → ℝ} (hv : IsChebyshevVec v) :
    altMinEnergy A v ≤ ‖A - vecMulVec (chebyshevPhi A v) v‖ :=
  (altMinEnergy_le_norm_sub_altMin A v 0).trans (norm_sub_altMinV_le_prev hm hA hv (le_refl 1))

theorem sInf_rank_one_le_altMinEnergy (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    sInf ((fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ ‖A - vecMulVec p.1 p.2‖) '' Set.univ) ≤
      altMinEnergy A v := by
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨k, rfl⟩
  exact csInf_le ⟨0, by rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _⟩
    ⟨(altMinU A v (k + 1), altMinV A v (k + 1)), Set.mem_univ _, rfl⟩

/-- The limiting energy `altMinEnergy A v` is nonnegative. -/
theorem altMinEnergy_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    0 ≤ altMinEnergy A v :=
  le_csInf (Set.range_nonempty _) (Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _)

/-- Nonzero scalar invariance of the limiting energy: `altMinEnergy A (c • v) = altMinEnergy A v`
whenever `c ≠ 0`. -/
theorem altMinEnergy_smul (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) {c : ℝ} (hc : c ≠ 0) :
    altMinEnergy A (c • v) = altMinEnergy A v := by
  rw [altMinEnergy_def, altMinEnergy_def]
  congr 2 with k
  have hEq : vecMulVec (altMinU A (c • v) (k + 1)) (altMinV A (c • v) (k + 1)) =
      vecMulVec (altMinU A v (k + 1)) (altMinV A v (k + 1)) := by
    ext i j
    rw [vecMulVec_apply, vecMulVec_apply, altMinU_smul A v hc (k + 1),
      altMinV_smul A v hc (k + 1), Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp [hc]
  rw [hEq]

@[simp]
theorem altMinEnergy_neg (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    altMinEnergy A (-v) = altMinEnergy A v := by
  simpa using altMinEnergy_smul A v (c := -1) (by norm_num)

/-- One-step invariance of the limiting energy: for `1 < m`, `1 < n`, `A ∈ PC_{m,n}`, and
`v ∈ Ch_n`, `altMinEnergy A (chebyshevPsi A (chebyshevPhi A v)) = altMinEnergy A v`. -/
theorem altMinEnergy_chebyshevPsi_chebyshevPhi (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {v : Fin n → ℝ}
    (hv : IsChebyshevVec v) :
    altMinEnergy A (chebyshevPsi A (chebyshevPhi A v)) = altMinEnergy A v := by
  set w := chebyshevPsi A (chebyshevPhi A v)
  have hshiftV : ∀ k : ℕ, altMinV A w k = altMinV A v (k + 1) := fun k ↦ by
    induction k with
    | zero => rfl
    | succ _ ih => simp [ih]
  have ht1 := tendsto_norm_sub_altMin_atTop hm hn hA (hA.chebyshevPsi (hA.chebyshevPhi hv))
  have ht2 := (Filter.tendsto_add_atTop_iff_nat 1).mpr (tendsto_norm_sub_altMin_atTop hm hn hA hv)
  have hfun : (fun k : ℕ ↦ ‖A - vecMulVec (altMinU A w (k + 1)) (altMinV A w (k + 1))‖) =
      (fun k : ℕ ↦ ‖A - vecMulVec (altMinU A v (k + 1 + 1)) (altMinV A v (k + 1 + 1))‖) := by
    ext k; simp [hshiftV]
  exact tendsto_nhds_unique (hfun ▸ ht1) ht2

/-- Iteration invariance of the limiting energy across all iterates `altMinV A v k`. -/
theorem altMinEnergy_altMinV (hm : 1 < m) (hn : 1 < n) {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : PreservesChebyshev A) {v : Fin n → ℝ} (hv : IsChebyshevVec v) (k : ℕ) :
    altMinEnergy A (altMinV A v k) = altMinEnergy A v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [altMinV_succ, altMinU_succ,
      altMinEnergy_chebyshevPsi_chebyshevPhi hm hn hA (hA.isChebyshevVec_altMinV hv k), ih]

private lemma continuousOn_altMinV (hm : 1 < m) (hn : 1 < n) {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : PreservesChebyshev A) (k : ℕ) :
    ContinuousOn (fun v : Fin n → ℝ ↦ altMinV A v k) (chebyshevVecSet n) := by
  induction k with
  | zero => exact continuousOn_id
  | succ k ih =>
    exact (continuousOn_chebyshevPsi hm A).comp
      ((continuousOn_chebyshevPhi hn A).comp ih (fun _ hv ↦ hA.isChebyshevVec_altMinV hv k))
      fun _ hv ↦ hA.chebyshevPhi (hA.isChebyshevVec_altMinV hv k)

/-- Upper semicontinuity of `v ↦ altMinEnergy A v` on `chebyshevVecSet n` when `1 < m`, `1 < n`,
and `A` preserves Chebyshev systems. -/
theorem upperSemicontinuousOn_altMinEnergy (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) :
    UpperSemicontinuousOn (altMinEnergy A) (chebyshevVecSet n) := by
  have heq : altMinEnergy A = fun v : Fin n → ℝ ↦ ⨅ k : ℕ,
      ‖A - vecMulVec (altMinU A v (k + 1)) (altMinV A v (k + 1))‖ := by
    ext v; rw [altMinEnergy_def, sInf_range]
  rw [heq]
  refine upperSemicontinuousOn_ciInf (fun v _ ↦ bddBelow_range_altMin A v) fun k ↦
    ContinuousOn.upperSemicontinuousOn ?_
  have hU : ContinuousOn (fun v : Fin n → ℝ ↦ altMinU A v (k + 1)) (chebyshevVecSet n) :=
    (continuousOn_chebyshevPhi hn A).comp (continuousOn_altMinV hm hn hA k)
      fun _ hv ↦ hA.isChebyshevVec_altMinV hv k
  have hV : ContinuousOn (fun v : Fin n → ℝ ↦ altMinV A v (k + 1)) (chebyshevVecSet n) :=
    continuousOn_altMinV hm hn hA (k + 1)
  have hof : Continuous fun M : Fin m → Fin n → ℝ ↦ Matrix.of M := continuous_id
  have hMat : ContinuousOn
      (fun v : Fin n → ℝ ↦ vecMulVec (altMinU A v (k + 1)) (altMinV A v (k + 1)))
      (chebyshevVecSet n) :=
    hof.comp_continuousOn (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
      ((continuous_apply i).comp_continuousOn hU).mul ((continuous_apply j).comp_continuousOn hV))
  exact (continuousOn_const.sub hMat).norm

end Matrices

/-! ### Concrete $3 \times 3$ nonsingular benchmark matrix in $\mathrm{PC}_{3,3}$ -/

/-- Concrete nonsingular $3 \times 3$ matrix with rows `(20, 12, 1)`, `(2, 10, 6)`, and
`(5, 1, 4)`, belonging to `preservesChebyshevSet 3 3`. -/
def benchmarkMatrix3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 20 | 0, 1 => 12 | 0, 2 => 1
    | 1, 0 => 2 | 1, 1 => 10 | 1, 2 => 6
    | 2, 0 => 5 | 2, 1 => 1 | 2, 2 => 4

/-- The benchmark matrix `benchmarkMatrix3` preserves Chebyshev systems. -/
theorem benchmarkMatrix3_preservesChebyshev : PreservesChebyshev benchmarkMatrix3 := by
  rw [preservesChebyshev_iff_row_col_isAlternanceFree (by decide) (by decide)]
  simp only [isAlternanceFree_iff_exists_forall_abs_lt]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> [refine ⟨0, ?_⟩; refine ⟨1, ?_⟩; refine ⟨0, ?_⟩] <;>
      intro j hj <;> fin_cases j <;> first | exact absurd rfl hj | norm_num [benchmarkMatrix3]
  · fin_cases j <;> [refine ⟨0, ?_⟩; refine ⟨0, ?_⟩; refine ⟨1, ?_⟩] <;>
      intro i hi <;> fin_cases i <;> first | exact absurd rfl hi | norm_num [benchmarkMatrix3]

/-- The determinant of `benchmarkMatrix3` equals `896`. -/
theorem benchmarkMatrix3_det : benchmarkMatrix3.det = 896 := by
  rw [Matrix.det_fin_three]; simp [benchmarkMatrix3]; norm_num

/-- The benchmark matrix `benchmarkMatrix3` is nonsingular (`det ≠ 0`). -/
theorem benchmarkMatrix3_det_ne_zero : benchmarkMatrix3.det ≠ 0 := by
  rw [benchmarkMatrix3_det]; norm_num

end Matrix
end Papers.arxiv_2212_01438
end
