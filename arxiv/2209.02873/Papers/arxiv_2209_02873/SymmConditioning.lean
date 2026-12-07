module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anindya Goswami, Kuldip Singh Patel,
   Pradeep Kumar Sahu, "A novel difference equation approach for the stability and robustness of
   compact schemes for variable coefficient PDEs", arXiv:2209.02873 (v3),
   https://arxiv.org/abs/2209.02873. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02873.Defs
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import PaperLib.Probability.SpikedSampleCovariance.OperatorNormBounds
import Papers.arxiv_2209_02873.InverseNormBounds
import Papers.arxiv_2209_02873.SchemeMatrixEquiv

/-!
# Discrete Sturm–Liouville Symmetrization for Variable-Coefficient Compact Schemes

Constructs the uniform discrete Sturm–Liouville integrating-factor similarity `T = D_s (δv X)`
for any `P : CompactConvDiffPDE` and proves that for all sufficiently small `δz ≤ δz₀(P)` and
all `δv > 0`, `X` is invertible, `‖T‖ * ‖T⁻¹‖ ≤ K(P)` uniformly in `N` and `δv`, and
`T * W * T⁻¹ + (T * W * T⁻¹)ᵀ` is strictly positive definite.

## Main declarations (in `Papers.arxiv_2209_02873`)

* `compactMatW_posDef_conj_exists`.

## Source correspondence

* Supports Theorem 14 and Remark 15 (Section 4, lines 974–984) of `arXiv:2209.02873v3` in
  `ConditionNumber.lean`.
-/

public section

namespace Papers.arxiv_2209_02873

open scoped BigOperators Matrix Matrix.Norms.L2Operator

private def succEmb : ℕ ↪ ℕ := ⟨(· + 1), fun _ _ h ↦ Nat.succ.inj h⟩

private lemma succEmb_apply (n : ℕ) : succEmb n = n + 1 := rfl

private lemma sum_range_pred {M : ℕ} (hM : 1 ≤ M) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.range M, g k = (∑ k ∈ Finset.range (M - 1), g k) + g (M - 1) := by
  cases M with
  | zero => omega
  | succ k => simp [Finset.sum_range_succ]

private lemma ico_one_eq_map_range (N : ℕ) :
    Finset.Ico 1 N = (Finset.range (N - 1)).map succEmb := by
  ext i
  simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, succEmb_apply]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨i - 1, by omega, by omega⟩, fun ⟨k, hk, heq⟩ ↦ by omega⟩

private noncomputable def discWExt {N : ℕ} (w : Fin (N - 1) → ℝ) (i : ℕ) : ℝ :=
  if _ : 1 ≤ i ∧ i ≤ N - 1 then w ⟨i - 1, by omega⟩ else 0

private lemma discWExt_zero {N : ℕ} (w : Fin (N - 1) → ℝ) : discWExt w 0 = 0 := by
  simp [discWExt]

private lemma discWExt_eq {N : ℕ} (w : Fin (N - 1) → ℝ) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ N - 1) :
    discWExt w i = w ⟨i - 1, by omega⟩ := by
  dsimp [discWExt]; simp only [h1, h2, and_self, ↓reduceDIte]

private lemma discWExt_succ {N : ℕ} (w : Fin (N - 1) → ℝ) (k : Fin (N - 1)) :
    discWExt w (k.1 + 1) = w k := by
  rw [discWExt_eq w (Nat.succ_pos _) (by omega)]
  rfl

private lemma discWExt_of_not {N : ℕ} (w : Fin (N - 1) → ℝ) {i : ℕ}
    (h : ¬ (1 ≤ i ∧ i ≤ N - 1)) : discWExt w i = 0 := by
  dsimp [discWExt]; simp only [h, ↓reduceDIte]

private lemma sum_fin_tridiag_terms {n : ℕ} (k : Fin n) (fn : Fin n → ℝ)
    (h0 : ∀ j : Fin n, j.1 + 1 ≠ k.1 → j ≠ k → k.1 + 1 ≠ j.1 → fn j = 0) :
    ∑ j : Fin n, fn j =
      (if _ : 0 < k.1 then fn ⟨k.1 - 1, by omega⟩ else 0) +
        fn k + (if h1 : k.1 + 1 < n then fn ⟨k.1 + 1, h1⟩ else 0) := by
  rw [← Finset.add_sum_erase Finset.univ fn (Finset.mem_univ k), add_comm (fn k)]
  have h_other : ∑ x ∈ Finset.univ.erase k, fn x =
      (if _ : 0 < k.1 then fn ⟨k.1 - 1, by omega⟩ else 0) +
        (if h1 : k.1 + 1 < n then fn ⟨k.1 + 1, h1⟩ else 0) := by
    by_cases h0' : 0 < k.1 <;> by_cases h1' : k.1 + 1 < n
    · simp only [h0', h1', ↓reduceDIte]
      let a : Fin n := ⟨k.1 - 1, by omega⟩
      let b : Fin n := ⟨k.1 + 1, h1'⟩
      have ha : a ∈ Finset.univ.erase k := Finset.mem_erase.mpr
        ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [a] at this; omega, Finset.mem_univ _⟩
      have hb : b ∈ (Finset.univ.erase k).erase a := Finset.mem_erase.mpr
        ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [a, b] at this; omega,
          Finset.mem_erase.mpr
            ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [b] at this; omega, Finset.mem_univ _⟩⟩
      rw [← Finset.add_sum_erase _ fn ha, ← Finset.add_sum_erase _ fn hb]
      have hrest : ∑ x ∈ ((Finset.univ.erase k).erase a).erase b, fn x = 0 := by
        refine Finset.sum_eq_zero fun c hc ↦ ?_
        have hcb := Finset.mem_erase.mp hc
        have hca := Finset.mem_erase.mp hcb.2
        have hck := Finset.mem_erase.mp hca.2
        exact h0 c (fun heq ↦ hca.1 (Fin.ext (by dsimp [a]; omega))) hck.1
          (fun heq ↦ hcb.1 (Fin.ext (by dsimp [b]; omega)))
      rw [hrest, add_zero]
    · simp only [h0', h1', ↓reduceDIte, add_zero]
      let a : Fin n := ⟨k.1 - 1, by omega⟩
      have ha : a ∈ Finset.univ.erase k := Finset.mem_erase.mpr
        ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [a] at this; omega, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ fn ha]
      have hrest : ∑ x ∈ (Finset.univ.erase k).erase a, fn x = 0 := by
        refine Finset.sum_eq_zero fun c hc ↦ ?_
        have hca := Finset.mem_erase.mp hc
        have hck := Finset.mem_erase.mp hca.2
        exact h0 c (fun heq ↦ hca.1 (Fin.ext (by dsimp [a]; omega))) hck.1
          (fun heq ↦ h1' (by omega))
      rw [hrest, add_zero]
    · simp only [h0', h1', ↓reduceDIte, zero_add]
      let b : Fin n := ⟨k.1 + 1, h1'⟩
      have hb : b ∈ Finset.univ.erase k := Finset.mem_erase.mpr
        ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [b] at this; omega, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ fn hb]
      have hrest : ∑ x ∈ (Finset.univ.erase k).erase b, fn x = 0 := by
        refine Finset.sum_eq_zero fun c hc ↦ ?_
        have hcb := Finset.mem_erase.mp hc
        have hck := Finset.mem_erase.mp hcb.2
        exact h0 c (fun heq ↦ h0' (by omega)) hck.1
          (fun heq ↦ hcb.1 (Fin.ext (by dsimp [b]; omega)))
      rw [hrest, add_zero]
    · simp only [h0', h1', ↓reduceDIte, add_zero]
      exact Finset.sum_eq_zero fun c hc ↦
        h0 c (fun heq ↦ h0' (by omega)) (Finset.mem_erase.mp hc).1 (fun heq ↦ h1' (by omega))
  rw [h_other]; ring

private lemma tridiag_mulVec_discWExt {N : ℕ} (f_s g_s h_s : ℕ → ℝ) (w : Fin (N - 1) → ℝ)
    (k : Fin (N - 1)) :
    (Matrix.tridiagonalMatrix
        (fun j ↦ f_s (j + 2)) (fun j ↦ g_s (j + 1)) (fun j ↦ h_s (j + 1)) (N - 1) *ᵥ w) k =
      f_s (k.1 + 1) * discWExt w k.1 + g_s (k.1 + 1) * discWExt w (k.1 + 1) +
        h_s (k.1 + 1) * discWExt w (k.1 + 2) := by
  rw [Matrix.mulVec, dotProduct]
  let fn : Fin (N - 1) → ℝ := fun j ↦
    Matrix.tridiagonalMatrix (fun m ↦ f_s (m + 2)) (fun m ↦ g_s (m + 1))
      (fun m ↦ h_s (m + 1)) (N - 1) k j * w j
  have hfn_apply : ∀ j : Fin (N - 1),
      fn j = (if k.1 = j.1 then g_s (k.1 + 1)
        else if k.1 + 1 = j.1 then h_s (k.1 + 1)
        else if k.1 = j.1 + 1 then f_s (j.1 + 2) else 0) * w j := fun j ↦ by
    simp only [fn, Matrix.tridiagonalMatrix_apply]
  rw [sum_fin_tridiag_terms k fn (fun j h1 h2 h3 ↦ by
    have hne1 : k.1 ≠ j.1 := fun heq ↦ h2 (Fin.ext heq.symm)
    have hne3 : k.1 ≠ j.1 + 1 := fun heq ↦ h1 heq.symm
    rw [hfn_apply]
    simp only [eq_false hne1, eq_false h3, eq_false hne3, ↓reduceIte, zero_mul])]
  have hk0 : fn k = g_s (k.1 + 1) * discWExt w (k.1 + 1) := by
    rw [hfn_apply, discWExt_succ w k]
    simp only [↓reduceIte]
  have hk_prev : (if _ : 0 < k.1 then fn ⟨k.1 - 1, by omega⟩ else 0) =
      f_s (k.1 + 1) * discWExt w k.1 := by
    split_ifs with h0
    · have hne1 : k.1 ≠ (⟨k.1 - 1, by omega⟩ : Fin (N - 1)).1 := by dsimp; omega
      have hne2 : k.1 + 1 ≠ (⟨k.1 - 1, by omega⟩ : Fin (N - 1)).1 := by dsimp; omega
      have heq3 : k.1 = (⟨k.1 - 1, by omega⟩ : Fin (N - 1)).1 + 1 := by dsimp; omega
      have hsub : (⟨k.1 - 1, by omega⟩ : Fin (N - 1)).1 + 2 = k.1 + 1 := by dsimp; omega
      rw [hfn_apply, discWExt_eq w h0 (by omega)]
      simp only [eq_false hne1, eq_false hne2, eq_true heq3, hsub, ↓reduceIte]
    · have hk0' : k.1 = 0 := by omega
      rw [hk0', discWExt_zero w, mul_zero]
  have hk_next : (if h1 : k.1 + 1 < N - 1 then fn ⟨k.1 + 1, h1⟩ else 0) =
      h_s (k.1 + 1) * discWExt w (k.1 + 2) := by
    split_ifs with h1
    · have hne1 : k.1 ≠ (⟨k.1 + 1, h1⟩ : Fin (N - 1)).1 := by dsimp; omega
      rw [hfn_apply, discWExt_eq w (by omega) (by omega)]
      simp only [eq_false hne1, ↓reduceIte]
      congr 2
    · rw [discWExt_of_not w (by omega), mul_zero]
  rw [hk0, hk_prev, hk_next]

private lemma contDiffOn_two_diff_bounds {f : ℝ → ℝ} {zL zR : ℝ} (hz : zL < zR)
    (hf : ContDiffOn ℝ 2 f (Set.Icc zL zR)) :
    ∃ M₁ ≥ 0, ∃ M₂ ≥ 0,
      (∀ {x y : ℝ}, x ∈ Set.Icc zL zR → y ∈ Set.Icc zL zR →
        |f y - f x| ≤ M₁ * |y - x|) ∧
      (∀ {x₀ x₁ x₂ dz : ℝ}, 0 < dz → x₀ ∈ Set.Icc zL zR → x₂ ∈ Set.Icc zL zR →
        x₁ = x₀ + dz → x₂ = x₁ + dz →
        |(f x₂ - 2 * f x₁ + f x₀) / dz ^ 2| ≤ 2 * M₂) := by
  have hU : UniqueDiffOn ℝ (Set.Icc zL zR) := uniqueDiffOn_Icc hz
  let f₁ : ℝ → ℝ := derivWithin f (Set.Icc zL zR)
  have hf₁ : ContDiffOn ℝ 1 f₁ (Set.Icc zL zR) := by
    simpa [f₁] using hf.derivWithin hU (by norm_num)
  let f₂ : ℝ → ℝ := derivWithin f₁ (Set.Icc zL zR)
  have hf₂ : ContDiffOn ℝ 0 f₂ (Set.Icc zL zR) := by
    simpa [f₂] using hf₁.derivWithin hU (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)
  have hbdd₁ : BddAbove ((fun z ↦ |f₁ z|) '' Set.Icc zL zR) :=
    isCompact_Icc.bddAbove_image hf₁.continuousOn.abs
  have hbdd₂ : BddAbove ((fun z ↦ |f₂ z|) '' Set.Icc zL zR) :=
    isCompact_Icc.bddAbove_image hf₂.continuousOn.abs
  let M₁ := max 0 (sSup ((fun z ↦ |f₁ z|) '' Set.Icc zL zR))
  let M₂ := max 0 (sSup ((fun z ↦ |f₂ z|) '' Set.Icc zL zR))
  have hM₁ : ∀ z ∈ Set.Icc zL zR, ‖derivWithin f (Set.Icc zL zR) z‖ ≤ M₁ := fun z hz' ↦ by
    rw [Real.norm_eq_abs]; exact (le_csSup hbdd₁ ⟨z, hz', rfl⟩).trans (le_max_right 0 _)
  have hM₂ : ∀ z ∈ Set.Icc zL zR, ‖derivWithin f₁ (Set.Icc zL zR) z‖ ≤ M₂ := fun z hz' ↦ by
    rw [Real.norm_eq_abs]; exact (le_csSup hbdd₂ ⟨z, hz', rfl⟩).trans (le_max_right 0 _)
  have hdiff_f : DifferentiableOn ℝ f (Set.Icc zL zR) := hf.differentiableOn (by norm_num)
  have hdiff_f₁ : DifferentiableOn ℝ f₁ (Set.Icc zL zR) := hf₁.differentiableOn (by norm_num)
  refine ⟨M₁, le_max_left _ _, M₂, le_max_left _ _, ?_, ?_⟩
  · intro x y hx hy
    simpa [Real.norm_eq_abs] using
      (convex_Icc zL zR).norm_image_sub_le_of_norm_derivWithin_le hdiff_f hM₁ hx hy
  · intro x₀ x₁ x₂ dz hdz hx₀ hx₂ hx₁ hx₂eq
    have hx₁_mem : x₁ ∈ Set.Icc zL zR := ⟨by linarith [hx₀.1], by linarith [hx₂.2]⟩
    have hsub : Set.Icc x₀ x₂ ⊆ Set.Icc zL zR := Set.Icc_subset_Icc hx₀.1 hx₂.2
    have hx₀_s : x₀ ∈ Set.Icc x₀ x₂ := ⟨le_rfl, by linarith⟩
    have hx₁_s : x₁ ∈ Set.Icc x₀ x₂ := ⟨by linarith, by linarith⟩
    have hx₂_s : x₂ ∈ Set.Icc x₀ x₂ := ⟨by linarith, le_rfl⟩
    let g : ℝ → ℝ := fun t ↦ f t - f₁ x₁ * t
    have hg_deriv : ∀ t ∈ Set.Icc x₀ x₂,
        HasDerivWithinAt g (f₁ t - f₁ x₁) (Set.Icc x₀ x₂) t := fun t ht ↦ by
      have hf_at : HasDerivWithinAt f (f₁ t) (Set.Icc x₀ x₂) t :=
        ((hdiff_f t (hsub ht)).hasDerivWithinAt).mono hsub
      have hid : HasDerivWithinAt (fun y : ℝ ↦ f₁ x₁ * y) (f₁ x₁) (Set.Icc x₀ x₂) t := by
        simpa [mul_one] using (hasDerivWithinAt_id t (Set.Icc x₀ x₂)).const_mul (f₁ x₁)
      exact hf_at.sub hid
    have hg_bd : ∀ t ∈ Set.Icc x₀ x₂, ‖f₁ t - f₁ x₁‖ ≤ M₂ * dz := fun t ht ↦ by
      have hlip := (convex_Icc zL zR).norm_image_sub_le_of_norm_derivWithin_le hdiff_f₁ hM₂
        hx₁_mem (hsub ht)
      have hdist : ‖t - x₁‖ ≤ dz := by
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [ht.1, ht.2]
      exact hlip.trans (mul_le_mul_of_nonneg_left hdist (le_max_left _ _))
    have h21 := (convex_Icc x₀ x₂).norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv hg_bd
      hx₁_s hx₂_s
    have h01 := (convex_Icc x₀ x₂).norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv hg_bd
      hx₁_s hx₀_s
    rw [Real.norm_eq_abs, Real.norm_eq_abs, show x₂ - x₁ = dz by linarith, abs_of_pos hdz] at h21
    rw [Real.norm_eq_abs, Real.norm_eq_abs, show x₀ - x₁ = -dz by linarith, abs_neg,
      abs_of_pos hdz] at h01
    have hlin : x₂ - 2 * x₁ + x₀ = 0 := by linarith
    have hcomb : f x₂ - 2 * f x₁ + f x₀ = (g x₂ - g x₁) + (g x₀ - g x₁) := by
      dsimp [g]
      calc f x₂ - 2 * f x₁ + f x₀
          = f x₂ - 2 * f x₁ + f x₀ - f₁ x₁ * (x₂ - 2 * x₁ + x₀) := by
            rw [hlin, mul_zero, sub_zero]
        _ = (f x₂ - f₁ x₁ * x₂ - (f x₁ - f₁ x₁ * x₁)) +
              (f x₀ - f₁ x₁ * x₀ - (f x₁ - f₁ x₁ * x₁)) := by ring
    rw [abs_div, abs_of_pos (pow_pos hdz 2), hcomb]
    have hnum : |(g x₂ - g x₁) + (g x₀ - g x₁)| ≤ 2 * M₂ * dz ^ 2 :=
      (abs_add_le _ _).trans (by calc |g x₂ - g x₁| + |g x₀ - g x₁|
          ≤ M₂ * dz * dz + M₂ * dz * dz := add_le_add h21 h01
        _ = 2 * M₂ * dz ^ 2 := by ring)
    exact (div_le_iff₀ (pow_pos hdz 2)).mpr hnum

private lemma disc_sturm_liouville_identity {N : ℕ} (hN : 2 ≤ N) (h : ℝ) (f μ : ℕ → ℝ)
    (hμ : ∀ k < N, μ (k + 1) * (1 + h * f (k + 1)) = μ k * (1 - h * f k))
    (w : Fin (N - 1) → ℝ) :
    let u : ℕ → ℝ := fun k ↦ discWExt w (k + 1) - discWExt w k
    let c : ℕ → ℝ := fun k ↦ μ k * (1 - h * f k)
    ∑ k : Fin (N - 1),
        μ (k.1 + 1) * w k *
          ((u k.1 - u (k.1 + 1)) + h * f (k.1 + 1) * (u (k.1 + 1) + u k.1)) =
      ∑ k ∈ Finset.range N, c k * u k ^ 2 := by
  intro u c
  have hwExt0 : discWExt w 0 = 0 := discWExt_zero w
  have hwExtN : discWExt w N = 0 := discWExt_of_not w (by omega)
  have hL : ∑ k : Fin (N - 1),
      μ (k.1 + 1) * w k *
        ((u k.1 - u (k.1 + 1)) + h * f (k.1 + 1) * (u (k.1 + 1) + u k.1)) =
      ∑ i ∈ Finset.Ico 1 N, (c (i - 1) * discWExt w i * u (i - 1) - c i * discWExt w i * u i) := by
    rw [ico_one_eq_map_range N, Finset.sum_map, ← Fin.sum_univ_eq_sum_range]
    simp only [succEmb_apply, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hwk : discWExt w (k.1 + 1) = w k := discWExt_succ w k
    have hc_prev : c k.1 = μ (k.1 + 1) * (1 + h * f (k.1 + 1)) := (hμ k.1 (by omega)).symm
    have hc_curr : c (k.1 + 1) = μ (k.1 + 1) * (1 - h * f (k.1 + 1)) := rfl
    rw [hwk, hc_prev, hc_curr]; ring
  rw [hL, Finset.sum_sub_distrib]
  have h1 : ∑ i ∈ Finset.Ico 1 N, c (i - 1) * discWExt w i * u (i - 1) =
      ∑ k ∈ Finset.range N, c k * discWExt w (k + 1) * u k := by
    rw [ico_one_eq_map_range N, Finset.sum_map]
    simp only [succEmb_apply, Nat.add_sub_cancel]
    rw [sum_range_pred (by omega : 1 ≤ N) (fun k ↦ c k * discWExt w (k + 1) * u k),
      show (N - 1) + 1 = N from by omega, hwExtN]
    ring
  have h2 : ∑ i ∈ Finset.Ico 1 N, c i * discWExt w i * u i =
      ∑ k ∈ Finset.range N, c k * discWExt w k * u k := by
    have h0N : Finset.range N = insert 0 (Finset.Ico 1 N) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [h0N, Finset.sum_insert (by simp), hwExt0]; ring
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp [u]; ring

private lemma disc_poincare_and_diff_bounds {N : ℕ} (hN : 2 ≤ N) (w : Fin (N - 1) → ℝ) :
    let u : ℕ → ℝ := fun k ↦ discWExt w (k + 1) - discWExt w k
    let U : ℝ := ∑ k ∈ Finset.range N, u k ^ 2
    (w ≠ 0 → 0 < U) ∧
      (∑ k : Fin (N - 1), w k ^ 2 ≤ (N : ℝ) ^ 2 * U) ∧
      (∑ k : Fin (N - 1), (u k.1 - u (k.1 + 1)) ^ 2 ≤ 4 * U) ∧
      (∑ k : Fin (N - 1), (u (k.1 + 1) + u k.1) ^ 2 ≤ 4 * U) ∧
      (∀ μ : ℕ → ℝ, (∀ k ≤ N, 0 ≤ μ k) →
        ∑ k : Fin (N - 1), μ (k.1 + 1) * (u k.1 - u (k.1 + 1)) ^ 2 ≤
          ∑ k ∈ Finset.range N, 2 * (μ k + μ (k + 1)) * u k ^ 2) := by
  intro u U
  have htel : ∀ i, discWExt w i = ∑ k ∈ Finset.range i, u k := fun i ↦ by
    induction i with
    | zero => exact discWExt_zero w
    | succ i ih => rw [Finset.sum_range_succ, ← ih]; dsimp [u]; ring
  have hU_nn : 0 ≤ U := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hpos : w ≠ 0 → 0 < U := fun hw0 ↦ by
    rcases lt_or_eq_of_le hU_nn with hlt | heq
    · exact hlt
    · exfalso; apply hw0; funext k
      have hu0 : ∀ j < N, u j = 0 := fun j hj ↦ sq_eq_zero_iff.mp (by
        have hle := Finset.single_le_sum (fun m _ ↦ sq_nonneg (u m)) (Finset.mem_range.mpr hj)
        have h0 : u j ^ 2 ≤ 0 := hle.trans heq.symm.le
        have h1 : 0 ≤ u j ^ 2 := sq_nonneg (u j)
        linarith)
      rw [← discWExt_succ w k, htel]
      exact Finset.sum_eq_zero fun j hj ↦ hu0 j (by have := Finset.mem_range.mp hj; omega)
  have hpoinc : ∑ k : Fin (N - 1), w k ^ 2 ≤ (N : ℝ) ^ 2 * U := by
    have hpt : ∀ k : Fin (N - 1), w k ^ 2 ≤ (N : ℝ) * U := fun k ↦ by
      rw [← discWExt_succ w k, htel]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (k.1 + 1)) (fun _ ↦ (1 : ℝ)) u
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one] at hcs
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun i ↦ u i ^ 2) (Finset.range_mono (by omega : k.1 + 1 ≤ N))
        (fun i _ _ ↦ sq_nonneg (u i))
      calc (∑ j ∈ Finset.range (k.1 + 1), u j) ^ 2
          ≤ ((k.1 + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (k.1 + 1), u j ^ 2 := hcs
        _ ≤ (N : ℝ) * U := mul_le_mul (Nat.cast_le.mpr (by omega)) hsub
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
    calc ∑ k : Fin (N - 1), w k ^ 2
        ≤ ∑ _k : Fin (N - 1), (N : ℝ) * U := Finset.sum_le_sum fun k _ ↦ hpt k
      _ = ((N - 1 : ℕ) : ℝ) * ((N : ℝ) * U) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ ≤ (N : ℝ) * ((N : ℝ) * U) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)
      _ = (N : ℝ) ^ 2 * U := by ring
  have hshift : ∀ μ : ℕ → ℝ, (∀ k ≤ N, 0 ≤ μ k) →
      (∑ k : Fin (N - 1), 2 * μ (k.1 + 1) * u k.1 ^ 2 ≤
        ∑ k ∈ Finset.range N, 2 * μ (k + 1) * u k ^ 2) ∧
      (∑ k : Fin (N - 1), 2 * μ (k.1 + 1) * u (k.1 + 1) ^ 2 ≤
        ∑ k ∈ Finset.range N, 2 * μ k * u k ^ 2) := fun μ hμnn ↦ by
    constructor
    · rw [Fin.sum_univ_eq_sum_range (fun j ↦ 2 * μ (j + 1) * u j ^ 2)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun k hk _ ↦ by
          have := hμnn (k + 1) (by rw [Finset.mem_range] at hk; omega); positivity)
    · rw [Fin.sum_univ_eq_sum_range (fun j ↦ 2 * μ (j + 1) * u (j + 1) ^ 2)]
      have hmap : ∑ k ∈ Finset.range (N - 1), 2 * μ (k + 1) * u (k + 1) ^ 2 =
          ∑ k ∈ Finset.Ico 1 N, 2 * μ k * u k ^ 2 := by
        rw [ico_one_eq_map_range N, Finset.sum_map]
        simp only [succEmb_apply]
      rw [hmap]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega)
        (fun k hk _ ↦ by have := hμnn k (by rw [Finset.mem_range] at hk; omega); positivity)
  have hmu_bound : ∀ μ : ℕ → ℝ, (∀ k ≤ N, 0 ≤ μ k) →
      ∑ k : Fin (N - 1), μ (k.1 + 1) * (u k.1 - u (k.1 + 1)) ^ 2 ≤
        ∑ k ∈ Finset.range N, 2 * (μ k + μ (k + 1)) * u k ^ 2 := fun μ hμnn ↦ by
    have hpt : ∑ k : Fin (N - 1), μ (k.1 + 1) * (u k.1 - u (k.1 + 1)) ^ 2 ≤
        ∑ k : Fin (N - 1), 2 * μ (k.1 + 1) * u k.1 ^ 2 +
        ∑ k : Fin (N - 1), 2 * μ (k.1 + 1) * u (k.1 + 1) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have h1 : (u k.1 - u (k.1 + 1)) ^ 2 ≤ 2 * u k.1 ^ 2 + 2 * u (k.1 + 1) ^ 2 := by
        nlinarith [sq_nonneg (u k.1 + u (k.1 + 1))]
      nlinarith [hμnn (k.1 + 1) (by omega)]
    obtain ⟨hs1, hs2⟩ := hshift μ hμnn
    have hsum_eq : ∑ k ∈ Finset.range N, 2 * μ k * u k ^ 2 +
        ∑ k ∈ Finset.range N, 2 * μ (k + 1) * u k ^ 2 =
        ∑ k ∈ Finset.range N, 2 * (μ k + μ (k + 1)) * u k ^ 2 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  have hL4 : ∑ k : Fin (N - 1), (u k.1 - u (k.1 + 1)) ^ 2 ≤ 4 * U := by
    have h := hmu_bound (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
    simp only [one_mul] at h
    have hr : ∑ k ∈ Finset.range N, 2 * ((1 : ℝ) + 1) * u k ^ 2 = 4 * U := by
      dsimp [U]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  have hD4 : ∑ k : Fin (N - 1), (u (k.1 + 1) + u k.1) ^ 2 ≤ 4 * U := by
    have hpt : ∑ k : Fin (N - 1), (u (k.1 + 1) + u k.1) ^ 2 ≤
        ∑ k : Fin (N - 1), 2 * u k.1 ^ 2 + ∑ k : Fin (N - 1), 2 * u (k.1 + 1) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ ↦ by nlinarith [sq_nonneg (u (k.1 + 1) - u k.1)]
    obtain ⟨hs1, hs2⟩ := hshift (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
    simp only [mul_one] at hs1 hs2
    have h2U : ∑ k ∈ Finset.range N, (2 : ℝ) * u k ^ 2 = 2 * U := by
      dsimp [U]; rw [Finset.mul_sum]
    linarith
  exact ⟨hpos, hpoinc, hL4, hD4, hmu_bound⟩

private lemma disc_cross_bound {N : ℕ} (hN : 2 ≤ N) (U : ℝ) (w z : Fin (N - 1) → ℝ)
    (hpoinc : ∑ k : Fin (N - 1), w k ^ 2 ≤ (N : ℝ) ^ 2 * U)
    (hz : ∑ k : Fin (N - 1), z k ^ 2 ≤ 4 * U) :
    ∑ k : Fin (N - 1), |w k| * |z k| ≤ 2 * (N : ℝ) * U := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hsum : (N : ℝ) * ∑ k : Fin (N - 1), |w k| * |z k| ≤ 2 * (N : ℝ) ^ 2 * U := by
    calc (N : ℝ) * ∑ k : Fin (N - 1), |w k| * |z k|
        = ∑ k : Fin (N - 1), (N : ℝ) * |w k| * |z k| := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ ∑ k : Fin (N - 1), (w k ^ 2 + ((N : ℝ) ^ 2 / 4) * z k ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ by
            nlinarith only [sq_nonneg (|w k| - ((N : ℝ) / 2) * |z k|), sq_abs (w k), sq_abs (z k)]
      _ = (∑ k : Fin (N - 1), w k ^ 2) + ((N : ℝ) ^ 2 / 4) * ∑ k : Fin (N - 1), z k ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (N : ℝ) ^ 2 * U + ((N : ℝ) ^ 2 / 4) * (4 * U) :=
          add_le_add hpoinc (mul_le_mul_of_nonneg_left hz (by positivity))
      _ = 2 * (N : ℝ) ^ 2 * U := by ring
  nlinarith only [hsum, hN_pos]

private lemma dv_smul_compactMatX_l2_opNorm_le (P : CompactConvDiffPDE) {N : ℕ} (_hN : 2 ≤ N)
    {dv : ℝ} (hdv : 0 < dv)
    (hγ : ∀ k : Fin (N - 1), |P.dz N * P.gammaCoeff N (k.1 + 1)| ≤ 1) :
    ‖dv • P.compactMatX N dv‖ ≤ 13 / 12 := by
  refine Matrix.l2_opNorm_le_of_row_col_sum _ (by norm_num) ?_ ?_
  · intro i
    have hsum := sum_fin_tridiag_terms i (fun j ↦ |(dv • P.compactMatX N dv) i j|)
      (fun j h1 h2 h3 ↦ by
        rw [Matrix.smul_apply, smul_eq_mul, P.compactMatX_apply]
        have hne1 : i.1 ≠ j.1 := fun h ↦ h2 (Fin.ext h.symm)
        have hne3 : i.1 ≠ j.1 + 1 := fun h ↦ h1 h.symm
        simp only [eq_false hne1, eq_false h3, eq_false hne3, ↓reduceIte, mul_zero, abs_zero])
    have hq : |(dv • P.compactMatX N dv) i i| = dv * |P.qCoeff N dv (i.1 + 1)| := by
      rw [Matrix.smul_apply, smul_eq_mul, P.compactMatX_apply]
      simp only [↓reduceIte, abs_mul, abs_of_pos hdv]
    have hp : (if _ : 0 < i.1 then |(dv • P.compactMatX N dv) i ⟨i.1 - 1, by omega⟩| else 0) ≤
        dv * |P.pCoeff N dv (i.1 + 1)| := by
      split_ifs with h0
      · have hne1 : i.1 ≠ (⟨i.1 - 1, by omega⟩ : Fin (N - 1)).1 := by dsimp; omega
        have hne2 : i.1 + 1 ≠ (⟨i.1 - 1, by omega⟩ : Fin (N - 1)).1 := by dsimp; omega
        have heq3 : i.1 = (⟨i.1 - 1, by omega⟩ : Fin (N - 1)).1 + 1 := by dsimp; omega
        have hsub : (⟨i.1 - 1, by omega⟩ : Fin (N - 1)).1 + 2 = i.1 + 1 := by dsimp; omega
        rw [Matrix.smul_apply, smul_eq_mul, P.compactMatX_apply]
        simp only [eq_false hne1, eq_false hne2, eq_true heq3, hsub, ↓reduceIte, abs_mul,
          abs_of_pos hdv, le_rfl]
      · positivity
    have hr : (if h1 : i.1 + 1 < N - 1 then
        |(dv • P.compactMatX N dv) i ⟨i.1 + 1, h1⟩| else 0) ≤
        dv * |P.rCoeff N dv (i.1 + 1)| := by
      split_ifs with h1
      · have hne1 : i.1 ≠ (⟨i.1 + 1, h1⟩ : Fin (N - 1)).1 := by dsimp; omega
        rw [Matrix.smul_apply, smul_eq_mul, P.compactMatX_apply]
        simp only [eq_false hne1, ↓reduceIte, abs_mul, abs_of_pos hdv, le_rfl]
      · positivity
    have hp_pos := P.pCoeff_pos hdv ((hγ i).trans_lt (by norm_num))
    have hr_pos := P.rCoeff_pos hdv ((hγ i).trans_lt (by norm_num))
    have hq_pos : 0 < P.qCoeff N dv (i.1 + 1) := by rw [CompactConvDiffPDE.qCoeff_def]; positivity
    have htot : dv * |P.pCoeff N dv (i.1 + 1)| + dv * |P.qCoeff N dv (i.1 + 1)| +
        dv * |P.rCoeff N dv (i.1 + 1)| = 1 := by
      rw [abs_of_pos hp_pos, abs_of_pos hq_pos, abs_of_pos hr_pos, ← mul_add, ← mul_add,
        P.pCoeff_add_qCoeff_add_rCoeff, mul_one_div_cancel hdv.ne']
    linarith
  · intro j
    have hsum := sum_fin_tridiag_terms j (fun i ↦ |(dv • P.compactMatX N dv) i j|)
      (fun i h1 h2 h3 ↦ by
        rw [Matrix.smul_apply, smul_eq_mul, P.compactMatX_apply]
        have hne1 : i.1 ≠ j.1 := fun h ↦ h2 (Fin.ext h)
        have hne3 : i.1 ≠ j.1 + 1 := fun h ↦ h3 h.symm
        simp only [eq_false hne1, eq_false h1, eq_false hne3, ↓reduceIte, mul_zero, abs_zero])
    have hq : |(dv • P.compactMatX N dv) j j| = 5 / 6 := by
      rw [Matrix.smul_apply, smul_eq_mul, P.compactMatX_apply]
      simp only [↓reduceIte]
      rw [CompactConvDiffPDE.qCoeff_def, abs_mul, abs_of_pos hdv,
        abs_of_pos (by positivity : 0 < 5 / (6 * dv))]
      field_simp [hdv.ne']
    have hr : (if _ : 0 < j.1 then |(dv • P.compactMatX N dv) ⟨j.1 - 1, by omega⟩ j| else 0) ≤
        1 / 8 := by
      split_ifs with h0
      · have hj1 : (⟨j.1 - 1, by omega⟩ : Fin (N - 1)).1 + 1 = j.1 := by dsimp; omega
        have hγj : |P.dz N * P.gammaCoeff N j.1| ≤ 1 := by
          have h := hγ ⟨j.1 - 1, by omega⟩
          rwa [hj1] at h
        have hne1 : (⟨j.1 - 1, by omega⟩ : Fin (N - 1)).1 ≠ j.1 := by dsimp; omega
        rw [Matrix.smul_apply, smul_eq_mul, P.compactMatX_apply]
        simp only [eq_false hne1, eq_true hj1, ↓reduceIte]
        rw [hj1, CompactConvDiffPDE.rCoeff_def, abs_mul, abs_of_pos hdv, abs_div,
          abs_of_pos (by positivity : 0 < 24 * dv)]
        have hnum : |2 - P.dz N * P.gammaCoeff N j.1| ≤ 3 := by
          have := abs_le.mp hγj; rw [abs_le]; constructor <;> linarith
        calc dv * (|2 - P.dz N * P.gammaCoeff N j.1| / (24 * dv))
            = |2 - P.dz N * P.gammaCoeff N j.1| / 24 := by field_simp [hdv.ne']
          _ ≤ 3 / 24 := by linarith
          _ = 1 / 8 := by norm_num
      · norm_num
    have hp : (if h1 : j.1 + 1 < N - 1 then
        |(dv • P.compactMatX N dv) ⟨j.1 + 1, h1⟩ j| else 0) ≤ 1 / 8 := by
      split_ifs with h1
      · have hγj := hγ ⟨j.1 + 1, h1⟩
        have hne1 : (⟨j.1 + 1, h1⟩ : Fin (N - 1)).1 ≠ j.1 := by dsimp; omega
        have hne2 : (⟨j.1 + 1, h1⟩ : Fin (N - 1)).1 + 1 ≠ j.1 := by dsimp; omega
        rw [Matrix.smul_apply, smul_eq_mul, P.compactMatX_apply]
        simp only [eq_false hne1, eq_false hne2, ↓reduceIte]
        rw [CompactConvDiffPDE.pCoeff_def, abs_mul, abs_of_pos hdv, abs_div,
          abs_of_pos (by positivity : 0 < 24 * dv)]
        have hnum : |2 + P.dz N * P.gammaCoeff N (j.1 + 2)| ≤ 3 := by
          have := abs_le.mp hγj; rw [abs_le]; constructor <;> linarith
        calc dv * (|2 + P.dz N * P.gammaCoeff N (j.1 + 2)| / (24 * dv))
            = |2 + P.dz N * P.gammaCoeff N (j.1 + 2)| / 24 := by field_simp [hdv.ne']
          _ ≤ 3 / 24 := by linarith
          _ = 1 / 8 := by norm_num
      · norm_num
    linarith

private lemma compactMatW_integrating_factor (P : CompactConvDiffPDE) {N : ℕ} (hN : 2 ≤ N)
    {Ma Mf Ldom : ℝ} (hMa_pos : 0 < Ma) (hMf : Mf = Ma / P.eps) (hLdom : Ldom = P.zRight - P.zLeft)
    (hdz_Mf : P.dz N * Mf ≤ 1 / 2)
    (ha_le : ∀ z ∈ Set.Icc P.zLeft P.zRight, |P.a z| ≤ Ma) :
    let f : ℕ → ℝ := fun k ↦ P.a (P.gridPoint N k) / P.b (P.gridPoint N k)
    let h : ℝ := P.dz N / 2
    let muMin : ℝ := Real.exp (-2 * Ldom * Mf)
    let muMax : ℝ := Real.exp (2 * Ldom * Mf)
    ∃ μ : ℕ → ℝ,
      (∀ k ≤ N, |f k| ≤ Mf) ∧
      (∀ k ≤ N, h * |f k| ≤ 1 / 4) ∧
      (∀ k ≤ N, muMin ≤ μ k ∧ μ k ≤ muMax) ∧
      (∀ k < N, μ (k + 1) * (1 + h * f (k + 1)) = μ k * (1 - h * f k)) := by
  intro f h muMin muMax
  have heps : 0 < P.eps := P.heps
  have hdz_pos : 0 < P.dz N := P.dz_pos (by omega)
  have hh_nn : 0 ≤ h := by positivity
  have hMf_nn : 0 ≤ Mf := by rw [hMf]; positivity
  have hf_bd : ∀ k ≤ N, |f k| ≤ Mf := fun k hk ↦ by
    have hk_mem := P.gridPoint_mem_Icc (by omega) hk
    have hbk := P.hb_pos _ hk_mem
    dsimp [f]; rw [abs_div, abs_of_pos (heps.trans hbk), hMf]
    exact div_le_div₀ hMa_pos.le (ha_le _ hk_mem) heps hbk.le
  have hhf_bd : ∀ k ≤ N, h * |f k| ≤ 1 / 4 := fun k hk ↦ by
    have h1 := mul_le_mul_of_nonneg_left (hf_bd k hk) hh_nn
    dsimp [h] at h1 ⊢
    linarith [hdz_Mf]
  let step : ℕ → ℝ := fun k ↦ (1 - h * f k) / (1 + h * f (k + 1))
  let μ : ℕ → ℝ := Nat.rec 1 (fun k r ↦ r * step k)
  have hstep_bd : ∀ k < N,
      Real.exp (-4 * (h * Mf)) ≤ step k ∧ step k ≤ Real.exp (4 * (h * Mf)) := fun k hk ↦ by
    have hfk : |h * f k| ≤ h * Mf := by
      rw [abs_mul, abs_of_nonneg hh_nn]
      exact mul_le_mul_of_nonneg_left (hf_bd k (by omega)) hh_nn
    have hfk1 : |h * f (k + 1)| ≤ h * Mf := by
      rw [abs_mul, abs_of_nonneg hh_nn]
      exact mul_le_mul_of_nonneg_left (hf_bd (k + 1) (by omega)) hh_nn
    have ht : h * Mf ≤ 1 / 4 := by dsimp [h]; linarith [hdz_Mf]
    have hMf_mul_nn : 0 ≤ h * Mf := mul_nonneg hh_nn hMf_nn
    have hfk_abs := abs_le.mp hfk
    have hfk1_abs := abs_le.mp hfk1
    have hden_pos : 0 < 1 - h * Mf := by linarith
    constructor
    · have h1 : (1 - h * Mf) / (1 + h * Mf) ≤ step k :=
        div_le_div₀ (by linarith [hfk_abs.2]) (by linarith [hfk_abs.2])
          (by linarith [hfk1_abs.1]) (by linarith [hfk1_abs.2])
      have h2 : (1 + 4 * (h * Mf))⁻¹ ≤ (1 - h * Mf) / (1 + h * Mf) := by
        rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
      have h3 : Real.exp (-4 * (h * Mf)) ≤ (1 + 4 * (h * Mf))⁻¹ := by
        rw [show -4 * (h * Mf) = -(4 * (h * Mf)) by ring, Real.exp_neg]
        exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (4 * (h * Mf))])
      exact h3.trans (h2.trans h1)
    · have h1 : step k ≤ (1 + h * Mf) / (1 - h * Mf) :=
        div_le_div₀ (by linarith) (by linarith [hfk_abs.1])
          hden_pos (by linarith [hfk1_abs.1])
      have h2 : (1 + h * Mf) / (1 - h * Mf) ≤ 1 + 4 * (h * Mf) := by
        rw [div_le_iff₀ hden_pos]; nlinarith
      exact h1.trans (h2.trans (by linarith [Real.add_one_le_exp (4 * (h * Mf))]))
  have hμ_bd : ∀ k ≤ N, muMin ≤ μ k ∧ μ k ≤ muMax := fun k hk ↦ by
    have hpow : ∀ j ≤ N,
        Real.exp (-((j : ℝ) * (4 * (h * Mf)))) ≤ μ j ∧
          μ j ≤ Real.exp ((j : ℝ) * (4 * (h * Mf))) := by
      intro j hj
      induction j with
      | zero => simp [μ]
      | succ j ih =>
        obtain ⟨hlb_j, hub_j⟩ := ih (by omega)
        obtain ⟨hlb_s, hub_s⟩ := hstep_bd j (by omega)
        have hμj_nn : 0 ≤ μ j := (Real.exp_pos _).le.trans hlb_j
        rw [show μ (j + 1) = μ j * step j from rfl]
        refine ⟨?_, ?_⟩
        · have h1 := mul_le_mul hlb_j hlb_s (Real.exp_pos _).le hμj_nn
          rwa [← Real.exp_add, show -((j : ℝ) * (4 * (h * Mf))) + -4 * (h * Mf) =
            -(((j + 1 : ℕ) : ℝ) * (4 * (h * Mf))) by push_cast; ring] at h1
        · have h1 := mul_le_mul hub_j hub_s ((Real.exp_pos _).le.trans hlb_s) (Real.exp_pos _).le
          rwa [← Real.exp_add, show (j : ℝ) * (4 * (h * Mf)) + 4 * (h * Mf) =
            ((j + 1 : ℕ) : ℝ) * (4 * (h * Mf)) by push_cast; ring] at h1
    obtain ⟨hlb, hub⟩ := hpow k hk
    have hN_mul : (k : ℝ) * (4 * (h * Mf)) ≤ 2 * Ldom * Mf := by
      have h1 : (k : ℝ) * (4 * (h * Mf)) ≤ (N : ℝ) * (4 * (h * Mf)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity)
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2 : (N : ℝ) * (4 * (h * Mf)) = 2 * Ldom * Mf := by
        dsimp [h]; rw [hLdom, P.dz_def]; field_simp [hNne]; ring
      linarith
    exact ⟨(Real.exp_le_exp.mpr (by linarith)).trans hlb, hub.trans (Real.exp_le_exp.mpr hN_mul)⟩
  have hμ_step : ∀ k < N, μ (k + 1) * (1 + h * f (k + 1)) = μ k * (1 - h * f k) := fun k hk ↦ by
    have hfk1 : |h * f (k + 1)| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_nonneg hh_nn]; exact hhf_bd (k + 1) (by omega)
    have hden_ne : 1 + h * f (k + 1) ≠ 0 := by linarith [(abs_le.mp hfk1).1]
    rw [show μ (k + 1) = μ k * step k from rfl]; dsimp [step]; field_simp [hden_ne]
  exact ⟨μ, hf_bd, hhf_bd, hμ_bd, hμ_step⟩

private lemma compactMatW_coeff_truncation_bounds (P : CompactConvDiffPDE) {N : ℕ} (hN : 2 ≤ N)
    {Ma Ma₁ Ma₂ Mb₁ Mb₂ Mγ Kζ Kα : ℝ}
    (hMa_pos : 0 < Ma) (hMa₁_nn : 0 ≤ Ma₁) (_hMa₂_nn : 0 ≤ Ma₂)
    (hMb₁_nn : 0 ≤ Mb₁) (_hMb₂_nn : 0 ≤ Mb₂)
    (hMγ : Mγ = Ma / P.eps + 2 * Mb₁ / P.eps)
    (hKζ : Kζ = (1 / 12 : ℝ) * (Ma / P.eps * Ma₁ + 2 / P.eps * Ma₁ * Mb₁ + 2 * Ma₂))
    (hKα : Kα = (1 / 12 : ℝ) *
      (Ma / P.eps * Mb₁ + 2 * Ma₁ + 2 * Mb₂ + 2 / P.eps * Mb₁ ^ 2 + Ma ^ 2 / P.eps))
    (ha_le : ∀ z ∈ Set.Icc P.zLeft P.zRight, |P.a z| ≤ Ma)
    (ha_diff1 : ∀ {x y : ℝ}, x ∈ Set.Icc P.zLeft P.zRight → y ∈ Set.Icc P.zLeft P.zRight →
      |P.a y - P.a x| ≤ Ma₁ * |y - x|)
    (ha_diff2 : ∀ {x₀ x₁ x₂ dz : ℝ}, 0 < dz → x₀ ∈ Set.Icc P.zLeft P.zRight →
      x₂ ∈ Set.Icc P.zLeft P.zRight → x₁ = x₀ + dz → x₂ = x₁ + dz →
      |(P.a x₂ - 2 * P.a x₁ + P.a x₀) / dz ^ 2| ≤ 2 * Ma₂)
    (hb_diff1 : ∀ {x y : ℝ}, x ∈ Set.Icc P.zLeft P.zRight → y ∈ Set.Icc P.zLeft P.zRight →
      |P.b y - P.b x| ≤ Mb₁ * |y - x|)
    (hb_diff2 : ∀ {x₀ x₁ x₂ dz : ℝ}, 0 < dz → x₀ ∈ Set.Icc P.zLeft P.zRight →
      x₂ ∈ Set.Icc P.zLeft P.zRight → x₁ = x₀ + dz → x₂ = x₁ + dz →
      |(P.b x₂ - 2 * P.b x₁ + P.b x₀) / dz ^ 2| ≤ 2 * Mb₂) :
    (∀ i, 1 ≤ i → i ≤ N - 1 → |P.gammaCoeff N i| ≤ Mγ) ∧
    (∀ i, 1 ≤ i → i ≤ N - 1 →
      |P.zetaCoeff N i - P.a (P.gridPoint N i)| ≤ Kζ * P.dz N ^ 2 ∧
      |P.alphaCoeff N i - P.b (P.gridPoint N i)| ≤ Kα * P.dz N ^ 2) := by
  have heps : 0 < P.eps := P.heps
  have hdz_pos : 0 < P.dz N := P.dz_pos (by omega)
  have hcd1_bd : ∀ {g : ℝ → ℝ} {M : ℝ},
      (∀ {x y : ℝ}, x ∈ Set.Icc P.zLeft P.zRight → y ∈ Set.Icc P.zLeft P.zRight →
        |g y - g x| ≤ M * |y - x|) →
      ∀ i, 1 ≤ i → i ≤ N - 1 →
        |centralDiff1 (P.dz N) (fun k ↦ g (P.gridPoint N k)) i| ≤ M := fun hdiff i hi1 hiN ↦ by
    have him := P.gridPoint_mem_Icc (by omega) (show i - 1 ≤ N by omega)
    have hip := P.gridPoint_mem_Icc (by omega) (show i + 1 ≤ N by omega)
    rw [centralDiff1_apply, abs_div, abs_of_pos (by positivity : 0 < 2 * P.dz N)]
    have hlip := hdiff him hip
    have hdist : |P.gridPoint N (i + 1) - P.gridPoint N (i - 1)| = 2 * P.dz N := by
      rw [P.gridPoint_def, P.gridPoint_def, Nat.cast_pred hi1,
        show P.zLeft + ((i + 1 : ℕ) : ℝ) * P.dz N - (P.zLeft + ((i : ℝ) - 1) * P.dz N) =
          2 * P.dz N by push_cast; ring, abs_of_pos (by positivity)]
    rw [hdist] at hlip
    exact (div_le_iff₀ (by positivity : 0 < 2 * P.dz N)).mpr hlip
  refine ⟨fun i hi1 hiN ↦ ?_, fun i hi1 hiN ↦ ?_⟩
  · have hi_mem := P.gridPoint_mem_Icc (by omega) (show i ≤ N by omega)
    have hb_gt := P.hb_pos _ hi_mem
    have hb_pos := heps.trans hb_gt
    have hdb := hcd1_bd hb_diff1 i hi1 hiN
    rw [CompactConvDiffPDE.gammaCoeff_def, hMγ]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_of_pos hb_pos]
      exact div_le_div₀ hMa_pos.le (ha_le _ hi_mem) heps hb_gt.le
    · rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hb_pos]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hdb (by norm_num))
        heps hb_gt.le
  · have him := P.gridPoint_mem_Icc (by omega) (show i - 1 ≤ N by omega)
    have hi_mem := P.gridPoint_mem_Icc (by omega) (show i ≤ N by omega)
    have hip := P.gridPoint_mem_Icc (by omega) (show i + 1 ≤ N by omega)
    have hb_gt := P.hb_pos _ hi_mem
    have hb_pos := heps.trans hb_gt
    have hbinv : (P.b (P.gridPoint N i))⁻¹ ≤ P.eps⁻¹ := inv_anti₀ heps hb_gt.le
    have hda := hcd1_bd ha_diff1 i hi1 hiN
    have hdb := hcd1_bd hb_diff1 i hi1 hiN
    have hx1 : P.gridPoint N i = P.gridPoint N (i - 1) + P.dz N := by
      rw [P.gridPoint_def, P.gridPoint_def, Nat.cast_pred hi1]; ring
    have hx2 : P.gridPoint N (i + 1) = P.gridPoint N i + P.dz N := by
      rw [P.gridPoint_def, P.gridPoint_def]; push_cast; ring
    have hdda : |centralDiff2 (P.dz N) (fun k ↦ P.a (P.gridPoint N k)) i| ≤ 2 * Ma₂ := by
      rw [centralDiff2_apply]; exact ha_diff2 hdz_pos him hip hx1 hx2
    have hddb : |centralDiff2 (P.dz N) (fun k ↦ P.b (P.gridPoint N k)) i| ≤ 2 * Mb₂ := by
      rw [centralDiff2_apply]; exact hb_diff2 hdz_pos him hip hx1 hx2
    have hdiv_a : |P.a (P.gridPoint N i)| / P.b (P.gridPoint N i) ≤ Ma / P.eps := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul (ha_le _ hi_mem) hbinv (inv_nonneg.mpr hb_pos.le) hMa_pos.le
    have hdiv_2 : 2 / P.b (P.gridPoint N i) ≤ 2 / P.eps := by
      rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hbinv (by norm_num)
    constructor
    · rw [CompactConvDiffPDE.zetaCoeff_def, sub_sub_cancel_left, abs_neg, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ P.dz N ^ 2 / 12)]
      have htri : |P.a (P.gridPoint N i) / P.b (P.gridPoint N i) *
            centralDiff1 (P.dz N) (fun k ↦ P.a (P.gridPoint N k)) i +
          2 / P.b (P.gridPoint N i) *
            centralDiff1 (P.dz N) (fun k ↦ P.a (P.gridPoint N k)) i *
            centralDiff1 (P.dz N) (fun k ↦ P.b (P.gridPoint N k)) i -
          centralDiff2 (P.dz N) (fun k ↦ P.a (P.gridPoint N k)) i| ≤
          Ma / P.eps * Ma₁ + 2 / P.eps * Ma₁ * Mb₁ + 2 * Ma₂ := by
        refine (abs_sub _ _).trans (add_le_add ?_ hdda)
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_div, abs_of_pos hb_pos]
          exact mul_le_mul hdiv_a hda (abs_nonneg _) (by positivity)
        · rw [abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hb_pos]
          exact mul_le_mul (mul_le_mul hdiv_2 hda (abs_nonneg _) (by positivity))
            hdb (abs_nonneg _) (by positivity)
      calc P.dz N ^ 2 / 12 * _
          ≤ P.dz N ^ 2 / 12 * (Ma / P.eps * Ma₁ + 2 / P.eps * Ma₁ * Mb₁ + 2 * Ma₂) :=
            mul_le_mul_of_nonneg_left htri (by positivity)
        _ = Kζ * P.dz N ^ 2 := by rw [hKζ]; ring
    · rw [CompactConvDiffPDE.alphaCoeff_def, add_sub_cancel_left, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ P.dz N ^ 2 / 12)]
      have hdiv_a2 : |P.a (P.gridPoint N i)| ^ 2 / P.b (P.gridPoint N i) ≤ Ma ^ 2 / P.eps := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (ha_le _ hi_mem) 2) hbinv
          (inv_nonneg.mpr hb_pos.le) (by positivity)
      have htri : |P.a (P.gridPoint N i) / P.b (P.gridPoint N i) *
            centralDiff1 (P.dz N) (fun k ↦ P.b (P.gridPoint N k)) i -
          2 * centralDiff1 (P.dz N) (fun k ↦ P.a (P.gridPoint N k)) i +
          centralDiff2 (P.dz N) (fun k ↦ P.b (P.gridPoint N k)) i -
          2 / P.b (P.gridPoint N i) *
            centralDiff1 (P.dz N) (fun k ↦ P.b (P.gridPoint N k)) i ^ 2 +
          P.a (P.gridPoint N i) ^ 2 / P.b (P.gridPoint N i)| ≤
          Ma / P.eps * Mb₁ + 2 * Ma₁ + 2 * Mb₂ + 2 / P.eps * Mb₁ ^ 2 + Ma ^ 2 / P.eps := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (abs_sub _ _).trans (add_le_add ?_ ?_)
          · refine (abs_add_le _ _).trans (add_le_add ?_ hddb)
            refine (abs_sub _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul, abs_div, abs_of_pos hb_pos]
              exact mul_le_mul hdiv_a hdb (abs_nonneg _) (by positivity)
            · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              exact mul_le_mul_of_nonneg_left hda (by norm_num)
          · rw [abs_mul, abs_pow, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_pos hb_pos]
            exact mul_le_mul hdiv_2 (pow_le_pow_left₀ (abs_nonneg _) hdb 2)
              (by positivity) (by positivity)
        · rw [abs_div, abs_pow, abs_of_pos hb_pos]; exact hdiv_a2
      calc P.dz N ^ 2 / 12 * _
          ≤ P.dz N ^ 2 / 12 *
              (Ma / P.eps * Mb₁ + 2 * Ma₁ + 2 * Mb₂ + 2 / P.eps * Mb₁ ^ 2 + Ma ^ 2 / P.eps) :=
            mul_le_mul_of_nonneg_left htri (by positivity)
        _ = Kα * P.dz N ^ 2 := by rw [hKα]; ring

private lemma compactMatW_quad_identity (P : CompactConvDiffPDE) {N : ℕ} (hN : 2 ≤ N)
    {dv : ℝ} (hdv : 0 < dv) (hX : IsUnit (P.compactMatX N dv))
    (d : Fin (N - 1) → ℝ) (x : Fin (N - 1) → ℝ) :
    let Ds : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ := Matrix.diagonal d
    let T : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ := Ds * (dv • P.compactMatX N dv)
    let WT : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ := T * P.compactMatW N dv * T⁻¹
    let w : Fin (N - 1) → ℝ := T⁻¹ *ᵥ x
    IsUnit T →
      dotProduct x ((WT + WTᵀ) *ᵥ x) =
        2 * (dv / P.dz N ^ 2) *
          dotProduct ((dv • P.compactMatX N dv) *ᵥ w)
            (Matrix.diagonal (fun k : Fin (N - 1) ↦ d k ^ 2) *ᵥ
              ((P.dz N ^ 2 • P.compactMatY N dv) *ᵥ w)) := by
  intro Ds T WT w hT_unit
  have hdz_pos : 0 < P.dz N := P.dz_pos (by omega)
  have hWt : dotProduct x (WTᵀ *ᵥ x) = dotProduct x (WT *ᵥ x) := by
    rw [Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec]
  rw [Matrix.add_mulVec, dotProduct_add, hWt]
  have hTw : T *ᵥ w = x := by
    dsimp [w]; rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hT_unit),
      Matrix.one_mulVec]
  have hWTmul : WT *ᵥ x = T *ᵥ (P.compactMatW N dv *ᵥ w) := by
    dsimp [WT, w]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hXW : (dv • P.compactMatX N dv) *ᵥ (P.compactMatW N dv *ᵥ w) =
      (dv / P.dz N ^ 2) • ((P.dz N ^ 2 • P.compactMatY N dv) *ᵥ w) := by
    rw [Matrix.mulVec_mulVec, CompactConvDiffPDE.compactMatW_def, Matrix.smul_mul,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hX),
      Matrix.one_mul, Matrix.smul_mulVec, Matrix.smul_mulVec, smul_smul]
    congr 1; field_simp [hdz_pos.ne']
  have hDsT : Dsᵀ = Ds := Matrix.diagonal_transpose d
  have hWTx : dotProduct x (WT *ᵥ x) =
      (dv / P.dz N ^ 2) *
        dotProduct ((dv • P.compactMatX N dv) *ᵥ w)
          (Matrix.diagonal (fun k : Fin (N - 1) ↦ d k ^ 2) *ᵥ
            ((P.dz N ^ 2 • P.compactMatY N dv) *ᵥ w)) := by
    rw [hWTmul, ← hTw]
    dsimp [T]
    rw [← Matrix.mulVec_mulVec w Ds, ← Matrix.mulVec_mulVec (P.compactMatW N dv *ᵥ w) Ds]
    calc dotProduct (Ds *ᵥ ((dv • P.compactMatX N dv) *ᵥ w))
          (Ds *ᵥ ((dv • P.compactMatX N dv) *ᵥ (P.compactMatW N dv *ᵥ w)))
        = dotProduct (Dsᵀ *ᵥ ((dv • P.compactMatX N dv) *ᵥ w))
            (Ds *ᵥ ((dv • P.compactMatX N dv) *ᵥ (P.compactMatW N dv *ᵥ w))) := by
          rw [hDsT]
      _ = dotProduct (((dv • P.compactMatX N dv) *ᵥ w) ᵥ* Ds)
            (Ds *ᵥ ((dv • P.compactMatX N dv) *ᵥ (P.compactMatW N dv *ᵥ w))) := by
          rw [Matrix.mulVec_transpose]
      _ = dotProduct ((dv • P.compactMatX N dv) *ᵥ w)
            (Ds *ᵥ (Ds *ᵥ ((dv • P.compactMatX N dv) *ᵥ (P.compactMatW N dv *ᵥ w)))) :=
          (Matrix.dotProduct_mulVec _ _ _).symm
      _ = _ := by
          rw [Matrix.mulVec_mulVec _ Ds Ds, Matrix.diagonal_mul_diagonal, hXW,
            show (fun i : Fin (N - 1) ↦ d i * d i) = fun i ↦ d i ^ 2 from
              funext fun i ↦ by ring,
            Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  linarith

private lemma compactMatW_quad_pos (P : CompactConvDiffPDE) {N : ℕ} (hN : 2 ≤ N)
    {dv : ℝ} (hdv : 0 < dv)
    {Mf Mγ Ldom Kζ Kα muMin muMax C_err : ℝ}
    (hMf_nn : 0 ≤ Mf) (hMγ_nn : 0 ≤ Mγ) (hKζ_nn : 0 ≤ Kζ) (hKα_nn : 0 ≤ Kα)
    (hmuMin_pos : 0 < muMin) (hmuMax_pos : 0 < muMax) (hLdom : Ldom = P.zRight - P.zLeft)
    (hdz_one : P.dz N ≤ 1)
    (hC_err : C_err =
      (muMax / 6) * Mf + (muMax / 12) * Mγ * (2 + Mf) +
        (Ldom + 1 / 6 + Mγ / 12) * (muMax / P.eps) * (2 * Kα + Kζ))
    (hdz_err : C_err * P.dz N ≤ muMin / 4)
    (μ : ℕ → ℝ)
    (hf_bd : ∀ k ≤ N, |P.a (P.gridPoint N k) / P.b (P.gridPoint N k)| ≤ Mf)
    (hhf_bd : ∀ k ≤ N, (P.dz N / 2) * |P.a (P.gridPoint N k) / P.b (P.gridPoint N k)| ≤ 1 / 4)
    (hμ_bd : ∀ k ≤ N, muMin ≤ μ k ∧ μ k ≤ muMax)
    (hμ_step : ∀ k < N, μ (k + 1) * (1 + (P.dz N / 2) *
      (P.a (P.gridPoint N (k + 1)) / P.b (P.gridPoint N (k + 1)))) =
      μ k * (1 - (P.dz N / 2) * (P.a (P.gridPoint N k) / P.b (P.gridPoint N k))))
    (hγ_bd : ∀ i, 1 ≤ i → i ≤ N - 1 → |P.gammaCoeff N i| ≤ Mγ)
    (hcoeff_R : ∀ i, 1 ≤ i → i ≤ N - 1 →
      |P.zetaCoeff N i - P.a (P.gridPoint N i)| ≤ Kζ * P.dz N ^ 2 ∧
      |P.alphaCoeff N i - P.b (P.gridPoint N i)| ≤ Kα * P.dz N ^ 2)
    (w : Fin (N - 1) → ℝ) (hw0 : w ≠ 0) :
    let d : Fin (N - 1) → ℝ := fun k ↦ Real.sqrt (μ (k.1 + 1) / P.b (P.gridPoint N (k.1 + 1)))
    0 < dotProduct ((dv • P.compactMatX N dv) *ᵥ w)
      (Matrix.diagonal (fun k : Fin (N - 1) ↦ d k ^ 2) *ᵥ
        ((P.dz N ^ 2 • P.compactMatY N dv) *ᵥ w)) := by
  intro d
  have heps : 0 < P.eps := P.heps
  have hdz_pos : 0 < P.dz N := P.dz_pos (by omega)
  let f : ℕ → ℝ := fun k ↦ P.a (P.gridPoint N k) / P.b (P.gridPoint N k)
  let h : ℝ := P.dz N / 2
  have hh_nn : 0 ≤ h := by positivity
  let u : ℕ → ℝ := fun k ↦ discWExt w (k + 1) - discWExt w k
  let Lw : Fin (N - 1) → ℝ := fun k ↦ u k.1 - u (k.1 + 1)
  let D1w : Fin (N - 1) → ℝ := fun k ↦ u (k.1 + 1) + u k.1
  let U : ℝ := ∑ k ∈ Finset.range N, u k ^ 2
  obtain ⟨hU_pos, hpoinc, hL4, hD4, hμ_L⟩ := disc_poincare_and_diff_bounds hN w
  have hU_pos' : 0 < U := hU_pos hw0
  have hXw : ∀ k : Fin (N - 1),
      ((dv • P.compactMatX N dv) *ᵥ w) k =
        w k - (1 / 12) * Lw k - (P.dz N * P.gammaCoeff N (k.1 + 1) / 24) * D1w k := fun k ↦ by
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, CompactConvDiffPDE.compactMatX_def,
      tridiag_mulVec_discWExt, P.pCoeff_def, P.qCoeff_def, P.rCoeff_def]
    dsimp [Lw, D1w, u]
    rw [discWExt_succ w k]
    have hne : dv ≠ 0 := hdv.ne'
    field_simp [hne]; ring
  have hYw : ∀ k : Fin (N - 1),
      ((P.dz N ^ 2 • P.compactMatY N dv) *ᵥ w) k =
        P.alphaCoeff N (k.1 + 1) * Lw k + (P.dz N / 2) * P.zetaCoeff N (k.1 + 1) * D1w k :=
    fun k ↦ by
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, CompactConvDiffPDE.compactMatY_def,
      tridiag_mulVec_discWExt, P.lCoeff_def, P.mCoeff_def, P.nCoeff_def]
    dsimp [Lw, D1w, u]
    rw [discWExt_succ w k]
    have hne : P.dz N ≠ 0 := hdz_pos.ne'
    field_simp [hne]; ring
  have hdot_expand :
      dotProduct ((dv • P.compactMatX N dv) *ᵥ w)
        (Matrix.diagonal (fun k : Fin (N - 1) ↦ d k ^ 2) *ᵥ
          ((P.dz N ^ 2 • P.compactMatY N dv) *ᵥ w)) =
        ∑ k : Fin (N - 1), ((dv • P.compactMatX N dv) *ᵥ w) k *
          ((μ (k.1 + 1) / P.b (P.gridPoint N (k.1 + 1))) *
            ((P.dz N ^ 2 • P.compactMatY N dv) *ᵥ w) k) := by
    rw [dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mulVec_diagonal]
    have hk_mem := P.gridPoint_mem_Icc (by omega) (show k.1 + 1 ≤ N by omega)
    have hdk : d k ^ 2 = μ (k.1 + 1) / P.b (P.gridPoint N (k.1 + 1)) := by
      dsimp [d]
      exact Real.sq_sqrt (div_nonneg (hmuMin_pos.le.trans (hμ_bd (k.1 + 1) (by omega)).1)
        (P.b_pos_of_mem_Icc hk_mem).le)
    rw [hdk]
  let Y0w : Fin (N - 1) → ℝ := fun k ↦
    P.b (P.gridPoint N (k.1 + 1)) * Lw k + h * P.a (P.gridPoint N (k.1 + 1)) * D1w k
  let RYw : Fin (N - 1) → ℝ := fun k ↦
    (P.alphaCoeff N (k.1 + 1) - P.b (P.gridPoint N (k.1 + 1))) * Lw k +
      h * (P.zetaCoeff N (k.1 + 1) - P.a (P.gridPoint N (k.1 + 1))) * D1w k
  let Exw : Fin (N - 1) → ℝ := fun k ↦ -(P.dz N * P.gammaCoeff N (k.1 + 1) / 24) * D1w k
  have hsplit_sum :
      dotProduct ((dv • P.compactMatX N dv) *ᵥ w)
        (Matrix.diagonal (fun k : Fin (N - 1) ↦ d k ^ 2) *ᵥ
          ((P.dz N ^ 2 • P.compactMatY N dv) *ᵥ w)) =
        (∑ k : Fin (N - 1), μ (k.1 + 1) * w k * (Lw k + h * f (k.1 + 1) * D1w k)) -
        (1 / 12) * (∑ k : Fin (N - 1), μ (k.1 + 1) * Lw k ^ 2) -
        (1 / 12) * (∑ k : Fin (N - 1), h * μ (k.1 + 1) * f (k.1 + 1) * (Lw k * D1w k)) +
        (∑ k : Fin (N - 1), Exw k * ((μ (k.1 + 1) / P.b (P.gridPoint N (k.1 + 1))) * Y0w k)) +
        (∑ k : Fin (N - 1), ((dv • P.compactMatX N dv) *ᵥ w) k *
          ((μ (k.1 + 1) / P.b (P.gridPoint N (k.1 + 1))) * RYw k)) := by
    rw [hdot_expand]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_mem := P.gridPoint_mem_Icc (by omega) (show k.1 + 1 ≤ N by omega)
    have hbk_ne : P.b (P.gridPoint N (k.1 + 1)) ≠ 0 := (P.b_pos_of_mem_Icc hk_mem).ne'
    rw [hXw k, hYw k]; dsimp [Y0w, RYw, Exw, f, h]; field_simp [hbk_ne]; ring
  have hmain_sl :
      (5 / 12) * muMin * U ≤
        (∑ k : Fin (N - 1), μ (k.1 + 1) * w k * (Lw k + h * f (k.1 + 1) * D1w k)) -
          (1 / 12) * (∑ k : Fin (N - 1), μ (k.1 + 1) * Lw k ^ 2) := by
    have hid := disc_sturm_liouville_identity hN h f μ hμ_step w
    dsimp only at hid
    have hL_ub := hμ_L μ (fun k hk ↦ hmuMin_pos.le.trans (hμ_bd k hk).1)
    have hterm : ∑ k ∈ Finset.range N, (5 / 12) * muMin * u k ^ 2 ≤
        ∑ k ∈ Finset.range N,
          (μ k * (1 - h * f k) - (1 / 6) * (μ k + μ (k + 1))) * u k ^ 2 := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hμk_ge : muMin ≤ μ k := (hμ_bd k (by omega)).1
      have hfk_abs : |h * f k| ≤ 1 / 4 := by
        rw [abs_mul, abs_of_nonneg hh_nn]; exact hhf_bd k (by omega)
      have hfk1_abs : |h * f (k + 1)| ≤ 1 / 4 := by
        rw [abs_mul, abs_of_nonneg hh_nn]; exact hhf_bd (k + 1) (by omega)
      have hfk := abs_le.mp hfk_abs
      have hfk1 := abs_le.mp hfk1_abs
      have h1mfk_lb : 3 / 4 ≤ 1 - h * f k := by linarith only [hfk]
      have h1pfk1_lb : 3 / 4 ≤ 1 + h * f (k + 1) := by linarith only [hfk1]
      have hstep_eq : μ (k + 1) * (1 + h * f (k + 1)) = μ k * (1 - h * f k) := hμ_step k hk
      have hμk1_le : μ (k + 1) ≤ (4 / 3) * (μ k * (1 - h * f k)) := by
        have h34 : μ (k + 1) * (3 / 4 : ℝ) ≤ μ (k + 1) * (1 + h * f (k + 1)) :=
          mul_le_mul_of_nonneg_left h1pfk1_lb (hmuMin_pos.le.trans (hμ_bd (k + 1) (by omega)).1)
        linarith only [h34, hstep_eq]
      have hcoeff : (5 / 12) * muMin ≤ μ k * (1 - h * f k) - (1 / 6) * (μ k + μ (k + 1)) := by
        nlinarith only [hmuMin_pos.le.trans hμk_ge, hμk_ge, h1mfk_lb, hμk1_le]
      exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
    have hsum_L : ∑ k ∈ Finset.range N, (5 / 12) * muMin * u k ^ 2 = (5 / 12) * muMin * U := by
      dsimp [U]; rw [Finset.mul_sum]
    have hsum_R : ∑ k ∈ Finset.range N,
        (μ k * (1 - h * f k) - (1 / 6) * (μ k + μ (k + 1))) * u k ^ 2 =
        (∑ k ∈ Finset.range N, μ k * (1 - h * f k) * u k ^ 2) -
          (1 / 12) * ∑ k ∈ Finset.range N, 2 * (μ k + μ (k + 1)) * u k ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    linarith only [hid, hL_ub, hterm, hsum_L, hsum_R]
  have hLD_amgm : ∑ k : Fin (N - 1), |Lw k * D1w k| ≤ 4 * U := by
    have h1 : ∀ k : Fin (N - 1), |Lw k * D1w k| ≤ (1 / 2) * (Lw k ^ 2 + D1w k ^ 2) := fun k ↦ by
      rw [abs_mul]
      nlinarith only [sq_nonneg (|Lw k| - |D1w k|), sq_abs (Lw k), sq_abs (D1w k)]
    calc ∑ k : Fin (N - 1), |Lw k * D1w k|
        ≤ ∑ k : Fin (N - 1), (1 / 2) * (Lw k ^ 2 + D1w k ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ h1 k
      _ = (1 / 2) * ((∑ k : Fin (N - 1), Lw k ^ 2) + ∑ k : Fin (N - 1), D1w k ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ (1 / 2) * (4 * U + 4 * U) := by linarith only [hL4, hD4]
      _ = 4 * U := by ring
  have hE1 :
      |((1 / 12 : ℝ) * ∑ k : Fin (N - 1), h * μ (k.1 + 1) * f (k.1 + 1) * (Lw k * D1w k))| ≤
        (muMax / 6) * Mf * P.dz N * U := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12)]
    have hterm : ∑ k : Fin (N - 1), |h * μ (k.1 + 1) * f (k.1 + 1) * (Lw k * D1w k)| ≤
        (P.dz N / 2 * muMax * Mf) * (4 * U) := by
      calc ∑ k : Fin (N - 1), |h * μ (k.1 + 1) * f (k.1 + 1) * (Lw k * D1w k)|
          ≤ ∑ k : Fin (N - 1), (P.dz N / 2 * muMax * Mf) * |Lw k * D1w k| := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hh_nn,
              abs_of_pos (hmuMin_pos.trans_le (hμ_bd (k.1 + 1) (by omega)).1)]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left (hμ_bd (k.1 + 1) (by omega)).2 hh_nn)
                (hf_bd (k.1 + 1) (by omega)) (abs_nonneg _) (by positivity))
              (abs_nonneg _)
        _ = (P.dz N / 2 * muMax * Mf) * ∑ k : Fin (N - 1), |Lw k * D1w k| := by
            rw [Finset.mul_sum]
        _ ≤ (P.dz N / 2 * muMax * Mf) * (4 * U) :=
            mul_le_mul_of_nonneg_left hLD_amgm (by positivity)
    calc (1 / 12 : ℝ) * |∑ k : Fin (N - 1), _|
        ≤ (1 / 12 : ℝ) * ∑ k : Fin (N - 1), |h * μ (k.1 + 1) * f (k.1 + 1) * (Lw k * D1w k)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
      _ ≤ (1 / 12 : ℝ) * ((P.dz N / 2 * muMax * Mf) * (4 * U)) :=
          mul_le_mul_of_nonneg_left hterm (by norm_num)
      _ = (muMax / 6) * Mf * P.dz N * U := by ring
  have hE2 :
      |∑ k : Fin (N - 1), Exw k * ((μ (k.1 + 1) / P.b (P.gridPoint N (k.1 + 1))) * Y0w k)| ≤
        (muMax / 12) * Mγ * (2 + Mf) * P.dz N * U := by
    have hid_k : ∀ k : Fin (N - 1),
        Exw k * ((μ (k.1 + 1) / P.b (P.gridPoint N (k.1 + 1))) * Y0w k) =
          -(P.dz N * P.gammaCoeff N (k.1 + 1) / 24) * μ (k.1 + 1) *
            (Lw k * D1w k + h * f (k.1 + 1) * D1w k ^ 2) := fun k ↦ by
      have hk_mem := P.gridPoint_mem_Icc (by omega) (show k.1 + 1 ≤ N by omega)
      have hbk_ne := (P.b_pos_of_mem_Icc hk_mem).ne'
      dsimp [Exw, Y0w, f]; field_simp [hbk_ne]
    have hterm : ∀ k : Fin (N - 1),
        |Exw k * ((μ (k.1 + 1) / P.b (P.gridPoint N (k.1 + 1))) * Y0w k)| ≤
          (P.dz N * Mγ / 24) * muMax * (|Lw k * D1w k| + (Mf / 2) * D1w k ^ 2) := fun k ↦ by
      rw [hid_k, abs_mul, abs_mul, abs_neg, abs_div, abs_mul, abs_of_pos hdz_pos,
        abs_of_pos (by norm_num : (0 : ℝ) < 24),
        abs_of_pos (hmuMin_pos.trans_le (hμ_bd (k.1 + 1) (by omega)).1)]
      have h1 : P.dz N * |P.gammaCoeff N (k.1 + 1)| / 24 * μ (k.1 + 1) ≤
          (P.dz N * Mγ / 24) * muMax :=
        mul_le_mul
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hγ_bd (k.1 + 1) (Nat.succ_pos _) (by omega)) hdz_pos.le)
            (by norm_num))
          (hμ_bd (k.1 + 1) (by omega)).2 (hmuMin_pos.le.trans (hμ_bd (k.1 + 1) (by omega)).1)
          (by positivity)
      have h2 : |Lw k * D1w k + h * f (k.1 + 1) * D1w k ^ 2| ≤
          |Lw k * D1w k| + (Mf / 2) * D1w k ^ 2 := by
        refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg hh_nn, abs_sq]
        have hhf : h * |f (k.1 + 1)| ≤ Mf / 2 := by
          have h12 : h ≤ 1 / 2 := by dsimp [h]; linarith only [hdz_one]
          have := mul_le_mul h12 (hf_bd (k.1 + 1) (by omega)) (abs_nonneg _) (by norm_num)
          linarith only [this]
        exact mul_le_mul_of_nonneg_right hhf (sq_nonneg _)
      exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    calc |∑ k : Fin (N - 1), _|
        ≤ ∑ k : Fin (N - 1),
            |Exw k * ((μ (k.1 + 1) / P.b (P.gridPoint N (k.1 + 1))) * Y0w k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin (N - 1),
            (P.dz N * Mγ / 24) * muMax * (|Lw k * D1w k| + (Mf / 2) * D1w k ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ hterm k
      _ = (P.dz N * Mγ / 24) * muMax *
            ((∑ k : Fin (N - 1), |Lw k * D1w k|) + (Mf / 2) * ∑ k : Fin (N - 1), D1w k ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (P.dz N * Mγ / 24) * muMax * (4 * U + (Mf / 2) * (4 * U)) :=
          mul_le_mul_of_nonneg_left (add_le_add hLD_amgm
            (mul_le_mul_of_nonneg_left hD4 (by positivity))) (by positivity)
      _ = (muMax / 12) * Mγ * (2 + Mf) * P.dz N * U := by ring
  have hwL : ∑ k : Fin (N - 1), |w k| * |Lw k| ≤ 2 * (N : ℝ) * U :=
    disc_cross_bound hN U w Lw hpoinc hL4
  have hwD : ∑ k : Fin (N - 1), |w k| * |D1w k| ≤ 2 * (N : ℝ) * U :=
    disc_cross_bound hN U w D1w hpoinc hD4
  have hE3 : |∑ k : Fin (N - 1), ((dv • P.compactMatX N dv) *ᵥ w) k *
        ((μ (k.1 + 1) / P.b (P.gridPoint N (k.1 + 1))) * RYw k)| ≤
      (Ldom + 1 / 6 + Mγ / 12) * (muMax / P.eps) * (2 * Kα + Kζ) * P.dz N * U := by
    have hterm : ∀ k : Fin (N - 1),
        |((dv • P.compactMatX N dv) *ᵥ w) k *
          ((μ (k.1 + 1) / P.b (P.gridPoint N (k.1 + 1))) * RYw k)| ≤
          (muMax / P.eps) * P.dz N ^ 2 *
            (|w k| + (1 / 12) * |Lw k| + (Mγ / 24) * |D1w k|) *
            (Kα * |Lw k| + (Kζ / 2) * |D1w k|) := fun k ↦ by
      have hk_mem := P.gridPoint_mem_Icc (by omega) (show k.1 + 1 ≤ N by omega)
      have hbk_gt := P.hb_pos _ hk_mem
      have hbk_pos := heps.trans hbk_gt
      have hμb : |μ (k.1 + 1) / P.b (P.gridPoint N (k.1 + 1))| ≤ muMax / P.eps := by
        rw [abs_div, abs_of_pos (hmuMin_pos.trans_le (hμ_bd (k.1 + 1) (by omega)).1),
          abs_of_pos hbk_pos]
        exact div_le_div₀ hmuMax_pos.le (hμ_bd (k.1 + 1) (by omega)).2 heps hbk_gt.le
      have hXw_le : |((dv • P.compactMatX N dv) *ᵥ w) k| ≤
          |w k| + (1 / 12) * |Lw k| + (Mγ / 24) * |D1w k| := by
        rw [hXw k]
        refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add le_rfl ?_)) ?_)
        · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12)]
        · rw [abs_mul, abs_div, abs_mul, abs_of_pos hdz_pos,
            abs_of_pos (by norm_num : (0 : ℝ) < 24)]
          have h1 : P.dz N * |P.gammaCoeff N (k.1 + 1)| / 24 ≤ Mγ / 24 := by
            have h1' := mul_le_mul hdz_one (hγ_bd (k.1 + 1) (Nat.succ_pos _) (by omega))
              (abs_nonneg _) zero_le_one
            linarith only [h1']
          exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      obtain ⟨hζk, hαk⟩ := hcoeff_R (k.1 + 1) (Nat.succ_pos _) (by omega)
      have hRY_le : |RYw k| ≤ P.dz N ^ 2 * (Kα * |Lw k| + (Kζ / 2) * |D1w k|) := by
        dsimp [RYw]
        refine (abs_add_le _ _).trans ?_
        have h1 : |(P.alphaCoeff N (k.1 + 1) - P.b (P.gridPoint N (k.1 + 1))) * Lw k| ≤
            P.dz N ^ 2 * (Kα * |Lw k|) := by
          rw [abs_mul]
          have h1' := mul_le_mul_of_nonneg_right hαk (abs_nonneg (Lw k))
          linarith only [h1']
        have h2 : |h * (P.zetaCoeff N (k.1 + 1) - P.a (P.gridPoint N (k.1 + 1))) * D1w k| ≤
            P.dz N ^ 2 * ((Kζ / 2) * |D1w k|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hh_nn]
          have hh12 : h ≤ 1 / 2 := by dsimp [h]; linarith only [hdz_one]
          have h2' := mul_le_mul_of_nonneg_right (mul_le_mul hh12 hζk (abs_nonneg _) (by norm_num))
            (abs_nonneg (D1w k))
          linarith only [h2']
        linarith only [h1, h2]
      rw [abs_mul, abs_mul]
      have hprod := mul_le_mul hXw_le (mul_le_mul hμb hRY_le (abs_nonneg _) (by positivity))
        (by positivity) (by positivity)
      linarith only [hprod]
    have hNdz : (N : ℝ) * P.dz N = Ldom := by
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hLdom, P.dz_def]; field_simp [hNne]
    have hquad_sum :
        ∑ k : Fin (N - 1), (|w k| + (1 / 12) * |Lw k| + (Mγ / 24) * |D1w k|) *
          (Kα * |Lw k| + (Kζ / 2) * |D1w k|) ≤
          Kα * (2 * (N : ℝ) * U + (1 / 3 + Mγ / 6) * U) +
            (Kζ / 2) * (2 * (N : ℝ) * U + (1 / 3 + Mγ / 6) * U) := by
      have hpt : ∀ k : Fin (N - 1),
          (|w k| + (1 / 12) * |Lw k| + (Mγ / 24) * |D1w k|) *
            (Kα * |Lw k| + (Kζ / 2) * |D1w k|) =
            Kα * (|w k| * |Lw k| + (1 / 12) * Lw k ^ 2 + (Mγ / 24) * |Lw k * D1w k|) +
              (Kζ / 2) *
                (|w k| * |D1w k| + (1 / 12) * |Lw k * D1w k| + (Mγ / 24) * D1w k ^ 2) :=
        fun k ↦ by rw [abs_mul, ← sq_abs (Lw k), ← sq_abs (D1w k)]; ring
      simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 : ∑ k : Fin (N - 1), |w k| * |Lw k| + (1 / 12) * ∑ k : Fin (N - 1), Lw k ^ 2 +
          (Mγ / 24) * ∑ k : Fin (N - 1), |Lw k * D1w k| ≤
          2 * (N : ℝ) * U + (1 / 3 + Mγ / 6) * U := by
        have h1' := mul_le_mul_of_nonneg_left hLD_amgm (by positivity : 0 ≤ Mγ / 24)
        linarith only [hwL, hL4, h1']
      have h2 : ∑ k : Fin (N - 1), |w k| * |D1w k| +
          (1 / 12) * ∑ k : Fin (N - 1), |Lw k * D1w k| +
          (Mγ / 24) * ∑ k : Fin (N - 1), D1w k ^ 2 ≤
          2 * (N : ℝ) * U + (1 / 3 + Mγ / 6) * U := by
        have h2' := mul_le_mul_of_nonneg_left hD4 (by positivity : 0 ≤ Mγ / 24)
        linarith only [hwD, hLD_amgm, h2']
      exact add_le_add (mul_le_mul_of_nonneg_left h1 hKα_nn)
        (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hLdom_pos : 0 < Ldom := by rw [hLdom]; exact sub_pos.mpr P.hz
    calc |∑ k : Fin (N - 1), _|
        ≤ ∑ k : Fin (N - 1), |((dv • P.compactMatX N dv) *ᵥ w) k *
            ((μ (k.1 + 1) / P.b (P.gridPoint N (k.1 + 1))) * RYw k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin (N - 1), (muMax / P.eps) * P.dz N ^ 2 *
            (|w k| + (1 / 12) * |Lw k| + (Mγ / 24) * |D1w k|) *
            (Kα * |Lw k| + (Kζ / 2) * |D1w k|) := Finset.sum_le_sum fun k _ ↦ hterm k
      _ = (muMax / P.eps) * P.dz N ^ 2 *
            ∑ k : Fin (N - 1), (|w k| + (1 / 12) * |Lw k| + (Mγ / 24) * |D1w k|) *
              (Kα * |Lw k| + (Kζ / 2) * |D1w k|) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ (muMax / P.eps) * P.dz N ^ 2 *
            (Kα * (2 * (N : ℝ) * U + (1 / 3 + Mγ / 6) * U) +
              (Kζ / 2) * (2 * (N : ℝ) * U + (1 / 3 + Mγ / 6) * U)) :=
          mul_le_mul_of_nonneg_left hquad_sum (by positivity)
      _ = (muMax / P.eps) * (2 * Kα + Kζ) * P.dz N *
            (((N : ℝ) * P.dz N) * U + (1 / 6 + Mγ / 12) * P.dz N * U) := by ring
      _ = (muMax / P.eps) * (2 * Kα + Kζ) * P.dz N *
            (Ldom * U + (1 / 6 + Mγ / 12) * P.dz N * U) := by rw [hNdz]
      _ ≤ (muMax / P.eps) * (2 * Kα + Kζ) * P.dz N *
            (Ldom * U + (1 / 6 + Mγ / 12) * 1 * U) := by
          have h1 : (1 / 6 + Mγ / 12) * P.dz N * U ≤ (1 / 6 + Mγ / 12) * 1 * U :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdz_one (by positivity))
              hU_pos'.le
          gcongr
      _ = (Ldom + 1 / 6 + Mγ / 12) * (muMax / P.eps) * (2 * Kα + Kζ) * P.dz N * U := by ring
  have h1 := (abs_le.mp hE1).2
  have h2 := (abs_le.mp hE2).1
  have h3 := (abs_le.mp hE3).1
  have hsum_err : C_err * P.dz N * U ≤ (muMin / 4) * U :=
    mul_le_mul_of_nonneg_right hdz_err hU_pos'.le
  rw [hC_err] at hsum_err
  have hrem : (muMin / 6) * U ≤
      dotProduct ((dv • P.compactMatX N dv) *ᵥ w)
        (Matrix.diagonal (fun k : Fin (N - 1) ↦ d k ^ 2) *ᵥ
          ((P.dz N ^ 2 • P.compactMatY N dv) *ᵥ w)) := by
    linarith only [hsplit_sum, hmain_sl, h1, h2, h3, hsum_err]
  exact lt_of_lt_of_le (by positivity) hrem

/-- Uniform discrete Sturm–Liouville integrating-factor similarity symmetrization for every
`P : CompactConvDiffPDE`: for sufficiently small `dz₀ > 0`, there is `K > 0` such that whenever
`2 ≤ N`, `P.dz N ≤ dz₀`, and `dv > 0`, `X` is invertible and there exists a unit similarity `T`
with `‖T‖ * ‖T⁻¹‖ ≤ K` and `(T * W * T⁻¹ + (T * W * T⁻¹)ᵀ).PosDef`. -/
theorem compactMatW_posDef_conj_exists (P : CompactConvDiffPDE) :
    ∃ dz₀ > 0, ∃ K > 0, ∀ {N : ℕ}, 2 ≤ N → P.dz N ≤ dz₀ → ∀ {dv : ℝ}, 0 < dv →
      ∃ T : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ,
        IsUnit T ∧ ‖T‖ * ‖T⁻¹‖ ≤ K ∧ IsUnit (P.compactMatX N dv) ∧
          (T * P.compactMatW N dv * T⁻¹ + (T * P.compactMatW N dv * T⁻¹)ᵀ).PosDef := by
  have heps : 0 < P.eps := P.heps
  let Ma : ℝ := max 1 (sSup ((fun z ↦ |P.a z|) '' Set.Icc P.zLeft P.zRight))
  let Mb : ℝ := max 1 (sSup ((fun z ↦ |P.b z|) '' Set.Icc P.zLeft P.zRight))
  have hMa_pos : 0 < Ma := by positivity
  have hMb_pos : 0 < Mb := by positivity
  have ha_le : ∀ z ∈ Set.Icc P.zLeft P.zRight, |P.a z| ≤ Ma := fun z hz ↦
    (le_csSup P.bddAbove_abs_a_Icc ⟨z, hz, rfl⟩).trans (le_max_right _ _)
  have hb_le : ∀ z ∈ Set.Icc P.zLeft P.zRight, |P.b z| ≤ Mb := fun z hz ↦
    (le_csSup P.bddAbove_abs_b_Icc ⟨z, hz, rfl⟩).trans (le_max_right _ _)
  obtain ⟨Ma₁, hMa₁_nn, Ma₂, hMa₂_nn, ha_diff1, ha_diff2⟩ :=
    contDiffOn_two_diff_bounds P.hz P.ha_c2
  obtain ⟨Mb₁, hMb₁_nn, Mb₂, hMb₂_nn, hb_diff1, hb_diff2⟩ :=
    contDiffOn_two_diff_bounds P.hz P.hb_c2
  let Mf : ℝ := Ma / P.eps
  let Mγ : ℝ := Ma / P.eps + 2 * Mb₁ / P.eps
  let Ldom : ℝ := P.zRight - P.zLeft
  let Kζ : ℝ := (1 / 12 : ℝ) * (Ma / P.eps * Ma₁ + 2 / P.eps * Ma₁ * Mb₁ + 2 * Ma₂)
  let Kα : ℝ := (1 / 12 : ℝ) *
    (Ma / P.eps * Mb₁ + 2 * Ma₁ + 2 * Mb₂ + 2 / P.eps * Mb₁ ^ 2 + Ma ^ 2 / P.eps)
  let muMin : ℝ := Real.exp (-2 * Ldom * Mf)
  let muMax : ℝ := Real.exp (2 * Ldom * Mf)
  have hmuMin_pos : 0 < muMin := Real.exp_pos _
  have hmuMax_pos : 0 < muMax := Real.exp_pos _
  have hLdom_pos : 0 < Ldom := sub_pos.mpr P.hz
  let C_err : ℝ :=
    (muMax / 6) * Mf + (muMax / 12) * Mγ * (2 + Mf) +
      (Ldom + 1 / 6 + Mγ / 12) * (muMax / P.eps) * (2 * Kα + Kζ)
  let dz₀ : ℝ :=
    min 1 (min (1 / (2 * (Mf + 1))) (min (1 / (Mγ + 1)) (muMin / (4 * (C_err + 1)))))
  let sMax : ℝ := Real.sqrt (muMax / P.eps)
  let sMin : ℝ := Real.sqrt (muMin / Mb)
  have hsMax_pos : 0 < sMax := Real.sqrt_pos.mpr (by positivity)
  have hsMin_pos : 0 < sMin := Real.sqrt_pos.mpr (by positivity)
  let K : ℝ := (sMax * (13 / 12)) * ((12 / 7) * sMin⁻¹)
  refine ⟨dz₀, lt_min one_pos (lt_min (by positivity) (lt_min (by positivity) (by positivity))),
    K, by positivity, fun {N} hN hdz_le {dv} hdv ↦ ?_⟩
  have hdz_pos : 0 < P.dz N := P.dz_pos (by omega)
  have hdz_one : P.dz N ≤ 1 := hdz_le.trans (min_le_left _ _)
  have hdz_Mf : P.dz N * Mf ≤ 1 / 2 := by
    have h1 : P.dz N ≤ 1 / (2 * (Mf + 1)) :=
      hdz_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    calc P.dz N * Mf ≤ P.dz N * (Mf + 1) := mul_le_mul_of_nonneg_left (by linarith) hdz_pos.le
      _ ≤ (1 / (2 * (Mf + 1))) * (Mf + 1) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 1 / 2 := by field_simp [(by positivity : 0 < Mf + 1).ne']
  have hdz_Mγ : P.dz N * Mγ ≤ 1 := by
    have h1 : P.dz N ≤ 1 / (Mγ + 1) :=
      hdz_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    calc P.dz N * Mγ ≤ P.dz N * (Mγ + 1) := mul_le_mul_of_nonneg_left (by linarith) hdz_pos.le
      _ ≤ (1 / (Mγ + 1)) * (Mγ + 1) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 1 := div_mul_cancel₀ _ (by positivity)
  have hdz_err : C_err * P.dz N ≤ muMin / 4 := by
    have h1 : P.dz N ≤ muMin / (4 * (C_err + 1)) :=
      hdz_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    calc C_err * P.dz N ≤ (C_err + 1) * P.dz N :=
          mul_le_mul_of_nonneg_right (by linarith) hdz_pos.le
      _ ≤ (C_err + 1) * (muMin / (4 * (C_err + 1))) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = muMin / 4 := by field_simp [(by positivity : 0 < C_err + 1).ne']
  obtain ⟨μ, hf_bd, hhf_bd, hμ_bd, hμ_step⟩ :=
    compactMatW_integrating_factor P hN hMa_pos rfl rfl hdz_Mf ha_le
  obtain ⟨hγ_bd, hcoeff_R⟩ := compactMatW_coeff_truncation_bounds P hN hMa_pos hMa₁_nn hMa₂_nn
    hMb₁_nn hMb₂_nn rfl rfl rfl ha_le ha_diff1 ha_diff2 hb_diff1 hb_diff2
  have hγ_fin : ∀ k : Fin (N - 1), |P.dz N * P.gammaCoeff N (k.1 + 1)| ≤ 1 := fun k ↦ by
    rw [abs_mul, abs_of_pos hdz_pos]
    exact (mul_le_mul_of_nonneg_left (hγ_bd (k.1 + 1) (Nat.succ_pos _) (by omega))
      hdz_pos.le).trans hdz_Mγ
  have hX : IsUnit (P.compactMatX N dv) :=
    P.compactMatX_isUnit_of_abs_mul_gamma_lt_two hdv fun k ↦ (hγ_fin k).trans_lt (by norm_num)
  let d : Fin (N - 1) → ℝ := fun k ↦ Real.sqrt (μ (k.1 + 1) / P.b (P.gridPoint N (k.1 + 1)))
  let Ds : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ := Matrix.diagonal d
  let T : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ := Ds * (dv • P.compactMatX N dv)
  have hd_bd : ∀ k : Fin (N - 1), sMin ≤ d k ∧ d k ≤ sMax := fun k ↦ by
    have hk_mem := P.gridPoint_mem_Icc (by omega) (show k.1 + 1 ≤ N by omega)
    have hμk := hμ_bd (k.1 + 1) (by omega)
    have hbk_gt := P.hb_pos _ hk_mem
    exact ⟨Real.sqrt_le_sqrt (div_le_div₀ (hmuMin_pos.le.trans hμk.1) hμk.1 (heps.trans hbk_gt)
        ((le_abs_self _).trans (hb_le _ hk_mem))),
      Real.sqrt_le_sqrt (div_le_div₀ hmuMax_pos.le hμk.2 heps hbk_gt.le)⟩
  have hDs_unit : IsUnit Ds := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
      Finset.prod_ne_zero_iff]
    exact fun k _ ↦ (hsMin_pos.trans_le (hd_bd k).1).ne'
  have hDs_inv : Ds⁻¹ = Matrix.diagonal (fun k ↦ (d k)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    rw [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> [exact mul_inv_cancel₀ (hsMin_pos.trans_le (hd_bd i).1).ne'; rfl]
  have hDs_norm : ‖Ds‖ ≤ sMax := by
    refine Matrix.l2_opNorm_le_of_row_col_sum Ds hsMax_pos.le ?_ ?_
    · intro i; simp only [Ds, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm]) (by simp)]
      simp only [↓reduceIte, abs_of_pos (hsMin_pos.trans_le (hd_bd i).1)]
      exact (hd_bd i).2
    · intro j; simp only [Ds, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij]) (by simp)]
      simp only [↓reduceIte, abs_of_pos (hsMin_pos.trans_le (hd_bd j).1)]
      exact (hd_bd j).2
  have hDsInv_norm : ‖Ds⁻¹‖ ≤ sMin⁻¹ := by
    rw [hDs_inv]
    refine Matrix.l2_opNorm_le_of_row_col_sum _ (inv_nonneg.mpr hsMin_pos.le) ?_ ?_
    · intro i; simp only [Matrix.diagonal_apply]
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm]) (by simp)]
      simp only [↓reduceIte, abs_of_pos (inv_pos.mpr (hsMin_pos.trans_le (hd_bd i).1))]
      exact inv_anti₀ hsMin_pos (hd_bd i).1
    · intro j; simp only [Matrix.diagonal_apply]
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij]) (by simp)]
      simp only [↓reduceIte, abs_of_pos (inv_pos.mpr (hsMin_pos.trans_le (hd_bd j).1))]
      exact inv_anti₀ hsMin_pos (hd_bd j).1
  have hdvX_unit : IsUnit (dv • P.compactMatX N dv) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, isUnit_iff_ne_zero]
    exact mul_ne_zero (pow_ne_zero _ hdv.ne') ((Matrix.isUnit_iff_isUnit_det _).mp hX).ne_zero
  have hdvX_inv : (dv • P.compactMatX N dv)⁻¹ = dv⁻¹ • (P.compactMatX N dv)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hdv.ne', one_smul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hX)]
  have hdvX_norm : ‖dv • P.compactMatX N dv‖ ≤ 13 / 12 :=
    dv_smul_compactMatX_l2_opNorm_le P hN hdv hγ_fin
  have hdvXInv_norm : ‖(dv • P.compactMatX N dv)⁻¹‖ ≤ 12 / 7 := by
    rw [hdvX_inv, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hdv)]
    calc dv⁻¹ * ‖(P.compactMatX N dv)⁻¹‖
        ≤ dv⁻¹ * ((12 / 7) * dv) :=
          mul_le_mul_of_nonneg_left (l2_opNorm_inv_compactMatX_le_twelve_div_seven P hN hdv hγ_fin)
            (inv_pos.mpr hdv).le
      _ = 12 / 7 := by field_simp [hdv.ne']
  have hT_unit : IsUnit T := hDs_unit.mul hdvX_unit
  have hT_inv : T⁻¹ = (dv • P.compactMatX N dv)⁻¹ * Ds⁻¹ := by
    apply Matrix.inv_eq_right_inv
    calc T * ((dv • P.compactMatX N dv)⁻¹ * Ds⁻¹)
        = Ds * ((dv • P.compactMatX N dv) * (dv • P.compactMatX N dv)⁻¹) * Ds⁻¹ := by
          dsimp [T]; simp only [Matrix.mul_assoc]
      _ = Ds * 1 * Ds⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hdvX_unit)]
      _ = 1 := by
          rw [Matrix.mul_one,
            Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hDs_unit)]
  have hT_cond : ‖T‖ * ‖T⁻¹‖ ≤ K := by
    have h1 := (Matrix.l2_opNorm_mul Ds (dv • P.compactMatX N dv)).trans
      (mul_le_mul hDs_norm hdvX_norm (norm_nonneg _) hsMax_pos.le)
    have h2 : ‖T⁻¹‖ ≤ (12 / 7) * sMin⁻¹ := by
      rw [hT_inv]
      exact (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul hdvXInv_norm hDsInv_norm (norm_nonneg _) (by positivity))
    exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  refine ⟨T, hT_unit, hT_cond, hX, ?_⟩
  let WT := T * P.compactMatW N dv * T⁻¹
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_add,
      Matrix.transpose_transpose, add_comm]
  · simp only [star_trivial]
    let w : Fin (N - 1) → ℝ := T⁻¹ *ᵥ x
    have hw0 : w ≠ 0 := fun h0 ↦
      hx (Matrix.mulVec_injective_iff_isUnit.mpr
        (Matrix.isUnit_nonsing_inv_iff.mpr hT_unit) (h0.trans (Matrix.mulVec_zero _).symm))
    rw [compactMatW_quad_identity P hN hdv hX d x hT_unit]
    refine mul_pos (by positivity) (compactMatW_quad_pos P hN hdv (by positivity) (by positivity)
      (by positivity) (by positivity) hmuMin_pos hmuMax_pos rfl hdz_one rfl hdz_err μ
      hf_bd hhf_bd hμ_bd hμ_step hγ_bd hcoeff_R w hw0)

end Papers.arxiv_2209_02873
