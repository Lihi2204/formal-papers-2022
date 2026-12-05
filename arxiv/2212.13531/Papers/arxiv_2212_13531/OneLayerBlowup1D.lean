module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2212_13531.NtkMatrixAndGradientFlow
public import Papers.arxiv_2212_13531.OneLayerArchitecture
public import Papers.arxiv_2212_13531.PinnLossesAndOperator

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Calculus.PeriodicDeriv

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnav Gangal, Luis Kim, Sean P. Carney,
   "Physics informed neural networks for elliptic equations with oscillatory differential
   operators", arXiv:2212.13531, https://arxiv.org/abs/2212.13531. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Single-Hidden-Layer 1D Oscillatory NTK Blow-Up Theorems

This module formalizes the periodic non-constant $C^1$ derivative selection lemmas, the guarded
asymptotic dominance predicate `IsAsympLargerThanEps`, and the sharp repaired 1D single-hidden-layer
NTK blow-up theorems (`oneLayer_ntk_blowup_sequential`, `oneLayer_ntk_blowup_tendsto`, and
`oneLayer_gradientFlow_ntk_blowup`) from Section 3 (Theorem 3.2) of Arnav Gangal, Luis Kim, and
Sean P. Carney, *Physics informed neural networks for elliptic equations with oscillatory
differential operators*, `arXiv:2212.13531v2` (2023). See `OneLayerCounterexamples.lean` and
`README.md#formalization-notes` for counterexamples to the unguarded Theorem 3.2 statement. All
results are proved under standard Lean axioms.

## Main declarations

- **Periodic non-constant $C^1$ lemmas**:
  `Papers.arxiv_2212_13531.exists_deriv_ne_zero_of_nonconstant`,
  `Papers.arxiv_2212_13531.exists_strictAnti_tendsto_zero_deriv_eq`.
- **Guarded $\Upsilon$ condition & 1D blow-up**:
  `Papers.arxiv_2212_13531.IsAsympLargerThanEps`,
  `isAsympLargerThanEps_def`, `isAsympLargerThanEps_iff_eps_div`,
  `oneLayer_ntk_blowup_sequential`, `oneLayer_ntk_blowup_tendsto`,
  `oneLayer_gradientFlow_ntk_blowup`.

## Source correspondence

- `ntk_theory.tex:231–385` (Theorem 3.2):
  `IsAsympLargerThanEps`, `oneLayer_ntk_blowup_sequential`, `oneLayer_ntk_blowup_tendsto`,
  `oneLayer_gradientFlow_ntk_blowup`.
-/

@[expose] public section

namespace Papers.arxiv_2212_13531

open Filter Matrix Topology

/-! ### Periodic Non-Constant $C^1$ Derivative Lemmas -/

section PeriodicNonConstant

/-- Any differentiable non-constant function attains a nonzero derivative at some point
`y₀ : ℝ`. -/
theorem exists_deriv_ne_zero_of_nonconstant {a : ℝ → ℝ} (ha_diff : Differentiable ℝ a)
    (ha_nc : ∃ y₁ y₂ : ℝ, a y₁ ≠ a y₂) : ∃ y₀ : ℝ, deriv a y₀ ≠ 0 := by
  obtain ⟨y₁, y₂, hne⟩ := ha_nc
  wlog hlt : y₁ < y₂ generalizing y₁ y₂
  · exact this y₂ y₁ hne.symm (lt_of_le_of_ne (not_lt.mp hlt) fun h ↦ hne (congrArg a h.symm))
  obtain ⟨y₀, _, hy₀⟩ := exists_deriv_eq_slope a hlt ha_diff.continuous.continuousOn
    ha_diff.differentiableOn
  exact ⟨y₀, by rw [hy₀]; exact div_ne_zero (sub_ne_zero.mpr hne.symm) (sub_ne_zero.mpr hlt.ne')⟩

private lemma tendsto_add_nat_atTop (c : ℝ) :
    Tendsto (fun k : ℕ ↦ c + (k : ℝ)) atTop atTop := by
  rw [Filter.tendsto_atTop]; intro M
  obtain ⟨K, hK⟩ := exists_nat_gt (M - c)
  exact Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ by
    have hk' : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk; linarith⟩

/-- For any 1-periodic function `a : ℝ → ℝ`, nonzero point `x ≠ 0`, and reference point `y₀ : ℝ`,
there is a strictly decreasing sequence `ε_k ↓ 0` along which `deriv a (x / ε_k) = deriv a y₀`.
-/
theorem exists_strictAnti_tendsto_zero_deriv_eq {a : ℝ → ℝ} (ha_per : Function.Periodic a 1)
    {x : ℝ} (hx : x ≠ 0) (y₀ : ℝ) :
    ∃ epsSeq : ℕ → ℝ, StrictAnti epsSeq ∧ Tendsto epsSeq atTop (𝓝[>] 0) ∧
      ∀ k : ℕ, deriv a (x / epsSeq k) = deriv a y₀ := by
  have hper_d : Function.Periodic (deriv a) 1 := ha_per.deriv
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
  · obtain ⟨n₀, hn₀⟩ := exists_nat_gt y₀
    let epsSeq : ℕ → ℝ := fun k ↦ (-x) / ((n₀ : ℝ) - y₀ + (k : ℝ))
    have hden_pos : ∀ k : ℕ, 0 < (n₀ : ℝ) - y₀ + (k : ℝ) := fun k ↦ by
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith
    refine ⟨epsSeq, fun k m hkm ↦ div_lt_div_of_pos_left (neg_pos.mpr hx_neg) (hden_pos k)
        (by have : (k : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hkm; linarith), ?_, fun k ↦ ?_⟩
    · exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop
        (tendsto_add_nat_atTop ((n₀ : ℝ) - y₀)),
        Eventually.of_forall fun k ↦ div_pos (neg_pos.mpr hx_neg) (hden_pos k)⟩
    · have hdiv : x / epsSeq k = y₀ - ((n₀ + k : ℕ) : ℝ) * 1 := by
        have hd : (n₀ : ℝ) - y₀ + (k : ℝ) ≠ 0 := (hden_pos k).ne'
        dsimp only [epsSeq]; push_cast; field_simp [hx, hd]; ring
      rw [hdiv]
      have hshift := (hper_d.nat_mul (n₀ + k)) (y₀ - ((n₀ + k : ℕ) : ℝ) * 1)
      rw [show y₀ - ((n₀ + k : ℕ) : ℝ) * 1 + ((n₀ + k : ℕ) : ℝ) * 1 = y₀ by ring] at hshift
      exact hshift.symm
  · obtain ⟨n₀, hn₀⟩ := exists_nat_gt (-y₀)
    let epsSeq : ℕ → ℝ := fun k ↦ x / (y₀ + (n₀ : ℝ) + (k : ℝ))
    have hden_pos : ∀ k : ℕ, 0 < y₀ + (n₀ : ℝ) + (k : ℝ) := fun k ↦ by
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith
    refine ⟨epsSeq, fun k m hkm ↦ div_lt_div_of_pos_left hx_pos (hden_pos k)
        (by have : (k : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hkm; linarith), ?_, fun k ↦ ?_⟩
    · exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop
        (tendsto_add_nat_atTop (y₀ + (n₀ : ℝ))),
        Eventually.of_forall fun k ↦ div_pos hx_pos (hden_pos k)⟩
    · have hdiv : x / epsSeq k = y₀ + ((n₀ + k : ℕ) : ℝ) * 1 := by
        have hd : y₀ + (n₀ : ℝ) + (k : ℝ) ≠ 0 := (hden_pos k).ne'
        dsimp only [epsSeq]; push_cast; field_simp [hx, hd]; ring
      rw [hdiv]; exact (hper_d.nat_mul (n₀ + k)) y₀

end PeriodicNonConstant

/-! ### Guarded $\Upsilon$ Condition and Sharp Repaired Main NTK Blow-Up Theorem -/

section MainBlowup

/-- Guarded asymptotic condition `w(ε)` dominates `ε` as `ε ↓ 0`: `|w(ε)| / ε → ∞` along
`𝓝[>] 0`. Equivalently, `w(ε) ≠ 0` eventually on `(0, ε₁)` and `ε / w(ε) → 0`. -/
def IsAsympLargerThanEps (w : ℝ → ℝ) : Prop :=
  Tendsto (fun eps ↦ |w eps| / eps) (𝓝[>] 0) atTop

lemma isAsympLargerThanEps_def (w : ℝ → ℝ) :
    IsAsympLargerThanEps w ↔ Tendsto (fun eps ↦ |w eps| / eps) (𝓝[>] 0) atTop := Iff.rfl

/-- Equivalence between `IsAsympLargerThanEps w` and nonvanishing near `0⁺` together with
`ε / w(ε) → 0`, guarding Mathlib's totalized division by zero. -/
theorem isAsympLargerThanEps_iff_eps_div (w : ℝ → ℝ) :
    IsAsympLargerThanEps w ↔
      (∀ᶠ eps in 𝓝[>] 0, w eps ≠ 0) ∧ Tendsto (fun eps ↦ eps / w eps) (𝓝[>] 0) (𝓝 0) := by
  constructor
  · intro hw
    have hne : ∀ᶠ eps in 𝓝[>] 0, w eps ≠ 0 := by
      filter_upwards [hw (Ici_mem_atTop 1), self_mem_nhdsWithin] with eps h1 heps h0
      change (1 : ℝ) ≤ |w eps| / eps at h1
      rw [h0, abs_zero, zero_div] at h1; linarith
    refine ⟨hne, tendsto_zero_iff_norm_tendsto_zero.mpr ((tendsto_inv_atTop_zero.comp hw).congr'
      (by filter_upwards [self_mem_nhdsWithin] with eps heps
          dsimp only [Function.comp_apply]
          rw [Real.norm_eq_abs, abs_div, abs_of_pos heps, inv_div]))⟩
  · rintro ⟨hne, ht⟩
    have habs_gt : Tendsto (fun eps ↦ |eps / w eps|) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa only [abs_zero] using ht.abs, by
        filter_upwards [hne, self_mem_nhdsWithin] with eps hw_ne heps
        exact abs_pos.mpr (div_ne_zero heps.ne' hw_ne)⟩
    refine (tendsto_inv_nhdsGT_zero.comp habs_gt).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with eps heps
    simp only [Function.comp_apply, abs_div, abs_of_pos heps, inv_div]

private lemma periodic_continuous_bounded {φ : ℝ → ℝ} (hper : Function.Periodic φ 1)
    (hcont : Continuous φ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, |φ y| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun y ↦ ?_⟩
  have hper_y : φ (Int.fract y) = φ y := by
    have hshift := hper.int_mul (⌊y⌋) (y - ⌊y⌋)
    simpa [Int.fract, sub_eq_add_neg, add_assoc] using hshift.symm
  rw [← hper_y, ← Real.norm_eq_abs]
  exact (hM (Int.fract y) ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩).trans (le_max_left M 0)

private lemma continuous_pos_lower_bound_Icc {f : ℝ → ℝ} (hf : Continuous f)
    (hpos : ∀ z : ℝ, 0 < f z) (R : ℝ) : ∃ m : ℝ, 0 < m ∧ ∀ z : ℝ, |z| ≤ R → m ≤ f z := by
  by_cases hR : 0 ≤ R
  · have hne : (Set.Icc (-R) R).Nonempty := ⟨0, by linarith, hR⟩
    obtain ⟨z₀, _, hz₀⟩ := isCompact_Icc.exists_isMinOn hne hf.continuousOn
    exact ⟨f z₀, hpos z₀, fun z hz ↦ hz₀ (abs_le.mp hz)⟩
  · exact ⟨1, zero_lt_one, fun z hz ↦ False.elim (hR ((abs_nonneg z).trans hz))⟩

private lemma continuous_bound_Icc {f : ℝ → ℝ} (hf : Continuous f) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℝ, |z| ≤ R → |f z| ≤ M := by
  by_cases hR : 0 ≤ R
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun z hz ↦ ?_⟩
    have hfz : |f z| ≤ M := by simpa [Real.norm_eq_abs] using hM z (abs_le.mp hz)
    exact hfz.trans (le_max_left M 0)
  · exact ⟨0, le_rfl, fun z hz ↦ False.elim (hR ((abs_nonneg z).trans hz))⟩

section BlowupCore

open scoped Matrix.Norms.Frobenius

private lemma tendsto_ntk_of_abs_coordDeriv {ι_c ι_b ι_p ι : Type*}
    [Fintype ι_c] [Fintype ι_b] [Fintype ι_p] [DecidableEq ι_p]
    {N_c : ℝ} (hNc : 0 < N_c) (N_b lam : ℝ) {F : Filter ι}
    (opPts : ι → (ι_p → ℝ) → ι_c → ℝ) (bPts : ι → (ι_p → ℝ) → ι_b → ℝ)
    (th : ι → ι_p → ℝ) (α : ι_c) (l : ι_p) (feat : ι → ℝ)
    (hfeat_top : Tendsto (fun x ↦ |feat x|) F atTop)
    (hfeat_eq : ∀ x : ι, coordDeriv (fun w ↦ opPts x w α) (th x) l = feat x) :
    Tendsto (fun x ↦ ntkUU N_c (opPts x) (th x) α α) F atTop ∧
      Tendsto (fun x ↦ ‖ntkMatrix N_c N_b lam (opPts x) (bPts x) (th x)‖) F atTop := by
  have hsq_top : Tendsto (fun x ↦ (feat x) ^ 2 / N_c) F atTop := by
    have hpow : Tendsto (fun x ↦ |feat x| ^ 2 / N_c) F atTop :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hfeat_top).atTop_div_const hNc
    simpa only [Function.comp_apply, sq_abs] using hpow
  have huu_top : Tendsto (fun x ↦ ntkUU N_c (opPts x) (th x) α α) F atTop := by
    refine tendsto_atTop_mono (fun x ↦ ?_) hsq_top
    rw [← hfeat_eq x]; exact sq_coordDeriv_div_le_ntkUU_diag hNc (opPts x) (th x) α l
  exact ⟨huu_top, tendsto_atTop_mono (fun x ↦ (le_abs_self _).trans
    (abs_ntkUU_diag_le_frobenius_ntkMatrix N_c N_b lam (opPts x) (bPts x) (th x) α)) huu_top⟩

private lemma oneLayer_ntk_blowup_along_filter {d : ℕ} {ι_c ι_b : Type*}
    [Fintype ι_c] [Fintype ι_b] (N_b lam : ℝ) (pts_b : ι_b → ℝ)
    {N_c : ℝ} {a sigma : ℝ → ℝ} {pts_c : ι_c → ℝ}
    {th : ℝ → ℝ → OneLayerParam d → ℝ} {eps0 T C t : ℝ}
    (hNc : 0 < N_c) (hσ : ContDiff ℝ 2 sigma) (hσ_pos : ∀ z : ℝ, 0 < deriv sigma z)
    (ha : ContDiff ℝ 1 a) (ha_per : Function.Periodic a 1)
    (heps0 : 0 < eps0) (ht : t ∈ Set.Icc 0 T)
    (hbound : ∀ eps ∈ Set.Ioo 0 eps0, ∀ τ ∈ Set.Icc 0 T, ∀ p : OneLayerParam d, |th eps τ p| ≤ C)
    {l : Fin d} (hl : IsAsympLargerThanEps (fun eps ↦ oneLayerW0 (th eps t) l))
    {F : Filter ℝ} (hF : F ≤ 𝓝[>] 0)
    (α : ι_c) {δ : ℝ} (hδ : 0 < δ) (hlb : ∀ᶠ eps in F, δ ≤ |deriv a (pts_c α / eps)|) :
    Tendsto (fun eps ↦ ntkUU N_c
        (fun w i ↦ ellipticOp1D a eps (oneLayerRealize sigma w) (pts_c i))
        (th eps t) α α) F atTop ∧
      Tendsto (fun eps ↦ ‖ntkMatrix N_c N_b lam
        (fun w i ↦ ellipticOp1D a eps (oneLayerRealize sigma w) (pts_c i))
        (fun w j ↦ oneLayerRealize sigma w (pts_b j)) (th eps t)‖) F atTop := by
  have ha_diff : Differentiable ℝ a := ha.differentiable (by norm_num)
  have hσ1 : Differentiable ℝ sigma := hσ.differentiable (by norm_num)
  obtain ⟨Ma, _, hMa⟩ := periodic_continuous_bounded ha_per ha_diff.continuous
  let R : ℝ := max C 0 * |pts_c α| + max C 0
  obtain ⟨m, hm_pos, hm_le⟩ :=
    continuous_pos_lower_bound_Icc (hσ.continuous_deriv (by norm_num)) hσ_pos R
  obtain ⟨M₂, _, hM₂⟩ :=
    continuous_bound_Icc ((hσ.deriv' (n := 1)).continuous_deriv (by norm_num)) R
  let B : ℝ := Ma * (M₂ * (max C 0) ^ 2)
  have hlin_top : Tendsto
      (fun eps ↦ (δ * m) * (|oneLayerW0 (th eps t) l| / eps) - B) F atTop := by
    rw [Filter.tendsto_atTop]; intro M
    filter_upwards [((hl.mono_left hF).const_mul_atTop (mul_pos hδ hm_pos))
      (Filter.Ici_mem_atTop (M + B))] with eps heps
    change M + B ≤ _ at heps; linarith
  have heps_lt : ∀ᶠ eps in F, eps ∈ Set.Ioo 0 eps0 :=
    hF (inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds heps0))
  have hle_op : ∀ᶠ eps in F, (δ * m) * (|oneLayerW0 (th eps t) l| / eps) - B ≤
      |ellipticOp1D a eps (oneLayerFeature sigma (th eps t) l) (pts_c α)| := by
    filter_upwards [heps_lt, hlb] with eps heps hda
    have hCmax : max C 0 = C := max_eq_left
      ((abs_nonneg _).trans (hbound eps heps t ht (OneLayerParam.w0 l)))
    have hw0_le : |oneLayerW0 (th eps t) l| ≤ C := hbound eps heps t ht (OneLayerParam.w0 l)
    have hb0_le : |oneLayerB0 (th eps t) l| ≤ C := hbound eps heps t ht (OneLayerParam.b0 l)
    let z := oneLayerW0 (th eps t) l * pts_c α + oneLayerB0 (th eps t) l
    have hzR : |z| ≤ R := by
      dsimp only [z, R]; rw [hCmax]
      calc |oneLayerW0 (th eps t) l * pts_c α + oneLayerB0 (th eps t) l|
            ≤ |oneLayerW0 (th eps t) l| * |pts_c α| + |oneLayerB0 (th eps t) l| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul])
        _ ≤ C * |pts_c α| + C := by gcongr
    have h1st : m * (|oneLayerW0 (th eps t) l| / eps) * δ ≤
        |(1 / eps) * deriv a (pts_c α / eps) *
          deriv (oneLayerFeature sigma (th eps t) l) (pts_c α)| := by
      rw [deriv_oneLayerFeature_eq (th eps t) l (hσ1 _), abs_mul, abs_mul, abs_div, abs_one,
        abs_of_pos heps.1, abs_mul, abs_of_pos (hσ_pos z)]
      have hsig_le : m ≤ deriv sigma z := hm_le z hzR
      have h1eps : 0 ≤ (1 : ℝ) / eps := one_div_nonneg.mpr heps.1.le
      have h1eps_da : 0 ≤ (1 / eps) * |deriv a (pts_c α / eps)| := mul_nonneg h1eps (abs_nonneg _)
      calc m * (|oneLayerW0 (th eps t) l| / eps) * δ
            = (1 / eps) * δ * (m * |oneLayerW0 (th eps t) l|) := by ring
        _ ≤ (1 / eps) * |deriv a (pts_c α / eps)| *
              (deriv sigma z * |oneLayerW0 (th eps t) l|) := by gcongr
    have h2nd : |a (pts_c α / eps) * deriv (deriv (oneLayerFeature sigma (th eps t) l)) (pts_c α)|
        ≤ B := by
      rw [deriv_deriv_oneLayerFeature_eq (th eps t) l hσ]; dsimp only [B]
      rw [hCmax, abs_mul, abs_mul, abs_pow]
      have h2 := hM₂ z hzR; have ha_bd := hMa (pts_c α / eps)
      have hsq : |oneLayerW0 (th eps t) l| ^ 2 ≤ C ^ 2 := by gcongr
      gcongr
    rw [ellipticOp1D_expanded (ha_diff (pts_c α / eps))
      (hasDerivAt_deriv_oneLayerFeature (th eps t) l hσ).differentiableAt, abs_neg]
    have hrev := abs_sub_abs_le_abs_add
      ((1 / eps) * deriv a (pts_c α / eps) * deriv (oneLayerFeature sigma (th eps t) l) (pts_c α))
      (a (pts_c α / eps) * deriv (deriv (oneLayerFeature sigma (th eps t) l)) (pts_c α))
    rw [add_comm] at hrev; linarith
  exact tendsto_ntk_of_abs_coordDeriv hNc N_b lam
    (fun eps w i ↦ ellipticOp1D a eps (oneLayerRealize sigma w) (pts_c i))
    (fun _ w j ↦ oneLayerRealize sigma w (pts_b j))
    (fun eps ↦ th eps t) α (OneLayerParam.w1 l)
    (fun eps ↦ ellipticOp1D a eps (oneLayerFeature sigma (th eps t) l) (pts_c α))
    (tendsto_atTop_mono' F hle_op hlin_top)
    (fun eps ↦ coordDeriv_ellipticOp1D_oneLayerW1 (th eps t) (ha_diff (pts_c α / eps)) hσ l)

open scoped Matrix.Norms.Frobenius in
/-- Sequential sharp version of the 1D NTK blow-up theorem: under the standing regularity,
boundedness, and asymptotic dominance hypotheses and at least one nonzero collocation point
`pts_c α ≠ 0`, there exists a monotone sequence `ε_k ↓ 0` along which both
`(K^{ε_k}_{uu})_{αα}(t)` and `‖K^{ε_k}(t)‖_F` diverge to `∞`. -/
theorem oneLayer_ntk_blowup_sequential {d : ℕ} {ι_c ι_b : Type*}
    [Fintype ι_c] [Fintype ι_b] (N_b lam : ℝ) (pts_b : ι_b → ℝ)
    {N_c : ℝ} {a sigma : ℝ → ℝ} {pts_c : ι_c → ℝ}
    {th : ℝ → ℝ → OneLayerParam d → ℝ} {eps0 T C t : ℝ}
    (hNc : 0 < N_c) (hσ : ContDiff ℝ 2 sigma) (hσ_pos : ∀ z : ℝ, 0 < deriv sigma z)
    (ha : ContDiff ℝ 1 a) (ha_per : Function.Periodic a 1) (ha_nc : ∃ y₁ y₂ : ℝ, a y₁ ≠ a y₂)
    (heps0 : 0 < eps0) (ht : t ∈ Set.Icc 0 T)
    (hbound : ∀ eps ∈ Set.Ioo 0 eps0, ∀ τ ∈ Set.Icc 0 T, ∀ p : OneLayerParam d, |th eps τ p| ≤ C)
    {l : Fin d} (hl : IsAsympLargerThanEps (fun eps ↦ oneLayerW0 (th eps t) l))
    {α : ι_c} (hα : pts_c α ≠ 0) :
    ∃ epsSeq : ℕ → ℝ, StrictAnti epsSeq ∧ Tendsto epsSeq atTop (𝓝[>] 0) ∧
      Tendsto (fun k ↦ ntkUU N_c
        (fun w i ↦ ellipticOp1D a (epsSeq k) (oneLayerRealize sigma w) (pts_c i))
        (th (epsSeq k) t) α α) atTop atTop ∧
      Tendsto (fun k ↦ ‖ntkMatrix N_c N_b lam
        (fun w i ↦ ellipticOp1D a (epsSeq k) (oneLayerRealize sigma w) (pts_c i))
        (fun w j ↦ oneLayerRealize sigma w (pts_b j)) (th (epsSeq k) t)‖) atTop atTop := by
  have ha_diff : Differentiable ℝ a := ha.differentiable (by norm_num)
  obtain ⟨y₀, hy₀⟩ := exists_deriv_ne_zero_of_nonconstant ha_diff ha_nc
  obtain ⟨epsSeq, hanti, htend, hder_eq⟩ := exists_strictAnti_tendsto_zero_deriv_eq ha_per hα y₀
  have hlb : ∀ᶠ eps in Filter.map epsSeq atTop, |deriv a y₀| ≤ |deriv a (pts_c α / eps)| :=
    eventually_map.mpr (Eventually.of_forall fun k ↦ by rw [hder_eq k])
  obtain ⟨huu, hmat⟩ := oneLayer_ntk_blowup_along_filter N_b lam pts_b hNc hσ hσ_pos ha ha_per
    heps0 ht hbound hl htend α (abs_pos.mpr hy₀) hlb
  exact ⟨epsSeq, hanti, htend, huu.comp tendsto_map, hmat.comp tendsto_map⟩

open scoped Matrix.Norms.Frobenius in
/-- Full right-hand limit version of the 1D NTK blow-up theorem: if in addition some collocation
point `pts_c α` satisfies a uniform lower bound `δ ≤ |a'(pts_c α / ε)|` eventually as `ε ↓ 0`,
then the full limit `Tendsto (fun ε ↦ ‖K^ε(t)‖_F) (𝓝[>] 0) atTop` holds. -/
theorem oneLayer_ntk_blowup_tendsto {d : ℕ} {ι_c ι_b : Type*}
    [Fintype ι_c] [Fintype ι_b] (N_b lam : ℝ) (pts_b : ι_b → ℝ)
    {N_c : ℝ} {a sigma : ℝ → ℝ} {pts_c : ι_c → ℝ}
    {th : ℝ → ℝ → OneLayerParam d → ℝ} {eps0 T C t : ℝ}
    (hNc : 0 < N_c) (hσ : ContDiff ℝ 2 sigma) (hσ_pos : ∀ z : ℝ, 0 < deriv sigma z)
    (ha : ContDiff ℝ 1 a) (ha_per : Function.Periodic a 1)
    (heps0 : 0 < eps0) (ht : t ∈ Set.Icc 0 T)
    (hbound : ∀ eps ∈ Set.Ioo 0 eps0, ∀ τ ∈ Set.Icc 0 T, ∀ p : OneLayerParam d, |th eps τ p| ≤ C)
    {l : Fin d} (hl : IsAsympLargerThanEps (fun eps ↦ oneLayerW0 (th eps t) l))
    (hderiv_lb : ∃ α : ι_c, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ eps in 𝓝[>] 0, δ ≤ |deriv a (pts_c α / eps)|) :
    Tendsto (fun eps ↦ ‖ntkMatrix N_c N_b lam
      (fun w i ↦ ellipticOp1D a eps (oneLayerRealize sigma w) (pts_c i))
      (fun w j ↦ oneLayerRealize sigma w (pts_b j)) (th eps t)‖) (𝓝[>] 0) atTop := by
  obtain ⟨α, δ, hδ, hlb⟩ := hderiv_lb
  exact (oneLayer_ntk_blowup_along_filter N_b lam pts_b hNc hσ hσ_pos ha ha_per heps0 ht
    hbound hl le_rfl α hδ hlb).2

open scoped Matrix.Norms.Frobenius in
/-- Combined gradient-flow evolution and NTK blow-up theorem for 1D single-hidden-layer PINNs:
whenever `th eps` satisfies the gradient-flow ODE for `darcyLoss` at `t` for `eps ∈ (0, eps0)`
and `t ∈ Υ` satisfies the uniform parameter bound with a nonzero collocation point `pts_c α ≠ 0`,
both the NTK residual ODE (`ntk_residual_evolution`) holds for all `eps ∈ Ioo 0 eps0` and there
exists a monotone sequence `ε_k ↓ 0` along which `(K^{ε_k}_{uu})_{αα}(t)` and
`‖K^{ε_k}(t)‖_F` diverge to `∞`. -/
theorem oneLayer_gradientFlow_ntk_blowup {d : ℕ} {ι_c ι_b : Type*}
    [Fintype ι_c] [Fintype ι_b] [Nonempty ι_c]
    {a sigma f g : ℝ → ℝ} {pts_c : ι_c → ℝ} {pts_b : ι_b → ℝ} {lam : ℝ}
    {th : ℝ → ℝ → OneLayerParam d → ℝ} {th' : ℝ → OneLayerParam d → ℝ}
    {eps0 T C t : ℝ}
    (hσ : ContDiff ℝ 3 sigma) (hσ_pos : ∀ z : ℝ, 0 < deriv sigma z)
    (ha : ContDiff ℝ 1 a) (ha_per : Function.Periodic a 1)
    (ha_nc : ∃ y₁ y₂ : ℝ, a y₁ ≠ a y₂)
    (heps0 : 0 < eps0) (ht : t ∈ Set.Icc 0 T)
    (hdiff_th : ∀ eps ∈ Set.Ioo 0 eps0, ∀ p : OneLayerParam d,
      HasDerivAt (fun τ ↦ th eps τ p) (th' eps p) t)
    (hgrad : ∀ eps ∈ Set.Ioo 0 eps0, ∀ p : OneLayerParam d,
      th' eps p = -coordDeriv (darcyLoss (ellipticOp1D a eps) (oneLayerRealize sigma)
        f g pts_c pts_b lam) (th eps t) p)
    (hbound : ∀ eps ∈ Set.Ioo 0 eps0, ∀ τ ∈ Set.Icc 0 T, ∀ p : OneLayerParam d, |th eps τ p| ≤ C)
    {l : Fin d} (hl : IsAsympLargerThanEps (fun eps ↦ oneLayerW0 (th eps t) l))
    {α : ι_c} (hα : pts_c α ≠ 0) :
    (∀ eps ∈ Set.Ioo 0 eps0,
      HasDerivAt
        (fun τ ↦ residualVec (fun w i ↦ ellipticOp1D a eps (oneLayerRealize sigma w) (pts_c i))
          (fun w j ↦ oneLayerRealize sigma w (pts_b j))
          (fun i ↦ f (pts_c i)) (fun j ↦ g (pts_b j)) (th eps τ))
        (-(ntkMatrix (Fintype.card ι_c : ℝ) (Fintype.card ι_b : ℝ) lam
            (fun w i ↦ ellipticOp1D a eps (oneLayerRealize sigma w) (pts_c i))
            (fun w j ↦ oneLayerRealize sigma w (pts_b j)) (th eps t) *ᵥ
          residualVec (fun w i ↦ ellipticOp1D a eps (oneLayerRealize sigma w) (pts_c i))
            (fun w j ↦ oneLayerRealize sigma w (pts_b j))
            (fun i ↦ f (pts_c i)) (fun j ↦ g (pts_b j)) (th eps t)))
        t) ∧
      ∃ epsSeq : ℕ → ℝ, StrictAnti epsSeq ∧ Tendsto epsSeq atTop (𝓝[>] 0) ∧
        Tendsto (fun k ↦ ntkUU (Fintype.card ι_c : ℝ)
          (fun w i ↦ ellipticOp1D a (epsSeq k) (oneLayerRealize sigma w) (pts_c i))
          (th (epsSeq k) t) α α) atTop atTop ∧
        Tendsto (fun k ↦ ‖ntkMatrix (Fintype.card ι_c : ℝ) (Fintype.card ι_b : ℝ) lam
          (fun w i ↦ ellipticOp1D a (epsSeq k) (oneLayerRealize sigma w) (pts_c i))
          (fun w j ↦ oneLayerRealize sigma w (pts_b j)) (th (epsSeq k) t)‖) atTop atTop := by
  have hσ2 : ContDiff ℝ 2 sigma := hσ.of_le (by norm_num)
  have ha_diff : Differentiable ℝ a := ha.differentiable (by norm_num)
  have hNc : (0 : ℝ) < (Fintype.card ι_c : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact ⟨fun eps heps ↦ ntk_residual_evolution (hdiff_th eps heps) (hgrad eps heps)
      (fun i ↦ (differentiable_ellipticOp1D_oneLayerRealize ha_diff hσ eps (pts_c i)) (th eps t))
      (fun j ↦ (differentiable_oneLayerRealize hσ2 (pts_b j)) (th eps t)),
    oneLayer_ntk_blowup_sequential (Fintype.card ι_b : ℝ) lam pts_b hNc hσ2 hσ_pos ha
      ha_per ha_nc heps0 ht hbound hl hα⟩

end BlowupCore

end MainBlowup

end Papers.arxiv_2212_13531
