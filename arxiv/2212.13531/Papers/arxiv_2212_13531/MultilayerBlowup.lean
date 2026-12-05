module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2212_13531.MultilayerCalculus
public import Papers.arxiv_2212_13531.MultilayerDefs
public import Papers.arxiv_2212_13531.NtkMatrixAndGradientFlow
public import Papers.arxiv_2212_13531.PinnLossesAndOperator

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Matrix.Frobenius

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
# Sharp Repaired Multilayer Neural Network NTK Blow-Up Theorems

This module formalizes the sharp repaired multilayer NTK blow-up theorems for `Λ`-hidden-layer 1D
neural networks (Theorem 3.3) from Section 3 and Appendix B (`second_thm_proof.tex`)
of Arnav Gangal, Luis Kim, and Sean P. Carney, *Physics informed neural networks for elliptic
equations with oscillatory differential operators*, `arXiv:2212.13531v2` (2023). See
`MultilayerCounterexamples.lean` and `README.md#formalization-notes` for the width-2 depth-2
sign-cancellation counterexample (`second_thm_cancellation_counterexample`). All results are
proved under standard Lean axioms.

## Main declarations

- **Derivative domination blow-up**:
  `Papers.arxiv_2212_13531.ml_ntk_blowup_of_deriv_domination`.
- **Consistent-sign non-cancellation & width-1 blow-up**:
  `Papers.arxiv_2212_13531.mlMinWeight`,
  `Papers.arxiv_2212_13531.mlMinWeight_def`,
  `Papers.arxiv_2212_13531.mlMinWeight_le`,
  `Papers.arxiv_2212_13531.le_mlMinWeight_iff`,
  `Papers.arxiv_2212_13531.mlMinWeight_nonneg`,
  `Papers.arxiv_2212_13531.deriv_mlHiddenEval_consistent_sign_lb`,
  `Papers.arxiv_2212_13531.ml_ntk_blowup_consistent_sign`,
  `Papers.arxiv_2212_13531.ml_ntk_blowup_width_one`,
  `Papers.arxiv_2212_13531.ml_ntk_blowup_tendsto`,
  `Papers.arxiv_2212_13531.ml_gradientFlow_ntk_blowup`.

## Source correspondence

- `ntk_theory.tex:575–601` (Theorem 3.3):
  `ml_ntk_blowup_consistent_sign`, `ml_ntk_blowup_width_one`, `ml_ntk_blowup_tendsto`,
  `ml_gradientFlow_ntk_blowup`.
- `second_thm_proof.tex:107–132`: `ml_ntk_blowup_of_deriv_domination`,
  `deriv_mlHiddenEval_consistent_sign_lb`.
-/

@[expose] public section

namespace Papers.arxiv_2212_13531

open Filter Matrix Topology
open scoped Matrix.Norms.Frobenius

/-! ### Sharp Repaired Multilayer NTK Blow-Up Theorems -/

section BlowupTheorems

private lemma abs_sum_mul_le {ι : Type*} [Fintype ι] (w u : ι → ℝ) {C M : ℝ}
    (hC : 0 ≤ C) (hw : ∀ j, |w j| ≤ C) (hu : ∀ j, |u j| ≤ M) :
    |∑ j : ι, w j * u j| ≤ (Fintype.card ι : ℝ) * C * M :=
  (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun j _ ↦ (abs_mul _ _).le).trans
    <| (Finset.sum_le_sum fun j _ ↦ mul_le_mul (hw j) (hu j) (abs_nonneg _) hC).trans_eq
    (by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc])

private lemma exists_deriv_ne_zero_of_nonconst {a : ℝ → ℝ} (ha : ContDiff ℝ 1 a)
    (hnc : ∃ y₁ y₂ : ℝ, a y₁ ≠ a y₂) : ∃ y₀ : ℝ, deriv a y₀ ≠ 0 := by
  obtain ⟨y₁, y₂, hne⟩ := hnc
  wlog hlt : y₁ < y₂ generalizing y₁ y₂
  · exact this y₂ y₁ hne.symm (lt_of_le_of_ne (not_lt.mp hlt) fun h ↦ hne (congrArg a h.symm))
  obtain ⟨y₀, _, hy₀⟩ := exists_deriv_eq_slope a hlt ha.continuous.continuousOn
    fun z _ ↦ ((ha.differentiable one_ne_zero) z).differentiableWithinAt
  exact ⟨y₀, hy₀ ▸ div_ne_zero (sub_ne_zero.mpr hne.symm) (sub_ne_zero.mpr hlt.ne')⟩

private lemma periodic_abs_bounded {a : ℝ → ℝ} (ha_cont : Continuous a)
    (ha_per : Function.Periodic a 1) : ∃ M_a : ℝ, 0 ≤ M_a ∧ ∀ y : ℝ, |a y| ≤ M_a := by
  obtain ⟨z₀, _, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) ha_cont.abs.continuousOn
  refine ⟨|a z₀|, abs_nonneg _, fun y ↦ ?_⟩
  rw [← show a (Int.fract y) = a y by
    rw [Int.fract]; simpa only [mul_one] using ha_per.sub_int_mul_eq ⌊y⌋]
  exact hmax ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩

private lemma exists_seq_deriv_const {a : ℝ → ℝ} (ha_c1 : ContDiff ℝ 1 a)
    (ha_per : Function.Periodic a 1) (ha_nc : ∃ y₁ y₂ : ℝ, a y₁ ≠ a y₂)
    {x eps0 : ℝ} (hx : x ≠ 0) (heps0 : 0 < eps0) :
    ∃ (epsSeq : ℕ → ℝ) (c_a : ℝ), 0 < c_a ∧ StrictAnti epsSeq ∧
      (∀ k : ℕ, epsSeq k ∈ Set.Ioo 0 eps0) ∧
      Tendsto epsSeq atTop (𝓝[>] 0) ∧ ∀ k : ℕ, |deriv a (x / epsSeq k)| = c_a := by
  obtain ⟨y₀, hy₀⟩ := exists_deriv_ne_zero_of_nonconst ha_c1 ha_nc
  let m₀ : ℕ := Nat.floor (|y₀| + |x| / eps0) + 1
  have hm₀ : |y₀| + |x| / eps0 < (m₀ : ℝ) := by
    dsimp only [m₀]; push_cast; exact Nat.lt_floor_add_one _
  let denom : ℕ → ℝ := fun k ↦
    if 0 < x then y₀ + ((m₀ + k : ℕ) : ℝ) else ((m₀ + k : ℕ) : ℝ) - y₀
  have hdenom_lb : ∀ k : ℕ, |x| / eps0 < denom k := fun k ↦ by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    dsimp only [denom]; split_ifs <;> push_cast <;> linarith [neg_abs_le y₀, le_abs_self y₀]
  have hdenom_pos : ∀ k : ℕ, 0 < denom k := fun k ↦
    lt_trans (div_pos (abs_pos.mpr hx) heps0) (hdenom_lb k)
  have hdenom_mono : StrictMono denom := fun a b hab ↦ by
    dsimp only [denom]; have := Nat.cast_lt (α := ℝ).mpr hab; split_ifs <;> push_cast <;> linarith
  have hdenom_top : Tendsto denom atTop atTop := by
    refine tendsto_atTop_mono (fun k ↦ ?_) <| by
      have h1 : Tendsto (fun k : ℕ ↦ (m₀ : ℝ) + (k : ℝ)) atTop atTop :=
        tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa [Nat.cast_add, sub_eq_add_neg] using h1.atTop_add (tendsto_const_nhds (x := -|y₀|))
    dsimp only [denom]; split_ifs <;> push_cast <;> linarith [neg_abs_le y₀, le_abs_self y₀]
  refine ⟨fun k ↦ |x| / denom k, |deriv a y₀|, abs_pos.mpr hy₀,
    fun _ _ h ↦ div_lt_div_of_pos_left (abs_pos.mpr hx) (hdenom_pos _) (hdenom_mono h),
    fun k ↦ ⟨div_pos (abs_pos.mpr hx) (hdenom_pos k), (div_lt_iff₀ (hdenom_pos k)).mpr <| by
      have h := mul_lt_mul_of_pos_right (hdenom_lb k) heps0
      rwa [div_mul_cancel₀ _ heps0.ne', mul_comm] at h⟩,
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using tendsto_const_nhds.div_atTop hdenom_top)
      (Eventually.of_forall fun k ↦ div_pos (abs_pos.mpr hx) (hdenom_pos k)), fun k ↦ ?_⟩
  have hper_d : Function.Periodic (deriv a) 1 := ha_per.deriv; dsimp only [denom]
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
  · have hnot : ¬ (0 < x) := not_lt.mpr hx_neg.le
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, abs_of_neg hx_neg, div_div_eq_mul_div,
      show x * (((m₀ + k : ℕ) : ℝ) - y₀) / (-x) = y₀ - ((m₀ + k : ℕ) : ℝ) * 1 by
        field_simp [hx_neg.ne]; ring, hper_d.sub_nat_mul_eq (m₀ + k)]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx_pos h, abs_of_pos hx_pos, div_div_eq_mul_div,
      show x * (y₀ + ((m₀ + k : ℕ) : ℝ)) / x = y₀ + ((m₀ + k : ℕ) : ℝ) * 1 by
        field_simp [hx_pos.ne'], hper_d.nat_mul (m₀ + k) y₀]

private lemma ntk_frobenius_sq_lb_at {Λ : ℕ} {d : Fin (Λ + 1) → ℕ}
    {ι_c ι_b : Type*} [Fintype ι_c] [Fintype ι_b] (hd0 : d 0 = 1)
    {sigma a : ℝ → ℝ} (hsigma : ContDiff ℝ 2 sigma) (ha_c1 : ContDiff ℝ 1 a)
    {th : MultiLayerParam Λ d → ℝ} {pts_c : ι_c → ℝ} {pts_b : ι_b → ℝ} {lam eps : ℝ}
    (heps_pos : 0 < eps) {α : ι_c} {γ : Fin (d (Fin.last Λ))} {M_a M₂ c_a S : ℝ}
    (hMa_nn : 0 ≤ M_a) (hMa : |a (pts_c α / eps)| ≤ M_a)
    (hc2 : |deriv (deriv (fun y ↦ mlHiddenEval sigma th Λ le_rfl y γ)) (pts_c α)| ≤ M₂)
    (hda : c_a ≤ |deriv a (pts_c α / eps)|) (hS_nn : 0 ≤ S)
    (hS_eq : S = c_a * (|deriv (fun y ↦ mlHiddenEval sigma th Λ le_rfl y γ) (pts_c α)| / eps) -
      M_a * M₂) :
    (Fintype.card ι_c : ℝ)⁻¹ * S ^ 2 ≤
      ‖ntkMatrix (Fintype.card ι_c : ℝ) (Fintype.card ι_b : ℝ) lam
        (fun w i ↦ ellipticOp1D a eps (mlRealize sigma hd0 w) (pts_c i))
        (fun w j ↦ mlRealize sigma hd0 w (pts_b j)) th‖ := by
  have hNc_pos : (0 : ℝ) < (Fintype.card ι_c : ℝ) := by
    have : Nonempty ι_c := ⟨α⟩; exact Nat.cast_pos.mpr Fintype.card_pos
  have hha : DifferentiableAt ℝ a (pts_c α / eps) :=
    ha_c1.differentiable one_ne_zero (pts_c α / eps)
  let phi : ℝ → ℝ := fun y ↦ mlHiddenEval sigma th Λ le_rfl y γ
  have hop_exp := ellipticOp1D_expanded hha
    ((contDiff_mlHiddenEval hsigma th Λ le_rfl γ).differentiable_deriv_two (pts_c α))
  have hA_bd : |a (pts_c α / eps) * deriv (deriv phi) (pts_c α)| ≤ M_a * M₂ := by
    rw [abs_mul]; exact mul_le_mul hMa hc2 (abs_nonneg _) hMa_nn
  have hB_lb : c_a * (|deriv phi (pts_c α)| / eps) ≤
      |(1 / eps) * deriv a (pts_c α / eps) * deriv phi (pts_c α)| := by
    rw [abs_mul, abs_mul, one_div, abs_inv, abs_of_pos heps_pos,
      show eps⁻¹ * |deriv a (pts_c α / eps)| * |deriv phi (pts_c α)| =
        |deriv a (pts_c α / eps)| * (|deriv phi (pts_c α)| / eps) by ring]
    exact mul_le_mul_of_nonneg_right hda (div_nonneg (abs_nonneg _) heps_pos.le)
  have hop_lb : S ≤ |ellipticOp1D a eps phi (pts_c α)| := by
    rw [hS_eq, hop_exp, abs_neg]
    have htri := abs_sub_abs_le_abs_sub
      ((1 / eps) * deriv a (pts_c α / eps) * deriv phi (pts_c α))
      (-(a (pts_c α / eps) * deriv (deriv phi) (pts_c α)))
    rw [sub_neg_eq_add, add_comm, abs_neg] at htri; linarith [hA_bd, hB_lb]
  have hsq_op : S ^ 2 ≤ (ellipticOp1D a eps phi (pts_c α)) ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ hS_nn hop_lb 2
  have hcd := coordDeriv_ellipticOp1D_mlOutWeight hd0 hsigma hha th γ (x := pts_c α)
  have hntk_uu : (Fintype.card ι_c : ℝ)⁻¹ * (ellipticOp1D a eps phi (pts_c α)) ^ 2 ≤
      ntkUU (Fintype.card ι_c : ℝ)
        (fun w i ↦ ellipticOp1D a eps (mlRealize sigma hd0 w) (pts_c i)) th α α := by
    rw [ntkUU_apply]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hNc_pos.le); rw [← hcd, sq]
    exact Finset.single_le_sum (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ (mlOutWeightParam γ))
  have hnorm_entry : |ntkUU (Fintype.card ι_c : ℝ) (fun w i ↦ ellipticOp1D a eps
      (mlRealize sigma hd0 w) (pts_c i)) th α α| ≤ ‖ntkMatrix (Fintype.card ι_c : ℝ)
      (Fintype.card ι_b : ℝ) lam (fun w i ↦ ellipticOp1D a eps (mlRealize sigma hd0 w) (pts_c i))
      (fun w j ↦ mlRealize sigma hd0 w (pts_b j)) th‖ := by
    simpa [ntkMatrix_def, Matrix.fromBlocks_apply₁₁, Real.norm_eq_abs] using
      Matrix.norm_apply_le_frobenius_norm (ntkMatrix (Fintype.card ι_c : ℝ)
        (Fintype.card ι_b : ℝ) lam (fun w i ↦ ellipticOp1D a eps (mlRealize sigma hd0 w)
          (pts_c i)) (fun w j ↦ mlRealize sigma hd0 w (pts_b j)) th) (Sum.inl α) (Sum.inl α)
  exact ((mul_le_mul_of_nonneg_left hsq_op (inv_nonneg.mpr hNc_pos.le)).trans hntk_uu).trans
    ((le_abs_self _).trans hnorm_entry)

/-- Shared divergence step: if `c_a ≤ |a'(x_α / ε)|` and `|du^{(Λ)}_γ/dx| / ε → ∞` along `L`,
then `‖ntkMatrix ...‖_F → ∞` along `L`. -/
private lemma ntk_blowup_of_S_tendsto {Λ : ℕ} {d : Fin (Λ + 1) → ℕ}
    {ι_c ι_b : Type*} [Fintype ι_c] [Fintype ι_b] (hd0 : d 0 = 1)
    {sigma a : ℝ → ℝ} (hsigma : ContDiff ℝ 2 sigma) (ha_c1 : ContDiff ℝ 1 a)
    (ha_per : Function.Periodic a 1) {eps0 T C : ℝ} {th : ℝ → ℝ → MultiLayerParam Λ d → ℝ}
    (hbd : ∀ eps ∈ Set.Ioo 0 eps0, ∀ t ∈ Set.Icc 0 T,
      ∀ p : MultiLayerParam Λ d, |th eps t p| ≤ C)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (pts_c : ι_c → ℝ) (pts_b : ι_b → ℝ) (lam : ℝ)
    (α : ι_c) (γ : Fin (d (Fin.last Λ))) {κ : Type*} {L : Filter κ}
    (epsFn : κ → ℝ) (c_a : ℝ) (hc_a : 0 < c_a)
    (heps_mem : ∀ᶠ k in L, epsFn k ∈ Set.Ioo 0 eps0)
    (hda : ∀ᶠ k in L, c_a ≤ |deriv a (pts_c α / epsFn k)|)
    (hdom : Tendsto (fun k ↦ |deriv (fun y ↦
      mlHiddenEval sigma (th (epsFn k) t) Λ le_rfl y γ) (pts_c α)| / epsFn k) L atTop) :
    Tendsto (fun k ↦ ‖ntkMatrix (Fintype.card ι_c : ℝ) (Fintype.card ι_b : ℝ) lam
      (fun w i ↦ ellipticOp1D a (epsFn k) (mlRealize sigma hd0 w) (pts_c i))
      (fun w j ↦ mlRealize sigma hd0 w (pts_b j)) (th (epsFn k) t)‖) L atTop := by
  obtain ⟨M_a, hMa_nn, hMa⟩ := periodic_abs_bounded ha_c1.continuous ha_per
  obtain ⟨_, _, M₂, _, _, _, hc2⟩ :=
    exists_uniform_c2_bound_mlHiddenEval hsigma hbd (pts_c α) (pts_c α)
  have hNc_pos : (0 : ℝ) < (Fintype.card ι_c : ℝ) := by
    have : Nonempty ι_c := ⟨α⟩; exact Nat.cast_pos.mpr Fintype.card_pos
  let S : κ → ℝ := fun k ↦ c_a * (|deriv (fun y ↦
    mlHiddenEval sigma (th (epsFn k) t) Λ le_rfl y γ) (pts_c α)| / epsFn k) - M_a * M₂
  have hS_top : Tendsto S L atTop :=
    (hdom.const_mul_atTop hc_a).atTop_add tendsto_const_nhds
  have hlb : ∀ᶠ k in L, (Fintype.card ι_c : ℝ)⁻¹ * (S k) ^ 2 ≤
      ‖ntkMatrix (Fintype.card ι_c : ℝ) (Fintype.card ι_b : ℝ) lam
        (fun w i ↦ ellipticOp1D a (epsFn k) (mlRealize sigma hd0 w) (pts_c i))
        (fun w j ↦ mlRealize sigma hd0 w (pts_b j)) (th (epsFn k) t)‖ := by
    filter_upwards [heps_mem, hda, hS_top.eventually_ge_atTop 0] with k hk hda_k hSk
    exact ntk_frobenius_sq_lb_at hd0 hsigma ha_c1 hk.1 hMa_nn (hMa _)
      (hc2 Λ le_rfl (epsFn k) hk t ht (pts_c α) ⟨le_rfl, le_rfl⟩ γ).2.2 hda_k hSk rfl
  exact tendsto_atTop_mono' L hlb
    (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hS_top).const_mul_atTop
      (inv_pos.mpr hNc_pos))

/-- Repaired multilayer NTK blow-up theorem: whenever `|d u^{(Λ)}_γ / dx (x_α)|`
asymptotically dominates `ε` as `ε → 0⁺`, `a` is non-constant `1`-periodic `C^1`, `σ` is `C^2`,
parameters are uniformly bounded, and `x_α ≠ 0`, there exists a sequence `ε_k ↓ 0` along which the
Frobenius norm of `ntkMatrix` diverges to `∞`. -/
theorem ml_ntk_blowup_of_deriv_domination {Λ : ℕ} {d : Fin (Λ + 1) → ℕ}
    {ι_c ι_b : Type*} [Fintype ι_c] [Fintype ι_b]
    (hd0 : d 0 = 1) {sigma a : ℝ → ℝ} (hsigma : ContDiff ℝ 2 sigma) (ha_c1 : ContDiff ℝ 1 a)
    (ha_per : Function.Periodic a 1) (ha_nc : ∃ y₁ y₂ : ℝ, a y₁ ≠ a y₂)
    {eps0 T C : ℝ} (heps0 : 0 < eps0) {th : ℝ → ℝ → MultiLayerParam Λ d → ℝ}
    (hbd : ∀ eps ∈ Set.Ioo 0 eps0, ∀ t ∈ Set.Icc 0 T,
      ∀ p : MultiLayerParam Λ d, |th eps t p| ≤ C)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (pts_c : ι_c → ℝ) (pts_b : ι_b → ℝ) (lam : ℝ)
    (α : ι_c) (hpts : pts_c α ≠ 0) (γ : Fin (d (Fin.last Λ)))
    (hdom : Tendsto (fun eps ↦
      |deriv (fun y ↦ mlHiddenEval sigma (th eps t) Λ le_rfl y γ) (pts_c α)| / eps)
      (𝓝[>] 0) atTop) :
    ∃ epsSeq : ℕ → ℝ, StrictAnti epsSeq ∧ Tendsto epsSeq atTop (𝓝[>] 0) ∧
      Tendsto (fun k ↦ ‖ntkMatrix (Fintype.card ι_c : ℝ) (Fintype.card ι_b : ℝ) lam
        (fun w i ↦ ellipticOp1D a (epsSeq k) (mlRealize sigma hd0 w) (pts_c i))
        (fun w j ↦ mlRealize sigma hd0 w (pts_b j)) (th (epsSeq k) t)‖) atTop atTop := by
  obtain ⟨epsSeq, c_a, hca_pos, hanti, heps_mem, heps_tend, hderiv_a⟩ :=
    exists_seq_deriv_const ha_c1 ha_per ha_nc hpts heps0
  exact ⟨epsSeq, hanti, heps_tend, ntk_blowup_of_S_tendsto hd0 hsigma ha_c1 ha_per hbd ht pts_c
    pts_b lam α γ epsSeq c_a hca_pos (Eventually.of_forall heps_mem)
    (Eventually.of_forall fun k ↦ (hderiv_a k).symm.le) (hdom.comp heps_tend)⟩

/-- Minimum absolute weight entry `min_{i,j} |W^{(l+1)}_{ij}|` in hidden layer `l + 1`. -/
noncomputable def mlMinWeight {Λ : ℕ} {d : Fin (Λ + 1) → ℕ}
    (hd_pos : ∀ l : Fin (Λ + 1), 0 < d l) (th : MultiLayerParam Λ d → ℝ) (l : Fin Λ) : ℝ :=
  Finset.univ.inf' ⟨(⟨0, hd_pos l.succ⟩, ⟨0, hd_pos l.castSucc⟩), Finset.mem_univ _⟩
    fun p ↦ |mlWeight th l p.1 p.2|

lemma mlMinWeight_def {Λ : ℕ} {d : Fin (Λ + 1) → ℕ}
    (hd_pos : ∀ l : Fin (Λ + 1), 0 < d l) (th : MultiLayerParam Λ d → ℝ) (l : Fin Λ) :
    mlMinWeight hd_pos th l = Finset.univ.inf' ⟨(⟨0, hd_pos l.succ⟩, ⟨0, hd_pos l.castSucc⟩),
      Finset.mem_univ _⟩ fun p ↦ |mlWeight th l p.1 p.2| := rfl

lemma mlMinWeight_le {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} (hd_pos : ∀ l : Fin (Λ + 1), 0 < d l)
    (th : MultiLayerParam Λ d → ℝ) (l : Fin Λ) (i : Fin (d l.succ)) (j : Fin (d l.castSucc)) :
    mlMinWeight hd_pos th l ≤ |mlWeight th l i j| :=
  Finset.inf'_le (fun p : Fin (d l.succ) × Fin (d l.castSucc) ↦ |mlWeight th l p.1 p.2|)
    (Finset.mem_univ (i, j))

lemma le_mlMinWeight_iff {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} (hd_pos : ∀ l : Fin (Λ + 1), 0 < d l)
    (th : MultiLayerParam Λ d → ℝ) (l : Fin Λ) (r : ℝ) : r ≤ mlMinWeight hd_pos th l ↔
      ∀ (i : Fin (d l.succ)) (j : Fin (d l.castSucc)), r ≤ |mlWeight th l i j| :=
  ⟨fun h i j ↦ h.trans (mlMinWeight_le hd_pos th l i j),
   fun h ↦ Finset.le_inf' _ _ fun p _ ↦ h p.1 p.2⟩

lemma mlMinWeight_nonneg {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} (hd_pos : ∀ l : Fin (Λ + 1), 0 < d l)
    (th : MultiLayerParam Λ d → ℝ) (l : Fin Λ) : 0 ≤ mlMinWeight hd_pos th l :=
  (le_mlMinWeight_iff hd_pos th l 0).mpr fun _ _ ↦ abs_nonneg _

private def signParity {Λ : ℕ} (s : Fin Λ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => if hk : k < Λ then s ⟨k, hk⟩ * signParity s k else signParity s k

private noncomputable def wMinNat {Λ : ℕ} {d : Fin (Λ + 1) → ℕ}
    (hd_pos : ∀ l : Fin (Λ + 1), 0 < d l) (th : MultiLayerParam Λ d → ℝ) (m : ℕ) : ℝ :=
  if hm : m < Λ then mlMinWeight hd_pos th ⟨m, hm⟩ else 1

private lemma consistent_sign_layer_lb {Λ : ℕ} {d : Fin (Λ + 1) → ℕ}
    (hd_pos : ∀ l : Fin (Λ + 1), 0 < d l) {sigma : ℝ → ℝ} (hsigma : ContDiff ℝ 1 sigma)
    {th : MultiLayerParam Λ d → ℝ} {x c_σ : ℝ} (hc_nonneg : 0 ≤ c_σ)
    (hc_lb : ∀ (l : Fin Λ) (i : Fin (d l.succ)), c_σ ≤ deriv sigma ((∑ j : Fin (d l.castSucc),
      mlWeight th l i j * mlHiddenEval sigma th l.val (Nat.le_of_lt l.isLt) x j) +
      mlBias th l i))
    (s : Fin Λ → ℝ) (hs_sign : ∀ l : Fin Λ, s l = 1 ∨ s l = -1)
    (hs_pos : ∀ (l : Fin Λ) (i : Fin (d l.succ)) (j : Fin (d l.castSucc)),
      0 < s l * mlWeight th l i j) :
    ∀ (k : ℕ) (hk : k ≤ Λ), (signParity s k = 1 ∨ signParity s k = -1) ∧
      ∀ i : Fin (d ⟨k, Nat.lt_succ_of_le hk⟩),
        c_σ ^ k * (∏ m ∈ Finset.range k, wMinNat hd_pos th m) ≤
          signParity s k * deriv (fun y ↦ mlHiddenEval sigma th k hk y i) x
  | 0, hk => ⟨Or.inl rfl, fun i ↦ by
    have h0 : (fun y ↦ mlHiddenEval sigma th 0 hk y i) = fun y ↦ y := rfl
    simp [signParity, h0, deriv_id'']⟩
  | k + 1, hk => by
    have hlt : k < Λ := hk
    obtain ⟨hP_sign, ih⟩ := consistent_sign_layer_lb hd_pos hsigma hc_nonneg hc_lb s hs_sign
      hs_pos k (Nat.le_of_lt hlt)
    let k' : Fin Λ := ⟨k, hlt⟩
    have hPk1 : signParity s (k + 1) = s k' * signParity s k := by
      simp only [signParity]; split_ifs; rfl
    refine ⟨by rw [hPk1]; rcases hs_sign k' with h1 | h1 <;>
        rcases hP_sign with h2 | h2 <;> simp [h1, h2], fun i ↦ ?_⟩
    rw [deriv_mlHiddenEval_succ hsigma th hk i x]
    let σ' : ℝ := deriv sigma ((∑ j : Fin (d k'.castSucc),
      mlWeight th k' i j * mlHiddenEval sigma th k (Nat.le_of_lt hk) x j) + mlBias th k' i)
    have hrew : signParity s (k + 1) * (σ' * ∑ j : Fin (d k'.castSucc), mlWeight th k' i j *
        deriv (fun y ↦ mlHiddenEval sigma th k (Nat.le_of_lt hk) y j) x) =
        σ' * ∑ j : Fin (d k'.castSucc), (s k' * mlWeight th k' i j) *
          (signParity s k * deriv (fun y ↦ mlHiddenEval sigma th k (Nat.le_of_lt hk) y j) x) := by
      rw [hPk1]; simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hw_nn : ∀ m, 0 ≤ wMinNat hd_pos th m := fun m ↦ by
      dsimp only [wMinNat]; split_ifs
      · exact mlMinWeight_nonneg hd_pos th _
      · exact zero_le_one
    have hih_nn : 0 ≤ c_σ ^ k * ∏ m ∈ Finset.range k, wMinNat hd_pos th m :=
      mul_nonneg (pow_nonneg hc_nonneg k) (Finset.prod_nonneg fun m _ ↦ hw_nn m)
    let j₀ : Fin (d k'.castSucc) := ⟨0, hd_pos k'.castSucc⟩
    have hj₀ : (s k' * mlWeight th k' i j₀) *
        (signParity s k * deriv (fun y ↦ mlHiddenEval sigma th k (Nat.le_of_lt hk) y j₀) x) ≤
        ∑ j : Fin (d k'.castSucc), (s k' * mlWeight th k' i j) *
          (signParity s k * deriv (fun y ↦ mlHiddenEval sigma th k (Nat.le_of_lt hk) y j) x) :=
      Finset.single_le_sum (fun j _ ↦ mul_nonneg (hs_pos k' i j).le (hih_nn.trans (ih j)))
        (Finset.mem_univ j₀)
    have hsw : wMinNat hd_pos th k ≤ s k' * mlWeight th k' i j₀ := by
      have habs_s : |s k'| = 1 := by rcases hs_sign k' with h1 | h1 <;> simp [h1]
      rw [← abs_of_pos (hs_pos k' i j₀), abs_mul, habs_s, one_mul]
      dsimp only [wMinNat]; split_ifs; exact mlMinWeight_le hd_pos th ⟨k, hlt⟩ i j₀
    have hsum_lb := (mul_le_mul hsw (ih j₀) hih_nn (hs_pos k' i j₀).le).trans hj₀
    rw [hrew, pow_succ, Finset.prod_range_succ,
      show c_σ ^ k * c_σ * ((∏ x ∈ Finset.range k, wMinNat hd_pos th x) * wMinNat hd_pos th k) =
        c_σ * (wMinNat hd_pos th k * (c_σ ^ k * ∏ x ∈ Finset.range k, wMinNat hd_pos th x)) by
        ring]
    exact mul_le_mul (hc_lb k' i) hsum_lb (mul_nonneg (hw_nn k) hih_nn)
      (hc_nonneg.trans (hc_lb k' i))

/-- Non-cancellation chain-rule lower bound: when `c_σ ≤ σ'` on all pre-activations and each hidden
layer `l` shares a uniform nonzero weight sign `s_l ∈ {±1}`, no cancellation occurs in the
chain-rule sum, so `|d u^{(Λ)}_γ / dx(x)| ≥ c_σ^Λ * ∏_l min_{i,j} |W^{(l+1)}_{ij}|`. -/
theorem deriv_mlHiddenEval_consistent_sign_lb {Λ : ℕ} {d : Fin (Λ + 1) → ℕ}
    (hd_pos : ∀ l : Fin (Λ + 1), 0 < d l) {sigma : ℝ → ℝ} (hsigma : ContDiff ℝ 1 sigma)
    {th : MultiLayerParam Λ d → ℝ} {x c_σ : ℝ} (hc_nonneg : 0 ≤ c_σ)
    (hc_lb : ∀ (l : Fin Λ) (i : Fin (d l.succ)), c_σ ≤ deriv sigma ((∑ j : Fin (d l.castSucc),
      mlWeight th l i j * mlHiddenEval sigma th l.val (Nat.le_of_lt l.isLt) x j) +
      mlBias th l i))
    (hsign : ∀ l : Fin Λ, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ (i : Fin (d l.succ)) (j : Fin (d l.castSucc)), 0 < s * mlWeight th l i j)
    (γ : Fin (d (Fin.last Λ))) :
    c_σ ^ Λ * ∏ l : Fin Λ, mlMinWeight hd_pos th l ≤
      |deriv (fun y ↦ mlHiddenEval sigma th Λ le_rfl y γ) x| := by
  classical
  let s : Fin Λ → ℝ := fun l ↦ Classical.choose (hsign l)
  have hs_spec : ∀ l : Fin Λ, (s l = 1 ∨ s l = -1) ∧
      ∀ i j, 0 < s l * mlWeight th l i j := fun l ↦ Classical.choose_spec (hsign l)
  obtain ⟨hP_sign, hlb⟩ := consistent_sign_layer_lb hd_pos hsigma hc_nonneg hc_lb s
    (fun l ↦ (hs_spec l).1) (fun l ↦ (hs_spec l).2) Λ le_rfl
  have hP_abs : |signParity s Λ| = 1 := by rcases hP_sign with h1 | h1 <;> simp [h1]
  have hprod_eq : (∏ l : Fin Λ, mlMinWeight hd_pos th l) =
      ∏ m ∈ Finset.range Λ, wMinNat hd_pos th m := by
    rw [show (∏ l : Fin Λ, mlMinWeight hd_pos th l) = ∏ l : Fin Λ, wMinNat hd_pos th (l : ℕ) from
      Finset.prod_congr rfl fun l _ ↦ (dite_eq_left_iff.mpr fun h ↦ absurd l.isLt h).symm]
    exact Fin.prod_univ_eq_prod_range (wMinNat hd_pos th) Λ
  have hle := hlb γ; rw [← hprod_eq] at hle
  calc c_σ ^ Λ * ∏ l : Fin Λ, mlMinWeight hd_pos th l
        ≤ signParity s Λ * deriv (fun y ↦ mlHiddenEval sigma th Λ le_rfl y γ) x := hle
    _ ≤ |signParity s Λ * deriv (fun y ↦ mlHiddenEval sigma th Λ le_rfl y γ) x| := le_abs_self _
    _ = |deriv (fun y ↦ mlHiddenEval sigma th Λ le_rfl y γ) x| := by rw [abs_mul, hP_abs, one_mul]

private lemma single_le_prod_of_one_le {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) {a : ι} (ha : a ∈ s) : f a ≤ ∏ i ∈ s, f i := by
  classical
  have hprod : ∀ t ⊆ s, 1 ≤ ∏ i ∈ t, f i := fun t ↦ Finset.induction_on t (by simp)
    fun b t hb ih hsub ↦ by
      rw [Finset.prod_insert hb]
      have h1 := hf b (hsub (Finset.mem_insert_self b t))
      have h2 := ih fun x hx ↦ hsub (Finset.mem_insert_of_mem hx); nlinarith
  rw [← Finset.mul_prod_erase s f ha]
  have h1 := hf a ha; have h2 := hprod (s.erase a) (Finset.erase_subset a s); nlinarith

private lemma ml_consistent_sign_deriv_domination {Λ : ℕ} {d : Fin (Λ + 1) → ℕ}
    (hΛ : 1 ≤ Λ) (hd_pos : ∀ l : Fin (Λ + 1), 0 < d l)
    {sigma : ℝ → ℝ} (hsigma : ContDiff ℝ 2 sigma) (hsigma_pos : ∀ z : ℝ, 0 < deriv sigma z)
    {eps0 T C : ℝ} (heps0 : 0 < eps0) {th : ℝ → ℝ → MultiLayerParam Λ d → ℝ}
    (hbd : ∀ eps ∈ Set.Ioo 0 eps0, ∀ t ∈ Set.Icc 0 T,
      ∀ p : MultiLayerParam Λ d, |th eps t p| ≤ C)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : ℝ)
    (hsign : ∀ᶠ eps in 𝓝[>] 0, ∀ l : Fin Λ, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ (i : Fin (d l.succ)) (j : Fin (d l.castSucc)), 0 < s * mlWeight (th eps t) l i j)
    (hdom : ∀ (l : Fin Λ) (i : Fin (d l.succ)) (j : Fin (d l.castSucc)),
      Tendsto (fun eps ↦ |mlWeight (th eps t) l i j| / eps ^ (1 / (Λ : ℝ))) (𝓝[>] 0) atTop)
    (γ : Fin (d (Fin.last Λ))) :
    Tendsto (fun eps ↦
      |deriv (fun y ↦ mlHiddenEval sigma (th eps t) Λ le_rfl y γ) x| / eps) (𝓝[>] 0) atTop := by
  obtain ⟨M₀, _, _, hM₀, _, _, hc2⟩ := exists_uniform_c2_bound_mlHiddenEval hsigma hbd x x
  let D_max : ℕ := Finset.univ.sup' Finset.univ_nonempty d; let C' : ℝ := max C 0
  have hC' : 0 ≤ C' := le_max_right C 0
  let R_pre : ℝ := (D_max : ℝ) * C' * M₀ + C'; have hR_pre : 0 ≤ R_pre := by positivity
  obtain ⟨z₀, _, hz₀_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by linarith : -R_pre ≤ R_pre))
    (hsigma.continuous_deriv (by norm_num)).continuousOn
  let c_σ : ℝ := deriv sigma z₀; have hc_pos : 0 < c_σ := hsigma_pos z₀
  have hc_pre : ∀ eps ∈ Set.Ioo 0 eps0, ∀ (l : Fin Λ) (i : Fin (d l.succ)), c_σ ≤ deriv sigma
      ((∑ j : Fin (d l.castSucc), mlWeight (th eps t) l i j * mlHiddenEval sigma (th eps t)
        l.val (Nat.le_of_lt l.isLt) x j) + mlBias (th eps t) l i) := fun eps heps l i ↦ by
    have hD : (d l.castSucc : ℝ) ≤ (D_max : ℝ) :=
      Nat.cast_le.mpr (Finset.le_sup' d (Finset.mem_univ l.castSucc))
    have hsum := abs_sum_mul_le (mlWeight (th eps t) l i)
      (fun j ↦ mlHiddenEval sigma (th eps t) l.val (Nat.le_of_lt l.isLt) x j) hC'
      (fun j ↦ (hbd eps heps t ht (.weight l i j)).trans (le_max_left C 0))
      (fun j ↦ (hc2 l.val (Nat.le_of_lt l.isLt) eps heps t ht x ⟨le_rfl, le_rfl⟩ j).1)
    simp only [Fintype.card_fin] at hsum
    exact hz₀_min (abs_le.mp <| (abs_add_le _ _).trans <|
      (add_le_add hsum ((hbd eps heps t ht (.bias l i)).trans (le_max_left C 0))).trans <| by
        dsimp only [R_pre]; gcongr)
  have hmin_top : ∀ l : Fin Λ, Tendsto (fun eps ↦ mlMinWeight hd_pos (th eps t) l /
      eps ^ (1 / (Λ : ℝ))) (𝓝[>] 0) atTop := fun l ↦ by
    rw [tendsto_atTop]; intro B
    have hall : ∀ᶠ eps in 𝓝[>] 0, ∀ p : Fin (d l.succ) × Fin (d l.castSucc),
        B ≤ |mlWeight (th eps t) l p.1 p.2| / eps ^ (1 / (Λ : ℝ)) :=
      eventually_all.mpr fun p ↦ (hdom l p.1 p.2).eventually_ge_atTop B
    filter_upwards [hall, eventually_mem_nhdsWithin] with eps hB (heps_pos : 0 < eps)
    rw [le_div_iff₀ (Real.rpow_pos_of_pos heps_pos _), le_mlMinWeight_iff]
    exact fun i j ↦ (le_div_iff₀ (Real.rpow_pos_of_pos heps_pos _)).mp (hB (i, j))
  have hprod_top : Tendsto (fun eps ↦
      c_σ ^ Λ * ∏ l : Fin Λ, mlMinWeight hd_pos (th eps t) l / eps ^ (1 / (Λ : ℝ)))
      (𝓝[>] 0) atTop := by
    refine Tendsto.const_mul_atTop (pow_pos hc_pos Λ) ?_; rw [tendsto_atTop]; intro B
    have hall : ∀ᶠ eps in 𝓝[>] 0, ∀ l : Fin Λ,
        max B 1 ≤ mlMinWeight hd_pos (th eps t) l / eps ^ (1 / (Λ : ℝ)) :=
      eventually_all.mpr fun l ↦ (hmin_top l).eventually_ge_atTop (max B 1)
    filter_upwards [hall] with eps hB; let l₀ : Fin Λ := ⟨0, hΛ⟩
    exact (le_max_left B 1).trans ((hB l₀).trans (single_le_prod_of_one_le
      (fun l _ ↦ (le_max_right B 1).trans (hB l)) (Finset.mem_univ l₀)))
  have hle_ev : ∀ᶠ eps in 𝓝[>] 0,
      c_σ ^ Λ * ∏ l : Fin Λ, mlMinWeight hd_pos (th eps t) l / eps ^ (1 / (Λ : ℝ)) ≤
        |deriv (fun y ↦ mlHiddenEval sigma (th eps t) Λ le_rfl y γ) x| / eps := by
    filter_upwards [Ioo_mem_nhdsGT heps0, hsign] with eps heps_mem hsign_eps
    have heps_pos : 0 < eps := heps_mem.1
    have hderiv_lb := deriv_mlHiddenEval_consistent_sign_lb hd_pos (hsigma.of_le (by norm_num))
      hc_pos.le (hc_pre eps heps_mem) hsign_eps γ
    have hpow_eps : ∏ _l : Fin Λ, eps ^ (1 / (Λ : ℝ)) = eps := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
        ← Real.rpow_mul heps_pos.le, one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)),
        Real.rpow_one]
    rw [Finset.prod_div_distrib, hpow_eps, mul_div_assoc']
    exact div_le_div_of_nonneg_right hderiv_lb heps_pos.le
  exact tendsto_atTop_mono' (𝓝[>] 0) hle_ev hprod_top

/-- Repaired multilayer NTK blow-up theorem under per-layer sign consistency:
when each hidden layer `l` shares a uniform weight sign near `ε = 0⁺` and every entry of every
hidden matrix `W^{(l+1)}` asymptotically dominates `ε^{1/Λ}`, there exists `ε_k ↓ 0` along which
`‖ntkMatrix ... (ε_k)‖_F → ∞`. -/
theorem ml_ntk_blowup_consistent_sign {Λ : ℕ} {d : Fin (Λ + 1) → ℕ}
    {ι_c ι_b : Type*} [Fintype ι_c] [Fintype ι_b]
    (hΛ : 1 ≤ Λ) (hd_pos : ∀ l : Fin (Λ + 1), 0 < d l) (hd0 : d 0 = 1)
    {sigma a : ℝ → ℝ} (hsigma : ContDiff ℝ 2 sigma)
    (hsigma_pos : ∀ z : ℝ, 0 < deriv sigma z) (ha_c1 : ContDiff ℝ 1 a)
    (ha_per : Function.Periodic a 1) (ha_nc : ∃ y₁ y₂ : ℝ, a y₁ ≠ a y₂)
    {eps0 T C : ℝ} (heps0 : 0 < eps0) {th : ℝ → ℝ → MultiLayerParam Λ d → ℝ}
    (hbd : ∀ eps ∈ Set.Ioo 0 eps0, ∀ t ∈ Set.Icc 0 T,
      ∀ p : MultiLayerParam Λ d, |th eps t p| ≤ C)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (pts_c : ι_c → ℝ) (pts_b : ι_b → ℝ) (lam : ℝ)
    (α : ι_c) (hpts : pts_c α ≠ 0)
    (hsign : ∀ᶠ eps in 𝓝[>] 0, ∀ l : Fin Λ, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ (i : Fin (d l.succ)) (j : Fin (d l.castSucc)), 0 < s * mlWeight (th eps t) l i j)
    (hdom : ∀ (l : Fin Λ) (i : Fin (d l.succ)) (j : Fin (d l.castSucc)),
      Tendsto (fun eps ↦ |mlWeight (th eps t) l i j| / eps ^ (1 / (Λ : ℝ))) (𝓝[>] 0) atTop) :
    ∃ epsSeq : ℕ → ℝ, StrictAnti epsSeq ∧ Tendsto epsSeq atTop (𝓝[>] 0) ∧
      Tendsto (fun k ↦ ‖ntkMatrix (Fintype.card ι_c : ℝ) (Fintype.card ι_b : ℝ) lam
        (fun w i ↦ ellipticOp1D a (epsSeq k) (mlRealize sigma hd0 w) (pts_c i))
        (fun w j ↦ mlRealize sigma hd0 w (pts_b j)) (th (epsSeq k) t)‖) atTop atTop :=
  ml_ntk_blowup_of_deriv_domination hd0 hsigma ha_c1 ha_per ha_nc heps0 hbd ht
    pts_c pts_b lam α hpts ⟨0, hd_pos (Fin.last Λ)⟩
    (ml_consistent_sign_deriv_domination hΛ hd_pos hsigma hsigma_pos heps0 hbd
      ht (pts_c α) hsign hdom ⟨0, hd_pos (Fin.last Λ)⟩)

/-- Width-1 specialization of multilayer NTK blow-up: when every layer has width `1`, sign
consistency holds automatically once weights dominate `ε^{1/Λ}`, so no cancellation can occur. -/
theorem ml_ntk_blowup_width_one {Λ : ℕ} {d : Fin (Λ + 1) → ℕ}
    {ι_c ι_b : Type*} [Fintype ι_c] [Fintype ι_b]
    (hΛ : 1 ≤ Λ) (hd1 : ∀ l : Fin (Λ + 1), d l = 1)
    {sigma a : ℝ → ℝ} (hsigma : ContDiff ℝ 2 sigma)
    (hsigma_pos : ∀ z : ℝ, 0 < deriv sigma z) (ha_c1 : ContDiff ℝ 1 a)
    (ha_per : Function.Periodic a 1) (ha_nc : ∃ y₁ y₂ : ℝ, a y₁ ≠ a y₂)
    {eps0 T C : ℝ} (heps0 : 0 < eps0) {th : ℝ → ℝ → MultiLayerParam Λ d → ℝ}
    (hbd : ∀ eps ∈ Set.Ioo 0 eps0, ∀ t ∈ Set.Icc 0 T,
      ∀ p : MultiLayerParam Λ d, |th eps t p| ≤ C)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (pts_c : ι_c → ℝ) (pts_b : ι_b → ℝ) (lam : ℝ)
    (α : ι_c) (hpts : pts_c α ≠ 0)
    (hdom : ∀ (l : Fin Λ) (i : Fin (d l.succ)) (j : Fin (d l.castSucc)),
      Tendsto (fun eps ↦ |mlWeight (th eps t) l i j| / eps ^ (1 / (Λ : ℝ))) (𝓝[>] 0) atTop) :
    ∃ epsSeq : ℕ → ℝ, StrictAnti epsSeq ∧ Tendsto epsSeq atTop (𝓝[>] 0) ∧
      Tendsto (fun k ↦ ‖ntkMatrix (Fintype.card ι_c : ℝ) (Fintype.card ι_b : ℝ) lam
        (fun w i ↦ ellipticOp1D a (epsSeq k) (mlRealize sigma (hd1 0) w) (pts_c i))
        (fun w j ↦ mlRealize sigma (hd1 0) w (pts_b j)) (th (epsSeq k) t)‖) atTop atTop := by
  have hd_pos : ∀ l : Fin (Λ + 1), 0 < d l := fun l ↦ by rw [hd1 l]; exact Nat.one_pos
  have hsign : ∀ᶠ eps in 𝓝[>] 0, ∀ l : Fin Λ, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ (i : Fin (d l.succ)) (j : Fin (d l.castSucc)), 0 < s * mlWeight (th eps t) l i j := by
    have hall : ∀ᶠ eps in 𝓝[>] 0, ∀ l : Fin Λ, ∀ i : Fin (d l.succ), ∀ j : Fin (d l.castSucc),
        1 ≤ |mlWeight (th eps t) l i j| / eps ^ (1 / (Λ : ℝ)) :=
      eventually_all.mpr fun l ↦ eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦
        (hdom l i j).eventually_ge_atTop 1
    filter_upwards [hall, eventually_mem_nhdsWithin] with eps hge (_ : 0 < eps) l
    let i₀ : Fin (d l.succ) := ⟨0, hd_pos l.succ⟩
    let j₀ : Fin (d l.castSucc) := ⟨0, hd_pos l.castSucc⟩
    have hne : mlWeight (th eps t) l i₀ j₀ ≠ 0 := fun h0 ↦ by
      have h1 := hge l i₀ j₀; rw [h0, abs_zero, zero_div] at h1; linarith
    have hi_u : ∀ i : Fin (d l.succ), i = i₀ :=
      fun i ↦ Fin.ext <| by have : (i : ℕ) < 1 := (hd1 l.succ) ▸ i.isLt; simp [i₀]; omega
    have hj_u : ∀ j : Fin (d l.castSucc), j = j₀ :=
      fun j ↦ Fin.ext <| by have : (j : ℕ) < 1 := (hd1 l.castSucc) ▸ j.isLt; simp [j₀]; omega
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · exact ⟨-1, Or.inr rfl, fun i j ↦ by rw [hi_u i, hj_u j]; nlinarith⟩
    · exact ⟨1, Or.inl rfl, fun i j ↦ by rw [hi_u i, hj_u j]; linarith⟩
  exact ml_ntk_blowup_consistent_sign hΛ hd_pos (hd1 0) hsigma hsigma_pos ha_c1 ha_per ha_nc
    heps0 hbd ht pts_c pts_b lam α hpts hsign hdom

/-- Full `𝓝[>] 0` limit version of the multilayer NTK blow-up theorem when `|a'(pts_c α / ε)|`
remains bounded away from `0` near `0⁺`. -/
theorem ml_ntk_blowup_tendsto {Λ : ℕ} {d : Fin (Λ + 1) → ℕ}
    {ι_c ι_b : Type*} [Fintype ι_c] [Fintype ι_b] (hd0 : d 0 = 1)
    {sigma a : ℝ → ℝ} (hsigma : ContDiff ℝ 2 sigma) (ha_c1 : ContDiff ℝ 1 a)
    (ha_per : Function.Periodic a 1)
    {eps0 T C δ : ℝ} (heps0 : 0 < eps0) (hδ : 0 < δ)
    {th : ℝ → ℝ → MultiLayerParam Λ d → ℝ}
    (hbd : ∀ eps ∈ Set.Ioo 0 eps0, ∀ t ∈ Set.Icc 0 T,
      ∀ p : MultiLayerParam Λ d, |th eps t p| ≤ C)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (pts_c : ι_c → ℝ) (pts_b : ι_b → ℝ) (lam : ℝ)
    (α : ι_c) (γ : Fin (d (Fin.last Λ)))
    (ha_lb : ∀ᶠ eps in 𝓝[>] 0, δ ≤ |deriv a (pts_c α / eps)|)
    (hdom : Tendsto (fun eps ↦
      |deriv (fun y ↦ mlHiddenEval sigma (th eps t) Λ le_rfl y γ) (pts_c α)| / eps)
      (𝓝[>] 0) atTop) :
    Tendsto (fun eps ↦ ‖ntkMatrix (Fintype.card ι_c : ℝ) (Fintype.card ι_b : ℝ) lam
      (fun w i ↦ ellipticOp1D a eps (mlRealize sigma hd0 w) (pts_c i))
      (fun w j ↦ mlRealize sigma hd0 w (pts_b j)) (th eps t)‖) (𝓝[>] 0) atTop :=
  ntk_blowup_of_S_tendsto hd0 hsigma ha_c1 ha_per hbd ht pts_c pts_b lam α γ id δ hδ
    (Ioo_mem_nhdsGT heps0) ha_lb hdom

/-- Coupling of the gradient-flow residual evolution law (`ntk_residual_evolution`) with
multilayer NTK Frobenius blow-up under consistent per-layer signs. -/
theorem ml_gradientFlow_ntk_blowup {Λ : ℕ} {d : Fin (Λ + 1) → ℕ}
    {ι_c ι_b : Type*} [Fintype ι_c] [Fintype ι_b]
    (hΛ : 1 ≤ Λ) (hd_pos : ∀ l : Fin (Λ + 1), 0 < d l) (hd0 : d 0 = 1)
    {sigma a f g : ℝ → ℝ} (hsigma : ContDiff ℝ 3 sigma)
    (hsigma_pos : ∀ z : ℝ, 0 < deriv sigma z) (ha_c1 : ContDiff ℝ 1 a)
    (ha_per : Function.Periodic a 1) (ha_nc : ∃ y₁ y₂ : ℝ, a y₁ ≠ a y₂)
    {eps0 T C : ℝ} (heps0 : 0 < eps0)
    {th : ℝ → ℝ → MultiLayerParam Λ d → ℝ} {th' : ℝ → MultiLayerParam Λ d → ℝ}
    (hbd : ∀ eps ∈ Set.Ioo 0 eps0, ∀ t ∈ Set.Icc 0 T,
      ∀ p : MultiLayerParam Λ d, |th eps t p| ≤ C)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (pts_c : ι_c → ℝ) (pts_b : ι_b → ℝ) (lam : ℝ)
    (hdiff_th : ∀ eps ∈ Set.Ioo 0 eps0, ∀ p : MultiLayerParam Λ d,
      HasDerivAt (fun τ ↦ th eps τ p) (th' eps p) t)
    (hgrad : ∀ eps ∈ Set.Ioo 0 eps0, ∀ p : MultiLayerParam Λ d, th' eps p = -coordDeriv
      (darcyLoss (ellipticOp1D a eps) (mlRealize sigma hd0) f g pts_c pts_b lam) (th eps t) p)
    (α : ι_c) (hpts : pts_c α ≠ 0)
    (hsign : ∀ᶠ eps in 𝓝[>] 0, ∀ l : Fin Λ, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ (i : Fin (d l.succ)) (j : Fin (d l.castSucc)), 0 < s * mlWeight (th eps t) l i j)
    (hdom : ∀ (l : Fin Λ) (i : Fin (d l.succ)) (j : Fin (d l.castSucc)),
      Tendsto (fun eps ↦ |mlWeight (th eps t) l i j| / eps ^ (1 / (Λ : ℝ))) (𝓝[>] 0) atTop) :
    (∀ eps ∈ Set.Ioo 0 eps0, HasDerivAt (fun τ ↦ residualVec
        (fun w i ↦ ellipticOp1D a eps (mlRealize sigma hd0 w) (pts_c i))
        (fun w j ↦ mlRealize sigma hd0 w (pts_b j))
        (fun i ↦ f (pts_c i)) (fun j ↦ g (pts_b j)) (th eps τ))
      (-(ntkMatrix (Fintype.card ι_c : ℝ) (Fintype.card ι_b : ℝ) lam
          (fun w i ↦ ellipticOp1D a eps (mlRealize sigma hd0 w) (pts_c i))
          (fun w j ↦ mlRealize sigma hd0 w (pts_b j)) (th eps t) *ᵥ
        residualVec (fun w i ↦ ellipticOp1D a eps (mlRealize sigma hd0 w) (pts_c i))
          (fun w j ↦ mlRealize sigma hd0 w (pts_b j))
          (fun i ↦ f (pts_c i)) (fun j ↦ g (pts_b j)) (th eps t))) t) ∧
    (∃ epsSeq : ℕ → ℝ, StrictAnti epsSeq ∧ Tendsto epsSeq atTop (𝓝[>] 0) ∧
      Tendsto (fun k ↦ ‖ntkMatrix (Fintype.card ι_c : ℝ) (Fintype.card ι_b : ℝ) lam
        (fun w i ↦ ellipticOp1D a (epsSeq k) (mlRealize sigma hd0 w) (pts_c i))
        (fun w j ↦ mlRealize sigma hd0 w (pts_b j)) (th (epsSeq k) t)‖) atTop atTop) :=
  ⟨fun eps heps ↦ ntk_residual_evolution (hdiff_th eps heps) (hgrad eps heps)
      (fun _ ↦ differentiable_ellipticOp1D_mlRealize_param hd0 hsigma
        (ha_c1.differentiable one_ne_zero _) (th eps t))
      (fun j ↦ differentiable_mlRealize_param hd0 (hsigma.differentiable (by norm_num))
        (pts_b j) (th eps t)),
    ml_ntk_blowup_consistent_sign hΛ hd_pos hd0 (hsigma.of_le (by norm_num)) hsigma_pos ha_c1
      ha_per ha_nc heps0 hbd ht pts_c pts_b lam α hpts hsign hdom⟩

end BlowupTheorems

end Papers.arxiv_2212_13531
