module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Zougheib, Toufic El Arwadi, Mohammad
   El-Hindi, "Energy decay analysis for Porous elastic system with microtemperature : A second
   spectrum approach", arXiv:2205.04337, https://arxiv.org/abs/2205.04337. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_04337.NumericalApproximation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Regular Exact Solutions, Truncation Bounds, and Conforming Variational Error Identities

First half of Section 5 (`main.tex:632-810, 886-931`) of `arXiv:2205.04337v1` under standard Lean
axioms: backward-Euler truncation bounds, regular exact continuous solution bundle
`IsRegularExactSolution`, compatible initial acceleration `discreteEq1Accel` (`zCompatZero`),
projected error tuple `projectedErrorState`, and conforming Steps 1–4 error identities
(`(3.1)–(3.10)`) free of formal `ê_{xx}^n` manipulation.

## Main declarations

- `Papers.«arxiv-2205.04337».supNormOn`, `HasTimeDerivOn`, `norm_backwardDiff_le`,
  `norm_sub_backwardDiff_le`, `norm_backwardDiff_truncation_le`, `norm_backwardDiff_second_le`.
- `Papers.«arxiv-2205.04337».IsRegularExactSolution`, `IsRegularExactSolution.laplacian_φ_h1Lift`,
  `IsRegularExactSolution.weakEq1_deriv`, `IsRegularExactSolution.weakEq2_deriv`,
  `IsRegularExactSolution.weakEq3_deriv`.
- `Papers.«arxiv-2205.04337».discreteEq1Accel`, `zCompatZero`, `norm_zCompatZero_sub_ritzProjL_le`,
  `ritzInitialState`, `effectiveAccel`, `projectedErrorState`, `porosityRateError`,
  `ritzTruncError`.
- `Papers.«arxiv-2205.04337».linearErrorLHS`, `linearErrorLHS_eq_energy_diff`,
  `stationary_error_eq1`, `stationary_error_eq2`, `step_error_eq3`, `error_step2_jTerm_eq`,
  `error_steps1234_identity`.

## Formalization notes

- Step 2 (`main.tex:682-724`, `arXiv:2205.04337v1`) writes `q̂_x^n = (ρ/b)σ²ê^n - (μ/b)ê_{xx}^n`
  on `P₁` elements `ê^n ∈ S_h^0` (lacking `L²` second derivatives) and uses step-`0` discrete
  Eq. 1 at `n = 1`; resolved variationally via `discreteEq1Accel` and Ritz Galerkin orthogonality.
-/

public section
noncomputable section
namespace Papers.arxiv_2205_04337
open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace Interval
attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup
attribute [local instance] TauCeti.W1p0.instInnerProductSpace
private local instance instAddCommGroupFemSubspace (P : PorousCoefficients) {s : ℕ}
    (hs : 2 ≤ s) : AddCommGroup ↥(femSubspace P hs) := Submodule.addCommGroup (femSubspace P hs)
private local instance instModuleFemSubspace (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) :
    Module ℝ ↥(femSubspace P hs) := Submodule.module (femSubspace P hs)

/-! ### Supremum norm on `[0, T]`, Poincaré/elliptic bounds, and truncation lemmas -/

/-- Supremum norm `sup_{t ∈ [0, T]} ‖f t‖` of a normed-space trajectory on `[0, T]`. -/
@[expose] def supNormOn {E : Type*} [SeminormedAddCommGroup E] (T : ℝ) (f : ℝ → E) : ℝ :=
  sSup ((fun t ↦ ‖f t‖) '' Icc 0 T)
theorem supNormOn_def {E : Type*} [SeminormedAddCommGroup E] (T : ℝ) (f : ℝ → E) :
    supNormOn T f = sSup ((fun t ↦ ‖f t‖) '' Icc 0 T) := rfl
/-- Pointwise bound `‖f t‖ ≤ supNormOn T f` for a continuous function on `[0, T]`. -/
theorem norm_le_supNormOn {E : Type*} [SeminormedAddCommGroup E] {T : ℝ} {f : ℝ → E}
    (hf : ContinuousOn f (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) : ‖f t‖ ≤ supNormOn T f :=
  le_csSup (isCompact_Icc.image_of_continuousOn hf.norm).bddAbove ⟨t, ht, rfl⟩
/-- Nonnegativity `0 ≤ supNormOn T f` when `0 ≤ T` and `f` is continuous on `[0, T]`. -/
theorem supNormOn_nonneg {E : Type*} [SeminormedAddCommGroup E] {T : ℝ} (hT : 0 ≤ T) {f : ℝ → E}
    (hf : ContinuousOn f (Icc 0 T)) : 0 ≤ supNormOn T f :=
  (norm_nonneg (f 0)).trans (norm_le_supNormOn hf ⟨le_rfl, hT⟩)
/-- Pointwise time differentiability `∀ t ∈ Icc 0 T, HasDerivWithinAt f (f' t) (Icc 0 T) t`. -/
@[expose] def HasTimeDerivOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (f f' : ℝ → E) : Prop := ∀ t ∈ Icc 0 T, HasDerivWithinAt f (f' t) (Icc 0 T) t
theorem hasTimeDerivOn_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℝ)
    (f f' : ℝ → E) : HasTimeDerivOn T f f' ↔ ∀ t ∈ Icc 0 T, HasDerivWithinAt f (f' t) (Icc 0 T) t :=
  Iff.rfl
/-- Unsquared Poincaré bound `‖v‖_{L²} ≤ l * ‖v_x‖_{L²}` for `v ∈ BeamH10 P.l`. -/
theorem norm_h10Val_le_mul_grad (P : PorousCoefficients) (v : BeamH10 P.l) :
    ‖h10ValL P.l v‖ ≤ P.l * ‖h10GradL P.l v‖ := by
  have hp := norm_h10Val_sq_le_poincareConst P.l_pos v; rw [poincareConst_def, ← mul_pow] at hp
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg P.l_pos.le (norm_nonneg _))).mp hp
/-- Elliptic gradient bound `‖U_x‖_{L²} ≤ l * ‖U_{xx}‖_{L²}` for `U ∈ BeamH20 P.l`. -/
theorem norm_h20GradL_le_mul_laplacian (P : PorousCoefficients) (U : BeamH20 P.l) :
    ‖h20GradL P.l U‖ ≤ P.l * ‖h20LaplacianL P.l U‖ := by
  rcases eq_or_lt_of_le (norm_nonneg (h20GradL P.l U)) with h0 | hpos
  · rw [← h0]; exact mul_nonneg P.l_pos.le (norm_nonneg _)
  · have hibp := inner_h20Laplacian_h10Val_eq_neg P.l_pos U (h20ToH10L P.l U)
    rw [← h20GradL_apply, real_inner_self_eq_norm_sq] at hibp
    have hcs := real_inner_le_norm (-h20LaplacianL P.l U) (h10ValL P.l (h20ToH10L P.l U))
    rw [inner_neg_left, hibp, neg_neg, norm_neg] at hcs
    have hp := norm_h10Val_le_mul_grad P (h20ToH10L P.l U); rw [← h20GradL_apply] at hp
    exact le_of_mul_le_mul_right (by nlinarith [norm_nonneg (h20LaplacianL P.l U)]) hpos
/-- Elliptic `L²` bound `‖U‖_{L²} ≤ l² * ‖U_{xx}‖_{L²}` for `U ∈ BeamH20 P.l`. -/
theorem norm_h20ValL_le_sq_mul_laplacian (P : PorousCoefficients) (U : BeamH20 P.l) :
    ‖h20ValL P.l U‖ ≤ P.l ^ 2 * ‖h20LaplacianL P.l U‖ := by
  have h1 := norm_h10Val_le_mul_grad P (h20ToH10L P.l U)
  rw [← h20ValL_apply, ← h20GradL_apply] at h1
  nlinarith [norm_h20GradL_le_mul_laplacian P U, P.l_pos]
/-- Mesh step bound `meshStep P s ≤ P.l` for `1 ≤ s`. -/
theorem meshStep_le_length (P : PorousCoefficients) {s : ℕ} (hs : 1 ≤ s) : meshStep P s ≤ P.l := by
  rw [meshStep_eq]; exact div_le_self P.l_pos.le (Nat.one_le_cast.mpr hs)
private lemma norm_inv_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Δt r : ℝ} (hΔt : 0 < Δt) {x : E} (h : ‖x‖ ≤ r * Δt) : ‖Δt⁻¹ • x‖ ≤ r := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hΔt.le)]
  exact (inv_mul_le_iff₀ hΔt).mpr (by linarith)
/-- Mean-value bound `‖backwardDiff Δt (f b) (f a)‖ ≤ M` when `b - a = Δt > 0` on `[0, T]`. -/
theorem norm_backwardDiff_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T Δt a b M : ℝ} (hΔt : 0 < Δt) (hab : b - a = Δt) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    {f f' : ℝ → E} (hf : HasTimeDerivOn T f f') (hM : ∀ t ∈ Icc 0 T, ‖f' t‖ ≤ M) :
    ‖backwardDiff Δt (f b) (f a)‖ ≤ M := by
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf hM (convex_Icc 0 T) ha hb
  rw [hab, Real.norm_of_nonneg hΔt.le] at hm; exact norm_inv_smul_le hΔt hm
/-- First-order backward-Euler truncation bound `‖f' b - backwardDiff Δt (f b) (f a)‖ ≤ M Δt`. -/
theorem norm_sub_backwardDiff_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T Δt a b M : ℝ} (hΔt : 0 < Δt) (hab : b - a = Δt) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    {f f' f'' : ℝ → E} (hf : HasTimeDerivOn T f f') (hf' : HasTimeDerivOn T f' f'')
    (hM : ∀ t ∈ Icc 0 T, ‖f'' t‖ ≤ M) : ‖f' b - backwardDiff Δt (f b) (f a)‖ ≤ M * Δt := by
  have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha.1 hb.2; let g : ℝ → E := fun s ↦ s • f' b - f s
  have hg : ∀ s ∈ Icc a b, HasDerivWithinAt g (f' b - f' s) (Icc a b) s := fun s hs ↦ by
    simpa only [id_eq, one_smul] using
      ((hasDerivWithinAt_id s (Icc a b)).smul_const (f' b)).fun_sub ((hf s (hsub hs)).mono hsub)
  have hfd : ∀ s ∈ Icc a b, ‖f' b - f' s‖ ≤ M * Δt := fun s hs ↦ by
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf' hM (convex_Icc 0 T)
      (hsub hs) hb
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hs.2)] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left (by linarith [hs.1])
      ((norm_nonneg _).trans (hM b hb)))
  have hgm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg hfd
    (convex_Icc a b) (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
  have hgb : g b - g a = Δt • f' b - (f b - f a) := by dsimp only [g]; rw [← hab, sub_smul]; abel
  have hident : f' b - backwardDiff Δt (f b) (f a) = Δt⁻¹ • (g b - g a) := by
    rw [hgb, smul_sub, smul_smul, inv_mul_cancel₀ hΔt.ne', one_smul, backwardDiff_def]
  rw [hab, Real.norm_of_nonneg hΔt.le] at hgm; rw [hident]
  exact norm_inv_smul_le hΔt (by linarith)
/-- **Difference of consecutive backward-Euler truncation errors**: bounded by `M * Δt`. -/
theorem norm_backwardDiff_truncation_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T Δt a b c M : ℝ} (hΔt : 0 < Δt) (hab : b - a = Δt) (hbc : c - b = Δt)
    (ha : a ∈ Icc 0 T) (hc : c ∈ Icc 0 T) {f f' f'' f''' : ℝ → E}
    (hf : HasTimeDerivOn T f f') (hf' : HasTimeDerivOn T f' f'') (hf'' : HasTimeDerivOn T f'' f''')
    (hM : ∀ t ∈ Icc 0 T, ‖f''' t‖ ≤ M) :
    ‖backwardDiff Δt (f' c - backwardDiff Δt (f c) (f b))
        (f' b - backwardDiff Δt (f b) (f a))‖ ≤ M * Δt := by
  have hb0 : 0 ≤ b := by linarith [ha.1]
  let Φ : ℝ → E := fun r ↦ f' r - backwardDiff Δt (f r) (f (r - Δt))
  have hmap : MapsTo (fun s ↦ s - Δt) (Icc b c) (Icc 0 T) := fun s hs ↦
    ⟨by linarith [ha.1, hs.1], by linarith [hs.2, hc.2]⟩
  have hΦ_d : ∀ r ∈ Icc b c,
      HasDerivWithinAt Φ (f'' r - backwardDiff Δt (f' r) (f' (r - Δt))) (Icc b c) r := fun r hr ↦ by
    have hrT : r ∈ Icc 0 T := ⟨hb0.trans hr.1, hr.2.trans hc.2⟩
    have hds : HasDerivWithinAt (fun s ↦ f (s - Δt)) (f' (r - Δt)) (Icc b c) r := by
      simpa only [Function.comp_def, one_smul, id_eq] using HasDerivWithinAt.scomp r
        (hf (r - Δt) (hmap hr)) ((hasDerivWithinAt_id r (Icc b c)).sub_const Δt) hmap
    exact ((hf' r hrT).mono (Icc_subset_Icc hb0 hc.2)).fun_sub
      ((((hf r hrT).mono (Icc_subset_Icc hb0 hc.2)).fun_sub hds).const_smul Δt⁻¹)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hΦ_d
    (fun r hr ↦ norm_sub_backwardDiff_le hΔt (by ring) (hmap hr) ⟨hb0.trans hr.1, hr.2.trans hc.2⟩
      hf' hf'' hM)
    (convex_Icc b c) (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
  dsimp only [Φ] at hmvt
  rw [show c - Δt = b by linarith, show b - Δt = a by linarith, hbc,
    Real.norm_of_nonneg hΔt.le] at hmvt
  exact norm_inv_smul_le hΔt (by linarith)
/-- **Second backward-Euler difference bound**: `‖σ (σ f^n)‖ ≤ M` when `‖f''‖ ≤ M` on `[0, T]`. -/
theorem norm_backwardDiff_second_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T Δt a b c M : ℝ} (hΔt : 0 < Δt) (hab : b - a = Δt) (hbc : c - b = Δt)
    (ha : a ∈ Icc 0 T) (hc : c ∈ Icc 0 T) {f f' f'' : ℝ → E}
    (hf : HasTimeDerivOn T f f') (hf' : HasTimeDerivOn T f' f'')
    (hM : ∀ t ∈ Icc 0 T, ‖f'' t‖ ≤ M) :
    ‖backwardDiff Δt (backwardDiff Δt (f c) (f b)) (backwardDiff Δt (f b) (f a))‖ ≤ M := by
  have hcT : ∀ s ∈ Icc a b, s ∈ Icc 0 T :=
    fun s hs ↦ ⟨ha.1.trans hs.1, hs.2.trans (by linarith [hc.2])⟩
  have hΔT : ∀ s ∈ Icc a b, s + Δt ∈ Icc 0 T := fun s hs ↦
    ⟨by linarith [ha.1, hs.1], by linarith [hs.2, hbc, hab, hc.2]⟩
  let F : ℝ → E := fun s ↦ backwardDiff Δt (f (s + Δt)) (f s)
  have hF_d : ∀ s ∈ Icc a b,
      HasDerivWithinAt F (backwardDiff Δt (f' (s + Δt)) (f' s)) (Icc a b) s := fun s hs ↦ by
    have hd1 : HasDerivWithinAt (fun r ↦ f (r + Δt)) (f' (s + Δt)) (Icc a b) s := by
      simpa only [Function.comp_def, one_smul, id_eq] using HasDerivWithinAt.scomp s
        (hf (s + Δt) (hΔT s hs)) ((hasDerivWithinAt_id s (Icc a b)).add_const Δt) hΔT
    exact (hd1.fun_sub ((hf s (hcT s hs)).mono fun r hr ↦ hcT r hr)).const_smul Δt⁻¹
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hF_d
    (fun s hs ↦ norm_backwardDiff_le hΔt (by ring) (hcT s hs) (hΔT s hs) hf' hM)
    (convex_Icc a b) (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
  dsimp only [F] at hmvt
  rw [show b + Δt = c by linarith, show a + Δt = b by linarith, hab,
    Real.norm_of_nonneg hΔt.le] at hmvt
  exact norm_inv_smul_le hΔt hmvt

/-! ### Regular exact continuous solution bundle on `[0, T]` (`main.tex:635-637`) -/

/-- Regular continuous variational solution of `(1.1)–(1.4)` on `[0, T]` matching Theorem 4. -/
structure IsRegularExactSolution (P : PorousCoefficients) (T : ℝ)
    (u u_t u_tt u_ttt : ℝ → BeamH20 P.l) (u_tttt : ℝ → BeamH10 P.l)
    (φ φ_t φ_tt : ℝ → BeamH20 P.l) (φ_ttt : ℝ → BeamH10 P.l)
    (w w_t : ℝ → BeamH20 P.l) (w_tt w_ttt : ℝ → BeamH10 P.l) : Prop where
  continuousOn_u : ContinuousOn u (Icc 0 T)
  continuousOn_ut : ContinuousOn u_t (Icc 0 T)
  continuousOn_utt : ContinuousOn u_tt (Icc 0 T)
  continuousOn_uttt : ContinuousOn u_ttt (Icc 0 T)
  continuousOn_utttt : ContinuousOn u_tttt (Icc 0 T)
  continuousOn_φ : ContinuousOn φ (Icc 0 T)
  continuousOn_φt : ContinuousOn φ_t (Icc 0 T)
  continuousOn_φtt : ContinuousOn φ_tt (Icc 0 T)
  continuousOn_φttt : ContinuousOn φ_ttt (Icc 0 T)
  continuousOn_w : ContinuousOn w (Icc 0 T)
  continuousOn_wt : ContinuousOn w_t (Icc 0 T)
  continuousOn_wtt : ContinuousOn w_tt (Icc 0 T)
  continuousOn_wttt : ContinuousOn w_ttt (Icc 0 T)
  hasDeriv_u : HasTimeDerivOn T (fun s ↦ h20ToH10L P.l (u s)) (fun t ↦ h20ToH10L P.l (u_t t))
  hasDeriv_ut : HasTimeDerivOn T (fun s ↦ h20ToH10L P.l (u_t s)) (fun t ↦ h20ToH10L P.l (u_tt t))
  hasDeriv_utt : HasTimeDerivOn T (fun s ↦ h20ToH10L P.l (u_tt s)) (fun t ↦ h20ToH10L P.l (u_ttt t))
  hasDeriv_uttt : HasTimeDerivOn T (fun s ↦ h20ToH10L P.l (u_ttt s)) u_tttt
  hasDeriv_φ : HasTimeDerivOn T (fun s ↦ h20ToH10L P.l (φ s)) (fun t ↦ h20ToH10L P.l (φ_t t))
  hasDeriv_φt : HasTimeDerivOn T (fun s ↦ h20ToH10L P.l (φ_t s)) (fun t ↦ h20ToH10L P.l (φ_tt t))
  hasDeriv_φtt : HasTimeDerivOn T (fun s ↦ h20ToH10L P.l (φ_tt s)) φ_ttt
  hasDeriv_w : HasTimeDerivOn T (fun s ↦ h20ToH10L P.l (w s)) (fun t ↦ h20ToH10L P.l (w_t t))
  hasDeriv_wt : HasTimeDerivOn T (fun s ↦ h20ToH10L P.l (w_t s)) w_tt
  hasDeriv_wtt : HasTimeDerivOn T w_tt w_ttt
  eq1 : ∀ t ∈ Icc 0 T, WeakEq1 P (h20ToH10L P.l (u t)) (h20ValL P.l (u_tt t)) (h20ToH10L P.l (φ t))
  eq2 : ∀ t ∈ Icc 0 T, WeakEq2 P (h20ToH10L P.l (u t)) (h20ValL P.l (u_tt t))
    (h20ToH10L P.l (φ t)) (h20ToH10L P.l (w t))
  eq3 : ∀ t ∈ Icc 0 T, WeakEq3 P (h20ValL P.l (w_t t)) (h20ToH10L P.l (w t))
    (h20ToH10L P.l (φ_t t))

/-- Zero equilibrium inhabits `IsRegularExactSolution` on `[0, T]`. -/
theorem isRegularExactSolution_zero (P : PorousCoefficients) (T : ℝ) :
    IsRegularExactSolution P T 0 0 0 0 (fun _ ↦ 0) 0 0 0 (fun _ ↦ 0) 0 0 (fun _ ↦ 0) (fun _ ↦ 0) :=
  have hc2 : ContinuousOn (0 : ℝ → BeamH20 P.l) (Icc 0 T) := continuousOn_const
  have hc1 : ContinuousOn (fun _ : ℝ ↦ (0 : BeamH10 P.l)) (Icc 0 T) := continuousOn_const
  have hd : HasTimeDerivOn T (fun _ : ℝ ↦ h20ToH10L P.l 0) (fun _ ↦ h20ToH10L P.l 0) :=
    fun _ _ ↦ by simpa using hasDerivWithinAt_const _ (Icc 0 T) (0 : BeamH10 P.l)
  have hd0 : HasTimeDerivOn T (fun _ : ℝ ↦ h20ToH10L P.l 0) (fun _ ↦ 0) :=
    fun _ _ ↦ by simpa using hasDerivWithinAt_const _ (Icc 0 T) (0 : BeamH10 P.l)
  ⟨hc2, hc2, hc2, hc2, hc1, hc2, hc2, hc2, hc1, hc2, hc2, hc1, hc1,
   hd, hd, hd, hd0, hd, hd, hd0, hd, hd0, fun _ _ ↦ hasDerivWithinAt_const _ (Icc 0 T) 0,
   fun _ _ _ ↦ by simp [map_zero], fun _ _ _ ↦ by simp [map_zero], fun _ _ _ ↦ by simp [map_zero]⟩
private lemma eq_zero_of_forall_inner_h10Val {l : ℝ} {f : BeamL2 l}
    (hf : ∀ v : BeamH10 l, ⟪f, h10ValL l v⟫_ℝ = 0) : f = 0 :=
  inner_self_eq_zero.mp ((denseRange_h10ValL l).induction_on (p := fun y ↦ ⟪f, y⟫_ℝ = 0) f
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const) hf)
/-- Strong `L²(0, l)` second-equation identity `δ φ_{xx} = -J u_{ttx} + b u_x + ξ φ + d w_x`. -/
theorem h20LaplacianL_φ_eq_of_weakEq2 (P : PorousCoefficients) (u u_tt φ w : BeamH20 P.l)
    (heq2 : WeakEq2 P (h20ToH10L P.l u) (h20ValL P.l u_tt) (h20ToH10L P.l φ) (h20ToH10L P.l w)) :
    h20LaplacianL P.l φ = P.δ⁻¹ • (-P.J • h20GradL P.l u_tt + P.b • h20GradL P.l u +
      P.ξ • h20ValL P.l φ + P.d • h20GradL P.l w) := by
  have hzero : P.δ • h20LaplacianL P.l φ - (-P.J • h20GradL P.l u_tt + P.b • h20GradL P.l u +
      P.ξ • h20ValL P.l φ + P.d • h20GradL P.l w) = 0 := by
    refine eq_zero_of_forall_inner_h10Val fun v ↦ ?_
    have hv := heq2 v; have hlap := inner_h20Laplacian_h10Val_eq_neg P.l_pos φ v
    have hibp : ⟪h20ValL P.l u_tt, h10GradL P.l v⟫_ℝ = -⟪h20GradL P.l u_tt, h10ValL P.l v⟫_ℝ := by
      rw [h20ValL_apply, h20GradL_apply]; exact inner_h10Val_h10Grad_eq_neg P.l_pos _ v
    simp only [inner_sub_left, inner_add_left, inner_smul_left, conj_trivial]
    rw [hlap, h20GradL_apply, h20GradL_apply, h20GradL_apply, h20GradL_apply, h20ValL_apply]
    rw [hibp, h20GradL_apply] at hv; linarith
  rw [← sub_eq_zero.mp hzero, smul_smul, inv_mul_cancel₀ P.δ_pos.ne', one_smul]
/-- **Automatic `H³(0, l)` spatial regularity of `φ(t)`** along `IsRegularExactSolution`. -/
theorem IsRegularExactSolution.laplacian_φ_h1Lift {P : PorousCoefficients} {T : ℝ}
    {u u_t u_tt u_ttt : ℝ → BeamH20 P.l} {u_tttt : ℝ → BeamH10 P.l}
    {φ φ_t φ_tt : ℝ → BeamH20 P.l} {φ_ttt : ℝ → BeamH10 P.l}
    {w w_t : ℝ → BeamH20 P.l} {w_tt w_ttt : ℝ → BeamH10 P.l}
    (hsol : IsRegularExactSolution P T u u_t u_tt u_ttt u_tttt φ φ_t φ_tt φ_ttt w w_t w_tt w_ttt)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let Φ₂ : BeamH1 P.l := P.δ⁻¹ • (-P.J • h20DerivH1L P.l (u_tt t) +
      P.b • h20DerivH1L P.l (u t) + P.ξ • (h20ToH10L P.l (φ t) : BeamH1 P.l) +
      P.d • h20DerivH1L P.l (w t))
    TauCeti.W1p.value Φ₂ = h20LaplacianL P.l (φ t) := by
  intro Φ₂
  have hval : TauCeti.W1p.value Φ₂ = P.δ⁻¹ • (-P.J • h20GradL P.l (u_tt t) +
      P.b • h20GradL P.l (u t) + P.ξ • h20ValL P.l (φ t) + P.d • h20GradL P.l (w t)) := by
    rw [← TauCeti.W1p.valueL_apply]; simp only [Φ₂, map_smul, map_add, TauCeti.W1p.valueL_apply]
    rw [value_h20DerivH1L, value_h20DerivH1L, value_h20DerivH1L, h20ValL_apply, h10ValL_apply]
  exact hval.trans (h20LaplacianL_φ_eq_of_weakEq2 P (u t) (u_tt t) (φ t) (w t) (hsol.eq2 t ht)).symm
private lemma hasDerivWithin_inner_clm {l T : ℝ} {f f' : ℝ → BeamH10 l}
    (hf : HasTimeDerivOn T f f') (L : BeamH10 l →L[ℝ] BeamL2 l) (y : BeamL2 l)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s ↦ ⟪L (f s), y⟫_ℝ) ⟪L (f' t), y⟫_ℝ (Icc 0 T) t := by
  convert ((innerSL ℝ y).comp L).hasFDerivAt.comp_hasDerivWithinAt t (hf t ht) using 1
  · ext s; exact real_inner_comm _ _
  · exact real_inner_comm _ _

private lemma deriv_inner_zero {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T)
    (g : ℝ → ℝ) (dg : ℝ) (hg0 : ∀ s ∈ Icc 0 T, g s = 0)
    (hd : HasDerivWithinAt g dg (Icc 0 T) t) : dg = 0 :=
  (uniqueDiffOn_Icc hT t ht).eq_deriv _
    (hd.congr (fun s hs ↦ (hg0 s hs).symm) (hg0 t ht).symm)
    (hasDerivWithinAt_const t (Icc 0 T) (0 : ℝ))

/-- Time-differentiated first weak equation along `IsRegularExactSolution` (`0 < T`). -/
theorem IsRegularExactSolution.weakEq1_deriv {P : PorousCoefficients} {T : ℝ} (hT : 0 < T)
    {u u_t u_tt u_ttt : ℝ → BeamH20 P.l} {u_tttt : ℝ → BeamH10 P.l}
    {φ φ_t φ_tt : ℝ → BeamH20 P.l} {φ_ttt : ℝ → BeamH10 P.l}
    {w w_t : ℝ → BeamH20 P.l} {w_tt w_ttt : ℝ → BeamH10 P.l}
    (hsol : IsRegularExactSolution P T u u_t u_tt u_ttt u_tttt φ φ_t φ_tt φ_ttt w w_t w_tt w_ttt)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    WeakEq1 P (h20ToH10L P.l (u_t t)) (h20ValL P.l (u_ttt t)) (h20ToH10L P.l (φ_t t)) := by
  intro u_bar
  have hd := (((hasDerivWithin_inner_clm hsol.hasDeriv_utt (h10ValL P.l) (h10ValL P.l u_bar)
    ht).const_mul P.ρ).add
    ((hasDerivWithin_inner_clm hsol.hasDeriv_u (h10GradL P.l) (h10GradL P.l u_bar)
    ht).const_mul P.μ)).add
    ((hasDerivWithin_inner_clm hsol.hasDeriv_φ (h10ValL P.l) (h10GradL P.l u_bar) ht).const_mul P.b)
  have h0 := deriv_inner_zero hT ht _ _ (fun s hs ↦ by
    have h := hsol.eq1 s hs u_bar; simp only [Pi.add_apply]; rw [h20ValL_apply] at h; exact h) hd
  change P.ρ * ⟪h20ValL P.l (u_ttt t), h10ValL P.l u_bar⟫_ℝ +
    P.μ * ⟪h10GradL P.l (h20ToH10L P.l (u_t t)), h10GradL P.l u_bar⟫_ℝ +
    P.b * ⟪h10ValL P.l (h20ToH10L P.l (φ_t t)), h10GradL P.l u_bar⟫_ℝ = 0
  rw [h20ValL_apply]; exact h0

/-- Time-differentiated second weak equation along `IsRegularExactSolution` (`0 < T`). -/
theorem IsRegularExactSolution.weakEq2_deriv {P : PorousCoefficients} {T : ℝ} (hT : 0 < T)
    {u u_t u_tt u_ttt : ℝ → BeamH20 P.l} {u_tttt : ℝ → BeamH10 P.l}
    {φ φ_t φ_tt : ℝ → BeamH20 P.l} {φ_ttt : ℝ → BeamH10 P.l}
    {w w_t : ℝ → BeamH20 P.l} {w_tt w_ttt : ℝ → BeamH10 P.l}
    (hsol : IsRegularExactSolution P T u u_t u_tt u_ttt u_tttt φ φ_t φ_tt φ_ttt w w_t w_tt w_ttt)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    WeakEq2 P (h20ToH10L P.l (u_t t)) (h20ValL P.l (u_ttt t)) (h20ToH10L P.l (φ_t t))
      (h20ToH10L P.l (w_t t)) := by
  intro φ_bar
  have hd := (((((hasDerivWithin_inner_clm hsol.hasDeriv_utt (h10ValL P.l) (h10GradL P.l φ_bar)
    ht).const_mul P.J).add
    ((hasDerivWithin_inner_clm hsol.hasDeriv_φ (h10GradL P.l) (h10GradL P.l φ_bar)
    ht).const_mul P.δ)).add
    ((hasDerivWithin_inner_clm hsol.hasDeriv_u (h10GradL P.l) (h10ValL P.l φ_bar)
    ht).const_mul P.b)).add
    ((hasDerivWithin_inner_clm hsol.hasDeriv_φ (h10ValL P.l) (h10ValL P.l φ_bar)
    ht).const_mul P.ξ)).add
    ((hasDerivWithin_inner_clm hsol.hasDeriv_w (h10GradL P.l) (h10ValL P.l φ_bar) ht).const_mul P.d)
  have h0 := deriv_inner_zero hT ht _ _ (fun s hs ↦ by
    have h := hsol.eq2 s hs φ_bar; simp only [Pi.add_apply]; rw [h20ValL_apply] at h; exact h) hd
  change P.J * ⟪h20ValL P.l (u_ttt t), h10GradL P.l φ_bar⟫_ℝ +
    P.δ * ⟪h10GradL P.l (h20ToH10L P.l (φ_t t)), h10GradL P.l φ_bar⟫_ℝ +
    P.b * ⟪h10GradL P.l (h20ToH10L P.l (u_t t)), h10ValL P.l φ_bar⟫_ℝ +
    P.ξ * ⟪h10ValL P.l (h20ToH10L P.l (φ_t t)), h10ValL P.l φ_bar⟫_ℝ +
    P.d * ⟪h10GradL P.l (h20ToH10L P.l (w_t t)), h10ValL P.l φ_bar⟫_ℝ = 0
  rw [h20ValL_apply]; exact h0

/-- Time-differentiated third weak equation along `IsRegularExactSolution` (`0 < T`). -/
theorem IsRegularExactSolution.weakEq3_deriv {P : PorousCoefficients} {T : ℝ} (hT : 0 < T)
    {u u_t u_tt u_ttt : ℝ → BeamH20 P.l} {u_tttt : ℝ → BeamH10 P.l}
    {φ φ_t φ_tt : ℝ → BeamH20 P.l} {φ_ttt : ℝ → BeamH10 P.l}
    {w w_t : ℝ → BeamH20 P.l} {w_tt w_ttt : ℝ → BeamH10 P.l}
    (hsol : IsRegularExactSolution P T u u_t u_tt u_ttt u_tttt φ φ_t φ_tt φ_ttt w w_t w_tt w_ttt)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    WeakEq3 P (h10ValL P.l (w_tt t)) (h20ToH10L P.l (w_t t)) (h20ToH10L P.l (φ_tt t)) := fun w_bar ↦
  deriv_inner_zero hT ht _ _ (fun s hs ↦ by
    have h := hsol.eq3 s hs w_bar; simp only [Pi.add_apply]; rw [h20ValL_apply] at h; exact h)
    (((((hasDerivWithin_inner_clm hsol.hasDeriv_wt (h10ValL P.l) (h10ValL P.l w_bar)
      ht).const_mul P.α).add
      ((hasDerivWithin_inner_clm hsol.hasDeriv_w (h10GradL P.l) (h10GradL P.l w_bar)
      ht).const_mul P.κ)).add
      ((hasDerivWithin_inner_clm hsol.hasDeriv_φt (h10GradL P.l) (h10ValL P.l w_bar)
      ht).const_mul P.d)).add
      ((hasDerivWithin_inner_clm hsol.hasDeriv_w (h10ValL P.l) (h10ValL P.l w_bar)
        ht).const_mul P.k))

/-! ### Compatible ghost acceleration, Ritz initialization, and projected error decomposition -/

private lemma eq_zero_on_femSubspace_iff (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (L : BeamH10 P.l →ₗ[ℝ] ℝ) :
    (∀ u ∈ femSubspace P hs, L u = 0) ↔ ∀ i : Fin (s - 1), L (hatBasisH10 P hs i) = 0 := by
  refine ⟨fun h i ↦ h _ (hatBasisH10_mem_femSubspace P hs i), fun h u hu ↦ ?_⟩
  rw [femSubspace_def] at hu
  exact Submodule.span_induction (by rintro _ ⟨i, rfl⟩; exact h i) (map_zero L)
    (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
    (fun c x _ hx ↦ by rw [map_smul, hx, smul_eq_mul, mul_zero]) hu
private lemma sum_femBasis_eq_iff (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (c d : Fin (s - 1) → ℝ) :
    ∑ i, c i • femBasis P hs i = ∑ i, d i • femBasis P hs i ↔ ∀ i, c i = d i := by
  refine ⟨fun h i ↦ sub_eq_zero.mp (Fintype.linearIndependent_iff.mp
      (femBasis P hs).linearIndependent (fun j ↦ c j - d j) ?_ i),
    fun h ↦ Finset.sum_congr rfl fun i _ ↦ by rw [h i]⟩
  simp_rw [sub_smul, Finset.sum_sub_distrib, h, sub_self]
private def massEndoFem (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) :
    ↥(femSubspace P hs) →ₗ[ℝ] ↥(femSubspace P hs) where
  toFun z := ∑ i : Fin (s - 1),
    (P.ρ * ⟪h10ValL P.l (z : BeamH10 P.l), h10ValL P.l (hatBasisH10 P hs i)⟫_ℝ) • femBasis P hs i
  map_add' _ _ := by
    simp only [Submodule.coe_add, map_add, inner_add_left, mul_add, add_smul,
      Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [SetLike.val_smul, map_smul, inner_smul_left, conj_trivial, RingHom.id_apply,
      Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (· • femBasis P hs i) (by ring)
private lemma existsUnique_discreteEq1Accel (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (u_h φ_h : ↥(femSubspace P hs)) :
    ∃! z_h : ↥(femSubspace P hs), IsDiscreteEq1Compatible P hs
      ((u_h : BeamH10 P.l), (z_h : BeamH10 P.l), (φ_h : BeamH10 P.l)) := by
  let eq1Lin (z : ↥(femSubspace P hs)) : BeamH10 P.l →ₗ[ℝ] ℝ :=
    { toFun y := P.ρ * ⟪h10ValL P.l (z : BeamH10 P.l), h10ValL P.l y⟫_ℝ +
        P.μ * ⟪h10GradL P.l (u_h : BeamH10 P.l), h10GradL P.l y⟫_ℝ +
        P.b * ⟪h10ValL P.l (φ_h : BeamH10 P.l), h10GradL P.l y⟫_ℝ
      map_add' _ _ := by simp only [map_add, inner_add_right]; ring
      map_smul' _ _ := by
        simp only [map_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul]; ring }
  have hinj : Function.Injective (massEndoFem P hs) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro z hz
    have hker := (sum_femBasis_eq_iff P hs _ _).mp
      (by simpa using LinearMap.mem_ker.mp hz : massEndoFem P hs z = ∑ i, (0 : ℝ) • femBasis P hs i)
    let Lz : BeamH10 P.l →ₗ[ℝ] ℝ :=
      { toFun y := P.ρ * ⟪h10ValL P.l (z : BeamH10 P.l), h10ValL P.l y⟫_ℝ
        map_add' _ _ := by simp only [map_add, inner_add_right]; ring
        map_smul' _ _ := by
          simp only [map_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul]; ring }
    have hself := (eq_zero_on_femSubspace_iff P hs Lz).mpr hker (z : BeamH10 P.l) z.2
    simp only [Lz, LinearMap.coe_mk, AddHom.coe_mk, real_inner_self_eq_norm_sq] at hself
    exact Subtype.ext (h10ValL_injective P.l ((norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hself).resolve_left P.ρ_pos.ne'))).trans (map_zero _).symm))
  let rhs : ↥(femSubspace P hs) := ∑ i : Fin (s - 1),
    (-P.μ * ⟪h10GradL P.l (u_h : BeamH10 P.l), h10GradL P.l (hatBasisH10 P hs i)⟫_ℝ -
      P.b * ⟪h10ValL P.l (φ_h : BeamH10 P.l), h10GradL P.l (hatBasisH10 P hs i)⟫_ℝ) •
      femBasis P hs i
  obtain ⟨z, hz⟩ := LinearMap.injective_iff_surjective.mp hinj rhs
  have hbasis (z' : ↥(femSubspace P hs)) : massEndoFem P hs z' = rhs ↔
      ∀ i : Fin (s - 1), eq1Lin z' (hatBasisH10 P hs i) = 0 := by
    change ∑ i, _ • femBasis P hs i = ∑ i, _ • femBasis P hs i ↔ _; rw [sum_femBasis_eq_iff]
    exact forall_congr' fun i ↦ ⟨fun hi ↦ by dsimp [eq1Lin]; linarith,
      fun hi ↦ by dsimp [eq1Lin] at hi; linarith⟩
  refine ⟨z, (eq_zero_on_femSubspace_iff P hs (eq1Lin z)).mpr ((hbasis z).mp hz), fun z' hz' ↦ ?_⟩
  exact hinj
    (((hbasis z').mpr ((eq_zero_on_femSubspace_iff P hs (eq1Lin z')).mp hz')).trans hz.symm)
/-- Unique acceleration in `femSubspace P hs` satisfying discrete Eq. 1 for `(u_h, φ_h)`. -/
def discreteEq1Accel (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (u_h φ_h : ↥(femSubspace P hs)) : ↥(femSubspace P hs) :=
  (existsUnique_discreteEq1Accel P hs u_h φ_h).choose
/-- `discreteEq1Accel P hs u_h φ_h` satisfies `IsDiscreteEq1Compatible`. -/
theorem isDiscreteEq1Compatible_discreteEq1Accel (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (u_h φ_h : ↥(femSubspace P hs)) : IsDiscreteEq1Compatible P hs
      ((u_h : BeamH10 P.l), (discreteEq1Accel P hs u_h φ_h : BeamH10 P.l), (φ_h : BeamH10 P.l)) :=
  (existsUnique_discreteEq1Accel P hs u_h φ_h).choose_spec.1
/-- Uniqueness of `discreteEq1Accel` on compatible triples. -/
theorem eq_discreteEq1Accel_of_compatible (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    {u_h z_h φ_h : ↥(femSubspace P hs)} (h : IsDiscreteEq1Compatible P hs
      ((u_h : BeamH10 P.l), (z_h : BeamH10 P.l), (φ_h : BeamH10 P.l))) :
    z_h = discreteEq1Accel P hs u_h φ_h :=
  (existsUnique_discreteEq1Accel P hs u_h φ_h).choose_spec.2 z_h h
/-- Compatible ghost initial acceleration associated with Ritz-projected `(u₀, φ₀)`. -/
@[expose] def zCompatZero (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (u₀ φ₀ : BeamH20 P.l) :
    ↥(femSubspace P hs) :=
  discreteEq1Accel P hs (ritzProjOntoL P hs (h20ToH10L P.l u₀))
    (ritzProjOntoL P hs (h20ToH10L P.l φ₀))
private lemma zCompatZero_algebra {ρ μ b h nz ip_put ip_u0 ip_pφ ip_u2 ip_φ0 i1 i2 nu nφ gu lφ : ℝ}
    (hρ : 0 < ρ) (hb : 0 < b) (hh : 0 ≤ h) (hnz : 0 ≤ nz) (hgu : 0 ≤ gu) (hlφ : 0 ≤ lφ)
    (hd : ρ * (nz ^ 2 + ip_put) + μ * ip_u0 + b * ip_pφ = 0)
    (hc : ρ * ip_u2 + μ * ip_u0 + b * ip_φ0 = 0) (hu_sub : i1 = ip_u2 - ip_put)
    (hφ_ibp : ip_φ0 - ip_pφ = -i2) (hcs1 : i1 ≤ nu * nz) (hcs2 : -i2 ≤ nφ * nz)
    (hb1 : nu ≤ h * gu) (hb2 : nφ ≤ h * lφ) : nz ≤ h * (gu + (b / ρ) * lφ) := by
  have hdiff : ρ * nz ^ 2 = ρ * i1 - b * i2 := by
    subst hu_sub; linear_combination hd - hc + b * hφ_ibp
  rcases eq_or_lt_of_le hnz with rfl | hpos
  · positivity
  · have hdiv := le_of_mul_le_mul_right (show (ρ * nz) * nz ≤ (ρ * nu + b * nφ) * nz by
      nlinarith [mul_le_mul_of_nonneg_left hcs1 hρ.le, mul_le_mul_of_nonneg_left hcs2 hb.le]) hpos
    refine le_of_mul_le_mul_left ?_ hρ
    calc ρ * nz ≤ ρ * (h * gu) + b * (h * lφ) := hdiv.trans (add_le_add
          (mul_le_mul_of_nonneg_left hb1 hρ.le) (mul_le_mul_of_nonneg_left hb2 hb.le))
      _ = ρ * (h * (gu + (b / ρ) * lφ)) := by field_simp [hρ.ne']
/-- **`O(h)` `L²` accuracy of `zCompatZero`** when `(u₀, u₂, φ₀)` satisfies `WeakEq1`. -/
theorem norm_zCompatZero_sub_ritzProjL_le (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    {u₀ u₂ φ₀ : BeamH20 P.l}
    (heq1 : WeakEq1 P (h20ToH10L P.l u₀) (h20ValL P.l u₂) (h20ToH10L P.l φ₀)) :
    ‖h10ValL P.l ((zCompatZero P hs u₀ φ₀ : BeamH10 P.l) - ritzProjL P hs (h20ToH10L P.l u₂))‖ ≤
      meshStep P s * (‖h20GradL P.l u₂‖ + (P.b / P.ρ) * ‖h20LaplacianL P.l φ₀‖) := by
  set z0 : BeamH10 P.l := (zCompatZero P hs u₀ φ₀ : BeamH10 P.l)
  set put : BeamH10 P.l := ritzProjL P hs (h20ToH10L P.l u₂)
  set ζ₀ : BeamH10 P.l := z0 - put
  have hζ_mem : ζ₀ ∈ femSubspace P hs :=
    Submodule.sub_mem _ (zCompatZero P hs u₀ φ₀).2 (ritzProjL_mem P hs _)
  have hd := isDiscreteEq1Compatible_discreteEq1Accel P hs
    (ritzProjOntoL P hs (h20ToH10L P.l u₀)) (ritzProjOntoL P hs (h20ToH10L P.l φ₀)) ζ₀ hζ_mem
  dsimp only at hd
  have hzc : ((discreteEq1Accel P hs (ritzProjOntoL P hs (h20ToH10L P.l u₀))
      (ritzProjOntoL P hs (h20ToH10L P.l φ₀)) : ↥(femSubspace P hs)) : BeamH10 P.l) =
      ζ₀ + put := (sub_add_cancel z0 put).symm
  rw [coe_ritzProjOntoL_apply, coe_ritzProjOntoL_apply, hzc, map_add, inner_add_left,
    real_inner_self_eq_norm_sq, inner_h10Grad_ritzProjL P hs _ hζ_mem] at hd
  have hc' := heq1 ζ₀; rw [h20ValL_apply] at hc'
  have hφ_ibp : ⟪h10ValL P.l (h20ToH10L P.l φ₀), h10GradL P.l ζ₀⟫_ℝ -
      ⟪h10ValL P.l (ritzProjL P hs (h20ToH10L P.l φ₀)), h10GradL P.l ζ₀⟫_ℝ =
      -⟪h10GradL P.l (h20ToH10L P.l φ₀ - ritzProjL P hs (h20ToH10L P.l φ₀)),
        h10ValL P.l ζ₀⟫_ℝ := by
    rw [← inner_sub_left, ← (h10ValL P.l).map_sub, inner_h10Val_h10Grad_eq_neg P.l_pos]
  have hcs2 : -⟪h10GradL P.l (h20ToH10L P.l φ₀ - ritzProjL P hs (h20ToH10L P.l φ₀)),
        h10ValL P.l ζ₀⟫_ℝ ≤
      ‖h10GradL P.l (h20ToH10L P.l φ₀ - ritzProjL P hs (h20ToH10L P.l φ₀))‖ *
        ‖h10ValL P.l ζ₀‖ := by
    simpa only [inner_neg_left, norm_neg] using real_inner_le_norm
      (-h10GradL P.l (h20ToH10L P.l φ₀ - ritzProjL P hs (h20ToH10L P.l φ₀))) (h10ValL P.l ζ₀)
  have hb1 := norm_h10Val_sub_ritzProjL_le P hs (h20ToH10L P.l u₂); rw [← h20GradL_apply] at hb1
  have hu_sub : ⟪h10ValL P.l (h20ToH10L P.l u₂ - put), h10ValL P.l ζ₀⟫_ℝ =
      ⟪h10ValL P.l (h20ToH10L P.l u₂), h10ValL P.l ζ₀⟫_ℝ -
        ⟪h10ValL P.l put, h10ValL P.l ζ₀⟫_ℝ := by rw [map_sub, inner_sub_left]
  exact zCompatZero_algebra P.ρ_pos P.b_pos (meshStep_nonneg P s) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) hd hc' hu_sub hφ_ibp (real_inner_le_norm _ _) hcs2 hb1
    (norm_h10Grad_h20_sub_ritzProjL_le P hs φ₀)
/-- Raw Ritz initial state `(P_h^0 u₀, P_h^0 u₁, P_h^0 u₂, P_h^0 φ₀, P_h^0 w₀)`. -/
@[expose] def ritzInitialState (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (u₀ u₁ u₂ φ₀ w₀ : BeamH20 P.l) : DiscreteState P hs :=
  (ritzProjOntoL P hs (h20ToH10L P.l u₀), ritzProjOntoL P hs (h20ToH10L P.l u₁),
   ritzProjOntoL P hs (h20ToH10L P.l u₂), ritzProjOntoL P hs (h20ToH10L P.l φ₀),
   ritzProjOntoL P hs (h20ToH10L P.l w₀))
theorem ritzInitialState_def (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (u₀ u₁ u₂ φ₀ w₀ : BeamH20 P.l) :
    ritzInitialState P hs u₀ u₁ u₂ φ₀ w₀ =
      (ritzProjOntoL P hs (h20ToH10L P.l u₀), ritzProjOntoL P hs (h20ToH10L P.l u₁),
       ritzProjOntoL P hs (h20ToH10L P.l u₂), ritzProjOntoL P hs (h20ToH10L P.l φ₀),
       ritzProjOntoL P hs (h20ToH10L P.l w₀)) := rfl
/-- Effective compatible discrete acceleration sequence (`discreteEq1Accel` at `n = 0`). -/
@[expose] def effectiveAccel (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (seq : ℕ → DiscreteState P hs) (n : ℕ) : ↥(femSubspace P hs) :=
  if n = 0 then discreteEq1Accel P hs (seq 0).1 (seq 0).2.2.2.1 else (seq n).2.2.1
theorem effectiveAccel_def (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (seq : ℕ → DiscreteState P hs) (n : ℕ) :
    effectiveAccel P hs seq n =
      if n = 0 then discreteEq1Accel P hs (seq 0).1 (seq 0).2.2.2.1 else (seq n).2.2.1 := rfl
/-- When `seq 0` is compatible, `effectiveAccel` equals `(seq n).2.2.1` for all `n`. -/
theorem effectiveAccel_eq_of_compatible (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    {seq : ℕ → DiscreteState P hs} (hcompat : IsDiscreteStateCompatible P hs (seq 0)) (n : ℕ) :
    effectiveAccel P hs seq n = (seq n).2.2.1 := by
  dsimp only [effectiveAccel]; split_ifs with hn
  · subst hn; exact (eq_discreteEq1Accel_of_compatible P hs hcompat).symm
  · rfl
/-- Along any `(NP)` trajectory `seq`, `effectiveAccel` is discrete-Eq.1 compatible for `n ≤ N`. -/
theorem isDiscreteEq1Compatible_effectiveAccel (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    {Δt : ℝ} {N : ℕ} {init : DiscreteState P hs} {seq : ℕ → DiscreteState P hs}
    (htraj : DiscreteTrajectoryNP P hs Δt N init seq) {n : ℕ} (hn : n ≤ N) :
    IsDiscreteEq1Compatible P hs
      (((seq n).1 : BeamH10 P.l), (effectiveAccel P hs seq n : BeamH10 P.l),
       ((seq n).2.2.2.1 : BeamH10 P.l)) := by
  dsimp only [effectiveAccel]; split_ifs with h0
  · subst h0; exact isDiscreteEq1Compatible_discreteEq1Accel P hs (seq 0).1 (seq 0).2.2.2.1
  · have hstep : IsDiscreteStepNP P hs Δt (seq (n - 1)) (seq n) := by
      have h := htraj.2 (n - 1) (by omega); rwa [Nat.sub_add_cancel (by omega)] at h
    exact hstep.isDiscreteStateCompatible
/-- Projected finite-element error tuple `(e^n, ê^n, ζ^n, q^n, R^n) ∈ (femSubspace P hs)^5`. -/
@[expose] def projectedErrorState (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (u u_t u_tt φ w : ℝ → BeamH10 P.l) (seq : ℕ → DiscreteState P hs) (n : ℕ) :
    DiscreteState P hs :=
  let tn := timeGrid Δt n
  ((seq n).1 - ritzProjOntoL P hs (u tn), (seq n).2.1 - ritzProjOntoL P hs (u_t tn),
   effectiveAccel P hs seq n - ritzProjOntoL P hs (u_tt tn),
   (seq n).2.2.2.1 - ritzProjOntoL P hs (φ tn), (seq n).2.2.2.2 - ritzProjOntoL P hs (w tn))
theorem projectedErrorState_def (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (u u_t u_tt φ w : ℝ → BeamH10 P.l) (seq : ℕ → DiscreteState P hs) (n : ℕ) :
    projectedErrorState P hs Δt u u_t u_tt φ w seq n =
      ((seq n).1 - ritzProjOntoL P hs (u (timeGrid Δt n)),
       (seq n).2.1 - ritzProjOntoL P hs (u_t (timeGrid Δt n)),
       effectiveAccel P hs seq n - ritzProjOntoL P hs (u_tt (timeGrid Δt n)),
       (seq n).2.2.2.1 - ritzProjOntoL P hs (φ (timeGrid Δt n)),
       (seq n).2.2.2.2 - ritzProjOntoL P hs (w (timeGrid Δt n))) := rfl
/-- Projected porosity-rate error `q̂^n = φ̂_h^n - P_h^0 φ_t(t_n) ∈ femSubspace P hs`. -/
@[expose] def porosityRateError (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (φ_t : ℝ → BeamH10 P.l) (seq : ℕ → DiscreteState P hs) (n : ℕ) : ↥(femSubspace P hs) :=
  backwardDiff Δt (seq n).2.2.2.1 (seq (n - 1)).2.2.2.1 - ritzProjOntoL P hs (φ_t (timeGrid Δt n))
theorem porosityRateError_def (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (φ_t : ℝ → BeamH10 P.l) (seq : ℕ → DiscreteState P hs) (n : ℕ) :
    porosityRateError P hs Δt φ_t seq n =
      backwardDiff Δt (seq n).2.2.2.1 (seq (n - 1)).2.2.2.1 -
        ritzProjOntoL P hs (φ_t (timeGrid Δt n)) := rfl
/-- Ritz-projected backward-Euler truncation error `P_h^0 (f'(t_n) - σ f^n) ∈ femSubspace P hs`. -/
@[expose] def ritzTruncError (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (f f' : ℝ → BeamH10 P.l) (n : ℕ) : ↥(femSubspace P hs) :=
  ritzProjOntoL P hs (f' (timeGrid Δt n) -
    backwardDiff Δt (f (timeGrid Δt n)) (f (timeGrid Δt (n - 1))))
theorem ritzTruncError_def (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (f f' : ℝ → BeamH10 P.l) (n : ℕ) :
    ritzTruncError P hs Δt f f' n =
      ritzProjOntoL P hs (f' (timeGrid Δt n) -
        backwardDiff Δt (f (timeGrid Δt n)) (f (timeGrid Δt (n - 1)))) := rfl

/-! ### Conforming Steps 1–4 variational error identities (`(3.1)–(3.10)`) -/

/-- `L²(0, l)` value residual of Eq. 1 (`ρ (u_{tt} - P_h^0 u_{tt})`). -/
@[expose] def eq1ValResidual (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (u_tt : ℝ → BeamH10 P.l) (t : ℝ) : BeamL2 P.l :=
  P.ρ • h10ValL P.l (u_tt t - ritzProjL P hs (u_tt t))
theorem eq1ValResidual_def (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (u_tt : ℝ → BeamH10 P.l) (t : ℝ) :
    eq1ValResidual P hs u_tt t = P.ρ • h10ValL P.l (u_tt t - ritzProjL P hs (u_tt t)) := rfl
/-- `L²(0, l)` gradient-paired residual of Eq. 1 (`b (φ - P_h^0 φ)`). -/
@[expose] def eq1GradResidual (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (φ : ℝ → BeamH10 P.l) (t : ℝ) : BeamL2 P.l :=
  P.b • h10ValL P.l (φ t - ritzProjL P hs (φ t))
theorem eq1GradResidual_def (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (φ : ℝ → BeamH10 P.l) (t : ℝ) :
    eq1GradResidual P hs φ t = P.b • h10ValL P.l (φ t - ritzProjL P hs (φ t)) := rfl
/-- Gradient-paired `L²(0, l)` residual of Eq. 2 (`J u_{tt} - b u - d w` error). -/
@[expose] def eq2GradResidual (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (u u_tt w : ℝ → BeamH10 P.l) (t : ℝ) : BeamL2 P.l :=
  P.J • h10ValL P.l (u_tt t - ritzProjL P hs (u_tt t)) -
    P.b • h10ValL P.l (u t - ritzProjL P hs (u t)) - P.d • h10ValL P.l (w t - ritzProjL P hs (w t))
theorem eq2GradResidual_def (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (u u_tt w : ℝ → BeamH10 P.l) (t : ℝ) :
    eq2GradResidual P hs u u_tt w t =
      P.J • h10ValL P.l (u_tt t - ritzProjL P hs (u_tt t)) -
        P.b • h10ValL P.l (u t - ritzProjL P hs (u t)) -
        P.d • h10ValL P.l (w t - ritzProjL P hs (w t)) := rfl
/-- Value-paired `L²(0, l)` residual of Eq. 2 (`ξ (φ - P_h^0 φ)`). -/
@[expose] def eq2ValResidual (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (φ : ℝ → BeamH10 P.l) (t : ℝ) : BeamL2 P.l :=
  P.ξ • h10ValL P.l (φ t - ritzProjL P hs (φ t))
theorem eq2ValResidual_def (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (φ : ℝ → BeamH10 P.l) (t : ℝ) :
    eq2ValResidual P hs φ t = P.ξ • h10ValL P.l (φ t - ritzProjL P hs (φ t)) := rfl
/-- Value-paired `L²(0, l)` residual of discrete Eq. 3 (`α(w_t - σ P_h^0 w) + k(w - P_h^0 w)`). -/
@[expose] def eq3ValResidual (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (w : ℝ → BeamH10 P.l) (w_t : ℝ → BeamL2 P.l) (n : ℕ) : BeamL2 P.l :=
  let tn := timeGrid Δt n; let tp := timeGrid Δt (n - 1)
  P.α • (w_t tn - h10ValL P.l (backwardDiff Δt (ritzProjL P hs (w tn)) (ritzProjL P hs (w tp)))) +
    P.k • h10ValL P.l (w tn - ritzProjL P hs (w tn))
theorem eq3ValResidual_def (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (w : ℝ → BeamH10 P.l) (w_t : ℝ → BeamL2 P.l) (n : ℕ) :
    eq3ValResidual P hs Δt w w_t n =
      P.α • (w_t (timeGrid Δt n) -
          h10ValL P.l (backwardDiff Δt (ritzProjL P hs (w (timeGrid Δt n)))
            (ritzProjL P hs (w (timeGrid Δt (n - 1)))))) +
        P.k • h10ValL P.l (w (timeGrid Δt n) - ritzProjL P hs (w (timeGrid Δt n))) := rfl
/-- Gradient-paired `L²(0, l)` residual of discrete Eq. 3 (`-d (φ_t - P_h^0 φ_t)`). -/
@[expose] def eq3GradResidual (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (φ_t : ℝ → BeamH10 P.l) (t : ℝ) : BeamL2 P.l :=
  (-P.d) • h10ValL P.l (φ_t t - ritzProjL P hs (φ_t t))
theorem eq3GradResidual_def (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (φ_t : ℝ → BeamH10 P.l) (t : ℝ) :
    eq3GradResidual P hs φ_t t = (-P.d) • h10ValL P.l (φ_t t - ritzProjL P hs (φ_t t)) := rfl
/-- Linear inner-product left-hand side of Steps 1–4 before polarization (`(3.5)–(3.10)`). -/
@[expose] def linearErrorLHS (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (prevErr currErr : DiscreteState P hs) : ℝ :=
  P.ρ * ⟪h10ValL P.l (backwardDiff Δt currErr.2.1 prevErr.2.1 : BeamH10 P.l),
      h10ValL P.l (currErr.2.1 : BeamH10 P.l)⟫_ℝ +
    (P.J * P.ρ / P.b) * ⟪h10ValL P.l (backwardDiff Δt currErr.2.2.1 prevErr.2.2.1 : BeamH10 P.l),
      h10ValL P.l (currErr.2.2.1 : BeamH10 P.l)⟫_ℝ +
    (P.J * P.μ / P.b) * ⟪h10GradL P.l (backwardDiff Δt currErr.2.1 prevErr.2.1 : BeamH10 P.l),
      h10GradL P.l (currErr.2.1 : BeamH10 P.l)⟫_ℝ +
    P.μ * ⟪h10GradL P.l (backwardDiff Δt currErr.1 prevErr.1 : BeamH10 P.l),
      h10GradL P.l (currErr.1 : BeamH10 P.l)⟫_ℝ +
    P.δ * ⟪h10GradL P.l (backwardDiff Δt currErr.2.2.2.1 prevErr.2.2.2.1 : BeamH10 P.l),
      h10GradL P.l (currErr.2.2.2.1 : BeamH10 P.l)⟫_ℝ +
    P.ξ * ⟪h10ValL P.l (backwardDiff Δt currErr.2.2.2.1 prevErr.2.2.2.1 : BeamH10 P.l),
      h10ValL P.l (currErr.2.2.2.1 : BeamH10 P.l)⟫_ℝ +
    P.α * ⟪h10ValL P.l (backwardDiff Δt currErr.2.2.2.2 prevErr.2.2.2.2 : BeamH10 P.l),
      h10ValL P.l (currErr.2.2.2.2 : BeamH10 P.l)⟫_ℝ +
    P.b * (⟪h10ValL P.l (currErr.2.2.2.1 : BeamH10 P.l),
        h10GradL P.l (backwardDiff Δt currErr.1 prevErr.1 : BeamH10 P.l)⟫_ℝ +
      ⟪h10GradL P.l (currErr.1 : BeamH10 P.l),
        h10ValL P.l (backwardDiff Δt currErr.2.2.2.1 prevErr.2.2.2.1 : BeamH10 P.l)⟫_ℝ)
theorem linearErrorLHS_def (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (prevErr currErr : DiscreteState P hs) :
    linearErrorLHS P hs Δt prevErr currErr =
      P.ρ * ⟪h10ValL P.l (backwardDiff Δt currErr.2.1 prevErr.2.1 : BeamH10 P.l),
          h10ValL P.l (currErr.2.1 : BeamH10 P.l)⟫_ℝ +
        (P.J * P.ρ / P.b) *
          ⟪h10ValL P.l (backwardDiff Δt currErr.2.2.1 prevErr.2.2.1 : BeamH10 P.l),
            h10ValL P.l (currErr.2.2.1 : BeamH10 P.l)⟫_ℝ +
        (P.J * P.μ / P.b) * ⟪h10GradL P.l (backwardDiff Δt currErr.2.1 prevErr.2.1 : BeamH10 P.l),
          h10GradL P.l (currErr.2.1 : BeamH10 P.l)⟫_ℝ +
        P.μ * ⟪h10GradL P.l (backwardDiff Δt currErr.1 prevErr.1 : BeamH10 P.l),
          h10GradL P.l (currErr.1 : BeamH10 P.l)⟫_ℝ +
        P.δ * ⟪h10GradL P.l (backwardDiff Δt currErr.2.2.2.1 prevErr.2.2.2.1 : BeamH10 P.l),
          h10GradL P.l (currErr.2.2.2.1 : BeamH10 P.l)⟫_ℝ +
        P.ξ * ⟪h10ValL P.l (backwardDiff Δt currErr.2.2.2.1 prevErr.2.2.2.1 : BeamH10 P.l),
          h10ValL P.l (currErr.2.2.2.1 : BeamH10 P.l)⟫_ℝ +
        P.α * ⟪h10ValL P.l (backwardDiff Δt currErr.2.2.2.2 prevErr.2.2.2.2 : BeamH10 P.l),
          h10ValL P.l (currErr.2.2.2.2 : BeamH10 P.l)⟫_ℝ +
        P.b * (⟪h10ValL P.l (currErr.2.2.2.1 : BeamH10 P.l),
            h10GradL P.l (backwardDiff Δt currErr.1 prevErr.1 : BeamH10 P.l)⟫_ℝ +
          ⟪h10GradL P.l (currErr.1 : BeamH10 P.l),
            h10ValL P.l (backwardDiff Δt currErr.2.2.2.1 prevErr.2.2.2.1 : BeamH10 P.l)⟫_ℝ) := rfl

private lemma step4_ring {ρ J b μ δ ξ α Δt E₁ E₀ Ed : ℝ}
    {v₁ v₀ dv ζ₁ ζ₀ dζ gv₁ gv₀ dgv ge₁ ge₀ dge gq₁ gq₀ dgq vq₁ vq₀ dvq r₁ r₀ dr c₁ c₀ dc : ℝ}
    {iv iz igv ige igq ivq ir icr : ℝ} (hΔt : Δt ≠ 0)
    (hE₁ : E₁ = (1 / 2 : ℝ) * (ρ * v₁ + μ * ge₁ + δ * gq₁ + ξ * vq₁ + (J * ρ / b) * ζ₁ +
      (J * μ / b) * gv₁ + α * r₁ + 2 * b * c₁))
    (hE₀ : E₀ = (1 / 2 : ℝ) * (ρ * v₀ + μ * ge₀ + δ * gq₀ + ξ * vq₀ + (J * ρ / b) * ζ₀ +
      (J * μ / b) * gv₀ + α * r₀ + 2 * b * c₀))
    (hEd : Ed = (1 / 2 : ℝ) * (ρ * dv + μ * dge + δ * dgq + ξ * dvq + (J * ρ / b) * dζ +
      (J * μ / b) * dgv + α * dr + 2 * b * dc))
    (hv : iv = (1 / 2 : ℝ) * ((v₁ - v₀) / Δt) + (Δt / 2) * dv)
    (hζ : iz = (1 / 2 : ℝ) * ((ζ₁ - ζ₀) / Δt) + (Δt / 2) * dζ)
    (hgv : igv = (1 / 2 : ℝ) * ((gv₁ - gv₀) / Δt) + (Δt / 2) * dgv)
    (hge : ige = (1 / 2 : ℝ) * ((ge₁ - ge₀) / Δt) + (Δt / 2) * dge)
    (hgq : igq = (1 / 2 : ℝ) * ((gq₁ - gq₀) / Δt) + (Δt / 2) * dgq)
    (hvq : ivq = (1 / 2 : ℝ) * ((vq₁ - vq₀) / Δt) + (Δt / 2) * dvq)
    (hr : ir = (1 / 2 : ℝ) * ((r₁ - r₀) / Δt) + (Δt / 2) * dr)
    (hcr : icr = (c₁ - c₀) / Δt + Δt * dc) :
    ρ * iv + (J * ρ / b) * iz + (J * μ / b) * igv + μ * ige + δ * igq + ξ * ivq + α * ir +
      b * icr = (E₁ - E₀) / Δt + Δt * Ed := by
  subst hE₁ hE₀ hEd hv hζ hgv hge hgq hvq hr hcr; field_simp [hΔt]; ring

/-- **Step 4 polarization identity (`(3.6)–(3.10)`)**: `linearErrorLHS` equals the backward
difference of `discreteEnergy` plus `Δt` times the numerical dissipation energy. -/
theorem linearErrorLHS_eq_energy_diff (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) {Δt : ℝ}
    (hΔt : Δt ≠ 0) (prevErr currErr : DiscreteState P hs) :
    linearErrorLHS P hs Δt prevErr currErr =
      (discreteEnergy P hs currErr - discreteEnergy P hs prevErr) / Δt +
        Δt * discreteEnergy P hs (backwardDiff Δt currErr prevErr) := by
  rcases prevErr with ⟨e₀, v₀, ζ₀, q₀, R₀⟩; rcases currErr with ⟨e₁, v₁, ζ₁, q₁, R₁⟩
  have hE (u v z φ w : ↥(femSubspace P hs)) :=
    (discreteEnergyQuadratic_eq_discreteEnergy P hs (u, v, z, φ, w)).symm.trans
      (discreteEnergyQuadratic_eq P hs (u, v, z, φ, w))
  have hbd : backwardDiff Δt (e₁, v₁, ζ₁, q₁, R₁) (e₀, v₀, ζ₀, q₀, R₀) =
      (backwardDiff Δt e₁ e₀, backwardDiff Δt v₁ v₀, backwardDiff Δt ζ₁ ζ₀,
       backwardDiff Δt q₁ q₀, backwardDiff Δt R₁ R₀) := by simp [backwardDiff_def]
  have hpol (L : BeamH10 P.l →L[ℝ] BeamL2 P.l) (x₁ x₀ : ↥(femSubspace P hs)) :
      ⟪L ((backwardDiff Δt x₁ x₀ : ↥(femSubspace P hs)) : BeamH10 P.l),
          L (x₁ : BeamH10 P.l)⟫_ℝ =
        (1 / 2 : ℝ) * ((‖L (x₁ : BeamH10 P.l)‖ ^ 2 - ‖L (x₀ : BeamH10 P.l)‖ ^ 2) / Δt) +
          (Δt / 2) * ‖L ((backwardDiff Δt x₁ x₀ : ↥(femSubspace P hs)) : BeamH10 P.l)‖ ^ 2 := by
    rw [coe_backwardDiff_submodule, map_backwardDiff, inner_backwardDiff_curr hΔt]; ring
  have hcr : ⟪h10ValL P.l (q₁ : BeamH10 P.l),
          h10GradL P.l (backwardDiff Δt e₁ e₀ : BeamH10 P.l)⟫_ℝ +
        ⟪h10GradL P.l (e₁ : BeamH10 P.l),
          h10ValL P.l (backwardDiff Δt q₁ q₀ : BeamH10 P.l)⟫_ℝ =
      (⟪h10GradL P.l (e₁ : BeamH10 P.l), h10ValL P.l (q₁ : BeamH10 P.l)⟫_ℝ -
        ⟪h10GradL P.l (e₀ : BeamH10 P.l), h10ValL P.l (q₀ : BeamH10 P.l)⟫_ℝ) / Δt +
      Δt * ⟪h10GradL P.l (backwardDiff Δt e₁ e₀ : BeamH10 P.l),
        h10ValL P.l (backwardDiff Δt q₁ q₀ : BeamH10 P.l)⟫_ℝ := by
    simp only [map_backwardDiff]; exact inner_backwardDiff_cross hΔt _ _ _ _
  exact step4_ring hΔt (hE e₁ v₁ ζ₁ q₁ R₁) (hE e₀ v₀ ζ₀ q₀ R₀)
    ((congrArg (discreteEnergy P hs) hbd).trans (hE _ _ _ _ _))
    (hpol (h10ValL P.l) v₁ v₀) (hpol (h10ValL P.l) ζ₁ ζ₀) (hpol (h10GradL P.l) v₁ v₀)
    (hpol (h10GradL P.l) e₁ e₀) (hpol (h10GradL P.l) q₁ q₀) (hpol (h10ValL P.l) q₁ q₀)
    (hpol (h10ValL P.l) R₁ R₀) hcr

private lemma coe_sub_ritz_val (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (a : ↥(femSubspace P hs)) (g : BeamH10 P.l) :
    ((a - ritzProjOntoL P hs g : ↥(femSubspace P hs)) : BeamH10 P.l) =
      (a : BeamH10 P.l) - ritzProjL P hs g := by
  rw [Submodule.coe_sub, coe_ritzProjOntoL_apply]
private lemma inner_coe_sub_ritz (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (L : BeamH10 P.l →L[ℝ] BeamL2 P.l) (a : ↥(femSubspace P hs)) (g : BeamH10 P.l)
    (y : BeamL2 P.l) :
    ⟪L ((a - ritzProjOntoL P hs g : ↥(femSubspace P hs)) : BeamH10 P.l), y⟫_ℝ =
      ⟪L (a : BeamH10 P.l), y⟫_ℝ - ⟪L (ritzProjL P hs g), y⟫_ℝ := by
  rw [coe_sub_ritz_val, L.map_sub, inner_sub_left]
private lemma inner_smul_sub_ritz (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (c : ℝ) (g : BeamH10 P.l) (y : BeamL2 P.l) :
    ⟪c • h10ValL P.l (g - ritzProjL P hs g), y⟫_ℝ =
      c * (⟪h10ValL P.l g, y⟫_ℝ - ⟪h10ValL P.l (ritzProjL P hs g), y⟫_ℝ) := by
  rw [real_inner_smul_left, map_sub, inner_sub_left]

/-- Stationary first-equation error identity at time `t_m = timeGrid Δt m` (`0 ≤ m ≤ N`). -/
theorem stationary_error_eq1 (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) {Δt : ℝ}
    {u u_t u_tt φ w : ℝ → BeamH10 P.l} {seq : ℕ → DiscreteState P hs} {m : ℕ}
    (hd : IsDiscreteEq1Compatible P hs
      (((seq m).1 : BeamH10 P.l), (effectiveAccel P hs seq m : BeamH10 P.l),
       ((seq m).2.2.2.1 : BeamH10 P.l)))
    (hc : WeakEq1 P (u (timeGrid Δt m)) (h10ValL P.l (u_tt (timeGrid Δt m)))
      (φ (timeGrid Δt m))) {u_bar : BeamH10 P.l} (hu_bar : u_bar ∈ femSubspace P hs) :
    P.ρ * ⟪h10ValL P.l ((projectedErrorState P hs Δt u u_t u_tt φ w seq m).2.2.1 : BeamH10 P.l),
        h10ValL P.l u_bar⟫_ℝ +
      P.μ * ⟪h10GradL P.l ((projectedErrorState P hs Δt u u_t u_tt φ w seq m).1 : BeamH10 P.l),
        h10GradL P.l u_bar⟫_ℝ +
      P.b * ⟪h10ValL P.l ((projectedErrorState P hs Δt u u_t u_tt φ w seq m).2.2.2.1 : BeamH10 P.l),
        h10GradL P.l u_bar⟫_ℝ =
      ⟪eq1ValResidual P hs u_tt (timeGrid Δt m), h10ValL P.l u_bar⟫_ℝ +
        ⟪eq1GradResidual P hs φ (timeGrid Δt m), h10GradL P.l u_bar⟫_ℝ := by
  have horth := inner_h10Grad_sub_ritzProjL_eq_zero P hs (u (timeGrid Δt m)) hu_bar
  rw [(h10GradL P.l).map_sub, inner_sub_left] at horth
  have hz := inner_coe_sub_ritz P hs (h10ValL P.l) (effectiveAccel P hs seq m)
    (u_tt (timeGrid Δt m)) (h10ValL P.l u_bar)
  have he := inner_coe_sub_ritz P hs (h10GradL P.l) (seq m).1 (u (timeGrid Δt m))
    (h10GradL P.l u_bar)
  have hq := inner_coe_sub_ritz P hs (h10ValL P.l) (seq m).2.2.2.1 (φ (timeGrid Δt m))
    (h10GradL P.l u_bar)
  have hη := inner_smul_sub_ritz P hs P.ρ (u_tt (timeGrid Δt m)) (h10ValL P.l u_bar)
  have hg := inner_smul_sub_ritz P hs P.b (φ (timeGrid Δt m)) (h10GradL P.l u_bar)
  have h1 := hd u_bar hu_bar; have h2 := hc u_bar; dsimp only [projectedErrorState] at hz he hq ⊢
  rw [eq1ValResidual, eq1GradResidual]
  linear_combination h1 - h2 + P.μ * horth + P.ρ * hz + P.μ * he + P.b * hq - hη - hg

/-- Stationary second-equation error identity at time `t` against any `φ_bar ∈ femSubspace P hs`. -/
theorem stationary_error_eq2 (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    {u_h z_h φ_h w_h : ↥(femSubspace P hs)} {u u_tt φ w : ℝ → BeamH10 P.l} {t : ℝ}
    {φ_bar : BeamH10 P.l} (hφ_bar : φ_bar ∈ femSubspace P hs)
    (hd2 : P.J * ⟪h10ValL P.l (z_h : BeamH10 P.l), h10GradL P.l φ_bar⟫_ℝ +
      P.δ * ⟪h10GradL P.l (φ_h : BeamH10 P.l), h10GradL P.l φ_bar⟫_ℝ +
      P.b * ⟪h10GradL P.l (u_h : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ +
      P.ξ * ⟪h10ValL P.l (φ_h : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ +
      P.d * ⟪h10GradL P.l (w_h : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ = 0)
    (hc2 : WeakEq2 P (u t) (h10ValL P.l (u_tt t)) (φ t) (w t)) :
    P.J * ⟪h10ValL P.l ((z_h - ritzProjOntoL P hs (u_tt t) : ↥(femSubspace P hs)) : BeamH10 P.l),
        h10GradL P.l φ_bar⟫_ℝ +
      P.δ * ⟪h10GradL P.l ((φ_h - ritzProjOntoL P hs (φ t) : ↥(femSubspace P hs)) : BeamH10 P.l),
        h10GradL P.l φ_bar⟫_ℝ +
      P.b * ⟪h10GradL P.l ((u_h - ritzProjOntoL P hs (u t) : ↥(femSubspace P hs)) : BeamH10 P.l),
        h10ValL P.l φ_bar⟫_ℝ +
      P.ξ * ⟪h10ValL P.l ((φ_h - ritzProjOntoL P hs (φ t) : ↥(femSubspace P hs)) : BeamH10 P.l),
        h10ValL P.l φ_bar⟫_ℝ +
      P.d * ⟪h10GradL P.l ((w_h - ritzProjOntoL P hs (w t) : ↥(femSubspace P hs)) : BeamH10 P.l),
        h10ValL P.l φ_bar⟫_ℝ =
      ⟪eq2GradResidual P hs u u_tt w t, h10GradL P.l φ_bar⟫_ℝ +
        ⟪eq2ValResidual P hs φ t, h10ValL P.l φ_bar⟫_ℝ := by
  have horth := inner_h10Grad_sub_ritzProjL_eq_zero P hs (φ t) hφ_bar
  rw [(h10GradL P.l).map_sub, inner_sub_left] at horth
  have hibp (g : BeamH10 P.l) : ⟪h10ValL P.l (g - ritzProjL P hs g), h10GradL P.l φ_bar⟫_ℝ =
      -(⟪h10GradL P.l g, h10ValL P.l φ_bar⟫_ℝ -
        ⟪h10GradL P.l (ritzProjL P hs g), h10ValL P.l φ_bar⟫_ℝ) := by
    rw [inner_h10Val_h10Grad_eq_neg P.l_pos, map_sub, inner_sub_left]
  have h1 := hd2; have h2 := hc2 φ_bar; have hbu := hibp (u t); have hbw := hibp (w t)
  rw [eq2GradResidual, eq2ValResidual]
  simp only [inner_coe_sub_ritz, inner_sub_left, real_inner_smul_left, map_sub] at hbu hbw ⊢
  linear_combination h1 - h2 + P.δ * horth + P.b * hbu + P.d * hbw

private lemma coe_bd_sub_ritz (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (x₁ x₀ : ↥(femSubspace P hs)) (g₁ g₀ : BeamH10 P.l) :
    backwardDiff Δt ((x₁ - ritzProjOntoL P hs g₁ : ↥(femSubspace P hs)) : BeamH10 P.l)
        ((x₀ - ritzProjOntoL P hs g₀ : ↥(femSubspace P hs)) : BeamH10 P.l) =
      backwardDiff Δt (x₁ : BeamH10 P.l) (x₀ : BeamH10 P.l) -
        backwardDiff Δt (ritzProjL P hs g₁) (ritzProjL P hs g₀) := by
  rw [coe_sub_ritz_val, coe_sub_ritz_val, backwardDiff_def, backwardDiff_def, backwardDiff_def,
    ← smul_sub]
  exact congrArg (Δt⁻¹ • ·) (by abel)

private lemma step3_res_ring {α κ d k idw ipw_bd icw ipg igw iw icvw ipvw iqh_d ipgφ igφ igr iwt :
    ℝ} (hd3 : α * idw + κ * igw + d * iqh_d + k * iw = 0)
    (hc3 : α * iwt + κ * icw + d * igφ + k * icvw = 0)
    (horth : icw - ipg = 0) (hibp : igφ - ipgφ = -igr) :
    α * (idw - ipw_bd) + κ * (igw - ipg) + d * (iqh_d - ipgφ) + k * (iw - ipvw) =
      (α * (iwt - ipw_bd) + k * (icvw - ipvw)) + (-d) * igr := by
  linear_combination hd3 - hc3 + κ * horth + d * hibp

private lemma inner_eq3Val_aux (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (w : ℝ → BeamH10 P.l) (w_t : ℝ → BeamL2 P.l) (tn tp : ℝ) (r : BeamH10 P.l) :
    ⟪P.α • (w_t tn - h10ValL P.l (backwardDiff Δt (ritzProjL P hs (w tn))
          (ritzProjL P hs (w tp)))) + P.k • h10ValL P.l (w tn - ritzProjL P hs (w tn)),
        h10ValL P.l r⟫_ℝ =
      P.α * (⟪w_t tn, h10ValL P.l r⟫_ℝ -
        ⟪h10ValL P.l (backwardDiff Δt (ritzProjL P hs (w tn)) (ritzProjL P hs (w tp))),
          h10ValL P.l r⟫_ℝ) +
      P.k * (⟪h10ValL P.l (w tn), h10ValL P.l r⟫_ℝ -
        ⟪h10ValL P.l (ritzProjL P hs (w tn)), h10ValL P.l r⟫_ℝ) := by
  rw [(h10ValL P.l).map_sub, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_sub_left, inner_sub_left]

private lemma step_error_eq3_aux (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (w₁ w₀ φ₁ φ₀ : ↥(femSubspace P hs)) (w φ_t : ℝ → BeamH10 P.l) (w_t : ℝ → BeamL2 P.l)
    (tn tp : ℝ) (R₁ R₀ qHat : ↥(femSubspace P hs))
    (hR₁ : R₁ = w₁ - ritzProjOntoL P hs (w tn)) (hR₀ : R₀ = w₀ - ritzProjOntoL P hs (w tp))
    (hqh : qHat = backwardDiff Δt φ₁ φ₀ - ritzProjOntoL P hs (φ_t tn))
    (hd3 : P.α * ⟪h10ValL P.l (backwardDiff Δt (w₁ : BeamH10 P.l) (w₀ : BeamH10 P.l)),
        h10ValL P.l (R₁ : BeamH10 P.l)⟫_ℝ +
      P.κ * ⟪h10GradL P.l (w₁ : BeamH10 P.l), h10GradL P.l (R₁ : BeamH10 P.l)⟫_ℝ +
      P.d * ⟪h10GradL P.l (backwardDiff Δt (φ₁ : BeamH10 P.l) (φ₀ : BeamH10 P.l)),
        h10ValL P.l (R₁ : BeamH10 P.l)⟫_ℝ +
      P.k * ⟪h10ValL P.l (w₁ : BeamH10 P.l), h10ValL P.l (R₁ : BeamH10 P.l)⟫_ℝ = 0)
    (hc3 : P.α * ⟪w_t tn, h10ValL P.l (R₁ : BeamH10 P.l)⟫_ℝ +
      P.κ * ⟪h10GradL P.l (w tn), h10GradL P.l (R₁ : BeamH10 P.l)⟫_ℝ +
      P.d * ⟪h10GradL P.l (φ_t tn), h10ValL P.l (R₁ : BeamH10 P.l)⟫_ℝ +
      P.k * ⟪h10ValL P.l (w tn), h10ValL P.l (R₁ : BeamH10 P.l)⟫_ℝ = 0) :
    P.α * ⟪h10ValL P.l (backwardDiff Δt (R₁ : BeamH10 P.l) (R₀ : BeamH10 P.l)),
        h10ValL P.l (R₁ : BeamH10 P.l)⟫_ℝ +
      P.κ * ‖h10GradL P.l (R₁ : BeamH10 P.l)‖ ^ 2 +
      P.d * ⟪h10GradL P.l (qHat : BeamH10 P.l), h10ValL P.l (R₁ : BeamH10 P.l)⟫_ℝ +
      P.k * ‖h10ValL P.l (R₁ : BeamH10 P.l)‖ ^ 2 =
      ⟪P.α • (w_t tn - h10ValL P.l (backwardDiff Δt (ritzProjL P hs (w tn))
          (ritzProjL P hs (w tp)))) + P.k • h10ValL P.l (w tn - ritzProjL P hs (w tn)),
        h10ValL P.l (R₁ : BeamH10 P.l)⟫_ℝ +
        ⟪(-P.d) • h10ValL P.l (φ_t tn - ritzProjL P hs (φ_t tn)),
          h10GradL P.l (R₁ : BeamH10 P.l)⟫_ℝ := by
  have horth := inner_h10Grad_sub_ritzProjL_eq_zero P hs (w tn) R₁.2
  rw [(h10GradL P.l).map_sub, inner_sub_left] at horth
  have hibp : ⟪h10GradL P.l (φ_t tn), h10ValL P.l (R₁ : BeamH10 P.l)⟫_ℝ -
      ⟪h10GradL P.l (ritzProjL P hs (φ_t tn)), h10ValL P.l (R₁ : BeamH10 P.l)⟫_ℝ =
      -⟪h10ValL P.l (φ_t tn - ritzProjL P hs (φ_t tn)), h10GradL P.l (R₁ : BeamH10 P.l)⟫_ℝ := by
    rw [← inner_sub_left, ← (h10GradL P.l).map_sub,
      inner_h10Val_h10Grad_eq_neg P.l_pos _ (R₁ : BeamH10 P.l), neg_neg]
  have hdr : ⟪h10ValL P.l (backwardDiff Δt (R₁ : BeamH10 P.l) (R₀ : BeamH10 P.l)),
        h10ValL P.l (R₁ : BeamH10 P.l)⟫_ℝ =
      ⟪h10ValL P.l (backwardDiff Δt (w₁ : BeamH10 P.l) (w₀ : BeamH10 P.l)),
        h10ValL P.l (R₁ : BeamH10 P.l)⟫_ℝ -
      ⟪h10ValL P.l (backwardDiff Δt (ritzProjL P hs (w tn)) (ritzProjL P hs (w tp))),
        h10ValL P.l (R₁ : BeamH10 P.l)⟫_ℝ := by
    rw [hR₁, hR₀, coe_bd_sub_ritz P hs Δt, map_sub, inner_sub_left]
  have hsq_g : ‖h10GradL P.l (R₁ : BeamH10 P.l)‖ ^ 2 =
      ⟪h10GradL P.l (w₁ : BeamH10 P.l), h10GradL P.l (R₁ : BeamH10 P.l)⟫_ℝ -
        ⟪h10GradL P.l (ritzProjL P hs (w tn)), h10GradL P.l (R₁ : BeamH10 P.l)⟫_ℝ := by
    have h1 := inner_coe_sub_ritz P hs (h10GradL P.l) w₁ (w tn) (h10GradL P.l (R₁ : BeamH10 P.l))
    rw [← hR₁] at h1; exact (real_inner_self_eq_norm_sq _).symm.trans h1
  have hsq_v : ‖h10ValL P.l (R₁ : BeamH10 P.l)‖ ^ 2 =
      ⟪h10ValL P.l (w₁ : BeamH10 P.l), h10ValL P.l (R₁ : BeamH10 P.l)⟫_ℝ -
        ⟪h10ValL P.l (ritzProjL P hs (w tn)), h10ValL P.l (R₁ : BeamH10 P.l)⟫_ℝ := by
    have h1 := inner_coe_sub_ritz P hs (h10ValL P.l) w₁ (w tn) (h10ValL P.l (R₁ : BeamH10 P.l))
    rw [← hR₁] at h1; exact (real_inner_self_eq_norm_sq _).symm.trans h1
  have hqh' := inner_coe_sub_ritz P hs (h10GradL P.l) (backwardDiff Δt φ₁ φ₀) (φ_t tn)
    (h10ValL P.l (R₁ : BeamH10 P.l))
  rw [← hqh, coe_backwardDiff_submodule] at hqh'
  have hmain := step3_res_ring (ipw_bd := ⟪h10ValL P.l (backwardDiff Δt (ritzProjL P hs (w tn))
      (ritzProjL P hs (w tp))), h10ValL P.l (R₁ : BeamH10 P.l)⟫_ℝ)
    (ipvw := ⟪h10ValL P.l (ritzProjL P hs (w tn)), h10ValL P.l (R₁ : BeamH10 P.l)⟫_ℝ)
    hd3 hc3 horth hibp
  have hLHS := congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg (P.α * ·) hdr) (congrArg (P.κ * ·) hsq_g)) (congrArg (P.d * ·) hqh'))
    (congrArg (P.k * ·) hsq_v)
  exact hLHS.trans (hmain.trans (congrArg₂ (· + ·)
    (inner_eq3Val_aux P hs Δt w w_t tn tp (R₁ : BeamH10 P.l)).symm
    (real_inner_smul_left (h10ValL P.l (φ_t tn - ritzProjL P hs (φ_t tn)))
      (h10GradL P.l (R₁ : BeamH10 P.l)) (-P.d)).symm))

/-- Third-equation error identity at step `n` tested with `R^n` (with `O(h²)` IBP residual). -/
theorem step_error_eq3 (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) {Δt : ℝ}
    {prev curr : DiscreteState P hs} (hstep : IsDiscreteStepNP P hs Δt prev curr)
    {φ_t w : ℝ → BeamH10 P.l} {w_t : ℝ → BeamL2 P.l} {n : ℕ}
    (hc3 : WeakEq3 P (w_t (timeGrid Δt n)) (w (timeGrid Δt n)) (φ_t (timeGrid Δt n))) :
    let tn := timeGrid Δt n; let tp := timeGrid Δt (n - 1)
    let R₁ : ↥(femSubspace P hs) := curr.2.2.2.2 - ritzProjOntoL P hs (w tn)
    let R₀ : ↥(femSubspace P hs) := prev.2.2.2.2 - ritzProjOntoL P hs (w tp)
    let qHat : ↥(femSubspace P hs) :=
      backwardDiff Δt curr.2.2.2.1 prev.2.2.2.1 - ritzProjOntoL P hs (φ_t tn)
    P.α * ⟪h10ValL P.l (backwardDiff Δt (R₁ : BeamH10 P.l) (R₀ : BeamH10 P.l)),
        h10ValL P.l (R₁ : BeamH10 P.l)⟫_ℝ +
      P.κ * ‖h10GradL P.l (R₁ : BeamH10 P.l)‖ ^ 2 +
      P.d * ⟪h10GradL P.l (qHat : BeamH10 P.l), h10ValL P.l (R₁ : BeamH10 P.l)⟫_ℝ +
      P.k * ‖h10ValL P.l (R₁ : BeamH10 P.l)‖ ^ 2 =
      ⟪eq3ValResidual P hs Δt w w_t n, h10ValL P.l (R₁ : BeamH10 P.l)⟫_ℝ +
        ⟪eq3GradResidual P hs φ_t tn, h10GradL P.l (R₁ : BeamH10 P.l)⟫_ℝ :=
  step_error_eq3_aux P hs Δt curr.2.2.2.2 prev.2.2.2.2 curr.2.2.2.1 prev.2.2.2.1 w φ_t w_t
    (timeGrid Δt n) (timeGrid Δt (n - 1)) _ _ _ rfl rfl rfl (hstep.eq3 _ (Submodule.sub_mem _
      curr.2.2.2.2.2 (ritzProjOntoL P hs _).2)) (hc3 _)

private lemma step2_jTerm_ring (J : ℝ) {ρ b μ Δt : ℝ} (hb : b ≠ 0)
    {iz₁ iz₀ idz ie₁ ie₀ ide iq₁ iq₀ idq iη₁ iη₀ idη ig₁ ig₀ idg im1 im2 im3 im4 iqh itφ : ℝ}
    (hc1 : ρ * iz₁ + μ * ie₁ + b * iq₁ = iη₁ + ig₁)
    (hc0 : ρ * iz₀ + μ * ie₀ + b * iq₀ = iη₀ + ig₀)
    (hdz : idz = Δt⁻¹ * (iz₁ - iz₀)) (hde : ide = Δt⁻¹ * (ie₁ - ie₀))
    (hdq : idq = Δt⁻¹ * (iq₁ - iq₀)) (hdη : idη = Δt⁻¹ * (iη₁ - iη₀))
    (hdg : idg = Δt⁻¹ * (ig₁ - ig₀)) (hμ : ide = im1 - im2 + im3 - im4) (hq : idq = -iqh - itφ) :
    J * iqh = (J * ρ / b) * idz + (J * μ / b) * (im1 - im2 + im3 - im4) -
      (J / b) * idη - (J / b) * idg - J * itφ := by
  have hdiff : ρ * idz + μ * (im1 - im2 + im3 - im4) + b * (-iqh - itφ) = idη + idg := by
    rw [← hμ, ← hq, hdz, hde, hdq, hdη, hdg]; linear_combination Δt⁻¹ * (hc1 - hc0)
  apply mul_left_cancel₀ hb
  have hscale := congrArg (fun x ↦ J * x) hdiff; field_simp [hb] at hscale ⊢; linarith
private lemma coe_add_map {P : PorousCoefficients} {s : ℕ} {hs : 2 ≤ s} {Δt : ℝ}
    {x y a b : ↥(femSubspace P hs)} (h : backwardDiff Δt x y = a + b)
    (L : BeamH10 P.l →L[ℝ] BeamL2 P.l) :
    L (backwardDiff Δt (x : BeamH10 P.l) (y : BeamH10 P.l)) =
      L (a : BeamH10 P.l) + L (b : BeamH10 P.l) := by
  have hv : backwardDiff Δt (x : BeamH10 P.l) (y : BeamH10 P.l) =
      (a : BeamH10 P.l) + (b : BeamH10 P.l) :=
    (coe_backwardDiff_submodule _ Δt x y).symm.trans (congrArg Subtype.val h)
  rw [hv, L.map_add]
private lemma inner_add_sub_bilin {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a₁ a₂ b₁ b₂ c₁ c₂ : H} (ha : a₁ = b₁ + c₁) (hc : a₂ = b₂ + c₂) :
    ⟪a₁, b₂⟫_ℝ = ⟪a₂, b₁⟫_ℝ - ⟪c₂, b₁⟫_ℝ + ⟪c₁, a₂⟫_ℝ - ⟪c₁, c₂⟫_ℝ := by
  have hb2 : b₂ = a₂ - c₂ := eq_sub_of_add_eq hc.symm
  rw [ha, hb2, inner_add_left, inner_sub_right, inner_sub_right,
    real_inner_comm b₁ a₂, real_inner_comm b₁ c₂]
  ring

/-- **Conforming Step 2 `J`-term identity (`(3.4)–(3.4*)` without `ê_{xx}^n`)**. -/
theorem error_step2_jTerm_eq (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    {e₁ e₀ v₁ v₀ ζ₁ ζ₀ q₁ q₀ qHat τ_u τ_ut τ_φ : ↥(femSubspace P hs)}
    {η₁ η₀ g₁ g₀ : BeamL2 P.l}
    (hkin_e : backwardDiff Δt e₁ e₀ = v₁ + τ_u) (hkin_v : backwardDiff Δt v₁ v₀ = ζ₁ + τ_ut)
    (hkin_q : backwardDiff Δt q₁ q₀ = qHat + τ_φ)
    (heq1_curr : P.ρ * ⟪h10ValL P.l (ζ₁ : BeamH10 P.l), h10ValL P.l (ζ₁ : BeamH10 P.l)⟫_ℝ +
        P.μ * ⟪h10GradL P.l (e₁ : BeamH10 P.l), h10GradL P.l (ζ₁ : BeamH10 P.l)⟫_ℝ +
        P.b * ⟪h10ValL P.l (q₁ : BeamH10 P.l), h10GradL P.l (ζ₁ : BeamH10 P.l)⟫_ℝ =
      ⟪η₁, h10ValL P.l (ζ₁ : BeamH10 P.l)⟫_ℝ + ⟪g₁, h10GradL P.l (ζ₁ : BeamH10 P.l)⟫_ℝ)
    (heq1_prev : P.ρ * ⟪h10ValL P.l (ζ₀ : BeamH10 P.l), h10ValL P.l (ζ₁ : BeamH10 P.l)⟫_ℝ +
        P.μ * ⟪h10GradL P.l (e₀ : BeamH10 P.l), h10GradL P.l (ζ₁ : BeamH10 P.l)⟫_ℝ +
        P.b * ⟪h10ValL P.l (q₀ : BeamH10 P.l), h10GradL P.l (ζ₁ : BeamH10 P.l)⟫_ℝ =
      ⟪η₀, h10ValL P.l (ζ₁ : BeamH10 P.l)⟫_ℝ + ⟪g₀, h10GradL P.l (ζ₁ : BeamH10 P.l)⟫_ℝ) :
    P.J * ⟪h10ValL P.l (ζ₁ : BeamH10 P.l), h10GradL P.l (qHat : BeamH10 P.l)⟫_ℝ =
      (P.J * P.ρ / P.b) * ⟪h10ValL P.l (backwardDiff Δt (ζ₁ : BeamH10 P.l) (ζ₀ : BeamH10 P.l)),
          h10ValL P.l (ζ₁ : BeamH10 P.l)⟫_ℝ +
      (P.J * P.μ / P.b) * (⟪h10GradL P.l (backwardDiff Δt (v₁ : BeamH10 P.l) (v₀ : BeamH10 P.l)),
          h10GradL P.l (v₁ : BeamH10 P.l)⟫_ℝ -
        ⟪h10GradL P.l (τ_ut : BeamH10 P.l), h10GradL P.l (v₁ : BeamH10 P.l)⟫_ℝ +
        ⟪h10GradL P.l (τ_u : BeamH10 P.l),
          h10GradL P.l (backwardDiff Δt (v₁ : BeamH10 P.l) (v₀ : BeamH10 P.l))⟫_ℝ -
        ⟪h10GradL P.l (τ_u : BeamH10 P.l), h10GradL P.l (τ_ut : BeamH10 P.l)⟫_ℝ) -
      (P.J / P.b) * ⟪backwardDiff Δt η₁ η₀, h10ValL P.l (ζ₁ : BeamH10 P.l)⟫_ℝ -
      (P.J / P.b) * ⟪backwardDiff Δt g₁ g₀, h10GradL P.l (ζ₁ : BeamH10 P.l)⟫_ℝ -
      P.J * ⟪h10GradL P.l (τ_φ : BeamH10 P.l), h10ValL P.l (ζ₁ : BeamH10 P.l)⟫_ℝ := by
  have hμ := inner_add_sub_bilin (coe_add_map hkin_e (h10GradL P.l))
    (coe_add_map hkin_v (h10GradL P.l))
  have hq : ⟪h10ValL P.l (backwardDiff Δt (q₁ : BeamH10 P.l) (q₀ : BeamH10 P.l)),
        h10GradL P.l (ζ₁ : BeamH10 P.l)⟫_ℝ =
      -⟪h10ValL P.l (ζ₁ : BeamH10 P.l), h10GradL P.l (qHat : BeamH10 P.l)⟫_ℝ -
        ⟪h10GradL P.l (τ_φ : BeamH10 P.l), h10ValL P.l (ζ₁ : BeamH10 P.l)⟫_ℝ := by
    have ht1 := inner_h10Val_h10Grad_eq_neg P.l_pos (qHat : BeamH10 P.l) (ζ₁ : BeamH10 P.l)
    have ht2 := inner_h10Val_h10Grad_eq_neg P.l_pos (τ_φ : BeamH10 P.l) (ζ₁ : BeamH10 P.l)
    rw [coe_add_map hkin_q (h10ValL P.l), inner_add_left, ht1, ht2,
      real_inner_comm (h10GradL P.l (qHat : BeamH10 P.l))]
    ring
  have ibd (L : BeamH10 P.l →L[ℝ] BeamL2 P.l) (a b : BeamH10 P.l) (y : BeamL2 P.l) :
      ⟪L (backwardDiff Δt a b), y⟫_ℝ = Δt⁻¹ * (⟪L a, y⟫_ℝ - ⟪L b, y⟫_ℝ) := by
    rw [backwardDiff_def, L.map_smul, L.map_sub, inner_smul_left, inner_sub_left, conj_trivial]
  have ihd (a b y : BeamL2 P.l) : ⟪backwardDiff Δt a b, y⟫_ℝ = Δt⁻¹ * (⟪a, y⟫_ℝ - ⟪b, y⟫_ℝ) := by
    rw [backwardDiff_def, inner_smul_left, inner_sub_left, conj_trivial]
  exact step2_jTerm_ring P.J P.b_pos.ne' heq1_curr heq1_prev (ibd _ _ _ _) (ibd _ _ _ _)
    (ibd _ _ _ _) (ihd _ _ _) (ihd _ _ _) hμ hq

private lemma bd_sub_add_aux {E : Type*} [AddCommGroup E] [Module ℝ E] (Δt : ℝ) (a b c d e : E) :
    backwardDiff Δt (a - b) (c - d) = (backwardDiff Δt a c - e) + (e - backwardDiff Δt b d) := by
  rw [sub_add_sub_cancel, backwardDiff_def, backwardDiff_def, backwardDiff_def, ← smul_sub]
  exact congrArg (Δt⁻¹ • ·) (by abel)
private lemma kinematic_err_sub (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    {s₁ s₀ s₁' : ↥(femSubspace P hs)} {f₁ f₀ f'₁ : BeamH10 P.l}
    (hkin : s₁' = backwardDiff Δt s₁ s₀) :
    backwardDiff Δt (s₁ - ritzProjOntoL P hs f₁) (s₀ - ritzProjOntoL P hs f₀) =
      (s₁' - ritzProjOntoL P hs f'₁) + ritzProjOntoL P hs (f'₁ - backwardDiff Δt f₁ f₀) := by
  subst hkin; apply Subtype.ext
  have h1 : ((backwardDiff Δt (s₁ - ritzProjOntoL P hs f₁) (s₀ - ritzProjOntoL P hs f₀) :
      ↥(femSubspace P hs)) : BeamH10 P.l) =
      backwardDiff Δt ((s₁ : BeamH10 P.l) - ritzProjL P hs f₁)
        ((s₀ : BeamH10 P.l) - ritzProjL P hs f₀) := by
    rw [coe_backwardDiff_submodule, coe_sub_ritz_val, coe_sub_ritz_val]
  have h2 : ((backwardDiff Δt s₁ s₀ - ritzProjOntoL P hs f'₁ +
      ritzProjOntoL P hs (f'₁ - backwardDiff Δt f₁ f₀) : ↥(femSubspace P hs)) : BeamH10 P.l) =
      (backwardDiff Δt (s₁ : BeamH10 P.l) (s₀ : BeamH10 P.l) - ritzProjL P hs f'₁) +
        (ritzProjL P hs f'₁ - backwardDiff Δt (ritzProjL P hs f₁) (ritzProjL P hs f₀)) := by
    rw [Submodule.coe_add, coe_sub_ritz_val, coe_backwardDiff_submodule,
      coe_ritzProjOntoL_apply, (ritzProjL P hs).map_sub, map_backwardDiff]
  rw [h1, h2]; exact bd_sub_add_aux Δt _ _ _ _ _
private lemma hk_sub_apply {P : PorousCoefficients} {s : ℕ} {hs : 2 ≤ s} {Δt : ℝ}
    {x₁ x₀ y r : ↥(femSubspace P hs)} (hk : backwardDiff Δt x₁ x₀ = y + r)
    (L : BeamH10 P.l →L[ℝ] BeamL2 P.l) : L (y : BeamH10 P.l) =
    L (backwardDiff Δt (x₁ : BeamH10 P.l) (x₀ : BeamH10 P.l)) - L (r : BeamH10 P.l) :=
  eq_sub_of_add_eq ((coe_add_map hk L).symm)
private lemma steps1234_abstract_ring {ρ J b μ δ ξ d α κ k lhs ngr nvr : ℝ}
    {idv idz igdv ide idgq idvq idr ie_dq idq_e iz_v ie_v iq_v itut_v itu_e itu_vq iη₁ ig₁ : ℝ}
    {ij_qh itut_gv itu_gdv itu_gtut idη idg itφ_z ig_tut ig_dv iq_qhg ie_qhv iq_qhv ir_qh : ℝ}
    {iqh_r ihg_qh ihv_qh itφ_gq itφ_e itφ_vq ihg_dq ihg_tφ ihv_dq ihv_tφ iη₃ ig₃ : ℝ}
    (hlhs : lhs = ρ * idv + (J * ρ / b) * idz + (J * μ / b) * igdv + μ * ide + δ * idgq +
      ξ * idvq + α * idr + b * (idq_e + ie_dq))
    (hs1 : ρ * iz_v + μ * ie_v + b * iq_v = iη₁ + ig₁)
    (hzv : iz_v = idv - itut_v) (hev : ie_v = ide - itu_e) (hqv : iq_v = idq_e - itu_vq)
    (hj : ij_qh = (J * ρ / b) * idz + (J * μ / b) * (igdv - itut_gv + itu_gdv - itu_gtut) -
      (J / b) * idη - (J / b) * idg - J * itφ_z)
    (heq2 : ij_qh + δ * iq_qhg + b * ie_qhv + ξ * iq_qhv + d * ir_qh = ihg_qh + ihv_qh)
    (hq_qhg : iq_qhg = idgq - itφ_gq) (he_qhv : ie_qhv = ie_dq - itφ_e)
    (hq_qhv : iq_qhv = idvq - itφ_vq) (hhg : ihg_qh = ihg_dq - ihg_tφ)
    (hhv : ihv_qh = ihv_dq - ihv_tφ)
    (heq3 : α * idr + κ * ngr + d * iqh_r + k * nvr = iη₃ + ig₃) (hdc : ir_qh + iqh_r = 0)
    (hdg : idg = ig_dv - ig_tut) :
    lhs + κ * ngr + k * nvr = (iη₁ + ρ * itut_v) + ig₁ + (μ * itu_e + b * itφ_e) +
      ((J / b) * idη + J * itφ_z) + (J * μ / b) * itut_gv + δ * itφ_gq +
      (ξ * itφ_vq + b * itu_vq) + iη₃ + ig₃ + ((J * μ / b) * itu_gtut - (J / b) * ig_tut -
      ihg_tφ - ihv_tφ) - (J * μ / b) * itu_gdv + (J / b) * ig_dv + ihg_dq + ihv_dq := by
  subst hlhs hzv hev hqv hj hq_qhg he_qhv hq_qhv hhg hhv hdg
  linear_combination hs1 + heq2 + heq3 - d * hdc
private lemma isub_l {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b c : H} (h : a = b - c) (z : H) : ⟪a, z⟫_ℝ = ⟪b, z⟫_ℝ - ⟪c, z⟫_ℝ := by
  rw [h, inner_sub_left]
private lemma isub_r {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b c : H} (h : a = b - c) (z : H) : ⟪z, a⟫_ℝ = ⟪z, b⟫_ℝ - ⟪c, z⟫_ℝ := by
  rw [h, inner_sub_right, real_inner_comm z c]
private lemma isub_rc {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b c : H} (h : a = b - c) (z : H) : ⟪z, a⟫_ℝ = ⟪b, z⟫_ℝ - ⟪c, z⟫_ℝ := by
  rw [h, inner_sub_right, real_inner_comm z b, real_inner_comm z c]
private lemma isub_r' {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b c : H} (h : a = b - c) (z : H) : ⟪z, a⟫_ℝ = ⟪z, b⟫_ℝ - ⟪z, c⟫_ℝ := by
  rw [h, inner_sub_right]

/-- **Combined Steps 1–4 conforming variational error identity (`(3.1)–(3.10)`)**. -/
theorem error_steps1234_identity (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) {Δt : ℝ}
    {N : ℕ} {init : DiscreteState P hs} {seq : ℕ → DiscreteState P hs}
    (htraj : DiscreteTrajectoryNP P hs Δt N init seq)
    {u u_t u_tt φ φ_t w : ℝ → BeamH10 P.l} {w_t : ℝ → BeamL2 P.l} {n : ℕ}
    (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (heq1_curr : WeakEq1 P (u (timeGrid Δt n)) (h10ValL P.l (u_tt (timeGrid Δt n)))
      (φ (timeGrid Δt n)))
    (heq1_prev : WeakEq1 P (u (timeGrid Δt (n - 1))) (h10ValL P.l (u_tt (timeGrid Δt (n - 1))))
      (φ (timeGrid Δt (n - 1))))
    (heq2_curr : WeakEq2 P (u (timeGrid Δt n)) (h10ValL P.l (u_tt (timeGrid Δt n)))
      (φ (timeGrid Δt n)) (w (timeGrid Δt n)))
    (heq3_curr : WeakEq3 P (w_t (timeGrid Δt n)) (w (timeGrid Δt n)) (φ_t (timeGrid Δt n))) :
    let E₁ := projectedErrorState P hs Δt u u_t u_tt φ w seq n
    let E₀ := projectedErrorState P hs Δt u u_t u_tt φ w seq (n - 1)
    let τ_u := ritzTruncError P hs Δt u u_t n; let τ_ut := ritzTruncError P hs Δt u_t u_tt n
    let τ_φ := ritzTruncError P hs Δt φ φ_t n
    let tn := timeGrid Δt n; let tp := timeGrid Δt (n - 1)
    let η₁ := eq1ValResidual P hs u_tt tn; let η₀ := eq1ValResidual P hs u_tt tp
    let g₁ := eq1GradResidual P hs φ tn; let g₀ := eq1GradResidual P hs φ tp
    let Hg := eq2GradResidual P hs u u_tt w tn; let Hv := eq2ValResidual P hs φ tn
    let η₃ := eq3ValResidual P hs Δt w w_t n; let g₃ := eq3GradResidual P hs φ_t tn
    let dv := backwardDiff Δt (E₁.2.1 : BeamH10 P.l) (E₀.2.1 : BeamH10 P.l)
    let dq := backwardDiff Δt (E₁.2.2.2.1 : BeamH10 P.l) (E₀.2.2.2.1 : BeamH10 P.l)
    linearErrorLHS P hs Δt E₀ E₁ + P.κ * ‖h10GradL P.l (E₁.2.2.2.2 : BeamH10 P.l)‖ ^ 2 +
      P.k * ‖h10ValL P.l (E₁.2.2.2.2 : BeamH10 P.l)‖ ^ 2 =
      ⟪η₁ + P.ρ • h10ValL P.l (τ_ut : BeamH10 P.l), h10ValL P.l (E₁.2.1 : BeamH10 P.l)⟫_ℝ +
      ⟪g₁, h10GradL P.l (E₁.2.1 : BeamH10 P.l)⟫_ℝ +
      ⟪P.μ • h10GradL P.l (τ_u : BeamH10 P.l) + P.b • h10ValL P.l (τ_φ : BeamH10 P.l),
        h10GradL P.l (E₁.1 : BeamH10 P.l)⟫_ℝ +
      ⟪(P.J / P.b) • backwardDiff Δt η₁ η₀ + P.J • h10GradL P.l (τ_φ : BeamH10 P.l),
        h10ValL P.l (E₁.2.2.1 : BeamH10 P.l)⟫_ℝ +
      (P.J * P.μ / P.b) * ⟪h10GradL P.l (τ_ut : BeamH10 P.l),
        h10GradL P.l (E₁.2.1 : BeamH10 P.l)⟫_ℝ +
      P.δ * ⟪h10GradL P.l (τ_φ : BeamH10 P.l), h10GradL P.l (E₁.2.2.2.1 : BeamH10 P.l)⟫_ℝ +
      ⟪P.ξ • h10ValL P.l (τ_φ : BeamH10 P.l) + P.b • h10GradL P.l (τ_u : BeamH10 P.l),
        h10ValL P.l (E₁.2.2.2.1 : BeamH10 P.l)⟫_ℝ +
      ⟪η₃, h10ValL P.l (E₁.2.2.2.2 : BeamH10 P.l)⟫_ℝ +
      ⟪g₃, h10GradL P.l (E₁.2.2.2.2 : BeamH10 P.l)⟫_ℝ +
      ((P.J * P.μ / P.b) * ⟪h10GradL P.l (τ_u : BeamH10 P.l), h10GradL P.l (τ_ut : BeamH10 P.l)⟫_ℝ -
        (P.J / P.b) * ⟪backwardDiff Δt g₁ g₀, h10GradL P.l (τ_ut : BeamH10 P.l)⟫_ℝ -
        ⟪Hg, h10GradL P.l (τ_φ : BeamH10 P.l)⟫_ℝ - ⟪Hv, h10ValL P.l (τ_φ : BeamH10 P.l)⟫_ℝ) -
      (P.J * P.μ / P.b) * ⟪h10GradL P.l (τ_u : BeamH10 P.l), h10GradL P.l dv⟫_ℝ +
      (P.J / P.b) * ⟪backwardDiff Δt g₁ g₀, h10GradL P.l dv⟫_ℝ +
      ⟪Hg, h10GradL P.l dq⟫_ℝ + ⟪Hv, h10ValL P.l dq⟫_ℝ := by
  intro E₁ E₀ τ_u τ_ut τ_φ tn tp η₁ η₀ g₁ g₀ Hg Hv η₃ g₃ dv dq
  have hstep : IsDiscreteStepNP P hs Δt (seq (n - 1)) (seq n) := by
    have h := htraj.2 (n - 1) (by omega); rwa [Nat.sub_add_cancel hn1] at h
  have heff1 : effectiveAccel P hs seq n = (seq n).2.2.1 :=
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  let qHat := porosityRateError P hs Δt φ_t seq n
  have hkin_e : backwardDiff Δt E₁.1 E₀.1 = E₁.2.1 + τ_u :=
    kinematic_err_sub P hs Δt hstep.kinematic_u
  have hkin_v : backwardDiff Δt E₁.2.1 E₀.2.1 = E₁.2.2.1 + τ_ut := by
    change backwardDiff Δt ((seq n).2.1 - ritzProjOntoL P hs (u_t tn))
        ((seq (n - 1)).2.1 - ritzProjOntoL P hs (u_t tp)) =
      (effectiveAccel P hs seq n - ritzProjOntoL P hs (u_tt tn)) + τ_ut
    rw [heff1]; exact kinematic_err_sub P hs Δt hstep.kinematic_uHat
  have hkin_q : backwardDiff Δt E₁.2.2.2.1 E₀.2.2.2.1 = qHat + τ_φ :=
    kinematic_err_sub P hs Δt rfl
  have hc_curr := isDiscreteEq1Compatible_effectiveAccel P hs htraj hnN
  have hc_prev := isDiscreteEq1Compatible_effectiveAccel P hs htraj (by omega : n - 1 ≤ N)
  have hs1_v := stationary_error_eq1 P hs (u_t := u_t) (w := w) hc_curr heq1_curr E₁.2.1.2
  have hs1_z := stationary_error_eq1 P hs (u_t := u_t) (w := w) hc_curr heq1_curr E₁.2.2.1.2
  have hs1_zp := stationary_error_eq1 P hs (u_t := u_t) (w := w) hc_prev heq1_prev E₁.2.2.1.2
  have hj := error_step2_jTerm_eq P hs Δt hkin_e hkin_v hkin_q hs1_z hs1_zp
  have hd2 := hstep.eq2 (qHat : BeamH10 P.l) qHat.2
  rw [← coe_backwardDiff_submodule, ← hstep.kinematic_uHat, ← heff1] at hd2
  have heq2 := stationary_error_eq2 P hs qHat.2 hd2 heq2_curr
  have heq3 := step_error_eq3 P hs hstep heq3_curr
  have hdc : ⟪h10GradL P.l (E₁.2.2.2.2 : BeamH10 P.l), h10ValL P.l (qHat : BeamH10 P.l)⟫_ℝ +
      ⟪h10GradL P.l (qHat : BeamH10 P.l), h10ValL P.l (E₁.2.2.2.2 : BeamH10 P.l)⟫_ℝ = 0 := by
    rw [real_inner_comm (h10ValL P.l (qHat : BeamH10 P.l)),
      inner_h10Val_h10Grad_eq_neg P.l_pos (qHat : BeamH10 P.l) (E₁.2.2.2.2 : BeamH10 P.l),
      neg_add_cancel]
  have he2_tφ := hk_sub_apply hkin_q (h10ValL P.l)
  have he2_gq := hk_sub_apply hkin_q (h10GradL P.l)
  have he2_e := hk_sub_apply hkin_e (h10GradL P.l)
  have he2_v := hk_sub_apply hkin_v (h10ValL P.l)
  have he2_gv := hk_sub_apply hkin_v (h10GradL P.l)
  have hdg : ⟪backwardDiff Δt g₁ g₀, h10GradL P.l (E₁.2.2.1 : BeamH10 P.l)⟫_ℝ =
      ⟪backwardDiff Δt g₁ g₀, h10GradL P.l dv⟫_ℝ -
        ⟪backwardDiff Δt g₁ g₀, h10GradL P.l (τ_ut : BeamH10 P.l)⟫_ℝ := by
    rw [he2_gv, inner_sub_right]
  have hrhs := steps1234_abstract_ring (rfl : linearErrorLHS P hs Δt E₀ E₁ = _) hs1_v
    (isub_l he2_v _) (isub_rc he2_e _) (isub_r he2_e _) hj heq2 (isub_rc he2_gq _)
    (isub_r he2_tφ _) (isub_rc he2_tφ _) (isub_r' he2_gq Hg) (isub_r' he2_tφ Hv) heq3 hdc hdg
  simp only [inner_add_left, real_inner_smul_left]; exact hrhs

end Papers.arxiv_2205_04337
