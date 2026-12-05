module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julián López-Gómez, Eduardo
   Muñoz-Hernández, Fabio Zanolin, "Subharmonic solutions for a class of predator-prey models
   with degenerate weights in periodic environments", arXiv:2212.11280 (v1),
   https://arxiv.org/abs/2212.11280. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Dynamics.Topological.StretchingAlongPaths
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2212_11280.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Annular Oriented Rectangles, Polar Angle Lifts, and Twist-Shear Stretching

Coin-tossing chaos equivalence, continuous ODE polar angle lifts
`odePolarAngle`, outer small-winding bounds, oriented annular rectangles `annularFirstQuadRect`
and `annularFourthQuadRect`, twist-shear stretching lemmas, and autonomous Volterra energy
conservation (`\label{sec3}`–`\label{sec3.2}` of `arXiv:2212.11280v1`, `LG-MH-Z4.tex`). -/

@[expose] public section
namespace Papers.arxiv_2212_11280
open Dynamics Function intervalIntegral Metric Real Set Topology

/-! ### 1. Equivalence of Coin-Tossing Chaos and Two-Stage Stretching -/
/-- Equivalence between `InducesChaoticDynamics` and `Dynamics.InducesCoinTossingChaos`. -/
theorem inducesChaoticDynamics_iff_coinTossingChaos {ℓ : ℕ} {Φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    {Q : Set (ℝ × ℝ)} : InducesChaoticDynamics ℓ Φ Q ↔ Dynamics.InducesCoinTossingChaos ℓ Φ Q := by
  rw [inducesChaoticDynamics_iff, Dynamics.inducesCoinTossingChaos_iff]
/-- Two-stage stretching `Φ₁ : Q ↝^ℓ R` and `Φ₂ : R ↝ Q` implies coin-tossing chaotic dynamics
and minimal-period orbits for `Φ₁.trans Φ₂` on `Q.carrier`. -/
theorem inducesChaoticDynamics_comp_of_stretchesAlongMulti {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {K : Fin ℓ → Set (ℝ × ℝ)} {Φ₁ Φ₂ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {Q R : OrientedRect (ℝ × ℝ)}
    (h₁ : StretchesAlongMulti ℓ K (⇑Φ₁) Q R) (h₂ : StretchesAlong (⇑Φ₂) R Q) :
    InducesChaoticDynamics ℓ (Φ₁.trans Φ₂) Q.carrier ∧ ∀ k : ℕ, 1 ≤ k → ∀ s : ℤ → Fin ℓ,
      (∀ i : ℤ, s (i + (k : ℤ)) = s i) → (∀ d : ℕ, 1 ≤ d → d < k → ∃ i : ℤ, s (i + (d : ℤ)) ≠ s i) →
      ∃ z ∈ Q.carrier, ((Φ₁.trans Φ₂) ^ (k : ℤ)) z = z ∧
        ∀ d : ℕ, 1 ≤ d → d < k → ((Φ₁.trans Φ₂) ^ (d : ℤ)) z ≠ z :=
  let hc := inducesChaoticDynamics_iff_coinTossingChaos.mpr
    (inducesCoinTossingChaos_comp_of_stretchesAlongMulti hℓ h₁ h₂)
  ⟨hc, fun _ hk s hp hm ↦ exists_minimalPeriod_of_inducesChaoticDynamics hc hk s hp hm⟩

/-! ### 2. Continuous ODE Polar Angle Lift and Outer Small-Winding Bound -/
/-- Euclidean radial distance `√(p.1 ^ 2 + p.2 ^ 2)` of `p : ℝ × ℝ` from the origin. -/
noncomputable def euclidRad (p : ℝ × ℝ) : ℝ := √(p.1 ^ 2 + p.2 ^ 2)
theorem euclidRad_def (p : ℝ × ℝ) : euclidRad p = √(p.1 ^ 2 + p.2 ^ 2) := rfl
@[simp] theorem euclidRad_zero : euclidRad (0, 0) = 0 := by simp [euclidRad]
/-- Continuity of the Euclidean radial distance `euclidRad`. -/
theorem continuous_euclidRad : Continuous euclidRad := by unfold euclidRad; fun_prop
/-- Sum of squares `p.1 ^ 2 + p.2 ^ 2` is strictly positive iff `p ≠ (0, 0)`. -/
theorem sum_sq_pos_iff {p : ℝ × ℝ} : 0 < p.1 ^ 2 + p.2 ^ 2 ↔ p ≠ (0, 0) :=
  ⟨fun h h0 ↦ by simp [h0] at h, fun h ↦ (ne_or_eq p.1 0).elim
    (fun h1 ↦ add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h1) (sq_nonneg _))
    fun h1 ↦ add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero fun h2 ↦ h (Prod.ext h1 h2))⟩
/-- `euclidRad p` is strictly positive if and only if `p ≠ (0, 0)`. -/
theorem euclidRad_pos_iff {p : ℝ × ℝ} : 0 < euclidRad p ↔ p ≠ (0, 0) :=
  sqrt_pos.trans sum_sq_pos_iff
/-- Sup-norm bound `‖p‖ ≤ euclidRad p`. -/
theorem norm_le_euclidRad (p : ℝ × ℝ) : ‖p‖ ≤ euclidRad p :=
  max_le (by rw [Real.norm_eq_abs, ← sqrt_sq_eq_abs]; exact sqrt_le_sqrt (by nlinarith))
    (by rw [Real.norm_eq_abs, ← sqrt_sq_eq_abs]; exact sqrt_le_sqrt (by nlinarith))
/-- Euclidean-to-sup-norm bound `euclidRad p ≤ 2 * ‖p‖`. -/
theorem euclidRad_le_two_mul_norm (p : ℝ × ℝ) : euclidRad p ≤ 2 * ‖p‖ := by
  have h1 : |p.1| ≤ ‖p‖ := le_max_left _ _; have h2 : |p.2| ≤ ‖p‖ := le_max_right _ _
  rw [euclidRad, ← sqrt_sq (show 0 ≤ 2 * ‖p‖ by positivity)]
  exact sqrt_le_sqrt (by nlinarith [sq_abs p.1, sq_abs p.2, abs_nonneg p.1, abs_nonneg p.2])
/-- Instantaneous counterclockwise angular velocity along `generalPlanarField lam α β f g`. -/
noncomputable def polarAngVel (lam : ℝ) (α β f g : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  lam * (β t * p.1 * g p.1 + α t * p.2 * f p.2) / (p.1 ^ 2 + p.2 ^ 2)
theorem polarAngVel_def (lam : ℝ) (α β f g : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) : polarAngVel lam α β f g t
    p = lam * (β t * p.1 * g p.1 + α t * p.2 * f p.2) / (p.1 ^ 2 + p.2 ^ 2) := rfl
/-- Nonnegativity of `polarAngVel` everywhere on `ℝ × ℝ` for nonnegative weights. -/
theorem polarAngVel_nonneg {lam : ℝ} {α β f g : ℝ → ℝ} (hlam : 0 ≤ lam) (hα_nn : ∀ s, 0 ≤ α s)
    (hβ_nn : ∀ s, 0 ≤ β s) (hfg : AdmissibleNonlinearities f g) (t : ℝ) (p : ℝ × ℝ) :
    0 ≤ polarAngVel lam α β f g t p := by
  have h1 : 0 ≤ p.1 * g p.1 :=
    (eq_or_ne p.1 0).elim (by simp +contextual) fun h ↦ by linarith [(hfg.2.2.2.2.2.2.1 p.1 h).2]
  have h2 : 0 ≤ p.2 * f p.2 :=
    (eq_or_ne p.2 0).elim (by simp +contextual) fun h ↦ by linarith [(hfg.2.2.2.2.2.2.1 p.2 h).1]
  have := hα_nn t; have := hβ_nn t
  exact div_nonneg (mul_nonneg hlam (by nlinarith)) (by positivity)
/-- Continuous ODE polar-angle lift starting from `θ₀` at `t = 0`. -/
noncomputable def odePolarAngle (lam : ℝ) (α β f g : ℝ → ℝ) (θ₀ : ℝ) (z₀ : ℝ × ℝ) (t : ℝ) : ℝ :=
  θ₀ + ∫ s in (0 : ℝ)..t, polarAngVel lam α β f g s (planarFlow lam α β f g 0 s z₀)
theorem odePolarAngle_def (lam : ℝ) (α β f g : ℝ → ℝ) (θ₀ : ℝ) (z₀ : ℝ × ℝ) (t : ℝ) :
    odePolarAngle lam α β f g θ₀ z₀ t =
      θ₀ + ∫ s in (0 : ℝ)..t, polarAngVel lam α β f g s (planarFlow lam α β f g 0 s z₀) := rfl
@[simp] theorem odePolarAngle_zero (lam : ℝ) (α β f g : ℝ → ℝ) (θ₀ : ℝ) (z₀ : ℝ × ℝ) :
    odePolarAngle lam α β f g θ₀ z₀ 0 = θ₀ := by simp [odePolarAngle]
/-- Principal polar angle `arccos (p.1 / euclidRad p) ∈ [0, π / 2]` on the first quadrant. -/
noncomputable def initFirstQuadAngle (p : ℝ × ℝ) : ℝ := arccos (p.1 / euclidRad p)
theorem initFirstQuadAngle_def (p : ℝ × ℝ) :
    initFirstQuadAngle p = arccos (p.1 / euclidRad p) := rfl
/-- On the punctured first quadrant, `initFirstQuadAngle p ∈ [0, π / 2]` recovers `p`. -/
theorem initFirstQuadAngle_spec {p : ℝ × ℝ} (hx : 0 ≤ p.1) (hy : 0 ≤ p.2) (hp : p ≠ (0, 0)) :
    initFirstQuadAngle p ∈ Icc 0 (π / 2) ∧
      p = (euclidRad p * cos (initFirstQuadAngle p), euclidRad p * sin (initFirstQuadAngle p)) := by
  have hρ : 0 < euclidRad p := euclidRad_pos_iff.mpr hp
  have hr2 : euclidRad p ^ 2 = p.1 ^ 2 + p.2 ^ 2 := sq_sqrt (by positivity)
  have h1 : p.1 / euclidRad p ≤ 1 :=
    (div_le_one hρ).mpr ((le_abs_self p.1).trans ((le_max_left _ _).trans (norm_le_euclidRad p)))
  have hsq : euclidRad p ^ 2 * (1 - (p.1 / euclidRad p) ^ 2) = p.2 ^ 2 := by
    field_simp [hρ.ne']; nlinarith
  exact ⟨⟨arccos_nonneg _, arccos_le_pi_div_two.mpr (div_nonneg hx hρ.le)⟩, Prod.ext
    (by rw [initFirstQuadAngle, cos_arccos (by linarith [div_nonneg hx hρ.le]) h1,
      mul_div_cancel₀ _ hρ.ne'])
    (by rw [initFirstQuadAngle, sin_arccos, ← sqrt_sq hρ.le, ← sqrt_mul (sq_nonneg _),
      sqrt_sq hρ.le, hsq, sqrt_sq hy])⟩
/-- Compactness of a closed preimage inside a compact set. -/
theorem isCompact_sep {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    {K : Set X} (hK : IsCompact K) {φ : X → Y} (hφ : ContinuousOn φ K) {C : Set Y}
    (hC : IsClosed C) : IsCompact {x ∈ K | φ x ∈ C} := by
  change IsCompact (K ∩ φ ⁻¹' C)
  exact hK.of_isClosed_subset (hφ.preimage_isClosed_of_isClosed hK.isClosed hC) inter_subset_left
/-- Last time `t₀ ∈ [u, v]` where continuous `φ` satisfies `φ t₀ = a` before staying `≥ a`. -/
theorem exists_last_le {a u v : ℝ} (huv : u ≤ v) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc u v))
    (hu : φ u ≤ a) (hv : a ≤ φ v) : ∃ t₀ ∈ Icc u v, φ t₀ = a ∧ ∀ t ∈ Icc t₀ v, a ≤ φ t := by
  let S : Set ℝ := {t ∈ Icc u v | φ t ≤ a}
  have hS : IsCompact S := isCompact_sep isCompact_Icc hφ isClosed_Iic
  have hm : sSup S ∈ S := hS.sSup_mem ⟨u, ⟨le_rfl, huv⟩, hu⟩
  have hgt : ∀ t ∈ Ioc (sSup S) v, a < φ t := fun t ht ↦ lt_of_not_ge fun hle ↦
    not_le_of_gt ht.1 (le_csSup hS.bddAbove ⟨⟨hm.1.1.trans ht.1.le, ht.2⟩, hle⟩)
  have heq : φ (sSup S) = a := le_antisymm hm.2 (by_contra fun hnot ↦
    let ⟨t', ht'⟩ := intermediate_value_Icc hm.1.2 (hφ.mono (Icc_subset_Icc_left hm.1.1))
      ⟨(lt_of_not_ge hnot).le, hv⟩
    hnot ((le_antisymm (le_csSup hS.bddAbove ⟨⟨hm.1.1.trans ht'.1.1, ht'.1.2⟩, ht'.2.le⟩)
      ht'.1.1) ▸ ht'.2.ge))
  exact ⟨sSup S, hm.1, heq,
    fun t ht ↦ (eq_or_lt_of_le ht.1).elim (· ▸ heq.ge) fun h ↦ (hgt t ⟨h, ht.2⟩).le⟩
/-- Subinterval `[t₀, t₁] ⊆ [u, v]` of first upward crossing across `[a, b]`. -/
theorem exists_crossing_up {a b u v : ℝ} (hab : a ≤ b) (huv : u ≤ v) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc u v)) (hu : φ u ≤ a) (hv : b ≤ φ v) :
    ∃ t₀ t₁ : ℝ, u ≤ t₀ ∧ t₀ ≤ t₁ ∧ t₁ ≤ v ∧ (∀ t ∈ Icc t₀ t₁, φ t ∈ Icc a b) ∧
      φ t₀ = a ∧ φ t₁ = b := by
  obtain ⟨t₀, ht₀, hφ₀, hge_a⟩ := exists_last_le huv hφ hu (hab.trans hv)
  obtain ⟨s₁, hs₁, hs₁_eq, hs₁_ge⟩ := exists_last_le (a := -b) (φ := fun s ↦ -φ (-s))
    (neg_le_neg ht₀.2) (((hφ.mono (Icc_subset_Icc_left ht₀.1)).comp continuous_neg.continuousOn
      fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩).neg)
    (by rw [neg_neg]; linarith) (by rw [neg_neg, hφ₀]; linarith)
  refine ⟨t₀, -s₁, ht₀.1, by linarith [hs₁.2], by linarith [hs₁.1], fun t ht ↦
    ⟨hge_a t ⟨ht.1, ht.2.trans (by linarith [hs₁.1])⟩, ?_⟩, hφ₀, by linarith⟩
  have hm := hs₁_ge (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩; rw [neg_neg] at hm; linarith
/-- Subinterval `[t₀, t₁] ⊆ [u, v]` of downward crossing across `[a, b]`. -/
theorem exists_crossing_down {a b u v : ℝ} (hab : a ≤ b) (huv : u ≤ v) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc u v)) (hu : b ≤ φ u) (hv : φ v ≤ a) :
    ∃ t₀ t₁ : ℝ, u ≤ t₀ ∧ t₀ ≤ t₁ ∧ t₁ ≤ v ∧ (∀ t ∈ Icc t₀ t₁, φ t ∈ Icc a b) ∧
      φ t₀ = b ∧ φ t₁ = a :=
  let ⟨t₀, t₁, h1, h2, h3, hm, h0, h1'⟩ := exists_crossing_up
    (φ := fun t ↦ -φ t) (neg_le_neg hab) huv hφ.neg (neg_le_neg hu) (neg_le_neg hv)
  ⟨t₀, t₁, h1, h2, h3, fun t ht ↦ ⟨by linarith [(hm t ht).2], by linarith [(hm t ht).1]⟩,
    by linarith, by linarith⟩
private lemma mvtAbs {g g' : ℝ → ℝ} {C u v s₁ s₂ : ℝ} (hd : ∀ s, HasDerivAt g (g' s) s)
    (hbd : ∀ s ∈ Icc u v, |g' s| ≤ C) (hs₁ : s₁ ∈ Icc u v) (hs₂ : s₂ ∈ Icc u v) :
    |g s₂ - g s₁| ≤ C * |s₂ - s₁| := by
  simpa [Real.norm_eq_abs] using (convex_Icc u v).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (hd s).hasDerivWithinAt) (fun s hs ↦ by simpa [Real.norm_eq_abs] using hbd s hs)
    hs₁ hs₂
section NonnegFlowProps
variable {lam : ℝ} {α β f g : ℝ → ℝ} (hlam : 0 ≤ lam) (hα : Continuous α) (hβ : Continuous β)
  (hα_nn : ∀ s, 0 ≤ α s) (hβ_nn : ∀ s, 0 ≤ β s) (hfg : AdmissibleNonlinearities f g)
include hlam hα hβ hα_nn hβ_nn hfg
/-- Componentwise ODE derivatives along `planarFlow`. -/
theorem hasDerivAt_planarFlow_fst_snd (t₀ : ℝ) (z₀ : ℝ × ℝ) (s : ℝ) :
    HasDerivAt (fun u ↦ (planarFlow lam α β f g t₀ u z₀).1)
      (-lam * α s * f (planarFlow lam α β f g t₀ s z₀).2) s ∧
    HasDerivAt (fun u ↦ (planarFlow lam α β f g t₀ u z₀).2)
      (lam * β s * g (planarFlow lam α β f g t₀ s z₀).1) s :=
  let hz := hasDerivAt_planarFlow hlam hα hβ hα_nn hβ_nn hfg t₀ z₀ s
  ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hz,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hz⟩
/-- Equilibrium uniqueness: a trajectory of `planarFlow` hits `(0, 0)` iff it starts at `(0, 0)`. -/
theorem planarFlow_eq_zero_iff (t₀ t : ℝ) (z₀ : ℝ × ℝ) :
    planarFlow lam α β f g t₀ t z₀ = (0, 0) ↔ z₀ = (0, 0) :=
  ⟨fun h ↦ by rw [← planarFlow_init lam α β f g t₀ z₀,
      ← planarFlow_comp hlam hα hβ hα_nn hβ_nn hfg t₀ t t₀ z₀, h,
      planarFlow_zero hα hβ hfg.1 hfg.2.1 hfg.2.2.1 hfg.2.2.2.1],
   fun h ↦ by rw [h, planarFlow_zero hα hβ hfg.1 hfg.2.1 hfg.2.2.1 hfg.2.2.2.1]⟩
/-- Joint continuity of `(t, z₀) ↦ planarFlow lam α β f g t₀ t z₀` on `ℝ × (ℝ × ℝ)`. -/
theorem continuous_uncurry_planarFlow (t₀ : ℝ) :
    Continuous (fun q : ℝ × (ℝ × ℝ) ↦ planarFlow lam α β f g t₀ q.1 q.2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨t₁, w₀⟩; rw [Metric.continuousAt_iff]; intro ε hε
  let a := min t₀ t₁ - 1; let b := max t₀ t₁ + 1; let R := planarAprBound lam α β f g a b (‖w₀‖ + 1)
  let M₁ := lam * supAbsIcc α a b * supAbsIcc f (-R) R
  let M₂ := lam * supAbsIcc β a b * supAbsIcc g (-R) R; let M := M₁ + M₂ + 1
  have hM₁ : 0 ≤ M₁ :=
    mul_nonneg (mul_nonneg hlam (supAbsIcc_nonneg _ _ _)) (supAbsIcc_nonneg _ _ _)
  have hM₂ : 0 ≤ M₂ :=
    mul_nonneg (mul_nonneg hlam (supAbsIcc_nonneg _ _ _)) (supAbsIcc_nonneg _ _ _)
  have hM : 0 < M := by linarith
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp
    ((continuous_planarFlow hlam hα hβ hα_nn hβ_nn hfg t₀ t₁).continuousAt (x := w₀))
    (ε / 2) (half_pos hε)
  refine ⟨min (min 1 δ₁) (ε / 2 / M), lt_min (lt_min zero_lt_one hδ₁_pos)
    (div_pos (half_pos hε) hM), fun ⟨t, z₀⟩ hd ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hd
  have ht1 : |t - t₁| < 1 := by
    simpa [Real.dist_eq] using hd.1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hzb : ‖z₀‖ ≤ ‖w₀‖ + 1 := by
    have : ‖z₀ - w₀‖ < 1 := by
      simpa [dist_eq_norm] using hd.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    linarith [norm_sub_norm_le z₀ w₀]
  have hsub : uIcc t₁ t ⊆ Icc a b := uIcc_subset_Icc
    ⟨by linarith [min_le_right t₀ t₁], by linarith [le_max_right t₀ t₁]⟩
    ⟨by linarith [min_le_right t₀ t₁, (abs_lt.mp ht1).1],
      by linarith [le_max_right t₀ t₁, (abs_lt.mp ht1).2]⟩
  let γ := fun s ↦ planarFlow lam α β f g t₀ s z₀
  have hbm {w φ : ℝ → ℝ} {s x : ℝ} (hwc : Continuous w) (hφc : Continuous φ) (hs : s ∈ Icc a b)
      (hx : |x| ≤ R) : lam * |w s| * |φ x| ≤ lam * supAbsIcc w a b * supAbsIcc φ (-R) R :=
    mul_le_mul (mul_le_mul_of_nonneg_left (le_supAbsIcc hwc hs) hlam)
      (le_supAbsIcc hφc (abs_le.mp hx)) (abs_nonneg _) (mul_nonneg hlam (supAbsIcc_nonneg _ _ _))
  have hmvt : ‖γ t - γ t₁‖ ≤ M * |t - t₁| := by
    simpa [Real.norm_eq_abs] using
      (convex_Icc (min t₁ t) (max t₁ t)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s _ ↦ (hasDerivAt_planarFlow hlam hα hβ hα_nn hβ_nn hfg t₀ z₀ s).hasDerivWithinAt)
        (fun s hs ↦ by
          have hγR := norm_planarFlow_le_planarAprBound (t₀ := t₀) hlam hα hβ hα_nn hβ_nn hfg
            ⟨by linarith [min_le_left t₀ t₁], by linarith [le_max_left t₀ t₁]⟩ (hsub hs) hzb
          rw [generalPlanarField_apply]
          refine max_le ?_ ?_ <;> dsimp only <;> rw [Real.norm_eq_abs]
          · rw [neg_mul, neg_mul, abs_neg, abs_mul, abs_mul, abs_of_nonneg hlam]
            linarith [hbm hα hfg.1.continuous (hsub hs) ((le_max_right _ _).trans hγR)]
          · rw [abs_mul, abs_mul, abs_of_nonneg hlam]
            linarith [hbm hβ hfg.2.1.continuous (hsub hs) ((le_max_left _ _).trans hγR)])
        (left_mem_uIcc (a := t₁) (b := t)) (right_mem_uIcc (a := t₁) (b := t))
  have h1 : |t - t₁| < ε / 2 / M := by simpa [Real.dist_eq] using hd.1.trans_le (min_le_right _ _)
  have ht_half := (mul_lt_mul_of_pos_left h1 hM).trans_eq (mul_div_cancel₀ _ hM.ne')
  have hz_half := hδ₁ (hd.2.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  exact (dist_triangle (γ t) (γ t₁) _).trans_lt (by rw [dist_eq_norm]; linarith)
private lemma contAngProd : Continuous (fun p : {z₀ : ℝ × ℝ // z₀ ≠ (0, 0)} × ℝ ↦
    polarAngVel lam α β f g p.2 (planarFlow lam α β f g 0 p.2 p.1.1)) := by
  have hfc : Continuous (fun p : {z₀ : ℝ × ℝ // z₀ ≠ (0, 0)} × ℝ ↦
      planarFlow lam α β f g 0 p.2 p.1.1) :=
    (continuous_uncurry_planarFlow hlam hα hβ hα_nn hβ_nn hfg 0).comp
      (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
  have hne : ∀ p : {z₀ : ℝ × ℝ // z₀ ≠ (0, 0)} × ℝ, (planarFlow lam α β f g 0 p.2 p.1.1).1 ^ 2 +
      (planarFlow lam α β f g 0 p.2 p.1.1).2 ^ 2 ≠ 0 := fun p ↦ (sum_sq_pos_iff.mpr
    ((planarFlow_eq_zero_iff hlam hα hβ hα_nn hβ_nn hfg 0 p.2 p.1.1).not.mpr p.1.2)).ne'
  have := hfg.1.continuous; have := hfg.2.1.continuous
  unfold polarAngVel; fun_prop (disch := assumption)
/-- Continuity of angular velocity along a non-equilibrium trajectory of `planarFlow`. -/
theorem continuous_polarAngVel_planarFlow {z₀ : ℝ × ℝ} (hz₀ : z₀ ≠ (0, 0)) :
    Continuous (fun s ↦ polarAngVel lam α β f g s (planarFlow lam α β f g 0 s z₀)) :=
  (contAngProd hlam hα hβ hα_nn hβ_nn hfg).comp
    ((continuous_const (y := (⟨z₀, hz₀⟩ : {w : ℝ × ℝ // w ≠ (0, 0)}))).prodMk continuous_id)
/-- Time-derivative of `odePolarAngle` equals `polarAngVel` along the trajectory. -/
theorem hasDerivAt_odePolarAngle {z₀ : ℝ × ℝ} (hz₀ : z₀ ≠ (0, 0)) (θ₀ t : ℝ) :
    HasDerivAt (odePolarAngle lam α β f g θ₀ z₀)
      (polarAngVel lam α β f g t (planarFlow lam α β f g 0 t z₀)) t :=
  (((continuous_polarAngVel_planarFlow hlam hα hβ hα_nn hβ_nn hfg hz₀).integral_hasStrictDerivAt
    0 t).hasDerivAt.const_add θ₀).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
/-- Counterclockwise monotonicity of `odePolarAngle` along every non-equilibrium trajectory. -/
theorem monotone_odePolarAngle {z₀ : ℝ × ℝ} (hz₀ : z₀ ≠ (0, 0)) (θ₀ : ℝ) :
    Monotone (odePolarAngle lam α β f g θ₀ z₀) :=
  monotone_of_deriv_nonneg (fun t ↦
    (hasDerivAt_odePolarAngle hlam hα hβ hα_nn hβ_nn hfg hz₀ θ₀ t).differentiableAt)
    fun t ↦ (hasDerivAt_odePolarAngle hlam hα hβ hα_nn hβ_nn hfg hz₀ θ₀ t).deriv ▸
      polarAngVel_nonneg hlam hα_nn hβ_nn hfg t _
/-- Exact polar coordinate representation of `planarFlow` via `euclidRad` and `odePolarAngle`. -/
theorem planarFlow_eq_euclidRad_polar {z₀ : ℝ × ℝ} (hz₀ : z₀ ≠ (0, 0)) {θ₀ : ℝ}
    (hinit : z₀ = (euclidRad z₀ * cos θ₀, euclidRad z₀ * sin θ₀)) (t : ℝ) :
    planarFlow lam α β f g 0 t z₀ =
      (euclidRad (planarFlow lam α β f g 0 t z₀) * cos (odePolarAngle lam α β f g θ₀ z₀ t),
       euclidRad (planarFlow lam α β f g 0 t z₀) * sin (odePolarAngle lam α β f g θ₀ z₀ t)) := by
  let z := fun s ↦ planarFlow lam α β f g 0 s z₀; let θ := odePolarAngle lam α β f g θ₀ z₀
  let r2 := fun s ↦ (z s).1 ^ 2 + (z s).2 ^ 2; let ρ := fun s ↦ √(r2 s)
  have hr2_pos (s : ℝ) : 0 < r2 s := sum_sq_pos_iff.mpr
    ((planarFlow_eq_zero_iff hlam hα hβ hα_nn hβ_nn hfg 0 s z₀).not.mpr hz₀)
  have hρ_pos (s : ℝ) : 0 < ρ s := sqrt_pos.mpr (hr2_pos s)
  let A := fun s ↦ ((z s).1 * cos (θ s) + (z s).2 * sin (θ s)) / ρ s
  let B := fun s ↦ (-(z s).1 * sin (θ s) + (z s).2 * cos (θ s)) / ρ s
  have hdAB (s : ℝ) : HasDerivAt A 0 s ∧ HasDerivAt B 0 s := by
    obtain ⟨hx, hy⟩ := hasDerivAt_planarFlow_fst_snd hlam hα hβ hα_nn hβ_nn hfg 0 z₀ s
    set x' := -lam * α s * f (z s).2; set y' := lam * β s * g (z s).1
    have hθ : HasDerivAt θ (((z s).1 * y' - (z s).2 * x') / r2 s) s :=
      (hasDerivAt_odePolarAngle hlam hα hβ hα_nn hβ_nn hfg hz₀ θ₀ s).congr_deriv
        (by dsimp only [polarAngVel, x', y', r2]; ring)
    have hρ : HasDerivAt ρ ((2 * (z s).1 * x' + 2 * (z s).2 * y') / (2 * ρ s)) s :=
      (((hx.fun_mul hx).fun_add (hy.fun_mul hy)).congr_of_eventuallyEq
        (.of_forall fun u ↦ by dsimp [r2]; ring) |>.congr_deriv (by ring)).sqrt (hr2_pos s).ne'
    have hr2_ne := (hr2_pos s).ne'; have hρ_ne := (hρ_pos s).ne'
    refine ⟨(((hx.fun_mul hθ.cos).fun_add (hy.fun_mul hθ.sin)).div hρ hρ_ne).congr_deriv ?_,
      (((hx.fun_neg.fun_mul hθ.sin).fun_add (hy.fun_mul hθ.cos)).div hρ hρ_ne).congr_deriv ?_⟩ <;>
      (dsimp only [r2, z] at hr2_ne ⊢; field_simp [hr2_ne, hρ_ne]
       rw [sq_sqrt (hr2_pos s).le]; ring)
  set r0 := euclidRad z₀; have hz1 : z₀.1 = r0 * cos θ₀ := congrArg Prod.fst hinit
  have hz2 : z₀.2 = r0 * sin θ₀ := congrArg Prod.snd hinit
  have hr0_ne : r0 ≠ 0 := (euclidRad_pos_iff.mpr hz₀).ne'
  have hρ0 : ρ 0 = r0 := by simp [ρ, r2, z, r0, euclidRad]
  have hA0 : A 0 = 1 := by
    dsimp [A]; rw [hρ0, show z 0 = z₀ from planarFlow_init ..,
      show θ 0 = θ₀ from odePolarAngle_zero .., hz1, hz2]
    field_simp [hr0_ne]; exact cos_sq_add_sin_sq θ₀
  have hB0 : B 0 = 0 := by
    dsimp [B]; rw [hρ0, show z 0 = z₀ from planarFlow_init ..,
      show θ 0 = θ₀ from odePolarAngle_zero .., hz1, hz2]; ring
  have hAt : (z t).1 * cos (θ t) + (z t).2 * sin (θ t) = ρ t := by
    simpa using (div_eq_iff (hρ_pos t).ne').mp ((is_const_of_deriv_eq_zero
      (fun s ↦ (hdAB s).1.differentiableAt) (fun s ↦ (hdAB s).1.deriv) t 0).trans hA0)
  have hBt : -(z t).1 * sin (θ t) + (z t).2 * cos (θ t) = 0 :=
    (div_eq_zero_iff.mp ((is_const_of_deriv_eq_zero (fun s ↦ (hdAB s).2.differentiableAt)
      (fun s ↦ (hdAB s).2.deriv) t 0).trans hB0)).resolve_right (hρ_pos t).ne'
  have hc2 := cos_sq_add_sin_sq (θ t); change z t = (ρ t * cos (θ t), ρ t * sin (θ t))
  exact Prod.ext
    (by linear_combination (norm := ring_nf) cos (θ t) * hAt - sin (θ t) * hBt - (z t).1 * hc2)
    (by linear_combination (norm := ring_nf) sin (θ t) * hAt + cos (θ t) * hBt - (z t).2 * hc2)
/-- Continuity of `z₀ ↦ odePolarAngle lam α β f g (initFirstQuadAngle z₀) z₀ T₀` away from `0`. -/
theorem continuousOn_odePolarAngle_punctured (T₀ : ℝ) :
    ContinuousOn (fun z₀ ↦ odePolarAngle lam α β f g (initFirstQuadAngle z₀) z₀ T₀)
      {z₀ : ℝ × ℝ | z₀ ≠ (0, 0)} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hρ_ne : ∀ x : {z₀ : ℝ × ℝ // z₀ ≠ (0, 0)}, euclidRad x.1 ≠ 0 :=
    fun x ↦ (euclidRad_pos_iff.mpr x.2).ne'
  have hθ₀_c : Continuous (fun x : {z₀ : ℝ × ℝ // z₀ ≠ (0, 0)} ↦ initFirstQuadAngle x.1) := by
    unfold initFirstQuadAngle euclidRad; fun_prop (disch := assumption)
  exact hθ₀_c.add (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (contAngProd hlam hα hβ hα_nn hβ_nn hfg) 0 T₀)
/-- Outer small-winding bound: for every `r₀`, there exists `R₀ > r₀` such that every
first-quadrant point `z₀` on `euclidRad z₀ = R₀` has `odePolarAngle ... T₀ < 3 * π / 2`. -/
theorem exists_outerRadius_odePolarAngle_lt_three_pi_div_two {T₀ : ℝ} (hT₀ : 0 ≤ T₀) (r₀ : ℝ) :
    ∃ R₀ > r₀, ∀ z₀ : ℝ × ℝ, 0 ≤ z₀.1 → 0 ≤ z₀.2 → euclidRad z₀ = R₀ →
      odePolarAngle lam α β f g (initFirstQuadAngle z₀) z₀ T₀ < 3 * π / 2 := by
  obtain ⟨Bf, hBf0, hBf⟩ := hfg.2.2.2.2.2.2.2
  let Cx := lam * supAbsIcc α 0 T₀ * Bf; let N_lam := Cx * T₀
  have hCx : 0 ≤ Cx := by have := supAbsIcc_nonneg α 0 T₀; positivity
  let Cy := lam * supAbsIcc β 0 T₀ * supAbsIcc g (-N_lam) N_lam; let M_lam := Cy * T₀
  have hCy : 0 ≤ Cy := by
    have := supAbsIcc_nonneg β 0 T₀; have := supAbsIcc_nonneg g (-N_lam) N_lam; positivity
  let B_out := planarAprBound lam α β f g 0 T₀ M_lam; let R₀ := max (max r₀ 0) (2 * B_out) + 1
  have hR₀_pos : 0 < R₀ := by linarith [le_max_right r₀ 0, le_max_left (max r₀ 0) (2 * B_out)]
  refine ⟨R₀, by linarith [le_max_left r₀ 0, le_max_left (max r₀ 0) (2 * B_out)],
    fun z₀ hx₀ hy₀ hrad ↦ ?_⟩
  have hz₀_ne : z₀ ≠ (0, 0) := euclidRad_pos_iff.mp (hrad ▸ hR₀_pos)
  obtain ⟨hθ₀_Icc, hinit⟩ := initFirstQuadAngle_spec hx₀ hy₀ hz₀_ne
  let θ := odePolarAngle lam α β f g (initFirstQuadAngle z₀) z₀
  let z := fun s ↦ planarFlow lam α β f g 0 s z₀; by_contra! hge
  have hmono := monotone_odePolarAngle hlam hα hβ hα_nn hβ_nn hfg hz₀_ne (initFirstQuadAngle z₀)
  have hθc : Continuous θ := Differentiable.continuous fun t ↦
    (hasDerivAt_odePolarAngle hlam hα hβ hα_nn hβ_nn hfg hz₀_ne _ t).differentiableAt
  have hθ0 : θ 0 ≤ π := by
    change odePolarAngle lam α β f g (initFirstQuadAngle z₀) z₀ 0 ≤ π
    rw [odePolarAngle_zero]; linarith [hθ₀_Icc.2, pi_pos]
  obtain ⟨t₁, ht₁, ht₁_eq⟩ :=
    intermediate_value_Icc hT₀ hθc.continuousOn ⟨hθ0, by linarith [pi_pos]⟩
  obtain ⟨t₂, ht₂, ht₂_eq⟩ := intermediate_value_Icc ht₁.2
    (hθc.continuousOn.mono (Icc_subset_Icc_left ht₁.1)) ⟨by linarith [pi_pos], hge⟩
  have hpol (s : ℝ) : z s = (euclidRad (z s) * cos (θ s), euclidRad (z s) * sin (θ s)) :=
    planarFlow_eq_euclidRad_polar hlam hα hβ hα_nn hβ_nn hfg hz₀_ne hinit s
  have hy_np (s : ℝ) (hs : s ∈ Icc t₁ t₂) : (z s).2 ≤ 0 := by
    have hθs : θ s ∈ Icc π (3 * π / 2) := ⟨ht₁_eq ▸ hmono hs.1, ht₂_eq ▸ hmono hs.2⟩
    rw [hpol s, show sin (θ s) = -sin (θ s - π) by rw [sin_sub_pi]; ring]
    exact mul_nonpos_of_nonneg_of_nonpos (sqrt_nonneg _)
      (neg_nonpos.mpr (sin_nonneg_of_mem_Icc ⟨by linarith [hθs.1], by linarith [hθs.2, pi_pos]⟩))
  have hx2 : (z t₂).1 = 0 := by
    rw [hpol t₂, ht₂_eq, show (3 * π / 2 : ℝ) = π + π / 2 by ring,
      cos_add_pi_div_two, sin_pi, neg_zero, mul_zero]
  have hy1 : (z t₁).2 = 0 := by rw [hpol t₁, ht₁_eq]; simp
  have hsub0 : Icc t₁ t₂ ⊆ Icc 0 T₀ := Icc_subset_Icc ht₁.1 ht₂.2
  have hcoords (u : ℝ) := hasDerivAt_planarFlow_fst_snd hlam hα hβ hα_nn hβ_nn hfg 0 z₀ u
  have hx_bd (s : ℝ) (hs : s ∈ Icc t₁ t₂) : |(z s).1| ≤ N_lam := by
    have hmv := mvtAbs (fun u ↦ (hcoords u).1) (fun u hu ↦ by
      rw [neg_mul, neg_mul, abs_neg, abs_mul, abs_mul, abs_of_nonneg hlam]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (le_supAbsIcc hα (hsub0 hu)) hlam)
        (hBf _ (hy_np u hu)) (abs_nonneg _) (mul_nonneg hlam (supAbsIcc_nonneg _ _ _)))
      (right_mem_Icc.mpr ht₂.1) hs
    rw [hx2, sub_zero, abs_of_nonpos (sub_nonpos.mpr hs.2)] at hmv
    exact hmv.trans (mul_le_mul_of_nonneg_left (by linarith [ht₁.1, ht₂.2, hs.1]) hCx)
  have hy2 : |(z t₂).2| ≤ M_lam := by
    have hmv := mvtAbs (fun u ↦ (hcoords u).2) (fun u hu ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg hlam]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (le_supAbsIcc hβ (hsub0 hu)) hlam)
        (le_supAbsIcc hfg.2.1.continuous (abs_le.mp (hx_bd u hu))) (abs_nonneg _)
        (mul_nonneg hlam (supAbsIcc_nonneg _ _ _)))
      (left_mem_Icc.mpr ht₂.1) (right_mem_Icc.mpr ht₂.1)
    rw [hy1, sub_zero, abs_of_nonneg (sub_nonneg.mpr ht₂.1)] at hmv
    exact hmv.trans (mul_le_mul_of_nonneg_left (by linarith [ht₁.1, ht₂.2]) hCy)
  have hz0_bd : ‖z₀‖ ≤ B_out := by
    rw [show z₀ = planarFlow lam α β f g t₂ 0 (z t₂) by
      rw [planarFlow_comp hlam hα hβ hα_nn hβ_nn hfg, planarFlow_init]]
    exact norm_planarFlow_le_planarAprBound hlam hα hβ hα_nn hβ_nn hfg
      ⟨ht₁.1.trans ht₂.1, ht₂.2⟩ ⟨le_rfl, hT₀⟩ (max_le (by rw [hx2, norm_zero]; positivity) hy2)
  linarith [hrad ▸ euclidRad_le_two_mul_norm z₀, le_max_right (max r₀ 0) (2 * B_out)]
/-- Small-ball invariance on `[0, T₀]` for `planarFlow` near the equilibrium `(0, 0)`. -/
theorem exists_euclidRad_planarFlow_mem_box {T₀ δ : ℝ} (hδ : 0 < δ) :
    ∃ r₀ > 0, ∀ z₀ : ℝ × ℝ, euclidRad z₀ ≤ r₀ → ∀ t ∈ Icc 0 T₀,
      |(planarFlow lam α β f g 0 t z₀).1| ≤ δ ∧ |(planarFlow lam α β f g 0 t z₀).2| ≤ δ := by
  let F : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q ↦ planarFlow lam α β f g 0 q.1 q.2
  obtain ⟨u, v, _, hv_open, hu_sub, hv_sub, huv⟩ := generalized_tube_lemma
    (isCompact_Icc (a := 0) (b := T₀)) (isCompact_singleton (x := (0 : ℝ × ℝ)))
    (n := F ⁻¹' ball (0 : ℝ × ℝ) δ)
    (Metric.isOpen_ball.preimage (continuous_uncurry_planarFlow hlam hα hβ hα_nn hβ_nn hfg 0))
    fun q hq ↦ by
      have hq2 : q.2 = (0, 0) := mem_singleton_iff.mp hq.2
      simp [F, hq2, planarFlow_zero hα hβ hfg.1 hfg.2.1 hfg.2.2.1 hfg.2.2.2.1, hδ]
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hv_open 0 (hv_sub rfl)
  refine ⟨r₀ / 2, half_pos hr₀_pos, fun z₀ hz₀ t ht ↦ ?_⟩
  have hz_ball : z₀ ∈ ball (0 : ℝ × ℝ) r₀ := by
    rw [mem_ball, dist_zero_right]
    exact (norm_le_euclidRad z₀).trans_lt (hz₀.trans_lt (half_lt_self hr₀_pos))
  have hlt : ‖planarFlow lam α β f g 0 t z₀‖ < δ := by
    simpa [F, mem_preimage, mem_ball, dist_zero_right] using
      huv (show (t, z₀) ∈ u ×ˢ v from ⟨hu_sub ht, hr₀_sub hz_ball⟩)
  exact ⟨(le_max_left _ _).trans hlt.le, (le_max_right _ _).trans hlt.le⟩
end NonnegFlowProps

/-! ### 3. Oriented Annular Rectangles, Twist-Shear Stretching, and Volterra Energy -/
private lemma radNN {r a b u v : ℝ} (hr : 0 ≤ r) (ha : r ≤ a) (hab : a ≤ b) (hu : u ∈ Icc 0 1)
    (hv : v ∈ Icc 0 1) : 0 ≤ a + v * (b - a) ∧ 0 ≤ (a + v * (b - a)) ^ 2 - (u * r) ^ 2 :=
  ⟨by nlinarith [hv.1], by
    have : 0 ≤ u * r := mul_nonneg hu.1 hr
    have : u * r ≤ a + v * (b - a) := by nlinarith [hu.2, hv.1]
    nlinarith⟩
private lemma radSqSub {a b : ℝ} (ha0 : 0 ≤ a) (hab : 0 ≤ a ^ 2 - b ^ 2) :
    euclidRad (b, √(a ^ 2 - b ^ 2)) = a ∧ euclidRad (b, -√(a ^ 2 - b ^ 2)) = a := by
  have h : √(b ^ 2 + (√(a ^ 2 - b ^ 2)) ^ 2) = a := by rw [sq_sqrt hab, add_sub_cancel, sqrt_sq ha0]
  exact ⟨h, by simpa [euclidRad, neg_sq] using h⟩
/-- Oriented first-quadrant annular rectangle `Q̂(r₁, r₀, R₀)` (`leftSide` on `C_{r₀}`,
`rightSide` on `C_{R₀}`). -/
noncomputable def annularFirstQuadRect {r₁ r₀ R₀ : ℝ} (hr₁ : 0 < r₁) (hr₁₀ : r₁ ≤ r₀)
    (hr₀R : r₀ < R₀) : OrientedRect (ℝ × ℝ) where
  param p := (p.2 * r₁, √((r₀ + p.1 * (R₀ - r₀)) ^ 2 - (p.2 * r₁) ^ 2))
  continuousOn_param := by fun_prop
  injOn_param := by
    rintro ⟨s₁, τ₁⟩ ⟨hs₁, hτ₁⟩ ⟨s₂, τ₂⟩ ⟨hs₂, hτ₂⟩ heq
    have hτ : τ₁ = τ₂ := mul_right_cancel₀ hr₁.ne' (congrArg Prod.fst heq)
    obtain ⟨_, hsub1⟩ := radNN hr₁.le hr₁₀ hr₀R.le hτ₁ hs₁
    obtain ⟨_, hsub2⟩ := radNN hr₁.le hr₁₀ hr₀R.le hτ₂ hs₂
    have hsq := congrArg (· ^ 2) (congrArg Prod.snd heq)
    dsimp only at hsq; rw [sq_sqrt hsub1, sq_sqrt hsub2, hτ] at hsq
    have : r₀ + s₁ * (R₀ - r₀) = r₀ + s₂ * (R₀ - r₀) := by nlinarith
    exact Prod.ext (mul_right_cancel₀ (sub_pos.mpr hr₀R).ne' (by linarith)) hτ
/-- Membership characterization for `(annularFirstQuadRect hr₁ hr₁₀ hr₀R).carrier`. -/
theorem mem_annularFirstQuadRect_carrier {r₁ r₀ R₀ : ℝ} (hr₁ : 0 < r₁) (hr₁₀ : r₁ ≤ r₀)
    (hr₀R : r₀ < R₀) {p : ℝ × ℝ} : p ∈ (annularFirstQuadRect hr₁ hr₁₀ hr₀R).carrier ↔
      p.1 ∈ Icc 0 r₁ ∧ 0 ≤ p.2 ∧ euclidRad p ∈ Icc r₀ R₀ := by
  refine ⟨fun ⟨⟨s, τ⟩, ⟨hs, hτ⟩, hp⟩ ↦ hp ▸ ?_, fun ⟨hx, hy, hrad⟩ ↦ ?_⟩
  · obtain ⟨hρ0, hsub⟩ := radNN hr₁.le hr₁₀ hr₀R.le hτ hs
    exact ⟨⟨mul_nonneg hτ.1 hr₁.le, by change τ * r₁ ≤ r₁; nlinarith [hτ.2]⟩, sqrt_nonneg _,
      (radSqSub hρ0 hsub).1 ▸ ⟨by nlinarith [hs.1, hr₀R], by nlinarith [hs.2, hr₀R]⟩⟩
  · refine ⟨((euclidRad p - r₀) / (R₀ - r₀), p.1 / r₁),
      ⟨⟨div_nonneg (sub_nonneg.mpr hrad.1) (sub_pos.mpr hr₀R).le,
        (div_le_one (sub_pos.mpr hr₀R)).mpr (by linarith [hrad.2])⟩,
       ⟨div_nonneg hx.1 hr₁.le, (div_le_one hr₁).mpr hx.2⟩⟩,
      Prod.ext (div_mul_cancel₀ _ hr₁.ne') ?_⟩
    dsimp [annularFirstQuadRect]; rw [div_mul_cancel₀ _ (sub_pos.mpr hr₀R).ne', add_sub_cancel,
      div_mul_cancel₀ _ hr₁.ne', euclidRad, sq_sqrt (by positivity),
      add_sub_cancel_left, sqrt_sq hy]
/-- Characterization of `leftSide` and `rightSide` for `annularFirstQuadRect`. -/
theorem mem_annularFirstQuadRect_sides {r₁ r₀ R₀ : ℝ} (hr₁ : 0 < r₁) (hr₁₀ : r₁ ≤ r₀)
    (hr₀R : r₀ < R₀) {p : ℝ × ℝ} :
    (p ∈ (annularFirstQuadRect hr₁ hr₁₀ hr₀R).leftSide ↔
        p ∈ (annularFirstQuadRect hr₁ hr₁₀ hr₀R).carrier ∧ euclidRad p = r₀) ∧
      (p ∈ (annularFirstQuadRect hr₁ hr₁₀ hr₀R).rightSide ↔
        p ∈ (annularFirstQuadRect hr₁ hr₁₀ hr₀R).carrier ∧ euclidRad p = R₀) := by
  let Q := annularFirstQuadRect hr₁ hr₁₀ hr₀R
  have hrad_q {s τ : ℝ} (hs : s ∈ Icc 0 1) (hτ : τ ∈ Icc 0 1) :
      euclidRad (Q.param (s, τ)) = r₀ + s * (R₀ - r₀) :=
    let ⟨hρ0, hsub⟩ := radNN hr₁.le hr₁₀ hr₀R.le hτ hs; (radSqSub hρ0 hsub).1
  have hside (s a : ℝ) (hs01 : s ∈ Icc 0 1) (hsa : r₀ + s * (R₀ - r₀) = a) :
      (∃ τ ∈ Icc 0 1, Q.param (s, τ) = p) ↔ p ∈ Q.carrier ∧ euclidRad p = a :=
    ⟨fun ⟨τ, hτ, hp⟩ ↦ ⟨⟨(s, τ), ⟨hs01, hτ⟩, hp⟩, hp ▸ (hrad_q hs01 hτ).trans hsa⟩,
     fun ⟨⟨⟨s', τ⟩, ⟨hs', hτ⟩, hp⟩, hrad⟩ ↦ ⟨τ, hτ, (mul_right_cancel₀ (sub_pos.mpr hr₀R).ne'
      (show s' * (R₀ - r₀) = s * (R₀ - r₀) by linarith [hp ▸ hrad_q hs' hτ])) ▸ hp⟩⟩
  exact ⟨hside 0 r₀ ⟨le_rfl, zero_le_one⟩ (by ring), hside 1 R₀ ⟨zero_le_one, le_rfl⟩ (by ring)⟩
/-- Oriented fourth-quadrant annular rectangle `R̂(r_lam, R_lam)` (`leftSide` on `x = 0`,
`rightSide` on `x = r_lam`). -/
noncomputable def annularFourthQuadRect {r_lam R_lam : ℝ} (hr : 0 < r_lam) (hR : r_lam < R_lam) :
    OrientedRect (ℝ × ℝ) where
  param p := (p.1 * r_lam, -√((r_lam + p.2 * (R_lam - r_lam)) ^ 2 - (p.1 * r_lam) ^ 2))
  continuousOn_param := by fun_prop
  injOn_param := by
    rintro ⟨s₁, τ₁⟩ ⟨hs₁, hτ₁⟩ ⟨s₂, τ₂⟩ ⟨hs₂, hτ₂⟩ heq
    have hs : s₁ = s₂ := mul_right_cancel₀ hr.ne' (congrArg Prod.fst heq)
    obtain ⟨_, hsub1⟩ := radNN hr.le le_rfl hR.le hs₁ hτ₁
    obtain ⟨_, hsub2⟩ := radNN hr.le le_rfl hR.le hs₂ hτ₂
    have hsq := congrArg (· ^ 2) (neg_injective (congrArg Prod.snd heq))
    dsimp only at hsq; rw [sq_sqrt hsub1, sq_sqrt hsub2, hs] at hsq
    have : r_lam + τ₁ * (R_lam - r_lam) = r_lam + τ₂ * (R_lam - r_lam) := by nlinarith
    exact Prod.ext hs (mul_right_cancel₀ (sub_pos.mpr hR).ne' (by linarith))
/-- Membership characterization for `(annularFourthQuadRect hr hR).carrier`. -/
theorem mem_annularFourthQuadRect_carrier {r_lam R_lam : ℝ} (hr : 0 < r_lam) (hR : r_lam < R_lam)
    {p : ℝ × ℝ} : p ∈ (annularFourthQuadRect hr hR).carrier ↔
      p.1 ∈ Icc 0 r_lam ∧ p.2 ≤ 0 ∧ euclidRad p ∈ Icc r_lam R_lam := by
  have heq : p ∈ (annularFourthQuadRect hr hR).carrier ↔
      (p.1, -p.2) ∈ (annularFirstQuadRect hr le_rfl hR).carrier :=
    ⟨fun ⟨⟨s, τ⟩, ⟨hs, hτ⟩, h⟩ ↦ ⟨(τ, s), ⟨hτ, hs⟩, by
        have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
        dsimp only [annularFirstQuadRect, annularFourthQuadRect] at h1 h2 ⊢
        exact Prod.ext h1 (by linarith)⟩,
     fun ⟨⟨τ, s⟩, ⟨hτ, hs⟩, h⟩ ↦ ⟨(s, τ), ⟨hs, hτ⟩, by
        have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
        dsimp only [annularFirstQuadRect, annularFourthQuadRect] at h1 h2 ⊢
        exact Prod.ext h1 (by linarith)⟩⟩
  rw [heq, mem_annularFirstQuadRect_carrier hr le_rfl hR]; simp [euclidRad]
/-- Characterization of `leftSide` and `rightSide` for `annularFourthQuadRect`. -/
theorem mem_annularFourthQuadRect_sides {r_lam R_lam : ℝ} (hr : 0 < r_lam) (hR : r_lam < R_lam)
    {p : ℝ × ℝ} :
    (p ∈ (annularFourthQuadRect hr hR).leftSide ↔
        p ∈ (annularFourthQuadRect hr hR).carrier ∧ p.1 = 0) ∧
      (p ∈ (annularFourthQuadRect hr hR).rightSide ↔
        p ∈ (annularFourthQuadRect hr hR).carrier ∧ p.1 = r_lam) := by
  let R := annularFourthQuadRect hr hR
  have hside (s a : ℝ) (hs01 : s ∈ Icc 0 1) (hsa : s * r_lam = a) :
      (∃ τ ∈ Icc 0 1, R.param (s, τ) = p) ↔ p ∈ R.carrier ∧ p.1 = a :=
    ⟨fun ⟨τ, hτ, hp⟩ ↦ ⟨⟨(s, τ), ⟨hs01, hτ⟩, hp⟩, hp ▸ hsa⟩,
     fun ⟨⟨⟨s', τ⟩, hsτ, hp⟩, hx⟩ ↦ ⟨τ, hsτ.2, (mul_right_cancel₀ hr.ne'
      (show s' * r_lam = s * r_lam by have h1 : s' * r_lam = p.1 := congrArg Prod.fst hp; linarith))
      ▸ hp⟩⟩
  exact ⟨hside 0 0 ⟨le_rfl, zero_le_one⟩ (zero_mul _),
    hside 1 r_lam ⟨zero_le_one, le_rfl⟩ (one_mul _)⟩
/-- General polar-twist stretching lemma (`Φ₁ : Q̂(r₁, r₀, R₀) ↝^ℓ R̂(r_lam, R_lam)`). -/
theorem stretchesAlongMulti_of_polarTwist {ℓ : ℕ} {r₁ r₀ R₀ r_lam R_lam : ℝ}
    (hr₁ : 0 < r₁) (hr₁₀ : r₁ ≤ r₀) (hr₀R : r₀ < R₀) (hr_lam : 0 < r_lam) (hR_lam : r_lam < R_lam)
    {Φ₁ : ℝ × ℝ → ℝ × ℝ} {Θ : ℝ × ℝ → ℝ}
    (hΦ₁_c : ContinuousOn Φ₁ (annularFirstQuadRect hr₁ hr₁₀ hr₀R).carrier)
    (hΘ_c : ContinuousOn Θ (annularFirstQuadRect hr₁ hr₁₀ hr₀R).carrier)
    (hpol : ∀ z ∈ (annularFirstQuadRect hr₁ hr₁₀ hr₀R).carrier,
      Φ₁ z = (euclidRad (Φ₁ z) * cos (Θ z), euclidRad (Φ₁ z) * sin (Θ z)))
    (hrad : ∀ z ∈ (annularFirstQuadRect hr₁ hr₁₀ hr₀R).carrier,
      euclidRad (Φ₁ z) ∈ Icc r_lam R_lam)
    (hleft : ∀ z ∈ (annularFirstQuadRect hr₁ hr₁₀ hr₀R).leftSide, (2 * (ℓ : ℝ)) * π < Θ z)
    (hright : ∀ z ∈ (annularFirstQuadRect hr₁ hr₁₀ hr₀R).rightSide, Θ z < 3 * π / 2) :
    let Q := annularFirstQuadRect hr₁ hr₁₀ hr₀R; let R := annularFourthQuadRect hr_lam hR_lam
    let H : Fin ℓ → Set (ℝ × ℝ) := fun j ↦ {z ∈ Q.carrier | Φ₁ z ∈ R.carrier ∧
      Θ z ∈ Icc (3 * π / 2 + 2 * (j : ℝ) * π) (2 * π + 2 * (j : ℝ) * π)}
    StretchesAlongMulti ℓ H Φ₁ Q R := by
  intro Q R H; refine ⟨fun i j hij ↦ disjoint_left.mpr fun z hi hj ↦ ?_, fun j ↦ ?_⟩
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
      nlinarith [hi.2.2.2, hj.2.2.1, pi_pos]
    · have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hlt
      nlinarith [hj.2.2.2, hi.2.2.1, pi_pos]
  · let a := 3 * π / 2 + 2 * (j : ℝ) * π; let b := 2 * π + 2 * (j : ℝ) * π
    have hH_comp : IsCompact (H j) := by
      have heq : H j = {z ∈ Q.carrier | Φ₁ z ∈ R.carrier} ∩ {z ∈ Q.carrier | Θ z ∈ Icc a b} := by
        ext z; simp [H, a, b, and_assoc, and_left_comm, and_comm]
      exact heq ▸ (isCompact_sep Q.isCompact_carrier hΦ₁_c R.isCompact_carrier.isClosed).inter
        (isCompact_sep Q.isCompact_carrier hΘ_c isClosed_Icc)
    refine stretchesAlongOn_of_left_to_right (sep_subset _ _) hH_comp (hΦ₁_c.mono (sep_subset _ _))
      fun γ hγc hγm hL hR ↦ ?_
    have hj_le : (j : ℝ) + 1 ≤ (ℓ : ℝ) := by exact_mod_cast j.isLt
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
    obtain ⟨u, v, hu0, huv, hv1, hΘ_uv, hΘu, hΘv⟩ := exists_crossing_down (a := a) (b := b)
      (by dsimp [a, b]; linarith [pi_pos]) zero_le_one (hΘ_c.comp hγc fun t ht ↦ hγm t ht)
      (by dsimp [b]; nlinarith [hleft (γ 0) hL, pi_pos])
      (by dsimp [a]; nlinarith [hright (γ 1) hR, pi_pos])
    have hsub_uv : Icc u v ⊆ Icc 0 1 := Icc_subset_Icc hu0 hv1
    have hquad (t : ℝ) (ht : t ∈ Icc u v) : 0 ≤ (Φ₁ (γ t)).1 ∧ (Φ₁ (γ t)).2 ≤ 0 := by
      have h1 := hΘ_uv t ht; rw [hpol (γ t) (hγm t (hsub_uv ht))]
      refine ⟨mul_nonneg (sqrt_nonneg _) ?_, mul_nonpos_of_nonneg_of_nonpos (sqrt_nonneg _) ?_⟩
      · rw [show cos (Θ (γ t)) = cos (Θ (γ t) - ((j : ℕ) + 1 : ℕ) * (2 * π)) from
          (cos_sub_nat_mul_two_pi ..).symm]
        push_cast; exact cos_nonneg_of_mem_Icc
          ⟨by dsimp [a] at h1; linarith [h1.1], by dsimp [b] at h1; linarith [h1.2, pi_pos]⟩
      · rw [show sin (Θ (γ t)) = sin (Θ (γ t) - (j : ℕ) * (2 * π)) from
          (sin_sub_nat_mul_two_pi ..).symm, show sin (Θ (γ t) - (j : ℕ) * (2 * π)) =
          -sin (2 * π - (Θ (γ t) - (j : ℕ) * (2 * π))) by rw [sin_two_pi_sub]; ring]
        exact neg_nonpos.mpr (sin_nonneg_of_mem_Icc
          ⟨by dsimp [b] at h1; linarith [h1.2], by dsimp [a] at h1; linarith [h1.1, pi_pos]⟩)
    have hfst_u : r_lam ≤ (Φ₁ (γ u)).1 := by
      rw [hpol (γ u) (hγm u (hsub_uv ⟨le_rfl, huv⟩)), show Θ (γ u) = b from hΘu,
        show b = (((j : ℕ) + 1 : ℕ) : ℝ) * (2 * π) by dsimp [b]; push_cast; ring,
        cos_nat_mul_two_pi, mul_one]; exact (hrad (γ u) (hγm u (hsub_uv ⟨le_rfl, huv⟩))).1
    have hfst_v : (Φ₁ (γ v)).1 = 0 := by
      rw [hpol (γ v) (hγm v (hsub_uv ⟨huv, le_rfl⟩)), show Θ (γ v) = a from hΘv,
        show a = (π + π / 2) + (j : ℕ) * (2 * π) by dsimp [a]; ring, cos_add_nat_mul_two_pi,
        cos_add_pi_div_two, sin_pi, neg_zero, mul_zero]
    obtain ⟨t₀, ht₀_uv, ht₀_eq, ht₀_le⟩ := exists_last_le (a := -r_lam)
      (φ := fun t ↦ -(Φ₁ (γ t)).1) huv (continuous_fst.comp_continuousOn
        (hΦ₁_c.comp (hγc.mono hsub_uv) fun t ht ↦ hγm t (hsub_uv ht))).neg
      (by linarith) (by linarith)
    have hmR (t : ℝ) (ht : t ∈ Icc t₀ v) : Φ₁ (γ t) ∈ R.carrier := by
      have htu : t ∈ Icc u v := ⟨ht₀_uv.1.trans ht.1, ht.2⟩
      exact (mem_annularFourthQuadRect_carrier hr_lam hR_lam).mpr
        ⟨⟨(hquad t htu).1, by linarith [ht₀_le t ht]⟩, (hquad t htu).2,
         hrad (γ t) (hγm t (hsub_uv htu))⟩
    exact ⟨t₀, v, hu0.trans ht₀_uv.1, ht₀_uv.2, hv1, fun t ht ↦
      ⟨⟨hγm t (hsub_uv ⟨ht₀_uv.1.trans ht.1, ht.2⟩), hmR t ht,
        hΘ_uv t ⟨ht₀_uv.1.trans ht.1, ht.2⟩⟩, hmR t ht⟩,
      Or.inr ⟨(mem_annularFourthQuadRect_sides hr_lam hR_lam).2.mpr
          ⟨hmR t₀ ⟨le_rfl, ht₀_uv.2⟩, by linarith⟩,
        (mem_annularFourthQuadRect_sides hr_lam hR_lam).1.mpr
          ⟨hmR v ⟨ht₀_uv.2, le_rfl⟩, hfst_v⟩⟩⟩
/-- General vertical-shear stretching lemma (`Φ₂ : R̂(r_lam, R_lam) ↝ Q̂(r₁, r₀, R₀)`). -/
theorem stretchesAlong_of_verticalShear {r₁ r₀ R₀ r_lam R_lam c : ℝ} {g : ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr₁₀ : r₁ ≤ r₀) (hr₀R : r₀ < R₀) (hr_lam : 0 < r_lam) (hR_lam : r_lam < R_lam)
    (hr_le : r_lam ≤ r₁) (hg_c : Continuous g) (hg0 : g 0 = 0) (hshear : R_lam + R₀ < c * g r_lam) :
    StretchesAlong (fun p : ℝ × ℝ ↦ (p.1, p.2 + c * g p.1))
      (annularFourthQuadRect hr_lam hR_lam) (annularFirstQuadRect hr₁ hr₁₀ hr₀R) := by
  let Q := annularFirstQuadRect hr₁ hr₁₀ hr₀R; let R := annularFourthQuadRect hr_lam hR_lam
  let Φ₂ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, p.2 + c * g p.1)
  have hΦ₂_c : Continuous Φ₂ := by unfold Φ₂; fun_prop
  refine stretchesAlongOn_of_left_to_right Subset.rfl R.isCompact_carrier hΦ₂_c.continuousOn
    fun γ hγc hγm hL hR ↦ ?_
  obtain ⟨hL_c, hL_x⟩ := (mem_annularFourthQuadRect_sides hr_lam hR_lam).1.mp hL
  obtain ⟨hR_c, hR_x⟩ := (mem_annularFourthQuadRect_sides hr_lam hR_lam).2.mp hR
  have hy0 : (Φ₂ (γ 0)).2 ≤ 0 := by
    dsimp [Φ₂]; rw [hL_x, hg0, mul_zero, add_zero]
    exact ((mem_annularFourthQuadRect_carrier hr_lam hR_lam).mp hL_c).2.1
  have hy1 : R₀ ≤ (Φ₂ (γ 1)).2 := by
    have h1 := (abs_le.mp ((le_max_right _ _).trans (norm_le_euclidRad (γ 1)))).1
    have h2 := ((mem_annularFourthQuadRect_carrier hr_lam hR_lam).mp hR_c).2.2.2
    dsimp [Φ₂]; rw [hR_x]; linarith
  have hΦ₂γ_c : ContinuousOn (fun t ↦ Φ₂ (γ t)) (Icc 0 1) := hΦ₂_c.comp_continuousOn hγc
  obtain ⟨u, hu_01, hu_y0, hu_y_nn⟩ := exists_last_le (a := 0) zero_le_one
    (continuous_snd.comp_continuousOn hΦ₂γ_c) hy0 (by linarith : (0 : ℝ) ≤ (Φ₂ (γ 1)).2)
  have hrad_u : euclidRad (Φ₂ (γ u)) ≤ r₀ := by
    have hm := (mem_annularFourthQuadRect_carrier hr_lam hR_lam).mp (hγm u hu_01)
    have heq : euclidRad (Φ₂ (γ u)) = (γ u).1 := by
      change √((γ u).1 ^ 2 + (Φ₂ (γ u)).2 ^ 2) = (γ u).1
      rw [show (Φ₂ (γ u)).2 = 0 from hu_y0, zero_pow two_ne_zero, add_zero, sqrt_sq hm.1.1]
    linarith [hm.1.2]
  obtain ⟨t₀, t₁, hut₀, ht₀₁, ht₁1, hrad_sub, hrad_t₀, hrad_t₁⟩ := exists_crossing_up
    (a := r₀) (b := R₀) hr₀R.le hu_01.2
    (continuous_euclidRad.comp_continuousOn (hΦ₂γ_c.mono (Icc_subset_Icc_left hu_01.1))) hrad_u
    (hy1.trans ((le_abs_self _).trans ((le_max_right _ _).trans (norm_le_euclidRad _))))
  have hmQ (t : ℝ) (ht : t ∈ Icc t₀ t₁) : Φ₂ (γ t) ∈ Q.carrier := by
    have hm := (mem_annularFourthQuadRect_carrier hr_lam hR_lam).mp
      (hγm t ⟨hu_01.1.trans (hut₀.trans ht.1), ht.2.trans ht₁1⟩)
    exact (mem_annularFirstQuadRect_carrier hr₁ hr₁₀ hr₀R).mpr
      ⟨⟨hm.1.1, hm.1.2.trans hr_le⟩, hu_y_nn t ⟨hut₀.trans ht.1, ht.2.trans ht₁1⟩, hrad_sub t ht⟩
  exact ⟨t₀, t₁, hu_01.1.trans hut₀, ht₀₁, ht₁1, fun t ht ↦
    ⟨hγm t ⟨hu_01.1.trans (hut₀.trans ht.1), ht.2.trans ht₁1⟩, hmQ t ht⟩,
    Or.inl ⟨(mem_annularFirstQuadRect_sides hr₁ hr₁₀ hr₀R).1.mpr ⟨hmQ t₀ ⟨le_rfl, ht₀₁⟩, hrad_t₀⟩,
      (mem_annularFirstQuadRect_sides hr₁ hr₁₀ hr₀R).2.mpr ⟨hmQ t₁ ⟨ht₀₁, le_rfl⟩, hrad_t₁⟩⟩⟩
/-- Autonomous logarithmic Lotka-Volterra Hamiltonian first integral
`E(x, y) = α₀ (e^y - y) + β₀ (e^x - x)`. -/
noncomputable def volterraEnergy (α₀ β₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  α₀ * (exp p.2 - p.2) + β₀ * (exp p.1 - p.1)
theorem volterraEnergy_def (α₀ β₀ : ℝ) (p : ℝ × ℝ) :
    volterraEnergy α₀ β₀ p = α₀ * (exp p.2 - p.2) + β₀ * (exp p.1 - p.1) := rfl
/-- Conservation of `volterraEnergy α₀ β₀` along autonomous `logVolterraField` trajectories. -/
theorem volterraEnergy_planarFlow_eq {lam α₀ β₀ : ℝ} (hlam : 0 ≤ lam) (hα₀ : 0 ≤ α₀)
    (hβ₀ : 0 ≤ β₀) (z₀ : ℝ × ℝ) (t : ℝ) :
    volterraEnergy α₀ β₀
      (planarFlow lam (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne 0 t z₀) =
      volterraEnergy α₀ β₀ z₀ := by
  have hd (s : ℝ) : HasDerivAt (fun u ↦ volterraEnergy α₀ β₀
      (planarFlow lam (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne 0 u z₀)) 0 s := by
    obtain ⟨hx, hy⟩ := hasDerivAt_planarFlow_fst_snd hlam continuous_const continuous_const
      (fun _ ↦ hα₀) (fun _ ↦ hβ₀) admissibleNonlinearities_expSubOne 0 z₀ s
    exact (((hy.exp.fun_sub hy).const_mul α₀).fun_add
      ((hx.exp.fun_sub hx).const_mul β₀)).congr_deriv
      (by rw [expSubOne_apply, expSubOne_apply]; ring)
  simpa using is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

end Papers.arxiv_2212_11280
