/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matúš Benko, Helmut Gfrerer, Jane J. Ye,
   Jin Zhang, Jinchuan Zhou, "Second-Order Optimality Conditions for General Nonconvex
   Optimization Problems and Variational Analysis of Disjunctive Systems", arXiv:2203.10015,
   https://arxiv.org/abs/2203.10015, DOI: https://doi.org/10.1137/22m1484742. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.DirectionalSecondOrder
public import PaperLib.Optimization.VariationalAnalysis.SecondSubderivative

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Second-Order Optimality Conditions for General Nonconvex Optimization Problems

Formalization of Section 3 of `main.tex` (`arXiv:2203.10015`,
M. Benko, H. Gfrerer, J. J. Ye, J. Zhang, and J. Zhou), for `(GP)  min f(x)  s.t.  g(x) ∈ C`:

- **Critical cone, Lagrangians, and multipliers**: `gpCriticalCone`, `genLagrangian`, `lagrangian`,
  first- and second-order calculus (`hasFDerivAt_genLagrangian`, `gradient_genLagrangian_eq`,
  `contDiffAt_genLagrangian`, `fderiv_fderiv_genLagrangian_apply`), directional/nondirectional
  multiplier sets (`gpDirMMultipliers`, `gpDirSMultipliers`, `gpDirProxMultipliers`,
  `gpMMultipliers`, `gpSMultipliers`, `gpProxMultipliers`), inclusion chain (fixing the line 867
  typo `\Lambda^p(\bar{x}) := \Lambda^s(\bar{x}; 0)`), and convex equality.
- **Necessary conditions (`Thm3.1`)**: existence under `HasDirMSCQ`, and singleton/support-function
  refinement under directional nondegeneracy.

Sufficient conditions, quadratic growth, and additional witnesses for Section 3 continue in
`Papers.arxiv_2203_10015.SufficientOptimality`.

## Main declarations

- `Papers.arxiv_2203_10015.gpCriticalCone`, `Papers.arxiv_2203_10015.genLagrangian`,
  `Papers.arxiv_2203_10015.lagrangian`, `Papers.arxiv_2203_10015.gpDirMMultipliers`,
  `Papers.arxiv_2203_10015.gpDirSMultipliers`, `Papers.arxiv_2203_10015.gpDirProxMultipliers`,
  `Papers.arxiv_2203_10015.gpMMultipliers`, `Papers.arxiv_2203_10015.gpSMultipliers`,
  `Papers.arxiv_2203_10015.gpProxMultipliers`.
- `Papers.arxiv_2203_10015.exists_mem_gpDirMMultipliers_second_order_necessary`,
  `Papers.arxiv_2203_10015.unique_gpDirSMultipliers_second_order_necessary`.
- `Papers.arxiv_2203_10015.gpCriticalCone_and_multipliers_parabolaEpiSet_witness`,
  `Papers.arxiv_2203_10015.not_exists_gpDirMMultipliers_sq_zero_witness`.

## Source correspondence

Anchored to `main.tex` (Section 3, lines 844–896):
the `(GP)` critical cone, generalized and standard Lagrangians, directional and nondirectional
multiplier sets, and Theorem 3.1.

## Formalization Notes

None (note minor notation typo at line 867: `\Lambda^p(\bar{x}):=\Lambda^s(\bar{x};0)` is a typo
for `\Lambda^p(\bar{x}):=\Lambda^p(\bar{x};0)`, matching the proximal multiplier convention).
-/

@[expose] public section

open Filter Set
open scoped Topology Pointwise InnerProductSpace NNReal

namespace Papers.arxiv_2203_10015
open VariationalAnalysis

private lemma inv_nat_pos (k : ℕ) : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
private lemma tendsto_inv_nat : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
  tendsto_one_div_add_atTop_nhds_zero_nat
private lemma ereal_coe_sub_nonneg_iff {r : ℝ} {b : EReal} :
    0 ≤ (r : EReal) - b ↔ b ≤ (r : EReal) := by cases b <;> simp [← EReal.coe_sub]

private lemma second_order_taylor_bound_of_contDiffAt_two {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {f : H → ℝ} {z : H} (hf : ContDiffAt ℝ 2 f z) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ h : H, ‖h‖ < δ →
      |f (z + h) - f z - fderiv ℝ f z h - (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) z h h| ≤
        ε * ‖h‖ ^ 2 := by
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp
    ((hf.eventually (by decide)).mono fun _ hy ↦ (hy.differentiableAt (by norm_num)).hasFDerivAt)
  have hf' := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.mp (hf'.isLittleO.bound hε)
  let H₂ := fderiv ℝ (fderiv ℝ f) z; refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun h hh ↦ ?_⟩
  let g : ℝ → ℝ := fun s ↦ f (z + s • h) - f z - s * fderiv ℝ f z h - (s ^ 2 / 2) * H₂ h h
  let g' : ℝ → ℝ := fun s ↦ (fderiv ℝ f (z + s • h) - fderiv ℝ f z - H₂ (s • h)) h
  have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g (g' s) (Set.Icc 0 1) s :=
    fun s hs ↦ by
      have hdist : dist (z + s • h) z < δ₁ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
        exact (mul_le_of_le_one_left (norm_nonneg h) hs.2).trans_lt (hh.trans_le (min_le_left _ _))
      have h1 := (hball₁ hdist).comp_hasDerivAt s
        (((hasDerivAt_id s).smul_const h).const_add z |>.congr_deriv (one_smul ℝ h))
      rw [show g' s = fderiv ℝ f (z + s • h) h - fderiv ℝ f z h - s * H₂ h h by
        simp [g', H₂.map_smul]]
      exact (((h1.sub_const (f z)).sub (by
        simpa using (hasDerivAt_id s).mul_const (fderiv ℝ f z h))).sub (by
        simpa using (((hasDerivAt_id s).pow 2).div_const 2).mul_const (H₂ h h))).hasDerivWithinAt
  have hg_bound : ∀ s ∈ Set.Ico (0 : ℝ) 1, ‖g' s‖ ≤ ε * ‖h‖ ^ 2 := fun s hs ↦ by
    have hdist : dist (z + s • h) z < δ₂ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg h) hs.2.le).trans_lt (hh.trans_le
        (min_le_right _ _))
    have hlip := hball₂ hdist; rw [add_sub_cancel_left] at hlip
    calc ‖g' s‖ ≤ ‖fderiv ℝ f (z + s • h) - fderiv ℝ f z - H₂ (s • h)‖ * ‖h‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (ε * ‖s • h‖) * ‖h‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg h)
      _ = ε * s * ‖h‖ ^ 2 := by rw [norm_smul, Real.norm_of_nonneg hs.1]; ring
      _ ≤ ε * 1 * ‖h‖ ^ 2 := by gcongr; exact hs.2.le
      _ = ε * ‖h‖ ^ 2 := by ring
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hg_deriv hg_bound 1
    (right_mem_Icc.2 zero_le_one)
  rw [show g 0 = 0 by simp [g], sub_zero, show g 1 = f (z + h) - f z - fderiv ℝ f z h -
    (1 / 2 : ℝ) * H₂ h h by simp [g, one_div], Real.norm_eq_abs] at hmv; simpa using hmv

/-- Second-order difference quotient limit along `z + t_k • w_k` for a `C²` scalar function `f`. -/
theorem tendsto_second_order_quotient {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : H → ℝ} {z u : H} (hf : ContDiffAt ℝ 2 f z) {t : ℕ → ℝ} {wSeq : ℕ → H}
    (ht_pos : ∀ k, 0 < t k) (ht0 : Tendsto t atTop (𝓝 0)) (hw : Tendsto wSeq atTop (𝓝 u)) :
    Tendsto (fun k ↦ ((1 / 2 : ℝ) * t k ^ 2)⁻¹ *
        (f (z + t k • wSeq k) - f z - fderiv ℝ f z (t k • wSeq k)))
      atTop (𝓝 (fderiv ℝ (fderiv ℝ f) z u u)) := by
  let D2f := fderiv ℝ (fderiv ℝ f) z
  have hquad := (isBoundedBilinearMap_apply.continuous.tendsto (D2f u, u)).comp
    (((D2f.continuous.tendsto u).comp hw).prodMk_nhds hw)
  have hrem : Tendsto (fun k ↦ ((1 / 2 : ℝ) * t k ^ 2)⁻¹ *
      (f (z + t k • wSeq k) - f z - fderiv ℝ f z (t k • wSeq k)) -
      D2f (wSeq k) (wSeq k)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε; let M : ℝ := ‖u‖ + 1; let η : ℝ := ε / (4 * M ^ 2)
    obtain ⟨δ, hδ, hTaylor⟩ := second_order_taylor_bound_of_contDiffAt_two hf
      (by positivity : 0 < η)
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp ((by simpa using ht0.smul hw :
      Tendsto (fun k ↦ t k • wSeq k) atTop (𝓝 0)).eventually (Metric.ball_mem_nhds 0 hδ))
    obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (hw.eventually (Metric.ball_mem_nhds u zero_lt_one))
    refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
    have hlt : ‖t k • wSeq k‖ < δ := by
      simpa [Metric.mem_ball, dist_zero_right] using hK₁ k ((le_max_left _ _).trans hk)
    have hw_bd : ‖wSeq k‖ ≤ M := by
      have htri := norm_add_le (wSeq k - u) u; rw [sub_add_cancel] at htri
      linarith [show ‖wSeq k - u‖ < 1 by
        simpa [Metric.mem_ball, dist_eq_norm] using hK₂ k ((le_max_right _ _).trans hk)]
    have hD2_scale : ((1 / 2 : ℝ) * t k ^ 2) * D2f (wSeq k) (wSeq k) =
        (1 / 2 : ℝ) * D2f (t k • wSeq k) (t k • wSeq k) := by
      simp only [map_smul, smul_apply, smul_eq_mul]; ring
    rw [Real.dist_eq, sub_zero, show ((1 / 2 : ℝ) * t k ^ 2)⁻¹ * (f (z + t k • wSeq k) - f z -
          fderiv ℝ f z (t k • wSeq k)) - D2f (wSeq k) (wSeq k) = ((1 / 2 : ℝ) * t k ^ 2)⁻¹ *
          (f (z + t k • wSeq k) - f z - fderiv ℝ f z (t k • wSeq k) -
            (1 / 2 : ℝ) * D2f (t k • wSeq k) (t k • wSeq k)) by rw [← hD2_scale]; field_simp
          [(ht_pos k).ne'], abs_mul, abs_of_nonneg (inv_nonneg.mpr (by positivity))]
    calc ((1 / 2 : ℝ) * t k ^ 2)⁻¹ * |f (z + t k • wSeq k) - f z - fderiv ℝ f z (t k • wSeq k) -
          (1 / 2 : ℝ) * D2f (t k • wSeq k) (t k • wSeq k)|
        ≤ ((1 / 2 : ℝ) * t k ^ 2)⁻¹ * (η * ‖t k • wSeq k‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hTaylor (t k • wSeq k) hlt) (inv_nonneg.mpr (by positivity))
      _ ≤ 2 * η * M ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg (ht_pos k).le, mul_pow]
          have hsq : ‖wSeq k‖ ^ 2 ≤ M ^ 2 := by gcongr
          calc ((1 / 2 : ℝ) * t k ^ 2)⁻¹ * (η * (t k ^ 2 * ‖wSeq k‖ ^ 2))
              = 2 * η * ‖wSeq k‖ ^ 2 := by field_simp [(ht_pos k).ne']
            _ ≤ 2 * η * M ^ 2 := by gcongr
      _ = ε / 2 := by dsimp [η]; field_simp [(by positivity : M ≠ 0)]; ring
      _ < ε := half_lt_self hε
  have hsum := hquad.add hrem; rw [add_zero] at hsum
  exact hsum.congr fun k ↦ by dsimp only [Function.comp_apply]; ring

/-! ### Part 1: Critical Cone, Generalized Lagrangian, and Multiplier Calculus -/

section CriticalCone

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]

/-- The critical cone `C(xBar)` of `(GP)` at `xBar`. -/
def gpCriticalCone (f : H₁ → ℝ) (g : H₁ → H₂) (C : Set H₂) (xBar : H₁) : Set H₁ :=
  {u | fderiv ℝ g xBar u ∈ posTangentConeAt C (g xBar) ∧ ⟪gradient f xBar, u⟫_ℝ ≤ 0}
theorem gpCriticalCone_def (f : H₁ → ℝ) (g : H₁ → H₂) (C : Set H₂) (xBar : H₁) :
    gpCriticalCone f g C xBar =
      {u | fderiv ℝ g xBar u ∈ posTangentConeAt C (g xBar) ∧ ⟪gradient f xBar, u⟫_ℝ ≤ 0} := rfl
@[simp, grind =] theorem mem_gpCriticalCone_iff {f : H₁ → ℝ} {g : H₁ → H₂} {C : Set H₂}
    {xBar u : H₁} : u ∈ gpCriticalCone f g C xBar ↔
      fderiv ℝ g xBar u ∈ posTangentConeAt C (g xBar) ∧ ⟪gradient f xBar, u⟫_ℝ ≤ 0 := Iff.rfl

/-- Characterization of `gpCriticalCone` via explicit Fréchet derivatives. -/
theorem mem_gpCriticalCone_iff_of_hasFDerivAt {f : H₁ → ℝ} {Df : H₁ →L[ℝ] ℝ} {g : H₁ → H₂}
    {Dg : H₁ →L[ℝ] H₂} {C : Set H₂} {xBar u : H₁} (hf : HasFDerivAt f Df xBar)
    (hg : HasFDerivAt g Dg xBar) : u ∈ gpCriticalCone f g C xBar ↔
      Dg u ∈ posTangentConeAt C (g xBar) ∧ Df u ≤ 0 := by
  rw [mem_gpCriticalCone_iff, hg.fderiv, inner_gradient_left, hf.fderiv]

/-- Characterization of `gpCriticalCone` via `HasGradientAt` and `HasFDerivAt`. -/
theorem mem_gpCriticalCone_iff_of_hasGradientAt {f : H₁ → ℝ} {gradf : H₁} {g : H₁ → H₂}
    {Dg : H₁ →L[ℝ] H₂} {C : Set H₂} {xBar u : H₁} (hf : HasGradientAt f gradf xBar)
    (hg : HasFDerivAt g Dg xBar) : u ∈ gpCriticalCone f g C xBar ↔
      Dg u ∈ posTangentConeAt C (g xBar) ∧ ⟪gradf, u⟫_ℝ ≤ 0 := by
  rw [mem_gpCriticalCone_iff, hg.fderiv, hf.gradient]

@[grind =] theorem zero_mem_gpCriticalCone_iff {f : H₁ → ℝ} {g : H₁ → H₂} {C : Set H₂}
    {xBar : H₁} : (0 : H₁) ∈ gpCriticalCone f g C xBar ↔ (0 : H₂) ∈ posTangentConeAt C (g xBar) :=
  by simp

/-- At any feasible point `xBar ∈ g ⁻¹' C`, `0 ∈ gpCriticalCone f g C xBar`. -/
theorem zero_mem_gpCriticalCone_of_mem {f : H₁ → ℝ} {g : H₁ → H₂} {C : Set H₂} {xBar : H₁}
    (hx : xBar ∈ g ⁻¹' C) : (0 : H₁) ∈ gpCriticalCone f g C xBar :=
  zero_mem_gpCriticalCone_iff.mpr (zero_mem_posTangentConeAt_of_mem hx)

/-- `gpCriticalCone f g C xBar` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_gpCriticalCone {f : H₁ → ℝ} {g : H₁ → H₂} {C : Set H₂} {xBar u : H₁} {c : ℝ}
    (hc : 0 ≤ c) (hu : u ∈ gpCriticalCone f g C xBar) : c • u ∈ gpCriticalCone f g C xBar := by
  rw [mem_gpCriticalCone_iff, map_smul, real_inner_smul_right]
  exact ⟨smul_mem_posTangentConeAt hu.1 hc, mul_nonpos_of_nonneg_of_nonpos hc hu.2⟩

end CriticalCone

section GeneralizedLagrangian

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- The generalized Lagrangian `L^α(x, λ) := α * f x + ⟪λ, g x⟫_ℝ` of `(GP)`. -/
def genLagrangian (f : H₁ → ℝ) (g : H₁ → H₂) (α : ℝ) (x : H₁) (lam : H₂) : ℝ :=
  α * f x + ⟪lam, g x⟫_ℝ
theorem genLagrangian_def (f : H₁ → ℝ) (g : H₁ → H₂) (α : ℝ) (x : H₁) (lam : H₂) :
    genLagrangian f g α x lam = α * f x + ⟪lam, g x⟫_ℝ := rfl
@[simp, grind =] theorem genLagrangian_apply (f : H₁ → ℝ) (g : H₁ → H₂) (α : ℝ) (x : H₁)
    (lam : H₂) : genLagrangian f g α x lam = α * f x + ⟪lam, g x⟫_ℝ := rfl

/-- The standard Lagrangian `L(x, λ) := L¹(x, λ)` of `(GP)`. -/
def lagrangian (f : H₁ → ℝ) (g : H₁ → H₂) (x : H₁) (lam : H₂) : ℝ := genLagrangian f g 1 x lam
theorem lagrangian_def (f : H₁ → ℝ) (g : H₁ → H₂) (x : H₁) (lam : H₂) :
    lagrangian f g x lam = genLagrangian f g 1 x lam := rfl
@[simp, grind =] theorem lagrangian_apply (f : H₁ → ℝ) (g : H₁ → H₂) (x : H₁) (lam : H₂) :
    lagrangian f g x lam = f x + ⟪lam, g x⟫_ℝ := by simp [lagrangian_def]

end GeneralizedLagrangian

section LagrangianCalculus

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Fréchet derivative of `x ↦ genLagrangian f g α x lam`. -/
theorem hasFDerivAt_genLagrangian {f : H₁ → ℝ} {Df : H₁ →L[ℝ] ℝ} {g : H₁ → H₂}
    {Dg : H₁ →L[ℝ] H₂} {α : ℝ} {xBar : H₁} {lam : H₂} (hf : HasFDerivAt f Df xBar)
    (hg : HasFDerivAt g Dg xBar) :
    HasFDerivAt (fun x ↦ genLagrangian f g α x lam) (α • Df + (innerSL ℝ lam).comp Dg) xBar :=
  (hf.const_smul α).add ((innerSL ℝ lam).hasFDerivAt.comp xBar hg)

/-- Fréchet derivative of `x ↦ lagrangian f g x lam`. -/
theorem hasFDerivAt_lagrangian {f : H₁ → ℝ} {Df : H₁ →L[ℝ] ℝ} {g : H₁ → H₂}
    {Dg : H₁ →L[ℝ] H₂} {xBar : H₁} {lam : H₂} (hf : HasFDerivAt f Df xBar)
    (hg : HasFDerivAt g Dg xBar) :
    HasFDerivAt (fun x ↦ lagrangian f g x lam) (Df + (innerSL ℝ lam).comp Dg) xBar := by
  have h := hasFDerivAt_genLagrangian (α := 1) (lam := lam) hf hg; rwa [one_smul] at h

/-- Smoothness (`ContDiffAt ℝ n`) of `x ↦ genLagrangian f g α x lam`. -/
theorem contDiffAt_genLagrangian {n : WithTop ℕ∞} {f : H₁ → ℝ} {g : H₁ → H₂} {α : ℝ}
    {xBar : H₁} {lam : H₂} (hf : ContDiffAt ℝ n f xBar) (hg : ContDiffAt ℝ n g xBar) :
    ContDiffAt ℝ n (fun x ↦ genLagrangian f g α x lam) xBar :=
  (hf.const_smul α).add ((innerSL ℝ lam).contDiff.contDiffAt.comp xBar hg)

/-- Smoothness (`ContDiffAt ℝ n`) of `x ↦ lagrangian f g x lam`. -/
theorem contDiffAt_lagrangian {n : WithTop ℕ∞} {f : H₁ → ℝ} {g : H₁ → H₂} {xBar : H₁} {lam : H₂}
    (hf : ContDiffAt ℝ n f xBar) (hg : ContDiffAt ℝ n g xBar) :
    ContDiffAt ℝ n (fun x ↦ lagrangian f g x lam) xBar := contDiffAt_genLagrangian hf hg

/-- Second Fréchet derivative formula for `x ↦ genLagrangian f g α x lam` under `C²` regularity of
`f` and `g` at `xBar`. -/
theorem fderiv_fderiv_genLagrangian_apply {f : H₁ → ℝ} {g : H₁ → H₂} {α : ℝ} {xBar u v : H₁}
    {lam : H₂} (hf : ContDiffAt ℝ 2 f xBar) (hg : ContDiffAt ℝ 2 g xBar) :
    fderiv ℝ (fderiv ℝ (fun x ↦ genLagrangian f g α x lam)) xBar u v =
      α * fderiv ℝ (fderiv ℝ f) xBar u v + ⟪lam, fderiv ℝ (fderiv ℝ g) xBar u v⟫_ℝ := by
  have hev : fderiv ℝ (fun x ↦ genLagrangian f g α x lam) =ᶠ[𝓝 xBar]
      fun x ↦ α • fderiv ℝ f x + (innerSL ℝ lam).comp (fderiv ℝ g x) := by
    filter_upwards [hf.eventually (by decide), hg.eventually (by decide)] with y hyf hyg
    exact (hasFDerivAt_genLagrangian (hyf.differentiableAt (by norm_num)).hasFDerivAt
      (hyg.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hf2 := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hg2 := ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  let compLam := ContinuousLinearMap.compL ℝ H₁ H₂ ℝ (innerSL ℝ lam)
  have hfd : HasFDerivAt (fun x ↦ α • fderiv ℝ f x + (innerSL ℝ lam).comp (fderiv ℝ g x))
      (α • fderiv ℝ (fderiv ℝ f) xBar + compLam.comp (fderiv ℝ (fderiv ℝ g) xBar)) xBar :=
    (hf2.const_smul α).add (compLam.hasFDerivAt.comp xBar hg2)
  rw [hev.fderiv_eq, hfd.fderiv]; simp [compLam]

/-- Second Fréchet derivative formula for `x ↦ lagrangian f g x lam` under `C²` regularity of
`f` and `g` at `xBar`. -/
theorem fderiv_fderiv_lagrangian_apply {f : H₁ → ℝ} {g : H₁ → H₂} {xBar u v : H₁} {lam : H₂}
    (hf : ContDiffAt ℝ 2 f xBar) (hg : ContDiffAt ℝ 2 g xBar) :
    fderiv ℝ (fderiv ℝ (fun x ↦ lagrangian f g x lam)) xBar u v =
      fderiv ℝ (fderiv ℝ f) xBar u v + ⟪lam, fderiv ℝ (fderiv ℝ g) xBar u v⟫_ℝ := by
  simpa using fderiv_fderiv_genLagrangian_apply (α := 1) hf hg

end LagrangianCalculus

section LagrangianGradient

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Gradient characterization of `x ↦ genLagrangian f g α x lam`. -/
theorem hasGradientAt_genLagrangian {f : H₁ → ℝ} {gradf : H₁} {g : H₁ → H₂} {Dg : H₁ →L[ℝ] H₂}
    {α : ℝ} {xBar : H₁} {lam : H₂} (hf : HasGradientAt f gradf xBar) (hg : HasFDerivAt g Dg xBar) :
    HasGradientAt (fun x ↦ genLagrangian f g α x lam) (α • gradf + Dg.adjoint lam) xBar := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢
  refine (hasFDerivAt_genLagrangian (α := α) (lam := lam) hf hg).congr_fderiv ?_
  ext v; simp [ContinuousLinearMap.adjoint_inner_left]

/-- Gradient formula for `x ↦ genLagrangian f g α x lam` at differentiable `f`, `g`. -/
theorem gradient_genLagrangian_eq {f : H₁ → ℝ} {g : H₁ → H₂} {α : ℝ} {xBar : H₁} {lam : H₂}
    (hf : DifferentiableAt ℝ f xBar) (hg : DifferentiableAt ℝ g xBar) :
    gradient (fun x ↦ genLagrangian f g α x lam) xBar =
      α • gradient f xBar + (fderiv ℝ g xBar).adjoint lam :=
  (hasGradientAt_genLagrangian hf.hasGradientAt hg.hasFDerivAt).gradient

/-- Gradient formula for `x ↦ lagrangian f g x lam` at differentiable `f`, `g`. -/
theorem gradient_lagrangian_eq {f : H₁ → ℝ} {g : H₁ → H₂} {xBar : H₁} {lam : H₂}
    (hf : DifferentiableAt ℝ f xBar) (hg : DifferentiableAt ℝ g xBar) :
    gradient (fun x ↦ lagrangian f g x lam) xBar =
      gradient f xBar + (fderiv ℝ g xBar).adjoint lam := by
  simpa using gradient_genLagrangian_eq (α := 1) hf hg

end LagrangianGradient

section Multipliers

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Directional Mordukhovich (M-) multipliers `Λ(x̄; u)` of `(GP)`. -/
def gpDirMMultipliers (f : H₁ → ℝ) (g : H₁ → H₂) (C : Set H₂) (xBar u : H₁) : Set H₂ :=
  {lam | lam ∈ dirLimitingNormalCone C (g xBar) (fderiv ℝ g xBar u) ∧
    gradient (fun x ↦ lagrangian f g x lam) xBar = 0}
theorem gpDirMMultipliers_def (f : H₁ → ℝ) (g : H₁ → H₂) (C : Set H₂) (xBar u : H₁) :
    gpDirMMultipliers f g C xBar u = {lam | lam ∈ dirLimitingNormalCone C (g xBar)
      (fderiv ℝ g xBar u) ∧ gradient (fun x ↦ lagrangian f g x lam) xBar = 0} := rfl
@[simp, grind =] theorem mem_gpDirMMultipliers_iff {f : H₁ → ℝ} {g : H₁ → H₂} {C : Set H₂}
    {xBar u : H₁} {lam : H₂} : lam ∈ gpDirMMultipliers f g C xBar u ↔ lam ∈ dirLimitingNormalCone C
      (g xBar) (fderiv ℝ g xBar u) ∧ gradient (fun x ↦ lagrangian f g x lam) xBar = 0 := Iff.rfl

/-- Directional strong (S-) multipliers `Λ^s(x̄; u)` of `(GP)`. -/
def gpDirSMultipliers (f : H₁ → ℝ) (g : H₁ → H₂) (C : Set H₂) (xBar u : H₁) : Set H₂ :=
  {lam | lam ∈ innerFrechetNormalCone (posTangentConeAt C (g xBar)) (fderiv ℝ g xBar u) ∧
    gradient (fun x ↦ lagrangian f g x lam) xBar = 0}
theorem gpDirSMultipliers_def (f : H₁ → ℝ) (g : H₁ → H₂) (C : Set H₂) (xBar u : H₁) :
    gpDirSMultipliers f g C xBar u = {lam | lam ∈ innerFrechetNormalCone
      (posTangentConeAt C (g xBar)) (fderiv ℝ g xBar u) ∧
      gradient (fun x ↦ lagrangian f g x lam) xBar = 0} := rfl
@[simp, grind =] theorem mem_gpDirSMultipliers_iff {f : H₁ → ℝ} {g : H₁ → H₂} {C : Set H₂}
    {xBar u : H₁} {lam : H₂} : lam ∈ gpDirSMultipliers f g C xBar u ↔
      lam ∈ innerFrechetNormalCone (posTangentConeAt C (g xBar)) (fderiv ℝ g xBar u) ∧
        gradient (fun x ↦ lagrangian f g x lam) xBar = 0 := Iff.rfl

/-- Directional proximal multipliers `Λ^p(x̄; u)` of `(GP)`. -/
def gpDirProxMultipliers (f : H₁ → ℝ) (g : H₁ → H₂) (C : Set H₂) (xBar u : H₁) : Set H₂ :=
  {lam | lam ∈ dirProximalNormalCone C (g xBar) (fderiv ℝ g xBar u) ∧
    gradient (fun x ↦ lagrangian f g x lam) xBar = 0}
theorem gpDirProxMultipliers_def (f : H₁ → ℝ) (g : H₁ → H₂) (C : Set H₂) (xBar u : H₁) :
    gpDirProxMultipliers f g C xBar u = {lam | lam ∈ dirProximalNormalCone C (g xBar)
      (fderiv ℝ g xBar u) ∧ gradient (fun x ↦ lagrangian f g x lam) xBar = 0} := rfl
@[simp, grind =] theorem mem_gpDirProxMultipliers_iff {f : H₁ → ℝ} {g : H₁ → H₂} {C : Set H₂}
    {xBar u : H₁} {lam : H₂} : lam ∈ gpDirProxMultipliers f g C xBar u ↔
      lam ∈ dirProximalNormalCone C (g xBar) (fderiv ℝ g xBar u) ∧
        gradient (fun x ↦ lagrangian f g x lam) xBar = 0 := Iff.rfl

/-- Mordukhovich (M-) multipliers `Λ(x̄) := Λ(x̄; 0)`. -/
def gpMMultipliers (f : H₁ → ℝ) (g : H₁ → H₂) (C : Set H₂) (xBar : H₁) : Set H₂ :=
  gpDirMMultipliers f g C xBar 0
theorem gpMMultipliers_def (f : H₁ → ℝ) (g : H₁ → H₂) (C : Set H₂) (xBar : H₁) :
    gpMMultipliers f g C xBar = gpDirMMultipliers f g C xBar 0 := rfl
@[simp, grind =] theorem mem_gpMMultipliers_iff {f : H₁ → ℝ} {g : H₁ → H₂} {C : Set H₂}
    {xBar : H₁} {lam : H₂} : lam ∈ gpMMultipliers f g C xBar ↔
      lam ∈ dirLimitingNormalCone C (g xBar) 0 ∧
        gradient (fun x ↦ lagrangian f g x lam) xBar = 0 := by simp [gpMMultipliers_def]

/-- Strong (S-) multipliers `Λ^s(x̄) := Λ^s(x̄; 0)`. -/
def gpSMultipliers (f : H₁ → ℝ) (g : H₁ → H₂) (C : Set H₂) (xBar : H₁) : Set H₂ :=
  gpDirSMultipliers f g C xBar 0
theorem gpSMultipliers_def (f : H₁ → ℝ) (g : H₁ → H₂) (C : Set H₂) (xBar : H₁) :
    gpSMultipliers f g C xBar = gpDirSMultipliers f g C xBar 0 := rfl
@[simp, grind =] theorem mem_gpSMultipliers_iff {f : H₁ → ℝ} {g : H₁ → H₂} {C : Set H₂}
    {xBar : H₁} {lam : H₂} : lam ∈ gpSMultipliers f g C xBar ↔
      lam ∈ innerFrechetNormalCone (posTangentConeAt C (g xBar)) 0 ∧
        gradient (fun x ↦ lagrangian f g x lam) xBar = 0 := by simp [gpSMultipliers_def]

/-- Proximal multipliers `Λ^p(x̄) := Λ^p(x̄; 0)`. -/
def gpProxMultipliers (f : H₁ → ℝ) (g : H₁ → H₂) (C : Set H₂) (xBar : H₁) : Set H₂ :=
  gpDirProxMultipliers f g C xBar 0
theorem gpProxMultipliers_def (f : H₁ → ℝ) (g : H₁ → H₂) (C : Set H₂) (xBar : H₁) :
    gpProxMultipliers f g C xBar = gpDirProxMultipliers f g C xBar 0 := rfl
@[simp, grind =] theorem mem_gpProxMultipliers_iff {f : H₁ → ℝ} {g : H₁ → H₂} {C : Set H₂}
    {xBar : H₁} {lam : H₂} : lam ∈ gpProxMultipliers f g C xBar ↔
      lam ∈ innerProximalNormalCone C (g xBar) ∧
        gradient (fun x ↦ lagrangian f g x lam) xBar = 0 := by
  simp [gpProxMultipliers_def, dirProximalNormalCone_zero]

/-- In a Hilbert space `H₂`, for closed `C`, `gpMMultipliers` uses `innerLimitingNormalCone`. -/
theorem mem_gpMMultipliers_iff_innerLimitingNormalCone [CompleteSpace H₂] {f : H₁ → ℝ}
    {g : H₁ → H₂} {C : Set H₂} (hC : IsClosed C) {xBar : H₁} {lam : H₂} :
    lam ∈ gpMMultipliers f g C xBar ↔ lam ∈ innerLimitingNormalCone C (g xBar) ∧
      gradient (fun x ↦ lagrangian f g x lam) xBar = 0 := by
  rw [mem_gpMMultipliers_iff, dirLimitingNormalCone_zero_eq_innerLimitingNormalCone hC]

/-- At a feasible point `xBar ∈ g ⁻¹' C` in finite dimension, `gpSMultipliers` uses
`innerFrechetNormalCone C (g xBar)`. -/
theorem mem_gpSMultipliers_iff_innerFrechetNormalCone [FiniteDimensional ℝ H₂] {f : H₁ → ℝ}
    {g : H₁ → H₂} {C : Set H₂} {xBar : H₁} (hx : xBar ∈ g ⁻¹' C) {lam : H₂} :
    lam ∈ gpSMultipliers f g C xBar ↔ lam ∈ innerFrechetNormalCone C (g xBar) ∧
      gradient (fun x ↦ lagrangian f g x lam) xBar = 0 := by
  rw [mem_gpSMultipliers_iff, innerFrechetNormalCone_posTangentConeAt_zero (S := C) hx]

/-- Adjoint gradient characterization of `gpDirMMultipliers` at differentiable `f`, `g`. -/
theorem mem_gpDirMMultipliers_iff_of_differentiableAt [CompleteSpace H₂] {f : H₁ → ℝ}
    {g : H₁ → H₂} {C : Set H₂} {xBar u : H₁} {lam : H₂} (hf : DifferentiableAt ℝ f xBar)
    (hg : DifferentiableAt ℝ g xBar) : lam ∈ gpDirMMultipliers f g C xBar u ↔
      lam ∈ dirLimitingNormalCone C (g xBar) (fderiv ℝ g xBar u) ∧
        gradient f xBar + (fderiv ℝ g xBar).adjoint lam = 0 := by
  rw [mem_gpDirMMultipliers_iff, gradient_lagrangian_eq hf hg]

/-- Adjoint gradient characterization of `gpDirSMultipliers` at differentiable `f`, `g`. -/
theorem mem_gpDirSMultipliers_iff_of_differentiableAt [CompleteSpace H₂] {f : H₁ → ℝ}
    {g : H₁ → H₂} {C : Set H₂} {xBar u : H₁} {lam : H₂} (hf : DifferentiableAt ℝ f xBar)
    (hg : DifferentiableAt ℝ g xBar) : lam ∈ gpDirSMultipliers f g C xBar u ↔
      lam ∈ innerFrechetNormalCone (posTangentConeAt C (g xBar)) (fderiv ℝ g xBar u) ∧
        gradient f xBar + (fderiv ℝ g xBar).adjoint lam = 0 := by
  rw [mem_gpDirSMultipliers_iff, gradient_lagrangian_eq hf hg]

/-- Adjoint gradient characterization of `gpDirProxMultipliers` at differentiable `f`, `g`. -/
theorem mem_gpDirProxMultipliers_iff_of_differentiableAt [CompleteSpace H₂] {f : H₁ → ℝ}
    {g : H₁ → H₂} {C : Set H₂} {xBar u : H₁} {lam : H₂} (hf : DifferentiableAt ℝ f xBar)
    (hg : DifferentiableAt ℝ g xBar) : lam ∈ gpDirProxMultipliers f g C xBar u ↔
      lam ∈ dirProximalNormalCone C (g xBar) (fderiv ℝ g xBar u) ∧
        gradient f xBar + (fderiv ℝ g xBar).adjoint lam = 0 := by
  rw [mem_gpDirProxMultipliers_iff, gradient_lagrangian_eq hf hg]

/-- For `u ∈ gpCriticalCone f g C xBar` and differentiable `f`, `g`,
`gpProxMultipliers f g C xBar ⊆ gpDirProxMultipliers f g C xBar u`. -/
theorem gpProxMultipliers_subset_gpDirProxMultipliers {f : H₁ → ℝ} {g : H₁ → H₂} {C : Set H₂}
    {xBar u : H₁} (hu : u ∈ gpCriticalCone f g C xBar) (hf : DifferentiableAt ℝ f xBar)
    (hg : DifferentiableAt ℝ g xBar) :
    gpProxMultipliers f g C xBar ⊆ gpDirProxMultipliers f g C xBar u := by
  intro lam hlam; rw [mem_gpProxMultipliers_iff] at hlam
  refine ⟨innerProximalNormalCone_inter_orthogonal_subset_dirProximalNormalCone hu.1 ⟨hlam.1, ?_⟩,
    hlam.2⟩
  have hL_fderiv : fderiv ℝ (fun x ↦ lagrangian f g x lam) xBar = 0 := by
    rw [← toDual_gradient, hlam.2, map_zero]
  have hsum : fderiv ℝ f xBar u + ⟪lam, fderiv ℝ g xBar u⟫_ℝ = 0 := by
    have h := DFunLike.congr_fun
      (hasFDerivAt_lagrangian (lam := lam) hf.hasFDerivAt hg.hasFDerivAt).fderiv u
    rw [hL_fderiv, zero_apply] at h; exact h.symm
  have hle0 : ⟪lam, fderiv ℝ g xBar u⟫_ℝ ≤ 0 := Metric.mem_polarCone_iff.mp
    ((innerProximalNormalCone_subset_innerFrechetNormalCone C (g xBar) |>.trans
      (innerFrechetNormalCone_subset_polarCone_posTangentConeAt C (g xBar))) hlam.1)
    (fderiv ℝ g xBar u) hu.1
  have hge0 : 0 ≤ ⟪lam, fderiv ℝ g xBar u⟫_ℝ := by
    have hgrad : fderiv ℝ f xBar u = ⟪gradient f xBar, u⟫_ℝ := (inner_gradient_left).symm
    linarith [hu.2]
  exact le_antisymm hle0 hge0

/-- In finite dimension, `gpDirProxMultipliers f g C xBar u ⊆ gpDirSMultipliers f g C xBar u`. -/
theorem gpDirProxMultipliers_subset_gpDirSMultipliers [FiniteDimensional ℝ H₂] (f : H₁ → ℝ)
    (g : H₁ → H₂) (C : Set H₂) (xBar u : H₁) :
    gpDirProxMultipliers f g C xBar u ⊆ gpDirSMultipliers f g C xBar u := fun _ hlam ↦
  ⟨dirProximalNormalCone_subset_innerFrechetNormalCone_posTangentConeAt C (g xBar) _ hlam.1, hlam.2⟩

/-- In finite dimension, for closed `C`, `gpDirSMultipliers ⊆ gpDirMMultipliers`. -/
theorem gpDirSMultipliers_subset_gpDirMMultipliers [FiniteDimensional ℝ H₂] {f : H₁ → ℝ}
    {g : H₁ → H₂} {C : Set H₂} (hC : IsClosed C) (xBar u : H₁) :
    gpDirSMultipliers f g C xBar u ⊆ gpDirMMultipliers f g C xBar u := fun _ hlam ↦
  ⟨innerLimitingNormalCone_posTangentConeAt_subset_dirLimitingNormalCone hC (g xBar) _
    (innerFrechetNormalCone_subset_innerLimitingNormalCone _ _ hlam.1), hlam.2⟩

/-- In finite dimension, for closed convex `C` and `xBar ∈ g ⁻¹' C`,
`gpDirProxMultipliers f g C xBar u = gpDirSMultipliers f g C xBar u`. -/
theorem gpDirProxMultipliers_eq_gpDirSMultipliers_of_convex [FiniteDimensional ℝ H₂]
    {f : H₁ → ℝ} {g : H₁ → H₂} {C : Set H₂} (hC : IsClosed C) (hconv : Convex ℝ C)
    {xBar : H₁} (hx : xBar ∈ g ⁻¹' C) (u : H₁) :
    gpDirProxMultipliers f g C xBar u = gpDirSMultipliers f g C xBar u := by
  by_cases hu : fderiv ℝ g xBar u ∈ posTangentConeAt C (g xBar)
  · ext lam; simp only [mem_gpDirProxMultipliers_iff, mem_gpDirSMultipliers_iff]
    rw [dirProximalNormalCone_eq_dirLimitingNormalCone_of_convex hC hconv hx hu,
      innerFrechetNormalCone_posTangentConeAt_eq_dirLimitingNormalCone_of_convex hC hconv hx hu]
  · ext lam; simp only [mem_gpDirProxMultipliers_iff, mem_gpDirSMultipliers_iff]
    rw [dirProximalNormalCone_of_notMem_posTangentConeAt hu]
    exact ⟨fun ⟨h, _⟩ ↦ False.elim h, fun ⟨h, _⟩ ↦ False.elim (hu h.1)⟩

/-- In finite dimension, for closed convex `C` and `xBar ∈ g ⁻¹' C`,
`gpDirSMultipliers f g C xBar u = gpDirMMultipliers f g C xBar u`. -/
theorem gpDirSMultipliers_eq_gpDirMMultipliers_of_convex [FiniteDimensional ℝ H₂]
    {f : H₁ → ℝ} {g : H₁ → H₂} {C : Set H₂} (hC : IsClosed C) (hconv : Convex ℝ C)
    {xBar : H₁} (hx : xBar ∈ g ⁻¹' C) (u : H₁) :
    gpDirSMultipliers f g C xBar u = gpDirMMultipliers f g C xBar u := by
  by_cases hu : fderiv ℝ g xBar u ∈ posTangentConeAt C (g xBar)
  · ext lam; simp only [mem_gpDirSMultipliers_iff, mem_gpDirMMultipliers_iff]
    rw [innerFrechetNormalCone_posTangentConeAt_eq_dirLimitingNormalCone_of_convex hC hconv hx hu]
  · ext lam; simp only [mem_gpDirSMultipliers_iff, mem_gpDirMMultipliers_iff]
    rw [dirLimitingNormalCone_of_notMem_posTangentConeAt hu]
    exact ⟨fun ⟨h, _⟩ ↦ False.elim (hu h.1), fun ⟨h, _⟩ ↦ False.elim h⟩

/-- In finite dimension, for closed convex `C`, `xBar ∈ g ⁻¹' C`, `u ∈ gpCriticalCone f g C xBar`,
and differentiable `f`, `g`, `gpProxMultipliers f g C xBar = gpDirProxMultipliers f g C xBar u`. -/
theorem gpProxMultipliers_eq_gpDirProxMultipliers_of_convex [FiniteDimensional ℝ H₂]
    {f : H₁ → ℝ} {g : H₁ → H₂} {C : Set H₂} (hC : IsClosed C) (hconv : Convex ℝ C)
    {xBar u : H₁} (hx : xBar ∈ g ⁻¹' C) (hu : u ∈ gpCriticalCone f g C xBar)
    (hf : DifferentiableAt ℝ f xBar) (hg : DifferentiableAt ℝ g xBar) :
    gpProxMultipliers f g C xBar = gpDirProxMultipliers f g C xBar u := by
  refine Subset.antisymm (gpProxMultipliers_subset_gpDirProxMultipliers hu hf hg) ?_
  intro lam hlam
  rw [gpDirProxMultipliers_eq_gpDirSMultipliers_of_convex hC hconv hx u,
    gpDirSMultipliers_eq_gpDirMMultipliers_of_convex hC hconv hx u,
    mem_gpDirMMultipliers_iff] at hlam
  rw [mem_gpProxMultipliers_iff]; refine ⟨?_, hlam.2⟩
  have h1 : lam ∈ innerLimitingNormalCone C (g xBar) ∩
      {zStar | ⟪zStar, fderiv ℝ g xBar u⟫_ℝ = 0} :=
    (dirLimitingNormalCone_eq_innerLimitingNormalCone_inter_of_convex hC hconv hx hu.1) ▸ hlam.1
  have heq_lim : innerLimitingNormalCone C (g xBar) = innerProximalNormalCone C (g xBar) := by
    ext v; simp only [mem_innerLimitingNormalCone_iff,
      limitingNormalCone_eq_frechetNormalCone_of_convex hconv hx, ← mem_innerFrechetNormalCone_iff]
    rw [innerProximalNormalCone_eq_innerFrechetNormalCone_of_convex hconv (g xBar)]
  exact heq_lim ▸ h1.1

end Multipliers

/-! ### Part 2: Second-Order Necessary Optimality Conditions (Theorem 3.1) -/

section NecessaryConditions

section PrimalComplete

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Under directional MSCQ at a local minimizer `xBar`, the gradient inner product vanishes along
every critical direction `u ∈ gpCriticalCone f g C xBar`. -/
theorem inner_gradient_eq_zero_of_isLocalMinOn_of_mem_gpCriticalCone {f : H₁ → ℝ} {g : H₁ → H₂}
    {C : Set H₂} {xBar u : H₁} (hx : xBar ∈ g ⁻¹' C) (hmin : IsLocalMinOn f (g ⁻¹' C) xBar)
    (hf : DifferentiableAt ℝ f xBar) (hg : DifferentiableAt ℝ g xBar)
    (hu : u ∈ gpCriticalCone f g C xBar) (hsub : HasDirMSCQ g C xBar u) :
    ⟪gradient f xBar, u⟫_ℝ = 0 := by
  have hnonpos := apply_nonpos_of_mem_frechetNormalCone_of_mem_tangentConeAt
    (neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt hx hmin hf.hasFDerivAt)
    ((hsub.mem_posTangentConeAt_preimage_iff hg.hasFDerivAt).mpr hu.1)
  rw [neg_apply, neg_nonpos, ← inner_gradient_left] at hnonpos; exact le_antisymm hu.2 hnonpos

private lemma neg_gradient_mem_innerFrechetNormalCone_posTangentConeAt {f : H₁ → ℝ} {g : H₁ → H₂}
    {C : Set H₂} {xBar u : H₁} (hx : xBar ∈ g ⁻¹' C) (hmin : IsLocalMinOn f (g ⁻¹' C) xBar)
    (hf : DifferentiableAt ℝ f xBar) (hg : DifferentiableAt ℝ g xBar)
    (hu : u ∈ gpCriticalCone f g C xBar) (hsub : HasDirMSCQ g C xBar u) :
    -gradient f xBar ∈ innerFrechetNormalCone (posTangentConeAt (g ⁻¹' C) xBar) u := by
  have hfr : -gradient f xBar ∈ innerFrechetNormalCone (g ⁻¹' C) xBar := by
    rw [mem_innerFrechetNormalCone_iff, map_neg]
    change -(InnerProductSpace.toDual ℝ H₁ (gradient f xBar)) ∈ frechetNormalCone (g ⁻¹' C) xBar
    rw [toDual_gradient]; exact neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt hx hmin
      hf.hasFDerivAt
  have hpol := innerFrechetNormalCone_subset_polarCone_posTangentConeAt (g ⁻¹' C) xBar hfr
  have hgrad0 : ⟪-gradient f xBar, u⟫_ℝ = 0 := by
    rw [inner_neg_left,
      inner_gradient_eq_zero_of_isLocalMinOn_of_mem_gpCriticalCone hx hmin hf hg hu hsub, neg_zero]
  rw [mem_innerFrechetNormalCone_iff_exists_pos]
  refine ⟨(hsub.mem_posTangentConeAt_preimage_iff hg.hasFDerivAt).mpr hu.1,
    fun ε _ ↦ ⟨1, zero_lt_one, fun y hy _ ↦ ?_⟩⟩
  rw [inner_sub_right, hgrad0, sub_zero]
  exact (Metric.mem_polarCone_iff.mp hpol y hy).trans (by positivity)

private lemma second_order_primal_ineq_of_isLocalMinOn {f : H₁ → ℝ} {g : H₁ → H₂} {C : Set H₂}
    {xBar u : H₁} (hx : xBar ∈ g ⁻¹' C) (hmin : IsLocalMinOn f (g ⁻¹' C) xBar)
    (hf : ContDiffAt ℝ 2 f xBar) (hg : DifferentiableAt ℝ g xBar)
    (hu : u ∈ gpCriticalCone f g C xBar) (hsub : HasDirMSCQ g C xBar u) :
    ∀ p ∈ secondOrderTangentSet (g ⁻¹' C) xBar u,
      0 ≤ ⟪gradient f xBar, p⟫_ℝ + fderiv ℝ (fderiv ℝ f) xBar u u := by
  intro p hp; obtain ⟨t, pSeq, ht_pos, ht0, hp_tend, hmem⟩ := mem_secondOrderTangentSet_iff.mp hp
  have hgrad0 := inner_gradient_eq_zero_of_isLocalMinOn_of_mem_gpCriticalCone hx hmin
    (hf.differentiableAt (by norm_num)) hg hu hsub
  let wSeq : ℕ → H₁ := fun k ↦ u + ((1 / 2 : ℝ) * t k) • pSeq k
  have hw_tend : Tendsto wSeq atTop (𝓝 u) := by
    simpa [wSeq] using tendsto_const_nhds.add ((tendsto_const_nhds.mul ht0).smul hp_tend)
  have hx_eq : ∀ k, xBar + t k • wSeq k = xBar + t k • u + ((1 / 2 : ℝ) * t k ^ 2) • pSeq k :=
    fun k ↦ by dsimp [wSeq]; rw [smul_add, smul_smul, ← add_assoc]; congr 2; ring
  have hcurve : Tendsto (fun k ↦ xBar + t k • wSeq k) atTop (𝓝[g ⁻¹' C] xBar) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_const_nhds.add (ht0.smul hw_tend),
      Eventually.of_forall fun k ↦ (hx_eq k).symm ▸ hmem k⟩
  have hlin : Tendsto (fun k ↦ ⟪gradient f xBar, pSeq k⟫_ℝ) atTop (𝓝 ⟪gradient f xBar, p⟫_ℝ) :=
    (((continuous_const : Continuous fun _ : H₁ ↦ gradient f xBar).inner
      (continuous_id (X := H₁))).tendsto p).comp hp_tend
  have hrem_lim : Tendsto (fun k ↦ ((1 / 2 : ℝ) * t k ^ 2)⁻¹ * (f (xBar + t k • wSeq k) - f xBar))
      atTop (𝓝 (⟪gradient f xBar, p⟫_ℝ + fderiv ℝ (fderiv ℝ f) xBar u u)) := by
    refine (hlin.add (tendsto_second_order_quotient hf ht_pos ht0 hw_tend)).congr fun k ↦ ?_
    have hfd_eq : fderiv ℝ f xBar (t k • wSeq k) =
        ((1 / 2 : ℝ) * t k ^ 2) * ⟪gradient f xBar, pSeq k⟫_ℝ := by
      dsimp [wSeq]; rw [map_smul, map_add, map_smul, smul_eq_mul, smul_eq_mul,
        ← inner_gradient_left, ← inner_gradient_left, hgrad0, zero_add]; ring
    rw [hfd_eq]; field_simp [(ht_pos k).ne']; ring
  exact ge_of_tendsto hrem_lim ((hcurve.eventually hmin).mono fun k hk ↦
    mul_nonneg (inv_nonneg.mpr (by positivity)) (sub_nonneg.mpr hk))

end PrimalComplete

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]

/-- Second-order necessary optimality condition under directional MSCQ: for a closed constraint
set `C`, at any local minimizer `xBar` of `(GP)` and any critical direction `u ∈ gpCriticalCone f
g C xBar` satisfying directional metric subregularity `HasDirMSCQ g C xBar u`, there exists a
directional M-multiplier `lam ∈ gpDirMMultipliers f g C xBar u` such that `lowerGenSupportFun
(secondOrderTangentSet C (g xBar) (fderiv ℝ g xBar u)) lam ≤` `fderiv ℝ (fderiv ℝ (fun x ↦
lagrangian f g x lam)) xBar u u` (and `0 ≤ ... - ...`). -/
theorem exists_mem_gpDirMMultipliers_second_order_necessary {f : H₁ → ℝ} {g : H₁ → H₂}
    {C : Set H₂} (hC : IsClosed C) {xBar u : H₁} (hx : xBar ∈ g ⁻¹' C)
    (hmin : IsLocalMinOn f (g ⁻¹' C) xBar) (hf : ContDiffAt ℝ 2 f xBar)
    (hg : ContDiffAt ℝ 2 g xBar) (hu : u ∈ gpCriticalCone f g C xBar)
    (hsub : HasDirMSCQ g C xBar u) :
    ∃ lam ∈ gpDirMMultipliers f g C xBar u,
      lowerGenSupportFun (secondOrderTangentSet C (g xBar) (fderiv ℝ g xBar u)) lam ≤
        (fderiv ℝ (fderiv ℝ (fun x ↦ lagrangian f g x lam)) xBar u u : EReal) ∧
      0 ≤ (fderiv ℝ (fderiv ℝ (fun x ↦ lagrangian f g x lam)) xBar u u : EReal) -
        lowerGenSupportFun (secondOrderTangentSet C (g xBar) (fderiv ℝ g xBar u)) lam := by
  let Dg := fderiv ℝ g xBar; let D2g := fderiv ℝ (fderiv ℝ g) xBar
  let T2C := secondOrderTangentSet C (g xBar) (Dg u)
  let T2S := secondOrderTangentSet (g ⁻¹' C) xBar u
  have hf_diff := hf.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hg_diff := hg.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hg1 : ContDiffAt ℝ 1 g xBar := hg.of_le one_le_two
  have hg_fd : HasFDerivAt g Dg xBar := hg_diff.hasFDerivAt
  have hg2 : HasFDerivAt (fderiv ℝ g) D2g xBar :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  by_cases hT2C : T2C.Nonempty
  · have hT2S_ne := nonempty_secondOrderTangentSet_preimage_of_hasDirMSCQ hsub hg1 hg_fd hg2 hT2C
    have hprimal := second_order_primal_ineq_of_isLocalMinOn hx hmin hf hg_diff hu hsub
    have hlower_le : lowerGenSupportFun T2S (-gradient f xBar) ≤
        (fderiv ℝ (fderiv ℝ f) xBar u u : EReal) :=
      (lowerGenSupportFun_le_supportFun (isClosed_secondOrderTangentSet _ _ _) _).trans
        ((supportFun_le_iff _).mpr fun p hp ↦ by
          rw [innerₗ_apply_apply, real_inner_comm, inner_neg_left, EReal.coe_le_coe_iff]
          linarith [hprimal p hp])
    have hex : ∀ k : ℕ, ∃ (xStar p : H₁), ‖xStar - (-gradient f xBar)‖ < 1 / ((k : ℝ) + 1) ∧
        xStar ∈ innerFrechetNormalCone T2S p ∧
        ⟪xStar, p⟫_ℝ < fderiv ℝ (fderiv ℝ f) xBar u u + 1 / ((k : ℝ) + 1) := fun k ↦ by
      have hlt := hlower_le.trans_lt (EReal.coe_lt_coe_iff.mpr
        (lt_add_of_pos_right (fderiv ℝ (fderiv ℝ f) xBar u u) (inv_nat_pos k)))
      rw [lowerGenSupportFun_of_nonempty hT2S_ne] at hlt
      obtain ⟨xStar, hxStar_lt, hxStar_ball⟩ := ((Filter.frequently_lt_of_liminf_lt
        (by isBoundedDefault) hlt).and_eventually (Metric.ball_mem_nhds (-gradient f xBar)
        (inv_nat_pos k))).exists
      obtain ⟨p, hp⟩ := iInf_lt_iff.mp hxStar_lt; obtain ⟨hp_mem, hp_lt⟩ := iInf_lt_iff.mp hp
      exact ⟨xStar, p, by simpa [Metric.mem_ball, dist_eq_norm] using hxStar_ball, hp_mem,
        EReal.coe_lt_coe_iff.mp hp_lt⟩
    choose xStarSeq pSeq hxStar_ball hfr_seq hinner_seq using hex
    have hxStar_lim : Tendsto xStarSeq atTop (𝓝 (-gradient f xBar)) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ (hxStar_ball k).le) tendsto_inv_nat)
    obtain ⟨κ, hsub_with⟩ := hsub
    have hT2S_eq : T2S = {p | Dg p + D2g u u ∈ T2C} :=
      secondOrderTangentSet_preimage_eq_of_contDiffAt_two ⟨κ, hsub_with⟩ hg
    have hmult : ∀ k : ℕ, ∃ yStar ∈ innerLimitingNormalCone T2C (Dg (pSeq k) + D2g u u),
        Dg.adjoint yStar = xStarSeq k ∧ ‖yStar‖ ≤ κ * ‖xStarSeq k‖ := fun k ↦ by
      have hfr_k := hfr_seq k; rw [hT2S_eq] at hfr_k
      exact exists_mem_limitingNormalCone_of_infDist_affine_preimage_le Dg (D2g u u)
        (isClosed_secondOrderTangentSet C (g xBar) (Dg u)) hfr_k.1 hsub_with.pos zero_lt_one
        (fun q _ ↦ by
          rw [← hT2S_eq]; exact infDist_secondOrderTangentSet_preimage_le_of_hasDirMSCQWith
            hsub_with hg1 hg_fd hg2) hfr_k
    choose yStarSeq hyStar_mem hyStar_adj hyStar_norm using hmult
    have hxStar_bd : ∀ k, ‖xStarSeq k‖ ≤ ‖gradient f xBar‖ + 1 := fun k ↦ by
      have htri := norm_add_le (xStarSeq k - (-gradient f xBar)) (-gradient f xBar)
      rw [sub_add_cancel, norm_neg] at htri
      have hk1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith [hxStar_ball k]
    obtain ⟨lam, _, φ, hφ_mono, hlam_lim⟩ :=
      (isCompact_closedBall (0 : H₂) (κ * (‖gradient f xBar‖ + 1))).tendsto_subseq fun k ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hyStar_norm k).trans (mul_le_mul_of_nonneg_left (hxStar_bd k) hsub_with.pos.le)
    have hdiag : ∀ k, (fun k ↦ Dg.adjoint (yStarSeq (φ k))) k = xStarSeq (φ k) :=
      fun k ↦ hyStar_adj (φ k)
    have hadj_eq : Dg.adjoint lam = -gradient f xBar := tendsto_nhds_unique
      (((Dg.adjoint.continuous.tendsto lam).comp hlam_lim).congr fun k ↦ hdiag k)
      (hxStar_lim.comp hφ_mono.tendsto_atTop)
    have hlam_dir : lam ∈ dirLimitingNormalCone C (g xBar) (Dg u) :=
      (isClosed_dirLimitingNormalCone C (g xBar) (Dg u)).mem_of_tendsto hlam_lim
        (Eventually.of_forall fun k ↦
          innerLimitingNormalCone_secondOrderTangentSet_subset_dirLimitingNormalCone hC hx (Dg u)
            _ (hyStar_mem (φ k)))
    have hlower_lam : lowerGenSupportFun T2C lam ≤
        (fderiv ℝ (fderiv ℝ (fun x ↦ lagrangian f g x lam)) xBar u u : EReal) := by
      have hbound_k : ∀ k, lowerGenSupportFun T2C (yStarSeq (φ k)) ≤ ((fderiv ℝ (fderiv ℝ f)
          xBar u u + 1 / ((φ k : ℝ) + 1) + ⟪yStarSeq (φ k), D2g u u⟫_ℝ : ℝ) : EReal) := fun k ↦
        (lowerGenSupportFun_le_of_mem_innerLimitingNormalCone (hyStar_mem (φ k))).trans (by
          rw [EReal.coe_le_coe_iff, inner_add_right, ← ContinuousLinearMap.adjoint_inner_left,
            hyStar_adj (φ k)]; linarith [hinner_seq (φ k)])
      have hlim_rhs : Tendsto (fun k ↦ ((fderiv ℝ (fderiv ℝ f) xBar u u + 1 / ((φ k : ℝ) + 1) +
          ⟪yStarSeq (φ k), D2g u u⟫_ℝ : ℝ) : EReal)) atTop
          (𝓝 ((fderiv ℝ (fderiv ℝ f) xBar u u + ⟪lam, D2g u u⟫_ℝ : ℝ) : EReal)) := by
        refine EReal.tendsto_coe.mpr ?_
        simpa using (tendsto_const_nhds.add (tendsto_inv_nat.comp hφ_mono.tendsto_atTop)).add
          ((((continuous_id (X := H₂)).inner continuous_const).tendsto lam).comp hlam_lim)
      have hle_lim : lowerGenSupportFun T2C lam ≤
          ((fderiv ℝ (fderiv ℝ f) xBar u u + ⟪lam, D2g u u⟫_ℝ : ℝ) : EReal) := calc
        lowerGenSupportFun T2C lam ≤ Filter.liminf (fun k ↦ lowerGenSupportFun T2C (yStarSeq (φ k)))
          atTop := ((lowerSemicontinuous_lowerGenSupportFun T2C).le_liminf lam).trans
            hlam_lim.liminf_le_liminf_comp
        _ ≤ Filter.liminf (fun k ↦ ((fderiv ℝ (fderiv ℝ f) xBar u u + 1 / ((φ k : ℝ) + 1) +
            ⟪yStarSeq (φ k), D2g u u⟫_ℝ : ℝ) : EReal)) atTop :=
            Filter.liminf_le_liminf (Eventually.of_forall hbound_k)
        _ = ((fderiv ℝ (fderiv ℝ f) xBar u u + ⟪lam, D2g u u⟫_ℝ : ℝ) : EReal) := hlim_rhs.liminf_eq
      rwa [fderiv_fderiv_lagrangian_apply hf hg]
    exact ⟨lam, ⟨hlam_dir, by rw [gradient_lagrangian_eq hf_diff hg_diff, hadj_eq,
      add_neg_cancel]⟩, hlower_lam, ereal_coe_sub_nonneg_iff.mpr hlower_lam⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hT2C; rcases hsub with ⟨κ, hsub_with⟩
    obtain ⟨U, hU_open, huU, _, _, _, _, hU⟩ := hsub_with.exists_isOpen_nhds
    obtain ⟨lam, hlam_tan, hadj⟩ :=
      innerLimitingNormalCone_posTangentConeAt_preimage_subset_of_isOpen hU_open
        (fun u' hu' ↦ (hU u' hu').2) hg_fd huU
        (innerFrechetNormalCone_subset_innerLimitingNormalCone _ _
          (neg_gradient_mem_innerFrechetNormalCone_posTangentConeAt hx hmin hf_diff hg_diff hu
            ⟨κ, hsub_with⟩))
    refine ⟨lam, ⟨innerLimitingNormalCone_posTangentConeAt_subset_dirLimitingNormalCone hC
      (g xBar) (Dg u) hlam_tan, by rw [gradient_lagrangian_eq hf_diff hg_diff, hadj,
      add_neg_cancel]⟩, ?_, ?_⟩
    · change lowerGenSupportFun T2C lam ≤ _; rw [hT2C, lowerGenSupportFun_empty]; exact bot_le
    · change 0 ≤ _ - lowerGenSupportFun T2C lam; rw [hT2C, lowerGenSupportFun_empty]; simp

/-- Second-order necessary optimality condition under directional nondegeneracy: for a closed
constraint set `C`, at any local minimizer `xBar` of `(GP)` and any critical direction `u ∈
gpCriticalCone f g C xBar` satisfying the directional nondegeneracy condition, `gpDirSMultipliers
f g C xBar u = gpDirMMultipliers f g C xBar u = {lam₀}` is a singleton and `supportFun (innerₗ
H₂) (secondOrderTangentSet C (g xBar) (fderiv ℝ g xBar u)) lam₀ ≤` `fderiv ℝ (fderiv ℝ (fun x ↦
lagrangian f g x lam₀)) xBar u u` (and `0 ≤ ... - ...`). -/
theorem unique_gpDirSMultipliers_second_order_necessary {f : H₁ → ℝ} {g : H₁ → H₂} {C : Set H₂}
    (hC : IsClosed C) {xBar u : H₁} (hx : xBar ∈ g ⁻¹' C)
    (hmin : IsLocalMinOn f (g ⁻¹' C) xBar) (hf : ContDiffAt ℝ 2 f xBar)
    (hg : ContDiffAt ℝ 2 g xBar) (hu : u ∈ gpCriticalCone f g C xBar)
    (hnd : ∀ yStar ∈ Submodule.span ℝ (dirLimitingNormalCone C (g xBar) (fderiv ℝ g xBar u)),
      (fderiv ℝ g xBar).adjoint yStar = 0 → yStar = 0) :
    ∃ lam₀, gpDirSMultipliers f g C xBar u = {lam₀} ∧
      gpDirMMultipliers f g C xBar u = {lam₀} ∧
      supportFun (innerₗ H₂) (secondOrderTangentSet C (g xBar) (fderiv ℝ g xBar u)) lam₀ ≤
        (fderiv ℝ (fderiv ℝ (fun x ↦ lagrangian f g x lam₀)) xBar u u : EReal) ∧
      0 ≤ (fderiv ℝ (fderiv ℝ (fun x ↦ lagrangian f g x lam₀)) xBar u u : EReal) -
        supportFun (innerₗ H₂) (secondOrderTangentSet C (g xBar) (fderiv ℝ g xBar u)) lam₀ := by
  let Dg := fderiv ℝ g xBar; let D2g := fderiv ℝ (fderiv ℝ g) xBar
  let T2C := secondOrderTangentSet C (g xBar) (Dg u)
  have hf_diff := hf.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hg_diff := hg.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hg_fd : HasFDerivAt g Dg xBar := hg_diff.hasFDerivAt
  obtain ⟨κ, hsub_with⟩ := hasDirMSCQ_of_directionalNondegeneracy hC hx (hg.of_le one_le_two)
    hg_fd hnd
  obtain ⟨U, hU_open, huU, _, _, _, _, hU⟩ := hsub_with.exists_isOpen_nhds
  obtain ⟨hKL, hsurj⟩ := exists_submodule_of_directionalNondegeneracy hC hx u hnd
  have hfr_u := neg_gradient_mem_innerFrechetNormalCone_posTangentConeAt hx hmin hf_diff hg_diff hu
    ⟨κ, hsub_with⟩
  rw [innerFrechetNormalCone_posTangentConeAt_preimage_eq_of_isOpen hU_open
    (fun u' hu' ↦ (hU u' hu').2) hg_fd huU ⟨_, hKL, hsurj⟩] at hfr_u
  obtain ⟨lam₀, hlam₀_S, hadj₀⟩ := hfr_u
  have hlam₀_memS : lam₀ ∈ gpDirSMultipliers f g C xBar u :=
    ⟨hlam₀_S, by rw [gradient_lagrangian_eq hf_diff hg_diff, hadj₀, add_neg_cancel]⟩
  have hlam₀_M := gpDirSMultipliers_subset_gpDirMMultipliers hC xBar u hlam₀_memS
  have huniq_M : ∀ lam ∈ gpDirMMultipliers f g C xBar u, lam = lam₀ := fun lam hlam ↦ by
    have hgrad1 : gradient f xBar + Dg.adjoint lam = 0 := by
      simpa only [gradient_lagrangian_eq hf_diff hg_diff] using hlam.2
    have hgrad0 : gradient f xBar + Dg.adjoint lam₀ = 0 := by
      simpa only [gradient_lagrangian_eq hf_diff hg_diff] using hlam₀_M.2
    have hadj_diff : Dg.adjoint (lam - lam₀) = 0 := by
      rw [map_sub, sub_eq_zero]
      calc Dg.adjoint lam = -gradient f xBar := eq_neg_of_add_eq_zero_right hgrad1
        _ = Dg.adjoint lam₀ := (eq_neg_of_add_eq_zero_right hgrad0).symm
    exact sub_eq_zero.mp (hnd (lam - lam₀)
      (Submodule.sub_mem _ (Submodule.subset_span hlam.1) (Submodule.subset_span hlam₀_M.1))
      hadj_diff)
  have hsup : supportFun (innerₗ H₂) T2C lam₀ ≤
      (fderiv ℝ (fderiv ℝ (fun x ↦ lagrangian f g x lam₀)) xBar u u : EReal) := by
    rw [supportFun_le_iff]; intro q hq
    rw [innerₗ_apply_apply, real_inner_comm, EReal.coe_le_coe_iff,
      fderiv_fderiv_lagrangian_apply hf hg]
    obtain ⟨p, l, heq, hl⟩ := hsurj (q - D2g u u)
    let L := Convex.linealitySpace (dirClarkeTangentCone C (g xBar) (Dg u))
    have hneg_l : -l ∈ dirClarkeTangentCone C (g xBar) (Dg u) := by
      simpa using (Convex.mem_linealitySpace_iff_forall.mp (L.neg_mem hl)) 0
        (zero_mem_dirClarkeTangentCone_iff.mpr hx) 1
    have h2 : Dg p = q - l - D2g u u := by
      rw [eq_sub_of_add_eq heq]; abel
    have hp_T2S : p ∈ secondOrderTangentSet (g ⁻¹' C) xBar u := by
      rw [secondOrderTangentSet_preimage_eq_of_contDiffAt_two ⟨κ, hsub_with⟩ hg]
      have hsub_eq : Dg p + D2g u u = q + (-l) := by rw [h2]; abel
      dsimp [T2C]; rw [hsub_eq, ← secondOrderTangentSet_add_dirClarkeTangentCone hC hx (Dg u)]
      exact ⟨q, hq, -l, hneg_l, rfl⟩
    have hprimal := second_order_primal_ineq_of_isLocalMinOn hx hmin hf hg_diff hu
      ⟨κ, hsub_with⟩ p hp_T2S
    have hl_orth : ⟪lam₀, l⟫_ℝ = 0 := by
      have hl_pol : l ∈ Metric.polarCone
          (Submodule.span ℝ (dirLimitingNormalCone C (g xBar) (Dg u)) : Set H₂) :=
        (polarCone_span_dirLimitingNormalCone_eq_linealitySpace_dirClarkeTangentCone
          hC hx (Dg u)).symm ▸ hl
      rw [Metric.mem_polarCone_iff] at hl_pol
      have hpos1 := hl_pol lam₀ (Submodule.subset_span hlam₀_M.1)
      have hneg1 := hl_pol (-lam₀) (Submodule.neg_mem _ (Submodule.subset_span hlam₀_M.1))
      rw [inner_neg_right] at hneg1; rw [real_inner_comm]; linarith
    have h1 : gradient f xBar = -Dg.adjoint lam₀ := by rw [← neg_eq_iff_eq_neg]; exact hadj₀.symm
    have hgrad_p : ⟪gradient f xBar, p⟫_ℝ = -⟪lam₀, q⟫_ℝ + ⟪lam₀, D2g u u⟫_ℝ := by
      rw [h1, inner_neg_left, ContinuousLinearMap.adjoint_inner_left, h2, inner_sub_right,
        inner_sub_right, hl_orth, sub_zero]; ring
    linarith
  exact ⟨lam₀,
    by ext lam; exact ⟨fun h ↦ huniq_M lam (gpDirSMultipliers_subset_gpDirMMultipliers hC xBar u h),
      fun h ↦ h ▸ hlam₀_memS⟩,
    by ext lam; exact ⟨huniq_M lam, fun h ↦ h ▸ hlam₀_M⟩,
    hsup, ereal_coe_sub_nonneg_iff.mpr hsup⟩

end NecessaryConditions

/-! ### Part 3: Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Active 2D `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)` with `C = parabolaEpiSet`:
for `f x = x 1 + (1 / 2) * x 0 ^ 2`, `g = id`, `xBar = 0`, and `u = e₀`:
- `e₀ ∈ gpCriticalCone f g parabolaEpiSet 0` (positive) whereas
  `e₁ ∉ gpCriticalCone f g parabolaEpiSet 0` (negative);
- `-e₁ ∈ gpDirSMultipliers f g parabolaEpiSet 0 e₀` (positive) whereas
  `0 ∉ gpDirMMultipliers f g parabolaEpiSet 0 e₀` (negative, since `gradient f 0 = e₁ ≠ 0`);
- directional nondegeneracy holds and yields unique multipliers `{-e₁}` with
  `supportFun (innerₗ _) T²_C(0; e₀) (-e₁) ≤ D²_{xx} L(0, -e₁)(e₀, e₀)`. -/
theorem gpCriticalCone_and_multipliers_parabolaEpiSet_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 1 + (1 / 2 : ℝ) * x 0 ^ 2
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    e₀ ∈ gpCriticalCone f g parabolaEpiSet 0 ∧
      e₁ ∉ gpCriticalCone f g parabolaEpiSet 0 ∧
      -e₁ ∈ gpDirSMultipliers f g parabolaEpiSet 0 e₀ ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∉ gpDirMMultipliers f g parabolaEpiSet 0 e₀ ∧
      gpDirSMultipliers f g parabolaEpiSet 0 e₀ = {-e₁} ∧
      gpDirMMultipliers f g parabolaEpiSet 0 e₀ = {-e₁} ∧
      supportFun (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (secondOrderTangentSet parabolaEpiSet (g 0) (fderiv ℝ g 0 e₀)) (-e₁) ≤
        (fderiv ℝ (fderiv ℝ (fun x ↦ lagrangian f g x (-e₁))) 0 e₀ e₀ : EReal) := by
  intro e₀ e₁ f g
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hf_c2 : ContDiffAt ℝ 2 f 0 :=
    (p1.contDiff.add ((p0.contDiff.pow 2).const_smul (1 / 2 : ℝ))).contDiffAt
  have hg_c2 : ContDiffAt ℝ 2 g 0 := contDiff_id.contDiffAt
  have hf_grad0 : HasGradientAt f e₁ 0 := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hp0_sq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * x 0 ^ 2)
        (0 : _ →L[ℝ] ℝ) 0 := ((by simpa [p0] using
          (p0.hasFDerivAt (x := (0 : EuclideanSpace ℝ (Fin 2)))).pow 2 : HasFDerivAt
          (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2) (0 : _ →L[ℝ] ℝ) 0).const_smul
          (1 / 2 : ℝ)).congr_fderiv (by simp)
    refine (p1.hasFDerivAt.add hp0_sq).congr_fderiv ?_
    ext v; rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]; simp [p1]
  have hg_fd0 : HasFDerivAt g (ContinuousLinearMap.id ℝ _) 0 := hasFDerivAt_id 0
  have hx0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ g ⁻¹' parabolaEpiSet := by
    simp [g, mem_parabolaEpiSet_iff]
  have hclosed_parab : IsClosed parabolaEpiSet := by
    rw [show parabolaEpiSet = {u : EuclideanSpace ℝ (Fin 2) | u 0 ^ 2 - u 1 ≤ 0} by
      ext u; simp [mem_parabolaEpiSet_iff]]
    exact isClosed_le ((p0.continuous.pow 2).sub p1.continuous) continuous_const
  have he₀_crit : e₀ ∈ gpCriticalCone f g parabolaEpiSet 0 :=
    (mem_gpCriticalCone_iff_of_hasGradientAt hf_grad0 hg_fd0).mpr
      ⟨mem_posTangentConeAt_of_mem_secondOrderTangentSet
        two_smul_single_one_mem_secondOrderTangentSet_parabolaEpiSet,
        by simp [e₀, e₁, EuclideanSpace.inner_single_left]⟩
  have he₁_not : e₁ ∉ gpCriticalCone f g parabolaEpiSet 0 := by
    rw [mem_gpCriticalCone_iff_of_hasGradientAt hf_grad0 hg_fd0]
    rintro ⟨_, hle⟩; simp [e₁] at hle; norm_num at hle
  have hmin : IsLocalMinOn f (g ⁻¹' parabolaEpiSet) 0 :=
    eventually_nhdsWithin_of_forall fun x hx ↦ by
      have hx' : x 0 ^ 2 ≤ x 1 := mem_parabolaEpiSet_iff.mp hx
      change f 0 ≤ f x
      have hf0 : f 0 = 0 := by simp [f]
      rw [hf0]; dsimp [f]; nlinarith [sq_nonneg (x 0)]
  have hnot0 : (0 : EuclideanSpace ℝ (Fin 2)) ∉ gpDirMMultipliers f g parabolaEpiSet 0 e₀ := by
    rw [mem_gpDirMMultipliers_iff_of_differentiableAt (hf_c2.differentiableAt (by norm_num))
      (hg_c2.differentiableAt (by norm_num)), hf_grad0.gradient, map_zero, add_zero]
    intro h
    have h1 := congrArg (fun v ↦ ⟪v, e₁⟫_ℝ) h.2
    simp [e₁] at h1
  obtain ⟨lam₀, hS_sing, hM_sing, hsup_le, _⟩ := unique_gpDirSMultipliers_second_order_necessary
    hclosed_parab hx0 hmin hf_c2 hg_c2 he₀_crit fun yStar _ hadj ↦ by
      simpa [hg_fd0.fderiv, ContinuousLinearMap.adjoint_id] using hadj
  have hneg_e₁_prox : -e₁ ∈ innerProximalNormalCone parabolaEpiSet 0 :=
    ⟨hx0, 1, zero_lt_one, fun y hy ↦ by
      have hy' : y 0 ^ 2 ≤ y 1 := mem_parabolaEpiSet_iff.mp hy
      have hin : ⟪-e₁, y - 0⟫_ℝ = -y 1 := by
        rw [sub_zero, inner_neg_left, EuclideanSpace.inner_single_left]; simp
      linarith [sq_nonneg (y 0), sq_nonneg ‖y - 0‖]⟩
  have hgrad_L : gradient (fun x ↦ lagrangian f g x (-e₁)) 0 = 0 := by
    rw [gradient_lagrangian_eq (hf_c2.differentiableAt (by norm_num))
      (hg_c2.differentiableAt (by norm_num)), hf_grad0.gradient, hg_fd0.fderiv,
      ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, add_neg_cancel]
  have hmem_S : -e₁ ∈ gpDirSMultipliers f g parabolaEpiSet 0 e₀ := by
    refine gpDirProxMultipliers_subset_gpDirSMultipliers f g parabolaEpiSet 0 e₀
      ⟨innerProximalNormalCone_inter_orthogonal_subset_dirProximalNormalCone
        (hg_fd0.fderiv ▸ he₀_crit.1) ⟨hneg_e₁_prox, ?_⟩, hgrad_L⟩
    change ⟪-e₁, fderiv ℝ g 0 e₀⟫_ℝ = 0
    rw [hg_fd0.fderiv, ContinuousLinearMap.id_apply, inner_neg_left,
      EuclideanSpace.inner_single_left]; simp [e₀]
  have hlam₀_eq : lam₀ = -e₁ := by
    have h1 := hmem_S; rw [hS_sing, Set.mem_singleton_iff] at h1; exact h1.symm
  rw [hlam₀_eq] at hS_sing hM_sing hsup_le
  exact ⟨he₀_crit, he₁_not, hmem_S, hnot0, hS_sing, hM_sing, hsup_le⟩

/-- Negative necessity witness on `ℝ`: without `HasDirMSCQ`, for `f x = x`, `g x = x ^ 2`, and
`C = Set.Iic 0` at local minimizer `xBar = 0`, `-1 ∈ gpCriticalCone f g C 0`, yet
`gpDirMMultipliers f g C 0 (-1) = ∅`. -/
theorem not_exists_gpDirMMultipliers_sq_zero_witness :
    let f : ℝ → ℝ := id; let g : ℝ → ℝ := fun x ↦ x ^ 2; let C : Set ℝ := Set.Iic (0 : ℝ)
    (-1 : ℝ) ∈ gpCriticalCone f g C 0 ∧ gpDirMMultipliers f g C 0 (-1) = ∅ := by
  intro f g C
  have hf0 : HasGradientAt f (1 : ℝ) 0 := (hasDerivAt_id (0 : ℝ)).hasGradientAt
  have hg0 : HasFDerivAt g (0 : ℝ →L[ℝ] ℝ) 0 := by
    simpa [g] using (hasDerivAt_pow 2 (0 : ℝ)).hasFDerivAt
  refine ⟨(mem_gpCriticalCone_iff_of_hasGradientAt hf0 hg0).mpr
    ⟨zero_mem_posTangentConeAt_of_mem (by simp [g, C]), by simp⟩,
    Set.eq_empty_of_forall_notMem fun lam hlam ↦ ?_⟩
  rw [mem_gpDirMMultipliers_iff_of_differentiableAt hf0.differentiableAt hg0.differentiableAt,
    hf0.gradient, hg0.fderiv] at hlam
  have h1 : (1 : ℝ) = 0 := by simpa using hlam.2
  exact one_ne_zero h1

end Witnesses

end Papers.arxiv_2203_10015
