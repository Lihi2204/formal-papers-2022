module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shtoff, "Efficient algorithms for
   implementing incremental proximal-point methods", arXiv:2205.01457 (v2),
   https://arxiv.org/abs/2205.01457. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SparseSphere.Basic
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2205_01457.ConjugateLosses
public import Papers.arxiv_2205_01457.ConvexDuality

import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import Mathlib.Topology.Algebra.Module.Equiv.Prod
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Regularized Convex-onto-Linear Proximal Operators

Formalization of the one-dimensional dual reduction, Moreau-envelope differentiability, derivative
bracketing, and standard regularizer proximal operators (`EuclideanSpace.l1Norm`, `l2SqReg`,
`l2NormReg`) for minimizing `h (⟪a, x⟫ + b) + r x + (1 / (2 * η)) * ‖x - xₜ‖ ^ 2` on
`EuclideanSpace ℝ (Fin d)`, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). (In the source paper's non-compact domain discussion, "interior of `dom(h)`" and
"`h*` is strictly concave" are minor prose slips for "interior of `dom(h*)`" and "`h*` is strictly
convex", matching the surrounding derivations.)
-/

public section

noncomputable section

namespace Papers.arxiv_2205_01457

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient

/-! ### Private epigraph and `EReal` helpers -/

section Helpers

private lemma eq_coe_of_ne_top_ne_bot {z : EReal} (htop : z ≠ ⊤) (hbot : z ≠ ⊥) :
    ∃ r : ℝ, z = r := ⟨z.toReal, (EReal.coe_toReal htop hbot).symm⟩

private lemma ereal_add_coe_le_iff (u v : EReal) (c : ℝ) :
    u + (c : EReal) ≤ v + (c : EReal) ↔ u ≤ v := by
  induction u using EReal.rec <;> induction v using EReal.rec <;>
    simp [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.top_add_of_ne_bot]

private lemma convex_epigraph_coe_of_convexOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f : E → ℝ) (hf : ConvexOn ℝ Set.univ f) :
    Convex ℝ {p : E × ℝ | (f p.1 : EReal) ≤ (p.2 : EReal)} := by
  convert hf.convex_epigraph using 1; ext p; simp [EReal.coe_le_coe_iff]

private lemma convex_epigraph_add {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f g : E → EReal) (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ x, g x ≠ ⊥)
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg : Convex ℝ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ {p : E × ℝ | f p.1 + g p.1 ≤ (p.2 : EReal)} := by
  intro p hp q hq a₁ a₂ ha₁ ha₂ hsum
  have htf {x : E} {r : ℝ} (h : f x + g x ≤ (r : EReal)) : f x ≠ ⊤ := fun ht ↦ by
    rw [ht, EReal.top_add_of_ne_bot (hg_bot x)] at h
    exact not_top_lt (lt_of_le_of_lt h (EReal.coe_lt_top r))
  have htg {x : E} {r : ℝ} (h : f x + g x ≤ (r : EReal)) : g x ≠ ⊤ := fun ht ↦ by
    rw [ht, EReal.add_top_of_ne_bot (hf_bot x)] at h
    exact not_top_lt (lt_of_le_of_lt h (EReal.coe_lt_top r))
  have hle {x : E} {r : ℝ} (h : f x + g x ≤ (r : EReal)) : (f x).toReal + (g x).toReal ≤ r := by
    have h' := h
    rwa [← EReal.coe_toReal (htf h) (hf_bot x), ← EReal.coe_toReal (htg h) (hg_bot x),
      ← EReal.coe_add, EReal.coe_le_coe_iff] at h'
  refine (add_le_add (TauCeti.le_coe_of_convex_epigraph hf (htf hp) (htf hq) ha₁ ha₂ hsum)
    (TauCeti.le_coe_of_convex_epigraph hg (htg hp) (htg hq) ha₁ ha₂ hsum)).trans ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith [hle hp, hle hq]

private lemma lsc_add_of_ne_bot {X : Type*} [TopologicalSpace X] {f g : X → EReal}
    (hf_lsc : LowerSemicontinuous f) (hg_lsc : LowerSemicontinuous g)
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ x, g x ≠ ⊥) :
    LowerSemicontinuous (fun x ↦ f x + g x) := by
  intro x t hxt; dsimp only at hxt ⊢
  rcases eq_or_ne t ⊥ with rfl | ht_bot
  · exact Filter.Eventually.of_forall fun y ↦
      bot_lt_iff_ne_bot.2 (EReal.add_ne_bot_iff.2 ⟨hf_bot y, hg_bot y⟩)
  have ht_top : t ≠ ⊤ := ne_top_of_lt hxt
  rw [← EReal.coe_toReal ht_top ht_bot] at hxt ⊢
  rcases eq_or_ne (f x) ⊤ with hfx | hfx
  · obtain ⟨cg, hcg⟩ : ∃ cg : ℝ, (cg : EReal) < g x :=
      (eq_or_ne (g x) ⊤).elim (fun hgx ↦ ⟨0, hgx ▸ EReal.coe_lt_top 0⟩) fun hgx ↦
        ⟨(g x).toReal - 1, (EReal.coe_lt_coe_iff.2 (sub_one_lt _)).trans_eq
          (EReal.coe_toReal hgx (hg_bot x))⟩
    filter_upwards [hf_lsc x _ (hfx ▸ EReal.coe_lt_top (t.toReal - cg + 1)), hg_lsc x _ hcg]
      with y hyf hyg
    exact (EReal.coe_lt_coe_iff.2 (by linarith)).trans_le
      ((EReal.coe_add _ _).le.trans (add_le_add hyf.le hyg.le))
  · rcases eq_or_ne (g x) ⊤ with hgx | hgx
    · have hfx' : (((f x).toReal - 1 : ℝ) : EReal) < f x :=
        (EReal.coe_lt_coe_iff.2 (sub_one_lt _)).trans_eq (EReal.coe_toReal hfx (hf_bot x))
      filter_upwards [hf_lsc x _ hfx', hg_lsc x _ (hgx ▸ EReal.coe_lt_top
        (t.toReal - ((f x).toReal - 1) + 1))] with y hyf hyg
      exact (EReal.coe_lt_coe_iff.2 (by linarith)).trans_le
        ((EReal.coe_add _ _).le.trans (add_le_add hyf.le hyg.le))
    · rw [← EReal.coe_toReal hfx (hf_bot x), ← EReal.coe_toReal hgx (hg_bot x),
        ← EReal.coe_add, gt_iff_lt, EReal.coe_lt_coe_iff] at hxt
      set δ := ((f x).toReal + (g x).toReal - t.toReal) / 3
      have hfx' : (((f x).toReal - δ : ℝ) : EReal) < f x :=
        (EReal.coe_lt_coe_iff.2 (by simp only [δ]; linarith)).trans_eq
          (EReal.coe_toReal hfx (hf_bot x))
      have hgx' : (((g x).toReal - δ : ℝ) : EReal) < g x :=
        (EReal.coe_lt_coe_iff.2 (by simp only [δ]; linarith)).trans_eq
          (EReal.coe_toReal hgx (hg_bot x))
      filter_upwards [hf_lsc x _ hfx', hg_lsc x _ hgx'] with y hyf hyg
      exact (EReal.coe_lt_coe_iff.2 (by simp only [δ]; linarith)).trans_le
        ((EReal.coe_add _ _).le.trans (add_le_add hyf.le hyg.le))

private lemma reg_sum_regularity {d : ℕ} {h : ℝ → EReal}
    (hh_bot : ∀ z, h z ≠ ⊥) (hh_conv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (hh_lsc : LowerSemicontinuous h) {r : EuclideanSpace ℝ (Fin d) → EReal}
    (hr_bot : ∀ x, r x ≠ ⊥)
    (hr_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | r p.1 ≤ (p.2 : EReal)})
    (hr_lsc : LowerSemicontinuous r) (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    (∀ x, h (⟪a, x⟫ + b) + r x ≠ ⊥) ∧
      Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | h (⟪a, p.1⟫ + b) + r p.1 ≤ (p.2 : EReal)} ∧
      LowerSemicontinuous (fun x ↦ h (⟪a, x⟫ + b) + r x) := by
  refine ⟨fun x ↦ EReal.add_ne_bot_iff.2 ⟨hh_bot _, hr_bot x⟩,
    convex_epigraph_add (fun x ↦ h (⟪a, x⟫ + b)) r (fun _ ↦ hh_bot _) hr_bot
      (fun p hp q hq a₁ a₂ ha₁ ha₂ hsum ↦ ?_) hr_conv,
    lsc_add_of_ne_bot (hh_lsc.comp ((continuous_const.inner continuous_id).add continuous_const))
      hr_lsc (fun _ ↦ hh_bot _) hr_bot⟩
  have hlin : a₁ * (⟪a, p.1⟫ + b) + a₂ * (⟪a, q.1⟫ + b) = ⟪a, a₁ • p.1 + a₂ • q.1⟫ + b := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    calc a₁ * (⟪a, p.1⟫ + b) + a₂ * (⟪a, q.1⟫ + b)
        = a₁ * ⟪a, p.1⟫ + a₂ * ⟪a, q.1⟫ + (a₁ + a₂) * b := by ring
      _ = a₁ * ⟪a, p.1⟫ + a₂ * ⟪a, q.1⟫ + b := by rw [hsum, one_mul]
  simpa [smul_eq_mul, hlin] using
    hh_conv (x := (⟪a, p.1⟫ + b, p.2)) (y := (⟪a, q.1⟫ + b, q.2)) hp hq ha₁ ha₂ hsum

private lemma toNNReal_pos_of_pos {η : ℝ} (hη : 0 < η) : 0 < η.toNNReal :=
  Real.toNNReal_pos.mpr hη

end Helpers

/-! ### Standard Euclidean regularizers and proximal operators -/

section Regularizers

variable {d : ℕ}

/-- The extended-real scaled `ℓ₁` regularizer `y ↦ (μ * EuclideanSpace.l1Norm y : EReal)` is
proper for every `μ : ℝ`. -/
theorem isProper_mul_l1Norm (μ : ℝ) :
    TauCeti.IsProper (fun x : EuclideanSpace ℝ (Fin d) ↦
      ((μ * EuclideanSpace.l1Norm x : ℝ) : EReal)) :=
  TauCeti.isProper_coe _

/-- The extended-real scaled `ℓ₁` regularizer is lower semicontinuous. -/
theorem lowerSemicontinuous_mul_l1Norm_ereal (μ : ℝ) :
    LowerSemicontinuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      ((μ * EuclideanSpace.l1Norm x : ℝ) : EReal)) :=
  (EReal.continuous_coe_iff.mpr
    (continuous_const.mul EuclideanSpace.continuous_l1Norm)).lowerSemicontinuous

/-- `x ↦ μ * EuclideanSpace.l1Norm x` is convex on `Set.univ` whenever `0 ≤ μ`. -/
theorem convexOn_mul_l1Norm {μ : ℝ} (hμ : 0 ≤ μ) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin d) ↦ μ * EuclideanSpace.l1Norm x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [show a * (μ * EuclideanSpace.l1Norm x) + b * (μ * EuclideanSpace.l1Norm y) =
    μ * (a * EuclideanSpace.l1Norm x + b * EuclideanSpace.l1Norm y) by ring]
  refine mul_le_mul_of_nonneg_left ?_ hμ
  calc EuclideanSpace.l1Norm (a • x + b • y)
      ≤ EuclideanSpace.l1Norm (a • x) + EuclideanSpace.l1Norm (b • y) :=
        EuclideanSpace.l1Norm_add_le _ _
    _ = a * EuclideanSpace.l1Norm x + b * EuclideanSpace.l1Norm y := by
        rw [EuclideanSpace.l1Norm_smul, EuclideanSpace.l1Norm_smul, abs_of_nonneg ha,
          abs_of_nonneg hb]

/-- The real epigraph of the extended-real scaled `ℓ₁` regularizer is convex for `0 ≤ μ`. -/
theorem convex_epigraph_mul_l1Norm {μ : ℝ} (hμ : 0 ≤ μ) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ |
      ((μ * EuclideanSpace.l1Norm p.1 : ℝ) : EReal) ≤ (p.2 : EReal)} :=
  convex_epigraph_coe_of_convexOn _ (convexOn_mul_l1Norm hμ)

/-- Componentwise sign-shrinkage representation `max (|x i| - lam) 0 * Real.sign (x i)` of
`EuclideanSpace.softThreshold`. -/
theorem softThreshold_apply_eq_max_mul_sign {lam : ℝ} (hlam : 0 ≤ lam)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (EuclideanSpace.softThreshold lam x) i = max (|x i| - lam) 0 * Real.sign (x i) := by
  rw [EuclideanSpace.softThreshold_apply]
  rcases le_or_gt |x i| lam with habs | habs
  · rw [Real.softThreshold_of_abs_le habs, max_eq_right (sub_nonpos.mpr habs), zero_mul]
  · rcases lt_abs.mp habs with hpos | hneg
    · have hx : 0 < x i := lt_of_le_of_lt hlam hpos
      rw [Real.softThreshold_of_ge hlam hpos.le, abs_of_pos hx, max_eq_left (by linarith),
        Real.sign_of_pos hx, mul_one]
    · have hx : x i < 0 := by linarith
      rw [Real.softThreshold_of_le_neg hlam (by linarith), abs_of_neg hx,
        max_eq_left (by linarith), Real.sign_of_neg hx]; ring

/-- Exact proximal operator of `y ↦ ((μ * EuclideanSpace.l1Norm y : ℝ) : EReal)`: coordinatewise
soft thresholding at threshold `η * μ`. -/
theorem proximalMap_mul_l1Norm {η μ : ℝ} (hη : 0 < η) (hμ : 0 ≤ μ)
    (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.proximalMap (fun y ↦ ((μ * EuclideanSpace.l1Norm y : ℝ) : EReal)) ⟨η, hη.le⟩ x =
      EuclideanSpace.softThreshold (η * μ) x := by
  symm
  let τ : ℝ≥0 := ⟨η, hη.le⟩; have hτ : 0 < τ := hη; have hτ_coe : (τ : ℝ) = η := rfl
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent (isProper_mul_l1Norm μ)
      (convex_epigraph_mul_l1Norm hμ) (lowerSemicontinuous_mul_l1Norm_ereal μ) hτ,
    TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  intro z
  have hsoft := (EuclideanSpace.proximal_le_forall_iff_eq_softThreshold
    (mul_nonneg hη.le hμ) x (EuclideanSpace.softThreshold (η * μ) x)).mpr rfl z
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ,
    dist_eq_norm, dist_eq_norm, hτ_coe, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
    EuclideanSpace.l1Norm_def, EuclideanSpace.l1Norm_def]
  have hdiv := div_le_div_of_nonneg_right hsoft hη.le
  have h1 : ((1 / 2) * ‖x - EuclideanSpace.softThreshold (η * μ) x‖ ^ 2 +
      (η * μ) * ∑ j : Fin d, |(EuclideanSpace.softThreshold (η * μ) x) j|) / η =
      μ * (∑ i : Fin d, |(EuclideanSpace.softThreshold (η * μ) x) i|) +
        ‖x - EuclideanSpace.softThreshold (η * μ) x‖ ^ 2 / (2 * η) := by field_simp [hη.ne']; ring
  have h2 : ((1 / 2) * ‖x - z‖ ^ 2 + (η * μ) * ∑ j : Fin d, |z j|) / η =
      μ * (∑ i : Fin d, |z i|) + ‖x - z‖ ^ 2 / (2 * η) := by field_simp [hη.ne']; ring
  linarith

/-- Proximal operator of the unscaled canonical `ℓ₁` norm `EuclideanSpace.l1Norm`. -/
theorem proximalMap_l1Norm {η : ℝ} (hη : 0 < η) (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.proximalMap (fun y : EuclideanSpace ℝ (Fin d) ↦ (EuclideanSpace.l1Norm y : EReal))
        ⟨η, hη.le⟩ x = EuclideanSpace.softThreshold η x := by
  simpa using proximalMap_mul_l1Norm (d := d) hη zero_le_one x

/-- Scaled half-squared Euclidean norm regularizer `x ↦ (μ / 2) * ‖x‖ ^ 2`. -/
def l2SqReg (μ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := (μ / 2) * ‖x‖ ^ 2

/-- Unapplied defining formula for `l2SqReg`. -/
theorem l2SqReg_def (μ : ℝ) : l2SqReg (d := d) μ = fun x ↦ (μ / 2) * ‖x‖ ^ 2 := (rfl)

/-- Pointwise evaluation formula for `l2SqReg`. -/
@[simp] theorem l2SqReg_apply (μ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    l2SqReg μ x = (μ / 2) * ‖x‖ ^ 2 := (rfl)

/-- The extended-real `l2SqReg` regularizer is proper for every `μ : ℝ`. -/
theorem isProper_l2SqReg (μ : ℝ) :
    TauCeti.IsProper (fun x : EuclideanSpace ℝ (Fin d) ↦ (l2SqReg μ x : EReal)) :=
  TauCeti.isProper_coe (l2SqReg μ)

/-- `l2SqReg μ` is continuous on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_l2SqReg (μ : ℝ) : Continuous (l2SqReg (d := d) μ) := by
  rw [l2SqReg_def]; exact continuous_const.mul (continuous_norm.pow 2)

/-- The extended-real `l2SqReg` regularizer is lower semicontinuous. -/
theorem lowerSemicontinuous_l2SqReg_ereal (μ : ℝ) :
    LowerSemicontinuous (fun x : EuclideanSpace ℝ (Fin d) ↦ (l2SqReg μ x : EReal)) :=
  (EReal.continuous_coe_iff.mpr (continuous_l2SqReg μ)).lowerSemicontinuous

/-- `l2SqReg μ` is convex on `Set.univ` whenever `0 ≤ μ`. -/
theorem convexOn_l2SqReg {μ : ℝ} (hμ : 0 ≤ μ) : ConvexOn ℝ Set.univ (l2SqReg (d := d) μ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hsum ↦ ?_⟩
  simp only [l2SqReg_apply, smul_eq_mul]
  have h1 : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
    (norm_add_le _ _).trans_eq (by rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb])
  have htri : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 := by
    nlinarith [norm_nonneg (a • x + b • y)]
  have hid : (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - (a * ‖x‖ + b * ‖y‖) ^ 2 =
      a * b * (‖x‖ - ‖y‖) ^ 2 := by ring
  rw [hsum, one_mul] at hid
  have hsq : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))]
  linarith [mul_le_mul_of_nonneg_left (htri.trans hsq) (by positivity : 0 ≤ μ / 2)]

/-- The real epigraph of the extended-real `l2SqReg` regularizer is convex for `0 ≤ μ`. -/
theorem convex_epigraph_l2SqReg {μ : ℝ} (hμ : 0 ≤ μ) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | (l2SqReg μ p.1 : EReal) ≤ (p.2 : EReal)} :=
  convex_epigraph_coe_of_convexOn (l2SqReg μ) (convexOn_l2SqReg hμ)

/-- Exact proximal operator `(1 + μ * η)⁻¹ • x` of `l2SqReg μ` for `0 < η` and `0 ≤ μ`. -/
theorem proximalMap_l2SqReg {η μ : ℝ} (hη : 0 < η) (hμ : 0 ≤ μ)
    (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.proximalMap (fun y ↦ (l2SqReg μ y : EReal)) ⟨η, hη.le⟩ x = (1 + μ * η)⁻¹ • x := by
  symm
  let τ : ℝ≥0 := ⟨η, hη.le⟩; have hτ : 0 < τ := hη; have hden : 0 < 1 + μ * η := by positivity
  set p : EuclideanSpace ℝ (Fin d) := (1 + μ * η)⁻¹ • x
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent (isProper_l2SqReg μ)
      (convex_epigraph_l2SqReg hμ) (lowerSemicontinuous_l2SqReg_ereal μ) hτ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential (isProper_l2SqReg μ)
      (convex_epigraph_l2SqReg hμ) hτ,
    TauCeti.mem_subdifferential_coe_iff (innerₗ _) (l2SqReg μ)]
  intro z
  have hstep : (τ : ℝ)⁻¹ • (x - p) = μ • p := by
    change η⁻¹ • (x - p) = μ • p
    rw [show x - p = (1 - (1 + μ * η)⁻¹) • x by simp only [p]; module, smul_smul, smul_smul]
    congr 1; field_simp [hη.ne', hden.ne']; ring
  rw [hstep, innerₗ_apply_apply, real_inner_smul_right, l2SqReg_apply, l2SqReg_apply]
  have hid : (μ / 2) * ‖z‖ ^ 2 - ((μ / 2) * ‖p‖ ^ 2 + μ * ⟪z - p, p⟫) = (μ / 2) * ‖z - p‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq]; ring
  nlinarith [sq_nonneg ‖z - p‖]

/-- Specialization of `proximalMap_l2SqReg` at `μ = 1`. -/
theorem proximalMap_l2SqReg_one {η : ℝ} (hη : 0 < η) (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.proximalMap (fun y ↦ (l2SqReg 1 y : EReal)) ⟨η, hη.le⟩ x = (1 + η)⁻¹ • x := by
  simpa using proximalMap_l2SqReg (d := d) hη zero_le_one x

/-- Closed-form Moreau envelope `(μ / (2 * (1 + μ * η))) * ‖x‖ ^ 2` of `l2SqReg μ`. -/
theorem moreauEnvelope_l2SqReg {η μ : ℝ} (hη : 0 < η) (hμ : 0 ≤ μ)
    (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.moreauEnvelope (fun y ↦ (l2SqReg μ y : EReal)) ⟨η, hη.le⟩ x =
      (μ / (2 * (1 + μ * η))) * ‖x‖ ^ 2 := by
  let τ : ℝ≥0 := ⟨η, hη.le⟩; have hτ : 0 < τ := hη; have hden : 0 < 1 + μ * η := by positivity
  rw [TauCeti.moreauEnvelope_eq_toReal_add_div (isProper_l2SqReg μ)
      (convex_epigraph_l2SqReg hμ) (lowerSemicontinuous_l2SqReg_ereal μ) hτ x,
    proximalMap_l2SqReg hη hμ x, EReal.toReal_coe, l2SqReg_apply]
  have hτ_coe : (τ : ℝ) = η := rfl
  have hsub : x - (1 + μ * η)⁻¹ • x = ((μ * η) / (1 + μ * η)) • x := by
    calc x - (1 + μ * η)⁻¹ • x = (1 - (1 + μ * η)⁻¹) • x := by module
      _ = ((μ * η) / (1 + μ * η)) • x := by congr 1; field_simp [hden.ne']; ring
  rw [hτ_coe, hsub, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hden.le),
    Real.norm_of_nonneg (div_nonneg (mul_nonneg hμ hη.le) hden.le)]
  field_simp [hη.ne', hden.ne']

/-- Scaled Euclidean norm regularizer `x ↦ μ * ‖x‖` on `EuclideanSpace ℝ (Fin d)`. -/
def l2NormReg (μ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := μ * ‖x‖

/-- Unapplied defining formula for `l2NormReg`. -/
theorem l2NormReg_def (μ : ℝ) : l2NormReg (d := d) μ = fun x ↦ μ * ‖x‖ := (rfl)

/-- Pointwise evaluation formula for `l2NormReg`. -/
@[simp] theorem l2NormReg_apply (μ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    l2NormReg μ x = μ * ‖x‖ := (rfl)

/-- The extended-real `l2NormReg` regularizer is proper for every `μ : ℝ`. -/
theorem isProper_l2NormReg (μ : ℝ) :
    TauCeti.IsProper (fun x : EuclideanSpace ℝ (Fin d) ↦ (l2NormReg μ x : EReal)) :=
  TauCeti.isProper_coe (l2NormReg μ)

/-- `l2NormReg μ` is continuous on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_l2NormReg (μ : ℝ) : Continuous (l2NormReg (d := d) μ) := by
  rw [l2NormReg_def]; exact continuous_const.mul continuous_norm

/-- The extended-real `l2NormReg` regularizer is lower semicontinuous. -/
theorem lowerSemicontinuous_l2NormReg_ereal (μ : ℝ) :
    LowerSemicontinuous (fun x : EuclideanSpace ℝ (Fin d) ↦ (l2NormReg μ x : EReal)) :=
  (EReal.continuous_coe_iff.mpr (continuous_l2NormReg μ)).lowerSemicontinuous

/-- `l2NormReg μ` is convex on `Set.univ` whenever `0 ≤ μ`. -/
theorem convexOn_l2NormReg {μ : ℝ} (hμ : 0 ≤ μ) : ConvexOn ℝ Set.univ (l2NormReg (d := d) μ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [l2NormReg_apply, smul_eq_mul]
  rw [show a * (μ * ‖x‖) + b * (μ * ‖y‖) = μ * (a * ‖x‖ + b * ‖y‖) by ring]
  exact mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans_eq (by rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb])) hμ

/-- The real epigraph of the extended-real `l2NormReg` regularizer is convex for `0 ≤ μ`. -/
theorem convex_epigraph_l2NormReg {μ : ℝ} (hμ : 0 ≤ μ) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | (l2NormReg μ p.1 : EReal) ≤ (p.2 : EReal)} :=
  convex_epigraph_coe_of_convexOn (l2NormReg μ) (convexOn_l2NormReg hμ)

/-- Piecewise block soft-thresholding formula for the proximal operator of `l2NormReg μ` when
`0 < η` and `0 ≤ μ`. -/
theorem proximalMap_l2NormReg_ite {η μ : ℝ} (hη : 0 < η) (hμ : 0 ≤ μ)
    (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.proximalMap (fun y ↦ (l2NormReg μ y : EReal)) ⟨η, hη.le⟩ x =
      if ‖x‖ ≤ η * μ then 0 else (1 - (η * μ) / ‖x‖) • x := by
  symm
  let τ : ℝ≥0 := ⟨η, hη.le⟩; have hτ : 0 < τ := hη; have hτ_coe : (τ : ℝ) = η := rfl
  set p : EuclideanSpace ℝ (Fin d) := if ‖x‖ ≤ η * μ then 0 else (1 - (η * μ) / ‖x‖) • x
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent (isProper_l2NormReg μ)
      (convex_epigraph_l2NormReg hμ) (lowerSemicontinuous_l2NormReg_ereal μ) hτ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential (isProper_l2NormReg μ)
      (convex_epigraph_l2NormReg hμ) hτ,
    TauCeti.mem_subdifferential_coe_iff (innerₗ _) (l2NormReg μ)]
  intro z; rw [innerₗ_apply_apply, hτ_coe]
  by_cases hx : ‖x‖ ≤ η * μ
  · have hp : p = 0 := by simp [p, hx]
    rw [hp, l2NormReg_apply, norm_zero, mul_zero, zero_add, sub_zero, sub_zero,
      real_inner_smul_right, l2NormReg_apply]
    have hcs := (real_inner_le_norm z x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg z))
    calc η⁻¹ * ⟪z, x⟫ ≤ η⁻¹ * (‖z‖ * (η * μ)) :=
          mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hη.le)
      _ = μ * ‖z‖ := by field_simp [hη.ne']
  · have hlt : η * μ < ‖x‖ := not_le.mp hx
    have hx_pos : 0 < ‖x‖ := lt_of_le_of_lt (mul_nonneg hη.le hμ) hlt
    have hp : p = (1 - (η * μ) / ‖x‖) • x := by simp [p, hx]
    have hp_norm : ‖p‖ = ‖x‖ - η * μ := by
      rw [hp, norm_smul, Real.norm_of_nonneg (sub_pos.mpr ((div_lt_one hx_pos).mpr hlt)).le]
      field_simp [hx_pos.ne']
    have hg : η⁻¹ • (x - p) = (μ / ‖x‖) • x := by
      rw [show x - p = ((η * μ) / ‖x‖) • x by rw [hp]; module, smul_smul]
      congr 1; field_simp [hη.ne', hx_pos.ne']
    have hpg : ⟪p, (μ / ‖x‖) • x⟫ = μ * ‖p‖ := by
      rw [hp_norm, hp, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hx_pos.ne']
    rw [hg, inner_sub_left, hpg, l2NormReg_apply, add_sub_cancel, real_inner_smul_right,
      l2NormReg_apply]
    calc (μ / ‖x‖) * ⟪z, x⟫ ≤ (μ / ‖x‖) * (‖z‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (real_inner_le_norm z x) (div_nonneg hμ hx_pos.le)
      _ = μ * ‖z‖ := by field_simp [hx_pos.ne']

/-- Exact proximal operator `(1 - (η * μ) / max (η * μ) ‖x‖) • x` of `l2NormReg μ` for `0 < η` and
`0 < μ` (so `0 < max (η * μ) ‖x‖` strictly avoids division by zero). -/
theorem proximalMap_l2NormReg {η μ : ℝ} (hη : 0 < η) (hμ : 0 < μ)
    (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.proximalMap (fun y ↦ (l2NormReg μ y : EReal)) ⟨η, hη.le⟩ x =
      (1 - (η * μ) / max (η * μ) ‖x‖) • x := by
  rw [proximalMap_l2NormReg_ite hη hμ.le x]
  split_ifs with hx
  · rw [max_eq_left hx, div_self (mul_pos hη hμ).ne', sub_self, zero_smul]
  · rw [max_eq_right (not_le.mp hx).le]

/-- Specialization of `proximalMap_l2NormReg` at `μ = 1` for the Euclidean norm `y ↦ ‖y‖`. -/
theorem proximalMap_l2Norm {η : ℝ} (hη : 0 < η) (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.proximalMap (fun y : EuclideanSpace ℝ (Fin d) ↦ (‖y‖ : EReal)) ⟨η, hη.le⟩ x =
      (1 - η / max η ‖x‖) • x := by
  simpa [l2NormReg_apply] using proximalMap_l2NormReg (d := d) hη zero_lt_one x

end Regularizers

/-! ### Moreau envelope attainment and regularized convex-onto-linear dual reduction -/

section DualProblem

variable {d : ℕ}

/-- Moreau envelope attainment formula in terms of `proximalMap`:
`M_η φ (x) = (φ (prox_{η φ} x)).toReal + (1 / (2 * η)) * ‖prox_{η φ} x - x‖ ^ 2`. -/
theorem moreauEnvelope_eq_proximalMap_formula {φ : EuclideanSpace ℝ (Fin d) → EReal}
    (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) {η : ℝ} (hη : 0 < η) (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.moreauEnvelope φ ⟨η, hη.le⟩ x =
      (φ (TauCeti.proximalMap φ ⟨η, hη.le⟩ x)).toReal +
        (1 / (2 * η)) * ‖TauCeti.proximalMap φ ⟨η, hη.le⟩ x - x‖ ^ 2 := by
  let τ : ℝ≥0 := ⟨η, hη.le⟩; have hτ : 0 < τ := hη; have hτ_coe : (τ : ℝ) = η := rfl
  rw [TauCeti.moreauEnvelope_eq_toReal_add_div hφ hconv hlsc hτ x, hτ_coe, norm_sub_rev]; ring

/-- Regularized convex-onto-linear proximal subproblem objective
`x ↦ h (⟪a, x⟫ + b) + r x + (1 / (2 * η)) * ‖x - xₜ‖ ^ 2`. -/
def regCvxLinObj (h : ℝ → EReal) (r : EuclideanSpace ℝ (Fin d) → EReal)
    (a xₜ : EuclideanSpace ℝ (Fin d)) (b η : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EReal :=
  h (⟪a, x⟫ + b) + r x + (((1 / (2 * η)) * ‖x - xₜ‖ ^ 2 : ℝ) : EReal)

/-- Unapplied defining formula for `regCvxLinObj`. -/
theorem regCvxLinObj_def (h : ℝ → EReal) (r : EuclideanSpace ℝ (Fin d) → EReal)
    (a xₜ : EuclideanSpace ℝ (Fin d)) (b η : ℝ) :
    regCvxLinObj h r a xₜ b η = fun x ↦
      h (⟪a, x⟫ + b) + r x + (((1 / (2 * η)) * ‖x - xₜ‖ ^ 2 : ℝ) : EReal) := (rfl)

/-- Pointwise evaluation formula for `regCvxLinObj`. -/
@[simp] theorem regCvxLinObj_apply (h : ℝ → EReal) (r : EuclideanSpace ℝ (Fin d) → EReal)
    (a xₜ : EuclideanSpace ℝ (Fin d)) (b η : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    regCvxLinObj h r a xₜ b η x =
      h (⟪a, x⟫ + b) + r x + (((1 / (2 * η)) * ‖x - xₜ‖ ^ 2 : ℝ) : EReal) := (rfl)

/-- Lagrangian `h z + r x + (1 / (2 * η)) * ‖x - xₜ‖ ^ 2 + s * (⟪a, x⟫ + b - z)` associated with
the auxiliary splitting `z = ⟪a, x⟫ + b`. -/
def regCvxLinLagrangian (h : ℝ → EReal) (r : EuclideanSpace ℝ (Fin d) → EReal)
    (a xₜ : EuclideanSpace ℝ (Fin d)) (b η : ℝ) (x : EuclideanSpace ℝ (Fin d)) (z s : ℝ) :
    EReal :=
  h z + r x + (((1 / (2 * η)) * ‖x - xₜ‖ ^ 2 + s * (⟪a, x⟫ + b - z) : ℝ) : EReal)

/-- Unapplied defining formula for `regCvxLinLagrangian`. -/
theorem regCvxLinLagrangian_def (h : ℝ → EReal) (r : EuclideanSpace ℝ (Fin d) → EReal)
    (a xₜ : EuclideanSpace ℝ (Fin d)) (b η : ℝ) :
    regCvxLinLagrangian h r a xₜ b η = fun x z s ↦
      h z + r x + (((1 / (2 * η)) * ‖x - xₜ‖ ^ 2 + s * (⟪a, x⟫ + b - z) : ℝ) : EReal) := (rfl)

/-- Pointwise evaluation formula for `regCvxLinLagrangian`. -/
@[simp] theorem regCvxLinLagrangian_apply (h : ℝ → EReal)
    (r : EuclideanSpace ℝ (Fin d) → EReal) (a xₜ : EuclideanSpace ℝ (Fin d)) (b η : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (z s : ℝ) :
    regCvxLinLagrangian h r a xₜ b η x z s =
      h z + r x + (((1 / (2 * η)) * ‖x - xₜ‖ ^ 2 + s * (⟪a, x⟫ + b - z) : ℝ) : EReal) := (rfl)

/-- One-dimensional dual objective
`M_η r (xₜ - η s a) + (⟪a, xₜ⟫ + b) s - (η ‖a‖^2 / 2) s^2 - h*(s)` for the regularized
convex-onto-linear proximal subproblem. -/
def regCvxLinDual (h : ℝ → EReal) (r : EuclideanSpace ℝ (Fin d) → EReal)
    (a xₜ : EuclideanSpace ℝ (Fin d)) (b η s : ℝ) : EReal :=
  ((TauCeti.moreauEnvelope r η.toNNReal (xₜ - (η * s) • a) +
      (⟪a, xₜ⟫ + b) * s - (η * ‖a‖ ^ 2 / 2) * s ^ 2 : ℝ) : EReal) -
    TauCeti.fenchelConjugate (innerₗ ℝ) h s

/-- Unapplied defining formula for `regCvxLinDual`. -/
theorem regCvxLinDual_def (h : ℝ → EReal) (r : EuclideanSpace ℝ (Fin d) → EReal)
    (a xₜ : EuclideanSpace ℝ (Fin d)) (b η : ℝ) :
    regCvxLinDual h r a xₜ b η = fun s ↦
      ((TauCeti.moreauEnvelope r η.toNNReal (xₜ - (η * s) • a) +
          (⟪a, xₜ⟫ + b) * s - (η * ‖a‖ ^ 2 / 2) * s ^ 2 : ℝ) : EReal) -
        TauCeti.fenchelConjugate (innerₗ ℝ) h s := (rfl)

/-- Pointwise evaluation formula for `regCvxLinDual`. -/
@[simp] theorem regCvxLinDual_apply (h : ℝ → EReal) (r : EuclideanSpace ℝ (Fin d) → EReal)
    (a xₜ : EuclideanSpace ℝ (Fin d)) (b η s : ℝ) :
    regCvxLinDual h r a xₜ b η s =
      ((TauCeti.moreauEnvelope r η.toNNReal (xₜ - (η * s) • a) +
          (⟪a, xₜ⟫ + b) * s - (η * ‖a‖ ^ 2 / 2) * s ^ 2 : ℝ) : EReal) -
        TauCeti.fenchelConjugate (innerₗ ℝ) h s := (rfl)

/-- Exact evaluation of the `x`-subproblem infimum in terms of `TauCeti.moreauEnvelope` via
completing the square. -/
theorem iInf_reg_quad_lagrangian {r : EuclideanSpace ℝ (Fin d) → EReal}
    (hr_prop : TauCeti.IsProper r)
    (hr_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | r p.1 ≤ (p.2 : EReal)})
    (hr_lsc : LowerSemicontinuous r) (a xₜ : EuclideanSpace ℝ (Fin d))
    {η : ℝ} (hη : 0 < η) (s : ℝ) :
    (⨅ x : EuclideanSpace ℝ (Fin d),
        (r x + (((1 / (2 * η)) * ‖x - xₜ‖ ^ 2 + s * ⟪a, x⟫ : ℝ) : EReal))) =
      ((TauCeti.moreauEnvelope r η.toNNReal (xₜ - (η * s) • a) +
          ⟪a, xₜ⟫ * s - (η * ‖a‖ ^ 2 / 2) * s ^ 2 : ℝ) : EReal) := by
  have hτ : 0 < η.toNNReal := toNNReal_pos_of_pos hη
  have hτ_coe : (η.toNNReal : ℝ) = η := Real.coe_toNNReal η hη.le
  set u := xₜ - (η * s) • a; set p := TauCeti.proximalMap r η.toNNReal u
  refine le_antisymm ?_ (le_iInf_iff.2 fun x ↦ ?_)
  · refine (iInf_le (fun x ↦ r x + (((1 / (2 * η)) * ‖x - xₜ‖ ^ 2 + s * ⟪a, x⟫ : ℝ) : EReal)) p)
      |>.trans_eq ?_
    have hp_top := TauCeti.apply_proximalMap_ne_top hr_prop hr_conv hr_lsc hτ u
    have hme := TauCeti.moreauEnvelope_eq_toReal_add_div hr_prop hr_conv hr_lsc hτ u
    rw [hτ_coe, norm_sub_rev u p] at hme
    rw [← EReal.coe_toReal hp_top (hr_prop.ne_bot p), ← EReal.coe_add, EReal.coe_eq_coe_iff,
      quadratic_lagrangian_complete_square a xₜ p hη.ne' s, hme]; simp only [u]; ring
  · rcases eq_or_ne (r x) ⊤ with hx_top | hx_top
    · rw [hx_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
    · have hme := TauCeti.moreauEnvelope_le_toReal_add_div hr_prop hr_conv hr_lsc hτ u hx_top
      rw [hτ_coe, norm_sub_rev u x, show ‖x - u‖ ^ 2 / (2 * η) =
        (1 / (2 * η)) * ‖x - (xₜ - (η * s) • a)‖ ^ 2 by simp only [u]; ring] at hme
      rw [← EReal.coe_toReal hx_top (hr_prop.ne_bot x), ← EReal.coe_add, EReal.coe_le_coe_iff,
        quadratic_lagrangian_complete_square a xₜ x hη.ne' s]; linarith

/-- Unique global minimizer characterization for the `x`-subproblem
`x ↦ r x + (1 / (2 * η)) * ‖x - xₜ‖ ^ 2 + s * ⟪a, x⟫`. -/
theorem isMinOn_reg_quad_lagrangian_iff {r : EuclideanSpace ℝ (Fin d) → EReal}
    (hr_prop : TauCeti.IsProper r)
    (hr_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | r p.1 ≤ (p.2 : EReal)})
    (hr_lsc : LowerSemicontinuous r) (a xₜ : EuclideanSpace ℝ (Fin d))
    {η : ℝ} (hη : 0 < η) (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (fun y ↦ r y + (((1 / (2 * η)) * ‖y - xₜ‖ ^ 2 + s * ⟪a, y⟫ : ℝ) : EReal))
        Set.univ x ↔
      x = TauCeti.proximalMap r η.toNNReal (xₜ - (η * s) • a) := by
  have hτ : 0 < η.toNNReal := toNNReal_pos_of_pos hη
  have hτ_coe : (η.toNNReal : ℝ) = η := Real.coe_toNNReal η hη.le
  set u := xₜ - (η * s) • a; set c : ℝ := -(η * ‖a‖ ^ 2 / 2) * s ^ 2 + ⟪a, xₜ⟫ * s
  have hrew (y : EuclideanSpace ℝ (Fin d)) :
      r y + (((1 / (2 * η)) * ‖y - xₜ‖ ^ 2 + s * ⟪a, y⟫ : ℝ) : EReal) =
        (r y + (edist u y ^ 2 / (2 * η.toNNReal) : ℝ≥0∞)) + (c : EReal) := by
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, hτ_coe, norm_sub_rev u y,
      quadratic_lagrangian_complete_square a xₜ y hη.ne' s]
    rcases eq_or_ne (r y) ⊤ with hy | hy
    · rw [hy, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    · rw [← EReal.coe_toReal hy (hr_prop.ne_bot y), ← EReal.coe_add, ← EReal.coe_add,
        ← EReal.coe_add, EReal.coe_eq_coe_iff]; simp only [u, c]; ring
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hr_prop hr_conv hr_lsc hτ,
    TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, isMinOn_univ_iff]
  exact forall_congr' fun y ↦ by rw [hrew x, hrew y, ereal_add_coe_le_iff]

/-- Closed-form minimization of `regCvxLinLagrangian` over `(x, z)`: the joint infimum equals
`regCvxLinDual h r a xₜ b η s`. -/
theorem iInf_regCvxLinLagrangian_eq_regCvxLinDual (h : ℝ → EReal)
    {r : EuclideanSpace ℝ (Fin d) → EReal} (hr_prop : TauCeti.IsProper r)
    (hr_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | r p.1 ≤ (p.2 : EReal)})
    (hr_lsc : LowerSemicontinuous r) (a xₜ : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {η : ℝ} (hη : 0 < η) (s : ℝ) :
    (⨅ (x : EuclideanSpace ℝ (Fin d)) (z : ℝ), regCvxLinLagrangian h r a xₜ b η x z s) =
      regCvxLinDual h r a xₜ b η s := by
  have hτ : 0 < η.toNNReal := toNNReal_pos_of_pos hη
  have hτ_coe : (η.toNNReal : ℝ) = η := Real.coe_toNNReal η hη.le
  set u := xₜ - (η * s) • a; set p := TauCeti.proximalMap r η.toNNReal u
  set R : ℝ := TauCeti.moreauEnvelope r η.toNNReal u + (⟪a, xₜ⟫ + b) * s -
    (η * ‖a‖ ^ 2 / 2) * s ^ 2
  have hadd_coe (w : EReal) (c₁ c₂ : ℝ) :
      w + (c₁ : EReal) + (c₂ : EReal) = w + ((c₁ + c₂ : ℝ) : EReal) := by
    induction w using EReal.rec with
    | bot => simp
    | coe v => rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, add_assoc]
    | top => simp [EReal.top_add_of_ne_bot]
  rw [regCvxLinDual_apply, show ((TauCeti.moreauEnvelope r η.toNNReal u +
      (⟪a, xₜ⟫ + b) * s - (η * ‖a‖ ^ 2 / 2) * s ^ 2 : ℝ) : EReal) = (R : EReal) from rfl,
    TauCeti.fenchelConjugate_apply, EReal.coe_sub_iSup]
  refine le_antisymm (le_iInf_iff.2 fun z ↦ ?_) (le_iInf_iff.2 fun x ↦ le_iInf_iff.2 fun z ↦ ?_)
  · refine (iInf₂_le (f := fun x z' ↦ regCvxLinLagrangian h r a xₜ b η x z' s) p z).trans_eq ?_
    have hp_top := TauCeti.apply_proximalMap_ne_top hr_prop hr_conv hr_lsc hτ u
    have hme := TauCeti.moreauEnvelope_eq_toReal_add_div hr_prop hr_conv hr_lsc hτ u
    rw [hτ_coe, norm_sub_rev u p, show ‖p - u‖ ^ 2 / (2 * η) =
      (1 / (2 * η)) * ‖p - (xₜ - (η * s) • a)‖ ^ 2 by simp only [u]; ring] at hme
    have hquad : (r p).toReal + ((1 / (2 * η)) * ‖p - xₜ‖ ^ 2 + s * (⟪a, p⟫ + b - z)) =
        R - z * s := by
      have hq := quadratic_lagrangian_complete_square a xₜ p hη.ne' s; simp only [R]; linarith
    rw [regCvxLinLagrangian_apply, ← EReal.coe_toReal hp_top (hr_prop.ne_bot p),
      hadd_coe (h z), hquad]
    conv_rhs => rw [sub_eq_add_neg, EReal.neg_coe_sub, innerₗ_apply_apply,
      RCLike.inner_apply, conj_trivial]
    induction h z using EReal.rec with
    | bot => simp
    | coe v => rw [← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff]; ring
    | top =>
      rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.top_sub (EReal.coe_ne_top _),
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
  · refine (iInf_le (fun z' ↦ (R : EReal) - (((innerₗ ℝ z' s : ℝ) : EReal) - h z')) z).trans ?_
    rw [sub_eq_add_neg, EReal.neg_coe_sub, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
    rcases eq_or_ne (h z) ⊥ with hzb | hzb
    · simp [regCvxLinLagrangian_apply, hzb]
    rcases eq_or_ne (r x) ⊤ with hrx | hrx
    · rw [regCvxLinLagrangian_apply, hrx, EReal.add_top_of_ne_bot hzb,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
    · have hme := TauCeti.moreauEnvelope_le_toReal_add_div hr_prop hr_conv hr_lsc hτ u hrx
      rw [hτ_coe, norm_sub_rev u x, show ‖x - u‖ ^ 2 / (2 * η) =
        (1 / (2 * η)) * ‖x - (xₜ - (η * s) • a)‖ ^ 2 by simp only [u]; ring] at hme
      have hquad : R - z * s ≤
          (r x).toReal + ((1 / (2 * η)) * ‖x - xₜ‖ ^ 2 + s * (⟪a, x⟫ + b - z)) := by
        have hq := quadratic_lagrangian_complete_square a xₜ x hη.ne' s; simp only [R]; linarith
      rw [regCvxLinLagrangian_apply, ← EReal.coe_toReal hrx (hr_prop.ne_bot x), hadd_coe (h z)]
      rcases eq_or_ne (h z) ⊤ with hzt | hzt
      · rw [hzt, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
      · rw [← EReal.coe_toReal hzt hzb, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_add,
          EReal.coe_le_coe_iff]; linarith

/-- Unique global minimizer of `x ↦ regCvxLinLagrangian h r a xₜ b η x z s` whenever `h z` is
finite. -/
theorem isMinOn_regCvxLinLagrangian_iff {h : ℝ → EReal} {r : EuclideanSpace ℝ (Fin d) → EReal}
    (hr_prop : TauCeti.IsProper r)
    (hr_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | r p.1 ≤ (p.2 : EReal)})
    (hr_lsc : LowerSemicontinuous r) (a xₜ : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {η : ℝ} (hη : 0 < η) {z : ℝ} (hz_top : h z ≠ ⊤) (hz_bot : h z ≠ ⊥) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (fun y ↦ regCvxLinLagrangian h r a xₜ b η y z s) Set.univ x ↔
      x = TauCeti.proximalMap r η.toNNReal (xₜ - (η * s) • a) := by
  rw [← isMinOn_reg_quad_lagrangian_iff hr_prop hr_conv hr_lsc a xₜ hη s x,
    isMinOn_univ_iff, isMinOn_univ_iff]
  set c : ℝ := (h z).toReal + s * (b - z)
  have hrew (y : EuclideanSpace ℝ (Fin d)) :
      regCvxLinLagrangian h r a xₜ b η y z s =
        (r y + (((1 / (2 * η)) * ‖y - xₜ‖ ^ 2 + s * ⟪a, y⟫ : ℝ) : EReal)) + (c : EReal) := by
    rw [regCvxLinLagrangian_apply, ← EReal.coe_toReal hz_top hz_bot]
    rcases eq_or_ne (r y) ⊤ with hy | hy
    · rw [hy, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    · rw [← EReal.coe_toReal hy (hr_prop.ne_bot y), ← EReal.coe_add, ← EReal.coe_add,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff]; simp only [c]; ring
  exact forall_congr' fun y ↦ by rw [hrew x, hrew y, ereal_add_coe_le_iff]

/-- Effective domain identity `dom(-q) = dom(h*)`: `{s | regCvxLinDual ... s ≠ ⊥}` coincides with
`{s | fenchelConjugate (innerₗ ℝ) h s ≠ ⊤}` whenever `h` is proper. -/
theorem setOf_regCvxLinDual_ne_bot {h : ℝ → EReal} (hh_prop : TauCeti.IsProper h)
    (r : EuclideanSpace ℝ (Fin d) → EReal) (a xₜ : EuclideanSpace ℝ (Fin d)) (b η : ℝ) :
    {s : ℝ | regCvxLinDual h r a xₜ b η s ≠ ⊥} =
      {s : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) h s ≠ ⊤} := by
  have hconj_bot : ∀ s : ℝ, TauCeti.fenchelConjugate (innerₗ ℝ) h s ≠ ⊥ := fun s ↦
    hh_prop.fenchelConjugate_ne_bot (innerₗ ℝ) s
  ext s; rw [mem_ofPred_eq, mem_ofPred_eq, regCvxLinDual_apply, sub_eq_add_neg]
  refine ⟨fun hbot htop ↦ hbot (by rw [htop, EReal.neg_top, EReal.add_bot]), fun htop hbot ↦ ?_⟩
  obtain ⟨v, hv⟩ := eq_coe_of_ne_top_ne_bot htop (hconj_bot s)
  rw [hv, ← EReal.coe_neg, ← EReal.coe_add] at hbot; exact EReal.coe_ne_bot _ hbot

end DualProblem

/-! ### Moreau envelope differentiability, dual concavity, primal recovery, and bracketing -/

section EnvelopeAndRecovery

variable {d : ℕ}

/-- Pointwise gradient formula `(1 / μ) • (x - proximalMap φ μ.toNNReal x)` for
`TauCeti.moreauEnvelope φ μ.toNNReal`. -/
theorem hasGradientAt_moreauEnvelope_toNNReal {φ : EuclideanSpace ℝ (Fin d) → EReal}
    (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) {μ : ℝ} (hμ : 0 < μ) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (TauCeti.moreauEnvelope φ μ.toNNReal)
      ((1 / μ) • (x - TauCeti.proximalMap φ μ.toNNReal x)) x := by
  have hgrad := TauCeti.hasGradientAt_moreauEnvelope hφ hconv hlsc (toNNReal_pos_of_pos hμ) x
  rwa [Real.coe_toNNReal μ hμ.le, inv_eq_one_div] at hgrad

/-- Gradient identity `∇ (moreauEnvelope φ μ.toNNReal) x = (1 / μ) • (x - proximalMap ... x)`. -/
theorem gradient_moreauEnvelope_toNNReal {φ : EuclideanSpace ℝ (Fin d) → EReal}
    (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) {μ : ℝ} (hμ : 0 < μ) (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (TauCeti.moreauEnvelope φ μ.toNNReal) x =
      ((1 / μ) • (x - TauCeti.proximalMap φ μ.toNNReal x)) :=
  (hasGradientAt_moreauEnvelope_toNNReal hφ hconv hlsc hμ x).gradient

/-- Continuous differentiability (`C¹`) of the Moreau envelope `TauCeti.moreauEnvelope φ μ.toNNReal`
for proper closed convex `φ` and `0 < μ`. -/
theorem contDiff_one_moreauEnvelope_toNNReal {φ : EuclideanSpace ℝ (Fin d) → EReal}
    (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ 1 (TauCeti.moreauEnvelope φ μ.toNNReal) := by
  have hτ : 0 < μ.toNNReal := toNNReal_pos_of_pos hμ
  rw [contDiff_one_iff_fderiv]
  refine ⟨TauCeti.differentiable_moreauEnvelope hφ hconv hlsc hτ, ?_⟩
  have hfderiv : fderiv ℝ (TauCeti.moreauEnvelope φ μ.toNNReal) =
      fun x ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (∇ (TauCeti.moreauEnvelope φ μ.toNNReal) x) := by
    ext x v
    have hg := TauCeti.hasGradientAt_moreauEnvelope hφ hconv hlsc hτ x
    rw [← TauCeti.gradient_moreauEnvelope hφ hconv hlsc hτ x] at hg
    rw [(hasGradientAt_iff_hasFDerivAt.mp hg).fderiv]
  rw [hfderiv]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).continuous.comp
    (TauCeti.lipschitzWith_gradient_moreauEnvelope hφ hconv hlsc hτ).continuous

private def moreauQuadPart (r : EuclideanSpace ℝ (Fin d) → EReal)
    (a xₜ : EuclideanSpace ℝ (Fin d)) (b η s : ℝ) : ℝ :=
  TauCeti.moreauEnvelope r η.toNNReal (xₜ - (η * s) • a) +
    (⟪a, xₜ⟫ + b) * s - (η * ‖a‖ ^ 2 / 2) * s ^ 2

private lemma moreauQuadPart_sandwich {r : EuclideanSpace ℝ (Fin d) → EReal}
    (hr_prop : TauCeti.IsProper r)
    (hr_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | r p.1 ≤ (p.2 : EReal)})
    (hr_lsc : LowerSemicontinuous r) (a xₜ : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {η : ℝ} (hη : 0 < η) (s₀ s : ℝ) :
    -(η * ‖a‖ ^ 2 / 2) * (s - s₀) ^ 2 ≤
        moreauQuadPart r a xₜ b η s - moreauQuadPart r a xₜ b η s₀ -
          (⟪a, TauCeti.proximalMap r η.toNNReal (xₜ - (η * s₀) • a)⟫ + b) * (s - s₀) ∧
      moreauQuadPart r a xₜ b η s - moreauQuadPart r a xₜ b η s₀ -
        (⟪a, TauCeti.proximalMap r η.toNNReal (xₜ - (η * s₀) • a)⟫ + b) * (s - s₀) ≤ 0 := by
  have hτ : 0 < η.toNNReal := toNNReal_pos_of_pos hη
  have hτ_coe : (η.toNNReal : ℝ) = η := Real.coe_toNNReal η hη.le
  set u₀ := xₜ - (η * s₀) • a; set p₀ := TauCeti.proximalMap r η.toNNReal u₀
  set v := -(η * (s - s₀)) • a
  have huv : u₀ + v = xₜ - (η * s) • a := by simp only [u₀, v]; module
  have hsand := TauCeti.moreauEnvelope_sub_sandwich hr_prop hr_conv hr_lsc hτ u₀ v
  have hlow := hsand.1.trans hsand.2.1; have hup := hsand.2.2
  rw [huv, hτ_coe] at hlow hup
  have hinner : ⟪η⁻¹ • (u₀ - p₀), v⟫ =
      (s - s₀) * (-⟪a, xₜ⟫ + η * ‖a‖ ^ 2 * s₀ + ⟪a, p₀⟫) := by
    simp only [u₀, v, neg_smul, inner_neg_right, real_inner_smul_left, real_inner_smul_right,
      inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm xₜ a, real_inner_comm p₀ a]
    field_simp [hη.ne']; ring
  have hnorm_v : ‖v‖ ^ 2 / (2 * η) = (η * ‖a‖ ^ 2 / 2) * (s - s₀) ^ 2 := by
    simp only [v, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; field_simp [hη.ne']
  rw [hinner] at hlow hup; rw [hnorm_v] at hup
  simp only [moreauQuadPart, u₀, p₀] at hlow hup ⊢
  constructor <;> nlinarith

/-- Derivative of the Moreau-quadratic dual component:
`d/ds [M_η r (xₜ - η s a) + (⟪a, xₜ⟫ + b) s - (η ‖a‖^2 / 2) s^2] = ⟪a, prox_{η r}(xₜ - η s a)⟫ + b`.
-/
theorem hasDerivAt_moreauEnvelope_quad {r : EuclideanSpace ℝ (Fin d) → EReal}
    (hr_prop : TauCeti.IsProper r)
    (hr_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | r p.1 ≤ (p.2 : EReal)})
    (hr_lsc : LowerSemicontinuous r) (a xₜ : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {η : ℝ} (hη : 0 < η) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ TauCeti.moreauEnvelope r η.toNNReal (xₜ - (η * t) • a) +
        (⟪a, xₜ⟫ + b) * t - (η * ‖a‖ ^ 2 / 2) * t ^ 2)
      (⟪a, TauCeti.proximalMap r η.toNNReal (xₜ - (η * s) • a)⟫ + b) s := by
  change HasDerivAt (moreauQuadPart r a xₜ b η) _ s
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set K : ℝ := η * ‖a‖ ^ 2 / 2 + 1
  have hK : 0 < K := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hc hK)] with u hu
  have hu_abs : |u| ≤ c / K := by simpa [Real.dist_eq] using (Metric.mem_ball.1 hu).le
  have hsand := moreauQuadPart_sandwich hr_prop hr_conv hr_lsc a xₜ b hη s (s + u)
  rw [add_sub_cancel_left] at hsand
  rw [smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm u,
    abs_of_nonpos hsand.2]
  have hle : K * |u| ≤ c := by rwa [le_div_iff₀' hK] at hu_abs
  have h1 : -(moreauQuadPart r a xₜ b η (s + u) - moreauQuadPart r a xₜ b η s -
      (⟪a, TauCeti.proximalMap r η.toNNReal (xₜ - (η * s) • a)⟫ + b) * u) ≤ K * u ^ 2 := by
    simp only [K]; linarith [hsand.1, sq_nonneg u]
  calc -(moreauQuadPart r a xₜ b η (s + u) - moreauQuadPart r a xₜ b η s -
        (⟪a, TauCeti.proximalMap r η.toNNReal (xₜ - (η * s) • a)⟫ + b) * u)
      ≤ K * u ^ 2 := h1
    _ = (K * |u|) * |u| := by rw [← sq_abs]; ring
    _ ≤ c * |u| := mul_le_mul_of_nonneg_right hle (abs_nonneg u)

/-- Concavity of the real-valued dual objective `s ↦ (regCvxLinDual h r a xₜ b η s).toReal` on its
effective domain `{s | regCvxLinDual h r a xₜ b η s ≠ ⊥}`. -/
theorem concaveOn_regCvxLinDual {h : ℝ → EReal} (hh_prop : TauCeti.IsProper h)
    {r : EuclideanSpace ℝ (Fin d) → EReal} (hr_prop : TauCeti.IsProper r)
    (hr_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | r p.1 ≤ (p.2 : EReal)})
    (hr_lsc : LowerSemicontinuous r) (a xₜ : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {η : ℝ} (hη : 0 < η) :
    ConcaveOn ℝ {s : ℝ | regCvxLinDual h r a xₜ b η s ≠ ⊥}
      (fun s ↦ (regCvxLinDual h r a xₜ b η s).toReal) := by
  rw [setOf_regCvxLinDual_ne_bot hh_prop r a xₜ b η]
  let D : Set ℝ := {s : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) h s ≠ ⊤}
  have hconj_bot : ∀ s : ℝ, TauCeti.fenchelConjugate (innerₗ ℝ) h s ≠ ⊥ := fun s ↦
    hh_prop.fenchelConjugate_ne_bot (innerₗ ℝ) s
  have hconv_conj : ConvexOn ℝ D (fun s ↦ (TauCeti.fenchelConjugate (innerₗ ℝ) h s).toReal) :=
    TauCeti.convexOn_toReal (TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) h) hconj_bot
  have hΦ_conc : ConcaveOn ℝ D (moreauQuadPart r a xₜ b η) := by
    refine ⟨hconv_conj.1, fun s₁ _ s₂ _ a₁ a₂ ha₁ ha₂ hsum ↦ ?_⟩
    set s_t := a₁ * s₁ + a₂ * s₂
    have hm1 := mul_nonpos_of_nonneg_of_nonpos ha₁
      (moreauQuadPart_sandwich hr_prop hr_conv hr_lsc a xₜ b hη s_t s₁).2
    have hm2 := mul_nonpos_of_nonneg_of_nonpos ha₂
      (moreauQuadPart_sandwich hr_prop hr_conv hr_lsc a xₜ b hη s_t s₂).2
    have hsum_val : (a₁ + a₂) * moreauQuadPart r a xₜ b η s_t = moreauQuadPart r a xₜ b η s_t := by
      rw [hsum, one_mul]
    have hg : (⟪a, TauCeti.proximalMap r η.toNNReal (xₜ - (η * s_t) • a)⟫ + b) *
        (a₁ * (s₁ - s_t) + a₂ * (s₂ - s_t)) = 0 := by
      have hlin : a₁ * (s₁ - s_t) + a₂ * (s₂ - s_t) = 0 := by
        calc a₁ * (s₁ - s_t) + a₂ * (s₂ - s_t) = s_t - (a₁ + a₂) * s_t := by simp only [s_t]; ring
          _ = 0 := by rw [hsum, one_mul, sub_self]
      rw [hlin, mul_zero]
    simp only [smul_eq_mul]; change _ ≤ moreauQuadPart r a xₜ b η s_t; linarith
  refine (hΦ_conc.add hconv_conj.neg).congr fun s hs ↦ ?_
  obtain ⟨v, hv⟩ := eq_coe_of_ne_top_ne_bot hs (hconj_bot s)
  simp only [Pi.add_apply, Pi.neg_apply, regCvxLinDual_apply, hv, ← EReal.coe_sub,
    EReal.toReal_coe, moreauQuadPart]; ring

private lemma subdifferential_of_isMaxOn_regCvxLinDual {h : ℝ → EReal}
    (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (hh_lsc : LowerSemicontinuous h)
    {r : EuclideanSpace ℝ (Fin d) → EReal} (hr_prop : TauCeti.IsProper r)
    (hr_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | r p.1 ≤ (p.2 : EReal)})
    (hr_lsc : LowerSemicontinuous r) (a xₜ : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {η : ℝ} (hη : 0 < η) {sStar : ℝ}
    (hsStar : IsMaxOn (regCvxLinDual h r a xₜ b η) Set.univ sStar) :
    sStar ∈ TauCeti.subdifferential (innerₗ ℝ) h
      (⟪a, TauCeti.proximalMap r η.toNNReal (xₜ - (η * sStar) • a)⟫ + b) := by
  let hStar := TauCeti.fenchelConjugate (innerₗ ℝ) h
  have hStar_prop := TauCeti.isProper_fenchelConjugate_innerₗ hh_prop hh_conv hh_lsc
  obtain ⟨s₀, hs₀⟩ := hStar_prop.exists_ne_top
  have hdom_iff := Set.ext_iff.mp (setOf_regCvxLinDual_ne_bot hh_prop r a xₜ b η)
  have hsStar_top : hStar sStar ≠ ⊤ :=
    (hdom_iff sStar).mp (ne_bot_of_le_ne_bot ((hdom_iff s₀).mpr hs₀) (hsStar (mem_univ s₀)))
  let zStar : ℝ := ⟪a, TauCeti.proximalMap r η.toNNReal (xₜ - (η * sStar) • a)⟫ + b
  have hzStar_sub : zStar ∈ TauCeti.subdifferential (innerₗ ℝ) hStar sStar := by
    refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ ℝ) hStar_prop.ne_bot
      hsStar_top).2 fun s hs_top ↦ ?_
    rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
    by_contra! hgt
    set δ : ℝ := (hStar sStar).toReal + zStar * (s - sStar) - (hStar s).toReal
    set C : ℝ := η * ‖a‖ ^ 2 / 2 * (s - sStar) ^ 2
    set t : ℝ := min (2⁻¹ : ℝ) (δ / (2 * (C + 1)))
    have hδ : 0 < δ := sub_pos.2 hgt; have hC : 0 ≤ C := by positivity
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    let s_t : ℝ := (1 - t) * sStar + t * s
    have hconv_st := TauCeti.le_coe_of_convex_epigraph
      (TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) h)
      (x := sStar) (y := s) (a := 1 - t) (b := t) hsStar_top hs_top
      (sub_nonneg.2 ((min_le_left _ _).trans (by norm_num))) ht_pos.le (by ring)
    have hst_top : TauCeti.fenchelConjugate (innerₗ ℝ) h s_t ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _) hconv_st
    have hsStar_top' : TauCeti.fenchelConjugate (innerₗ ℝ) h sStar ≠ ⊤ := hsStar_top
    have hst_max := isMaxOn_univ_iff.1 hsStar s_t
    rw [regCvxLinDual_apply, regCvxLinDual_apply,
      ← EReal.coe_toReal hst_top (hStar_prop.ne_bot s_t),
      ← EReal.coe_toReal hsStar_top' (hStar_prop.ne_bot sStar),
      ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hst_max
    change TauCeti.fenchelConjugate (innerₗ ℝ) h s_t ≤ _ at hconv_st
    rw [← EReal.coe_toReal hst_top (hStar_prop.ne_bot s_t), EReal.coe_le_coe_iff] at hconv_st
    have hlow := (moreauQuadPart_sandwich hr_prop hr_conv hr_lsc a xₜ b hη sStar s_t).1
    rw [show s_t - sStar = t * (s - sStar) by simp only [s_t]; ring] at hlow
    have hquad_low : t * (zStar * (s - sStar)) - t ^ 2 * C ≤
        moreauQuadPart r a xₜ b η s_t - moreauQuadPart r a xₜ b η sStar := by
      have hc1 : -(η * ‖a‖ ^ 2 / 2) * (t * (s - sStar)) ^ 2 = -(t ^ 2 * C) := by
        simp only [C]; ring
      have hc2 : (⟪a, TauCeti.proximalMap r η.toNNReal (xₜ - (η * sStar) • a)⟫ + b) *
          (t * (s - sStar)) = t * (zStar * (s - sStar)) := by simp only [zStar]; ring
      linarith
    change moreauQuadPart r a xₜ b η s_t - (hStar s_t).toReal ≤
      moreauQuadPart r a xₜ b η sStar - (hStar sStar).toReal at hst_max
    change (hStar s_t).toReal ≤ (1 - t) * (hStar sStar).toReal + t * (hStar s).toReal at hconv_st
    have ht_bound : t * (2 * (C + 1)) ≤ δ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have h1 : δ ≤ t * C := le_of_mul_le_mul_left (by simp only [δ]; nlinarith) ht_pos
    nlinarith
  have hflip : (innerₗ ℝ).flip = innerₗ ℝ := by ext; simp
  have hbi : TauCeti.fenchelConjugate (innerₗ ℝ).flip hStar zStar = h zStar := by
    rw [hflip]; exact congrFun (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
      hh_conv hh_lsc hh_prop.ne_bot) zStar
  exact (TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ ℝ) hbi).1
    (by rw [hflip]; exact hzStar_sub)

/-- Dual-to-primal recovery: for any global maximizer `sStar` of `regCvxLinDual`, the proximal
operator of `x ↦ h (⟪a, x⟫ + b) + r x` at `xₜ` equals
`proximalMap r η.toNNReal (xₜ - (η * sStar) • a)`. -/
theorem proximalMap_eq_of_isMaxOn_regCvxLinDual {h : ℝ → EReal}
    (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (hh_lsc : LowerSemicontinuous h)
    {r : EuclideanSpace ℝ (Fin d) → EReal} (hr_prop : TauCeti.IsProper r)
    (hr_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | r p.1 ≤ (p.2 : EReal)})
    (hr_lsc : LowerSemicontinuous r) (a xₜ : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {η : ℝ} (hη : 0 < η) {sStar : ℝ}
    (hsStar : IsMaxOn (regCvxLinDual h r a xₜ b η) Set.univ sStar) :
    TauCeti.proximalMap (fun x ↦ h (⟪a, x⟫ + b) + r x) η.toNNReal xₜ =
      TauCeti.proximalMap r η.toNNReal (xₜ - (η * sStar) • a) := by
  symm
  have hτ : 0 < η.toNNReal := toNNReal_pos_of_pos hη
  have hτ_coe : (η.toNNReal : ℝ) = η := Real.coe_toNNReal η hη.le
  set pStar := TauCeti.proximalMap r η.toNNReal (xₜ - (η * sStar) • a)
  set zStar : ℝ := ⟪a, pStar⟫ + b
  have hz_sub := subdifferential_of_isMaxOn_regCvxLinDual hh_prop hh_conv hh_lsc hr_prop hr_conv
    hr_lsc a xₜ b hη hsStar
  have hr_sub := TauCeti.smul_sub_proximalMap_mem_subdifferential hr_prop hr_conv hr_lsc hτ
    (xₜ - (η * sStar) • a)
  change ((η.toNNReal : ℝ)⁻¹ • ((xₜ - (η * sStar) • a) - pStar)) ∈
    TauCeti.subdifferential (innerₗ _) r pStar at hr_sub
  obtain ⟨hf_bot, hf_conv, hf_lsc⟩ :=
    reg_sum_regularity hh_prop.ne_bot hh_conv hh_lsc hr_prop.ne_bot hr_conv hr_lsc a b
  have hz_top : h zStar ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ ℝ) hz_sub
  have hp_top : r pStar ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ _) hr_sub
  have hf_pStar_top : h zStar + r pStar ≠ ⊤ := EReal.add_ne_top hz_top hp_top
  have hf_prop : TauCeti.IsProper (fun x ↦ h (⟪a, x⟫ + b) + r x) :=
    TauCeti.isProper_iff.2 ⟨hf_bot, pStar, hf_pStar_top⟩
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hf_prop hf_conv hf_lsc hτ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hf_prop hf_conv hτ,
    TauCeti.mem_subdifferential_iff]
  refine ⟨hf_bot pStar, hf_pStar_top, fun x' ↦ ?_⟩
  rcases eq_or_ne (h (⟪a, x'⟫ + b)) ⊤ with htop_h | htop_h
  · simp [htop_h, EReal.top_add_of_ne_bot (hr_prop.ne_bot x')]
  rcases eq_or_ne (r x') ⊤ with htop_r | htop_r
  · simp [htop_r, EReal.add_top_of_ne_bot (hh_prop.ne_bot _)]
  have hsub_h := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ ℝ) hz_sub htop_h
  have hsub_r := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ _) hr_sub htop_r
  rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial] at hsub_h
  rw [innerₗ_apply_apply, hτ_coe, real_inner_smul_right] at hsub_r
  rw [show h (⟪a, pStar⟫ + b) + r pStar = (((h zStar).toReal + (r pStar).toReal : ℝ) : EReal) by
      simp only [zStar]; rw [EReal.coe_add, EReal.coe_toReal hz_top (hh_prop.ne_bot _),
        EReal.coe_toReal hp_top (hr_prop.ne_bot _)],
    show h (⟪a, x'⟫ + b) + r x' = (((h (⟪a, x'⟫ + b)).toReal + (r x').toReal : ℝ) : EReal) by
      rw [EReal.coe_add, EReal.coe_toReal htop_h (hh_prop.ne_bot _),
        EReal.coe_toReal htop_r (hr_prop.ne_bot _)],
    innerₗ_apply_apply, hτ_coe, real_inner_smul_right, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hid : ((⟪a, x'⟫ + b) - zStar) * sStar + η⁻¹ * ⟪x' - pStar, (xₜ - (η * sStar) • a) - pStar⟫ =
      η⁻¹ * ⟪x' - pStar, xₜ - pStar⟫ := by
    simp only [zStar]
    rw [show (xₜ - (η * sStar) • a) - pStar = (xₜ - pStar) - (η * sStar) • a by abel,
      inner_sub_right, real_inner_smul_right, real_inner_comm a (x' - pStar),
      inner_sub_right a x' pStar]
    field_simp [hη.ne']; ring
  linarith

/-- Zero duality gap at any global maximizer `sStar` of `regCvxLinDual`:
`(moreauEnvelope (fun x ↦ h (⟪a, x⟫ + b) + r x) η.toNNReal xₜ : EReal) = regCvxLinDual ... sStar`.
-/
theorem moreauEnvelope_regCvxLin_eq_regCvxLinDual {h : ℝ → EReal}
    (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (hh_lsc : LowerSemicontinuous h)
    {r : EuclideanSpace ℝ (Fin d) → EReal} (hr_prop : TauCeti.IsProper r)
    (hr_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | r p.1 ≤ (p.2 : EReal)})
    (hr_lsc : LowerSemicontinuous r) (a xₜ : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {η : ℝ} (hη : 0 < η) {sStar : ℝ}
    (hsStar : IsMaxOn (regCvxLinDual h r a xₜ b η) Set.univ sStar) :
    (TauCeti.moreauEnvelope (fun x ↦ h (⟪a, x⟫ + b) + r x) η.toNNReal xₜ : EReal) =
      regCvxLinDual h r a xₜ b η sStar := by
  have hτ : 0 < η.toNNReal := toNNReal_pos_of_pos hη
  have hτ_coe : (η.toNNReal : ℝ) = η := Real.coe_toNNReal η hη.le
  set pStar := TauCeti.proximalMap r η.toNNReal (xₜ - (η * sStar) • a)
  set zStar : ℝ := ⟪a, pStar⟫ + b
  have hz_sub : sStar ∈ TauCeti.subdifferential (innerₗ ℝ) h zStar :=
    subdifferential_of_isMaxOn_regCvxLinDual hh_prop hh_conv hh_lsc hr_prop hr_conv
      hr_lsc a xₜ b hη hsStar
  have hz_top : h zStar ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ ℝ) hz_sub
  have hp_top : r pStar ≠ ⊤ :=
    TauCeti.apply_proximalMap_ne_top hr_prop hr_conv hr_lsc hτ (xₜ - (η * sStar) • a)
  obtain ⟨hf_bot, hf_conv, hf_lsc⟩ :=
    reg_sum_regularity hh_prop.ne_bot hh_conv hh_lsc hr_prop.ne_bot hr_conv hr_lsc a b
  have hf_prop : TauCeti.IsProper (fun x ↦ h (⟪a, x⟫ + b) + r x) :=
    TauCeti.isProper_iff.2 ⟨hf_bot, pStar, EReal.add_ne_top hz_top hp_top⟩
  have hme_f := TauCeti.moreauEnvelope_eq_toReal_add_div hf_prop hf_conv hf_lsc hτ xₜ
  have hme_r := TauCeti.moreauEnvelope_eq_toReal_add_div hr_prop hr_conv hr_lsc hτ
    (xₜ - (η * sStar) • a)
  have hprox : TauCeti.proximalMap (fun x ↦ h (⟪a, x⟫ + b) + r x) η.toNNReal xₜ = pStar :=
    proximalMap_eq_of_isMaxOn_regCvxLinDual hh_prop hh_conv hh_lsc hr_prop hr_conv hr_lsc
      a xₜ b hη hsStar
  rw [hprox, hτ_coe] at hme_f
  change TauCeti.moreauEnvelope r η.toNNReal (xₜ - (η * sStar) • a) =
    (r pStar).toReal + ‖(xₜ - (η * sStar) • a) - pStar‖ ^ 2 / (2 * (η.toNNReal : ℝ)) at hme_r
  rw [hτ_coe] at hme_r
  have hf_eq : h (⟪a, pStar⟫ + b) + r pStar =
      (((h zStar).toReal + (r pStar).toReal : ℝ) : EReal) := by
    simp only [zStar]
    rw [EReal.coe_add, EReal.coe_toReal hz_top (hh_prop.ne_bot _),
      EReal.coe_toReal hp_top (hr_prop.ne_bot _)]
  have hconj := TauCeti.fenchelConjugate_eq_of_mem_subdifferential (innerₗ ℝ) hz_sub
  rw [hme_f, hf_eq, EReal.toReal_coe, regCvxLinDual_apply, hme_r, hconj, innerₗ_apply_apply,
    RCLike.inner_apply, conj_trivial]
  conv_rhs => rw [← EReal.coe_toReal hz_top (hh_prop.ne_bot zStar), ← EReal.coe_sub,
    ← EReal.coe_sub]
  rw [EReal.coe_eq_coe_iff]
  have hnorm : ‖(xₜ - (η * sStar) • a) - pStar‖ ^ 2 =
      ‖xₜ - pStar‖ ^ 2 - 2 * (η * sStar) * ⟪xₜ - pStar, a⟫ + (η * sStar) ^ 2 * ‖a‖ ^ 2 := by
    rw [show (xₜ - (η * sStar) • a) - pStar = (xₜ - pStar) - (η * sStar) • a by abel,
      norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  rw [hnorm]; simp only [zStar]; rw [inner_sub_left, real_inner_comm a xₜ, real_inner_comm a pStar]
  field_simp [hη.ne']; ring

private def regAuxObj (h : ℝ → EReal) (r : EuclideanSpace ℝ (Fin d) → EReal)
    (xₜ : EuclideanSpace ℝ (Fin d)) (η : ℝ) (w : EuclideanSpace ℝ (Fin (d + 1))) : EReal :=
  r (EuclideanSpace.finAddEquivProd w).1 + cvxLinAuxObj h xₜ η w

private lemma convex_epigraph_regAuxObj {h : ℝ → EReal} {r : EuclideanSpace ℝ (Fin d) → EReal}
    (hh_bot : ∀ z, h z ≠ ⊥) (hh_conv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (hr_bot : ∀ x, r x ≠ ⊥)
    (hr_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | r p.1 ≤ (p.2 : EReal)})
    (xₜ : EuclideanSpace ℝ (Fin d)) {η : ℝ} (hη : 0 < η) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin (d + 1)) × ℝ |
      regAuxObj h r xₜ η p.1 ≤ (p.2 : EReal)} := by
  refine convex_epigraph_add (fun w ↦ r (EuclideanSpace.finAddEquivProd w).1)
    (cvxLinAuxObj h xₜ η) (fun _ ↦ hr_bot _)
    (fun w ↦ by
      rw [cvxLinAuxObj_apply]; exact EReal.add_ne_bot_iff.2 ⟨hh_bot _, EReal.coe_ne_bot _⟩)
    (fun p hp q hq a₁ a₂ ha₁ ha₂ hsum ↦ ?_) ?_
  · have hlin : (EuclideanSpace.finAddEquivProd (a₁ • p.1 + a₂ • q.1)).1 =
        a₁ • (EuclideanSpace.finAddEquivProd p.1).1 +
          a₂ • (EuclideanSpace.finAddEquivProd q.1).1 := by rw [map_add, map_smul, map_smul]; rfl
    change r (EuclideanSpace.finAddEquivProd (a₁ • p.1 + a₂ • q.1)).1 ≤
      ((a₁ * p.2 + a₂ * q.2 : ℝ) : EReal)
    rw [hlin]; exact hr_conv (x := ((EuclideanSpace.finAddEquivProd p.1).1, p.2))
      (y := ((EuclideanSpace.finAddEquivProd q.1).1, q.2)) hp hq ha₁ ha₂ hsum
  · simp only [cvxLinAuxObj_def]
    refine convex_epigraph_add (fun w ↦ h ((EuclideanSpace.finAddEquivProd w).2 0))
      (fun w ↦ (((1 / (2 * η)) * ‖(EuclideanSpace.finAddEquivProd w).1 - xₜ‖ ^ 2 : ℝ) : EReal))
      (fun _ ↦ hh_bot _) (fun _ ↦ EReal.coe_ne_bot _)
      (fun p hp q hq a₁ a₂ ha₁ ha₂ hsum ↦ ?_) ?_
    · have hlin : (EuclideanSpace.finAddEquivProd (a₁ • p.1 + a₂ • q.1)).2 0 =
          a₁ * (EuclideanSpace.finAddEquivProd p.1).2 0 +
            a₂ * (EuclideanSpace.finAddEquivProd q.1).2 0 := by
        rw [map_add, map_smul, map_smul]; simp
      change h ((EuclideanSpace.finAddEquivProd (a₁ • p.1 + a₂ • q.1)).2 0) ≤
        ((a₁ * p.2 + a₂ * q.2 : ℝ) : EReal)
      rw [hlin]; exact hh_conv (x := ((EuclideanSpace.finAddEquivProd p.1).2 0, p.2))
        (y := ((EuclideanSpace.finAddEquivProd q.1).2 0, q.2)) hp hq ha₁ ha₂ hsum
    · refine convex_epigraph_coe_of_convexOn
        (fun w ↦ (1 / (2 * η)) * ‖(EuclideanSpace.finAddEquivProd w).1 - xₜ‖ ^ 2)
        ⟨convex_univ, fun w₁ _ w₂ _ a₁ a₂ ha₁ ha₂ hsum ↦ ?_⟩
      dsimp only [smul_eq_mul]
      set u₁ := ‖(EuclideanSpace.finAddEquivProd w₁).1 - xₜ‖
      set u₂ := ‖(EuclideanSpace.finAddEquivProd w₂).1 - xₜ‖
      have hvec : a₁ • (EuclideanSpace.finAddEquivProd w₁).1 +
            a₂ • (EuclideanSpace.finAddEquivProd w₂).1 - xₜ =
          a₁ • ((EuclideanSpace.finAddEquivProd w₁).1 - xₜ) +
            a₂ • ((EuclideanSpace.finAddEquivProd w₂).1 - xₜ) := by
        calc _ = a₁ • (EuclideanSpace.finAddEquivProd w₁).1 +
              a₂ • (EuclideanSpace.finAddEquivProd w₂).1 - (a₁ + a₂) • xₜ := by rw [hsum, one_smul]
          _ = _ := by rw [add_smul, smul_sub, smul_sub]; abel
      have h1 : ‖(EuclideanSpace.finAddEquivProd (a₁ • w₁ + a₂ • w₂)).1 - xₜ‖ ≤
          a₁ * u₁ + a₂ * u₂ := by
        rw [map_add, map_smul, map_smul, Prod.fst_add, Prod.smul_fst, Prod.smul_fst, hvec]
        exact (norm_add_le _ _).trans_eq (by rw [norm_smul_of_nonneg ha₁, norm_smul_of_nonneg ha₂])
      have htri : ‖(EuclideanSpace.finAddEquivProd (a₁ • w₁ + a₂ • w₂)).1 - xₜ‖ ^ 2 ≤
          (a₁ * u₁ + a₂ * u₂) ^ 2 := by
        nlinarith [norm_nonneg ((EuclideanSpace.finAddEquivProd (a₁ • w₁ + a₂ • w₂)).1 - xₜ)]
      have hid : (a₁ + a₂) * (a₁ * u₁ ^ 2 + a₂ * u₂ ^ 2) - (a₁ * u₁ + a₂ * u₂) ^ 2 =
          a₁ * a₂ * (u₁ - u₂) ^ 2 := by ring
      rw [hsum, one_mul] at hid
      have hsq : (a₁ * u₁ + a₂ * u₂) ^ 2 ≤ a₁ * u₁ ^ 2 + a₂ * u₂ ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg ha₁ ha₂) (sq_nonneg (u₁ - u₂))]
      have hcoef : 0 ≤ 1 / (2 * η) := by positivity
      linarith [mul_le_mul_of_nonneg_left (htri.trans hsq) hcoef]

/-- Existence of a dual maximizer `sStar ∈ dom(h*)` of `regCvxLinDual` achieving strong duality
under relative-interior qualification. -/
theorem exists_isMaxOn_regCvxLinDual {h : ℝ → EReal}
    (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (hh_lsc : LowerSemicontinuous h)
    {r : EuclideanSpace ℝ (Fin d) → EReal} (hr_prop : TauCeti.IsProper r)
    (hr_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | r p.1 ≤ (p.2 : EReal)})
    (hr_lsc : LowerSemicontinuous r) (a xₜ : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {η : ℝ} (hη : 0 < η)
    (hqual : ∃ x₀ ∈ intrinsicInterior ℝ {x | r x ≠ ⊤},
      ⟪a, x₀⟫ + b ∈ intrinsicInterior ℝ {z | h z ≠ ⊤}) :
    ∃ sStar : ℝ, IsMaxOn (regCvxLinDual h r a xₜ b η) Set.univ sStar ∧
      TauCeti.fenchelConjugate (innerₗ ℝ) h sStar ≠ ⊤ ∧
      regCvxLinDual h r a xₜ b η sStar = ⨅ x, regCvxLinObj h r a xₜ b η x := by
  obtain ⟨x₀, hx₀_r, hx₀_h⟩ := hqual
  let z₀ : ℝ := ⟪a, x₀⟫ + b
  let e : (EuclideanSpace ℝ (Fin d) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    ((ContinuousLinearEquiv.refl ℝ _).prodCongr
      ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm)).trans
      EuclideanSpace.finAddEquivProd.symm
  have he1 (p : EuclideanSpace ℝ (Fin d) × ℝ) :
      (EuclideanSpace.finAddEquivProd (e p)).1 = p.1 := by simp [e]
  have he2 (p : EuclideanSpace ℝ (Fin d) × ℝ) :
      (EuclideanSpace.finAddEquivProd (e p)).2 0 = p.2 := by simp [e]
  have haux_bot : ∀ w, regAuxObj h r xₜ η w ≠ ⊥ := fun w ↦ by
    rw [regAuxObj, cvxLinAuxObj_apply]
    exact EReal.add_ne_bot_iff.2 ⟨hr_prop.ne_bot _,
      EReal.add_ne_bot_iff.2 ⟨hh_prop.ne_bot _, EReal.coe_ne_bot _⟩⟩
  have hw₀_int : e (x₀, z₀) ∈ intrinsicInterior ℝ {w | regAuxObj h r xₜ η w ≠ ⊤} := by
    have hdom_eq : {w | regAuxObj h r xₜ η w ≠ ⊤} =
        e.toContinuousAffineEquiv '' ({x | r x ≠ ⊤} ×ˢ {z : ℝ | h z ≠ ⊤}) := by
      ext w
      refine ⟨fun hw ↦ ⟨e.symm w, ⟨fun hr_t ↦ hw ?_, fun hh_t ↦ hw ?_⟩, e.apply_symm_apply w⟩,
        fun ⟨p, ⟨hp_r, hp_h⟩, hw⟩ ↦ ?_⟩
      · rw [← e.apply_symm_apply w, regAuxObj, cvxLinAuxObj_apply, he1, hr_t]
        exact EReal.top_add_of_ne_bot
          (EReal.add_ne_bot_iff.2 ⟨hh_prop.ne_bot _, EReal.coe_ne_bot _⟩)
      · rw [← e.apply_symm_apply w, regAuxObj, cvxLinAuxObj_apply, he2, hh_t,
          EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.add_top_of_ne_bot (hr_prop.ne_bot _)]
      · change e p = w at hw; subst hw; rw [mem_ofPred_eq, regAuxObj, cvxLinAuxObj_apply, he1, he2]
        exact EReal.add_ne_top hp_r (EReal.add_ne_top hp_h (EReal.coe_ne_top _))
    rw [hdom_eq, ContinuousAffineEquiv.intrinsicInterior_image, intrinsicInterior_prod_eq]
    exact ⟨(x₀, z₀), ⟨hx₀_r, hx₀_h⟩, rfl⟩
  have hw₀_feas : (cvxLinAuxMat a).toEuclideanLin (e (x₀, z₀)) = cvxLinAuxRhs b := by
    ext i; fin_cases i
    rw [cvxLinAuxMat_toEuclideanLin_apply, he1, he2, cvxLinAuxRhs_apply]; simp only [z₀]; ring
  have hadd_comm_eq (u v : EReal) (c : ℝ) : u + (v + (c : EReal)) = v + u + (c : EReal) := by
    rw [← add_assoc, add_comm u v]
  have hprimal_eq : linConstrPrimalVal (regAuxObj h r xₜ η) (cvxLinAuxMat a) (cvxLinAuxRhs b) =
      ⨅ x, regCvxLinObj h r a xₜ b η x := by
    refine le_antisymm (le_iInf_iff.2 fun x ↦ ?_) (le_linConstrPrimalVal_iff.2 fun w hw ↦ ?_)
    · have hfeas : (cvxLinAuxMat a).toEuclideanLin (e (x, ⟪a, x⟫ + b)) = cvxLinAuxRhs b := by
        ext i; fin_cases i
        rw [cvxLinAuxMat_toEuclideanLin_apply, he1, he2, cvxLinAuxRhs_apply]; ring
      exact (linConstrPrimalVal_le hfeas).trans_eq (by
        rw [regAuxObj, cvxLinAuxObj_apply, he1, he2, regCvxLinObj_apply, hadd_comm_eq])
    · have hw0 := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) hw
      simp only [cvxLinAuxMat_toEuclideanLin_apply, cvxLinAuxRhs_apply] at hw0
      refine (iInf_le (regCvxLinObj h r a xₜ b η) (EuclideanSpace.finAddEquivProd w).1).trans_eq ?_
      rw [regCvxLinObj_apply, regAuxObj, cvxLinAuxObj_apply, hadd_comm_eq,
        show (EuclideanSpace.finAddEquivProd w).2 0 =
          ⟪a, (EuclideanSpace.finAddEquivProd w).1⟫ + b by linarith]
  have hdual_eq (s : ℝ) :
      linConstrDualObj (regAuxObj h r xₜ η) (cvxLinAuxMat a) (cvxLinAuxRhs b)
          (EuclideanSpace.single 0 s) = regCvxLinDual h r a xₜ b η s := by
    rw [← iInf_regCvxLinLagrangian_eq_regCvxLinDual h hr_prop hr_conv hr_lsc a xₜ b hη s,
      linConstrDualObj_eq_iInf]
    have hlag (w : EuclideanSpace ℝ (Fin (d + 1))) :
        linConstrLagrangian (regAuxObj h r xₜ η) (cvxLinAuxMat a) (cvxLinAuxRhs b) w
            (EuclideanSpace.single 0 s) =
          regCvxLinLagrangian h r a xₜ b η (EuclideanSpace.finAddEquivProd w).1
            ((EuclideanSpace.finAddEquivProd w).2 0) s := by
      rw [linConstrLagrangian_apply, regAuxObj, cvxLinAuxObj_apply, hadd_comm_eq,
        EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, PiLp.sub_apply,
        cvxLinAuxMat_toEuclideanLin_apply, cvxLinAuxRhs_apply, sub_neg_eq_add,
        regCvxLinLagrangian_apply, add_assoc]
      congr 1; rw [← EReal.coe_add]; congr 1; ring
    refine le_antisymm (le_iInf_iff.2 fun x ↦ le_iInf_iff.2 fun z ↦ ?_)
      (le_iInf_iff.2 fun w ↦ ?_)
    · exact (iInf_le _ (e (x, z))).trans_eq (by rw [hlag, he1, he2])
    · rw [hlag w]; exact iInf₂_le (f := fun x z ↦ regCvxLinLagrangian h r a xₜ b η x z s) _ _
  have hprimal_bot :
      linConstrPrimalVal (regAuxObj h r xₜ η) (cvxLinAuxMat a) (cvxLinAuxRhs b) ≠ ⊥ := by
    obtain ⟨hf_bot, hf_conv, hf_lsc⟩ :=
      reg_sum_regularity hh_prop.ne_bot hh_conv hh_lsc hr_prop.ne_bot hr_conv hr_lsc a b
    let f : EuclideanSpace ℝ (Fin d) → EReal := fun x ↦ h (⟪a, x⟫ + b) + r x
    have hf_prop : TauCeti.IsProper f := TauCeti.isProper_iff.2 ⟨hf_bot, x₀,
      EReal.add_ne_top (intrinsicInterior_subset hx₀_h) (intrinsicInterior_subset hx₀_r)⟩
    have hτ : 0 < η.toNNReal := toNNReal_pos_of_pos hη
    have hτ_coe : (η.toNNReal : ℝ) = η := Real.coe_toNNReal η hη.le
    rw [hprimal_eq]
    refine ne_bot_of_le_ne_bot (EReal.coe_ne_bot (TauCeti.moreauEnvelope f η.toNNReal xₜ))
      (le_iInf_iff.2 fun x ↦ ?_)
    rcases eq_or_ne (f x) ⊤ with hft | hft
    · rw [regCvxLinObj_apply, show h (⟪a, x⟫ + b) + r x = f x from rfl, hft,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
    · have hm := TauCeti.moreauEnvelope_le_toReal_add_div hf_prop hf_conv hf_lsc hτ xₜ hft
      rw [hτ_coe, norm_sub_rev, div_eq_inv_mul, ← one_div] at hm
      rw [regCvxLinObj_apply, show h (⟪a, x⟫ + b) + r x = f x from rfl,
        ← EReal.coe_toReal hft (hf_bot x), ← EReal.coe_add, EReal.coe_le_coe_iff]; exact hm
  obtain ⟨sVec, hsVec_eq, hsVec_max⟩ := strongDuality_attainment haux_bot
    (convex_epigraph_regAuxObj hh_prop.ne_bot hh_conv hr_prop.ne_bot hr_conv xₜ hη)
    hprimal_bot ⟨e (x₀, z₀), hw₀_int, hw₀_feas⟩
  have hsVec_single : sVec = EuclideanSpace.single 0 (sVec 0) := by ext i; fin_cases i; simp
  have hs_max : IsMaxOn (regCvxLinDual h r a xₜ b η) Set.univ (sVec 0) := by
    refine isMaxOn_univ_iff.2 fun s ↦ ?_
    rw [← hdual_eq s, ← hdual_eq (sVec 0), ← hsVec_single]; exact isMaxOn_univ_iff.1 hsVec_max _
  have hs_val : regCvxLinDual h r a xₜ b η (sVec 0) = ⨅ x, regCvxLinObj h r a xₜ b η x := by
    rw [← hdual_eq (sVec 0), ← hsVec_single, hsVec_eq, hprimal_eq]
  have hs_dom : TauCeti.fenchelConjugate (innerₗ ℝ) h (sVec 0) ≠ ⊤ := by
    have hiff := Set.ext_iff.mp (setOf_regCvxLinDual_ne_bot hh_prop r a xₜ b η) (sVec 0)
    exact hiff.mp (by rw [mem_ofPred_eq, hs_val, ← hprimal_eq]; exact hprimal_bot)
  exact ⟨sVec 0, hs_max, hs_dom, hs_val⟩

/-- Unqualified existence of a dual maximizer `sStar ∈ dom(h*)` whenever `h` is finite everywhere
(`∀ z, h z ≠ ⊤`), covering `halfSquaredLoss`, `Real.softplus`, `Real.relu`, and `absLoss` for
every proper closed convex regularizer `r`. -/
theorem exists_isMaxOn_regCvxLinDual_of_dom_univ {h : ℝ → EReal}
    (hh_bot : ∀ z, h z ≠ ⊥) (hh_top : ∀ z, h z ≠ ⊤)
    (hh_conv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (hh_lsc : LowerSemicontinuous h)
    {r : EuclideanSpace ℝ (Fin d) → EReal} (hr_prop : TauCeti.IsProper r)
    (hr_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | r p.1 ≤ (p.2 : EReal)})
    (hr_lsc : LowerSemicontinuous r) (a xₜ : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∃ sStar : ℝ, IsMaxOn (regCvxLinDual h r a xₜ b η) Set.univ sStar ∧
      TauCeti.fenchelConjugate (innerₗ ℝ) h sStar ≠ ⊤ ∧
      regCvxLinDual h r a xₜ b η sStar = ⨅ x, regCvxLinObj h r a xₜ b η x := by
  have hh_prop : TauCeti.IsProper h := TauCeti.isProper_iff.2 ⟨hh_bot, 0, hh_top 0⟩
  obtain ⟨x₀, hx₀⟩ := (intrinsicInterior_nonempty (TauCeti.convex_setOf_ne_top hr_conv)).2
    hr_prop.exists_ne_top
  have hdom_h : {z : ℝ | h z ≠ ⊤} = Set.univ := Set.eq_univ_iff_forall.2 hh_top
  refine exists_isMaxOn_regCvxLinDual hh_prop hh_conv hh_lsc hr_prop hr_conv hr_lsc a xₜ b hη
    ⟨x₀, hx₀, ?_⟩
  rw [hdom_h]; exact interior_subset_intrinsicInterior (by simp)

/-! ### Dual derivative formula and non-compact scanning brackets -/

/-- Derivative expression `q'(s) = ⟪a, proximalMap r η.toNNReal (xₜ - (η * s) • a)⟫ - g' s + b`
for `regCvxLinDual` on an open region where `h*` has derivative `g'`. -/
def regCvxLinDualDeriv (g' : ℝ → ℝ) (r : EuclideanSpace ℝ (Fin d) → EReal)
    (a xₜ : EuclideanSpace ℝ (Fin d)) (b η s : ℝ) : ℝ :=
  ⟪a, TauCeti.proximalMap r η.toNNReal (xₜ - (η * s) • a)⟫ - g' s + b

/-- Unapplied defining formula for `regCvxLinDualDeriv`. -/
theorem regCvxLinDualDeriv_def (g' : ℝ → ℝ) (r : EuclideanSpace ℝ (Fin d) → EReal)
    (a xₜ : EuclideanSpace ℝ (Fin d)) (b η : ℝ) :
    regCvxLinDualDeriv g' r a xₜ b η = fun s ↦
      ⟪a, TauCeti.proximalMap r η.toNNReal (xₜ - (η * s) • a)⟫ - g' s + b := (rfl)

/-- Pointwise evaluation formula for `regCvxLinDualDeriv`. -/
@[simp] theorem regCvxLinDualDeriv_apply (g' : ℝ → ℝ) (r : EuclideanSpace ℝ (Fin d) → EReal)
    (a xₜ : EuclideanSpace ℝ (Fin d)) (b η s : ℝ) :
    regCvxLinDualDeriv g' r a xₜ b η s =
      ⟪a, TauCeti.proximalMap r η.toNNReal (xₜ - (η * s) • a)⟫ - g' s + b := (rfl)

/-- When `fenchelConjugate (innerₗ ℝ) h` agrees near `s` with `(g · : EReal)` and `HasDerivAt g
(g' s) s`, the real-valued dual objective `(regCvxLinDual h r a xₜ b η ·).toReal` has derivative
`regCvxLinDualDeriv g' r a xₜ b η s` at `s`. -/
theorem hasDerivAt_regCvxLinDual_toReal {h : ℝ → EReal} {g g' : ℝ → ℝ}
    {r : EuclideanSpace ℝ (Fin d) → EReal} (hr_prop : TauCeti.IsProper r)
    (hr_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | r p.1 ≤ (p.2 : EReal)})
    (hr_lsc : LowerSemicontinuous r) (a xₜ : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {η : ℝ} (hη : 0 < η) {s : ℝ}
    (hconj_eq : ∀ᶠ t in 𝓝 s, TauCeti.fenchelConjugate (innerₗ ℝ) h t = (g t : EReal))
    (hg : HasDerivAt g (g' s) s) :
    HasDerivAt (fun t ↦ (regCvxLinDual h r a xₜ b η t).toReal)
      (regCvxLinDualDeriv g' r a xₜ b η s) s := by
  have hΦ := hasDerivAt_moreauEnvelope_quad hr_prop hr_conv hr_lsc a xₜ b hη s
  refine ((hΦ.sub hg).congr_deriv (by rw [regCvxLinDualDeriv_apply]; ring)).congr_of_eventuallyEq ?_
  filter_upwards [hconj_eq] with t ht
  rw [regCvxLinDual_apply, ht, ← EReal.coe_sub, EReal.toReal_coe]; rfl

/-- First-order optimality `q'(sStar) = 0` at any maximizer `sStar` lying in an open subset `U` on
which `fenchelConjugate (innerₗ ℝ) h` agrees with a differentiable real function `g`. -/
theorem regCvxLinDualDeriv_eq_zero_of_isMaxOn {h : ℝ → EReal} {g g' : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) {r : EuclideanSpace ℝ (Fin d) → EReal} (hr_prop : TauCeti.IsProper r)
    (hr_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | r p.1 ≤ (p.2 : EReal)})
    (hr_lsc : LowerSemicontinuous r) (a xₜ : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {η : ℝ} (hη : 0 < η) {sStar : ℝ} (hsStar_mem : sStar ∈ U)
    (hconj_eq : ∀ t ∈ U, TauCeti.fenchelConjugate (innerₗ ℝ) h t = (g t : EReal))
    (hg : HasDerivAt g (g' sStar) sStar)
    (hsStar_max : IsMaxOn (regCvxLinDual h r a xₜ b η) Set.univ sStar) :
    regCvxLinDualDeriv g' r a xₜ b η sStar = 0 := by
  have hd := hasDerivAt_regCvxLinDual_toReal hr_prop hr_conv hr_lsc a xₜ b hη
    (Filter.eventually_of_mem (hU.mem_nhds hsStar_mem) hconj_eq) hg
  have hloc : IsLocalMax (fun t ↦ (regCvxLinDual h r a xₜ b η t).toReal) sStar := by
    filter_upwards [hU.mem_nhds hsStar_mem] with t ht
    have hle := isMaxOn_univ_iff.1 hsStar_max t
    rw [regCvxLinDual_apply, regCvxLinDual_apply, hconj_eq t ht, hconj_eq sStar hsStar_mem,
      ← EReal.coe_sub, ← EReal.coe_sub] at hle ⊢
    rw [EReal.toReal_coe, EReal.toReal_coe]; exact EReal.coe_le_coe_iff.1 hle
  exact hloc.hasDerivAt_eq_zero hd

/-- Monotonicity of the proximal inner-product map:
`s ↦ ⟪a, proximalMap r η.toNNReal (xₜ - (η * s) • a)⟫` is `Antitone` for `0 < η`. -/
theorem antitone_inner_proximalMap {r : EuclideanSpace ℝ (Fin d) → EReal}
    (hr_prop : TauCeti.IsProper r)
    (hr_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | r p.1 ≤ (p.2 : EReal)})
    (hr_lsc : LowerSemicontinuous r) (a xₜ : EuclideanSpace ℝ (Fin d))
    {η : ℝ} (hη : 0 < η) :
    Antitone (fun s : ℝ ↦ ⟪a, TauCeti.proximalMap r η.toNNReal (xₜ - (η * s) • a)⟫) := by
  intro s₁ s₂ hs
  rcases eq_or_lt_of_le hs with rfl | hlt
  · exact le_rfl
  set u₁ := xₜ - (η * s₁) • a; set u₂ := xₜ - (η * s₂) • a
  set p₁ := TauCeti.proximalMap r η.toNNReal u₁; set p₂ := TauCeti.proximalMap r η.toNNReal u₂
  have hfne := TauCeti.norm_proximalMap_sub_sq_le_inner hr_prop hr_conv hr_lsc
    (toNNReal_pos_of_pos hη) u₁ u₂
  change ‖p₁ - p₂‖ ^ 2 ≤ ⟪p₁ - p₂, u₁ - u₂⟫ at hfne
  rw [show u₁ - u₂ = (η * (s₂ - s₁)) • a by simp only [u₁, u₂]; module,
    real_inner_smul_right, real_inner_comm a (p₁ - p₂), inner_sub_right] at hfne
  have hsub := nonneg_of_mul_nonneg_right ((sq_nonneg ‖p₁ - p₂‖).trans hfne)
    (mul_pos hη (sub_pos.mpr hlt))
  dsimp only; linarith

/-- Whenever `g'` is strictly increasing on `U`, `regCvxLinDualDeriv g' r a xₜ b η` is strictly
decreasing on `U`. -/
theorem strictAntiOn_regCvxLinDualDeriv {g' : ℝ → ℝ} {U : Set ℝ} (hg' : StrictMonoOn g' U)
    {r : EuclideanSpace ℝ (Fin d) → EReal} (hr_prop : TauCeti.IsProper r)
    (hr_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | r p.1 ≤ (p.2 : EReal)})
    (hr_lsc : LowerSemicontinuous r) (a xₜ : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {η : ℝ} (hη : 0 < η) :
    StrictAntiOn (regCvxLinDualDeriv g' r a xₜ b η) U := fun s₁ hs₁ s₂ hs₂ hlt ↦ by
  simp only [regCvxLinDualDeriv_apply]
  linarith [antitone_inner_proximalMap hr_prop hr_conv hr_lsc a xₜ hη hlt.le, hg' hs₁ hs₂ hlt]

/-- Strict convexity of `g` on `U` with derivative `g'` implies `StrictAntiOn` of
`regCvxLinDualDeriv g' r a xₜ b η` on `U`. -/
theorem strictAntiOn_regCvxLinDualDeriv_of_strictConvexOn {g g' : ℝ → ℝ} {U : Set ℝ}
    (hg_conv : StrictConvexOn ℝ U g) (hg_deriv : ∀ s ∈ U, HasDerivAt g (g' s) s)
    {r : EuclideanSpace ℝ (Fin d) → EReal} (hr_prop : TauCeti.IsProper r)
    (hr_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | r p.1 ≤ (p.2 : EReal)})
    (hr_lsc : LowerSemicontinuous r) (a xₜ : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {η : ℝ} (hη : 0 < η) :
    StrictAntiOn (regCvxLinDualDeriv g' r a xₜ b η) U :=
  strictAntiOn_regCvxLinDualDeriv (fun s₁ hs₁ s₂ hs₂ hlt ↦ by
    have hm := hg_conv.strictMonoOn_deriv (fun s hs ↦ (hg_deriv s hs).differentiableAt) hs₁ hs₂ hlt
    rwa [(hg_deriv s₁ hs₁).deriv, (hg_deriv s₂ hs₂).deriv] at hm)
    hr_prop hr_conv hr_lsc a xₜ b hη

/-- Any points `l, u ∈ U` with `0 < q' l` and `q' u < 0` strictly bracket the unique root `sStar`
of `q'` in `U`. -/
theorem bracket_of_regCvxLinDualDeriv_signs {g' : ℝ → ℝ} {U : Set ℝ} (hg' : StrictMonoOn g' U)
    {r : EuclideanSpace ℝ (Fin d) → EReal} (hr_prop : TauCeti.IsProper r)
    (hr_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | r p.1 ≤ (p.2 : EReal)})
    (hr_lsc : LowerSemicontinuous r) (a xₜ : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {η : ℝ} (hη : 0 < η) {sStar l u : ℝ} (hsStar : sStar ∈ U) (hl_mem : l ∈ U) (hu_mem : u ∈ U)
    (hz : regCvxLinDualDeriv g' r a xₜ b η sStar = 0)
    (hl : 0 < regCvxLinDualDeriv g' r a xₜ b η l)
    (hu : regCvxLinDualDeriv g' r a xₜ b η u < 0) :
    l < sStar ∧ sStar < u := by
  have hanti := strictAntiOn_regCvxLinDualDeriv hg' hr_prop hr_conv hr_lsc a xₜ b hη
  exact ⟨not_le.mp fun h ↦ by linarith [hanti.antitoneOn hsStar hl_mem h],
    not_le.mp fun h ↦ by linarith [hanti.antitoneOn hu_mem hsStar h]⟩

/-- Termination of left/right scanning along sequences `l, u : ℕ → ℝ` in `U` reaching past
`sStar`. -/
theorem exists_scanning_bracket_of_strictMonoOn {g' : ℝ → ℝ} {U : Set ℝ} (hg' : StrictMonoOn g' U)
    {r : EuclideanSpace ℝ (Fin d) → EReal} (hr_prop : TauCeti.IsProper r)
    (hr_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | r p.1 ≤ (p.2 : EReal)})
    (hr_lsc : LowerSemicontinuous r) (a xₜ : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {η : ℝ} (hη : 0 < η) {sStar : ℝ} (hsStar : sStar ∈ U)
    (hz : regCvxLinDualDeriv g' r a xₜ b η sStar = 0)
    {l u : ℕ → ℝ} (hlU : ∀ k, l k ∈ U) (huU : ∀ k, u k ∈ U)
    (hl_lt : ∃ k₁, l k₁ < sStar) (hu_gt : ∃ k₂, sStar < u k₂) :
    ∃ k₁ k₂ : ℕ, 0 < regCvxLinDualDeriv g' r a xₜ b η (l k₁) ∧
      regCvxLinDualDeriv g' r a xₜ b η (u k₂) < 0 ∧ l k₁ < sStar ∧ sStar < u k₂ := by
  have hanti := strictAntiOn_regCvxLinDualDeriv hg' hr_prop hr_conv hr_lsc a xₜ b hη
  obtain ⟨k₁, hk₁⟩ := hl_lt; obtain ⟨k₂, hk₂⟩ := hu_gt
  exact ⟨k₁, k₂, hz ▸ hanti (hlU k₁) hsStar hk₁, hz ▸ hanti hsStar (huU k₂) hk₂, hk₁, hk₂⟩

/-- Scanning bracket termination on a bounded open domain `(c₁, c₂)` when `l → c₁` and `u → c₂`. -/
theorem exists_scanning_bracket_Ioo {g' : ℝ → ℝ} {c₁ c₂ : ℝ}
    (hg' : StrictMonoOn g' (Set.Ioo c₁ c₂))
    {r : EuclideanSpace ℝ (Fin d) → EReal} (hr_prop : TauCeti.IsProper r)
    (hr_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | r p.1 ≤ (p.2 : EReal)})
    (hr_lsc : LowerSemicontinuous r) (a xₜ : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {η : ℝ} (hη : 0 < η) {sStar : ℝ} (hsStar : sStar ∈ Set.Ioo c₁ c₂)
    (hz : regCvxLinDualDeriv g' r a xₜ b η sStar = 0)
    {l u : ℕ → ℝ} (hlU : ∀ k, l k ∈ Set.Ioo c₁ c₂) (huU : ∀ k, u k ∈ Set.Ioo c₁ c₂)
    (hl_lim : Tendsto l atTop (𝓝 c₁)) (hu_lim : Tendsto u atTop (𝓝 c₂)) :
    ∃ k₁ k₂ : ℕ, 0 < regCvxLinDualDeriv g' r a xₜ b η (l k₁) ∧
      regCvxLinDualDeriv g' r a xₜ b η (u k₂) < 0 ∧ l k₁ < sStar ∧ sStar < u k₂ :=
  exists_scanning_bracket_of_strictMonoOn hg' hr_prop hr_conv hr_lsc a xₜ b hη hsStar hz hlU huU
    ((hl_lim.eventually (Iio_mem_nhds hsStar.1)).exists)
    ((hu_lim.eventually (Ioi_mem_nhds hsStar.2)).exists)

/-- Scanning bracket termination on `ℝ` when `l → -∞` and `u → +∞`. -/
theorem exists_scanning_bracket_univ {g' : ℝ → ℝ} (hg' : StrictMono g')
    {r : EuclideanSpace ℝ (Fin d) → EReal} (hr_prop : TauCeti.IsProper r)
    (hr_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | r p.1 ≤ (p.2 : EReal)})
    (hr_lsc : LowerSemicontinuous r) (a xₜ : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {η : ℝ} (hη : 0 < η) {sStar : ℝ}
    (hz : regCvxLinDualDeriv g' r a xₜ b η sStar = 0)
    {l u : ℕ → ℝ} (hl_lim : Tendsto l atTop atBot) (hu_lim : Tendsto u atTop atTop) :
    ∃ k₁ k₂ : ℕ, 0 < regCvxLinDualDeriv g' r a xₜ b η (l k₁) ∧
      regCvxLinDualDeriv g' r a xₜ b η (u k₂) < 0 ∧ l k₁ < sStar ∧ sStar < u k₂ :=
  exists_scanning_bracket_of_strictMonoOn (hg'.strictMonoOn Set.univ) hr_prop hr_conv hr_lsc
    a xₜ b hη (mem_univ sStar) hz (fun _ ↦ mem_univ _) (fun _ ↦ mem_univ _)
    ((hl_lim.eventually (eventually_lt_atBot sStar)).exists)
    ((hu_lim.eventually (eventually_gt_atTop sStar)).exists)

/-! ### Loss-class specializations (`HalfSquared`, `Logistic`, `Hinge`) -/

/-- For `halfSquaredLoss`, `regCvxLinDual` has a unique global maximizer `sStar : ℝ`, characterized
by `regCvxLinDualDeriv id r a xₜ b η sStar = 0`, and dyadic scanning `-(2 ^ j)` / `2 ^ j` produces
a valid bracket around `sStar`. -/
theorem existsUnique_halfSquared_regCvxLinDual_and_dyadic_bracket
    {r : EuclideanSpace ℝ (Fin d) → EReal} (hr_prop : TauCeti.IsProper r)
    (hr_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | r p.1 ≤ (p.2 : EReal)})
    (hr_lsc : LowerSemicontinuous r) (a xₜ : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∃! sStar : ℝ, IsMaxOn (regCvxLinDual (fun z ↦ (halfSquaredLoss z : EReal)) r a xₜ b η)
        Set.univ sStar ∧
      regCvxLinDualDeriv id r a xₜ b η sStar = 0 ∧
      ∃ j₁ j₂ : ℕ, 0 < regCvxLinDualDeriv id r a xₜ b η (-(2 : ℝ) ^ j₁) ∧
        regCvxLinDualDeriv id r a xₜ b η ((2 : ℝ) ^ j₂) < 0 ∧
        -(2 : ℝ) ^ j₁ < sStar ∧ sStar < (2 : ℝ) ^ j₂ := by
  obtain ⟨sStar, hs_max, _, _⟩ := exists_isMaxOn_regCvxLinDual_of_dom_univ
    (fun z ↦ EReal.coe_ne_bot _) (fun z ↦ EReal.coe_ne_top _)
    convex_epigraph_halfSquaredLoss lowerSemicontinuous_halfSquaredLoss_ereal
    hr_prop hr_conv hr_lsc a xₜ b hη
  have hzero_of_max {s : ℝ}
      (hm : IsMaxOn (regCvxLinDual (fun z ↦ (halfSquaredLoss z : EReal)) r a xₜ b η) Set.univ s) :
      regCvxLinDualDeriv id r a xₜ b η s = 0 :=
    regCvxLinDualDeriv_eq_zero_of_isMaxOn isOpen_univ hr_prop hr_conv hr_lsc a xₜ b hη
      (mem_univ s) (fun t _ ↦ fenchelConjugate_halfSquaredLoss t) (hasDerivAt_halfSquaredLoss s) hm
  have hz := hzero_of_max hs_max
  obtain ⟨j₁, hj₁_lt, _⟩ := exists_dyadic_bracket sStar
  obtain ⟨j₂, _, hj₂_gt⟩ := exists_dyadic_bracket sStar
  have hanti := strictAntiOn_regCvxLinDualDeriv (strictMono_id.strictMonoOn Set.univ)
    hr_prop hr_conv hr_lsc a xₜ b hη
  refine ⟨sStar, ⟨hs_max, hz, j₁, j₂, hz ▸ hanti (mem_univ _) (mem_univ _) hj₁_lt,
    hz ▸ hanti (mem_univ _) (mem_univ _) hj₂_gt, hj₁_lt, hj₂_gt⟩, fun y ⟨hy_max, _, _⟩ ↦ ?_⟩
  have hy_z := hzero_of_max hy_max
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact absurd (hanti (mem_univ y) (mem_univ sStar) hlt) (by linarith)
  · exact absurd (hanti (mem_univ sStar) (mem_univ y) hgt) (by linarith)

/-- Compact `[0, 1]` effective domain of `regCvxLinDual` for `Real.softplus`. -/
theorem setOf_regCvxLinDual_softplus_ne_bot (r : EuclideanSpace ℝ (Fin d) → EReal)
    (a xₜ : EuclideanSpace ℝ (Fin d)) (b η : ℝ) :
    {s : ℝ | regCvxLinDual (fun z ↦ (Real.softplus z : EReal)) r a xₜ b η s ≠ ⊥} =
      Set.Icc 0 1 := by
  rw [setOf_regCvxLinDual_ne_bot isProper_softplus r a xₜ b η]
  ext s; rw [mem_ofPred_eq, fenchelConjugate_softplus]
  by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
  · rw [TauCeti.erealIndicator_of_mem hs, add_zero]
    exact ⟨fun _ ↦ hs, fun _ ↦ EReal.coe_ne_top _⟩
  · rw [TauCeti.erealIndicator_of_notMem hs, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    simp [hs]

/-- Compact `[0, 1]` effective domain of `regCvxLinDual` for `Real.relu`. -/
theorem setOf_regCvxLinDual_relu_ne_bot (r : EuclideanSpace ℝ (Fin d) → EReal)
    (a xₜ : EuclideanSpace ℝ (Fin d)) (b η : ℝ) :
    {s : ℝ | regCvxLinDual (fun z ↦ (Real.relu z : EReal)) r a xₜ b η s ≠ ⊥} =
      Set.Icc 0 1 := by
  rw [setOf_regCvxLinDual_ne_bot isProper_relu r a xₜ b η]
  ext s
  rw [mem_ofPred_eq, fenchelConjugate_relu, not_iff_comm, TauCeti.erealIndicator_eq_top_iff]

end EnvelopeAndRecovery

end Papers.arxiv_2205_01457

end

end
