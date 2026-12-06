/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niles Armstrong, Jory Denny, Jeremy
   LeCrone, "Kinodynamic Control Systems and Discontinuities in Clearance", arXiv:2208.07488v1,
   https://arxiv.org/abs/2208.07488, DOI: https://doi.org/10.1137/22m1516221. Original paper
   Copyright © 2023 Niles Armstrong, Jory Denny, Jeremy LeCrone, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07488.Defs
public import Papers.arxiv_2208_07488.TrajectoryAPI
public import Papers.arxiv_2208_07488.ExamplesDubins
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

import PaperLib.Analysis.ODE.TonelliSemicontinuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Quotient-Manifold Dubins' Car Example (`ℝ² × ℝ/2πℤ`) for `arXiv:2208.07488`

Formalizes Example 5.14(b) (`ex`, L1522–1626) of *Kinodynamic Control Systems and
Discontinuities in Clearance* (`arXiv:2208.07488` v1) directly on the quotient manifold
`DubinsTorusSpace := EuclideanSpace ℝ (Fin 2) × Real.Angle` (`ℝ² × ℝ/2πℤ`), proving
equivalence with the `2π`-periodic universal-cover formulation in
`Papers.arxiv_2208_07488.ExamplesDubins`.

## Main declarations

- `DubinsTorusSpace`, `realAngle_dist_eq_min`: state space `ℝ² × ℝ/2πℤ` and verification that
  the `Real.Angle` distance equals the flat-torus periodic metric
  `d_𝕋(a, b) = min |a - b| (2π - |a - b|)`.
- `dubinsTorusObst`, `dubinsTorusFree`, `IsDubinsTorusUnconstrainedTraj`,
  `IsDubinsTorusAdmissibleTraj`, `dubinsTorusTrajCost`, `dubinsTorusCostDist`,
  `dubinsTorusClearance`, `dubinsTorusWaveSet`, `dubinsTorusRhoMin`, `dubinsTorusRhoMax`,
  `dubinsTorusWaveEnvelope`, `DubinsTorusIsEnvelopeGenerator`: intrinsic quotient-manifold
  definitions.
- `dubinsTorusClearance_eq`, `dubinsTorusIsEnvelopeGenerator_iff`: exact covering-space
  correspondence along `dubinsProj`.
- `dubinsTorus_not_isEnvelopeGenerator_of_Ioo_pos`,
  `dubinsTorus_not_isEnvelopeGenerator_of_Ioo_neg`, `dubinsTorus_isEnvelopeGenerator_iff`: full
  envelope-generator characterization on `ℝ² × ℝ/2πℤ`.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped ENNReal NNReal Topology InnerProductSpace Pointwise

namespace Papers.arxiv_2208_07488

private noncomputable abbrev E2 := EuclideanSpace ℝ (Fin 2)
private noncomputable abbrev E3 := EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev p2 (i : Fin 2) : E2 →L[ℝ] ℝ := EuclideanSpace.proj i
private noncomputable abbrev p3 (i : Fin 3) : E3 →L[ℝ] ℝ := EuclideanSpace.proj i

/-! ## 1. Flat-Torus State Space, Metric, and Covering Map -/

section TorusGeometry

/-- State space `ℝ² × ℝ/2πℤ` (`Real.Angle`) for Dubins' car (`Ex 5.14(b)`, L1523–1526). -/
abbrev DubinsTorusSpace : Type := EuclideanSpace ℝ (Fin 2) × Real.Angle

/-- The `Real.Angle` metric coincides with the flat-torus periodic metric
`d_𝕋(a, b) := min |a - b| (2π - |a - b|)` on `(-π, π]`. -/
theorem realAngle_dist_eq_min (a b : Real.Angle) :
    dist a b = min |a.toReal - b.toReal| (2 * Real.pi - |a.toReal - b.toReal|) := by
  rw [dist_eq_norm]
  set d : ℝ := a.toReal - b.toReal
  have hd_coe : (d : Real.Angle) = a - b := by
    change ((a.toReal - b.toReal : ℝ) : Real.Angle) = a - b
    rw [Real.Angle.coe_sub, Real.Angle.coe_toReal, Real.Angle.coe_toReal]
  have hd_lt : |d| < 2 * Real.pi := by
    have ha1 := Real.Angle.neg_pi_lt_toReal a; have ha2 := Real.Angle.toReal_le_pi a
    have hb1 := Real.Angle.neg_pi_lt_toReal b; have hb2 := Real.Angle.toReal_le_pi b
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hp_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hhalf : |2 * Real.pi| / 2 = Real.pi := by
    rw [abs_of_pos hp_pos, mul_div_cancel_left₀ _ two_ne_zero]
  rw [← hd_coe]
  by_cases hle : |d| ≤ Real.pi
  · rw [min_eq_left (by linarith)]
    exact (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) hp_pos.ne').mpr (by simpa [hhalf] using hle)
  · push Not at hle
    rw [min_eq_right (by linarith)]
    rcases le_or_gt 0 d with hd0 | hd0
    · rw [abs_of_nonneg hd0] at hle hd_lt ⊢
      have hcoe : ((d - 2 * Real.pi : ℝ) : Real.Angle) = (d : Real.Angle) := by
        rw [Real.Angle.coe_sub, Real.Angle.coe_two_pi, sub_zero]
      have habs : |d - 2 * Real.pi| = 2 * Real.pi - d := by
        rw [abs_of_nonpos (by linarith)]; ring
      have hle' : |d - 2 * Real.pi| ≤ |2 * Real.pi| / 2 := by rw [hhalf, habs]; linarith
      have hnorm : ‖((d - 2 * Real.pi : ℝ) : Real.Angle)‖ = |d - 2 * Real.pi| :=
        (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) hp_pos.ne').mpr hle'
      rw [← hcoe, hnorm, habs]
    · rw [abs_of_neg hd0] at hle hd_lt ⊢
      have hcoe : ((d + 2 * Real.pi : ℝ) : Real.Angle) = (d : Real.Angle) := by
        rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
      have habs : |d + 2 * Real.pi| = 2 * Real.pi + d := by
        rw [abs_of_nonneg (by linarith)]; ring
      have hle' : |d + 2 * Real.pi| ≤ |2 * Real.pi| / 2 := by rw [hhalf, habs]; linarith
      have hnorm : ‖((d + 2 * Real.pi : ℝ) : Real.Angle)‖ = |d + 2 * Real.pi| :=
        (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) hp_pos.ne').mpr hle'
      rw [← hcoe, hnorm, habs]; ring

/-- `dubinsProj : ℝ² × ℝ → ℝ² × ℝ/2πℤ` is surjective. -/
theorem dubinsProj_surjective : Function.Surjective dubinsProj := fun p ↦
  ⟨!₂[p.1 0, p.1 1, p.2.toReal], by
    rw [dubinsProj_def]; apply Prod.ext
    · ext i; fin_cases i <;> simp
    · simp⟩

private noncomputable def dubinsSplit : E3 ≃ₜ E2 × ℝ where
  toFun x := (!₂[x 0, x 1], x 2)
  invFun q := !₂[q.1 0, q.1 1, q.2]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv q := Prod.ext (by ext i; fin_cases i <;> simp) rfl
  continuous_toFun := ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ by
      fin_cases i <;> [exact (p3 0).continuous; exact (p3 1).continuous])).prodMk
    (p3 2).continuous
  continuous_invFun := (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ by
      fin_cases i
      · exact (p2 0).continuous.comp continuous_fst
      · exact (p2 1).continuous.comp continuous_fst
      · exact continuous_snd)

private lemma dubinsSplit_symm_apply (q : E2 × ℝ) :
    dubinsSplit.symm q = !₂[q.1 0, q.1 1, q.2] := rfl

/-- `dubinsProj : ℝ² × ℝ → ℝ² × ℝ/2πℤ` is an open map. -/
theorem dubinsProj_isOpenMap : IsOpenMap dubinsProj := by
  have hcomp : dubinsProj = Prod.map id ((↑) : ℝ → Real.Angle) ∘ dubinsSplit := by
    funext x; rw [dubinsProj_def]; rfl
  rw [hcomp]
  exact (IsOpenMap.id.prodMap QuotientAddGroup.isOpenMap_coe).comp dubinsSplit.isOpenMap

private def IsDeckPeriodic (S : Set E3) : Prop :=
  ∀ (x : E3) (k : ℤ), (x + !₂[0, 0, (k : ℝ) * (2 * Real.pi)]) ∈ S ↔ x ∈ S

private lemma dubinsProj_preimage_image_of_periodic {S : Set E3} (hS : IsDeckPeriodic S) :
    dubinsProj ⁻¹' (dubinsProj '' S) = S := by
  ext x; refine ⟨fun ⟨y, hyS, hyx⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  obtain ⟨h0, h1, k, hk⟩ := dubinsProj_eq_iff.mp hyx
  have heq : y = x + !₂[0, 0, ((-k : ℤ) : ℝ) * (2 * Real.pi)] := by
    ext i; fin_cases i <;> simp [h0, h1]; linarith
  rw [heq] at hyS
  exact (hS x (-k)).mp hyS

private lemma dubinsProj_frontier_preimage_of_periodic {S : Set E3} (hS : IsDeckPeriodic S) :
    dubinsProj ⁻¹' frontier (dubinsProj '' S) = frontier S := by
  have hpre : dubinsProj ⁻¹' (dubinsProj '' S) = S := dubinsProj_preimage_image_of_periodic hS
  have hint : dubinsProj ⁻¹' interior (dubinsProj '' S) = interior S := by
    refine subset_antisymm ?_ ?_
    · exact interior_maximal ((Set.preimage_mono interior_subset).trans_eq hpre)
        (dubinsProj_continuous.isOpen_preimage _ isOpen_interior)
    · intro x hx
      have hx_open : IsOpen (dubinsProj '' interior S) := dubinsProj_isOpenMap _ isOpen_interior
      have hx_sub : dubinsProj '' interior S ⊆ dubinsProj '' S :=
        Set.image_mono interior_subset
      exact (interior_maximal hx_sub hx_open) ⟨x, hx, rfl⟩
  have hclo : dubinsProj ⁻¹' closure (dubinsProj '' S) = closure S := by
    refine subset_antisymm ?_ ?_
    · intro x hx
      by_contra hx_not
      rw [_root_.mem_closure_iff] at hx_not; push Not at hx_not
      obtain ⟨U, hU_open, hxU, hUS⟩ := hx_not
      have hU_im_open : IsOpen (dubinsProj '' U) := dubinsProj_isOpenMap U hU_open
      have hdisj : (dubinsProj '' U ∩ dubinsProj '' S) = ∅ := by
        ext p; simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_empty_iff_false, iff_false,
          not_and, not_exists]
        rintro ⟨u, hu, rfl⟩ y hyS hyu
        have huS : u ∈ S := hpre ▸ ⟨y, hyS, hyu⟩
        exact Set.eq_empty_iff_forall_notMem.mp hUS u ⟨hu, huS⟩
      rw [mem_preimage, _root_.mem_closure_iff] at hx
      obtain ⟨_, hp⟩ := hx (dubinsProj '' U) hU_im_open ⟨x, hxU, rfl⟩
      rw [Set.eq_empty_iff_forall_notMem] at hdisj
      exact hdisj _ hp
    · exact closure_minimal (fun z hz ↦ Set.mem_preimage.mpr (subset_closure ⟨z, hz, rfl⟩))
        (isClosed_closure.preimage dubinsProj_continuous)
  ext x
  have hc := Set.ext_iff.mp hclo x
  have hi := Set.ext_iff.mp hint x
  rw [Set.mem_preimage] at hc hi
  rw [Set.mem_preimage, frontier, frontier, Set.mem_sdiff, Set.mem_sdiff, hc, hi]

end TorusGeometry

/-! ## 2. Intrinsic Quotient-Manifold System, Cost, Clearance, and Waves -/

section TorusSystem

/-- Sharp corner obstacle `(-∞, 0] × (-∞, 0] × 𝕋` on `ℝ² × ℝ/2πℤ` (`eqn:DubinsCorner`). -/
def dubinsTorusObst : Set DubinsTorusSpace := {p | p.1 0 ≤ 0 ∧ p.1 1 ≤ 0}

theorem dubinsTorusObst_def :
    dubinsTorusObst = {p : DubinsTorusSpace | p.1 0 ≤ 0 ∧ p.1 1 ≤ 0} := (rfl)

@[simp]
theorem mem_dubinsTorusObst_iff {p : DubinsTorusSpace} :
    p ∈ dubinsTorusObst ↔ p.1 0 ≤ 0 ∧ p.1 1 ≤ 0 := Iff.rfl

/-- Free space complementary to `dubinsTorusObst`. -/
def dubinsTorusFree : Set DubinsTorusSpace := dubinsTorusObstᶜ

theorem dubinsTorusFree_def : dubinsTorusFree = dubinsTorusObstᶜ := (rfl)

@[simp]
theorem mem_dubinsTorusFree_iff {p : DubinsTorusSpace} :
    p ∈ dubinsTorusFree ↔ 0 < p.1 0 ∨ 0 < p.1 1 := by
  rw [dubinsTorusFree_def, Set.mem_compl_iff, mem_dubinsTorusObst_iff, not_and_or, not_le, not_le]

theorem dubinsTorusObst_isClosed : IsClosed dubinsTorusObst :=
  (isClosed_Iic.preimage ((p2 0).continuous.comp continuous_fst)).inter
    (isClosed_Iic.preimage ((p2 1).continuous.comp continuous_fst))

/-- Intrinsic unconstrained Dubins trajectory on `ℝ² × ℝ/2πℤ` (`eqn:DubinsSystem`). -/
def IsDubinsTorusUnconstrainedTraj (p q : DubinsTorusSpace) (T : ℝ)
    (γ : ℝ → DubinsTorusSpace) : Prop :=
  0 ≤ T ∧ γ 0 = p ∧ γ T = q ∧
    ∃ u : ℝ → ℝ, IntervalIntegrable u volume 0 T ∧
      (∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), u t ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ t ∈ Set.Icc 0 T, (γ t).1 = (γ 0).1 +
        ∫ s in (0 : ℝ)..t, !₂[Real.Angle.cos (γ s).2, Real.Angle.sin (γ s).2]) ∧
      (∀ t ∈ Set.Icc 0 T, (γ t).2 = (γ 0).2 + ((∫ s in (0 : ℝ)..t, u s : ℝ) : Real.Angle))

theorem isDubinsTorusUnconstrainedTraj_def (p q : DubinsTorusSpace) (T : ℝ)
    (γ : ℝ → DubinsTorusSpace) :
    IsDubinsTorusUnconstrainedTraj p q T γ =
      (0 ≤ T ∧ γ 0 = p ∧ γ T = q ∧
        ∃ u : ℝ → ℝ, IntervalIntegrable u volume 0 T ∧
          (∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), u t ∈ Set.Icc (-1 : ℝ) 1) ∧
          (∀ t ∈ Set.Icc 0 T, (γ t).1 = (γ 0).1 +
            ∫ s in (0 : ℝ)..t, !₂[Real.Angle.cos (γ s).2, Real.Angle.sin (γ s).2]) ∧
          (∀ t ∈ Set.Icc 0 T,
            (γ t).2 = (γ 0).2 + ((∫ s in (0 : ℝ)..t, u s : ℝ) : Real.Angle))) :=
  (rfl)

@[simp]
theorem isDubinsTorusUnconstrainedTraj_iff {p q : DubinsTorusSpace} {T : ℝ}
    {γ : ℝ → DubinsTorusSpace} :
    IsDubinsTorusUnconstrainedTraj p q T γ ↔
      0 ≤ T ∧ γ 0 = p ∧ γ T = q ∧
        ∃ u : ℝ → ℝ, IntervalIntegrable u volume 0 T ∧
          (∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), u t ∈ Set.Icc (-1 : ℝ) 1) ∧
          (∀ t ∈ Set.Icc 0 T, (γ t).1 = (γ 0).1 +
            ∫ s in (0 : ℝ)..t, !₂[Real.Angle.cos (γ s).2, Real.Angle.sin (γ s).2]) ∧
          (∀ t ∈ Set.Icc 0 T,
            (γ t).2 = (γ 0).2 + ((∫ s in (0 : ℝ)..t, u s : ℝ) : Real.Angle)) :=
  Iff.rfl

/-- Intrinsic admissible Dubins trajectory on `ℝ² × ℝ/2πℤ` remaining in `closure dubinsTorusFree`.
-/
def IsDubinsTorusAdmissibleTraj (p q : DubinsTorusSpace) (T : ℝ)
    (γ : ℝ → DubinsTorusSpace) : Prop :=
  IsDubinsTorusUnconstrainedTraj p q T γ ∧ ∀ t ∈ Set.Icc 0 T, γ t ∈ closure dubinsTorusFree

theorem isDubinsTorusAdmissibleTraj_def (p q : DubinsTorusSpace) (T : ℝ)
    (γ : ℝ → DubinsTorusSpace) :
    IsDubinsTorusAdmissibleTraj p q T γ =
      (IsDubinsTorusUnconstrainedTraj p q T γ ∧
        ∀ t ∈ Set.Icc 0 T, γ t ∈ closure dubinsTorusFree) :=
  (rfl)

@[simp]
theorem isDubinsTorusAdmissibleTraj_iff {p q : DubinsTorusSpace} {T : ℝ}
    {γ : ℝ → DubinsTorusSpace} :
    IsDubinsTorusAdmissibleTraj p q T γ ↔
      IsDubinsTorusUnconstrainedTraj p q T γ ∧
        ∀ t ∈ Set.Icc 0 T, γ t ∈ closure dubinsTorusFree :=
  Iff.rfl

/-- Intrinsic tangent velocity `(cos θ(t), sin θ(t), θ̇(t)) ∈ ℝ³` of a trajectory on `ℝ² × ℝ/2πℤ`.
-/
noncomputable def dubinsTorusVel (γ : ℝ → DubinsTorusSpace) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.Angle.cos (γ t).2, Real.Angle.sin (γ t).2,
    deriv (fun s ↦ ((γ s).2 - (γ t).2).toReal) t]

theorem dubinsTorusVel_def (γ : ℝ → DubinsTorusSpace) (t : ℝ) :
    dubinsTorusVel γ t =
      !₂[Real.Angle.cos (γ t).2, Real.Angle.sin (γ t).2,
        deriv (fun s ↦ ((γ s).2 - (γ t).2).toReal) t] :=
  (rfl)

/-- Integral running cost along a trajectory on `ℝ² × ℝ/2πℤ` (`Eqn:CostIntegral`). -/
noncomputable def dubinsTorusTrajCost
    (ψ : DubinsTorusSpace × EuclideanSpace ℝ (Fin 3) → ℝ) (T : ℝ)
    (γ : ℝ → DubinsTorusSpace) : ℝ :=
  ∫ t in (0 : ℝ)..T, ψ (γ t, dubinsTorusVel γ t)

theorem dubinsTorusTrajCost_def
    (ψ : DubinsTorusSpace × EuclideanSpace ℝ (Fin 3) → ℝ) (T : ℝ)
    (γ : ℝ → DubinsTorusSpace) :
    dubinsTorusTrajCost ψ T γ = ∫ t in (0 : ℝ)..T, ψ (γ t, dubinsTorusVel γ t) :=
  (rfl)

/-- System cost-distance on `ℝ² × ℝ/2πℤ` (`Def:CLRetc(a)`). -/
noncomputable def dubinsTorusCostDist
    (ψ : DubinsTorusSpace × EuclideanSpace ℝ (Fin 3) → ℝ) (p q : DubinsTorusSpace) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ T γ, IsDubinsTorusAdmissibleTraj p q T γ ∧
    r = ENNReal.ofReal (dubinsTorusTrajCost ψ T γ)}

theorem dubinsTorusCostDist_def
    (ψ : DubinsTorusSpace × EuclideanSpace ℝ (Fin 3) → ℝ) (p q : DubinsTorusSpace) :
    dubinsTorusCostDist ψ p q =
      sInf {r : ℝ≥0∞ | ∃ T γ, IsDubinsTorusAdmissibleTraj p q T γ ∧
        r = ENNReal.ofReal (dubinsTorusTrajCost ψ T γ)} :=
  (rfl)

/-- Intrinsic clearance on `ℝ² × ℝ/2πℤ` (`Def:CLRetc(d)`). -/
noncomputable def dubinsTorusClearance
    (ψ : DubinsTorusSpace × EuclideanSpace ℝ (Fin 3) → ℝ) (p : DubinsTorusSpace) : ℝ≥0∞ :=
  ⨅ q : dubinsTorusObst, dubinsTorusCostDist ψ p q

theorem dubinsTorusClearance_def
    (ψ : DubinsTorusSpace × EuclideanSpace ℝ (Fin 3) → ℝ) (p : DubinsTorusSpace) :
    dubinsTorusClearance ψ p = ⨅ q : dubinsTorusObst, dubinsTorusCostDist ψ p q :=
  (rfl)

/-- Propagating wave `W_ρ` on `ℝ² × ℝ/2πℤ` (`Def:WaveEnvelope`). -/
def dubinsTorusWaveSet (ψ : DubinsTorusSpace × EuclideanSpace ℝ (Fin 3) → ℝ) (ρ : ℝ) :
    Set DubinsTorusSpace :=
  {p ∈ dubinsTorusFree | dubinsTorusClearance ψ p < ENNReal.ofReal ρ}

theorem dubinsTorusWaveSet_def
    (ψ : DubinsTorusSpace × EuclideanSpace ℝ (Fin 3) → ℝ) (ρ : ℝ) :
    dubinsTorusWaveSet ψ ρ =
      {p ∈ dubinsTorusFree | dubinsTorusClearance ψ p < ENNReal.ofReal ρ} :=
  (rfl)

@[simp]
theorem mem_dubinsTorusWaveSet_iff
    {ψ : DubinsTorusSpace × EuclideanSpace ℝ (Fin 3) → ℝ} {ρ : ℝ} {p : DubinsTorusSpace} :
    p ∈ dubinsTorusWaveSet ψ ρ ↔
      p ∈ dubinsTorusFree ∧ dubinsTorusClearance ψ p < ENNReal.ofReal ρ :=
  Iff.rfl

/-- First arrival radius `ρ_min` on `ℝ² × ℝ/2πℤ` (`Def:WaveEnvelope`). -/
noncomputable def dubinsTorusRhoMin
    (ψ : DubinsTorusSpace × EuclideanSpace ℝ (Fin 3) → ℝ) (p : DubinsTorusSpace) : ℝ≥0∞ :=
  if dubinsTorusClearance ψ p = ⊤ then ⊤
  else sInf {r : ℝ≥0∞ | ∃ ρ : ℝ, 0 < ρ ∧ r = ENNReal.ofReal ρ ∧
    p ∈ frontier (dubinsTorusWaveSet ψ ρ)}

theorem dubinsTorusRhoMin_def
    (ψ : DubinsTorusSpace × EuclideanSpace ℝ (Fin 3) → ℝ) (p : DubinsTorusSpace) :
    dubinsTorusRhoMin ψ p =
      if dubinsTorusClearance ψ p = ⊤ then ⊤
      else sInf {r : ℝ≥0∞ | ∃ ρ : ℝ, 0 < ρ ∧ r = ENNReal.ofReal ρ ∧
        p ∈ frontier (dubinsTorusWaveSet ψ ρ)} :=
  (rfl)

@[simp]
theorem dubinsTorusRhoMin_of_clearance_eq_top
    {ψ : DubinsTorusSpace × EuclideanSpace ℝ (Fin 3) → ℝ} {p : DubinsTorusSpace}
    (hp : dubinsTorusClearance ψ p = ⊤) : dubinsTorusRhoMin ψ p = ⊤ := by
  rw [dubinsTorusRhoMin_def, ite_eq_left hp]

/-- Last arrival radius `ρ_max` on `ℝ² × ℝ/2πℤ` (`Def:WaveEnvelope`). -/
noncomputable def dubinsTorusRhoMax
    (ψ : DubinsTorusSpace × EuclideanSpace ℝ (Fin 3) → ℝ) (p : DubinsTorusSpace) : ℝ≥0∞ :=
  if dubinsTorusClearance ψ p = ⊤ then ⊤
  else sSup {r : ℝ≥0∞ | ∃ ρ : ℝ, 0 < ρ ∧ r = ENNReal.ofReal ρ ∧
    p ∈ frontier (dubinsTorusWaveSet ψ ρ)}

theorem dubinsTorusRhoMax_def
    (ψ : DubinsTorusSpace × EuclideanSpace ℝ (Fin 3) → ℝ) (p : DubinsTorusSpace) :
    dubinsTorusRhoMax ψ p =
      if dubinsTorusClearance ψ p = ⊤ then ⊤
      else sSup {r : ℝ≥0∞ | ∃ ρ : ℝ, 0 < ρ ∧ r = ENNReal.ofReal ρ ∧
        p ∈ frontier (dubinsTorusWaveSet ψ ρ)} :=
  (rfl)

@[simp]
theorem dubinsTorusRhoMax_of_clearance_eq_top
    {ψ : DubinsTorusSpace × EuclideanSpace ℝ (Fin 3) → ℝ} {p : DubinsTorusSpace}
    (hp : dubinsTorusClearance ψ p = ⊤) : dubinsTorusRhoMax ψ p = ⊤ := by
  rw [dubinsTorusRhoMax_def, ite_eq_left hp]

/-- Wave envelope `E` on `ℝ² × ℝ/2πℤ` (`Def:WaveEnvelope`). -/
def dubinsTorusWaveEnvelope (ψ : DubinsTorusSpace × EuclideanSpace ℝ (Fin 3) → ℝ) :
    Set DubinsTorusSpace :=
  {p ∈ dubinsTorusFree | dubinsTorusRhoMin ψ p < dubinsTorusRhoMax ψ p}

theorem dubinsTorusWaveEnvelope_def
    (ψ : DubinsTorusSpace × EuclideanSpace ℝ (Fin 3) → ℝ) :
    dubinsTorusWaveEnvelope ψ =
      {p ∈ dubinsTorusFree | dubinsTorusRhoMin ψ p < dubinsTorusRhoMax ψ p} :=
  (rfl)

@[simp]
theorem mem_dubinsTorusWaveEnvelope_iff
    {ψ : DubinsTorusSpace × EuclideanSpace ℝ (Fin 3) → ℝ} {p : DubinsTorusSpace} :
    p ∈ dubinsTorusWaveEnvelope ψ ↔
      p ∈ dubinsTorusFree ∧ dubinsTorusRhoMin ψ p < dubinsTorusRhoMax ψ p :=
  Iff.rfl

/-- Envelope generator predicate on `ℝ² × ℝ/2πℤ` (`def:EnvGen`). -/
def DubinsTorusIsEnvelopeGenerator
    (ψ : DubinsTorusSpace × EuclideanSpace ℝ (Fin 3) → ℝ) (p₀ : DubinsTorusSpace) : Prop :=
  p₀ ∈ frontier dubinsTorusObst ∧ ∃ p_seq : ℕ → DubinsTorusSpace,
    (∀ n, p_seq n ∈ dubinsTorusWaveEnvelope ψ) ∧
    Tendsto p_seq atTop (𝓝 p₀) ∧
    Tendsto (fun n ↦ dubinsTorusRhoMin ψ (p_seq n)) atTop (𝓝 0)

theorem dubinsTorusIsEnvelopeGenerator_def
    (ψ : DubinsTorusSpace × EuclideanSpace ℝ (Fin 3) → ℝ) (p₀ : DubinsTorusSpace) :
    DubinsTorusIsEnvelopeGenerator ψ p₀ =
      (p₀ ∈ frontier dubinsTorusObst ∧ ∃ p_seq : ℕ → DubinsTorusSpace,
        (∀ n, p_seq n ∈ dubinsTorusWaveEnvelope ψ) ∧
        Tendsto p_seq atTop (𝓝 p₀) ∧
        Tendsto (fun n ↦ dubinsTorusRhoMin ψ (p_seq n)) atTop (𝓝 0)) :=
  (rfl)

@[simp]
theorem dubinsTorusIsEnvelopeGenerator_def_iff
    {ψ : DubinsTorusSpace × EuclideanSpace ℝ (Fin 3) → ℝ} {p₀ : DubinsTorusSpace} :
    DubinsTorusIsEnvelopeGenerator ψ p₀ ↔
      p₀ ∈ frontier dubinsTorusObst ∧ ∃ p_seq : ℕ → DubinsTorusSpace,
        (∀ n, p_seq n ∈ dubinsTorusWaveEnvelope ψ) ∧
        Tendsto p_seq atTop (𝓝 p₀) ∧
        Tendsto (fun n ↦ dubinsTorusRhoMin ψ (p_seq n)) atTop (𝓝 0) :=
  Iff.rfl

/-- Continuous strictly positive running cost on `DubinsTorusSpace × ℝ³`. -/
def HasDubinsTorusPosRunningCost
    (ψ : DubinsTorusSpace × EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  Continuous ψ ∧ ∀ p, 0 < ψ p

theorem hasDubinsTorusPosRunningCost_def
    (ψ : DubinsTorusSpace × EuclideanSpace ℝ (Fin 3) → ℝ) :
    HasDubinsTorusPosRunningCost ψ = (Continuous ψ ∧ ∀ p, 0 < ψ p) :=
  (rfl)

@[simp]
theorem hasDubinsTorusPosRunningCost_iff
    {ψ : DubinsTorusSpace × EuclideanSpace ℝ (Fin 3) → ℝ} :
    HasDubinsTorusPosRunningCost ψ ↔ Continuous ψ ∧ ∀ p, 0 < ψ p :=
  Iff.rfl

/-- Uniformly positive, velocity-convex continuous running cost on `DubinsTorusSpace × ℝ³`. -/
def HasDubinsTorusConvexVelRunningCost
    (ψ : DubinsTorusSpace × EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  Continuous ψ ∧ (∃ c₀ : ℝ, 0 < c₀ ∧ ∀ p, c₀ ≤ ψ p) ∧
    ∀ x : DubinsTorusSpace, ConvexOn ℝ Set.univ (fun v ↦ ψ (x, v))

theorem hasDubinsTorusConvexVelRunningCost_def
    (ψ : DubinsTorusSpace × EuclideanSpace ℝ (Fin 3) → ℝ) :
    HasDubinsTorusConvexVelRunningCost ψ =
      (Continuous ψ ∧ (∃ c₀ : ℝ, 0 < c₀ ∧ ∀ p, c₀ ≤ ψ p) ∧
        ∀ x : DubinsTorusSpace, ConvexOn ℝ Set.univ (fun v ↦ ψ (x, v))) :=
  (rfl)

@[simp]
theorem hasDubinsTorusConvexVelRunningCost_iff
    {ψ : DubinsTorusSpace × EuclideanSpace ℝ (Fin 3) → ℝ} :
    HasDubinsTorusConvexVelRunningCost ψ ↔
      Continuous ψ ∧ (∃ c₀ : ℝ, 0 < c₀ ∧ ∀ p, c₀ ≤ ψ p) ∧
        ∀ x : DubinsTorusSpace, ConvexOn ℝ Set.univ (fun v ↦ ψ (x, v)) :=
  Iff.rfl

/-- Pullback of a quotient-manifold running cost `ψ` to the universal cover `ℝ² × ℝ`. -/
noncomputable def dubinsLiftPsi (ψ : DubinsTorusSpace × EuclideanSpace ℝ (Fin 3) → ℝ) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ :=
  fun q ↦ ψ (dubinsProj q.1, q.2)

theorem dubinsLiftPsi_def (ψ : DubinsTorusSpace × EuclideanSpace ℝ (Fin 3) → ℝ) :
    dubinsLiftPsi ψ = fun q ↦ ψ (dubinsProj q.1, q.2) :=
  (rfl)

@[simp]
theorem dubinsLiftPsi_apply (ψ : DubinsTorusSpace × EuclideanSpace ℝ (Fin 3) → ℝ)
    (q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    dubinsLiftPsi ψ q = ψ (dubinsProj q.1, q.2) :=
  (rfl)

end TorusSystem

/-! ## 3. Universal-Cover Correspondence and Envelope Generator Theorem on `ℝ² × ℝ/2πℤ` -/

section TorusCorrespondence

private lemma dubinsLiftPsi_hasPos {ψ : DubinsTorusSpace × E3 → ℝ}
    (hψ : HasDubinsTorusPosRunningCost ψ) : HasPosRunningCost (dubinsLiftPsi ψ) :=
  hasPosRunningCost_iff.mpr
    ⟨hψ.1.comp ((dubinsProj_continuous.comp continuous_fst).prodMk continuous_snd),
      fun q ↦ hψ.2 (dubinsProj q.1, q.2)⟩

private lemma dubinsLiftPsi_hasConvexVel {ψ : DubinsTorusSpace × E3 → ℝ}
    (hψ : HasDubinsTorusConvexVelRunningCost ψ) : HasConvexVelRunningCost (dubinsLiftPsi ψ) :=
  hasConvexVelRunningCost_iff.mpr
    ⟨hasUnifPosRunningCost_iff.mpr
      ⟨hψ.1.comp ((dubinsProj_continuous.comp continuous_fst).prodMk continuous_snd),
        hψ.2.1.imp fun _ hc₀ ↦ ⟨hc₀.1, fun q ↦ hc₀.2 (dubinsProj q.1, q.2)⟩⟩,
      fun x ↦ hψ.2.2 (dubinsProj x)⟩

private lemma dubinsTorusObst_preimage : dubinsProj ⁻¹' dubinsTorusObst = dubinsObst := by
  ext x
  rw [Set.mem_preimage, mem_dubinsTorusObst_iff, dubinsProj_def, mem_dubinsObst_iff]
  rfl

private lemma dubinsTorusFree_preimage : dubinsProj ⁻¹' dubinsTorusFree = dubinsFree := by
  ext x
  rw [Set.mem_preimage, mem_dubinsTorusFree_iff, dubinsProj_def, mem_dubinsFree_iff]
  rfl

private lemma dubinsFree_isDeckPeriodic : IsDeckPeriodic dubinsFree := fun x k ↦ by
  rw [mem_dubinsFree_iff, mem_dubinsFree_iff]
  have h := (dubins_deck_periodic x k).2
  rw [mem_dubinsObst_iff, mem_dubinsObst_iff] at h
  have hnot := not_congr h
  simpa only [not_and_or, not_le] using hnot

private lemma dubinsObst_isDeckPeriodic : IsDeckPeriodic dubinsObst := fun x k ↦
  (dubins_deck_periodic x k).2

private lemma dubinsTorusFree_image : dubinsProj '' dubinsFree = dubinsTorusFree :=
  (congrArg (dubinsProj '' ·) dubinsTorusFree_preimage.symm).trans
    (Set.image_preimage_eq dubinsTorusFree dubinsProj_surjective)

private lemma dubinsTorusObst_image : dubinsProj '' dubinsObst = dubinsTorusObst :=
  (congrArg (dubinsProj '' ·) dubinsTorusObst_preimage.symm).trans
    (Set.image_preimage_eq dubinsTorusObst dubinsProj_surjective)

private lemma dubinsProj_closure_free_preimage :
    dubinsProj ⁻¹' closure dubinsTorusFree = closure dubinsFree := by
  rw [← dubinsTorusFree_image]
  have hfr := dubinsProj_frontier_preimage_of_periodic dubinsFree_isDeckPeriodic
  have hpre : dubinsProj ⁻¹' (dubinsProj '' dubinsFree) = dubinsFree :=
    dubinsProj_preimage_image_of_periodic dubinsFree_isDeckPeriodic
  ext x; constructor
  · intro hx
    by_contra hx_not
    have hx_nfr : x ∉ frontier dubinsFree := fun hf ↦ hx_not hf.1
    rw [← hfr, mem_preimage] at hx_nfr
    have hx_int : dubinsProj x ∈ interior (dubinsProj '' dubinsFree) :=
      by_contra fun hnot ↦ hx_nfr ⟨hx, hnot⟩
    have hx_mem : x ∈ dubinsProj ⁻¹' (dubinsProj '' dubinsFree) :=
      Set.mem_preimage.mpr (interior_subset hx_int)
    rw [hpre] at hx_mem
    exact hx_not (subset_closure hx_mem)
  · intro hx
    refine closure_minimal (fun z hz ↦ ?_) (isClosed_closure.preimage dubinsProj_continuous) hx
    exact Set.mem_preimage.mpr (subset_closure ⟨z, hz, rfl⟩)

private lemma dubinsProj_frontier_obst_preimage :
    dubinsProj ⁻¹' frontier dubinsTorusObst = frontier dubinsObst := by
  rw [← dubinsTorusObst_image]
  exact dubinsProj_frontier_preimage_of_periodic dubinsObst_isDeckPeriodic

private lemma ii_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → ℝ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) (c : F) :
    IntervalIntegrable (fun t ↦ f t • c) volume a b := ⟨hf.1.smul_const c, hf.2.smul_const c⟩

private lemma dubinsTorusTrajCost_eq_trajCost (ψ : DubinsTorusSpace × E3 → ℝ)
    {x₀ y₀ : E3} {T : ℝ} {π : ℝ → E3} (hπ : IsUnconstrainedTraj dubinsF x₀ y₀ T π)
    {γ : ℝ → DubinsTorusSpace} (hγ : ∀ t ∈ Set.Icc 0 T, γ t = dubinsProj (π t)) :
    dubinsTorusTrajCost ψ T γ = trajCost (dubinsLiftPsi ψ) T π := by
  rcases hπ.nonneg.eq_or_lt with rfl | hTpos
  · rw [dubinsTorusTrajCost, trajCost_zero, intervalIntegral.integral_same]
  obtain ⟨v, hv, hrep, hae⟩ := hπ.sol
  have hcost_π := trajCost_eq_integral_vel hπ.nonneg hv hrep hae (ψ := dubinsLiftPsi ψ)
  rw [hcost_π, dubinsTorusTrajCost]
  have hae_d := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hπ.nonneg hv hrep
  have hae_bd : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), t ≠ 0 ∧ t ≠ T := by
    have h0 : volume ({0, T} : Set ℝ) = 0 := (Set.toFinite ({0, T} : Set ℝ)).measure_zero volume
    have h0' : volume.restrict (Set.Icc 0 T) ({0, T} : Set ℝ) = 0 :=
      le_zero_iff.mp ((Measure.restrict_apply_le _ _).trans h0.le)
    rw [ae_iff]
    refine measure_mono_null (fun t ht ↦ ?_) h0'
    by_cases ht0 : t = 0
    · left; exact ht0
    · right; by_contra hne; exact ht ⟨ht0, hne⟩
  refine intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp
    (ae_restrict_of_ae_restrict_of_subset
      (Set.uIoc_subset_uIcc.trans (Set.uIcc_of_le hπ.nonneg).subset) ?_))
  filter_upwards [hae_d, hae, hae_bd, ae_restrict_mem measurableSet_Icc] with t hds hvt hne htI
  have htIoo : t ∈ Set.Ioo 0 T := ⟨lt_of_le_of_ne htI.1 hne.1.symm, lt_of_le_of_ne htI.2 hne.2⟩
  have hγt := hγ t htI
  have hdt2 : HasDerivAt (fun s ↦ π s 2) (v t 2) t := (p3 2).hasFDerivAt.comp_hasDerivAt t hds
  have hnear : ∀ᶠ s in 𝓝 t, s ∈ Set.Ioo 0 T ∧ |π s 2 - π t 2| < Real.pi :=
    (isOpen_Ioo.eventually_mem htIoo).and
      (((hdt2.continuousAt.sub continuousAt_const).abs).eventually
        (gt_mem_nhds (by simp [Real.pi_pos])))
  have hderiv_eq : deriv (fun s ↦ ((γ s).2 - (γ t).2).toReal) t = v t 2 := by
    have hloc : HasDerivAt (fun s ↦ ((γ s).2 - (γ t).2).toReal) (v t 2) t := by
      refine (hdt2.sub_const (π t 2)).congr_of_eventuallyEq (hnear.mono fun s ⟨hsI, hs_lt⟩ ↦ ?_)
      have hγs := hγ s ⟨hsI.1.le, hsI.2.le⟩
      dsimp only
      rw [hγs, hγt, dubinsProj_def, dubinsProj_def]
      dsimp only
      rw [← Real.Angle.coe_sub]
      exact Real.Angle.toReal_coe_eq_self_iff.mpr ⟨(abs_lt.mp hs_lt).1, (abs_lt.mp hs_lt).2.le⟩
    exact hloc.deriv
  have hv_mem := mem_dubinsF_iff.mp hvt
  have hvel_eq : dubinsTorusVel γ t = v t := by
    rw [dubinsTorusVel, hderiv_eq, hγt, dubinsProj_def]
    ext i; fin_cases i
    · simp [hv_mem.1]
    · simp [hv_mem.2.1]
    · simp
  rw [hγt, hvel_eq, dubinsLiftPsi]

private lemma dubins_traj_push {x₀ y₀ : E3} {T : ℝ} {π : ℝ → E3}
    (hπ : IsAdmissibleTraj dubinsF dubinsObst x₀ y₀ T π) :
    IsDubinsTorusAdmissibleTraj (dubinsProj x₀) (dubinsProj y₀) T (dubinsProj ∘ π) := by
  obtain ⟨v, hv, hrep, hae⟩ := hπ.unconstrained.sol
  have hT := hπ.unconstrained.nonneg
  have hv_bd : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), v t 2 ∈ Set.Icc (-1 : ℝ) 1 :=
    hae.mono fun t ht ↦ (mem_dubinsF_iff.mp ht).2.2
  have hv_int2 : IntervalIntegrable (fun s ↦ v s 2) volume 0 T :=
    ⟨(p3 2).integrable_comp hv.1, (p3 2).integrable_comp hv.2⟩
  have hπ_uIcc : ContinuousOn π (Set.uIcc 0 T) := by
    rw [Set.uIcc_of_le hT]; exact hπ.unconstrained.continuousOn
  have hcos_int : IntervalIntegrable (fun s ↦ Real.Angle.cos (dubinsProj (π s)).2) volume 0 T :=
    ((Real.Angle.continuous_cos.comp
      (continuous_snd.comp dubinsProj_continuous)).comp_continuousOn hπ_uIcc).intervalIntegrable
  have hsin_int : IntervalIntegrable (fun s ↦ Real.Angle.sin (dubinsProj (π s)).2) volume 0 T :=
    ((Real.Angle.continuous_sin.comp
      (continuous_snd.comp dubinsProj_continuous)).comp_continuousOn hπ_uIcc).intervalIntegrable
  have hvec_int : IntervalIntegrable
      (fun s ↦ (!₂[Real.Angle.cos (dubinsProj (π s)).2,
        Real.Angle.sin (dubinsProj (π s)).2] : E2)) volume 0 T := by
    have hfun : (fun s ↦ (!₂[Real.Angle.cos (dubinsProj (π s)).2,
        Real.Angle.sin (dubinsProj (π s)).2] : E2)) =
        fun s ↦ Real.Angle.cos (dubinsProj (π s)).2 • (!₂[1, 0] : E2) +
          Real.Angle.sin (dubinsProj (π s)).2 • (!₂[0, 1] : E2) := by
      ext s i; fin_cases i <;> simp
    rw [hfun]
    exact (ii_smul hcos_int (!₂[1, 0] : E2)).add (ii_smul hsin_int (!₂[0, 1] : E2))
  refine ⟨⟨hT, by simp [hπ.unconstrained.start_eq], by simp [hπ.unconstrained.end_eq],
    fun s ↦ v s 2, hv_int2, hv_bd, fun t ht ↦ ?_, fun t ht ↦ ?_⟩, fun t ht ↦ ?_⟩
  · have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 T := by
      rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hT]; exact Set.Icc_subset_Icc_right ht.2
    have hsub_Icc : Set.uIcc 0 t ⊆ Set.Icc 0 T := by rwa [← Set.uIcc_of_le hT]
    have hrep_t := hrep t ht
    have hv0_ae : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
        v s 0 = Real.Angle.cos (dubinsProj (π s)).2 :=
      hae.mono fun s hs ↦ by rw [dubinsProj_def]; simp [(mem_dubinsF_iff.mp hs).1]
    have hv1_ae : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
        v s 1 = Real.Angle.sin (dubinsProj (π s)).2 :=
      hae.mono fun s hs ↦ by rw [dubinsProj_def]; simp [(mem_dubinsF_iff.mp hs).2.1]
    have h0_eq : ∫ s in (0 : ℝ)..t, v s 0 =
        ∫ s in (0 : ℝ)..t, Real.Angle.cos (dubinsProj (π s)).2 :=
      intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp
        (ae_restrict_of_ae_restrict_of_subset (Set.uIoc_subset_uIcc.trans hsub_Icc) hv0_ae))
    have h1_eq : ∫ s in (0 : ℝ)..t, v s 1 =
        ∫ s in (0 : ℝ)..t, Real.Angle.sin (dubinsProj (π s)).2 :=
      intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp
        (ae_restrict_of_ae_restrict_of_subset (Set.uIoc_subset_uIcc.trans hsub_Icc) hv1_ae))
    have hp0 := congrArg (p3 0) hrep_t
    have hp1 := congrArg (p3 1) hrep_t
    rw [map_add, ← (p3 0).intervalIntegral_comp_comm (hv.mono_set hsub)] at hp0
    rw [map_add, ← (p3 1).intervalIntegral_comp_comm (hv.mono_set hsub)] at hp1
    have hp0' : π t 0 = π 0 0 + ∫ s in (0 : ℝ)..t, v s 0 := by simpa [p3, PiLp.proj_apply] using hp0
    have hp1' : π t 1 = π 0 1 + ∫ s in (0 : ℝ)..t, v s 1 := by simpa [p3, PiLp.proj_apply] using hp1
    have hp2_0 : (∫ s in (0 : ℝ)..t, !₂[Real.Angle.cos (dubinsProj (π s)).2,
        Real.Angle.sin (dubinsProj (π s)).2] : E2) 0 =
        ∫ s in (0 : ℝ)..t, Real.Angle.cos (dubinsProj (π s)).2 := by
      simpa [p2, PiLp.proj_apply] using
        ((p2 0).intervalIntegral_comp_comm (hvec_int.mono_set hsub)).symm
    have hp2_1 : (∫ s in (0 : ℝ)..t, !₂[Real.Angle.cos (dubinsProj (π s)).2,
        Real.Angle.sin (dubinsProj (π s)).2] : E2) 1 =
        ∫ s in (0 : ℝ)..t, Real.Angle.sin (dubinsProj (π s)).2 := by
      simpa [p2, PiLp.proj_apply] using
        ((p2 1).intervalIntegral_comp_comm (hvec_int.mono_set hsub)).symm
    dsimp only [Function.comp_apply]; rw [dubinsProj_def, dubinsProj_def]
    ext i; fin_cases i <;> simp [hp0', hp1', hp2_0, hp2_1, h0_eq, h1_eq]
  · have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 T := by
      rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hT]; exact Set.Icc_subset_Icc_right ht.2
    have hp2 := congrArg (p3 2) (hrep t ht)
    rw [map_add, ← (p3 2).intervalIntegral_comp_comm (hv.mono_set hsub)] at hp2
    have hp2' : π t 2 = π 0 2 + ∫ s in (0 : ℝ)..t, v s 2 := by simpa [p3, PiLp.proj_apply] using hp2
    dsimp only [Function.comp_apply]; rw [dubinsProj_def, dubinsProj_def]
    simp [hp2', Real.Angle.coe_add]
  · have hmem := hπ.mem_closure t ht
    rw [freeSpace_dubinsObst, ← dubinsProj_closure_free_preimage] at hmem
    exact hmem

private lemma dubins_traj_lift {x₀ : E3} {q : DubinsTorusSpace} {T : ℝ}
    {γ : ℝ → DubinsTorusSpace} (hγ : IsDubinsTorusAdmissibleTraj (dubinsProj x₀) q T γ) :
    ∃ y₀ π, dubinsProj y₀ = q ∧ IsAdmissibleTraj dubinsF dubinsObst x₀ y₀ T π ∧
      ∀ t ∈ Set.Icc 0 T, γ t = dubinsProj (π t) := by
  obtain ⟨⟨hT, hγ0, hγT, u, hu_int, hu_bd, hγ1, hγ2⟩, hγ_adm⟩ := hγ
  let π : ℝ → E3 := fun t ↦ !₂[(γ t).1 0, (γ t).1 1, x₀ 2 + ∫ s in (0 : ℝ)..t, u s]
  have hπ0 : π 0 = x₀ := by
    ext i; fin_cases i
    · have h0 := congrArg (fun p : DubinsTorusSpace ↦ p.1 0) hγ0
      rw [dubinsProj_def] at h0; simpa [π] using h0
    · have h1 := congrArg (fun p : DubinsTorusSpace ↦ p.1 1) hγ0
      rw [dubinsProj_def] at h1; simpa [π] using h1
    · simp [π]
  have hproj_eq : ∀ t ∈ Set.Icc 0 T, γ t = dubinsProj (π t) := fun t ht ↦ by
    rw [dubinsProj_def]; apply Prod.ext
    · ext i; fin_cases i <;> simp [π]
    · rw [hγ2 t ht, hγ0, dubinsProj_def]; dsimp only
      simp [π, Real.Angle.coe_add]
  have hπ2_cont : ContinuousOn (fun t ↦ π t 2) (Set.uIcc 0 T) := by
    rw [Set.uIcc_of_le hT]
    have hprim : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, u s) (Set.Icc 0 T) := by
      simpa [Set.uIcc_of_le hT] using
        intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := T) (by
          rw [Set.uIcc_of_le hT]
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hu_int)
    exact continuousOn_const.add hprim
  have hcos_int : IntervalIntegrable (fun s ↦ Real.cos (π s 2)) volume 0 T :=
    (Real.continuous_cos.comp_continuousOn hπ2_cont).intervalIntegrable
  have hsin_int : IntervalIntegrable (fun s ↦ Real.sin (π s 2)) volume 0 T :=
    (Real.continuous_sin.comp_continuousOn hπ2_cont).intervalIntegrable
  let v : ℝ → E3 := fun s ↦ !₂[Real.cos (π s 2), Real.sin (π s 2), u s]
  have hv_int : IntervalIntegrable v volume 0 T := by
    have hfun : v = fun s ↦ Real.cos (π s 2) • (!₂[1, 0, 0] : E3) +
        Real.sin (π s 2) • (!₂[0, 1, 0] : E3) + u s • (!₂[0, 0, 1] : E3) := by
      ext s i; fin_cases i <;> simp [v]
    rw [hfun]
    exact ((ii_smul hcos_int _).add (ii_smul hsin_int _)).add (ii_smul hu_int _)
  have hrep : ∀ t ∈ Set.Icc 0 T, π t = π 0 + ∫ s in (0 : ℝ)..t, v s := fun t ht ↦ by
    have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 T := by
      rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hT]; exact Set.Icc_subset_Icc_right ht.2
    have hsub_Icc : Set.uIcc 0 t ⊆ Set.Icc 0 T := by rwa [← Set.uIcc_of_le hT]
    have hcos_t : ∫ s in (0 : ℝ)..t, Real.Angle.cos (γ s).2 =
        ∫ s in (0 : ℝ)..t, Real.cos (π s 2) :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ by
        have hsI : s ∈ Set.Icc 0 T := (Set.uIoc_subset_uIcc.trans hsub_Icc) hs
        rw [hproj_eq s hsI, dubinsProj_def]; simp)
    have hsin_t : ∫ s in (0 : ℝ)..t, Real.Angle.sin (γ s).2 =
        ∫ s in (0 : ℝ)..t, Real.sin (π s 2) :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ by
        have hsI : s ∈ Set.Icc 0 T := (Set.uIoc_subset_uIcc.trans hsub_Icc) hs
        rw [hproj_eq s hsI, dubinsProj_def]; simp)
    have hvec_t : IntervalIntegrable (fun s ↦ (!₂[Real.Angle.cos (γ s).2,
        Real.Angle.sin (γ s).2] : E2)) volume 0 t := by
      have h1 : (fun s ↦ (!₂[Real.Angle.cos (γ s).2, Real.Angle.sin (γ s).2] : E2)) =
          fun s ↦ Real.Angle.cos (γ s).2 • (!₂[1, 0] : E2) +
            Real.Angle.sin (γ s).2 • (!₂[0, 1] : E2) := by
        ext s i; fin_cases i <;> simp
      rw [h1]
      have hc' : IntervalIntegrable (fun s ↦ Real.Angle.cos (γ s).2) volume 0 t :=
        (intervalIntegrable_congr fun s hs ↦ by
          rw [hproj_eq s ((Set.uIoc_subset_uIcc.trans hsub_Icc) hs), dubinsProj_def]; rfl).mp
          (hcos_int.mono_set hsub)
      have hs' : IntervalIntegrable (fun s ↦ Real.Angle.sin (γ s).2) volume 0 t :=
        (intervalIntegrable_congr fun s hs ↦ by
          rw [hproj_eq s ((Set.uIoc_subset_uIcc.trans hsub_Icc) hs), dubinsProj_def]; rfl).mp
          (hsin_int.mono_set hsub)
      exact (ii_smul hc' _).add (ii_smul hs' _)
    have hγ1_t := hγ1 t ht
    have hg0 : (γ t).1 0 = (γ 0).1 0 + ∫ s in (0 : ℝ)..t, Real.cos (π s 2) := by
      have h0 := congrArg (p2 0) hγ1_t
      rw [map_add, ← (p2 0).intervalIntegral_comp_comm hvec_t] at h0
      simpa [p2, PiLp.proj_apply, hcos_t] using h0
    have hg1 : (γ t).1 1 = (γ 0).1 1 + ∫ s in (0 : ℝ)..t, Real.sin (π s 2) := by
      have h1 := congrArg (p2 1) hγ1_t
      rw [map_add, ← (p2 1).intervalIntegral_comp_comm hvec_t] at h1
      simpa [p2, PiLp.proj_apply, hsin_t] using h1
    have hv0 := (p3 0).intervalIntegral_comp_comm (hv_int.mono_set hsub)
    have hv1 := (p3 1).intervalIntegral_comp_comm (hv_int.mono_set hsub)
    have hv2 := (p3 2).intervalIntegral_comp_comm (hv_int.mono_set hsub)
    simp only [p3, PiLp.proj_apply] at hv0 hv1 hv2
    have hvi0 : (∫ s in (0 : ℝ)..t, v s).ofLp 0 = ∫ s in (0 : ℝ)..t, Real.cos (π s 2) := by
      rw [← hv0]; rfl
    have hvi1 : (∫ s in (0 : ℝ)..t, v s).ofLp 1 = ∫ s in (0 : ℝ)..t, Real.sin (π s 2) := by
      rw [← hv1]; rfl
    have hvi2 : (∫ s in (0 : ℝ)..t, v s).ofLp 2 = ∫ s in (0 : ℝ)..t, u s := by
      rw [← hv2]; rfl
    have hγ0_0 : (γ 0).1 0 = x₀ 0 := by
      have h0 := congrArg (fun p : DubinsTorusSpace ↦ p.1 0) hγ0
      rw [dubinsProj_def] at h0; simpa using h0
    have hγ0_1 : (γ 0).1 1 = x₀ 1 := by
      have h1 := congrArg (fun p : DubinsTorusSpace ↦ p.1 1) hγ0
      rw [dubinsProj_def] at h1; simpa using h1
    ext i; fin_cases i
    · simpa [π, hπ0, hγ0_0, hvi0] using hg0
    · simpa [π, hπ0, hγ0_1, hvi1] using hg1
    · simp [π, hπ0, hvi2]
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), v t ∈ dubinsF (π t) :=
    hu_bd.mono fun t ht ↦ mem_dubinsF_iff.mpr ⟨rfl, rfl, ht⟩
  refine ⟨π T, π, (hproj_eq T ⟨hT, le_rfl⟩).symm.trans hγT,
    IsAdmissibleTraj.mk (IsUnconstrainedTraj.mk hT hπ0 rfl ⟨v, hv_int, hrep, hae⟩)
      fun t ht ↦ ?_, hproj_eq⟩
  rw [freeSpace_dubinsObst, ← dubinsProj_closure_free_preimage, Set.mem_preimage, ← hproj_eq t ht]
  exact hγ_adm t ht

/-- Exact clearance equality between the quotient manifold `ℝ² × ℝ/2πℤ` and its universal cover
`ℝ² × ℝ`. -/
theorem dubinsTorusClearance_eq (ψ : DubinsTorusSpace × EuclideanSpace ℝ (Fin 3) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) :
    dubinsTorusClearance ψ (dubinsProj x₀) =
      clearance dubinsF dubinsObst (dubinsLiftPsi ψ) x₀ := by
  rw [dubinsTorusClearance, clearance_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun y ↦ ?_
    have hy_tor : dubinsProj y.1 ∈ dubinsTorusObst :=
      (Set.ext_iff.mp dubinsTorusObst_preimage y.1).mpr y.2
    refine (iInf_le _ ⟨dubinsProj y.1, hy_tor⟩).trans ?_
    rw [dubinsTorusCostDist, costDist_def]
    refine le_sInf ?_
    rintro r ⟨T, π, hπ, rfl⟩
    have hpush := dubins_traj_push hπ
    have hcost := dubinsTorusTrajCost_eq_trajCost ψ hπ.unconstrained fun _ _ ↦ rfl
    exact sInf_le ⟨T, dubinsProj ∘ π, hpush, congrArg ENNReal.ofReal hcost.symm⟩
  · refine le_iInf fun q ↦ ?_
    rw [dubinsTorusCostDist]
    refine le_sInf ?_
    rintro r ⟨T, γ, hγ, rfl⟩
    obtain ⟨y₀, π, hy₀, hπ, hproj⟩ := dubins_traj_lift hγ
    have hy₀_obst : y₀ ∈ dubinsObst := by
      rw [← dubinsTorusObst_preimage, Set.mem_preimage, hy₀]; exact q.2
    have hcost := dubinsTorusTrajCost_eq_trajCost ψ hπ.unconstrained hproj
    refine (iInf_le _ ⟨y₀, hy₀_obst⟩).trans ?_
    rw [costDist_def]
    exact sInf_le ⟨T, π, hπ, congrArg ENNReal.ofReal hcost⟩

private lemma dubinsLift_clearance_deck_periodic (ψ : DubinsTorusSpace × E3 → ℝ)
    (x : E3) (k : ℤ) :
    clearance dubinsF dubinsObst (dubinsLiftPsi ψ) (x + !₂[0, 0, (k : ℝ) * (2 * Real.pi)]) =
      clearance dubinsF dubinsObst (dubinsLiftPsi ψ) x := by
  rw [← dubinsTorusClearance_eq, ← dubinsTorusClearance_eq]
  have hproj : dubinsProj (x + !₂[0, 0, (k : ℝ) * (2 * Real.pi)]) = dubinsProj x := by
    refine (dubinsProj_eq_iff.mpr ⟨by simp, by simp, k, ?_⟩).symm
    rw [PiLp.add_apply]; simp [Fin.isValue]
  rw [hproj]

private lemma dubinsTorusWaveSet_preimage (ψ : DubinsTorusSpace × E3 → ℝ) (ρ : ℝ) :
    dubinsProj ⁻¹' dubinsTorusWaveSet ψ ρ = waveSet dubinsF dubinsObst (dubinsLiftPsi ψ) ρ := by
  ext x
  have hfree : dubinsProj x ∈ dubinsTorusFree ↔ x ∈ dubinsFree :=
    Set.ext_iff.mp dubinsTorusFree_preimage x
  rw [Set.mem_preimage, dubinsTorusWaveSet, Set.mem_sep_iff, mem_waveSet_iff,
    freeSpace_dubinsObst, hfree, dubinsTorusClearance_eq]

private lemma dubinsTorusWaveSet_frontier_preimage (ψ : DubinsTorusSpace × E3 → ℝ) (ρ : ℝ) :
    dubinsProj ⁻¹' frontier (dubinsTorusWaveSet ψ ρ) =
      frontier (waveSet dubinsF dubinsObst (dubinsLiftPsi ψ) ρ) := by
  have hper : IsDeckPeriodic (waveSet dubinsF dubinsObst (dubinsLiftPsi ψ) ρ) := fun x k ↦ by
    simp only [mem_waveSet_iff, dubinsLift_clearance_deck_periodic, freeSpace_dubinsObst]
    exact and_congr_left fun _ ↦ dubinsFree_isDeckPeriodic x k
  have him : dubinsProj '' waveSet dubinsF dubinsObst (dubinsLiftPsi ψ) ρ =
      dubinsTorusWaveSet ψ ρ := by
    rw [← dubinsTorusWaveSet_preimage]
    exact Set.image_preimage_eq _ dubinsProj_surjective
  rw [← him]
  exact dubinsProj_frontier_preimage_of_periodic hper

private lemma dubinsTorusRhoMin_eq (ψ : DubinsTorusSpace × E3 → ℝ) (x : E3) :
    dubinsTorusRhoMin ψ (dubinsProj x) = rhoMin dubinsF dubinsObst (dubinsLiftPsi ψ) x := by
  simp only [dubinsTorusRhoMin, rhoMin_def, dubinsTorusClearance_eq,
    ← dubinsTorusWaveSet_frontier_preimage, Set.mem_preimage]

private lemma dubinsTorusRhoMax_eq (ψ : DubinsTorusSpace × E3 → ℝ) (x : E3) :
    dubinsTorusRhoMax ψ (dubinsProj x) = rhoMax dubinsF dubinsObst (dubinsLiftPsi ψ) x := by
  simp only [dubinsTorusRhoMax, rhoMax_def, dubinsTorusClearance_eq,
    ← dubinsTorusWaveSet_frontier_preimage, Set.mem_preimage]

private lemma dubinsTorusWaveEnvelope_preimage (ψ : DubinsTorusSpace × E3 → ℝ) :
    dubinsProj ⁻¹' dubinsTorusWaveEnvelope ψ =
      waveEnvelope dubinsF dubinsObst (dubinsLiftPsi ψ) := by
  ext x
  have hfree : dubinsProj x ∈ dubinsTorusFree ↔ x ∈ dubinsFree :=
    Set.ext_iff.mp dubinsTorusFree_preimage x
  rw [Set.mem_preimage, dubinsTorusWaveEnvelope, Set.mem_sep_iff, mem_waveEnvelope_iff,
    freeSpace_dubinsObst, hfree, dubinsTorusRhoMin_eq, dubinsTorusRhoMax_eq]

/-- Exact equivalence between envelope generators on the quotient manifold `ℝ² × ℝ/2πℤ` and
on the universal cover `ℝ² × ℝ`. -/
theorem dubinsTorusIsEnvelopeGenerator_iff
    (ψ : DubinsTorusSpace × EuclideanSpace ℝ (Fin 3) → ℝ) (y₀ : EuclideanSpace ℝ (Fin 3)) :
    DubinsTorusIsEnvelopeGenerator ψ (dubinsProj y₀) ↔
      IsEnvelopeGenerator dubinsF dubinsObst (dubinsLiftPsi ψ) y₀ := by
  rw [isEnvelopeGenerator_iff]
  constructor
  · rintro ⟨hy₀, p_seq, hp_env, hp_lim, hrho_lim⟩
    have hy₀' : y₀ ∈ frontier dubinsObst := by
      rw [← dubinsProj_frontier_obst_preimage]; exact hy₀
    let x_seq : ℕ → E3 := fun n ↦
      !₂[(p_seq n).1 0, (p_seq n).1 1, y₀ 2 + ((p_seq n).2 - (y₀ 2 : Real.Angle)).toReal]
    have hx_proj : ∀ n, dubinsProj (x_seq n) = p_seq n := fun n ↦ by
      rw [dubinsProj_def]; apply Prod.ext
      · ext i; fin_cases i <;> simp [x_seq]
      · simp [x_seq]
    have hx_lim : Tendsto x_seq atTop (𝓝 y₀) := by
      have h1 : Tendsto (fun n ↦ (p_seq n).1) atTop (𝓝 (!₂[y₀ 0, y₀ 1] : E2)) := by
        have h := (continuous_fst.tendsto (dubinsProj y₀)).comp hp_lim
        rwa [dubinsProj_def] at h
      have h2 : Tendsto (fun n ↦ (p_seq n).2 - (y₀ 2 : Real.Angle)) atTop (𝓝 0) := by
        have hlim2 : Tendsto (fun n ↦ (p_seq n).2) atTop (𝓝 (y₀ 2 : Real.Angle)) := by
          have := (continuous_snd.tendsto (dubinsProj y₀)).comp hp_lim
          rwa [dubinsProj_def] at this
        simpa [sub_self] using hlim2.sub (tendsto_const_nhds (x := (y₀ 2 : Real.Angle)))
      have h2_real : Tendsto (fun n ↦ ((p_seq n).2 - (y₀ 2 : Real.Angle)).toReal) atTop (𝓝 0) := by
        rw [tendsto_iff_norm_sub_tendsto_zero] at h2 ⊢
        refine h2.congr fun n ↦ ?_
        simp only [sub_zero, Real.norm_eq_abs]
        have hp_pos : (0 : ℝ) < 2 * Real.pi := by positivity
        have hle : |((p_seq n).2 - (y₀ 2 : Real.Angle)).toReal| ≤ |2 * Real.pi| / 2 := by
          rw [abs_of_pos hp_pos, mul_div_cancel_left₀ _ two_ne_zero]
          exact Real.Angle.abs_toReal_le_pi _
        have hnorm : ‖(((p_seq n).2 - (y₀ 2 : Real.Angle)).toReal : Real.Angle)‖ =
            |((p_seq n).2 - (y₀ 2 : Real.Angle)).toReal| :=
          (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) hp_pos.ne').mpr hle
        rw [Real.Angle.coe_toReal] at hnorm
        exact hnorm
      have hvec : Tendsto (fun n ↦ dubinsSplit.symm ((p_seq n).1,
          y₀ 2 + ((p_seq n).2 - (y₀ 2 : Real.Angle)).toReal)) atTop
          (𝓝 (dubinsSplit.symm (!₂[y₀ 0, y₀ 1], y₀ 2 + 0))) :=
        (dubinsSplit.symm.continuous.tendsto (!₂[y₀ 0, y₀ 1], y₀ 2 + 0)).comp
          (h1.prodMk_nhds ((tendsto_const_nhds (x := y₀ 2)).add h2_real))
      have heq_y0 : dubinsSplit.symm (!₂[y₀ 0, y₀ 1], y₀ 2 + 0) = y₀ := by
        rw [dubinsSplit_symm_apply]; ext i; fin_cases i <;> simp
      rw [heq_y0] at hvec
      exact hvec.congr fun n ↦ by
        exact dubinsSplit_symm_apply _
    refine ⟨hy₀', x_seq, fun n ↦ ?_, hx_lim, ?_⟩
    · have hmem : x_seq n ∈ dubinsProj ⁻¹' dubinsTorusWaveEnvelope ψ := by
        rw [Set.mem_preimage, hx_proj n]; exact hp_env n
      rwa [dubinsTorusWaveEnvelope_preimage ψ] at hmem
    · exact hrho_lim.congr fun n ↦ by rw [← dubinsTorusRhoMin_eq, hx_proj]
  · rintro ⟨hy₀, x_seq, hx_env, hx_lim, hrho_lim⟩
    refine ⟨?_, dubinsProj ∘ x_seq, fun n ↦ ?_,
      (dubinsProj_continuous.tendsto y₀).comp hx_lim, ?_⟩
    · rw [← dubinsProj_frontier_obst_preimage] at hy₀; exact hy₀
    · have hmem := hx_env n
      rw [← dubinsTorusWaveEnvelope_preimage ψ] at hmem
      exact hmem
    · exact hrho_lim.congr fun n ↦ (dubinsTorusRhoMin_eq ψ (x_seq n)).symm

/-- **Quadrant I (`θ.toReal ∈ (0, π/2)`)** on `ℝ² × ℝ/2πℤ`: `(!₂[0, 0], θ)` is never an envelope
generator for any continuous positive running cost (`Ex 5.14(b)`, L1548–1555). -/
theorem dubinsTorus_not_isEnvelopeGenerator_of_Ioo_pos
    {ψ : DubinsTorusSpace × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hψ : HasDubinsTorusPosRunningCost ψ) {θ : Real.Angle}
    (hθ : θ.toReal ∈ Set.Ioo 0 (Real.pi / 2)) :
    ¬ DubinsTorusIsEnvelopeGenerator ψ (!₂[0, 0], θ) := by
  have hproj : dubinsProj (!₂[0, 0, θ.toReal]) = (!₂[0, 0], θ) := by
    rw [dubinsProj_def]; apply Prod.ext <;> simp
  rw [← hproj, dubinsTorusIsEnvelopeGenerator_iff]
  exact dubins_not_isEnvelopeGenerator_of_Ioo_pos (dubinsLiftPsi_hasPos hψ) hθ

/-- **Quadrant III (`θ.toReal ∈ (-π, -π/2)`)** on `ℝ² × ℝ/2πℤ`: `(!₂[0, 0], θ)` is never an
envelope generator for any continuous positive running cost (`Ex 5.14(b)`, L1556–1562). -/
theorem dubinsTorus_not_isEnvelopeGenerator_of_Ioo_neg
    {ψ : DubinsTorusSpace × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hψ : HasDubinsTorusPosRunningCost ψ) {θ : Real.Angle}
    (hθ : θ.toReal ∈ Set.Ioo (-Real.pi) (-Real.pi / 2)) :
    ¬ DubinsTorusIsEnvelopeGenerator ψ (!₂[0, 0], θ) := by
  have hproj : dubinsProj (!₂[0, 0, θ.toReal]) = (!₂[0, 0], θ) := by
    rw [dubinsProj_def]; apply Prod.ext <;> simp
  rw [← hproj, dubinsTorusIsEnvelopeGenerator_iff]
  exact dubins_not_isEnvelopeGenerator_of_Ioo_neg (dubinsLiftPsi_hasPos hψ) hθ

/-- Full quotient-manifold characterization of Dubins' car envelope generators at
`(!₂[0, 0], θ)` for every `θ : Real.Angle` on `ℝ² × ℝ/2πℤ` (`Ex 5.14(b)`, L1544–1626). -/
theorem dubinsTorus_isEnvelopeGenerator_iff
    {ψ : DubinsTorusSpace × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hψ : HasDubinsTorusConvexVelRunningCost ψ) (θ : Real.Angle) :
    DubinsTorusIsEnvelopeGenerator ψ (!₂[0, 0], θ) ↔
      θ.toReal ∈ Set.Icc (-Real.pi / 2) 0 ∪ Set.Icc (Real.pi / 2) Real.pi := by
  have hproj : dubinsProj (!₂[0, 0, θ.toReal]) = (!₂[0, 0], θ) := by
    rw [dubinsProj_def]; apply Prod.ext <;> simp
  rw [← hproj, dubinsTorusIsEnvelopeGenerator_iff]
  exact dubins_isEnvelopeGenerator_iff (dubinsLiftPsi_hasConvexVel hψ) (Real.Angle.toReal_mem_Ioc θ)

end TorusCorrespondence

end Papers.arxiv_2208_07488
