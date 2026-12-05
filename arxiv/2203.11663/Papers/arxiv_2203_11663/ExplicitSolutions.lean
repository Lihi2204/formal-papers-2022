module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serena Dipierro, Aram Karakhanyan, Enrico
   Valdinoci, "Classification of global solutions of a free boundary problem in the plane",
   arXiv:2203.11663, https://arxiv.org/abs/2203.11663, DOI: https://doi.org/10.4171/ifb/494.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2203_11663.PolarLaplacian
public import Papers.arxiv_2203_11663.BoundaryRegularity

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Connected.Basic
import TauCeti.Analysis.Holder.JetBounds
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Topology.MetricSpace.Holder

/-!
# Explicit Homogeneous Solutions and Resonance Cones

This module formalizes the cones `\mathcal{C}_c`, angular openings `T_c`, and explicit homogeneous
solutions `[i]`–`[iv]` from Theorem 1.1 of Serena Dipierro, Aram
Karakhanyan, and Enrico Valdinoci, *Classification of global solutions of a free boundary problem in
the plane* (`arXiv:2203.11663`).

## Main declarations

In `namespace Papers.arxiv_2203_11663`:
* Cones & openings: `coneOpening`, `coneC`, `mem_coneC_iff`, `eq_zero_on_frontier_coneC`,
  `two_mul_tStar_one_half_eq_coneOpening`.
* Solutions `[i]`–`[iv]`: `solRadialConst`, `solRadial`, `solHalfPlane`, `solTwoHalfPlane`,
  `solCone`.
-/

public section

namespace Papers.arxiv_2203_11663

open Filter InnerProductSpace Laplacian MeasureTheory Set Metric
open scoped NNReal Topology ContDiff

/-! ### Cones `\mathcal{C}_c` and Openings `T_c` -/

/-- Angular opening `T_c` of the resonance cone `\mathcal{C}_c` for `a = 1 / 2`
(Eq. ): `2π - 2 arctan(1/c)` for `c > 0`, and `-2 arctan(1/c)` for `c < 0`. -/
noncomputable def coneOpening (c : ℝ) : ℝ :=
  if 0 < c then 2 * Real.pi - 2 * Real.arctan (1 / c) else -2 * Real.arctan (1 / c)

/-- Definitional unfolding of `coneOpening`. -/
theorem coneOpening_def (c : ℝ) :
    coneOpening c =
      if 0 < c then 2 * Real.pi - 2 * Real.arctan (1 / c) else -2 * Real.arctan (1 / c) := by
  rfl

/-- Evaluation of `coneOpening c` for `c > 0`. -/
@[simp] theorem coneOpening_pos {c : ℝ} (hc : 0 < c) :
    coneOpening c = 2 * Real.pi - 2 * Real.arctan (1 / c) := by
  rw [coneOpening_def, ite_eq_left_iff]; exact fun h ↦ (h hc).elim

/-- Evaluation of `coneOpening c` for `c < 0`. -/
@[simp] theorem coneOpening_neg {c : ℝ} (hc : c < 0) :
    coneOpening c = -2 * Real.arctan (1 / c) := by
  rw [coneOpening_def, ite_eq_right_iff]; exact fun h ↦ (hc.not_gt h).elim

/-- For `c > 0`, the cone opening satisfies `T_c ∈ (π, 2π)`. -/
theorem coneOpening_mem_Ioo_pi_two_pi {c : ℝ} (hc : 0 < c) :
    coneOpening c ∈ Ioo Real.pi (2 * Real.pi) := by
  rw [coneOpening_pos hc]
  have h1 : 0 < Real.arctan (1 / c) := Real.arctan_pos.mpr (one_div_pos.mpr hc)
  have h2 : Real.arctan (1 / c) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  exact ⟨by linarith, by linarith⟩

/-- For `c < 0`, the cone opening satisfies `T_c ∈ (0, π)`. -/
theorem coneOpening_mem_Ioo_zero_pi {c : ℝ} (hc : c < 0) :
    coneOpening c ∈ Ioo 0 Real.pi := by
  rw [coneOpening_neg hc]
  have h1 : -(Real.pi / 2) < Real.arctan (1 / c) := Real.neg_pi_div_two_lt_arctan _
  have h2 : Real.arctan (1 / c) < 0 := Real.arctan_lt_zero.mpr (one_div_neg.mpr hc)
  exact ⟨by linarith, by linarith⟩

/-- For any `c ≠ 0`, `0 < coneOpening c`. -/
theorem coneOpening_gt_zero {c : ℝ} (hc : c ≠ 0) : 0 < coneOpening c := by
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · exact (coneOpening_mem_Ioo_zero_pi hneg).1
  · exact Real.pi_pos.trans (coneOpening_mem_Ioo_pi_two_pi hpos).1

/-- For any `c ≠ 0`, `coneOpening c < 2 * π`. -/
theorem coneOpening_lt_two_pi {c : ℝ} (hc : c ≠ 0) : coneOpening c < 2 * Real.pi := by
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · exact (coneOpening_mem_Ioo_zero_pi hneg).2.trans (by linarith [Real.pi_pos])
  · exact (coneOpening_mem_Ioo_pi_two_pi hpos).2

/-- Relation `2 * tStar (1 / 2) (2 * c) = coneOpening c` for `c ≠ 0`. -/
theorem two_mul_tStar_one_half_eq_coneOpening {c : ℝ} (hc : c ≠ 0) :
    2 * tStar (1 / 2) (2 * c) = coneOpening c := by
  rw [tStar_one_half, show 2 * c / 2 = c by ring]
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · rw [coneOpening_neg hneg]
    have hinv := Real.arctan_inv_of_neg hneg
    rw [inv_eq_one_div] at hinv; linarith
  · rw [coneOpening_pos hpos]
    have hinv := Real.arctan_inv_of_pos hpos
    rw [inv_eq_one_div] at hinv; linarith

/-- Resonance cone `\mathcal{C}_c = {(r cos θ, r sin θ) : r > 0, θ ∈ (0, T_c)}`
(Eq. ). -/
noncomputable def coneC (c : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  polarSector 0 (coneOpening c)

/-- Definitional unfolding of `coneC`. -/
theorem coneC_def (c : ℝ) : coneC c = polarSector 0 (coneOpening c) := by rfl

/-- Membership characterization of `coneC` in terms of `polarSector`. -/
theorem mem_coneC_iff_polarSector {c : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ coneC c ↔ x ∈ polarSector 0 (coneOpening c) := Iff.rfl

/-- `coneC c` is an open subset of `ℝ²`. -/
theorem isOpen_coneC (c : ℝ) : IsOpen (coneC c) := isOpen_polarSector 0 (coneOpening c)

/-- For `c ≠ 0`, `coneC c` is connected. -/
theorem isConnected_coneC {c : ℝ} (hc : c ≠ 0) : IsConnected (coneC c) :=
  isConnected_polarSector (coneOpening_gt_zero hc)

private lemma exists_polarPoint_Ico (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ θ ∈ Ico 0 (2 * Real.pi), polarPoint ‖x‖ θ = x := by
  obtain ⟨θ₀, hθ₀⟩ := exists_polarPoint x
  let k : ℤ := Int.floor (θ₀ / (2 * Real.pi))
  have h2pi : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
  refine ⟨θ₀ - k * (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
  · linarith [(le_div_iff₀ h2pi).mp (Int.floor_le (θ₀ / (2 * Real.pi)))]
  · linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (θ₀ / (2 * Real.pi)))]
  · rw [← hθ₀]; refine vec2_ext ?_ ?_ <;>
      simp [polarPoint_apply_zero, polarPoint_apply_one,
        Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]

private lemma sin_add_c_one_sub_cos_eq (c θ : ℝ) :
    Real.sin θ + c * (1 - Real.cos θ) =
      2 * Real.sin (θ / 2) * (Real.cos (θ / 2) + c * Real.sin (θ / 2)) := by
  have hs : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    simpa [show 2 * (θ / 2) = θ by ring] using Real.sin_two_mul (θ / 2)
  have hc : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    simpa [show 2 * (θ / 2) = θ by ring] using
      (by linarith [Real.cos_two_mul' (θ / 2), Real.sin_sq_add_cos_sq (θ / 2)] :
        1 - Real.cos (2 * (θ / 2)) = 2 * Real.sin (θ / 2) ^ 2)
  rw [hs, hc]; ring

private lemma sin_add_c_one_sub_cos_pos_iff {c θ : ℝ} (hc : c ≠ 0)
    (hθ : θ ∈ Ioo 0 (2 * Real.pi)) :
    0 < Real.sin θ + c * (1 - Real.cos θ) ↔ θ ∈ Ioo 0 (coneOpening c) := by
  have hsin_pos : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1])
    (by linarith [hθ.2])
  let α : ℝ := Real.arctan c
  have hcosα : 0 < Real.cos α := Real.cos_arctan_pos c
  have htanα : c * Real.cos α = Real.sin α := by
    rw [Real.cos_arctan, Real.sin_arctan]; ring
  have hprod : (Real.cos (θ / 2) + c * Real.sin (θ / 2)) * Real.cos α =
      Real.cos (θ / 2 - α) := by
    rw [Real.cos_sub]; linear_combination Real.sin (θ / 2) * htanα
  have hT : coneOpening c / 2 = Real.pi / 2 + α := by
    rw [← two_mul_tStar_one_half_eq_coneOpening hc, tStar_one_half, show 2 * c / 2 = c by ring]
    dsimp [α]; ring
  have h1 : -(Real.pi / 2) < θ / 2 - α := by linarith [hθ.1, Real.arctan_lt_pi_div_two c]
  have h2 : θ / 2 - α < 3 * Real.pi / 2 := by
    linarith [hθ.2, Real.neg_pi_div_two_lt_arctan c]
  have hcos_iff : 0 < Real.cos (θ / 2 - α) ↔ θ < coneOpening c := by
    constructor
    · intro hcp
      by_contra! hge
      have hlo : Real.pi / 2 ≤ θ / 2 - α := by linarith [hT]
      rcases le_or_gt (θ / 2 - α) Real.pi with hle_pi | hgt_pi
      · have hnonpos : Real.cos (θ / 2 - α) ≤ 0 := by
          simpa [Real.cos_pi_div_two] using
            Real.strictAntiOn_cos.antitoneOn ⟨by positivity [Real.pi_pos], by linarith⟩
              ⟨by linarith [Real.pi_pos], hle_pi⟩ hlo
        linarith
      · have hsin_cos : Real.cos (θ / 2 - α) = -Real.cos (θ / 2 - α - Real.pi) := by
          simp
        have hnonneg : 0 ≤ Real.cos (θ / 2 - α - Real.pi) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
        linarith
    · intro hlt
      exact Real.cos_pos_of_mem_Ioo ⟨h1, by linarith [hT]⟩
  rw [sin_add_c_one_sub_cos_eq]
  constructor
  · intro hp
    have hp1 : 0 < Real.cos (θ / 2) + c * Real.sin (θ / 2) :=
      pos_of_mul_pos_right hp (by positivity)
    have hp2 : 0 < Real.cos (θ / 2 - α) := by rw [← hprod]; exact mul_pos hp1 hcosα
    exact ⟨hθ.1, hcos_iff.mp hp2⟩
  · intro ⟨_, hlt⟩
    have hp2 : 0 < Real.cos (θ / 2 - α) := hcos_iff.mpr hlt
    have hp1 : 0 < Real.cos (θ / 2) + c * Real.sin (θ / 2) := by
      have : 0 < (Real.cos (θ / 2) + c * Real.sin (θ / 2)) * Real.cos α := by rwa [hprod]
      exact pos_of_mul_pos_left this hcosα.le
    exact mul_pos (by positivity) hp1

/-- Cartesian inequality characterization of `coneC c` for `c ≠ 0`:
`x ∈ coneC c ↔ 0 < x 1 - c * x 0 + c * ‖x‖`. -/
theorem mem_coneC_iff {c : ℝ} (hc : c ≠ 0) {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ coneC c ↔ 0 < x 1 - c * x 0 + c * ‖x‖ := by
  rw [mem_coneC_iff_polarSector, mem_polarSector]
  constructor
  · rintro ⟨r, hr, θ, hθ, rfl⟩
    have hθ2 : θ ∈ Ioo 0 (2 * Real.pi) := ⟨hθ.1, hθ.2.trans (coneOpening_lt_two_pi hc)⟩
    have hpos : 0 < Real.sin θ + c * (1 - Real.cos θ) :=
      (sin_add_c_one_sub_cos_pos_iff hc hθ2).mpr hθ
    rw [polarPoint_apply_one, polarPoint_apply_zero, norm_polarPoint hr.le]
    nlinarith
  · intro hp
    have hx_ne : x ≠ 0 := by
      rintro rfl; simp at hp
    have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    obtain ⟨θ, hθ_mem, hθ_eq⟩ := exists_polarPoint_Ico x
    have hp' : 0 < Real.sin θ + c * (1 - Real.cos θ) := by
      rw [← hθ_eq, polarPoint_apply_one, polarPoint_apply_zero, norm_polarPoint hr_pos.le] at hp
      have : 0 < ‖x‖ * (Real.sin θ + c * (1 - Real.cos θ)) := by linarith
      exact pos_of_mul_pos_right this hr_pos.le
    have hθ_ne : θ ≠ 0 := by
      rintro rfl; simp at hp'
    have hθ_ioo : θ ∈ Ioo 0 (2 * Real.pi) := ⟨lt_of_le_of_ne hθ_mem.1 hθ_ne.symm, hθ_mem.2⟩
    exact ⟨‖x‖, hr_pos, θ, (sin_add_c_one_sub_cos_pos_iff hc hθ_ioo).mp hp', hθ_eq.symm⟩

/-- On the boundary `frontier (coneC c)` (`c ≠ 0`), `x 1 - c * x 0 + c * ‖x‖ = 0`. -/
theorem eq_zero_on_frontier_coneC {c : ℝ} (hc : c ≠ 0) :
    ∀ x ∈ frontier (coneC c), x 1 - c * x 0 + c * ‖x‖ = 0 := by
  intro x hx
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ y 1 - c * y 0 + c * ‖y‖
  have hf_cont : Continuous f :=
    ((EuclideanSpace.proj (1 : Fin 2)).continuous.sub
      ((EuclideanSpace.proj (0 : Fin 2)).continuous.const_mul c)).add
      (continuous_norm.const_mul c)
  have hcl_sub : closure (coneC c) ⊆ {y | 0 ≤ f y} :=
    closure_minimal (fun y hy ↦ ((mem_coneC_iff hc).mp hy).le)
      (isClosed_Ici.preimage hf_cont)
  have hle : 0 ≤ f x := hcl_sub hx.1
  have hnot : ¬ (0 < f x) := by
    intro hlt
    have hx2 := hx.2
    rw [(isOpen_coneC c).interior_eq] at hx2
    exact hx2 ((mem_coneC_iff hc).mpr hlt)
  linarith

/-! ### Common Annulus Geometry and Smooth-on-Compact-Closure Regularity Helpers -/

private lemma uniqueDiffOn_of_convex_witness
    {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hw : ∀ x ∈ K, ∃ C : Set (EuclideanSpace ℝ (Fin 2)),
      Convex ℝ C ∧ x ∈ C ∧ C ⊆ K ∧ (interior C).Nonempty) :
    UniqueDiffOn ℝ K := by
  intro x hx
  obtain ⟨C, hC_conv, hxC, hCK, hC_int⟩ := hw x hx
  exact ((uniqueDiffOn_convex hC_conv hC_int) x hxC).mono hCK

private lemma isFracContDiffOn_of_eqOn_contDiffOn_infty
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ} {K U : Set (EuclideanSpace ℝ (Fin 2))}
    (hKU : K ⊆ U) (hK_cpt : IsCompact K) (hK_ud : UniqueDiffOn ℝ K) (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) (hfg : EqOn f g K) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    IsFracContDiffOn ξ f K := by
  by_cases hex : ∃ n : ℕ, (n : ℝ) = ξ
  · obtain ⟨n, rfl⟩ := hex
    exact isFracContDiffOn_natCast.mpr (((contDiffOn_infty.mp hg n).mono hKU).congr hfg)
  · rw [isFracContDiffOn_of_not_nat hξ hex]
    let k : ℕ := Nat.floor ξ
    let α : ℝ≥0 := Real.toNNReal (ξ - k)
    have hα1 : α ≤ 1 := by
      rw [← NNReal.coe_le_coe, NNReal.coe_one,
        Real.coe_toNNReal _ (sub_nonneg.mpr (Nat.floor_le hξ))]
      linarith [Nat.lt_floor_add_one ξ]
    have hfk : ContDiffOn ℝ k f K := (((contDiffOn_infty.mp hg k).mono hKU).congr hfg)
    have hloc : ∀ x ∈ K, ∃ r > 0, ∃ L : ℝ≥0,
        HolderOnWith L α (iteratedFDeriv ℝ k g) (Metric.ball x r) := by
      intro x hx
      obtain ⟨r, hr0, hrU⟩ := Metric.isOpen_iff.mp hU x (hKU hx)
      have hcb_sub : Metric.closedBall x (r / 2) ⊆ U :=
        (Metric.closedBall_subset_ball (half_lt_self hr0)).trans hrU
      have hball_sub : Metric.ball x (r / 2) ⊆ U :=
        Metric.ball_subset_closedBall.trans hcb_sub
      have hgk1 : ContDiffOn ℝ (k + 1 : ℕ) g U := contDiffOn_infty.mp hg (k + 1)
      have hc0 : ContinuousOn (fun y ↦ ‖iteratedFDeriv ℝ k g y‖)
          (Metric.closedBall x (r / 2)) := by
        have hcont := (hgk1.continuousOn_iteratedFDerivWithin
          (by exact_mod_cast Nat.le_succ k) hU.uniqueDiffOn).mono hcb_sub
        refine (hcont.congr fun y hy ↦ ?_).norm
        exact (iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
          ((hgk1.contDiffAt (hU.mem_nhds (hcb_sub hy))).of_le
            (by exact_mod_cast Nat.le_succ k))
          (hcb_sub hy)).symm
      have hc1 : ContinuousOn (fun y ↦ ‖iteratedFDeriv ℝ (k + 1) g y‖)
          (Metric.closedBall x (r / 2)) := by
        have hcont := (hgk1.continuousOn_iteratedFDerivWithin le_rfl hU.uniqueDiffOn).mono hcb_sub
        refine (hcont.congr fun y hy ↦ ?_).norm
        exact (iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
          (hgk1.contDiffAt (hU.mem_nhds (hcb_sub hy))) (hcb_sub hy)).symm
      obtain ⟨M0, hM0⟩ := (isCompact_closedBall x (r / 2)).bddAbove_image hc0
      obtain ⟨M1, hM1⟩ := (isCompact_closedBall x (r / 2)).bddAbove_image hc1
      refine ⟨r / 2, half_pos hr0, _, (hgk1.mono hball_sub).holderOnWith_iteratedFDeriv_of_lt
        (M := M0.toNNReal) (L := M1.toNNReal) isOpen_ball (convex_ball _ _) (Nat.lt_succ_self k)
        hα1 (fun y hy ↦ (hM0 (mem_image_of_mem _ (Metric.ball_subset_closedBall hy))).trans
          (Real.le_coe_toNNReal _))
        (fun y hy ↦ (hM1 (mem_image_of_mem _ (Metric.ball_subset_closedBall hy))).trans
          (Real.le_coe_toNNReal _))⟩
    obtain ⟨δ, hδ0, L, _, hL_hol, _⟩ :=
      hK_cpt.exists_holderOnWith_thickening_and_norm_le hloc
    rw [isCkHolderOn_iff]
    refine ⟨hfk, L, fun x hx y hy ↦ ?_⟩
    have heq (z) (hz : z ∈ K) :
        iteratedFDerivWithin ℝ k f K z = iteratedFDeriv ℝ k g z := by
      rw [iteratedFDerivWithin_congr hfg hz k,
        iteratedFDerivWithin_eq_iteratedFDeriv hK_ud
          ((contDiffOn_infty.mp hg k).contDiffAt (hU.mem_nhds (hKU hz))) hz]
    rw [heq x hx, heq y hy]
    exact hL_hol x (Metric.self_subset_thickening hδ0 K hx) y
      (Metric.self_subset_thickening hδ0 K hy)

private lemma contDiff_coord (i : Fin 2) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff

private lemma exists_polarPoint_Ioo_zero_pi {x : EuclideanSpace ℝ (Fin 2)} (hx : 0 < x 1) :
    ∃ θ ∈ Ioo 0 Real.pi, polarPoint ‖x‖ θ = x ∧ 0 < ‖x‖ := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  obtain ⟨θ, hθ_mem, hθ_eq⟩ := exists_polarPoint_Ico x
  have hr0 : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hsin : 0 < Real.sin θ := by
    rw [← hθ_eq, polarPoint_apply_one] at hx; exact pos_of_mul_pos_right hx hr0.le
  have hθ_lt : θ < Real.pi := by
    by_contra! hge
    have := Real.sin_nonpos_of_nonpos_of_neg_pi_le
      (by linarith [hθ_mem.2] : θ - 2 * Real.pi ≤ 0) (by linarith)
    rw [Real.sin_sub_two_pi] at this; linarith
  have hθ_pos : 0 < θ := lt_of_le_of_ne hθ_mem.1 (by rintro rfl; simp at hsin)
  exact ⟨θ, ⟨hθ_pos, hθ_lt⟩, hθ_eq, hr0⟩

private noncomputable def annulus2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball 0 2 \ Metric.ball 0 (1 / 2)

private lemma exists_radial_unit_of_annulus {x : EuclideanSpace ℝ (Fin 2)}
    (hx2 : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2)
    (hx1 : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) :
    1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 ∧
      let u : EuclideanSpace ℝ (Fin 2) := (1 / ‖x‖) • x
      ‖u‖ = 1 ∧ ⟪x, u⟫_ℝ = ‖x‖ := by
  rw [Metric.mem_closedBall, dist_zero_right] at hx2
  rw [Metric.mem_ball, dist_zero_right, not_lt] at hx1
  have hx0 : 0 < ‖x‖ := by linarith
  refine ⟨hx1, hx2, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_cancel₀ hx0.ne']
  · rw [inner_smul_right, real_inner_self_eq_norm_sq, one_div, inv_mul_eq_div, sq,
      mul_div_cancel_right₀ _ hx0.ne']

private lemma polarPoint_image_annulus :
    (fun p : ℝ × ℝ ↦ polarPoint p.1 p.2) '' (Ico (1 / 2) 2 ×ˢ Set.univ) = annulus2 := by
  ext x; constructor
  · rintro ⟨⟨r, θ⟩, ⟨⟨hr1, hr2⟩, _⟩, rfl⟩
    exact ⟨by simpa [Metric.mem_ball, dist_zero_right, norm_polarPoint (by linarith : 0 ≤ r)]
      using hr2,
      by simpa [Metric.mem_ball, dist_zero_right, norm_polarPoint (by linarith : 0 ≤ r)] using hr1⟩
  · rintro ⟨hx2, hx1⟩
    simp only [Metric.mem_ball, dist_zero_right, not_lt] at hx1 hx2
    obtain ⟨θ, hθ⟩ := exists_polarPoint x
    exact ⟨⟨‖x‖, θ⟩, ⟨⟨hx1, hx2⟩, trivial⟩, hθ⟩

private lemma connectedComponentIn_annulus {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ annulus2) :
    connectedComponentIn annulus2 x₀ = annulus2 := by
  have hpre : IsPreconnected annulus2 := by
    rw [← polarPoint_image_annulus]
    exact ((convex_Ico (1 / 2 : ℝ) 2).isPreconnected.prod convex_univ.isPreconnected).image _
      continuous_polarPoint.continuousOn
  exact hpre.connectedComponentIn hx₀

private lemma closure_annulus2 :
    closure annulus2 = Metric.closedBall 0 2 \ Metric.ball 0 (1 / 2) := by
  have hcl : IsClosed
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 \ Metric.ball 0 (1 / 2)) :=
    isClosed_closedBall.sdiff isOpen_ball
  refine Subset.antisymm
    (closure_minimal (fun x hx ↦ ⟨Metric.ball_subset_closedBall hx.1, hx.2⟩) hcl)
    fun x ⟨hx2, hx1⟩ ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hx2
  rw [Metric.mem_ball, dist_zero_right, not_lt] at hx1
  by_cases hlt : ‖x‖ < 2
  · exact subset_closure ⟨by simpa [Metric.mem_ball, dist_zero_right] using hlt,
      by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hx1⟩
  · have hnorm : ‖x‖ = 2 := le_antisymm hx2 (not_lt.mp hlt)
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := max (1 / 2 : ℝ) (1 - ε / 4)
    have ht_lt : t < 1 := max_lt (by norm_num) (by linarith)
    have ht_pos : 1 / 2 ≤ t := le_max_left _ _
    refine ⟨t • x, ⟨?_, ?_⟩, ?_⟩
    · simp [Metric.mem_ball, dist_zero_right, norm_smul, abs_of_nonneg (by linarith : 0 ≤ t),
        hnorm]; linarith
    · simp [Metric.mem_ball, dist_zero_right, norm_smul, abs_of_nonneg (by linarith : 0 ≤ t),
        hnorm]; linarith
    · have hdx : x - t • x = (1 - t) • x := by rw [sub_smul, one_smul]
      rw [dist_eq_norm, hdx, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), hnorm]
      have : 1 - t ≤ ε / 4 := by linarith [le_max_right (1 / 2 : ℝ) (1 - ε / 4)]
      linarith

private lemma isCompact_closedAnnulus2 :
    IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 \ Metric.ball 0 (1 / 2)) :=
  (isCompact_closedBall 0 2).of_isClosed_subset (isClosed_closedBall.sdiff isOpen_ball)
    sdiff_subset

private lemma uniqueDiffOn_closedAnnulus2 :
    UniqueDiffOn ℝ
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 \ Metric.ball 0 (1 / 2)) := by
  refine uniqueDiffOn_of_convex_witness fun x ⟨hx2, hx1⟩ ↦ ?_
  obtain ⟨_, hx2', hu_norm, hxu⟩ := exists_radial_unit_of_annulus hx2 hx1
  let u : EuclideanSpace ℝ (Fin 2) := (1 / ‖x‖) • x
  let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ u
  have hL₁ (y : EuclideanSpace ℝ (Fin 2)) : L₁ y = ⟪y, u⟫_ℝ := by
    change ⟪u, y⟫_ℝ = ⟪y, u⟫_ℝ; exact real_inner_comm y u
  let H : Set (EuclideanSpace ℝ (Fin 2)) := {y | 1 / 2 ≤ L₁ y}
  refine ⟨H ∩ Metric.closedBall 0 2, ?_, ⟨?_, hx2⟩, fun y ⟨hyH, hy2⟩ ↦ ⟨hy2, ?_⟩, ?_⟩
  · exact (convex_halfSpace_ge L₁.isLinear (1 / 2)).inter (convex_closedBall 0 2)
  · simp only [H, mem_ofPred_eq, hL₁]
    linarith [hxu]
  · simp only [Metric.mem_ball, dist_zero_right, not_lt]
    have hcs : ⟪y, u⟫_ℝ ≤ ‖y‖ * ‖u‖ := real_inner_le_norm y u
    rw [hu_norm, mul_one] at hcs
    have hyH' : 1 / 2 ≤ ⟪y, u⟫_ℝ := by simpa [H, hL₁] using hyH
    exact le_trans hyH' hcs
  · refine ⟨(3 / 2 : ℝ) • u, ?_⟩
    have hopen : IsOpen ({y : EuclideanSpace ℝ (Fin 2) | 1 / 2 < ⟪y, u⟫_ℝ} ∩ Metric.ball 0 2) :=
      (isOpen_lt continuous_const (continuous_id.inner continuous_const)).inter isOpen_ball
    have hsub : {y : EuclideanSpace ℝ (Fin 2) | 1 / 2 < ⟪y, u⟫_ℝ} ∩ Metric.ball 0 2 ⊆
        H ∩ Metric.closedBall 0 2 := by
      intro y hy
      refine ⟨?_, Metric.ball_subset_closedBall hy.2⟩
      simp only [H, mem_ofPred_eq, hL₁]
      exact (mem_ofPred_eq.mp hy.1).le
    refine interior_maximal hsub hopen ⟨?_, ?_⟩
    · dsimp; rw [inner_smul_left, real_inner_self_eq_norm_sq, hu_norm]; norm_num
    · simp only [Metric.mem_ball, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      rw [hu_norm]; norm_num

private lemma polarPoint_image_halfAnnulus (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    (fun p : ℝ × ℝ ↦ polarPoint p.1 p.2) ''
        (Ico (1 / 2) 2 ×ˢ (if sgn = 1 then Ioo 0 Real.pi else Ioo (-Real.pi) 0)) =
      annulus2 ∩ {x | 0 < sgn * x 1} := by
  rcases hsgn with rfl | rfl <;> simp only [ite_true, one_mul, show (-1 : ℝ) ≠ 1 by norm_num,
    ite_false, neg_one_mul, neg_pos] <;> ext x <;> constructor
  · rintro ⟨⟨r, θ⟩, ⟨⟨hr1, hr2⟩, hθ⟩, rfl⟩
    refine ⟨⟨by simpa [Metric.mem_ball, dist_zero_right, norm_polarPoint (by linarith : 0 ≤ r)]
      using hr2,
      by simpa [Metric.mem_ball, dist_zero_right, norm_polarPoint (by linarith : 0 ≤ r)]
        using hr1⟩, ?_⟩
    simp only [mem_ofPred_eq, polarPoint_apply_one]
    exact mul_pos (by linarith) (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  · rintro ⟨⟨hx2, hx1⟩, hxpos⟩
    simp only [Metric.mem_ball, dist_zero_right, not_lt] at hx1 hx2
    obtain ⟨θ, hθ_mem, hθ_eq, _⟩ := exists_polarPoint_Ioo_zero_pi (mem_ofPred_eq.mp hxpos)
    exact ⟨⟨‖x‖, θ⟩, ⟨⟨hx1, hx2⟩, hθ_mem⟩, hθ_eq⟩
  · rintro ⟨⟨r, θ⟩, ⟨⟨hr1, hr2⟩, hθ⟩, rfl⟩
    refine ⟨⟨by simpa [Metric.mem_ball, dist_zero_right, norm_polarPoint (by linarith : 0 ≤ r)]
      using hr2,
      by simpa [Metric.mem_ball, dist_zero_right, norm_polarPoint (by linarith : 0 ≤ r)]
        using hr1⟩, ?_⟩
    simp only [mem_ofPred_eq, polarPoint_apply_one]
    have hθ_m : -Real.pi < θ ∧ θ < 0 := hθ
    have hsin_neg : Real.sin θ < 0 := by
      have hpos := Real.sin_pos_of_pos_of_lt_pi (x := -θ) (by linarith [hθ_m.2])
        (by linarith [hθ_m.1])
      rw [Real.sin_neg] at hpos; linarith
    nlinarith
  · rintro ⟨⟨hx2, hx1⟩, hxneg⟩
    simp only [Metric.mem_ball, dist_zero_right, not_lt] at hx1 hx2
    obtain ⟨θ, hθ_mem, hθ_eq⟩ := exists_polarPoint_Ico x
    have hr0 : 0 < ‖x‖ := by linarith
    have hsin : Real.sin θ < 0 := by
      rw [← hθ_eq] at hxneg
      have hxneg' : (polarPoint ‖x‖ θ) 1 < 0 := mem_ofPred_eq.mp hxneg
      rw [polarPoint_apply_one] at hxneg'
      by_contra! hnn; linarith [mul_nonneg hr0.le hnn]
    have hθ_gt : Real.pi < θ := by
      by_contra! hle
      linarith [Real.sin_nonneg_of_nonneg_of_le_pi hθ_mem.1 hle]
    have hpol : polarPoint ‖x‖ (θ - 2 * Real.pi) = x := by
      rw [← hθ_eq]; refine vec2_ext ?_ ?_ <;>
        simp [polarPoint_apply_zero, polarPoint_apply_one, Real.cos_sub_two_pi, Real.sin_sub_two_pi]
    exact ⟨⟨‖x‖, θ - 2 * Real.pi⟩, ⟨⟨hx1, hx2⟩, by linarith, by linarith [hθ_mem.2]⟩, hpol⟩

private lemma isPreconnected_halfAnnulus (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    IsPreconnected (annulus2 ∩ {x | 0 < sgn * x 1}) := by
  rw [← polarPoint_image_halfAnnulus sgn hsgn]
  have h2 : IsPreconnected (if sgn = 1 then Ioo 0 Real.pi else Ioo (-Real.pi) 0) := by
    split_ifs <;> exact (convex_Ioo _ _).isPreconnected
  exact ((convex_Ico (1 / 2 : ℝ) 2).isPreconnected.prod h2).image _
    continuous_polarPoint.continuousOn

private lemma closure_halfAnnulus (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    closure (annulus2 ∩ {x | 0 < sgn * x 1}) =
      (Metric.closedBall 0 2 \ Metric.ball 0 (1 / 2)) ∩ {x | 0 ≤ sgn * x 1} := by
  have hcl : IsClosed ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 \ Metric.ball 0 (1 / 2))
      ∩ {x | 0 ≤ sgn * x 1}) :=
    (isClosed_closedBall.sdiff isOpen_ball).inter
      (isClosed_Ici.preimage ((EuclideanSpace.proj (1 : Fin 2)).continuous.const_mul sgn))
  refine Subset.antisymm (closure_minimal (fun x ⟨⟨hx2, hx1⟩, hxpos⟩ ↦
    ⟨⟨Metric.ball_subset_closedBall hx2, hx1⟩,
      show x ∈ {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ sgn * y 1} from
        (mem_ofPred_eq.mp hxpos).le⟩) hcl) fun x ⟨⟨hx2, hx1⟩, hxsgn⟩ ↦ ?_
  obtain ⟨hx1', hx2', hu_norm, hxu⟩ := exists_radial_unit_of_annulus hx2 hx1
  let u : EuclideanSpace ℝ (Fin 2) := (1 / ‖x‖) • x
  have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
  have hx0 : 0 < ‖x‖ := by linarith
  let z : EuclideanSpace ℝ (Fin 2) := (3 / 2 : ℝ) • u + (sgn / 4 : ℝ) • vec2 0 1
  have hz_inner : 3 / 2 ≤ ⟪z, u⟫_ℝ := by
    have hcs : |⟪vec2 0 1, u⟫_ℝ| ≤ ‖vec2 0 1‖ * ‖u‖ := abs_real_inner_le_norm _ _
    have hn1 : ‖vec2 0 1‖ = 1 := by
      have := norm_vec2_sq 0 1
      nlinarith [norm_nonneg (vec2 0 1)]
    rw [hn1, hu_norm, mul_one] at hcs
    have hinner : ⟪vec2 0 1, u⟫_ℝ = u 1 := by
      conv_lhs => rw [← vec2_eta u, inner_vec2]
      ring
    have hsgn_u : 0 ≤ sgn * u 1 := by
      have hu1 : u 1 = (1 / ‖x‖) * x 1 := rfl
      rw [hu1, show sgn * ((1 / ‖x‖) * x 1) = (1 / ‖x‖) * (sgn * x 1) by ring]
      exact mul_nonneg (by positivity) hxsgn
    have hz1a : ⟪(3 / 2 : ℝ) • u, u⟫_ℝ = 3 / 2 * ⟪u, u⟫_ℝ := real_inner_smul_left u u (3 / 2)
    have hz1b : ⟪(sgn / 4 : ℝ) • vec2 0 1, u⟫_ℝ = sgn / 4 * ⟪vec2 0 1, u⟫_ℝ :=
      real_inner_smul_left (vec2 0 1) u (sgn / 4)
    have hz_eq : ⟪z, u⟫_ℝ = (3 / 2 : ℝ) * ⟪u, u⟫_ℝ + (sgn / 4 : ℝ) * ⟪vec2 0 1, u⟫_ℝ := by
      change ⟪(3 / 2 : ℝ) • u + (sgn / 4 : ℝ) • vec2 0 1, u⟫_ℝ = _
      rw [inner_add_left, hz1a, hz1b]
    rw [hz_eq, huu, hinner]; linarith [hsgn_u]
  have hz_norm : ‖z‖ ≤ 7 / 4 := by
    have hn1 : ‖vec2 0 1‖ = 1 := by
      have := norm_vec2_sq 0 1
      nlinarith [norm_nonneg (vec2 0 1)]
    have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    calc ‖z‖ ≤ ‖(3 / 2 : ℝ) • u‖ + ‖(sgn / 4 : ℝ) • vec2 0 1‖ := norm_add_le _ _
      _ = (3 / 2 : ℝ) * ‖u‖ + |sgn / 4| * ‖vec2 0 1‖ := by
          rw [norm_smul (3 / 2 : ℝ) u, norm_smul (sgn / 4 : ℝ) (vec2 0 1),
            Real.norm_of_nonneg (by norm_num), Real.norm_eq_abs]
      _ = 7 / 4 := by
          rw [hu_norm, hn1, abs_div, hsgn_abs, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          norm_num
  have hz_sgn : 0 < sgn * z 1 := by
    have hsgn2 : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hterm1 : 0 ≤ sgn * (3 / 2 * (1 / ‖x‖ * x 1)) := by
      rw [show sgn * (3 / 2 * (1 / ‖x‖ * x 1)) = (3 / 2 * (1 / ‖x‖)) * (sgn * x 1) by ring]
      exact mul_nonneg (by positivity) hxsgn
    have hterm2 : sgn * (sgn / 4) = 1 / 4 := by linear_combination (1 / 4 : ℝ) * hsgn2
    have hz1 : z 1 = 3 / 2 * (1 / ‖x‖ * x 1) + sgn / 4 * 1 := by
      change ((3 / 2 : ℝ) • ((1 / ‖x‖) • x) + (sgn / 4 : ℝ) • vec2 0 1) 1 = _
      simp [vec2_apply_one]
    rw [hz1]; linarith
  rw [Metric.mem_closure_iff]
  intro ε hε
  let d : ℝ := ‖z - x‖ + 1
  let t : ℝ := min (1 / 2 : ℝ) (ε / (2 * d))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
  have ht_lt : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let y : EuclideanSpace ℝ (Fin 2) := (1 - t) • x + t • z
  refine ⟨y, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · simp only [Metric.mem_ball, dist_zero_right]
    calc ‖y‖ ≤ ‖(1 - t) • x‖ + ‖t • z‖ := norm_add_le _ _
      _ = (1 - t) * ‖x‖ + t * ‖z‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg ht_pos.le]
      _ ≤ (1 - t) * 2 + t * (7 / 4) := by gcongr
      _ = 2 - t / 4 := by ring
      _ < 2 := by linarith
  · simp only [Metric.mem_ball, dist_zero_right, not_lt]
    have hcs : ⟪y, u⟫_ℝ ≤ ‖y‖ * ‖u‖ := real_inner_le_norm y u
    rw [hu_norm, mul_one] at hcs
    have hyu : ⟪y, u⟫_ℝ = (1 - t) * ‖x‖ + t * ⟪z, u⟫_ℝ := by
      dsimp [y]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hxu]
    nlinarith
  · change 0 < sgn * (((1 - t) • x + t • z) 1)
    have hy1 : ((1 - t) • x + t • z) 1 = (1 - t) * x 1 + t * z 1 := by simp
    rw [hy1, show sgn * ((1 - t) * x 1 + t * z 1) = (1 - t) * (sgn * x 1) + t * (sgn * z 1) by
      ring]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hxsgn) (mul_pos ht_pos hz_sgn)
  · rw [dist_comm, dist_eq_norm]
    have hyx : y - x = t • (z - x) := by dsimp [y]; rw [sub_smul, one_smul, smul_sub]; abel
    rw [hyx, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have htd : t * ‖z - x‖ ≤ (ε / (2 * d)) * ‖z - x‖ :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
    have hdz : ‖z - x‖ / d < 1 := (div_lt_one (by positivity : 0 < d)).mpr (by dsimp [d]; linarith)
    calc t * ‖z - x‖ ≤ (ε / (2 * d)) * ‖z - x‖ := htd
      _ = (ε / 2) * (‖z - x‖ / d) := by simp only [div_eq_mul_inv, mul_inv]; ring
      _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left hdz (half_pos hε)
      _ = ε / 2 := mul_one _
      _ < ε := half_lt_self hε

private lemma isCompact_closedHalfAnnulus (sgn : ℝ) :
    IsCompact ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 \ Metric.ball 0 (1 / 2)) ∩
      {x | 0 ≤ sgn * x 1}) :=
  isCompact_closedAnnulus2.inter_right
    (isClosed_Ici.preimage ((EuclideanSpace.proj (1 : Fin 2)).continuous.const_mul sgn))

private lemma uniqueDiffOn_closedHalfAnnulus (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    UniqueDiffOn ℝ ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 \ Metric.ball 0 (1 / 2)) ∩
      {x | 0 ≤ sgn * x 1}) := by
  refine uniqueDiffOn_of_convex_witness fun x ⟨⟨hx2, hx1⟩, hxsgn⟩ ↦ ?_
  obtain ⟨_, _, hu_norm, hxu⟩ := exists_radial_unit_of_annulus hx2 hx1
  let u : EuclideanSpace ℝ (Fin 2) := (1 / ‖x‖) • x
  have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
  let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ u
  have hL₁ (y : EuclideanSpace ℝ (Fin 2)) : L₁ y = ⟪y, u⟫_ℝ := by
    change ⟪u, y⟫_ℝ = ⟪y, u⟫_ℝ; exact real_inner_comm y u
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := sgn • EuclideanSpace.proj (1 : Fin 2)
  have hL (y) : L y = sgn * y 1 := by simp [L]
  let H : Set (EuclideanSpace ℝ (Fin 2)) := {y | 1 / 2 ≤ L₁ y}
  let H₂ : Set (EuclideanSpace ℝ (Fin 2)) := {y | 0 ≤ L y}
  refine ⟨(H ∩ Metric.closedBall 0 2) ∩ H₂, ?_, ⟨⟨?_, hx2⟩, ?_⟩,
    fun y ⟨⟨hyH, hy2⟩, hyH₂⟩ ↦ ⟨⟨hy2, ?_⟩, ?_⟩, ?_⟩
  · exact ((convex_halfSpace_ge L₁.isLinear (1 / 2)).inter (convex_closedBall 0 2)).inter
      (convex_halfSpace_ge L.isLinear 0)
  · simp only [H, mem_ofPred_eq, hL₁]
    linarith [hxu]
  · dsimp [H₂]; rw [hL]; exact hxsgn
  · simp only [Metric.mem_ball, dist_zero_right, not_lt]
    have hcs : ⟪y, u⟫_ℝ ≤ ‖y‖ * ‖u‖ := real_inner_le_norm y u
    rw [hu_norm, mul_one] at hcs
    have hyH' : 1 / 2 ≤ ⟪y, u⟫_ℝ := by simpa [H, hL₁] using hyH
    exact le_trans hyH' hcs
  · dsimp [H₂] at hyH₂; rwa [hL] at hyH₂
  · let z : EuclideanSpace ℝ (Fin 2) := (3 / 2 : ℝ) • u + (sgn / 4 : ℝ) • vec2 0 1
    have hn1 : ‖vec2 0 1‖ = 1 := by
      have := norm_vec2_sq 0 1
      nlinarith [norm_nonneg (vec2 0 1)]
    have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hsgn2 : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hz1 : 1 / 2 < ⟪z, u⟫_ℝ := by
      have hinner : ⟪vec2 0 1, u⟫_ℝ = u 1 := by
        conv_lhs => rw [← vec2_eta u, inner_vec2]
        ring
      have hsgn_u : 0 ≤ sgn * u 1 := by
        have hu1 : u 1 = (1 / ‖x‖) * x 1 := rfl
        rw [hu1, show sgn * (1 / ‖x‖ * x 1) = (1 / ‖x‖) * (sgn * x 1) by ring]
        exact mul_nonneg (by positivity) hxsgn
      have hz1a : ⟪(3 / 2 : ℝ) • u, u⟫_ℝ = 3 / 2 * ⟪u, u⟫_ℝ := real_inner_smul_left u u (3 / 2)
      have hz1b : ⟪(sgn / 4 : ℝ) • vec2 0 1, u⟫_ℝ = sgn / 4 * ⟪vec2 0 1, u⟫_ℝ :=
        real_inner_smul_left (vec2 0 1) u (sgn / 4)
      have hz_eq : ⟪z, u⟫_ℝ = (3 / 2 : ℝ) * ⟪u, u⟫_ℝ + (sgn / 4 : ℝ) * ⟪vec2 0 1, u⟫_ℝ := by
        change ⟪(3 / 2 : ℝ) • u + (sgn / 4 : ℝ) • vec2 0 1, u⟫_ℝ = _
        rw [inner_add_left, hz1a, hz1b]
      rw [hz_eq, huu, hinner]; linarith [hsgn_u]
    have hz2 : ‖z‖ < 2 := by
      calc ‖z‖ ≤ ‖(3 / 2 : ℝ) • u‖ + ‖(sgn / 4 : ℝ) • vec2 0 1‖ := norm_add_le _ _
        _ = 3 / 2 * ‖u‖ + |sgn / 4| * ‖vec2 0 1‖ := by
            rw [norm_smul (3 / 2 : ℝ) u, norm_smul (sgn / 4 : ℝ) (vec2 0 1),
              Real.norm_of_nonneg (by norm_num), Real.norm_eq_abs]
        _ = 7 / 4 := by
            rw [hu_norm, hn1, abs_div, hsgn_abs, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; norm_num
        _ < 2 := by norm_num
    have hz3 : 0 < L z := by
      rw [hL]; dsimp [z, u]
      have hterm1 : 0 ≤ sgn * (3 / 2 * (1 / ‖x‖ * x 1)) := by
        rw [show sgn * (3 / 2 * (1 / ‖x‖ * x 1)) = (3 / 2 * (1 / ‖x‖)) * (sgn * x 1) by ring]
        exact mul_nonneg (by positivity) hxsgn
      have hterm2 : sgn * (sgn / 4) = 1 / 4 := by linear_combination (1 / 4 : ℝ) * hsgn2
      change 0 < sgn * ((3 / 2) * ((1 / ‖x‖) * x 1) + (sgn / 4) * (vec2 0 1 1))
      rw [vec2_apply_one, mul_one]
      linarith
    have hopen : IsOpen (({y : EuclideanSpace ℝ (Fin 2) | 1 / 2 < ⟪y, u⟫_ℝ} ∩ Metric.ball 0 2)
        ∩ {y | 0 < L y}) :=
      ((isOpen_lt continuous_const (continuous_id.inner continuous_const)).inter isOpen_ball).inter
        (isOpen_lt continuous_const L.continuous)
    have hsub : ({y : EuclideanSpace ℝ (Fin 2) | 1 / 2 < ⟪y, u⟫_ℝ} ∩ Metric.ball 0 2) ∩
          {y | 0 < L y} ⊆ (H ∩ Metric.closedBall 0 2) ∩ H₂ := by
      intro y hy
      refine ⟨⟨?_, Metric.ball_subset_closedBall hy.1.2⟩, (mem_ofPred_eq.mp hy.2).le⟩
      simp only [H, mem_ofPred_eq, hL₁]
      exact (mem_ofPred_eq.mp hy.1.1).le
    refine ⟨z, interior_maximal hsub hopen
      ⟨⟨hz1, by simpa [Metric.mem_ball, dist_zero_right] using hz2⟩, hz3⟩⟩

/-! ### Explicit Solution [i]: Radial Power -/

/-- Radial constant `C_a := (2(a - 1))^{a/2} / a^{3a/2}` from Eq. . -/
noncomputable def solRadialConst (a : ℝ) : ℝ :=
  (2 * (a - 1)) ^ (a / 2) / a ^ (3 * a / 2)

/-- Definitional unfolding of `solRadialConst`. -/
theorem solRadialConst_def (a : ℝ) :
    solRadialConst a = (2 * (a - 1)) ^ (a / 2) / a ^ (3 * a / 2) := by rfl

/-- Strict positivity of `solRadialConst a` for `a > 1`. -/
theorem solRadialConst_pos {a : ℝ} (ha : 1 < a) : 0 < solRadialConst a := by
  rw [solRadialConst_def]
  exact div_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (by linarith) _)

/-- Nonnegativity of `solRadialConst a` for `a ≥ 1`. -/
theorem solRadialConst_nonneg {a : ℝ} (ha : 1 ≤ a) : 0 ≤ solRadialConst a := by
  rw [solRadialConst_def]
  exact div_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)

/-- Radial homogeneous solution `[i]`: `u(x) = C_a |x|^a`. -/
noncomputable def solRadial (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  solRadialConst a * ‖x‖ ^ a

/-- Definitional unfolding of `solRadial`. -/
theorem solRadial_def (a : ℝ) :
    solRadial a = fun x ↦ solRadialConst a * ‖x‖ ^ a := by rfl

/-- Pointwise evaluation of `solRadial`. -/
@[simp] theorem solRadial_apply (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    solRadial a x = solRadialConst a * ‖x‖ ^ a := by rfl

/-- Continuity of `solRadial a` on `ℝ²` for `a ≥ 0`. -/
theorem continuous_solRadial {a : ℝ} (ha : 0 ≤ a) : Continuous (solRadial a) :=
  continuous_const.mul (continuous_norm.rpow_const fun _ ↦ Or.inr ha)

/-- Nonnegativity of `solRadial a` for `a ≥ 1`. -/
theorem solRadial_nonneg {a : ℝ} (ha : 1 ≤ a) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ solRadial a x :=
  mul_nonneg (solRadialConst_nonneg ha) (Real.rpow_nonneg (norm_nonneg x) a)

/-- Positive `a`-homogeneity of `solRadial a`. -/
theorem solRadial_smul (a : ℝ) {r : ℝ} (hr : 0 ≤ r) (x : EuclideanSpace ℝ (Fin 2)) :
    solRadial a (r • x) = r ^ a * solRadial a x := by
  rw [solRadial_apply, solRadial_apply, norm_smul, Real.norm_of_nonneg hr,
    Real.mul_rpow hr (norm_nonneg x)]
  ring

/-- Nontriviality of `solRadial a` for `a > 1`. -/
theorem solRadial_nontrivial {a : ℝ} (ha : 1 < a) : ∃ x, solRadial a x ≠ 0 :=
  ⟨vec2 1 0, by
    have hn : ‖vec2 1 0‖ = 1 := by
      have := norm_vec2_sq 1 0
      nlinarith [norm_nonneg (vec2 1 0)]
    rw [solRadial_apply, hn, Real.one_rpow, mul_one]
    exact (solRadialConst_pos ha).ne'⟩

/-- Positivity set `{x | 0 < solRadial a x} = {0}ᶜ` for `a > 1`. -/
theorem pos_set_solRadial {a : ℝ} (ha : 1 < a) :
    {x : EuclideanSpace ℝ (Fin 2) | 0 < solRadial a x} = ({0} : Set _)ᶜ := by
  ext x
  simp only [mem_ofPred_eq, solRadial_apply, mem_compl_iff, mem_singleton_iff]
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hC : 0 < solRadialConst a := solRadialConst_pos ha
  constructor
  · intro h hx
    subst hx
    simp [Real.zero_rpow ha0.ne'] at h
  · intro hx
    exact mul_pos hC (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) a)

/-- Smoothness `ContDiffOn ℝ ∞` (and hence `ContDiffOn ℝ 2`) of `solRadial a` on `{0}ᶜ`. -/
theorem contDiffOn_infty_solRadial (a : ℝ) :
    ContDiffOn ℝ ∞ (solRadial a) ({0} : Set (EuclideanSpace ℝ (Fin 2)))ᶜ := by
  have hnorm_sq : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) := by
    rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) = fun x ↦ ⟪x, x⟫_ℝ from
      funext fun x ↦ (real_inner_self_eq_norm_sq x).symm]
    exact contDiff_id.inner ℝ contDiff_id
  have hrpow : ContDiffOn ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ solRadialConst a * (‖x‖ ^ 2) ^ (a / 2))
      ({0} : Set _)ᶜ :=
    contDiffOn_const.mul (hnorm_sq.contDiffOn.rpow_const_of_ne fun x hx ↦
      pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  refine hrpow.congr fun x hx ↦ ?_
  rw [solRadial_apply, show (‖x‖ ^ 2 : ℝ) = ‖x‖ ^ (2 : ℝ) from (Real.rpow_two ‖x‖).symm,
    ← Real.rpow_mul (norm_nonneg x), show (2 : ℝ) * (a / 2) = a by ring]

/-- `C^2` regularity of `solRadial a` on `{0}ᶜ`. -/
theorem contDiffOn_solRadial (a : ℝ) :
    ContDiffOn ℝ 2 (solRadial a) ({0} : Set (EuclideanSpace ℝ (Fin 2)))ᶜ :=
  (contDiffOn_infty_solRadial a).of_le (by simp)

/-- Radial PDE satisfaction: for `a > 1`, `γ = 2(a - 1) / a ∈ (0, 2)`, and `x ≠ 0`,
`Δ (solRadial a) x = γ * solRadial a x ^ (γ - 1)`. -/
theorem laplacian_solRadial {a : ℝ} (ha : 1 < a) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    let γ := 2 * (a - 1) / a
    γ ∈ Ioo 0 2 ∧ Δ (solRadial a) x = γ * solRadial a x ^ (γ - 1) := by
  intro γ
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hγ_mem : γ ∈ Ioo 0 2 :=
    ⟨div_pos (by linarith) ha0, (div_lt_iff₀ ha0).mpr (by linarith)⟩
  refine ⟨hγ_mem, ?_⟩
  let g : ℝ → ℝ := fun _ ↦ solRadialConst a
  let y : ℝ → ℝ := fun _ ↦ Real.sqrt ((a - 1) / a)
  have hg_pos : ∀ θ ∈ (Set.univ : Set ℝ), 0 < g θ := fun _ _ ↦ solRadialConst_pos ha
  have hy_eq : ∀ θ ∈ (Set.univ : Set ℝ), y θ = (a / Real.sqrt 2) * g θ ^ (1 / a) := by
    intro θ _
    dsimp [g, y]
    have hC_rpow : solRadialConst a ^ (1 / a) =
        Real.sqrt (2 * (a - 1)) / a ^ (3 / 2 : ℝ) := by
      rw [solRadialConst_def,
        Real.div_rpow (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg ha0.le _),
        ← Real.rpow_mul (by linarith), ← Real.rpow_mul ha0.le, Real.sqrt_eq_rpow]
      rw [show a / 2 * (1 / a) = 1 / 2 by field_simp,
        show 3 * a / 2 * (1 / a) = 3 / 2 by field_simp]
    have ha_pow : a / a ^ (3 / 2 : ℝ) = a ^ (-(1 / 2 : ℝ)) := by
      conv_lhs => lhs; rw [← Real.rpow_one a]
      rw [← Real.rpow_sub ha0]; congr 1; ring
    have hsqrt_rel : Real.sqrt (2 * (a - 1)) / Real.sqrt 2 = Real.sqrt (a - 1) := by
      rw [Real.sqrt_mul zero_le_two, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr zero_lt_two).ne']
    rw [hC_rpow]
    calc Real.sqrt ((a - 1) / a)
        = Real.sqrt (a - 1) / Real.sqrt a := Real.sqrt_div (by linarith) a
      _ = Real.sqrt (a - 1) * a ^ (-(1 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow a, div_eq_mul_inv, ← Real.rpow_neg ha0.le]
      _ = (Real.sqrt (2 * (a - 1)) / Real.sqrt 2) * (a / a ^ (3 / 2 : ℝ)) := by
          rw [hsqrt_rel, ha_pow]
      _ = a / Real.sqrt 2 * (Real.sqrt (2 * (a - 1)) / a ^ (3 / 2 : ℝ)) := by ring
  have hode : ∀ θ ∈ (Set.univ : Set ℝ),
      y θ ^ 2 + y θ * deriv (deriv y) θ + (a - 1) * (y θ ^ 2 + deriv y θ ^ 2 - 1) = 0 := by
    intro θ _
    dsimp [y]
    rw [deriv_const', deriv_const', Real.sq_sqrt (div_nonneg (by linarith) ha0.le)]
    field_simp [ha0.ne']; ring
  have hpde := lemma_3_1_backward ha0 isOpen_univ
    (u := solRadial a) (g := g) (y := y)
    (fun r hr θ _ ↦ by
      rw [solRadial_apply, norm_polarPoint hr.le]; dsimp [g]; ring)
    hg_pos hy_eq contDiffOn_const hγ_mem.2
    (by dsimp [γ]; field_simp [ha0.ne']; ring) hode
  refine hpde x ?_
  obtain ⟨θ, hθ⟩ := exists_polarPoint x
  exact (mem_polarCone).mpr ⟨‖x‖, norm_pos_iff.mpr hx, θ, trivial, hθ.symm⟩

/-- Boundary regularity `\eqref{LA23ureg}` for `solRadial a`: `(u)^{1/a} ∈ C^ξ(\overline{S})`
for all `ξ > 0` on every connected component `S` of `(B_2 \ B_{1/2}) ∩ {u > 0}`. -/
theorem isFracContDiffOn_solRadial {a : ℝ} (ha : 1 < a)
    {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ (Metric.ball 0 2 \ Metric.ball 0 (1 / 2)) ∩ {x | 0 < solRadial a x})
    {ξ : ℝ} (hξ : 0 < ξ) :
    IsFracContDiffOn ξ (fun x ↦ solRadial a x ^ (1 / a))
      (closure (connectedComponentIn
        ((Metric.ball 0 2 \ Metric.ball 0 (1 / 2)) ∩ {x | 0 < solRadial a x}) x₀)) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hinter :
      (Metric.ball 0 2 \ Metric.ball 0 (1 / 2)) ∩ {x | 0 < solRadial a x} = annulus2 := by
    rw [pos_set_solRadial ha]
    exact inter_eq_left.mpr fun x ⟨_, hx1⟩ h0 ↦ by
      subst h0; simp [Metric.mem_ball] at hx1
  rw [hinter, connectedComponentIn_annulus (hinter ▸ hx₀), closure_annulus2]
  let g : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ solRadialConst a ^ (1 / a) * (‖x‖ ^ 2) ^ (1 / 2 : ℝ)
  have hnorm_sq : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) := by
    rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) = fun x ↦ ⟪x, x⟫_ℝ from
      funext fun x ↦ (real_inner_self_eq_norm_sq x).symm]
    exact contDiff_id.inner ℝ contDiff_id
  have hg_cd : ContDiffOn ℝ ∞ g ({0} : Set _)ᶜ :=
    contDiffOn_const.mul (hnorm_sq.contDiffOn.rpow_const_of_ne fun x hx ↦
      pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  have hsub :
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 \ Metric.ball 0 (1 / 2) ⊆
        ({0} : Set _)ᶜ :=
    fun x ⟨_, hx1⟩ h0 ↦ by subst h0; simp [Metric.mem_ball] at hx1
  refine isFracContDiffOn_of_eqOn_contDiffOn_infty hsub isCompact_closedAnnulus2
    uniqueDiffOn_closedAnnulus2 isOpen_compl_singleton hg_cd (fun x _ ↦ ?_) hξ.le
  dsimp [g]
  rw [solRadial_apply,
    Real.mul_rpow (solRadialConst_nonneg ha.le) (Real.rpow_nonneg (norm_nonneg x) _),
    ← Real.rpow_mul (norm_nonneg x), mul_one_div_cancel ha0.ne', Real.rpow_one,
    show (‖x‖ ^ 2 : ℝ) = ‖x‖ ^ (2 : ℝ) from (Real.rpow_two ‖x‖).symm,
    ← Real.rpow_mul (norm_nonneg x), show (2 : ℝ) * (1 / 2) = 1 by ring, Real.rpow_one]

/-! ### Explicit Solutions [ii] and [iii]: Half-Plane and Two-Half-Planes -/

/-- One-phase half-plane solution `[ii]`:
`u(x) = (2^{a/2} / a^a) (x_2)_+^a`. -/
noncomputable def solHalfPlane (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (2 ^ (a / 2) / a ^ a) * max 0 (x 1) ^ a

/-- Definitional unfolding of `solHalfPlane`. -/
theorem solHalfPlane_def (a : ℝ) :
    solHalfPlane a = fun x ↦ (2 ^ (a / 2) / a ^ a) * max 0 (x 1) ^ a := by rfl

/-- Pointwise evaluation of `solHalfPlane`. -/
@[simp] theorem solHalfPlane_apply (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    solHalfPlane a x = (2 ^ (a / 2) / a ^ a) * max 0 (x 1) ^ a := by rfl

/-- Continuity of `solHalfPlane a` on `ℝ²` for `a ≥ 0`. -/
theorem continuous_solHalfPlane {a : ℝ} (ha : 0 ≤ a) : Continuous (solHalfPlane a) :=
  continuous_const.mul
    ((continuous_const.max (EuclideanSpace.proj (1 : Fin 2)).continuous).rpow_const
      fun _ ↦ Or.inr ha)

/-- Nonnegativity of `solHalfPlane a` for `a ≥ 0`. -/
theorem solHalfPlane_nonneg {a : ℝ} (ha : 0 ≤ a) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ solHalfPlane a x :=
  mul_nonneg (div_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg ha _))
    (Real.rpow_nonneg (le_max_left _ _) a)

/-- Positive `a`-homogeneity of `solHalfPlane a`. -/
theorem solHalfPlane_smul (a : ℝ) {r : ℝ} (hr : 0 ≤ r)
    (x : EuclideanSpace ℝ (Fin 2)) :
    solHalfPlane a (r • x) = r ^ a * solHalfPlane a x := by
  rw [solHalfPlane_apply, solHalfPlane_apply, PiLp.smul_apply, smul_eq_mul,
    ← mul_zero r, ← mul_max_of_nonneg _ _ hr, mul_zero,
    Real.mul_rpow hr (le_max_left _ _)]
  ring

/-- Nontriviality of `solHalfPlane a` for `a > 0`. -/
theorem solHalfPlane_nontrivial {a : ℝ} (ha : 0 < a) : ∃ x, solHalfPlane a x ≠ 0 :=
  ⟨vec2 0 1, by
    rw [solHalfPlane_apply, vec2_apply_one, max_eq_right zero_le_one, Real.one_rpow, mul_one]
    exact (div_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.rpow_pos_of_pos ha _)).ne'⟩

/-- Positivity set `{x | 0 < solHalfPlane a x} = {x | 0 < x 1}` for `a > 0`. -/
theorem pos_set_solHalfPlane {a : ℝ} (ha : 0 < a) :
    {x : EuclideanSpace ℝ (Fin 2) | 0 < solHalfPlane a x} = {x | 0 < x 1} := by
  ext x
  simp only [mem_ofPred_eq, solHalfPlane_apply]
  have hC : 0 < (2 : ℝ) ^ (a / 2) / a ^ a :=
    div_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.rpow_pos_of_pos ha _)
  constructor
  · intro h
    have hm : 0 < max 0 (x 1) ^ a := pos_of_mul_pos_right h hC.le
    by_contra! hle
    rw [max_eq_left hle, Real.zero_rpow ha.ne'] at hm
    exact lt_irrefl 0 hm
  · intro hx
    rw [max_eq_right hx.le]
    exact mul_pos hC (Real.rpow_pos_of_pos hx a)

/-- Smoothness `ContDiffOn ℝ ∞` (and `C^2`) of `solHalfPlane a` on `{x | 0 < x 1}`. -/
theorem contDiffOn_solHalfPlane (a : ℝ) :
    ContDiffOn ℝ 2 (solHalfPlane a) {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1} := by
  have hcd : ContDiffOn ℝ 2
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ ((2 : ℝ) ^ (a / 2) / a ^ a) * x 1 ^ a)
      {x | 0 < x 1} :=
    contDiffOn_const.mul (((contDiff_coord 1).of_le (by simp)).contDiffOn.rpow_const_of_ne
      fun _ hx ↦ ne_of_gt hx)
  exact hcd.congr fun x hx ↦ by rw [solHalfPlane_apply, max_eq_right hx.le]

/-- PDE satisfaction for `solHalfPlane a` (`a > 0`, `γ = 2(a - 1) / a`):
`Δ (solHalfPlane a) x = γ * solHalfPlane a x ^ (γ - 1)` on `{x | 0 < x 1}`. -/
theorem laplacian_solHalfPlane {a : ℝ} (ha : 0 < a)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1}) :
    let γ := 2 * (a - 1) / a
    Δ (solHalfPlane a) x = γ * solHalfPlane a x ^ (γ - 1) := by
  intro γ
  have hS_open : IsOpen (Ioo 0 Real.pi) := isOpen_Ioo
  have hpol_eq : polarCone (Ioo 0 Real.pi) = {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1} := by
    ext z; rw [mem_polarCone, mem_ofPred_eq]; constructor
    · rintro ⟨r, hr, θ, hθ, rfl⟩
      rw [polarPoint_apply_one]
      exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
    · intro hz
      obtain ⟨θ, hθ_mem, hθ_eq, hr0⟩ := exists_polarPoint_Ioo_zero_pi hz
      exact ⟨‖z‖, hr0, θ, hθ_mem, hθ_eq.symm⟩
  let g : ℝ → ℝ := fun θ ↦ ((2 : ℝ) ^ (a / 2) / a ^ a) * Real.sin θ ^ a
  have hg_pos : ∀ θ ∈ Ioo 0 Real.pi, 0 < g θ := fun θ hθ ↦
    mul_pos (div_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.rpow_pos_of_pos ha _))
      (Real.rpow_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2) a)
  have hy_eq : ∀ θ ∈ Ioo 0 Real.pi,
      Real.sin θ = (a / Real.sqrt 2) * g θ ^ (1 / a) := by
    intro θ hθ
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    dsimp [g]
    rw [Real.mul_rpow (div_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg ha.le _))
        (Real.rpow_nonneg hsin.le _),
      Real.div_rpow (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg ha.le _),
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul ha.le, ← Real.rpow_mul hsin.le,
      mul_one_div_cancel ha.ne', Real.rpow_one, Real.rpow_one,
      show a / 2 * (1 / a) = 1 / 2 by field_simp, ← Real.sqrt_eq_rpow]
    field_simp [ha.ne']
  have hg_cd : ContDiffOn ℝ 2 g (Ioo 0 Real.pi) :=
    contDiffOn_const.mul (Real.contDiff_sin.contDiffOn.rpow_const_of_ne fun θ hθ ↦
      (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne')
  have hode : ∀ θ ∈ Ioo 0 Real.pi,
      Real.sin θ ^ 2 + Real.sin θ * deriv (deriv Real.sin) θ +
        (a - 1) * (Real.sin θ ^ 2 + deriv Real.sin θ ^ 2 - 1) = 0 := by
    intro θ _
    rw [Real.deriv_sin, Real.deriv_cos]
    linear_combination (a - 1) * Real.sin_sq_add_cos_sq θ
  have hu_pol : ∀ r > 0, ∀ θ ∈ Ioo 0 Real.pi,
      solHalfPlane a (polarPoint r θ) = r ^ a * g θ := by
    intro r hr θ hθ
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    rw [solHalfPlane_apply, polarPoint_apply_one, max_eq_right (mul_pos hr hsin).le,
      Real.mul_rpow hr.le hsin.le]
    dsimp [g]; ring
  have hγ2 : γ < 2 := (div_lt_iff₀ ha).mpr (by linarith)
  have ha_eq : a = 2 / (2 - γ) := by dsimp [γ]; field_simp [ha.ne']; ring
  exact lemma_3_1_backward ha hS_open hu_pol hg_pos hy_eq hg_cd hγ2 ha_eq hode x
    (hpol_eq ▸ hx)

/-- Boundary regularity `\eqref{LA23ureg}` for `solHalfPlane a`: `(u)^{1/a} ∈ C^ξ(\overline{S})`
for all `ξ > 0` on every connected component `S` of `(B_2 \ B_{1/2}) ∩ {u > 0}`. -/
theorem isFracContDiffOn_solHalfPlane {a : ℝ} (ha : 0 < a)
    {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ (Metric.ball 0 2 \ Metric.ball 0 (1 / 2)) ∩ {x | 0 < solHalfPlane a x})
    {ξ : ℝ} (hξ : 0 < ξ) :
    IsFracContDiffOn ξ (fun x ↦ solHalfPlane a x ^ (1 / a))
      (closure (connectedComponentIn
        ((Metric.ball 0 2 \ Metric.ball 0 (1 / 2)) ∩ {x | 0 < solHalfPlane a x}) x₀)) := by
  have hinter : (Metric.ball 0 2 \ Metric.ball 0 (1 / 2)) ∩ {x | 0 < solHalfPlane a x} =
      annulus2 ∩ {x | 0 < (1 : ℝ) * x 1} := by
    rw [pos_set_solHalfPlane ha]; simp only [one_mul]; rfl
  rw [hinter, (isPreconnected_halfAnnulus 1 (Or.inl rfl)).connectedComponentIn (hinter ▸ hx₀),
    closure_halfAnnulus 1 (Or.inl rfl)]
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (Real.sqrt 2 / a) * x 1
  have hg_cd : ContDiffOn ℝ ∞ g Set.univ :=
    contDiffOn_const.mul (contDiff_coord 1).contDiffOn
  refine isFracContDiffOn_of_eqOn_contDiffOn_infty (subset_univ _) (isCompact_closedHalfAnnulus 1)
    (uniqueDiffOn_closedHalfAnnulus 1 (Or.inl rfl)) isOpen_univ hg_cd (fun x hx ↦ ?_) hξ.le
  have hx1 : 0 ≤ x 1 := by simpa using hx.2
  dsimp [g]
  rw [solHalfPlane_apply, max_eq_right hx1,
    Real.mul_rpow (div_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg ha.le _))
      (Real.rpow_nonneg hx1 _),
    Real.div_rpow (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg ha.le _),
    ← Real.rpow_mul zero_le_two, ← Real.rpow_mul ha.le, ← Real.rpow_mul hx1,
    mul_one_div_cancel ha.ne', Real.rpow_one, Real.rpow_one,
    show a / 2 * (1 / a) = 1 / 2 by field_simp, ← Real.sqrt_eq_rpow]

/-- Two-half-plane solution `[iii]`:
`u(x) = (2^{a/2} / a^a) |x_2|^a`. -/
noncomputable def solTwoHalfPlane (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (2 ^ (a / 2) / a ^ a) * |x 1| ^ a

/-- Definitional unfolding of `solTwoHalfPlane`. -/
theorem solTwoHalfPlane_def (a : ℝ) :
    solTwoHalfPlane a = fun x ↦ (2 ^ (a / 2) / a ^ a) * |x 1| ^ a := by rfl

/-- Pointwise evaluation of `solTwoHalfPlane`. -/
@[simp] theorem solTwoHalfPlane_apply (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    solTwoHalfPlane a x = (2 ^ (a / 2) / a ^ a) * |x 1| ^ a := by rfl

/-- Continuity of `solTwoHalfPlane a` on `ℝ²` for `a ≥ 0`. -/
theorem continuous_solTwoHalfPlane {a : ℝ} (ha : 0 ≤ a) : Continuous (solTwoHalfPlane a) :=
  continuous_const.mul
    (((EuclideanSpace.proj (1 : Fin 2)).continuous.abs).rpow_const fun _ ↦ Or.inr ha)

/-- Nonnegativity of `solTwoHalfPlane a` for `a ≥ 0`. -/
theorem solTwoHalfPlane_nonneg {a : ℝ} (ha : 0 ≤ a) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ solTwoHalfPlane a x :=
  mul_nonneg (div_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg ha _))
    (Real.rpow_nonneg (abs_nonneg _) a)

/-- Positive `a`-homogeneity of `solTwoHalfPlane a`. -/
theorem solTwoHalfPlane_smul (a : ℝ) {r : ℝ} (hr : 0 ≤ r) (x : EuclideanSpace ℝ (Fin 2)) :
    solTwoHalfPlane a (r • x) = r ^ a * solTwoHalfPlane a x := by
  rw [solTwoHalfPlane_apply, solTwoHalfPlane_apply, PiLp.smul_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg hr, Real.mul_rpow hr (abs_nonneg _)]
  ring

/-- Nontriviality of `solTwoHalfPlane a` for `a > 0`. -/
theorem solTwoHalfPlane_nontrivial {a : ℝ} (ha : 0 < a) : ∃ x, solTwoHalfPlane a x ≠ 0 :=
  ⟨vec2 0 1, by
    rw [solTwoHalfPlane_apply, vec2_apply_one, abs_one, Real.one_rpow, mul_one]
    exact (div_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.rpow_pos_of_pos ha _)).ne'⟩

/-- Positivity set `{x | 0 < solTwoHalfPlane a x} = {x | x 1 ≠ 0}` for `a > 0`. -/
theorem pos_set_solTwoHalfPlane {a : ℝ} (ha : 0 < a) :
    {x : EuclideanSpace ℝ (Fin 2) | 0 < solTwoHalfPlane a x} = {x | x 1 ≠ 0} := by
  ext x
  simp only [mem_ofPred_eq, solTwoHalfPlane_apply, ne_eq]
  have hC : 0 < (2 : ℝ) ^ (a / 2) / a ^ a :=
    div_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.rpow_pos_of_pos ha _)
  constructor
  · intro h hx
    rw [hx, abs_zero, Real.zero_rpow ha.ne', mul_zero] at h
    exact lt_irrefl 0 h
  · intro hx
    exact mul_pos hC (Real.rpow_pos_of_pos (abs_pos.mpr hx) a)

/-- Smoothness `ContDiffOn ℝ 2` of `solTwoHalfPlane a` on `{x | x 1 ≠ 0}`. -/
theorem contDiffOn_solTwoHalfPlane (a : ℝ) :
    ContDiffOn ℝ 2 (solTwoHalfPlane a) {x : EuclideanSpace ℝ (Fin 2) | x 1 ≠ 0} := by
  have hcd : ContDiffOn ℝ 2
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ ((2 : ℝ) ^ (a / 2) / a ^ a) * |x 1| ^ a)
      {x | x 1 ≠ 0} :=
    contDiffOn_const.mul
      ((((contDiff_coord 1).of_le (by simp)).contDiffOn.abs
        (fun _ hx ↦ hx)).rpow_const_of_ne fun _ hx ↦ abs_ne_zero.mpr hx)
  exact hcd.congr fun x _ ↦ (solTwoHalfPlane_apply a x).symm

/-- Reflection invariance of `solTwoHalfPlane a`:
`solTwoHalfPlane a ∘ refl2D = solTwoHalfPlane a`. -/
theorem solTwoHalfPlane_comp_refl2D (a : ℝ) :
    solTwoHalfPlane a ∘ refl2D = solTwoHalfPlane a := by
  ext x; simp [solTwoHalfPlane_apply]

/-- PDE satisfaction for `solTwoHalfPlane a` (`a > 0`, `γ = 2(a - 1) / a`):
`Δ (solTwoHalfPlane a) x = γ * solTwoHalfPlane a x ^ (γ - 1)` on `{x | x 1 ≠ 0}`. -/
theorem laplacian_solTwoHalfPlane {a : ℝ} (ha : 0 < a)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ {x : EuclideanSpace ℝ (Fin 2) | x 1 ≠ 0}) :
    let γ := 2 * (a - 1) / a
    Δ (solTwoHalfPlane a) x = γ * solTwoHalfPlane a x ^ (γ - 1) := by
  intro γ
  have hup_open : IsOpen {y : EuclideanSpace ℝ (Fin 2) | 0 < y 1} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hup_eq : ∀ y ∈ {y : EuclideanSpace ℝ (Fin 2) | 0 < y 1},
      solTwoHalfPlane a y = solHalfPlane a y := fun y hy ↦ by
    rw [solTwoHalfPlane_apply, solHalfPlane_apply, abs_of_pos hy, max_eq_right hy.le]
  rcases lt_or_gt_of_ne (mem_ofPred_eq.mp hx) with hneg | hpos
  · have hrx : refl2D x ∈ {y : EuclideanSpace ℝ (Fin 2) | 0 < y 1} := by
      simp [refl2D_apply_one, hneg]
    have hcongr : Δ (solTwoHalfPlane a) (refl2D x) = Δ (solHalfPlane a) (refl2D x) :=
      (laplacian_congr_nhds (Filter.eventually_of_mem (hup_open.mem_nhds hrx) hup_eq)).eq_of_nhds
    have hrefl : Δ (solTwoHalfPlane a) x = Δ (solTwoHalfPlane a) (refl2D x) := by
      have h1 := congrFun (laplacian_comp_refl2D (solTwoHalfPlane a)) x
      rw [solTwoHalfPlane_comp_refl2D] at h1
      exact h1
    rw [hrefl, hcongr, laplacian_solHalfPlane ha hrx]
    dsimp [γ]
    simp [solHalfPlane_apply, solTwoHalfPlane_apply, abs_of_neg hneg,
      max_eq_right (neg_pos.mpr hneg).le]
  · have hcongr : Δ (solTwoHalfPlane a) x = Δ (solHalfPlane a) x :=
      (laplacian_congr_nhds (Filter.eventually_of_mem (hup_open.mem_nhds hpos) hup_eq)).eq_of_nhds
    rw [hcongr, laplacian_solHalfPlane ha hpos, hup_eq x hpos]

/-- Boundary regularity `\eqref{LA23ureg}` for `solTwoHalfPlane a`: `(u)^{1/a} ∈ C^ξ(\overline{S})`
for all `ξ > 0` on every connected component `S` of `(B_2 \ B_{1/2}) ∩ {u > 0}`. -/
theorem isFracContDiffOn_solTwoHalfPlane {a : ℝ} (ha : 0 < a)
    {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ (Metric.ball 0 2 \ Metric.ball 0 (1 / 2)) ∩ {x | 0 < solTwoHalfPlane a x})
    {ξ : ℝ} (hξ : 0 < ξ) :
    IsFracContDiffOn ξ (fun x ↦ solTwoHalfPlane a x ^ (1 / a))
      (closure (connectedComponentIn
        ((Metric.ball 0 2 \ Metric.ball 0 (1 / 2)) ∩ {x | 0 < solTwoHalfPlane a x}) x₀)) := by
  let F := (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 \ Metric.ball 0 (1 / 2)) ∩
    {x | 0 < solTwoHalfPlane a x}
  have hx₀_ne : x₀ 1 ≠ 0 := by
    have h0 : x₀ ∈ {x : EuclideanSpace ℝ (Fin 2) | 0 < solTwoHalfPlane a x} := hx₀.2
    rw [pos_set_solTwoHalfPlane ha] at h0
    exact mem_ofPred_eq.mp h0
  have hcomp (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) (hxsgn : 0 < sgn * x₀ 1) :
      connectedComponentIn F x₀ = annulus2 ∩ {x | 0 < sgn * x 1} := by
    have hsgn_ne : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
    have hsub1 : annulus2 ∩ {x | 0 < sgn * x 1} ⊆ F := fun x ⟨hxA, hxp⟩ ↦ by
      refine ⟨hxA, ?_⟩
      change x ∈ {y : EuclideanSpace ℝ (Fin 2) | 0 < solTwoHalfPlane a y}
      rw [pos_set_solTwoHalfPlane ha]
      intro h0
      have hxp' : 0 < sgn * x 1 := mem_ofPred_eq.mp hxp
      simp [h0] at hxp'
    have hsub_cc : annulus2 ∩ {x | 0 < sgn * x 1} ⊆ connectedComponentIn F x₀ :=
      (isPreconnected_halfAnnulus sgn hsgn).subset_connectedComponentIn ⟨hx₀.1, hxsgn⟩ hsub1
    have hU_open : IsOpen {x : EuclideanSpace ℝ (Fin 2) | 0 < sgn * x 1} :=
      isOpen_lt continuous_const ((EuclideanSpace.proj (1 : Fin 2)).continuous.const_mul sgn)
    have hV_open : IsOpen {x : EuclideanSpace ℝ (Fin 2) | sgn * x 1 < 0} :=
      isOpen_lt ((EuclideanSpace.proj (1 : Fin 2)).continuous.const_mul sgn) continuous_const
    have hdisj : Disjoint {x : EuclideanSpace ℝ (Fin 2) | 0 < sgn * x 1} {x | sgn * x 1 < 0} :=
      Set.disjoint_left.mpr fun x h1 h2 ↦
        lt_asymm (mem_ofPred_eq.mp h1) (mem_ofPred_eq.mp h2)
    have hcov : connectedComponentIn F x₀ ⊆
        {x : EuclideanSpace ℝ (Fin 2) | 0 < sgn * x 1} ∪ {x | sgn * x 1 < 0} := by
      intro x hx
      have hxF := connectedComponentIn_subset F x₀ hx
      have hx2 : x ∈ {y : EuclideanSpace ℝ (Fin 2) | 0 < solTwoHalfPlane a y} := hxF.2
      rw [pos_set_solTwoHalfPlane ha] at hx2
      have hxne : x 1 ≠ 0 := mem_ofPred_eq.mp hx2
      rcases lt_or_gt_of_ne (mul_ne_zero hsgn_ne hxne) with h | h
      · exact Or.inr h
      · exact Or.inl h
    have hsub_left : connectedComponentIn F x₀ ⊆ {x | 0 < sgn * x 1} :=
      isPreconnected_connectedComponentIn.subset_left_of_subset_union hU_open hV_open hdisj hcov
        ⟨x₀, mem_connectedComponentIn hx₀, hxsgn⟩
    exact Subset.antisymm (fun x hx ↦ ⟨(connectedComponentIn_subset F x₀ hx).1, hsub_left hx⟩)
      hsub_cc
  rcases lt_or_gt_of_ne hx₀_ne with hx_neg | hx_pos
  · have hcc := hcomp (-1) (Or.inr rfl) (by linarith)
    rw [hcc, closure_halfAnnulus (-1) (Or.inr rfl)]
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -(Real.sqrt 2 / a) * x 1
    have hg_cd : ContDiffOn ℝ ∞ g Set.univ :=
      contDiffOn_const.mul (contDiff_coord 1).contDiffOn
    refine isFracContDiffOn_of_eqOn_contDiffOn_infty (subset_univ _)
      (isCompact_closedHalfAnnulus (-1)) (uniqueDiffOn_closedHalfAnnulus (-1) (Or.inr rfl))
      isOpen_univ hg_cd (fun x hx ↦ ?_) hξ.le
    have hx1 : x 1 ≤ 0 := by simpa using hx.2
    dsimp [g]
    rw [solTwoHalfPlane_apply, abs_of_nonpos hx1,
      Real.mul_rpow (div_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg ha.le _))
        (Real.rpow_nonneg (neg_nonneg.mpr hx1) _),
      Real.div_rpow (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg ha.le _),
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul ha.le, ← Real.rpow_mul (neg_nonneg.mpr hx1),
      mul_one_div_cancel ha.ne', Real.rpow_one, Real.rpow_one,
      show a / 2 * (1 / a) = 1 / 2 by field_simp, ← Real.sqrt_eq_rpow]
    ring
  · have hcc := hcomp 1 (Or.inl rfl) (by linarith)
    rw [hcc, closure_halfAnnulus 1 (Or.inl rfl)]
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (Real.sqrt 2 / a) * x 1
    have hg_cd : ContDiffOn ℝ ∞ g Set.univ :=
      contDiffOn_const.mul (contDiff_coord 1).contDiffOn
    refine isFracContDiffOn_of_eqOn_contDiffOn_infty (subset_univ _)
      (isCompact_closedHalfAnnulus 1) (uniqueDiffOn_closedHalfAnnulus 1 (Or.inl rfl))
      isOpen_univ hg_cd (fun x hx ↦ ?_) hξ.le
    have hx1 : 0 ≤ x 1 := by simpa using hx.2
    dsimp [g]
    rw [solTwoHalfPlane_apply, abs_of_nonneg hx1,
      Real.mul_rpow (div_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg ha.le _))
        (Real.rpow_nonneg hx1 _),
      Real.div_rpow (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg ha.le _),
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul ha.le, ← Real.rpow_mul hx1,
      mul_one_div_cancel ha.ne', Real.rpow_one, Real.rpow_one,
      show a / 2 * (1 / a) = 1 / 2 by field_simp, ← Real.sqrt_eq_rpow]

/-! ### Explicit Solution [iv]: Resonance Cone Solution -/

/-- Resonance cone solution `[iv]`:
`u(x) = 2^{3/4} √(max 0 (x_2 - c x_1 + c |x|))`, extended continuously by `0` outside
`\mathcal{C}_c`. -/
noncomputable def solCone (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (2 : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt (max 0 (x 1 - c * x 0 + c * ‖x‖))

/-- Definitional unfolding of `solCone`. -/
theorem solCone_def (c : ℝ) :
    solCone c = fun x ↦ (2 : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt (max 0 (x 1 - c * x 0 + c * ‖x‖)) := by
  rfl

/-- Pointwise evaluation of `solCone`. -/
@[simp] theorem solCone_apply (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    solCone c x = (2 : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt (max 0 (x 1 - c * x 0 + c * ‖x‖)) := by
  rfl

/-- Continuity of `solCone c` on `ℝ²`. -/
theorem continuous_solCone (c : ℝ) : Continuous (solCone c) :=
  continuous_const.mul
    ((continuous_const.max (((EuclideanSpace.proj (1 : Fin 2)).continuous.sub
      ((EuclideanSpace.proj (0 : Fin 2)).continuous.const_mul c)).add
      (continuous_norm.const_mul c))).sqrt)

/-- Nonnegativity of `solCone c` on `ℝ²`. -/
theorem solCone_nonneg (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ solCone c x :=
  mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.sqrt_nonneg _)

/-- Positive `(1 / 2)`-homogeneity of `solCone c`. -/
theorem solCone_smul (c : ℝ) {r : ℝ} (hr : 0 ≤ r) (x : EuclideanSpace ℝ (Fin 2)) :
    solCone c (r • x) = r ^ (1 / 2 : ℝ) * solCone c x := by
  rw [solCone_apply, solCone_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
    norm_smul, Real.norm_of_nonneg hr,
    show r * x 1 - c * (r * x 0) + c * (r * ‖x‖) = r * (x 1 - c * x 0 + c * ‖x‖) by ring,
    ← mul_zero r, ← mul_max_of_nonneg _ _ hr, mul_zero, Real.sqrt_mul hr, Real.sqrt_eq_rpow]
  ring

/-- Nontriviality of `solCone c` for every `c : ℝ`. -/
theorem solCone_nontrivial (c : ℝ) : ∃ x, solCone c x ≠ 0 := by
  let t : ℝ := 1 / (2 * (|c| + 1))
  have ht0 : 0 < t := by positivity
  let x := vec2 (1 - t ^ 2) (2 * t)
  have hx_norm : ‖x‖ = 1 + t ^ 2 := by
    have hsq : ‖x‖ ^ 2 = (1 + t ^ 2) ^ 2 := by rw [norm_vec2_sq]; ring
    nlinarith [norm_nonneg x]
  have hct : |c * t| < 1 / 2 := by
    rw [abs_mul, abs_of_pos ht0]
    dsimp [t]
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    linarith [abs_nonneg c]
  have harg : 0 < x 1 - c * x 0 + c * ‖x‖ := by
    rw [hx_norm, vec2_apply_one, vec2_apply_zero,
      show 2 * t - c * (1 - t ^ 2) + c * (1 + t ^ 2) = 2 * t * (1 + c * t) by ring]
    exact mul_pos (by positivity) (by linarith [(abs_lt.mp hct).1])
  refine ⟨x, ?_⟩
  rw [solCone_apply, max_eq_right harg.le]
  exact (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.sqrt_pos.mpr harg)).ne'

/-- Positivity set `{x | 0 < solCone c x} = coneC c` for `c ≠ 0`. -/
theorem pos_set_solCone {c : ℝ} (hc : c ≠ 0) :
    {x : EuclideanSpace ℝ (Fin 2) | 0 < solCone c x} = coneC c := by
  ext x
  rw [mem_ofPred_eq, solCone_apply, mem_coneC_iff hc]
  constructor
  · intro h
    have hs : 0 < Real.sqrt (max 0 (x 1 - c * x 0 + c * ‖x‖)) :=
      pos_of_mul_pos_right h (Real.rpow_nonneg zero_le_two _)
    have hm : 0 < max 0 (x 1 - c * x 0 + c * ‖x‖) := Real.sqrt_pos.mp hs
    by_contra! hle
    rw [max_eq_left hle] at hm
    exact lt_irrefl 0 hm
  · intro h
    rw [max_eq_right h.le]
    exact mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.sqrt_pos.mpr h)

/-- Vanishing of `solCone c` on `frontier (coneC c)` for `c ≠ 0`. -/
theorem solCone_eq_zero_on_frontier {c : ℝ} (hc : c ≠ 0) :
    ∀ x ∈ frontier (coneC c), solCone c x = 0 := by
  intro x hx
  rw [solCone_apply, eq_zero_on_frontier_coneC hc x hx, max_self, Real.sqrt_zero, mul_zero]

/-- Polar expression of `solCone c` on `coneC c` via `upsilon (1 / 2) (2 * c)` for `c ≠ 0`. -/
theorem solCone_polarPoint {c : ℝ} (hc : c ≠ 0) {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Ioo 0 (coneOpening c)) :
    solCone c (polarPoint r θ) =
      (2 : ℝ) ^ (3 / 4 : ℝ) * r ^ (1 / 2 : ℝ) * upsilon (1 / 2) (2 * c) θ ^ (1 / 2 : ℝ) := by
  have hθ' : θ ∈ Icc 0 (2 * tStar (1 / 2) (2 * c)) := by
    rw [two_mul_tStar_one_half_eq_coneOpening hc]; exact ⟨hθ.1.le, hθ.2.le⟩
  have hups := upsilon_one_half (2 * c) hθ'
  rw [show 2 * c / 2 = c by ring] at hups
  have hpos_ups : 0 < Real.sin θ + c * (1 - Real.cos θ) := by
    rw [← hups]
    exact upsilon_pos (by norm_num) (by norm_num) (fun h ↦ absurd h (by norm_num))
      ⟨hθ.1, (two_mul_tStar_one_half_eq_coneOpening hc).symm ▸ hθ.2⟩
  rw [solCone_apply, polarPoint_apply_one, polarPoint_apply_zero, norm_polarPoint hr.le,
    show r * Real.sin θ - c * (r * Real.cos θ) + c * r =
      r * (Real.sin θ + c * (1 - Real.cos θ)) by ring,
    max_eq_right (mul_pos hr hpos_ups).le, Real.sqrt_mul hr.le,
    Real.sqrt_eq_rpow r, Real.sqrt_eq_rpow (Real.sin θ + c * (1 - Real.cos θ)), ← hups]
  ring

/-- Interior `C^2` regularity of `solCone c` on `coneC c` for `c ≠ 0`. -/
theorem contDiffOn_solCone {c : ℝ} (hc : c ≠ 0) : ContDiffOn ℝ 2 (solCone c) (coneC c) := by
  have hnorm_sq : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) := by
    rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) = fun x ↦ ⟪x, x⟫_ℝ from
      funext fun x ↦ (real_inner_self_eq_norm_sq x).symm]
    exact contDiff_id.inner ℝ contDiff_id
  have hnorm_cd : ContDiffOn ℝ 2 (norm : EuclideanSpace ℝ (Fin 2) → ℝ) (coneC c) := by
    refine (hnorm_sq.contDiffOn.sqrt fun x hx ↦ ?_).congr fun x _ ↦
      (Real.sqrt_sq (norm_nonneg x)).symm
    rw [mem_coneC_iff_polarSector, mem_polarSector] at hx
    rcases hx with ⟨r, hr, θ, _, rfl⟩
    rw [norm_polarPoint hr.le]; positivity
  have harg_cd : ContDiffOn ℝ 2
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 - c * x 0 + c * ‖x‖) (coneC c) :=
    (((contDiff_coord 1).of_le (by simp)).contDiffOn.sub
      (contDiffOn_const.mul ((contDiff_coord 0).of_le (by simp)).contDiffOn)).add
      (contDiffOn_const.mul hnorm_cd)
  refine ((contDiffOn_const (c := (2 : ℝ) ^ (3 / 4 : ℝ))).mul
      (harg_cd.sqrt fun x hx ↦ ((mem_coneC_iff hc).mp hx).ne')).congr fun x hx ↦ ?_
  rw [solCone_apply, max_eq_right ((mem_coneC_iff hc).mp hx).le]

/-- Resonance PDE satisfaction (`a = 1/2, γ = -2`): for `c ≠ 0` and `x ∈ coneC c`,
`Δ (solCone c) x = (-2 : ℝ) * solCone c x ^ (-3 : ℝ)`. -/
theorem laplacian_solCone {c : ℝ} (hc : c ≠ 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ coneC c) :
    Δ (solCone c) x = (-2 : ℝ) * solCone c x ^ (-3 : ℝ) := by
  have hS_open : IsOpen (Ioo 0 (coneOpening c)) := isOpen_Ioo
  let y : ℝ → ℝ := upsilon (1 / 2) (2 * c)
  let g : ℝ → ℝ := fun θ ↦ (2 : ℝ) ^ (3 / 4 : ℝ) * y θ ^ (1 / 2 : ℝ)
  have ha0 : (0 : ℝ) < 1 / 2 := by norm_num
  have ha1 : (1 / 2 : ℝ) ≠ 1 := by norm_num
  have hm : (1 : ℝ) < 1 / 2 → 0 ≤ 2 * c := fun h ↦ absurd h (by norm_num)
  have hy_pos : ∀ θ ∈ Ioo 0 (coneOpening c), 0 < y θ := fun θ hθ ↦
    upsilon_pos ha0 ha1 hm ⟨hθ.1, (two_mul_tStar_one_half_eq_coneOpening hc).symm ▸ hθ.2⟩
  have hg_pos : ∀ θ ∈ Ioo 0 (coneOpening c), 0 < g θ := fun θ hθ ↦
    mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.rpow_pos_of_pos (hy_pos θ hθ) _)
  have hy_eq : ∀ θ ∈ Ioo 0 (coneOpening c),
      y θ = ((1 / 2 : ℝ) / Real.sqrt 2) * g θ ^ (1 / (1 / 2 : ℝ)) := by
    intro θ hθ
    have hyθ : 0 < y θ := hy_pos θ hθ
    have h2 : (1 / (1 / 2 : ℝ) : ℝ) = 2 := by norm_num
    have hg_sq : g θ ^ (2 : ℝ) = 2 ^ (3 / 2 : ℝ) * y θ := by
      dsimp [g]
      rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hyθ.le _),
        ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hyθ.le]
      norm_num
    have h23 : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add zero_lt_two, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    rw [h2, hg_sq, h23]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [hs2]
  have hg_cd : ContDiffOn ℝ 2 g (Ioo 0 (coneOpening c)) := by
    have hy_cd : ContDiffOn ℝ 2 y (Ioo 0 (coneOpening c)) :=
      (contDiffOn_upsilon ha0 ha1 hm).mono fun θ hθ ↦
        ⟨hθ.1, (two_mul_tStar_one_half_eq_coneOpening hc).symm ▸ hθ.2⟩
    exact contDiffOn_const.mul (hy_cd.rpow_const_of_ne fun θ hθ ↦ (hy_pos θ hθ).ne')
  have hode : ∀ θ ∈ Ioo 0 (coneOpening c),
      y θ ^ 2 + y θ * deriv (deriv y) θ +
        (1 / 2 - 1) * (y θ ^ 2 + deriv y θ ^ 2 - 1) = 0 := fun θ hθ ↦
    upsilon_ode ha0 ha1 hm θ ⟨hθ.1, (two_mul_tStar_one_half_eq_coneOpening hc).symm ▸ hθ.2⟩
  have hu_pol : ∀ r > 0, ∀ θ ∈ Ioo 0 (coneOpening c),
      solCone c (polarPoint r θ) = r ^ (1 / 2 : ℝ) * g θ := fun r hr θ hθ ↦ by
    rw [solCone_polarPoint hc hr hθ]; dsimp [g]; ring
  have hx' : x ∈ polarCone (Ioo 0 (coneOpening c)) := by
    rw [← polarSector_def, ← coneC_def]; exact hx
  simpa [show (-2 : ℝ) - 1 = -3 by norm_num] using
    lemma_3_1_backward ha0 hS_open hu_pol hg_pos hy_eq hg_cd (γ := -2) (by norm_num)
      (by norm_num) hode x hx'

end Papers.arxiv_2203_11663
