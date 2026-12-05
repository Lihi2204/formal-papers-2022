module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. E. Chorfi, G. El Guermai, L. Maniar, W.
   Zouhair, "Identification of source terms in wave equation with dynamic boundary conditions",
   arXiv:2201.00580, https://arxiv.org/abs/2201.00580, DOI: https://doi.org/10.1002/mma.8556.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.BoundaryControl
public import PaperLib.Analysis.Semigroups.Duhamel

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Semigroups.Generator.Closed

/-!
# Pazy Theorem 4.2.4: `C¹` Inhomogeneous Duhamel Regularity

Proves that for any strongly continuous semigroup `S` on a real Banach space `X`, any initial
state `x ∈ S.domain`, and any forcing `g ∈ C¹([0, T]; X)` (`0 ≤ T`), the Duhamel trajectory
`t ↦ S.duhamel g x t` is differentiable within `[0, T]` with derivative
`S(t)(A x) + S(t)(g 0) + S.duhamel g' 0 t`, takes values in `S.generator.domain`, and forms a
classical solution `IsInhomogeneousClassicalSolutionOn S.generator T g x (S.duhamel g x)`.

## Main declarations

* `Papers.arxiv_2201_00580.zeroControlBCO`: trivial boundary-control wrapper around `S`.
* `Papers.arxiv_2201_00580.duhamel_hasDerivWithinAt_of_c1`: derivative of `S.duhamel g x`.
* `Papers.arxiv_2201_00580.duhamel_isInhomogeneousClassicalSolutionOn_of_c1`: Pazy Thm 4.2.4.

## Source correspondence

* `Identification_wave_arxiv_v1.tex` (`sec2`, L126–L132):
  classical solvability criterion (`C¹` forcing) for the abstract Cauchy problem `(ACP)`.

## Formalization Notes

* None in the general semigroup regularity result itself; its `C¹` forcing hypothesis fixes the
  overclaim in Section 2 Proposition (a) (`L126–L132`).
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped Topology

namespace Papers.arxiv_2201_00580

open TauCeti TauCeti.Semigroups SemigroupTheory

theorem linearPMap_congr_apply {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] {A B : X →ₗ.[ℝ] Y} (h : A = B)
    {x y : X} (hx : x ∈ A.domain) (hy : y ∈ B.domain) (hxy : x = y) :
    A ⟨x, hx⟩ = B ⟨y, hy⟩ := by
  subst h hxy
  rfl

private def zeroBop (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    X →ₗ.[ℝ] (Fin 0 → ℝ) where
  domain := ⊤
  toFun := 0

section PazyClassical

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
private lemma zeroBop_generator_eq (S : StronglyContinuousSemigroup X) :
    S.generator = S.generator.domRestrict (Submodule.map S.generator.domain.subtype
      (LinearMap.ker ((zeroBop X).toFun.comp
        (Submodule.inclusion (le_top : S.generator.domain ≤ (zeroBop X).domain))))) := by
  refine LinearPMap.ext ?_ fun x hx hy ↦ ?_
  · rw [LinearPMap.domRestrict_domain]
    have hker : LinearMap.ker ((zeroBop X).toFun.comp
        (Submodule.inclusion (le_top : S.generator.domain ≤ (zeroBop X).domain))) = ⊤ := by
      ext y
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, zeroBop, LinearMap.zero_apply,
        Submodule.mem_top]
    have hmap : Submodule.map S.generator.domain.subtype ⊤ = S.generator.domain := by
      ext y
      simp only [Submodule.mem_map, Submodule.mem_top, Submodule.coe_subtype,
        true_and, Subtype.exists]
      exact ⟨fun ⟨a, ha, hya⟩ ↦ hya ▸ ha, fun h ↦ ⟨y, h, rfl⟩⟩
    rw [hker, hmap, inf_idem]
  · rfl

/-- Trivial boundary-control operator with zero boundary space `Fin 0 → ℝ` wrapping a strongly
continuous semigroup `S`. -/
def zeroControlBCO (S : StronglyContinuousSemigroup X) :
    BoundaryControlOperator X (Fin 0 → ℝ) :=
  BoundaryControlOperator.ofIsClosed
    S.generator S.isClosed_generator (zeroBop X) le_top S (zeroBop_generator_eq S)
    0 (fun _ ↦ S.generator.domain.zero_mem) (fun u ↦ Subsingleton.elim _ u)

@[simp]
theorem zeroControlBCO_Amax (S : StronglyContinuousSemigroup X) :
    (zeroControlBCO S).Amax = S.generator :=
  BoundaryControlOperator.ofIsClosed_Amax _ _ _ _ _ _ _ _ _

@[simp]
theorem zeroControlBCO_S (S : StronglyContinuousSemigroup X) :
    (zeroControlBCO S).S = S :=
  BoundaryControlOperator.ofIsClosed_S _ _ _ _ _ _ _ _ _

@[simp]
theorem zeroControlBCO_D₀ (S : StronglyContinuousSemigroup X) :
    (zeroControlBCO S).D₀ = 0 :=
  BoundaryControlOperator.ofIsClosed_D₀ _ _ _ _ _ _ _ _ _

@[simp]
theorem zeroControlBCO_opD₀ (S : StronglyContinuousSemigroup X) :
    (zeroControlBCO S).opD₀ = 0 := by
  ext1 u
  rw [BoundaryControlOperator.opD₀_apply, zero_apply]
  have hz : (zeroControlBCO S).Amax ⟨(zeroControlBCO S).D₀ u, (zeroControlBCO S).D₀_mem_domain u⟩ =
      S.generator (0 : S.generator.domain) :=
    linearPMap_congr_apply (zeroControlBCO_Amax S) ((zeroControlBCO S).D₀_mem_domain u)
      S.generator.domain.zero_mem (by simp [zeroControlBCO_D₀])
  rw [hz, S.generator.map_zero]

theorem bco_bivpMildSolution_eq_duhamel (S : StronglyContinuousSemigroup X)
    (g : ℝ → X) (x : X) (t : ℝ) :
    (zeroControlBCO S).bivpMildSolution g 0 0 x t = S.duhamel g x t := by
  rw [BoundaryControlOperator.bivpMildSolution_apply, StronglyContinuousSemigroup.duhamel_apply]
  simp only [Pi.zero_apply, zeroControlBCO_D₀, zeroControlBCO_S, zeroControlBCO_opD₀,
    zero_apply, sub_zero, add_zero, zero_add]

omit [CompleteSpace X] in
private lemma norm_slope_sub_le_of_bound {T η : ℝ} {g g' : ℝ → X}
    (hderiv : ∀ τ ∈ Icc 0 T, HasDerivWithinAt g (g' τ) (Icc 0 T) τ)
    {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hne : a ≠ b)
    (hη : ∀ x ∈ uIcc a b, ‖g' x - g' b‖ ≤ η) :
    ‖(a - b)⁻¹ • (g a - g b) - g' b‖ ≤ η := by
  have hsub : uIcc a b ⊆ Icc 0 T := uIcc_subset_Icc ha hb
  have hψ : ∀ x ∈ uIcc a b,
      HasDerivWithinAt (fun y ↦ g y - y • g' b) (g' x - g' b) (uIcc a b) x := fun x hx ↦
    ((hderiv x (hsub hx)).mono hsub).sub
      (by simpa using (hasDerivWithinAt_id x (uIcc a b)).smul_const (g' b))
  have hmvt := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hψ hη
    right_mem_uIcc left_mem_uIcc
  have hdiff : (g a - a • g' b) - (g b - b • g' b) = (g a - g b) - (a - b) • g' b := by
    rw [sub_smul]; abel
  rw [hdiff, Real.norm_eq_abs] at hmvt
  have hpos : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hne)
  have heq : (a - b)⁻¹ • (g a - g b) - g' b = (a - b)⁻¹ • ((g a - g b) - (a - b) • g' b) := by
    symm; rw [smul_sub, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne), one_smul]
  rw [heq, norm_smul, Real.norm_eq_abs, abs_inv]
  calc |a - b|⁻¹ * ‖(g a - g b) - (a - b) • g' b‖
      ≤ |a - b|⁻¹ * (η * |a - b|) := mul_le_mul_of_nonneg_left hmvt (by positivity)
    _ = η := by field_simp [hpos.ne']

private lemma intervalIntegrable_realOperator_sub {T : ℝ}
    (S : StronglyContinuousSemigroup X) {h : ℝ → X}
    (hh : ContinuousOn h (Icc 0 T)) {r a b : ℝ} (hr : r ∈ Icc 0 T)
    (ha : a ∈ Icc 0 r) (hb : b ∈ Icc 0 r) :
    IntervalIntegrable (fun τ ↦ S.realOperator τ (h (r - τ))) volume a b :=
  (S.continuousOn_realOperator_apply continuousOn_id
    (hh.comp (continuousOn_const.sub continuousOn_id) fun τ hτ ↦ by
      have hτ' : τ ∈ Icc 0 r := uIcc_subset_Icc ha hb hτ
      exact ⟨sub_nonneg.2 hτ'.2, by dsimp; linarith [hτ'.1, hr.2]⟩)).intervalIntegrable

private lemma norm_avg_realOperator_sub_le (S : StronglyContinuousSemigroup X)
    {T t a b c δ ε B : ℝ} (hB : 0 < B)
    (hS : ∀ τ ∈ Icc 0 T, ‖S.realOperator τ‖ ≤ B)
    {g : ℝ → X} (hg : ContinuousOn g (Icc 0 T)) (hab : a ≤ b) (hpos : 0 < δ) (hδT : δ ≤ T)
    (hba : b - a = δ)
    (hg0 : ∀ x ∈ Icc 0 T, |x| ≤ δ → ‖g x - g 0‖ < ε / (6 * B))
    (hSt : ∀ x, |x - t| ≤ δ → ‖S.realOperator x (g 0) - S.realOperator t (g 0)‖ < ε / 6)
    (hτ_prop : ∀ τ ∈ Icc a b, c - τ ∈ Icc 0 δ ∧ |τ - t| ≤ δ)
    (haT : a ∈ Icc 0 T) (hbT : b ∈ Icc 0 T) :
    ‖(δ⁻¹ • ∫ τ in a..b, S.realOperator τ (g (c - τ))) - S.realOperator t (g 0)‖ ≤ ε / 3 := by
  have hconst : S.realOperator t (g 0) = δ⁻¹ • ∫ _τ in a..b, S.realOperator t (g 0) := by
    rw [intervalIntegral.integral_const, hba, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  have hint1 : IntervalIntegrable (fun τ ↦ S.realOperator τ (g (c - τ))) volume a b :=
    (S.continuousOn_realOperator_apply continuousOn_id
      (hg.comp (continuousOn_const.sub continuousOn_id) fun τ hτ ↦ by
        rw [uIcc_of_le hab] at hτ
        exact ⟨(hτ_prop τ hτ).1.1, (hτ_prop τ hτ).1.2.trans hδT⟩)).intervalIntegrable
  rw [hconst, ← smul_sub, ← intervalIntegral.integral_sub hint1 intervalIntegrable_const,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le)]
  have hnorm : ‖∫ τ in a..b, (S.realOperator τ (g (c - τ)) - S.realOperator t (g 0))‖ ≤
      (ε / 3) * |b - a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
    rw [uIoc_of_le hab] at hτ
    have hτ_mem : τ ∈ Icc a b := ⟨hτ.1.le, hτ.2⟩
    have hτT : τ ∈ Icc 0 T := ⟨haT.1.trans hτ.1.le, hτ.2.trans hbT.2⟩
    obtain ⟨hcτ, hτt⟩ := hτ_prop τ hτ_mem
    have h1 := hg0 (c - τ) ⟨hcτ.1, hcτ.2.trans hδT⟩ (by rw [abs_of_nonneg hcτ.1]; exact hcτ.2)
    have h2 := hSt τ hτt
    have hop : ‖S.realOperator τ (g (c - τ) - g 0)‖ ≤ B * ‖g (c - τ) - g 0‖ :=
      ((S.realOperator τ).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hS τ hτT) (norm_nonneg _))
    have hB1 : B * ‖g (c - τ) - g 0‖ ≤ B * (ε / (6 * B)) :=
      mul_le_mul_of_nonneg_left h1.le hB.le
    have hBε : B * (ε / (6 * B)) = ε / 6 := by field_simp [hB.ne']
    calc ‖S.realOperator τ (g (c - τ)) - S.realOperator t (g 0)‖
        ≤ ‖S.realOperator τ (g (c - τ) - g 0)‖ +
            ‖S.realOperator τ (g 0) - S.realOperator t (g 0)‖ := by
          simpa only [map_sub, sub_add_sub_cancel] using
            norm_add_le (S.realOperator τ (g (c - τ)) - S.realOperator τ (g 0))
              (S.realOperator τ (g 0) - S.realOperator t (g 0))
      _ ≤ ε / 6 + ε / 6 := add_le_add (hop.trans (hB1.trans_eq hBε)) h2.le
      _ = ε / 3 := by ring
  calc δ⁻¹ * ‖∫ τ in a..b, (S.realOperator τ (g (c - τ)) - S.realOperator t (g 0))‖
      ≤ δ⁻¹ * ((ε / 3) * |b - a|) := mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = ε / 3 := by rw [abs_of_nonneg (sub_nonneg.2 hab), hba]; field_simp [hpos.ne']

omit [CompleteSpace X] in
private lemma duhamel_zero_eq_change_var (S : StronglyContinuousSemigroup X)
    (g : ℝ → X) {r : ℝ} (hr : 0 ≤ r) :
    S.duhamel g 0 r = ∫ τ in (0 : ℝ)..r, S.realOperator τ (g (r - τ)) := by
  have hch := intervalIntegral.integral_comp_sub_left
    (fun τ ↦ S.realOperator τ (g (r - τ))) r (a := 0) (b := r)
  simp only [sub_zero, sub_self, sub_sub_cancel] at hch
  rw [S.duhamel_apply, map_zero, zero_add, ← intervalIntegral.integral_of_le hr, ← hch]

private lemma duhamel_zero_hasDerivWithinAt_of_c1 (S : StronglyContinuousSemigroup X)
    {T : ℝ} (hT : 0 ≤ T) {g g' : ℝ → X} (hg' : ContinuousOn g' (Icc 0 T))
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (g' t) (Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (S.duhamel g 0) (S.realOperator t (g 0) + S.duhamel g' 0 t) (Icc 0 T) t := by
  have hg : ContinuousOn g (Icc 0 T) := fun τ hτ ↦ (hderiv τ hτ).continuousWithinAt
  obtain ⟨ω, M₀, hb⟩ := S.existsGrowthBound
  have hM₀ : 0 ≤ M₀ := zero_le_one.trans hb.one_le
  let B : ℝ := max 1 (M₀ * Real.exp (max ω 0 * T))
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hS : ∀ τ ∈ Icc 0 T, ‖S.realOperator τ‖ ≤ B := fun τ hτ ↦
    (hb.norm_le_mul_exp_max_zero_mul_of_le hτ.1 hτ.2).trans (le_max_right _ _)
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg'
  have hT1 : 0 < T + 1 := by linarith
  obtain ⟨δ₁, hδ₁, hg0⟩ := Metric.continuousWithinAt_iff.1
    (hg 0 ⟨le_rfl, hT⟩) (ε / (6 * B)) (by positivity)
  obtain ⟨δ₂, hδ₂, hSt⟩ := Metric.continuousAt_iff.1
    (S.continuous_realOperator_apply (g 0)).continuousAt (ε / 6) (by positivity)
  obtain ⟨δ₃, hδ₃, hunif⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hg') (ε / (3 * B * (T + 1))) (by positivity)
  let δ₄ : ℝ := ε / (3 * B * (max M 0 + 1))
  have hδ₄ : 0 < δ₄ := by positivity
  refine ⟨min (min δ₁ δ₂) (min δ₃ δ₄), lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄),
    fun r ⟨hrI, hrne⟩ hdist ↦ ?_⟩
  have hrne' : r ≠ t := hrne
  have hrt1 : |r - t| < δ₁ :=
    (Real.dist_eq r t ▸ hdist).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hrt2 : |r - t| < δ₂ :=
    (Real.dist_eq r t ▸ hdist).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hrt3 : |r - t| < δ₃ :=
    (Real.dist_eq r t ▸ hdist).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrt4 : |r - t| < δ₄ :=
    (Real.dist_eq r t ▸ hdist).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hrt_le_T : |r - t| ≤ T := abs_sub_le_iff.2 ⟨by linarith [hrI.2, ht.1],
    by linarith [ht.2, hrI.1]⟩
  have hbd_end (a b c : ℝ) (hab : a ≤ b) (hba : b - a = |r - t|)
      (hp : ∀ τ ∈ Icc a b, c - τ ∈ Icc 0 |r - t| ∧ |τ - t| ≤ |r - t|)
      (haT : a ∈ Icc 0 T) (hbT : b ∈ Icc 0 T) :
      ‖(|r - t|⁻¹ • ∫ τ in a..b, S.realOperator τ (g (c - τ))) - S.realOperator t (g 0)‖ ≤
        ε / 3 :=
    norm_avg_realOperator_sub_le S hB hS hg hab (abs_pos.2 (sub_ne_zero.2 hrne')) hrt_le_T hba
      (fun x hx hxd ↦ by
        rw [← dist_eq_norm]; exact hg0 hx (by rw [Real.dist_eq, sub_zero]; exact hxd.trans_lt hrt1))
      (fun x hxd ↦ by
        rw [← dist_eq_norm]; exact hSt (by rw [Real.dist_eq]; exact hxd.trans_lt hrt2))
      hp haT hbT
  have hbd_bulk : ∀ m ∈ Icc 0 (min r t),
      ‖∫ τ in (0 : ℝ)..m, S.realOperator τ
        ((r - t)⁻¹ • (g (r - τ) - g (t - τ)) - g' (t - τ))‖ ≤ ε / 3 := fun m hm ↦ by
    have hnorm : ‖∫ τ in (0 : ℝ)..m, S.realOperator τ
        ((r - t)⁻¹ • (g (r - τ) - g (t - τ)) - g' (t - τ))‖ ≤
        (ε / (3 * (T + 1))) * |m - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
      rw [uIoc_of_le hm.1] at hτ
      have hτT : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2.trans ((hm.2.trans (min_le_right r t)).trans ht.2)⟩
      have hτr : r - τ ∈ Icc 0 T :=
        ⟨by linarith [hτ.2, hm.2, min_le_left r t], by linarith [hτ.1, hrI.2]⟩
      have hτt : t - τ ∈ Icc 0 T :=
        ⟨by linarith [hτ.2, hm.2, min_le_right r t], by linarith [hτ.1, ht.2]⟩
      have hsub_eq : r - t = (r - τ) - (t - τ) := by ring
      have hsl := norm_slope_sub_le_of_bound hderiv hτr hτt (fun h ↦ hrne' (by linarith))
        fun x hx ↦ by
          rw [← dist_eq_norm]
          refine (hunif x (uIcc_subset_Icc hτr hτt hx) (t - τ) hτt ?_).le
          rw [Real.dist_eq]; rw [mem_uIcc] at hx
          exact (abs_sub_le_iff.2 (by rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            constructor <;> linarith [le_abs_self (r - t), neg_le_abs (r - t)])).trans_lt hrt3
      rw [hsub_eq]
      calc ‖S.realOperator τ (((r - τ) - (t - τ))⁻¹ • (g (r - τ) - g (t - τ)) - g' (t - τ))‖
          ≤ ‖S.realOperator τ‖ *
              ‖((r - τ) - (t - τ))⁻¹ • (g (r - τ) - g (t - τ)) - g' (t - τ)‖ :=
            (S.realOperator τ).le_opNorm _
        _ ≤ B * (ε / (3 * B * (T + 1))) := mul_le_mul (hS τ hτT) hsl (norm_nonneg _) hB.le
        _ = ε / (3 * (T + 1)) := by field_simp [hB.ne']
    calc ‖∫ τ in (0 : ℝ)..m, _‖
        ≤ (ε / (3 * (T + 1))) * m := by rwa [sub_zero, abs_of_nonneg hm.1] at hnorm
      _ ≤ (ε / (3 * (T + 1))) * (T + 1) := by
          gcongr; linarith [hm.2.trans ((min_le_right r t).trans ht.2)]
      _ = ε / 3 := by field_simp [hT1.ne']
  have hsub_bulk : ∀ m ∈ Icc 0 (min r t),
      (r - t)⁻¹ • ((∫ τ in (0 : ℝ)..m, S.realOperator τ (g (r - τ))) -
        ∫ τ in (0 : ℝ)..m, S.realOperator τ (g (t - τ))) -
        ∫ τ in (0 : ℝ)..m, S.realOperator τ (g' (t - τ)) =
      ∫ τ in (0 : ℝ)..m, S.realOperator τ
        ((r - t)⁻¹ • (g (r - τ) - g (t - τ)) - g' (t - τ)) := fun m hm ↦ by
    have hi_r := intervalIntegrable_realOperator_sub S hg hrI ⟨le_rfl, hrI.1⟩
      ⟨hm.1, hm.2.trans (min_le_left _ _)⟩
    have hi_t := intervalIntegrable_realOperator_sub S hg ht ⟨le_rfl, ht.1⟩
      ⟨hm.1, hm.2.trans (min_le_right _ _)⟩
    have hi_g' := intervalIntegrable_realOperator_sub S hg' ht ⟨le_rfl, ht.1⟩
      ⟨hm.1, hm.2.trans (min_le_right _ _)⟩
    have hi_diff : IntervalIntegrable
        (fun τ ↦ S.realOperator τ ((r - t)⁻¹ • (g (r - τ) - g (t - τ)))) volume 0 m := by
      convert (hi_r.sub hi_t).smul (r - t)⁻¹ using 1
      funext τ; dsimp only [Pi.smul_apply]; rw [← map_sub, ← map_smul]
    rw [← intervalIntegral.integral_sub hi_r hi_t, ← intervalIntegral.integral_smul,
      intervalIntegral.integral_congr (fun τ _ ↦ by rw [← map_sub, ← map_smul]),
      ← intervalIntegral.integral_sub hi_diff hi_g']
    exact intervalIntegral.integral_congr fun τ _ ↦ by rw [← map_sub]
  rw [dist_eq_norm, slope_def_module, duhamel_zero_eq_change_var S g hrI.1,
    duhamel_zero_eq_change_var S g ht.1, duhamel_zero_eq_change_var S g' ht.1]
  rcases lt_or_gt_of_ne hrne' with hlt | hgt
  · have hsplit_g := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_realOperator_sub S hg ht ⟨le_rfl, ht.1⟩ ⟨hrI.1, hlt.le⟩)
      (intervalIntegrable_realOperator_sub S hg ht ⟨hrI.1, hlt.le⟩ ⟨ht.1, le_rfl⟩)
    have hsplit_g' := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_realOperator_sub S hg' ht ⟨le_rfl, ht.1⟩ ⟨hrI.1, hlt.le⟩)
      (intervalIntegrable_realOperator_sub S hg' ht ⟨hrI.1, hlt.le⟩ ⟨ht.1, le_rfl⟩)
    have hneg : -(r - t)⁻¹ = |r - t|⁻¹ := by
      rw [abs_of_neg (sub_neg.2 hlt), ← inv_neg, neg_sub]
    have hdiff_eq : (r - t)⁻¹ • ((∫ τ in (0 : ℝ)..r, S.realOperator τ (g (r - τ))) -
        ∫ τ in (0 : ℝ)..t, S.realOperator τ (g (t - τ))) -
        (S.realOperator t (g 0) + ∫ τ in (0 : ℝ)..t, S.realOperator τ (g' (t - τ))) =
        ((|r - t|⁻¹ • ∫ τ in r..t, S.realOperator τ (g (t - τ))) - S.realOperator t (g 0)) +
        (∫ τ in (0 : ℝ)..r, S.realOperator τ
          ((r - t)⁻¹ • (g (r - τ) - g (t - τ)) - g' (t - τ))) -
        ∫ τ in r..t, S.realOperator τ (g' (t - τ)) := by
      rw [← hsplit_g, ← hsplit_g', ← hsub_bulk r ⟨hrI.1, le_min le_rfl hlt.le⟩,
        sub_add_eq_sub_sub, smul_sub, ← hneg, neg_smul]; abel_nf; module
    rw [hdiff_eq]
    have h1 := hbd_end r t t hlt.le (by rw [abs_of_neg (sub_neg.2 hlt)]; ring) (fun τ hτ ↦
      ⟨⟨sub_nonneg.2 hτ.2, by rw [abs_of_neg (sub_neg.2 hlt)]; linarith [hτ.1]⟩,
       by rw [abs_of_nonpos (sub_nonpos.2 hτ.2), abs_of_neg (sub_neg.2 hlt)]; linarith [hτ.1]⟩)
      hrI ht
    have h2 := hbd_bulk r ⟨hrI.1, le_min le_rfl hlt.le⟩
    have h3 : ‖∫ τ in r..t, S.realOperator τ (g' (t - τ))‖ < ε / 3 := by
      have hle : ‖∫ τ in r..t, S.realOperator τ (g' (t - τ))‖ ≤ B * max M 0 * |t - r| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
          rw [uIoc_of_le hlt.le] at hτ
          have hτT : τ ∈ Icc 0 T := ⟨hrI.1.trans hτ.1.le, hτ.2.trans ht.2⟩
          calc ‖S.realOperator τ (g' (t - τ))‖
              ≤ ‖S.realOperator τ‖ * ‖g' (t - τ)‖ := (S.realOperator τ).le_opNorm _
            _ ≤ B * max M 0 := mul_le_mul (hS τ hτT)
                ((hM (t - τ) ⟨sub_nonneg.2 hτ.2, by linarith [hτ.1, hrI.1, ht.2]⟩).trans
                  (le_max_left _ _))
                (norm_nonneg _) hB.le
      calc ‖∫ τ in r..t, S.realOperator τ (g' (t - τ))‖
          ≤ B * (max M 0 + 1) * |r - t| := by
            have hle' : B * max M 0 * |t - r| ≤ B * (max M 0 + 1) * |r - t| := by
              rw [abs_sub_comm t r]
              nlinarith [hB.le, abs_nonneg (r - t)]
            exact hle.trans hle'
        _ < B * (max M 0 + 1) * δ₄ := by gcongr
        _ = ε / 3 := by
            dsimp only [δ₄]
            have hposm : (0 : ℝ) < max M 0 + 1 := by positivity
            field_simp [hB.ne', hposm.ne']
    calc ‖((|r - t|⁻¹ • ∫ τ in r..t, S.realOperator τ (g (t - τ))) - S.realOperator t (g 0)) +
          (∫ τ in (0 : ℝ)..r,
            S.realOperator τ ((r - t)⁻¹ • (g (r - τ) - g (t - τ)) - g' (t - τ))) -
          ∫ τ in r..t, S.realOperator τ (g' (t - τ))‖
        ≤ ‖((|r - t|⁻¹ • ∫ τ in r..t, S.realOperator τ (g (t - τ))) - S.realOperator t (g 0)) +
            ∫ τ in (0 : ℝ)..r,
              S.realOperator τ ((r - t)⁻¹ • (g (r - τ) - g (t - τ)) - g' (t - τ))‖ +
          ‖∫ τ in r..t, S.realOperator τ (g' (t - τ))‖ := norm_sub_le _ _
      _ ≤ ‖(|r - t|⁻¹ • ∫ τ in r..t, S.realOperator τ (g (t - τ))) - S.realOperator t (g 0)‖ +
          ‖∫ τ in (0 : ℝ)..r,
            S.realOperator τ ((r - t)⁻¹ • (g (r - τ) - g (t - τ)) - g' (t - τ))‖ +
          ‖∫ τ in r..t, S.realOperator τ (g' (t - τ))‖ := add_le_add (norm_add_le _ _) le_rfl
      _ < ε := by linarith
  · have hsplit_g := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_realOperator_sub S hg hrI ⟨le_rfl, hrI.1⟩ ⟨ht.1, hgt.le⟩)
      (intervalIntegrable_realOperator_sub S hg hrI ⟨ht.1, hgt.le⟩ ⟨hrI.1, le_rfl⟩)
    have hdiff_eq : (r - t)⁻¹ • ((∫ τ in (0 : ℝ)..r, S.realOperator τ (g (r - τ))) -
        ∫ τ in (0 : ℝ)..t, S.realOperator τ (g (t - τ))) -
        (S.realOperator t (g 0) + ∫ τ in (0 : ℝ)..t, S.realOperator τ (g' (t - τ))) =
        ((|r - t|⁻¹ • ∫ τ in t..r, S.realOperator τ (g (r - τ))) - S.realOperator t (g 0)) +
        ∫ τ in (0 : ℝ)..t, S.realOperator τ
          ((r - t)⁻¹ • (g (r - τ) - g (t - τ)) - g' (t - τ)) := by
      rw [← hsplit_g, ← hsub_bulk t ⟨ht.1, le_min hgt.le le_rfl⟩, add_sub_right_comm, smul_add,
        abs_of_pos (sub_pos.2 hgt)]; abel
    rw [hdiff_eq]
    have h1 := hbd_end t r r hgt.le (by rw [abs_of_pos (sub_pos.2 hgt)]) (fun τ hτ ↦
      ⟨⟨sub_nonneg.2 hτ.2, by rw [abs_of_pos (sub_pos.2 hgt)]; linarith [hτ.1]⟩,
       by rw [abs_of_nonneg (sub_nonneg.2 hτ.1), abs_of_pos (sub_pos.2 hgt)]; linarith [hτ.2]⟩)
      ht hrI
    have h2 := hbd_bulk t ⟨ht.1, le_min hgt.le le_rfl⟩
    exact (norm_add_le _ _).trans_lt (by linarith)

/-- **Pazy Theorem 4.2.4 (differentiability)**: if `x ∈ S.domain` and `g` has continuous
derivative `g'` within `[0, T]` (`0 ≤ T`), then `S.duhamel g x` is differentiable within `[0, T]`
at every `t ∈ [0, T]` with derivative `S(t) (A x) + S(t) (g 0) + S.duhamel g' 0 t`. -/
theorem duhamel_hasDerivWithinAt_of_c1 (S : StronglyContinuousSemigroup X)
    {T : ℝ} (hT : 0 ≤ T) {g g' : ℝ → X} (hg' : ContinuousOn g' (Icc 0 T))
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (g' t) (Icc 0 T) t)
    {x : X} (hx : x ∈ S.domain) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (S.duhamel g x)
      (S.realOperator t (S.generator ⟨x, S.generator_domain.symm ▸ hx⟩) +
        S.realOperator t (g 0) + S.duhamel g' 0 t)
      (Icc 0 T) t := by
  have hsub : Icc 0 T ⊆ Ici 0 := Icc_subset_Ici_self
  have hx_gen := (S.realOperator_hasDerivWithinAt_Ici ⟨x, hx⟩ ht.1).mono hsub
  rw [S.realOperator_generator_map ⟨x, hx⟩] at hx_gen
  have h0 := duhamel_zero_hasDerivWithinAt_of_c1 S hT hg' hderiv ht
  have heq : S.duhamel g x = (fun s ↦ S.realOperator s x) + S.duhamel g 0 :=
    funext fun r ↦ S.duhamel_eq_realOperator_add_duhamel_zero g x r
  rw [heq]
  refine (hx_gen.add h0).congr_deriv ?_
  rw [add_assoc]

/-- **Pazy Theorem 4.2.4 (classical solvability)**: if `x ∈ S.domain` and `g ∈ C¹([0, T]; X)`
(`0 ≤ T`), then `S.duhamel g x` is an inhomogeneous classical solution of `u'(t) = A u(t) + g(t)`,
`u(0) = x` on `[0, T]`. -/
theorem duhamel_isInhomogeneousClassicalSolutionOn_of_c1 (S : StronglyContinuousSemigroup X)
    {T : ℝ} (hT : 0 ≤ T) {g g' : ℝ → X} (hg' : ContinuousOn g' (Icc 0 T))
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (g' t) (Icc 0 T) t)
    {x : X} (hx : x ∈ S.domain) :
    IsInhomogeneousClassicalSolutionOn S.generator T g x (S.duhamel g x) := by
  have hg : ContinuousOn g (Icc 0 T) := fun τ hτ ↦ (hderiv τ hτ).continuousWithinAt
  have hg_int : IntegrableOn g (Ioc 0 T) volume :=
    (hg.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hg'_int : IntegrableOn g' (Ioc 0 T) volume :=
    (hg'.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  let ax : X := S.generator ⟨x, S.generator_domain.symm ▸ hx⟩
  let u : ℝ → X := S.duhamel g x
  let u' : ℝ → X := fun t ↦ S.realOperator t ax + S.realOperator t (g 0) + S.duhamel g' 0 t
  have hsub_ci : Icc 0 T ⊆ Ici 0 := Icc_subset_Ici_self
  have hu'_cont : ContinuousOn u' (Icc 0 T) := by
    have h1 := (S.realOperator_continuousOn_Ici ax).mono hsub_ci
    have h2 := (S.realOperator_continuousOn_Ici (g 0)).mono hsub_ci
    have h3 : ContinuousOn (S.duhamel g' 0) (Icc 0 T) := by
      have hc := S.continuousOn_duhamel_of_integrableOn hg'_int 0
      have hc_eq : (fun t ↦ S.realOperator t 0 +
          ∫ s in Ioc 0 t, S.realOperator (t - s) (g' s)) = S.duhamel g' 0 :=
        funext fun t ↦ (S.duhamel_apply g' 0 t).symm
      rwa [hc_eq] at hc
    exact (h1.add h2).add h3
  have hu_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (u' t) (Icc 0 T) t :=
    fun t ht ↦ duhamel_hasDerivWithinAt_of_c1 S hT hg' hderiv hx ht
  rw [isInhomogeneousClassicalSolutionOn_iff]
  refine ⟨S.duhamel_zero_right g x, u', hu'_cont, fun t ht ↦ ?_⟩
  rcases hT.eq_or_lt with rfl | hT_pos
  · have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0
    have hx_dom : u 0 ∈ S.generator.domain := by
      rw [show u 0 = x from S.duhamel_zero_right g x, S.generator_domain]
      exact hx
    refine ⟨hx_dom, hu_deriv 0 ⟨le_rfl, le_rfl⟩, ?_⟩
    have hu0 : (⟨u 0, hx_dom⟩ : S.generator.domain) = ⟨x, S.generator_domain.symm ▸ hx⟩ :=
      Subtype.ext (S.duhamel_zero_right g x)
    rw [hu0]
    simp only [u', ax, S.realOperator_zero_apply, S.duhamel_zero_right, add_zero]
  · let sys := zeroControlBCO S
    have hgm : IntegrableOn (fun s ↦ g s - sys.D₀ ((0 : ℝ → Fin 0 → ℝ) s) +
        sys.opD₀ ((0 : ℝ → Fin 0 → ℝ) s)) (Ioc 0 T) volume := by
      simpa [sys] using hg_int
    have hmild : IsBIVPMildSolution sys T g 0 0 x u :=
      (sys.isBIVPMildSolution_bivpMildSolution continuousOn_const hgm x).congr hT
        fun r _ ↦ bco_bivpMildSolution_eq_duhamel S g x r
    have hgen : sys.S.generator = S.generator :=
      congrArg StronglyContinuousSemigroup.generator (zeroControlBCO_S S)
    let I : ℝ → X := fun r ↦ ∫ s in (0 : ℝ)..r, u s
    have hI_eq : ∀ r ∈ Icc 0 T, I r = ∫ s in Ioc 0 r, (u s - sys.D₀ ((0 : ℝ → Fin 0 → ℝ) s)) :=
      fun r hr ↦ by simp [I, sys, intervalIntegral.integral_of_le hr.1]
    have huc : ContinuousOn u (Icc 0 T) := fun r hr ↦ (hu_deriv r hr).continuousWithinAt
    have hI_deriv : HasDerivWithinAt I (u t) (Icc 0 T) t := by
      have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
      exact intervalIntegral.integral_hasDerivWithinAt_right
        ((huc.mono (uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2)).intervalIntegrable)
        (huc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
        (huc t ht)
    let J : ℝ → X := fun r ↦ u r - x - ∫ s in (0 : ℝ)..r, g s
    have hJ_deriv : HasDerivWithinAt J (u' t - g t) (Icc 0 T) t := by
      have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
      have hg_deriv : HasDerivWithinAt (fun r ↦ ∫ s in (0 : ℝ)..r, g s) (g t) (Icc 0 T) t :=
        intervalIntegral.integral_hasDerivWithinAt_right
          ((hg.mono (uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2)).intervalIntegrable)
          (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
          (hg t ht)
      exact ((hu_deriv t ht).sub_const x).sub hg_deriv
    have hgraph_r : ∀ r ∈ Icc 0 T \ {t},
        (slope I t r, slope J t r) ∈ S.generator.graph :=
      fun r ⟨hrI, _⟩ ↦ by
        have hdom_val : ∀ q ∈ Icc 0 T, ∃ hq : I q ∈ S.generator.domain,
            S.generator ⟨I q, hq⟩ = J q := fun q hq ↦ by
          have hqb := hmild.integral_mem_domain hq
          have hqdom : I q ∈ S.generator.domain := by
            have heq_dom : sys.S.generator.domain = S.generator.domain :=
              congrArg LinearPMap.domain hgen
            rw [← heq_dom, hI_eq q hq]
            exact hqb
          have h1 := hmild.map_integral_eq hq
          have hcongr := linearPMap_congr_apply hgen.symm hqdom hqb (hI_eq q hq)
          refine ⟨hqdom, hcongr.trans ?_⟩
          rw [h1]
          simp [J, sys, intervalIntegral.integral_of_le hq.1]
        obtain ⟨hrdom, hAr⟩ := hdom_val r hrI
        obtain ⟨htdom, hAt⟩ := hdom_val t ht
        have hzdom : slope I t r ∈ S.generator.domain := by
          rw [slope_def_module]
          exact S.generator.domain.smul_mem _ (S.generator.domain.sub_mem hrdom htdom)
        refine (LinearPMap.mem_graph_iff S.generator).mpr ⟨⟨_, hzdom⟩, rfl, ?_⟩
        have hsub_dom : (⟨slope I t r, hzdom⟩ : S.generator.domain) =
            (r - t)⁻¹ • (⟨I r, hrdom⟩ - ⟨I t, htdom⟩) := by
          ext; simp [slope_def_module]
        rw [hsub_dom, S.generator.map_smul, S.generator.map_sub, hAr, hAt, slope_def_module]
        rfl
    have hne : NeBot (𝓝[Icc 0 T \ {t}] t) := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · have hne0 : NeBot (𝓝[Ioc 0 T] (0 : ℝ)) :=
          mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioc hT_pos.ne]; exact ⟨le_rfl, hT⟩)
        exact hne0.mono (nhdsWithin_mono 0 fun s hs ↦ ⟨Ioc_subset_Icc_self hs, ne_of_gt hs.1⟩)
      · have hnet : NeBot (𝓝[Ico 0 t] t) :=
          mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ico ht0.ne]; exact ⟨ht0.le, le_rfl⟩)
        exact hnet.mono (nhdsWithin_mono t fun s hs ↦ ⟨⟨hs.1, hs.2.le.trans ht.2⟩, ne_of_lt hs.2⟩)
    rw [hasDerivWithinAt_iff_tendsto_slope] at hI_deriv hJ_deriv
    have hmem_graph : (u t, u' t - g t) ∈ S.generator.graph :=
      S.isClosed_generator.mem_of_tendsto (hI_deriv.prodMk_nhds hJ_deriv)
        (eventually_nhdsWithin_of_forall fun r hr ↦ hgraph_r r hr)
    obtain ⟨z, hz1, hz2⟩ := (LinearPMap.mem_graph_iff S.generator).mp hmem_graph
    dsimp only at hz1 hz2
    have hut : u t ∈ S.generator.domain := hz1 ▸ z.2
    refine ⟨hut, hu_deriv t ht, ?_⟩
    have hz_eq : S.generator ⟨u t, hut⟩ = u' t - g t :=
      (congrArg S.generator (Subtype.ext hz1.symm)).trans hz2
    rw [hz_eq, sub_add_cancel]

end PazyClassical

end Papers.arxiv_2201_00580

end
