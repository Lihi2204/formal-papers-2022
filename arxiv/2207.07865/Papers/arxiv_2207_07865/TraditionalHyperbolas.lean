module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Emily Frost, Dylan Helliwell, and Suki Shergill, "A new perspective on taxicab conic sections",
arXiv:2207.07865, https://arxiv.org/abs/2207.07865. Original paper copyright (c) 2022 Emily
Frost, Dylan Helliwell, and Suki Shergill, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/
public import Papers.arxiv_2207_07865.TraditionalConics
import Papers.arxiv_2207_07865.TraditionalHyperbolaAsymptotes
import Papers.arxiv_2207_07865.SectionTopology
import Papers.arxiv_2207_07865.HorizontalLine
import Mathlib.Tactic.FinCases

/-!
# Section 6.4: Non-Realizability of Two-Foci Taxicab Hyperbolas

This module formalizes the Section 6.4 general non-realizability theorem for two-foci taxicab
hyperbolas (`|dist x f₁ - dist x f₂| = c` with `0 < c < dist f₁ f₂`) from *A new perspective on
taxicab conic sections* (`arXiv:2207.07865`) under standard Lean axioms.

## Main declarations

* `twoFociHyperbola_ne_taxicabCone`: no non-degenerate two-foci taxicab hyperbola
  (`0 < c < dist f₁ f₂`) equals a nondegenerate cone slice `taxicabCone a A κ ∩ S`.
* `twoFociHyperbola_ne_taxicabCone_witness`: concrete non-vacuity witness verifying all
  hypotheses and the conclusion of `twoFociHyperbola_ne_taxicabCone`.
-/

public section
namespace Papers.arxiv_2207_07865
open Metric Set

section TwoFociHyperbola

private noncomputable def negXYMap :
    PiLp 1 (fun _ : Fin 3 ↦ ℝ) ≃ₗᵢ[ℝ] PiLp 1 (fun _ : Fin 3 ↦ ℝ) :=
  sliceCoordMap (Equiv.refl (Fin 3)) (fun i ↦ if i = 2 then 1 else -1)

private lemma negXYMap_apply_coord (x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    negXYMap x 0 = -x 0 ∧ negXYMap x 1 = -x 1 ∧ negXYMap x 2 = x 2 := by
  simp only [negXYMap, sliceCoordMap_apply, Equiv.refl_symm, Equiv.refl_apply]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

private lemma negXYMap_mem_hyperbola (f₁ f₂ : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (c : ℝ)
    (x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    negXYMap x ∈ twoFociHyperbola (negXYMap f₂) (negXYMap f₁) c ↔
      x ∈ twoFociHyperbola f₁ f₂ c := by
  have hS : ∀ y, negXYMap y ∈ slicingPlane ↔ y ∈ slicingPlane :=
    sliceCoordMap_slicingPlane rfl (by decide)
  rw [mem_twoFociHyperbola_iff, mem_twoFociHyperbola_iff, hS, negXYMap.dist_map, negXYMap.dist_map,
    abs_sub_comm (dist x f₂) (dist x f₁)]

private lemma negXYMap_ordered_hyps {f₁ f₂ : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hf₁ : f₁ ∈ slicingPlane) (hf₂ : f₂ ∈ slicingPlane)
    (hxle : f₁ 0 ≤ f₂ 0) (hyle : f₁ 1 ≤ f₂ 1) (hdydx : f₂ 1 - f₁ 1 ≤ f₂ 0 - f₁ 0)
    {c : ℝ} (hc_low : (f₂ 0 - f₁ 0) - (f₂ 1 - f₁ 1) < c) (hc_high : c < dist f₁ f₂) :
    negXYMap f₂ ∈ slicingPlane ∧ negXYMap f₁ ∈ slicingPlane ∧
      (negXYMap f₂) 0 ≤ (negXYMap f₁) 0 ∧ (negXYMap f₂) 1 ≤ (negXYMap f₁) 1 ∧
      (negXYMap f₁) 1 - (negXYMap f₂) 1 ≤ (negXYMap f₁) 0 - (negXYMap f₂) 0 ∧
      ((negXYMap f₁) 0 - (negXYMap f₂) 0) - ((negXYMap f₁) 1 - (negXYMap f₂) 1) < c ∧
      c < dist (negXYMap f₂) (negXYMap f₁) := by
  have hS : ∀ y, negXYMap y ∈ slicingPlane ↔ y ∈ slicingPlane :=
    sliceCoordMap_slicingPlane rfl (by decide)
  obtain ⟨h01, h11, _⟩ := negXYMap_apply_coord f₁
  obtain ⟨h02, h12, _⟩ := negXYMap_apply_coord f₂
  refine ⟨(hS f₂).mpr hf₂, (hS f₁).mpr hf₁, by linarith only [hxle, h01, h02],
    by linarith only [hyle, h11, h12], by linarith only [hdydx, h01, h02, h11, h12],
    by linarith only [hc_low, h01, h02, h11, h12], ?_⟩
  rw [negXYMap.dist_map, dist_comm]; exact hc_high

private lemma hyperbola_branch_decomp {f₁ f₂ : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hf₁ : f₁ ∈ slicingPlane) (hf₂ : f₂ ∈ slicingPlane)
    (hxle : f₁ 0 ≤ f₂ 0) (hyle : f₁ 1 ≤ f₂ 1) (hdydx : f₂ 1 - f₁ 1 ≤ f₂ 0 - f₁ 0)
    {c : ℝ} (hc_low : (f₂ 0 - f₁ 0) - (f₂ 1 - f₁ 1) < c)
    (hc_high : c < dist f₁ f₂) :
    let dx : ℝ := f₂ 0 - f₁ 0; let dy : ℝ := f₂ 1 - f₁ 1
    let xp : ℝ := (f₁ 0 + f₂ 0 + c - dy) / 2; let yp : ℝ := (f₁ 1 + f₂ 1 + c - dx) / 2
    let p₁ := mkVec3 xp (f₂ 1) 1; let q₁ := mkVec3 (f₂ 0) yp 1
    let B₁ := {x ∈ twoFociHyperbola f₁ f₂ c | dist x f₁ - dist x f₂ = c}
    (∀ x : PiLp 1 (fun _ : Fin 3 ↦ ℝ), x ∈ B₁ ↔
      x ∈ closedRay p₁ (mkVec3 0 1 0) ∨
      x ∈ segment ℝ p₁ q₁ ∨
      x ∈ closedRay q₁ (mkVec3 1 0 0)) ∧
    IsConnected B₁ ∧ p₁ ≠ q₁ ∧
    (∀ u ∈ B₁, ∀ v ∈ B₁, u ≠ v → p₁ ∉ openSegment ℝ u v) ∧
    (∀ u ∈ B₁, ∀ v ∈ B₁, u ≠ v → q₁ ∉ openSegment ℝ u v) ∧
    (∀ x ∈ B₁, xp ≤ x 0 ∧ yp ≤ x 1 ∧ xp + f₂ 1 ≤ x 0 + x 1) := by
  intro dx dy xp yp p₁ q₁ B₁
  have hf12 : f₁ 2 = 1 := mem_slicingPlane_iff.mp hf₁
  have hf22 : f₂ 2 = 1 := mem_slicingPlane_iff.mp hf₂
  have hdist : dist f₁ f₂ = (f₂ 0 - f₁ 0) + (f₂ 1 - f₁ 1) := by
    rw [dist_taxicab_fin3, hf12, hf22, sub_self, abs_zero, add_zero,
      abs_of_nonpos (sub_nonpos.mpr hxle), abs_of_nonpos (sub_nonpos.mpr hyle)]; ring
  have hc_pos : 0 < c := by linarith only [hdydx, hc_low]
  have hxp_bounds : f₁ 0 < xp ∧ xp < f₂ 0 :=
    ⟨by dsimp [xp, dy]; linarith only [hdydx, hc_low, hxle],
     by dsimp [xp, dy]; linarith only [hdist, hc_high, hyle]⟩
  have hyp_bounds : f₁ 1 < yp ∧ yp < f₂ 1 :=
    ⟨by dsimp [yp, dx]; linarith only [hdydx, hc_low, hyle],
     by dsimp [yp, dx]; linarith only [hdist, hc_high, hxle]⟩
  have hdiag : xp + f₂ 1 = f₂ 0 + yp := by dsimp [xp, yp, dx, dy]; ring
  have hB₁_iff : ∀ x y : ℝ, mkVec3 x y 1 ∈ B₁ ↔
      (x = xp ∧ f₂ 1 ≤ y) ∨ (xp ≤ x ∧ x ≤ f₂ 0 ∧ x + y = xp + f₂ 1) ∨ (f₂ 0 ≤ x ∧ y = yp) := by
    intro x y
    have hmem_raw : mkVec3 x y 1 ∈ B₁ ↔
        (|dist (mkVec3 x y 1) f₁ - dist (mkVec3 x y 1) f₂| = c ∧
          dist (mkVec3 x y 1) f₁ - dist (mkVec3 x y 1) f₂ = c) := by
      have h1 : mkVec3 x y 1 ∈ B₁ ↔
          (mkVec3 x y 1 ∈ slicingPlane ∧ |dist (mkVec3 x y 1) f₁ - dist (mkVec3 x y 1) f₂| = c) ∧
            dist (mkVec3 x y 1) f₁ - dist (mkVec3 x y 1) f₂ = c := by
        rw [← mem_twoFociHyperbola_iff]; rfl
      rw [h1]; exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨rfl, h.1⟩, h.2⟩⟩
    have hsub_eq : dist (mkVec3 x y 1) f₁ - dist (mkVec3 x y 1) f₂ =
        (|x - f₁ 0| - |x - f₂ 0|) + (|y - f₁ 1| - |y - f₂ 1|) := by
      rw [dist_taxicab_fin3, dist_taxicab_fin3]
      simp only [mkVec3_zero, mkVec3_one, mkVec3_two, hf12, hf22, sub_self, abs_zero, add_zero]
      ring
    have habs_and : ∀ u : ℝ, (|u| = c ∧ u = c) ↔ u = c :=
      fun u ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [h]; exact abs_of_pos hc_pos, h⟩⟩
    rw [hmem_raw, hsub_eq, habs_and]
    constructor
    · intro hxy
      have hx_ge : f₁ 0 ≤ x := by
        by_contra hlt; push Not at hlt
        rw [abs_of_neg (sub_neg.mpr hlt),
          abs_of_neg (sub_neg.mpr (by linarith only [hlt, hxle] : x < f₂ 0))] at hxy
        have htri := abs_sub_abs_le_abs_sub (y - f₁ 1) (y - f₂ 1)
        have hsub : (y - f₁ 1) - (y - f₂ 1) = f₂ 1 - f₁ 1 := by ring
        have habs : |f₂ 1 - f₁ 1| = f₂ 1 - f₁ 1 := abs_of_nonneg (sub_nonneg.mpr hyle)
        have hle_y : |y - f₁ 1| - |y - f₂ 1| ≤ f₂ 1 - f₁ 1 := by rwa [hsub, habs] at htri
        linarith only [hxy, hle_y, hc_pos, hdydx]
      have hy_ge : f₁ 1 ≤ y := by
        by_contra hlt; push Not at hlt
        rw [abs_of_neg (sub_neg.mpr hlt),
          abs_of_neg (sub_neg.mpr (by linarith only [hlt, hyle] : y < f₂ 1))] at hxy
        have htri := abs_sub_abs_le_abs_sub (x - f₁ 0) (x - f₂ 0)
        have hsub : (x - f₁ 0) - (x - f₂ 0) = f₂ 0 - f₁ 0 := by ring
        have habs : |f₂ 0 - f₁ 0| = f₂ 0 - f₁ 0 := abs_of_nonneg (sub_nonneg.mpr hxle)
        have hle_x : |x - f₁ 0| - |x - f₂ 0| ≤ f₂ 0 - f₁ 0 := by rwa [hsub, habs] at htri
        linarith only [hxy, hle_x, hc_low]
      rw [abs_of_nonneg (sub_nonneg.mpr hx_ge), abs_of_nonneg (sub_nonneg.mpr hy_ge)] at hxy
      rcases le_total y (f₂ 1) with hy2 | hy2 <;> rcases le_total x (f₂ 0) with hx2 | hx2
      · rw [abs_of_nonpos (sub_nonpos.mpr hy2), abs_of_nonpos (sub_nonpos.mpr hx2)] at hxy
        refine Or.inr (Or.inl ⟨?_, hx2, ?_⟩) <;> dsimp [xp, dy] <;> linarith only [hxy, hy2]
      · rw [abs_of_nonpos (sub_nonpos.mpr hy2), abs_of_nonneg (sub_nonneg.mpr hx2)] at hxy
        refine Or.inr (Or.inr ⟨hx2, ?_⟩); dsimp [yp, dx]; linarith only [hxy]
      · rw [abs_of_nonneg (sub_nonneg.mpr hy2), abs_of_nonpos (sub_nonpos.mpr hx2)] at hxy
        refine Or.inl ⟨?_, hy2⟩; dsimp [xp, dy]; linarith only [hxy]
      · rw [abs_of_nonneg (sub_nonneg.mpr hy2), abs_of_nonneg (sub_nonneg.mpr hx2)] at hxy
        exfalso; linarith only [hxy, hdist, hc_high]
    · rintro (⟨rfl, hy2⟩ | ⟨hx1, hx2, hsum_xy⟩ | ⟨hx2, rfl⟩)
      · rw [abs_of_nonneg (by linarith only [hxp_bounds.1]),
          abs_of_nonpos (by linarith only [hxp_bounds.2]),
          abs_of_nonneg (by linarith only [hyle, hy2]), abs_of_nonneg (by linarith only [hy2])]
        dsimp [xp, dy]; ring
      · rw [abs_of_nonneg (by linarith only [hxp_bounds.1, hx1]),
          abs_of_nonpos (by linarith only [hx2]),
          abs_of_nonneg (by dsimp [xp, dy] at hsum_xy; linarith only [hsum_xy, hx2, hc_low, hyle]),
          abs_of_nonpos (by linarith only [hsum_xy, hx1])]
        dsimp [xp, dy] at hsum_xy; linarith only [hsum_xy]
      · rw [abs_of_nonneg (by linarith only [hxle, hx2]), abs_of_nonneg (by linarith only [hx2]),
          abs_of_nonneg (by linarith only [hyp_bounds.1]),
          abs_of_nonpos (by linarith only [hyp_bounds.2])]
        dsimp [yp, dx]; ring
  have hxS : ∀ x ∈ B₁, x 2 = 1 :=
    fun x hx ↦ mem_slicingPlane_iff.mp (mem_twoFociHyperbola_iff.mp hx.1).1
  have hmem_iff : ∀ x : PiLp 1 (fun _ : Fin 3 ↦ ℝ), x ∈ B₁ ↔
      x ∈ closedRay p₁ (mkVec3 0 1 0) ∨ x ∈ segment ℝ p₁ q₁ ∨ x ∈ closedRay q₁ (mkVec3 1 0 0) := by
    intro x
    have hray1 : x ∈ closedRay p₁ (mkVec3 0 1 0) ↔ x 2 = 1 ∧ x 0 = xp ∧ f₂ 1 ≤ x 1 := by
      rw [mem_closedRay_iff]
      refine ⟨fun ⟨t, ht, hxt⟩ ↦ ?_, fun ⟨hx2, hx0, hx1⟩ ↦ ⟨x 1 - f₂ 1, by linarith only [hx1], ?_⟩⟩
      · have h0 := congrArg (· 0) hxt; have h1 := congrArg (· 1) hxt; have h2 := congrArg (· 2) hxt
        simp only [p₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkVec3_zero,
          mkVec3_one, mkVec3_two, mul_zero, mul_one, add_zero] at h0 h1 h2
        exact ⟨h2, h0, by linarith only [ht, h1]⟩
      · ext i; fin_cases i <;> simp [p₁, hx0, hx2]
    have hseg : x ∈ segment ℝ p₁ q₁ ↔
        x 2 = 1 ∧ xp ≤ x 0 ∧ x 0 ≤ f₂ 0 ∧ x 0 + x 1 = xp + f₂ 1 := by
      rw [segment_eq_image]; constructor
      · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, p₁, q₁, mkVec3_zero,
          mkVec3_one, mkVec3_two]
        refine ⟨by ring, by nlinarith [hxp_bounds.2], by nlinarith [hxp_bounds.2],
          ?_⟩; rw [hdiag]; ring
      · rintro ⟨hx2, hx0l, hx0r, hsum_xy⟩
        have hdxp : f₂ 0 - xp ≠ 0 := by linarith only [hxp_bounds.2]
        refine ⟨(x 0 - xp) / (f₂ 0 - xp),
          ⟨div_nonneg (by linarith only [hx0l]) (by linarith only [hxp_bounds.2]),
           div_le_one_of_le₀ (by linarith only [hx0r]) (by linarith only [hxp_bounds.2])⟩, ?_⟩
        ext i; fin_cases i
        · simp [p₁, q₁]; field_simp [hdxp]; ring
        · simp only [Fin.isValue, Fin.mk_one, p₁, q₁, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, mkVec3_one]
          have h1 : x 1 = xp + f₂ 1 - x 0 := by linarith only [hsum_xy]
          rw [h1]; field_simp [hdxp]; linear_combination (x 0 - xp) * hdiag
        · simp [p₁, q₁, hx2]
    have hray2 : x ∈ closedRay q₁ (mkVec3 1 0 0) ↔ x 2 = 1 ∧ f₂ 0 ≤ x 0 ∧ x 1 = yp := by
      rw [mem_closedRay_iff]
      refine ⟨fun ⟨t, ht, hxt⟩ ↦ ?_, fun ⟨hx2, hx0, hx1⟩ ↦ ⟨x 0 - f₂ 0, by linarith only [hx0], ?_⟩⟩
      · have h0 := congrArg (· 0) hxt; have h1 := congrArg (· 1) hxt; have h2 := congrArg (· 2) hxt
        simp only [q₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkVec3_zero,
          mkVec3_one, mkVec3_two, mul_zero, mul_one, add_zero] at h0 h1 h2
        exact ⟨h2, by linarith only [ht, h0], h1⟩
      · ext i; fin_cases i <;> simp [q₁, hx1, hx2]
    rw [hray1, hseg, hray2]
    constructor
    · intro hx
      have hx2 := hxS x hx
      rw [show x = mkVec3 (x 0) (x 1) 1 from by ext i; fin_cases i <;> simp [hx2]] at hx
      rcases (hB₁_iff (x 0) (x 1)).mp hx with h1 | h2 | h3
      · exact Or.inl ⟨hx2, h1⟩
      · exact Or.inr (Or.inl ⟨hx2, h2⟩)
      · exact Or.inr (Or.inr ⟨hx2, h3⟩)
    · rintro (⟨hx2, h1⟩ | ⟨hx2, h2⟩ | ⟨hx2, h3⟩) <;>
        exact (show mkVec3 (x 0) (x 1) 1 = x from by ext i; fin_cases i <;> simp [hx2]) ▸
          (hB₁_iff (x 0) (x 1)).mpr (by tauto)
  refine ⟨hmem_iff, ?_, ?_, ?_⟩
  · have hU : B₁ = (closedRay p₁ (mkVec3 0 1 0) ∪ segment ℝ p₁ q₁) ∪
        closedRay q₁ (mkVec3 1 0 0) := by ext x; rw [hmem_iff, mem_union, mem_union, ← or_assoc]
    rw [hU]
    have hcr : ∀ a b : PiLp 1 (fun _ : Fin 3 ↦ ℝ), IsConnected (closedRay a b) := fun a b ↦ by
      have heq : closedRay a b = (fun t : ℝ ↦ a + t • b) '' Ici 0 := by
        ext x; simp only [mem_closedRay_iff, mem_image, mem_Ici]
        exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨t, ht, h.symm⟩, fun ⟨t, ht, h⟩ ↦ ⟨t, ht, h.symm⟩⟩
      rw [heq]; exact isConnected_Ici.image _ (Continuous.continuousOn (by fun_prop))
    have hseg_conn : IsConnected (segment ℝ p₁ q₁) :=
      (convex_segment p₁ q₁).isConnected ⟨p₁, left_mem_segment ℝ p₁ q₁⟩
    have h12 : IsConnected (closedRay p₁ (mkVec3 0 1 0) ∪ segment ℝ p₁ q₁) :=
      IsConnected.union ⟨p₁, left_mem_closedRay _ _, left_mem_segment ℝ p₁ q₁⟩ (hcr p₁ _) hseg_conn
    exact IsConnected.union ⟨q₁, Or.inr (right_mem_segment ℝ p₁ q₁), left_mem_closedRay _ _⟩
      h12 (hcr q₁ _)
  · intro heq; have h0 := congrArg (· 0) heq; simp [p₁, q₁] at h0; linarith only [h0, hxp_bounds.2]
  · have hbounds : ∀ x ∈ B₁, xp ≤ x 0 ∧ yp ≤ x 1 ∧ xp + f₂ 1 ≤ x 0 + x 1 := fun x hx ↦ by
      rcases (hmem_iff x).mp hx with ⟨t, ht, rfl⟩ | ⟨a, b, ha0, hb0, hab, rfl⟩ | ⟨t, ht, rfl⟩
      · simp only [p₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkVec3_zero,
          mkVec3_one, mul_zero, mul_one, add_zero]
        exact ⟨le_rfl, by linarith only [ht, hyp_bounds.2], by linarith only [ht]⟩
      · simp only [p₁, q₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkVec3_zero, mkVec3_one]
        have h1 : a * xp + b * xp ≤ a * xp + b * f₂ 0 :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hxp_bounds.2.le hb0)
        have h2 : a * yp + b * yp ≤ a * f₂ 1 + b * yp :=
          add_le_add (mul_le_mul_of_nonneg_left hyp_bounds.2.le ha0) le_rfl
        have h3 : (a + b) * xp = xp := by rw [hab, one_mul]
        have h4 : (a + b) * yp = yp := by rw [hab, one_mul]
        have h5 : a * (xp + f₂ 1) + b * (f₂ 0 + yp) = xp + f₂ 1 := by
          rw [← hdiag, ← add_mul, hab, one_mul]
        exact ⟨by linarith only [h1, h3], by linarith only [h2, h4], by linarith only [h5]⟩
      · simp only [q₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkVec3_zero,
          mkVec3_one, mul_zero, mul_one, add_zero]
        refine ⟨by linarith only [ht, hxp_bounds.2], le_rfl, ?_⟩
        rw [hdiag]; linarith only [ht]
    have hlin_zero : ∀ {a b r s : ℝ}, 0 < a → 0 < b → 0 ≤ r → 0 ≤ s →
        a * r + b * s = 0 → r = 0 ∧ s = 0 := by
      intro a b r s ha0 hb0 hr hs hsum
      have har0 : 0 ≤ a * r := mul_nonneg ha0.le hr
      have hbs0 : 0 ≤ b * s := mul_nonneg hb0.le hs
      exact ⟨(mul_eq_zero.mp (by linarith only [hsum, har0, hbs0])).resolve_left ha0.ne',
        (mul_eq_zero.mp (by linarith only [hsum, har0, hbs0])).resolve_left hb0.ne'⟩
    refine ⟨?_, ?_, hbounds⟩
    · intro u hu v hv huv ⟨a, b, ha0, hb0, hab, hcomb⟩; apply huv
      have hp0 : a * u 0 + b * v 0 = xp := by
        simpa only [p₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkVec3_zero] using
          congrArg (· 0) hcomb
      have hp1 : a * u 1 + b * v 1 = f₂ 1 := by
        simpa only [p₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkVec3_one] using
          congrArg (· 1) hcomb
      obtain ⟨hu0, hv0⟩ := hlin_zero ha0 hb0 (sub_nonneg.mpr (hbounds u hu).1)
        (sub_nonneg.mpr (hbounds v hv).1) (by linear_combination hp0 - xp * hab)
      obtain ⟨hus, hvs⟩ := hlin_zero ha0 hb0 (sub_nonneg.mpr (hbounds u hu).2.2)
        (sub_nonneg.mpr (hbounds v hv).2.2) (by linear_combination hp0 + hp1 - (xp + f₂ 1) * hab)
      have hu0' : u 0 = xp := sub_eq_zero.mp hu0
      have hv0' : v 0 = xp := sub_eq_zero.mp hv0
      have hu1' : u 1 = f₂ 1 := by linarith only [sub_eq_zero.mp hus, hu0']
      have hv1' : v 1 = f₂ 1 := by linarith only [sub_eq_zero.mp hvs, hv0']
      ext i; fin_cases i
      · exact hu0'.trans hv0'.symm
      · exact hu1'.trans hv1'.symm
      · exact (hxS u hu).trans (hxS v hv).symm
    · intro u hu v hv huv ⟨a, b, ha0, hb0, hab, hcomb⟩; apply huv
      have hp0 : a * u 0 + b * v 0 = f₂ 0 := by
        simpa only [q₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkVec3_zero] using
          congrArg (· 0) hcomb
      have hp1 : a * u 1 + b * v 1 = yp := by
        simpa only [q₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkVec3_one] using
          congrArg (· 1) hcomb
      obtain ⟨hu1, hv1⟩ := hlin_zero ha0 hb0 (sub_nonneg.mpr (hbounds u hu).2.1)
        (sub_nonneg.mpr (hbounds v hv).2.1) (by linear_combination hp1 - yp * hab)
      obtain ⟨hus, hvs⟩ := hlin_zero ha0 hb0 (sub_nonneg.mpr (hbounds u hu).2.2)
        (sub_nonneg.mpr (hbounds v hv).2.2) (by linear_combination hp0 + hp1 - (xp + f₂ 1) * hab)
      have hu1' : u 1 = yp := sub_eq_zero.mp hu1
      have hv1' : v 1 = yp := sub_eq_zero.mp hv1
      have hu0' : u 0 = f₂ 0 := by linarith only [sub_eq_zero.mp hus, hu1', hdiag]
      have hv0' : v 0 = f₂ 0 := by linarith only [sub_eq_zero.mp hvs, hv1', hdiag]
      ext i; fin_cases i
      · exact hu0'.trans hv0'.symm
      · exact hu1'.trans hv1'.symm
      · exact (hxS u hu).trans (hxS v hv).symm

private lemma hyperbola_branch_extreme {f₁ f₂ : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hf₁ : f₁ ∈ slicingPlane) (hf₂ : f₂ ∈ slicingPlane)
    (hxle : f₁ 0 ≤ f₂ 0) (hyle : f₁ 1 ≤ f₂ 1) (hdydx : f₂ 1 - f₁ 1 ≤ f₂ 0 - f₁ 0)
    {c : ℝ} (hc_low : (f₂ 0 - f₁ 0) - (f₂ 1 - f₁ 1) < c) (hc_high : c < dist f₁ f₂) :
    let dx : ℝ := f₂ 0 - f₁ 0; let dy : ℝ := f₂ 1 - f₁ 1
    let xp : ℝ := (f₁ 0 + f₂ 0 + c - dy) / 2; let yp : ℝ := (f₁ 1 + f₂ 1 + c - dx) / 2
    let B₁ := {x ∈ twoFociHyperbola f₁ f₂ c | dist x f₁ - dist x f₂ = c}
    IsExtremePoint B₁ (mkVec3 xp (f₂ 1) 1) ∧ IsExtremePoint B₁ (mkVec3 (f₂ 0) yp 1) := by
  intro dx dy xp yp B₁
  let p₁ := mkVec3 xp (f₂ 1) 1; let q₁ := mkVec3 (f₂ 0) yp 1
  obtain ⟨hmem1, _, _, hex_p1, hex_q1, _⟩ :=
    hyperbola_branch_decomp hf₁ hf₂ hxle hyle hdydx hc_low hc_high
  rw [isExtremePoint_def, isExtremePoint_def]
  exact ⟨⟨(hmem1 p₁).mpr (Or.inl (left_mem_closedRay p₁ (mkVec3 0 1 0))), hex_p1⟩,
    ⟨(hmem1 q₁).mpr (Or.inr (Or.inr (left_mem_closedRay q₁ (mkVec3 1 0 0)))), hex_q1⟩⟩

private lemma horiz_four_vertical_rays_not_subset {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hh : IsHorizontalLine a) (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a)
    {x0m x0p x1m x1p y₀ y₁ : ℝ} (hx0 : x0m < x0p) (hx1 : x1m < x1p)
    (hu_p : ∀ t : ℝ, 0 ≤ t → mkVec3 x0p (y₁ + t) 1 ∈ taxicabCone a A κ ∩ slicingPlane)
    (hu_m : ∀ t : ℝ, 0 ≤ t → mkVec3 x0m (y₁ + t) 1 ∈ taxicabCone a A κ ∩ slicingPlane)
    (hd_p : ∀ t : ℝ, 0 ≤ t → mkVec3 x1p (y₀ - t) 1 ∈ taxicabCone a A κ ∩ slicingPlane)
    (hd_m : ∀ t : ℝ, 0 ≤ t → mkVec3 x1m (y₀ - t) 1 ∈ taxicabCone a A κ ∩ slicingPlane) : False := by
  have hsec := taxicabCone_inter_slicingPlane_eq_horizontal hh hA hκ hdeg
  let v := horizontalVertex a A κ; let w := horizActiveAuxPoint a A
  let R : Fin 4 → ℝ → PiLp 1 (fun _ : Fin 3 ↦ ℝ)
    | 0 => fun t ↦ mkVec3 x0p (y₁ + t) 1 | 1 => fun t ↦ mkVec3 x0m (y₁ + t) 1
    | 2 => fun t ↦ mkVec3 x1p (y₀ - t) 1 | 3 => fun t ↦ mkVec3 x1m (y₀ - t) 1
  have hR_mem : ∀ (k : Fin 4) (t : ℝ), 0 ≤ t →
      ∃ q : Bool × Bool, R k t ∈ closedRay (v q.1) (v q.1 - w q.2) := fun k t ht ↦ by
    have hk : R k t ∈ taxicabCone a A κ ∩ slicingPlane := by
      fin_cases k <;> [exact hu_p t ht; exact hu_m t ht; exact hd_p t ht; exact hd_m t ht]
    rw [hsec] at hk; simp only [mem_iUnion] at hk; obtain ⟨s, t', hmem⟩ := hk; exact ⟨(s, t'), hmem⟩
  have hinf : ∀ k : Fin 4, ∃ q : Bool × Bool,
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ R k (n : ℝ) ∈ closedRay (v q.1) (v q.1 - w q.2) := by
    intro k; by_contra hno; push Not at hno
    choose N hN using hno
    let M₀ := max (max (N (true, true)) (N (true, false)))
      (max (N (false, true)) (N (false, false))) + 1
    obtain ⟨⟨b₁, b₂⟩, hq⟩ := hR_mem k (M₀ : ℝ) (Nat.cast_nonneg _)
    cases b₁ <;> cases b₂ <;> exact hN _ M₀ (by omega) hq
  choose q hq using hinf
  have hRy_up : ∀ k : Fin 4, k.1 < 2 → ∀ n : ℕ, (R k (n : ℝ)) 1 = y₁ + (n : ℝ) := by
    intro k hk n; fin_cases k <;> simp_all [R]
  have hRy_dn : ∀ k : Fin 4, 2 ≤ k.1 → ∀ n : ℕ, (R k (n : ℝ)) 1 = y₀ - (n : ℝ) := by
    intro k hk n; fin_cases k <;> simp_all [R]
  have hdir : ∀ k : Fin 4, (v (q k).1 - w (q k).2) 0 = 0 ∧
      (k.1 < 2 → 0 < (v (q k).1 - w (q k).2) 1) ∧
      (2 ≤ k.1 → (v (q k).1 - w (q k).2) 1 < 0) := by
    intro k
    let d := v (q k).1 - w (q k).2
    obtain ⟨n₁, _, t₁, _, hn1⟩ := hq k 0
    obtain ⟨n₂, hn2_ge, t₂, _, hn2⟩ := hq k (n₁ + 1)
    have hn12 : (n₁ : ℝ) < (n₂ : ℝ) := Nat.cast_lt.mpr (by omega)
    have ht_ne : t₁ ≠ t₂ := by
      rintro rfl
      have h1 := (congrArg (· 1) hn1).trans (congrArg (· 1) hn2).symm
      fin_cases k <;> simp only [R, mkVec3_one] at h1 <;> linarith only [hn12, h1]
    have hd0 : d 0 = 0 := by
      have h01 := congrArg (· 0) hn1; have h02 := congrArg (· 0) hn2
      have hRx : (R k (n₂ : ℝ)) 0 = (R k (n₁ : ℝ)) 0 := by fin_cases k <;> rfl
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h01 h02
      exact (mul_eq_zero.mp (by linarith only [h01, h02, hRx] : (t₂ - t₁) * d 0 = 0)).resolve_left
        (sub_ne_zero.mpr ht_ne.symm)
    refine ⟨hd0, fun hk01 ↦ ?_, fun hk23 ↦ ?_⟩
    · have h11 := congrArg (· 1) hn1; have h12 := congrArg (· 1) hn2
      rw [hRy_up k hk01 n₁] at h11; rw [hRy_up k hk01 n₂] at h12
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h11 h12
      have hd1_ne : d 1 ≠ 0 := fun hz ↦ by
        have hprod : (t₂ - t₁) * d 1 = (n₂ : ℝ) - (n₁ : ℝ) := by linarith only [h11, h12]
        rw [hz, mul_zero] at hprod; linarith only [hn12, hprod]
      rcases lt_or_gt_of_ne hd1_ne with hd1_neg | hd1_pos
      · exfalso
        obtain ⟨n₃, hn3_ge, t₃, ht3, hn3⟩ := hq k (Nat.ceil (max 0 (v (q k).1 1 - y₁)) + 1)
        have h13 := congrArg (· 1) hn3; rw [hRy_up k hk01 n₃] at h13
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h13
        have hle1 : t₃ * d 1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht3 hd1_neg.le
        have hceil : v (q k).1 1 - y₁ ≤ (n₃ : ℝ) - 1 := by
          have h1 : max 0 (v (q k).1 1 - y₁) ≤ Nat.ceil (max 0 (v (q k).1 1 - y₁)) := Nat.le_ceil _
          have h2 : (Nat.ceil (max 0 (v (q k).1 1 - y₁)) : ℝ) + 1 ≤ (n₃ : ℝ) := by
            exact_mod_cast hn3_ge
          linarith only [h1, h2, le_max_right 0 (v (q k).1 1 - y₁)]
        linarith only [h13, hle1, hceil]
      · exact hd1_pos
    · have h11 := congrArg (· 1) hn1; have h12 := congrArg (· 1) hn2
      rw [hRy_dn k hk23 n₁] at h11; rw [hRy_dn k hk23 n₂] at h12
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h11 h12
      have hd1_ne : d 1 ≠ 0 := fun hz ↦ by
        have hprod : (t₂ - t₁) * (-d 1) = (n₂ : ℝ) - (n₁ : ℝ) := by linarith only [h11, h12]
        rw [hz, neg_zero, mul_zero] at hprod; linarith only [hn12, hprod]
      rcases lt_or_gt_of_ne hd1_ne with hd1_neg | hd1_pos
      · exact hd1_neg
      · exfalso
        obtain ⟨n₃, hn3_ge, t₃, ht3, hn3⟩ := hq k (Nat.ceil (max 0 (y₀ - v (q k).1 1)) + 1)
        have h13 := congrArg (· 1) hn3; rw [hRy_dn k hk23 n₃] at h13
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h13
        have hge0 : 0 ≤ t₃ * d 1 := mul_nonneg ht3 hd1_pos.le
        have hceil : y₀ - v (q k).1 1 ≤ (n₃ : ℝ) - 1 := by
          have h1 : max 0 (y₀ - v (q k).1 1) ≤ Nat.ceil (max 0 (y₀ - v (q k).1 1)) := Nat.le_ceil _
          have h2 : (Nat.ceil (max 0 (y₀ - v (q k).1 1)) : ℝ) + 1 ≤ (n₃ : ℝ) := by
            exact_mod_cast hn3_ge
          linarith only [h1, h2, le_max_right 0 (y₀ - v (q k).1 1)]
        linarith only [h13, hge0, hceil]
  have hRx_eq : ∀ k : Fin 4, (R k 0) 0 = v (q k).1 0 := fun k ↦ by
    obtain ⟨n, _, t, _, hn⟩ := hq k 0
    have h0 := congrArg (· 0) hn
    have hR0 : (R k (n : ℝ)) 0 = (R k 0) 0 := by fin_cases k <;> rfl
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (hdir k).1, mul_zero, add_zero] at h0
    exact hR0.symm.trans h0
  have hq_inj : Function.Injective q := by
    intro k₁ k₂ heq
    have hv_eq : v (q k₁).1 0 = v (q k₂).1 0 := by rw [heq]
    have hRx12 : (R k₁ 0) 0 = (R k₂ 0) 0 := (hRx_eq k₁).trans (hv_eq.trans (hRx_eq k₂).symm)
    have h01_lt : ∀ {j₁ j₂ : Fin 4}, j₁.1 < 2 → 2 ≤ j₂.1 → q j₁ ≠ q j₂ := by
      intro j₁ j₂ hj1 hj2 hab
      have h1 := (hdir j₁).2.1 hj1; have h2 := (hdir j₂).2.2 hj2; rw [hab] at h1
      linarith only [h1, h2]
    fin_cases k₁ <;> fin_cases k₂ <;> simp only [R, mkVec3_zero] at hRx12 <;>
      first
      | rfl
      | exact absurd hRx12 hx0.ne'
      | exact absurd hRx12 hx0.ne
      | exact absurd hRx12 hx1.ne'
      | exact absurd hRx12 hx1.ne
      | exact absurd heq (h01_lt (by decide) (by decide))
      | exact absurd heq.symm (h01_lt (by decide) (by decide))
  have hq_surj : Function.Surjective q :=
    ((Fintype.bijective_iff_injective_and_card q).mpr ⟨hq_inj, by decide⟩).2
  obtain ⟨k_tt, hk_tt⟩ := hq_surj (true, true)
  obtain ⟨k_ft, hk_ft⟩ := hq_surj (false, true)
  have hd_tt : v true 0 = w true 0 := by
    have h := (hdir k_tt).1; rw [hk_tt] at h; exact sub_eq_zero.mp (by simpa using h)
  have hd_ft : v false 0 = w true 0 := by
    have h := (hdir k_ft).1; rw [hk_ft] at h; exact sub_eq_zero.mp (by simpa using h)
  have hv_same : v true 0 = v false 0 := hd_tt.trans hd_ft.symm
  have h0_eq : (R 0 0) 0 = v true 0 := by
    rw [hRx_eq 0]; cases (q 0).1 <;> [exact hv_same.symm; rfl]
  have h1_eq : (R 1 0) 0 = v true 0 := by
    rw [hRx_eq 1]; cases (q 1).1 <;> [exact hv_same.symm; rfl]
  have h01 : (R 0 0) 0 = (R 1 0) 0 := h0_eq.trans h1_eq.symm
  simp only [R, mkVec3_zero] at h01; linarith only [hx0, h01]

private lemma horiz_quadrant_not_subset {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hh : IsHorizontalLine a) (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a)
    (x₀ y₀ : ℝ) :
    ¬ ({x ∈ slicingPlane | x₀ ≤ x 0 ∧ x 1 ≤ y₀} ⊆ taxicabCone a A κ ∩ slicingPlane) := by
  intro hsub
  have hsec := taxicabCone_inter_slicingPlane_eq_horizontal hh hA hκ hdeg
  let v := horizontalVertex a A κ; let w := horizActiveAuxPoint a A
  let R : Fin 5 → ℝ → PiLp 1 (fun _ : Fin 3 ↦ ℝ) := fun k t ↦
    mkVec3 (x₀ + t) (y₀ - (k : ℝ) * t) 1
  have hR_mem : ∀ (k : Fin 5) (t : ℝ), 1 ≤ t →
      ∃ q : Bool × Bool, R k t ∈ closedRay (v q.1) (v q.1 - w q.2) := fun k t ht ↦ by
    have hk : R k t ∈ taxicabCone a A κ ∩ slicingPlane := by
      refine hsub ⟨rfl, by dsimp [R]; linarith only [ht], ?_⟩
      dsimp [R]; have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _; nlinarith
    rw [hsec] at hk; simp only [mem_iUnion] at hk; obtain ⟨s, t', hmem⟩ := hk; exact ⟨(s, t'), hmem⟩
  have htwo : ∀ k : Fin 5, ∃ q : Bool × Bool, ∃ t₁ t₂ : ℝ, 1 ≤ t₁ ∧ t₁ < t₂ ∧
      R k t₁ ∈ closedRay (v q.1) (v q.1 - w q.2) ∧
      R k t₂ ∈ closedRay (v q.1) (v q.1 - w q.2) := by
    intro k; by_contra hno; push Not at hno
    have hcard_q : ∀ q : Bool × Bool, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        R k ((n : ℝ) + 1) ∉ closedRay (v q.1) (v q.1 - w q.2) := by
      intro q
      by_cases hex : ∃ n₀ : ℕ, R k ((n₀ : ℝ) + 1) ∈ closedRay (v q.1) (v q.1 - w q.2)
      · obtain ⟨n₀, hn₀⟩ := hex
        refine ⟨n₀ + 1, fun n hn hn_mem ↦ hno q ((n₀ : ℝ) + 1) ((n : ℝ) + 1)
          (by linarith only [Nat.cast_nonneg (α := ℝ) n₀])
          (by exact_mod_cast (by omega : n₀ + 1 < n + 1)) hn₀ hn_mem⟩
      · push Not at hex; exact ⟨0, fun n _ ↦ hex n⟩
    choose N hN using hcard_q
    let M₀ := max (max (N (true, true)) (N (true, false)))
      (max (N (false, true)) (N (false, false)))
    have hM0_ge : (1 : ℝ) ≤ (M₀ : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) M₀]
    obtain ⟨⟨b₁, b₂⟩, hq⟩ := hR_mem k ((M₀ : ℝ) + 1) hM0_ge
    cases b₁ <;> cases b₂ <;> exact hN _ M₀ (by omega) hq
  choose q t₁ t₂ ht1 ht12 hmem1 hmem2 using htwo
  have hdir : ∀ k : Fin 5, ∃ r : ℝ, r ≠ 0 ∧
      mkVec3 1 (-(k : ℝ)) 0 = r • (v (q k).1 - w (q k).2) := fun k ↦ by
    obtain ⟨s₁, _, hs1⟩ := hmem1 k; obtain ⟨s₂, _, hs2⟩ := hmem2 k
    have ht_ne : t₂ k - t₁ k ≠ 0 := sub_ne_zero.mpr (ht12 k).ne'
    have hs_ne : s₂ - s₁ ≠ 0 := by
      rintro hs0
      have hs_eq : s₁ = s₂ := (sub_eq_zero.mp hs0).symm
      rw [hs_eq] at hs1
      have h0 := (congrArg (· 0) hs1).trans (congrArg (· 0) hs2).symm
      simp only [R, mkVec3_zero] at h0; linarith only [ht12 k, h0]
    refine ⟨(t₂ k - t₁ k)⁻¹ * (s₂ - s₁), mul_ne_zero (inv_ne_zero ht_ne) hs_ne, ?_⟩
    have hdiff : R k (t₂ k) - R k (t₁ k) = (s₂ - s₁) • (v (q k).1 - w (q k).2) := by
      rw [hs2, hs1]; module
    have hRdiff : R k (t₂ k) - R k (t₁ k) = (t₂ k - t₁ k) • mkVec3 1 (-(k : ℝ)) 0 := by
      ext i; fin_cases i <;> simp [R]; ring
    rw [hRdiff] at hdiff
    calc mkVec3 1 (-(k : ℝ)) 0
      _ = ((t₂ k - t₁ k)⁻¹ * (t₂ k - t₁ k)) • mkVec3 1 (-(k : ℝ)) 0 := by
          rw [inv_mul_cancel₀ ht_ne, one_smul]
      _ = (t₂ k - t₁ k)⁻¹ • ((t₂ k - t₁ k) • mkVec3 1 (-(k : ℝ)) 0) := by rw [smul_smul]
      _ = (t₂ k - t₁ k)⁻¹ • ((s₂ - s₁) • (v (q k).1 - w (q k).2)) := by rw [hdiff]
      _ = ((t₂ k - t₁ k)⁻¹ * (s₂ - s₁)) • (v (q k).1 - w (q k).2) := by rw [smul_smul]
  have hq_inj : Function.Injective q := by
    intro k₁ k₂ heq
    obtain ⟨r₁, _, hvec1⟩ := hdir k₁; obtain ⟨r₂, _, hvec2⟩ := hdir k₂
    rw [heq] at hvec1
    have h01 := congrArg (· 0) hvec1; have h02 := congrArg (· 0) hvec2
    simp only [mkVec3_zero, PiLp.smul_apply, smul_eq_mul] at h01 h02
    have hr_eq : r₁ = r₂ := by
      by_cases hz : (v (q k₂).1 - w (q k₂).2) 0 = 0
      · rw [hz, mul_zero] at h01; norm_num at h01
      · exact mul_right_cancel₀ hz (h01.symm.trans h02)
    have h11 := congrArg (· 1) hvec1; have h12 := congrArg (· 1) hvec2
    simp only [mkVec3_one, PiLp.smul_apply, smul_eq_mul] at h11 h12
    exact Fin.ext (Nat.cast_injective (by nlinarith : (k₁ : ℝ) = (k₂ : ℝ)))
  have hcard := Fintype.card_le_of_injective q hq_inj
  simp at hcard

private lemma twoFociHyperbola_eq_of_sliceCoordMap
    {σ : Equiv.Perm (Fin 3)} {ε : Fin 3 → ℤˣ} (hσ : σ 2 = 2) (hε : ε 2 = 1)
    {f₁ f₂ a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {c κ : ℝ}
    (heq : twoFociHyperbola f₁ f₂ c = taxicabCone a A κ ∩ slicingPlane) :
    let Φ := sliceCoordMap σ ε
    twoFociHyperbola (Φ f₁) (Φ f₂) c = taxicabCone (Φ a) (Φ A) κ ∩ slicingPlane := by
  intro Φ
  have hS : ∀ y, Φ y ∈ slicingPlane ↔ y ∈ slicingPlane := sliceCoordMap_slicingPlane hσ hε
  have hhyp : ∀ x, Φ x ∈ twoFociHyperbola (Φ f₁) (Φ f₂) c ↔ x ∈ twoFociHyperbola f₁ f₂ c :=
    fun x ↦ by simp only [mem_twoFociHyperbola_iff, hS x, Φ.dist_map]
  rw [sliceCoordMap_taxicabCone_inter σ ε hσ hε, ← heq]
  ext x; simp only [mem_image]
  exact ⟨fun hx ↦ ⟨Φ.symm x, (hhyp _).mp (by simpa using hx), Φ.apply_symm_apply x⟩,
    fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (hhyp y).mpr hy⟩

private lemma negXYMap_inv_apply (x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :
    negXYMap (negXYMap x) = x := by
  ext i; fin_cases i <;> simp [negXYMap]

private lemma nonhoriz_hyperbola_opp_side_contradiction
    {f₁ f₂ a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {c κ : ℝ}
    (hf₁ : f₁ ∈ slicingPlane) (hf₂ : f₂ ∈ slicingPlane)
    (hxle : f₁ 0 ≤ f₂ 0) (hyle : f₁ 1 ≤ f₂ 1) (hdydx : f₂ 1 - f₁ 1 ≤ f₂ 0 - f₁ 0)
    (hc_low : (f₂ 0 - f₁ 0) - (f₂ 1 - f₁ 1) < c) (hc_high : c < dist f₁ f₂)
    (ha2 : a 2 = 1) (hA : A ≠ 0) (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a)
    (heq : twoFociHyperbola f₁ f₂ c = taxicabCone a A κ ∩ slicingPlane) : False := by
  let dx : ℝ := f₂ 0 - f₁ 0; let dy : ℝ := f₂ 1 - f₁ 1
  let xp : ℝ := (f₁ 0 + f₂ 0 + c - dy) / 2; let yp : ℝ := (f₁ 1 + f₂ 1 + c - dx) / 2
  let p₁ := mkVec3 xp (f₂ 1) 1; let q₁ := mkVec3 (f₂ 0) yp 1
  let B₁ := {x ∈ twoFociHyperbola f₁ f₂ c | dist x f₁ - dist x f₂ = c}
  obtain ⟨hmem1, hconn1, hpq1, _, _, _⟩ :=
    hyperbola_branch_decomp hf₁ hf₂ hxle hyle hdydx hc_low hc_high
  obtain ⟨hp1_ext0, hq1_ext0⟩ :=
    hyperbola_branch_extreme hf₁ hf₂ hxle hyle hdydx hc_low hc_high
  obtain ⟨hS2, hS1, h0, h1, hd, hl, hh⟩ :=
    negXYMap_ordered_hyps hf₁ hf₂ hxle hyle hdydx hc_low hc_high
  let dy' : ℝ := (negXYMap f₁) 1 - (negXYMap f₂) 1
  let dx' : ℝ := (negXYMap f₁) 0 - (negXYMap f₂) 0
  let xp' : ℝ := ((negXYMap f₂) 0 + (negXYMap f₁) 0 + c - dy') / 2
  let yp' : ℝ := ((negXYMap f₂) 1 + (negXYMap f₁) 1 + c - dx') / 2
  let p₂' := mkVec3 xp' ((negXYMap f₁) 1) 1; let q₂' := mkVec3 ((negXYMap f₁) 0) yp' 1
  let B₂' := {y ∈ twoFociHyperbola (negXYMap f₂) (negXYMap f₁) c |
    dist y (negXYMap f₂) - dist y (negXYMap f₁) = c}
  obtain ⟨hmem2, hconn2, hpq2', _, _, _⟩ := hyperbola_branch_decomp hS2 hS1 h0 h1 hd hl hh
  obtain ⟨hp2_ext', hq2_ext'⟩ := hyperbola_branch_extreme hS2 hS1 h0 h1 hd hl hh
  let B₂ : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) := negXYMap '' B₂'
  let p₂ := negXYMap p₂'; let q₂ := negXYMap q₂'
  have hB1_sub : B₁ ⊆ taxicabCone a A κ ∩ slicingPlane := fun _ hx ↦ heq ▸ hx.1
  have hB2_sub : B₂ ⊆ taxicabCone a A κ ∩ slicingPlane := by
    rintro _ ⟨y, hy, rfl⟩
    rw [← heq, ← negXYMap_mem_hyperbola, negXYMap_inv_apply]
    exact hy.1
  have hT_cov : taxicabCone a A κ ∩ slicingPlane = B₁ ∪ B₂ := by
    ext x; constructor
    · intro hx; rw [← heq] at hx
      have hc_pos : 0 < c := by linarith only [hdydx, hc_low]
      rcases (abs_eq hc_pos.le).mp (mem_twoFociHyperbola_iff.mp hx).2 with h | h
      · exact Or.inl ⟨hx, h⟩
      · refine Or.inr ⟨negXYMap x, ⟨(negXYMap_mem_hyperbola f₁ f₂ c x).mpr hx, ?_⟩,
          negXYMap_inv_apply x⟩
        rw [negXYMap.dist_map, negXYMap.dist_map]; linarith only [h]
    · rintro (h | h)
      · exact hB1_sub h
      · exact hB2_sub h
  have hB2_conn : IsConnected B₂ := hconn2.image negXYMap negXYMap.continuous.continuousOn
  have hp1_B1 : p₁ ∈ B₁ := (hmem1 p₁).mpr (Or.inl (left_mem_closedRay p₁ (mkVec3 0 1 0)))
  have hq1_B1 : q₁ ∈ B₁ := (hmem1 q₁).mpr (Or.inr (Or.inr (left_mem_closedRay q₁ (mkVec3 1 0 0))))
  have hp2_B2 : p₂ ∈ B₂ := ⟨p₂', (hmem2 p₂').mpr (Or.inl (left_mem_closedRay _ _)), rfl⟩
  have hq2_B2 : q₂ ∈ B₂ := ⟨q₂', (hmem2 q₂').mpr (Or.inr (Or.inr (left_mem_closedRay _ _))), rfl⟩
  have hpq2 : p₂ ≠ q₂ := fun h ↦ hpq2' (negXYMap.injective h)
  have hΨ_ext : ∀ p' : PiLp 1 (fun _ : Fin 3 ↦ ℝ),
      IsExtremePoint B₂' p' → IsExtremePoint B₂ (negXYMap p') := fun p' hp' ↦ by
    rw [isExtremePoint_def] at hp' ⊢
    refine ⟨⟨p', hp'.1, rfl⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv ⟨s, t, hs, ht, hst, hcomb⟩
    refine hp'.2 u hu v hv (fun heqv ↦ huv (congrArg negXYMap heqv)) ⟨s, t, hs, ht, hst, ?_⟩
    apply negXYMap.injective
    simpa only [negXYMap.map_add, negXYMap.map_smul] using hcomb
  have hp1_ray : ∀ t : ℝ, 0 ≤ t → mkVec3 xp (f₂ 1 + t) 1 ∈ B₁ := fun t ht ↦
    (hmem1 _).mpr (Or.inl ⟨t, ht, by
      ext i; fin_cases i
      · simp [mkVec3_zero, xp, dy]
      · simp [mkVec3_one]
      · simp [mkVec3_two]⟩)
  have hq1_ray : ∀ t : ℝ, 0 ≤ t → mkVec3 (f₂ 0 + t) yp 1 ∈ B₁ := fun t ht ↦
    (hmem1 _).mpr (Or.inr (Or.inr ⟨t, ht, by
      ext i; fin_cases i
      · simp [mkVec3_zero]
      · simp [mkVec3_one, yp, dx]
      · simp [mkVec3_two]⟩))
  have hp2_ray : ∀ t : ℝ, 0 ≤ t → mkVec3 (-xp') (f₁ 1 - t) 1 ∈ B₂ := fun t ht ↦ by
    obtain ⟨_, h11, _⟩ := negXYMap_apply_coord f₁
    refine ⟨mkVec3 xp' ((negXYMap f₁) 1 + t) 1,
      (hmem2 _).mpr (Or.inl ⟨t, ht, by
        ext i; fin_cases i
        · simp [mkVec3_zero, xp', dy']
        · simp [mkVec3_one]
        · simp [mkVec3_two]⟩), ?_⟩
    obtain ⟨h0p, h1p, h2p⟩ := negXYMap_apply_coord (mkVec3 xp' ((negXYMap f₁) 1 + t) 1)
    ext i; fin_cases i
    · simpa [mkVec3_zero] using h0p
    · have h1p' : negXYMap (mkVec3 xp' (negXYMap f₁ 1 + t) 1) 1 = -(negXYMap f₁ 1 + t) := by
        simpa [mkVec3_one] using h1p
      change negXYMap (mkVec3 xp' (negXYMap f₁ 1 + t) 1) 1 = f₁ 1 - t
      rw [h1p', h11]; ring
    · simpa [mkVec3_two] using h2p
  exact nonhoriz_two_branch_extreme_contradiction ha2 hA hκ hdeg hconn1 hB1_sub hB2_conn hB2_sub
    hT_cov hp1_B1 hq1_B1 hp2_B2 hq2_B2 hpq1 hpq2 hp1_ext0 hq1_ext0
    (hΨ_ext p₂' hp2_ext') (hΨ_ext q₂' hq2_ext') hp1_ray hq1_ray hp2_ray

private lemma horiz_hyperbola_opp_side_contradiction
    {f₁ f₂ a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {c κ : ℝ}
    (hf₁ : f₁ ∈ slicingPlane) (hf₂ : f₂ ∈ slicingPlane)
    (hxle : f₁ 0 ≤ f₂ 0) (hyle : f₁ 1 ≤ f₂ 1) (hdydx : f₂ 1 - f₁ 1 ≤ f₂ 0 - f₁ 0)
    (hc_low : (f₂ 0 - f₁ 0) - (f₂ 1 - f₁ 1) < c) (hc_high : c < dist f₁ f₂)
    (hh : IsHorizontalLine a) (hA : A ≠ 0) (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a)
    (heq : twoFociHyperbola f₁ f₂ c = taxicabCone a A κ ∩ slicingPlane) : False := by
  let dx : ℝ := f₂ 0 - f₁ 0; let dy : ℝ := f₂ 1 - f₁ 1
  let xp : ℝ := (f₁ 0 + f₂ 0 + c - dy) / 2; let yp : ℝ := (f₁ 1 + f₂ 1 + c - dx) / 2
  let p₁ := mkVec3 xp (f₂ 1) 1; let q₁ := mkVec3 (f₂ 0) yp 1
  let B₁ := {x ∈ twoFociHyperbola f₁ f₂ c | dist x f₁ - dist x f₂ = c}
  obtain ⟨hmem1, hconn1, hpq1, _, _, hbd1⟩ :=
    hyperbola_branch_decomp hf₁ hf₂ hxle hyle hdydx hc_low hc_high
  obtain ⟨hp1_ext, hq1_ext⟩ :=
    hyperbola_branch_extreme hf₁ hf₂ hxle hyle hdydx hc_low hc_high
  have hp1_B1 : p₁ ∈ B₁ := (hmem1 p₁).mpr (Or.inl (left_mem_closedRay p₁ (mkVec3 0 1 0)))
  have hq1_B1 : q₁ ∈ B₁ := (hmem1 q₁).mpr (Or.inr (Or.inr (left_mem_closedRay q₁ (mkVec3 1 0 0))))
  obtain ⟨hS2, hS1, h0, h1, hd, hl, hh'⟩ :=
    negXYMap_ordered_hyps hf₁ hf₂ hxle hyle hdydx hc_low hc_high
  obtain ⟨_, _, _, _, _, hbd2⟩ := hyperbola_branch_decomp hS2 hS1 h0 h1 hd hl hh'
  let dy' : ℝ := (negXYMap f₁) 1 - (negXYMap f₂) 1
  let xp' : ℝ := ((negXYMap f₂) 0 + (negXYMap f₁) 0 + c - dy') / 2
  let B₂' := {y ∈ twoFociHyperbola (negXYMap f₂) (negXYMap f₁) c |
    dist y (negXYMap f₂) - dist y (negXYMap f₁) = c}
  have hc_pos : 0 < c := by linarith only [hdydx, hc_low]
  have hB_split : ∀ x ∈ twoFociHyperbola f₁ f₂ c, x ∈ B₁ ∨ negXYMap x ∈ B₂' := fun x hx ↦ by
    rcases (abs_eq hc_pos.le).mp (mem_twoFociHyperbola_iff.mp hx).2 with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨(negXYMap_mem_hyperbola f₁ f₂ c x).mpr hx,
        by rw [negXYMap.dist_map, negXYMap.dist_map]; linarith only [h]⟩
  have hB2_sum : ∀ x, negXYMap x ∈ B₂' → x 0 + x 1 ≤ -(xp' + (negXYMap f₁) 1) := fun x hx ↦ by
    obtain ⟨_, _, hsum⟩ := hbd2 (negXYMap x) hx
    obtain ⟨hx0, hx1, _⟩ := negXYMap_apply_coord x
    dsimp [xp', dy'] at hsum ⊢; linarith only [hsum, hx0, hx1]
  have hsum_cmp : -(xp' + (negXYMap f₁) 1) < xp + f₂ 1 := by
    obtain ⟨h01, h11, _⟩ := negXYMap_apply_coord f₁
    obtain ⟨h02, h12, _⟩ := negXYMap_apply_coord f₂
    dsimp [xp, xp', dy, dy']; linarith only [hc_pos, h01, h11, h02, h12]
  have hsec := taxicabCone_inter_slicingPlane_eq_horizontal hh hA hκ hdeg
  let v := horizontalVertex a A κ; let w := horizActiveAuxPoint a A
  have hM : 0 < planeMaxNorm A / κ := div_pos ((planeMaxNorm_pos_iff A).mpr hA) hκ
  have hval_ray : ∀ (s t : Bool) {z : PiLp 1 (fun _ : Fin 3 ↦ ℝ)},
      z ∈ closedRay (v s) (v s - w t) →
      (s = true → coneLinearVal A z < 0) ∧ (s = false → 0 < coneLinearVal A z) := by
    rintro s t z ⟨u, hu0, rfl⟩
    have hw0 : coneLinearVal A (w t) = 0 := coneLinearVal_horizActiveAuxPoint hh hdeg t
    have hvs : coneLinearVal A (v s) = -signReal s * (planeMaxNorm A / κ) :=
      coneLinearVal_horizontalVertex hh hdeg κ s
    have hlin : coneLinearVal A (v s + u • (v s - w t)) =
        (1 + u) * coneLinearVal A (v s) - u * coneLinearVal A (w t) := by
      simp only [coneLinearVal_def, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    rw [hlin, hw0, mul_zero, sub_zero, hvs]
    refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
    · rw [hs, signReal_true]; nlinarith [hu0, hM]
    · rw [hs, signReal_false]; nlinarith [hu0, hM]
  have hcoord_cont : ∀ i : Fin 3, Continuous (fun x : PiLp 1 (fun _ : Fin 3 ↦ ℝ) ↦ x i) :=
    fun i ↦ (continuous_apply i).comp (PiLp.continuous_ofLp 1 _)
  have hlin_cont : Continuous (coneLinearVal A) := by
    have hfun : coneLinearVal A = fun x : PiLp 1 (fun _ : Fin 3 ↦ ℝ) ↦
        A 0 * x 0 + A 1 * x 1 + A 2 * x 2 := funext (coneLinearVal_def A)
    rw [hfun]
    exact ((continuous_const.mul (hcoord_cont 0)).add
      (continuous_const.mul (hcoord_cont 1))).add (continuous_const.mul (hcoord_cont 2))
  let C : Bool → Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) := fun s ↦
    closedRay (v s) (v s - w true) ∪ closedRay (v s) (v s - w false)
  have hB1_cone : B₁ ⊆ taxicabCone a A κ ∩ slicingPlane := fun _ hx ↦ heq ▸ hx.1
  have hp1_cone : p₁ ∈ taxicabCone a A κ ∩ slicingPlane := hB1_cone hp1_B1
  rw [hsec] at hp1_cone
  simp only [mem_iUnion] at hp1_cone
  obtain ⟨s₀, t₀, hp1_ray⟩ := hp1_cone
  have hU_neg_open : IsOpen {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ) | coneLinearVal A x < 0} :=
    isOpen_lt hlin_cont continuous_const
  have hU_pos_open : IsOpen {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ) | 0 < coneLinearVal A x} :=
    isOpen_lt continuous_const hlin_cont
  have hB1_sub_C : B₁ ⊆ C s₀ := by
    have hcov : ∀ z ∈ taxicabCone a A κ ∩ slicingPlane,
        coneLinearVal A z < 0 ∨ 0 < coneLinearVal A z := by
      intro z hz; rw [hsec] at hz; simp only [mem_iUnion] at hz
      obtain ⟨s, t, hzt⟩ := hz
      cases s
      · exact Or.inr ((hval_ray false t hzt).2 rfl)
      · exact Or.inl ((hval_ray true t hzt).1 rfl)
    cases hs0 : s₀
    · have hB1_pos : B₁ ⊆ {x | 0 < coneLinearVal A x} :=
        hconn1.isPreconnected.subset_left_of_subset_union hU_pos_open hU_neg_open
          (Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm (mem_ofPred_eq.mp h1) (mem_ofPred_eq.mp h2))
          (fun z hz ↦ (hcov z (hB1_cone hz)).symm)
          ⟨p₁, hp1_B1, (hval_ray false t₀ (hs0 ▸ hp1_ray)).2 rfl⟩
      intro z hz
      have hz_pos : 0 < coneLinearVal A z := hB1_pos hz
      have hz_cone : z ∈ taxicabCone a A κ ∩ slicingPlane := hB1_cone hz
      rw [hsec] at hz_cone; simp only [mem_iUnion] at hz_cone
      obtain ⟨s, t, hzt⟩ := hz_cone
      cases s
      · cases t
        · exact Or.inr hzt
        · exact Or.inl hzt
      · linarith only [hz_pos, (hval_ray true t hzt).1 rfl]
    · have hB1_neg : B₁ ⊆ {x | coneLinearVal A x < 0} :=
        hconn1.isPreconnected.subset_left_of_subset_union hU_neg_open hU_pos_open
          (Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm (mem_ofPred_eq.mp h1) (mem_ofPred_eq.mp h2))
          (fun z hz ↦ hcov z (hB1_cone hz))
          ⟨p₁, hp1_B1, (hval_ray true t₀ (hs0 ▸ hp1_ray)).1 rfl⟩
      intro z hz
      have hz_neg : coneLinearVal A z < 0 := hB1_neg hz
      have hz_cone : z ∈ taxicabCone a A κ ∩ slicingPlane := hB1_cone hz
      rw [hsec] at hz_cone; simp only [mem_iUnion] at hz_cone
      obtain ⟨s, t, hzt⟩ := hz_cone
      cases s
      · linarith only [hz_neg, (hval_ray false t hzt).2 rfl]
      · cases t
        · exact Or.inr hzt
        · exact Or.inl hzt
  have hcr : ∀ p d : PiLp 1 (fun _ : Fin 3 ↦ ℝ), IsConnected (closedRay p d) := fun p d ↦ by
    have h1 : closedRay p d = (fun t : ℝ ↦ p + t • d) '' Ici 0 := by
      ext x; simp only [mem_closedRay_iff, mem_image, mem_Ici]
      exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨t, ht, h.symm⟩, fun ⟨t, ht, h⟩ ↦ ⟨t, ht, h.symm⟩⟩
    rw [h1]; exact isConnected_Ici.image _ (Continuous.continuousOn (by fun_prop))
  have hC_conn : IsConnected (C s₀) :=
    IsConnected.union ⟨v s₀, left_mem_closedRay _ _, left_mem_closedRay _ _⟩
      (hcr (v s₀) (v s₀ - w true)) (hcr (v s₀) (v s₀ - w false))
  have hC_sub_hyp : C s₀ ⊆ twoFociHyperbola f₁ f₂ c := by
    intro z hz; rw [heq, hsec]; simp only [mem_iUnion]
    rcases hz with hz | hz
    · exact ⟨s₀, true, hz⟩
    · exact ⟨s₀, false, hz⟩
  let m : ℝ := (-(xp' + (negXYMap f₁) 1) + (xp + f₂ 1)) / 2
  have hm_lt : m < xp + f₂ 1 := by dsimp [m]; linarith only [hsum_cmp]
  have hm_gt : -(xp' + (negXYMap f₁) 1) < m := by dsimp [m]; linarith only [hsum_cmp]
  have hsum_cont : Continuous (fun x : PiLp 1 (fun _ : Fin 3 ↦ ℝ) ↦ x 0 + x 1) :=
    (hcoord_cont 0).add (hcoord_cont 1)
  have hV_hi_open : IsOpen {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ) | m < x 0 + x 1} :=
    isOpen_lt continuous_const hsum_cont
  have hV_lo_open : IsOpen {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ) | x 0 + x 1 < m} :=
    isOpen_lt hsum_cont continuous_const
  have hC_sub_hi : C s₀ ⊆ {x : PiLp 1 (fun _ : Fin 3 ↦ ℝ) | m < x 0 + x 1} :=
    hC_conn.isPreconnected.subset_left_of_subset_union hV_hi_open hV_lo_open
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm (mem_ofPred_eq.mp h1) (mem_ofPred_eq.mp h2))
      (fun z hz ↦ by
        rcases hB_split z (hC_sub_hyp hz) with hz1 | hz2
        · exact Or.inl (hm_lt.trans_le (hbd1 z hz1).2.2)
        · exact Or.inr ((hB2_sum z hz2).trans_lt hm_gt))
      ⟨p₁, hB1_sub_C hp1_B1, hm_lt.trans_le (hbd1 p₁ hp1_B1).2.2⟩
  have hC_sub_B1 : C s₀ ⊆ B₁ := fun z hz ↦ by
    rcases hB_split z (hC_sub_hyp hz) with hz1 | hz2
    · exact hz1
    · exfalso; have hz_hi : m < z 0 + z 1 := hC_sub_hi hz
      linarith only [hz_hi, hB2_sum z hz2, hm_gt]
  have hext_eq_v : ∀ r : PiLp 1 (fun _ : Fin 3 ↦ ℝ), IsExtremePoint B₁ r → r = v s₀ := by
    intro r hr_ext
    have hr_C : r ∈ C s₀ := hB1_sub_C ((isExtremePoint_def _ _).mp hr_ext).1
    have hray_t : ∃ t : Bool, r ∈ closedRay (v s₀) (v s₀ - w t) := by
      rcases hr_C with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩
    obtain ⟨t, u, hu0, hpt⟩ := hray_t
    have hd_ne := horizontalVertex_sub_horizActiveAuxPoint_ne_zero hh hA hκ hdeg s₀ t
    have hsub_B1 : ∀ s : ℝ, 0 ≤ s → v s₀ + s • (v s₀ - w t) ∈ B₁ := fun s hs ↦
      hC_sub_B1 (by cases t <;> [exact Or.inr ⟨s, hs, rfl⟩; exact Or.inl ⟨s, hs, rfl⟩])
    rcases not_extreme_of_ray hr_ext hu0 hpt hsub_B1 with rfl | hd0
    · simpa using hpt
    · exact absurd hd0 hd_ne
  exact hpq1 ((hext_eq_v p₁ hp1_ext).trans (hext_eq_v q₁ hq1_ext).symm)

private lemma twoFociHyperbola_ne_of_ordered {f₁ f₂ a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    {c κ : ℝ} (hf₁ : f₁ ∈ slicingPlane) (hf₂ : f₂ ∈ slicingPlane)
    (hxle : f₁ 0 ≤ f₂ 0) (hyle : f₁ 1 ≤ f₂ 1) (hdydx : f₂ 1 - f₁ 1 ≤ f₂ 0 - f₁ 0)
    (hc0 : 0 < c) (hc : c < dist f₁ f₂) (ha : a ≠ 0) (hA : A ≠ 0) (hκ : 0 < κ)
    (hdeg : IsNondegenerateCone A a) :
    twoFociHyperbola f₁ f₂ c ≠ taxicabCone a A κ ∩ slicingPlane := by
  intro heq
  have hf12 : f₁ 2 = 1 := mem_slicingPlane_iff.mp hf₁
  have hf22 : f₂ 2 = 1 := mem_slicingPlane_iff.mp hf₂
  let dx : ℝ := f₂ 0 - f₁ 0; let dy : ℝ := f₂ 1 - f₁ 1
  rcases lt_trichotomy c (dx - dy) with hlt | heq_c | hgt
  · let x0m : ℝ := (f₁ 0 + f₂ 0 - dy - c) / 2; let x0p : ℝ := (f₁ 0 + f₂ 0 - dy + c) / 2
    let x1m : ℝ := (f₁ 0 + f₂ 0 + dy - c) / 2; let x1p : ℝ := (f₁ 0 + f₂ 0 + dy + c) / 2
    have hx0 : x0m < x0p := by dsimp [x0m, x0p]; linarith only [hc0]
    have hx1 : x1m < x1p := by dsimp [x1m, x1p]; linarith only [hc0]
    have hmem_up : ∀ (x : ℝ), f₁ 0 ≤ x → x ≤ f₂ 0 →
        |(x - f₁ 0 + dy) - (f₂ 0 - x)| = c → ∀ (t : ℝ), 0 ≤ t →
        mkVec3 x (f₂ 1 + t) 1 ∈ twoFociHyperbola f₁ f₂ c := fun x hx1_ge hx2_le hval t ht ↦ by
      rw [mem_twoFociHyperbola_iff]; refine ⟨rfl, ?_⟩
      rw [dist_taxicab_fin3, dist_taxicab_fin3]
      simp only [mkVec3_zero, mkVec3_one, mkVec3_two, hf12, hf22, sub_self, abs_zero, add_zero,
        abs_of_nonneg (sub_nonneg.mpr hx1_ge), abs_of_nonpos (sub_nonpos.mpr hx2_le),
        abs_of_nonneg (by linarith only [hyle, ht] : 0 ≤ f₂ 1 + t - f₁ 1),
        abs_of_nonneg (by linarith only [ht] : 0 ≤ f₂ 1 + t - f₂ 1)]
      have hid : (x - f₁ 0 + (f₂ 1 + t - f₁ 1)) - (-(x - f₂ 0) + (f₂ 1 + t - f₂ 1)) =
          (x - f₁ 0 + dy) - (f₂ 0 - x) := by dsimp [dy]; ring
      rwa [hid]
    have hmem_dn : ∀ (x : ℝ), f₁ 0 ≤ x → x ≤ f₂ 0 →
        |(x - f₁ 0 - dy) - (f₂ 0 - x)| = c → ∀ (t : ℝ), 0 ≤ t →
        mkVec3 x (f₁ 1 - t) 1 ∈ twoFociHyperbola f₁ f₂ c := fun x hx1_ge hx2_le hval t ht ↦ by
      rw [mem_twoFociHyperbola_iff]; refine ⟨rfl, ?_⟩
      rw [dist_taxicab_fin3, dist_taxicab_fin3]
      simp only [mkVec3_zero, mkVec3_one, mkVec3_two, hf12, hf22, sub_self, abs_zero, add_zero,
        abs_of_nonneg (sub_nonneg.mpr hx1_ge), abs_of_nonpos (sub_nonpos.mpr hx2_le),
        abs_of_nonpos (by linarith only [ht] : f₁ 1 - t - f₁ 1 ≤ 0),
        abs_of_nonpos (by linarith only [hyle, ht] : f₁ 1 - t - f₂ 1 ≤ 0)]
      have hid : (x - f₁ 0 + -(f₁ 1 - t - f₁ 1)) - (-(x - f₂ 0) + -(f₁ 1 - t - f₂ 1)) =
          (x - f₁ 0 - dy) - (f₂ 0 - x) := by dsimp [dy]; ring
      rwa [hid]
    have hu_p := hmem_up x0p (by dsimp [x0p, dy]; linarith only [hc0, hdydx])
      (by dsimp [x0p, dy, dx] at hlt ⊢; linarith only [hlt, hyle])
      (by have hid : (x0p - f₁ 0 + dy) - (f₂ 0 - x0p) = c := by dsimp [x0p, dy]; ring
          rw [hid, abs_of_pos hc0])
    have hu_m := hmem_up x0m (by dsimp [x0m, dy, dx] at hlt ⊢; linarith only [hlt])
      (by dsimp [x0m, dy]; linarith only [hc0, hxle, hyle])
      (by have hid : (x0m - f₁ 0 + dy) - (f₂ 0 - x0m) = -c := by dsimp [x0m, dy]; ring
          rw [hid, abs_neg, abs_of_pos hc0])
    have hd_p := hmem_dn x1p (by dsimp [x1p, dy]; linarith only [hc0, hyle, hxle])
      (by dsimp [x1p, dy, dx] at hlt ⊢; linarith only [hlt])
      (by have hid : (x1p - f₁ 0 - dy) - (f₂ 0 - x1p) = c := by dsimp [x1p, dy]; ring
          rw [hid, abs_of_pos hc0])
    have hd_m := hmem_dn x1m (by dsimp [x1m, dy, dx] at hlt ⊢; linarith only [hlt, hyle])
      (by dsimp [x1m, dy]; linarith only [hc0, hdydx])
      (by have hid : (x1m - f₁ 0 - dy) - (f₂ 0 - x1m) = -c := by dsimp [x1m, dy]; ring
          rw [hid, abs_neg, abs_of_pos hc0])
    by_cases ha2 : a 2 = 0
    · exact horiz_four_vertical_rays_not_subset ⟨ha, ha2⟩ hA hκ hdeg hx0 hx1
        (fun t ht ↦ heq ▸ hu_p t ht) (fun t ht ↦ heq ▸ hu_m t ht)
        (fun t ht ↦ heq ▸ hd_p t ht) (fun t ht ↦ heq ▸ hd_m t ht)
    · obtain ⟨ha2', hdeg', hcone_eq⟩ := nonhoriz_rescale ha2 hdeg κ
      let pu := mkVec3 x0p (f₂ 1) 1; let pd := mkVec3 x1p (f₁ 1) 1
      let C : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
        (closedRay pu (mkVec3 0 1 0) ∪ segment ℝ pu pd) ∪ closedRay pd (mkVec3 0 (-1) 0)
      have hcr : ∀ p d : PiLp 1 (fun _ : Fin 3 ↦ ℝ), IsConnected (closedRay p d) := fun p d ↦ by
        have h1 : closedRay p d = (fun t : ℝ ↦ p + t • d) '' Ici 0 := by
          ext x; simp only [mem_closedRay_iff, mem_image, mem_Ici]
          exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨t, ht, h.symm⟩, fun ⟨t, ht, h⟩ ↦ ⟨t, ht, h.symm⟩⟩
        rw [h1]; exact isConnected_Ici.image _ (Continuous.continuousOn (by fun_prop))
      have hseg_conn : IsConnected (segment ℝ pu pd) :=
        (convex_segment pu pd).isConnected ⟨pu, left_mem_segment ℝ pu pd⟩
      have hC12 : IsConnected (closedRay pu (mkVec3 0 1 0) ∪ segment ℝ pu pd) :=
        IsConnected.union ⟨pu, left_mem_closedRay _ _, left_mem_segment ℝ pu pd⟩ (hcr pu _)
          hseg_conn
      have hC_conn : IsConnected C :=
        IsConnected.union ⟨pd, Or.inr (right_mem_segment ℝ pu pd), left_mem_closedRay _ _⟩
          hC12 (hcr pd _)
      have hC_sub : C ⊆ taxicabCone ((a 2)⁻¹ • a) A κ ∩ slicingPlane := by
        rw [hcone_eq, ← heq]
        rintro x ((⟨t, ht, rfl⟩ | hxseg) | ⟨t, ht, rfl⟩)
        · have hpt : pu + t • mkVec3 0 1 0 = mkVec3 x0p (f₂ 1 + t) 1 := by
            ext i; fin_cases i <;> simp [pu]
          rw [hpt]; exact hu_p t ht
        · rw [segment_eq_image] at hxseg; obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hxseg
          rw [mem_twoFociHyperbola_iff]
          have hxS : (1 - θ) • pu + θ • pd ∈ slicingPlane := by
            rw [mem_slicingPlane_iff]
            simp only [pu, pd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkVec3_two]
            ring
          refine ⟨hxS, ?_⟩
          have hx0l : f₁ 0 ≤ (1 - θ) * x0p + θ * x1p := by
            have h1 : f₁ 0 ≤ x0p := by dsimp [x0p, dy]; linarith only [hc0, hdydx]
            have h2 : f₁ 0 ≤ x1p := by dsimp [x1p, dy]; linarith only [hc0, hyle, hxle]
            nlinarith [sub_nonneg.mpr hθ1]
          have hx0r : (1 - θ) * x0p + θ * x1p ≤ f₂ 0 := by
            have h1 : x0p ≤ f₂ 0 := by dsimp [x0p, dy, dx] at hlt ⊢; linarith only [hlt, hyle]
            have h2 : x1p ≤ f₂ 0 := by dsimp [x1p, dy, dx] at hlt ⊢; linarith only [hlt]
            nlinarith [sub_nonneg.mpr hθ1]
          have hy0l : f₁ 1 ≤ (1 - θ) * f₂ 1 + θ * f₁ 1 := by nlinarith [sub_nonneg.mpr hθ1]
          have hy0r : (1 - θ) * f₂ 1 + θ * f₁ 1 ≤ f₂ 1 := by nlinarith [sub_nonneg.mpr hθ1]
          rw [dist_taxicab_fin3, dist_taxicab_fin3]
          simp only [pu, pd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkVec3_zero,
            mkVec3_one, mkVec3_two, hf12, hf22, show (1 - θ) * 1 + θ * 1 = 1 by ring, sub_self,
            abs_zero, add_zero, abs_of_nonneg (sub_nonneg.mpr hx0l),
            abs_of_nonpos (sub_nonpos.mpr hx0r), abs_of_nonneg (sub_nonneg.mpr hy0l),
            abs_of_nonpos (sub_nonpos.mpr hy0r)]
          have hid : (((1 - θ) * x0p + θ * x1p - f₁ 0) +
              (((1 - θ) * f₂ 1 + θ * f₁ 1) - f₁ 1)) -
              (-(((1 - θ) * x0p + θ * x1p) - f₂ 0) +
              -(((1 - θ) * f₂ 1 + θ * f₁ 1) - f₂ 1)) = c := by
            dsimp [x0p, x1p, dy]; ring
          rw [hid, abs_of_pos hc0]
        · have hpt : pd + t • mkVec3 0 (-1) 0 = mkVec3 x1p (f₁ 1 - t) 1 := by
            ext i; fin_cases i <;> simp [pd]; ring
          rw [hpt]; exact hd_p t ht
      refine one_branch_vertical_rays_not_subset_taxicabCone ha2' hA hκ hdeg' hC_conn hC_sub
        (x0p := x0p) (x1p := x1p) (y₀ := f₁ 1) (y₁ := f₂ 1) ?_ ?_
      · exact fun t ht ↦ Or.inl (Or.inl ⟨t, ht, by ext i; fin_cases i <;> simp [pu]⟩)
      · exact fun t ht ↦ Or.inr ⟨t, ht, by
          ext i; fin_cases i
          · simp [pd]
          · simp [pd]; ring
          · simp [pd]⟩
  · have hquad : {x ∈ slicingPlane | f₂ 0 ≤ x 0 ∧ x 1 ≤ f₁ 1} ⊆
        taxicabCone a A κ ∩ slicingPlane := by
      rintro x ⟨hxS, hx0, hx1⟩
      rw [← heq, mem_twoFociHyperbola_iff]; refine ⟨hxS, ?_⟩
      rw [dist_taxicab_fin3, dist_taxicab_fin3, mem_slicingPlane_iff.mp hxS, hf12, hf22,
        sub_self, abs_zero, add_zero, add_zero,
        abs_of_nonneg (sub_nonneg.mpr (hxle.trans hx0)), abs_of_nonpos (sub_nonpos.mpr hx1),
        abs_of_nonneg (sub_nonneg.mpr hx0), abs_of_nonpos (sub_nonpos.mpr (hx1.trans hyle))]
      have hid : (x 0 - f₁ 0 + -(x 1 - f₁ 1)) - (x 0 - f₂ 0 + -(x 1 - f₂ 1)) = c := by
        dsimp [dx, dy] at heq_c; linarith only [heq_c]
      rw [hid]; exact abs_of_pos hc0
    by_cases ha2 : a 2 = 0
    · exact horiz_quadrant_not_subset ⟨ha, ha2⟩ hA hκ hdeg (f₂ 0) (f₁ 1) hquad
    · obtain ⟨ha2', hdeg', hcone_eq⟩ := nonhoriz_rescale ha2 hdeg κ
      rw [← hcone_eq] at hquad
      exact not_quadrant_subset_taxicabCone ha2' hA hκ hdeg' (f₂ 0) (f₁ 1) hquad
  · by_cases ha2 : a 2 = 0
    · exact horiz_hyperbola_opp_side_contradiction hf₁ hf₂ hxle hyle hdydx hgt hc
        ⟨ha, ha2⟩ hA hκ hdeg heq
    · obtain ⟨ha2', hdeg', hcone_eq⟩ := nonhoriz_rescale ha2 hdeg κ
      rw [← hcone_eq] at heq
      exact nonhoriz_hyperbola_opp_side_contradiction hf₁ hf₂ hxle hyle hdydx hgt hc
        ha2' hA hκ hdeg' heq

private lemma twoFociHyperbola_ne_of_xy_le {f₁ f₂ a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    {c κ : ℝ} (hf₁ : f₁ ∈ slicingPlane) (hf₂ : f₂ ∈ slicingPlane)
    (hxle : f₁ 0 ≤ f₂ 0) (hyle : f₁ 1 ≤ f₂ 1)
    (hc0 : 0 < c) (hc : c < dist f₁ f₂) (ha : a ≠ 0) (hA : A ≠ 0) (hκ : 0 < κ)
    (hdeg : IsNondegenerateCone A a) :
    twoFociHyperbola f₁ f₂ c ≠ taxicabCone a A κ ∩ slicingPlane := by
  by_cases hdydx : f₂ 1 - f₁ 1 ≤ f₂ 0 - f₁ 0
  · exact twoFociHyperbola_ne_of_ordered hf₁ hf₂ hxle hyle hdydx hc0 hc ha hA hκ hdeg
  · have hdxdy : f₂ 0 - f₁ 0 ≤ f₂ 1 - f₁ 1 := (not_le.mp hdydx).le
    let Φ := sliceCoordMap (Equiv.swap (0 : Fin 3) 1) (fun _ ↦ 1)
    have hΦ_S := sliceCoordMap_slicingPlane (σ := Equiv.swap (0 : Fin 3) 1) (ε := fun _ ↦ 1)
      (by decide) rfl
    intro heq
    have hΦ0 : (Φ f₁) 0 ≤ (Φ f₂) 0 := by
      simpa [Φ, show (Equiv.swap (0 : Fin 3) 1).symm 0 = 1 by decide] using hyle
    have hΦ1 : (Φ f₁) 1 ≤ (Φ f₂) 1 := by
      simpa [Φ, show (Equiv.swap (0 : Fin 3) 1).symm 1 = 0 by decide] using hxle
    have hΦd : (Φ f₂) 1 - (Φ f₁) 1 ≤ (Φ f₂) 0 - (Φ f₁) 0 := by
      simpa [Φ, show (Equiv.swap (0 : Fin 3) 1).symm 0 = 1 by decide,
        show (Equiv.swap (0 : Fin 3) 1).symm 1 = 0 by decide] using hdxdy
    exact twoFociHyperbola_ne_of_ordered ((hΦ_S _).mpr hf₁) ((hΦ_S _).mpr hf₂)
      hΦ0 hΦ1 hΦd hc0 (by simpa [Φ.dist_map] using hc)
      (fun hz ↦ ha (Φ.injective (by simpa using hz)))
      (fun hz ↦ hA (Φ.injective (by simpa using hz))) hκ
      ((sliceCoordMap_nondeg _ _ _ _).mpr hdeg)
      (twoFociHyperbola_eq_of_sliceCoordMap (by decide) rfl heq)

private lemma twoFociHyperbola_ne_of_x_le {f₁ f₂ a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    {c κ : ℝ} (hf₁ : f₁ ∈ slicingPlane) (hf₂ : f₂ ∈ slicingPlane)
    (hxle : f₁ 0 ≤ f₂ 0)
    (hc0 : 0 < c) (hc : c < dist f₁ f₂) (ha : a ≠ 0) (hA : A ≠ 0) (hκ : 0 < κ)
    (hdeg : IsNondegenerateCone A a) :
    twoFociHyperbola f₁ f₂ c ≠ taxicabCone a A κ ∩ slicingPlane := by
  by_cases hyle : f₁ 1 ≤ f₂ 1
  · exact twoFociHyperbola_ne_of_xy_le hf₁ hf₂ hxle hyle hc0 hc ha hA hκ hdeg
  · have hygt : f₂ 1 ≤ f₁ 1 := (not_le.mp hyle).le
    let Φ := sliceCoordMap (Equiv.refl (Fin 3)) (fun i ↦ if i = 1 then -1 else 1)
    have hΦ_S := sliceCoordMap_slicingPlane (σ := Equiv.refl (Fin 3))
      (ε := fun i ↦ if i = 1 then -1 else 1) rfl (by decide)
    intro heq
    have hΦ0 : (Φ f₁) 0 ≤ (Φ f₂) 0 := by
      simp only [Φ, sliceCoordMap_apply, Equiv.refl_symm, Equiv.refl_apply]; norm_num; exact hxle
    have hΦ1 : (Φ f₁) 1 ≤ (Φ f₂) 1 := by
      simp only [Φ, sliceCoordMap_apply, Equiv.refl_symm, Equiv.refl_apply]; norm_num; exact hygt
    exact twoFociHyperbola_ne_of_xy_le ((hΦ_S _).mpr hf₁) ((hΦ_S _).mpr hf₂)
      hΦ0 hΦ1 hc0 (by simpa [Φ.dist_map] using hc)
      (fun hz ↦ ha (Φ.injective (by simpa using hz)))
      (fun hz ↦ hA (Φ.injective (by simpa using hz))) hκ
      ((sliceCoordMap_nondeg _ _ _ _).mpr hdeg)
      (twoFociHyperbola_eq_of_sliceCoordMap rfl (by decide) heq)

/-- Section 6.4 general non-realizability of two-foci taxicab hyperbolas: no non-degenerate
two-foci taxicab hyperbola (`0 < c < dist f₁ f₂`) equals a nondegenerate cone slice
`taxicabCone a A κ ∩ slicingPlane`. -/
theorem twoFociHyperbola_ne_taxicabCone {f₁ f₂ a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {c κ : ℝ}
    (hf₁ : f₁ ∈ slicingPlane) (hf₂ : f₂ ∈ slicingPlane)
    (hc0 : 0 < c) (hc : c < dist f₁ f₂) (ha : a ≠ 0) (hA : A ≠ 0) (hκ : 0 < κ)
    (hdeg : IsNondegenerateCone A a) :
    twoFociHyperbola f₁ f₂ c ≠ taxicabCone a A κ ∩ slicingPlane := by
  by_cases hxle : f₁ 0 ≤ f₂ 0
  · exact twoFociHyperbola_ne_of_x_le hf₁ hf₂ hxle hc0 hc ha hA hκ hdeg
  · have hxgt : f₂ 0 ≤ f₁ 0 := (not_le.mp hxle).le
    rw [show twoFociHyperbola f₁ f₂ c = twoFociHyperbola f₂ f₁ c by
      ext x; simp only [mem_twoFociHyperbola_iff, abs_sub_comm (dist x f₁) (dist x f₂)]]
    exact twoFociHyperbola_ne_of_x_le hf₂ hf₁ hxgt hc0 (by rwa [dist_comm]) ha hA hκ hdeg

/-- Concrete non-vacuity witness verifying all hypotheses and the conclusion of
`twoFociHyperbola_ne_taxicabCone`. -/
theorem twoFociHyperbola_ne_taxicabCone_witness :
    let f₁ := mkVec3 (-2) 0 1
    let f₂ := mkVec3 2 0 1
    let a := mkVec3 0 0 1
    let A := mkVec3 0 0 1
    let κ : ℝ := 1
    let c : ℝ := 2
    f₁ ∈ slicingPlane ∧ f₂ ∈ slicingPlane ∧ f₁ ≠ f₂ ∧ 0 < c ∧ c < dist f₁ f₂ ∧
      a ≠ 0 ∧ A ≠ 0 ∧ 0 < κ ∧ IsNondegenerateCone A a ∧
      twoFociHyperbola f₁ f₂ c ≠ taxicabCone a A κ ∩ slicingPlane := by
  dsimp only
  have hf₁ : mkVec3 (-2) 0 1 ∈ slicingPlane := rfl
  have hf₂ : mkVec3 2 0 1 ∈ slicingPlane := rfl
  have hfne : mkVec3 (-2) 0 1 ≠ mkVec3 2 0 1 := fun h ↦ by
    have h0 := congrArg (· 0) h; simp at h0; norm_num at h0
  have hc0 : (0 : ℝ) < 2 := by norm_num
  have hdist : (2 : ℝ) < dist (mkVec3 (-2) 0 1) (mkVec3 2 0 1) := by
    rw [dist_taxicab_fin3]; norm_num
  have ha : mkVec3 0 0 1 ≠ 0 := fun h ↦ by simpa using congrArg (· 2) h
  have hdeg : IsNondegenerateCone (mkVec3 0 0 1) (mkVec3 0 0 1) := by
    rw [isNondegenerateCone_def]; norm_num
  exact ⟨hf₁, hf₂, hfne, hc0, hdist, ha, ha, zero_lt_one, hdeg,
    twoFociHyperbola_ne_taxicabCone hf₁ hf₂ hc0 hdist ha ha zero_lt_one hdeg⟩

end TwoFociHyperbola
end Papers.arxiv_2207_07865
