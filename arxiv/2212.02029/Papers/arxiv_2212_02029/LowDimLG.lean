module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Livschitz, Weiqing Gu, "The LG
   Fibration", arXiv:2212.02029, https://arxiv.org/abs/2212.02029. Original paper copyright (c)
   2022 Daniel Livschitz, Weiqing Gu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2212_02029.LGDefs
public import Papers.arxiv_2212_02029.HopfAndBackground

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Section 3: Low-Dimensional LG Fibration in `ℝ⁴`

Formalization of Section 3 (`main.tex`, lines 208–508) of Livschitz and Gu, *The LG Fibration*
(`arXiv:2212.02029`), verified under standard Lean axioms:

1. **Section 3.1 — Mapping `S³` to `S³_{G₂}` (`simpleRotGroup 2`)**: `sp3PlusSemicircle`,
   `sp3FullCircle`, `sp3Param` on `sp3Box` covering `S³ ⊆ ℝ⁴`, contraction `f3`, boundary
   evaluation at `θ₃ = π`, `f3_image_sp3Box_eq_univ`, and `f3_polar_nonunique_witness`.
2. **Section 3.2 — Projection from `S³_{G₂}` to `S²` and Erratum 2**: modular shift identities
   for `realModPi` and `s1Sign`, literal `arctan (y / x)` map `proj3PaperArctan` with Erratum 2
   counterexample and discrepancy theorem, and `proj3` with `proj3_bicomplexRot` and
   `surjective_proj3`.
3. **Section 3.3 — Half Torus Visualization and `LG` for `S³`**: `halfTorus`, bijection `h3`
   with inverse `h3Inv` for `1 ≤ a₂`, limit `tendsto_partialTorus_two_zero` as `a₂ → 0`, limit
   map `mu3`, and Definition 3.7 `lg3` factoring through `proj3 ∘ f3` and `mu3 a₂ ∘ h3 a₂ ∘ f3`.
-/

public section

namespace Papers.arxiv_2212_02029

open scoped Topology

/-! ### Private Circle and Angle Recovery Helpers -/

private lemma unit_circle_upper_angle {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = 1) (hy : 0 ≤ y) :
    Real.arccos x ∈ Set.Icc 0 Real.pi ∧
      Real.cos (Real.arccos x) = x ∧ Real.sin (Real.arccos x) = y := by
  refine ⟨⟨Real.arccos_nonneg x, Real.arccos_le_pi x⟩,
    Real.cos_arccos (by nlinarith [sq_nonneg y]) (by nlinarith [sq_nonneg y]), ?_⟩
  rw [Real.sin_arccos, show 1 - x ^ 2 = y ^ 2 by linarith, Real.sqrt_sq hy]

private lemma unit_circle_full_angle {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = 1) :
    (if 0 ≤ y then Real.arccos x else 2 * Real.pi - Real.arccos x) ∈ Set.Ico 0 (2 * Real.pi) ∧
      Real.cos (if 0 ≤ y then Real.arccos x else 2 * Real.pi - Real.arccos x) = x ∧
      Real.sin (if 0 ≤ y then Real.arccos x else 2 * Real.pi - Real.arccos x) = y := by
  split_ifs with hy
  · obtain ⟨hIcc, hcos, hsin⟩ := unit_circle_upper_angle hxy hy
    exact ⟨⟨hIcc.1, hIcc.2.trans_lt (by linarith [Real.pi_pos])⟩, hcos, hsin⟩
  · have hx_gt : -1 < x := by nlinarith [sq_nonneg (x + 1)]
    have hx_lt : x < 1 := by nlinarith [sq_nonneg (x - 1)]
    refine ⟨⟨by linarith [Real.arccos_lt_pi.mpr hx_gt, Real.pi_pos],
        by linarith [Real.arccos_pos.mpr hx_lt]⟩,
      by rw [Real.cos_two_pi_sub, Real.cos_arccos hx_gt.le hx_lt.le], ?_⟩
    rw [Real.sin_two_pi_sub, Real.sin_arccos, show 1 - x ^ 2 = (-y) ^ 2 by linarith,
      Real.sqrt_sq (by linarith)]; ring

private lemma exists_semicircle_pair_mul {x y r : ℝ} (hr : 0 ≤ r) (hxy : x ^ 2 + y ^ 2 = r ^ 2) :
    ∃ θ ∈ Set.Ico 0 Real.pi, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      Real.cos θ * (s * r) = x ∧ Real.sin θ * (s * r) = y := by
  by_cases hr0 : r = 0
  · exact ⟨0, ⟨le_rfl, Real.pi_pos⟩, 1, Or.inl rfl,
      by simp [hr0, show x = 0 by nlinarith], by simp [hr0, show y = 0 by nlinarith]⟩
  have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
  let s : ℝ := if 0 < y ∨ (y = 0 ∧ 0 ≤ x) then 1 else -1
  have hs : s = 1 ∨ s = -1 := by dsimp [s]; split_ifs <;> simp
  have hunit : (s * x / r) ^ 2 + (s * y / r) ^ 2 = 1 := by
    have hs_sq : s ^ 2 = 1 := by rcases hs with h | h <;> simp [h]
    calc (s * x / r) ^ 2 + (s * y / r) ^ 2 = s ^ 2 * (x ^ 2 + y ^ 2) / r ^ 2 := by ring
      _ = 1 := by rw [hs_sq, one_mul, hxy, div_self (pow_ne_zero 2 hr_pos.ne')]
  have hy_nn : 0 ≤ s * y / r := div_nonneg (by
    dsimp [s]; split_ifs with h
    · rcases h with hy | ⟨rfl, _⟩ <;> linarith
    · rcases lt_or_ge y 0 with hy | hy
      · linarith
      · simp [le_antisymm (not_lt.mp fun hgt ↦ h (Or.inl hgt)) hy]) hr_pos.le
  have hx_gt : -1 < s * x / r := by
    refine lt_of_le_of_ne (by nlinarith [sq_nonneg (s * y / r)]) fun hneg ↦ ?_
    have hy0 : s * y / r = 0 := by nlinarith [sq_nonneg (s * y / r)]
    have hy0' : y = 0 :=
      (mul_eq_zero.mp ((div_eq_zero_iff.mp hy0).resolve_right hr_pos.ne')).resolve_left
        (by rcases hs with h | h <;> simp [h])
    dsimp [s] at hneg; split_ifs at hneg with h
    · have : 0 ≤ 1 * x / r := div_nonneg (by rcases h with h | ⟨_, h⟩ <;> linarith) hr_pos.le
      linarith
    · have hx_lt : x < 0 := by_contra fun hge ↦ h (Or.inr ⟨hy0', not_lt.mp hge⟩)
      have : 0 < -1 * x / r := div_pos (by linarith) hr_pos; linarith
  obtain ⟨hIcc, hcos, hsin⟩ := unit_circle_upper_angle hunit hy_nn
  refine ⟨Real.arccos (s * x / r), ⟨hIcc.1, Real.arccos_lt_pi.mpr hx_gt⟩, s, hs, ?_, ?_⟩
  · rw [hcos]; rcases hs with h | h <;> rw [h] <;> field_simp [hr_pos.ne']
  · rw [hsin]; rcases hs with h | h <;> rw [h] <;> field_simp [hr_pos.ne']

private lemma circle_angle_recover {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) :
    (if 0 ≤ Real.sin θ then Real.arccos (Real.cos θ)
      else 2 * Real.pi - Real.arccos (Real.cos θ)) = θ := by
  by_cases hpi : θ ≤ Real.pi
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Real.sin_nonneg_of_mem_Icc ⟨hθ.1, hpi⟩) h),
      Real.arccos_cos hθ.1 hpi]
  · have hsin_neg : Real.sin θ < 0 := by
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hθ.2]) (by linarith [not_le.mp hpi])
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hsin_neg)), ← Real.cos_two_pi_sub,
      Real.arccos_cos (by linarith [hθ.2]) (by linarith [not_le.mp hpi])]; ring

/-! ### Section 3.1: Mapping `S³` to `S³_{G₂}` -/

/-- Positive semicircle `S_{p+}^1 = {(cos θ, sin θ) | θ ∈ [0, π)}` (`main.tex`, line 235). -/
noncomputable def sp3PlusSemicircle : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∃ θ ∈ Set.Ico 0 Real.pi, !₂[Real.cos θ, Real.sin θ] = p}

/-- Definitional unfolding of `sp3PlusSemicircle`. -/
theorem sp3PlusSemicircle_def :
    sp3PlusSemicircle = {p | ∃ θ ∈ Set.Ico 0 Real.pi, !₂[Real.cos θ, Real.sin θ] = p} := by rfl

/-- Membership criterion for `sp3PlusSemicircle`. -/
@[simp]
theorem mem_sp3PlusSemicircle_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ sp3PlusSemicircle ↔ ∃ θ ∈ Set.Ico 0 Real.pi, !₂[Real.cos θ, Real.sin θ] = p := by
  rw [sp3PlusSemicircle_def]; rfl

/-- Full circle `S_p^1 = {(cos θ, sin θ) | θ ∈ [0, 2π)}` (`main.tex`, line 238). -/
noncomputable def sp3FullCircle : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∃ θ ∈ Set.Ico 0 (2 * Real.pi), !₂[Real.cos θ, Real.sin θ] = p}

/-- Definitional unfolding of `sp3FullCircle`. -/
theorem sp3FullCircle_def : sp3FullCircle =
    {p : EuclideanSpace ℝ (Fin 2) |
      ∃ θ ∈ Set.Ico 0 (2 * Real.pi), !₂[Real.cos θ, Real.sin θ] = p} := by rfl

/-- Membership criterion for `sp3FullCircle`. -/
@[simp]
theorem mem_sp3FullCircle_iff (p : EuclideanSpace ℝ (Fin 2)) : p ∈ sp3FullCircle ↔
    ∃ θ ∈ Set.Ico 0 (2 * Real.pi), !₂[Real.cos θ, Real.sin θ] = p := by
  rw [sp3FullCircle_def]; rfl

/-- `sp3FullCircle` coincides with the unit circle `S¹ ⊆ ℝ²`. -/
theorem sp3FullCircle_eq_sphere :
    sp3FullCircle = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  ext p; rw [mem_sp3FullCircle_iff, Metric.mem_sphere, dist_zero_right]
  refine ⟨fun ⟨θ, _, hθ⟩ ↦ ?_, fun hp ↦ ?_⟩
  · subst hθ; have hsq : ‖(!₂[Real.cos θ, Real.sin θ] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (!₂[Real.cos θ, Real.sin θ] : EuclideanSpace ℝ (Fin 2))]
  · have hsq : p 0 ^ 2 + p 1 ^ 2 = 1 := by
      have h := EuclideanSpace.real_norm_sq_eq p
      rw [hp, one_pow, Fin.sum_univ_two] at h; simpa using h.symm
    obtain ⟨hmem, hcos, hsin⟩ := unit_circle_full_angle hsq
    exact ⟨_, hmem, by ext i; fin_cases i <;> simp [hcos, hsin]⟩

/-- Particular `S³` coordinate parametrization `S_p^3` (`main.tex`, lines 240–245). -/
noncomputable def sp3Param (θ₁ θ₂ θ₃ : ℝ) : EuclideanSpace ℝ (Fin 4) := spFullVec 2 ![θ₁, θ₂, θ₃]

/-- Definitional unfolding of `sp3Param`. -/
theorem sp3Param_def (θ₁ θ₂ θ₃ : ℝ) : sp3Param θ₁ θ₂ θ₃ = spFullVec 2 ![θ₁, θ₂, θ₃] := by rfl

/-- Explicit coordinate formula for `sp3Param`. -/
@[simp]
theorem sp3Param_apply (θ₁ θ₂ θ₃ : ℝ) :
    sp3Param θ₁ θ₂ θ₃ = !₂[Real.cos θ₁ * Real.cos θ₃, Real.sin θ₁ * Real.cos θ₃,
      Real.cos θ₂ * Real.sin θ₃, Real.sin θ₂ * Real.sin θ₃] := by
  rw [sp3Param_def]; ext i; fin_cases i
  · change spFullVec 2 ![θ₁, θ₂, θ₃] ⟨(0 : Fin 2).val, by decide⟩ = _
    rw [spFullVec_succ_left 1]
    change Real.cos (spLastAngle (n := 1) ![θ₁, θ₂, θ₃]) *
      spPlusVec 1 (spLeftAngles (n := 1) ![θ₁, θ₂, θ₃]) ⟨(0 : Fin 1).val, by decide⟩ = _
    rw [spPlusVec_succ_left 0]; simp [spLastAngle_def, mul_comm]
  · change spFullVec 2 ![θ₁, θ₂, θ₃] ⟨(1 : Fin 2).val, by decide⟩ = _
    rw [spFullVec_succ_left 1]
    change Real.cos (spLastAngle (n := 1) ![θ₁, θ₂, θ₃]) *
      spPlusVec 1 (spLeftAngles (n := 1) ![θ₁, θ₂, θ₃]) ⟨2 ^ 0 + (0 : Fin 1).val, by decide⟩ = _
    rw [spPlusVec_succ_right 0]; simp [spLastAngle_def, mul_comm]
  · change spFullVec 2 ![θ₁, θ₂, θ₃] ⟨2 ^ 1 + (0 : Fin 2).val, by decide⟩ = _
    rw [spFullVec_succ_right 1]
    change Real.sin (spLastAngle (n := 1) ![θ₁, θ₂, θ₃]) *
      spFullVec 1 (spRightAngles (n := 1) ![θ₁, θ₂, θ₃]) ⟨(0 : Fin 1).val, by decide⟩ = _
    rw [spFullVec_succ_left 0]; simp [spLastAngle_def, mul_comm]
  · change spFullVec 2 ![θ₁, θ₂, θ₃] ⟨2 ^ 1 + (1 : Fin 2).val, by decide⟩ = _
    rw [spFullVec_succ_right 1]
    change Real.sin (spLastAngle (n := 1) ![θ₁, θ₂, θ₃]) *
      spFullVec 1 (spRightAngles (n := 1) ![θ₁, θ₂, θ₃]) ⟨2 ^ 0 + (0 : Fin 1).val, by decide⟩ = _
    rw [spFullVec_succ_right 0]; simp [spLastAngle_def, mul_comm]

/-- Every point `sp3Param θ₁ θ₂ θ₃` lies on `S³ ⊆ ℝ⁴`. -/
theorem sp3Param_mem_sphere (θ₁ θ₂ θ₃ : ℝ) :
    sp3Param θ₁ θ₂ θ₃ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [sp3Param_def]; exact spFullVec_mem_sphere 2 ![θ₁, θ₂, θ₃]

/-- Particular `S³` parameter box `[0, π) × [0, 2π) × [0, π]` (`main.tex`, line 240). -/
def sp3Box : Set (Fin 3 → ℝ) := spFullBox 2

/-- Definitional unfolding of `sp3Box`. -/
theorem sp3Box_def : sp3Box = spFullBox 2 := by rfl

/-- Membership characterization of `sp3Box`. -/
@[simp]
theorem mem_sp3Box_iff (θ : Fin 3 → ℝ) : θ ∈ sp3Box ↔
    θ 0 ∈ Set.Ico 0 Real.pi ∧ θ 1 ∈ Set.Ico 0 (2 * Real.pi) ∧ θ 2 ∈ Set.Icc 0 Real.pi := by
  rw [sp3Box_def, mem_spFullBox_succ_succ_iff, mem_spPlusBox_iff, mem_spFullBox_one_iff,
    spLastAngle_def]
  refine ⟨fun ⟨hL, hR, hlast⟩ ↦ ⟨by simpa using hL ⟨0, by decide⟩, by simpa using hR, hlast⟩,
    fun ⟨h0, h1, h2⟩ ↦ ⟨fun i ↦ by fin_cases i; simpa using h0, by simpa using h1, h2⟩⟩

/-- `sp3Param` maps `sp3Box` surjectively onto `S³ ⊆ ℝ⁴` (`main.tex`, lines 240–245). -/
theorem sp3Param_image_eq_sphere :
    (fun θ : Fin 3 → ℝ ↦ sp3Param (θ 0) (θ 1) (θ 2)) '' sp3Box =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  ext x; refine ⟨fun ⟨θ, _, hθ⟩ ↦ hθ ▸ sp3Param_mem_sphere (θ 0) (θ 1) (θ 2), fun hx ↦ ?_⟩
  have hx_sq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq x
    rw [mem_sphere_zero_iff_norm.mp hx, one_pow, Fin.sum_univ_four] at h; linarith
  let r₁ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
  let r₂ := Real.sqrt (x 2 ^ 2 + x 3 ^ 2)
  have hr₁_nn : 0 ≤ r₁ := Real.sqrt_nonneg _
  have hr₂_nn : 0 ≤ r₂ := Real.sqrt_nonneg _
  have hr₁_sq : r₁ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hr₂_sq : r₂ ^ 2 = x 2 ^ 2 + x 3 ^ 2 := Real.sq_sqrt (by positivity)
  have hcos_arc : Real.cos (Real.arccos r₁) = r₁ :=
    Real.cos_arccos (by linarith) (by nlinarith [sq_nonneg r₂])
  have hsin_arc : Real.sin (Real.arccos r₁) = r₂ := by
    rw [Real.sin_arccos, show 1 - r₁ ^ 2 = r₂ ^ 2 by linarith, Real.sqrt_sq hr₂_nn]
  obtain ⟨θ₁, hθ₁, s, hs, hx0, hx1⟩ := exists_semicircle_pair_mul hr₁_nn hr₁_sq.symm
  let θ₃ := if s = 1 then Real.arccos r₁ else Real.pi - Real.arccos r₁
  have hθ₃ : θ₃ ∈ Set.Icc 0 Real.pi := by
    have hnn := Real.arccos_nonneg r₁
    have hle := Real.arccos_le_pi_div_two.mpr hr₁_nn
    dsimp [θ₃]; split_ifs <;> exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos3 : Real.cos θ₃ = s * r₁ := by
    dsimp [θ₃]; split_ifs with hs1
    · simp [hs1, hcos_arc]
    · obtain rfl : s = -1 := hs.resolve_left hs1; simp [Real.cos_pi_sub, hcos_arc]
  have hsin3 : Real.sin θ₃ = r₂ := by
    dsimp [θ₃]; split_ifs
    · exact hsin_arc
    · rw [Real.sin_pi_sub, hsin_arc]
  obtain ⟨θ₂, hθ₂, hx2, hx3⟩ : ∃ θ₂ ∈ Set.Ico 0 (2 * Real.pi),
      Real.cos θ₂ * r₂ = x 2 ∧ Real.sin θ₂ * r₂ = x 3 := by
    by_cases hr₂ : r₂ = 0
    · exact ⟨0, ⟨le_rfl, Real.two_pi_pos⟩, by simp [hr₂, show x 2 = 0 by nlinarith],
        by simp [hr₂, show x 3 = 0 by nlinarith]⟩
    · have hr₂_pos : 0 < r₂ := lt_of_le_of_ne hr₂_nn (Ne.symm hr₂)
      obtain ⟨hmem, hcos, hsin⟩ := unit_circle_full_angle (by field_simp [hr₂_pos.ne']; linarith :
        (x 2 / r₂) ^ 2 + (x 3 / r₂) ^ 2 = 1)
      exact ⟨_, hmem, by rw [hcos]; field_simp [hr₂_pos.ne'],
        by rw [hsin]; field_simp [hr₂_pos.ne']⟩
  refine ⟨![θ₁, θ₂, θ₃], (mem_sp3Box_iff _).mpr ⟨hθ₁, hθ₂, hθ₃⟩, ?_⟩
  change sp3Param θ₁ θ₂ θ₃ = x; rw [sp3Param_apply]
  ext i; fin_cases i <;> [simpa [hcos3] using hx0; simpa [hcos3] using hx1;
    simpa [hsin3] using hx2; simpa [hsin3] using hx3]

/-- Contraction map `f : S_p^3 → S³_{G₂}` (`main.tex`, lines 250–268). -/
noncomputable def f3 (θ₁ θ₂ θ₃ : ℝ) : simpleRotGroup 2 :=
  contractionGen 2 (by decide) ![θ₁, θ₂, θ₃]

/-- Definitional unfolding of `f3`. -/
theorem f3_def (θ₁ θ₂ θ₃ : ℝ) :
    f3 θ₁ θ₂ θ₃ = contractionGen 2 (by decide) ![θ₁, θ₂, θ₃] := by rfl

/-- Every `bicomplexRot θ ψ` lies in `simpleRotGroup 2`. -/
theorem bicomplexRot_mem_simpleRotGroup (θ ψ : ℝ) : bicomplexRot θ ψ ∈ simpleRotGroup 2 := by
  rw [bicomplexRot_def]; exact rotProd_mem_simpleRotGroup ![θ, ψ]

/-- Evaluation of `f3` away from the boundary `θ₃ = π` (`main.tex`, lines 263–271). -/
theorem f3_coe_lt_pi (θ₁ θ₂ : ℝ) {θ₃ : ℝ} (hθ₃ : θ₃ ∈ Set.Ico 0 Real.pi) :
    (f3 θ₁ θ₂ θ₃ : Multicomplex ℝ 2) = bicomplexRot θ₂ θ₃ := by
  rw [f3_def, contractionGen_coe, bicomplexRot_def]; congr 1; ext k; fin_cases k
  · rw [contractionAngles_apply_zero (by decide)]; simp [hθ₃.2.ne]
  · rw [contractionAngles_apply_pos (by decide) _ (by decide)]; simp [hθ₃.2.ne]

/-- Boundary evaluation of `f3` at `θ₃ = π` (`main.tex`, line 257). -/
theorem f3_coe_eq_pi (θ₁ θ₂ : ℝ) :
    (f3 θ₁ θ₂ Real.pi : Multicomplex ℝ 2) =
      bicomplexRot (if θ₂ < Real.pi then θ₂ + Real.pi else θ₂ - Real.pi) 0 ∧
      bicomplexRot (if θ₂ < Real.pi then θ₂ + Real.pi else θ₂ - Real.pi) 0 =
        -bicomplexRot θ₂ 0 := by
  refine ⟨?_, ?_⟩
  · rw [f3_def, contractionGen_coe, bicomplexRot_def]; congr 1; ext k; fin_cases k
    · rw [contractionAngles_apply_zero (by decide)]; simp; split_ifs with h <;> simp [h]
    · rw [contractionAngles_apply_pos (by decide) _ (by decide)]; simp
  · rw [bicomplexRot_expand, bicomplexRot_expand]; split_ifs
    · simp [Real.cos_add_pi, Real.sin_add_pi, map_neg, neg_smul]; abel
    · simp [Real.cos_sub_pi, Real.sin_sub_pi, map_neg, neg_smul]; abel

/-- Surjectivity of `f3` from `sp3Box` onto `simpleRotGroup 2` (`main.tex`, line 277). -/
theorem f3_image_sp3Box_eq_univ :
    (fun θ : Fin 3 → ℝ ↦ f3 (θ 0) (θ 1) (θ 2)) '' sp3Box = Set.univ := by
  ext w; simp only [Set.mem_image, Set.mem_univ, iff_true]
  let φ := rotAngleOf w
  have hφ := (Multicomplex.mem_fundamentalDomain_iff 2 φ).mp (rotAngleOf_mem w)
  refine ⟨![0, φ 0, φ 1], (mem_sp3Box_iff _).mpr ⟨⟨le_rfl, Real.pi_pos⟩,
    hφ.1 (by decide), ⟨(hφ.2 1 (by decide)).1, (hφ.2 1 (by decide)).2.le⟩⟩, ?_⟩
  apply Subtype.ext; change (f3 0 (φ 0) (φ 1) : Multicomplex ℝ 2) = w.1
  rw [f3_coe_lt_pi 0 (φ 0) (hφ.2 1 (by decide)), bicomplexRot_def,
    show (![φ 0, φ 1] : Fin 2 → ℝ) = φ from by ext k; fin_cases k <;> rfl]
  exact rotProd_rotAngleOf w

/-- Polar non-uniqueness witness: `sp3Param 0 0 0 = sp3Param 0 1 0 = !₂[1, 0, 0, 0]`, while
`f3 0 0 0 ≠ f3 0 1 0`. -/
theorem f3_polar_nonunique_witness :
    sp3Param 0 0 0 = !₂[1, 0, 0, 0] ∧ sp3Param 0 1 0 = !₂[1, 0, 0, 0] ∧ f3 0 0 0 ≠ f3 0 1 0 := by
  refine ⟨by ext i; fin_cases i <;> simp, by ext i; fin_cases i <;> simp, fun heq ↦ ?_⟩
  have hcoe := congrArg (Subtype.val : simpleRotGroup 2 → Multicomplex ℝ 2) heq
  rw [f3_coe_lt_pi 0 0 ⟨le_rfl, Real.pi_pos⟩, f3_coe_lt_pi 0 1 ⟨le_rfl, Real.pi_pos⟩,
    bicomplexRot_def, bicomplexRot_def] at hcoe
  have hdom0 : (![0, 0] : Fin 2 → ℝ) ∈ Multicomplex.fundamentalDomain 2 :=
    (Multicomplex.mem_fundamentalDomain_iff 2 _).mpr ⟨fun _ ↦ ⟨le_rfl, Real.two_pi_pos⟩,
      fun k hk ↦ by fin_cases k <;> [simp at hk; exact ⟨le_rfl, Real.pi_pos⟩]⟩
  have hdom1 : (![1, 0] : Fin 2 → ℝ) ∈ Multicomplex.fundamentalDomain 2 :=
    (Multicomplex.mem_fundamentalDomain_iff 2 _).mpr
      ⟨fun _ ↦ by simp only [Fin.zero_eta, Matrix.cons_val_zero]; exact ⟨zero_le_one,
          by linarith [Real.pi_gt_three]⟩,
       fun k hk ↦ by fin_cases k <;> [simp at hk; exact ⟨le_rfl, Real.pi_pos⟩]⟩
  exact absurd (congrFun (Multicomplex.rotProd_injOn 2 hdom0 hdom1 hcoe) 0) (by norm_num)

/-! ### Section 3.2: Projection from `S³_{G₂}` to `S²` and Erratum 2 -/

/-- On `[0, π)`, `realModPi θ = θ` (`main.tex`, line 351). -/
theorem realModPi_eq_self_of_mem_Ico {θ : ℝ} (hθ : θ ∈ Set.Ico 0 Real.pi) : realModPi θ = θ := by
  rw [realModPi_def, Int.floor_eq_zero_iff.mpr
    ⟨div_nonneg hθ.1 Real.pi_pos.le, (div_lt_one Real.pi_pos).mpr hθ.2⟩]; simp

/-- On `[0, π)`, `θ - realModPi θ = 0` (`main.tex`, line 351). -/
theorem sub_realModPi_eq_zero {θ : ℝ} (hθ : θ ∈ Set.Ico 0 Real.pi) : θ - realModPi θ = 0 := by
  rw [realModPi_eq_self_of_mem_Ico hθ, sub_self]

/-- On `[π, 2π)`, `θ - realModPi θ = π` (`main.tex`, line 354). -/
theorem sub_realModPi_eq_pi {θ : ℝ} (hθ : θ ∈ Set.Ico Real.pi (2 * Real.pi)) :
    θ - realModPi θ = Real.pi := by
  rw [realModPi_def, Int.floor_eq_iff.mpr
    ⟨by rw [Int.cast_one, le_div_iff₀ Real.pi_pos]; linarith [hθ.1],
     by rw [Int.cast_one, div_lt_iff₀ Real.pi_pos]; linarith [hθ.2]⟩,
    Int.cast_one, one_mul, sub_sub_cancel]

/-- Exponential modular identity (`main.tex`, lines 351–368). -/
theorem exp_i_theta_sub_mod_pi (θ : ℝ) :
    Complex.exp (Complex.I * ((θ - realModPi θ : ℝ) : ℂ)) = (s1Sign θ : ℂ) ∧
      s1Sign θ = (-1 : ℝ) ^ ⌊(θ - realModPi θ) / Real.pi⌋ ∧
      (θ ∈ Set.Ico 0 Real.pi → s1Sign θ = 1) ∧
      (θ ∈ Set.Ico Real.pi (2 * Real.pi) → s1Sign θ = -1) := by
  refine ⟨?_, s1Sign_eq_neg_one_zpow_mod θ, s1Sign_eq_one_of_mem_Ico, s1Sign_eq_neg_one_of_mem_Ico⟩
  have hsub : θ - realModPi θ = (⌊θ / Real.pi⌋ : ℝ) * Real.pi := by rw [realModPi_def]; ring
  rw [hsub, mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    show Real.cos ((⌊θ / Real.pi⌋ : ℝ) * Real.pi) = s1Sign θ by
      simpa [s1Sign_def] using Real.cos_add_int_mul_pi 0 ⌊θ / Real.pi⌋,
    show Real.sin ((⌊θ / Real.pi⌋ : ℝ) * Real.pi) = 0 by simp [Real.sin_int_mul_pi],
    Complex.ofReal_zero, zero_mul, add_zero]

/-- Literal `arctan (y / x)` projection formula from `main.tex`, line 342. -/
noncomputable def proj3PaperArctan (x y z w : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x, y, s1Sign (Real.arctan (y / x)) * Real.sqrt (z ^ 2 + w ^ 2)]

/-- Definitional unfolding of `proj3PaperArctan`. -/
theorem proj3PaperArctan_def (x y z w : ℝ) : proj3PaperArctan x y z w =
    !₂[x, y, s1Sign (Real.arctan (y / x)) * Real.sqrt (z ^ 2 + w ^ 2)] := by rfl

/-- Coordinate evaluation of `proj3PaperArctan`. -/
@[simp]
theorem proj3PaperArctan_apply (x y z w : ℝ) (i : Fin 3) : proj3PaperArctan x y z w i =
    ![x, y, s1Sign (Real.arctan (y / x)) * Real.sqrt (z ^ 2 + w ^ 2)] i := by
  rw [proj3PaperArctan_def]

/-- Projection `P : S³_{G₂} → S²` (`main.tex`, lines 374–387). -/
noncomputable def proj3 (w : simpleRotGroup 2) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := projGen 2 w

/-- Definitional unfolding of `proj3`. -/
theorem proj3_def (w : simpleRotGroup 2) : proj3 w = projGen 2 w := by rfl

/-- Evaluation of `proj3` on `bicomplexRot θ ψ` (`main.tex`, lines 386–399). -/
theorem proj3_bicomplexRot (θ ψ : ℝ) :
    (proj3 ⟨bicomplexRot θ ψ, bicomplexRot_mem_simpleRotGroup θ ψ⟩ :
        EuclideanSpace ℝ (Fin 3)) =
      !₂[Real.cos θ * Real.cos ψ, Real.sin θ * Real.cos ψ, s1Sign θ * Real.sin ψ] := by
  rw [proj3_def, show (projGen 2 ⟨bicomplexRot θ ψ, bicomplexRot_mem_simpleRotGroup θ ψ⟩ :
      EuclideanSpace ℝ (Fin 3)) = projAngles 2 ![θ, ψ] by
    simpa [bicomplexRot_def] using projGen_rotProd 2 ![θ, ψ]]
  ext i; fin_cases i
  · change projAngles 2 ![θ, ψ] 0 = _; rw [projAngles_zero, Fin.prod_univ_two]; simp
  · change projAngles 2 ![θ, ψ] (Fin.succ 0) = _; rw [projAngles_succ_index]
    simp [show Finset.Ioi (0 : Fin 2) = {1} by decide, show Finset.Iio (0 : Fin 2) = ∅ by decide]
  · change projAngles 2 ![θ, ψ] (Fin.succ 1) = _; rw [projAngles_succ_index]
    simp [show Finset.Ioi (1 : Fin 2) = ∅ by decide,
      show Finset.Iio (1 : Fin 2) = {0} by decide, mul_comm]

/-- Erratum 2 concrete counterexample (`main.tex`, line 342) at `(θ, ψ) = (3π / 4, π / 4)`. -/
theorem proj3PaperArctan_ne_witness :
    let θ : ℝ := 3 * Real.pi / 4
    let ψ : ℝ := Real.pi / 4
    let x : ℝ := Real.cos θ * Real.cos ψ
    let y : ℝ := Real.sin θ * Real.cos ψ
    let z : ℝ := Real.cos θ * Real.sin ψ
    let w : ℝ := Real.sin θ * Real.sin ψ
    ![θ, ψ] ∈ Multicomplex.fundamentalDomain 2 ∧
      (proj3PaperArctan x y z w) 2 = -Real.sqrt 2 / 2 ∧
      ((proj3 ⟨bicomplexRot θ ψ, bicomplexRot_mem_simpleRotGroup θ ψ⟩ :
        EuclideanSpace ℝ (Fin 3)) 2) = Real.sqrt 2 / 2 ∧
      proj3PaperArctan x y z w ≠ (proj3 ⟨bicomplexRot θ ψ,
        bicomplexRot_mem_simpleRotGroup θ ψ⟩ : EuclideanSpace ℝ (Fin 3)) := by
  intro θ ψ x y z w
  have hθ_mem : θ ∈ Set.Ico 0 Real.pi := by
    dsimp [θ]; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hdom : ![θ, ψ] ∈ Multicomplex.fundamentalDomain 2 :=
    (Multicomplex.mem_fundamentalDomain_iff 2 _).mpr
      ⟨fun _ ↦ ⟨hθ_mem.1, hθ_mem.2.trans (by linarith [Real.pi_pos])⟩, fun k hk ↦ by
        fin_cases k
        · simp at hk
        · dsimp [ψ]; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩
  have hcosθ : Real.cos θ = -Real.sqrt 2 / 2 := by
    rw [show θ = Real.pi - Real.pi / 4 by dsimp [θ]; ring, Real.cos_pi_sub,
      Real.cos_pi_div_four]; ring
  have hsinθ : Real.sin θ = Real.sqrt 2 / 2 := by
    rw [show θ = Real.pi - Real.pi / 4 by dsimp [θ]; ring, Real.sin_pi_sub, Real.sin_pi_div_four]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hx : x = -1 / 2 := by dsimp [x]; rw [hcosθ, Real.cos_pi_div_four]; nlinarith [hsq2]
  have hy : y = 1 / 2 := by dsimp [y]; rw [hsinθ, Real.cos_pi_div_four]; nlinarith [hsq2]
  have hz : z = -1 / 2 := by dsimp [z]; rw [hcosθ, Real.sin_pi_div_four]; nlinarith [hsq2]
  have hw : w = 1 / 2 := by dsimp [w]; rw [hsinθ, Real.sin_pi_div_four]; nlinarith [hsq2]
  have hsgn_arc : s1Sign (Real.arctan (y / x)) = -1 := by
    rw [show y / x = -1 by rw [hy, hx]; norm_num, Real.arctan_neg, Real.arctan_one, s1Sign_def,
      show ⌊-(Real.pi / 4) / Real.pi⌋ = -1 by
        rw [show -(Real.pi / 4) / Real.pi = (-1 / 4 : ℝ) by field_simp [Real.pi_ne_zero]]; norm_num,
      zpow_neg_one, inv_neg, inv_one]
  have hsqrt : Real.sqrt (z ^ 2 + w ^ 2) = Real.sqrt 2 / 2 := by
    rw [hz, hw, show (-1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 = (Real.sqrt 2 / 2) ^ 2 by nlinarith [hsq2],
      Real.sqrt_sq (by positivity)]
  have hpaper2 : (proj3PaperArctan x y z w) 2 = -Real.sqrt 2 / 2 := by simp [hsgn_arc, hsqrt]; ring
  have hproj2 : (proj3 ⟨bicomplexRot θ ψ, bicomplexRot_mem_simpleRotGroup θ ψ⟩ :
      EuclideanSpace ℝ (Fin 3)) 2 = Real.sqrt 2 / 2 := by
    rw [proj3_bicomplexRot]; simp [s1Sign_eq_one_of_mem_Ico hθ_mem, ψ, Real.sin_pi_div_four]
  refine ⟨hdom, hpaper2, hproj2, fun heq ↦ ?_⟩
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) heq
  rw [hpaper2, hproj2] at h2; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]

/-- General Erratum 2 discrepancy theorem (`main.tex`, line 342) on
`θ ∈ (π / 2, π) ∪ (π, 3π / 2)` and `ψ ∈ (0, π) \ {π / 2}`. -/
theorem proj3PaperArctan_ne_proj3 {θ ψ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 2) Real.pi ∪ Set.Ioo Real.pi (3 * Real.pi / 2))
    (hψ : ψ ∈ Set.Ioo 0 Real.pi) (hψ_ne : ψ ≠ Real.pi / 2) :
    let x : ℝ := Real.cos θ * Real.cos ψ
    let y : ℝ := Real.sin θ * Real.cos ψ
    let z : ℝ := Real.cos θ * Real.sin ψ
    let w : ℝ := Real.sin θ * Real.sin ψ
    x ≠ 0 ∧ proj3PaperArctan x y z w ≠ (proj3 ⟨bicomplexRot θ ψ,
      bicomplexRot_mem_simpleRotGroup θ ψ⟩ : EuclideanSpace ℝ (Fin 3)) := by
  intro x y z w
  have hsinψ_pos : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ.1 hψ.2
  have hcosψ_ne : Real.cos ψ ≠ 0 := by
    rcases lt_or_gt_of_ne hψ_ne with hlt | hgt
    · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hψ.1, Real.pi_pos], hlt⟩).ne'
    · exact (Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith [hψ.2, Real.pi_pos])).ne
  have hcosθ_neg : Real.cos θ < 0 := by
    rcases hθ with h1 | h2
    · exact Real.cos_neg_of_pi_div_two_lt_of_lt h1.1 (by linarith [h1.2, Real.pi_pos])
    · exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [h2.1, Real.pi_pos])
        (by linarith [h2.2])
  have hx_ne : x ≠ 0 := mul_ne_zero hcosθ_neg.ne hcosψ_ne
  have hyx_eq : y / x = Real.sin θ / Real.cos θ := mul_div_mul_right _ _ hcosψ_ne
  have hsqrt : Real.sqrt (z ^ 2 + w ^ 2) = Real.sin ψ := by
    rw [show z ^ 2 + w ^ 2 = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * Real.sin ψ ^ 2 by
        dsimp [z, w]; ring, Real.cos_sq_add_sin_sq, one_mul, Real.sqrt_sq hsinψ_pos.le]
  have hsgn_ne : s1Sign (Real.arctan (y / x)) = -s1Sign θ := by
    rcases hθ with h1 | h2
    · have harc_neg : Real.arctan (y / x) < 0 := Real.arctan_lt_zero.mpr (hyx_eq ▸
        div_neg_of_pos_of_neg (Real.sin_pos_of_pos_of_lt_pi (by linarith [h1.1, Real.pi_pos])
          h1.2) hcosθ_neg)
      have hfl : ⌊Real.arctan (y / x) / Real.pi⌋ = -1 := Int.floor_eq_iff.mpr
        ⟨by rw [Int.cast_neg, Int.cast_one, le_div_iff₀ Real.pi_pos]
            linarith [(Real.arctan_mem_Ioo (y / x)).1],
         by rw [Int.cast_neg, Int.cast_one, neg_add_cancel]
            exact div_neg_of_neg_of_pos harc_neg Real.pi_pos⟩
      rw [s1Sign_def, hfl, zpow_neg_one, inv_neg, inv_one,
        s1Sign_eq_one_of_mem_Ico ⟨by linarith [h1.1, Real.pi_pos], h1.2⟩]
    · have hsinθ_neg : Real.sin θ < 0 := by
        have h := Real.sin_pos_of_pos_of_lt_pi (by linarith [h2.1] : 0 < θ - Real.pi)
          (by linarith [h2.2, Real.pi_pos]); rw [Real.sin_sub_pi] at h; linarith
      have harc_pos : 0 < Real.arctan (y / x) :=
        Real.arctan_pos.mpr (hyx_eq ▸ div_pos_of_neg_of_neg hsinθ_neg hcosθ_neg)
      rw [s1Sign_eq_one_of_mem_Ico ⟨harc_pos.le, (Real.arctan_mem_Ioo _).2.trans
          (by linarith [Real.pi_pos])⟩,
        s1Sign_eq_neg_one_of_mem_Ico ⟨h2.1.le, by linarith [h2.2, Real.pi_pos]⟩, neg_neg]
  refine ⟨hx_ne, fun heq ↦ ?_⟩
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) heq
  rw [proj3PaperArctan_apply, proj3_bicomplexRot] at h2
  simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hsqrt, hsgn_ne] at h2
  exact (mul_ne_zero (s1Sign_ne_zero θ) hsinψ_pos.ne') (by linarith)

/-- Surjectivity of `proj3 : S³_{G₂} → S²` (`main.tex`, line 404). -/
theorem surjective_proj3 : Function.Surjective proj3 := by
  intro p
  let x := (p : EuclideanSpace ℝ (Fin 3)) 0
  let y := (p : EuclideanSpace ℝ (Fin 3)) 1
  let z := (p : EuclideanSpace ℝ (Fin 3)) 2
  have hp_sq : x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq (p : EuclideanSpace ℝ (Fin 3))
    rw [mem_sphere_zero_iff_norm.mp p.2, one_pow, Fin.sum_univ_three] at h
    simpa [x, y, z, add_assoc] using h.symm
  have hpos_case (a b c : ℝ) (hc : 0 < c) (hsq : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
      ∃ θ ∈ Set.Ico 0 Real.pi, ∃ ψ : ℝ, Real.cos θ * Real.cos ψ = a ∧
        Real.sin θ * Real.cos ψ = b ∧ s1Sign θ * Real.sin ψ = c := by
    let r := Real.sqrt (a ^ 2 + b ^ 2)
    have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
    have hr_sq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
    have hcos_arc : Real.cos (Real.arccos r) = r :=
      Real.cos_arccos (by linarith) (by nlinarith [sq_nonneg c])
    have hsin_arc : Real.sin (Real.arccos r) = c := by
      rw [Real.sin_arccos, show 1 - r ^ 2 = c ^ 2 by linarith, Real.sqrt_sq hc.le]
    obtain ⟨α, hα, s, hs, ha, hb⟩ := exists_semicircle_pair_mul hr_nn hr_sq.symm
    rcases hs with rfl | rfl
    · exact ⟨α, hα, Real.arccos r, by simpa [hcos_arc] using ha,
        by simpa [hcos_arc] using hb, by rw [s1Sign_eq_one_of_mem_Ico hα, one_mul, hsin_arc]⟩
    · exact ⟨α, hα, Real.pi - Real.arccos r, by simpa [Real.cos_pi_sub, hcos_arc] using ha,
        by simpa [Real.cos_pi_sub, hcos_arc] using hb,
        by rw [s1Sign_eq_one_of_mem_Ico hα, one_mul, Real.sin_pi_sub, hsin_arc]⟩
  have hclaim : ∃ θ ψ : ℝ, Real.cos θ * Real.cos ψ = x ∧
      Real.sin θ * Real.cos ψ = y ∧ s1Sign θ * Real.sin ψ = z := by
    rcases lt_trichotomy z 0 with hz_neg | hz_zero | hz_pos
    · obtain ⟨α, _, ψ, hx', hy', hz'⟩ :=
        hpos_case (-x) (-y) (-z) (neg_pos.mpr hz_neg) (by linarith)
      exact ⟨α + Real.pi, ψ, by rw [Real.cos_add_pi, neg_mul, hx', neg_neg],
        by rw [Real.sin_add_pi, neg_mul, hy', neg_neg],
        by rw [s1Sign_add_pi, neg_mul, hz', neg_neg]⟩
    · obtain ⟨_, hcos, hsin⟩ :=
        unit_circle_full_angle (x := x) (y := y) (by rw [hz_zero] at hp_sq; linarith)
      exact ⟨if 0 ≤ y then Real.arccos x else 2 * Real.pi - Real.arccos x, 0,
        by simpa using hcos, by simpa using hsin, by simp [hz_zero]⟩
    · obtain ⟨θ, _, r⟩ := hpos_case x y z hz_pos hp_sq; exact ⟨θ, r⟩
  obtain ⟨θ, ψ, hx, hy, hz⟩ := hclaim
  refine ⟨⟨bicomplexRot θ ψ, bicomplexRot_mem_simpleRotGroup θ ψ⟩, Subtype.ext ?_⟩
  rw [proj3_bicomplexRot]
  ext i; fin_cases i <;> [simpa [x] using hx; simpa [y] using hy; simpa [z] using hz]

/-! ### Section 3.3: Half Torus Visualization and `LG` for `S³` -/

/-- Half torus `T²_{2⁻¹} ⊆ ℝ³` with major radius parameter `a₂` (`main.tex`, lines 426–431). -/
noncomputable def halfTorus (a₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) := partialTorus 2 ![0, a₂]

/-- Definitional unfolding of `halfTorus`. -/
theorem halfTorus_def (a₂ : ℝ) : halfTorus a₂ = partialTorus 2 ![0, a₂] := by rfl

/-- Explicit `ℝ³` coordinate evaluation of `partialTorusParam 2 ![0, a₂] ![θ₁, θ₂]`. -/
theorem partialTorusParam_two (a₂ θ₁ θ₂ : ℝ) : partialTorusParam 2 ![0, a₂] ![θ₁, θ₂] =
    !₂[Real.cos θ₁ * (a₂ + Real.cos θ₂),
      Real.sin θ₁ * (a₂ + Real.cos θ₂), s1Sign θ₁ * Real.sin θ₂] := by
  ext i; fin_cases i
  · change partialTorusParam 2 ![0, a₂] ![θ₁, θ₂] 0 = _
    rw [partialTorusParam_succ_zero]; simp [show Finset.Ioi (0 : Fin 2) = {1} by decide]
  · change partialTorusParam 2 ![0, a₂] ![θ₁, θ₂] (Fin.succ 0) = _
    rw [partialTorusParam_succ_one]; simp [show Finset.Ioi (0 : Fin 2) = {1} by decide]
  · change partialTorusParam 2 ![0, a₂] ![θ₁, θ₂] (Fin.succ 1) = _
    rw [partialTorusParam_succ_of_ne_zero _ _ (by decide)]
    simp [show Finset.Ioi (1 : Fin 2) = ∅ by decide]

/-- Membership characterization for `halfTorus a₂`. -/
@[simp]
theorem mem_halfTorus_iff (a₂ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ halfTorus a₂ ↔
      ∃ θ₁ ∈ Set.Ico 0 (2 * Real.pi), ∃ θ₂ ∈ Set.Ico 0 Real.pi,
        !₂[Real.cos θ₁ * (a₂ + Real.cos θ₂),
          Real.sin θ₁ * (a₂ + Real.cos θ₂), s1Sign θ₁ * Real.sin θ₂] = p := by
  rw [halfTorus_def, mem_partialTorus_iff]
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    have h := (Multicomplex.mem_fundamentalDomain_iff 2 φ).mp hφ
    refine ⟨φ 0, h.1 (by decide), φ 1, h.2 1 (by decide), ?_⟩
    rw [← partialTorusParam_two,
      show (![φ 0, φ 1] : Fin 2 → ℝ) = φ from by ext i; fin_cases i <;> rfl]
  · rintro ⟨θ₁, hθ₁, θ₂, hθ₂, rfl⟩
    refine ⟨![θ₁, θ₂], (Multicomplex.mem_fundamentalDomain_iff 2 _).mpr ⟨fun _ ↦ hθ₁,
      fun k hk ↦ by fin_cases k <;> [simp at hk; exact hθ₂]⟩, partialTorusParam_two a₂ θ₁ θ₂⟩

/-- Bijective map `h : S³_{G₂} → T²_{2⁻¹}` (`main.tex`, lines 435–442). -/
noncomputable def h3 (a₂ : ℝ) (w : simpleRotGroup 2) : EuclideanSpace ℝ (Fin 3) :=
  torusMap 2 ![0, a₂] w

/-- Definitional unfolding of `h3`. -/
theorem h3_def (a₂ : ℝ) (w : simpleRotGroup 2) : h3 a₂ w = torusMap 2 ![0, a₂] w := by rfl

/-- Every image point `h3 a₂ w` lies in `halfTorus a₂`. -/
theorem h3_mem_halfTorus (a₂ : ℝ) (w : simpleRotGroup 2) : h3 a₂ w ∈ halfTorus a₂ := by
  rw [h3_def, torusMap_def, halfTorus_def, mem_partialTorus_iff]
  exact ⟨rotAngleOf w, rotAngleOf_mem w, rfl⟩

/-- Coordinate evaluation of `h3` on `bicomplexRot θ₁ θ₂` for `θ₁ ∈ [0, 2π)` and `θ₂ ∈ [0, π)`. -/
theorem h3_bicomplexRot (a₂ : ℝ) {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ∈ Set.Ico 0 (2 * Real.pi))
    (hθ₂ : θ₂ ∈ Set.Ico 0 Real.pi) :
    h3 a₂ ⟨bicomplexRot θ₁ θ₂, bicomplexRot_mem_simpleRotGroup θ₁ θ₂⟩ =
      !₂[Real.cos θ₁ * (a₂ + Real.cos θ₂),
        Real.sin θ₁ * (a₂ + Real.cos θ₂), s1Sign θ₁ * Real.sin θ₂] := by
  have hdom : ![θ₁, θ₂] ∈ Multicomplex.fundamentalDomain 2 :=
    (Multicomplex.mem_fundamentalDomain_iff 2 _).mpr
      ⟨fun _ ↦ hθ₁, fun k hk ↦ by fin_cases k <;> [simp at hk; exact hθ₂]⟩
  have hw : (⟨bicomplexRot θ₁ θ₂, bicomplexRot_mem_simpleRotGroup θ₁ θ₂⟩ : simpleRotGroup 2) =
      ⟨Multicomplex.rotProd 2 ![θ₁, θ₂], rotProd_mem_simpleRotGroup _⟩ :=
    Subtype.ext (bicomplexRot_def θ₁ θ₂)
  rw [h3_def, hw, torusMap_rotProd 2 ![0, a₂] hdom, partialTorusParam_two]

/-- Explicit inverse map `h⁻¹ : T²_{2⁻¹} → S³_{G₂}` for `1 ≤ a₂` (`main.tex`, lines 448–456). -/
noncomputable def h3Inv (a₂ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : simpleRotGroup 2 :=
  let r : ℝ := Real.sqrt (p 0 ^ 2 + p 1 ^ 2)
  let θ₁ : ℝ := if 0 ≤ p 1 / r then Real.arccos (p 0 / r)
    else 2 * Real.pi - Real.arccos (p 0 / r)
  ⟨bicomplexRot θ₁ (Real.arccos (r - a₂)), bicomplexRot_mem_simpleRotGroup _ _⟩

/-- Definitional unfolding of `h3Inv`. -/
theorem h3Inv_def (a₂ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : h3Inv a₂ p =
    let r : ℝ := Real.sqrt (p 0 ^ 2 + p 1 ^ 2)
    let θ₁ : ℝ := if 0 ≤ p 1 / r then Real.arccos (p 0 / r)
      else 2 * Real.pi - Real.arccos (p 0 / r)
    ⟨bicomplexRot θ₁ (Real.arccos (r - a₂)), bicomplexRot_mem_simpleRotGroup _ _⟩ := by rfl

/-- Left inverse property `h3Inv a₂ (h3 a₂ w) = w` for `1 ≤ a₂` (`main.tex`, line 450). -/
theorem h3Inv_left_inv {a₂ : ℝ} (ha : 1 ≤ a₂) (w : simpleRotGroup 2) :
    h3Inv a₂ (h3 a₂ w) = w := by
  let φ := rotAngleOf w
  have hφ := (Multicomplex.mem_fundamentalDomain_iff 2 φ).mp (rotAngleOf_mem w)
  have hφ0 : φ 0 ∈ Set.Ico 0 (2 * Real.pi) := hφ.1 (by decide)
  have hφ1 : φ 1 ∈ Set.Ico 0 Real.pi := hφ.2 1 (by decide)
  have hw_eq : w = ⟨bicomplexRot (φ 0) (φ 1), bicomplexRot_mem_simpleRotGroup (φ 0) (φ 1)⟩ := by
    apply Subtype.ext; change (w : Multicomplex ℝ 2) = bicomplexRot (φ 0) (φ 1)
    rw [bicomplexRot_def, show (![φ 0, φ 1] : Fin 2 → ℝ) = φ from by ext i; fin_cases i <;> rfl]
    exact (rotProd_rotAngleOf w).symm
  let rad := a₂ + Real.cos (φ 1)
  let p : EuclideanSpace ℝ (Fin 3) :=
    !₂[Real.cos (φ 0) * rad, Real.sin (φ 0) * rad, s1Sign (φ 0) * Real.sin (φ 1)]
  have hrad_pos : 0 < rad := by
    have : -1 < Real.cos (φ 1) := lt_of_le_of_ne (Real.neg_one_le_cos _) fun h ↦ by
      have harc := Real.arccos_cos hφ1.1 hφ1.2.le
      rw [← h, Real.arccos_neg_one] at harc; linarith [hφ1.2]
    linarith
  have hr_eq : Real.sqrt (p 0 ^ 2 + p 1 ^ 2) = rad := by
    change Real.sqrt ((Real.cos (φ 0) * rad) ^ 2 + (Real.sin (φ 0) * rad) ^ 2) = rad
    rw [show (Real.cos (φ 0) * rad) ^ 2 + (Real.sin (φ 0) * rad) ^ 2 =
        (Real.cos (φ 0) ^ 2 + Real.sin (φ 0) ^ 2) * rad ^ 2 by ring,
      Real.cos_sq_add_sin_sq, one_mul, Real.sqrt_sq hrad_pos.le]
  have hdiv0 : p 0 / rad = Real.cos (φ 0) := by simp [p, mul_div_cancel_right₀ _ hrad_pos.ne']
  have hdiv1 : p 1 / rad = Real.sin (φ 0) := by simp [p, mul_div_cancel_right₀ _ hrad_pos.ne']
  rw [show h3 a₂ w = p by rw [hw_eq, h3_bicomplexRot a₂ hφ0 hφ1], hw_eq, h3Inv_def]
  apply Subtype.ext; change bicomplexRot _ _ = bicomplexRot (φ 0) (φ 1)
  simp only [hr_eq, hdiv0, hdiv1, circle_angle_recover hφ0,
    show rad - a₂ = Real.cos (φ 1) by dsimp [rad]; ring, Real.arccos_cos hφ1.1 hφ1.2.le]

/-- Right inverse property `h3 a₂ (h3Inv a₂ p) = p` on `halfTorus a₂` for `1 ≤ a₂`
(`main.tex`, line 456). -/
theorem h3Inv_right_inv {a₂ : ℝ} (ha : 1 ≤ a₂) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ halfTorus a₂) : h3 a₂ (h3Inv a₂ p) = p := by
  obtain ⟨θ₁, hθ₁, θ₂, hθ₂, rfl⟩ := (mem_halfTorus_iff a₂ p).mp hp
  rw [← h3_bicomplexRot a₂ hθ₁ hθ₂, h3Inv_left_inv ha]

/-- Injectivity of `h3 a₂` for `1 ≤ a₂`. -/
theorem h3_injective {a₂ : ℝ} (ha : 1 ≤ a₂) : Function.Injective (h3 a₂) :=
  fun _ _ h ↦ by have := congrArg (h3Inv a₂) h; rwa [h3Inv_left_inv ha, h3Inv_left_inv ha] at this

/-- Bijectivity of `h3 a₂` between `S³_{G₂}` and `halfTorus a₂` for `1 ≤ a₂`
(`main.tex`, lines 442, 456). -/
theorem h3_bijOn {a₂ : ℝ} (ha : 1 ≤ a₂) : Set.BijOn (h3 a₂) Set.univ (halfTorus a₂) :=
  ⟨fun w _ ↦ h3_mem_halfTorus a₂ w, (h3_injective ha).injOn,
    fun p hp ↦ ⟨h3Inv a₂ p, Set.mem_univ _, h3Inv_right_inv ha hp⟩⟩

/-- Limit of `partialTorusParam 2 ![0, a₂] θ` as `a₂ → 0` equals `projAngles 2 θ`
(`main.tex`, lines 459–473). -/
theorem tendsto_partialTorus_two_zero (θ : Fin 2 → ℝ) :
    Filter.Tendsto (fun a₂ ↦ partialTorusParam 2 ![0, a₂] θ) (𝓝 0) (𝓝 (projAngles 2 θ)) := by
  have hθ_eq : ![θ 0, θ 1] = θ := by ext i; fin_cases i <;> rfl
  have hfn : (fun a₂ ↦ partialTorusParam 2 ![0, a₂] θ) = fun a₂ ↦
      !₂[Real.cos (θ 0) * (a₂ + Real.cos (θ 1)), Real.sin (θ 0) * (a₂ + Real.cos (θ 1)),
        s1Sign (θ 0) * Real.sin (θ 1)] := by
    funext a₂; have h := partialTorusParam_two a₂ (θ 0) (θ 1); rwa [hθ_eq] at h
  have hcont : Continuous fun a₂ : ℝ ↦ !₂[Real.cos (θ 0) * (a₂ + Real.cos (θ 1)),
      Real.sin (θ 0) * (a₂ + Real.cos (θ 1)), s1Sign (θ 0) * Real.sin (θ 1)] :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
      (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)
  have hzero : !₂[Real.cos (θ 0) * (0 + Real.cos (θ 1)),
      Real.sin (θ 0) * (0 + Real.cos (θ 1)), s1Sign (θ 0) * Real.sin (θ 1)] = projAngles 2 θ := by
    rw [zero_add, ← proj3_bicomplexRot (θ 0) (θ 1), proj3_def, ← hθ_eq]
    simpa [bicomplexRot_def] using projGen_rotProd 2 ![θ 0, θ 1]
  rw [hfn]; exact hcont.tendsto' 0 (projAngles 2 θ) hzero

/-- Limit map `μ : T²_{2⁻¹} → S²` defined via `proj3 ∘ h3Inv a₂` (`main.tex`, lines 461–475). -/
noncomputable def mu3 (a₂ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := proj3 (h3Inv a₂ p)

/-- Definitional unfolding of `mu3`. -/
theorem mu3_def (a₂ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : mu3 a₂ p = proj3 (h3Inv a₂ p) := by rfl

/-- Commutative triangle `μ (h w) = P w` for `1 ≤ a₂` (`main.tex`, lines 216–229). -/
theorem mu3_comp_h3 {a₂ : ℝ} (ha : 1 ≤ a₂) (w : simpleRotGroup 2) :
    mu3 a₂ (h3 a₂ w) = proj3 w := by rw [mu3_def, h3Inv_left_inv ha w]

/-- Surjectivity of `mu3 a₂` on `halfTorus a₂` for `1 ≤ a₂` (`main.tex`, line 475). -/
theorem mu3_image_halfTorus {a₂ : ℝ} (ha : 1 ≤ a₂) : mu3 a₂ '' halfTorus a₂ = Set.univ := by
  ext y; simp only [Set.mem_image, Set.mem_univ, iff_true]
  obtain ⟨w, rfl⟩ := surjective_proj3 y
  exact ⟨h3 a₂ w, h3_mem_halfTorus a₂ w, mu3_comp_h3 ha w⟩

/-- Definition 3.7 (`main.tex`, lines 489–505): low-dimensional LG fibration `LG : S_p^3 → S²`. -/
noncomputable def lg3 (θ₁ θ₂ θ₃ : ℝ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  lgGen 2 (by decide) ![θ₁, θ₂, θ₃]

/-- Definitional unfolding of `lg3`. -/
theorem lg3_def (θ₁ θ₂ θ₃ : ℝ) : lg3 θ₁ θ₂ θ₃ = lgGen 2 (by decide) ![θ₁, θ₂, θ₃] := by rfl

/-- Decomposition `LG = P ∘ f` (`main.tex`, lines 229, 507). -/
theorem lg3_eq_proj3_comp_f3 (θ₁ θ₂ θ₃ : ℝ) : lg3 θ₁ θ₂ θ₃ = proj3 (f3 θ₁ θ₂ θ₃) := by
  rw [lg3_def, lgGen_def, proj3_def, f3_def]

/-- Commutative diagram decomposition `LG = μ ∘ h ∘ f` for `1 ≤ a₂` (`main.tex`, line 229). -/
theorem lg3_eq_mu3_comp_h3_comp_f3 {a₂ : ℝ} (ha : 1 ≤ a₂) (θ₁ θ₂ θ₃ : ℝ) :
    lg3 θ₁ θ₂ θ₃ = mu3 a₂ (h3 a₂ (f3 θ₁ θ₂ θ₃)) := by
  rw [lg3_eq_proj3_comp_f3, mu3_comp_h3 ha]

/-- Explicit closed-form evaluation of `lg3` (`main.tex`, line 504). -/
theorem lg3_formula (θ₁ θ₂ θ₃ : ℝ) : (lg3 θ₁ θ₂ θ₃ : EuclideanSpace ℝ (Fin 3)) =
    !₂[Real.cos θ₂ * Real.cos θ₃, Real.sin θ₂ * Real.cos θ₃, s1Sign θ₂ * Real.sin θ₃] := by
  rw [lg3_eq_proj3_comp_f3]
  by_cases hpi : θ₃ = Real.pi
  · subst hpi; obtain ⟨h1, h2⟩ := f3_coe_eq_pi θ₁ θ₂
    rw [show f3 θ₁ θ₂ Real.pi = ⟨bicomplexRot θ₂ Real.pi,
        bicomplexRot_mem_simpleRotGroup θ₂ Real.pi⟩ from Subtype.ext (by
      change (f3 θ₁ θ₂ Real.pi : Multicomplex ℝ 2) = bicomplexRot θ₂ Real.pi
      rw [h1, h2, bicomplexRot_expand, bicomplexRot_expand]
      simp [Real.cos_pi, Real.sin_pi, map_neg, neg_smul]; abel), proj3_bicomplexRot]
  · have hcoe : (f3 θ₁ θ₂ θ₃ : Multicomplex ℝ 2) = bicomplexRot θ₂ θ₃ := by
      rw [f3_def, contractionGen_coe, bicomplexRot_def]; congr 1; ext k; fin_cases k
      · rw [contractionAngles_apply_zero (by decide)]; simp [hpi]
      · rw [contractionAngles_apply_pos (by decide) _ (by decide)]; simp [hpi]
    rw [show f3 θ₁ θ₂ θ₃ = ⟨bicomplexRot θ₂ θ₃, bicomplexRot_mem_simpleRotGroup θ₂ θ₃⟩ from
      Subtype.ext hcoe, proj3_bicomplexRot]

/-- Full surjectivity of `lg3` on `sp3Box` onto `S²` (`main.tex`, lines 229, 507). -/
theorem lg3_image_sp3Box_eq_univ :
    (fun θ : Fin 3 → ℝ ↦ lg3 (θ 0) (θ 1) (θ 2)) '' sp3Box = Set.univ := by
  have hcomp : (fun θ : Fin 3 → ℝ ↦ lg3 (θ 0) (θ 1) (θ 2)) =
      proj3 ∘ fun θ : Fin 3 → ℝ ↦ f3 (θ 0) (θ 1) (θ 2) := by
    funext θ; exact lg3_eq_proj3_comp_f3 (θ 0) (θ 1) (θ 2)
  rw [hcomp, Set.image_comp, f3_image_sp3Box_eq_univ, Set.image_univ, surjective_proj3.range_eq]

end Papers.arxiv_2212_02029
