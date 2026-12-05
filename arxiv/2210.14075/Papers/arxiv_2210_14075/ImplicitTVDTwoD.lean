module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingcheng Lu, James D. Baeder,
   "Non-Oscillatory Limited-Time Integration for Conservation Laws and Convection-Diffusion
   Equations", arXiv:2210.14075 (v1), https://arxiv.org/abs/2210.14075. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14075.LDirk3TwoD
public import PaperLib.NumericalAnalysis.TimeIntegration.ImplicitTVD
public import PaperLib.NumericalAnalysis.FiniteVolume.CentralUpwind

/-!
# Unconditional 2D Implicit Rusanov Stability and 2D IE-IE-IE TVD Theory

Formalization of the 2D periodic total-variation, unconditional implicit 2D Rusanov
$L^1$-contraction / TVD / maximum-principle theorems, 2D `IE-IE-IE` (`θ ≡ 0`) stability
composition, and `Fin 3 × Fin 3` explicit-vs-implicit separation witnesses supporting Section 4.2
of Lu and Baeder (`arXiv:2210.14075v1`).

## Main declarations

- `periodicTotalVariation2DX`, `periodicTotalVariation2DY`, `periodicTotalVariation2D`,
  `periodicTotalVariation2D_eq_zero_iff_const`.
- `explicit2DRusanovStep`, `IsPeriodicImplicit2DRusanovStep`, `rusanovFluxX2D`, `rusanovFluxY2D`.
- `l1_contraction_isPeriodicImplicit2DRusanovStep`,
  `periodicTotalVariation2DX_le_of_implicit2DRusanov`,
  `periodicTotalVariation2DY_le_of_implicit2DRusanov`,
  `periodicTotalVariation2D_le_of_implicit2DRusanov`,
  `mem_Icc_of_isPeriodicImplicit2DRusanovStep`.
- `l1_contraction_ldirk3TwoD_ie_ie_ie`, `periodicTotalVariation2DX_le_of_ldirk3TwoD_ie_ie_ie`,
  `periodicTotalVariation2DY_le_of_ldirk3TwoD_ie_ie_ie`,
  `periodicTotalVariation2D_le_of_ldirk3TwoD_ie_ie_ie`, `mem_Icc_of_ldirk3TwoD_ie_ie_ie`,
  `mass_conservation_of_ldirk3TwoD_ie_ie_ie`.
- `explicit2DRusanov_not_tvd_and_not_mem_Icc_witness`,
  `implicit2DRusanov_tvd_and_mem_Icc_witness`.

## Source correspondence

- `main.tex` (Section 4.2, lines 277–351):
  unconditional 2D `IE-IE-IE` (`θ ≡ 0`) $L^1$-contraction, directional/weighted TVD, maximum
  principle, and mass conservation for `IsLDirk3TwoDStep`.
-/

public section

namespace Papers.arxiv_2210_14075

open NumericalAnalysis NumericalAnalysis.FiniteVolume

/-! ## 1. 2D Periodic Total Variation and Explicit/Implicit 2D Rusanov Steps -/

section Implicit2DRusanovAndIE3

/-- Horizontal 2D periodic discrete total variation. -/
def periodicTotalVariation2DX {Nx Ny : ℕ} [NeZero Nx] (u : Fin Nx → Fin Ny → ℝ) : ℝ :=
  ∑ i : Fin Nx, ∑ j : Fin Ny, |u (periodicNext i) j - u i j|
lemma periodicTotalVariation2DX_def {Nx Ny : ℕ} [NeZero Nx] (u : Fin Nx → Fin Ny → ℝ) :
    periodicTotalVariation2DX u =
      ∑ i : Fin Nx, ∑ j : Fin Ny, |u (periodicNext i) j - u i j| := by rfl
@[simp, grind =] lemma periodicTotalVariation2DX_apply {Nx Ny : ℕ} [NeZero Nx]
    (u : Fin Nx → Fin Ny → ℝ) : periodicTotalVariation2DX u =
      ∑ i : Fin Nx, ∑ j : Fin Ny, |u (periodicNext i) j - u i j| := by rfl

/-- Vertical 2D periodic discrete total variation. -/
def periodicTotalVariation2DY {Nx Ny : ℕ} [NeZero Ny] (u : Fin Nx → Fin Ny → ℝ) : ℝ :=
  ∑ i : Fin Nx, ∑ j : Fin Ny, |u i (periodicNext j) - u i j|
lemma periodicTotalVariation2DY_def {Nx Ny : ℕ} [NeZero Ny] (u : Fin Nx → Fin Ny → ℝ) :
    periodicTotalVariation2DY u =
      ∑ i : Fin Nx, ∑ j : Fin Ny, |u i (periodicNext j) - u i j| := by rfl
@[simp, grind =] lemma periodicTotalVariation2DY_apply {Nx Ny : ℕ} [NeZero Ny]
    (u : Fin Nx → Fin Ny → ℝ) : periodicTotalVariation2DY u =
      ∑ i : Fin Nx, ∑ j : Fin Ny, |u i (periodicNext j) - u i j| := by rfl

/-- Weighted 2D periodic discrete total variation `dy * TVX u + dx * TVY u`. -/
def periodicTotalVariation2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (dx dy : ℝ) (u : Fin Nx → Fin Ny → ℝ) : ℝ :=
  dy * periodicTotalVariation2DX u + dx * periodicTotalVariation2DY u
lemma periodicTotalVariation2D_def {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (dx dy : ℝ) (u : Fin Nx → Fin Ny → ℝ) : periodicTotalVariation2D dx dy u =
      dy * periodicTotalVariation2DX u + dx * periodicTotalVariation2DY u := by rfl
@[simp, grind =] lemma periodicTotalVariation2D_apply {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (dx dy : ℝ) (u : Fin Nx → Fin Ny → ℝ) : periodicTotalVariation2D dx dy u =
      dy * periodicTotalVariation2DX u + dx * periodicTotalVariation2DY u := by rfl

theorem periodicTotalVariation2DX_nonneg {Nx Ny : ℕ} [NeZero Nx] (u : Fin Nx → Fin Ny → ℝ) :
    0 ≤ periodicTotalVariation2DX u :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
theorem periodicTotalVariation2DY_nonneg {Nx Ny : ℕ} [NeZero Ny] (u : Fin Nx → Fin Ny → ℝ) :
    0 ≤ periodicTotalVariation2DY u :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
theorem periodicTotalVariation2D_nonneg {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {dx dy : ℝ} (hdx : 0 ≤ dx) (hdy : 0 ≤ dy) (u : Fin Nx → Fin Ny → ℝ) :
    0 ≤ periodicTotalVariation2D dx dy u :=
  add_nonneg (mul_nonneg hdy (periodicTotalVariation2DX_nonneg u))
    (mul_nonneg hdx (periodicTotalVariation2DY_nonneg u))
theorem periodicTotalVariation2DX_const {Nx Ny : ℕ} [NeZero Nx] (c : ℝ) :
    periodicTotalVariation2DX (fun (_ : Fin Nx) (_ : Fin Ny) ↦ c) = 0 := by simp
theorem periodicTotalVariation2DY_const {Nx Ny : ℕ} [NeZero Ny] (c : ℝ) :
    periodicTotalVariation2DY (fun (_ : Fin Nx) (_ : Fin Ny) ↦ c) = 0 := by simp
theorem periodicTotalVariation2D_const {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (dx dy c : ℝ) :
    periodicTotalVariation2D dx dy (fun (_ : Fin Nx) (_ : Fin Ny) ↦ c) = 0 := by simp

/-- For `dx > 0, dy > 0`, `periodicTotalVariation2D dx dy u = 0` iff `u` is constant. -/
theorem periodicTotalVariation2D_eq_zero_iff_const {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy) (u : Fin Nx → Fin Ny → ℝ) :
    periodicTotalVariation2D dx dy u = 0 ↔ ∃ c : ℝ, u = fun _ _ ↦ c := by
  constructor
  · intro h0
    rw [periodicTotalVariation2D_apply] at h0
    have hXnn := mul_nonneg hdy.le (periodicTotalVariation2DX_nonneg u)
    have hYnn := mul_nonneg hdx.le (periodicTotalVariation2DY_nonneg u)
    have hX0 : periodicTotalVariation2DX u = 0 :=
      (mul_eq_zero.mp (by linarith)).resolve_left hdy.ne'
    have hY0 : periodicTotalVariation2DY u = 0 :=
      (mul_eq_zero.mp (by linarith)).resolve_left hdx.ne'
    have hconstX : ∀ j : Fin Ny, ∃ cj : ℝ, ∀ i : Fin Nx, u i j = cj := fun j ↦ by
      have hj0 : periodicTotalVariation (fun i ↦ u i j) = 0 := by
        rw [periodicTotalVariation_def]
        rw [periodicTotalVariation2DX_apply, Finset.sum_comm] at hX0
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp hX0 j (Finset.mem_univ j)
      obtain ⟨cj, hcj⟩ := (periodicTotalVariation_eq_zero_iff_const _).mp hj0
      exact ⟨cj, fun i ↦ congrFun hcj i⟩
    have hconstY : ∃ d : ℝ, ∀ j : Fin Ny, u 0 j = d := by
      have hi0 : periodicTotalVariation (u 0) = 0 := by
        rw [periodicTotalVariation_def]; rw [periodicTotalVariation2DY_apply] at hY0
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp hY0 0 (Finset.mem_univ 0)
      obtain ⟨d, hd⟩ := (periodicTotalVariation_eq_zero_iff_const _).mp hi0
      exact ⟨d, fun j ↦ congrFun hd j⟩
    obtain ⟨d, hd⟩ := hconstY
    refine ⟨d, funext fun i ↦ funext fun j ↦ ?_⟩
    obtain ⟨cj, hcj⟩ := hconstX j
    rw [hcj i, ← hcj 0, hd j]
  · rintro ⟨c, rfl⟩; exact periodicTotalVariation2D_const dx dy c

/-- Explicit 2D periodic Rusanov step on `Fin Nx → Fin Ny → ℝ`. -/
noncomputable def explicit2DRusanovStep {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (τx τy : ℝ) (fx fy : ℝ → ℝ) (αx αy : ℝ) (u : Fin Nx → Fin Ny → ℝ)
    (i : Fin Nx) (j : Fin Ny) : ℝ := u i j -
  τx * (rusanovFlux fx αx (u i j) (u (periodicNext i) j) -
    rusanovFlux fx αx (u (periodicPrev i) j) (u i j)) -
  τy * (rusanovFlux fy αy (u i j) (u i (periodicNext j)) -
    rusanovFlux fy αy (u i (periodicPrev j)) (u i j))
lemma explicit2DRusanovStep_def {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (τx τy : ℝ) (fx fy : ℝ → ℝ) (αx αy : ℝ) (u : Fin Nx → Fin Ny → ℝ) :
    explicit2DRusanovStep τx τy fx fy αx αy u = fun i j ↦ u i j -
      τx * (rusanovFlux fx αx (u i j) (u (periodicNext i) j) -
        rusanovFlux fx αx (u (periodicPrev i) j) (u i j)) -
      τy * (rusanovFlux fy αy (u i j) (u i (periodicNext j)) -
        rusanovFlux fy αy (u i (periodicPrev j)) (u i j)) := by rfl
@[simp, grind =] lemma explicit2DRusanovStep_apply {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (τx τy : ℝ) (fx fy : ℝ → ℝ) (αx αy : ℝ) (u : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) :
    explicit2DRusanovStep τx τy fx fy αx αy u i j = u i j -
      τx * (rusanovFlux fx αx (u i j) (u (periodicNext i) j) -
        rusanovFlux fx αx (u (periodicPrev i) j) (u i j)) -
      τy * (rusanovFlux fy αy (u i j) (u i (periodicNext j)) -
        rusanovFlux fy αy (u i (periodicPrev j)) (u i j)) := by rfl

/-- Implicit 2D periodic backward-Euler Rusanov step predicate on `Fin Nx → Fin Ny → ℝ`. -/
def IsPeriodicImplicit2DRusanovStep {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (τx τy : ℝ) (fx fy : ℝ → ℝ) (αx αy : ℝ) (u uPlus : Fin Nx → Fin Ny → ℝ) : Prop :=
  ∀ i j, uPlus i j + τx * (rusanovFlux fx αx (uPlus i j) (uPlus (periodicNext i) j) -
      rusanovFlux fx αx (uPlus (periodicPrev i) j) (uPlus i j)) +
    τy * (rusanovFlux fy αy (uPlus i j) (uPlus i (periodicNext j)) -
      rusanovFlux fy αy (uPlus i (periodicPrev j)) (uPlus i j)) = u i j
lemma isPeriodicImplicit2DRusanovStep_def {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (τx τy : ℝ) (fx fy : ℝ → ℝ) (αx αy : ℝ) (u uPlus : Fin Nx → Fin Ny → ℝ) :
    IsPeriodicImplicit2DRusanovStep τx τy fx fy αx αy u uPlus = (∀ i j, uPlus i j +
      τx * (rusanovFlux fx αx (uPlus i j) (uPlus (periodicNext i) j) -
        rusanovFlux fx αx (uPlus (periodicPrev i) j) (uPlus i j)) +
      τy * (rusanovFlux fy αy (uPlus i j) (uPlus i (periodicNext j)) -
        rusanovFlux fy αy (uPlus i (periodicPrev j)) (uPlus i j)) = u i j) := by rfl
@[simp, grind =] lemma isPeriodicImplicit2DRusanovStep_iff {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {τx τy : ℝ} {fx fy : ℝ → ℝ} {αx αy : ℝ} {u uPlus : Fin Nx → Fin Ny → ℝ} :
    IsPeriodicImplicit2DRusanovStep τx τy fx fy αx αy u uPlus ↔ ∀ i j, uPlus i j +
      τx * (rusanovFlux fx αx (uPlus i j) (uPlus (periodicNext i) j) -
        rusanovFlux fx αx (uPlus (periodicPrev i) j) (uPlus i j)) +
      τy * (rusanovFlux fy αy (uPlus i j) (uPlus i (periodicNext j)) -
        rusanovFlux fy αy (uPlus i (periodicPrev j)) (uPlus i j)) = u i j := by rfl

/-- Horizontal Rusanov numerical interface flux `fHat(v)_{i+1/2, j}`. -/
noncomputable def rusanovFluxX2D {Nx Ny : ℕ} [NeZero Nx] (fx : ℝ → ℝ) (αx : ℝ)
    (v : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) : ℝ :=
  rusanovFlux fx αx (v i j) (v (periodicNext i) j)
lemma rusanovFluxX2D_def {Nx Ny : ℕ} [NeZero Nx] (fx : ℝ → ℝ) (αx : ℝ)
    (v : Fin Nx → Fin Ny → ℝ) :
    rusanovFluxX2D fx αx v = fun i j ↦ rusanovFlux fx αx (v i j) (v (periodicNext i) j) := by rfl
@[simp, grind =] lemma rusanovFluxX2D_apply {Nx Ny : ℕ} [NeZero Nx] (fx : ℝ → ℝ) (αx : ℝ)
    (v : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) :
    rusanovFluxX2D fx αx v i j = rusanovFlux fx αx (v i j) (v (periodicNext i) j) := by rfl

/-- Vertical Rusanov numerical interface flux `gHat(v)_{i, j+1/2}`. -/
noncomputable def rusanovFluxY2D {Nx Ny : ℕ} [NeZero Ny] (fy : ℝ → ℝ) (αy : ℝ)
    (v : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) : ℝ :=
  rusanovFlux fy αy (v i j) (v i (periodicNext j))
lemma rusanovFluxY2D_def {Nx Ny : ℕ} [NeZero Ny] (fy : ℝ → ℝ) (αy : ℝ)
    (v : Fin Nx → Fin Ny → ℝ) :
    rusanovFluxY2D fy αy v = fun i j ↦ rusanovFlux fy αy (v i j) (v i (periodicNext j)) := by rfl
@[simp, grind =] lemma rusanovFluxY2D_apply {Nx Ny : ℕ} [NeZero Ny] (fy : ℝ → ℝ) (αy : ℝ)
    (v : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) :
    rusanovFluxY2D fy αy v i j = rusanovFlux fy αy (v i j) (v i (periodicNext j)) := by rfl

private lemma secant_speed_bounds {f : ℝ → ℝ} {aMax α : ℝ}
    (hf : ∀ a b : ℝ, |f b - f a| ≤ aMax * |b - a|) (hα : aMax ≤ α) (u v : ℝ) :
    ∃ q : ℝ, f u - f v = q * (u - v) ∧ |q| ≤ α := by
  have haMax : 0 ≤ aMax := by simpa using (abs_nonneg (f 1 - f 0)).trans (hf 0 1)
  by_cases huv : u = v
  · exact ⟨0, by simp [huv], by simpa using haMax.trans hα⟩
  · refine ⟨(f u - f v) / (u - v), (div_mul_cancel₀ _ (sub_ne_zero.mpr huv)).symm, ?_⟩
    have hpos : 0 < |u - v| := abs_pos.mpr (sub_ne_zero.mpr huv)
    rw [abs_div, div_le_iff₀ hpos]
    exact (hf v u).trans_eq (by rw [abs_sub_comm]) |>.trans
      (mul_le_mul_of_nonneg_right hα hpos.le)

/-- **Unconditional 2D $L^1$-Contraction** for `IsPeriodicImplicit2DRusanovStep` for all
`τx, τy ≥ 0`. -/
theorem l1_contraction_isPeriodicImplicit2DRusanovStep {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {τx τy aMaxX aMaxY αx αy : ℝ} {fx fy : ℝ → ℝ}
    (hfx : ∀ a b : ℝ, |fx b - fx a| ≤ aMaxX * |b - a|) (hαx : aMaxX ≤ αx)
    (hfy : ∀ a b : ℝ, |fy b - fy a| ≤ aMaxY * |b - a|) (hαy : aMaxY ≤ αy)
    (hτx : 0 ≤ τx) (hτy : 0 ≤ τy)
    {u uPlus v vPlus : Fin Nx → Fin Ny → ℝ}
    (hu : IsPeriodicImplicit2DRusanovStep τx τy fx fy αx αy u uPlus)
    (hv : IsPeriodicImplicit2DRusanovStep τx τy fx fy αx αy v vPlus) :
    ∑ i : Fin Nx, ∑ j : Fin Ny, |uPlus i j - vPlus i j| ≤
      ∑ i : Fin Nx, ∑ j : Fin Ny, |u i j - v i j| := by
  let w : Fin Nx → Fin Ny → ℝ := fun i j ↦ uPlus i j - vPlus i j
  let d : Fin Nx → Fin Ny → ℝ := fun i j ↦ u i j - v i j
  choose qx hqx_eq hqx_abs using fun i j ↦ secant_speed_bounds hfx hαx (uPlus i j) (vPlus i j)
  choose qy hqy_eq hqy_abs using fun i j ↦ secant_speed_bounds hfy hαy (uPlus i j) (vPlus i j)
  let axP : Fin Nx → Fin Ny → ℝ := fun i j ↦ (τx / 2) * (αx + qx i j)
  let axM : Fin Nx → Fin Ny → ℝ := fun i j ↦ (τx / 2) * (αx - qx i j)
  let ayP : Fin Nx → Fin Ny → ℝ := fun i j ↦ (τy / 2) * (αy + qy i j)
  let ayM : Fin Nx → Fin Ny → ℝ := fun i j ↦ (τy / 2) * (αy - qy i j)
  have haxP : ∀ i j, 0 ≤ axP i j := fun i j ↦
    mul_nonneg (div_nonneg hτx zero_le_two) (by linarith [(abs_le.mp (hqx_abs i j)).1])
  have haxM : ∀ i j, 0 ≤ axM i j := fun i j ↦
    mul_nonneg (div_nonneg hτx zero_le_two) (by linarith [(abs_le.mp (hqx_abs i j)).2])
  have hayP : ∀ i j, 0 ≤ ayP i j := fun i j ↦
    mul_nonneg (div_nonneg hτy zero_le_two) (by linarith [(abs_le.mp (hqy_abs i j)).1])
  have hayM : ∀ i j, 0 ≤ ayM i j := fun i j ↦
    mul_nonneg (div_nonneg hτy zero_le_two) (by linarith [(abs_le.mp (hqy_abs i j)).2])
  have h_pt : ∀ i : Fin Nx, ∀ j : Fin Ny,
      (1 + axP i j + axM i j + ayP i j + ayM i j) * |w i j| ≤
        |d i j| + axM (periodicNext i) j * |w (periodicNext i) j| +
          axP (periodicPrev i) j * |w (periodicPrev i) j| +
          ayM i (periodicNext j) * |w i (periodicNext j)| +
          ayP i (periodicPrev j) * |w i (periodicPrev j)| := fun i j ↦ by
    have huij := hu i j; have hvij := hv i j
    rw [rusanovFlux_def, rusanovFlux_def, rusanovFlux_def, rusanovFlux_def] at huij hvij
    have hid : (1 + axP i j + axM i j + ayP i j + ayM i j) * w i j =
        d i j + axM (periodicNext i) j * w (periodicNext i) j +
          axP (periodicPrev i) j * w (periodicPrev i) j +
          ayM i (periodicNext j) * w i (periodicNext j) +
          ayP i (periodicPrev j) * w i (periodicPrev j) := by
      have hfxP := hqx_eq (periodicPrev i) j; have hfxN := hqx_eq (periodicNext i) j
      have hfyP := hqy_eq i (periodicPrev j); have hfyN := hqy_eq i (periodicNext j)
      dsimp only [w, d, axP, axM, ayP, ayM] at *
      linear_combination (huij - hvij) + (τx / 2) * (hfxP - hfxN) + (τy / 2) * (hfyP - hfyN)
    have hcoeff : 0 ≤ 1 + axP i j + axM i j + ayP i j + ayM i j := by
      linarith [haxP i j, haxM i j, hayP i j, hayM i j]
    calc (1 + axP i j + axM i j + ayP i j + ayM i j) * |w i j|
        = |(1 + axP i j + axM i j + ayP i j + ayM i j) * w i j| := by
          rw [abs_mul, abs_of_nonneg hcoeff]
      _ ≤ |d i j| + |axM (periodicNext i) j * w (periodicNext i) j| +
            |axP (periodicPrev i) j * w (periodicPrev i) j| +
            |ayM i (periodicNext j) * w i (periodicNext j)| +
            |ayP i (periodicPrev j) * w i (periodicPrev j)| := by
          rw [hid]
          linarith [
            abs_add_le (d i j + axM (periodicNext i) j * w (periodicNext i) j +
              axP (periodicPrev i) j * w (periodicPrev i) j +
              ayM i (periodicNext j) * w i (periodicNext j))
              (ayP i (periodicPrev j) * w i (periodicPrev j)),
            abs_add_le (d i j + axM (periodicNext i) j * w (periodicNext i) j +
              axP (periodicPrev i) j * w (periodicPrev i) j)
              (ayM i (periodicNext j) * w i (periodicNext j)),
            abs_add_le (d i j + axM (periodicNext i) j * w (periodicNext i) j)
              (axP (periodicPrev i) j * w (periodicPrev i) j),
            abs_add_le (d i j) (axM (periodicNext i) j * w (periodicNext i) j)]
      _ = |d i j| + axM (periodicNext i) j * |w (periodicNext i) j| +
            axP (periodicPrev i) j * |w (periodicPrev i) j| +
            ayM i (periodicNext j) * |w i (periodicNext j)| +
            ayP i (periodicPrev j) * |w i (periodicPrev j)| := by
          rw [abs_mul, abs_of_nonneg (haxM (periodicNext i) j),
            abs_mul, abs_of_nonneg (haxP (periodicPrev i) j),
            abs_mul, abs_of_nonneg (hayM i (periodicNext j)),
            abs_mul, abs_of_nonneg (hayP i (periodicPrev j))]
  have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ h_pt i j
  have hlhs : ∑ i : Fin Nx, ∑ j : Fin Ny,
      (1 + axP i j + axM i j + ayP i j + ayM i j) * |w i j| =
      (∑ i, ∑ j, |w i j|) + (∑ i, ∑ j, axP i j * |w i j|) + (∑ i, ∑ j, axM i j * |w i j|) +
        (∑ i, ∑ j, ayP i j * |w i j|) + (∑ i, ∑ j, ayM i j * |w i j|) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h1 : ∑ i : Fin Nx, ∑ j : Fin Ny, axM (periodicNext i) j * |w (periodicNext i) j| =
      ∑ i, ∑ j, axM i j * |w i j| :=
    sum_periodicNext (fun i ↦ ∑ j : Fin Ny, axM i j * |w i j|)
  have h2 : ∑ i : Fin Nx, ∑ j : Fin Ny, axP (periodicPrev i) j * |w (periodicPrev i) j| =
      ∑ i, ∑ j, axP i j * |w i j| :=
    sum_periodicPrev (fun i ↦ ∑ j : Fin Ny, axP i j * |w i j|)
  have h3 : ∑ i : Fin Nx, ∑ j : Fin Ny, ayM i (periodicNext j) * |w i (periodicNext j)| =
      ∑ i, ∑ j, ayM i j * |w i j| :=
    Finset.sum_congr rfl fun i _ ↦ sum_periodicNext (fun j ↦ ayM i j * |w i j|)
  have h4 : ∑ i : Fin Nx, ∑ j : Fin Ny, ayP i (periodicPrev j) * |w i (periodicPrev j)| =
      ∑ i, ∑ j, ayP i j * |w i j| :=
    Finset.sum_congr rfl fun i _ ↦ sum_periodicPrev (fun j ↦ ayP i j * |w i j|)
  have hrhs : ∑ i : Fin Nx, ∑ j : Fin Ny,
      (|d i j| + axM (periodicNext i) j * |w (periodicNext i) j| +
        axP (periodicPrev i) j * |w (periodicPrev i) j| +
        ayM i (periodicNext j) * |w i (periodicNext j)| +
        ayP i (periodicPrev j) * |w i (periodicPrev j)|) =
      (∑ i, ∑ j, |d i j|) + (∑ i, ∑ j, axM i j * |w i j|) + (∑ i, ∑ j, axP i j * |w i j|) +
        (∑ i, ∑ j, ayM i j * |w i j|) + (∑ i, ∑ j, ayP i j * |w i j|) := by
    simp only [Finset.sum_add_distrib, h1, h2, h3, h4]
  rw [hlhs, hrhs] at hsum_le; dsimp only [w, d] at hsum_le; linarith

private lemma isPeriodicImplicit2DRusanovStep_shiftX {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {τx τy αx αy : ℝ} {fx fy : ℝ → ℝ} {u uPlus : Fin Nx → Fin Ny → ℝ}
    (h : IsPeriodicImplicit2DRusanovStep τx τy fx fy αx αy u uPlus) :
    IsPeriodicImplicit2DRusanovStep τx τy fx fy αx αy
      (fun i j ↦ u (periodicNext i) j) (fun i j ↦ uPlus (periodicNext i) j) := fun i j ↦ by
  dsimp only
  have hi := h (periodicNext i) j
  rw [periodicPrev_periodicNext] at hi
  simpa only [periodicNext_periodicPrev] using hi

private lemma isPeriodicImplicit2DRusanovStep_shiftY {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {τx τy αx αy : ℝ} {fx fy : ℝ → ℝ} {u uPlus : Fin Nx → Fin Ny → ℝ}
    (h : IsPeriodicImplicit2DRusanovStep τx τy fx fy αx αy u uPlus) :
    IsPeriodicImplicit2DRusanovStep τx τy fx fy αx αy
      (fun i j ↦ u i (periodicNext j)) (fun i j ↦ uPlus i (periodicNext j)) := fun i j ↦ by
  dsimp only
  have hj := h i (periodicNext j)
  rw [periodicPrev_periodicNext] at hj
  simpa only [periodicNext_periodicPrev] using hj

/-- **Unconditional 2D Horizontal TVD** for `IsPeriodicImplicit2DRusanovStep` for all
`τx, τy ≥ 0`. -/
theorem periodicTotalVariation2DX_le_of_implicit2DRusanov {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {τx τy aMaxX aMaxY αx αy : ℝ} {fx fy : ℝ → ℝ}
    (hfx : ∀ a b : ℝ, |fx b - fx a| ≤ aMaxX * |b - a|) (hαx : aMaxX ≤ αx)
    (hfy : ∀ a b : ℝ, |fy b - fy a| ≤ aMaxY * |b - a|) (hαy : aMaxY ≤ αy)
    (hτx : 0 ≤ τx) (hτy : 0 ≤ τy) {u uPlus : Fin Nx → Fin Ny → ℝ}
    (hstep : IsPeriodicImplicit2DRusanovStep τx τy fx fy αx αy u uPlus) :
    periodicTotalVariation2DX uPlus ≤ periodicTotalVariation2DX u := by
  simpa only [periodicTotalVariation2DX_apply] using
    l1_contraction_isPeriodicImplicit2DRusanovStep hfx hαx hfy hαy hτx hτy
      (isPeriodicImplicit2DRusanovStep_shiftX hstep) hstep

/-- **Unconditional 2D Vertical TVD** for `IsPeriodicImplicit2DRusanovStep` for all
`τx, τy ≥ 0`. -/
theorem periodicTotalVariation2DY_le_of_implicit2DRusanov {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {τx τy aMaxX aMaxY αx αy : ℝ} {fx fy : ℝ → ℝ}
    (hfx : ∀ a b : ℝ, |fx b - fx a| ≤ aMaxX * |b - a|) (hαx : aMaxX ≤ αx)
    (hfy : ∀ a b : ℝ, |fy b - fy a| ≤ aMaxY * |b - a|) (hαy : aMaxY ≤ αy)
    (hτx : 0 ≤ τx) (hτy : 0 ≤ τy) {u uPlus : Fin Nx → Fin Ny → ℝ}
    (hstep : IsPeriodicImplicit2DRusanovStep τx τy fx fy αx αy u uPlus) :
    periodicTotalVariation2DY uPlus ≤ periodicTotalVariation2DY u := by
  simpa only [periodicTotalVariation2DY_apply] using
    l1_contraction_isPeriodicImplicit2DRusanovStep hfx hαx hfy hαy hτx hτy
      (isPeriodicImplicit2DRusanovStep_shiftY hstep) hstep

/-- **Unconditional Weighted 2D TVD** for `IsPeriodicImplicit2DRusanovStep` for all
`τx, τy ≥ 0` and `dx, dy ≥ 0`. -/
theorem periodicTotalVariation2D_le_of_implicit2DRusanov {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {dx dy τx τy aMaxX aMaxY αx αy : ℝ} {fx fy : ℝ → ℝ}
    (hdx : 0 ≤ dx) (hdy : 0 ≤ dy)
    (hfx : ∀ a b : ℝ, |fx b - fx a| ≤ aMaxX * |b - a|) (hαx : aMaxX ≤ αx)
    (hfy : ∀ a b : ℝ, |fy b - fy a| ≤ aMaxY * |b - a|) (hαy : aMaxY ≤ αy)
    (hτx : 0 ≤ τx) (hτy : 0 ≤ τy) {u uPlus : Fin Nx → Fin Ny → ℝ}
    (hstep : IsPeriodicImplicit2DRusanovStep τx τy fx fy αx αy u uPlus) :
    periodicTotalVariation2D dx dy uPlus ≤ periodicTotalVariation2D dx dy u := by
  rw [periodicTotalVariation2D_apply, periodicTotalVariation2D_apply]
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (periodicTotalVariation2DX_le_of_implicit2DRusanov hfx hαx hfy hαy hτx hτy hstep) hdy)
    (mul_le_mul_of_nonneg_left
      (periodicTotalVariation2DY_le_of_implicit2DRusanov hfx hαx hfy hαy hτx hτy hstep) hdx)

private lemma rusanovFlux_diff_nonneg_at_max {f : ℝ → ℝ} {aMax α a b c : ℝ}
    (hf : ∀ x y : ℝ, |f y - f x| ≤ aMax * |y - x|) (hα : aMax ≤ α)
    (ha : a ≤ b) (hc : c ≤ b) : 0 ≤ rusanovFlux f α b c - rusanovFlux f α a b := by
  have h1 : |f c - f b| ≤ α * (b - c) := by
    have h := (hf b c).trans (mul_le_mul_of_nonneg_right hα (abs_nonneg _))
    rwa [abs_of_nonpos (sub_nonpos.mpr hc), neg_sub] at h
  have h2 : |f b - f a| ≤ α * (b - a) := by
    have h := (hf a b).trans (mul_le_mul_of_nonneg_right hα (abs_nonneg _))
    rwa [abs_of_nonneg (sub_nonneg.mpr ha)] at h
  rw [rusanovFlux_def, rusanovFlux_def]
  linarith [(abs_le.mp h1).1, (abs_le.mp h2).1]

private lemma rusanovFlux_diff_nonpos_at_min {f : ℝ → ℝ} {aMax α a b c : ℝ}
    (hf : ∀ x y : ℝ, |f y - f x| ≤ aMax * |y - x|) (hα : aMax ≤ α)
    (ha : b ≤ a) (hc : b ≤ c) : rusanovFlux f α b c - rusanovFlux f α a b ≤ 0 := by
  have h1 : |f c - f b| ≤ α * (c - b) := by
    have h := (hf b c).trans (mul_le_mul_of_nonneg_right hα (abs_nonneg _))
    rwa [abs_of_nonneg (sub_nonneg.mpr hc)] at h
  have h2 : |f b - f a| ≤ α * (a - b) := by
    have h := (hf a b).trans (mul_le_mul_of_nonneg_right hα (abs_nonneg _))
    rwa [abs_of_nonpos (sub_nonpos.mpr ha), neg_sub] at h
  rw [rusanovFlux_def, rusanovFlux_def]
  linarith [(abs_le.mp h1).2, (abs_le.mp h2).2]

/-- **Unconditional 2D Pointwise Maximum Principle** for `IsPeriodicImplicit2DRusanovStep`:
bounds `m ≤ u a b ≤ M` propagate to `m ≤ uPlus i j ≤ M` for all `τx, τy ≥ 0`. -/
theorem mem_Icc_of_isPeriodicImplicit2DRusanovStep {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {τx τy aMaxX aMaxY αx αy m M : ℝ} {fx fy : ℝ → ℝ}
    (hfX : ∀ a b : ℝ, |fx b - fx a| ≤ aMaxX * |b - a|) (hαx : aMaxX ≤ αx)
    (hfY : ∀ a b : ℝ, |fy b - fy a| ≤ aMaxY * |b - a|) (hαy : aMaxY ≤ αy)
    (hτx : 0 ≤ τx) (hτy : 0 ≤ τy) {u uPlus : Fin Nx → Fin Ny → ℝ}
    (hstep : IsPeriodicImplicit2DRusanovStep τx τy fx fy αx αy u uPlus)
    (hu_bdd : ∀ a : Fin Nx, ∀ b : Fin Ny, m ≤ u a b ∧ u a b ≤ M) (i : Fin Nx) (j : Fin Ny) :
    m ≤ uPlus i j ∧ uPlus i j ≤ M := by
  have hne : (Finset.univ : Finset (Fin Nx × Fin Ny)).Nonempty := ⟨(0, 0), Finset.mem_univ _⟩
  obtain ⟨pMax, _, hpMax⟩ :=
    (Finset.univ : Finset (Fin Nx × Fin Ny)).exists_max_image (fun p ↦ uPlus p.1 p.2) hne
  obtain ⟨pMin, _, hpMin⟩ :=
    (Finset.univ : Finset (Fin Nx × Fin Ny)).exists_min_image (fun p ↦ uPlus p.1 p.2) hne
  have hMax_le : uPlus pMax.1 pMax.2 ≤ M := by
    have hfx_nn := rusanovFlux_diff_nonneg_at_max hfX hαx
      (hpMax (periodicPrev pMax.1, pMax.2) (Finset.mem_univ _))
      (hpMax (periodicNext pMax.1, pMax.2) (Finset.mem_univ _))
    have hfy_nn := rusanovFlux_diff_nonneg_at_max hfY hαy
      (hpMax (pMax.1, periodicPrev pMax.2) (Finset.mem_univ _))
      (hpMax (pMax.1, periodicNext pMax.2) (Finset.mem_univ _))
    have h_eq := hstep pMax.1 pMax.2; have hm := (hu_bdd pMax.1 pMax.2).2; nlinarith
  have hm_le_Min : m ≤ uPlus pMin.1 pMin.2 := by
    have hfx_np := rusanovFlux_diff_nonpos_at_min hfX hαx
      (hpMin (periodicPrev pMin.1, pMin.2) (Finset.mem_univ _))
      (hpMin (periodicNext pMin.1, pMin.2) (Finset.mem_univ _))
    have hfy_np := rusanovFlux_diff_nonpos_at_min hfY hαy
      (hpMin (pMin.1, periodicPrev pMin.2) (Finset.mem_univ _))
      (hpMin (pMin.1, periodicNext pMin.2) (Finset.mem_univ _))
    have h_eq := hstep pMin.1 pMin.2; have hm := (hu_bdd pMin.1 pMin.2).1; nlinarith
  exact ⟨hm_le_Min.trans (hpMin (i, j) (Finset.mem_univ _)),
    (hpMax (i, j) (Finset.mem_univ _)).trans hMax_le⟩

private lemma ldirk3_ie_ie_ie_to_three_rusanov {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {τx τy αx αy : ℝ} {fx fy : ℝ → ℝ} {u u1 u2 uNext : Fin Nx → Fin Ny → ℝ}
    (hstep : IsLDirk3TwoDStep τx τy (rusanovFluxX2D fx αx) (rusanovFluxY2D fy αy)
      u u1 u2 uNext 0 0 0 0) :
    IsPeriodicImplicit2DRusanovStep (τx * dirk3Nu) (τy * dirk3Nu) fx fy αx αy u u1 ∧
    IsPeriodicImplicit2DRusanovStep (τx * ((1 - dirk3Nu) / 2)) (τy * ((1 - dirk3Nu) / 2))
      fx fy αx αy u1 u2 ∧
    IsPeriodicImplicit2DRusanovStep (τx * ((1 - dirk3Nu) / 2)) (τy * ((1 - dirk3Nu) / 2))
      fx fy αx αy u2 uNext := by
  obtain ⟨h1, h2, h3⟩ := (isLDirk3TwoDStep_zero_iff_three_backwardEuler τx τy
    (rusanovFluxX2D fx αx) (rusanovFluxY2D fy αy) u u1 u2 uNext).mp hstep
  refine ⟨fun i j ↦ by simpa [rusanovFluxX2D_apply, rusanovFluxY2D_apply,
      periodicNext_periodicPrev] using h1 i j,
    fun i j ↦ by simpa [rusanovFluxX2D_apply, rusanovFluxY2D_apply,
      periodicNext_periodicPrev] using h2 i j,
    fun i j ↦ by simpa [rusanovFluxX2D_apply, rusanovFluxY2D_apply,
      periodicNext_periodicPrev] using h3 i j⟩

private lemma one_sub_dirk3Nu_div_two_nonneg : 0 ≤ (1 - dirk3Nu) / 2 := by
  linarith [dirk3Nu_mem_Icc.2]

/-- **Unconditional 2D IE-IE-IE $L^1$-Contraction** for 2D L-DIRK3 with `θ ≡ 0` and Rusanov
fluxes at any `τx, τy ≥ 0`. -/
theorem l1_contraction_ldirk3TwoD_ie_ie_ie {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {τx τy aMaxX aMaxY αx αy : ℝ} {fx fy : ℝ → ℝ}
    (hfx : ∀ a b : ℝ, |fx b - fx a| ≤ aMaxX * |b - a|) (hαx : aMaxX ≤ αx)
    (hfy : ∀ a b : ℝ, |fy b - fy a| ≤ aMaxY * |b - a|) (hαy : aMaxY ≤ αy)
    (hτx : 0 ≤ τx) (hτy : 0 ≤ τy)
    {u u1 u2 uNext v v1 v2 vNext : Fin Nx → Fin Ny → ℝ}
    (hu : IsLDirk3TwoDStep τx τy (rusanovFluxX2D fx αx) (rusanovFluxY2D fy αy)
      u u1 u2 uNext 0 0 0 0)
    (hv : IsLDirk3TwoDStep τx τy (rusanovFluxX2D fx αx) (rusanovFluxY2D fy αy)
      v v1 v2 vNext 0 0 0 0) :
    ∑ i : Fin Nx, ∑ j : Fin Ny, |uNext i j - vNext i j| ≤
      ∑ i : Fin Nx, ∑ j : Fin Ny, |u i j - v i j| := by
  obtain ⟨hu1, hu2, hu3⟩ := ldirk3_ie_ie_ie_to_three_rusanov hu
  obtain ⟨hv1, hv2, hv3⟩ := ldirk3_ie_ie_ie_to_three_rusanov hv
  have hν : 0 ≤ dirk3Nu := dirk3Nu_pos.le
  have hβ : 0 ≤ (1 - dirk3Nu) / 2 := one_sub_dirk3Nu_div_two_nonneg
  exact (l1_contraction_isPeriodicImplicit2DRusanovStep hfx hαx hfy hαy
    (mul_nonneg hτx hβ) (mul_nonneg hτy hβ) hu3 hv3).trans
    ((l1_contraction_isPeriodicImplicit2DRusanovStep hfx hαx hfy hαy
      (mul_nonneg hτx hβ) (mul_nonneg hτy hβ) hu2 hv2).trans
      (l1_contraction_isPeriodicImplicit2DRusanovStep hfx hαx hfy hαy
        (mul_nonneg hτx hν) (mul_nonneg hτy hν) hu1 hv1))

/-- **Unconditional 2D IE-IE-IE Horizontal TVD** for 2D L-DIRK3 with `θ ≡ 0`. -/
theorem periodicTotalVariation2DX_le_of_ldirk3TwoD_ie_ie_ie {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {τx τy aMaxX aMaxY αx αy : ℝ} {fx fy : ℝ → ℝ}
    (hfx : ∀ a b : ℝ, |fx b - fx a| ≤ aMaxX * |b - a|) (hαx : aMaxX ≤ αx)
    (hfy : ∀ a b : ℝ, |fy b - fy a| ≤ aMaxY * |b - a|) (hαy : aMaxY ≤ αy)
    (hτx : 0 ≤ τx) (hτy : 0 ≤ τy) {u u1 u2 uNext : Fin Nx → Fin Ny → ℝ}
    (hstep : IsLDirk3TwoDStep τx τy (rusanovFluxX2D fx αx) (rusanovFluxY2D fy αy)
      u u1 u2 uNext 0 0 0 0) :
    periodicTotalVariation2DX uNext ≤ periodicTotalVariation2DX u := by
  obtain ⟨h1, h2, h3⟩ := ldirk3_ie_ie_ie_to_three_rusanov hstep
  have hν : 0 ≤ dirk3Nu := dirk3Nu_pos.le
  have hβ : 0 ≤ (1 - dirk3Nu) / 2 := one_sub_dirk3Nu_div_two_nonneg
  exact (periodicTotalVariation2DX_le_of_implicit2DRusanov hfx hαx hfy hαy
    (mul_nonneg hτx hβ) (mul_nonneg hτy hβ) h3).trans
    ((periodicTotalVariation2DX_le_of_implicit2DRusanov hfx hαx hfy hαy
      (mul_nonneg hτx hβ) (mul_nonneg hτy hβ) h2).trans
      (periodicTotalVariation2DX_le_of_implicit2DRusanov hfx hαx hfy hαy
        (mul_nonneg hτx hν) (mul_nonneg hτy hν) h1))

/-- **Unconditional 2D IE-IE-IE Vertical TVD** for 2D L-DIRK3 with `θ ≡ 0`. -/
theorem periodicTotalVariation2DY_le_of_ldirk3TwoD_ie_ie_ie {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {τx τy aMaxX aMaxY αx αy : ℝ} {fx fy : ℝ → ℝ}
    (hfx : ∀ a b : ℝ, |fx b - fx a| ≤ aMaxX * |b - a|) (hαx : aMaxX ≤ αx)
    (hfy : ∀ a b : ℝ, |fy b - fy a| ≤ aMaxY * |b - a|) (hαy : aMaxY ≤ αy)
    (hτx : 0 ≤ τx) (hτy : 0 ≤ τy) {u u1 u2 uNext : Fin Nx → Fin Ny → ℝ}
    (hstep : IsLDirk3TwoDStep τx τy (rusanovFluxX2D fx αx) (rusanovFluxY2D fy αy)
      u u1 u2 uNext 0 0 0 0) :
    periodicTotalVariation2DY uNext ≤ periodicTotalVariation2DY u := by
  obtain ⟨h1, h2, h3⟩ := ldirk3_ie_ie_ie_to_three_rusanov hstep
  have hν : 0 ≤ dirk3Nu := dirk3Nu_pos.le
  have hβ : 0 ≤ (1 - dirk3Nu) / 2 := one_sub_dirk3Nu_div_two_nonneg
  exact (periodicTotalVariation2DY_le_of_implicit2DRusanov hfx hαx hfy hαy
    (mul_nonneg hτx hβ) (mul_nonneg hτy hβ) h3).trans
    ((periodicTotalVariation2DY_le_of_implicit2DRusanov hfx hαx hfy hαy
      (mul_nonneg hτx hβ) (mul_nonneg hτy hβ) h2).trans
      (periodicTotalVariation2DY_le_of_implicit2DRusanov hfx hαx hfy hαy
        (mul_nonneg hτx hν) (mul_nonneg hτy hν) h1))

/-- **Unconditional Weighted 2D IE-IE-IE TVD** for 2D L-DIRK3 with `θ ≡ 0`. -/
theorem periodicTotalVariation2D_le_of_ldirk3TwoD_ie_ie_ie {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {dx dy τx τy aMaxX aMaxY αx αy : ℝ} {fx fy : ℝ → ℝ}
    (hdx : 0 ≤ dx) (hdy : 0 ≤ dy)
    (hfx : ∀ a b : ℝ, |fx b - fx a| ≤ aMaxX * |b - a|) (hαx : aMaxX ≤ αx)
    (hfy : ∀ a b : ℝ, |fy b - fy a| ≤ aMaxY * |b - a|) (hαy : aMaxY ≤ αy)
    (hτx : 0 ≤ τx) (hτy : 0 ≤ τy) {u u1 u2 uNext : Fin Nx → Fin Ny → ℝ}
    (hstep : IsLDirk3TwoDStep τx τy (rusanovFluxX2D fx αx) (rusanovFluxY2D fy αy)
      u u1 u2 uNext 0 0 0 0) :
    periodicTotalVariation2D dx dy uNext ≤ periodicTotalVariation2D dx dy u := by
  rw [periodicTotalVariation2D_apply, periodicTotalVariation2D_apply]
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (periodicTotalVariation2DX_le_of_ldirk3TwoD_ie_ie_ie hfx hαx hfy hαy hτx hτy hstep) hdy)
    (mul_le_mul_of_nonneg_left
      (periodicTotalVariation2DY_le_of_ldirk3TwoD_ie_ie_ie hfx hαx hfy hαy hτx hτy hstep) hdx)

/-- **Unconditional 2D IE-IE-IE Pointwise Maximum Principle** for 2D L-DIRK3 with `θ ≡ 0`. -/
theorem mem_Icc_of_ldirk3TwoD_ie_ie_ie {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {τx τy aMaxX aMaxY αx αy m M : ℝ} {fx fy : ℝ → ℝ}
    (hfx : ∀ a b : ℝ, |fx b - fx a| ≤ aMaxX * |b - a|) (hαx : aMaxX ≤ αx)
    (hfy : ∀ a b : ℝ, |fy b - fy a| ≤ aMaxY * |b - a|) (hαy : aMaxY ≤ αy)
    (hτx : 0 ≤ τx) (hτy : 0 ≤ τy) {u u1 u2 uNext : Fin Nx → Fin Ny → ℝ}
    (hstep : IsLDirk3TwoDStep τx τy (rusanovFluxX2D fx αx) (rusanovFluxY2D fy αy)
      u u1 u2 uNext 0 0 0 0)
    (hu_bdd : ∀ a : Fin Nx, ∀ b : Fin Ny, m ≤ u a b ∧ u a b ≤ M) (i : Fin Nx) (j : Fin Ny) :
    m ≤ uNext i j ∧ uNext i j ≤ M := by
  obtain ⟨h1, h2, h3⟩ := ldirk3_ie_ie_ie_to_three_rusanov hstep
  have hν : 0 ≤ dirk3Nu := dirk3Nu_pos.le
  have hβ : 0 ≤ (1 - dirk3Nu) / 2 := one_sub_dirk3Nu_div_two_nonneg
  have h1_bdd := mem_Icc_of_isPeriodicImplicit2DRusanovStep hfx hαx hfy hαy
    (mul_nonneg hτx hν) (mul_nonneg hτy hν) h1 hu_bdd
  have h2_bdd := mem_Icc_of_isPeriodicImplicit2DRusanovStep hfx hαx hfy hαy
    (mul_nonneg hτx hβ) (mul_nonneg hτy hβ) h2 h1_bdd
  exact mem_Icc_of_isPeriodicImplicit2DRusanovStep hfx hαx hfy hαy
    (mul_nonneg hτx hβ) (mul_nonneg hτy hβ) h3 h2_bdd i j

/-- Unconditional 2D IE-IE-IE mass conservation. -/
theorem mass_conservation_of_ldirk3TwoD_ie_ie_ie {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {τx τy αx αy : ℝ} {fx fy : ℝ → ℝ} {u u1 u2 uNext : Fin Nx → Fin Ny → ℝ}
    (hstep : IsLDirk3TwoDStep τx τy (rusanovFluxX2D fx αx) (rusanovFluxY2D fy αy)
      u u1 u2 uNext 0 0 0 0) :
    ∑ i : Fin Nx, ∑ j : Fin Ny, uNext i j = ∑ i : Fin Nx, ∑ j : Fin Ny, u i j :=
  isLDirk3TwoDStep_mass_conservation hstep

private lemma periodicNext_fin3 (i : Fin 3) :
    periodicNext i = match i with | 0 => 1 | 1 => 2 | 2 => 0 := by
  fin_cases i <;> (ext; rw [periodicNext_val]; decide)
private lemma periodicPrev_fin3 (i : Fin 3) :
    periodicPrev i = match i with | 0 => 2 | 1 => 0 | 2 => 1 := by
  fin_cases i <;> (ext; rw [periodicPrev_val]; decide)

/-- Negative 2D CFL-violation witness on `Fin 3 × Fin 3`: for `fx = id, fy = id` (`αx = αy = 1`)
at `τx = 1, τy = 1` (violating `τx * αx + τy * αy ≤ 1`), the explicit 2D Rusanov step on the peak
datum `532` at `(0, 0)` amplifies 2D total variation (`6384 > 2128`) and exits `[0, 532]`. -/
theorem explicit2DRusanov_not_tvd_and_not_mem_Icc_witness :
    let u : Fin 3 → Fin 3 → ℝ := ![![532, 0, 0], ![0, 0, 0], ![0, 0, 0]]
    let uExp := explicit2DRusanovStep 1 1 id id 1 1 u
    periodicTotalVariation2D 1 1 u = 2128 ∧
      periodicTotalVariation2D 1 1 uExp = 6384 ∧
      periodicTotalVariation2D 1 1 u < periodicTotalVariation2D 1 1 uExp ∧
      uExp 0 0 = -532 := by
  intro u uExp
  have hTV_u : periodicTotalVariation2D 1 1 u = 2128 := by
    rw [periodicTotalVariation2D_apply, periodicTotalVariation2DX_apply,
      periodicTotalVariation2DY_apply, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, periodicNext_fin3]; norm_num [u]
  have hExp_eq : ∀ i j : Fin 3, uExp i j =
      u i j - (u i j - u (periodicPrev i) j) - (u i j - u i (periodicPrev j)) := fun i j ↦ by
    simp only [uExp, explicit2DRusanovStep_apply, rusanovFlux_def, id_eq]; ring
  have hTV_exp : periodicTotalVariation2D 1 1 uExp = 6384 := by
    rw [periodicTotalVariation2D_apply, periodicTotalVariation2DX_apply,
      periodicTotalVariation2DY_apply, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, hExp_eq, periodicNext_fin3, periodicPrev_fin3]; norm_num [u]
  have h00 : uExp 0 0 = -532 := by rw [hExp_eq, periodicPrev_fin3]; norm_num [u]
  exact ⟨hTV_u, hTV_exp, by linarith, h00⟩

/-- Positive unconditional implicit 2D Rusanov witness on `Fin 3 × Fin 3`: at the same
CFL-violating ratios `τx = 1, τy = 1` (`fx = id, fy = id, αx = αy = 1`) and on the same datum
`532` at `(0, 0)`, the exact implicit 2D Rusanov solution reduces 2D total variation (`912 ≤ 2128`),
preserves mass (`532`), and remains within `[0, 532]`. -/
theorem implicit2DRusanov_tvd_and_mem_Icc_witness :
    let u : Fin 3 → Fin 3 → ℝ := ![![532, 0, 0], ![0, 0, 0], ![0, 0, 0]]
    let uPlus : Fin 3 → Fin 3 → ℝ := ![![198, 75, 31], ![75, 50, 27], ![31, 27, 18]]
    IsPeriodicImplicit2DRusanovStep 1 1 id id 1 1 u uPlus ∧
      periodicTotalVariation2D 1 1 uPlus = 912 ∧
      periodicTotalVariation2D 1 1 uPlus ≤ periodicTotalVariation2D 1 1 u ∧
      ∑ i : Fin 3, ∑ j : Fin 3, uPlus i j = ∑ i : Fin 3, ∑ j : Fin 3, u i j ∧
      ∀ i j : Fin 3, 0 ≤ uPlus i j ∧ uPlus i j ≤ 532 := by
  intro u uPlus
  have hstep : IsPeriodicImplicit2DRusanovStep 1 1 id id 1 1 u uPlus := by
    intro i j
    rw [rusanovFlux_def, rusanovFlux_def, rusanovFlux_def, rusanovFlux_def]
    fin_cases i <;> fin_cases j <;>
      simp only [id_eq, periodicNext_fin3, periodicPrev_fin3] <;> norm_num [u, uPlus]
  have hTV : periodicTotalVariation2D 1 1 uPlus = 912 := by
    rw [periodicTotalVariation2D_apply, periodicTotalVariation2DX_apply,
      periodicTotalVariation2DY_apply, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, periodicNext_fin3]; norm_num [uPlus]
  have hTV_le := periodicTotalVariation2D_le_of_implicit2DRusanov (dx := 1) (dy := 1)
    zero_le_one zero_le_one (fun a b ↦ by simp) le_rfl (fun a b ↦ by simp) le_rfl
    zero_le_one zero_le_one hstep
  have hmass : ∑ i : Fin 3, ∑ j : Fin 3, uPlus i j = ∑ i : Fin 3, ∑ j : Fin 3, u i j := by
    simp only [Fin.sum_univ_three]; norm_num [u, uPlus]
  have hbdd : ∀ i j : Fin 3, 0 ≤ uPlus i j ∧ uPlus i j ≤ 532 :=
    mem_Icc_of_isPeriodicImplicit2DRusanovStep (fun a b ↦ by simp) le_rfl
      (fun a b ↦ by simp) le_rfl zero_le_one zero_le_one hstep
      (fun a b ↦ by fin_cases a <;> fin_cases b <;> norm_num [u])
  exact ⟨hstep, hTV, hTV_le, hmass, hbdd⟩

end Implicit2DRusanovAndIE3

end Papers.arxiv_2210_14075
