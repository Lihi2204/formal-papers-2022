module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Panayotaros, R. M. Vargas-Magaña, "Water
   wave problem with inclined walls", arXiv:2205.01585 (v2), https://arxiv.org/abs/2205.01585,
   DOI: https://doi.org/10.1016/j.euromechflu.2022.07.008. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2205_01585.Defs
public import Papers.arxiv_2205_01585.DispersionModes

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2205_01585.GreenIdentities

/-!
# Surface Eigenbasis, Orthonormality, and Cubic Spectral Tensors

Normalized Kirchhoff–Lamb normal modes $\Phi_n$ and flat-surface eigenfunctions $\xi_n$, closed-form
normalization factors, rest-surface derivative laws, zero-mean and $L^2([-B, B])$ orthonormality
properties, triple surface overlap integrals, cubic interaction tensors $\mathcal{A}, \mathcal{B}$,
and finite-mode spectral ODE right-hand sides for Panayotaros and Vargas-Magaña, *Water wave
problem with inclined walls* (`arXiv:2205.01585v2`), §2.5, §2.7, §3.1, and Appendix.

## Main declarations

- `Papers.arxiv_2205_01585.edgeFun`, `Papers.arxiv_2205_01585.tildeXi`,
  `Papers.arxiv_2205_01585.tildeCSq`, `Papers.arxiv_2205_01585.tildeC`,
  `Papers.arxiv_2205_01585.tildeCSq_eq_closedForm`, `Papers.arxiv_2205_01585.tildeCOdd`.
- `Papers.arxiv_2205_01585.normalMode`, `Papers.arxiv_2205_01585.surfaceMode`,
  `Papers.arxiv_2205_01585.FlatSurfaceL2`, `Papers.arxiv_2205_01585.surfaceModeLp`,
  `Papers.arxiv_2205_01585.orthonormal_surfaceModeLp`.
- `Papers.arxiv_2205_01585.tripleIntegral0`, `Papers.arxiv_2205_01585.tripleIntegralDeriv`,
  `Papers.arxiv_2205_01585.tripleIntegralSecondDeriv`,
  `Papers.arxiv_2205_01585.interactionA`, `Papers.arxiv_2205_01585.interactionB`,
  `Papers.arxiv_2205_01585.spectralRhsB`, `Papers.arxiv_2205_01585.spectralRhsA`.

## Source correspondence

- `Beach-Model-1-May19-2022-Text.tex`, §2.5 (, ,
  lines 760--838), §2.7 (, ,
  , , ,
  lines 1015--1120), §3.1 (, , ,
  lines 1396--1507), and Appendix (, lines 2190--2280).

## Formalization Notes

None in this module.
-/

public section
noncomputable section
namespace Papers.arxiv_2205_01585
open Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped Real InnerProductSpace Topology
open Real hiding pi
open intervalIntegral (integral_eq_sub_of_hasDerivAt integral_pos)

private lemma hasDerivAt_mul_left {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) (α x : ℝ) :
    HasDerivAt (fun s ↦ f (α * s)) (α * f' (α * x)) x := by
  simpa [Function.comp_def, mul_comm] using (hf (α * x)).comp x ((hasDerivAt_id' x).const_mul α)
/-! ### Normalization formulas (§3.1), surface operations, and $L^2([-B, B])$ orthonormality -/
/-- Edge profile $E_m(s) = \cosh(\alpha_m s) / \cosh(\alpha_m B)$. -/
def edgeFun (B : ℝ) (m : ℕ) (s : ℝ) : ℝ := cosh (modeWavenumber B m * s) / cosh (scaledWavenumber
    m)
theorem edgeFun_def (B : ℝ) (m : ℕ) (s : ℝ) : edgeFun B m s = cosh (modeWavenumber B m * s) / cosh
    (scaledWavenumber m) := by rfl
theorem edgeFun_mem_Icc {B s : ℝ} {m : ℕ} (hB : 0 < B) (hm : 2 ≤ m) (hs : s ∈ Icc (-B) B) : edgeFun
    B m s ∈ Icc 0 1 := by
  have hα : 0 < modeWavenumber B m := modeWavenumber_def B m ▸ div_pos (scaledWavenumber_pos hm) hB
  refine ⟨div_nonneg (cosh_pos _).le (cosh_pos _).le, (div_le_one (cosh_pos _)).mpr
    (cosh_le_cosh.mpr ?_)⟩
  rw [abs_mul, abs_of_pos hα, abs_of_pos (scaledWavenumber_pos hm), ← modeWavenumber_mul_self
    hB.ne' m]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr hs) hα.le
theorem edgeFun_eq_exp_form {B : ℝ} (hB : B ≠ 0) (m : ℕ) (s : ℝ) : edgeFun B m s = exp
    (modeWavenumber B m * (s - B)) * ((1 + exp (-2 * modeWavenumber B m * s)) / (1 + exp (-2 *
    scaledWavenumber m))) := by
  set α := modeWavenumber B m
  have hu : scaledWavenumber m = α * B := (modeWavenumber_mul_self hB m).symm
  rw [edgeFun_def, hu, cosh_eq, cosh_eq, show exp (α * s) + exp (-(α * s)) = exp (α * s) * (1 + exp
    (-2 * α * s)) by
      rw [mul_add, mul_one, ← exp_add]; congr 2; ring,
    show exp (α * B) + exp (-(α * B)) = exp (α * B) * (1 + exp (-2 * (α * B))) by
      rw [mul_add, mul_one, ← exp_add]; congr 2; ring,
    show exp (α * (s - B)) = exp (α * s) / exp (α * B) by
      rw [← exp_sub]; congr 1; ring]
  have hd2 : 1 + exp (-2 * (α * B)) ≠ 0 := by positivity
  field_simp [exp_ne_zero (α * B), hd2]
/-- Unnormalized bounded symmetric surface profile $\tilde\xi_m(s)$. -/
def tildeXi (B : ℝ) (m : ℕ) (s : ℝ) : ℝ := cos (scaledWavenumber m) * edgeFun B m s + cos
    (modeWavenumber B m * s)
theorem tildeXi_def (B : ℝ) (m : ℕ) (s : ℝ) : tildeXi B m s = cos (scaledWavenumber m) * edgeFun B
    m s + cos (modeWavenumber B m * s) := by rfl
/-- Squared symmetric normalization factor $\tilde c_m^2 = \int_{-B}^B \tilde\xi_m(s)^2\,ds$. -/
def tildeCSq (B : ℝ) (m : ℕ) : ℝ := ∫ s in (-B)..B, tildeXi B m s ^ 2
theorem tildeCSq_def (B : ℝ) (m : ℕ) : tildeCSq B m = ∫ s in (-B)..B, tildeXi B m s ^ 2 := by rfl
/-- Symmetric normalization factor $\tilde c_m = \sqrt{\tilde c_m^2}$. -/
def tildeC (B : ℝ) (m : ℕ) : ℝ := sqrt (tildeCSq B m)
theorem tildeC_def (B : ℝ) (m : ℕ) : tildeC B m = sqrt (tildeCSq B m) := by rfl
theorem tildeCSq_pos {B : ℝ} {m : ℕ} (hB : 0 < B) (hm : 2 ≤ m) : 0 < tildeCSq B m :=
  integral_pos (by linarith) (by unfold tildeXi edgeFun; fun_prop) (fun _ _ ↦ sq_nonneg _) ⟨B,
    right_mem_Icc.mpr (by linarith), sq_pos_of_ne_zero <| by
      rw [tildeXi_def, edgeFun_def, modeWavenumber_mul_self hB.ne' m, div_self (cosh_pos _).ne',
        mul_one, ← two_mul]
      exact mul_ne_zero two_ne_zero (cos_scaledWavenumber_ne_zero hm)⟩
theorem tildeC_pos {B : ℝ} {m : ℕ} (hB : 0 < B) (hm : 2 ≤ m) : 0 < tildeC B m :=
    sqrt_pos.mpr (tildeCSq_pos hB hm)
/-- Closed-form integration formula for the squared symmetric normalization factor. -/
theorem tildeCSq_eq_closedForm {B : ℝ} {m : ℕ} (hB : 0 < B) (hm : 2 ≤ m) : tildeCSq B m = B + sin
    (2 * scaledWavenumber m) / (2 * modeWavenumber B m) + cos (scaledWavenumber m) ^ 2 * (sinh (2 *
    scaledWavenumber m) + 2 * B * modeWavenumber B m) / (2 * modeWavenumber B m * cosh
    (scaledWavenumber m) ^ 2) + (2 * cos (scaledWavenumber m) ^ 2 * tanh (scaledWavenumber m) + sin
    (2 * scaledWavenumber m)) / modeWavenumber B m := by
  set α := modeWavenumber B m; set u := scaledWavenumber m
  have hα_ne : α ≠ 0 := by
    rw [show α = scaledWavenumber m / B from modeWavenumber_def B m]
    exact (div_pos (scaledWavenumber_pos hm) hB).ne'
  have hαB : α * B = u := modeWavenumber_mul_self hB.ne' m
  let F : ℝ → ℝ := fun s ↦ (s / 2 + sin (2 * α * s) / (4 * α)) + (cos u / cosh u) ^ 2 * (sinh (2 *
    α * s) / (4 * α) + s / 2) + (cos u / cosh u) * ((sinh (α * s) * cos (α * s) + cosh (α * s) *
    sin (α * s)) / α)
  have hd : ∀ s ∈ uIcc (-B) B, HasDerivAt F (tildeXi B m s ^ 2) s := fun s _ ↦ by
    have hF := ((((hasDerivAt_id' s).div_const 2).add ((hasDerivAt_mul_left hasDerivAt_sin (2 * α)
      s).div_const (4 * α))).add ((((hasDerivAt_mul_left hasDerivAt_sinh (2 * α) s).div_const (4 *
      α)).add ((hasDerivAt_id' s).div_const 2)).const_mul ((cos u / cosh u) ^ 2))).add
      (((((hasDerivAt_mul_left hasDerivAt_sinh α s).mul (hasDerivAt_mul_left hasDerivAt_cos α
      s)).add ((hasDerivAt_mul_left hasDerivAt_cosh α s).mul (hasDerivAt_mul_left hasDerivAt_sin α
      s))).div_const α).const_mul (cos u / cosh u))
    refine hF.congr_deriv ?_
    have hch2 : cosh (2 * α * s) = 2 * cosh (α * s) ^ 2 - 1 := by
      rw [show 2 * α * s = 2 * (α * s) by ring, cosh_two_mul]
      linarith [cosh_sq_sub_sinh_sq (α * s)]
    rw [show cos (2 * α * s) = 2 * cos (α * s) ^ 2 - 1 by
      rw [show 2 * α * s = 2 * (α * s) by ring, cos_two_mul], hch2, tildeXi_def, edgeFun_def]
    change _ = (cos u * (cosh (α * s) / cosh u) + cos (α * s)) ^ 2
    field_simp [hα_ne, (cosh_pos u).ne']; ring
  rw [tildeCSq_def, integral_eq_sub_of_hasDerivAt hd ((by unfold tildeXi edgeFun; fun_prop :
    Continuous _).intervalIntegrable _ _)]
  dsimp [F]
  simp only [show 2 * α * B = 2 * u by rw [← hαB]; ring,
    show 2 * α * -B = -(2 * u) by rw [← hαB]; ring, show α * -B = -u by rw [← hαB]; ring, hαB,
    sin_neg, sinh_neg, cos_neg, cosh_neg, tanh_eq_sinh_div_cosh,
    sin_two_mul]
  field_simp [hα_ne, (cosh_pos u).ne']; ring
theorem tildeCSq_pi_eq {m : ℕ} (hm : 2 ≤ m) : tildeCSq π m = π + sin (2 * scaledWavenumber m) / (2
    * modeWavenumber π m) + cos (scaledWavenumber m) ^ 2 * (sinh (2 * scaledWavenumber m) + 2 * π *
    modeWavenumber π m) / (2 * modeWavenumber π m * cosh (scaledWavenumber m) ^ 2) + (2 * cos
    (scaledWavenumber m) ^ 2 * tanh (scaledWavenumber m) + sin (2 * scaledWavenumber m)) /
    modeWavenumber π m := tildeCSq_eq_closedForm pi_pos hm
/-- Unnormalized bounded antisymmetric surface profile for odd modes $n \ge 3$. -/
def tildeXiOdd (B : ℝ) (n : ℕ) (s : ℝ) : ℝ := sin (scaledWavenumber n) * (sinh (modeWavenumber B n
    * s) / sinh (scaledWavenumber n)) + sin (modeWavenumber B n * s)
theorem tildeXiOdd_def (B : ℝ) (n : ℕ) (s : ℝ) : tildeXiOdd B n s = sin (scaledWavenumber n) *
    (sinh (modeWavenumber B n * s) / sinh (scaledWavenumber n)) + sin (modeWavenumber B n * s) :=
    by rfl
/-- Squared antisymmetric normalization factor. -/
def tildeCSqOdd (B : ℝ) (n : ℕ) : ℝ := ∫ s in (-B)..B, tildeXiOdd B n s ^ 2
theorem tildeCSqOdd_def (B : ℝ) (n : ℕ) : tildeCSqOdd B n = ∫ s in (-B)..B, tildeXiOdd B n s ^ 2 :=
    by rfl
/-- Antisymmetric normalization factor. -/
def tildeCOdd (B : ℝ) (n : ℕ) : ℝ := sqrt (tildeCSqOdd B n)
theorem tildeCOdd_def (B : ℝ) (n : ℕ) : tildeCOdd B n = sqrt (tildeCSqOdd B n) := by rfl
theorem tildeCOdd_pos {B : ℝ} {n : ℕ} (hB : 0 < B) (hn : 3 ≤ n) (hodd : Odd n) : 0 < tildeCOdd B n
    := by
  rw [tildeCOdd_def, sqrt_pos, tildeCSqOdd_def]
  obtain ⟨k, rfl⟩ := hodd; have hk : 1 ≤ k := by omega
  have hu : 0 < scaledWavenumber (2 * k + 1) := scaledWavenumber_pos (by omega)
  refine integral_pos (by linarith) (by unfold tildeXiOdd; fun_prop) (fun _ _ ↦ sq_nonneg _) ⟨B,
    right_mem_Icc.mpr (by linarith) , sq_pos_of_ne_zero ?_⟩
  rw [tildeXiOdd_def, modeWavenumber_mul_self hB.ne', div_self (sinh_ne_zero.mpr hu.ne'), mul_one,
    ← two_mul]
  exact mul_ne_zero two_ne_zero fun hs0 ↦ by
    have htan := (scaledWavenumber_odd_spec hk).2; rw [tan_eq_sin_div_cos, hs0, zero_div] at htan
    linarith [show 0 < tanh (scaledWavenumber (2 * k + 1)) by
      simpa using tanh_lt_tanh_iff.mpr hu]
/-- Normalized bulk Kirchhoff–Lamb normal modes $\Phi_n$. -/
def normalMode (B : ℝ) (n : ℕ) : Plane → ℝ := if n = 0 then 0 else if n = 1 then lowestMode B else
    if Even n then symMode (modeWavenumber B n) (tildeC B n * cosh (scaledWavenumber n))⁻¹ else
    antisymMode (modeWavenumber B n) (tildeCOdd B n * sinh (scaledWavenumber n))⁻¹
theorem normalMode_def (B : ℝ) (n : ℕ) : normalMode B n = if n = 0 then 0 else if n = 1 then
    lowestMode B else if Even n then symMode (modeWavenumber B n) (tildeC B n * cosh
    (scaledWavenumber n))⁻¹ else antisymMode (modeWavenumber B n) (tildeCOdd B n * sinh
    (scaledWavenumber n))⁻¹ := by rfl
/-- Normalized flat-surface eigenfunctions $\xi_n(s) = \Phi_n(s, B)$. -/
def surfaceMode (B : ℝ) (n : ℕ) (s : ℝ) : ℝ := normalMode B n (point2 s B)
theorem surfaceMode_def (B : ℝ) (n : ℕ) (s : ℝ) : surfaceMode B n s = normalMode B n (point2 s B)
    := by rfl
@[simp] theorem normalMode_zero (B : ℝ) : normalMode B 0 = 0 := by simp [normalMode_def]
@[simp] theorem normalMode_one (B : ℝ) : normalMode B 1 = lowestMode B := by simp [normalMode_def]
@[simp] theorem surfaceMode_one (B s : ℝ) : surfaceMode B 1 s = lowestMode B (point2 s B) := by
  simp [surfaceMode_def]
theorem surfaceMode_of_even {B : ℝ} {m : ℕ} (hB : B ≠ 0) (hm : 2 ≤ m) (hev : Even m) (s : ℝ) :
    surfaceMode B m s = (tildeC B m)⁻¹ * tildeXi B m s := by
  simp only [surfaceMode_def, normalMode_def, show m ≠ 0 by omega, show m ≠ 1 by omega, hev,
    ↓reduceIte, symMode_def, tildeXi_def, edgeFun_def, point2_zero_apply, point2_one_apply,
    modeWavenumber_mul_self hB m]; field_simp [(cosh_pos (scaledWavenumber m)).ne']
theorem surfaceMode_of_odd {B : ℝ} {n : ℕ} (hB : B ≠ 0) (hn : 3 ≤ n) (hodd : Odd n) (s : ℝ) :
    surfaceMode B n s = (tildeCOdd B n)⁻¹ * tildeXiOdd B n s := by
  simp only [surfaceMode_def, normalMode_def, show n ≠ 0 by omega, show n ≠ 1 by omega,
    Nat.not_even_iff_odd.mpr hodd, ↓reduceIte, antisymMode_def, tildeXiOdd_def,
    point2_zero_apply, point2_one_apply, modeWavenumber_mul_self hB n]
  field_simp [sinh_ne_zero.mpr (scaledWavenumber_pos (n := n) (by omega)).ne']
theorem contDiff_normalMode {k : WithTop ℕ∞} (B : ℝ) (n : ℕ) : ContDiff ℝ k (normalMode B n) := by
  rw [normalMode_def]
  split_ifs <;> [exact contDiff_const; exact contDiff_lowestMode B; exact contDiff_symMode _ _;
    exact contDiff_antisymMode _ _]
theorem contDiff_surfaceMode {k : WithTop ℕ∞} (B : ℝ) (n : ℕ) : ContDiff ℝ k (surfaceMode B n) :=
    (contDiff_normalMode B n).comp (contDiff_point2 contDiff_id contDiff_const)
theorem harmonicOnNhd_normalMode (B : ℝ) (n : ℕ) : HarmonicOnNhd (normalMode B n) univ := by
  rw [normalMode_def]
  split_ifs <;> [exact harmonicOnNhd_const 0; exact harmonicOnNhd_lowestMode B; exact
    harmonicOnNhd_symMode _ _; exact harmonicOnNhd_antisymMode _ _]
theorem isWedgePotential_normalMode (B : ℝ) (n : ℕ) : IsWedgePotential (normalMode B n) := by
  rw [normalMode_def]
  split_ifs <;> [exact isWedgePotential_const 0; exact isWedgePotential_lowestMode B; exact
    isWedgePotential_symMode _ _; exact isWedgePotential_antisymMode _ _]
theorem normalMode_neg_x_of_even (B : ℝ) {n : ℕ} (hev : Even n) (x y : ℝ) : normalMode B n (point2
    (-x) y) = normalMode B n (point2 x y) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · simp [normalMode_def, hn0, show n ≠ 1 from fun h ↦ Nat.not_even_one (h ▸ hev), hev,
      symMode_neg_x]
theorem normalMode_neg_x_of_odd (B : ℝ) {n : ℕ} (hodd : Odd n) (x y : ℝ) : normalMode B n (point2
    (-x) y) = -normalMode B n (point2 x y) := by
  have hn0 : n ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero hodd).elim
  rcases eq_or_ne n 1 with rfl | hn1
  · simp [lowestMode_neg_x]
  · simp [normalMode_def, hn0, hn1, Nat.not_even_iff_odd.mpr hodd, antisymMode_neg_x]
theorem surfaceMode_neg_of_even (B : ℝ) {n : ℕ} (hev : Even n) (s : ℝ) : surfaceMode B n (-s) =
    surfaceMode B n s := normalMode_neg_x_of_even B hev s B
theorem surfaceMode_neg_of_odd (B : ℝ) {n : ℕ} (hodd : Odd n) (s : ℝ) : surfaceMode B n (-s) =
    -surfaceMode B n s := normalMode_neg_x_of_odd B hodd s B
theorem partialY_normalMode_restSurface {B g : ℝ} (hB : 0 < B) (hg : 0 < g) (n : ℕ) (s : ℝ) :
    partialY (normalMode B n) (point2 s B) = g⁻¹ * dispersionFreqSq B g n * surfaceMode B n s := by
  suffices h : dispersionFreqSq B g n * surfaceMode B n s =
      g * partialY (normalMode B n) (point2 s B) by field_simp [hg.ne'] at h ⊢; linarith
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [dispersionFreqSq_zero, normalMode_zero, zero_mul]
    change 0 = g * partialY (fun _ ↦ 0) (point2 s B)
    rw [partialY_const, mul_zero]
  rcases eq_or_ne n 1 with rfl | hn1
  · simp only [dispersionFreqSq_one, surfaceMode_one, normalMode_one, lowestMode_def,
      partialY_lowestMode, point2_zero_apply, point2_one_apply]; field_simp [hB.ne']
  have hn2 : 2 ≤ n := by omega
  have hαB : modeWavenumber B n * B = scaledWavenumber n := modeWavenumber_mul_self hB.ne' n
  have hcos : cos (modeWavenumber B n * B) ≠ 0 := hαB ▸ cos_scaledWavenumber_ne_zero hn2
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨k, rfl⟩
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    rw [show j + 1 + (j + 1) = 2 * j + 2 by omega] at hn0 hn1 hαB hcos ⊢
    have hev : Even (2 * j + 2) := ⟨j + 1, by omega⟩
    simp only [surfaceMode_def, normalMode_def, dispersionFreqSq_def, hn0, hn1, hev, ↓reduceIte, ←
      hαB]
    exact symMode_surface_eigen_all hcos (by rw [hαB]; linarith [(scaledWavenumber_even_spec j).2])
      s
  · simp only [surfaceMode_def, normalMode_def, dispersionFreqSq_def, hn0, hn1,
      show ¬ Even (2 * k + 1) by simp, ↓reduceIte, ← hαB]
    exact antisymMode_surface_eigen_all (hαB ▸ (scaledWavenumber_pos hn2).ne') (hαB ▸
      (scaledWavenumber_odd_spec (by omega : 1 ≤ k) ).2) s
theorem isNormalModeEigenpair_normalMode {B g : ℝ} (hB : 0 < B) (hg : 0 < g) (n : ℕ) :
    IsNormalModeEigenpair B g (normalMode B n) (dispersionFreqSq B g n) :=
    (isNormalModeEigenpair_def _ _ _ _).mpr ⟨isWedgePotential_normalMode B n, fun s _ ↦ by
    rw [partialY_normalMode_restSurface hB hg n s, surfaceMode_def]; field_simp [hg.ne']⟩
theorem partialX_normalMode_restSurface (B : ℝ) (n : ℕ) (s : ℝ) : partialX (normalMode B n) (point2
    s B) = deriv (surfaceMode B n) s := (deriv_slice_x ((contDiff_normalMode (k := 1) B
    n).differentiable one_ne_zero _)).symm
theorem partialXX_normalMode_restSurface (B : ℝ) (n : ℕ) (s : ℝ) : partialXX (normalMode B n)
    (point2 s B) = deriv (deriv (surfaceMode B n)) s := by
  have hdx := (contDiff_partialX (n := 1) (contDiff_normalMode (k := 2) B n)).differentiable
    one_ne_zero
  rw [funext fun τ ↦ (partialX_normalMode_restSurface B n τ).symm, deriv_slice_x (hdx _),
    partialXX_def]
theorem partialXY_normalMode_restSurface {B g : ℝ} (hB : 0 < B) (hg : 0 < g) (n : ℕ) (s : ℝ) :
    partialXY (normalMode B n) (point2 s B) = g⁻¹ * dispersionFreqSq B g n * deriv (surfaceMode B
    n) s := by
  have hdy := (contDiff_partialY (n := 1) (contDiff_normalMode (k := 2) B n)).differentiable
    one_ne_zero
  rw [partialXY_def, ← deriv_slice_x (hdy _), funext (partialY_normalMode_restSurface hB hg n),
    deriv_const_mul_field]
theorem partialYX_normalMode_restSurface {B g : ℝ} (hB : 0 < B) (hg : 0 < g) (n : ℕ) (s : ℝ) :
    partialYX (normalMode B n) (point2 s B) = g⁻¹ * dispersionFreqSq B g n * deriv (surfaceMode B
    n) s := by
  rw [← partialXY_eq_partialYX (contDiff_normalMode (k := 2) B n).contDiffAt,
    partialXY_normalMode_restSurface hB hg n s]
theorem partialYY_normalMode_restSurface (B : ℝ) (n : ℕ) (s : ℝ) : partialYY (normalMode B n)
    (point2 s B) = -deriv (deriv (surfaceMode B n)) s := by
  linarith [partialXX_add_partialYY_eq_zero_of_harmonicAt (harmonicOnNhd_normalMode B n (point2 s
    B) (mem_univ _)), partialXX_normalMode_restSurface B n s]
theorem deriv_surfaceMode_right_wall {B g : ℝ} (hB : 0 < B) (hg : 0 < g) (n : ℕ) : deriv
    (surfaceMode B n) B = g⁻¹ * dispersionFreqSq B g n * surfaceMode B n B := by
  rw [← partialX_normalMode_restSurface, (isWedgePotential_normalMode B
    n).wallNeumann.partialX_eq_partialY hB, partialY_normalMode_restSurface hB hg n B]
theorem neg_deriv_surfaceMode_left_wall {B g : ℝ} (hB : 0 < B) (hg : 0 < g) (n : ℕ) : -deriv
    (surfaceMode B n) (-B) = g⁻¹ * dispersionFreqSq B g n * surfaceMode B n (-B) := by
  rw [← partialX_normalMode_restSurface, (isWedgePotential_normalMode B
    n).wallNeumann.partialX_neg_eq_neg_partialY hB, neg_neg, partialY_normalMode_restSurface hB hg
    n (-B)]
theorem integral_surfaceMode_eq_zero {B : ℝ} {n : ℕ} (hB : 0 < B) (hn : 1 ≤ n) : (∫ s in (-B)..B,
    surfaceMode B n s) = 0 := by
  have hflux := integral_partialY_restSurface_eq_zero hB.le (isWedgePotential_normalMode B n)
  rw [show (fun s ↦ partialY (normalMode B n) (point2 s B)) = fun s ↦ dispersionFreqSq B 1 n *
    surfaceMode B n s from
      funext fun s ↦ by simpa using partialY_normalMode_restSurface hB zero_lt_one n s,
    intervalIntegral.integral_const_mul] at hflux
  exact (mul_eq_zero.mp hflux).resolve_left (dispersionFreqSq_pos hB zero_lt_one hn).ne'
theorem integral_surfaceMode_mul_self {B : ℝ} {n : ℕ} (hB : 0 < B) (hn : 1 ≤ n) : (∫ s in (-B)..B,
    surfaceMode B n s * surfaceMode B n s) = 1 := by
  rw [show (fun s ↦ surfaceMode B n s * surfaceMode B n s) = fun s ↦ surfaceMode B n s ^ 2 from
    funext fun _ ↦ (sq _).symm]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simpa [surfaceMode_one] using integral_sq_lowestMode_surface hB
  · rcases Nat.even_or_odd n with hev | hodd
    · have hcpos := tildeCSq_pos hB hn2
      rw [show (fun s ↦ surfaceMode B n s ^ 2) = fun s ↦ (tildeCSq B n)⁻¹ * tildeXi B n s ^ 2 from
        funext fun s ↦ by rw [surfaceMode_of_even hB.ne' hn2 hev s, mul_pow, inv_pow, tildeC_def,
          sq_sqrt hcpos.le],
        intervalIntegral.integral_const_mul, ← tildeCSq_def, inv_mul_cancel₀ hcpos.ne']
    · obtain ⟨k, hnk⟩ := hodd; have hn3 : 3 ≤ n := by omega
      have hodd' : Odd n := ⟨k, hnk⟩
      have hcpos : 0 < tildeCSqOdd B n := sqrt_pos.mp (tildeCOdd_def B n ▸ tildeCOdd_pos hB hn3
        hodd')
      rw [show (fun s ↦ surfaceMode B n s ^ 2) = fun s ↦ (tildeCSqOdd B n)⁻¹ * tildeXiOdd B n s ^ 2
        from funext fun s ↦ by
          rw [surfaceMode_of_odd hB.ne' hn3 hodd' s, mul_pow, inv_pow, tildeCOdd_def, sq_sqrt
            hcpos.le],
        intervalIntegral.integral_const_mul, ← tildeCSqOdd_def, inv_mul_cancel₀ hcpos.ne']
theorem integral_surfaceMode_mul_eq_zero_of_ne {B : ℝ} {m n : ℕ} (hB : 0 < B) (hm : 1 ≤ m) (hn : 1
    ≤ n) (hmn : m ≠ n) : (∫ s in (-B)..B, surfaceMode B m s * surfaceMode B n s) = 0 := by
  have hg := green_second_identity_restTriangle hB.le (isWedgePotential_normalMode B m)
    (isWedgePotential_normalMode B n)
  rw [show (fun s ↦ normalMode B m (point2 s B) * partialY (normalMode B n) (point2 s B)) = fun s ↦
    dispersionFreqSq B 1 n * (surfaceMode B m s * surfaceMode B n s) from funext fun s ↦
        by rw [partialY_normalMode_restSurface hB zero_lt_one n s, ← surfaceMode_def]; ring,
    show (fun s ↦ partialY (normalMode B m) (point2 s B) * normalMode B n (point2 s B)) = fun s ↦
      dispersionFreqSq B 1 m * (surfaceMode B m s * surfaceMode B n s) from funext fun s ↦
        by rw [partialY_normalMode_restSurface hB zero_lt_one m s, ← surfaceMode_def]; ring,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hg
  have hmono := dispersionFreqSq_strictMonoOn hB zero_lt_one
  exact (mul_eq_zero.mp (show (dispersionFreqSq B 1 n - dispersionFreqSq B 1 m) *
    (∫ s in (-B)..B, surfaceMode B m s * surfaceMode B n s) = 0 by linarith)).resolve_left
    (sub_ne_zero.mpr fun h ↦ hmn (hmono.injOn hm hn h.symm))
/-- Canonical flat-surface Hilbert space $X = L^2([-B, B]; \mathbb{R})$. -/
abbrev FlatSurfaceL2 (B : ℝ) : Type := MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Icc
    (-B) B))
private lemma memLp_surfaceMode (B : ℝ) (n : ℕ) : MemLp (surfaceMode B n) 2 (volume.restrict (Icc
    (-B) B)) := by
  have hc : Continuous (surfaceMode B n) := (contDiff_surfaceMode (k := 0) B n).continuous
  exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr (hc.pow
    2).continuousOn.integrableOn_Icc
/-- Embedding of the $n$-th normalized surface eigenfunction $\xi_n$ into `FlatSurfaceL2 B`. -/
def surfaceModeLp (B : ℝ) (n : ℕ) : FlatSurfaceL2 B := (memLp_surfaceMode B n).toLp (surfaceMode B
    n)
theorem inner_surfaceModeLp_eq_intervalIntegral {B : ℝ} (hB : 0 ≤ B) (m n : ℕ) : ⟪surfaceModeLp B
    m, surfaceModeLp B n⟫_ℝ = ∫ s in (-B)..B, surfaceMode B m s * surfaceMode B n s := by
  rw [MeasureTheory.L2.inner_def, integral_congr_ae ?_, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith) ]
  filter_upwards [(memLp_surfaceMode B m).coeFn_toLp, (memLp_surfaceMode B n).coeFn_toLp] with s hm
    hn
  change (memLp_surfaceMode B n).toLp (surfaceMode B n) s * (memLp_surfaceMode B m).toLp
    (surfaceMode B m) s = _
  rw [hm, hn, mul_comm]
/-- $L^2([-B, B])$ orthonormality of the normalized surface eigenfunctions $\xi_n$ ($n \ge 1$).
-/
theorem orthonormal_surfaceModeLp {B : ℝ} (hB : 0 < B) : Orthonormal ℝ (fun n : {k : ℕ // 1 ≤ k} ↦
    surfaceModeLp B n.1) := by
  rw [orthonormal_iff_ite]; intro i j
  rw [inner_surfaceModeLp_eq_intervalIntegral hB.le i.1 j.1]; split_ifs with hij
  · subst hij; exact integral_surfaceMode_mul_self hB i.2
  · exact integral_surfaceMode_mul_eq_zero_of_ne hB i.2 j.2 fun h ↦ hij (Subtype.ext h)

/-! ### Triple overlap integrals, interaction tensors, and finite-mode spectral ODEs -/
/-- Triple surface overlap integral $I_{n_1, n_2, m}$. -/
def tripleIntegral0 (B : ℝ) (n₁ n₂ m : ℕ) : ℝ := ∫ s in (-B)..B, surfaceMode B n₁ s * surfaceMode B
    n₂ s * surfaceMode B m s
theorem tripleIntegral0_def (B : ℝ) (n₁ n₂ m : ℕ) : tripleIntegral0 B n₁ n₂ m = ∫ s in (-B)..B,
    surfaceMode B n₁ s * surfaceMode B n₂ s * surfaceMode B m s := by rfl
theorem tripleIntegral0_comm (B : ℝ) (n₁ n₂ m : ℕ) : tripleIntegral0 B n₂ n₁ m = tripleIntegral0 B
    n₁ n₂ m := by
  simp only [tripleIntegral0_def]; congr 1; funext s; ring
/-- First-derivative triple overlap integral $I_{n_1', n_2', m}$. -/
def tripleIntegralDeriv (B : ℝ) (n₁ n₂ m : ℕ) : ℝ := ∫ s in (-B)..B, deriv (surfaceMode B n₁) s *
    deriv (surfaceMode B n₂) s * surfaceMode B m s
theorem tripleIntegralDeriv_def (B : ℝ) (n₁ n₂ m : ℕ) : tripleIntegralDeriv B n₁ n₂ m = ∫ s in
    (-B)..B, deriv (surfaceMode B n₁) s * deriv (surfaceMode B n₂) s * surfaceMode B m s := by rfl
theorem tripleIntegralDeriv_comm (B : ℝ) (n₁ n₂ m : ℕ) : tripleIntegralDeriv B n₂ n₁ m =
    tripleIntegralDeriv B n₁ n₂ m := by
  simp only [tripleIntegralDeriv_def]; congr 1; funext s; ring
/-- Second-derivative triple overlap integral $I_{n_1'', n_2, m}$. -/
def tripleIntegralSecondDeriv (B : ℝ) (n₁ n₂ m : ℕ) : ℝ := ∫ s in (-B)..B, deriv (deriv
    (surfaceMode B n₁)) s * surfaceMode B n₂ s * surfaceMode B m s
theorem tripleIntegralSecondDeriv_def (B : ℝ) (n₁ n₂ m : ℕ) : tripleIntegralSecondDeriv B n₁ n₂ m =
    ∫ s in (-B)..B, deriv (deriv (surfaceMode B n₁)) s * surfaceMode B n₂ s * surfaceMode B m s :=
    by rfl
/-- Cubic interaction tensor $\mathcal{A}(n_1, n_2, m)$. -/
def interactionA (B g : ℝ) (n₁ n₂ m : ℕ) : ℝ := dispersionFreqSq B g n₁ * tripleIntegralDeriv B n₁
    n₂ m - dispersionFreqSq B g n₂ * tripleIntegralSecondDeriv B n₁ n₂ m
theorem interactionA_def (B g : ℝ) (n₁ n₂ m : ℕ) : interactionA B g n₁ n₂ m = dispersionFreqSq B g
    n₁ * tripleIntegralDeriv B n₁ n₂ m - dispersionFreqSq B g n₂ * tripleIntegralSecondDeriv B n₁
    n₂ m := by rfl
/-- Cubic interaction tensor $\mathcal{B}(n_1, n_2, m)$. -/
def interactionB (B g : ℝ) (n₁ n₂ m : ℕ) : ℝ := tripleIntegralDeriv B n₁ n₂ m + g⁻¹ ^ 2 *
    dispersionFreqSq B g n₁ * dispersionFreqSq B g n₂ * tripleIntegral0 B n₁ n₂ m
theorem interactionB_def (B g : ℝ) (n₁ n₂ m : ℕ) : interactionB B g n₁ n₂ m = tripleIntegralDeriv B
    n₁ n₂ m + g⁻¹ ^ 2 * dispersionFreqSq B g n₁ * dispersionFreqSq B g n₂ * tripleIntegral0 B n₁ n₂
    m := by rfl
theorem interactionB_comm (B g : ℝ) (n₁ n₂ m : ℕ) : interactionB B g n₂ n₁ m = interactionB B g n₁
    n₂ m := by
  rw [interactionB_def, interactionB_def, tripleIntegralDeriv_comm, tripleIntegral0_comm]; ring
/-- Finite-mode truncated right-hand side for $\dot b_m$. -/
def spectralRhsB (B g ε : ℝ) (S : Finset ℕ) (b a : ℕ → ℝ) (m : ℕ) : ℝ := a m + ε *
    (dispersionFreqSq B g m)⁻¹ * ∑ n₁ ∈ S, ∑ n₂ ∈ S, interactionA B g n₁ n₂ m * a n₁ * b n₂
theorem spectralRhsB_def (B g ε : ℝ) (S : Finset ℕ) (b a : ℕ → ℝ) (m : ℕ) : spectralRhsB B g ε S b
    a m = a m + ε * (dispersionFreqSq B g m)⁻¹ * ∑ n₁ ∈ S, ∑ n₂ ∈ S, interactionA B g n₁ n₂ m * a
    n₁ * b n₂ := by rfl
/-- Finite-mode truncated right-hand side for $\dot a_m$. -/
def spectralRhsA (B g ε : ℝ) (S : Finset ℕ) (b a : ℕ → ℝ) (m : ℕ) : ℝ := -dispersionFreqSq B g m *
    b m + ε * (∑ n₁ ∈ S, ∑ n₂ ∈ S, interactionA B g n₁ n₂ m * b n₁ * b n₂) - (ε / 2) * ∑ n₁ ∈ S, ∑
    n₂ ∈ S, interactionB B g n₁ n₂ m * a n₁ * a n₂
theorem spectralRhsA_def (B g ε : ℝ) (S : Finset ℕ) (b a : ℕ → ℝ) (m : ℕ) : spectralRhsA B g ε S b
    a m = -dispersionFreqSq B g m * b m + ε * (∑ n₁ ∈ S, ∑ n₂ ∈ S, interactionA B g n₁ n₂ m * b n₁
    * b n₂) - (ε / 2) * ∑ n₁ ∈ S, ∑ n₂ ∈ S, interactionB B g n₁ n₂ m * a n₁ * a n₂ := by rfl


end Papers.arxiv_2205_01585
