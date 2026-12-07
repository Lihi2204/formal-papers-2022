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

public import Papers.arxiv_2205_01585.Defs
public import Papers.arxiv_2205_01585.DispersionModes
public import Papers.arxiv_2205_01585.SurfaceBasis

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Symmetric Mode Normalization, Derivatives, Asymptotics, and Rest-Depth Scaling

Simplified normalization constants, boundary values, asymptotic $O(1)$ behavior, first and second
flat-surface derivatives, and exact rest-depth $B$-scaling laws for symmetric Kirchhoff–Lamb normal
modes for Panayotaros and Vargas-Magaña, *Water wave problem with inclined walls*
(`arXiv:2205.01585v2`), §3.1, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_01585.tanh_scaledWavenumber_even`,
  `Papers.arxiv_2205_01585.abs_cos_scaledWavenumber_even`,
  `Papers.arxiv_2205_01585.tildeCSq_eq_two_mul_mul_cos_sq`,
  `Papers.arxiv_2205_01585.tildeC_eq_sqrt_two_mul_abs_cos`,
  `Papers.arxiv_2205_01585.tendsto_tildeCSq_even_atTop`: simplified normalization identities and
  large-mode asymptotic limit $\tilde c_{2j+2}^2 \to B$.
- `Papers.arxiv_2205_01585.surfaceMode_even_at_boundary`,
  `Papers.arxiv_2205_01585.surfaceMode_two_at_B`,
  `Papers.arxiv_2205_01585.surfaceMode_four_at_B`,
  `Papers.arxiv_2205_01585.normalMode_of_even_eq_symMode`: boundary evaluations at $s = \pm B$
  and bulk normalization constant identification.
- `Papers.arxiv_2205_01585.hasDerivAt_surfaceMode_even`,
  `Papers.arxiv_2205_01585.deriv_surfaceMode_even`,
  `Papers.arxiv_2205_01585.hasDerivAt_deriv_surfaceMode_even`,
  `Papers.arxiv_2205_01585.deriv_deriv_surfaceMode_even`,
  `Papers.arxiv_2205_01585.cont_deriv_surfaceMode_even`,
  `Papers.arxiv_2205_01585.cont_deriv2_surfaceMode_even`: explicit derivatives and continuity on
  the flat rest surface.
- `Papers.arxiv_2205_01585.modeWavenumber_eq_inv_mul`,
  `Papers.arxiv_2205_01585.dispersionFreqSq_scaling`,
  `Papers.arxiv_2205_01585.tildeC_scaling`,
  `Papers.arxiv_2205_01585.surfaceMode_even_scaling`,
  `Papers.arxiv_2205_01585.deriv_surfaceMode_even_scaling`,
  `Papers.arxiv_2205_01585.deriv_deriv_surfaceMode_even_scaling`,
  `Papers.arxiv_2205_01585.tripleIntegralDeriv_even_scaling`,
  `Papers.arxiv_2205_01585.tripleIntegralSecondDeriv_even_scaling`,
  `Papers.arxiv_2205_01585.interactionA_even_scaling`: exact rest-depth $B$-scaling laws for
  symmetric modes, triple integrals, and $\mathcal{A}$.

## Source correspondence

- `Beach-Model-1-May19-2022-Text.tex`, §3.1 (, ,
  , lines 1396--1507 and lines 1645--1665).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_01585

open Filter MeasureTheory Set
open scoped Real Topology
open Real hiding pi

private lemma hd_cos (a s : ℝ) : HasDerivAt (fun τ ↦ cos (a * τ)) (-a * sin (a * s)) s := by
  simpa [Function.comp_def, mul_comm] using
    (hasDerivAt_cos (a * s)).comp s (by simpa using (hasDerivAt_id' s).const_mul a)

private lemma hd_sin (a s : ℝ) : HasDerivAt (fun τ ↦ sin (a * τ)) (a * cos (a * s)) s := by
  simpa [Function.comp_def, mul_comm] using
    (hasDerivAt_sin (a * s)).comp s (by simpa using (hasDerivAt_id' s).const_mul a)

private lemma hd_cosh (a s : ℝ) : HasDerivAt (fun τ ↦ cosh (a * τ)) (a * sinh (a * s)) s := by
  simpa [Function.comp_def, mul_comm] using
    (hasDerivAt_cosh (a * s)).comp s (by simpa using (hasDerivAt_id' s).const_mul a)

private lemma hd_sinh (a s : ℝ) : HasDerivAt (fun τ ↦ sinh (a * τ)) (a * cosh (a * s)) s := by
  simpa [Function.comp_def, mul_comm] using
    (hasDerivAt_sinh (a * s)).comp s (by simpa using (hasDerivAt_id' s).const_mul a)

private lemma even_ge_two_eq {m : ℕ} (hm : 2 ≤ m) (hev : Even m) : ∃ j : ℕ, m = 2 * j + 2 := by
  obtain ⟨k, rfl⟩ := hev; exact ⟨k - 1, by omega⟩

/-! ### Normalization identities, boundary values, and surface derivatives -/

/-- Hyperbolic tangent relation `tanh u = -(sin u / cos u)` at the even scaled wavenumber root
`u = scaledWavenumber (2 * j + 2)`. -/
theorem tanh_scaledWavenumber_even (j : ℕ) :
    tanh (scaledWavenumber (2 * j + 2)) =
      -(sin (scaledWavenumber (2 * j + 2)) / cos (scaledWavenumber (2 * j + 2))) := by
  have h := (scaledWavenumber_even_spec j).2; rw [tan_eq_sin_div_cos] at h; linarith

/-- Sign identity `|cos u| = (-1) ^ (j + 1) * cos u` at `u = scaledWavenumber (2 * j + 2)`. -/
theorem abs_cos_scaledWavenumber_even (j : ℕ) :
    |cos (scaledWavenumber (2 * j + 2))| =
      (-1 : ℝ) ^ (j + 1) * cos (scaledWavenumber (2 * j + 2)) := by
  set u := scaledWavenumber (2 * j + 2)
  have hu := (scaledWavenumber_even_spec j).1
  set θ := u - (j : ℝ) * π
  have hcos_θ : cos θ < 0 := by
    have hpos := cos_pos_of_mem_Ioo (x := π - θ)
      ⟨by change -(π / 2) < π - (scaledWavenumber (2 * j + 2) - ↑j * π)
          linarith [hu.2, pi_pos],
       by change π - (scaledWavenumber (2 * j + 2) - ↑j * π) < π / 2
          linarith [hu.1]⟩
    rw [cos_pi_sub] at hpos; linarith
  have hcos_u : cos u = (-1 : ℝ) ^ j * cos θ := by
    rw [show u = θ + j * π by dsimp [θ]; ring, cos_add_nat_mul_pi]
  have hprod_pos : 0 < (-1 : ℝ) ^ (j + 1) * cos u := by
    rw [hcos_u]
    have hpow : (-1 : ℝ) ^ (j + 1) * (-1 : ℝ) ^ j = -1 := by
      rw [← pow_add, show j + 1 + j = 2 * j + 1 by omega, pow_add, pow_mul]; norm_num
    nlinarith
  rw [← abs_of_pos hprod_pos, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- Exact simplified normalization identity for even modes (`m ≥ 2`, `0 < B`):
`tildeCSq B m = 2 * B * cos (scaledWavenumber m) ^ 2`. -/
theorem tildeCSq_eq_two_mul_mul_cos_sq {B : ℝ} {m : ℕ} (hB : 0 < B) (hm : 2 ≤ m) (hev : Even m) :
    tildeCSq B m = 2 * B * cos (scaledWavenumber m) ^ 2 := by
  obtain ⟨j, rfl⟩ := even_ge_two_eq hm hev
  generalize hu : scaledWavenumber (2 * j + 2) = u
  generalize hα : modeWavenumber B (2 * j + 2) = α
  have hα_ne : α ≠ 0 := by
    rw [← hα, modeWavenumber_def]; exact (div_pos (scaledWavenumber_pos hm) hB).ne'
  have hcos : cos u ≠ 0 := hu ▸ cos_scaledWavenumber_ne_zero hm
  have hch : cosh u ≠ 0 := (cosh_pos u).ne'
  have htanh : tanh u = -(sin u / cos u) := hu ▸ tanh_scaledWavenumber_even j
  have hsinh : sinh u = -(sin u / cos u) * cosh u := by
    rw [← htanh, tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ hch]
  have hch_id : cosh u ^ 2 * (2 * cos u ^ 2 - 1) = cos u ^ 2 := by
    have h1 := cosh_sq_sub_sinh_sq u; have h2 := sin_sq_add_cos_sq u; rw [hsinh] at h1
    have h3 : cosh u ^ 2 * cos u ^ 2 - sin u ^ 2 * cosh u ^ 2 = cos u ^ 2 := by
      field_simp [hcos] at h1 ⊢; linarith
    nlinarith
  have hstep : tildeCSq B (2 * j + 2) = B + B * cos u ^ 2 / cosh u ^ 2 := by
    rw [tildeCSq_eq_closedForm hB hm, hu, hα, sin_two_mul, sinh_two_mul, hsinh, htanh]
    field_simp [hα_ne, hcos, hch]; ring
  rw [hstep]; field_simp [hch]; linear_combination -hch_id

/-- Simplified expression `tildeC B m = sqrt (2 * B) * |cos (scaledWavenumber m)|` for even modes
`m ≥ 2` and `0 < B`. -/
theorem tildeC_eq_sqrt_two_mul_abs_cos {B : ℝ} {m : ℕ} (hB : 0 < B) (hm : 2 ≤ m) (hev : Even m) :
    tildeC B m = sqrt (2 * B) * |cos (scaledWavenumber m)| := by
  rw [tildeC_def, tildeCSq_eq_two_mul_mul_cos_sq hB hm hev, sqrt_mul (by positivity),
    sqrt_sq_eq_abs]

/-- Exact boundary values of normalized even surface modes at `s = ±B`:
`surfaceMode B (2 * j + 2) (±B) = (-1) ^ (j + 1) * sqrt (2 / B)`. -/
theorem surfaceMode_even_at_boundary {B : ℝ} (hB : 0 < B) (j : ℕ) :
    surfaceMode B (2 * j + 2) B = (-1 : ℝ) ^ (j + 1) * sqrt (2 / B) ∧
      surfaceMode B (2 * j + 2) (-B) = (-1 : ℝ) ^ (j + 1) * sqrt (2 / B) := by
  have hm : 2 ≤ 2 * j + 2 := by omega
  have hev : Even (2 * j + 2) := ⟨j + 1, by omega⟩
  have hcos : cos (scaledWavenumber (2 * j + 2)) ≠ 0 := cos_scaledWavenumber_ne_zero hm
  have hsq : ((-1 : ℝ) ^ (j + 1)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h2div : 2 / sqrt (2 * B) = sqrt (2 / B) := by
    rw [sqrt_mul zero_le_two, sqrt_div zero_le_two]
    have h2 : sqrt 2 * sqrt 2 = 2 := mul_self_sqrt zero_le_two
    field_simp [(sqrt_pos.mpr zero_lt_two).ne', (sqrt_pos.mpr hB).ne']; linarith
  have hval : surfaceMode B (2 * j + 2) B = (-1 : ℝ) ^ (j + 1) * sqrt (2 / B) := by
    rw [surfaceMode_of_even hB.ne' hm hev B, tildeXi_def, edgeFun_def,
      modeWavenumber_mul_self hB.ne' (2 * j + 2), div_self (cosh_pos _).ne', mul_one, ← two_mul,
      tildeC_eq_sqrt_two_mul_abs_cos hB hm hev, abs_cos_scaledWavenumber_even j, ← h2div]
    field_simp [(sqrt_pos.mpr (by positivity : 0 < 2 * B)).ne',
      pow_ne_zero (j + 1) (by norm_num : (-1 : ℝ) ≠ 0), hcos]
    rw [hsq]
  exact ⟨hval, by rw [surfaceMode_neg_of_even B hev B, hval]⟩

/-- Boundary evaluation of the second normalized surface mode at `s = ±B`:
`surfaceMode B 2 (±B) = -sqrt (2 / B)`. -/
theorem surfaceMode_two_at_B {B : ℝ} (hB : 0 < B) :
    surfaceMode B 2 B = -sqrt (2 / B) ∧ surfaceMode B 2 (-B) = -sqrt (2 / B) := by
  simpa using surfaceMode_even_at_boundary hB 0

/-- Boundary evaluation of the fourth normalized surface mode at `s = ±B`:
`surfaceMode B 4 (±B) = sqrt (2 / B)`. -/
theorem surfaceMode_four_at_B {B : ℝ} (hB : 0 < B) :
    surfaceMode B 4 B = sqrt (2 / B) ∧ surfaceMode B 4 (-B) = sqrt (2 / B) := by
  simpa using surfaceMode_even_at_boundary hB 1

/-- Large-mode asymptotic limit of the squared symmetric normalization factor:
`tildeCSq B (2 * j + 2) → B` as `j → ∞`. -/
theorem tendsto_tildeCSq_even_atTop {B : ℝ} (hB : 0 < B) :
    Tendsto (fun j : ℕ ↦ tildeCSq B (2 * j + 2)) atTop (𝓝 B) := by
  have hcos_lim : Tendsto (fun j : ℕ ↦
      2 * B * cos ((scaledWavenumber (2 * j + 2) - (j * π + 3 * π / 4)) + 3 * π / 4) ^ 2)
      atTop (𝓝 (2 * B * cos (0 + 3 * π / 4) ^ 2)) :=
    tendsto_const_nhds.mul
      (((continuous_cos.comp (continuous_id.add continuous_const)).pow 2).continuousAt.tendsto.comp
        tendsto_scaledWavenumber_even_sub)
  have hval : 2 * B * cos (0 + 3 * π / 4) ^ 2 = B := by
    rw [zero_add, show 3 * π / 4 = π - π / 4 by ring, cos_pi_sub, neg_sq, cos_pi_div_four,
      div_pow, sq_sqrt zero_le_two]; ring
  rw [hval] at hcos_lim
  refine hcos_lim.congr fun j ↦ ?_
  rw [tildeCSq_eq_two_mul_mul_cos_sq hB (by omega) ⟨j + 1, by omega⟩]
  have hcos_shift : cos (scaledWavenumber (2 * j + 2)) =
      (-1 : ℝ) ^ j * cos ((scaledWavenumber (2 * j + 2) - (j * π + 3 * π / 4)) + 3 * π / 4) := by
    conv_lhs =>
      rw [show scaledWavenumber (2 * j + 2) =
        ((scaledWavenumber (2 * j + 2) - (j * π + 3 * π / 4)) + 3 * π / 4) + j * π by ring,
        cos_add_nat_mul_pi]
  have hsq1 : ((-1 : ℝ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [hcos_shift, mul_pow, hsq1, one_mul]

/-- Explicit `HasDerivAt` formula for normalized even surface modes `ξ_m(s)` (`m ≥ 2`). -/
theorem hasDerivAt_surfaceMode_even {B : ℝ} {m : ℕ} (hB : B ≠ 0) (hm : 2 ≤ m) (hev : Even m)
    (s : ℝ) :
    HasDerivAt (surfaceMode B m)
      ((tildeC B m)⁻¹ * modeWavenumber B m *
        (cos (scaledWavenumber m) * (sinh (modeWavenumber B m * s) / cosh (scaledWavenumber m)) -
          sin (modeWavenumber B m * s))) s := by
  have hd := (((hd_cosh (modeWavenumber B m) s).div_const (cosh (scaledWavenumber m))).const_mul
    (cos (scaledWavenumber m)) |>.add (hd_cos (modeWavenumber B m) s)).const_mul (tildeC B m)⁻¹
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_)).congr_deriv (by ring)
  rw [surfaceMode_of_even hB hm hev τ, tildeXi_def, edgeFun_def]; rfl

/-- Explicit first derivative formula for normalized even surface modes `ξ'_m(s)` (`m ≥ 2`). -/
theorem deriv_surfaceMode_even {B : ℝ} {m : ℕ} (hB : B ≠ 0) (hm : 2 ≤ m) (hev : Even m) (s : ℝ) :
    deriv (surfaceMode B m) s =
      (tildeC B m)⁻¹ * modeWavenumber B m *
        (cos (scaledWavenumber m) * (sinh (modeWavenumber B m * s) / cosh (scaledWavenumber m)) -
          sin (modeWavenumber B m * s)) :=
  (hasDerivAt_surfaceMode_even hB hm hev s).deriv

/-- Explicit `HasDerivAt` formula for `ξ'_m(s)` (`m ≥ 2`, even). -/
theorem hasDerivAt_deriv_surfaceMode_even {B : ℝ} {m : ℕ} (hB : B ≠ 0) (hm : 2 ≤ m) (hev : Even m)
    (s : ℝ) :
    HasDerivAt (deriv (surfaceMode B m))
      ((tildeC B m)⁻¹ * modeWavenumber B m ^ 2 *
        (cos (scaledWavenumber m) * edgeFun B m s - cos (modeWavenumber B m * s))) s := by
  have hd := (((hd_sinh (modeWavenumber B m) s).div_const (cosh (scaledWavenumber m))).const_mul
    (cos (scaledWavenumber m)) |>.sub (hd_sin (modeWavenumber B m) s)).const_mul
    ((tildeC B m)⁻¹ * modeWavenumber B m)
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
  · rw [deriv_surfaceMode_even hB hm hev τ]; rfl
  · rw [edgeFun_def]; ring

/-- Explicit second derivative formula for normalized even surface modes `ξ''_m(s)` (`m ≥ 2`). -/
theorem deriv_deriv_surfaceMode_even {B : ℝ} {m : ℕ} (hB : B ≠ 0) (hm : 2 ≤ m) (hev : Even m)
    (s : ℝ) :
    deriv (deriv (surfaceMode B m)) s =
      (tildeC B m)⁻¹ * modeWavenumber B m ^ 2 *
        (cos (scaledWavenumber m) * edgeFun B m s - cos (modeWavenumber B m * s)) :=
  (hasDerivAt_deriv_surfaceMode_even hB hm hev s).deriv

/-- Continuity of the first derivative of any normalized even surface mode (`m ≥ 2`). -/
theorem cont_deriv_surfaceMode_even {B : ℝ} {m : ℕ} (hB : B ≠ 0) (hm : 2 ≤ m)
    (hev : Even m) : Continuous (deriv (surfaceMode B m)) := by
  rw [show deriv (surfaceMode B m) = fun s ↦ (tildeC B m)⁻¹ * modeWavenumber B m *
      (cos (scaledWavenumber m) * (sinh (modeWavenumber B m * s) / cosh (scaledWavenumber m)) -
        sin (modeWavenumber B m * s)) from funext (deriv_surfaceMode_even hB hm hev)]
  fun_prop

/-- Continuity of the second derivative of any normalized even surface mode (`m ≥ 2`). -/
theorem cont_deriv2_surfaceMode_even {B : ℝ} {m : ℕ} (hB : B ≠ 0) (hm : 2 ≤ m)
    (hev : Even m) : Continuous (deriv (deriv (surfaceMode B m))) := by
  rw [show deriv (deriv (surfaceMode B m)) = fun s ↦ (tildeC B m)⁻¹ * modeWavenumber B m ^ 2 *
      (cos (scaledWavenumber m) * edgeFun B m s - cos (modeWavenumber B m * s)) from
    funext (deriv_deriv_surfaceMode_even hB hm hev)]
  simp_rw [edgeFun_def]; fun_prop

/-- Normalization constant identification `C_S(m) = (tildeC B m * cosh (scaledWavenumber m))⁻¹`
for even normal modes `Φ_m` (`m ≥ 2`). -/
theorem normalMode_of_even_eq_symMode (B : ℝ) {m : ℕ} (hm : 2 ≤ m) (hev : Even m) :
    normalMode B m = symMode (modeWavenumber B m) (tildeC B m * cosh (scaledWavenumber m))⁻¹ := by
  simp [normalMode_def, show m ≠ 0 by omega, show m ≠ 1 by omega, hev]

/-! ### Exact rest-depth $B$-scaling laws -/

/-- Scaling of wavenumber: `modeWavenumber B m = B⁻¹ * modeWavenumber 1 m`. -/
theorem modeWavenumber_eq_inv_mul (B : ℝ) (m : ℕ) :
    modeWavenumber B m = B⁻¹ * modeWavenumber 1 m := by
  rw [modeWavenumber_def, modeWavenumber_def, div_one, div_eq_inv_mul]

/-- Scaling of `dispersionFreqSq`: `ω_{B,g,n}^2 = (g / B) * ω_{1,1,n}^2`. -/
theorem dispersionFreqSq_scaling (B g : ℝ) (n : ℕ) :
    dispersionFreqSq B g n = (g / B) * dispersionFreqSq 1 1 n := by
  rw [dispersionFreqSq_def, dispersionFreqSq_def, modeWavenumber_def, modeWavenumber_def, div_one]
  split_ifs <;> ring

/-- Scaling of the symmetric normalization constant `tildeC B m = sqrt B * tildeC 1 m` for even
modes (`m ≥ 2`, `0 < B`). -/
theorem tildeC_scaling {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 2 ≤ m) (hev : Even m) :
    tildeC B m = sqrt B * tildeC 1 m := by
  rw [tildeC_def, tildeC_def, tildeCSq_eq_two_mul_mul_cos_sq hB hm hev,
    tildeCSq_eq_two_mul_mul_cos_sq one_pos hm hev,
    show 2 * B * cos (scaledWavenumber m) ^ 2 = B * (2 * 1 * cos (scaledWavenumber m) ^ 2) by ring,
    sqrt_mul hB.le]

/-- Scaling of normalized even surface modes: `ξ_{B,m}(B * t) = (sqrt B)⁻¹ * ξ_{1,m}(t)`. -/
theorem surfaceMode_even_scaling {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 2 ≤ m) (hev : Even m)
    (t : ℝ) :
    surfaceMode B m (B * t) = (sqrt B)⁻¹ * surfaceMode 1 m t := by
  rw [surfaceMode_of_even hB.ne' hm hev (B * t), surfaceMode_of_even one_ne_zero hm hev t,
    tildeXi_def, tildeXi_def, edgeFun_def, edgeFun_def, tildeC_scaling hB hm hev,
    modeWavenumber_def, modeWavenumber_def, div_one,
    show scaledWavenumber m / B * (B * t) = scaledWavenumber m * t by field_simp [hB.ne'],
    mul_inv, mul_assoc]

/-- Scaling of first derivatives of normalized even surface modes:
`ξ'_{B,m}(B * t) = (B * sqrt B)⁻¹ * ξ'_{1,m}(t)`. -/
theorem deriv_surfaceMode_even_scaling {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 2 ≤ m)
    (hev : Even m) (t : ℝ) :
    deriv (surfaceMode B m) (B * t) = (B * sqrt B)⁻¹ * deriv (surfaceMode 1 m) t := by
  rw [deriv_surfaceMode_even hB.ne' hm hev (B * t), deriv_surfaceMode_even one_ne_zero hm hev t,
    tildeC_scaling hB hm hev, modeWavenumber_eq_inv_mul B m, modeWavenumber_def, div_one,
    show B⁻¹ * scaledWavenumber m * (B * t) = scaledWavenumber m * t by field_simp [hB.ne']]
  field_simp [hB.ne', (sqrt_pos.mpr hB).ne', (tildeC_pos one_pos hm).ne']

/-- Scaling of second derivatives of normalized even surface modes:
`ξ''_{B,m}(B * t) = (B ^ 2 * sqrt B)⁻¹ * ξ''_{1,m}(t)`. -/
theorem deriv_deriv_surfaceMode_even_scaling {B : ℝ} (hB : 0 < B) {m : ℕ} (hm : 2 ≤ m)
    (hev : Even m) (t : ℝ) :
    deriv (deriv (surfaceMode B m)) (B * t) =
      (B ^ 2 * sqrt B)⁻¹ * deriv (deriv (surfaceMode 1 m)) t := by
  rw [deriv_deriv_surfaceMode_even hB.ne' hm hev (B * t),
    deriv_deriv_surfaceMode_even one_ne_zero hm hev t, tildeC_scaling hB hm hev,
    edgeFun_def, edgeFun_def, modeWavenumber_eq_inv_mul B m, modeWavenumber_def, div_one,
    show B⁻¹ * scaledWavenumber m * (B * t) = scaledWavenumber m * t by field_simp [hB.ne']]
  field_simp [hB.ne', (sqrt_pos.mpr hB).ne', (tildeC_pos one_pos hm).ne']

private lemma integral_B_scaling {B : ℝ} (hB : 0 < B) (F : ℝ → ℝ) :
    (∫ s in (-B)..B, F s) = B * ∫ t in (-1 : ℝ)..1, F (B * t) := by
  have hchg := intervalIntegral.integral_comp_mul_left (a := (-1 : ℝ)) (b := (1 : ℝ))
    (f := F) (c := B) hB.ne'
  rw [mul_one, mul_neg_one, smul_eq_mul] at hchg; rw [hchg]; field_simp [hB.ne']

/-- Scaling invariance of `tripleIntegralDeriv` for even modes (`0 < B`):
`tripleIntegralDeriv B n₁ n₂ m = (B ^ 2 * sqrt B)⁻¹ * tripleIntegralDeriv 1 n₁ n₂ m`. -/
theorem tripleIntegralDeriv_even_scaling {B : ℝ} (hB : 0 < B) {n₁ n₂ m : ℕ}
    (hn₁ : 2 ≤ n₁) (he₁ : Even n₁) (hn₂ : 2 ≤ n₂) (he₂ : Even n₂) (hm : 2 ≤ m) (hem : Even m) :
    tripleIntegralDeriv B n₁ n₂ m = (B ^ 2 * sqrt B)⁻¹ * tripleIntegralDeriv 1 n₁ n₂ m := by
  rw [tripleIntegralDeriv_def, tripleIntegralDeriv_def, integral_B_scaling hB,
    show (fun t ↦ deriv (surfaceMode B n₁) (B * t) * deriv (surfaceMode B n₂) (B * t) *
      surfaceMode B m (B * t)) = fun t ↦ ((B * sqrt B)⁻¹ * (B * sqrt B)⁻¹ * (sqrt B)⁻¹) *
        (deriv (surfaceMode 1 n₁) t * deriv (surfaceMode 1 n₂) t * surfaceMode 1 m t) from
      funext fun t ↦ by
        rw [deriv_surfaceMode_even_scaling hB hn₁ he₁ t,
          deriv_surfaceMode_even_scaling hB hn₂ he₂ t, surfaceMode_even_scaling hB hm hem t]; ring,
    intervalIntegral.integral_const_mul]
  have hfac : B * ((B * sqrt B)⁻¹ * (B * sqrt B)⁻¹ * (sqrt B)⁻¹) = (B ^ 2 * sqrt B)⁻¹ := by
    field_simp [hB.ne', (sqrt_pos.mpr hB).ne']
    rw [show sqrt B ^ 2 = B from sq_sqrt hB.le]
  rw [← mul_assoc, hfac]

/-- Scaling invariance of `tripleIntegralSecondDeriv` for even modes (`0 < B`):
`tripleIntegralSecondDeriv B n₁ n₂ m = (B ^ 2 * sqrt B)⁻¹ * tripleIntegralSecondDeriv 1 n₁ n₂ m`.
-/
theorem tripleIntegralSecondDeriv_even_scaling {B : ℝ} (hB : 0 < B) {n₁ n₂ m : ℕ}
    (hn₁ : 2 ≤ n₁) (he₁ : Even n₁) (hn₂ : 2 ≤ n₂) (he₂ : Even n₂) (hm : 2 ≤ m) (hem : Even m) :
    tripleIntegralSecondDeriv B n₁ n₂ m =
      (B ^ 2 * sqrt B)⁻¹ * tripleIntegralSecondDeriv 1 n₁ n₂ m := by
  rw [tripleIntegralSecondDeriv_def, tripleIntegralSecondDeriv_def, integral_B_scaling hB,
    show (fun t ↦ deriv (deriv (surfaceMode B n₁)) (B * t) * surfaceMode B n₂ (B * t) *
      surfaceMode B m (B * t)) = fun t ↦ ((B ^ 2 * sqrt B)⁻¹ * (sqrt B)⁻¹ * (sqrt B)⁻¹) *
        (deriv (deriv (surfaceMode 1 n₁)) t * surfaceMode 1 n₂ t * surfaceMode 1 m t) from
      funext fun t ↦ by
        rw [deriv_deriv_surfaceMode_even_scaling hB hn₁ he₁ t,
          surfaceMode_even_scaling hB hn₂ he₂ t, surfaceMode_even_scaling hB hm hem t]; ring,
    intervalIntegral.integral_const_mul]
  have hfac : B * ((B ^ 2 * sqrt B)⁻¹ * (sqrt B)⁻¹ * (sqrt B)⁻¹) = (B ^ 2 * sqrt B)⁻¹ := by
    field_simp [hB.ne', (sqrt_pos.mpr hB).ne']
    rw [show sqrt B ^ 2 = B from sq_sqrt hB.le]
  rw [← mul_assoc, hfac]

/-- Scaling invariance of `interactionA` for even modes (`0 < B`, `g : ℝ`):
`interactionA B g n₁ n₂ m = (g / (B ^ 3 * sqrt B)) * interactionA 1 1 n₁ n₂ m`. -/
theorem interactionA_even_scaling {B : ℝ} (g : ℝ) (hB : 0 < B) {n₁ n₂ m : ℕ}
    (hn₁ : 2 ≤ n₁) (he₁ : Even n₁) (hn₂ : 2 ≤ n₂) (he₂ : Even n₂) (hm : 2 ≤ m) (hem : Even m) :
    interactionA B g n₁ n₂ m = (g / (B ^ 3 * sqrt B)) * interactionA 1 1 n₁ n₂ m := by
  rw [interactionA_def, interactionA_def, dispersionFreqSq_scaling B g n₁,
    dispersionFreqSq_scaling B g n₂, tripleIntegralDeriv_even_scaling hB hn₁ he₁ hn₂ he₂ hm hem,
    tripleIntegralSecondDeriv_even_scaling hB hn₁ he₁ hn₂ he₂ hm hem]; ring

end Papers.arxiv_2205_01585
