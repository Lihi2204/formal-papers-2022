module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sadaf Ul Zuhra, Samir M. Perlaza, H.
   Vincent Poor, Mikael Skoglund, "Information-Energy Regions in the Finite Block-Length Regime
   with Finite Channel Inputs", arXiv:2211.05873 (v1), https://arxiv.org/abs/2211.05873.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_05873.CircleConstellation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Constellation Geometry, Symbol Capacity, and Rate Bounds

This module formalizes circle intersection geometry, per-layer symbol upper bounds, achievable
information rate bounds, full-product circular code families, and rate maximization for finite
block-length SIET over concentric circular constellations under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_05873.constellationUpperPoint`,
  `Papers.arxiv_2211_05873.constellationLowerPoint`,
  `Papers.arxiv_2211_05873.mem_circle_inter_iff`,
  `Papers.arxiv_2211_05873.angle_S_O_T_add_angle_T_O_U`,
  `Papers.arxiv_2211_05873.angle_S_O_U`, `Papers.arxiv_2211_05873.lemma_lc`: circle
  intersection geometry and per-layer symbol upper bounds.
- `Papers.arxiv_2211_05873.lemma_achievable_R_new`,
  `Papers.arxiv_2211_05873.lemma_achievable_R`,
  `Papers.arxiv_2211_05873.lemma_achievable_R_eq`,
  `Papers.arxiv_2211_05873.exists_counterexample_achievableR_strict`,
  `Papers.arxiv_2211_05873.fullCircleCodeFamily`,
  `Papers.arxiv_2211_05873.lemma_rate_max_repaired`,
  `Papers.arxiv_2211_05873.exists_counterexample_rateMax_subcodebook`: rate bounds, multinomial
  bounds, and uniform-type rate maximization.

## Source correspondence

`SIETjournalv10_nocolor.tex` ( and
Appendices A and D, `arXiv:2211.05873v1`):
- , , , :
  `angle_S_O_T_add_angle_T_O_U`, `angle_S_O_U`, `lemma_lc`.
- , , ,
  : `lemma_achievable_R_new`, `lemma_achievable_R`, `fullCircleCodeFamily`,
  `lemma_rate_max_repaired`.

## Formalization Notes

In `SIETjournalv10_nocolor.tex` (`arXiv:2211.05873v1`):
-  claims `=` for constant-composition codes; any
  proper constant-composition subcodebook satisfies strict `<`
  (`exists_counterexample_achievableR_strict`).
-  claims `p_c = L_c / L` forces `M = L^n` and maximal
  rate; proper subcodebooks with uniform symbol usage satisfy strict `<`
  (`exists_counterexample_rateMax_subcodebook`).
-/

public section

noncomputable section

open Real
open scoped BigOperators EuclideanGeometry RealInnerProductSpace

namespace Papers.arxiv_2211_05873

/-! ### Constellation geometry and symbol capacity per layer -/

/-- Upper intersection point `S` of the circles `{z | ‖z‖ = A}` and `{z | ‖z - A‖ = r}`. -/
@[expose] def constellationUpperPoint (A r : ℝ) : ℂ :=
  ⟨A - r ^ 2 / (2 * A), r * Real.sqrt (1 - r ^ 2 / (4 * A ^ 2))⟩

/-- Definitional equation for `constellationUpperPoint`. -/
theorem constellationUpperPoint_def (A r : ℝ) :
    constellationUpperPoint A r =
      ⟨A - r ^ 2 / (2 * A), r * Real.sqrt (1 - r ^ 2 / (4 * A ^ 2))⟩ :=
  rfl

/-- Lower intersection point `U` of the circles `{z | ‖z‖ = A}` and `{z | ‖z - A‖ = r}`. -/
@[expose] def constellationLowerPoint (A r : ℝ) : ℂ :=
  ⟨A - r ^ 2 / (2 * A), -(r * Real.sqrt (1 - r ^ 2 / (4 * A ^ 2)))⟩

/-- Definitional equation for `constellationLowerPoint`. -/
theorem constellationLowerPoint_def (A r : ℝ) :
    constellationLowerPoint A r =
      ⟨A - r ^ 2 / (2 * A), -(r * Real.sqrt (1 - r ^ 2 / (4 * A ^ 2)))⟩ :=
  rfl

/-- Exact characterization of the intersection of `{z | ‖z‖ = A}` and `{z | ‖z - A‖ = r}` for
`0 < r < 2 * A`. -/
theorem mem_circle_inter_iff {A r : ℝ} (hA : 0 < A) (hr : 0 < r) (hr2 : r < 2 * A) (z : ℂ) :
    (‖z‖ = A ∧ ‖z - (A : ℂ)‖ = r) ↔
      z = constellationUpperPoint A r ∨ z = constellationLowerPoint A r := by
  have hrad_pos : 0 < 1 - r ^ 2 / (4 * A ^ 2) := by
    rw [sub_pos, div_lt_one (by positivity)]
    nlinarith
  have him_sq : (r * Real.sqrt (1 - r ^ 2 / (4 * A ^ 2))) ^ 2 =
      A ^ 2 - (A - r ^ 2 / (2 * A)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hrad_pos.le]
    field_simp [hA.ne']
    ring
  constructor
  · rintro ⟨hzA, hzr⟩
    have hnorm : z.re ^ 2 + z.im ^ 2 = A ^ 2 := by
      rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm, hzA]
    have hdist : (z.re - A) ^ 2 + z.im ^ 2 = r ^ 2 := by
      have h : (z - (A : ℂ)).re ^ 2 + (z - (A : ℂ)).im ^ 2 = r ^ 2 := by
        rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm, hzr]
      simpa using h
    have hre : z.re = A - r ^ 2 / (2 * A) := by
      have hlin : 2 * A * z.re = 2 * A ^ 2 - r ^ 2 := by linarith
      field_simp [hA.ne']
      linarith
    have him2 : z.im ^ 2 = (r * Real.sqrt (1 - r ^ 2 / (4 * A ^ 2))) ^ 2 := by
      rw [him_sq, ← hre]
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp him2 with him | him
    · exact Or.inl (Complex.ext hre him)
    · exact Or.inr (Complex.ext hre him)
  · rintro (rfl | rfl)
    · refine ⟨?_, ?_⟩
      · refine (sq_eq_sq₀ (norm_nonneg _) hA.le).mp ?_
        rw [Complex.sq_norm, Complex.normSq_apply, constellationUpperPoint_def]
        dsimp only
        rw [← sq, ← sq, him_sq]
        ring
      · refine (sq_eq_sq₀ (norm_nonneg _) hr.le).mp ?_
        rw [Complex.sq_norm, Complex.normSq_apply, constellationUpperPoint_def]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
        rw [← sq, ← sq, him_sq]
        field_simp [hA.ne']
        ring
    · refine ⟨?_, ?_⟩
      · refine (sq_eq_sq₀ (norm_nonneg _) hA.le).mp ?_
        rw [Complex.sq_norm, Complex.normSq_apply, constellationLowerPoint_def]
        dsimp only
        rw [← sq, ← sq, neg_sq, him_sq]
        ring
      · refine (sq_eq_sq₀ (norm_nonneg _) hr.le).mp ?_
        rw [Complex.sq_norm, Complex.normSq_apply, constellationLowerPoint_def]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
        rw [← sq, ← sq, neg_sq, him_sq]
        field_simp [hA.ne']
        ring

private lemma circle_inter_re_eq {A r : ℝ} (hA : 0 < A) {z : ℂ}
    (hz1 : ‖z‖ = A) (hz2 : ‖z - (A : ℂ)‖ = r) :
    z.re = A - r ^ 2 / (2 * A) := by
  have hnorm : z.re ^ 2 + z.im ^ 2 = A ^ 2 := by
    rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm, hz1]
  have hdist : (z.re - A) ^ 2 + z.im ^ 2 = r ^ 2 := by
    have h : (z - (A : ℂ)).re ^ 2 + (z - (A : ℂ)).im ^ 2 = r ^ 2 := by
      rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm, hz2]
    simpa using h
  have hlin : 2 * A * z.re = 2 * A ^ 2 - r ^ 2 := by linarith
  field_simp [hA.ne']
  linarith

/-- Sum of central angles `∠ S 0 T + ∠ T 0 U = 4 * arcsin (r_c / (2 * A_c))` for
`0 < r_c < 2 * A_c`, where `T = A_c`, `S` is the upper intersection, and `U` is the lower
intersection of `{z | ‖z‖ = A_c}` and `{z | ‖z - A_c‖ = r_c}`. -/
theorem angle_S_O_T_add_angle_T_O_U {A_c r_c : ℝ} (hA : 0 < A_c) (hr : 0 < r_c)
    (hr2 : r_c < 2 * A_c) {S U : ℂ} (hS1 : ‖S‖ = A_c) (hS2 : ‖S - (A_c : ℂ)‖ = r_c)
    (hSim : 0 < S.im) (hU1 : ‖U‖ = A_c) (hU2 : ‖U - (A_c : ℂ)‖ = r_c) (hUim : U.im < 0) :
    ∠ S (0 : ℂ) (A_c : ℂ) + ∠ (A_c : ℂ) (0 : ℂ) U = 4 * Real.arcsin (r_c / (2 * A_c)) := by
  have hS_eq : S = constellationUpperPoint A_c r_c := by
    rcases (mem_circle_inter_iff hA hr hr2 S).mp ⟨hS1, hS2⟩ with h | h
    · exact h
    · have him_nn : S.im ≤ 0 := by
        rw [h, constellationLowerPoint_def]
        dsimp only
        exact neg_nonpos.mpr (mul_nonneg hr.le (Real.sqrt_nonneg _))
      linarith
  have hU_eq : U = constellationLowerPoint A_c r_c := by
    rcases (mem_circle_inter_iff hA hr hr2 U).mp ⟨hU1, hU2⟩ with h | h
    · have him_nn : 0 ≤ U.im := by
        rw [h, constellationUpperPoint_def]
        dsimp only
        exact mul_nonneg hr.le (Real.sqrt_nonneg _)
      linarith
    · exact h
  set φ : ℝ := Real.arcsin (r_c / (2 * A_c))
  have hratio_pos : 0 < r_c / (2 * A_c) := by positivity
  have hratio_lt1 : r_c / (2 * A_c) < 1 := (div_lt_one (by positivity)).mpr hr2
  have hφ_pos : 0 < φ := Real.arcsin_pos.mpr hratio_pos
  have hφ_lt : φ < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hratio_lt1
  have hsinφ : Real.sin φ = r_c / (2 * A_c) := Real.sin_arcsin (by linarith) hratio_lt1.le
  have hcos2φ : Real.cos (2 * φ) = 1 - r_c ^ 2 / (2 * A_c ^ 2) := by
    rw [Real.cos_two_mul, Real.cos_sq', hsinφ]
    field_simp [hA.ne']
    ring
  have hSre : S.re = A_c * Real.cos (2 * φ) := by
    rw [hS_eq, constellationUpperPoint_def]; dsimp only; rw [hcos2φ]; field_simp [hA.ne']
  have hUre : U.re = A_c * Real.cos (2 * φ) := by
    rw [hU_eq, constellationLowerPoint_def]; dsimp only; rw [hcos2φ]; field_simp [hA.ne']
  have hTA : ‖(A_c : ℂ)‖ = A_c := by rw [Complex.norm_real, Real.norm_of_nonneg hA.le]
  have hSOT : ∠ S (0 : ℂ) (A_c : ℂ) = 2 * φ := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, sub_zero, sub_zero,
      InnerProductGeometry.angle, Complex.inner, hS1, hTA]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im, zero_mul, sub_zero]
    rw [hSre, show A_c * (A_c * Real.cos (2 * φ)) / (A_c * A_c) = Real.cos (2 * φ) by
      field_simp [hA.ne']]
    exact Real.arccos_cos (by linarith) (by linarith)
  have hTOU : ∠ (A_c : ℂ) (0 : ℂ) U = 2 * φ := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, sub_zero, sub_zero,
      InnerProductGeometry.angle, Complex.inner, hTA, hU1]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im, neg_zero, mul_zero, sub_zero]
    rw [hUre, show A_c * Real.cos (2 * φ) * A_c / (A_c * A_c) = Real.cos (2 * φ) by
      field_simp [hA.ne']]
    exact Real.arccos_cos (by linarith) (by linarith)
  rw [hSOT, hTOU]
  ring

/-- Central angle `∠ S 0 U = 4 * arcsin (r_c / (2 * A_c))` when `0 < r_c ≤ √2 * A_c`. -/
theorem angle_S_O_U {A_c r_c : ℝ} (hA : 0 < A_c) (hr : 0 < r_c) (hr2 : r_c ≤ Real.sqrt 2 * A_c)
    {S U : ℂ} (hS1 : ‖S‖ = A_c) (hS2 : ‖S - (A_c : ℂ)‖ = r_c) (hSim : 0 < S.im)
    (hU1 : ‖U‖ = A_c) (hU2 : ‖U - (A_c : ℂ)‖ = r_c) (hUim : U.im < 0) :
    ∠ S (0 : ℂ) U = 4 * Real.arcsin (r_c / (2 * A_c)) := by
  set φ : ℝ := Real.arcsin (r_c / (2 * A_c))
  have hratio_pos : 0 < r_c / (2 * A_c) := by positivity
  have hratio_le_sq : r_c / (2 * A_c) ≤ Real.sqrt 2 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hratio_lt1 : r_c / (2 * A_c) < 1 := by
    have hsq2 : Real.sqrt 2 < 2 := by
      have h4 : Real.sqrt 2 < Real.sqrt (2 ^ 2) :=
        Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      rwa [Real.sqrt_sq (by norm_num)] at h4
    linarith
  have hφ_pos : 0 < φ := Real.arcsin_pos.mpr hratio_pos
  have hφ_le : φ ≤ Real.pi / 4 := by
    dsimp only [φ]
    calc
      Real.arcsin (r_c / (2 * A_c)) ≤ Real.arcsin (Real.sqrt 2 / 2) :=
        Real.arcsin_le_arcsin hratio_le_sq
      _ = Real.arcsin (Real.sin (Real.pi / 4)) := by rw [Real.sin_pi_div_four]
      _ = Real.pi / 4 := Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hsinφ : Real.sin φ = r_c / (2 * A_c) := Real.sin_arcsin (by linarith) hratio_lt1.le
  have hcos2φ : Real.cos (2 * φ) = 1 - r_c ^ 2 / (2 * A_c ^ 2) := by
    rw [Real.cos_two_mul, Real.cos_sq', hsinφ]
    field_simp [hA.ne']
    ring
  have hSre : S.re = A_c * Real.cos (2 * φ) := by
    rw [circle_inter_re_eq hA hS1 hS2, hcos2φ]
    field_simp [hA.ne']
  have hUre : U.re = S.re := by
    rw [circle_inter_re_eq hA hU1 hU2, circle_inter_re_eq hA hS1 hS2]
  have hS_norm : S.re ^ 2 + S.im ^ 2 = A_c ^ 2 := by
    rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm, hS1]
  have hU_norm : U.re ^ 2 + U.im ^ 2 = A_c ^ 2 := by
    rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm, hU1]
  have hUim_neg : U.im = -S.im := by
    have him2 : U.im ^ 2 = S.im ^ 2 := by rw [hUre] at hU_norm; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp him2 with h | h
    · linarith
    · exact h
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, sub_zero, sub_zero,
    InnerProductGeometry.angle, Complex.inner, hS1, hU1]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
  have hinner : U.re * S.re + U.im * S.im = A_c ^ 2 * Real.cos (4 * φ) := by
    rw [hUre, hUim_neg]
    have hsim2 : S.im ^ 2 = A_c ^ 2 - S.re ^ 2 := by linarith
    have hcos4 : Real.cos (4 * φ) = 2 * Real.cos (2 * φ) ^ 2 - 1 := by
      have h := Real.cos_two_mul (2 * φ)
      rwa [show 2 * (2 * φ) = 4 * φ by ring] at h
    rw [show -S.im * S.im = -S.im ^ 2 by ring, hsim2, hSre, hcos4]
    ring
  rw [hinner, show A_c ^ 2 * Real.cos (4 * φ) / (A_c * A_c) = Real.cos (4 * φ) by
    field_simp [hA.ne']]
  exact Real.arccos_cos (by linarith) (by linarith)

/-- Per-layer symbol upper bound for any layer with `2 ≤ K.L c`. -/
theorem lemma_lc_of_two_le (K : CircleConstellation) (c : Fin K.C) (hL : 2 ≤ K.L c) :
    K.L c ≤ ⌊Real.pi / (2 * Real.arcsin (K.r c / (2 * K.A c)))⌋₊ := by
  have hLpos : (0 : ℝ) < K.L c := Nat.cast_pos.mpr (K.L_pos c)
  have hLge2 : (2 : ℝ) ≤ K.L c := by exact_mod_cast hL
  set θ : ℝ := Real.pi / (2 * K.L c)
  have hθ_pos : 0 < θ := by positivity
  have hθ_le : θ ≤ Real.pi / 4 := by
    dsimp only [θ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos]
  have hsinθ_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  have hcosθ_lt1 : Real.cos θ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ_pos.le, by linarith [Real.pi_pos]⟩
      hθ_pos
  have hsin_eq : Real.sin (Real.pi / K.L c) = 2 * Real.sin θ * Real.cos θ := by
    rw [← Real.sin_two_mul]
    congr 1
    dsimp only [θ]
    ring
  have hsep := K.intraLayer_sep c hL
  rw [hsin_eq] at hsep
  have hratio_lt_sin : K.r c / (2 * K.A c) < Real.sin θ := by
    have hA : 0 < K.A c := K.A_pos c
    have hprod : 2 * Real.sin θ * Real.cos θ < 2 * Real.sin θ := by nlinarith
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hratio_pos : 0 < K.r c / (2 * K.A c) := div_pos (K.r_pos c) (by linarith [K.A_pos c])
  have harc_lt : Real.arcsin (K.r c / (2 * K.A c)) < θ := by
    calc
      Real.arcsin (K.r c / (2 * K.A c)) < Real.arcsin (Real.sin θ) :=
        Real.arcsin_lt_arcsin (by linarith) hratio_lt_sin (Real.sin_le_one θ)
      _ = θ := Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have harc_pos : 0 < Real.arcsin (K.r c / (2 * K.A c)) := Real.arcsin_pos.mpr hratio_pos
  have hbound : (K.L c : ℝ) < Real.pi / (2 * Real.arcsin (K.r c / (2 * K.A c))) := by
    rw [lt_div_iff₀ (by positivity)]
    have h2 : 2 * Real.arcsin (K.r c / (2 * K.A c)) < 2 * θ := by linarith
    calc
      (K.L c : ℝ) * (2 * Real.arcsin (K.r c / (2 * K.A c)))
          < (K.L c : ℝ) * (2 * θ) := mul_lt_mul_of_pos_left h2 hLpos
      _ = Real.pi := by dsimp only [θ]; field_simp [hLpos.ne']
  exact Nat.le_floor hbound.le

/-- Per-layer symbol upper bound in the single-symbol layer case `K.L c = 1` when
`r_c ≤ 2 * A_c`. -/
theorem lemma_lc_of_one (K : CircleConstellation) (c : Fin K.C) (hL : K.L c = 1)
    (hr : K.r c ≤ 2 * K.A c) :
    K.L c ≤ ⌊Real.pi / (2 * Real.arcsin (K.r c / (2 * K.A c)))⌋₊ := by
  have hratio_pos : 0 < K.r c / (2 * K.A c) := div_pos (K.r_pos c) (by linarith [K.A_pos c])
  have hratio_le1 : K.r c / (2 * K.A c) ≤ 1 := (div_le_one (by linarith [K.A_pos c])).mpr hr
  have harc_pos : 0 < Real.arcsin (K.r c / (2 * K.A c)) := Real.arcsin_pos.mpr hratio_pos
  have harc_le : Real.arcsin (K.r c / (2 * K.A c)) ≤ Real.pi / 2 :=
    Real.arcsin_le_pi_div_two _
  have hbound : (1 : ℝ) ≤ Real.pi / (2 * Real.arcsin (K.r c / (2 * K.A c))) := by
    rw [one_le_div (by positivity)]
    linarith
  rw [hL]
  exact Nat.le_floor (by simpa using hbound)

/-- Upper bound `L_c ≤ ⌊π / (2 * arcsin (r_c / (2 * A_c)))⌋₊` for all layers (guarding the
`arcsin` domain `r_c ≤ 2 * A_c` when `L_c = 1`). -/
theorem lemma_lc (K : CircleConstellation) (c : Fin K.C)
    (h1 : K.L c = 1 → K.r c ≤ 2 * K.A c) :
    K.L c ≤ ⌊Real.pi / (2 * Real.arcsin (K.r c / (2 * K.A c)))⌋₊ := by
  rcases Nat.lt_or_ge (K.L c) 2 with hlt | hge
  · have hL1 : K.L c = 1 := by have := K.L_pos c; omega
    exact lemma_lc_of_one K c hL1 (h1 hL1)
  · exact lemma_lc_of_two_le K c hge

/-! ### Information rate bounds and errata -/

/-- Upper bound on the information transmission rate `R(𝒞)` via
`log_2 ∑_c ⌊π / (2 arcsin(r_c/(2 A_c)))⌋₊`. -/
theorem lemma_achievable_R_new {K : CircleConstellation} (F : CircleCodeFamily K)
    (h1 : ∀ c : Fin K.C, K.L c = 1 → K.r c ≤ 2 * K.A c) :
    infoRate F.toNmCode ≤
      Real.logb 2 (∑ c : Fin K.C,
        (⌊Real.pi / (2 * Real.arcsin (K.r c / (2 * K.A c)))⌋₊ : ℝ)) := by
  have hle_sum : (K.totalSymbols : ℝ) ≤ ∑ c : Fin K.C,
      (⌊Real.pi / (2 * Real.arcsin (K.r c / (2 * K.A c)))⌋₊ : ℝ) := by
    rw [K.totalSymbols_def, Nat.cast_sum]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    exact_mod_cast lemma_lc K c (h1 c)
  calc
    infoRate F.toNmCode ≤ Real.logb 2 (F.toNmCode.X.card : ℝ) := infoRate_le_logb_card F.toNmCode
    _ = Real.logb 2 (K.totalSymbols : ℝ) := by
          rw [F.toNmCode_X, K.alphabet_card_eq_totalSymbols]
    _ ≤ Real.logb 2 (∑ c : Fin K.C,
          (⌊Real.pi / (2 * Real.arcsin (K.r c / (2 * K.A c)))⌋₊ : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr K.totalSymbols_pos) hle_sum

private lemma codewordCount_eq_floor_layerProb {K : CircleConstellation} (F : CircleCodeFamily K)
    (hCC : IsConstantComposition F.toNmCode) (hLU : F.IsLayerUniform)
    (i : Fin F.M) (c : Fin K.C) (ℓ : Fin (K.L c)) :
    codewordCount F.toNmCode i (K.symbol c ℓ) =
      ⌊(F.n : ℝ) * (F.layerProb c / K.L c)⌋₊ := by
  have hreal : (codewordCount F.toNmCode i (K.symbol c ℓ) : ℝ) =
      (F.n : ℝ) * (F.layerProb c / K.L c) := by
    have h1 : codewordTypeReal F.toNmCode i (K.symbol c ℓ) = F.layerProb c / K.L c :=
      (hCC i _ (K.symbol_mem_alphabet c ℓ)).trans (hLU c ℓ)
    rw [codewordTypeReal_def, div_eq_iff (Nat.cast_ne_zero.mpr F.n_pos.ne')] at h1
    rw [h1, mul_comm]
  rw [← hreal, Nat.floor_natCast]

private lemma multinomial_circle_eq {K : CircleConstellation} (F : CircleCodeFamily K)
    (hCC : IsConstantComposition F.toNmCode) (hLU : F.IsLayerUniform) :
    (Nat.multinomial Finset.univ
        (fun x : ↥F.toNmCode.X ↦ codewordCount F.toNmCode ⟨0, F.M_pos⟩ x.1) : ℝ) =
      (F.n.factorial : ℝ) /
        ∏ c : Fin K.C, ((⌊(F.n : ℝ) * (F.layerProb c / K.L c)⌋₊.factorial : ℝ) ^ K.L c) := by
  let f : ↥F.toNmCode.X → ℕ := fun x ↦ codewordCount F.toNmCode ⟨0, F.M_pos⟩ x.1
  have hsum : ∑ x : ↥F.toNmCode.X, f x = F.n := by
    simpa [f, ← Finset.sum_coe_sort F.toNmCode.X] using sum_codewordCount F.toNmCode ⟨0, F.M_pos⟩
  have hspec : (∏ x : ↥F.toNmCode.X, ((f x).factorial : ℝ)) * (Nat.multinomial Finset.univ f : ℝ) =
      (F.n.factorial : ℝ) := by
    have hnat := Nat.multinomial_spec Finset.univ f
    rw [hsum] at hnat
    exact_mod_cast hnat
  have hprod : (∏ x : ↥F.toNmCode.X, ((f x).factorial : ℝ)) =
      ∏ c : Fin K.C, ((⌊(F.n : ℝ) * (F.layerProb c / K.L c)⌋₊.factorial : ℝ) ^ K.L c) := by
    have hcoe : (∏ x : ↥F.toNmCode.X, ((f x).factorial : ℝ)) =
        ∏ x ∈ F.toNmCode.X, ((codewordCount F.toNmCode ⟨0, F.M_pos⟩ x).factorial : ℝ) :=
      Finset.prod_coe_sort F.toNmCode.X
        (fun x ↦ ((codewordCount F.toNmCode ⟨0, F.M_pos⟩ x).factorial : ℝ))
    rw [hcoe, F.toNmCode_X, K.alphabet_def, Finset.prod_map, Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    simp_rw [Function.Embedding.coeFn_mk, codewordCount_eq_floor_layerProb F hCC hLU ⟨0, F.M_pos⟩ c,
      Finset.prod_const, Finset.card_fin]
  have hprod_pos : 0 < ∏ c : Fin K.C,
      ((⌊(F.n : ℝ) * (F.layerProb c / K.L c)⌋₊.factorial : ℝ) ^ K.L c) :=
    Finset.prod_pos fun c _ ↦ pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) _
  rw [hprod] at hspec
  exact (eq_div_iff hprod_pos.ne').mpr (by rw [mul_comm]; exact hspec)

/-- Repaired multinomial upper bound for constant-composition layer-uniform circular codes
(fixing the source equality claim to `≤`). -/
theorem lemma_achievable_R {K : CircleConstellation} (F : CircleCodeFamily K)
    (hCC : IsConstantComposition F.toNmCode) (hLU : F.IsLayerUniform) :
    infoRate F.toNmCode ≤ (1 / (F.n : ℝ)) * Real.logb 2 ((F.n.factorial : ℝ) /
      ∏ c : Fin K.C, ((⌊(F.n : ℝ) * (F.layerProb c / K.L c)⌋₊.factorial : ℝ) ^ K.L c)) := by
  have hM : (F.M : ℝ) ≤ (Nat.multinomial Finset.univ
      (fun x : ↥F.toNmCode.X ↦ codewordCount F.toNmCode ⟨0, F.M_pos⟩ x.1) : ℝ) := by
    exact_mod_cast card_le_typeClassFinset (C := F.toNmCode) hCC
  rw [multinomial_circle_eq F hCC hLU] at hM
  rw [infoRate_def, one_div, inv_mul_eq_div]
  have hn_pos : (0 : ℝ) < F.n := Nat.cast_pos.mpr F.n_pos
  have hM_pos : (0 : ℝ) < F.M := Nat.cast_pos.mpr F.M_pos
  exact div_le_div_of_nonneg_right (Real.logb_le_logb_of_le (by norm_num) hM_pos hM) hn_pos.le

/-- Conditional equality in `lemma_achievable_R` when `F` exhausts the entire type class. -/
theorem lemma_achievable_R_eq {K : CircleConstellation} (F : CircleCodeFamily K)
    (hCC : IsConstantComposition F.toNmCode) (hLU : F.IsLayerUniform)
    (hfull : F.M = Nat.multinomial Finset.univ
      (fun x : ↥F.toNmCode.X ↦ codewordCount F.toNmCode ⟨0, F.M_pos⟩ x.1)) :
    infoRate F.toNmCode = (1 / (F.n : ℝ)) * Real.logb 2 ((F.n.factorial : ℝ) /
      ∏ c : Fin K.C, ((⌊(F.n : ℝ) * (F.layerProb c / K.L c)⌋₊.factorial : ℝ) ^ K.L c)) := by
  have hM : (F.M : ℝ) = (Nat.multinomial Finset.univ
      (fun x : ↥F.toNmCode.X ↦ codewordCount F.toNmCode ⟨0, F.M_pos⟩ x.1) : ℝ) := by
    exact_mod_cast hfull
  rw [multinomial_circle_eq F hCC hLU] at hM
  rw [infoRate_def, one_div, inv_mul_eq_div, hM]

private abbrev strictR_K : CircleConstellation where
  C := 1
  C_pos := by norm_num
  P := 1
  P_pos := by norm_num
  A := fun _ ↦ 1
  A_pos _ := by norm_num
  A_le_P _ := by norm_num
  A_strictAnti := fun _ _ hab ↦ absurd hab (by omega)
  L := fun _ ↦ 2
  L_pos _ := by norm_num
  α := fun _ ↦ 0
  α_mem _ := ⟨le_rfl, mul_nonneg (by norm_num) Real.pi_pos.le⟩
  r := fun _ ↦ 1 / 4
  r_pos _ := by norm_num
  interLayer_sep := fun _ _ hab ↦ absurd hab (by omega)
  intraLayer_sep := fun _ _ ↦ by simp [Real.sin_pi_div_two]; norm_num

private def strictR_w : Fin 2 → Fin 4 → Σ _c : Fin 1, Fin 2
  | 0 => ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩]
  | 1 => ![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩]

private abbrev strictR_F : CircleCodeFamily strictR_K where
  n := 4
  n_pos := by norm_num
  M := 2
  M_pos := by norm_num
  wordIndex := strictR_w
  wordIndex_inj := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · have h0 := congrFun hij 0; simp [strictR_w] at h0
    · have h0 := congrFun hij 0; simp [strictR_w] at h0
    · rfl

private lemma strictR_count_two (i : Fin 2) (ℓ : Fin 2) :
    codewordCount strictR_F.toNmCode i (strictR_K.symbol ⟨0, one_pos⟩ ℓ) = 2 := by
  classical
  rw [codewordCount_def]
  have heq : (Finset.univ.filter fun m : Fin 4 ↦
        strictR_F.toNmCode.codeword i m = strictR_K.symbol ⟨0, one_pos⟩ ℓ) =
      Finset.univ.filter fun m : Fin 4 ↦ strictR_w i m = ⟨0, ℓ⟩ := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact strictR_K.symbol_injective.eq_iff (a := strictR_w i m) (b := ⟨⟨0, one_pos⟩, ℓ⟩)
  rw [heq]
  fin_cases i <;> fin_cases ℓ <;> decide

/-- Constant-composition witness property for `strictR_F`. -/
private theorem strictR_isConstantComposition : IsConstantComposition strictR_F.toNmCode := by
  intro i x hx
  rw [CircleCodeFamily.toNmCode_X, CircleConstellation.mem_alphabet_iff] at hx
  rcases hx with ⟨c, ℓ, rfl⟩
  have hc : c = ⟨0, one_pos⟩ := Subsingleton.elim _ _
  subst hc
  rw [codewordTypeReal_def, codeTypeReal_def]
  simp_rw [codewordTypeReal_def, strictR_count_two]
  norm_num

/-- Zero EOP at `B = 1` for `strictR_F`. -/
private theorem strictR_avgEOP_zero : avgEOP strictR_F.toNmCode 1 1 1 = 0 := by
  classical
  rw [avgEOP_eq_sum_ite]
  have hzero : ∀ i : Fin 2,
      (if codewordEnergy strictR_F.toNmCode 1 1 i < 1 then (1 : ℝ) else 0) = 0 := by
    intro i
    refine ite_eq_right ?_
    rw [codewordEnergy_def]
    simp_rw [CircleConstellation.norm_symbol]
    norm_num
  simp_rw [hzero]
  norm_num

/-- Base `CircleEDCode` on `strictR_F` with `δ = 0`. -/
private def strictR_EDCode : CircleEDCode where
  K := strictR_K
  F := strictR_F
  σ := 1
  σ_pos := one_pos
  k₁ := 1
  k₁_pos := one_pos
  k₂ := 1
  k₂_pos := one_pos
  ε := avgDEP strictR_F.toNmCode 1
  ε_nonneg := avgDEP_nonneg _ _
  ε_le_one := avgDEP_le_one _ _
  B := 1
  δ := 0
  δ_nonneg := le_rfl
  δ_le_one := zero_le_one
  avgDEP_le := le_rfl
  avgEOP_le := strictR_avgEOP_zero.le

/-- Counterexample showing strict inequality in `lemma_achievable_R` (`C = 1`, `L = ![2]`, `n = 4`,
`M = 2`, `0 < ε < 1`, constant-composition and layer-uniform, `R = 1/4 < (log_2 6)/4`). -/
theorem exists_counterexample_achievableR_strict :
    ∃ E : CircleEDCode,
      E.K.C = 1 ∧ E.F.n = 4 ∧ E.F.M = 2 ∧
        (∀ c : Fin E.K.C, E.K.L c = 2) ∧
        0 < E.ε ∧ E.ε < 1 ∧
        IsConstantComposition E.F.toNmCode ∧ E.F.IsLayerUniform ∧
        infoRate E.F.toNmCode = 1 / 4 ∧
        infoRate E.F.toNmCode < (1 / (E.F.n : ℝ)) * Real.logb 2 ((E.F.n.factorial : ℝ) /
          ∏ c : Fin E.K.C, ((⌊(E.F.n : ℝ) * (E.F.layerProb c / E.K.L c)⌋₊.factorial : ℝ) ^
            E.K.L c)) := by
  have hct : ∀ ℓ : Fin 2,
      codeTypeReal strictR_F.toNmCode (strictR_K.symbol ⟨0, one_pos⟩ ℓ) = 1 / 2 := by
    intro ℓ
    rw [codeTypeReal_def]
    simp_rw [codewordTypeReal_def, strictR_count_two]
    norm_num
  have hLU : strictR_F.IsLayerUniform := by
    intro c ℓ
    have hc : c = ⟨0, one_pos⟩ := Subsingleton.elim _ _
    subst hc
    rw [CircleCodeFamily.layerProb_def, Fin.sum_univ_two, hct ℓ, hct 0, hct 1]
    norm_num
  have hR : infoRate strictR_EDCode.F.toNmCode = 1 / 4 := by
    rw [infoRate_def]
    change Real.logb 2 (2 : ℝ) / 4 = 1 / 4
    norm_num [Real.logb_self_eq_one]
  have hRHS : (1 / (strictR_EDCode.F.n : ℝ)) * Real.logb 2 ((strictR_EDCode.F.n.factorial : ℝ) /
      ∏ c : Fin strictR_EDCode.K.C, ((⌊(strictR_EDCode.F.n : ℝ) *
        (strictR_EDCode.F.layerProb c / strictR_EDCode.K.L c)⌋₊.factorial : ℝ) ^
          strictR_EDCode.K.L c)) =
      (1 / 4 : ℝ) * Real.logb 2 6 := by
    have hp0 : strictR_F.layerProb 0 = 1 := by
      change strictR_F.layerProb ⟨0, one_pos⟩ = 1
      rw [CircleCodeFamily.layerProb_def, Fin.sum_univ_two, hct 0, hct 1]; norm_num
    change (1 / (4 : ℝ)) * Real.logb 2 ((Nat.factorial 4 : ℝ) /
      ∏ c : Fin strictR_K.C, ((⌊(4 : ℝ) * (strictR_F.layerProb c / 2)⌋₊.factorial : ℝ) ^ 2)) =
      (1 / 4 : ℝ) * Real.logb 2 6
    rw [Fintype.prod_unique]
    change (1 / (4 : ℝ)) * Real.logb 2 ((Nat.factorial 4 : ℝ) /
      ((⌊(4 : ℝ) * (strictR_F.layerProb 0 / 2)⌋₊.factorial : ℝ) ^ 2)) =
      (1 / 4 : ℝ) * Real.logb 2 6
    rw [hp0]
    norm_num
  have hlt : (1 / 4 : ℝ) < (1 / 4 : ℝ) * Real.logb 2 6 := by
    have hlog6 : 1 < Real.logb 2 6 := by
      rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
      exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
    linarith
  exact ⟨strictR_EDCode, rfl, rfl, rfl, fun _ ↦ rfl,
    zero_lt_avgDEP_circle strictR_F one_pos, avgDEP_circle_lt_one strictR_F one_pos,
    strictR_isConstantComposition, hLU, hR, by rw [hR, hRHS]; exact hlt⟩

/-- The full product codebook of length `n` over `K`, containing all `K.totalSymbols ^ n`
sequences of constellation symbols. -/
@[expose] def fullCircleCodeFamily (K : CircleConstellation) (n : ℕ) (hn : 0 < n) :
    CircleCodeFamily K where
  n := n
  n_pos := hn
  M := K.totalSymbols ^ n
  M_pos := pow_pos K.totalSymbols_pos n
  wordIndex i :=
    (Fintype.equivFin (Fin n → Σ c : Fin K.C, Fin (K.L c))).symm
      (Fin.cast (by
        simp [Fintype.card_pi, Fintype.card_sigma, CircleConstellation.totalSymbols_def]) i)
  wordIndex_inj := by
    intro i j hij
    have h1 := (Fintype.equivFin (Fin n → Σ c : Fin K.C, Fin (K.L c))).symm.injective hij
    exact Fin.cast_injective _ h1

/-- Codebook cardinality of `fullCircleCodeFamily` equals `K.totalSymbols ^ n`. -/
@[simp]
theorem fullCircleCodeFamily_M (K : CircleConstellation) (n : ℕ) (hn : 0 < n) :
    (fullCircleCodeFamily K n hn).M = K.totalSymbols ^ n :=
  rfl

private lemma fullCircleCodeFamily_codeTypeReal (K : CircleConstellation) (n : ℕ) (hn : 0 < n)
    (c : Fin K.C) (ℓ : Fin (K.L c)) :
    codeTypeReal (fullCircleCodeFamily K n hn).toNmCode (K.symbol c ℓ) =
      1 / (K.totalSymbols : ℝ) := by
  classical
  let α_idx := Σ c : Fin K.C, Fin (K.L c)
  let F := fullCircleCodeFamily K n hn
  have hcard : Fintype.card (Fin n → α_idx) = F.toNmCode.M := by
    simp [F, fullCircleCodeFamily, α_idx, Fintype.card_pi, Fintype.card_sigma,
      CircleConstellation.totalSymbols_def]
  let e : Fin F.toNmCode.M ≃ (Fin n → α_idx) :=
    { toFun := F.wordIndex
      invFun := fun u ↦ Fin.cast hcard (Fintype.equivFin (Fin n → α_idx) u)
      left_inv := fun i ↦ Fin.ext (by
        change ((Fintype.equivFin (Fin n → α_idx))
          ((Fintype.equivFin (Fin n → α_idx)).symm (Fin.cast _ i))).1 = i.1
        rw [Equiv.apply_symm_apply]
        rfl)
      right_inv := fun u ↦ (Fintype.equivFin (Fin n → α_idx)).injective (by
        change (Fintype.equivFin (Fin n → α_idx))
          ((Fintype.equivFin (Fin n → α_idx)).symm
            (Fin.cast _ (Fin.cast hcard (Fintype.equivFin (Fin n → α_idx) u)))) =
          Fintype.equivFin (Fin n → α_idx) u
        rw [Equiv.apply_symm_apply]
        exact Fin.ext rfl) }
  have hword : ∀ i : Fin F.toNmCode.M, F.wordIndex i = e i := fun _ ↦ rfl
  have hsum_i : ∑ i : Fin F.toNmCode.M,
      codewordCount F.toNmCode i (K.symbol c ℓ) =
      n * K.totalSymbols ^ (n - 1) := by
    have hcw : ∀ i : Fin F.toNmCode.M,
        codewordCount F.toNmCode i (K.symbol c ℓ) =
          (Finset.univ.filter fun m : Fin n ↦ e i m = ⟨c, ℓ⟩).card := fun i ↦ by
      rw [codewordCount_def, Finset.card_filter, Finset.card_filter]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hiff : F.toNmCode.codeword i m = K.symbol c ℓ ↔ e i m = ⟨c, ℓ⟩ := by
        change K.symbol (F.wordIndex i m).1 (F.wordIndex i m).2 = K.symbol c ℓ ↔ e i m = ⟨c, ℓ⟩
        rw [hword i]
        exact K.symbol_injective.eq_iff (a := e i m) (b := ⟨c, ℓ⟩)
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (hiff.mp h1) h2
      · exact absurd (hiff.mpr h2) h1
      · rfl
    simp_rw [hcw]
    rw [Equiv.sum_comp e (fun u : Fin n → α_idx ↦
      (Finset.univ.filter fun m : Fin n ↦ u m = ⟨c, ℓ⟩).card)]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hcoord : ∀ m : Fin n,
        ∑ u : Fin n → α_idx, (if u m = ⟨c, ℓ⟩ then 1 else 0) = K.totalSymbols ^ (n - 1) := by
      intro m
      rw [← Finset.card_filter, ← Fintype.card_subtype]
      let eqv : {u : Fin n → α_idx // u m = ⟨c, ℓ⟩} ≃ ({m' : Fin n // m' ≠ m} → α_idx) :=
        { toFun := fun u m' ↦ u.1 m'.1
          invFun := fun v ↦ ⟨fun m' ↦ if h : m' = m then ⟨c, ℓ⟩ else v ⟨m', h⟩, by simp⟩
          left_inv := fun u ↦ Subtype.ext (funext fun m' ↦ by
            dsimp only
            split_ifs with h
            · rw [h, u.2]
            · rfl)
          right_inv := fun v ↦ funext fun m' ↦ by
            dsimp only
            split_ifs with h
            · exact absurd h m'.2
            · rfl }
      rw [Fintype.card_congr eqv, Fintype.card_fun, Fintype.card_subtype_compl,
        Fintype.card_subtype_eq, Fintype.card_fin]
      simp [α_idx, CircleConstellation.totalSymbols_def]
    simp [hcoord]
  rw [codeTypeReal_def]
  simp_rw [codewordTypeReal_def, ← Finset.sum_div]
  have hsum_cast : (∑ i : Fin F.toNmCode.M,
      (codewordCount F.toNmCode i (K.symbol c ℓ) : ℝ)) =
      (n : ℝ) * (K.totalSymbols : ℝ) ^ (n - 1) := by
    rw [← Nat.cast_sum]
    exact_mod_cast hsum_i
  have hM_eq : (F.toNmCode.M : ℝ) = (K.totalSymbols : ℝ) ^ n := by
    have : F.toNmCode.M = K.totalSymbols ^ n := rfl
    rw [this]; push_cast; rfl
  have hn_eq : (F.toNmCode.n : ℝ) = n := rfl
  rw [hsum_cast, hM_eq, hn_eq]
  have hLpos : (K.totalSymbols : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr K.totalSymbols_pos.ne'
  have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpow : (K.totalSymbols : ℝ) ^ n = K.totalSymbols * (K.totalSymbols : ℝ) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  rw [hpow]
  field_simp [hLpos, hn_pos]

/-- Layer probabilities of `fullCircleCodeFamily` satisfy `p_c = L_c / L`. -/
theorem fullCircleCodeFamily_layerProb (K : CircleConstellation) (n : ℕ) (hn : 0 < n)
    (c : Fin K.C) :
    (fullCircleCodeFamily K n hn).layerProb c = (K.L c : ℝ) / K.totalSymbols := by
  rw [CircleCodeFamily.layerProb_def]
  simp_rw [fullCircleCodeFamily_codeTypeReal]
  simp [div_eq_mul_inv]

/-- `fullCircleCodeFamily` is layer-uniform. -/
theorem fullCircleCodeFamily_isLayerUniform (K : CircleConstellation) (n : ℕ) (hn : 0 < n) :
    (fullCircleCodeFamily K n hn).IsLayerUniform := by
  intro c ℓ
  rw [fullCircleCodeFamily_codeTypeReal, fullCircleCodeFamily_layerProb]
  have hLc : (K.L c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (K.L_pos c).ne'
  field_simp [hLc]

/-- Information rate of `fullCircleCodeFamily` equals `log_2 K.totalSymbols`. -/
theorem fullCircleCodeFamily_infoRate (K : CircleConstellation) (n : ℕ) (hn : 0 < n) :
    infoRate (fullCircleCodeFamily K n hn).toNmCode = Real.logb 2 (K.totalSymbols : ℝ) := by
  have hM : (fullCircleCodeFamily K n hn).toNmCode.M = K.totalSymbols ^ n := rfl
  have hn_eq : (fullCircleCodeFamily K n hn).toNmCode.n = n := rfl
  rw [infoRate_def, hM, hn_eq]
  push_cast
  rw [Real.logb_pow]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')

/-- Repaired rate-maximization theorem: any code `F'` on `K` achieving full codebook
cardinality `F'.M = K.totalSymbols ^ F'.n` maximizes the information transmission rate among all
codes `F` on `K`. -/
theorem lemma_rate_max_repaired {K : CircleConstellation} (F F' : CircleCodeFamily K)
    (hfull : F'.M = K.totalSymbols ^ F'.n) :
    infoRate F.toNmCode ≤ infoRate F'.toNmCode := by
  have h1 : infoRate F.toNmCode ≤ Real.logb 2 (K.totalSymbols : ℝ) := by
    calc
      infoRate F.toNmCode ≤ Real.logb 2 (F.toNmCode.X.card : ℝ) := infoRate_le_logb_card F.toNmCode
      _ = Real.logb 2 (K.totalSymbols : ℝ) := by
            rw [F.toNmCode_X, K.alphabet_card_eq_totalSymbols]
  have hM : F'.toNmCode.M = K.totalSymbols ^ F'.toNmCode.n := hfull
  have h2 : infoRate F'.toNmCode = Real.logb 2 (K.totalSymbols : ℝ) := by
    rw [infoRate_def, hM]
    push_cast
    rw [Real.logb_pow]
    exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr F'.n_pos.ne')
  exact h1.trans_eq h2.symm

private abbrev rateMax_K : CircleConstellation where
  C := 2
  C_pos := by norm_num
  P := 2
  P_pos := by norm_num
  A := ![2, 1]
  A_pos c := by fin_cases c <;> norm_num
  A_le_P c := by fin_cases c <;> norm_num
  A_strictAnti := by intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
  L := fun _ ↦ 2
  L_pos _ := by norm_num
  α := ![0, 0]
  α_mem c := by fin_cases c <;> exact ⟨le_rfl, mul_nonneg (by norm_num) Real.pi_pos.le⟩
  r := ![1 / 4, 1 / 4]
  r_pos c := by fin_cases c <;> norm_num
  interLayer_sep := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢ ; norm_num
  intraLayer_sep := by
    intro c _; fin_cases c <;> simp [Real.sin_pi_div_two] <;> norm_num

private def rateMax_w' : Fin 2 → Fin 4 → Σ _c : Fin 2, Fin 2
  | 0 => ![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩]
  | 1 => ![⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩]

private def rateMax_w : Fin 4 → Fin 4 → Σ _c : Fin 2, Fin 2
  | 0 => ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]
  | 1 => ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]
  | 2 => ![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩]
  | 3 => ![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]

private abbrev rateMax_F' : CircleCodeFamily rateMax_K where
  n := 4
  n_pos := by norm_num
  M := 2
  M_pos := by norm_num
  wordIndex := rateMax_w'
  wordIndex_inj := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · have h0 := congrFun hij 0; simp [rateMax_w'] at h0
    · have h0 := congrFun hij 0; simp [rateMax_w'] at h0
    · rfl

private abbrev rateMax_F : CircleCodeFamily rateMax_K where
  n := 4
  n_pos := by norm_num
  M := 4
  M_pos := by norm_num
  wordIndex := rateMax_w
  wordIndex_inj := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | (have h1 := congrFun hij 1; have h2 := congrFun hij 2; have h3 := congrFun hij 3;
          simp [rateMax_w] at h1 h2 h3)

private lemma rateMax_eop0 (F : CircleCodeFamily rateMax_K) :
    avgEOP F.toNmCode 1 1 1 = 0 := by
  classical
  rw [avgEOP_eq_sum_ite]
  have hzero : ∀ i : Fin F.M,
      (if codewordEnergy F.toNmCode 1 1 i < 1 then (1 : ℝ) else 0) = 0 := by
    intro i
    refine ite_eq_right ?_
    rw [codewordEnergy_def]
    simp_rw [CircleConstellation.norm_symbol]
    have hA : ∀ c : Fin 2, 1 ≤ rateMax_K.A c := fun c ↦ by fin_cases c <;> norm_num
    have hsum : 1 ≤ ∑ m : Fin F.n, rateMax_K.A (F.wordIndex i m).1 ^ 2 := by
      let m0 : Fin F.n := ⟨0, F.n_pos⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m0)]
      have h0 : 1 ≤ rateMax_K.A (F.wordIndex i m0).1 ^ 2 := by
        have := hA (F.wordIndex i m0).1; nlinarith
      have hr : 0 ≤ ∑ m ∈ Finset.univ.erase m0, rateMax_K.A (F.wordIndex i m).1 ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    have h4 : 0 ≤ ∑ m : Fin F.n, rateMax_K.A (F.wordIndex i m).1 ^ 4 :=
      Finset.sum_nonneg fun _ _ ↦ pow_nonneg (rateMax_K.A_pos _).le 4
    linarith
  simp_rw [hzero]
  norm_num

/-- Counterexample showing `p_c = L_c / L` does not force `M' = L^n` or rate maximality:
`C = 2`, `L = ![2, 2]`, `n = 4`, `0 < ε < 1`, `E'` has `p_c = 1/2 = L_c / L` and `M' = 2`
(`R(E') = 1/4`) while `E` on the same constellation and channel parameters has `M = 4`
(`R(E) = 1/2`). -/
theorem exists_counterexample_rateMax_subcodebook :
    ∃ (E' E : CircleEDCode),
      E'.K = E.K ∧ E'.F.n = E.F.n ∧ E'.σ = E.σ ∧ E'.k₁ = E.k₁ ∧ E'.k₂ = E.k₂ ∧
        E'.ε = E.ε ∧ E'.B = E.B ∧ E'.δ = E.δ ∧
        E'.K.C = 2 ∧ (∀ c : Fin E'.K.C, E'.K.L c = 2) ∧
        E'.F.n = 4 ∧ E'.F.M = 2 ∧ E.F.M = 4 ∧
        0 < E'.ε ∧ E'.ε < 1 ∧
        (∀ c : Fin E'.K.C, E'.F.layerProb c = (E'.K.L c : ℝ) / E'.K.totalSymbols) ∧
        E'.F.IsLayerUniform ∧
        infoRate E'.F.toNmCode = 1 / 4 ∧ infoRate E.F.toNmCode = 1 / 2 ∧
        infoRate E'.F.toNmCode < infoRate E.F.toNmCode := by
  have hcount' : ∀ (i : Fin 2) (c : Fin 2) (ℓ : Fin 2),
      codewordCount rateMax_F'.toNmCode i (rateMax_K.symbol c ℓ) = 1 := by
    intro i c ℓ
    classical
    rw [codewordCount_def]
    have heq : (Finset.univ.filter fun m : Fin 4 ↦
          rateMax_F'.toNmCode.codeword i m = rateMax_K.symbol c ℓ) =
        Finset.univ.filter fun m : Fin 4 ↦ rateMax_w' i m = ⟨c, ℓ⟩ := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact rateMax_K.symbol_injective.eq_iff (a := rateMax_w' i m) (b := ⟨c, ℓ⟩)
    rw [heq]
    fin_cases i <;> fin_cases c <;> fin_cases ℓ <;> decide
  have hct' : ∀ (c : Fin 2) (ℓ : Fin 2),
      codeTypeReal rateMax_F'.toNmCode (rateMax_K.symbol c ℓ) = 1 / 4 := by
    intro c ℓ
    rw [codeTypeReal_def]
    simp_rw [codewordTypeReal_def, hcount']
    norm_num
  have htot : rateMax_K.totalSymbols = 4 := by
    rw [CircleConstellation.totalSymbols_def]
    change ∑ _c : Fin 2, 2 = 4
    norm_num
  have hp' : ∀ c : Fin 2,
      rateMax_F'.layerProb c = (rateMax_K.L c : ℝ) / rateMax_K.totalSymbols := by
    intro c
    rw [CircleCodeFamily.layerProb_def]
    change ∑ ℓ : Fin 2, codeTypeReal rateMax_F'.toNmCode (rateMax_K.symbol c ℓ) =
      (2 : ℝ) / rateMax_K.totalSymbols
    rw [Fin.sum_univ_two, hct' c 0, hct' c 1, htot]
    norm_num
  have hLU' : rateMax_F'.IsLayerUniform := by
    intro c ℓ
    rw [hct' c ℓ, hp' c, htot]
    change (1 / 4 : ℝ) = ((2 : ℝ) / 4) / 2
    norm_num
  have hR' : infoRate rateMax_F'.toNmCode = 1 / 4 := by
    rw [infoRate_def]; norm_num [Real.logb_self_eq_one]
  have hR : infoRate rateMax_F.toNmCode = 1 / 2 := by
    rw [infoRate_def]
    have hlog4 : Real.logb 2 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      norm_num
    simp [hlog4]; norm_num
  let ε0 : ℝ := max (avgDEP rateMax_F'.toNmCode 1) (avgDEP rateMax_F.toNmCode 1)
  have hε0_pos : 0 < ε0 :=
    lt_of_lt_of_le (zero_lt_avgDEP_circle rateMax_F' one_pos) (le_max_left _ _)
  have hε0_lt1 : ε0 < 1 :=
    max_lt (avgDEP_circle_lt_one rateMax_F' one_pos) (avgDEP_circle_lt_one rateMax_F one_pos)
  refine ⟨{
    K := rateMax_K
    F := rateMax_F'
    σ := 1
    σ_pos := one_pos
    k₁ := 1
    k₁_pos := one_pos
    k₂ := 1
    k₂_pos := one_pos
    ε := ε0
    ε_nonneg := hε0_pos.le
    ε_le_one := hε0_lt1.le
    B := 1
    δ := 0
    δ_nonneg := le_rfl
    δ_le_one := zero_le_one
    avgDEP_le := le_max_left _ _
    avgEOP_le := (rateMax_eop0 rateMax_F').le }, {
    K := rateMax_K
    F := rateMax_F
    σ := 1
    σ_pos := one_pos
    k₁ := 1
    k₁_pos := one_pos
    k₂ := 1
    k₂_pos := one_pos
    ε := ε0
    ε_nonneg := hε0_pos.le
    ε_le_one := hε0_lt1.le
    B := 1
    δ := 0
    δ_nonneg := le_rfl
    δ_le_one := zero_le_one
    avgDEP_le := le_max_right _ _
    avgEOP_le := (rateMax_eop0 rateMax_F).le },
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, fun _ ↦ rfl, rfl, rfl, rfl, hε0_pos, hε0_lt1,
    hp', hLU', hR', hR, by linarith⟩

end Papers.arxiv_2211_05873

end
