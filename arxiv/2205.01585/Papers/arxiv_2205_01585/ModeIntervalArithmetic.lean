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

public import Papers.arxiv_2205_01585.DispersionModes

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Rigorous Wavenumber Bounds and Certified Interval Arithmetic for Modes `{2, 4}`

Rigorous enclosures for the first two even dimensionless wavenumbers $u_2$ and $u_4$, together with
computable scale-$10^4$ integer interval arithmetic certifying the signs of the dimensionless cubic
brackets governing $\mathcal{A}(4, 2, 2)$ and $\mathcal{A}(4, 2, 4)$ in Panayotaros and
Vargas-Magaña, *Water wave problem with inclined walls* (`arXiv:2205.01585v2`), §3.1, proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_01585.scaledWavenumber_two_bounds`,
  `Papers.arxiv_2205_01585.scaledWavenumber_four_bounds`: tight enclosures
  $3\pi/4 < u_2 < 3\pi/4 + 0.05$ and $7\pi/4 < u_4 < 7\pi/4 + 0.01$.
- `Papers.arxiv_2205_01585.twoModeIpPair`, `Papers.arxiv_2205_01585.twoModeIpPair_def`,
  `Papers.arxiv_2205_01585.twoModeIpp424`, `Papers.arxiv_2205_01585.twoModeIpp424_def`:
  dimensionless closed-form algebraic combinations for the $\{2, 4\}$ cubic overlap integrals.
- `Papers.arxiv_2205_01585.twoModeA422_bracket_pos`,
  `Papers.arxiv_2205_01585.twoModeA424_bracket_neg`: interval-certified positivity and
  negativity of the dimensionless $\mathcal{A}(4, 2, 2)$ and $\mathcal{A}(4, 2, 4)$ brackets.

## Source correspondence

- `Beach-Model-1-May19-2022-Text.tex`, §3.1 (, lines 1510--1600).

## Formalization Notes

None in this module; the sign certificates exported here underpin the disproof of Equation `(3.3)`
in `TwoModeTruncation.lean`.
-/

public section

namespace Papers.arxiv_2205_01585

/-! ### Computable integer-scaled interval arithmetic (scale `10000`) -/

private def ivAdd (u v : ℤ × ℤ) : ℤ × ℤ := (u.1 + v.1, u.2 + v.2)
private def ivSub (u v : ℤ × ℤ) : ℤ × ℤ := (u.1 - v.2, u.2 - v.1)
private def ivNeg (u : ℤ × ℤ) : ℤ × ℤ := (-u.2, -u.1)
private def ivScale (k : ℤ) (u : ℤ × ℤ) : ℤ × ℤ :=
  if 0 ≤ k then (k * u.1, k * u.2) else (k * u.2, k * u.1)

private def ivMul (u v : ℤ × ℤ) : ℤ × ℤ :=
  let a := u.1 * v.1; let b := u.1 * v.2; let c := u.2 * v.1; let d := u.2 * v.2
  (min (min a b) (min c d) / 10000, -((-max (max a b) (max c d)) / 10000))

private def ivInvPos (u : ℤ × ℤ) : ℤ × ℤ := (100000000 / u.2, -((-100000000) / u.1))

private def ivInv (u : ℤ × ℤ) : ℤ × ℤ :=
  if 0 < u.1 then ivInvPos u else let p := ivInvPos (-u.2, -u.1); (-p.2, -p.1)

private def ivDiv (u v : ℤ × ℤ) : ℤ × ℤ := ivMul u (ivInv v)
private def ivSq (u : ℤ × ℤ) : ℤ × ℤ := ivMul u u
private def ivOk (u : ℤ × ℤ) : Bool := decide (0 < u.1) || decide (u.2 < 0)

noncomputable section

open Filter Set
open scoped Real
open Real hiding pi

/-! ### Tight rigorous enclosures for `scaledWavenumber 2` and `scaledWavenumber 4` -/

private lemma strictMonoOn_of_hasDerivAt_pos {s : Set ℝ} (hs : Convex ℝ s) {f f' : ℝ → ℝ}
    (hd : ∀ x ∈ s, HasDerivAt f (f' x) x) (hp : ∀ x ∈ interior s, 0 < f' x) :
    StrictMonoOn f s :=
  strictMonoOn_of_deriv_pos hs (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    fun x hx ↦ by rw [(hd x (interior_subset hx)).deriv]; exact hp x hx

private lemma strictMonoOn_even_branch (j : ℕ) :
    StrictMonoOn (fun u ↦ tanh u + tan u) (Ioc (π / 2 + j * π) (π + j * π)) := by
  have hcos : ∀ u ∈ Ioc (π / 2 + j * π) (π + j * π), cos u ≠ 0 := fun u hu ↦ by
    have hsin := sin_pos_of_pos_of_lt_pi (x := u - j * π - π / 2)
      (by linarith [hu.1]) (by linarith [hu.2, pi_pos])
    rw [show u = (u - j * π - π / 2 + π / 2) + j * π by ring, cos_add_nat_mul_pi,
      cos_add_pi_div_two]
    exact mul_ne_zero (pow_ne_zero j (by norm_num)) (by linarith)
  exact strictMonoOn_of_hasDerivAt_pos (convex_Ioc _ _)
    (fun x hx ↦ (hasDerivAt_tanh x).add (hasDerivAt_tan (hcos x hx)))
    fun x hx ↦ add_pos (div_pos one_pos (sq_pos_of_pos (cosh_pos x)))
      (div_pos one_pos (sq_pos_of_ne_zero (hcos x (interior_subset hx))))

private lemma x_lt_tan_of_mem_Ioo {x : ℝ} (hx0 : 0 < x) (hxpi : x < π / 2) : x < tan x := by
  have hcos : ∀ t ∈ Icc 0 x, cos t ≠ 0 := fun t ht ↦
    (cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], lt_of_le_of_lt ht.2 hxpi⟩).ne'
  have hmono : StrictMonoOn (fun t ↦ tan t - t) (Icc 0 x) :=
    strictMonoOn_of_hasDerivAt_pos (convex_Icc 0 x)
      (fun t ht ↦ (hasDerivAt_tan (hcos t ht)).sub (hasDerivAt_id' t)) fun t ht ↦ by
        rw [interior_Icc] at ht
        have hct := hcos t (Ioo_subset_Icc_self ht)
        rw [show 1 / cos t ^ 2 - 1 = sin t ^ 2 / cos t ^ 2 by
          field_simp [hct]; linarith [sin_sq_add_cos_sq t]]
        exact div_pos (sq_pos_of_pos (sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, hxpi])))
          (sq_pos_of_ne_zero hct)
  have hlt := hmono (left_mem_Icc.mpr hx0.le) (right_mem_Icc.mpr hx0.le) hx0
  simp only [tan_zero, sub_zero] at hlt; linarith

private lemma one_sub_two_div_exp_eq_tanh (x : ℝ) : 1 - 2 / (exp (2 * x) + 1) = tanh x := by
  have he : exp (2 * x) = exp x * exp x := by rw [two_mul, exp_add]
  rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, exp_neg]
  field_simp [exp_ne_zero x, (by positivity : exp (2 * x) + 1 ≠ 0)]; rw [he]; ring

private lemma scaledWavenumber_even_lt_of_exp (j : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < π / 4)
    (hexp : 1 / δ < exp (2 * ((j : ℝ) * π + 3 * π / 4 + δ))) :
    scaledWavenumber (2 * j + 2) < j * π + 3 * π / 4 + δ := by
  set u₀ : ℝ := j * π + 3 * π / 4 + δ
  have hspec := scaledWavenumber_even_spec j
  have hcos_δ : cos δ ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩).ne'
  have hsin_δ : 0 < sin δ := sin_pos_of_pos_of_lt_pi hδ0 (by linarith [pi_pos])
  have hcos_pos : 0 < cos δ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have htan_δ := x_lt_tan_of_mem_Ioo hδ0 (by linarith [pi_pos])
  have htan_sub : tan (δ - π / 4) = (tan δ - 1) / (1 + tan δ) := by
    rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos, sin_sub, cos_sub, sin_pi_div_four, cos_pi_div_four]
    field_simp [hcos_δ, (by positivity : sqrt 2 ≠ 0), (by linarith : cos δ + sin δ ≠ 0)]
  have htan_u₀ : 1 - 2 / (1 + δ) < tan u₀ := by
    rw [show u₀ = (δ - π / 4) + ((j + 1 : ℕ) : ℝ) * π by push_cast; dsimp [u₀]; ring,
      tan_add_nat_mul_pi, htan_sub,
      show (tan δ - 1) / (1 + tan δ) = 1 - 2 / (1 + tan δ) by
        field_simp [(by linarith : 1 + tan δ ≠ 0)]; ring]
    linarith [div_lt_div_of_pos_left two_pos (by linarith) (by linarith : 1 + δ < 1 + tan δ)]
  have htanh_u₀ : -(1 - 2 / (1 + δ)) < tanh u₀ := by
    rw [← one_sub_two_div_exp_eq_tanh]
    have hmul : 1 < exp (2 * u₀) * δ := (div_lt_iff₀ hδ0).mp hexp
    have h1 : 1 / (exp (2 * u₀) + 1) + 1 / (1 + δ) < 1 := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_lt_one (by positivity)]
      nlinarith [exp_pos (2 * u₀)]
    rw [show 2 / (exp (2 * u₀) + 1) = 2 * (1 / (exp (2 * u₀) + 1)) by ring,
      show 2 / (1 + δ) = 2 * (1 / (1 + δ)) by ring]
    linarith
  have hpos : tanh (scaledWavenumber (2 * j + 2)) + tan (scaledWavenumber (2 * j + 2)) <
      tanh u₀ + tan u₀ := by rw [hspec.2]; linarith
  have hu₀_mem : u₀ ∈ Ioc (π / 2 + j * π) (π + j * π) :=
    ⟨by dsimp [u₀]; linarith [pi_pos], by dsimp [u₀]; linarith [pi_pos]⟩
  exact ((strictMonoOn_even_branch j).lt_iff_lt ⟨hspec.1.1, hspec.1.2.le⟩ hu₀_mem).mp hpos

/-- Tight rigorous enclosure `3π/4 < u₂ < 3π/4 + 0.05`. -/
theorem scaledWavenumber_two_bounds :
    3 * π / 4 < scaledWavenumber 2 ∧ scaledWavenumber 2 < 3 * π / 4 + 1 / 20 := by
  refine ⟨by simpa using (scaledWavenumber_even_mem 0).1, ?_⟩
  have hsum := sum_le_exp_of_nonneg (x := (46 : ℝ) / 10) (by norm_num) 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
  have hexp : 1 / (1 / 20 : ℝ) < exp (2 * ((0 : ℕ) * π + 3 * π / 4 + 1 / 20)) := by
    norm_num at hsum ⊢; exact lt_trans (by linarith) (exp_lt_exp.mpr (by linarith [pi_gt_three]))
  simpa using scaledWavenumber_even_lt_of_exp 0 (by norm_num) (by linarith [pi_gt_three]) hexp

/-- Tight rigorous enclosure `7π/4 < u₄ < 7π/4 + 0.01`. -/
theorem scaledWavenumber_four_bounds :
    7 * π / 4 < scaledWavenumber 4 ∧ scaledWavenumber 4 < 7 * π / 4 + 1 / 100 := by
  refine ⟨by have h := (scaledWavenumber_even_mem 1).1; push_cast at h; linarith, ?_⟩
  have hsum := sum_le_exp_of_nonneg (x := (104 : ℝ) / 10) (by norm_num) 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
  have hexp : 1 / (1 / 100 : ℝ) < exp (2 * ((1 : ℕ) * π + 3 * π / 4 + 1 / 100)) := by
    norm_num at hsum ⊢; exact lt_trans (by linarith) (exp_lt_exp.mpr (by linarith [pi_gt_three]))
  have h := scaledWavenumber_even_lt_of_exp 1 (by norm_num) (by linarith [pi_gt_three]) hexp
  push_cast at h; linarith

/-! ### Interval enclosure lemmas and dimensionless `{2, 4}` bracket certificates -/

private def InIv (u : ℤ × ℤ) (x : ℝ) : Prop := (u.1 : ℝ) ≤ 10000 * x ∧ 10000 * x ≤ (u.2 : ℝ)

private lemma inIv_add {x y : ℝ} {u v : ℤ × ℤ} (hx : InIv u x) (hy : InIv v y) :
    InIv (ivAdd u v) (x + y) := by
  dsimp [InIv, ivAdd]; push_cast; exact ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩

private lemma inIv_sub {x y : ℝ} {u v : ℤ × ℤ} (hx : InIv u x) (hy : InIv v y) :
    InIv (ivSub u v) (x - y) := by
  dsimp [InIv, ivSub]; push_cast; exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

private lemma inIv_neg {x : ℝ} {u : ℤ × ℤ} (hx : InIv u x) : InIv (ivNeg u) (-x) := by
  dsimp [InIv, ivNeg]; push_cast; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

private lemma inIv_scale {k : ℤ} {x : ℝ} {u : ℤ × ℤ} (hx : InIv u x) :
    InIv (ivScale k u) ((k : ℝ) * x) := by
  dsimp [InIv, ivScale]; split_ifs with hk
  · have hkr : (0 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast; exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  · have hkr : (k : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hk
    push_cast; exact ⟨by nlinarith [hx.2], by nlinarith [hx.1]⟩

private lemma inIv_two {x : ℝ} {u : ℤ × ℤ} (hx : InIv u x) : InIv (ivScale 2 u) (2 * x) := by
  simpa using inIv_scale (k := 2) hx
private lemma inIv_four {x : ℝ} {u : ℤ × ℤ} (hx : InIv u x) : InIv (ivScale 4 u) (4 * x) := by
  simpa using inIv_scale (k := 4) hx
private lemma inIv_negTwo {x : ℝ} {u : ℤ × ℤ} (hx : InIv u x) :
    InIv (ivScale (-2) u) (-2 * x) := by simpa using inIv_scale (k := -2) hx

private lemma inIv_mul_pair {a b : ℤ} {c : ℝ} (hc : (a : ℝ) ≤ c ∧ c ≤ (b : ℝ)) (d : ℝ) :
    min ((a : ℝ) * d) ((b : ℝ) * d) ≤ c * d ∧ c * d ≤ max ((a : ℝ) * d) ((b : ℝ) * d) := by
  rcases le_total 0 d with hd | hd
  · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hc.1 hd),
      le_trans (mul_le_mul_of_nonneg_right hc.2 hd) (le_max_right _ _)⟩
  · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hc.2 hd),
      le_trans (mul_le_mul_of_nonpos_right hc.1 hd) (le_max_left _ _)⟩

private lemma inIv_mul {x y : ℝ} {u v : ℤ × ℤ} (hx : InIv u x) (hy : InIv v y) :
    InIv (ivMul u v) (x * y) := by
  dsimp [InIv, ivMul]
  set p1 := u.1 * v.1; set p2 := u.1 * v.2; set p3 := u.2 * v.1; set p4 := u.2 * v.2
  set lo := min (min p1 p2) (min p3 p4); set hi := max (max p1 p2) (max p3 p4)
  have h1 := inIv_mul_pair hx (10000 * y)
  have h2a := inIv_mul_pair hy (u.1 : ℝ)
  have h2b := inIv_mul_pair hy (u.2 : ℝ)
  simp_rw [mul_comm (10000 * y)] at h2a h2b
  rw [mul_comm (v.1 : ℝ) (u.1 : ℝ), mul_comm (v.2 : ℝ) (u.1 : ℝ)] at h2a
  rw [mul_comm (v.1 : ℝ) (u.2 : ℝ), mul_comm (v.2 : ℝ) (u.2 : ℝ)] at h2b
  have hlo : (lo : ℝ) ≤ 10000 * (10000 * (x * y)) := by
    have h := le_trans (min_le_min h2a.1 h2b.1) h1.1
    dsimp [lo, p1, p2, p3, p4]; push_cast; linarith
  have hhi : 10000 * (10000 * (x * y)) ≤ (hi : ℝ) := by
    have h := le_trans h1.2 (max_le_max h2a.2 h2b.2)
    dsimp [hi, p1, p2, p3, p4]; push_cast; linarith
  have hdiv_lo : ((lo / 10000 : ℤ) : ℝ) * 10000 ≤ (lo : ℝ) := by
    have h1' : (10000 : ℤ) * (lo / 10000) ≤ lo := by
      linarith [Int.mul_ediv_add_emod lo 10000, Int.emod_nonneg lo (by norm_num : (10000 : ℤ) ≠ 0)]
    exact_mod_cast (by linarith : (lo / 10000) * (10000 : ℤ) ≤ lo)
  have hdiv_hi : (hi : ℝ) ≤ ((-((-hi) / 10000) : ℤ) : ℝ) * 10000 := by
    have h1' : (10000 : ℤ) * ((-hi) / 10000) ≤ -hi := by
      linarith [Int.mul_ediv_add_emod (-hi) 10000,
        Int.emod_nonneg (-hi) (by norm_num : (10000 : ℤ) ≠ 0)]
    exact_mod_cast (by linarith : hi ≤ (-((-hi) / 10000)) * (10000 : ℤ))
  exact ⟨by linarith, by linarith⟩

private lemma inIv_sq {x : ℝ} {u : ℤ × ℤ} (hx : InIv u x) : InIv (ivSq u) (x ^ 2) := by
  simpa [sq, ivSq] using inIv_mul hx hx
private lemma inIv_half {x : ℝ} {u : ℤ × ℤ} (hx : InIv u x) :
    InIv (ivMul (5000, 5000) u) ((1 / 2 : ℝ) * x) := inIv_mul (by norm_num [InIv]) hx
private lemma inIv_negHalf {x : ℝ} {u : ℤ × ℤ} (hx : InIv u x) :
    InIv (ivMul (-5000, -5000) u) (-(1 / 2 : ℝ) * x) := inIv_mul (by norm_num [InIv]) hx

private lemma inIv_invPos {y : ℝ} {u : ℤ × ℤ} (hu : 0 < u.1) (hy : InIv u y) :
    InIv (ivInvPos u) y⁻¹ := by
  dsimp [InIv, ivInvPos]
  have hu12 : u.1 ≤ u.2 := by exact_mod_cast (by linarith [hy.1, hy.2] : (u.1 : ℝ) ≤ u.2)
  have hu1 : (0 : ℝ) < u.1 := by exact_mod_cast hu
  have hy0 : 0 < y := by linarith [hy.1]
  have h1 : (100000000 / u.2 : ℤ) * u.2 ≤ 100000000 := by
    linarith [Int.mul_ediv_add_emod 100000000 u.2, Int.emod_nonneg 100000000 (by omega : u.2 ≠ 0)]
  have h2 : 100000000 ≤ (-((-100000000) / u.1) : ℤ) * u.1 := by
    linarith [Int.mul_ediv_add_emod (-100000000) u.1,
      Int.emod_nonneg (-100000000) (by omega : u.1 ≠ 0)]
  have hlo_nn : (0 : ℝ) ≤ ((100000000 / u.2 : ℤ) : ℝ) := by
    exact_mod_cast Int.ediv_nonneg (by norm_num) (by omega)
  have h1r : ((100000000 / u.2 : ℤ) : ℝ) * (u.2 : ℝ) ≤ 100000000 := by exact_mod_cast h1
  have h2r : (100000000 : ℝ) ≤ ((-((-100000000) / u.1) : ℤ) : ℝ) * (u.1 : ℝ) := by
    exact_mod_cast h2
  have hhi_nn : (0 : ℝ) ≤ ((-((-100000000) / u.1) : ℤ) : ℝ) := by nlinarith
  refine ⟨?_, ?_⟩
  · rw [le_mul_inv_iff₀ hy0]; nlinarith [mul_le_mul_of_nonneg_left hy.2 hlo_nn]
  · rw [mul_inv_le_iff₀ hy0]; nlinarith [mul_le_mul_of_nonneg_left hy.1 hhi_nn]

private lemma inIv_div {x y : ℝ} {u v : ℤ × ℤ} (hx : InIv u x) (hy : InIv v y)
    (hok : ivOk v = true) : InIv (ivDiv u v) (x / y) := by
  simp only [ivOk, Bool.or_eq_true, decide_eq_true_eq] at hok
  have hinv : InIv (ivInv v) y⁻¹ := by
    dsimp [ivInv]; split_ifs with hpos
    · exact inIv_invPos hpos hy
    · have hneg : v.2 < 0 := hok.resolve_left hpos
      have hp := inIv_invPos (y := -y) (u := (-v.2, -v.1)) (by omega) (inIv_neg hy)
      dsimp [InIv] at hp ⊢; rw [inv_neg] at hp; push_cast
      exact ⟨by linarith [hp.2], by linarith [hp.1]⟩
  simpa [ivDiv, div_eq_mul_inv] using inIv_mul hx hinv

private def rModeParams : Fin 8 → ℝ
  | 0 => scaledWavenumber 2
  | 1 => scaledWavenumber 4
  | 2 => cos (scaledWavenumber 2)
  | 3 => sin (scaledWavenumber 2)
  | 4 => tanh (scaledWavenumber 2)
  | 5 => cos (scaledWavenumber 4)
  | 6 => sin (scaledWavenumber 4)
  | 7 => tanh (scaledWavenumber 4)

private def qModeBounds : Fin 8 → ℤ × ℤ
  | 0 => (23560, 24070)
  | 1 => (54970, 55080)
  | 2 => (-7500, -7060)
  | 3 => (6700, 7080)
  | 4 => (9750, 10000)
  | 5 => (7060, 7150)
  | 6 => (-7080, -6990)
  | 7 => (9990, 10000)

private lemma rModeParams_mem_qModeBounds (i : Fin 8) : InIv (qModeBounds i) (rModeParams i) := by
  have hpi_lo : (31415 / 10000 : ℝ) < π := lt_of_eq_of_lt (by norm_num) pi_gt_d4
  have hpi_hi : π < (31416 / 10000 : ℝ) := lt_of_lt_of_eq pi_lt_d4 (by norm_num)
  have hq := scaledWavenumber_two_bounds; have hp := scaledWavenumber_four_bounds
  have hs2_lo : (14142 / 10000 : ℝ) < sqrt 2 := by rw [lt_sqrt (by norm_num)]; norm_num
  have hs2_hi : sqrt 2 < (14143 / 10000 : ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
  have htrig : ∀ δ : ℝ, 0 < δ → δ < 1 / 10 →
      0 < sin δ ∧ sin δ < δ ∧ 1 - δ ^ 2 / 2 ≤ cos δ ∧ cos δ ≤ 1 := fun δ h0 h10 ↦ by
    have hhalf : |sin (δ / 2)| ≤ |δ / 2| := abs_sin_le_abs
    have hsnn : 0 ≤ sin (δ / 2) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_gt_three])
    rw [abs_of_nonneg hsnn, abs_of_pos (by linarith)] at hhalf
    have hsq : sin (δ / 2) ^ 2 ≤ (δ / 2) ^ 2 := by nlinarith only [hhalf, hsnn]
    have h2 : cos δ = 1 - 2 * sin (δ / 2) ^ 2 := by
      have hc := cos_two_mul (δ / 2); rw [show 2 * (δ / 2) = δ by ring] at hc
      linarith only [hc, sin_sq_add_cos_sq (δ / 2)]
    exact ⟨sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_gt_three]), sin_lt h0,
      by linarith only [hsq, h2], cos_le_one δ⟩
  fin_cases i <;> dsimp [InIv, rModeParams, qModeBounds] <;>
    simp only [Int.cast_ofNat, Int.cast_neg]
  · exact ⟨by linarith only [hq.1, hpi_lo], by linarith only [hq.2, hpi_hi]⟩
  · exact ⟨by linarith only [hp.1, hpi_lo], by linarith only [hp.2, hpi_hi]⟩
  · set δ := scaledWavenumber 2 - 3 * π / 4
    have hδ0 : 0 < δ := by dsimp [δ]; linarith only [hq.1]
    have hδ1 : δ < 1 / 20 := by dsimp [δ]; linarith only [hq.2]
    obtain ⟨hsp, hsl, hcg, _⟩ := htrig δ hδ0 (by linarith only [hδ1])
    have hcs : cos (scaledWavenumber 2) = -(sqrt 2 / 2) * (cos δ + sin δ) := by
      rw [show scaledWavenumber 2 = 3 * π / 4 + δ by dsimp [δ]; ring, cos_add,
        show 3 * π / 4 = π - π / 4 by ring, cos_pi_sub, sin_pi_sub, cos_pi_div_four,
        sin_pi_div_four]; ring
    have hδsq : δ ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by nlinarith only [hδ0, hδ1]
    have h1 : (9987 / 10000 : ℝ) ≤ cos δ + sin δ := by linarith only [hcg, hsp, hδsq]
    have h2 : cos δ + sin δ ≤ 105 / 100 := by linarith only [hsl, hδ1, cos_le_one δ]
    rw [hcs]; exact ⟨by nlinarith only [hs2_hi, h1, h2], by nlinarith only [hs2_lo, h1, h2]⟩
  · set δ := scaledWavenumber 2 - 3 * π / 4
    have hδ0 : 0 < δ := by dsimp [δ]; linarith only [hq.1]
    have hδ1 : δ < 1 / 20 := by dsimp [δ]; linarith only [hq.2]
    obtain ⟨hsp, hsl, hcg, _⟩ := htrig δ hδ0 (by linarith only [hδ1])
    have hsn : sin (scaledWavenumber 2) = (sqrt 2 / 2) * (cos δ - sin δ) := by
      rw [show scaledWavenumber 2 = 3 * π / 4 + δ by dsimp [δ]; ring, sin_add,
        show 3 * π / 4 = π - π / 4 by ring, cos_pi_sub, sin_pi_sub, cos_pi_div_four,
        sin_pi_div_four]; ring
    have hδsq : δ ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by nlinarith only [hδ0, hδ1]
    have h1 : (948 / 1000 : ℝ) ≤ cos δ - sin δ := by linarith only [hcg, hsl, hδ1, hδsq]
    have h2 : cos δ - sin δ ≤ 1 := by linarith only [cos_le_one δ, hsp]
    rw [hsn]; exact ⟨by nlinarith only [hs2_lo, h1, h2], by nlinarith only [hs2_hi, h1, h2]⟩
  · have hsum := sum_le_exp_of_nonneg (x := (47 : ℝ) / 10) (by norm_num) 7
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum
    have hexp : (79 : ℝ) < exp (2 * scaledWavenumber 2) :=
      lt_trans (by linarith only [hsum])
        (exp_lt_exp.mpr (by linarith only [hq.1, hpi_lo] : (47 : ℝ) / 10 < 2 * scaledWavenumber 2))
    rw [← one_sub_two_div_exp_eq_tanh]
    have h2 := div_lt_div_of_pos_left two_pos (by norm_num : (0 : ℝ) < 80)
      (by linarith only [hexp] : (80 : ℝ) < exp (2 * scaledWavenumber 2) + 1)
    exact ⟨by linarith only [h2],
      by linarith only [div_pos two_pos (by positivity : 0 < exp (2 * scaledWavenumber 2) + 1)]⟩
  · set δ := scaledWavenumber 4 - 7 * π / 4
    have hδ0 : 0 < δ := by dsimp [δ]; linarith only [hp.1]
    have hδ1 : δ < 1 / 100 := by dsimp [δ]; linarith only [hp.2]
    obtain ⟨hsp, hsl, hcg, _⟩ := htrig δ hδ0 (by linarith only [hδ1])
    have hcs : cos (scaledWavenumber 4) = (sqrt 2 / 2) * (cos δ + sin δ) := by
      rw [show scaledWavenumber 4 = (2 : ℕ) * π + (δ - π / 4) by push_cast; dsimp [δ]; ring,
        add_comm, cos_add_nat_mul_pi, cos_sub, cos_pi_div_four, sin_pi_div_four]
      simp only [even_two, Even.neg_one_pow, one_mul]; ring
    have hδsq : δ ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by nlinarith only [hδ0, hδ1]
    have h1 : (999 / 1000 : ℝ) ≤ cos δ + sin δ := by linarith only [hcg, hsp, hδsq]
    have h2 : cos δ + sin δ ≤ 101 / 100 := by linarith only [hsl, hδ1, cos_le_one δ]
    rw [hcs]; exact ⟨by nlinarith only [hs2_lo, h1, h2], by nlinarith only [hs2_hi, h1, h2]⟩
  · set δ := scaledWavenumber 4 - 7 * π / 4
    have hδ0 : 0 < δ := by dsimp [δ]; linarith only [hp.1]
    have hδ1 : δ < 1 / 100 := by dsimp [δ]; linarith only [hp.2]
    obtain ⟨hsp, hsl, hcg, _⟩ := htrig δ hδ0 (by linarith only [hδ1])
    have hsn : sin (scaledWavenumber 4) = (sqrt 2 / 2) * (sin δ - cos δ) := by
      rw [show scaledWavenumber 4 = (2 : ℕ) * π + (δ - π / 4) by push_cast; dsimp [δ]; ring,
        add_comm, sin_add_nat_mul_pi, sin_sub, cos_pi_div_four, sin_pi_div_four]
      simp only [even_two, Even.neg_one_pow, one_mul]; ring
    have hδsq : δ ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by nlinarith only [hδ0, hδ1]
    have h1 : -(1001 / 1000 : ℝ) ≤ sin δ - cos δ := by linarith only [hsp, cos_le_one δ]
    have h2 : sin δ - cos δ ≤ -(989 / 1000) := by linarith only [hcg, hsl, hδ1, hδsq]
    rw [hsn]; exact ⟨by nlinarith only [hs2_hi, h1, h2], by nlinarith only [hs2_lo, h1, h2]⟩
  · have hsum := sum_le_exp_of_nonneg (x := (108 : ℝ) / 10) (by norm_num) 6
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum
    have hexp : (2000 : ℝ) < exp (2 * scaledWavenumber 4) :=
      lt_trans (by linarith only [hsum])
        (exp_lt_exp.mpr (by linarith only [hp.1, hpi_lo] : (108 : ℝ) / 10 < 2 * scaledWavenumber 4))
    rw [← one_sub_two_div_exp_eq_tanh]
    have h2 := div_lt_div_of_pos_left two_pos (by norm_num : (0 : ℝ) < 2000)
      (by linarith only [hexp] : (2000 : ℝ) < exp (2 * scaledWavenumber 4) + 1)
    exact ⟨by linarith only [h2],
      by linarith only [div_pos two_pos (by positivity : 0 < exp (2 * scaledWavenumber 4) + 1)]⟩

private def ivJEcos (u cu tu b cb sb : ℤ × ℤ) : ℤ × ℤ :=
  ivDiv (ivScale 2 (ivMul cu (ivAdd (ivMul (ivMul u tu) cb) (ivMul b sb))))
    (ivAdd (ivSq u) (ivSq b))
private def rJEcos (u cu tu b cb sb : ℝ) : ℝ :=
  2 * (cu * (u * tu * cb + b * sb)) / (u ^ 2 + b ^ 2)
private lemma inIv_JEcos {u cu tu b cb sb : ℝ} {ui cui tui bi cbi sbi : ℤ × ℤ}
    (hu : InIv ui u) (hcu : InIv cui cu) (htu : InIv tui tu)
    (hb : InIv bi b) (hcb : InIv cbi cb) (hsb : InIv sbi sb)
    (hd : ivOk (ivAdd (ivSq ui) (ivSq bi)) = true) :
    InIv (ivJEcos ui cui tui bi cbi sbi) (rJEcos u cu tu b cb sb) :=
  inIv_div (inIv_two (inIv_mul hcu (inIv_add (inIv_mul (inIv_mul hu htu) hcb) (inIv_mul hb hsb))))
    (inIv_add (inIv_sq hu) (inIv_sq hb)) hd

private def ivJEpsin (u cu tu b cb sb : ℤ × ℤ) : ℤ × ℤ :=
  ivDiv (ivScale 2 (ivMul cu (ivSub (ivMul u sb) (ivMul (ivMul b tu) cb))))
    (ivAdd (ivSq u) (ivSq b))
private def rJEpsin (u cu tu b cb sb : ℝ) : ℝ :=
  2 * (cu * (u * sb - b * tu * cb)) / (u ^ 2 + b ^ 2)
private lemma inIv_JEpsin {u cu tu b cb sb : ℝ} {ui cui tui bi cbi sbi : ℤ × ℤ}
    (hu : InIv ui u) (hcu : InIv cui cu) (htu : InIv tui tu)
    (hb : InIv bi b) (hcb : InIv cbi cb) (hsb : InIv sbi sb)
    (hd : ivOk (ivAdd (ivSq ui) (ivSq bi)) = true) :
    InIv (ivJEpsin ui cui tui bi cbi sbi) (rJEpsin u cu tu b cb sb) :=
  inIv_div (inIv_two (inIv_mul hcu (inIv_sub (inIv_mul hu hsb) (inIv_mul (inIv_mul hb htu) hcb))))
    (inIv_add (inIv_sq hu) (inIv_sq hb)) hd

private def ivIpPair (a ca sa ta b cb sb tb : ℤ × ℤ) : ℤ × ℤ :=
  let c2b := ivSub (ivSq cb) (ivSq sb); let s2b := ivScale 2 (ivMul sb cb)
  let cab := ivSub (ivMul ca cb) (ivMul sa sb); let sab := ivAdd (ivMul sa cb) (ivMul ca sb)
  let camb := ivAdd (ivMul ca cb) (ivMul sa sb); let samb := ivSub (ivMul sa cb) (ivMul ca sb)
  let sa2b := ivAdd (ivMul sa c2b) (ivMul ca s2b); let sam2b := ivSub (ivMul sa c2b) (ivMul ca s2b)
  let apb := ivAdd a b; let amb := ivSub a b
  let a2b := ivAdd a (ivScale 2 b); let am2b := ivSub a (ivScale 2 b)
  let t1 := ivMul (ivMul (5000, 5000) (ivMul ca (ivSq cb)))
    (ivSub (ivDiv (ivAdd (ivMul ta (ivAdd (10000, 10000) (ivSq tb))) (ivScale 2 tb)) a2b)
      (ivDiv (ivSub (ivMul ta (ivAdd (10000, 10000) (ivSq tb))) (ivScale 2 tb)) am2b))
  let t2 := ivMul (ivMul ca cb) (ivSub
    (ivDiv (ivAdd (ivMul (ivMul apb (ivAdd ta tb)) cb)
      (ivMul b (ivMul (ivAdd (10000, 10000) (ivMul ta tb)) sb))) (ivAdd (ivSq apb) (ivSq b)))
    (ivDiv (ivAdd (ivMul (ivMul amb (ivSub ta tb)) cb)
      (ivMul b (ivMul (ivSub (10000, 10000) (ivMul ta tb)) sb))) (ivAdd (ivSq amb) (ivSq b))))
  let t3 := ivNeg (ivMul (ivMul ca cb) (ivAdd
    (ivDiv (ivSub (ivMul (ivMul apb (ivAdd (10000, 10000) (ivMul ta tb))) sb)
      (ivMul b (ivMul (ivAdd ta tb) cb))) (ivAdd (ivSq apb) (ivSq b)))
    (ivDiv (ivSub (ivMul (ivMul amb (ivSub (10000, 10000) (ivMul ta tb))) sb)
      (ivMul b (ivMul (ivSub ta tb) cb))) (ivAdd (ivSq amb) (ivSq b)))))
  let t4 := ivMul (-5000, -5000) (ivJEpsin a ca ta (ivScale 2 b) c2b s2b)
  let t5 := ivNeg (ivDiv (ivMul (ivSq cb) (ivSub (ivMul (ivScale 2 b)
      (ivMul (ivAdd (10000, 10000) (ivSq tb)) sa)) (ivMul a (ivScale 2 (ivMul tb ca)))))
    (ivAdd (ivScale 4 (ivSq b)) (ivSq a)))
  let t6 := ivMul (-5000, -5000) (ivAdd (ivJEpsin b cb tb apb cab sab)
    (ivJEpsin b cb tb amb camb samb))
  let t7 := ivMul (5000, 5000) (ivSub (ivJEcos b cb tb amb camb samb)
    (ivJEcos b cb tb apb cab sab))
  let t8 := ivMul (5000, 5000) (ivSub (ivDiv sam2b am2b) (ivDiv sa2b a2b))
  ivMul (ivMul a b) (ivAdd (ivAdd (ivAdd t1 t2) (ivAdd t3 t4)) (ivAdd (ivAdd t5 t6) (ivAdd t7 t8)))

private def ivIpPairOk (a b : ℤ × ℤ) : Bool :=
  let apb := ivAdd a b; let amb := ivSub a b
  let a2b := ivAdd a (ivScale 2 b); let am2b := ivSub a (ivScale 2 b)
  ivOk a2b && ivOk am2b && ivOk (ivAdd (ivSq apb) (ivSq b)) && ivOk (ivAdd (ivSq amb) (ivSq b)) &&
    ivOk (ivAdd (ivSq a) (ivSq (ivScale 2 b))) && ivOk (ivAdd (ivScale 4 (ivSq b)) (ivSq a)) &&
    ivOk (ivAdd (ivSq b) (ivSq apb)) && ivOk (ivAdd (ivSq b) (ivSq amb))

/-- Closed-form algebraic combination evaluating the normalized derivative triple overlap integral
`(tildeC 1 n₁ * tildeC 1 n₂ ^ 2) * tripleIntegralDeriv 1 n₁ n₂ n₂` on trigonometric/hyperbolic
mode parameters. -/
def twoModeIpPair (a ca sa ta b cb sb tb : ℝ) : ℝ :=
  let jecos := fun u cu tu v cv sv : ℝ ↦ 2 * (cu * (u * tu * cv + v * sv)) / (u ^ 2 + v ^ 2)
  let jepsin := fun u cu tu v cv sv : ℝ ↦ 2 * (cu * (u * sv - v * tu * cv)) / (u ^ 2 + v ^ 2)
  let c2b := cb ^ 2 - sb ^ 2; let s2b := 2 * (sb * cb)
  let cab := ca * cb - sa * sb; let sab := sa * cb + ca * sb
  let camb := ca * cb + sa * sb; let samb := sa * cb - ca * sb
  let sa2b := sa * c2b + ca * s2b; let sam2b := sa * c2b - ca * s2b
  let apb := a + b; let amb := a - b; let a2b := a + 2 * b; let am2b := a - 2 * b
  let t1 := (1 / 2 : ℝ) * (ca * cb ^ 2) *
    ((ta * (1 + tb ^ 2) + 2 * tb) / a2b - (ta * (1 + tb ^ 2) - 2 * tb) / am2b)
  let t2 := (ca * cb) *
    (((apb * (ta + tb) * cb + b * ((1 + ta * tb) * sb)) / (apb ^ 2 + b ^ 2)) -
      ((amb * (ta - tb) * cb + b * ((1 - ta * tb) * sb)) / (amb ^ 2 + b ^ 2)))
  let t3 := -((ca * cb) *
    (((apb * (1 + ta * tb) * sb - b * ((ta + tb) * cb)) / (apb ^ 2 + b ^ 2)) +
      ((amb * (1 - ta * tb) * sb - b * ((ta - tb) * cb)) / (amb ^ 2 + b ^ 2))))
  let t4 := -(1 / 2 : ℝ) * jepsin a ca ta (2 * b) c2b s2b
  let t5 := -(cb ^ 2 * (2 * b * ((1 + tb ^ 2) * sa) - a * (2 * (tb * ca))) / (4 * b ^ 2 + a ^ 2))
  let t6 := -(1 / 2 : ℝ) * (jepsin b cb tb apb cab sab + jepsin b cb tb amb camb samb)
  let t7 := (1 / 2 : ℝ) * (jecos b cb tb amb camb samb - jecos b cb tb apb cab sab)
  let t8 := (1 / 2 : ℝ) * (sam2b / am2b - sa2b / a2b)
  (a * b) * ((t1 + t2 + (t3 + t4)) + (t5 + t6 + (t7 + t8)))

/-- Explicit formula unfolding `twoModeIpPair`. -/
theorem twoModeIpPair_def (a ca sa ta b cb sb tb : ℝ) :
    twoModeIpPair a ca sa ta b cb sb tb =
      let jecos := fun u cu tu v cv sv : ℝ ↦ 2 * (cu * (u * tu * cv + v * sv)) / (u ^ 2 + v ^ 2)
      let jepsin := fun u cu tu v cv sv : ℝ ↦
        2 * (cu * (u * sv - v * tu * cv)) / (u ^ 2 + v ^ 2)
      let c2b := cb ^ 2 - sb ^ 2; let s2b := 2 * (sb * cb)
      let cab := ca * cb - sa * sb; let sab := sa * cb + ca * sb
      let camb := ca * cb + sa * sb; let samb := sa * cb - ca * sb
      let sa2b := sa * c2b + ca * s2b; let sam2b := sa * c2b - ca * s2b
      let apb := a + b; let amb := a - b; let a2b := a + 2 * b; let am2b := a - 2 * b
      let t1 := (1 / 2 : ℝ) * (ca * cb ^ 2) *
        ((ta * (1 + tb ^ 2) + 2 * tb) / a2b - (ta * (1 + tb ^ 2) - 2 * tb) / am2b)
      let t2 := (ca * cb) *
        (((apb * (ta + tb) * cb + b * ((1 + ta * tb) * sb)) / (apb ^ 2 + b ^ 2)) -
          ((amb * (ta - tb) * cb + b * ((1 - ta * tb) * sb)) / (amb ^ 2 + b ^ 2)))
      let t3 := -((ca * cb) *
        (((apb * (1 + ta * tb) * sb - b * ((ta + tb) * cb)) / (apb ^ 2 + b ^ 2)) +
          ((amb * (1 - ta * tb) * sb - b * ((ta - tb) * cb)) / (amb ^ 2 + b ^ 2))))
      let t4 := -(1 / 2 : ℝ) * jepsin a ca ta (2 * b) c2b s2b
      let t5 := -(cb ^ 2 * (2 * b * ((1 + tb ^ 2) * sa) - a * (2 * (tb * ca))) /
        (4 * b ^ 2 + a ^ 2))
      let t6 := -(1 / 2 : ℝ) * (jepsin b cb tb apb cab sab + jepsin b cb tb amb camb samb)
      let t7 := (1 / 2 : ℝ) * (jecos b cb tb amb camb samb - jecos b cb tb apb cab sab)
      let t8 := (1 / 2 : ℝ) * (sam2b / am2b - sa2b / a2b)
      (a * b) * ((t1 + t2 + (t3 + t4)) + (t5 + t6 + (t7 + t8))) := by rfl

private lemma inIv_ipPair {a ca sa ta b cb sb tb : ℝ} {ai cai sai tai bi cbi sbi tbi : ℤ × ℤ}
    (ha : InIv ai a) (hca : InIv cai ca) (hsa : InIv sai sa) (hta : InIv tai ta)
    (hb : InIv bi b) (hcb : InIv cbi cb) (hsb : InIv sbi sb) (htb : InIv tbi tb)
    (hok : ivIpPairOk ai bi = true) :
    InIv (ivIpPair ai cai sai tai bi cbi sbi tbi) (twoModeIpPair a ca sa ta b cb sb tb) := by
  simp only [ivIpPairOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hd1, hd2⟩, hd3⟩, hd4⟩, hd5⟩, hd6⟩, hd7⟩, hd8⟩ := hok
  have h1 : InIv (10000, 10000) 1 := by norm_num [InIv]
  have hc2b := inIv_sub (inIv_sq hcb) (inIv_sq hsb)
  have hs2b := inIv_two (inIv_mul hsb hcb)
  have hcab := inIv_sub (inIv_mul hca hcb) (inIv_mul hsa hsb)
  have hsab := inIv_add (inIv_mul hsa hcb) (inIv_mul hca hsb)
  have hcamb := inIv_add (inIv_mul hca hcb) (inIv_mul hsa hsb)
  have hsamb := inIv_sub (inIv_mul hsa hcb) (inIv_mul hca hsb)
  have hsa2b := inIv_add (inIv_mul hsa hc2b) (inIv_mul hca hs2b)
  have hsam2b := inIv_sub (inIv_mul hsa hc2b) (inIv_mul hca hs2b)
  have hapb := inIv_add ha hb; have hamb := inIv_sub ha hb
  have ha2b := inIv_add ha (inIv_two hb); have ham2b := inIv_sub ha (inIv_two hb)
  have ht1 := inIv_mul (inIv_half (inIv_mul hca (inIv_sq hcb))) (inIv_sub
    (inIv_div (inIv_add (inIv_mul hta (inIv_add h1 (inIv_sq htb))) (inIv_two htb)) ha2b hd1)
    (inIv_div (inIv_sub (inIv_mul hta (inIv_add h1 (inIv_sq htb))) (inIv_two htb)) ham2b hd2))
  have ht2 := inIv_mul (inIv_mul hca hcb) (inIv_sub
    (inIv_div (inIv_add (inIv_mul (inIv_mul hapb (inIv_add hta htb)) hcb)
      (inIv_mul hb (inIv_mul (inIv_add h1 (inIv_mul hta htb)) hsb)))
      (inIv_add (inIv_sq hapb) (inIv_sq hb)) hd3)
    (inIv_div (inIv_add (inIv_mul (inIv_mul hamb (inIv_sub hta htb)) hcb)
      (inIv_mul hb (inIv_mul (inIv_sub h1 (inIv_mul hta htb)) hsb)))
      (inIv_add (inIv_sq hamb) (inIv_sq hb)) hd4))
  have ht3 := inIv_neg (inIv_mul (inIv_mul hca hcb) (inIv_add
    (inIv_div (inIv_sub (inIv_mul (inIv_mul hapb (inIv_add h1 (inIv_mul hta htb))) hsb)
      (inIv_mul hb (inIv_mul (inIv_add hta htb) hcb)))
      (inIv_add (inIv_sq hapb) (inIv_sq hb)) hd3)
    (inIv_div (inIv_sub (inIv_mul (inIv_mul hamb (inIv_sub h1 (inIv_mul hta htb))) hsb)
      (inIv_mul hb (inIv_mul (inIv_sub hta htb) hcb)))
      (inIv_add (inIv_sq hamb) (inIv_sq hb)) hd4)))
  have ht4 := inIv_negHalf (inIv_JEpsin ha hca hta (inIv_two hb) hc2b hs2b hd5)
  have ht5 := inIv_neg (inIv_div (inIv_mul (inIv_sq hcb) (inIv_sub
    (inIv_mul (inIv_two hb) (inIv_mul (inIv_add h1 (inIv_sq htb)) hsa))
    (inIv_mul ha (inIv_two (inIv_mul htb hca)))))
    (inIv_add (inIv_four (inIv_sq hb)) (inIv_sq ha)) hd6)
  have ht6 := inIv_negHalf (inIv_add (inIv_JEpsin hb hcb htb hapb hcab hsab hd7)
    (inIv_JEpsin hb hcb htb hamb hcamb hsamb hd8))
  have ht7 := inIv_half (inIv_sub (inIv_JEcos hb hcb htb hamb hcamb hsamb hd8)
    (inIv_JEcos hb hcb htb hapb hcab hsab hd7))
  have ht8 := inIv_half (inIv_sub (inIv_div hsam2b ham2b hd2) (inIv_div hsa2b ha2b hd1))
  exact inIv_mul (inIv_mul ha hb) (inIv_add (inIv_add (inIv_add ht1 ht2) (inIv_add ht3 ht4))
    (inIv_add (inIv_add ht5 ht6) (inIv_add ht7 ht8)))

private def ivIpp424 (q cq sq_ tq p cp sp tp : ℤ × ℤ) : ℤ × ℤ :=
  let c2p := ivSub (ivSq cp) (ivSq sp); let s2p := ivScale 2 (ivMul sp cp)
  let s2pq := ivAdd (ivMul s2p cq) (ivMul c2p sq_)
  let s2pmq := ivSub (ivMul s2p cq) (ivMul c2p sq_)
  let p2q := ivAdd (ivScale 2 p) q; let pm2q := ivSub (ivScale 2 p) q
  let r2 := ivMul (ivMul (5000, 5000) (ivMul (ivSq cp) cq))
    (ivAdd (ivDiv (ivAdd (ivScale 2 tp) (ivMul tq (ivAdd (10000, 10000) (ivSq tp)))) p2q)
      (ivDiv (ivSub (ivScale 2 tp) (ivMul tq (ivAdd (10000, 10000) (ivSq tp)))) pm2q))
  let r3 := ivDiv (ivMul (ivSq cp) (ivAdd (ivMul (ivScale 2 p) (ivScale 2 (ivMul tp cq)))
      (ivMul q (ivMul (ivAdd (10000, 10000) (ivSq tp)) sq_)))) (ivAdd (ivScale 4 (ivSq p)) (ivSq q))
  let r4 := ivMul (5000, 5000) (ivNeg (ivJEcos q cq tq (ivScale 2 p) c2p s2p))
  let r5 := ivMul (-5000, -5000) (ivAdd (ivDiv s2pq p2q) (ivDiv s2pmq pm2q))
  ivMul (ivSq p) (ivAdd (ivAdd r2 r3) (ivAdd r4 r5))

private def ivIpp424Ok (q p : ℤ × ℤ) : Bool :=
  ivOk (ivAdd (ivScale 2 p) q) && ivOk (ivSub (ivScale 2 p) q) &&
    ivOk (ivAdd (ivScale 4 (ivSq p)) (ivSq q)) && ivOk (ivAdd (ivSq q) (ivSq (ivScale 2 p)))

/-- Closed-form algebraic combination evaluating the normalized second-derivative triple overlap
integral `(tildeC 1 4 ^ 2 * tildeC 1 2) * tripleIntegralSecondDeriv 1 4 2 4` on
trigonometric/hyperbolic mode parameters. -/
def twoModeIpp424 (q cq sq_ tq p cp sp tp : ℝ) : ℝ :=
  let jecos := fun u cu tu v cv sv : ℝ ↦ 2 * (cu * (u * tu * cv + v * sv)) / (u ^ 2 + v ^ 2)
  let c2p := cp ^ 2 - sp ^ 2; let s2p := 2 * (sp * cp)
  let s2pq := s2p * cq + c2p * sq_; let s2pmq := s2p * cq - c2p * sq_
  let p2q := 2 * p + q; let pm2q := 2 * p - q
  let r2 := (1 / 2 : ℝ) * (cp ^ 2 * cq) *
    ((2 * tp + tq * (1 + tp ^ 2)) / p2q + (2 * tp - tq * (1 + tp ^ 2)) / pm2q)
  let r3 :=
    cp ^ 2 * (2 * p * (2 * (tp * cq)) + q * ((1 + tp ^ 2) * sq_)) / (4 * p ^ 2 + q ^ 2)
  let r4 := (1 / 2 : ℝ) * -(jecos q cq tq (2 * p) c2p s2p)
  let r5 := -(1 / 2 : ℝ) * (s2pq / p2q + s2pmq / pm2q)
  p ^ 2 * ((r2 + r3) + (r4 + r5))

/-- Explicit formula unfolding `twoModeIpp424`. -/
theorem twoModeIpp424_def (q cq sq_ tq p cp sp tp : ℝ) :
    twoModeIpp424 q cq sq_ tq p cp sp tp =
      let jecos := fun u cu tu v cv sv : ℝ ↦ 2 * (cu * (u * tu * cv + v * sv)) / (u ^ 2 + v ^ 2)
      let c2p := cp ^ 2 - sp ^ 2; let s2p := 2 * (sp * cp)
      let s2pq := s2p * cq + c2p * sq_; let s2pmq := s2p * cq - c2p * sq_
      let p2q := 2 * p + q; let pm2q := 2 * p - q
      let r2 := (1 / 2 : ℝ) * (cp ^ 2 * cq) *
        ((2 * tp + tq * (1 + tp ^ 2)) / p2q + (2 * tp - tq * (1 + tp ^ 2)) / pm2q)
      let r3 :=
        cp ^ 2 * (2 * p * (2 * (tp * cq)) + q * ((1 + tp ^ 2) * sq_)) / (4 * p ^ 2 + q ^ 2)
      let r4 := (1 / 2 : ℝ) * -(jecos q cq tq (2 * p) c2p s2p)
      let r5 := -(1 / 2 : ℝ) * (s2pq / p2q + s2pmq / pm2q)
      p ^ 2 * ((r2 + r3) + (r4 + r5)) := by rfl

private lemma inIv_ipp424 {q cq sq_ tq p cp sp tp : ℝ} {qi cqi sqi tqi pi cpi spi tpi : ℤ × ℤ}
    (hq : InIv qi q) (hcq : InIv cqi cq) (hsq : InIv sqi sq_) (htq : InIv tqi tq)
    (hp : InIv pi p) (hcp : InIv cpi cp) (hsp : InIv spi sp) (htp : InIv tpi tp)
    (hok : ivIpp424Ok qi pi = true) :
    InIv (ivIpp424 qi cqi sqi tqi pi cpi spi tpi) (twoModeIpp424 q cq sq_ tq p cp sp tp) := by
  simp only [ivIpp424Ok, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hd1, hd2⟩, hd3⟩, hd4⟩ := hok
  have h1 : InIv (10000, 10000) 1 := by norm_num [InIv]
  have hc2p := inIv_sub (inIv_sq hcp) (inIv_sq hsp)
  have hs2p := inIv_two (inIv_mul hsp hcp)
  have hs2pq := inIv_add (inIv_mul hs2p hcq) (inIv_mul hc2p hsq)
  have hs2pmq := inIv_sub (inIv_mul hs2p hcq) (inIv_mul hc2p hsq)
  have hp2q := inIv_add (inIv_two hp) hq; have hpm2q := inIv_sub (inIv_two hp) hq
  have hr2 := inIv_mul (inIv_half (inIv_mul (inIv_sq hcp) hcq)) (inIv_add
    (inIv_div (inIv_add (inIv_two htp) (inIv_mul htq (inIv_add h1 (inIv_sq htp)))) hp2q hd1)
    (inIv_div (inIv_sub (inIv_two htp) (inIv_mul htq (inIv_add h1 (inIv_sq htp)))) hpm2q hd2))
  have hr3 := inIv_div (inIv_mul (inIv_sq hcp) (inIv_add
    (inIv_mul (inIv_two hp) (inIv_two (inIv_mul htp hcq)))
    (inIv_mul hq (inIv_mul (inIv_add h1 (inIv_sq htp)) hsq))))
    (inIv_add (inIv_four (inIv_sq hp)) (inIv_sq hq)) hd3
  have hr4 := inIv_half (inIv_neg (inIv_JEcos hq hcq htq (inIv_two hp) hc2p hs2p hd4))
  have hr5 := inIv_negHalf (inIv_add (inIv_div hs2pq hp2q hd1) (inIv_div hs2pmq hpm2q hd2))
  exact inIv_mul (inIv_sq hp) (inIv_add (inIv_add hr2 hr3) (inIv_add hr4 hr5))

private def ivA422 (b : Fin 8 → ℤ × ℤ) : ℤ × ℤ :=
  let q := b 0; let p := b 1; let cq := b 2; let sq_ := b 3; let tq := b 4
  let cp := b 5; let sp := b 6; let tp := b 7
  ivSub (ivMul (ivAdd (ivMul p tp) (ivScale 2 (ivMul q tq))) (ivIpPair p cp sp tp q cq sq_ tq))
    (ivScale 2 (ivMul (ivMul q tq) (ivMul (ivScale (-2) (ivMul p sp)) (ivScale 4 (ivSq cq)))))

private def rA422 (r : Fin 8 → ℝ) : ℝ :=
  let q := r 0; let p := r 1; let cq := r 2; let sq_ := r 3; let tq := r 4
  let cp := r 5; let sp := r 6; let tp := r 7
  (p * tp + 2 * (q * tq)) * twoModeIpPair p cp sp tp q cq sq_ tq -
    2 * ((q * tq) * ((-2 * (p * sp)) * (4 * cq ^ 2)))

private lemma inIv_A422 : InIv (ivA422 qModeBounds) (rA422 rModeParams) := by
  have hb := rModeParams_mem_qModeBounds
  exact inIv_sub (inIv_mul (inIv_add (inIv_mul (hb 1) (hb 7)) (inIv_two (inIv_mul (hb 0) (hb 4))))
      (inIv_ipPair (hb 1) (hb 5) (hb 6) (hb 7) (hb 0) (hb 2) (hb 3) (hb 4) (by decide)))
    (inIv_two (inIv_mul (inIv_mul (hb 0) (hb 4))
      (inIv_mul (inIv_negTwo (inIv_mul (hb 1) (hb 6))) (inIv_four (inIv_sq (hb 2))))))

private def ivA424 (b : Fin 8 → ℤ × ℤ) : ℤ × ℤ :=
  ivSub (ivMul (ivMul (b 1) (b 7)) (ivIpPair (b 0) (b 2) (b 3) (b 4) (b 1) (b 5) (b 6) (b 7)))
    (ivMul (ivMul (b 0) (b 4)) (ivIpp424 (b 0) (b 2) (b 3) (b 4) (b 1) (b 5) (b 6) (b 7)))

private def rA424 (r : Fin 8 → ℝ) : ℝ :=
  (r 1 * r 7) * twoModeIpPair (r 0) (r 2) (r 3) (r 4) (r 1) (r 5) (r 6) (r 7) -
    (r 0 * r 4) * twoModeIpp424 (r 0) (r 2) (r 3) (r 4) (r 1) (r 5) (r 6) (r 7)

private lemma inIv_A424 : InIv (ivA424 qModeBounds) (rA424 rModeParams) := by
  have hb := rModeParams_mem_qModeBounds
  exact inIv_sub
    (inIv_mul (inIv_mul (hb 1) (hb 7))
      (inIv_ipPair (hb 0) (hb 2) (hb 3) (hb 4) (hb 1) (hb 5) (hb 6) (hb 7) (by decide)))
    (inIv_mul (inIv_mul (hb 0) (hb 4))
      (inIv_ipp424 (hb 0) (hb 2) (hb 3) (hb 4) (hb 1) (hb 5) (hb 6) (hb 7) (by decide)))

/-- Interval-certified positivity of the dimensionless cubic bracket proportional to
`interactionA 1 1 4 2 2`. -/
theorem twoModeA422_bracket_pos :
    let q := scaledWavenumber 2
    let p := scaledWavenumber 4
    0 < (p * tanh p + 2 * (q * tanh q)) *
          twoModeIpPair p (cos p) (sin p) (tanh p) q (cos q) (sin q) (tanh q) -
        2 * ((q * tanh q) * ((-2 * (p * sin p)) * (4 * cos q ^ 2))) := by
  have hiv := inIv_A422
  have hpos : (0 : ℤ) < (ivA422 qModeBounds).1 := by decide
  have hr : 0 < rA422 rModeParams := by
    have : (0 : ℝ) < ((ivA422 qModeBounds).1 : ℝ) := by exact_mod_cast hpos
    linarith only [this, hiv.1]
  dsimp only [rA422, rModeParams] at hr
  exact hr

/-- Interval-certified negativity of the dimensionless cubic bracket proportional to
`interactionA 1 1 4 2 4`. -/
theorem twoModeA424_bracket_neg :
    let q := scaledWavenumber 2
    let p := scaledWavenumber 4
    (p * tanh p) *
        twoModeIpPair q (cos q) (sin q) (tanh q) p (cos p) (sin p) (tanh p) -
      (q * tanh q) *
        twoModeIpp424 q (cos q) (sin q) (tanh q) p (cos p) (sin p) (tanh p) < 0 := by
  have hiv := inIv_A424
  have hneg : (ivA424 qModeBounds).2 < 0 := by decide
  have hr : rA424 rModeParams < 0 := by
    have : ((ivA424 qModeBounds).2 : ℝ) < 0 := by exact_mod_cast hneg
    linarith only [this, hiv.2]
  dsimp only [rA424, rModeParams] at hr
  exact hr

end

end Papers.arxiv_2205_01585
