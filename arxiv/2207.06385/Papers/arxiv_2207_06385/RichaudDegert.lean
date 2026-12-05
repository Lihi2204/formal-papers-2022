module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alar Leibak, Christian Porter, Cong Ling,
   "Unit Reducible Fields and Perfect Unary Forms", arXiv:2207.06385,
   https://arxiv.org/abs/2207.06385, DOI: https://doi.org/10.5802/jtnb.1267. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_06385.RealQuadratic

import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
import TauCeti.NumberTheory.NumberField.Quadratic.Norm

/-!
# Perfect Unary Forms over Richaud-Degert Real Quadratic Fields (Theorem 2)

This module formalizes Theorem 2 for real quadratic number fields
$K = \mathbb{Q}(\sqrt{d})$ of Richaud-Degert type ($d = m^2 + r$ squarefree with $m > 0$,
$-m < r \le m$, and $r \mid 4m$): when $d \equiv 2, 3 \pmod 4$, or $d \equiv 1 \pmod 4$ and $m$ is
odd, if $K$ is not unit reducible, then `perfectUnaryClassCount K = 2`.

## Main declarations

- `Papers.arxiv_2207_06385.IsRichaudDegertParam`, `Papers.arxiv_2207_06385.IsRichaudDegert`:
  Richaud-Degert parametrization $d = m^2 + r$ and radicand predicate.
- `Papers.arxiv_2207_06385.richaudDegert_param_bounds`: exclusion of unit-reducible families
  `T1`–`T4` giving $m \ge 2$, $|r| \ge 2$, $|r| \neq 4$, and (for $d \equiv 1 \pmod 4$, $m$ odd)
  $4 \mid r$, $|r| \ge 8$, $m \ge 9$.
- `Papers.arxiv_2207_06385.exists_richaudDegert_unit`: explicit norm-$1$ integer unit
  $u_0 = ((m^2 + d) + 2 m \sqrt{d}) / |r| \in \mathcal{O}_K^\times$ with $\sigma_1(u_0) > 1$.
- `Papers.arxiv_2207_06385.richaudDegertFormModFourNeOne`,
  `Papers.arxiv_2207_06385.richaudDegertFormModFourEqOne`: explicit perfect unary forms for
  $d \not\equiv 1 \pmod 4$ (including the $d = 7$ boundary case) and $d \equiv 1 \pmod 4$ ($m$
  odd, via the shifted reduced binary form $4 m y_1^2 + 2(r - 4) y_1 y_2 + 4 m y_2^2$).
- `Papers.arxiv_2207_06385.thm2_perfectUnaryClassCount_eq_two`,
  `Papers.arxiv_2207_06385.thm2_perfectUnaryClassCount_eq_two_of_mod_four_ne_one`: Theorem 2.

## Source correspondence

- `main.tex` (`arXiv:2207.06385`): Section 1 (`\label{thm2}`,
  lines 105–108) and Section 4 (Proof of Theorem 2, lines 689–766).

## Formalization Notes

None.
-/

public section

open NumberField NumberField.Units Module Polynomial TauCeti
open scoped NumberField

namespace Papers.arxiv_2207_06385

section RichaudDegertPredicatesAndBounds

/-- Richaud-Degert parametrization `d = m^2 + r` with `0 < m`, `-m < r ≤ m`, and `r ∣ 4 * m`. -/
def IsRichaudDegertParam (d m r : ℤ) : Prop :=
  0 < m ∧ -m < r ∧ r ≤ m ∧ r ∣ 4 * m ∧ d = m ^ 2 + r

/-- Unfolding equivalence for `IsRichaudDegertParam`. -/
@[simp, grind =]
theorem isRichaudDegertParam_iff (d m r : ℤ) :
    IsRichaudDegertParam d m r ↔ 0 < m ∧ -m < r ∧ r ≤ m ∧ r ∣ 4 * m ∧ d = m ^ 2 + r := Iff.rfl

/-- A radicand `d : ℤ` is of Richaud-Degert type if `IsRichaudDegertParam d m r` holds for some
integers `m, r`. -/
def IsRichaudDegert (d : ℤ) : Prop := ∃ m r : ℤ, IsRichaudDegertParam d m r

/-- Unfolding equivalence for `IsRichaudDegert`. -/
@[simp, grind =]
theorem isRichaudDegert_iff (d : ℤ) : IsRichaudDegert d ↔ ∃ m r : ℤ, IsRichaudDegertParam d m r :=
  Iff.rfl

/-- In any Richaud-Degert parametrization `IsRichaudDegertParam d m r`, `r ≠ 0`. -/
theorem IsRichaudDegertParam.rem_ne_zero {d m r : ℤ} (h : IsRichaudDegertParam d m r) : r ≠ 0 := by
  rcases h with ⟨hm, -, -, hdvd, -⟩; rintro rfl; have := zero_dvd_iff.mp hdvd; omega

/-- Every Richaud-Degert parametrization satisfies `2 ≤ d`. -/
theorem IsRichaudDegertParam.two_le_radicand {d m r : ℤ} (h : IsRichaudDegertParam d m r) :
    2 ≤ d := by
  have hr0 := h.rem_ne_zero; rcases h with ⟨hm, hgt, hle, -, rfl⟩
  rcases eq_or_lt_of_le (show 1 ≤ m by omega) with rfl | hm2 <;> [omega; nlinarith]

/-- Every Richaud-Degert parametrization has positive radicand `0 < d`. -/
theorem IsRichaudDegertParam.radicand_pos {d m r : ℤ} (h : IsRichaudDegertParam d m r) : 0 < d := by
  linarith [h.two_le_radicand]

/-- Every Richaud-Degert radicand is positive. -/
theorem IsRichaudDegert.radicand_pos {d : ℤ} (h : IsRichaudDegert d) : 0 < d :=
  let ⟨_, _, hRD⟩ := h; hRD.radicand_pos

private theorem not_four_dvd_of_squarefree {d : ℤ} (hsf : Squarefree d) : ¬ (4 ∣ d) := by
  rintro ⟨k, hk⟩; rcases Int.isUnit_iff.mp (hsf 2 ⟨k, by linarith⟩) with h | h <;> norm_num at h

/-- Exclusion of unit-reducible parameter values: if `d = m^2 + r` is a squarefree Richaud-Degert
radicand with `¬ IsTypeT1to4 d` and `d % 4 ≠ 1 ∨ Odd m`, then `2 ≤ m`, `2 ≤ |r|`, `|r| ≠ 4`,
and whenever `d % 4 = 1`, one has `4 ∣ r`, `8 ≤ |r|`, and `9 ≤ m`. -/
theorem richaudDegert_param_bounds {d m r : ℤ} (hsf : Squarefree d)
    (hRD : IsRichaudDegertParam d m r) (hpar : d % 4 ≠ 1 ∨ Odd m) (hnotT : ¬ IsTypeT1to4 d) :
    2 ≤ m ∧ 2 ≤ |r| ∧ |r| ≠ 4 ∧ (d % 4 = 1 → 4 ∣ r ∧ 8 ≤ |r| ∧ 9 ≤ m) := by
  have hr0 := hRD.rem_ne_zero; rcases hRD with ⟨hm, hgt, hle, hdvd, hd_eq⟩
  have hno4 := not_four_dvd_of_squarefree hsf
  have hMc : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm.le
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hd2 : d = 2 := by rw [hd_eq, show m = 1 by omega, show r = 1 by omega]; norm_num
    exact hnotT ((isTypeT1to4_iff d).mpr (Or.inl ⟨1, odd_one, by rw [hd2]; norm_num⟩))
  have hr_ne_one : r ≠ 1 := by
    rintro rfl; rcases Int.even_or_odd m with ⟨k, rfl⟩ | hodd
    · have hd_mod : d = 4 * k ^ 2 + 1 := by rw [hd_eq]; ring
      have hd4 : d % 4 = 1 := by omega
      rcases hpar with hne | ⟨t, ht⟩ <;> [exact hne hd4; omega]
    · exact hnotT ((isTypeT1to4_iff d).mpr
        (Or.inl ⟨m.natAbs, Int.natAbs_odd.mpr hodd, by rw [hMc, hd_eq]⟩))
  have hr_ne_neg_one : r ≠ -1 := by
    rintro rfl; rcases Int.even_or_odd m with hev | ⟨k, rfl⟩
    · exact hnotT ((isTypeT1to4_iff d).mpr (Or.inr (Or.inl
        ⟨m.natAbs, Int.natAbs_even.mpr hev, Int.natAbs_pos.mpr hm.ne', by rw [hMc, hd_eq]; ring⟩)))
    · exact hno4 ⟨k ^ 2 + k, by rw [hd_eq]; ring⟩
  have habs2 : 2 ≤ |r| := by
    rcases lt_trichotomy r 0 with hrn | rfl | hrp
    · rw [abs_of_neg hrn]; omega
    · exact absurd rfl hr0
    · rw [abs_of_pos hrp]; omega
  have hr_ne_four : r ≠ 4 := by
    rintro rfl; rcases Int.even_or_odd m with ⟨k, rfl⟩ | hodd
    · exact hno4 ⟨k ^ 2 + 1, by rw [hd_eq]; ring⟩
    · exact hnotT ((isTypeT1to4_iff d).mpr
        (Or.inr (Or.inr (Or.inl ⟨m.natAbs, Int.natAbs_odd.mpr hodd, by rw [hMc, hd_eq]⟩))))
  have hr_ne_neg_four : r ≠ -4 := by
    rintro rfl; rcases Int.even_or_odd m with ⟨k, rfl⟩ | hodd
    · exact hno4 ⟨k ^ 2 - 1, by rw [hd_eq]; ring⟩
    · exact hnotT ((isTypeT1to4_iff d).mpr (Or.inr (Or.inr (Or.inr
        ⟨m.natAbs, Int.natAbs_odd.mpr hodd, by omega, by rw [hMc, hd_eq]; ring⟩))))
  have habs_ne4 : |r| ≠ 4 := by
    rcases le_or_gt 0 r with hr_nn | hr_neg <;>
      [rw [abs_of_nonneg hr_nn]; rw [abs_of_neg hr_neg]] <;> omega
  refine ⟨hm2, habs2, habs_ne4, fun hd4 ↦ ?_⟩
  obtain ⟨k, hk⟩ := hpar.resolve_left (not_not.mpr hd4)
  have hd_mod : d = 4 * (k ^ 2 + k) + 1 + r := by rw [hd_eq, hk]; ring
  have h4r : 4 ∣ r := by omega
  rcases le_or_gt 0 r with hr_nn | hr_neg <;>
    [rw [abs_of_nonneg hr_nn]; rw [abs_of_neg hr_neg]] <;> exact ⟨h4r, by omega, by omega⟩

private theorem eq_seven_of_rem_sub_one_eq_neg {d m r : ℤ} (hsf : Squarefree d)
    (hRD : IsRichaudDegertParam d m r) (hd4 : d % 4 ≠ 1) (hnotT : ¬ IsTypeT1to4 d)
    (heq : r - 1 = -m) : m = 3 ∧ r = -2 ∧ d = 7 := by
  obtain ⟨hm2, habs2, -, -⟩ := richaudDegert_param_bounds hsf hRD (Or.inl hd4) hnotT
  rcases hRD with ⟨-, -, -, hdvd, hd_eq⟩
  have hr_eq : r = -(m - 1) := by omega
  rw [hr_eq, neg_dvd] at hdvd
  have hdvd4 : m - 1 ∣ 4 := let ⟨k, hk⟩ := hdvd; ⟨k - 4, by linarith⟩
  have hle4 : m - 1 ≤ 4 := Int.le_of_dvd (by norm_num) hdvd4
  rcases (by omega : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5) with rfl | rfl | rfl | rfl
  · exfalso; rw [hr_eq] at habs2; norm_num at habs2
  · exact ⟨rfl, by omega, by rw [hd_eq]; omega⟩
  · exfalso; norm_num at hdvd4
  · exfalso; exact hd4 (by rw [hd_eq, hr_eq]; norm_num)

end RichaudDegertPredicatesAndBounds

section QuadraticHelpersAndExplicitUnit

private theorem trace_add_mul_gen_rd {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {d : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (a₁ a₂ : ℚ) :
    Algebra.trace ℚ K ((a₁ : K) + (a₂ : K) * (θ : K)) = 2 * a₁ := by
  have h1 : Algebra.trace ℚ K (1 : K) = 2 := by
    rw [← map_one (algebraMap ℚ K), Algebra.trace_algebraMap, nsmul_eq_mul, mul_one,
      NumberField.finrank_rat_eq_two hmin hgen]; norm_num
  have hq1 : Algebra.trace ℚ K (a₁ : K) = 2 * a₁ := by
    rw [show (a₁ : K) = a₁ • (1 : K) by simp [Algebra.smul_def, eq_ratCast],
      LinearMap.map_smul, h1, smul_eq_mul]; ring
  have hq2 : Algebra.trace ℚ K ((a₂ : K) * (θ : K)) = 0 := by
    rw [show (a₂ : K) * (θ : K) = a₂ • (θ : K) by simp [Algebra.smul_def, eq_ratCast],
      LinearMap.map_smul, NumberField.trace_gen_eq_zero hmin, smul_zero]
  rw [map_add, hq1, hq2, add_zero]

private theorem coeffs_of_adjoin_sq_rd {R : Type*} [CommRing R] {α : R} {c₁ c₀ : ℤ}
    (hα : α ^ 2 = (c₁ : R) * α + (c₀ : R)) {x : R} (hx : x ∈ Algebra.adjoin ℤ {α}) :
    ∃ x₁ x₂ : ℤ, x = (x₁ : R) + (x₂ : R) * α := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
  · intro y hy; rw [Set.mem_singleton_iff.mp hy]; exact ⟨0, 1, by simp⟩
  · intro r; exact ⟨r, 0, by simp [eq_intCast]⟩
  · rintro _ _ _ _ ⟨x₁, x₂, rfl⟩ ⟨y₁, y₂, rfl⟩; exact ⟨x₁ + y₁, x₂ + y₂, by push_cast; ring⟩
  · rintro _ _ _ _ ⟨x₁, x₂, rfl⟩ ⟨y₁, y₂, rfl⟩
    exact ⟨x₁ * y₁ + c₀ * (x₂ * y₂), x₁ * y₂ + x₂ * y₁ + c₁ * (x₂ * y₂),
      by push_cast; linear_combination (x₂ : R) * (y₂ : R) * hα⟩

private theorem coeffs_mod_four_ne_one_rd {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {d : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hsf : Squarefree d) (hd4 : d % 4 ≠ 1) (x : 𝓞 K) :
    ∃ x₁ x₂ : ℤ, x = (x₁ : 𝓞 K) + (x₂ : 𝓞 K) * θ :=
  coeffs_of_adjoin_sq_rd (c₁ := 0) (c₀ := d)
    (by simpa [eq_intCast] using NumberField.gen_sq hmin)
    (NumberField.adjoin_gen_eq_top_of_mod_four_ne_one hmin hgen hsf hd4 ▸ Algebra.mem_top)

private theorem coeffs_mod_four_eq_one_rd {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {d : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hsf : Squarefree d) (hd4 : d % 4 = 1) (x : 𝓞 K) :
    ∃ x₁ x₂ : ℤ, x = (x₁ : 𝓞 K) + (x₂ : 𝓞 K) * NumberField.halfGen hmin hd4 := by
  let ω := NumberField.halfGen hmin hd4
  have hω2 : ω ^ 2 = (1 : ℤ) * ω + (((d - 1) / 4 : ℤ) : 𝓞 K) := by
    have hae := minpoly.aeval ℤ ω
    rw [NumberField.minpoly_halfGen hmin hd4, map_add, map_sub, map_pow, aeval_X, aeval_C,
      show (1 - d) / 4 = -((d - 1) / 4) by omega, algebraMap_int_eq, eq_intCast,
      Int.cast_neg] at hae
    push_cast; linear_combination hae
  exact coeffs_of_adjoin_sq_rd hω2
    (NumberField.adjoin_halfGen_eq_top_of_mod_four_eq_one hmin hgen hsf hd4 ▸ Algebra.mem_top)

private theorem unaryTrace_basis_mod_four_ne_one_rd {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (a₁ a₂ : ℚ) (x₁ x₂ : ℤ) :
    unaryTrace ((a₁ : K) + (a₂ : K) * (θ : K)) ((x₁ : K) + (x₂ : K) * (θ : K)) =
      2 * (a₁ * ((x₁ : ℚ) ^ 2 + (d : ℚ) * (x₂ : ℚ) ^ 2) +
        2 * (d : ℚ) * a₂ * (x₁ : ℚ) * (x₂ : ℚ)) := by
  have hθ2 : (θ : K) ^ 2 = (d : K) := by simpa [eq_intCast] using NumberField.coe_gen_sq hmin
  let c₀ : ℚ := a₁ * ((x₁ : ℚ) ^ 2 + (d : ℚ) * (x₂ : ℚ) ^ 2) +
    2 * (d : ℚ) * a₂ * (x₁ : ℚ) * (x₂ : ℚ)
  let c₁ : ℚ := 2 * a₁ * (x₁ : ℚ) * (x₂ : ℚ) + a₂ * ((x₁ : ℚ) ^ 2 + (d : ℚ) * (x₂ : ℚ) ^ 2)
  have hmul : ((a₁ : K) + (a₂ : K) * (θ : K)) * ((x₁ : K) + (x₂ : K) * (θ : K)) ^ 2 =
      (c₀ : K) + (c₁ : K) * (θ : K) := by
    dsimp only [c₀, c₁]; push_cast
    linear_combination ((a₁ : K) * (x₂ : K) ^ 2 + 2 * (a₂ : K) * (x₁ : K) * (x₂ : K) +
      (a₂ : K) * (x₂ : K) ^ 2 * (θ : K)) * hθ2
  rw [unaryTrace_def, hmul, trace_add_mul_gen_rd hmin hgen]

private theorem unaryTrace_basis_mod_four_eq_one_rd {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hd4 : d % 4 = 1) (a₁ a₂ : ℚ) (x₁ x₂ : ℤ) :
    unaryTrace ((a₁ : K) + (a₂ : K) * (θ : K))
        ((x₁ : K) + (x₂ : K) * (NumberField.halfGen hmin hd4 : K)) =
      2 * (a₁ * (x₁ : ℚ) ^ 2 + (a₁ + (d : ℚ) * a₂) * (x₁ : ℚ) * (x₂ : ℚ) +
        (((1 + (d : ℚ)) / 4) * a₁ + ((d : ℚ) / 2) * a₂) * (x₂ : ℚ) ^ 2) := by
  have hθ2 : (θ : K) ^ 2 = (d : K) := by simpa [eq_intCast] using NumberField.coe_gen_sq hmin
  let c₀ : ℚ := a₁ * (x₁ : ℚ) ^ 2 + (a₁ + (d : ℚ) * a₂) * (x₁ : ℚ) * (x₂ : ℚ) +
    (((1 + (d : ℚ)) / 4) * a₁ + ((d : ℚ) / 2) * a₂) * (x₂ : ℚ) ^ 2
  let c₁ : ℚ := a₁ * (x₁ : ℚ) * (x₂ : ℚ) + (a₁ / 2) * (x₂ : ℚ) ^ 2 +
    a₂ * ((x₁ : ℚ) ^ 2 + (x₁ : ℚ) * (x₂ : ℚ) + ((1 + (d : ℚ)) / 4) * (x₂ : ℚ) ^ 2)
  have hmul : ((a₁ : K) + (a₂ : K) * (θ : K)) *
      ((x₁ : K) + (x₂ : K) * (NumberField.halfGen hmin hd4 : K)) ^ 2 =
      (c₀ : K) + (c₁ : K) * (θ : K) := by
    dsimp only [c₀, c₁]; rw [NumberField.coe_halfGen]; push_cast
    linear_combination (((a₁ : K) + (a₂ : K) * (θ : K)) * ((x₂ : K) ^ 2 / 4) +
      (a₂ : K) * ((x₁ : K) * (x₂ : K) + (x₂ : K) ^ 2 / 2)) * hθ2
  rw [unaryTrace_def, hmul, trace_add_mul_gen_rd hmin hgen]

private theorem exists_ringHom_real_pos_gen_rd {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
    {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hd : 0 < d) : ∃ σ₁ : K →+* ℝ, 0 < σ₁ (θ : K) := by
  have : IsTotallyReal K := isTotallyReal_of_minpoly_eq_X_sq_sub_C_of_nonneg hmin hgen hd.le
  obtain ⟨σ₀⟩ := IsTotallyReal.nonempty_ringHom_real (K := K)
  rcases lt_or_gt_of_ne ((map_ne_zero σ₀).mpr (NumberField.coe_gen_ne_zero hmin)) with hneg | hpos
  · refine ⟨σ₀.comp (NumberField.quadraticConj hmin hgen).toRingHom, ?_⟩
    change σ₀ ((NumberField.quadraticConj hmin hgen) (θ : K)) > 0
    rw [NumberField.quadraticConj_gen, map_neg]; linarith
  · exact ⟨σ₀, hpos⟩

private theorem isIntegral_of_add_eq_intCast_of_mul_eq_one {K : Type*} [CommRing K] {z w : K}
    {T : ℤ} (hsum : z + w = (T : K)) (hmul : z * w = 1) : IsIntegral ℤ z := by
  refine ⟨X ^ 2 - C T * X + 1, ?_, ?_⟩
  · have hdeg1 : (C T * X : ℤ[X]).degree < (X ^ 2 : ℤ[X]).degree := by
      rw [degree_X_pow]
      exact (degree_mul_le _ _).trans_lt (lt_of_le_of_lt
        (add_le_add degree_C_le degree_X_le) (by decide))
    refine ((monic_X_pow 2).sub_of_left hdeg1).add_of_left (degree_one_le.trans_lt ?_)
    rw [degree_sub_eq_left_of_degree_lt hdeg1, degree_X_pow]; decide
  · simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_X_pow, eval₂_X, eval₂_C, eval₂_one]
    rw [algebraMap_int_eq, eq_intCast]; linear_combination z * hsum - hmul

/-- Explicit integer unit `u₀ = ((m^2 + d) + 2 m θ) / |r|` of a Richaud-Degert field with
`2 ≤ m`, satisfying `1 < σ₁ (u₀ : K)` and the bridging identity
`((m : K) - (θ : K)) * (u₀ : K) = (if 0 < r then -1 else 1) * ((m : K) + (θ : K))`. -/
theorem exists_richaudDegert_unit {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {d m r : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hRD : IsRichaudDegertParam d m r) (hm2 : 2 ≤ m)
    {σ₁ : K →+* ℝ} (hθ : 0 < σ₁ (θ : K)) :
    ∃ u₀ : (𝓞 K)ˣ,
      ((u₀ : 𝓞 K) : K) = ((m ^ 2 + d : ℤ) : K) / ((|r| : ℤ) : K) +
        ((2 * m : ℤ) : K) / ((|r| : ℤ) : K) * (θ : K) ∧
      1 < σ₁ (u₀ : K) ∧
      ((m : K) - (θ : K)) * ((u₀ : 𝓞 K) : K) =
        (if 0 < r then (-1 : K) else 1) * ((m : K) + (θ : K)) := by
  have hr0 := hRD.rem_ne_zero; have habs_pos : 0 < |r| := abs_pos.mpr hr0
  rcases hRD with ⟨hm, hgt, hle, hdvd, hd_eq⟩
  have hθ2 : (θ : K) ^ 2 = (d : K) := by simpa [eq_intCast] using NumberField.coe_gen_sq hmin
  let R : ℤ := |r|; have hR_neK : (R : K) ≠ 0 := Int.cast_ne_zero.mpr habs_pos.ne'
  let u_num : K := ((m ^ 2 + d : ℤ) : K) + ((2 * m : ℤ) : K) * (θ : K)
  let v_num : K := ((m ^ 2 + d : ℤ) : K) - ((2 * m : ℤ) : K) * (θ : K)
  let u_elem : K := ((m ^ 2 + d : ℤ) : K) / (R : K) + ((2 * m : ℤ) : K) / (R : K) * (θ : K)
  let v_elem : K := ((m ^ 2 + d : ℤ) : K) / (R : K) - ((2 * m : ℤ) : K) / (R : K) * (θ : K)
  have hu_div : u_elem = u_num / (R : K) := by dsimp only [u_elem, u_num]; ring
  have hv_div : v_elem = v_num / (R : K) := by dsimp only [v_elem, v_num]; ring
  obtain ⟨T, hT⟩ : R ∣ 2 * (m ^ 2 + d) := by
    dsimp only [R]; rw [abs_dvd]; obtain ⟨k, hk⟩ := hdvd
    exact ⟨m * k + 2, by rw [hd_eq]; linear_combination m * hk⟩
  have hsum : u_elem + v_elem = (T : K) := by
    have hTK : ((2 * (m ^ 2 + d) : ℤ) : K) = (R : K) * (T : K) := by exact_mod_cast hT
    rw [show u_elem + v_elem = ((2 * (m ^ 2 + d) : ℤ) : K) / (R : K) by
      dsimp only [u_elem, v_elem]; push_cast; ring, hTK, mul_div_cancel_left₀ _ hR_neK]
  have hmul : u_elem * v_elem = 1 := by
    have hnumK : ((m ^ 2 + d : ℤ) : K) ^ 2 - ((2 * m : ℤ) : K) ^ 2 * (d : K) = (R : K) ^ 2 := by
      exact_mod_cast (by dsimp only [R]; rw [sq_abs, hd_eq]; ring :
        (m ^ 2 + d) ^ 2 - (2 * m) ^ 2 * d = R ^ 2)
    have hprod_num : u_num * v_num = (R : K) ^ 2 := by
      dsimp only [u_num, v_num]; linear_combination -((2 * m : ℤ) : K) ^ 2 * hθ2 + hnumK
    rw [hu_div, hv_div, div_mul_div_comm, hprod_num, ← sq, div_self (pow_ne_zero 2 hR_neK)]
  let u₀ : (𝓞 K)ˣ :=
    { val := ⟨u_elem, (mem_integralClosure_iff ℤ K).mpr
        (isIntegral_of_add_eq_intCast_of_mul_eq_one hsum hmul)⟩
      inv := ⟨v_elem, (mem_integralClosure_iff ℤ K).mpr
        (isIntegral_of_add_eq_intCast_of_mul_eq_one (by rw [add_comm]; exact hsum)
          (by rw [mul_comm]; exact hmul))⟩
      val_inv := RingOfIntegers.ext hmul
      inv_val := RingOfIntegers.ext (by change v_elem * u_elem = 1; rw [mul_comm]; exact hmul) }
  refine ⟨u₀, rfl, ?_, ?_⟩
  · change 1 < σ₁ u_elem; rw [hu_div]; dsimp only [u_num]
    simp only [map_div₀, map_add, map_mul, map_intCast]
    have habs_gt : (R : ℝ) < ((m ^ 2 + d : ℤ) : ℝ) := by
      exact_mod_cast (by
        dsimp only [R]; rcases le_or_gt 0 r with hr_nn | hr_neg <;>
          [rw [abs_of_nonneg hr_nn, hd_eq]; rw [abs_of_neg hr_neg, hd_eq]] <;> nlinarith :
        R < m ^ 2 + d)
    rw [one_lt_div (by exact_mod_cast habs_pos : (0 : ℝ) < (R : ℝ))]
    linarith [mul_pos (by exact_mod_cast (by omega : 0 < 2 * m) : (0 : ℝ) < ((2 * m : ℤ) : ℝ)) hθ]
  · change ((m : K) - (θ : K)) * u_elem = _; rw [hu_div, ← mul_div_assoc]
    have hpoly : ((m : K) - (θ : K)) * u_num = -(r : K) * ((m : K) + (θ : K)) := by
      have hdK : (d : K) = (m : K) ^ 2 + (r : K) := by exact_mod_cast hd_eq
      dsimp only [u_num]; push_cast; rw [hdK] at hθ2 ⊢; linear_combination -2 * (m : K) * hθ2
    have hsign : -(r : K) = (if 0 < r then (-1 : K) else 1) * (R : K) := by
      dsimp only [R]; split_ifs with hrpos
      · rw [abs_of_pos hrpos]; ring
      · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hrpos) hr0), Int.cast_neg]; ring
    rw [hpoly, hsign, mul_right_comm, mul_div_cancel_right₀ _ hR_neK]

end QuadraticHelpersAndExplicitUnit

section ExplicitPerfectFormsAndSharedCriterion

/-- Explicit totally positive perfect unary form `a = 2 m d + (m^2 + d - 1) θ` for a
Richaud-Degert real quadratic field with `d % 4 ≠ 1`. -/
def richaudDegertFormModFourNeOne {K : Type*} [Field K] (d m : ℤ) (θ : 𝓞 K) : K :=
  ((2 * m * d : ℤ) : K) + ((m ^ 2 + d - 1 : ℤ) : K) * (θ : K)

/-- Unfolding lemma for `richaudDegertFormModFourNeOne`. -/
theorem richaudDegertFormModFourNeOne_def {K : Type*} [Field K] (d m : ℤ) (θ : 𝓞 K) :
    richaudDegertFormModFourNeOne d m θ =
      ((2 * m * d : ℤ) : K) + ((m ^ 2 + d - 1 : ℤ) : K) * (θ : K) := by
  unfold richaudDegertFormModFourNeOne; rfl

/-- Explicit totally positive perfect unary form `a = 2 m d + (m^2 + d - 4) θ` for a
Richaud-Degert real quadratic field with `d % 4 = 1` and `Odd m`. -/
def richaudDegertFormModFourEqOne {K : Type*} [Field K] (d m : ℤ) (θ : 𝓞 K) : K :=
  ((2 * m * d : ℤ) : K) + ((m ^ 2 + d - 4 : ℤ) : K) * (θ : K)

/-- Unfolding lemma for `richaudDegertFormModFourEqOne`. -/
theorem richaudDegertFormModFourEqOne_def {K : Type*} [Field K] (d m : ℤ) (θ : 𝓞 K) :
    richaudDegertFormModFourEqOne d m θ =
      ((2 * m * d : ℤ) : K) + ((m ^ 2 + d - 4 : ℤ) : K) * (θ : K) := by
  unfold richaudDegertFormModFourEqOne; rfl

private theorem rdForm_pos_and_conj_lt {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {d m r : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hRD : IsRichaudDegertParam d m r) {σ₁ : K →+* ℝ} (hθ : 0 < σ₁ (θ : K)) {a : K} {s : ℤ}
    (ha_def : a = ((2 * m * d : ℤ) : K) + ((m ^ 2 + d - s : ℤ) : K) * (θ : K))
    (hs_coeff : 0 < m ^ 2 + d - s) (hs_disc : (r - s) ^ 2 < 4 * s * m ^ 2) :
    0 < σ₁ a ∧ 0 < σ₁ (NumberField.quadraticConj hmin hgen a) ∧
      σ₁ (NumberField.quadraticConj hmin hgen a) < σ₁ a ∧ IsTotallyPositive a := by
  have hd := hRD.radicand_pos
  have : IsTotallyReal K := isTotallyReal_of_minpoly_eq_X_sq_sub_C_of_nonneg hmin hgen hd.le
  obtain ⟨_, hcov, _, _⟩ :=
    exists_ringHom_real_pair_with_conj (NumberField.finrank_rat_eq_two hmin hgen) hmin hgen σ₁
  rcases hRD with ⟨hm, -, -, -, hd_eq⟩; let τ := NumberField.quadraticConj hmin hgen
  have hθ_sq : (σ₁ (θ : K)) ^ 2 = (d : ℝ) := by
    simpa [map_pow, map_intCast] using
      congrArg σ₁ (by simpa [eq_intCast] using NumberField.coe_gen_sq hmin : (θ : K) ^ 2 = (d : K))
  have h1 : σ₁ a = ((2 * m * d : ℤ) : ℝ) + ((m ^ 2 + d - s : ℤ) : ℝ) * σ₁ (θ : K) := by
    rw [ha_def]; simp only [map_add, map_mul, map_intCast]
  have h2 : σ₁ (τ a) = ((2 * m * d : ℤ) : ℝ) - ((m ^ 2 + d - s : ℤ) : ℝ) * σ₁ (θ : K) := by
    rw [ha_def]; simp only [τ, map_add, map_mul, map_intCast, NumberField.quadraticConj_gen,
      map_neg]; ring
  have hc1 : (0 : ℝ) < ((2 * m * d : ℤ) : ℝ) := by exact_mod_cast (by nlinarith : 0 < 2 * m * d)
  have hc2 : (0 : ℝ) < ((m ^ 2 + d - s : ℤ) : ℝ) := by exact_mod_cast hs_coeff
  have hσ₁a : 0 < σ₁ a := by rw [h1]; nlinarith [mul_pos hc2 hθ]
  have hlt_a : σ₁ (τ a) < σ₁ a := by rw [h1, h2]; nlinarith [mul_pos hc2 hθ]
  have hprod : σ₁ a * σ₁ (τ a) = ((d * (4 * s * m ^ 2 - (r - s) ^ 2) : ℤ) : ℝ) := by
    have hdR : (d : ℝ) = (m : ℝ) ^ 2 + (r : ℝ) := by exact_mod_cast hd_eq
    rw [show σ₁ a * σ₁ (τ a) = ((2 * m * d : ℤ) : ℝ) ^ 2 -
      ((m ^ 2 + d - s : ℤ) : ℝ) ^ 2 * (σ₁ (θ : K)) ^ 2 by rw [h1, h2]; ring, hθ_sq]
    push_cast; rw [hdR]; ring
  have hprod_pos : 0 < σ₁ a * σ₁ (τ a) := by
    rw [hprod]; exact_mod_cast mul_pos hd (sub_pos.mpr hs_disc)
  have hσ₂a : 0 < σ₁ (τ a) := by nlinarith
  refine ⟨hσ₁a, hσ₂a, hlt_a, isTotallyPositive_iff_forall_ringHom_real.mpr fun σ ↦ ?_⟩
  rcases hcov σ with rfl | rfl <;> assumption

private theorem int_pair_ne_zero_rd {R : Type*} [Ring R] {x α : R} (hx : x ≠ 0) {x₁ x₂ : ℤ}
    (h : x = (x₁ : R) + (x₂ : R) * α) : x₁ ≠ 0 ∨ x₂ ≠ 0 := by
  by_contra h0; simp only [not_or, not_not] at h0; exact hx (by rw [h, h0.1, h0.2]; simp)

private theorem unaryMin_and_minimalVectors_of_shifted_bqr {K : Type*} [Field K] [NumberField K]
    [IsTotallyReal K] {a : K} (ha_tp : IsTotallyPositive a) {α : 𝓞 K}
    (hbasis : ∀ x : 𝓞 K, ∃ x₁ x₂ : ℤ, x = (x₁ : 𝓞 K) + (x₂ : 𝓞 K) * α)
    {A B scale : ℚ} {shift : ℤ} (hA : 0 < A) (hBA : |B| ≤ A) (hB_ne : B ≠ A) (hscale : 0 < scale)
    (htr : ∀ x₁ x₂ : ℤ, unaryTrace a ((x₁ : K) + (x₂ : K) * (α : K)) =
      scale * (BinaryQuadraticForm.mk A B A).eval ((x₁ + shift * x₂ : ℤ) : ℚ) (x₂ : ℚ)) :
    unaryMin a = scale * A ∧ minimalVectors a =
      if B = -A then
        {1, -1, (shift : 𝓞 K) - α, -((shift : 𝓞 K) - α),
          ((shift - 1 : ℤ) : 𝓞 K) - α, -(((shift - 1 : ℤ) : 𝓞 K) - α)}
      else {1, -1, (shift : 𝓞 K) - α, -((shift : 𝓞 K) - α)} := by
  let h : BinaryQuadraticForm ℚ := ⟨A, B, A⟩
  have hcoe_lin : ∀ x₁ x₂ : ℤ,
      (((x₁ : 𝓞 K) + (x₂ : 𝓞 K) * α : 𝓞 K) : K) = (x₁ : K) + (x₂ : K) * (α : K) := fun x₁ x₂ ↦ by
    rw [RingOfIntegers.coe_eq_algebraMap, map_add, map_mul, map_intCast, map_intCast,
      RingOfIntegers.coe_eq_algebraMap]
  have htr_one : unaryTrace a (1 : K) = scale * A := by
    simpa [BinaryQuadraticForm.eval_def, h] using htr 1 0
  have hmin_a : unaryMin a = scale * A := by
    refine (unaryMin_isLeast ha_tp).unique ⟨⟨1, one_ne_zero, htr_one⟩, ?_⟩
    rintro q ⟨x, hxne, rfl⟩; obtain ⟨x₁, x₂, hx_eq⟩ := hbasis x
    have hxy := int_pair_ne_zero_rd hxne hx_eq
    have hy12 : x₁ + shift * x₂ ≠ 0 ∨ x₂ ≠ 0 :=
      if hx20 : x₂ = 0 then Or.inl (by simpa [hx20] using hxy.resolve_right (not_not.mpr hx20))
      else Or.inr hx20
    have hle_ev := bqr_le_eval (f := h) hA.le hBA le_rfl hy12
    rw [hx_eq, hcoe_lin, htr]; dsimp only [h] at hle_ev; nlinarith
  refine ⟨hmin_a, Set.ext fun x ↦ ?_⟩; rw [mem_minimalVectors_iff, hmin_a]; constructor
  · intro htr_x; obtain ⟨x₁, x₂, hx_eq⟩ := hbasis x; rw [hx_eq, hcoe_lin, htr] at htr_x
    have hev : h.eval ((x₁ + shift * x₂ : ℤ) : ℚ) (x₂ : ℚ) = h.a := by dsimp only [h]; nlinarith
    have hy12 : x₁ + shift * x₂ ≠ 0 ∨ x₂ ≠ 0 := by
      by_contra h0; simp only [not_or, not_not] at h0
      rw [h0.1, h0.2, Int.cast_zero, BinaryQuadraticForm.eval_def] at hev
      dsimp only [h] at hev; norm_num at hev; exact hA.ne hev
    have hcases := (bqr_eval_eq_a_iff (f := h) hA hBA le_rfl hy12).mp hev; dsimp only [h] at hcases
    rcases hcases with ⟨hy1_sq, hx20⟩ | ⟨hx2_sq, -, hy10 | ⟨hy1_sq, hbmul⟩⟩
    · rw [hx20, mul_zero, add_zero] at hy1_sq
      rcases sq_eq_one_iff.mp hy1_sq with rfl | rfl <;> (split_ifs <;> simp [hx_eq, hx20])
    · rcases sq_eq_one_iff.mp hx2_sq with rfl | rfl
      · rw [show x = -((shift : 𝓞 K) - α) by rw [hx_eq, show x₁ = -shift by omega]; push_cast; ring]
        split_ifs <;> simp
      · rw [show x = (shift : 𝓞 K) - α by rw [hx_eq, show x₁ = shift by omega]; push_cast; ring]
        split_ifs <;> simp
    · rcases sq_eq_one_iff.mp hy1_sq with hy1 | hy1 <;>
        rcases sq_eq_one_iff.mp hx2_sq with hx2 | hx2
      · rw [hy1, hx2] at hbmul; push_cast at hbmul; subst hx2
        rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (by linarith)),
          show x = -(((shift - 1 : ℤ) : 𝓞 K) - α) by
            rw [hx_eq, show x₁ = 1 - shift by omega]; push_cast; ring]; simp
      · exfalso; rw [hy1, hx2] at hbmul; push_cast at hbmul; exact hB_ne (by linarith)
      · exfalso; rw [hy1, hx2] at hbmul; push_cast at hbmul; exact hB_ne (by linarith)
      · rw [hy1, hx2] at hbmul; push_cast at hbmul; subst hx2
        rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (by linarith)),
          show x = ((shift - 1 : ℤ) : 𝓞 K) - α by
            rw [hx_eq, show x₁ = shift - 1 by omega]; push_cast; ring]; simp
  · intro hmem
    have htr_sub : ∀ k : ℤ, unaryTrace a (((k : 𝓞 K) - α : 𝓞 K) : K) =
        scale * h.eval ((k - shift : ℤ) : ℚ) ((-1 : ℤ) : ℚ) := fun k ↦ by
      rw [show (((k : 𝓞 K) - α : 𝓞 K) : K) = (k : K) + ((-1 : ℤ) : K) * (α : K) by
        rw [RingOfIntegers.coe_eq_algebraMap, map_sub, map_intCast,
          RingOfIntegers.coe_eq_algebraMap]; push_cast; ring, htr]; congr 3; omega
    have htr_neg : ∀ y : 𝓞 K, unaryTrace a ((-y : 𝓞 K) : K) = unaryTrace a (y : K) := fun y ↦ by
      rw [show ((-y : 𝓞 K) : K) = -(y : K) from map_neg (algebraMap (𝓞 K) K) y,
        unaryTrace_neg_right]
    have htr_shift : unaryTrace a (((shift : 𝓞 K) - α : 𝓞 K) : K) = scale * A := by
      rw [htr_sub, BinaryQuadraticForm.eval_def]; dsimp only [h]; push_cast; ring
    split_ifs at hmem with hBA_eq
    · have htr_shift1 : unaryTrace a ((((shift - 1 : ℤ) : 𝓞 K) - α : 𝓞 K) : K) = scale * A := by
        rw [htr_sub, BinaryQuadraticForm.eval_def]; dsimp only [h]; rw [hBA_eq]; push_cast; ring
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact htr_one | exact htr_shift | exact htr_shift1 |
          (rw [htr_neg]; first | exact htr_one | exact htr_shift | exact htr_shift1)
    · rcases hmem with rfl | rfl | rfl | rfl <;>
        first | exact htr_one | exact htr_shift |
          (rw [htr_neg]; first | exact htr_one | exact htr_shift)

private theorem sq_sigma_lt_of_sub_gen {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {d : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    {σ₁ : K →+* ℝ} (hθ : 0 < σ₁ (θ : K)) {c k : ℚ} (hc : 0 < c) (hk : 0 < k) {x : K}
    (hx : x = (c : K) * ((k : K) - (θ : K)) ∨ x = -((c : K) * ((k : K) - (θ : K)))) :
    (σ₁ x) ^ 2 < (σ₁ (NumberField.quadraticConj hmin hgen x)) ^ 2 := by
  let τ := NumberField.quadraticConj hmin hgen
  have hsq : ∀ y : K, y = (c : K) * ((k : K) - (θ : K)) → (σ₁ y) ^ 2 < (σ₁ (τ y)) ^ 2 :=
    fun y hy ↦ by
      subst hy; simp only [τ, map_mul, map_add, map_sub, map_ratCast, NumberField.quadraticConj_gen,
        sub_neg_eq_add]
      nlinarith [mul_pos (sq_pos_of_pos (Rat.cast_pos.mpr hc)) (mul_pos (Rat.cast_pos.mpr hk) hθ)]
  rcases hx with hx1 | hx2
  · exact hsq x hx1
  · simpa only [map_neg, neg_sq] using hsq (-x) (by linear_combination -hx2)

private theorem isPerfectUnary_of_one_and_sub_gen {K : Type*} [Field K] [NumberField K]
    [IsTotallyReal K] {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) {a : K} (ha : IsTotallyPositive a)
    (h1 : (1 : 𝓞 K) ∈ minimalVectors a) {x₂ : 𝓞 K} (hx₂ : x₂ ∈ minimalVectors a)
    {c : ℚ} {m : ℤ} (hc : c ≠ 0) (hm : m ≠ 0) (hx₂_coe : (x₂ : K) = (c : K) * ((m : K) - (θ : K))) :
    IsPerfectUnary a := by
  refine (isPerfectUnary_iff_span_sq_eq_top a).mpr ⟨ha, ?_⟩
  set S := Submodule.span ℚ ((fun x : 𝓞 K ↦ (x : K) ^ 2) '' minimalVectors a)
  have h1S : (1 : K) ∈ S := Submodule.subset_span ⟨1, h1, by simp⟩
  have hx₂S : (x₂ : K) ^ 2 ∈ S := Submodule.subset_span ⟨x₂, hx₂, rfl⟩
  have hθ2 : (θ : K) ^ 2 = (d : K) := by simpa [eq_intCast] using NumberField.coe_gen_sq hmin
  have hx₂_sq : (x₂ : K) ^ 2 = ((c ^ 2 * ((m : ℚ) ^ 2 + (d : ℚ)) : ℚ) : K) -
      ((2 * c ^ 2 * (m : ℚ) : ℚ) : K) * (θ : K) := by
    rw [hx₂_coe]; push_cast; linear_combination (c : K) ^ 2 * hθ2
  have hmulθ_mem : ((2 * c ^ 2 * (m : ℚ) : ℚ) : K) * (θ : K) ∈ S := by
    have hsub := S.sub_mem (S.smul_mem (c ^ 2 * ((m : ℚ) ^ 2 + (d : ℚ))) h1S) hx₂S
    rwa [Algebra.smul_def, eq_ratCast, mul_one, hx₂_sq, sub_sub_cancel] at hsub
  have hcoeff_ne : (2 * c ^ 2 * (m : ℚ) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hc)) (Int.cast_ne_zero.mpr hm)
  have hθS : (θ : K) ∈ S := by
    have hsm := S.smul_mem (2 * c ^ 2 * (m : ℚ))⁻¹ hmulθ_mem
    rwa [Algebra.smul_def, eq_ratCast, ← mul_assoc, ← Rat.cast_mul,
      inv_mul_cancel₀ hcoeff_ne, Rat.cast_one, one_mul] at hsm
  rw [eq_top_iff]; intro z _; obtain ⟨z₂, z₁, rfl⟩ := NumberField.exists_eq_add_mul_gen hmin hgen z
  exact S.add_mem (by simpa [Algebra.smul_def] using S.smul_mem z₁ h1S)
    (by simpa [Algebra.smul_def] using S.smul_mem z₂ hθS)

private theorem mem_minimalVectors_conj_iff {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
    {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (a : K) (y : 𝓞 K) : y ∈ minimalVectors (NumberField.quadraticConj hmin hgen a) ↔
      NumberField.ringOfIntegersQuadraticConj hmin hgen y ∈ minimalVectors a := by
  let τ := NumberField.quadraticConj hmin hgen
  let οτ := NumberField.ringOfIntegersQuadraticConj hmin hgen
  have htr : unaryTrace (τ a) (y : K) = unaryTrace a ((οτ y : 𝓞 K) : K) := by
    rw [NumberField.coe_ringOfIntegersQuadraticConj hmin hgen y,
      ← unaryTrace_algEquiv τ a (τ (y : K)), NumberField.quadraticConj_involutive hmin hgen (y : K)]
  rw [mem_minimalVectors_iff, mem_minimalVectors_iff, unaryMin_algEquiv, htr]

private theorem perfectUnaryClassCount_eq_two_of_rd_data {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} {d m r : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hRD : IsRichaudDegertParam d m r) (hm2 : 2 ≤ m) {σ₁ : K →+* ℝ} (hθ : 0 < σ₁ (θ : K))
    {a : K} (ha_perf : IsPerfectUnary a) (hlt_a : σ₁ (NumberField.quadraticConj hmin hgen a) < σ₁ a)
    {x₂ : 𝓞 K} {c : ℚ} (hc : 0 < c) (hx₂_coe : (x₂ : K) = (c : K) * ((m : K) - (θ : K)))
    (h1_mem : (1 : 𝓞 K) ∈ minimalVectors a) (hx₂_mem : x₂ ∈ minimalVectors a)
    (hx₂_not_unit : ¬ IsUnit x₂)
    (hextra : ∀ x ∈ minimalVectors a, x ≠ 1 → x ≠ -1 → x ≠ x₂ → x ≠ -x₂ →
      ¬ IsUnit x ∧ (σ₁ (x : K)) ^ 2 < (σ₁ (NumberField.quadraticConj hmin hgen (x : K))) ^ 2 ∧
        (∀ u₀ : (𝓞 K)ˣ, ((u₀ : 𝓞 K) : K) = ((m ^ 2 + d : ℤ) : K) / ((|r| : ℤ) : K) +
            ((2 * m : ℤ) : K) / ((|r| : ℤ) : K) * (θ : K) →
          unaryTrace (NumberField.quadraticConj hmin hgen a) (((u₀ : 𝓞 K) : K) * (x : K)) ≠
            unaryMin (NumberField.quadraticConj hmin hgen a))) :
    perfectUnaryClassCount K = 2 := by
  have hdeg : Module.finrank ℚ K = 2 := NumberField.finrank_rat_eq_two hmin hgen
  have : IsTotallyReal K :=
    isTotallyReal_of_minpoly_eq_X_sq_sub_C_of_nonneg hmin hgen hRD.radicand_pos.le
  let τ := NumberField.quadraticConj hmin hgen
  let οτ := NumberField.ringOfIntegersQuadraticConj hmin hgen
  let σ₂ : K →+* ℝ := σ₁.comp τ.toRingHom
  obtain ⟨hne_emb, hcov, hσ₁τ, hσ₂τ⟩ := exists_ringHom_real_pair_with_conj hdeg hmin hgen σ₁
  have ha_tp : IsTotallyPositive a := ((isPerfectUnary_iff a).mp ha_perf).1
  have hσ₁a : 0 < σ₁ a := ha_tp.pos_of_ringHom_real σ₁
  have hσ₂a' : 0 < σ₂ a := ha_tp.pos_of_ringHom_real σ₂
  have hlt_a' : σ₂ a < σ₁ a := hlt_a
  let b : K := τ a; have hb_perf : IsPerfectUnary b := isPerfectUnary_map_algEquiv τ ha_perf
  have hmin_ab : unaryMin a = unaryMin b := (unaryMin_algEquiv τ a).symm
  have hx₂_sq_lt : (σ₁ (x₂ : K)) ^ 2 < (σ₂ (x₂ : K)) ^ 2 :=
    sq_sigma_lt_of_sub_gen hmin hgen hθ (k := (m : ℚ)) hc (by exact_mod_cast hRD.1)
      (Or.inl (by simpa using hx₂_coe))
  have hunit_min : ∀ x ∈ minimalVectors a, IsUnit x → x = 1 ∨ x = -1 := fun x hxa hxu ↦ by
    by_contra hnot; push Not at hnot
    by_cases hx2 : x = x₂ ∨ x = -x₂
    · rcases hx2 with rfl | rfl <;> [exact hx₂_not_unit hxu;
        exact hx₂_not_unit (by simpa using hxu.neg)]
    · push Not at hx2; exact (hextra x hxa hnot.1 hnot.2 hx2.1 hx2.2).1 hxu
  have hsq_lt : ∀ x ∈ minimalVectors a, x ≠ 1 → x ≠ -1 →
      (σ₁ (x : K)) ^ 2 < (σ₂ (x : K)) ^ 2 := fun x hxa hx1 hxm1 ↦ by
    by_cases hx2 : x = x₂ ∨ x = -x₂
    · rcases hx2 with rfl | rfl <;> [exact hx₂_sq_lt;
        simpa [RingOfIntegers.coe_eq_algebraMap, map_neg, neg_sq] using hx₂_sq_lt]
    · push Not at hx2; exact (hextra x hxa hx1 hxm1 hx2.1 hx2.2).2.1
  have hne_equiv : ¬ UnaryHomothetyEquiv a b := fun heqv ↦ by
    obtain ⟨q, v, hq, hba⟩ := (unaryHomothetyEquiv_iff a b).mp heqv
    have hmin_eq : unaryMin b = q * unaryMin a := by
      rw [hba, mul_assoc, unaryMin_ratCast_mul hq, unaryMin_mul_unit_sq]
    have hq1 : q = 1 := by nlinarith [hmin_ab, unaryMin_pos ha_tp]
    rw [hq1, Rat.cast_one, one_mul] at hba
    have h1_b : (1 : 𝓞 K) ∈ minimalVectors b := by
      rw [mem_minimalVectors_conj_iff, map_one]; exact h1_mem
    rw [hba, mem_minimalVectors_mul_unit_sq_iff, mul_one] at h1_b
    have hv_sq : ((v : 𝓞 K) : K) ^ 2 = 1 := by
      rcases hunit_min (v : 𝓞 K) h1_b (Units.isUnit v) with hv1 | hvm1 <;> [simp [hv1]; simp [hvm1]]
    rw [hv_sq, mul_one] at hba; exact hlt_a'.ne (congrArg σ₁ hba)
  have hinter₁ : minimalVectors a ∩ minimalVectors b = {1, -1} := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hxa, hxb⟩ ↦ ?_, ?_⟩
    · by_contra hnot; push Not at hnot; have hsq := hsq_lt x hxa hnot.1 hnot.2
      have htra : ((unaryTrace a (x : K) : ℚ) : ℝ) = ((unaryTrace b (x : K) : ℚ) : ℝ) := by
        rw [(mem_minimalVectors_iff a x).mp hxa, (mem_minimalVectors_iff b x).mp hxb, hmin_ab]
      rw [unaryTrace_eq_of_two_ringHom_real hne_emb hcov,
        unaryTrace_eq_of_two_ringHom_real hne_emb hcov, hσ₁τ, hσ₂τ] at htra; nlinarith
    · rintro (rfl | rfl)
      · exact ⟨h1_mem, (mem_minimalVectors_conj_iff hmin hgen a 1).mpr (by simpa using h1_mem)⟩
      · exact ⟨neg_mem_minimalVectors h1_mem, (mem_minimalVectors_conj_iff hmin hgen a (-1)).mpr
          (by simpa using neg_mem_minimalVectors h1_mem)⟩
  obtain ⟨u₀, hu₀_coe, hu₀_gt, hbridge⟩ := exists_richaudDegert_unit hmin hRD hm2 hθ
  have hu₀_sq : 1 < (σ₁ (u₀ : K)) ^ 2 := one_lt_pow₀ hu₀_gt (by norm_num)
  let ε : ℤ := if 0 < r then -1 else 1
  have hu₀_x₂ : (u₀ : 𝓞 K) * x₂ = (ε : 𝓞 K) * οτ x₂ := by
    apply RingOfIntegers.ext
    have hcoe_r : (((ε : 𝓞 K) * οτ x₂ : 𝓞 K) : K) = (ε : K) * τ (x₂ : K) := by
      rw [RingOfIntegers.coe_eq_algebraMap, map_mul, map_intCast,
        ← RingOfIntegers.coe_eq_algebraMap, NumberField.coe_ringOfIntegersQuadraticConj]
    have hτx₂ : τ (x₂ : K) = (c : K) * ((m : K) + (θ : K)) := by
      rw [hx₂_coe, map_mul, map_sub, map_ratCast, map_intCast, NumberField.quadraticConj_gen,
        sub_neg_eq_add]
    have hεK : (ε : K) = if 0 < r then (-1 : K) else 1 := by dsimp only [ε]; split_ifs <;> simp
    rw [show (((u₀ : 𝓞 K) * x₂ : 𝓞 K) : K) = ((u₀ : 𝓞 K) : K) * (x₂ : K) from
      map_mul (algebraMap (𝓞 K) K) _ _, hcoe_r, hτx₂, hx₂_coe, hεK]
    linear_combination (c : K) * hbridge
  have hx₂_bu : x₂ ∈ minimalVectors (b * ((u₀ : 𝓞 K) : K) ^ 2) := by
    rw [mem_minimalVectors_mul_unit_sq_iff, hu₀_x₂, mem_minimalVectors_conj_iff, map_mul,
      map_intCast, NumberField.ringOfIntegersQuadraticConj_involutive hmin hgen]
    dsimp only [ε]; split_ifs <;> [simpa using neg_mem_minimalVectors hx₂_mem; simpa using hx₂_mem]
  have hinter₂ : minimalVectors a ∩ minimalVectors (b * ((u₀ : 𝓞 K) : K) ^ 2) = {x₂, -x₂} := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hxa, hxbu⟩ ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;>
      [exact ⟨hx₂_mem, hx₂_bu⟩; exact ⟨neg_mem_minimalVectors hx₂_mem,
        neg_mem_minimalVectors hx₂_bu⟩]⟩
    by_cases hx1 : x = 1 ∨ x = -1
    · exfalso; rw [mem_minimalVectors_mul_unit_sq_iff, mem_minimalVectors_conj_iff] at hxbu
      have hxunit : IsUnit x := by rcases hx1 with rfl | rfl <;> simp
      have hyunit := ((Units.isUnit u₀).mul hxunit).map οτ.toMonoidHom
      have hinv := NumberField.ringOfIntegersQuadraticConj_involutive hmin hgen ((u₀ : 𝓞 K) * x)
      have hux_pm : (u₀ : 𝓞 K) * x = 1 ∨ (u₀ : 𝓞 K) * x = -1 := by
        rcases hunit_min _ hxbu hyunit with hy1 | hym1 <;>
          [exact Or.inl (hinv.symm.trans (by rw [hy1, map_one]));
           exact Or.inr (hinv.symm.trans (by rw [hym1, map_neg, map_one]))]
      have hsq1 : (((u₀ : 𝓞 K) : K) * (x : K)) ^ 2 = 1 := by
        rw [← map_mul (algebraMap (𝓞 K) K)]
        rcases hux_pm with h1 | hm1 <;> [rw [h1]; rw [hm1]] <;> simp
      rw [mul_pow, show (x : K) ^ 2 = 1 by rcases hx1 with rfl | rfl <;> simp, mul_one] at hsq1
      exact hu₀_sq.ne' (by rw [← RingOfIntegers.coe_eq_algebraMap, ← map_pow, hsq1, map_one])
    · push Not at hx1; by_contra hnot2; push Not at hnot2
      rw [mem_minimalVectors_mul_unit_sq_iff, mem_minimalVectors_iff,
        show (((u₀ : 𝓞 K) * x : 𝓞 K) : K) = ((u₀ : 𝓞 K) : K) * (x : K) from
          map_mul (algebraMap (𝓞 K) K) _ _] at hxbu
      exact (hextra x hxa hx1.1 hx1.2 hnot2.1 hnot2.2).2.2 u₀ hu₀_coe hxbu
  have hx₂_ne : x₂ ≠ 0 := ne_zero_of_mem_minimalVectors ha_tp hx₂_mem
  have hx₂_ne_pm1 : x₂ ≠ 1 ∧ x₂ ≠ -1 :=
    ⟨fun h ↦ hx₂_sq_lt.ne (by simp [h]), fun h ↦ hx₂_sq_lt.ne (by simp [h])⟩
  have hratio₂ : σ₂ a / σ₁ a < σ₂ b / σ₁ b := by
    rw [hσ₁τ, hσ₂τ]; exact ((div_lt_one hσ₁a).mpr hlt_a').trans ((one_lt_div hσ₂a').mpr hlt_a')
  let c_form : K := b * ((u₀ : 𝓞 K) : K) ^ 2
  have hc_tp : IsTotallyPositive c_form := ((isPerfectUnary_iff _).mp (hb_perf.mul_unit_sq u₀)).1
  have hratio₁ : σ₂ c_form / σ₁ c_form < σ₂ a / σ₁ a := by
    have h1_not_c : (1 : 𝓞 K) ∉ minimalVectors c_form := fun h1c ↦ by
      have h1_inter : (1 : 𝓞 K) ∈ minimalVectors a ∩ minimalVectors c_form := ⟨h1_mem, h1c⟩
      rw [hinter₂] at h1_inter; rcases h1_inter with h1 | hm1
      · exact hx₂_ne_pm1.1 h1.symm
      · exact hx₂_ne_pm1.2 (neg_eq_iff_eq_neg.mp hm1.symm)
    have hmin_c : unaryMin c_form = unaryMin a := (unaryMin_mul_unit_sq b u₀).trans hmin_ab.symm
    have htr1_gt_q : unaryMin a < unaryTrace c_form (1 : K) := by
      rw [← hmin_c]; exact lt_of_le_of_ne (unaryMin_le hc_tp one_ne_zero)
        (Ne.symm ((mem_minimalVectors_iff c_form 1).not.mp h1_not_c))
    have htr1_a : σ₁ a + σ₂ a = (unaryMin a : ℝ) := by
      have h := unaryTrace_eq_of_two_ringHom_real hne_emb hcov a 1
      rw [show unaryTrace a (1 : K) = unaryMin a by
        simpa using (mem_minimalVectors_iff a 1).mp h1_mem] at h
      simpa only [map_one, one_pow, mul_one] using h.symm
    have htr1_c : (unaryMin a : ℝ) < σ₁ c_form + σ₂ c_form := by
      have hltR := Rat.cast_lt (K := ℝ).mpr htr1_gt_q
      rw [unaryTrace_eq_of_two_ringHom_real hne_emb hcov c_form 1] at hltR
      simpa only [map_one, one_pow, mul_one] using hltR
    have htrx₂_eq : σ₁ a * (σ₁ (x₂ : K)) ^ 2 + σ₂ a * (σ₂ (x₂ : K)) ^ 2 =
        σ₁ c_form * (σ₁ (x₂ : K)) ^ 2 + σ₂ c_form * (σ₂ (x₂ : K)) ^ 2 := by
      rw [← unaryTrace_eq_of_two_ringHom_real hne_emb hcov a (x₂ : K),
        ← unaryTrace_eq_of_two_ringHom_real hne_emb hcov c_form (x₂ : K),
        (mem_minimalVectors_iff a x₂).mp hx₂_mem,
        (mem_minimalVectors_iff c_form x₂).mp hx₂_bu, hmin_c]
    have hX₁_pos : 0 < (σ₁ (x₂ : K)) ^ 2 :=
      sq_pos_of_ne_zero ((map_ne_zero σ₁).mpr (RingOfIntegers.coe_ne_zero_iff.mpr hx₂_ne))
    have hσ₁c_pos := hc_tp.pos_of_ringHom_real σ₁; have hσ₂c_pos := hc_tp.pos_of_ringHom_real σ₂
    have hσ₂c_lt : σ₂ c_form < σ₂ a := by nlinarith
    have hσ₁a_lt : σ₁ a < σ₁ c_form := by nlinarith
    exact (div_lt_div_iff₀ hσ₁c_pos hσ₁a).mpr (by nlinarith)
  exact quadratic_perfectUnaryClassCount_eq_two_of_two_forms hdeg hne_emb hcov ha_perf hb_perf
    hne_equiv hmin_ab hu₀_sq one_ne_zero hx₂_ne hinter₁ hinter₂ hratio₁ hratio₂

private theorem coe_halfShift_sub_halfGen {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
    {d m : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d) (hd4 : d % 4 = 1) (hodd : Odd m) :
    (((((m + 1) / 2 : ℤ) : 𝓞 K) - NumberField.halfGen hmin hd4 : 𝓞 K) : K) =
      ((1 / 2 : ℚ) : K) * ((m : K) - (θ : K)) := by
  have h2pK : 2 * (((m + 1) / 2 : ℤ) : K) = (m : K) + 1 := by
    exact_mod_cast (by obtain ⟨k, hk⟩ := hodd; omega : 2 * ((m + 1) / 2) = m + 1)
  rw [RingOfIntegers.coe_eq_algebraMap, map_sub, map_intCast,
    ← RingOfIntegers.coe_eq_algebraMap, NumberField.coe_halfGen]
  push_cast; linear_combination (1 / 2 : K) * h2pK

/-- Minimum, minimal vectors, and perfection of `richaudDegertFormModFourNeOne` when
`d % 4 ≠ 1`. -/
theorem richaudDegertFormModFourNeOne_perfection {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} {d m r : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hsf : Squarefree d) (hRD : IsRichaudDegertParam d m r) (hd4 : d % 4 ≠ 1)
    (hnotT : ¬ IsTypeT1to4 d) :
    let a := richaudDegertFormModFourNeOne d m θ
    IsPerfectUnary a ∧ unaryMin a = 4 * (m : ℚ) * (d : ℚ) ∧ minimalVectors a =
      if r - 1 = -m then
        {1, -1, (m : 𝓞 K) - θ, -((m : 𝓞 K) - θ), (2 : 𝓞 K) - θ, -((2 : 𝓞 K) - θ)}
      else {1, -1, (m : 𝓞 K) - θ, -((m : 𝓞 K) - θ)} := by
  have hd := hRD.radicand_pos
  have : IsTotallyReal K := isTotallyReal_of_minpoly_eq_X_sq_sub_C_of_nonneg hmin hgen hd.le
  obtain ⟨hm2, _, _, _⟩ := richaudDegert_param_bounds hsf hRD (Or.inl hd4) hnotT
  obtain ⟨σ₁, hθ⟩ := exists_ringHom_real_pos_gen_rd hmin hgen hd
  let a := richaudDegertFormModFourNeOne d m θ; rcases hRD with ⟨hm, hgt, hle, hdvd, hd_eq⟩
  have hRD' : IsRichaudDegertParam d m r := ⟨hm, hgt, hle, hdvd, hd_eq⟩
  obtain ⟨_, _, _, ha_tp⟩ := rdForm_pos_and_conj_lt hmin hgen hRD' hθ
    (richaudDegertFormModFourNeOne_def d m θ) (by nlinarith) (by nlinarith)
  have htr_eval : ∀ x₁ x₂ : ℤ, unaryTrace a ((x₁ : K) + (x₂ : K) * (θ : K)) = (4 * (d : ℚ)) *
      (BinaryQuadraticForm.mk (m : ℚ) ((r - 1 : ℤ) : ℚ) (m : ℚ)).eval
        ((x₁ + m * x₂ : ℤ) : ℚ) (x₂ : ℚ) := fun x₁ x₂ ↦ by
    have ha_rat : a = (((2 * m * d : ℤ) : ℚ) : K) + (((m ^ 2 + d - 1 : ℤ) : ℚ) : K) * (θ : K) := by
      simp [a, richaudDegertFormModFourNeOne]
    have hdQ : (d : ℚ) = (m : ℚ) ^ 2 + (r : ℚ) := by exact_mod_cast hd_eq
    rw [ha_rat, unaryTrace_basis_mod_four_ne_one_rd hmin hgen, BinaryQuadraticForm.eval_def]
    push_cast; rw [hdQ]; ring
  obtain ⟨hmin_raw, hvec_raw⟩ := unaryMin_and_minimalVectors_of_shifted_bqr ha_tp
    (coeffs_mod_four_ne_one_rd hmin hgen hsf hd4) (by exact_mod_cast hm)
    (by exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ : |r - 1| ≤ m))
    (by exact_mod_cast (by omega : r - 1 ≠ m)) (by positivity) htr_eval
  have hmin_a : unaryMin a = 4 * (m : ℚ) * (d : ℚ) := by linarith [hmin_raw]
  have hvec_a : minimalVectors a = if r - 1 = -m then
      {1, -1, (m : 𝓞 K) - θ, -((m : 𝓞 K) - θ), (2 : 𝓞 K) - θ, -((2 : 𝓞 K) - θ)}
      else {1, -1, (m : 𝓞 K) - θ, -((m : 𝓞 K) - θ)} := by
    rw [hvec_raw]; have hiff : ((r - 1 : ℤ) : ℚ) = -(m : ℚ) ↔ r - 1 = -m := by norm_cast
    by_cases hrm : r - 1 = -m
    · obtain ⟨rfl, -, -⟩ := eq_seven_of_rem_sub_one_eq_neg hsf hRD' hd4 hnotT hrm
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr hrm) h,
        ite_eq_left_iff.mpr fun h ↦ absurd hrm h]; norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hrm,
        ite_eq_right_iff.mpr fun h ↦ absurd h hrm]
  exact ⟨isPerfectUnary_of_one_and_sub_gen hmin hgen ha_tp (x₂ := (m : 𝓞 K) - θ)
    (by rw [hvec_a]; split_ifs <;> simp) (by rw [hvec_a]; split_ifs <;> simp) one_ne_zero hm.ne'
    (by simp), hmin_a, hvec_a⟩

/-- Minimum, minimal vectors, and perfection of `richaudDegertFormModFourEqOne` when
`d % 4 = 1` and `Odd m`. -/
theorem richaudDegertFormModFourEqOne_perfection {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} {d m r : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hsf : Squarefree d) (hRD : IsRichaudDegertParam d m r) (hd4 : d % 4 = 1) (hodd : Odd m)
    (hnotT : ¬ IsTypeT1to4 d) :
    let a := richaudDegertFormModFourEqOne d m θ
    let p : ℤ := (m + 1) / 2; let ω := NumberField.halfGen hmin hd4
    IsPerfectUnary a ∧ unaryMin a = 4 * (m : ℚ) * (d : ℚ) ∧
      minimalVectors a = {1, -1, (p : 𝓞 K) - ω, -((p : 𝓞 K) - ω)} := by
  have hd := hRD.radicand_pos
  have : IsTotallyReal K := isTotallyReal_of_minpoly_eq_X_sq_sub_C_of_nonneg hmin hgen hd.le
  obtain ⟨_, _, _, hd4_bnds⟩ := richaudDegert_param_bounds hsf hRD (Or.inr hodd) hnotT
  obtain ⟨_, _, hm9⟩ := hd4_bnds hd4; obtain ⟨σ₁, hθ⟩ := exists_ringHom_real_pos_gen_rd hmin hgen hd
  let a := richaudDegertFormModFourEqOne d m θ
  let p : ℤ := (m + 1) / 2; let ω := NumberField.halfGen hmin hd4
  rcases hRD with ⟨hm, hgt, hle, hdvd, hd_eq⟩
  obtain ⟨_, _, _, ha_tp⟩ := rdForm_pos_and_conj_lt hmin hgen ⟨hm, hgt, hle, hdvd, hd_eq⟩ hθ
    (richaudDegertFormModFourEqOne_def d m θ) (by nlinarith) (by nlinarith)
  have htr_eval : ∀ x₁ x₂ : ℤ, unaryTrace a ((x₁ : K) + (x₂ : K) * (ω : K)) = (d : ℚ) *
      (BinaryQuadraticForm.mk (4 * (m : ℚ)) ((2 * (r - 4) : ℤ) : ℚ) (4 * (m : ℚ))).eval
        ((x₁ + p * x₂ : ℤ) : ℚ) (x₂ : ℚ) := fun x₁ x₂ ↦ by
    have ha_rat : a = (((2 * m * d : ℤ) : ℚ) : K) + (((m ^ 2 + d - 4 : ℤ) : ℚ) : K) * (θ : K) := by
      simp [a, richaudDegertFormModFourEqOne]
    have hdQ : (d : ℚ) = (m : ℚ) ^ 2 + (r : ℚ) := by exact_mod_cast hd_eq
    have h2pQ : 2 * (p : ℚ) = (m : ℚ) + 1 := by
      exact_mod_cast (by obtain ⟨k, hk⟩ := hodd; dsimp only [p]; omega : 2 * p = m + 1)
    have hpQ : (p : ℚ) = ((m : ℚ) + 1) / 2 := by linarith
    rw [ha_rat, unaryTrace_basis_mod_four_eq_one_rd hmin hgen hd4, BinaryQuadraticForm.eval_def]
    push_cast; rw [hdQ, hpQ]; ring
  have hhb_lt : |((2 * (r - 4) : ℤ) : ℚ)| < 4 * (m : ℚ) := by
    exact_mod_cast (abs_lt.mpr ⟨by omega, by omega⟩ : |2 * (r - 4)| < 4 * m)
  obtain ⟨hmin_raw, hvec_raw⟩ := unaryMin_and_minimalVectors_of_shifted_bqr ha_tp
    (coeffs_mod_four_eq_one_rd hmin hgen hsf hd4) (by positivity) hhb_lt.le
    (fun heq ↦ hhb_lt.ne (by rw [heq, abs_of_pos (by positivity)])) (by positivity) htr_eval
  have hmin_a : unaryMin a = 4 * (m : ℚ) * (d : ℚ) := by linarith [hmin_raw]
  have hvec_a : minimalVectors a = {1, -1, (p : 𝓞 K) - ω, -((p : 𝓞 K) - ω)} := by
    rw [hvec_raw, ite_eq_right_iff.mpr fun heq ↦ False.elim (hhb_lt.ne
      (by rw [heq, abs_neg, abs_of_pos (by positivity)]))]
  exact ⟨isPerfectUnary_of_one_and_sub_gen hmin hgen ha_tp (x₂ := (p : 𝓞 K) - ω)
    (by rw [hvec_a]; simp) (by rw [hvec_a]; simp) (by norm_num) hm.ne'
    (coe_halfShift_sub_halfGen hmin hd4 hodd), hmin_a, hvec_a⟩

end ExplicitPerfectFormsAndSharedCriterion

section Theorem2

/-- For a real quadratic field `K = ℚ(√d)` of Richaud-Degert type `d = m^2 + r` (`Squarefree d`),
if `d % 4 ≠ 1 ∨ Odd m` and `K` is not unit reducible, then `perfectUnaryClassCount K = 2`. -/
theorem thm2_perfectUnaryClassCount_eq_two {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} {d m r : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hsf : Squarefree d) (hRD : IsRichaudDegertParam d m r) (hpar : d % 4 ≠ 1 ∨ Odd m)
    (hnur : ¬ IsUnitReducible K) : perfectUnaryClassCount K = 2 := by
  have hd := hRD.radicand_pos
  have hnotT : ¬ IsTypeT1to4 d := mt (isUnitReducible_iff_isTypeT1to4 hmin hgen hsf hd).mpr hnur
  obtain ⟨hm2, habs2, _, hd4_bnds⟩ := richaudDegert_param_bounds hsf hRD hpar hnotT
  obtain ⟨σ₁, hθ⟩ := exists_ringHom_real_pos_gen_rd hmin hgen hd
  let τ := NumberField.quadraticConj hmin hgen
  by_cases hd4 : d % 4 = 1
  · have hodd : Odd m := hpar.resolve_left (not_not.mpr hd4)
    obtain ⟨_, habs8, hm9⟩ := hd4_bnds hd4
    obtain ⟨ha_perf, _, hvec_a⟩ :=
      richaudDegertFormModFourEqOne_perfection hmin hgen hsf hRD hd4 hodd hnotT
    obtain ⟨_, _, hlt_a, _⟩ := rdForm_pos_and_conj_lt hmin hgen hRD hθ
      (richaudDegertFormModFourEqOne_def d m θ)
      (by have := hRD.2.2.2.2; have := hRD.2.1; nlinarith)
      (by have := hRD.2.1; have := hRD.2.2.1; nlinarith)
    let x₂ : 𝓞 K := (((m + 1) / 2 : ℤ) : 𝓞 K) - NumberField.halfGen hmin hd4
    have hx₂_coe := coe_halfShift_sub_halfGen hmin hd4 hodd
    have hx₂_not_unit : ¬ IsUnit x₂ := fun hu ↦ by
      have hnorm_x₂ : Algebra.norm ℚ (x₂ : K) = -(r : ℚ) / 4 := by
        rw [show (x₂ : K) = (((m : ℚ) / 2 : ℚ) : K) + (((-1 / 2 : ℚ) : ℚ) : K) * (θ : K) by
            dsimp only [x₂]; rw [hx₂_coe]; push_cast; ring,
          NumberField.norm_add_mul_gen hmin hgen,
          show (d : ℚ) = (m : ℚ) ^ 2 + (r : ℚ) by exact_mod_cast hRD.2.2.2.2]; ring
      have hcn := Algebra.coe_norm_int x₂; rw [hnorm_x₂] at hcn
      have habsQ : (8 : ℚ) ≤ |(r : ℚ)| := by exact_mod_cast habs8
      have habs1 : |((Algebra.norm ℤ x₂ : ℤ) : ℚ)| = 1 := by
        rcases Int.isUnit_iff.mp (hu.map (Algebra.norm ℤ)) with h1 | hm1 <;> [simp [h1]; simp [hm1]]
      rw [hcn, neg_div, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 4)] at habs1
      linarith
    refine perfectUnaryClassCount_eq_two_of_rd_data hmin hgen hRD hm2 hθ ha_perf hlt_a
      (c := 1 / 2) (by norm_num) hx₂_coe (by rw [hvec_a]; simp) (by rw [hvec_a]; simp)
      hx₂_not_unit ?_
    intro x hxa hx1 hxm1 hx2 hnx2; rw [hvec_a] at hxa
    change x ∈ ({1, -1, x₂, -x₂} : Set (𝓞 K)) at hxa
    rcases hxa with rfl | rfl | rfl | rfl <;> contradiction
  · obtain ⟨ha_perf, hmin_a, hvec_a⟩ :=
      richaudDegertFormModFourNeOne_perfection hmin hgen hsf hRD hd4 hnotT
    obtain ⟨_, _, hlt_a, _⟩ := rdForm_pos_and_conj_lt hmin hgen hRD hθ
      (richaudDegertFormModFourNeOne_def d m θ)
      (by have := hRD.2.2.2.2; have := hRD.2.1; nlinarith)
      (by have := hRD.2.1; have := hRD.2.2.1; nlinarith)
    let a := richaudDegertFormModFourNeOne d m θ
    have hnot_unit_sub : ∀ k : ℤ, |k ^ 2 - d| ≥ 2 → ¬ IsUnit ((k : 𝓞 K) - θ) := fun k hk hu ↦ by
      have hn : Algebra.norm ℤ ((k : 𝓞 K) - θ) = k ^ 2 - d := by
        rw [show ((k : 𝓞 K) - θ) = (k : 𝓞 K) + (-1 : ℤ) * θ by ring,
          TauCeti.NumberField.norm_int_add_mul_gen hmin hgen]; ring
      rcases Int.isUnit_iff.mp (hu.map (Algebra.norm ℤ)) with h1 | hm1
      · rw [hn] at h1; rw [h1] at hk; norm_num at hk
      · rw [hn] at hm1; rw [hm1] at hk; norm_num at hk
    have hmr : |m ^ 2 - d| ≥ 2 := by rwa [show m ^ 2 - d = -r by linarith [hRD.2.2.2.2], abs_neg]
    have hcoe_2sub : (((2 : 𝓞 K) - θ : 𝓞 K) : K) = (2 : K) - (θ : K) := by
      rw [RingOfIntegers.coe_eq_algebraMap, map_sub, map_ofNat, RingOfIntegers.coe_eq_algebraMap]
    have hcoe_neg2sub : ((-((2 : 𝓞 K) - θ) : 𝓞 K) : K) = -((2 : K) - (θ : K)) := by
      rw [RingOfIntegers.coe_eq_algebraMap, map_neg, ← RingOfIntegers.coe_eq_algebraMap, hcoe_2sub]
    refine perfectUnaryClassCount_eq_two_of_rd_data hmin hgen hRD hm2 hθ ha_perf hlt_a
      (c := 1) one_pos (x₂ := (m : 𝓞 K) - θ) (by simp) (by rw [hvec_a]; split_ifs <;> simp)
      (by rw [hvec_a]; split_ifs <;> simp) (hnot_unit_sub m hmr) ?_
    intro x hxa hx1 hxm1 hx2 hnx2; rw [hvec_a] at hxa
    split_ifs at hxa with hrm
    · obtain ⟨hm3, hr2, hd7⟩ := eq_seven_of_rem_sub_one_eq_neg hsf hRD hd4 hnotT hrm
      subst hm3; subst hr2; subst hd7
      have h7_tr : ∀ u₀ : (𝓞 K)ˣ, ((u₀ : 𝓞 K) : K) =
            ((3 ^ 2 + 7 : ℤ) : K) / ((|-2| : ℤ) : K) +
              ((2 * 3 : ℤ) : K) / ((|-2| : ℤ) : K) * (θ : K) →
          unaryTrace (τ a) (((u₀ : 𝓞 K) : K) * ((2 : K) - (θ : K))) ≠ unaryMin (τ a) := by
        intro u₀ hu₀_coe
        have hθ7 : (θ : K) ^ 2 = 7 := by simpa using NumberField.coe_gen_sq hmin
        have hu₀_7 : ((u₀ : 𝓞 K) : K) = 8 + 3 * (θ : K) := by rw [hu₀_coe]; norm_num
        have hτa_7 : τ a = ((42 : ℚ) : K) + ((-15 : ℚ) : K) * (θ : K) := by
          dsimp only [a, richaudDegertFormModFourNeOne, τ]
          simp only [map_add, map_mul, map_intCast, NumberField.quadraticConj_gen]; norm_num
        have hux : ((u₀ : 𝓞 K) : K) * ((2 : K) - (θ : K)) =
            ((-5 : ℤ) : K) + ((-2 : ℤ) : K) * (θ : K) := by
          rw [hu₀_7]; push_cast; linear_combination -3 * hθ7
        rw [unaryMin_algEquiv, hmin_a, hτa_7, hux, unaryTrace_basis_mod_four_ne_one_rd hmin hgen]
        norm_num
      rcases hxa with rfl | rfl | h | h | rfl | rfl
      · exact absurd rfl hx1
      · exact absurd rfl hxm1
      · exact absurd h hx2
      · exact absurd h hnx2
      · refine ⟨by rw [← Int.cast_two (R := 𝓞 K)]; exact hnot_unit_sub 2 (by norm_num),
          sq_sigma_lt_of_sub_gen hmin hgen hθ (c := 1) (k := 2) one_pos (by norm_num)
            (Or.inl (by rw [hcoe_2sub]; norm_num)),
          fun u₀ hu₀ ↦ by rw [hcoe_2sub]; exact h7_tr u₀ hu₀⟩
      · refine ⟨fun hu ↦ hnot_unit_sub 2 (by norm_num) (by rw [Int.cast_two]; simpa using hu.neg),
          sq_sigma_lt_of_sub_gen hmin hgen hθ (c := 1) (k := 2) one_pos (by norm_num)
            (Or.inr (by rw [hcoe_neg2sub]; norm_num)),
          fun u₀ hu₀ ↦ by rw [hcoe_neg2sub, mul_neg, unaryTrace_neg_right]; exact h7_tr u₀ hu₀⟩
    · rcases hxa with rfl | rfl | h | h <;> contradiction

/-- When `d % 4 ≠ 1`, any squarefree Richaud-Degert field `K = ℚ(√d)` (`IsRichaudDegert d`)
that is not unit reducible satisfies `perfectUnaryClassCount K = 2`. -/
theorem thm2_perfectUnaryClassCount_eq_two_of_mod_four_ne_one {K : Type*} [Field K]
    [NumberField K] {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d)
    (hRD : IsRichaudDegert d) (hd4 : d % 4 ≠ 1) (hnur : ¬ IsUnitReducible K) :
    perfectUnaryClassCount K = 2 := by
  obtain ⟨m, r, hparam⟩ := hRD
  exact thm2_perfectUnaryClassCount_eq_two hmin hgen hsf hparam (Or.inl hd4) hnur

end Theorem2

end Papers.arxiv_2207_06385
