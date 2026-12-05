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

public import Mathlib.NumberTheory.NumberField.Units.Regulator
public import Papers.arxiv_2207_06385.QuadraticCriteria
public import TauCeti.NumberTheory.NumberField.Quadratic.RingOfIntegers

import PaperLib.NumberTheory.GeometryOfNumbers.EuclideanMinkowski
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
import TauCeti.NumberTheory.NumberField.Quadratic.Norm
import TauCeti.NumberTheory.NumberField.Units.Regulator.Basic

/-!
# Real Quadratic Unit Reducibility and Classification of `n_K = 1` (Theorem 1)

This module formalizes the complete classification of unit reducible real quadratic number fields
$K = \mathbb{Q}(\sqrt{d})$ ($d > 0$ squarefree, $d \neq 1$) and deduces Theorem 1 (`n_K = 1` if and
only if `d` belongs to types `T1`–`T4`):

- `Papers.arxiv_2207_06385.IsTypeT1to4`: the four families `T1` ($m^2 + 1$, $m$ odd),
  `T2` ($m^2 - 1$, $m > 0$ even), `T3` ($m^2 + 4$, $m$ odd), and `T4` ($m^2 - 4$, $m > 3$ odd).
- `Papers.arxiv_2207_06385.isReducedUnary_iff_tanh_regulator`: hyperbolic-tangent boundary
  characterization `|a₂| / a₁ ≤ Real.tanh (regulator K) / Real.sqrt d` of the reduction domain
  `\mathcal{F}_K`.
- `Papers.arxiv_2207_06385.isUnitReducible_of_isTypeT1to4`: sufficiency of types `T1`–`T4` via
  explicit units and shifted reduced binary quadratic forms.
- `Papers.arxiv_2207_06385.not_isUnitReducible_of_sqrt_discr_div_two_cosh_lt`: Minkowski's convex
  body criterion showing `√|Δ_K| / (2 cosh R_K) < π / 4` implies `¬ IsUnitReducible K`.
- `Papers.arxiv_2207_06385.sqrt_discr_div_two_cosh_lt_of_not_isTypeT1to4`: fundamental-unit
  coordinate analysis showing `¬ IsTypeT1to4 d` implies `√|Δ_K| / (2 cosh R_K) < π / 4`.
- `Papers.arxiv_2207_06385.isUnitReducible_iff_isTypeT1to4` and
  `Papers.arxiv_2207_06385.thm1_perfectUnaryClassCount_eq_one_iff`: Theorem 1.

## Source correspondence

- `main.tex` (`arXiv:2207.06385`): Section 2.1 (Real quadratic
  fields, `\label{ineq2}`–`\label{ineq5}`) and Section 4 (Theorem 1).

## Formalization Notes

None.
-/

public section

open NumberField NumberField.Units Module Polynomial TauCeti
open scoped NumberField

namespace Papers.arxiv_2207_06385

section TypeT1to4AndQuadraticCoordinates

/-- The four real quadratic radicand families `T1`–`T4` of Theorem 1:
- `T1`: `d = m^2 + 1` with `m : ℕ` odd;
- `T2`: `d = m^2 - 1` with `m : ℕ` even and `0 < m`;
- `T3`: `d = m^2 + 4` with `m : ℕ` odd;
- `T4`: `d = m^2 - 4` with `m : ℕ` odd and `3 < m`. -/
def IsTypeT1to4 (d : ℤ) : Prop :=
  (∃ m : ℕ, Odd m ∧ d = (m : ℤ) ^ 2 + 1) ∨
  (∃ m : ℕ, Even m ∧ 0 < m ∧ d = (m : ℤ) ^ 2 - 1) ∨
  (∃ m : ℕ, Odd m ∧ d = (m : ℤ) ^ 2 + 4) ∨
  (∃ m : ℕ, Odd m ∧ 3 < m ∧ d = (m : ℤ) ^ 2 - 4)

/-- Definitional unfolding of `IsTypeT1to4`. -/
theorem isTypeT1to4_iff (d : ℤ) :
    IsTypeT1to4 d ↔
      (∃ m : ℕ, Odd m ∧ d = (m : ℤ) ^ 2 + 1) ∨
      (∃ m : ℕ, Even m ∧ 0 < m ∧ d = (m : ℤ) ^ 2 - 1) ∨
      (∃ m : ℕ, Odd m ∧ d = (m : ℤ) ^ 2 + 4) ∨
      (∃ m : ℕ, Odd m ∧ 3 < m ∧ d = (m : ℤ) ^ 2 - 4) :=
  Iff.rfl

private theorem trace_add_mul_gen {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (a₁ a₂ : ℚ) :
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

private theorem pos_fst_of_isTotallyPositive_add_mul_gen {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd : 0 < d) {a₁ a₂ : ℚ}
    (ha : IsTotallyPositive ((a₁ : K) + (a₂ : K) * (θ : K))) : 0 < a₁ := by
  have : IsTotallyReal K := isTotallyReal_of_minpoly_eq_X_sq_sub_C_of_nonneg hmin hgen hd.le
  obtain ⟨σ₁, σ₂, hne, hcov⟩ :=
    exists_two_ringHom_real_of_finrank_eq_two (NumberField.finrank_rat_eq_two hmin hgen)
  have htr : ((2 * a₁ : ℚ) : ℝ) =
      σ₁ ((a₁ : K) + (a₂ : K) * (θ : K)) + σ₂ ((a₁ : K) + (a₂ : K) * (θ : K)) := by
    rw [← trace_add_mul_gen hmin hgen a₁ a₂]; exact trace_eq_add_of_two_ringHom_real hne hcov _
  have hsum : (0 : ℝ) < ((2 * a₁ : ℚ) : ℝ) :=
    htr ▸ add_pos (ha.pos_of_ringHom_real σ₁) (ha.pos_of_ringHom_real σ₂)
  linarith [Rat.cast_pos.mp hsum]

private theorem coeffs_of_adjoin_sq {R : Type*} [CommRing R] {α : R} {c₁ c₀ : ℤ}
    (hα : α ^ 2 = (c₁ : R) * α + (c₀ : R)) {x : R} (hx : x ∈ Algebra.adjoin ℤ {α}) :
    ∃ x₁ x₂ : ℤ, x = (x₁ : R) + (x₂ : R) * α := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
  · intro y hy; rw [Set.mem_singleton_iff.mp hy]; exact ⟨0, 1, by simp⟩
  · intro r; exact ⟨r, 0, by simp [eq_intCast]⟩
  · rintro _ _ _ _ ⟨x₁, x₂, rfl⟩ ⟨y₁, y₂, rfl⟩; exact ⟨x₁ + y₁, x₂ + y₂, by push_cast; ring⟩
  · rintro _ _ _ _ ⟨x₁, x₂, rfl⟩ ⟨y₁, y₂, rfl⟩
    refine ⟨x₁ * y₁ + c₀ * (x₂ * y₂), x₁ * y₂ + x₂ * y₁ + c₁ * (x₂ * y₂), ?_⟩
    push_cast; linear_combination (x₂ : R) * (y₂ : R) * hα

private theorem coeffs_mod_four_ne_one {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) (hd4 : d % 4 ≠ 1)
    (x : 𝓞 K) : ∃ x₁ x₂ : ℤ, x = (x₁ : 𝓞 K) + (x₂ : 𝓞 K) * θ :=
  coeffs_of_adjoin_sq (c₁ := 0) (c₀ := d)
    (by simpa [eq_intCast] using NumberField.gen_sq hmin)
    (NumberField.adjoin_gen_eq_top_of_mod_four_ne_one hmin hgen hsf hd4 ▸ Algebra.mem_top)

private theorem coeffs_mod_four_eq_one {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) (hd4 : d % 4 = 1)
    (x : 𝓞 K) : ∃ x₁ x₂ : ℤ, x = (x₁ : 𝓞 K) + (x₂ : 𝓞 K) * NumberField.halfGen hmin hd4 := by
  let ω := NumberField.halfGen hmin hd4
  have hω2 : ω ^ 2 = (1 : ℤ) * ω + (((d - 1) / 4 : ℤ) : 𝓞 K) := by
    have hae := minpoly.aeval ℤ ω
    have h4 : (1 - d) / 4 = -((d - 1) / 4) := by omega
    rw [NumberField.minpoly_halfGen hmin hd4, map_add, map_sub, map_pow, aeval_X, aeval_C,
      h4, algebraMap_int_eq, eq_intCast, Int.cast_neg] at hae
    push_cast; linear_combination hae
  exact coeffs_of_adjoin_sq hω2
    (NumberField.adjoin_halfGen_eq_top_of_mod_four_eq_one hmin hgen hsf hd4 ▸ Algebra.mem_top)

private theorem unaryTrace_basis_mod_four_ne_one {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (a₁ a₂ : ℚ) (x₁ x₂ : ℤ) :
    unaryTrace ((a₁ : K) + (a₂ : K) * (θ : K)) ((x₁ : K) + (x₂ : K) * (θ : K)) =
      2 * (a₁ * ((x₁ : ℚ) ^ 2 + (d : ℚ) * (x₂ : ℚ) ^ 2) +
        2 * (d : ℚ) * a₂ * (x₁ : ℚ) * (x₂ : ℚ)) := by
  have hθ2 : (θ : K) ^ 2 = (d : K) := by simpa [eq_intCast] using NumberField.coe_gen_sq hmin
  have hmul : ((a₁ : K) + (a₂ : K) * (θ : K)) * ((x₁ : K) + (x₂ : K) * (θ : K)) ^ 2 =
      (((a₁ * ((x₁ : ℚ) ^ 2 + (d : ℚ) * (x₂ : ℚ) ^ 2) +
          2 * (d : ℚ) * a₂ * (x₁ : ℚ) * (x₂ : ℚ) : ℚ) : K) +
        (((2 * a₁ * (x₁ : ℚ) * (x₂ : ℚ) +
          a₂ * ((x₁ : ℚ) ^ 2 + (d : ℚ) * (x₂ : ℚ) ^ 2) : ℚ) : K) * (θ : K))) := by
    push_cast; linear_combination ((a₁ : K) * (x₂ : K) ^ 2 + 2 * (a₂ : K) * (x₁ : K) * (x₂ : K) +
      (a₂ : K) * (x₂ : K) ^ 2 * (θ : K)) * hθ2
  rw [unaryTrace_def, hmul, trace_add_mul_gen hmin hgen]

private theorem unaryTrace_basis_mod_four_eq_one {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd4 : d % 4 = 1) (a₁ a₂ : ℚ) (x₁ x₂ : ℤ) :
    unaryTrace ((a₁ : K) + (a₂ : K) * (θ : K))
        ((x₁ : K) + (x₂ : K) * (NumberField.halfGen hmin hd4 : K)) =
      2 * (a₁ * (x₁ : ℚ) ^ 2 + (a₁ + (d : ℚ) * a₂) * (x₁ : ℚ) * (x₂ : ℚ) +
        (((1 + (d : ℚ)) / 4) * a₁ + ((d : ℚ) / 2) * a₂) * (x₂ : ℚ) ^ 2) := by
  have hθ2 : (θ : K) ^ 2 = (d : K) := by simpa [eq_intCast] using NumberField.coe_gen_sq hmin
  have hmul : ((a₁ : K) + (a₂ : K) * (θ : K)) *
        ((x₁ : K) + (x₂ : K) * (NumberField.halfGen hmin hd4 : K)) ^ 2 =
      (((a₁ * (x₁ : ℚ) ^ 2 + (a₁ + (d : ℚ) * a₂) * (x₁ : ℚ) * (x₂ : ℚ) +
          (((1 + (d : ℚ)) / 4) * a₁ + ((d : ℚ) / 2) * a₂) * (x₂ : ℚ) ^ 2 : ℚ) : K) +
        (((a₁ * (x₁ : ℚ) * (x₂ : ℚ) + (a₁ / 2) * (x₂ : ℚ) ^ 2 +
          a₂ * ((x₁ : ℚ) ^ 2 + (x₁ : ℚ) * (x₂ : ℚ) +
            ((1 + (d : ℚ)) / 4) * (x₂ : ℚ) ^ 2) : ℚ) : K) * (θ : K))) := by
    rw [NumberField.coe_halfGen]; push_cast
    linear_combination (((a₁ : K) + (a₂ : K) * (θ : K)) * ((x₂ : K) ^ 2 / 4) +
      (a₂ : K) * ((x₁ : K) * (x₂ : K) + (x₂ : K) ^ 2 / 2)) * hθ2
  rw [unaryTrace_def, hmul, trace_add_mul_gen hmin hgen]

private theorem exists_ringHom_real_pos_gen {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd : 0 < d) :
    ∃ σ₁ : K →+* ℝ, 0 < σ₁ (θ : K) := by
  have : IsTotallyReal K := isTotallyReal_of_minpoly_eq_X_sq_sub_C_of_nonneg hmin hgen hd.le
  obtain ⟨σ₀⟩ := IsTotallyReal.nonempty_ringHom_real (K := K)
  rcases lt_or_gt_of_ne ((map_ne_zero σ₀).mpr (NumberField.coe_gen_ne_zero hmin)) with hneg | hpos
  · refine ⟨σ₀.comp (NumberField.quadraticConj hmin hgen).toRingHom, ?_⟩
    change σ₀ ((NumberField.quadraticConj hmin hgen) (θ : K)) > 0
    rw [NumberField.quadraticConj_gen, map_neg]; linarith
  · exact ⟨σ₀, hpos⟩

private theorem quadratic_real_embedding_data {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) {σ₁ : K →+* ℝ} (hθ : 0 < σ₁ (θ : K)) :
    0 < d ∧
      ∃ (σ₂ : K →+* ℝ) (u : (𝓞 K)ˣ),
        σ₁ ≠ σ₂ ∧ (∀ σ : K →+* ℝ, σ = σ₁ ∨ σ = σ₂) ∧
        σ₁ (θ : K) = Real.sqrt (d : ℝ) ∧ σ₂ (θ : K) = -Real.sqrt (d : ℝ) ∧
        Subgroup.closure {u} ⊔ NumberField.Units.torsion K = ⊤ ∧
        1 < σ₁ (u : K) ∧
        NumberField.Units.regulator K = Real.log (σ₁ (u : K)) ∧
        σ₁ (u : K) * σ₂ (u : K) = ((Algebra.norm ℤ (u : 𝓞 K) : ℤ) : ℝ) ∧
        (Algebra.norm ℤ (u : 𝓞 K) = 1 ∨ Algebra.norm ℤ (u : 𝓞 K) = -1) := by
  have hsq : σ₁ (θ : K) ^ 2 = (d : ℝ) := by
    simpa [map_pow, map_ratCast] using congrArg σ₁ (NumberField.coe_gen_sq_ratCast hmin)
  have hd : 0 < d := by exact_mod_cast (by rw [← hsq]; positivity : (0 : ℝ) < (d : ℝ))
  have hsqrt : σ₁ (θ : K) = Real.sqrt (d : ℝ) := by rw [← hsq, Real.sqrt_sq hθ.le]
  have hdeg : Module.finrank ℚ K = 2 := NumberField.finrank_rat_eq_two hmin hgen
  have : IsTotallyReal K := isTotallyReal_of_minpoly_eq_X_sq_sub_C_of_nonneg hmin hgen hd.le
  obtain ⟨hne, hcov, _, _⟩ := exists_ringHom_real_pair_with_conj hdeg hmin hgen σ₁
  let σ₂ : K →+* ℝ := σ₁.comp (NumberField.quadraticConj hmin hgen).toRingHom
  have hσ₂θ : σ₂ (θ : K) = -Real.sqrt (d : ℝ) := by
    change σ₁ ((NumberField.quadraticConj hmin hgen) (θ : K)) = -Real.sqrt (d : ℝ)
    rw [NumberField.quadraticConj_gen, map_neg, hsqrt]
  obtain ⟨u, hu_gen, hu_gt⟩ := exists_fundamentalUnit_quadratic hdeg σ₁
  let w : InfinitePlace K := InfinitePlace.mk (Complex.ofRealHom.comp σ₁)
  have hw : w.IsReal := IsTotallyReal.isReal w
  have hr := NumberField.Units.rank_eq_one_of_finrank_eq_two_of_isReal hdeg hw
  have hwu : w u = σ₁ (u : K) := by
    change ‖(Complex.ofRealHom.comp σ₁) (u : K)‖ = σ₁ (u : K)
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hu_gt)]
  have hreg := TauCeti.NumberField.Units.regulator_eq_mult_log_of_rank_eq_one hr u hu_gen w
    (by rwa [hwu])
  rw [hw.mult_eq_one, Nat.cast_one, one_mul, hwu] at hreg
  have hnorm_u : σ₁ (u : K) * σ₂ (u : K) = ((Algebra.norm ℤ (u : 𝓞 K) : ℤ) : ℝ) := by
    rw [← norm_eq_mul_of_two_ringHom_real hne hcov (u : K), ← Algebra.coe_norm_int]; norm_cast
  exact ⟨hd, σ₂, u, hne, hcov, hsqrt, hσ₂θ, hu_gen, hu_gt, hreg, hnorm_u,
    Int.isUnit_iff.mp ((Units.isUnit u).map (Algebra.norm ℤ))⟩

private theorem two_cosh_regulator_eq {K : Type*} [Field K] [NumberField K]
    {σ₁ : K →+* ℝ} {u : (𝓞 K)ˣ} (hu_gt : 1 < σ₁ (u : K))
    (hreg : NumberField.Units.regulator K = Real.log (σ₁ (u : K))) :
    2 * Real.cosh (NumberField.Units.regulator K) = σ₁ (u : K) + (σ₁ (u : K))⁻¹ := by
  rw [Real.cosh_eq, hreg, Real.exp_neg, Real.exp_log (zero_lt_one.trans hu_gt)]; ring

private theorem conj_unit_eq_of_norm_eq_one (a b : ℝ) (h : a * b = 1) : b = a⁻¹ :=
  eq_inv_of_mul_eq_one_right h

private theorem conj_unit_eq_of_norm_eq_neg_one (a b : ℝ) (h : a * b = -1) : b = -a⁻¹ := by
  have h' : (-b) * a = 1 := by linarith
  linarith [eq_inv_of_mul_eq_one_left h']

end TypeT1to4AndQuadraticCoordinates

section RegulatorTanhBound

/-- **Reduction domain hyperbolic-tangent bound**: in a real quadratic field
`K = ℚ(θ)` (`θ^2 = d > 0`) with real embedding `σ₁` satisfying `σ₁ θ > 0`, a totally positive
element `a = a₁ + a₂ θ` lies in `reductionDomain K` if and only if
`|a₂| / a₁ ≤ Real.tanh (regulator K) / Real.sqrt d`. -/
theorem isReducedUnary_iff_tanh_regulator {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) {σ₁ : K →+* ℝ} (hθ : 0 < σ₁ (θ : K))
    {a₁ a₂ : ℚ} (ha : IsTotallyPositive ((a₁ : K) + (a₂ : K) * (θ : K))) :
    ((a₁ : K) + (a₂ : K) * (θ : K)) ∈ reductionDomain K ↔
      |(a₂ : ℝ)| / (a₁ : ℝ) ≤
        Real.tanh (NumberField.Units.regulator K) / Real.sqrt (d : ℝ) := by
  obtain ⟨hd, σ₂, u, hne, hcov, hsqrt, hσ₂θ, hu_gen, hu_gt, hreg, -, -⟩ :=
    quadratic_real_embedding_data hmin hgen hθ
  have hdeg : Module.finrank ℚ K = 2 := NumberField.finrank_rat_eq_two hmin hgen
  have : IsTotallyReal K := isTotallyReal_of_minpoly_eq_X_sq_sub_C_of_nonneg hmin hgen hd.le
  have hσ₁a : σ₁ ((a₁ : K) + (a₂ : K) * (θ : K)) = (a₁ : ℝ) + (a₂ : ℝ) * Real.sqrt (d : ℝ) := by
    simp [map_add, map_mul, map_ratCast, hsqrt]
  have hσ₂a : σ₂ ((a₁ : K) + (a₂ : K) * (θ : K)) = (a₁ : ℝ) - (a₂ : ℝ) * Real.sqrt (d : ℝ) := by
    simp [map_add, map_mul, map_ratCast, hσ₂θ, sub_eq_add_neg]
  have ha₁ : (0 : ℝ) < (a₁ : ℝ) :=
    Rat.cast_pos.mpr (pos_fst_of_isTotallyPositive_add_mul_gen hmin hgen hd ha)
  have hsd_pos : 0 < Real.sqrt (d : ℝ) := by rwa [← hsqrt]
  let s : ℝ := σ₁ (u : K)
  have hs_pos : 0 < s := zero_lt_one.trans hu_gt
  have hu_sq_gt : 1 < s ^ 2 := one_lt_pow₀ hu_gt (by norm_num)
  have htanh : Real.tanh (NumberField.Units.regulator K) = (s ^ 2 - 1) / (s ^ 2 + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, hreg,
      Real.exp_log hs_pos]
    have : s ≠ 0 := hs_pos.ne'
    have : s ^ 2 + 1 ≠ 0 := by positivity
    field_simp
  rw [mem_reductionDomain_iff, isReducedUnary_iff_ratio_bounds hdeg hne hcov hu_gen hu_sq_gt ha,
    hσ₁a, hσ₂a, htanh]
  change ((s ^ 2)⁻¹ * ((a₁ : ℝ) + (a₂ : ℝ) * Real.sqrt (d : ℝ)) ≤
      (a₁ : ℝ) - (a₂ : ℝ) * Real.sqrt (d : ℝ) ∧
    (a₁ : ℝ) - (a₂ : ℝ) * Real.sqrt (d : ℝ) ≤
      s ^ 2 * ((a₁ : ℝ) + (a₂ : ℝ) * Real.sqrt (d : ℝ))) ↔
    |(a₂ : ℝ)| / (a₁ : ℝ) ≤ (s ^ 2 - 1) / (s ^ 2 + 1) / Real.sqrt (d : ℝ)
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs_pos
  have hs2_1 : 0 < s ^ 2 + 1 := by positivity
  have h1 : (s ^ 2)⁻¹ * ((a₁ : ℝ) + (a₂ : ℝ) * Real.sqrt (d : ℝ)) ≤
      (a₁ : ℝ) - (a₂ : ℝ) * Real.sqrt (d : ℝ) ↔
      (a₂ : ℝ) / (a₁ : ℝ) ≤ (s ^ 2 - 1) / (s ^ 2 + 1) / Real.sqrt (d : ℝ) := by
    rw [inv_mul_le_iff₀ hs2, div_le_div_iff₀ ha₁ hsd_pos, div_mul_eq_mul_div, le_div_iff₀ hs2_1]
    constructor <;> intro h <;> nlinarith
  have h2 : (a₁ : ℝ) - (a₂ : ℝ) * Real.sqrt (d : ℝ) ≤
      s ^ 2 * ((a₁ : ℝ) + (a₂ : ℝ) * Real.sqrt (d : ℝ)) ↔
      -(a₂ : ℝ) / (a₁ : ℝ) ≤ (s ^ 2 - 1) / (s ^ 2 + 1) / Real.sqrt (d : ℝ) := by
    rw [div_le_div_iff₀ ha₁ hsd_pos, div_mul_eq_mul_div, le_div_iff₀ hs2_1]
    constructor <;> intro h <;> nlinarith
  rw [h1, h2, div_le_iff₀ ha₁, div_le_iff₀ ha₁, div_le_iff₀ ha₁, abs_le]
  constructor <;> intro h <;> constructor <;> linarith

end RegulatorTanhBound

section SufficiencyTypesT1to4

private theorem int_pair_ne_zero_of_add_mul_ne_zero {R : Type*} [Ring R] {x α : R} (hx : x ≠ 0)
    {x₁ x₂ : ℤ} (h : x = (x₁ : R) + (x₂ : R) * α) : x₁ ≠ 0 ∨ x₂ ≠ 0 := by
  by_contra h0; simp only [not_or, not_not] at h0
  exact hx (by rw [h, h0.1, h0.2]; simp)

private theorem unaryMin_eq_trace_of_binaryForm {K : Type*} [Field K] [NumberField K]
    [IsTotallyReal K] {a : K} {ga : ℚ} (ha : IsTotallyPositive a)
    (ha_tr : Algebra.trace ℚ K a = 2 * ga) (g h : BinaryQuadraticForm ℚ) (hha : h.a = ga)
    (hha_pos : 0 < h.a) (hb : |h.b| ≤ h.a) (hc : h.a ≤ h.c) (k : ℤ)
    (hrep : ∀ x : 𝓞 K, x ≠ 0 → ∃ x₁ x₂ : ℤ, (x₁ ≠ 0 ∨ x₂ ≠ 0) ∧
      unaryTrace a (x : K) = 2 * g.eval (x₁ : ℚ) (x₂ : ℚ))
    (heval : ∀ x₁ x₂ : ℤ, g.eval (x₁ : ℚ) (x₂ : ℚ) = h.eval ((x₁ + k * x₂ : ℤ) : ℚ) (x₂ : ℚ)) :
    unaryMin a = Algebra.trace ℚ K a := by
  refine (unaryMin_isLeast ha).unique ⟨⟨1, one_ne_zero, by simp⟩, ?_⟩
  rintro q ⟨x, hxne, rfl⟩
  obtain ⟨x₁, x₂, hx12, htr⟩ := hrep x hxne
  have hy12 : x₁ + k * x₂ ≠ 0 ∨ x₂ ≠ 0 :=
    if hx2 : x₂ = 0 then Or.inl (by simpa [hx2] using hx12.resolve_right (not_not.mpr hx2))
    else Or.inr hx2
  have hle : h.a ≤ h.eval ((x₁ + k * x₂ : ℤ) : ℚ) (x₂ : ℚ) :=
    bqr_le_eval (f := h) hha_pos.le hb hc hy12
  rw [ha_tr, htr, heval]; linarith

/-- Binary-form reduction step when `d ≢ 1 (mod 4)`: verifies
`2|d a₂ - k a₁| ≤ (k^2 + d) a₁ - 2 d k a₂` and deduces `unaryMin a = Tr(a)`. -/
theorem binaryForm_reduced_mod_four_ne_one {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) (hd : 0 < d)
    (hd4 : d % 4 ≠ 1) {a₁ a₂ : ℚ}
    (ha : IsTotallyPositive ((a₁ : K) + (a₂ : K) * (θ : K))) (k : ℤ)
    (hb : |2 * ((d : ℚ) * a₂ - (k : ℚ) * a₁)| ≤ a₁)
    (hc : a₁ ≤ ((k : ℚ) ^ 2 + (d : ℚ)) * a₁ - 2 * (d : ℚ) * (k : ℚ) * a₂) :
    |2 * ((d : ℚ) * a₂ - (k : ℚ) * a₁)| ≤
        ((k : ℚ) ^ 2 + (d : ℚ)) * a₁ - 2 * (d : ℚ) * (k : ℚ) * a₂ ∧
      unaryMin ((a₁ : K) + (a₂ : K) * (θ : K)) =
        Algebra.trace ℚ K ((a₁ : K) + (a₂ : K) * (θ : K)) := by
  refine ⟨hb.trans hc, ?_⟩
  have : IsTotallyReal K := isTotallyReal_of_minpoly_eq_X_sq_sub_C_of_nonneg hmin hgen hd.le
  let g : BinaryQuadraticForm ℚ := ⟨a₁, 2 * (d : ℚ) * a₂, (d : ℚ) * a₁⟩
  let h : BinaryQuadraticForm ℚ :=
    ⟨a₁, 2 * ((d : ℚ) * a₂ - (k : ℚ) * a₁),
      ((k : ℚ) ^ 2 + (d : ℚ)) * a₁ - 2 * (d : ℚ) * (k : ℚ) * a₂⟩
  refine unaryMin_eq_trace_of_binaryForm ha (trace_add_mul_gen hmin hgen a₁ a₂) g h rfl
    (pos_fst_of_isTotallyPositive_add_mul_gen hmin hgen hd ha) hb hc k
    (fun x hxne ↦ ?_) (fun x₁ x₂ ↦ by simp [BinaryQuadraticForm.eval_def, g, h]; ring)
  obtain ⟨x₁, x₂, hx_eq⟩ := coeffs_mod_four_ne_one hmin hgen hsf hd4 x
  refine ⟨x₁, x₂, int_pair_ne_zero_of_add_mul_ne_zero hxne hx_eq, ?_⟩
  have hcoe : (x : K) = (x₁ : K) + (x₂ : K) * (θ : K) := by
    rw [hx_eq, RingOfIntegers.coe_eq_algebraMap, map_add, map_mul, map_intCast, map_intCast,
      RingOfIntegers.coe_eq_algebraMap]
  rw [hcoe, unaryTrace_basis_mod_four_ne_one hmin hgen, BinaryQuadraticForm.eval_def]
  dsimp only [g]; ring

/-- Binary-form reduction step when `d ≡ 1 (mod 4)`: verifies
`|a₁ + d a₂ - 2 k a₁| ≤ ((1 + d)/4 + k^2) a₁ + (d/2) a₂ - k(a₁ + d a₂)` and deduces
`unaryMin a = Tr(a)`. -/
theorem binaryForm_reduced_mod_four_eq_one {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) (hd : 0 < d)
    (hd4 : d % 4 = 1) {a₁ a₂ : ℚ}
    (ha : IsTotallyPositive ((a₁ : K) + (a₂ : K) * (θ : K))) (k : ℤ)
    (hb : |a₁ + (d : ℚ) * a₂ - 2 * (k : ℚ) * a₁| ≤ a₁)
    (hc : a₁ ≤ (((1 + (d : ℚ)) / 4) + (k : ℚ) ^ 2) * a₁ + ((d : ℚ) / 2) * a₂ -
        (k : ℚ) * (a₁ + (d : ℚ) * a₂)) :
    |a₁ + (d : ℚ) * a₂ - 2 * (k : ℚ) * a₁| ≤
        (((1 + (d : ℚ)) / 4) + (k : ℚ) ^ 2) * a₁ + ((d : ℚ) / 2) * a₂ -
          (k : ℚ) * (a₁ + (d : ℚ) * a₂) ∧
      unaryMin ((a₁ : K) + (a₂ : K) * (θ : K)) =
        Algebra.trace ℚ K ((a₁ : K) + (a₂ : K) * (θ : K)) := by
  refine ⟨hb.trans hc, ?_⟩
  have : IsTotallyReal K := isTotallyReal_of_minpoly_eq_X_sq_sub_C_of_nonneg hmin hgen hd.le
  let g : BinaryQuadraticForm ℚ :=
    ⟨a₁, a₁ + (d : ℚ) * a₂, ((1 + (d : ℚ)) / 4) * a₁ + ((d : ℚ) / 2) * a₂⟩
  let h : BinaryQuadraticForm ℚ :=
    ⟨a₁, a₁ + (d : ℚ) * a₂ - 2 * (k : ℚ) * a₁,
      (((1 + (d : ℚ)) / 4) + (k : ℚ) ^ 2) * a₁ + ((d : ℚ) / 2) * a₂ -
        (k : ℚ) * (a₁ + (d : ℚ) * a₂)⟩
  refine unaryMin_eq_trace_of_binaryForm ha (trace_add_mul_gen hmin hgen a₁ a₂) g h rfl
    (pos_fst_of_isTotallyPositive_add_mul_gen hmin hgen hd ha) hb hc k
    (fun x hxne ↦ ?_) (fun x₁ x₂ ↦ by simp [BinaryQuadraticForm.eval_def, g, h]; ring)
  obtain ⟨x₁, x₂, hx_eq⟩ := coeffs_mod_four_eq_one hmin hgen hsf hd4 x
  refine ⟨x₁, x₂, int_pair_ne_zero_of_add_mul_ne_zero hxne hx_eq, ?_⟩
  have hcoe : (x : K) = (x₁ : K) + (x₂ : K) * (NumberField.halfGen hmin hd4 : K) := by
    rw [hx_eq, RingOfIntegers.coe_eq_algebraMap, map_add, map_mul, map_intCast, map_intCast,
      RingOfIntegers.coe_eq_algebraMap]
  rw [hcoe, unaryTrace_basis_mod_four_eq_one hmin hgen hd4, BinaryQuadraticForm.eval_def]

private theorem isUnitReducible_of_nonneg_reduced_unaryMin {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd : 0 < d)
    (hmain : ∀ a₁ a₂ : ℚ, 0 ≤ a₂ →
      ((a₁ : K) + (a₂ : K) * (θ : K)) ∈ reductionDomain K →
      unaryMin ((a₁ : K) + (a₂ : K) * (θ : K)) =
        Algebra.trace ℚ K ((a₁ : K) + (a₂ : K) * (θ : K))) :
    IsUnitReducible K := by
  have : IsTotallyReal K := isTotallyReal_of_minpoly_eq_X_sq_sub_C_of_nonneg hmin hgen hd.le
  rw [isUnitReducible_iff_isReducedUnary]
  intro a ha
  obtain ⟨a₂, a₁, ha_eq⟩ := NumberField.exists_eq_add_mul_gen hmin hgen a
  simp only [eq_ratCast] at ha_eq; rw [ha_eq] at ha ⊢
  rcases le_or_gt 0 a₂ with ha₂_nn | ha₂_neg
  · exact hmain a₁ a₂ ha₂_nn ha
  · let τ := NumberField.quadraticConj hmin hgen
    let οτ := NumberField.ringOfIntegersQuadraticConj hmin hgen
    have hτa : τ ((a₁ : K) + (a₂ : K) * (θ : K)) = (a₁ : K) + ((-a₂ : ℚ) : K) * (θ : K) := by
      simp [τ, map_add, map_mul, map_ratCast, NumberField.quadraticConj_gen]
    have hτmem : (a₁ : K) + ((-a₂ : ℚ) : K) * (θ : K) ∈ reductionDomain K := by
      rw [mem_reductionDomain_iff, isReducedUnary_iff] at ha ⊢
      refine ⟨hτa ▸ ha.1.map τ.toRingHom, fun v ↦ ?_⟩
      let v' : (𝓞 K)ˣ := Units.mapEquiv οτ.symm.toMulEquiv v
      have hv_eq : ((v : 𝓞 K) : K) = τ ((v' : 𝓞 K) : K) := by
        have hcoe := NumberField.coe_ringOfIntegersQuadraticConj hmin hgen (οτ.symm (v : 𝓞 K))
        change ((v : 𝓞 K) : K) = τ ((οτ.symm (v : 𝓞 K) : 𝓞 K) : K)
        rw [← hcoe, οτ.apply_symm_apply]
      rw [← hτa, Algebra.trace_eq_of_algEquiv τ, hv_eq, ← map_pow, ← map_mul,
        Algebra.trace_eq_of_algEquiv τ]
      exact ha.2 v'
    have hτ_eq := hmain a₁ (-a₂) (neg_nonneg.mpr ha₂_neg.le) hτmem
    rwa [← hτa, unaryMin_algEquiv, Algebra.trace_eq_of_algEquiv] at hτ_eq

private theorem abs_sub_two_mul_round_le {a₁ num : ℚ} (ha₁ : 0 < a₁) :
    |num - 2 * (⌊num / (2 * a₁) + 1 / 2⌋ : ℚ) * a₁| ≤ a₁ := by
  have h1 : (⌊num / (2 * a₁) + 1 / 2⌋ : ℚ) ≤ num / (2 * a₁) + 1 / 2 := Int.floor_le _
  have h2 : num / (2 * a₁) + 1 / 2 < (⌊num / (2 * a₁) + 1 / 2⌋ : ℚ) + 1 := Int.lt_floor_add_one _
  have h3 : (2 * a₁) * (num / (2 * a₁) - (⌊num / (2 * a₁) + 1 / 2⌋ : ℚ)) =
      num - 2 * (⌊num / (2 * a₁) + 1 / 2⌋ : ℚ) * a₁ := by field_simp [ha₁.ne']
  rw [← h3, abs_mul, abs_of_pos (by linarith)]
  have hq : |num / (2 * a₁) - (⌊num / (2 * a₁) + 1 / 2⌋ : ℚ)| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  nlinarith

private theorem ratio_bound_of_unit_coords {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) {a₁ a₂ : ℚ}
    (ha : ((a₁ : K) + (a₂ : K) * (θ : K)) ∈ reductionDomain K)
    {x : 𝓞 K} (hxnorm : Algebra.norm ℚ (x : K) = 1 ∨ Algebra.norm ℚ (x : K) = -1)
    {u₁₀ u₂₀ : ℚ} (hxcoe : (x : K) = (u₁₀ : K) + (u₂₀ : K) * (θ : K)) :
    2 * (d : ℚ) * u₁₀ * u₂₀ * a₂ ≤ (u₁₀ ^ 2 + (d : ℚ) * u₂₀ ^ 2 - 1) * a₁ := by
  have hxunit : IsUnit x := by
    rw [NumberField.isUnit_iff_norm, NumberField.RingOfIntegers.coe_norm]
    rcases hxnorm with h1 | hm1 <;> [simp [h1]; simp [hm1]]
  let u₀ := hxunit.unit
  have hu₀ : (u₀ : 𝓞 K) = x := IsUnit.unit_spec hxunit
  have hθ2 : (θ : K) ^ 2 = (d : K) := by simpa [eq_intCast] using NumberField.coe_gen_sq hmin
  have hnorm_q : u₁₀ ^ 2 - (d : ℚ) * u₂₀ ^ 2 = 1 ∨ u₁₀ ^ 2 - (d : ℚ) * u₂₀ ^ 2 = -1 := by
    rwa [← NumberField.norm_add_mul_gen hmin hgen, ← hxcoe]
  let u₁ : ℚ := u₁₀ ^ 2 + (d : ℚ) * u₂₀ ^ 2
  let u₂ : ℚ := 2 * u₁₀ * u₂₀
  have hu_inv_sq : (((u₀⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2 = (u₁ : K) - (u₂ : K) * (θ : K) := by
    have hu_sq : ((u₀ : 𝓞 K) : K) ^ 2 = (u₁ : K) + (u₂ : K) * (θ : K) := by
      rw [hu₀, hxcoe]; push_cast [u₁, u₂]; linear_combination (u₂₀ : K) ^ 2 * hθ2
    have hsq : (u₁₀ ^ 2 - (d : ℚ) * u₂₀ ^ 2) ^ 2 = 1 := by
      rcases hnorm_q with h1 | hm1 <;> [rw [h1]; rw [hm1]] <;> norm_num
    have hK : (u₁ : K) ^ 2 - (d : K) * (u₂ : K) ^ 2 = 1 := by
      exact_mod_cast (by dsimp [u₁, u₂]; linarith : u₁ ^ 2 - (d : ℚ) * u₂ ^ 2 = 1)
    have hprod : ((u₁ : K) + (u₂ : K) * (θ : K)) * ((u₁ : K) - (u₂ : K) * (θ : K)) = 1 := by
      linear_combination -(u₂ : K) ^ 2 * hθ2 + hK
    have hinv_mul : (((u₀⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2 * ((u₀ : 𝓞 K) : K) ^ 2 = 1 := by
      rw [← mul_pow, RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap,
        ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, one_pow]
    have hne : (u₁ : K) + (u₂ : K) * (θ : K) ≠ 0 := by
      rw [← hu_sq]; exact pow_ne_zero 2 (RingOfIntegers.coe_ne_zero_iff.mpr (Units.ne_zero u₀))
    exact mul_right_cancel₀ hne (by rw [← hu_sq, hinv_mul, hu_sq, mul_comm, hprod])
  have htr_le := ((isReducedUnary_iff _).mp ((mem_reductionDomain_iff _).mp ha)).2 u₀⁻¹
  have hmul_a : ((a₁ : K) + (a₂ : K) * (θ : K)) * (((u₀⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2 =
      (((a₁ * u₁ - (d : ℚ) * a₂ * u₂ : ℚ) : K) +
        ((a₂ * u₁ - a₁ * u₂ : ℚ) : K) * (θ : K)) := by
    rw [hu_inv_sq]; push_cast; linear_combination -(a₂ : K) * (u₂ : K) * hθ2
  rw [hmul_a, trace_add_mul_gen hmin hgen, trace_add_mul_gen hmin hgen] at htr_le
  dsimp [u₁, u₂] at htr_le; linarith

private theorem isUnitReducible_of_t1_t2_bound {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) (hd : 0 < d)
    (hd4 : d % 4 ≠ 1) (m : ℕ)
    (hnorm : Algebra.norm ℚ (((m : 𝓞 K) + θ : 𝓞 K) : K) = 1 ∨
      Algebra.norm ℚ (((m : 𝓞 K) + θ : 𝓞 K) : K) = -1)
    (hc_of : ∀ a₁ a₂ : ℚ, 0 < a₁ → 0 ≤ (d : ℚ) * a₂ →
      2 * (d : ℚ) * (m : ℚ) * a₂ ≤ ((m : ℚ) ^ 2 + (d : ℚ) - 1) * a₁ →
      let k : ℤ := ⌊2 * ((d : ℚ) * a₂) / (2 * a₁) + 1 / 2⌋
      a₁ ≤ ((k : ℚ) ^ 2 + (d : ℚ)) * a₁ - 2 * (d : ℚ) * (k : ℚ) * a₂) :
    IsUnitReducible K := by
  refine isUnitReducible_of_nonneg_reduced_unaryMin hmin hgen hd fun a₁ a₂ ha₂ ha ↦ ?_
  have ha_tp := ((isReducedUnary_iff _).mp ((mem_reductionDomain_iff _).mp ha)).1
  have ha₁ : 0 < a₁ := pos_fst_of_isTotallyPositive_add_mul_gen hmin hgen hd ha_tp
  have hbd := ratio_bound_of_unit_coords hmin hgen ha hnorm (u₁₀ := m) (u₂₀ := 1) (by simp)
  let k : ℤ := ⌊2 * ((d : ℚ) * a₂) / (2 * a₁) + 1 / 2⌋
  have hb : |2 * ((d : ℚ) * a₂ - (k : ℚ) * a₁)| ≤ a₁ := by
    rw [show 2 * ((d : ℚ) * a₂ - (k : ℚ) * a₁) = 2 * ((d : ℚ) * a₂) - 2 * (k : ℚ) * a₁ by ring]
    exact abs_sub_two_mul_round_le (num := 2 * ((d : ℚ) * a₂)) ha₁
  exact (binaryForm_reduced_mod_four_ne_one hmin hgen hsf hd hd4 ha_tp k hb
    (hc_of a₁ a₂ ha₁ (mul_nonneg (by exact_mod_cast hd.le) ha₂) (by linarith))).2

private theorem isUnitReducible_of_t3_t4_bound {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) (hd : 0 < d)
    (hd4 : d % 4 = 1) (p : ℕ)
    (hnorm : Algebra.norm ℚ (((p : 𝓞 K) + NumberField.halfGen hmin hd4 : 𝓞 K) : K) = 1 ∨
      Algebra.norm ℚ (((p : 𝓞 K) + NumberField.halfGen hmin hd4 : 𝓞 K) : K) = -1)
    (hc_of : ∀ a₁ a₂ : ℚ, 0 < a₁ → 0 ≤ (d : ℚ) * a₂ →
      2 * (d : ℚ) * ((p : ℚ) + 1 / 2) * (1 / 2) * a₂ ≤
        (((p : ℚ) + 1 / 2) ^ 2 + (d : ℚ) * (1 / 2) ^ 2 - 1) * a₁ →
      let k : ℤ := ⌊(a₁ + (d : ℚ) * a₂) / (2 * a₁) + 1 / 2⌋
      a₁ ≤ (((1 + (d : ℚ)) / 4) + (k : ℚ) ^ 2) * a₁ + ((d : ℚ) / 2) * a₂ -
        (k : ℚ) * (a₁ + (d : ℚ) * a₂)) :
    IsUnitReducible K := by
  refine isUnitReducible_of_nonneg_reduced_unaryMin hmin hgen hd fun a₁ a₂ ha₂ ha ↦ ?_
  have ha_tp := ((isReducedUnary_iff _).mp ((mem_reductionDomain_iff _).mp ha)).1
  have ha₁ : 0 < a₁ := pos_fst_of_isTotallyPositive_add_mul_gen hmin hgen hd ha_tp
  have hbd := ratio_bound_of_unit_coords hmin hgen ha hnorm
    (by simp [NumberField.coe_halfGen]; ring :
      (((p : 𝓞 K) + NumberField.halfGen hmin hd4 : 𝓞 K) : K) =
        (((p : ℚ) + 1 / 2 : ℚ) : K) + ((1 / 2 : ℚ) : K) * (θ : K))
  let k : ℤ := ⌊(a₁ + (d : ℚ) * a₂) / (2 * a₁) + 1 / 2⌋
  exact (binaryForm_reduced_mod_four_eq_one hmin hgen hsf hd hd4 ha_tp k
    (abs_sub_two_mul_round_le (num := a₁ + (d : ℚ) * a₂) ha₁)
    (hc_of a₁ a₂ ha₁ (mul_nonneg (by exact_mod_cast hd.le) ha₂) hbd)).2

/-- **Sufficiency (`T1`–`T4` ⇒ `IsUnitReducible`)**: if `d` belongs to one of the four types
`T1`–`T4` and is squarefree, then `K = ℚ(√d)` is unit reducible. -/
theorem isUnitReducible_of_isTypeT1to4 {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) (htype : IsTypeT1to4 d) :
    IsUnitReducible K := by
  have hd : 0 < d := by
    rcases htype with ⟨m, -, rfl⟩ | ⟨m, hm, hm0, rfl⟩ | ⟨m, -, rfl⟩ | ⟨m, -, hm3, rfl⟩
    · positivity
    · obtain ⟨k, rfl⟩ := hm
      have : (1 : ℤ) ≤ k := by omega
      push_cast; nlinarith
    · positivity
    · have : (4 : ℤ) ≤ m := by exact_mod_cast (by omega : 4 ≤ m)
      nlinarith
  rcases htype with ⟨m, hm, hd_eq⟩ | ⟨m, hm, hm0, hd_eq⟩ | ⟨m, hm, hd_eq⟩ | ⟨m, hm, hm3, hd_eq⟩
  · have hd4 : d % 4 ≠ 1 := by
      obtain ⟨t, rfl⟩ := hm; have : d = 4 * ((t : ℤ) ^ 2 + t) + 2 := by rw [hd_eq]; push_cast; ring
      omega
    have hdQ : (d : ℚ) = (m : ℚ) ^ 2 + 1 := by exact_mod_cast hd_eq
    have hnorm : Algebra.norm ℚ (((m : 𝓞 K) + θ : 𝓞 K) : K) = -1 := by
      rw [show (((m : 𝓞 K) + θ : 𝓞 K) : K) = ((m : ℚ) : K) + (1 : ℚ) * (θ : K) by simp,
        NumberField.norm_add_mul_gen hmin hgen, hdQ]; ring
    refine isUnitReducible_of_t1_t2_bound hmin hgen hsf hd hd4 m (Or.inr hnorm)
      fun a₁ a₂ ha₁ hda₂_nn hbd ↦ ?_
    have hm_pos : (0 : ℚ) < m := by obtain ⟨t, rfl⟩ := hm; exact_mod_cast (by omega : 0 < 2 * t + 1)
    have hda₂ : (d : ℚ) * a₂ ≤ (m : ℚ) * a₁ := by
      have : 2 * (m : ℚ) * ((d : ℚ) * a₂) ≤ 2 * (m : ℚ) * ((m : ℚ) * a₁) := by
        rw [hdQ] at hbd ⊢; nlinarith
      nlinarith
    let k : ℤ := ⌊2 * ((d : ℚ) * a₂) / (2 * a₁) + 1 / 2⌋
    have hk_nn : (0 : ℚ) ≤ k := by exact_mod_cast Int.floor_nonneg.mpr (by positivity)
    have h1 : 2 * (k : ℚ) * ((d : ℚ) * a₂) ≤ 2 * (k : ℚ) * ((m : ℚ) * a₁) := by nlinarith
    have h2 : 0 ≤ ((k : ℚ) - (m : ℚ)) ^ 2 * a₁ := by positivity
    linarith [show ((k : ℚ) ^ 2 + (d : ℚ)) * a₁ - 2 * (d : ℚ) * (k : ℚ) * a₂ - a₁ =
      ((k : ℚ) - (m : ℚ)) ^ 2 * a₁ +
        (2 * (k : ℚ) * ((m : ℚ) * a₁) - 2 * (k : ℚ) * ((d : ℚ) * a₂)) by rw [hdQ]; ring]
  · have hm2 : 2 ≤ m := by obtain ⟨t, rfl⟩ := hm; omega
    have hd4 : d % 4 ≠ 1 := by
      obtain ⟨t, rfl⟩ := hm; have : d + 1 = 4 * ((t : ℤ) ^ 2) := by rw [hd_eq]; push_cast; ring
      omega
    have hdQ : (d : ℚ) = (m : ℚ) ^ 2 - 1 := by exact_mod_cast hd_eq
    have hnorm : Algebra.norm ℚ (((m : 𝓞 K) + θ : 𝓞 K) : K) = 1 := by
      rw [show (((m : 𝓞 K) + θ : 𝓞 K) : K) = ((m : ℚ) : K) + (1 : ℚ) * (θ : K) by simp,
        NumberField.norm_add_mul_gen hmin hgen, hdQ]; ring
    refine isUnitReducible_of_t1_t2_bound hmin hgen hsf hd hd4 m (Or.inl hnorm)
      fun a₁ a₂ ha₁ hda₂_nn hbd ↦ ?_
    have hmQ2 : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm2
    have hmda₂ : (m : ℚ) * ((d : ℚ) * a₂) ≤ (d : ℚ) * a₁ := by rw [hdQ] at hbd ⊢; nlinarith
    have hda₂ : (d : ℚ) * a₂ ≤ (m : ℚ) * a₁ := by rw [hdQ] at hmda₂ ⊢; nlinarith
    let q : ℚ := 2 * ((d : ℚ) * a₂) / (2 * a₁)
    let k : ℤ := ⌊q + 1 / 2⌋
    have hk_nn : (0 : ℚ) ≤ k := by exact_mod_cast Int.floor_nonneg.mpr (by dsimp [q]; positivity)
    have hq_le : q ≤ (m : ℚ) := by dsimp [q]; rw [div_le_iff₀ (by linarith)]; linarith
    have hk_le : k ≤ (m : ℤ) := Int.lt_add_one_iff.mp (by
      exact_mod_cast (by push_cast; linarith [Int.floor_le (q + 1 / 2)] :
        (k : ℚ) < ((m + 1 : ℤ) : ℚ)))
    let t : ℤ := (m : ℤ) - k
    have hpoly : 0 ≤ (t : ℚ) * ((m : ℚ) * (t : ℚ) - 2) := by
      rcases eq_or_lt_of_le (sub_nonneg.mpr hk_le : 0 ≤ t) with ht0 | ht1
      · dsimp [t]; rw [← ht0]; norm_num
      · have : (1 : ℚ) ≤ t := by exact_mod_cast ht1
        exact mul_nonneg (by linarith) (by nlinarith)
    have hid : (m : ℚ) * (((k : ℚ) ^ 2 + (d : ℚ)) * a₁ - 2 * (d : ℚ) * (k : ℚ) * a₂ - a₁) =
        (t : ℚ) * ((m : ℚ) * (t : ℚ) - 2) * a₁ +
          2 * (k : ℚ) * ((d : ℚ) * a₁ - (m : ℚ) * ((d : ℚ) * a₂)) := by
      dsimp [t]; rw [hdQ]; push_cast; ring
    nlinarith [show 0 ≤ (m : ℚ) *
      (((k : ℚ) ^ 2 + (d : ℚ)) * a₁ - 2 * (d : ℚ) * (k : ℚ) * a₂ - a₁) by
        rw [hid]; exact add_nonneg (mul_nonneg hpoly ha₁.le) (by nlinarith)]
  · obtain ⟨p, rfl⟩ := hm
    have hd4 : d % 4 = 1 := by
      have : d = 4 * ((p : ℤ) ^ 2 + p + 1) + 1 := by rw [hd_eq]; push_cast; ring
      omega
    have hdQ : (d : ℚ) = 4 * (p : ℚ) ^ 2 + 4 * (p : ℚ) + 5 := by
      have : d = 4 * (p : ℤ) ^ 2 + 4 * (p : ℤ) + 5 := by rw [hd_eq]; push_cast; ring
      exact_mod_cast this
    have hnorm : Algebra.norm ℚ (((p : 𝓞 K) + NumberField.halfGen hmin hd4 : 𝓞 K) : K) = -1 := by
      rw [show (((p : 𝓞 K) + NumberField.halfGen hmin hd4 : 𝓞 K) : K) =
          (((p : ℚ) + 1 / 2 : ℚ) : K) + ((1 / 2 : ℚ) : K) * (θ : K) by
            simp [NumberField.coe_halfGen]; ring,
        NumberField.norm_add_mul_gen hmin hgen, hdQ]; ring
    refine isUnitReducible_of_t3_t4_bound hmin hgen hsf hd hd4 p (Or.inr hnorm)
      fun a₁ a₂ ha₁ hda₂_nn hbd ↦ ?_
    have hp_pos : (0 : ℚ) < 2 * (p : ℚ) + 1 := by positivity
    have hda₂ : (d : ℚ) * a₂ ≤ (2 * (p : ℚ) + 1) * a₁ := by
      have : (2 * (p : ℚ) + 1) * ((d : ℚ) * a₂) ≤
          (2 * (p : ℚ) + 1) * ((2 * (p : ℚ) + 1) * a₁) := by rw [hdQ] at hbd ⊢; nlinarith
      nlinarith
    let q : ℚ := (a₁ + (d : ℚ) * a₂) / (2 * a₁)
    let k : ℤ := ⌊q + 1 / 2⌋
    have hk_ge_1 : (1 : ℚ) ≤ k := by
      have hq_lo : 1 / 2 ≤ q := by dsimp [q]; rw [le_div_iff₀ (by linarith)]; linarith
      exact_mod_cast Int.le_floor.mpr (by linarith)
    have h1 : 0 ≤ ((p : ℚ) - (k : ℚ) + 1) ^ 2 * a₁ := by positivity
    have h2 : 0 ≤ ((k : ℚ) - 1 / 2) * ((2 * (p : ℚ) + 1) * a₁ - (d : ℚ) * a₂) :=
      mul_nonneg (by linarith) (by linarith)
    linarith [show (((1 + (d : ℚ)) / 4) + (k : ℚ) ^ 2) * a₁ + ((d : ℚ) / 2) * a₂ -
      (k : ℚ) * (a₁ + (d : ℚ) * a₂) - a₁ = ((p : ℚ) - (k : ℚ) + 1) ^ 2 * a₁ +
        ((k : ℚ) - 1 / 2) * ((2 * (p : ℚ) + 1) * a₁ - (d : ℚ) * a₂) by rw [hdQ]; ring]
  · obtain ⟨p, rfl⟩ := hm
    have hp2 : 2 ≤ p := by omega
    have hd4 : d % 4 = 1 := by
      have : d = 4 * ((p : ℤ) ^ 2 + p - 1) + 1 := by rw [hd_eq]; push_cast; ring
      omega
    have hdQ : (d : ℚ) = 4 * (p : ℚ) ^ 2 + 4 * (p : ℚ) - 3 := by
      have : d = 4 * (p : ℤ) ^ 2 + 4 * (p : ℤ) - 3 := by rw [hd_eq]; push_cast; ring
      exact_mod_cast this
    have hnorm : Algebra.norm ℚ (((p : 𝓞 K) + NumberField.halfGen hmin hd4 : 𝓞 K) : K) = 1 := by
      rw [show (((p : 𝓞 K) + NumberField.halfGen hmin hd4 : 𝓞 K) : K) =
          (((p : ℚ) + 1 / 2 : ℚ) : K) + ((1 / 2 : ℚ) : K) * (θ : K) by
            simp [NumberField.coe_halfGen]; ring,
        NumberField.norm_add_mul_gen hmin hgen, hdQ]; ring
    refine isUnitReducible_of_t3_t4_bound hmin hgen hsf hd hd4 p (Or.inl hnorm)
      fun a₁ a₂ ha₁ hda₂_nn hbd ↦ ?_
    have hmQ : (5 : ℚ) ≤ 2 * (p : ℚ) + 1 := by exact_mod_cast (by omega : 5 ≤ 2 * p + 1)
    have hda₂_mul : (2 * (p : ℚ) + 1) * ((d : ℚ) * a₂) ≤ (d : ℚ) * a₁ := by
      rw [hdQ] at hbd ⊢; nlinarith
    have hda₂_le : (d : ℚ) * a₂ ≤ (2 * (p : ℚ) + 1) * a₁ := by
      have : (d : ℚ) ≤ (2 * (p : ℚ) + 1) ^ 2 := by rw [hdQ]; nlinarith
      nlinarith
    let q : ℚ := (a₁ + (d : ℚ) * a₂) / (2 * a₁)
    let k : ℤ := ⌊q + 1 / 2⌋
    have hk_ge_1 : (1 : ℚ) ≤ k := by
      have hq_lo : 1 / 2 ≤ q := by dsimp [q]; rw [le_div_iff₀ (by linarith)]; linarith
      exact_mod_cast Int.le_floor.mpr (by linarith)
    have hq_le : q ≤ (p : ℚ) + 1 := by dsimp [q]; rw [div_le_iff₀ (by linarith)]; linarith
    have hk_le : k ≤ (p : ℤ) + 1 := Int.lt_add_one_iff.mp (by
      exact_mod_cast (by push_cast; linarith [Int.floor_le (q + 1 / 2)] :
        (k : ℚ) < ((p + 2 : ℤ) : ℚ)))
    let t : ℤ := (p : ℤ) + 1 - k
    have hpoly : 0 ≤ (t : ℚ) * ((2 * (p : ℚ) + 1) * (t : ℚ) - 4) := by
      rcases eq_or_lt_of_le (sub_nonneg.mpr hk_le : 0 ≤ t) with ht0 | ht1
      · dsimp [t]; rw [← ht0]; norm_num
      · have : (1 : ℚ) ≤ t := by exact_mod_cast ht1
        exact mul_nonneg (by linarith) (by nlinarith)
    have hid : (2 * (p : ℚ) + 1) * ((((1 + (d : ℚ)) / 4) + (k : ℚ) ^ 2) * a₁ +
        ((d : ℚ) / 2) * a₂ - (k : ℚ) * (a₁ + (d : ℚ) * a₂) - a₁) =
        (t : ℚ) * ((2 * (p : ℚ) + 1) * (t : ℚ) - 4) * a₁ +
          ((k : ℚ) - 1 / 2) * ((d : ℚ) * a₁ - (2 * (p : ℚ) + 1) * ((d : ℚ) * a₂)) := by
      dsimp [t]; rw [hdQ]; push_cast; ring
    nlinarith [show 0 ≤ (2 * (p : ℚ) + 1) * ((((1 + (d : ℚ)) / 4) + (k : ℚ) ^ 2) * a₁ +
      ((d : ℚ) / 2) * a₂ - (k : ℚ) * (a₁ + (d : ℚ) * a₂) - a₁) by
        rw [hid]
        exact add_nonneg (mul_nonneg hpoly ha₁.le) (mul_nonneg (by linarith) (by linarith))]

end SufficiencyTypesT1to4

section MinkowskiNonUnitReducible

private theorem not_isUnitReducible_of_minkowski_integral_pair {K : Type*} [Field K]
    [NumberField K] [IsTotallyReal K] {σ₁ σ₂ : K →+* ℝ} (hne : σ₁ ≠ σ₂)
    (hcov : ∀ σ : K →+* ℝ, σ = σ₁ ∨ σ = σ₂) {b₀ : K} (hb₀ : b₀ ∈ reductionDomain K)
    (hcosh : (σ₁ b₀ + σ₂ b₀) / Real.sqrt (σ₁ b₀ * σ₂ b₀) =
      2 * Real.cosh (NumberField.Units.regulator K))
    (ω : Fin 2 → 𝓞 K)
    (hdet : (σ₁ (ω 0 : K) * σ₂ (ω 1 : K) - σ₁ (ω 1 : K) * σ₂ (ω 0 : K)) ^ 2 =
      |(NumberField.discr K : ℝ)|)
    (hdet_ne : σ₁ (ω 0 : K) * σ₂ (ω 1 : K) - σ₁ (ω 1 : K) * σ₂ (ω 0 : K) ≠ 0)
    (hlt : Real.sqrt |(NumberField.discr K : ℝ)| /
      (2 * Real.cosh (NumberField.Units.regulator K)) < Real.pi / 4) :
    ¬ IsUnitReducible K := by
  have hb₀_tp : IsTotallyPositive b₀ :=
    ((isReducedUnary_iff b₀).mp ((mem_reductionDomain_iff b₀).mp hb₀)).1
  have hb₁_pos : 0 < σ₁ b₀ := hb₀_tp.pos_of_ringHom_real σ₁
  have hb₂_pos : 0 < σ₂ b₀ := hb₀_tp.pos_of_ringHom_real σ₂
  have hsqrt_prod_pos : 0 < Real.sqrt (σ₁ b₀ * σ₂ b₀) := Real.sqrt_pos.mpr (mul_pos hb₁_pos hb₂_pos)
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    !![Real.sqrt (σ₁ b₀) * σ₁ (ω 0 : K), Real.sqrt (σ₁ b₀) * σ₁ (ω 1 : K);
       Real.sqrt (σ₂ b₀) * σ₂ (ω 0 : K), Real.sqrt (σ₂ b₀) * σ₂ (ω 1 : K)]
  have hBdet_eq : B.det = Real.sqrt (σ₁ b₀ * σ₂ b₀) *
      (σ₁ (ω 0 : K) * σ₂ (ω 1 : K) - σ₁ (ω 1 : K) * σ₂ (ω 0 : K)) := by
    rw [Matrix.det_fin_two_of, Real.sqrt_mul hb₁_pos.le]; ring
  have hBdet_ne : B.det ≠ 0 := by rw [hBdet_eq]; exact mul_ne_zero hsqrt_prod_pos.ne' hdet_ne
  have hBdet_abs :
      |B.det| = Real.sqrt (σ₁ b₀ * σ₂ b₀) * Real.sqrt |(NumberField.discr K : ℝ)| := by
    rw [hBdet_eq, abs_mul, abs_of_pos hsqrt_prod_pos, ← Real.sqrt_sq_eq_abs, hdet]
  obtain ⟨v, hv_mem, hv_ne, hv_le⟩ :=
    Matrix.exists_nonzero_mem_euclideanColLattice_norm_le_two_mul_gh (d := 2) (by omega) hBdet_ne
  have hvol : MeasureTheory.volume.real
      (ConvexBody.euclideanUnitBall 2 : Set (EuclideanSpace ℝ (Fin 2))) = Real.pi := by
    rw [ConvexBody.volume_real_euclideanUnitBall 2]; norm_num [Real.Gamma_two]
  have hv_sq_le : ‖v‖ ^ 2 ≤ (4 / Real.pi) * |B.det| := by
    rw [hvol] at hv_le
    have hsq := sq_le_sq₀ (norm_nonneg v) (by positivity) |>.mpr hv_le
    have hpi : (Real.pi ^ (-(1 : ℝ) / 2)) ^ 2 = Real.pi⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul Real.pi_nonneg]; norm_num [Real.rpow_neg_one]
    have hdet_rpow : (|B.det| ^ ((1 : ℝ) / 2)) ^ 2 = |B.det| := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; norm_num
    nlinarith [show (2 * Real.pi ^ (-(1 : ℝ) / 2) * |B.det| ^ ((1 : ℝ) / 2)) ^ 2 =
      4 * (Real.pi ^ (-(1 : ℝ) / 2)) ^ 2 * (|B.det| ^ ((1 : ℝ) / 2)) ^ 2 by ring,
      show 4 * Real.pi⁻¹ * |B.det| = (4 / Real.pi) * |B.det| by ring]
  obtain ⟨z, hz_eq⟩ := (Matrix.mem_euclideanColLattice_iff B v).mp hv_mem
  let x : 𝓞 K := z 0 • ω 0 + z 1 • ω 1
  have hv0 : v.ofLp 0 = Real.sqrt (σ₁ b₀) * σ₁ (x : K) := by
    rw [← hz_eq]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, B, x, zsmul_eq_mul,
      RingOfIntegers.coe_eq_algebraMap]; ring
  have hv1 : v.ofLp 1 = Real.sqrt (σ₂ b₀) * σ₂ (x : K) := by
    rw [← hz_eq]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, B, x, zsmul_eq_mul,
      RingOfIntegers.coe_eq_algebraMap]; ring
  have hx_ne : x ≠ 0 := fun hx0 ↦ hv_ne (by
    ext i; fin_cases i <;> [simp [hv0, hx0]; simp [hv1, hx0]])
  have hv_sq_trace : ‖v‖ ^ 2 = ((unaryTrace b₀ (x : K) : ℚ) : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hv0, hv1, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, mul_pow, mul_pow, Real.sq_sqrt hb₁_pos.le, Real.sq_sqrt hb₂_pos.le,
      unaryTrace_eq_of_two_ringHom_real hne hcov b₀ (x : K)]
  have hlt_trace : (4 / Real.pi) * |B.det| < σ₁ b₀ + σ₂ b₀ := by
    have h1 := (div_lt_div_iff₀ (mul_pos (by norm_num) (Real.cosh_pos _))
      (by norm_num : (0 : ℝ) < 4)).mp hlt
    rw [← hcosh] at h1
    have hmul2 := mul_lt_mul_of_pos_right h1 hsqrt_prod_pos
    have hsimp : Real.pi * ((σ₁ b₀ + σ₂ b₀) / Real.sqrt (σ₁ b₀ * σ₂ b₀)) *
        Real.sqrt (σ₁ b₀ * σ₂ b₀) = Real.pi * (σ₁ b₀ + σ₂ b₀) := by
      field_simp [hsqrt_prod_pos.ne']
    rw [hsimp, ← div_lt_iff₀' Real.pi_pos] at hmul2
    rw [hBdet_abs]
    linarith [show (4 / Real.pi) *
        (Real.sqrt (σ₁ b₀ * σ₂ b₀) * Real.sqrt |(NumberField.discr K : ℝ)|) =
      Real.sqrt |(NumberField.discr K : ℝ)| * 4 * Real.sqrt (σ₁ b₀ * σ₂ b₀) / Real.pi by ring]
  have htr_lt : unaryTrace b₀ (x : K) < Algebra.trace ℚ K b₀ := by
    rw [← Rat.cast_lt (K := ℝ), trace_eq_add_of_two_ringHom_real hne hcov b₀, ← hv_sq_trace]
    exact hv_sq_le.trans_lt hlt_trace
  intro hur
  exact (unaryMin_le hb₀_tp hx_ne).not_gt
    (((isUnitReducible_iff_isReducedUnary.mp hur) b₀ hb₀) ▸ htr_lt)

/-- **Minkowski non-unit-reducibility criterion**: for a real quadratic field `K`,
if `Real.sqrt |(NumberField.discr K : ℝ)| / (2 * Real.cosh (NumberField.Units.regulator K)) <
Real.pi / 4`, then `¬ IsUnitReducible K`. -/
theorem not_isUnitReducible_of_sqrt_discr_div_two_cosh_lt {K : Type*} [Field K]
    [NumberField K] [IsTotallyReal K] (hdeg : Module.finrank ℚ K = 2)
    (hlt : Real.sqrt |(NumberField.discr K : ℝ)| /
        (2 * Real.cosh (NumberField.Units.regulator K)) < Real.pi / 4) :
    ¬ IsUnitReducible K := by
  obtain ⟨θ, d, hmin, hgen, hsf⟩ := NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top hdeg
  obtain ⟨σ₀⟩ := IsTotallyReal.nonempty_ringHom_real (K := K)
  have hd : 0 < d := by
    have hsq : σ₀ (θ : K) ^ 2 = (d : ℝ) := by
      simpa [map_pow, map_ratCast] using congrArg σ₀ (NumberField.coe_gen_sq_ratCast hmin)
    have : σ₀ (θ : K) ≠ 0 := (map_ne_zero σ₀).mpr (NumberField.coe_gen_ne_zero hmin)
    exact_mod_cast (by rw [← hsq]; positivity : (0 : ℝ) < (d : ℝ))
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd.le
  obtain ⟨σ₁, hθ⟩ := exists_ringHom_real_pos_gen hmin hgen hd
  obtain ⟨-, σ₂, u, hne, hcov, hsqrt, hσ₂θ, hu_gen, hu_gt, hreg, hnorm_u, hpm⟩ :=
    quadratic_real_embedding_data hmin hgen hθ
  have hu_sq_gt : 1 < (σ₁ (u : K)) ^ 2 := one_lt_pow₀ hu_gt (by norm_num)
  have hu0 : σ₁ (u : K) ≠ 0 := (zero_lt_one.trans hu_gt).ne'
  have h2cosh := two_cosh_regulator_eq hu_gt hreg
  obtain ⟨b₀, hb₀_tp, hb₀_ratio, hcosh_eq⟩ : ∃ b₀ : K,
      IsTotallyPositive b₀ ∧ σ₂ b₀ = ((σ₁ (u : K)) ^ 2)⁻¹ * σ₁ b₀ ∧
        (σ₁ b₀ + σ₂ b₀) / Real.sqrt (σ₁ b₀ * σ₂ b₀) =
          2 * Real.cosh (NumberField.Units.regulator K) := by
    rcases hpm with h1 | hm1
    · have hnorm1 : σ₁ (u : K) * σ₂ (u : K) = 1 := by rw [hnorm_u, h1]; norm_num
      have hu2 := conj_unit_eq_of_norm_eq_one _ _ hnorm1
      refine ⟨(u : K), isTotallyPositive_iff_forall_ringHom_real.mpr fun σ ↦ ?_,
        by rw [hu2]; field_simp, by rw [h2cosh, hnorm1, Real.sqrt_one, div_one, hu2]⟩
      rcases hcov σ with rfl | rfl
      · exact zero_lt_one.trans hu_gt
      · rw [hu2]; positivity
    · have hnormm1 : σ₁ (u : K) * σ₂ (u : K) = -1 := by rw [hnorm_u, hm1]; norm_num
      have hu2 := conj_unit_eq_of_norm_eq_neg_one _ _ hnormm1
      refine ⟨(θ : K) * (u : K), isTotallyPositive_iff_forall_ringHom_real.mpr fun σ ↦ ?_,
        by rw [map_mul, map_mul, hσ₂θ, hsqrt, hu2]; field_simp, ?_⟩
      · rcases hcov σ with rfl | rfl
        · rw [map_mul]; exact mul_pos hθ (zero_lt_one.trans hu_gt)
        · rw [map_mul, hσ₂θ, hu2]; exact mul_pos_of_neg_of_neg (by linarith [hsqrt ▸ hθ])
            (neg_lt_zero.mpr (inv_pos.mpr (zero_lt_one.trans hu_gt)))
      · have hprod :
            σ₁ ((θ : K) * (u : K)) * σ₂ ((θ : K) * (u : K)) = Real.sqrt (d : ℝ) ^ 2 := by
          rw [map_mul, map_mul, hσ₂θ, hsqrt]; linear_combination -Real.sqrt (d : ℝ) ^ 2 * hnormm1
        rw [h2cosh, hprod, Real.sqrt_sq (Real.sqrt_nonneg _), map_mul, map_mul, hσ₂θ, hsqrt, hu2]
        have hsd : Real.sqrt (d : ℝ) ≠ 0 := (hsqrt ▸ hθ).ne'
        field_simp
  have hb₀_red : b₀ ∈ reductionDomain K := by
    rw [mem_reductionDomain_iff]
    refine (isReducedUnary_iff_ratio_bounds hdeg hne hcov hu_gen hu_sq_gt hb₀_tp).mpr
      ⟨hb₀_ratio.ge, ?_⟩
    have hinv : ((σ₁ (u : K)) ^ 2)⁻¹ ≤ (σ₁ (u : K)) ^ 2 :=
      (inv_le_one_of_one_le₀ hu_sq_gt.le).trans hu_sq_gt.le
    rw [hb₀_ratio]; exact mul_le_mul_of_nonneg_right hinv (hb₀_tp.pos_of_ringHom_real σ₁).le
  obtain ⟨ω, hdet, hdet_ne⟩ : ∃ ω : Fin 2 → 𝓞 K,
      (σ₁ (ω 0 : K) * σ₂ (ω 1 : K) - σ₁ (ω 1 : K) * σ₂ (ω 0 : K)) ^ 2 =
        |(NumberField.discr K : ℝ)| ∧
      σ₁ (ω 0 : K) * σ₂ (ω 1 : K) - σ₁ (ω 1 : K) * σ₂ (ω 0 : K) ≠ 0 := by
    by_cases hd4 : d % 4 = 1
    · refine ⟨![1, NumberField.halfGen hmin hd4], ?_⟩
      have hdet : σ₁ ((1 : 𝓞 K) : K) * σ₂ (NumberField.halfGen hmin hd4 : K) -
          σ₁ (NumberField.halfGen hmin hd4 : K) * σ₂ ((1 : 𝓞 K) : K) = -Real.sqrt (d : ℝ) := by
        simp only [map_one, one_mul, mul_one, NumberField.coe_halfGen, map_div₀, map_add,
          map_ofNat, hsqrt, hσ₂θ]; ring
      refine ⟨?_, ?_⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hdet, neg_sq, Real.sq_sqrt hd_nn,
          NumberField.discr_eq_of_squarefree_of_mod_four_eq_one hmin hgen hsf hd4,
          abs_of_pos (by positivity : (0 : ℝ) < (d : ℝ))]
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hdet, ← hsqrt]
        exact neg_ne_zero.mpr hθ.ne'
    · refine ⟨![1, θ], ?_⟩
      have hdet :
          σ₁ ((1 : 𝓞 K) : K) * σ₂ (θ : K) - σ₁ (θ : K) * σ₂ ((1 : 𝓞 K) : K) =
            -(2 * Real.sqrt (d : ℝ)) := by
        simp only [map_one, one_mul, mul_one, hsqrt, hσ₂θ]; ring
      refine ⟨?_, ?_⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hdet, neg_sq, mul_pow,
          Real.sq_sqrt hd_nn, NumberField.discr_eq_four_mul_of_mod_four_ne_one hmin hgen hsf hd4,
          Int.cast_mul, Int.cast_ofNat]
        rw [abs_of_pos (by positivity)]; ring
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hdet, ← hsqrt]
        linarith
  exact not_isUnitReducible_of_minkowski_integral_pair hne hcov hb₀_red hcosh_eq ω hdet hdet_ne hlt

private theorem sqrt_discr_div_two_cosh_lt_of_unit_bounds {K : Type*} [Field K] [NumberField K]
    {d : ℤ} (hd : 0 < d) {σ₁ σ₂ : K →+* ℝ} {u : (𝓞 K)ˣ} (hu_gt : 1 < σ₁ (u : K))
    (hreg : NumberField.Units.regulator K = Real.log (σ₁ (u : K)))
    (hnorm_u : σ₁ (u : K) * σ₂ (u : K) = ((Algebra.norm ℤ (u : 𝓞 K) : ℤ) : ℝ))
    (hpm : Algebra.norm ℤ (u : 𝓞 K) = 1 ∨ Algebra.norm ℤ (u : 𝓞 K) = -1)
    {s u₁ u₂ : ℝ} (hs_pos : 0 < s) (hu₁_pos : 0 < u₁) (hsu₂ : s ≤ u₂)
    (hdisc_s : Real.sqrt |(NumberField.discr K : ℝ)| = s * Real.sqrt (d : ℝ))
    (hσ₁u : σ₁ (u : K) = u₁ + u₂ * Real.sqrt (d : ℝ))
    (hσ₂u : σ₂ (u : K) = u₁ - u₂ * Real.sqrt (d : ℝ))
    (hnorm_eq : u₁ ^ 2 - (d : ℝ) * u₂ ^ 2 = ((Algebra.norm ℤ (u : 𝓞 K) : ℤ) : ℝ)) :
    Real.sqrt |(NumberField.discr K : ℝ)| / (2 * Real.cosh (NumberField.Units.regulator K)) <
      Real.pi / 4 := by
  have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have hu₂_pos : 0 < u₂ := hs_pos.trans_le hsu₂
  suffices hle : Real.sqrt |(NumberField.discr K : ℝ)| /
      (2 * Real.cosh (NumberField.Units.regulator K)) ≤ 1 / 2 from
    hle.trans_lt (by linarith [Real.pi_gt_three])
  rw [hdisc_s, two_cosh_regulator_eq hu_gt hreg]
  rcases hpm with h1 | hm1
  · have hnorm1 : σ₁ (u : K) * σ₂ (u : K) = 1 := by rw [hnorm_u, h1]; norm_num
    have hsum : σ₁ (u : K) + (σ₁ (u : K))⁻¹ = 2 * u₁ := by
      rw [← conj_unit_eq_of_norm_eq_one _ _ hnorm1, hσ₁u, hσ₂u]; ring
    have hu₁_sq : (s * Real.sqrt (d : ℝ)) ^ 2 < u₁ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by exact_mod_cast hd.le)]
      have : s ^ 2 ≤ u₂ ^ 2 := by nlinarith
      have : (d : ℝ) * s ^ 2 ≤ (d : ℝ) * u₂ ^ 2 :=
        mul_le_mul_of_nonneg_left this (by exact_mod_cast hd.le)
      rw [h1] at hnorm_eq; norm_num at hnorm_eq; linarith
    have hu₁_gt : s * Real.sqrt (d : ℝ) < u₁ := (sq_lt_sq₀ (by positivity) hu₁_pos.le).mp hu₁_sq
    rw [hsum, div_le_iff₀ (by positivity)]; linarith
  · have hnormm1 : σ₁ (u : K) * σ₂ (u : K) = -1 := by rw [hnorm_u, hm1]; norm_num
    have hu2 := conj_unit_eq_of_norm_eq_neg_one _ _ hnormm1
    have hdiff : σ₁ (u : K) + (σ₁ (u : K))⁻¹ = 2 * u₂ * Real.sqrt (d : ℝ) := by
      have : (σ₁ (u : K))⁻¹ = -σ₂ (u : K) := by rw [hu2]; ring
      rw [this, hσ₁u, hσ₂u]; ring
    rw [hdiff, div_le_iff₀ (by positivity)]; nlinarith

private theorem pos_unit_coords_of_abs_conj_lt_one {x y d c : ℝ} (hx_gt : 1 < x) (habs : |y| < 1)
    (hsd : 0 < Real.sqrt d) (hc : 0 < c) {X Y : ℤ}
    (hx : x = (X : ℝ) / c + ((Y : ℝ) / c) * Real.sqrt d)
    (hy : y = (X : ℝ) / c - ((Y : ℝ) / c) * Real.sqrt d) :
    0 < X ∧ 0 < Y := by
  have hX : (0 : ℝ) < (X : ℝ) :=
    (div_pos_iff_of_pos_right hc).mp (by linarith [(abs_lt.mp habs).1, hx_gt, hx, hy])
  have hY : (0 : ℝ) < (Y : ℝ) := by
    have : 0 < 2 * ((Y : ℝ) / c) * Real.sqrt d := by
      linarith [(abs_lt.mp habs).2, hx_gt, hx, hy]
    exact (div_pos_iff_of_pos_right hc).mp (by nlinarith)
  exact ⟨by exact_mod_cast hX, by exact_mod_cast hY⟩

/-- **Fundamental-unit Minkowski bound for non-`T1`–`T4` radicands**: if `d > 0`
is squarefree and `¬ IsTypeT1to4 d`, then
`Real.sqrt |(NumberField.discr K : ℝ)| / (2 * Real.cosh (NumberField.Units.regulator K)) < π / 4`.
-/
theorem sqrt_discr_div_two_cosh_lt_of_not_isTypeT1to4 {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) (hd : 0 < d)
    (hnot : ¬ IsTypeT1to4 d) :
    Real.sqrt |(NumberField.discr K : ℝ)| / (2 * Real.cosh (NumberField.Units.regulator K)) <
      Real.pi / 4 := by
  obtain ⟨σ₁, hθ⟩ := exists_ringHom_real_pos_gen hmin hgen hd
  obtain ⟨-, σ₂, u, -, -, hsqrt, hσ₂θ, -, hu_gt, hreg, hnorm_u, hpm⟩ :=
    quadratic_real_embedding_data hmin hgen hθ
  have hσ₂_abs : |σ₂ (u : K)| < 1 := by
    rcases hpm with h1 | hm1
    · rw [conj_unit_eq_of_norm_eq_one (σ₁ (u : K)) (σ₂ (u : K))
          (by rw [hnorm_u, h1]; norm_num),
        abs_of_pos (inv_pos.mpr (zero_lt_one.trans hu_gt))]
      exact inv_lt_one_of_one_lt₀ hu_gt
    · rw [conj_unit_eq_of_norm_eq_neg_one (σ₁ (u : K)) (σ₂ (u : K))
          (by rw [hnorm_u, hm1]; norm_num),
        abs_neg, abs_of_pos (inv_pos.mpr (zero_lt_one.trans hu_gt))]
      exact inv_lt_one_of_one_lt₀ hu_gt
  have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  by_cases hd4 : d % 4 = 1
  · have hdisc : Real.sqrt |(NumberField.discr K : ℝ)| = 1 * Real.sqrt (d : ℝ) := by
      rw [NumberField.discr_eq_of_squarefree_of_mod_four_eq_one hmin hgen hsf hd4,
        abs_of_pos (by exact_mod_cast hd), one_mul]
    obtain ⟨x₁, x₂, hx_eq⟩ := coeffs_mod_four_eq_one hmin hgen hsf hd4 (u : 𝓞 K)
    let V₁ : ℤ := 2 * x₁ + x₂
    let V₂ : ℤ := x₂
    have hucoe : (u : K) = (((V₁ : ℚ) / 2 : ℚ) : K) + (((V₂ : ℚ) / 2 : ℚ) : K) * (θ : K) := by
      have h1 := congrArg (algebraMap (𝓞 K) K) hx_eq
      rw [map_add, map_mul, map_intCast, map_intCast,
        ← RingOfIntegers.coe_eq_algebraMap (NumberField.halfGen hmin hd4),
        NumberField.coe_halfGen] at h1
      rw [h1]; push_cast [V₁, V₂]; ring
    have hσ₁u : σ₁ (u : K) = ((V₁ : ℝ) / 2) + ((V₂ : ℝ) / 2) * Real.sqrt (d : ℝ) := by
      rw [hucoe, map_add, map_mul, map_ratCast, map_ratCast, hsqrt]; push_cast; ring
    have hσ₂u : σ₂ (u : K) = ((V₁ : ℝ) / 2) - ((V₂ : ℝ) / 2) * Real.sqrt (d : ℝ) := by
      rw [hucoe, map_add, map_mul, map_ratCast, map_ratCast, hσ₂θ]; push_cast; ring
    have hnorm4 : V₁ ^ 2 - d * V₂ ^ 2 = 4 * Algebra.norm ℤ (u : 𝓞 K) := by
      have hQ : Algebra.norm ℚ (u : K) = ((V₁ : ℚ) / 2) ^ 2 - (d : ℚ) * ((V₂ : ℚ) / 2) ^ 2 := by
        rw [hucoe, NumberField.norm_add_mul_gen hmin hgen]
      have hcn := Algebra.coe_norm_int (u : 𝓞 K)
      rw [RingOfIntegers.coe_eq_algebraMap] at hcn
      exact_mod_cast (by push_cast; rw [hcn, hQ]; ring :
        ((V₁ ^ 2 - d * V₂ ^ 2 : ℤ) : ℚ) = ((4 * Algebra.norm ℤ (u : 𝓞 K) : ℤ) : ℚ))
    obtain ⟨hV₁_pos, hV₂_pos⟩ := pos_unit_coords_of_abs_conj_lt_one hu_gt hσ₂_abs hsd_pos
      (by norm_num : (0 : ℝ) < 2) hσ₁u hσ₂u
    have hV₂_ge2 : 2 ≤ V₂ := by
      by_contra hlt2
      have hV₂1 : V₂ = 1 := by omega
      rw [hV₂1, one_pow, mul_one] at hnorm4
      have hV₁_odd : Odd V₁.natAbs := by
        rw [Int.natAbs_odd]
        rcases Int.even_or_odd V₁ with ⟨t, ht⟩ | hodd
        · exfalso; have : V₁ ^ 2 = 4 * (t ^ 2) := by rw [ht]; ring
          rcases hpm with h1 | hm1 <;> omega
        · exact hodd
      have hV₁c : (V₁.natAbs : ℤ) = V₁ := Int.natAbs_of_nonneg hV₁_pos.le
      rcases hpm with h1 | hm1
      · have hd_eq : d = V₁ ^ 2 - 4 := by linarith
        rcases lt_trichotomy V₁.natAbs 3 with hlt3 | heq3 | hgt3
        · obtain ⟨k, hk⟩ := hV₁_odd; have : V₁.natAbs = 1 := by omega
          rw [← hV₁c, this] at hd_eq; omega
        · exact hnot (Or.inr (Or.inr (Or.inl ⟨1, odd_one, by rw [← hV₁c, heq3] at hd_eq; omega⟩)))
        · exact hnot (Or.inr (Or.inr (Or.inr ⟨V₁.natAbs, hV₁_odd, hgt3, by rw [hV₁c, hd_eq]⟩)))
      · exact hnot (Or.inr (Or.inr (Or.inl ⟨V₁.natAbs, hV₁_odd, by rw [hV₁c]; linarith⟩)))
    exact sqrt_discr_div_two_cosh_lt_of_unit_bounds hd hu_gt hreg hnorm_u hpm
      (s := 1) (u₁ := (V₁ : ℝ) / 2) (u₂ := (V₂ : ℝ) / 2) zero_lt_one (by positivity)
      (by have : (2 : ℝ) ≤ V₂ := (by exact_mod_cast hV₂_ge2); linarith)
      hdisc hσ₁u hσ₂u (by
        have hR : ((V₁ ^ 2 - d * V₂ ^ 2 : ℤ) : ℝ) =
            ((4 * Algebra.norm ℤ (u : 𝓞 K) : ℤ) : ℝ) := by exact_mod_cast hnorm4
        push_cast at hR; linarith)
  · have hdisc : Real.sqrt |(NumberField.discr K : ℝ)| = 2 * Real.sqrt (d : ℝ) := by
      rw [NumberField.discr_eq_four_mul_of_mod_four_ne_one hmin hgen hsf hd4, Int.cast_mul,
        Int.cast_ofNat, abs_of_pos (by positivity), Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    obtain ⟨A, B, hu_eq⟩ := coeffs_mod_four_ne_one hmin hgen hsf hd4 (u : 𝓞 K)
    have hucoe : (u : K) = (A : K) + (B : K) * (θ : K) := by
      have h1 := congrArg (algebraMap (𝓞 K) K) hu_eq
      rwa [map_add, map_mul, map_intCast, map_intCast, ← RingOfIntegers.coe_eq_algebraMap] at h1
    have hσ₁u : σ₁ (u : K) = (A : ℝ) + (B : ℝ) * Real.sqrt (d : ℝ) := by
      rw [hucoe]; simp [map_add, map_mul, map_intCast, hsqrt]
    have hσ₂u : σ₂ (u : K) = (A : ℝ) - (B : ℝ) * Real.sqrt (d : ℝ) := by
      rw [hucoe]; simp [map_add, map_mul, map_intCast, hσ₂θ]; ring
    have hnormAB : A ^ 2 - d * B ^ 2 = Algebra.norm ℤ (u : 𝓞 K) := by
      rw [hu_eq, TauCeti.NumberField.norm_int_add_mul_gen hmin hgen]
    obtain ⟨hA_pos, hB_pos⟩ := pos_unit_coords_of_abs_conj_lt_one hu_gt hσ₂_abs hsd_pos zero_lt_one
      (by simpa [div_one] using hσ₁u) (by simpa [div_one] using hσ₂u)
    have hB_ge2 : 2 ≤ B := by
      by_contra hlt2
      have hB1 : B = 1 := by omega
      rw [hB1, one_pow, mul_one] at hnormAB
      have hAc : (A.natAbs : ℤ) = A := Int.natAbs_of_nonneg hA_pos.le
      rcases hpm with h1 | hm1
      · have hd_eq : d = A ^ 2 - 1 := by linarith
        have hA_even : Even A.natAbs := by
          rw [Int.natAbs_even]
          rcases Int.even_or_odd A with hev | ⟨t, rfl⟩
          · exact hev
          · exfalso; have h2u : IsUnit (2 : ℤ) := hsf 2 ⟨t ^ 2 + t, by rw [hd_eq]; ring⟩
            rcases Int.isUnit_iff.mp h2u with h2 | h2 <;> norm_num at h2
        exact hnot (Or.inr (Or.inl ⟨A.natAbs, hA_even, Int.natAbs_pos.mpr hA_pos.ne',
          by rw [hAc, hd_eq]⟩))
      · have hd_eq : d = A ^ 2 + 1 := by linarith
        have hA_odd : Odd A.natAbs := by
          rw [Int.natAbs_odd]
          rcases Int.even_or_odd A with ⟨t, rfl⟩ | hodd
          · exfalso; have : d = 4 * (t ^ 2) + 1 := by rw [hd_eq]; ring
            exact hd4 (by omega)
          · exact hodd
        exact hnot (Or.inl ⟨A.natAbs, hA_odd, by rw [hAc, hd_eq]⟩)
    exact sqrt_discr_div_two_cosh_lt_of_unit_bounds hd hu_gt hreg hnorm_u hpm
      (s := 2) (u₁ := (A : ℝ)) (u₂ := (B : ℝ)) (by norm_num) (by exact_mod_cast hA_pos)
      (by exact_mod_cast hB_ge2) hdisc hσ₁u hσ₂u (by exact_mod_cast hnormAB)

/-- If `d > 0` is squarefree and does not belong to types `T1`–`T4`, then `K = ℚ(√d)` is not
unit reducible. -/
theorem not_isUnitReducible_of_not_isTypeT1to4 {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) (hd : 0 < d)
    (hnot : ¬ IsTypeT1to4 d) :
    ¬ IsUnitReducible K := by
  have : IsTotallyReal K := isTotallyReal_of_minpoly_eq_X_sq_sub_C_of_nonneg hmin hgen hd.le
  exact not_isUnitReducible_of_sqrt_discr_div_two_cosh_lt
    (NumberField.finrank_rat_eq_two hmin hgen)
    (sqrt_discr_div_two_cosh_lt_of_not_isTypeT1to4 hmin hgen hsf hd hnot)

end MinkowskiNonUnitReducible

section Theorem1

/-- **Real quadratic unit reducibility classification (`main.tex`, Sec. 2.1)**: a real quadratic
number field `K = ℚ(√d)` (`d > 0` squarefree) is unit reducible if and only if `d` belongs to
one of the four types `T1`–`T4`. -/
theorem isUnitReducible_iff_isTypeT1to4 {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) (hd : 0 < d) :
    IsUnitReducible K ↔ IsTypeT1to4 d :=
  ⟨fun hur ↦ by
    by_contra hnot
    exact not_isUnitReducible_of_not_isTypeT1to4 hmin hgen hsf hd hnot hur,
    fun htype ↦ isUnitReducible_of_isTypeT1to4 hmin hgen hsf htype⟩

/-- **Theorem 1**: for a real quadratic field `K = ℚ(√d)` with `d > 0`
squarefree, the number of homothety classes of perfect unary forms satisfies
`perfectUnaryClassCount K = 1` if and only if `d` is of type `T1`, `T2`, `T3`, or `T4`. -/
theorem thm1_perfectUnaryClassCount_eq_one_iff {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) (hd : 0 < d) :
    perfectUnaryClassCount K = 1 ↔ IsTypeT1to4 d := by
  have : IsTotallyReal K := isTotallyReal_of_minpoly_eq_X_sq_sub_C_of_nonneg hmin hgen hd.le
  exact (quadratic_perfectUnaryClassCount_eq_one_iff_isUnitReducible
    (NumberField.finrank_rat_eq_two hmin hgen)).trans
    (isUnitReducible_iff_isTypeT1to4 hmin hgen hsf hd)

end Theorem1

end Papers.arxiv_2207_06385
