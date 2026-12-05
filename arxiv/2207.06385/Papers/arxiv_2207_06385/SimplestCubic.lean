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

public import Papers.arxiv_2207_06385.UnaryForms
public import Mathlib.Algebra.Polynomial.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Tower
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Polynomial.Monic.Irreducible

/-!
# Simplest Cubic Fields and Unit Reducibility

This module formalizes Section 2.2 of `main.tex`
(`arXiv:2207.06385`) under standard Lean axioms:

- `simplestCubicPoly`, `simplestCubicPoly_irreducible`, `simplestCubicPoly_rat_irreducible`:
  $P_t(x) = x^3 - t x^2 - (t + 3) x - 1$, monicity, degree, and irreducibility mod $2$.
- `simplestCubicAut`, `isTotallyReal_of_simplestCubic`, `trace_linear_comb_of_simplestCubic`:
  cyclic cubic Galois automorphism $\sigma_2(\theta) = -(1 + \theta)/\theta$, automatic total
  reality, and trace formulas.
- `rayR1` .. `rayS3`, `rays_galois_and_unit_orbits`, `rays_isTotallyPositive`,
  `unaryTrace_rayR1_eq_sos`, `unaryTrace_rayS1_eq_sos`,
  `conic_decomposition_of_six_trace_inequalities`: six extreme rays, SOS lower bounds on
  $\mathbb{Z}[\theta]$, and hexagonal conic decomposition.
- `unit_mem_closure_of_mem_adjoin`, `units_closure_eq_top_of_adjoin_eq_top`,
  `isReducedUnary_iff_simplestCubic`, `isUnitReducible_of_adjoin_eq_top`:
  $\mathbb{Z}[\theta]^\times = \langle -1, \theta, \sigma_2(\theta) \rangle$, repaired Lemma 4
  (both $\sigma_2^i(\theta)^2$ and $\sigma_2^i(\theta)^{-2}$ for $-1 \le t$), and unit reducibility
  when $\mathcal{O}_K = \mathbb{Z}[\theta]$.

## Formalization Notes

- Lemma 4 (`main.tex:406-412`): the stated three inequalities $\mathrm{Tr}(a) \le
  \mathrm{Tr}(a \sigma_2^i(\theta)^2)$ omit the three inverse-square inequalities
  $\mathrm{Tr}(a) \le \mathrm{Tr}(a \sigma_2^i(\theta)^{-2})$ used in `main.tex:476-481`; here we
  prove the repaired six-inequality characterization for all $t \ge -1$.
-/

public section

open NumberField InfinitePlace Polynomial Module
open scoped NumberField

namespace Papers.arxiv_2207_06385

section SimplestCubicPolynomial

/-- The defining cubic polynomial $P_t(x) = x^3 - t x^2 - (t + 3) x - 1$ of a simplest cubic
field. -/
noncomputable def simplestCubicPoly (t : ℤ) : ℤ[X] := X ^ 3 - C t * X ^ 2 - C (t + 3) * X - 1

/-- Definitional unfolding lemma for `simplestCubicPoly`. -/
theorem simplestCubicPoly_def (t : ℤ) :
    simplestCubicPoly t = X ^ 3 - C t * X ^ 2 - C (t + 3) * X - 1 := (rfl)

/-- `simplestCubicPoly t` is monic for every `t : ℤ`. -/
theorem simplestCubicPoly_monic (t : ℤ) : (simplestCubicPoly t).Monic := by
  rw [simplestCubicPoly_def]; monicity!

/-- `simplestCubicPoly t` has degree `3` for every `t : ℤ`. -/
theorem simplestCubicPoly_natDegree (t : ℤ) : (simplestCubicPoly t).natDegree = 3 := by
  rw [simplestCubicPoly_def]; compute_degree!

/-- Polynomial evaluation identity for `simplestCubicPoly t` in any commutative ring. -/
theorem simplestCubicPoly_aeval_eq_zero_iff {A : Type*} [CommRing A] {t : ℤ} {x : A} :
    aeval x (simplestCubicPoly t) = 0 ↔
      x ^ 3 - (t : A) * x ^ 2 - ((t : A) + 3) * x - 1 = 0 := by
  rw [simplestCubicPoly_def]; simp [map_intCast, map_ofNat]

/-- `simplestCubicPoly t` has no integer roots, proved by reduction modulo `2`. -/
theorem simplestCubicPoly_eval_ne_zero (t m : ℤ) : (simplestCubicPoly t).eval m ≠ 0 := by
  intro hr; rw [simplestCubicPoly_def] at hr
  have h2 := congrArg (Int.cast : ℤ → ZMod 2) hr
  simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one] at h2; push_cast at h2
  generalize (m : ZMod 2) = y at h2; generalize (t : ZMod 2) = s at h2; revert y s; decide

/-- `(simplestCubicPoly t).map (algebraMap ℤ ℚ)` is irreducible over `ℚ` for every `t : ℤ`. -/
theorem simplestCubicPoly_rat_irreducible (t : ℤ) :
    Irreducible ((simplestCubicPoly t).map (algebraMap ℤ ℚ)) :=
  (simplestCubicPoly_monic t).irreducible_map_of_natDegree_eq_three
    (simplestCubicPoly_natDegree t) (simplestCubicPoly_eval_ne_zero t)

/-- `simplestCubicPoly t` is irreducible over `ℤ` for every `t : ℤ`. -/
theorem simplestCubicPoly_irreducible (t : ℤ) : Irreducible (simplestCubicPoly t) :=
  ((simplestCubicPoly_monic t).irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mpr
    (simplestCubicPoly_rat_irreducible t)

/-- Any root `θ` of `simplestCubicPoly t` in a field `K` is nonzero with reciprocal
`θ⁻¹ = θ ^ 2 - t * θ - (t + 3)`. -/
theorem simplestCubicPoly_aeval_inv {K : Type*} [Field K] {t : ℤ} {θ : K}
    (hroot : aeval θ (simplestCubicPoly t) = 0) :
    θ ≠ 0 ∧ θ⁻¹ = θ ^ 2 - (t : K) * θ - ((t : K) + 3) := by
  rw [simplestCubicPoly_aeval_eq_zero_iff] at hroot
  have hmul : θ * (θ ^ 2 - (t : K) * θ - ((t : K) + 3)) = 1 := by linear_combination hroot
  exact ⟨fun h0 ↦ by rw [h0, zero_mul] at hmul; exact zero_ne_one hmul,
    inv_eq_of_mul_eq_one_right hmul⟩

/-- If `θ` is a root of `simplestCubicPoly t` in a field `K`, then `θ⁻¹` is a root of
`simplestCubicPoly (-(t + 3))`. -/
theorem simplestCubicPoly_aeval_reciprocal {K : Type*} [Field K] {t : ℤ} {θ : K}
    (hroot : aeval θ (simplestCubicPoly t) = 0) :
    aeval θ⁻¹ (simplestCubicPoly (-(t + 3))) = 0 := by
  have hne := (simplestCubicPoly_aeval_inv hroot).1
  rw [simplestCubicPoly_aeval_eq_zero_iff] at hroot ⊢; push_cast; field_simp
  linear_combination -hroot

end SimplestCubicPolynomial

section SimplestCubicGalois

variable {K : Type*} [Field K] [NumberField K] {t : ℤ} {θ : 𝓞 K}

/-- Minimal polynomial of `(θ : K)` over `ℚ` when `aeval (θ : K) (simplestCubicPoly t) = 0`. -/
theorem minpoly_rat_eq_of_simplestCubicPoly (hroot : aeval (θ : K) (simplestCubicPoly t) = 0) :
    minpoly ℚ (θ : K) = (simplestCubicPoly t).map (algebraMap ℤ ℚ) :=
  (minpoly.eq_of_irreducible_of_monic (simplestCubicPoly_rat_irreducible t)
    (by rwa [Polynomial.aeval_map_algebraMap])
    ((simplestCubicPoly_monic t).map (algebraMap ℤ ℚ))).symm

/-- Minimal polynomial of `θ : 𝓞 K` over `ℤ` when `aeval (θ : K) (simplestCubicPoly t) = 0`. -/
theorem minpoly_int_eq_of_simplestCubicPoly (hroot : aeval (θ : K) (simplestCubicPoly t) = 0) :
    minpoly ℤ θ = simplestCubicPoly t := by
  rw [← RingOfIntegers.minpoly_coe]
  have hint : IsIntegral ℤ (θ : K) := RingOfIntegers.isIntegral_coe θ
  exact eq_of_monic_of_associated (minpoly.monic hint) (simplestCubicPoly_monic t)
    ((minpoly.irreducible hint).associated_of_dvd (simplestCubicPoly_irreducible t)
      (minpoly.isIntegrallyClosed_dvd hint hroot))

omit [NumberField K] in
/-- An algebraic integer root `θ : 𝓞 K` of `simplestCubicPoly t` is a unit in `𝓞 K`. -/
theorem isUnit_of_simplestCubicPoly (hroot : aeval (θ : K) (simplestCubicPoly t) = 0) :
    IsUnit θ := by
  refine IsUnit.of_mul_eq_one (θ ^ 2 - (t : 𝓞 K) * θ - ((t + 3 : ℤ) : 𝓞 K)) ?_
  apply RingOfIntegers.coe_injective; rw [simplestCubicPoly_aeval_eq_zero_iff] at hroot
  simp only [map_mul, map_sub, map_pow, map_intCast, map_one, ← RingOfIntegers.coe_eq_algebraMap]
  push_cast; linear_combination hroot

omit [NumberField K] in
/-- `1 + θ` is a unit in `𝓞 K` whenever `θ` is a root of `simplestCubicPoly t`. -/
theorem isUnit_one_add_of_simplestCubicPoly (hroot : aeval (θ : K) (simplestCubicPoly t) = 0) :
    IsUnit (1 + θ) := by
  refine IsUnit.of_mul_eq_one (-(θ ^ 2 - ((t + 1 : ℤ) : 𝓞 K) * θ - 2)) ?_
  apply RingOfIntegers.coe_injective; rw [simplestCubicPoly_aeval_eq_zero_iff] at hroot
  simp only [map_mul, map_add, map_neg, map_sub, map_pow, map_intCast, map_one, map_ofNat,
    ← RingOfIntegers.coe_eq_algebraMap]
  push_cast; linear_combination -hroot

omit [NumberField K] in
/-- The unit in `(𝓞 K)ˣ` represented by a root `θ : 𝓞 K` of `simplestCubicPoly t`. -/
noncomputable def simplestCubicUnit (hroot : aeval (θ : K) (simplestCubicPoly t) = 0) : (𝓞 K)ˣ :=
  (isUnit_of_simplestCubicPoly hroot).unit

omit [NumberField K] in
@[simp] theorem coe_simplestCubicUnit (hroot : aeval (θ : K) (simplestCubicPoly t) = 0) :
    (simplestCubicUnit hroot : 𝓞 K) = θ := (rfl)

/-- The conjugate algebraic integer `σ₂(θ) = -θ² + t θ + (t + 2)` in `𝓞 K`. -/
def simplestCubicConjGen (t : ℤ) (θ : 𝓞 K) : 𝓞 K :=
  -θ ^ 2 + (t : 𝓞 K) * θ + ((t + 2 : ℤ) : 𝓞 K)

omit [NumberField K] in
/-- Definitional lemma for `simplestCubicConjGen`. -/
theorem simplestCubicConjGen_def (t : ℤ) (θ : 𝓞 K) :
    simplestCubicConjGen t θ = -θ ^ 2 + (t : 𝓞 K) * θ + ((t + 2 : ℤ) : 𝓞 K) := (rfl)

omit [NumberField K] in
/-- `simplestCubicConjGen t θ` is a unit in `𝓞 K`. -/
theorem isUnit_simplestCubicConjGen (hroot : aeval (θ : K) (simplestCubicPoly t) = 0) :
    IsUnit (simplestCubicConjGen t θ) := by
  refine IsUnit.of_mul_eq_one (-θ ^ 2 + ((t + 1 : ℤ) : 𝓞 K) * θ + 1) ?_
  apply RingOfIntegers.coe_injective
  rw [simplestCubicPoly_aeval_eq_zero_iff] at hroot; rw [simplestCubicConjGen_def]
  simp only [map_mul, map_add, map_neg, map_pow, map_intCast, map_one,
    ← RingOfIntegers.coe_eq_algebraMap]
  push_cast; linear_combination ((θ : K) - (t : K) - 1) * hroot

omit [NumberField K] in
/-- The unit in `(𝓞 K)ˣ` represented by `σ₂(θ) = -θ² + t θ + (t + 2)`. -/
noncomputable def simplestCubicConjUnit (hroot : aeval (θ : K) (simplestCubicPoly t) = 0) :
    (𝓞 K)ˣ := (isUnit_simplestCubicConjGen hroot).unit

omit [NumberField K] in
@[simp] theorem coe_simplestCubicConjUnit (hroot : aeval (θ : K) (simplestCubicPoly t) = 0) :
    (simplestCubicConjUnit hroot : 𝓞 K) = simplestCubicConjGen t θ := (rfl)

private noncomputable def simplestCubicPB (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    PowerBasis ℚ K :=
  PowerBasis.ofAdjoinEqTop' (Algebra.IsIntegral.isIntegral (R := ℚ) (θ : K)) hgen

/-- If `θ` is a root of `simplestCubicPoly t` generating `K` over `ℚ`, then `[K : ℚ] = 3`. -/
theorem finrank_eq_three_of_simplestCubic (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : Module.finrank ℚ K = 3 := by
  rw [(simplestCubicPB hgen).finrank, simplestCubicPB, PowerBasis.ofAdjoinEqTop'_dim,
    minpoly_rat_eq_of_simplestCubicPoly hroot,
    (simplestCubicPoly_monic t).natDegree_map (algebraMap ℤ ℚ), simplestCubicPoly_natDegree]

private theorem aeval_conj_minpoly (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    aeval (-(1 + (θ : K)) / (θ : K)) (minpoly ℚ (simplestCubicPB hgen).gen) = 0 := by
  rw [simplestCubicPB, PowerBasis.ofAdjoinEqTop'_gen, minpoly_rat_eq_of_simplestCubicPoly hroot,
    Polynomial.aeval_map_algebraMap, simplestCubicPoly_aeval_eq_zero_iff]
  have hne := (simplestCubicPoly_aeval_inv hroot).1
  rw [simplestCubicPoly_aeval_eq_zero_iff] at hroot; field_simp; linear_combination hroot

/-- The cyclic cubic Galois automorphism `σ₂ : K ≃ₐ[ℚ] K` sending `θ ↦ -(1 + θ) / θ`. -/
noncomputable def simplestCubicAut (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : K ≃ₐ[ℚ] K :=
  let f := (simplestCubicPB hgen).lift (-(1 + (θ : K)) / (θ : K)) (aeval_conj_minpoly hroot hgen)
  AlgEquiv.ofBijective f
    ⟨f.toRingHom.injective,
      (LinearMap.injective_iff_surjective (f := f.toLinearMap)).mp f.toRingHom.injective⟩

theorem simplestCubicAut_apply_gen (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    simplestCubicAut hroot hgen (θ : K) = -(1 + (θ : K)) / (θ : K) := by
  have := (simplestCubicPB hgen).lift_gen (-(1 + (θ : K)) / (θ : K))
    (aeval_conj_minpoly hroot hgen)
  simpa [simplestCubicAut, simplestCubicPB, PowerBasis.ofAdjoinEqTop'_gen] using this

theorem simplestCubicAut_apply_gen_poly (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    simplestCubicAut hroot hgen (θ : K) = -(θ : K) ^ 2 + (t : K) * (θ : K) + ((t : K) + 2) := by
  rw [simplestCubicAut_apply_gen]; have hne := (simplestCubicPoly_aeval_inv hroot).1
  rw [simplestCubicPoly_aeval_eq_zero_iff] at hroot; field_simp; linear_combination hroot

theorem simplestCubicAut_sq_apply_gen (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    (simplestCubicAut hroot hgen ^ 2) (θ : K) = -1 / (1 + (θ : K)) := by
  change simplestCubicAut hroot hgen (simplestCubicAut hroot hgen (θ : K)) = _
  have hne0 := (simplestCubicPoly_aeval_inv hroot).1
  have hne1 : 1 + (θ : K) ≠ 0 :=
    RingOfIntegers.coe_ne_zero_iff.mpr (isUnit_one_add_of_simplestCubicPoly hroot).ne_zero
  rw [simplestCubicAut_apply_gen, map_div₀, map_neg, map_add, map_one, simplestCubicAut_apply_gen]
  field_simp; ring

theorem simplestCubicAut_sq_apply_gen_poly (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    (simplestCubicAut hroot hgen ^ 2) (θ : K) = (θ : K) ^ 2 - ((t : K) + 1) * (θ : K) - 2 := by
  rw [simplestCubicAut_sq_apply_gen]
  have hne1 : 1 + (θ : K) ≠ 0 :=
    RingOfIntegers.coe_ne_zero_iff.mpr (isUnit_one_add_of_simplestCubicPoly hroot).ne_zero
  rw [simplestCubicPoly_aeval_eq_zero_iff] at hroot; field_simp; linear_combination -hroot

@[simp]
theorem simplestCubicAut_pow_three (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : simplestCubicAut hroot hgen ^ 3 = 1 := by
  have h : (simplestCubicAut hroot hgen ^ 3 : K ≃ₐ[ℚ] K).toAlgHom = AlgHom.id ℚ K := by
    apply (simplestCubicPB hgen).algHom_ext
    have hpb : (simplestCubicPB hgen).gen = (θ : K) := PowerBasis.ofAdjoinEqTop'_gen _ _
    rw [hpb, AlgHom.id_apply, AlgEquiv.coe_toAlgHom, pow_succ', AlgEquiv.mul_apply]
    have hne0 := (simplestCubicPoly_aeval_inv hroot).1
    have hne1 : 1 + (θ : K) ≠ 0 :=
      RingOfIntegers.coe_ne_zero_iff.mpr (isUnit_one_add_of_simplestCubicPoly hroot).ne_zero
    rw [simplestCubicAut_sq_apply_gen, map_div₀, map_neg, map_add, map_one,
      simplestCubicAut_apply_gen]; field_simp; ring
  exact AlgEquiv.ext fun x ↦ AlgHom.congr_fun h x

/-- The conjugate algebraic integer `simplestCubicConjGen t θ` coerces to
`simplestCubicAut hroot hgen (θ : K)` in `K`. -/
theorem coe_simplestCubicConjGen (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    ((simplestCubicConjGen t θ : 𝓞 K) : K) = simplestCubicAut hroot hgen (θ : K) := by
  rw [simplestCubicConjGen_def, simplestCubicAut_apply_gen_poly]
  simp only [map_add, map_neg, map_pow, map_mul, map_intCast, ← RingOfIntegers.coe_eq_algebraMap]
  push_cast; ring

/-- The three Galois conjugates `θ`, `σ₂(θ)`, `σ₂²(θ)` sum to `t` and have product `1`. -/
theorem simplestCubicAut_sum_and_prod_gen (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    (θ : K) + simplestCubicAut hroot hgen (θ : K) +
        (simplestCubicAut hroot hgen ^ 2) (θ : K) = (t : K) ∧
      (θ : K) * simplestCubicAut hroot hgen (θ : K) *
        (simplestCubicAut hroot hgen ^ 2) (θ : K) = 1 := by
  have hne0 := (simplestCubicPoly_aeval_inv hroot).1
  have hne1 : 1 + (θ : K) ≠ 0 :=
    RingOfIntegers.coe_ne_zero_iff.mpr (isUnit_one_add_of_simplestCubicPoly hroot).ne_zero
  exact ⟨by rw [simplestCubicAut_apply_gen_poly, simplestCubicAut_sq_apply_gen_poly]; ring,
    by rw [simplestCubicAut_apply_gen, simplestCubicAut_sq_apply_gen]; field_simp⟩

/-- The three Galois conjugates `θ`, `σ₂(θ)`, `σ₂²(θ)` are pairwise distinct in `K`. -/
theorem simplestCubicAut_gen_pairwise_ne (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    (θ : K) ≠ simplestCubicAut hroot hgen (θ : K) ∧
      simplestCubicAut hroot hgen (θ : K) ≠ (simplestCubicAut hroot hgen ^ 2) (θ : K) ∧
      (θ : K) ≠ (simplestCubicAut hroot hgen ^ 2) (θ : K) := by
  set σ := simplestCubicAut hroot hgen
  have h01 : (θ : K) ≠ σ (θ : K) := fun heq ↦ by
    have hne0 := (simplestCubicPoly_aeval_inv hroot).1; rw [simplestCubicAut_apply_gen] at heq
    have hsq : (θ : K) ^ 2 + (θ : K) + 1 = 0 := by linear_combination (eq_div_iff hne0).mp heq
    have hdeg := (simplestCubicPB hgen).dim_le_natDegree_of_root (p := (X ^ 2 + X + 1 : ℚ[X]))
      (fun h0 ↦ by have h1 := congrArg (eval 0) h0; norm_num at h1)
      (by rw [simplestCubicPB, PowerBasis.ofAdjoinEqTop'_gen]; simpa using hsq)
    have hdim : (simplestCubicPB hgen).dim = 3 := by
      rw [← (simplestCubicPB hgen).finrank, finrank_eq_three_of_simplestCubic hroot hgen]
    have hnd : (X ^ 2 + X + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
    omega
  refine ⟨h01, fun heq ↦ h01 (σ.injective heq), fun heq ↦ ?_⟩
  have h1 := congrArg σ heq
  have hcube : σ ((σ ^ 2) (θ : K)) = (θ : K) := by
    rw [← AlgEquiv.mul_apply, ← pow_succ', simplestCubicAut_pow_three]; rfl
  rw [hcube] at h1; exact h01 h1.symm

/-- Every simplest cubic field $K = \mathbb{Q}(\theta)$ is automatically totally real. -/
theorem isTotallyReal_of_simplestCubic (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : IsTotallyReal K := by
  classical
  have hfin := finrank_eq_three_of_simplestCubic hroot hgen
  obtain ⟨⟨w₀, hw₀⟩⟩ : Nonempty {w : InfinitePlace K // w.IsReal} :=
    Fintype.card_pos_iff.mp (nrRealPlaces_pos_of_odd_finrank (by rw [hfin]; decide))
  let φ₀ : K →+* ℂ := w₀.embedding; let aut := simplestCubicAut hroot hgen
  have hreal0 : ComplexEmbedding.IsReal φ₀ := InfinitePlace.isReal_iff.mp hw₀
  obtain ⟨hne01, hne12, hne02⟩ := simplestCubicAut_gen_pairwise_ne hroot hgen
  have hφ01 : φ₀ ≠ φ₀.comp aut.toRingHom := fun h ↦
    hne01 (φ₀.injective (RingHom.congr_fun h (θ : K)))
  have hφ12 : φ₀.comp aut.toRingHom ≠ φ₀.comp (aut ^ 2).toRingHom := fun h ↦
    hne12 (φ₀.injective (RingHom.congr_fun h (θ : K)))
  have hφ02 : φ₀ ≠ φ₀.comp (aut ^ 2).toRingHom := fun h ↦
    hne02 (φ₀.injective (RingHom.congr_fun h (θ : K)))
  let s : Finset {φ : K →+* ℂ // ComplexEmbedding.IsReal φ} :=
    {⟨φ₀, hreal0⟩, ⟨φ₀.comp aut.toRingHom, hreal0.comp aut.toRingHom⟩,
      ⟨φ₀.comp (aut ^ 2).toRingHom, hreal0.comp (aut ^ 2).toRingHom⟩}
  have hs_card : s.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · rw [Finset.mem_singleton, Subtype.ext_iff]; exact hφ12
    · rw [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Subtype.ext_iff, not_or]
      exact ⟨hφ01, hφ02⟩
  have hle : 3 ≤ nrRealPlaces K := by
    rw [← card_real_embeddings, ← hs_card]; exact Finset.card_le_univ s
  have hrank := card_add_two_mul_card_eq_rank K
  exact nrComplexPlaces_eq_zero_iff.mp (by omega)

/-- If `Algebra.adjoin ℤ {θ} = ⊤`, then `Algebra.adjoin ℚ {(θ : K)} = ⊤`. -/
theorem adjoin_rat_eq_top_of_adjoin_int_eq_top (hint : Algebra.adjoin ℤ {θ} = ⊤) :
    Algebra.adjoin ℚ {(θ : K)} = ⊤ := by
  have heq : (IntermediateField.adjoin ℚ {(θ : K)}).toSubalgebra = Algebra.adjoin ℚ {(θ : K)} :=
    IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun x _ ↦
      (Algebra.IsIntegral.isIntegral (R := ℚ) x).isAlgebraic
  rw [← heq, eq_top_iff]; intro y _
  have : IsFractionRing (𝓞 K) K :=
    IsIntegralClosure.isFractionRing_of_finite_extension ℤ ℚ K (𝓞 K)
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) y
  have hmem : ∀ z : 𝓞 K, (z : K) ∈ IntermediateField.adjoin ℚ {(θ : K)} := fun z ↦ by
    change (z : K) ∈ (IntermediateField.adjoin ℚ {(θ : K)}).toSubalgebra; rw [heq]
    exact Algebra.adjoin_induction
      (fun x hx ↦ Set.mem_singleton_iff.mp hx ▸ Algebra.self_mem_adjoin_singleton ℚ (θ : K))
      (fun _ ↦ by simp) (fun _ _ _ _ ha hb ↦ Subalgebra.add_mem _ ha hb)
      (fun _ _ _ _ ha hb ↦ Subalgebra.mul_mem _ ha hb) (hint ▸ Algebra.mem_top : z ∈ _)
  simpa only [← RingOfIntegers.coe_eq_algebraMap, IntermediateField.mem_toSubalgebra] using
    div_mem (hmem a) (hmem b)

/-- Given any real embedding `σ₀ : K →+* ℝ`, the three real embeddings of a simplest cubic field
are `σ₀`, `σ₀ ∘ σ₂`, and `σ₀ ∘ σ₂²`. -/
theorem realEmbeddings_eq_orbit_of_simplestCubic (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (σ₀ : K →+* ℝ) :
    let aut := simplestCubicAut hroot hgen
    let σ₁ : K →+* ℝ := σ₀.comp aut.toRingHom
    let σ₂ : K →+* ℝ := σ₀.comp (aut ^ 2).toRingHom
    σ₀ ≠ σ₁ ∧ σ₁ ≠ σ₂ ∧ σ₀ ≠ σ₂ ∧ ∀ σ : K →+* ℝ, σ = σ₀ ∨ σ = σ₁ ∨ σ = σ₂ := by
  classical
  have : IsTotallyReal K := isTotallyReal_of_simplestCubic hroot hgen
  let aut := simplestCubicAut hroot hgen
  let σ₁ := σ₀.comp aut.toRingHom; let σ₂ := σ₀.comp (aut ^ 2).toRingHom
  obtain ⟨hne01, hne12, hne02⟩ := simplestCubicAut_gen_pairwise_ne hroot hgen
  have h01 : σ₀ ≠ σ₁ := fun h ↦ hne01 (σ₀.injective (RingHom.congr_fun h (θ : K)))
  have h12 : σ₁ ≠ σ₂ := fun h ↦ hne12 (σ₀.injective (RingHom.congr_fun h (θ : K)))
  have h02 : σ₀ ≠ σ₂ := fun h ↦ hne02 (σ₀.injective (RingHom.congr_fun h (θ : K)))
  refine ⟨h01, h12, h02, fun σ ↦ ?_⟩
  let s : Finset (K →+* ℝ) := {σ₀, σ₁, σ₂}
  have hs_card : s.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h12]
    · simp [h01, h02]
  have huniv_card : (Finset.univ : Finset (K →+* ℝ)).card = 3 := by
    rw [Finset.card_univ, card_ringHom_real, finrank_eq_three_of_simplestCubic hroot hgen]
  have hmem : σ ∈ s :=
    (Finset.eq_univ_of_card s (hs_card.trans huniv_card.symm)).symm ▸ Finset.mem_univ σ
  simpa only [s, Finset.mem_insert, Finset.mem_singleton] using hmem

private theorem realEmbeddings_univ_orbit [DecidableEq (K →+* ℝ)]
    (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (σ₀ : K →+* ℝ) :
    let aut := simplestCubicAut hroot hgen
    let σ₁ : K →+* ℝ := σ₀.comp aut.toRingHom
    let σ₂ : K →+* ℝ := σ₀.comp (aut ^ 2).toRingHom
    (Finset.univ : Finset (K →+* ℝ)) = {σ₀, σ₁, σ₂} ∧
      σ₀ ∉ ({σ₁, σ₂} : Finset (K →+* ℝ)) ∧ σ₁ ≠ σ₂ := by
  have horb := realEmbeddings_eq_orbit_of_simplestCubic hroot hgen σ₀; dsimp only at horb
  rcases horb with ⟨h01, h12, h02, hcov⟩
  exact ⟨by ext σ; simpa only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_iff] using hcov σ,
    by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h01, h02⟩, h12⟩

/-- In a simplest cubic field, `Algebra.trace ℚ K x` equals the Galois orbit sum
`x + σ₂(x) + σ₂²(x)`. -/
theorem trace_eq_galois_sum_of_simplestCubic (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (x : K) :
    ((Algebra.trace ℚ K x : ℚ) : K) =
      x + simplestCubicAut hroot hgen x + (simplestCubicAut hroot hgen ^ 2) x := by
  classical
  have : IsTotallyReal K := isTotallyReal_of_simplestCubic hroot hgen
  obtain ⟨σ₀⟩ := IsTotallyReal.nonempty_ringHom_real (K := K)
  have horb := realEmbeddings_univ_orbit hroot hgen σ₀; dsimp only at horb
  rcases horb with ⟨huniv, hnotMem, h12⟩
  have htr := unaryTrace_eq_sum_real x 1
  rw [unaryTrace_one_right, huniv, Finset.sum_insert hnotMem, Finset.sum_pair h12] at htr
  apply σ₀.injective; simp only [map_ratCast, map_add]
  have htr' : ((Algebra.trace ℚ K x : ℚ) : ℝ) =
      σ₀ x + (σ₀ (simplestCubicAut hroot hgen x) + σ₀ ((simplestCubicAut hroot hgen ^ 2) x)) := by
    simpa using htr
  linarith

/-- Linear trace identity `Tr(a₀ + a₁ θ + a₂ σ₂(θ)) = 3 a₀ + t a₁ + t a₂`. -/
theorem trace_linear_comb_of_simplestCubic (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (a₀ a₁ a₂ : ℚ) :
    Algebra.trace ℚ K
        ((a₀ : K) + (a₁ : K) * (θ : K) + (a₂ : K) * simplestCubicAut hroot hgen (θ : K)) =
      3 * a₀ + (t : ℚ) * a₁ + (t : ℚ) * a₂ := by
  apply Rat.cast_injective (α := K); rw [trace_eq_galois_sum_of_simplestCubic hroot hgen]
  set σ := simplestCubicAut hroot hgen
  have hσ3 : (σ ^ 2) (σ (θ : K)) = (θ : K) := by
    rw [← AlgEquiv.mul_apply, ← pow_succ, simplestCubicAut_pow_three]; rfl
  have hσ2 : σ (σ (θ : K)) = (σ ^ 2) (θ : K) := rfl
  simp only [map_add, map_mul, map_ratCast, hσ2, hσ3]; push_cast
  linear_combination ((a₁ : K) + (a₂ : K)) * (simplestCubicAut_sum_and_prod_gen hroot hgen).1

/-- Explicit traces of `1`, `θ`, `σ₂(θ)`, `θ²`, `θ σ₂(θ)`, and `σ₂(θ)²`. -/
theorem trace_basis_products_of_simplestCubic (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    let σ := simplestCubicAut hroot hgen
    Algebra.trace ℚ K (1 : K) = 3 ∧ Algebra.trace ℚ K (θ : K) = t ∧
      Algebra.trace ℚ K (σ (θ : K)) = t ∧
      Algebra.trace ℚ K ((θ : K) ^ 2) = (t : ℚ) ^ 2 + 2 * t + 6 ∧
      Algebra.trace ℚ K ((θ : K) * σ (θ : K)) = -((t : ℚ) + 3) ∧
      Algebra.trace ℚ K (σ (θ : K) ^ 2) = (t : ℚ) ^ 2 + 2 * t + 6 := by
  intro σ
  have hθ2 : (θ : K) ^ 2 = (((t + 2 : ℤ) : ℚ) : K) + ((t : ℚ) : K) * (θ : K) +
      ((-1 : ℚ) : K) * σ (θ : K) := by
    dsimp only [σ]; rw [simplestCubicAut_apply_gen_poly hroot hgen]; push_cast; ring
  have hθσ : (θ : K) * σ (θ : K) = ((-1 : ℚ) : K) + ((-1 : ℚ) : K) * (θ : K) +
      (0 : ℚ) * σ (θ : K) := by
    have hne0 := (simplestCubicPoly_aeval_inv hroot).1
    dsimp only [σ]; rw [simplestCubicAut_apply_gen hroot hgen]; push_cast; field_simp; ring
  refine ⟨by simpa using trace_linear_comb_of_simplestCubic hroot hgen 1 0 0,
    by simpa using trace_linear_comb_of_simplestCubic hroot hgen 0 1 0,
    by simpa [σ] using trace_linear_comb_of_simplestCubic hroot hgen 0 0 1,
    by rw [hθ2, trace_linear_comb_of_simplestCubic hroot hgen]; push_cast; ring,
    by rw [hθσ, trace_linear_comb_of_simplestCubic hroot hgen]; ring,
    by rw [← map_pow, Algebra.trace_eq_of_algEquiv, hθ2,
        trace_linear_comb_of_simplestCubic hroot hgen]; push_cast; ring⟩

end SimplestCubicGalois

section SimplestCubicReductionAndUnits

variable {K : Type*} [Field K] [NumberField K] {t : ℤ} {θ : 𝓞 K}

/-- Coordinate linear combination `a₀ + a₁ θ + a₂ σ₂(θ)` in the cyclic basis `1, θ, σ₂(θ)`. -/
noncomputable def simplestCubicCoord (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (a₀ a₁ a₂ : ℚ) : K :=
  (a₀ : K) + (a₁ : K) * (θ : K) + (a₂ : K) * simplestCubicAut hroot hgen (θ : K)

/-- Definitional unfolding lemma for `simplestCubicCoord`. -/
theorem simplestCubicCoord_def (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (a₀ a₁ a₂ : ℚ) :
    simplestCubicCoord hroot hgen a₀ a₁ a₂ =
      (a₀ : K) + (a₁ : K) * (θ : K) + (a₂ : K) * simplestCubicAut hroot hgen (θ : K) := (rfl)

private theorem poly_eq_quad_of_natDegree_lt_three {R : Type*} [CommRing R] {f : R[X]}
    (hf : f.natDegree < 3) : f = C (f.coeff 0) + C (f.coeff 1) * X + C (f.coeff 2) * X ^ 2 := by
  ext n; rcases n with _ | _ | _ | n
  · simp [coeff_C]
  · simp [coeff_C]
  · simp [coeff_X_pow]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp

/-- Every element of `K` has coordinates `(a₀, a₁, a₂) ∈ ℚ³` in `1, θ, σ₂(θ)`. -/
theorem exists_simplestCubicCoord (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (a : K) :
    ∃ a₀ a₁ a₂ : ℚ, a = simplestCubicCoord hroot hgen a₀ a₁ a₂ := by
  have hdim : (simplestCubicPB hgen).dim = 3 := by
    rw [← (simplestCubicPB hgen).finrank, finrank_eq_three_of_simplestCubic hroot hgen]
  obtain ⟨f, hfdeg, hfa⟩ := (simplestCubicPB hgen).exists_eq_aeval a
  rw [simplestCubicPB, PowerBasis.ofAdjoinEqTop'_gen] at hfa
  have hf_eq := poly_eq_quad_of_natDegree_lt_three (hdim ▸ hfdeg)
  refine ⟨f.coeff 0 + ((t : ℚ) + 2) * f.coeff 2, f.coeff 1 + (t : ℚ) * f.coeff 2, -f.coeff 2, ?_⟩
  rw [hfa, simplestCubicCoord_def, simplestCubicAut_apply_gen_poly hroot hgen]
  conv_lhs => rw [hf_eq]
  simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, eq_ratCast]; push_cast; ring

/-- Every element of `Algebra.adjoin ℤ {θ}` has integer coordinates `(x₀, x₁, x₂) ∈ ℤ³` in
`1, θ, σ₂(θ)`. -/
theorem exists_int_simplestCubicCoord_of_mem_adjoin
    (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) {x : 𝓞 K} (hx : x ∈ Algebra.adjoin ℤ {θ}) :
    ∃ x₀ x₁ x₂ : ℤ, (x : K) = simplestCubicCoord hroot hgen x₀ x₁ x₂ := by
  have hmem : x ∈ Submodule.span ℤ (Set.range fun i : Fin 3 ↦ θ ^ (i : ℕ)) := by
    have hnd : (minpoly ℤ θ).natDegree = 3 := by
      rw [minpoly_int_eq_of_simplestCubicPoly hroot, simplestCubicPoly_natDegree]
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx; rcases hx with ⟨p, rfl⟩
    exact hnd ▸ IsIntegral.mem_span_pow (Algebra.IsIntegral.isIntegral (R := ℤ) θ) ⟨p, rfl⟩
  obtain ⟨f, hfdeg, hfx⟩ := (PowerBasis.mem_span_pow (by decide)).mp hmem
  have hf_eq := poly_eq_quad_of_natDegree_lt_three hfdeg
  refine ⟨f.coeff 0 + (t + 2) * f.coeff 2, f.coeff 1 + t * f.coeff 2, -f.coeff 2, ?_⟩
  have hfx' : (x : K) =
      (f.coeff 0 : K) + (f.coeff 1 : K) * (θ : K) + (f.coeff 2 : K) * (θ : K) ^ 2 := by
    rw [hfx]; conv_lhs => rw [hf_eq]
    simp only [map_add, map_mul, map_pow, aeval_X, eq_intCast,
      RingOfIntegers.coe_eq_algebraMap, map_intCast]
  rw [hfx', simplestCubicCoord_def, simplestCubicAut_apply_gen_poly hroot hgen]; push_cast; ring

/-- Multiplication law in the cyclic basis `1, θ, σ₂(θ)`. -/
theorem simplestCubicCoord_mul (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (a₀ a₁ a₂ b₀ b₁ b₂ : ℚ) :
    simplestCubicCoord hroot hgen a₀ a₁ a₂ * simplestCubicCoord hroot hgen b₀ b₁ b₂ =
      simplestCubicCoord hroot hgen
        (a₀ * b₀ + ((t : ℚ) + 2) * a₁ * b₁ - a₁ * b₂ - a₂ * b₁ + 2 * a₂ * b₂)
        (a₀ * b₁ + a₁ * b₀ + (t : ℚ) * a₁ * b₁ - a₁ * b₂ - a₂ * b₁ + a₂ * b₂)
        (a₀ * b₂ - a₁ * b₁ + a₂ * b₀ + ((t : ℚ) + 1) * a₂ * b₂) := by
  simp only [simplestCubicCoord_def, simplestCubicAut_apply_gen_poly hroot hgen]
  rw [simplestCubicPoly_aeval_eq_zero_iff] at hroot; push_cast
  linear_combination (-(a₁ : K) * (b₂ : K) - (a₂ : K) * (b₁ : K) -
    (a₂ : K) * (b₂ : K) * (t : K) + (a₂ : K) * (b₂ : K) * (θ : K)) * hroot

@[simp] theorem trace_simplestCubicCoord (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (a₀ a₁ a₂ : ℚ) :
    Algebra.trace ℚ K (simplestCubicCoord hroot hgen a₀ a₁ a₂) =
      3 * a₀ + (t : ℚ) * a₁ + (t : ℚ) * a₂ :=
  trace_linear_comb_of_simplestCubic hroot hgen a₀ a₁ a₂

/-- Extreme ray `r₁ = 3 + θ + (t + 2) σ₂(θ)` of the simplest cubic reduction cone. -/
noncomputable def rayR1 (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : K := simplestCubicCoord hroot hgen 3 1 (t + 2)

/-- Extreme ray `r₂ = t² + 2t + 3 - (t + 2) θ - (t + 1) σ₂(θ)`. -/
noncomputable def rayR2 (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : K :=
  simplestCubicCoord hroot hgen ((t : ℚ) ^ 2 + 2 * t + 3) (-(t + 2)) (-(t + 1))

/-- Extreme ray `r₃ = t + 3 + (t + 1) θ - σ₂(θ)`. -/
noncomputable def rayR3 (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : K :=
  simplestCubicCoord hroot hgen (t + 3) (t + 1) (-1)

/-- Extreme ray `s₁ = t² + t + 6 - t θ + 3 σ₂(θ)`. -/
noncomputable def rayS1 (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : K :=
  simplestCubicCoord hroot hgen ((t : ℚ) ^ 2 + t + 6) (-t) 3

/-- Extreme ray `s₂ = t² + 4t + 6 - 3 θ - (t + 3) σ₂(θ)`. -/
noncomputable def rayS2 (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : K :=
  simplestCubicCoord hroot hgen ((t : ℚ) ^ 2 + 4 * t + 6) (-3) (-(t + 3))

/-- Extreme ray `s₃ = t + 6 + (t + 3) θ + t σ₂(θ)`. -/
noncomputable def rayS3 (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : K :=
  simplestCubicCoord hroot hgen (t + 6) (t + 3) t

/-- Galois action and squared-unit orbit identities on the six rays `r₁, r₂, r₃, s₁, s₂, s₃`. -/
theorem rays_galois_and_unit_orbits (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    let σ := simplestCubicAut hroot hgen
    σ (rayR1 hroot hgen) = rayR2 hroot hgen ∧ σ (rayR2 hroot hgen) = rayR3 hroot hgen ∧
      σ (rayR3 hroot hgen) = rayR1 hroot hgen ∧ σ (rayS1 hroot hgen) = rayS2 hroot hgen ∧
      σ (rayS2 hroot hgen) = rayS3 hroot hgen ∧ σ (rayS3 hroot hgen) = rayS1 hroot hgen ∧
      rayR2 hroot hgen = rayR1 hroot hgen * (σ (θ : K))⁻¹ ^ 2 ∧
      rayR3 hroot hgen = rayR1 hroot hgen * (θ : K) ^ 2 ∧
      rayS2 hroot hgen = rayS1 hroot hgen * (θ : K) ^ 2 ∧
      rayS3 hroot hgen = rayS1 hroot hgen * (θ : K) ^ 2 * σ (θ : K) ^ 2 := by
  intro σ
  have hθ2 : (θ : K) ^ 2 = simplestCubicCoord hroot hgen ((t : ℚ) + 2) t (-1) := by
    rw [simplestCubicCoord_def, simplestCubicAut_apply_gen_poly hroot hgen]; push_cast; ring
  have hσ1 : σ (θ : K) = simplestCubicCoord hroot hgen 0 0 1 := by simp [simplestCubicCoord_def, σ]
  have hσ2 : σ (θ : K) ^ 2 = simplestCubicCoord hroot hgen 2 1 ((t : ℚ) + 1) := by
    rw [sq, hσ1, simplestCubicCoord_mul]; congr 1 <;> ring
  have hσinv : (σ (θ : K))⁻¹ = simplestCubicCoord hroot hgen (-((t : ℚ) + 1)) 1 1 := by
    have hne : σ (θ : K) ≠ 0 := (map_ne_zero σ).mpr (simplestCubicPoly_aeval_inv hroot).1
    refine mul_left_cancel₀ hne ?_; rw [mul_inv_cancel₀ hne, hσ1, simplestCubicCoord_mul]
    rw [show simplestCubicCoord hroot hgen _ _ _ = simplestCubicCoord hroot hgen 1 0 0 by
      congr 1 <;> ring, simplestCubicCoord_def]; simp
  have hσinv2 : (σ (θ : K))⁻¹ ^ 2 = simplestCubicCoord hroot hgen ((t : ℚ) ^ 2 + 3 * t + 3)
      (-((t : ℚ) + 3)) (-((t : ℚ) + 2)) := by
    rw [sq, hσinv, simplestCubicCoord_mul]; congr 1 <;> ring
  have hσ_c : ∀ a₀ a₁ a₂ : ℚ, σ (simplestCubicCoord hroot hgen a₀ a₁ a₂) =
      simplestCubicCoord hroot hgen (a₀ + (t : ℚ) * a₂) (-a₂) (a₁ - a₂) := fun a₀ a₁ a₂ ↦ by
    have h2 : σ (simplestCubicAut hroot hgen (θ : K)) =
        (t : K) - (θ : K) - simplestCubicAut hroot hgen (θ : K) := by
      change (simplestCubicAut hroot hgen ^ 2) (θ : K) = _
      linear_combination (simplestCubicAut_sum_and_prod_gen hroot hgen).1
    simp only [simplestCubicCoord_def, map_add, map_mul, map_ratCast, h2]; dsimp only [σ]
    push_cast; ring
  refine ⟨by rw [rayR1, rayR2, hσ_c]; congr 1 <;> ring,
    by rw [rayR2, rayR3, hσ_c]; congr 1 <;> ring, by rw [rayR3, rayR1, hσ_c]; congr 1 <;> ring,
    by rw [rayS1, rayS2, hσ_c]; congr 1 <;> ring, by rw [rayS2, rayS3, hσ_c]; congr 1 <;> ring,
    by rw [rayS3, rayS1, hσ_c]; congr 1 <;> ring,
    by rw [rayR2, rayR1, hσinv2, simplestCubicCoord_mul]; congr 1 <;> ring,
    by rw [rayR3, rayR1, hθ2, simplestCubicCoord_mul]; congr 1 <;> ring,
    by rw [rayS2, rayS1, hθ2, simplestCubicCoord_mul]; congr 1 <;> ring, ?_⟩
  rw [rayS3, rayS1, hθ2, hσ2, simplestCubicCoord_mul, simplestCubicCoord_mul]; congr 1 <;> ring

/-- All six extreme rays `r₁, r₂, r₃, s₁, s₂, s₃` are totally positive in `K` for every `t : ℤ`. -/
theorem rays_isTotallyPositive (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    IsTotallyPositive (rayR1 hroot hgen) ∧ IsTotallyPositive (rayR2 hroot hgen) ∧
      IsTotallyPositive (rayR3 hroot hgen) ∧ IsTotallyPositive (rayS1 hroot hgen) ∧
      IsTotallyPositive (rayS2 hroot hgen) ∧ IsTotallyPositive (rayS3 hroot hgen) := by
  have hr3 : IsTotallyPositive (rayR3 hroot hgen) := by
    rw [show rayR3 hroot hgen = ((θ : K) + (1 / 2 : ℚ)) ^ 2 + (3 / 4 : ℚ) by
        rw [rayR3, simplestCubicCoord_def, simplestCubicAut_apply_gen_poly hroot hgen]
        push_cast; ring, isTotallyPositive_iff_forall_ringHom_real]
    intro τ
    have hsq : 0 ≤ τ (((θ : K) + (1 / 2 : ℚ)) ^ 2) := by rw [map_pow]; exact sq_nonneg _
    have h34 : (0 : ℝ) < τ ((3 / 4 : ℚ) : K) := by rw [map_ratCast]; norm_num
    rw [map_add]; linarith
  have horb := rays_galois_and_unit_orbits hroot hgen; dsimp only at horb
  rcases horb with ⟨hr12, _, hr31, hs12, hs23, _, _, _, _, _⟩
  let σ := simplestCubicAut hroot hgen
  have hr1 := hr31 ▸ hr3.map σ.toRingHom; have hr2 := hr12 ▸ hr1.map σ.toRingHom
  have hs1 : IsTotallyPositive (rayS1 hroot hgen) :=
    (show rayS1 hroot hgen = rayR1 hroot hgen * rayR2 hroot hgen by
      rw [rayS1, rayR1, rayR2, simplestCubicCoord_mul]; congr 1 <;> ring) ▸ hr1.mul hr2
  have hs2 := hs12 ▸ hs1.map σ.toRingHom
  exact ⟨hr1, hr2, hr3, hs1, hs2, hs23 ▸ hs2.map σ.toRingHom⟩

/-- Sum-of-squares identity for `unaryTrace (rayR1 hroot hgen)` (`main.tex:494`). -/
theorem unaryTrace_rayR1_eq_sos (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (x₀ x₁ x₂ : ℚ) :
    unaryTrace (rayR1 hroot hgen) (simplestCubicCoord hroot hgen x₀ x₁ x₂) =
      ((t : ℚ) ^ 2 + 3 * t + 9) * ((x₀ + ((t : ℚ) + 1) * x₂) ^ 2 + (x₁ - x₂) ^ 2 + x₂ ^ 2) := by
  rw [unaryTrace_def, rayR1, sq (simplestCubicCoord hroot hgen x₀ x₁ x₂),
    simplestCubicCoord_mul, simplestCubicCoord_mul, trace_simplestCubicCoord]; ring

/-- Sum-of-squares identity for `unaryTrace (rayS1 hroot hgen)` (`main.tex:500-501`). -/
theorem unaryTrace_rayS1_eq_sos (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (x₀ x₁ x₂ : ℚ) :
    unaryTrace (rayS1 hroot hgen) (simplestCubicCoord hroot hgen x₀ x₁ x₂) =
      ((t : ℚ) ^ 2 + 3 * t + 9) * ((x₀ - x₁ + x₂) ^ 2 + (x₀ + ((t : ℚ) + 1) * x₂) ^ 2 +
        x₁ ^ 2 + ((t : ℚ) + 3) * x₂ ^ 2) := by
  rw [unaryTrace_def, rayS1, sq (simplestCubicCoord hroot hgen x₀ x₁ x₂),
    simplestCubicCoord_mul, simplestCubicCoord_mul, trace_simplestCubicCoord]; ring

/-- Exact traces of the six rays: `Tr(r_i) = t² + 3t + 9` and `Tr(s_i) = 2(t² + 3t + 9)`. -/
theorem trace_rays_of_simplestCubic (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    let D : ℚ := (t : ℚ) ^ 2 + 3 * t + 9
    Algebra.trace ℚ K (rayR1 hroot hgen) = D ∧ Algebra.trace ℚ K (rayR2 hroot hgen) = D ∧
      Algebra.trace ℚ K (rayR3 hroot hgen) = D ∧ Algebra.trace ℚ K (rayS1 hroot hgen) = 2 * D ∧
      Algebra.trace ℚ K (rayS2 hroot hgen) = 2 * D ∧
      Algebra.trace ℚ K (rayS3 hroot hgen) = 2 * D :=
  ⟨by rw [rayR1, trace_simplestCubicCoord]; ring, by rw [rayR2, trace_simplestCubicCoord]; ring,
    by rw [rayR3, trace_simplestCubicCoord]; ring, by rw [rayS1, trace_simplestCubicCoord]; ring,
    by rw [rayS2, trace_simplestCubicCoord]; ring, by rw [rayS3, trace_simplestCubicCoord]; ring⟩

private theorem mapRingEquiv_mem_adjoin (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) {y : 𝓞 K} (hy : y ∈ Algebra.adjoin ℤ {θ}) :
    RingOfIntegers.mapRingEquiv (simplestCubicAut hroot hgen).toRingEquiv y ∈
      Algebra.adjoin ℤ {θ} := by
  refine Algebra.adjoin_induction ?_ (fun _ ↦ by simp [map_intCast])
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Subalgebra.add_mem _ ha hb)
    (fun _ _ _ _ ha hb ↦ by rw [map_mul]; exact Subalgebra.mul_mem _ ha hb) hy
  intro w hw; rw [Set.mem_singleton_iff.mp hw]
  have hoe_θ : RingOfIntegers.mapRingEquiv (simplestCubicAut hroot hgen).toRingEquiv θ =
      simplestCubicConjGen t θ :=
    RingOfIntegers.coe_injective (coe_simplestCubicConjGen hroot hgen).symm
  rw [hoe_θ, simplestCubicConjGen_def]
  have hθm : θ ∈ Algebra.adjoin ℤ {θ} := Algebra.self_mem_adjoin_singleton ℤ θ
  exact Subalgebra.add_mem _ (Subalgebra.add_mem _ (Subalgebra.neg_mem _ (Subalgebra.pow_mem _
    hθm 2)) (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ t) hθm))
    (Subalgebra.algebraMap_mem _ (t + 2))

private theorem unit_inv_mem_adjoin_of_mem_adjoin (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) {v : (𝓞 K)ˣ} (hv : (v : 𝓞 K) ∈ Algebra.adjoin ℤ {θ}) :
    ((v⁻¹ : (𝓞 K)ˣ) : 𝓞 K) ∈ Algebra.adjoin ℤ {θ} := by
  classical
  have : IsTotallyReal K := isTotallyReal_of_simplestCubic hroot hgen
  let σ := simplestCubicAut hroot hgen; let oe := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  have hprod : (v : 𝓞 K) * oe (v : 𝓞 K) * oe (oe (v : 𝓞 K)) =
      ((Algebra.norm ℤ (v : 𝓞 K) : ℤ) : 𝓞 K) := by
    apply RingOfIntegers.coe_injective; obtain ⟨σ₀⟩ := IsTotallyReal.nonempty_ringHom_real (K := K)
    have horb := realEmbeddings_univ_orbit hroot hgen σ₀; dsimp only at horb
    rcases horb with ⟨huniv, hnotMem, h12⟩
    have hnorm := prod_ringHom_real_eq_norm ((v : 𝓞 K) : K)
    rw [huniv, Finset.prod_insert hnotMem, Finset.prod_pair h12, ← Algebra.coe_norm_int] at hnorm
    apply σ₀.injective
    have hcoe : algebraMap (𝓞 K) K ((v : 𝓞 K) * oe (v : 𝓞 K) * oe (oe (v : 𝓞 K))) =
        ((v : 𝓞 K) : K) * σ ((v : 𝓞 K) : K) * (σ ^ 2) ((v : 𝓞 K) : K) := by
      simp only [map_mul]; rfl
    rw [hcoe, map_intCast, map_intCast, map_mul, map_mul]
    have hnorm' : (Algebra.norm ℤ (v : 𝓞 K) : ℝ) =
        σ₀ ((v : 𝓞 K) : K) * (σ₀ (σ ((v : 𝓞 K) : K)) * σ₀ ((σ ^ 2) ((v : 𝓞 K) : K))) := by
      simpa [σ] using hnorm
    rw [hnorm']; ring
  have hmem_prod : oe (v : 𝓞 K) * oe (oe (v : 𝓞 K)) ∈ Algebra.adjoin ℤ {θ} :=
    Subalgebra.mul_mem _ (mapRingEquiv_mem_adjoin hroot hgen hv)
      (mapRingEquiv_mem_adjoin hroot hgen (mapRingEquiv_mem_adjoin hroot hgen hv))
  rcases Int.isUnit_iff.mp ((Units.isUnit v).map (Algebra.norm ℤ (S := 𝓞 K))) with h1 | hm1
  · have hinv : ((v⁻¹ : (𝓞 K)ˣ) : 𝓞 K) = oe (v : 𝓞 K) * oe (oe (v : 𝓞 K)) :=
      mul_left_cancel₀ (Units.ne_zero v) (by rw [Units.mul_inv, ← mul_assoc, hprod, h1]; simp)
    rwa [hinv]
  · have hinv : ((v⁻¹ : (𝓞 K)ˣ) : 𝓞 K) = -(oe (v : 𝓞 K) * oe (oe (v : 𝓞 K))) :=
      mul_left_cancel₀ (Units.ne_zero v)
        (by rw [Units.mul_inv, mul_neg, ← mul_assoc, hprod, hm1]; simp)
    rw [hinv]; exact Subalgebra.neg_mem _ hmem_prod

/-- On every nonzero element of `ℤ[θ]`, each of the six rays `r₁..s₃` attains its minimum trace at
`1` whenever `-1 ≤ t`. -/
theorem rays_trace_le_of_mem_adjoin (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (ht : -1 ≤ t)
    {x : 𝓞 K} (hx : x ∈ Algebra.adjoin ℤ {θ}) (hxne : x ≠ 0) :
    Algebra.trace ℚ K (rayR1 hroot hgen) ≤ unaryTrace (rayR1 hroot hgen) (x : K) ∧
      Algebra.trace ℚ K (rayR2 hroot hgen) ≤ unaryTrace (rayR2 hroot hgen) (x : K) ∧
      Algebra.trace ℚ K (rayR3 hroot hgen) ≤ unaryTrace (rayR3 hroot hgen) (x : K) ∧
      Algebra.trace ℚ K (rayS1 hroot hgen) ≤ unaryTrace (rayS1 hroot hgen) (x : K) ∧
      Algebra.trace ℚ K (rayS2 hroot hgen) ≤ unaryTrace (rayS2 hroot hgen) (x : K) ∧
      Algebra.trace ℚ K (rayS3 hroot hgen) ≤ unaryTrace (rayS3 hroot hgen) (x : K) := by
  have hDpos : (0 : ℚ) < (t : ℚ) ^ 2 + 3 * t + 9 := by
    have : ((t : ℚ) + 3 / 2) ^ 2 ≥ 0 := sq_nonneg _; linarith
  let σ := simplestCubicAut hroot hgen; let oe := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  have hcoord_ne : ∀ {y : 𝓞 K} {y₀ y₁ y₂ : ℤ}, y ≠ 0 →
      (y : K) = simplestCubicCoord hroot hgen y₀ y₁ y₂ → y₀ ≠ 0 ∨ y₁ ≠ 0 ∨ y₂ ≠ 0 := by
    intro y y₀ y₁ y₂ hyne hyeq; by_contra h; push Not at h; rcases h with ⟨rfl, rfl, rfl⟩
    rw [simplestCubicCoord_def] at hyeq
    exact hyne (RingOfIntegers.coe_injective (by simpa using hyeq))
  have horbit_step : ∀ {r r' : K}, σ r = r' →
      (∀ y : 𝓞 K, y ∈ Algebra.adjoin ℤ {θ} → y ≠ 0 →
        Algebra.trace ℚ K r ≤ unaryTrace r (y : K)) →
      ∀ y : 𝓞 K, y ∈ Algebra.adjoin ℤ {θ} → y ≠ 0 →
        Algebra.trace ℚ K r' ≤ unaryTrace r' (y : K) := by
    intro r r' hrr' hbd y hy hyne
    have hcube : σ ((oe (oe y) : 𝓞 K) : K) = (y : K) := by
      have h1 : σ ((oe (oe y) : 𝓞 K) : K) = (σ ^ 3) (y : K) := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', AlgEquiv.mul_apply, sq, AlgEquiv.mul_apply]
        rfl
      rw [h1, simplestCubicAut_pow_three]; rfl
    rw [← hrr', ← hcube, unaryTrace_algEquiv, Algebra.trace_eq_of_algEquiv]
    exact hbd (oe (oe y)) (mapRingEquiv_mem_adjoin hroot hgen (mapRingEquiv_mem_adjoin hroot hgen
      hy)) (oe.map_ne_zero_iff.mpr (oe.map_ne_zero_iff.mpr hyne))
  have hr1 : ∀ y : 𝓞 K, y ∈ Algebra.adjoin ℤ {θ} → y ≠ 0 →
      Algebra.trace ℚ K (rayR1 hroot hgen) ≤ unaryTrace (rayR1 hroot hgen) (y : K) := by
    intro y hy hyne
    obtain ⟨y₀, y₁, y₂, hyeq⟩ := exists_int_simplestCubicCoord_of_mem_adjoin hroot hgen hy
    rw [hyeq, unaryTrace_rayR1_eq_sos, (trace_rays_of_simplestCubic hroot hgen).1]
    have h1 : (1 : ℤ) ≤ (y₀ + (t + 1) * y₂) ^ 2 + (y₁ - y₂) ^ 2 + y₂ ^ 2 := by
      have hne := hcoord_ne hyne hyeq
      rcases ne_or_eq y₂ 0 with h2 | rfl
      · nlinarith [Int.one_le_abs h2, sq_abs y₂, sq_nonneg (y₀ + (t + 1) * y₂), sq_nonneg (y₁ - y₂)]
      · rcases ne_or_eq y₀ 0 with h0 | rfl
        · nlinarith [Int.one_le_abs h0, sq_abs y₀, sq_nonneg y₁]
        · have h1' : y₁ ≠ 0 := by tauto
          nlinarith [Int.one_le_abs h1', sq_abs y₁]
    exact le_mul_of_one_le_right hDpos.le (by exact_mod_cast h1)
  have hs1 : ∀ y : 𝓞 K, y ∈ Algebra.adjoin ℤ {θ} → y ≠ 0 →
      Algebra.trace ℚ K (rayS1 hroot hgen) ≤ unaryTrace (rayS1 hroot hgen) (y : K) := by
    intro y hy hyne
    obtain ⟨y₀, y₁, y₂, hyeq⟩ := exists_int_simplestCubicCoord_of_mem_adjoin hroot hgen hy
    rw [hyeq, unaryTrace_rayS1_eq_sos, (trace_rays_of_simplestCubic hroot hgen).2.2.2.1]
    have h2 :
        (2 : ℤ) ≤ (y₀ - y₁ + y₂) ^ 2 + (y₀ + (t + 1) * y₂) ^ 2 + y₁ ^ 2 + (t + 3) * y₂ ^ 2 := by
      have hne := hcoord_ne hyne hyeq
      rcases ne_or_eq y₂ 0 with h2 | rfl
      · have hsq : 1 ≤ y₂ ^ 2 := by nlinarith [Int.one_le_abs h2, sq_abs y₂]
        nlinarith [sq_nonneg (y₀ - y₁ + y₂), sq_nonneg (y₀ + (t + 1) * y₂), sq_nonneg y₁]
      · simp only [mul_zero, add_zero]
        rcases ne_or_eq y₁ 0 with h1 | rfl
        · have hsq : 1 ≤ y₁ ^ 2 := by nlinarith [Int.one_le_abs h1, sq_abs y₁]
          rcases ne_or_eq y₀ 0 with h0 | rfl
          · nlinarith [Int.one_le_abs h0, sq_abs y₀, sq_nonneg (y₀ - y₁)]
          · nlinarith
        · have h0 : y₀ ≠ 0 := by tauto
          nlinarith [Int.one_le_abs h0, sq_abs y₀]
    have hsos : (2 : ℚ) ≤ ((y₀ : ℚ) - y₁ + y₂) ^ 2 + ((y₀ : ℚ) + ((t : ℚ) + 1) * y₂) ^ 2 +
        (y₁ : ℚ) ^ 2 + ((t : ℚ) + 3) * (y₂ : ℚ) ^ 2 := by exact_mod_cast h2
    linarith [mul_le_mul_of_nonneg_left hsos hDpos.le]
  have horb := rays_galois_and_unit_orbits hroot hgen; dsimp only at horb
  rcases horb with ⟨hr12, hr23, _, hs12, hs23, _, _, _, _, _⟩
  have hr2 := horbit_step hr12 hr1; have hs2 := horbit_step hs12 hs1
  exact ⟨hr1 x hx hxne, hr2 x hx hxne, horbit_step hr23 hr2 x hx hxne,
    hs1 x hx hxne, hs2 x hx hxne, horbit_step hs23 hs2 x hx hxne⟩

omit [NumberField K] in
private theorem coe_unit_inv (w : (𝓞 K)ˣ) :
    (((w⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = (((w : 𝓞 K) : K))⁻¹ :=
  eq_inv_of_mul_eq_one_left (by
    rw [← map_mul (algebraMap (𝓞 K) K), ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one])

private theorem coe_simplestCubicConj2Unit (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    ((((simplestCubicUnit hroot * simplestCubicConjUnit hroot)⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) =
      (simplestCubicAut hroot hgen ^ 2) (θ : K) := by
  rw [coe_unit_inv, show (((simplestCubicUnit hroot * simplestCubicConjUnit hroot : (𝓞 K)ˣ) :
      𝓞 K) : K) = (θ : K) * simplestCubicAut hroot hgen (θ : K) by
    simp [RingOfIntegers.coe_eq_algebraMap, coe_simplestCubicConjGen hroot hgen]]
  exact inv_eq_of_mul_eq_one_right (by
    linear_combination (simplestCubicAut_sum_and_prod_gen hroot hgen).2)

/-- Minimal vectors of `rayR1` in `ℤ[θ]`: any unit `u` in `ℤ[θ]` attaining `Tr(r₁ u²) = Tr(r₁)`
belongs to `Subgroup.closure {-1, θ, σ₂(θ)}`. -/
theorem mem_closure_of_unaryTrace_rayR1_eq (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    {u : (𝓞 K)ˣ} (hu : (u : 𝓞 K) ∈ Algebra.adjoin ℤ {θ})
    (heq : unaryTrace (rayR1 hroot hgen) ((u : 𝓞 K) : K) =
      Algebra.trace ℚ K (rayR1 hroot hgen)) :
    u ∈ Subgroup.closure {-1, simplestCubicUnit hroot, simplestCubicConjUnit hroot} := by
  obtain ⟨x₀, x₁, x₂, hxeq⟩ := exists_int_simplestCubicCoord_of_mem_adjoin hroot hgen hu
  rw [hxeq, unaryTrace_rayR1_eq_sos, (trace_rays_of_simplestCubic hroot hgen).1] at heq
  have hDne : ((t : ℚ) ^ 2 + 3 * t + 9) ≠ 0 := by
    have : ((t : ℚ) + 3 / 2) ^ 2 ≥ 0 := sq_nonneg _; linarith
  have hsos_int : (x₀ + (t + 1) * x₂) ^ 2 + (x₁ - x₂) ^ 2 + x₂ ^ 2 = 1 := by
    exact_mod_cast mul_left_cancel₀ hDne (by linarith :
      ((t : ℚ) ^ 2 + 3 * t + 9) * (((x₀ : ℚ) + ((t : ℚ) + 1) * x₂) ^ 2 + ((x₁ : ℚ) - x₂) ^ 2 +
        (x₂ : ℚ) ^ 2) = ((t : ℚ) ^ 2 + 3 * t + 9) * 1)
  let G := Subgroup.closure {-1, simplestCubicUnit hroot, simplestCubicConjUnit hroot}
  have hm1_mem : (-1 : (𝓞 K)ˣ) ∈ G := Subgroup.subset_closure (by simp)
  have hθ_mem : simplestCubicUnit hroot ∈ G := Subgroup.subset_closure (by simp)
  have hσ_mem : simplestCubicConjUnit hroot ∈ G := Subgroup.subset_closure (by simp)
  have hunit_eq : ∀ w : (𝓞 K)ˣ, ((u : 𝓞 K) : K) = ((w : 𝓞 K) : K) → u = w :=
    fun _ h ↦ Units.ext (RingOfIntegers.coe_injective h)
  have hsq_le : ∀ z : ℤ, z ^ 2 ≤ 1 → z = 0 ∨ z = 1 ∨ z = -1 := fun z hz ↦ by
    have hle : |z| ≤ 1 := by
      by_contra hgt; have : 2 ≤ |z| := by omega
      nlinarith [sq_abs z]
    rcases abs_le.mp hle with ⟨_, _⟩; omega
  have hσ_mul : ∀ s : ℚ, simplestCubicAut hroot hgen (θ : K) *
      simplestCubicCoord hroot hgen (-s * ((t : ℚ) + 1)) s s = (s : K) := fun s ↦ by
    rw [show simplestCubicAut hroot hgen (θ : K) = simplestCubicCoord hroot hgen 0 0 1 by
      simp [simplestCubicCoord_def], simplestCubicCoord_mul,
      show simplestCubicCoord hroot hgen _ _ _ = simplestCubicCoord hroot hgen s 0 0 by
        congr 1 <;> ring, simplestCubicCoord_def]; simp
  rcases hsq_le x₂ (by nlinarith [sq_nonneg (x₀ + (t + 1) * x₂), sq_nonneg (x₁ - x₂)]) with
    rfl | rfl | rfl
  · simp only [mul_zero, add_zero, sub_zero, sq] at hsos_int
    rcases hsq_le x₀ (by nlinarith) with rfl | rfl | rfl
    · rcases mul_self_eq_one_iff.mp (by linarith : x₁ * x₁ = 1) with rfl | rfl
      · rw [hunit_eq (simplestCubicUnit hroot)
          (by simpa [simplestCubicCoord_def] using hxeq)]
        exact hθ_mem
      · rw [hunit_eq (-1 * simplestCubicUnit hroot) (by
          simpa [simplestCubicCoord_def, Units.val_mul, RingOfIntegers.coe_eq_algebraMap] using
            hxeq)]
        exact G.mul_mem hm1_mem hθ_mem
    · have : x₁ = 0 := by nlinarith
      subst this
      rw [hunit_eq 1 (by simpa [simplestCubicCoord_def] using hxeq)]
      exact G.one_mem
    · have : x₁ = 0 := by nlinarith
      subst this
      rw [hunit_eq (-1) (by simpa [simplestCubicCoord_def, RingOfIntegers.coe_eq_algebraMap] using
        hxeq)]
      exact hm1_mem
  · have hx1 : x₁ = 1 := by nlinarith [sq_nonneg (x₀ + (t + 1) * 1), sq_nonneg (x₁ - 1)]
    have hx0 : x₀ = -(t + 1) := by nlinarith [sq_nonneg (x₀ + (t + 1) * 1), sq_nonneg (x₁ - 1)]
    subst hx1 hx0
    have hmul : (((simplestCubicConjUnit hroot : 𝓞 K) : K)) * ((u : 𝓞 K) : K) = 1 := by
      rw [coe_simplestCubicConjUnit, coe_simplestCubicConjGen hroot hgen, hxeq]
      simpa [Int.cast_neg, Int.cast_add, Int.cast_one] using hσ_mul 1
    have hu_eq : u = (simplestCubicConjUnit hroot)⁻¹ :=
      eq_inv_of_mul_eq_one_right (Units.ext (RingOfIntegers.coe_injective
        (by simpa [RingOfIntegers.coe_eq_algebraMap, map_mul] using hmul)))
    exact hu_eq ▸ G.inv_mem hσ_mem
  · have hx1 : x₁ = -1 := by nlinarith [sq_nonneg (x₀ + (t + 1) * (-1)), sq_nonneg (x₁ - (-1))]
    have hx0 : x₀ = t + 1 := by nlinarith [sq_nonneg (x₀ + (t + 1) * (-1)), sq_nonneg (x₁ - (-1))]
    subst hx1 hx0
    have hmul : (((simplestCubicConjUnit hroot : 𝓞 K) : K)) * ((u : 𝓞 K) : K) = -1 := by
      rw [coe_simplestCubicConjUnit, coe_simplestCubicConjGen hroot hgen, hxeq]
      simpa [Int.cast_add, Int.cast_one, Int.cast_neg] using hσ_mul (-1)
    have hmul_o : simplestCubicConjUnit hroot * u = -1 := Units.ext (RingOfIntegers.coe_injective
      (by simpa [RingOfIntegers.coe_eq_algebraMap, map_mul, map_neg] using hmul))
    exact (show u = -1 * (simplestCubicConjUnit hroot)⁻¹ by
      rw [← hmul_o, mul_comm (simplestCubicConjUnit hroot) u, mul_inv_cancel_right]) ▸
      G.mul_mem hm1_mem (G.inv_mem hσ_mem)

/-- Explicit linear forms for the six trace differences `Tr(a u²) - Tr(a)` (`main.tex:476-481`). -/
theorem six_trace_inequalities_coord (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (a₀ a₁ a₂ : ℚ) :
    let a := simplestCubicCoord hroot hgen a₀ a₁ a₂
    let σ := simplestCubicAut hroot hgen
    let τ : Fin 3 → K := ![θ, σ θ, (σ ^ 2) θ]
    Algebra.trace ℚ K (a * τ 0 ^ 2) - Algebra.trace ℚ K a =
        ((t : ℚ) ^ 2 + 2 * t + 3) * a₀ + ((t : ℚ) ^ 3 + 3 * t ^ 2 + 8 * t + 3) * a₁ -
          ((t : ℚ) ^ 2 + 4 * t + 6) * a₂ ∧
      Algebra.trace ℚ K (a * τ 1 ^ 2) - Algebra.trace ℚ K a =
        ((t : ℚ) ^ 2 + 2 * t + 3) * a₀ + (3 - t) * a₁ +
          ((t : ℚ) ^ 3 + 3 * t ^ 2 + 8 * t + 3) * a₂ ∧
      Algebra.trace ℚ K (a * τ 2 ^ 2) - Algebra.trace ℚ K a =
        ((t : ℚ) ^ 2 + 2 * t + 3) * a₀ - ((t : ℚ) ^ 2 + 4 * t + 6) * a₁ + (3 - t) * a₂ ∧
      Algebra.trace ℚ K (a * (τ 2)⁻¹ ^ 2) - Algebra.trace ℚ K a =
        ((t : ℚ) ^ 2 + 4 * t + 6) * a₀ + ((t : ℚ) ^ 3 + 5 * t ^ 2 + 13 * t + 15) * a₁ -
          ((t : ℚ) ^ 2 + 5 * t + 12) * a₂ ∧
      Algebra.trace ℚ K (a * (τ 0)⁻¹ ^ 2) - Algebra.trace ℚ K a =
        ((t : ℚ) ^ 2 + 4 * t + 6) * a₀ - (2 * t + 3) * a₁ +
          ((t : ℚ) ^ 3 + 5 * t ^ 2 + 13 * t + 15) * a₂ ∧
      Algebra.trace ℚ K (a * (τ 1)⁻¹ ^ 2) - Algebra.trace ℚ K a =
        ((t : ℚ) ^ 2 + 4 * t + 6) * a₀ - ((t : ℚ) ^ 2 + 5 * t + 12) * a₁ -
          (2 * t + 3) * a₂ := by
  intro a σ τ
  have hsum := (simplestCubicAut_sum_and_prod_gen hroot hgen).1
  have hprod := (simplestCubicAut_sum_and_prod_gen hroot hgen).2
  have hτ0 : τ 0 = simplestCubicCoord hroot hgen 0 1 0 := by simp [τ, simplestCubicCoord_def]
  have hτ1 : τ 1 = simplestCubicCoord hroot hgen 0 0 1 := by simp [τ, σ, simplestCubicCoord_def]
  have hτ2 : τ 2 = simplestCubicCoord hroot hgen t (-1) (-1) := by
    dsimp [τ]; rw [simplestCubicCoord_def]; push_cast; linear_combination hsum
  have hinv0 : (τ 0)⁻¹ = τ 1 * τ 2 :=
    inv_eq_of_mul_eq_one_right (by dsimp [τ]; linear_combination hprod)
  have hinv1 : (τ 1)⁻¹ = τ 0 * τ 2 :=
    inv_eq_of_mul_eq_one_right (by dsimp [τ]; linear_combination hprod)
  have hinv2 : (τ 2)⁻¹ = τ 0 * τ 1 :=
    inv_eq_of_mul_eq_one_right (by dsimp [τ]; linear_combination hprod)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hτ0, sq, simplestCubicCoord_mul, simplestCubicCoord_mul, trace_simplestCubicCoord,
      trace_simplestCubicCoord]; ring
  · rw [hτ1, sq, simplestCubicCoord_mul, simplestCubicCoord_mul, trace_simplestCubicCoord,
      trace_simplestCubicCoord]; ring
  · rw [hτ2, sq, simplestCubicCoord_mul, simplestCubicCoord_mul, trace_simplestCubicCoord,
      trace_simplestCubicCoord]; ring
  · rw [hinv2, hτ0, hτ1, simplestCubicCoord_mul, sq, simplestCubicCoord_mul,
      simplestCubicCoord_mul, trace_simplestCubicCoord, trace_simplestCubicCoord]; ring
  · rw [hinv0, hτ1, hτ2, simplestCubicCoord_mul, sq, simplestCubicCoord_mul,
      simplestCubicCoord_mul, trace_simplestCubicCoord, trace_simplestCubicCoord]; ring
  · rw [hinv1, hτ0, hτ2, simplestCubicCoord_mul, sq, simplestCubicCoord_mul,
      simplestCubicCoord_mul, trace_simplestCubicCoord, trace_simplestCubicCoord]; ring

private theorem cyclic_six_sector_select {t a₁ a₂ : ℚ} :
    let g₀ := (t + 2) * a₁ - a₂; let g₁ := 3 * a₁ + t * a₂
    let g₂ := -(t + 1) * a₁ + (t + 2) * a₂; let g₃ := -(t + 3) * a₁ + 3 * a₂
    let g₄ := -a₁ - (t + 1) * a₂; let g₅ := t * a₁ - (t + 3) * a₂
    (g₀ ≤ 0 ∧ 0 ≤ g₁) ∨ (g₁ ≤ 0 ∧ 0 ≤ g₂) ∨ (g₂ ≤ 0 ∧ 0 ≤ g₃) ∨
      (g₃ ≤ 0 ∧ 0 ≤ g₄) ∨ (g₄ ≤ 0 ∧ 0 ≤ g₅) ∨ (g₅ ≤ 0 ∧ 0 ≤ g₀) := by
  intro g₀ g₁ g₂ g₃ g₄ g₅; by_contra h; push Not at h; rcases h with ⟨h0, h1, h2, h3, h4, h5⟩
  have hsum : g₀ + g₂ + g₄ = 0 := by dsimp [g₀, g₂, g₄]; ring
  rcases le_or_gt g₀ 0 with hg0 | hg0
  · have hg1 := h0 hg0; have hg2 := h1 hg1.le; have hg3 := h2 hg2.le; have hg4 := h3 hg3.le
    linarith
  · have hg5 : 0 < g₅ := by by_contra hle; exact absurd hg0.le (h5 (le_of_not_gt hle)).not_ge
    have hg4 : 0 < g₄ := by by_contra hle; exact absurd hg5 (h4 (le_of_not_gt hle)).not_gt
    have hg3 : 0 < g₃ := by by_contra hle; exact absurd hg4 (h3 (le_of_not_gt hle)).not_gt
    have hg2 : 0 < g₂ := by by_contra hle; exact absurd hg3 (h2 (le_of_not_gt hle)).not_gt
    linarith

private theorem coord_eq_conic_comb (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) {a₀ a₁ a₂ : ℚ} (c₀ c₁ c₂ c₃ c₄ c₅ : ℚ)
    (h0 : a₀ = 3 * c₀ + ((t : ℚ) ^ 2 + 2 * t + 3) * c₁ + ((t : ℚ) + 3) * c₂ +
      ((t : ℚ) ^ 2 + t + 6) * c₃ + ((t : ℚ) ^ 2 + 4 * t + 6) * c₄ + ((t : ℚ) + 6) * c₅)
    (h1 : a₁ = c₀ - ((t : ℚ) + 2) * c₁ + ((t : ℚ) + 1) * c₂ -
      (t : ℚ) * c₃ - 3 * c₄ + ((t : ℚ) + 3) * c₅)
    (h2 : a₂ = ((t : ℚ) + 2) * c₀ - ((t : ℚ) + 1) * c₁ - c₂ +
      3 * c₃ - ((t : ℚ) + 3) * c₄ + (t : ℚ) * c₅) :
    simplestCubicCoord hroot hgen a₀ a₁ a₂ =
      (c₀ : K) * rayR1 hroot hgen + (c₁ : K) * rayR2 hroot hgen +
        (c₂ : K) * rayR3 hroot hgen + (c₃ : K) * rayS1 hroot hgen +
        (c₄ : K) * rayS2 hroot hgen + (c₅ : K) * rayS3 hroot hgen := by
  simp only [rayR1, rayR2, rayR3, rayS1, rayS2, rayS3, simplestCubicCoord_def, h0, h1, h2]
  push_cast; ring

/-- **Hexagonal conic decomposition** (`main.tex:513-516`): every element `a : K` satisfying the
six trace inequalities `Tr(a) ≤ Tr(a σ₂^i(θ)²)` and `Tr(a) ≤ Tr(a σ₂^i(θ)⁻²)` for `i ∈ {0, 1, 2}`
is a nonnegative rational linear combination of the six rays `r₁, r₂, r₃, s₁, s₂, s₃`. -/
theorem conic_decomposition_of_six_trace_inequalities
    (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) {a : K}
    (hineq :
      let σ := simplestCubicAut hroot hgen
      let τ : Fin 3 → K := ![θ, σ θ, (σ ^ 2) θ]
      ∀ i : Fin 3,
        Algebra.trace ℚ K a ≤ Algebra.trace ℚ K (a * τ i ^ 2) ∧
          Algebra.trace ℚ K a ≤ Algebra.trace ℚ K (a * (τ i)⁻¹ ^ 2)) :
    ∃ c₀ c₁ c₂ c₃ c₄ c₅ : ℚ, 0 ≤ c₀ ∧ 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃ ∧ 0 ≤ c₄ ∧ 0 ≤ c₅ ∧
      a = (c₀ : K) * rayR1 hroot hgen + (c₁ : K) * rayR2 hroot hgen +
        (c₂ : K) * rayR3 hroot hgen + (c₃ : K) * rayS1 hroot hgen +
        (c₄ : K) * rayS2 hroot hgen + (c₅ : K) * rayS3 hroot hgen := by
  obtain ⟨a₀, a₁, a₂, rfl⟩ := exists_simplestCubicCoord hroot hgen a
  have hforms := six_trace_inequalities_coord hroot hgen a₀ a₁ a₂; dsimp only at hforms hineq
  have h0 := hineq 0; have h1 := hineq 1; have h2 := hineq 2
  set A : ℚ := (t : ℚ) ^ 2 + 2 * t + 3; set B : ℚ := (t : ℚ) ^ 2 + 4 * t + 6
  set D : ℚ := (t : ℚ) ^ 2 + 3 * t + 9
  have hApos : 0 < A := by have : ((t : ℚ) + 1) ^ 2 ≥ 0 := sq_nonneg _; dsimp [A]; linarith
  have hBpos : 0 < B := by have : ((t : ℚ) + 2) ^ 2 ≥ 0 := sq_nonneg _; dsimp [B]; linarith
  have hDpos : 0 < D := by have : ((t : ℚ) + 3 / 2) ^ 2 ≥ 0 := sq_nonneg _; dsimp [D]; linarith
  have hAne := hApos.ne'; have hBne := hBpos.ne'; have hDne := hDpos.ne'
  let g₀ : ℚ := ((t : ℚ) + 2) * a₁ - a₂; let g₁ : ℚ := 3 * a₁ + (t : ℚ) * a₂
  let g₂ : ℚ := -((t : ℚ) + 1) * a₁ + ((t : ℚ) + 2) * a₂
  let g₃ : ℚ := -((t : ℚ) + 3) * a₁ + 3 * a₂
  let g₄ : ℚ := -a₁ - ((t : ℚ) + 1) * a₂; let g₅ : ℚ := (t : ℚ) * a₁ - ((t : ℚ) + 3) * a₂
  rcases cyclic_six_sector_select (t := (t : ℚ)) (a₁ := a₁) (a₂ := a₂) with
    ⟨hg0, hg1⟩ | ⟨hg1, hg2⟩ | ⟨hg2, hg3⟩ | ⟨hg3, hg4⟩ | ⟨hg4, hg5⟩ | ⟨hg5, hg0⟩
  · let L := A * a₀ + ((t : ℚ) ^ 3 + 3 * t ^ 2 + 8 * t + 3) * a₁ - B * a₂
    have hμ : 0 ≤ L / (A * D) := div_nonneg (by linarith [hforms.1, h0.1]) (mul_pos hApos hDpos).le
    refine ⟨L / (A * D) + g₁ / A, L / (A * D), L / (A * D), (-g₀) / A, 0, 0,
      add_nonneg hμ (div_nonneg hg1 hApos.le), hμ, hμ, div_nonneg (neg_nonneg.mpr hg0) hApos.le,
      le_rfl, le_rfl, coord_eq_conic_comb hroot hgen _ _ _ _ _ _ ?_ ?_ ?_⟩ <;>
      · field_simp [hAne, hDne]; dsimp [L, g₀, g₁, A, B, D]; ring
  · let L := B * a₀ + ((t : ℚ) ^ 3 + 5 * t ^ 2 + 13 * t + 15) * a₁ - ((t : ℚ) ^ 2 + 5 * t + 12) * a₂
    have hμ : 0 ≤ L / (B * D) :=
      div_nonneg (by linarith [hforms.2.2.2.1, h2.2]) (mul_pos hBpos hDpos).le
    refine ⟨L / (B * D), L / (B * D) + (-g₁) / B, L / (B * D), g₂ / B, 0, 0, hμ,
      add_nonneg hμ (div_nonneg (neg_nonneg.mpr hg1) hBpos.le), hμ, div_nonneg hg2 hBpos.le,
      le_rfl, le_rfl, coord_eq_conic_comb hroot hgen _ _ _ _ _ _ ?_ ?_ ?_⟩ <;>
      · field_simp [hBne, hDne]; dsimp [L, g₁, g₂, B, D]; ring
  · let L := A * a₀ + (3 - t) * a₁ + ((t : ℚ) ^ 3 + 3 * t ^ 2 + 8 * t + 3) * a₂
    have hμ : 0 ≤ L / (A * D) :=
      div_nonneg (by linarith [hforms.2.1, h1.1]) (mul_pos hApos hDpos).le
    refine ⟨L / (A * D), L / (A * D) + g₃ / A, L / (A * D), 0, (-g₂) / A, 0, hμ,
      add_nonneg hμ (div_nonneg hg3 hApos.le), hμ, le_rfl, div_nonneg (neg_nonneg.mpr hg2) hApos.le,
      le_rfl, coord_eq_conic_comb hroot hgen _ _ _ _ _ _ ?_ ?_ ?_⟩ <;>
      · field_simp [hAne, hDne]; dsimp [L, g₂, g₃, A, D]; ring
  · let L := B * a₀ - (2 * t + 3) * a₁ + ((t : ℚ) ^ 3 + 5 * t ^ 2 + 13 * t + 15) * a₂
    have hμ : 0 ≤ L / (B * D) :=
      div_nonneg (by linarith [hforms.2.2.2.2.1, h0.2]) (mul_pos hBpos hDpos).le
    refine ⟨L / (B * D), L / (B * D), L / (B * D) + (-g₃) / B, 0, g₄ / B, 0, hμ, hμ,
      add_nonneg hμ (div_nonneg (neg_nonneg.mpr hg3) hBpos.le), le_rfl, div_nonneg hg4 hBpos.le,
      le_rfl, coord_eq_conic_comb hroot hgen _ _ _ _ _ _ ?_ ?_ ?_⟩ <;>
      · field_simp [hBne, hDne]; dsimp [L, g₃, g₄, B, D]; ring
  · let L := A * a₀ - B * a₁ + (3 - t) * a₂
    have hμ : 0 ≤ L / (A * D) :=
      div_nonneg (by linarith [hforms.2.2.1, h2.1]) (mul_pos hApos hDpos).le
    refine ⟨L / (A * D), L / (A * D), L / (A * D) + g₅ / A, 0, 0, (-g₄) / A, hμ, hμ,
      add_nonneg hμ (div_nonneg hg5 hApos.le), le_rfl, le_rfl,
      div_nonneg (neg_nonneg.mpr hg4) hApos.le,
      coord_eq_conic_comb hroot hgen _ _ _ _ _ _ ?_ ?_ ?_⟩ <;>
      · field_simp [hAne, hDne]; dsimp [L, g₄, g₅, A, B, D]; ring
  · let L := B * a₀ - ((t : ℚ) ^ 2 + 5 * t + 12) * a₁ - (2 * t + 3) * a₂
    have hμ : 0 ≤ L / (B * D) :=
      div_nonneg (by linarith [hforms.2.2.2.2.2, h1.2]) (mul_pos hBpos hDpos).le
    refine ⟨L / (B * D) + (-g₅) / B, L / (B * D), L / (B * D), 0, 0, g₀ / B,
      add_nonneg hμ (div_nonneg (neg_nonneg.mpr hg5) hBpos.le), hμ, hμ, le_rfl, le_rfl,
      div_nonneg hg0 hBpos.le, coord_eq_conic_comb hroot hgen _ _ _ _ _ _ ?_ ?_ ?_⟩ <;>
      · field_simp [hBne, hDne]; dsimp [L, g₅, g₀, B, D]; ring

/-- Any `a : K` satisfying the six trace inequalities attains its minimum trace over `ℤ[θ] \ {0}`
at `1` whenever `-1 ≤ t`. -/
theorem trace_le_unaryTrace_of_six_inequalities (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (ht : -1 ≤ t) {a : K}
    (hineq :
      let σ := simplestCubicAut hroot hgen
      let τ : Fin 3 → K := ![θ, σ θ, (σ ^ 2) θ]
      ∀ i : Fin 3,
        Algebra.trace ℚ K a ≤ Algebra.trace ℚ K (a * τ i ^ 2) ∧
          Algebra.trace ℚ K a ≤ Algebra.trace ℚ K (a * (τ i)⁻¹ ^ 2))
    {x : 𝓞 K} (hx : x ∈ Algebra.adjoin ℤ {θ}) (hxne : x ≠ 0) :
    Algebra.trace ℚ K a ≤ unaryTrace a (x : K) := by
  obtain ⟨c₀, c₁, c₂, c₃, c₄, c₅, hc₀, hc₁, hc₂, hc₃, hc₄, hc₅, rfl⟩ :=
    conic_decomposition_of_six_trace_inequalities hroot hgen hineq
  obtain ⟨hR1, hR2, hR3, hS1, hS2, hS3⟩ := rays_trace_le_of_mem_adjoin hroot hgen ht hx hxne
  have htr_mul : ∀ (c : ℚ) (y : K),
      Algebra.trace ℚ K ((c : K) * y) = c * Algebra.trace ℚ K y := fun c y ↦ by
    simpa only [unaryTrace_one_right] using unaryTrace_ratCast_mul_left c y 1
  simp only [map_add, htr_mul, unaryTrace_add_left, unaryTrace_ratCast_mul_left]
  linarith [mul_le_mul_of_nonneg_left hR1 hc₀, mul_le_mul_of_nonneg_left hR2 hc₁,
    mul_le_mul_of_nonneg_left hR3 hc₂, mul_le_mul_of_nonneg_left hS1 hc₃,
    mul_le_mul_of_nonneg_left hS2 hc₄, mul_le_mul_of_nonneg_left hS3 hc₅]

/-- Every unit in `Subgroup.closure {-1, θ, σ₂(θ)}` lies in `Algebra.adjoin ℤ {θ}`. -/
theorem mem_adjoin_of_mem_simplestCubicUnitClosure (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) {g : (𝓞 K)ˣ}
    (hg : g ∈ Subgroup.closure {-1, simplestCubicUnit hroot, simplestCubicConjUnit hroot}) :
    (g : 𝓞 K) ∈ Algebra.adjoin ℤ {θ} := by
  refine Subgroup.closure_induction ?_ (Subalgebra.one_mem _)
    (fun _ _ _ _ ha hb ↦ by rw [Units.val_mul]; exact Subalgebra.mul_mem _ ha hb)
    (fun _ _ ha ↦ unit_inv_mem_adjoin_of_mem_adjoin hroot hgen ha) hg
  intro w hw; have hθm : θ ∈ Algebra.adjoin ℤ {θ} := Algebra.self_mem_adjoin_singleton ℤ θ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl
  · exact Subalgebra.neg_mem _ (Subalgebra.one_mem _)
  · exact hθm
  · rw [coe_simplestCubicConjUnit, simplestCubicConjGen_def]
    exact Subalgebra.add_mem _ (Subalgebra.add_mem _ (Subalgebra.neg_mem _
      (Subalgebra.pow_mem _ hθm 2)) (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ t) hθm))
      (Subalgebra.algebraMap_mem _ (t + 2))

/-- **Unit group of `ℤ[θ_t]`** (`-1 ≤ t`): every unit `v : (𝓞 K)ˣ` belonging to `ℤ[θ]` lies in
`Subgroup.closure {-1, θ, σ₂(θ)}`. -/
theorem unit_mem_closure_of_mem_adjoin (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (ht : -1 ≤ t)
    {v : (𝓞 K)ˣ} (hv : (v : 𝓞 K) ∈ Algebra.adjoin ℤ {θ}) :
    v ∈ Subgroup.closure {-1, simplestCubicUnit hroot, simplestCubicConjUnit hroot} := by
  classical
  have : IsTotallyReal K := isTotallyReal_of_simplestCubic hroot hgen
  let G := Subgroup.closure {-1, simplestCubicUnit hroot, simplestCubicConjUnit hroot}
  let a₀ : K := rayR1 hroot hgen * (((v⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2
  have ha₀ : IsTotallyPositive a₀ := (rays_isTotallyPositive hroot hgen).1.mul
    (isTotallyPositive_sq (RingOfIntegers.coe_ne_zero_iff.mpr (Units.ne_zero v⁻¹)))
  have hfin : {u : (𝓞 K)ˣ | u ∈ G ∧ unaryTrace a₀ ((u : 𝓞 K) : K) ≤ unaryTrace a₀ 1}.Finite :=
    ((finite_ringOfIntegers_unaryTrace_le ha₀ (unaryTrace a₀ 1)).preimage
      Units.val_injective.injOn).subset fun _ hu ↦ hu.2
  have h1F : (1 : (𝓞 K)ˣ) ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨G.one_mem, le_rfl⟩
  obtain ⟨u₀, hu₀F, hu₀min⟩ := Finset.exists_min_image hfin.toFinset
    (fun u : (𝓞 K)ˣ ↦ unaryTrace a₀ ((u : 𝓞 K) : K)) ⟨1, h1F⟩
  have hu₀G : u₀ ∈ G := (hfin.mem_toFinset.mp hu₀F).1
  have hu₀_le : ∀ g ∈ G, unaryTrace a₀ ((u₀ : 𝓞 K) : K) ≤ unaryTrace a₀ ((g : 𝓞 K) : K) :=
    fun g hg ↦ by
      by_cases hle : unaryTrace a₀ ((g : 𝓞 K) : K) ≤ unaryTrace a₀ 1
      · exact hu₀min g (hfin.mem_toFinset.mpr ⟨hg, hle⟩)
      · exact (hu₀min 1 h1F).trans (lt_of_not_ge hle).le
  let b : K := a₀ * ((u₀ : 𝓞 K) : K) ^ 2
  let uθ := simplestCubicUnit hroot; let uσ := simplestCubicConjUnit hroot
  let uσ2 : (𝓞 K)ˣ := (uθ * uσ)⁻¹
  have hθG : uθ ∈ G := Subgroup.subset_closure (by simp [uθ])
  have hσG : uσ ∈ G := Subgroup.subset_closure (by simp [uσ])
  have huσ2G : uσ2 ∈ G := G.inv_mem (G.mul_mem hθG hσG)
  have hcoe2 : ((uσ2 : 𝓞 K) : K) = (simplestCubicAut hroot hgen ^ 2) (θ : K) :=
    coe_simplestCubicConj2Unit hroot hgen
  have hb_ineq : let σ := simplestCubicAut hroot hgen; let τ : Fin 3 → K := ![θ, σ θ, (σ ^ 2) θ]
      ∀ i : Fin 3, Algebra.trace ℚ K b ≤ Algebra.trace ℚ K (b * τ i ^ 2) ∧
        Algebra.trace ℚ K b ≤ Algebra.trace ℚ K (b * (τ i)⁻¹ ^ 2) := by
    intro σ τ i
    have hstep : ∀ w : (𝓞 K)ˣ, w ∈ G →
        Algebra.trace ℚ K b ≤ Algebra.trace ℚ K (b * ((w : 𝓞 K) : K) ^ 2) := fun w hw ↦ by
      rw [← unaryTrace_def a₀ ((u₀ : 𝓞 K) : K),
        show Algebra.trace ℚ K (b * ((w : 𝓞 K) : K) ^ 2) =
            unaryTrace a₀ (((u₀ * w : (𝓞 K)ˣ) : 𝓞 K) : K) by
          rw [unaryTrace_def]; congr 1
          simp only [b, Units.val_mul, RingOfIntegers.coe_eq_algebraMap, map_mul, mul_pow]; ring]
      exact hu₀_le (u₀ * w) (G.mul_mem hu₀G hw)
    have hstep_inv : ∀ w : (𝓞 K)ˣ, w ∈ G →
        Algebra.trace ℚ K b ≤ Algebra.trace ℚ K (b * (((w : 𝓞 K) : K))⁻¹ ^ 2) := fun w hw ↦ by
      rw [← coe_unit_inv]; exact hstep w⁻¹ (G.inv_mem hw)
    fin_cases i
    · exact ⟨by simpa [τ, uθ] using hstep uθ hθG, by simpa [τ, uθ] using hstep_inv uθ hθG⟩
    · exact ⟨by simpa [τ, uσ, σ, coe_simplestCubicConjGen hroot hgen] using hstep uσ hσG,
        by simpa [τ, uσ, σ, coe_simplestCubicConjGen hroot hgen] using hstep_inv uσ hσG⟩
    · exact ⟨by simpa [τ, hcoe2, σ] using hstep uσ2 huσ2G,
        by simpa [τ, hcoe2, σ] using hstep_inv uσ2 huσ2G⟩
  let x : (𝓞 K)ˣ := v * u₀⁻¹
  have hx_mem : (x : 𝓞 K) ∈ Algebra.adjoin ℤ {θ} :=
    Subalgebra.mul_mem _ hv (mem_adjoin_of_mem_simplestCubicUnitClosure hroot hgen (G.inv_mem hu₀G))
  have hle_b := trace_le_unaryTrace_of_six_inequalities hroot hgen ht hb_ineq hx_mem
    (Units.ne_zero x)
  have hbx : unaryTrace b ((x : 𝓞 K) : K) = Algebra.trace ℚ K (rayR1 hroot hgen) := by
    rw [unaryTrace_def]; congr 1
    have hvne : ((v : 𝓞 K) : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr (Units.ne_zero v)
    have hu0ne : ((u₀ : 𝓞 K) : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr (Units.ne_zero u₀)
    simp only [b, a₀, x, Units.val_mul, RingOfIntegers.coe_eq_algebraMap, map_mul]
    simp only [← RingOfIntegers.coe_eq_algebraMap, coe_unit_inv]; field_simp
  have hcoe_b : Algebra.trace ℚ K b =
      unaryTrace (rayR1 hroot hgen) (((x⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) := by
    rw [unaryTrace_def]; congr 1; rw [show x⁻¹ = u₀ * v⁻¹ by simp [x, mul_inv_rev]]
    simp only [b, a₀, Units.val_mul, RingOfIntegers.coe_eq_algebraMap, map_mul, mul_pow]; ring
  have hxinv_mem : ((x⁻¹ : (𝓞 K)ˣ) : 𝓞 K) ∈ Algebra.adjoin ℤ {θ} :=
    unit_inv_mem_adjoin_of_mem_adjoin hroot hgen hx_mem
  have heq_r1 : unaryTrace (rayR1 hroot hgen) (((x⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) =
      Algebra.trace ℚ K (rayR1 hroot hgen) :=
    le_antisymm (hcoe_b ▸ hle_b.trans_eq hbx)
      (rays_trace_le_of_mem_adjoin hroot hgen ht hxinv_mem (Units.ne_zero x⁻¹)).1
  rw [show v = (x⁻¹)⁻¹ * u₀ by simp [x]]
  exact G.mul_mem (G.inv_mem (mem_closure_of_unaryTrace_rayR1_eq hroot hgen hxinv_mem heq_r1)) hu₀G

/-- When `𝓞 K = ℤ[θ]` and `-1 ≤ t`, the full unit group `(𝓞 K)ˣ` is generated by
`{-1, θ, σ₂(θ)}`. -/
theorem units_closure_eq_top_of_adjoin_eq_top (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hint : Algebra.adjoin ℤ {θ} = ⊤) (ht : -1 ≤ t) :
    Subgroup.closure {-1, simplestCubicUnit hroot, simplestCubicConjUnit hroot} = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ unit_mem_closure_of_mem_adjoin hroot
    (adjoin_rat_eq_top_of_adjoin_int_eq_top hint) ht (hint ▸ Algebra.mem_top)

/-- **Repaired Lemma 4** (`main.tex:406-412`, `main.tex:476-481`): when `𝓞 K = ℤ[θ]` and `-1 ≤ t`,
a totally positive element `a : K` belongs to the reduction domain `reductionDomain K` if and only
if it satisfies the six trace inequalities `Tr(a) ≤ Tr(a σ₂^i(θ)²)` and
`Tr(a) ≤ Tr(a σ₂^i(θ)⁻²)` for `i ∈ {0, 1, 2}`. -/
theorem isReducedUnary_iff_simplestCubic (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hint : Algebra.adjoin ℤ {θ} = ⊤) (ht : -1 ≤ t) {a : K} (ha : IsTotallyPositive a) :
    let hgen := adjoin_rat_eq_top_of_adjoin_int_eq_top hint
    let σ := simplestCubicAut hroot hgen
    let τ : Fin 3 → K := ![θ, σ θ, (σ ^ 2) θ]
    IsReducedUnary a ↔ ∀ i : Fin 3,
      Algebra.trace ℚ K a ≤ Algebra.trace ℚ K (a * τ i ^ 2) ∧
        Algebra.trace ℚ K a ≤ Algebra.trace ℚ K (a * (τ i)⁻¹ ^ 2) := by
  intro hgen σ τ
  let uθ := simplestCubicUnit hroot; let uσ := simplestCubicConjUnit hroot
  let uσ2 : (𝓞 K)ˣ := (uθ * uσ)⁻¹
  have hcoe2 : ((uσ2 : 𝓞 K) : K) = (σ ^ 2) (θ : K) := coe_simplestCubicConj2Unit hroot hgen
  rw [isReducedUnary_iff]
  refine ⟨fun hred i ↦ ?_, fun hineq ↦ ⟨ha, fun u ↦ by
    simpa [unaryTrace_def] using trace_le_unaryTrace_of_six_inequalities hroot hgen ht hineq
      (hint ▸ Algebra.mem_top) (Units.ne_zero u)⟩⟩
  fin_cases i
  · exact ⟨by simpa [τ, uθ] using hred.2 uθ, by simpa [τ, uθ, coe_unit_inv] using hred.2 uθ⁻¹⟩
  · exact ⟨by simpa [τ, uσ, σ, coe_simplestCubicConjGen hroot hgen] using hred.2 uσ,
      by simpa [τ, uσ, σ, coe_simplestCubicConjGen hroot hgen, coe_unit_inv] using hred.2 uσ⁻¹⟩
  · exact ⟨by simpa [τ, hcoe2, σ] using hred.2 uσ2,
      by simpa [τ, hcoe2, σ, coe_unit_inv] using hred.2 uσ2⁻¹⟩

private theorem isUnitReducible_of_adjoin_eq_top_of_neg_one_le
    (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hint : Algebra.adjoin ℤ {θ} = ⊤) (ht : -1 ≤ t) : IsUnitReducible K := by
  have hgen := adjoin_rat_eq_top_of_adjoin_int_eq_top hint
  have : IsTotallyReal K := isTotallyReal_of_simplestCubic hroot hgen
  rw [isUnitReducible_iff_isReducedUnary]; intro a ha; rw [mem_reductionDomain_iff] at ha
  have ha_tp : IsTotallyPositive a := ((isReducedUnary_iff a).mp ha).1
  refine le_antisymm
    (by simpa [unaryTrace_one_right] using unaryMin_le (K := K) ha_tp (one_ne_zero : (1 : 𝓞 K) ≠ 0))
    ?_
  obtain ⟨x, hxne, hxeq⟩ := exists_unaryMin_eq ha_tp; rw [← hxeq]
  exact trace_le_unaryTrace_of_six_inequalities hroot hgen ht
    ((isReducedUnary_iff_simplestCubic hroot hint ht ha_tp).mp ha) (hint ▸ Algebra.mem_top) hxne

/-- **Section 2.2 Theorem** (`main.tex:401-403`): every monogenic simplest cubic field
(`𝓞 K = ℤ[θ]`) is unit reducible. Holds for all `t : ℤ` via the reciprocal symmetry
`t ↦ -(t + 3)` when `t < -1`. -/
theorem isUnitReducible_of_adjoin_eq_top (hroot : aeval (θ : K) (simplestCubicPoly t) = 0)
    (hint : Algebra.adjoin ℤ {θ} = ⊤) : IsUnitReducible K := by
  rcases le_or_gt (-1) t with ht | ht
  · exact isUnitReducible_of_adjoin_eq_top_of_neg_one_le hroot hint ht
  · let θ' : 𝓞 K := ((simplestCubicUnit hroot)⁻¹ : (𝓞 K)ˣ)
    have hθ'K : (θ' : K) = (θ : K)⁻¹ := coe_unit_inv (simplestCubicUnit hroot)
    have hroot' : aeval (θ' : K) (simplestCubicPoly (-(t + 3))) = 0 :=
      hθ'K ▸ simplestCubicPoly_aeval_reciprocal hroot
    have hint' : Algebra.adjoin ℤ {θ'} = ⊤ := by
      rw [eq_top_iff, ← hint, Algebra.adjoin_le_iff]; intro w hw; rw [Set.mem_singleton_iff.mp hw]
      have hθ_eq : θ = θ' ^ 2 - ((-(t + 3) : ℤ) : 𝓞 K) * θ' - ((-(t + 3) + 3 : ℤ) : 𝓞 K) := by
        apply RingOfIntegers.coe_injective
        have hinv' := (simplestCubicPoly_aeval_inv hroot').2; rw [hθ'K, inv_inv] at hinv'
        simp only [map_sub, map_pow, map_mul, map_intCast, ← RingOfIntegers.coe_eq_algebraMap, hθ'K]
        exact hinv'.trans (by push_cast; ring)
      have hθ'm : θ' ∈ Algebra.adjoin ℤ {θ'} := Algebra.self_mem_adjoin_singleton ℤ θ'
      rw [hθ_eq]
      exact Subalgebra.sub_mem _ (Subalgebra.sub_mem _ (Subalgebra.pow_mem _ hθ'm 2)
        (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ (-(t + 3))) hθ'm))
        (Subalgebra.algebraMap_mem _ (-(t + 3) + 3))
    exact isUnitReducible_of_adjoin_eq_top_of_neg_one_le hroot' hint' (by omega)

end SimplestCubicReductionAndUnits

end Papers.arxiv_2207_06385
