module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jan Buzek, Junaid Hasan, Jason Liu, Michael Naehrig, and Anthony Vigil, "Finding twin smooth
integers by solving Pell equations", arXiv:2211.04315 (v1), https://arxiv.org/abs/2211.04315.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumberTheory.ClassNumberOne.RealQuadraticGauss
public import PaperLib.NumberTheory.QuadraticOrder.RealClassNumber
public import Papers.arxiv_2211_04315.SmallPrimesAndUnits
public import TauCeti.NumberTheory.NumberField.Quadratic.ClassNumber
public import TauCeti.NumberTheory.NumberField.Quadratic.Model
public import TauCeti.NumberTheory.NumberField.Units.Dirichlet
public import TauCeti.NumberTheory.NumberField.Units.Regulator.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.QuadraticAlgebra
import Mathlib.Tactic.NormNum.RealSqrt
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
import TauCeti.NumberTheory.NumberField.Units.Torsion

/-!
# Real Quadratic Rings of Integers, Dirichlet's Class Number Formula, and Gauss's Conjecture

This module completes the formalization of Section 4 (*Discussion*, lines 527–541) of Jan Buzek,
Junaid Hasan, Jason Liu, Michael Naehrig, and Anthony Vigil, *"Finding twin smooth integers by
solving Pell equations"*, `arXiv:2211.04315v1`, on the canonical number-field carrier
`K = QuadraticAlgebra ℚ (D : ℚ) 0` and its full ring of integers `𝓞 K`:

1. **Embedding `ℤ[√D]` into `𝓞 K` and `D ≢ 1 (mod 4)` unit equivalence**: constructs the injective
   ring homomorphism `zsqrtdToRingOfIntegers : ℤ√D →+* 𝓞 K` and unit embedding
   `zsqrtdUnitsHom : (ℤ√D)ˣ →* (𝓞 K)ˣ`, shows its image consists precisely of units with integer
   coordinates in `ℤ[√D]`, proves `ringOfIntegersUnitsEquivZsqrtd : (𝓞 K)ˣ ≃* (ℤ√D)ˣ` when `D`
   is squarefree with `D % 4 ≠ 1`, bridges to `Pell.Solution₁ D`, and establishes
   `regulator K = Real.log (Pell.fundUnit D)`.
2. **The `D ≡ 1 (mod 4)` half-integer ring of integers and `D = 5` witness**: constructs
   `ringOfIntegersUnitsEquivHalf : (𝓞 K)ˣ ≃* (QuadraticAlgebra ℤ ((D - 1) / 4) 1)ˣ`, proves
   that `u ^ 3` always lies in `ℤ[√D]` for any `u : (𝓞 K)ˣ` when `D % 4 = 1`, and gives the
   concrete `D = 5` witness (`disprove_mod_four_eq_one_unit_int_coords_at_five`) where the
   fundamental unit `ε₅ = (1 + √5) / 2` generates `(𝓞 ℚ(√5))ˣ` modulo `{±1}`, satisfies
   `ε₅ ∉ ℤ[√5]` and `ε₅ ^ 2 ∉ ℤ[√5]`, while `ε₅ ^ 6 = (9, 4)` yields `pellFundSol 5`.
3. **Dirichlet's class number formula**: proves `2 * h_K * R_K = √(discr K) * L(1, χ_{discr K})`
   with `R_K = Real.log ε_K`, specializing to `h_K = L(1, χ_D) * √D / (2 * log ε_K)` when
   `D % 4 = 1` and `h_K = L(1, χ_{4D}) * √D / log ε_D` (no factor `2` in the denominator) when
   `D % 4 ≠ 1`, together with the `D = 2` witness `dirichlet_formula_printed_two_counterexample`.
4. **Gauss's 1801 class number one conjecture**: links the compiled prose statement (`pell-twins`
   line 541) to `NumberField.GaussRealQuadraticClassNumberOneConjecture`, cofinality, and
   witnesses (`D = 2, 5, 10`).

## Main declarations

* `Papers.arxiv_2211_04315.zsqrtdToRingOfIntegers`,
  `Papers.arxiv_2211_04315.zsqrtdUnitsHom`,
  `Papers.arxiv_2211_04315.ringOfIntegersUnitsEquivZsqrtd`,
  `Papers.arxiv_2211_04315.pellSolutionOfRingOfIntegersUnit`,
  `Papers.arxiv_2211_04315.fundUnitOfModFourNeOne`,
  `Papers.arxiv_2211_04315.closure_fundUnitOfModFourNeOne_sup_torsion_eq_top`, and
  `Papers.arxiv_2211_04315.regulator_eq_log_fundUnit_of_mod_four_ne_one`.
* `Papers.arxiv_2211_04315.ringOfIntegersUnitsEquivHalf`,
  `Papers.arxiv_2211_04315.exists_int_coords_pow_three_of_mod_four_eq_one`, and
  `Papers.arxiv_2211_04315.disprove_mod_four_eq_one_unit_int_coords_at_five`.
* `Papers.arxiv_2211_04315.exists_fundamentalUnit_regulator`,
  `Papers.arxiv_2211_04315.dirichlet_classNumber_formula_quadratic`,
  `Papers.arxiv_2211_04315.dirichlet_classNumber_formula_mod_four_eq_one`,
  `Papers.arxiv_2211_04315.dirichlet_classNumber_formula_mod_four_ne_one`, and
  `Papers.arxiv_2211_04315.dirichlet_formula_printed_two_counterexample`.
* `Papers.arxiv_2211_04315.gauss_conjecture_equiv_paper_statement`.

## Source correspondence

Corresponds to `pell-twins.tex` (`arXiv:2211.04315v1`),
Section 4 (*Discussion*), lines 527–541.

## Formalization Notes

* At `pell-twins.tex:527`, writing `ε_D = t + u √D` (`t, u ∈ ℤ`) as the fundamental unit of the
  ring of integers of `ℚ(√D)` requires `D ≢ 1 (mod 4)`: when `D ≡ 1 (mod 4)` (for instance
  `D = 5`), the full ring of integers is `ℤ[(1 + √D) / 2]` and `ε₅ = (1 + √5) / 2 ∉ ℤ[√5]`
  (`disprove_mod_four_eq_one_unit_int_coords_at_five`).
* At `pell-twins.tex:531`, Dirichlet's class number formula is printed as
  `h(D) = L(χ, 1) * √D / (2 * log ε_D)`. Since `discr (ℚ(√D)) = D` for squarefree `D ≡ 1 (mod 4)`
  and `4 * D` for squarefree `D ≢ 1 (mod 4)`, the factor `2` in the denominator cancels in the
  latter case (`dirichlet_classNumber_formula_mod_four_ne_one`,
  `dirichlet_formula_printed_two_counterexample`).
-/

public section

namespace Papers.arxiv_2211_04315

open NumberField
open TauCeti.Multiquadratic (fundamentalDiscriminantChar isFundamentalDiscr_discr)

/-! ### Real Infinite Place, Unit Rank, and Fundamental Units -/

section EmbeddingsAndRank

/-- The distinguished real embedding `a + b ω ↦ a + b √D` of `QuadraticAlgebra ℚ (D : ℚ) 0`
into `ℝ` for `D ≥ 0`. -/
noncomputable def realAlgHom {D : ℤ} (hD : 0 ≤ D) :
    QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] ℝ :=
  QuadraticAlgebra.lift ⟨Real.sqrt (D : ℝ), by
    rw [Real.mul_self_sqrt (by exact_mod_cast hD : (0 : ℝ) ≤ D)]
    simp [Algebra.smul_def]⟩

/-- Coordinate formula for `realAlgHom`. -/
theorem realAlgHom_apply {D : ℤ} (hD : 0 ≤ D) (z : QuadraticAlgebra ℚ (D : ℚ) 0) :
    realAlgHom hD z = (z.re : ℝ) + (z.im : ℝ) * Real.sqrt (D : ℝ) := by
  have hmk : z = z.re • (1 : QuadraticAlgebra ℚ (D : ℚ) 0) +
      z.im • QuadraticAlgebra.omega := by
    ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have hω : realAlgHom hD QuadraticAlgebra.omega = Real.sqrt (D : ℝ) := by
    simp [realAlgHom]
  conv_lhs => rw [hmk]
  rw [map_add, map_smul, map_smul, map_one, hω, Algebra.smul_def, Algebra.smul_def, mul_one]
  rfl

/-- The real infinite place of `QuadraticAlgebra ℚ (D : ℚ) 0` induced by `realAlgHom`. -/
noncomputable def realInfinitePlace {D : ℤ} (hD : 0 ≤ D) [Fact (¬ IsSquare D)] :
    InfinitePlace (QuadraticAlgebra ℚ (D : ℚ) 0) :=
  InfinitePlace.mk (Complex.ofRealHom.comp (realAlgHom hD).toRingHom)

/-- `realInfinitePlace` is a real place. -/
theorem isReal_realInfinitePlace {D : ℤ} (hD : 0 ≤ D) [Fact (¬ IsSquare D)] :
    (realInfinitePlace hD).IsReal := by
  rw [realInfinitePlace, InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff]
  ext x
  simp

/-- Valuation formula for `realInfinitePlace`: `realInfinitePlace hD z = |realAlgHom hD z|`. -/
theorem realInfinitePlace_apply {D : ℤ} (hD : 0 ≤ D) [Fact (¬ IsSquare D)]
    (z : QuadraticAlgebra ℚ (D : ℚ) 0) :
    realInfinitePlace hD z = |realAlgHom hD z| := by
  rw [realInfinitePlace, InfinitePlace.apply]
  simp [Real.norm_eq_abs]

/-- For every non-square `D ≥ 0`, the unit rank of `QuadraticAlgebra ℚ (D : ℚ) 0` is `1`. -/
private theorem rank_quadraticAlgebra_eq_one {D : ℤ} (hD : 0 ≤ D) [Fact (¬ IsSquare D)] :
    NumberField.Units.rank (QuadraticAlgebra ℚ (D : ℚ) 0) = 1 :=
  NumberField.Units.rank_eq_one_of_finrank_eq_two_of_isReal
    (QuadraticAlgebra.finrank_eq_two (D : ℚ) 0) (isReal_realInfinitePlace hD)

/-- For every squarefree non-square `D ≥ 2`, `0 < NumberField.discr (QuadraticAlgebra ℚ D 0)`. -/
theorem discr_quadraticAlgebra_pos {D : ℤ} (hD : 2 ≤ D) (hsf : Squarefree D)
    [Fact (¬ IsSquare D)] :
    0 < NumberField.discr (QuadraticAlgebra ℚ (D : ℚ) 0) := by
  by_cases hd4 : D % 4 = 1
  · rw [QuadraticAlgebra.discr_eq_of_mod_four_eq_one hsf hd4]
    omega
  · rw [QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one hsf hd4]
    omega

private theorem neg_one_mem_torsion (L : Type*) [Field L] [NumberField L] :
    (-1 : (𝓞 L)ˣ) ∈ NumberField.Units.torsion L :=
  (NumberField.Units.mem_torsion L).mpr fun w ↦ by
    change w.1 ((algebraMap (𝓞 L) L) ↑(-1 : (𝓞 L)ˣ)) = 1
    rw [Units.val_neg, Units.val_one, map_neg, map_one, AbsoluteValue.map_neg, map_one]

private theorem coe_zpow_ringOfIntegers_unit (L : Type*) [Field L]
    (u : (𝓞 L)ˣ) (n : ℤ) :
    (((u ^ n : (𝓞 L)ˣ) : 𝓞 L) : L) = ((u : 𝓞 L) : L) ^ n := by
  let f : (𝓞 L)ˣ →* Lˣ := Units.map (algebraMap (𝓞 L) L).toMonoidHom
  have h1 : (((u ^ n : (𝓞 L)ˣ) : 𝓞 L) : L) = ((f (u ^ n) : Lˣ) : L) := by
    rw [RingOfIntegers.coe_eq_algebraMap]
    rfl
  rw [h1, map_zpow, Units.val_zpow_eq_zpow_val]
  simp [f, RingOfIntegers.coe_eq_algebraMap]

/-- Regulator of `QuadraticAlgebra ℚ (D : ℚ) 0` expressed as `Real.log (realAlgHom _ u)` for any
fundamental generator `u` with `1 < realAlgHom _ u`. -/
theorem regulator_eq_log_of_closure_sup_torsion {D : ℤ} (hD : 0 ≤ D) [Fact (¬ IsSquare D)]
    (u : (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ)
    (hu : Subgroup.closure {u} ⊔ NumberField.Units.torsion (QuadraticAlgebra ℚ (D : ℚ) 0) = ⊤)
    (hgt : 1 < realAlgHom hD ((u : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) :
      QuadraticAlgebra ℚ (D : ℚ) 0)) :
    NumberField.Units.regulator (QuadraticAlgebra ℚ (D : ℚ) 0) =
      Real.log (realAlgHom hD ((u : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) :
        QuadraticAlgebra ℚ (D : ℚ) 0)) := by
  let w := realInfinitePlace hD (D := D)
  have hreal : w.IsReal := isReal_realInfinitePlace hD
  have hw_pos : 0 < realAlgHom hD ((u : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) :
      QuadraticAlgebra ℚ (D : ℚ) 0) :=
    zero_lt_one.trans hgt
  have hw_eq : w u = realAlgHom hD ((u : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) :
      QuadraticAlgebra ℚ (D : ℚ) 0) := by
    rw [realInfinitePlace_apply, abs_of_pos hw_pos]
  have hreg := TauCeti.NumberField.Units.regulator_eq_mult_log_of_rank_eq_one
    (rank_quadraticAlgebra_eq_one hD) u hu w (by rw [hw_eq]; exact hgt)
  rw [hreal.mult_eq_one, Nat.cast_one, one_mul, hw_eq] at hreg
  exact hreg

/-- Existence of a fundamental unit `ε_K : (𝓞 (QuadraticAlgebra ℚ D 0))ˣ` with real embedding
`> 1` whose logarithm equals `NumberField.Units.regulator K`. -/
theorem exists_fundamentalUnit_regulator {D : ℤ} (hD : 0 ≤ D) [Fact (¬ IsSquare D)] :
    ∃ ε : (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ,
      Subgroup.closure {ε} ⊔ NumberField.Units.torsion (QuadraticAlgebra ℚ (D : ℚ) 0) = ⊤ ∧
      1 < realAlgHom hD ((ε : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) :
        QuadraticAlgebra ℚ (D : ℚ) 0) ∧
      NumberField.Units.regulator (QuadraticAlgebra ℚ (D : ℚ) 0) =
        Real.log (realAlgHom hD ((ε : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) :
          QuadraticAlgebra ℚ (D : ℚ) 0)) := by
  set K := QuadraticAlgebra ℚ (D : ℚ) 0
  have hrank := rank_quadraticAlgebra_eq_one hD
  obtain ⟨g₀, hg₀⟩ := NumberField.Units.exists_closure_sup_torsion_eq_top_of_rank_eq_one hrank
  let φ := realAlgHom hD (D := D)
  have hg₀_ntor : g₀ ∉ NumberField.Units.torsion K := by
    intro hmem
    have htop : NumberField.Units.torsion K = ⊤ := by
      rw [← hg₀]
      symm
      rw [sup_eq_right, Subgroup.closure_le]
      exact Set.singleton_subset_iff.mpr hmem
    let i0 : Fin (NumberField.Units.rank K) := ⟨0, by rw [hrank]; decide⟩
    have heq_tor : (NumberField.Units.fundSystem K i0 : (𝓞 K)ˣ) ∈ NumberField.Units.torsion K :=
      htop ▸ Subgroup.mem_top _
    exact NumberField.Units.fundSystem_notMem_torsion (K := K) i0 heq_tor
  have hφ_ne : φ ((g₀ : 𝓞 K) : K) ≠ 1 ∧ φ ((g₀ : 𝓞 K) : K) ≠ -1 := by
    constructor <;> intro h <;> apply hg₀_ntor
    · have hg1 : g₀ = 1 := Units.ext (RingOfIntegers.coe_injective
        (φ.injective (h.trans (map_one φ).symm)))
      exact hg1 ▸ one_mem _
    · have hgm1 : g₀ = -1 := Units.ext (RingOfIntegers.coe_injective (φ.injective (by
        simpa [map_neg, map_one] using h)))
      exact hgm1 ▸ neg_one_mem_torsion K
  have hφ_nz : φ ((g₀ : 𝓞 K) : K) ≠ 0 := by
    intro h
    have hzero : ((g₀ : 𝓞 K) : K) = 0 := φ.injective (h.trans (map_zero φ).symm)
    have hzero_alg : algebraMap (𝓞 K) K (g₀ : 𝓞 K) = algebraMap (𝓞 K) K 0 := by
      rw [← RingOfIntegers.coe_eq_algebraMap, map_zero]
      exact hzero
    exact Units.ne_zero g₀ (RingOfIntegers.coe_injective hzero_alg)
  let sgn : (𝓞 K)ˣ := if 0 < φ ((g₀ : 𝓞 K) : K) then 1 else -1
  let g₁ : (𝓞 K)ˣ := sgn * g₀
  have hg₁_pos : 0 < φ ((g₁ : 𝓞 K) : K) := by
    dsimp only [g₁, sgn]
    split_ifs with h
    · simpa using h
    · rw [Units.val_mul, Units.val_neg, Units.val_one, neg_one_mul,
        RingOfIntegers.coe_eq_algebraMap, map_neg, ← RingOfIntegers.coe_eq_algebraMap, map_neg]
      linarith [lt_of_le_of_ne (not_lt.mp h) hφ_nz]
  have hg₁_ne1 : φ ((g₁ : 𝓞 K) : K) ≠ 1 := by
    dsimp only [g₁, sgn]
    split_ifs with h
    · simpa using hφ_ne.1
    · intro heq
      apply hφ_ne.2
      rw [Units.val_mul, Units.val_neg, Units.val_one, neg_one_mul,
        RingOfIntegers.coe_eq_algebraMap, map_neg, ← RingOfIntegers.coe_eq_algebraMap, map_neg]
        at heq
      linarith
  let ε : (𝓞 K)ˣ := if 1 < φ ((g₁ : 𝓞 K) : K) then g₁ else g₁⁻¹
  have hε_gt : 1 < φ ((ε : 𝓞 K) : K) := by
    dsimp only [ε]
    split_ifs with h
    · exact h
    · have hlt : φ ((g₁ : 𝓞 K) : K) < 1 := lt_of_le_of_ne (not_lt.mp h) hg₁_ne1
      have hmul : φ ((g₁ : 𝓞 K) : K) * φ (((g₁⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
        rw [← map_mul, RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap,
          ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, map_one]
      have hdiv : φ (((g₁⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 / φ ((g₁ : 𝓞 K) : K) :=
        eq_one_div_of_mul_eq_one_right hmul
      rw [hdiv]
      exact one_lt_one_div hg₁_pos hlt
  have hε_gen : Subgroup.closure {ε} ⊔ NumberField.Units.torsion K = ⊤ := by
    have hsgn_tor : sgn ∈ NumberField.Units.torsion K := by
      dsimp only [sgn]
      split_ifs
      · exact one_mem _
      · exact neg_one_mem_torsion K
    have hg₁_gen : Subgroup.closure {g₁} ⊔ NumberField.Units.torsion K = ⊤ := by
      rw [← hg₀]
      apply le_antisymm
      · refine sup_le ?_ le_sup_right
        rw [Subgroup.closure_le]
        intro x hx
        rw [Set.mem_singleton_iff.mp hx]
        exact mul_mem (Subgroup.mem_sup_right hsgn_tor)
          (Subgroup.mem_sup_left (Subgroup.subset_closure (Set.mem_singleton _)))
      · refine sup_le ?_ le_sup_right
        rw [Subgroup.closure_le]
        intro x hx
        rw [Set.mem_singleton_iff.mp hx]
        have : g₀ = sgn⁻¹ * g₁ := by
          dsimp only [g₁]
          rw [← mul_assoc, inv_mul_cancel, one_mul]
        rw [this]
        exact mul_mem (Subgroup.mem_sup_right (inv_mem hsgn_tor))
          (Subgroup.mem_sup_left (Subgroup.subset_closure (Set.mem_singleton _)))
    rw [← hg₁_gen]
    dsimp only [ε]
    split_ifs
    · rfl
    · congr 1
      ext x
      simp [Subgroup.mem_closure_singleton]
  exact ⟨ε, hε_gen, hε_gt, regulator_eq_log_of_closure_sup_torsion hD ε hε_gen hε_gt⟩

end EmbeddingsAndRank

/-! ### Canonical Order Embedding `ℤ[√D] →+* 𝓞 K` and `D ≢ 1 (mod 4)` Unit Equivalence -/

section ZsqrtdEmbedding

/-- Canonical injective ring homomorphism `ℤ√D →+* 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)` for any
non-square `D : ℤ`, realizing `ℤ[√D]` as an order inside `𝓞 (ℚ(√D))`. -/
noncomputable def zsqrtdToRingOfIntegers (D : ℤ) [Fact (¬ IsSquare D)] :
    ℤ√D →+* 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0) :=
  let φ : ℤ√D →+* QuadraticAlgebra ℚ (D : ℚ) 0 :=
    (QuadraticAlgebra.baseChange ℚ D 0).toRingHom.comp (zsqrtdEquivQuadraticAlgebra D).toRingHom
  φ.codRestrict (integralClosure ℤ (QuadraticAlgebra ℚ (D : ℚ) 0)) fun z ↦ by
    have hω_int : IsIntegral ℤ (QuadraticAlgebra.omega : QuadraticAlgebra ℚ (D : ℚ) 0) := by
      refine ⟨Polynomial.X ^ 2 - Polynomial.C D, Polynomial.monic_X_pow_sub_C D (by decide), ?_⟩
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
      ext <;> simp [sq]
    have hφ : φ z = (⟨(z.re : ℚ), (z.im : ℚ)⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) := by
      change QuadraticAlgebra.mapRingHom (algebraMap ℤ ℚ) D 0
        (zsqrtdEquivQuadraticAlgebra D z) = _
      ext <;> simp [QuadraticAlgebra.mapRingHom]
    have hz : (⟨(z.re : ℚ), (z.im : ℚ)⟩ : QuadraticAlgebra ℚ (D : ℚ) 0) =
        algebraMap ℤ (QuadraticAlgebra ℚ (D : ℚ) 0) z.re +
          algebraMap ℤ (QuadraticAlgebra ℚ (D : ℚ) 0) z.im * QuadraticAlgebra.omega := by
      ext <;> simp
    rw [hφ, hz]
    exact IsIntegral.add isIntegral_algebraMap (IsIntegral.mul isIntegral_algebraMap hω_int)

/-- Value of `zsqrtdToRingOfIntegers` inside `QuadraticAlgebra ℚ (D : ℚ) 0`. -/
theorem coe_zsqrtdToRingOfIntegers (D : ℤ) [Fact (¬ IsSquare D)] (z : ℤ√D) :
    ((zsqrtdToRingOfIntegers D z : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) :
        QuadraticAlgebra ℚ (D : ℚ) 0) =
      ⟨(z.re : ℚ), (z.im : ℚ)⟩ := by
  change QuadraticAlgebra.mapRingHom (algebraMap ℤ ℚ) D 0
    (zsqrtdEquivQuadraticAlgebra D z) = _
  ext <;> simp [QuadraticAlgebra.mapRingHom]

/-- `zsqrtdToRingOfIntegers D` is injective. -/
theorem zsqrtdToRingOfIntegers_injective (D : ℤ) [Fact (¬ IsSquare D)] :
    Function.Injective (zsqrtdToRingOfIntegers D) := by
  intro x y hxy
  have hcoe := congrArg (fun a : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0) ↦
    (a : QuadraticAlgebra ℚ (D : ℚ) 0)) hxy
  rw [coe_zsqrtdToRingOfIntegers, coe_zsqrtdToRingOfIntegers] at hcoe
  have hre : x.re = y.re := Int.cast_injective (congrArg QuadraticAlgebra.re hcoe)
  have him : x.im = y.im := Int.cast_injective (congrArg QuadraticAlgebra.im hcoe)
  ext <;> assumption

/-- Induced injective group homomorphism `(ℤ√D)ˣ →* (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ`. -/
noncomputable def zsqrtdUnitsHom (D : ℤ) [Fact (¬ IsSquare D)] :
    (ℤ√D)ˣ →* (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ :=
  Units.map (zsqrtdToRingOfIntegers D).toMonoidHom

/-- `zsqrtdUnitsHom D` is injective. -/
theorem zsqrtdUnitsHom_injective (D : ℤ) [Fact (¬ IsSquare D)] :
    Function.Injective (zsqrtdUnitsHom D) := by
  intro u v huv
  apply Units.ext
  exact zsqrtdToRingOfIntegers_injective D (congrArg Units.val huv)

/-- Characterization of the image of `zsqrtdUnitsHom D` inside `(𝓞 K)ˣ`: a unit lies in
`(ℤ√D)ˣ` if and only if its coordinates in `QuadraticAlgebra ℚ (D : ℚ) 0` are integers. -/
theorem mem_range_zsqrtdUnitsHom_iff (D : ℤ) [Fact (¬ IsSquare D)]
    (u : (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ) :
    u ∈ Set.range (zsqrtdUnitsHom D) ↔
      ∃ t v : ℤ, ((u : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) :
        QuadraticAlgebra ℚ (D : ℚ) 0) = ⟨(t : ℚ), (v : ℚ)⟩ := by
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨(w : ℤ√D).re, (w : ℤ√D).im, ?_⟩
    exact coe_zsqrtdToRingOfIntegers D (w : ℤ√D)
  · rintro ⟨t, v, huv⟩
    set K := QuadraticAlgebra ℚ (D : ℚ) 0
    have hnorm_u : Algebra.norm ℤ (u : 𝓞 K) = 1 ∨ Algebra.norm ℤ (u : 𝓞 K) = -1 :=
      Int.isUnit_iff.mp (u.isUnit.map (Algebra.norm ℤ : 𝓞 K →* ℤ))
    have hnorm_q : QuadraticAlgebra.norm ((u : 𝓞 K) : K) = (Algebra.norm ℤ (u : 𝓞 K) : ℚ) := by
      rw [← Algebra.norm_quadraticAlgebra_apply, Algebra.coe_norm_int]
    rw [huv, QuadraticAlgebra.norm_def] at hnorm_q
    simp only [zero_mul, add_zero] at hnorm_q
    have hnorm_tv : t ^ 2 - D * v ^ 2 = 1 ∨ t ^ 2 - D * v ^ 2 = -1 := by
      have hq : ((t ^ 2 - D * v ^ 2 : ℤ) : ℚ) = (Algebra.norm ℤ (u : 𝓞 K) : ℚ) := by
        push_cast
        linarith [hnorm_q]
      rcases hnorm_u with h1 | hm1
      · left; rw [h1] at hq; exact_mod_cast hq
      · right; rw [hm1] at hq; exact_mod_cast hq
    let w0 : ℤ√D := ⟨t, v⟩
    have hw_unit : IsUnit w0 :=
      Zsqrtd.isUnit_iff_isSignedPellSolution.mpr (Pell.isSignedPellSolution_iff.mpr hnorm_tv)
    refine ⟨hw_unit.unit, Units.ext (RingOfIntegers.coe_injective ?_)⟩
    change ((zsqrtdToRingOfIntegers D w0 : 𝓞 K) : K) = ((u : 𝓞 K) : K)
    rw [coe_zsqrtdToRingOfIntegers, huv]

end ZsqrtdEmbedding

section ModFourNeOneUnits

/-- Group isomorphism `(𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ ≃* (ℤ√D)ˣ` when `D` is squarefree
with `D % 4 ≠ 1`. -/
noncomputable def ringOfIntegersUnitsEquivZsqrtd {D : ℤ} [Fact (¬ IsSquare D)]
    (hsf : Squarefree D) (hd4 : D % 4 ≠ 1) :
    (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ ≃* (ℤ√D)ˣ :=
  (Units.mapEquiv (QuadraticAlgebra.ringOfIntegersEquiv hsf hd4).toMulEquiv).trans
    (Units.mapEquiv (zsqrtdEquivQuadraticAlgebra D).symm.toMulEquiv)

/-- Forward coordinate formulas for `ringOfIntegersUnitsEquivZsqrtd`. -/
theorem coe_ringOfIntegersUnitsEquivZsqrtd_apply {D : ℤ} [Fact (¬ IsSquare D)]
    (hsf : Squarefree D) (hd4 : D % 4 ≠ 1)
    (u : (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ) :
    (((ringOfIntegersUnitsEquivZsqrtd hsf hd4 u : (ℤ√D)ˣ) : ℤ√D).re : ℚ) =
        ((u : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : QuadraticAlgebra ℚ (D : ℚ) 0).re ∧
      (((ringOfIntegersUnitsEquivZsqrtd hsf hd4 u : (ℤ√D)ˣ) : ℤ√D).im : ℚ) =
        ((u : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : QuadraticAlgebra ℚ (D : ℚ) 0).im := by
  have hre : ((ringOfIntegersUnitsEquivZsqrtd hsf hd4 u : (ℤ√D)ˣ) : ℤ√D).re =
      ((zsqrtdEquivQuadraticAlgebra D).symm
        (QuadraticAlgebra.ringOfIntegersEquiv hsf hd4 (u : 𝓞 _))).re := by
    unfold ringOfIntegersUnitsEquivZsqrtd
    rfl
  have him : ((ringOfIntegersUnitsEquivZsqrtd hsf hd4 u : (ℤ√D)ˣ) : ℤ√D).im =
      ((zsqrtdEquivQuadraticAlgebra D).symm
        (QuadraticAlgebra.ringOfIntegersEquiv hsf hd4 (u : 𝓞 _))).im := by
    unfold ringOfIntegersUnitsEquivZsqrtd
    rfl
  rw [hre, him, zsqrtdEquivQuadraticAlgebra_symm_apply_re,
    zsqrtdEquivQuadraticAlgebra_symm_apply_im, QuadraticAlgebra.ringOfIntegersEquiv_apply_re,
    QuadraticAlgebra.ringOfIntegersEquiv_apply_im]
  exact ⟨rfl, rfl⟩

/-- Inverse evaluation of `ringOfIntegersUnitsEquivZsqrtd` inside `QuadraticAlgebra ℚ (D : ℚ) 0`. -/
theorem coe_ringOfIntegersUnitsEquivZsqrtd_symm_apply {D : ℤ} [Fact (¬ IsSquare D)]
    (hsf : Squarefree D) (hd4 : D % 4 ≠ 1) (v : (ℤ√D)ˣ) :
    (((ringOfIntegersUnitsEquivZsqrtd hsf hd4).symm v :
        𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : QuadraticAlgebra ℚ (D : ℚ) 0) =
      ⟨((v : ℤ√D).re : ℚ), ((v : ℤ√D).im : ℚ)⟩ := by
  have hsymm : ((ringOfIntegersUnitsEquivZsqrtd hsf hd4).symm v :
      𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) =
      (QuadraticAlgebra.ringOfIntegersEquiv hsf hd4).symm
        (zsqrtdEquivQuadraticAlgebra D (v : ℤ√D)) := by
    unfold ringOfIntegersUnitsEquivZsqrtd
    rfl
  rw [hsymm, QuadraticAlgebra.ringOfIntegersEquiv_symm_apply_coe]
  ext <;> simp

/-- Mapping `-1 : (ℤ√D)ˣ` under `(ringOfIntegersUnitsEquivZsqrtd hsf hd4).symm` gives `-1`. -/
theorem ringOfIntegersUnitsEquivZsqrtd_symm_neg_one {D : ℤ} [Fact (¬ IsSquare D)]
    (hsf : Squarefree D) (hd4 : D % 4 ≠ 1) :
    (ringOfIntegersUnitsEquivZsqrtd hsf hd4).symm (-1) = -1 := by
  apply Units.ext
  apply RingOfIntegers.coe_injective
  change (((ringOfIntegersUnitsEquivZsqrtd hsf hd4).symm (-1) :
      𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : QuadraticAlgebra ℚ (D : ℚ) 0) =
    ((-1 : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : QuadraticAlgebra ℚ (D : ℚ) 0)
  rw [coe_ringOfIntegersUnitsEquivZsqrtd_symm_apply]
  ext <;> simp [RingOfIntegers.coe_eq_algebraMap, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

/-- Map any unit `u : (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ` (`D` squarefree, `D % 4 ≠ 1`) to a
Pell solution in `Pell.Solution₁ D`. -/
noncomputable def pellSolutionOfRingOfIntegersUnit {D : ℤ} [Fact (¬ IsSquare D)]
    (hsf : Squarefree D) (hd4 : D % 4 ≠ 1)
    (u : (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ) : Pell.Solution₁ D :=
  pellSolutionOfUnit (ringOfIntegersUnitsEquivZsqrtd hsf hd4 u)

/-- Definitional equation for `pellSolutionOfRingOfIntegersUnit`. -/
theorem pellSolutionOfRingOfIntegersUnit_def {D : ℤ} [Fact (¬ IsSquare D)]
    (hsf : Squarefree D) (hd4 : D % 4 ≠ 1)
    (u : (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ) :
    pellSolutionOfRingOfIntegersUnit hsf hd4 u =
      pellSolutionOfUnit (ringOfIntegersUnitsEquivZsqrtd hsf hd4 u) := by
  rfl

/-- The canonical fundamental unit of `(𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ` for squarefree
`D ≥ 2` with `D % 4 ≠ 1`. -/
noncomputable def fundUnitOfModFourNeOne {D : ℤ} (hD : 2 ≤ D) (hsf : Squarefree D)
    (hd4 : D % 4 ≠ 1) [Fact (¬ IsSquare D)] :
    (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ :=
  (ringOfIntegersUnitsEquivZsqrtd hsf hd4).symm (Pell.isUnit_fundZsqrtd hD Fact.out).unit

/-- Under `realAlgHom`, `fundUnitOfModFourNeOne` equals `Pell.fundUnit D > 1`. -/
theorem realAlgHom_fundUnitOfModFourNeOne {D : ℤ} (hD : 2 ≤ D) (hsf : Squarefree D)
    (hd4 : D % 4 ≠ 1) [Fact (¬ IsSquare D)] :
    realAlgHom (by omega : 0 ≤ D)
        ((fundUnitOfModFourNeOne hD hsf hd4 : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) :
          QuadraticAlgebra ℚ (D : ℚ) 0) =
      Pell.fundUnit D := by
  unfold fundUnitOfModFourNeOne
  rw [coe_ringOfIntegersUnitsEquivZsqrtd_symm_apply, realAlgHom_apply]
  have hre : ((Pell.isUnit_fundZsqrtd hD (Fact.out : ¬ IsSquare D)).unit : ℤ√D).re =
      Pell.fundX D := Pell.re_fundZsqrtd D
  have him : ((Pell.isUnit_fundZsqrtd hD (Fact.out : ¬ IsSquare D)).unit : ℤ√D).im =
      Pell.fundY D := Pell.im_fundZsqrtd D
  rw [hre, him, Pell.fundUnit_def]
  simp

/-- Applying `pellSolutionOfRingOfIntegersUnit` to `fundUnitOfModFourNeOne` gives the fundamental
solution `pellFundSol D` of `x ^ 2 - D * y ^ 2 = 1`. -/
theorem pellSolutionOfRingOfIntegersUnit_fundUnit {D : ℤ} (hD : 2 ≤ D) (hsf : Squarefree D)
    (hd4 : D % 4 ≠ 1) [Fact (¬ IsSquare D)] :
    pellSolutionOfRingOfIntegersUnit hsf hd4 (fundUnitOfModFourNeOne hD hsf hd4) =
      pellFundSol D (by omega) Fact.out := by
  rw [pellSolutionOfRingOfIntegersUnit_def, fundUnitOfModFourNeOne, MulEquiv.apply_symm_apply]
  exact pellSolutionOfFundUnit_eq_pellFundSol hD Fact.out

private theorem exists_zpow_zsqrtd_unit {D : ℤ} (hD : 2 ≤ D) (hsq : ¬ IsSquare D)
    (v : (ℤ√D)ˣ) :
    ∃ s ∈ ({(1 : (ℤ√D)ˣ), -1} : Set (ℤ√D)ˣ), ∃ k : ℤ,
      v = s * (Pell.isUnit_fundZsqrtd hD hsq).unit ^ k := by
  let u₀ : (ℤ√D)ˣ := (Pell.isUnit_fundZsqrtd hD hsq).unit
  have hu₀_val : (u₀ : ℤ√D) = Pell.fundZsqrtd D := rfl
  have hnorm : (v : ℤ√D).re ^ 2 - D * (v : ℤ√D).im ^ 2 = 1 ∨
      (v : ℤ√D).re ^ 2 - D * (v : ℤ√D).im ^ 2 = -1 :=
    zsqrtd_unit_norm_eq_one_or_neg_one v
  by_cases him0 : (v : ℤ√D).im = 0
  · have hre_sq : (v : ℤ√D).re ^ 2 = 1 := by
      rcases hnorm with h | h <;> rw [him0] at h
      · linarith
      · exfalso
        have : 0 ≤ (v : ℤ√D).re ^ 2 := sq_nonneg _
        linarith
    rcases sq_eq_one_iff.mp hre_sq with h1 | hm1
    · refine ⟨1, Or.inl rfl, 0, ?_⟩
      apply Units.ext
      ext <;> simp [h1, him0]
    · refine ⟨-1, Or.inr rfl, 0, ?_⟩
      apply Units.ext
      ext <;> simp [hm1, him0]
  · have hre0 : (v : ℤ√D).re ≠ 0 := by
      intro h0
      have him_pos : 0 < (v : ℤ√D).im ^ 2 := sq_pos_iff.mpr him0
      rcases hnorm with h | h <;> rw [h0] at h <;> nlinarith
    have pow_pos_eq : ∀ w : (ℤ√D)ˣ, 1 ≤ (w : ℤ√D).re → 1 ≤ (w : ℤ√D).im →
        ∃ k : ℕ, w = u₀ ^ k := fun w hwr hwi ↦ by
      have hw_sol : Pell.IsSignedPellSolution D (w : ℤ√D).re (w : ℤ√D).im :=
        Pell.isSignedPellSolution_iff.mpr (zsqrtd_unit_norm_eq_one_or_neg_one w)
      obtain ⟨k, _, hkx, hky⟩ :=
        (Pell.isSignedPellSolution_pos_iff_exists_pell hD hsq).mp ⟨hwr, hwi, hw_sol⟩
      refine ⟨k, Units.ext ?_⟩
      rw [Units.val_pow_eq_pow_val, hu₀_val]
      ext
      · exact hkx.trans (Pell.pellX_def D k).symm
      · exact hky.trans (Pell.pellY_def D k).symm
    let ε : (ℤ√D)ˣ := if 0 < (v : ℤ√D).re then 1 else -1
    have hε_mem : ε ∈ ({(1 : (ℤ√D)ˣ), -1} : Set (ℤ√D)ˣ) := by
      dsimp only [ε]; split_ifs <;> simp
    have hε_sq : ε * ε = 1 := by
      dsimp only [ε]; split_ifs <;> simp
    let w : (ℤ√D)ˣ := ε * v
    have hv_eq_w : v = ε * w := by
      dsimp only [w]
      rw [← mul_assoc, hε_sq, one_mul]
    have hw_re : 1 ≤ (w : ℤ√D).re := by
      dsimp only [w, ε]
      split_ifs with h <;> simp <;> omega
    rcases lt_trichotomy (w : ℤ√D).im 0 with hwi_neg | hwi_zero | hwi_pos
    · let c : ℤ√D := ⟨(w : ℤ√D).re, -(w : ℤ√D).im⟩
      have hwc_re : (w : ℤ√D) * c = ⟨(w : ℤ√D).re ^ 2 - D * (w : ℤ√D).im ^ 2, 0⟩ := by
        ext <;> simp [c] <;> ring
      rcases zsqrtd_unit_norm_eq_one_or_neg_one w with hw1 | hwm1
      · have hwc_one : (w : ℤ√D) * c = 1 := by rw [hwc_re, hw1]; rfl
        have hw_inv : (w⁻¹ : (ℤ√D)ˣ).1 = c := by
          calc (w⁻¹ : (ℤ√D)ˣ).1
              = (w⁻¹ : (ℤ√D)ˣ).1 * ((w : ℤ√D) * c) := by rw [hwc_one, mul_one]
            _ = ((w⁻¹ : (ℤ√D)ˣ).1 * (w : ℤ√D)) * c := (mul_assoc _ _ _).symm
            _ = c := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
        have hw1_re : 1 ≤ (w⁻¹ : (ℤ√D)ˣ).1.re := by rw [hw_inv]; exact hw_re
        have hw1_im : 1 ≤ (w⁻¹ : (ℤ√D)ˣ).1.im := by rw [hw_inv]; dsimp [c]; omega
        obtain ⟨k, hk⟩ := pow_pos_eq w⁻¹ hw1_re hw1_im
        refine ⟨ε, hε_mem, -(k : ℤ), ?_⟩
        rw [hv_eq_w, show w = (w⁻¹)⁻¹ from (inv_inv w).symm, hk, zpow_neg, zpow_natCast]
      · have hwc_neg : (w : ℤ√D) * c = -1 := by rw [hwc_re, hwm1]; rfl
        have hw_neg_inv : ((-w⁻¹ : (ℤ√D)ˣ) : ℤ√D) = c := by
          calc ((-w⁻¹ : (ℤ√D)ˣ) : ℤ√D)
              = ((-w⁻¹ : (ℤ√D)ˣ) : ℤ√D) * (-((w : ℤ√D) * c)) := by
                rw [hwc_neg, neg_neg, mul_one]
            _ = ((w⁻¹ : (ℤ√D)ˣ).1 * (w : ℤ√D)) * c := by
              rw [Units.val_neg]; ring
            _ = c := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
        have hw1_re : 1 ≤ (-w⁻¹ : (ℤ√D)ˣ).1.re := by rw [hw_neg_inv]; exact hw_re
        have hw1_im : 1 ≤ (-w⁻¹ : (ℤ√D)ˣ).1.im := by rw [hw_neg_inv]; dsimp [c]; omega
        obtain ⟨k, hk⟩ := pow_pos_eq (-w⁻¹) hw1_re hw1_im
        let ε' : (ℤ√D)ˣ := -ε
        have hε'_mem : ε' ∈ ({(1 : (ℤ√D)ˣ), -1} : Set (ℤ√D)ˣ) := by
          dsimp only [ε']
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hε_mem ⊢
          rcases hε_mem with h1 | h2 <;> [rw [h1]; rw [h2]] <;> norm_num
        refine ⟨ε', hε'_mem, -(k : ℤ), ?_⟩
        have hw_eq : w⁻¹ = -(u₀ ^ k) := neg_eq_iff_eq_neg.mp hk
        have hw' : w = -((u₀ ^ k)⁻¹) := by
          rw [← inv_inv w, hw_eq, inv_neg]
        rw [hv_eq_w, hw', zpow_neg, zpow_natCast]
        simp [ε', u₀]
    · exfalso
      have hw_im_zero : (w : ℤ√D).im = 0 := hwi_zero
      dsimp only [w, ε] at hw_im_zero
      split_ifs at hw_im_zero
      · rw [one_mul] at hw_im_zero
        exact him0 hw_im_zero
      · rw [neg_mul, one_mul, Units.val_neg] at hw_im_zero
        change -(v : ℤ√D).im = 0 at hw_im_zero
        rw [neg_eq_zero] at hw_im_zero
        exact him0 hw_im_zero
    · obtain ⟨k, hk⟩ := pow_pos_eq w hw_re (by omega)
      refine ⟨ε, hε_mem, (k : ℤ), ?_⟩
      rw [hv_eq_w, hk, zpow_natCast]

/-- For every squarefree `D ≥ 2` with `D % 4 ≠ 1`, `fundUnitOfModFourNeOne hD hsf hd4` generates
the full unit group `(𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ` modulo torsion (`{±1}`). -/
theorem closure_fundUnitOfModFourNeOne_sup_torsion_eq_top {D : ℤ} (hD : 2 ≤ D)
    (hsf : Squarefree D) (hd4 : D % 4 ≠ 1) [Fact (¬ IsSquare D)] :
    Subgroup.closure {fundUnitOfModFourNeOne hD hsf hd4} ⊔
        NumberField.Units.torsion (QuadraticAlgebra ℚ (D : ℚ) 0) = ⊤ := by
  rw [eq_top_iff]
  intro u _
  let e := ringOfIntegersUnitsEquivZsqrtd hsf hd4
  obtain ⟨s, hs, k, hvk⟩ := exists_zpow_zsqrtd_unit hD Fact.out (e u)
  have hu_eq : u = e.symm s * fundUnitOfModFourNeOne hD hsf hd4 ^ k := by
    apply e.injective
    rw [map_mul, map_zpow, e.apply_symm_apply]
    simpa [e, fundUnitOfModFourNeOne] using hvk
  have hs_tor : e.symm s ∈ NumberField.Units.torsion (QuadraticAlgebra ℚ (D : ℚ) 0) := by
    rcases hs with rfl | rfl
    · rw [map_one]
      exact one_mem _
    · rw [ringOfIntegersUnitsEquivZsqrtd_symm_neg_one]
      exact neg_one_mem_torsion _
  rw [hu_eq, mul_comm]
  exact Subgroup.mul_mem_sup (Subgroup.zpow_mem _ (Subgroup.subset_closure rfl) k) hs_tor

/-- Exact regulator identity for squarefree `D ≥ 2` with `D % 4 ≠ 1`:
`NumberField.Units.regulator (QuadraticAlgebra ℚ (D : ℚ) 0) = Real.log (Pell.fundUnit D)`. -/
theorem regulator_eq_log_fundUnit_of_mod_four_ne_one {D : ℤ} (hD : 2 ≤ D) (hsf : Squarefree D)
    (hd4 : D % 4 ≠ 1) [Fact (¬ IsSquare D)] :
    NumberField.Units.regulator (QuadraticAlgebra ℚ (D : ℚ) 0) = Real.log (Pell.fundUnit D) := by
  rw [regulator_eq_log_of_closure_sup_torsion (by omega : 0 ≤ D)
      (fundUnitOfModFourNeOne hD hsf hd4)
      (closure_fundUnitOfModFourNeOne_sup_torsion_eq_top hD hsf hd4)
      (by rw [realAlgHom_fundUnitOfModFourNeOne]; exact Pell.one_lt_fundUnit hD Fact.out),
    realAlgHom_fundUnitOfModFourNeOne]

end ModFourNeOneUnits

/-! ### Half-Integer Units for `D ≡ 1 (mod 4)` and the `D = 5` Witness -/

section ModFourEqOneUnits

/-- Group isomorphism `(𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ ≃* (QuadraticAlgebra ℤ ((D - 1)/4) 1)ˣ`
for squarefree `D` with `D % 4 = 1`. -/
noncomputable def ringOfIntegersUnitsEquivHalf {D : ℤ} [Fact (¬ IsSquare D)]
    (hsf : Squarefree D) (hd4 : D % 4 = 1) :
    (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ ≃* (QuadraticAlgebra ℤ ((D - 1) / 4) 1)ˣ :=
  Units.mapEquiv (QuadraticAlgebra.ringOfIntegersEquivHalf hsf hd4).toMulEquiv

/-- Coordinate expression of `(ringOfIntegersUnitsEquivHalf hsf hd4).symm z` inside
`QuadraticAlgebra ℚ (D : ℚ) 0`. -/
theorem coe_ringOfIntegersUnitsEquivHalf_symm_apply {D : ℤ} [Fact (¬ IsSquare D)]
    (hsf : Squarefree D) (hd4 : D % 4 = 1)
    (z : (QuadraticAlgebra ℤ ((D - 1) / 4) 1)ˣ) :
    (((ringOfIntegersUnitsEquivHalf hsf hd4).symm z :
        𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : QuadraticAlgebra ℚ (D : ℚ) 0) =
      ⟨((z : QuadraticAlgebra ℤ ((D - 1) / 4) 1).re : ℚ) +
          ((z : QuadraticAlgebra ℤ ((D - 1) / 4) 1).im : ℚ) / 2,
        ((z : QuadraticAlgebra ℤ ((D - 1) / 4) 1).im : ℚ) / 2⟩ := by
  have hsymm : ((ringOfIntegersUnitsEquivHalf hsf hd4).symm z :
      𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) =
      (QuadraticAlgebra.ringOfIntegersEquivHalf hsf hd4).symm
        (z : QuadraticAlgebra ℤ ((D - 1) / 4) 1) := by
    unfold ringOfIntegersUnitsEquivHalf
    rfl
  rw [hsymm, QuadraticAlgebra.ringOfIntegersEquivHalf_symm_apply_coe]

/-- Norm of any unit mapped from `(QuadraticAlgebra ℤ ((D - 1) / 4) 1)ˣ` when `D % 4 = 1`. -/
theorem norm_ringOfIntegersUnitsEquivHalf_symm {D : ℤ} [Fact (¬ IsSquare D)]
    (hsf : Squarefree D) (hd4 : D % 4 = 1)
    (z : (QuadraticAlgebra ℤ ((D - 1) / 4) 1)ˣ) :
    Algebra.norm ℤ ((ringOfIntegersUnitsEquivHalf hsf hd4).symm z :
        𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) =
      (z : QuadraticAlgebra ℤ ((D - 1) / 4) 1).re ^ 2 +
        (z : QuadraticAlgebra ℤ ((D - 1) / 4) 1).re *
          (z : QuadraticAlgebra ℤ ((D - 1) / 4) 1).im -
        (D - 1) / 4 * (z : QuadraticAlgebra ℤ ((D - 1) / 4) 1).im ^ 2 := by
  have hsymm : ((ringOfIntegersUnitsEquivHalf hsf hd4).symm z :
      𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) =
      (QuadraticAlgebra.ringOfIntegersEquivHalf hsf hd4).symm
        (z : QuadraticAlgebra ℤ ((D - 1) / 4) 1) := by
    unfold ringOfIntegersUnitsEquivHalf
    rfl
  rw [hsymm, QuadraticAlgebra.norm_ringOfIntegersEquivHalf_symm]

/-- Any unit `u : (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ` with integer coordinates `(t, v)` in
`ℤ[√D]` satisfies `t ^ 2 - D * v ^ 2 = ±1` and yields a solution in `Pell.Solution₁ D`. -/
theorem pellSolution_of_unit_int_coords {D : ℤ} [Fact (¬ IsSquare D)]
    (u : (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ) {t v : ℤ}
    (huv : ((u : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : QuadraticAlgebra ℚ (D : ℚ) 0) =
      ⟨(t : ℚ), (v : ℚ)⟩) :
    (t ^ 2 - D * v ^ 2 = 1 ∨ t ^ 2 - D * v ^ 2 = -1) ∧
      ∃ a : Pell.Solution₁ D,
        (t ^ 2 - D * v ^ 2 = 1 → a.x = t ∧ a.y = v) ∧
        (t ^ 2 - D * v ^ 2 = -1 → a.x = t ^ 2 + D * v ^ 2 ∧ a.y = 2 * t * v) := by
  set K := QuadraticAlgebra ℚ (D : ℚ) 0
  have hnorm_u : Algebra.norm ℤ (u : 𝓞 K) = 1 ∨ Algebra.norm ℤ (u : 𝓞 K) = -1 :=
    Int.isUnit_iff.mp (u.isUnit.map (Algebra.norm ℤ : 𝓞 K →* ℤ))
  have hnorm_q : QuadraticAlgebra.norm ((u : 𝓞 K) : K) = (Algebra.norm ℤ (u : 𝓞 K) : ℚ) := by
    rw [← Algebra.norm_quadraticAlgebra_apply, Algebra.coe_norm_int]
  rw [huv, QuadraticAlgebra.norm_def] at hnorm_q
  simp only [zero_mul, add_zero] at hnorm_q
  have hnorm_tv : t ^ 2 - D * v ^ 2 = 1 ∨ t ^ 2 - D * v ^ 2 = -1 := by
    have hq : ((t ^ 2 - D * v ^ 2 : ℤ) : ℚ) = (Algebra.norm ℤ (u : 𝓞 K) : ℚ) := by
      push_cast
      linarith [hnorm_q]
    rcases hnorm_u with h1 | hm1
    · left; rw [h1] at hq; exact_mod_cast hq
    · right; rw [hm1] at hq; exact_mod_cast hq
  refine ⟨hnorm_tv, ?_⟩
  by_cases h1 : t ^ 2 - D * v ^ 2 = 1
  · exact ⟨Pell.Solution₁.mk t v h1, fun _ ↦ ⟨rfl, rfl⟩, fun hm1 ↦ by omega⟩
  · have hm1 : t ^ 2 - D * v ^ 2 = -1 := hnorm_tv.resolve_left h1
    refine ⟨Pell.Solution₁.mk (t ^ 2 + D * v ^ 2) (2 * t * v) (pell_eq_of_norm_neg_one hm1),
      fun h ↦ by omega, fun _ ↦ ⟨rfl, rfl⟩⟩

/-- For any squarefree `D ≡ 1 (mod 4)` and any unit `u : (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ`,
its cube `u ^ 3` lies in `ℤ[√D]` (`u ^ 3 ∈ Set.range (zsqrtdUnitsHom D)`), and `u ^ 6` has norm
`1` and integer coordinates solving `x ^ 2 - D * y ^ 2 = 1`. -/
theorem exists_int_coords_pow_three_of_mod_four_eq_one {D : ℤ} [Fact (¬ IsSquare D)]
    (hsf : Squarefree D) (hd4 : D % 4 = 1)
    (u : (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ) :
    (u ^ 3 ∈ Set.range (zsqrtdUnitsHom D)) ∧
      (∃ t v : ℤ,
        (((u ^ 3 : (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ) :
          𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : QuadraticAlgebra ℚ (D : ℚ) 0) =
          ⟨(t : ℚ), (v : ℚ)⟩) ∧
      ∃ t v : ℤ,
        (((u ^ 6 : (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ) :
          𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : QuadraticAlgebra ℚ (D : ℚ) 0) =
          ⟨(t : ℚ), (v : ℚ)⟩ ∧ t ^ 2 - D * v ^ 2 = 1 := by
  set K := QuadraticAlgebra ℚ (D : ℚ) 0
  let e := ringOfIntegersUnitsEquivHalf hsf hd4
  let z := e u
  let a : ℤ := (z : QuadraticAlgebra ℤ ((D - 1) / 4) 1).re
  let b : ℤ := (z : QuadraticAlgebra ℤ ((D - 1) / 4) 1).im
  have hz3_im_even : (2 : ℤ) ∣ ((z ^ 3 : (QuadraticAlgebra ℤ ((D - 1) / 4) 1)ˣ) :
      QuadraticAlgebra ℤ ((D - 1) / 4) 1).im := by
    have hnorm : a ^ 2 + a * b - ((D - 1) / 4) * b ^ 2 = 1 ∨
        a ^ 2 + a * b - ((D - 1) / 4) * b ^ 2 = -1 := by
      have h1 := norm_ringOfIntegersUnitsEquivHalf_symm hsf hd4 z
      have hu_norm := Int.isUnit_iff.mp
        ((e.symm z).isUnit.map (Algebra.norm ℤ : 𝓞 K →* ℤ))
      rcases hu_norm with hn | hn <;> rw [h1] at hn
      · exact Or.inl hn
      · exact Or.inr hn
    have him3 : ((z ^ 3 : (QuadraticAlgebra ℤ ((D - 1) / 4) 1)ˣ) :
        QuadraticAlgebra ℤ ((D - 1) / 4) 1).im =
        3 * a ^ 2 * b + 3 * a * b ^ 2 + (1 + (D - 1) / 4) * b ^ 3 := by
      have hpow : ((z ^ 3 : (QuadraticAlgebra ℤ ((D - 1) / 4) 1)ˣ) :
          QuadraticAlgebra ℤ ((D - 1) / 4) 1) =
          (z : QuadraticAlgebra ℤ ((D - 1) / 4) 1) ^ 3 := by simp
      rw [hpow, pow_succ, sq]
      simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, a, b]
      ring
    rw [him3]
    have hmod2 : ((3 * a ^ 2 * b + 3 * a * b ^ 2 + (1 + (D - 1) / 4) * b ^ 3 : ℤ) : ZMod 2) =
        0 := by
      rcases hnorm with h | h <;>
        have hz := congrArg (Int.cast : ℤ → ZMod 2) h <;>
        simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_one,
          Int.cast_neg, Int.cast_ofNat] at hz ⊢ <;>
        generalize (a : ZMod 2) = x at hz ⊢ <;>
        generalize (b : ZMod 2) = y at hz ⊢ <;>
        generalize (((D - 1) / 4 : ℤ) : ZMod 2) = c at hz ⊢ <;>
        revert x y c hz <;> decide
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hmod2
  obtain ⟨v₃, hv₃⟩ := hz3_im_even
  have hu3_eq : ((u ^ 3 : (𝓞 K)ˣ) : 𝓞 K) =
      (QuadraticAlgebra.ringOfIntegersEquivHalf hsf hd4).symm
        ((z ^ 3 : (QuadraticAlgebra ℤ ((D - 1) / 4) 1)ˣ) :
          QuadraticAlgebra ℤ ((D - 1) / 4) 1) := by
    have h1 : u ^ 3 = e.symm (z ^ 3) := by
      dsimp only [z]
      rw [← map_pow, e.symm_apply_apply]
    have h2 : ((u ^ 3 : (𝓞 K)ˣ) : 𝓞 K) = ((e.symm (z ^ 3) : (𝓞 K)ˣ) : 𝓞 K) :=
      congrArg Units.val h1
    simpa [e, ringOfIntegersUnitsEquivHalf] using h2
  set a₃ : ℤ := ((z ^ 3 : (QuadraticAlgebra ℤ ((D - 1) / 4) 1)ˣ) :
      QuadraticAlgebra ℤ ((D - 1) / 4) 1).re
  have hu3_coe : (((u ^ 3 : (𝓞 K)ˣ) : 𝓞 K) : K) = ⟨((a₃ + v₃ : ℤ) : ℚ), (v₃ : ℚ)⟩ := by
    rw [hu3_eq, QuadraticAlgebra.ringOfIntegersEquivHalf_symm_apply_coe, hv₃]
    push_cast
    ext <;> simp [a₃]
  have hu3_mem : u ^ 3 ∈ Set.range (zsqrtdUnitsHom D) :=
    (mem_range_zsqrtdUnitsHom_iff D (u ^ 3)).mpr ⟨a₃ + v₃, v₃, hu3_coe⟩
  refine ⟨hu3_mem, ⟨a₃ + v₃, v₃, hu3_coe⟩, ?_⟩
  obtain ⟨hnorm3, _⟩ := pellSolution_of_unit_int_coords (u ^ 3) hu3_coe
  have hu6_coe : (((u ^ 6 : (𝓞 K)ˣ) : 𝓞 K) : K) =
      ⟨(((a₃ + v₃) ^ 2 + D * v₃ ^ 2 : ℤ) : ℚ), ((2 * (a₃ + v₃) * v₃ : ℤ) : ℚ)⟩ := by
    have hsq : (((u ^ 6 : (𝓞 K)ˣ) : 𝓞 K) : K) = (((u ^ 3 : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2 := by
      rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, Units.val_pow_eq_pow_val,
        RingOfIntegers.coe_eq_algebraMap, map_pow, ← RingOfIntegers.coe_eq_algebraMap]
    rw [hsq, hu3_coe, sq, QuadraticAlgebra.mk_mul_mk]
    ext <;> push_cast <;> ring
  refine ⟨(a₃ + v₃) ^ 2 + D * v₃ ^ 2, 2 * (a₃ + v₃) * v₃, hu6_coe, ?_⟩
  rcases hnorm3 with h | h
  · have : ((a₃ + v₃) ^ 2 + D * v₃ ^ 2) ^ 2 - D * (2 * (a₃ + v₃) * v₃) ^ 2 =
        ((a₃ + v₃) ^ 2 - D * v₃ ^ 2) ^ 2 := by ring
    rw [this, h]
    norm_num
  · exact pell_eq_of_norm_neg_one h

/-- **Concrete `D = 5` counterexample (`5 ≡ 1 mod 4`)** to `pell-twins.tex:527`'s assumption that
the fundamental unit of `𝓞 (ℚ(√D))` always lies in `ℤ[√D]`:
1. `ε₅ := (ringOfIntegersUnitsEquivHalf ...).symm ω = (1 + √5) / 2` is a unit of norm `-1`
   generating `(𝓞 (ℚ(√5)))ˣ` modulo `{±1}`, giving
   `regulator (ℚ(√5)) = log ((1 + √5) / 2)`.
2. Neither `ε₅` nor `ε₅ ^ 2 = (3 + √5) / 2` lies in `ℤ[√5]` (`¬ ∃ t u : ℤ, ... = ⟨t, u⟩`).
3. `ε₅ ^ 3 = 2 + √5` is in `ℤ[√5]` (norm `-1`), and `ε₅ ^ 6 = 9 + 4√5` gives
   `pellFundSol 5 = (9, 4)`. -/
theorem disprove_mod_four_eq_one_unit_int_coords_at_five :
    have : Fact (¬ IsSquare (5 : ℤ)) :=
      ⟨(Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime (5 : ℤ).natAbs)).not_isSquare⟩
    let K := QuadraticAlgebra ℚ ((5 : ℤ) : ℚ) 0
    ∃ ε₅ : (𝓞 K)ˣ,
      ((ε₅ : 𝓞 K) : K) = ⟨1 / 2, 1 / 2⟩ ∧
      Algebra.norm ℤ (ε₅ : 𝓞 K) = -1 ∧
      Subgroup.closure {ε₅} ⊔ NumberField.Units.torsion K = ⊤ ∧
      NumberField.Units.regulator K = Real.log ((1 + Real.sqrt 5) / 2) ∧
      (ε₅ ∉ Set.range (zsqrtdUnitsHom 5)) ∧
      (¬ ∃ t u : ℤ, ((ε₅ : 𝓞 K) : K) = ⟨(t : ℚ), (u : ℚ)⟩) ∧
      (¬ ∃ t u : ℤ, (((ε₅ ^ 2 : (𝓞 K)ˣ) : 𝓞 K) : K) = ⟨(t : ℚ), (u : ℚ)⟩) ∧
      (((ε₅ ^ 3 : (𝓞 K)ˣ) : 𝓞 K) : K) = ⟨(2 : ℚ), (1 : ℚ)⟩ ∧
      (((ε₅ ^ 6 : (𝓞 K)ˣ) : 𝓞 K) : K) =
        ⟨((pellFundSol 5 (by decide) Fact.out).x : ℚ),
          ((pellFundSol 5 (by decide) Fact.out).y : ℚ)⟩ := by
  have : Fact (¬ IsSquare (5 : ℤ)) :=
    ⟨(Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime (5 : ℤ).natAbs)).not_isSquare⟩
  set K := QuadraticAlgebra ℚ ((5 : ℤ) : ℚ) 0
  have hsf5 : Squarefree (5 : ℤ) :=
    (Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime (5 : ℤ).natAbs)).squarefree
  have hd4_5 : (5 : ℤ) % 4 = 1 := by decide
  have h5_div : (5 - 1 : ℤ) / 4 = 1 := by decide
  let R := QuadraticAlgebra ℤ ((5 - 1) / 4) 1
  let ωu : Rˣ :=
    ⟨QuadraticAlgebra.omega, QuadraticAlgebra.omega - 1,
      by ext <;> simp [R, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one],
      by ext <;> simp [R, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]⟩
  let ε₅ : (𝓞 K)ˣ := (ringOfIntegersUnitsEquivHalf hsf5 hd4_5).symm ωu
  have hε₅_coe : ((ε₅ : 𝓞 K) : K) = ⟨1 / 2, 1 / 2⟩ := by
    rw [coe_ringOfIntegersUnitsEquivHalf_symm_apply]
    ext <;> simp [ωu]
  have hε₅_norm : Algebra.norm ℤ (ε₅ : 𝓞 K) = -1 := by
    rw [norm_ringOfIntegersUnitsEquivHalf_symm]
    simp [ωu]
  have hε₅_real : realAlgHom (by decide : (0 : ℤ) ≤ 5) ((ε₅ : 𝓞 K) : K) =
      (1 + Real.sqrt 5) / 2 := by
    rw [hε₅_coe, realAlgHom_apply]
    push_cast
    ring
  have hε₅_gt : 1 < (1 + Real.sqrt 5) / 2 := by
    have hs5 : 2 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hclosure : Subgroup.closure {ε₅} ⊔ NumberField.Units.torsion K = ⊤ := by
    obtain ⟨g, hg_gen, hg_gt, _⟩ := exists_fundamentalUnit_regulator (by decide : (0 : ℤ) ≤ 5)
    let φ := realAlgHom (by decide : (0 : ℤ) ≤ 5)
    have hε_in : ε₅ ∈ Subgroup.closure {g} ⊔ NumberField.Units.torsion K :=
      hg_gen ▸ Subgroup.mem_top ε₅
    obtain ⟨a_pow, ha_pow, ζ, hζ, hε_eq⟩ := Subgroup.mem_sup.mp hε_in
    obtain ⟨n, rfl⟩ := Subgroup.mem_closure_singleton.mp ha_pow
    have hw5 : (realInfinitePlace (by decide : (0 : ℤ) ≤ 5) (D := 5)).IsReal :=
      isReal_realInfinitePlace _
    have hζ_cases : ζ = 1 ∨ ζ = -1 :=
      TauCeti.NumberField.Units.torsion_eq_one_or_neg_one_of_isReal hw5 ⟨ζ, hζ⟩
    have hpow_real : (1 + Real.sqrt 5) / 2 = φ ((g : 𝓞 K) : K) ^ n := by
      have hval : ((ε₅ : 𝓞 K) : K) = ((ζ : 𝓞 K) : K) * ((g : 𝓞 K) : K) ^ n := by
        calc ((ε₅ : 𝓞 K) : K) = (((g ^ n * ζ : (𝓞 K)ˣ) : 𝓞 K) : K) := by rw [hε_eq]
          _ = algebraMap (𝓞 K) K (((g ^ n : (𝓞 K)ˣ) : 𝓞 K) * (ζ : 𝓞 K)) := by
            rw [RingOfIntegers.coe_eq_algebraMap, Units.val_mul]
          _ = ((ζ : 𝓞 K) : K) * (((g ^ n : (𝓞 K)ˣ) : 𝓞 K) : K) := by
            rw [map_mul, mul_comm, ← RingOfIntegers.coe_eq_algebraMap,
              ← RingOfIntegers.coe_eq_algebraMap]
          _ = ((ζ : 𝓞 K) : K) * ((g : 𝓞 K) : K) ^ n := by
            rw [coe_zpow_ringOfIntegers_unit]
      have h1 : φ ((ε₅ : 𝓞 K) : K) = φ ((ζ : 𝓞 K) : K) * φ ((g : 𝓞 K) : K) ^ n := by
        rw [hval, map_mul, map_zpow₀]
      rw [hε₅_real] at h1
      rcases hζ_cases with rfl | rfl
      · simpa using h1
      · exfalso
        have hpos_rhs : 0 < φ ((g : 𝓞 K) : K) ^ n := zpow_pos (by linarith) n
        have hneg_lhs : φ (((-1 : (𝓞 K)ˣ) : 𝓞 K) : K) * φ ((g : 𝓞 K) : K) ^ n < 0 := by
          rw [Units.val_neg, Units.val_one, RingOfIntegers.coe_eq_algebraMap, map_neg, map_one,
            map_neg, map_one, neg_mul]
          linarith
        linarith
    have hn_ge1 : 1 ≤ n := by
      by_contra! hle0
      have : φ ((g : 𝓞 K) : K) ^ n ≤ 1 := zpow_le_one_of_nonpos₀ hg_gt.le (by omega)
      linarith
    have hg_le : φ ((g : 𝓞 K) : K) ≤ (1 + Real.sqrt 5) / 2 := by
      rw [hpow_real]
      lift n to ℕ using by omega with m
      exact le_self_pow₀ hg_gt.le (by omega)
    let zg := ringOfIntegersUnitsEquivHalf hsf5 hd4_5 g
    let a : ℤ := (zg : R).re
    let b : ℤ := (zg : R).im
    have hzg_norm : a ^ 2 + a * b - b ^ 2 = 1 ∨ a ^ 2 + a * b - b ^ 2 = -1 := by
      have h1 := norm_ringOfIntegersUnitsEquivHalf_symm hsf5 hd4_5 zg
      have h2 := Int.isUnit_iff.mp (g.isUnit.map (Algebra.norm ℤ : 𝓞 K →* ℤ))
      have hg_eq : (ringOfIntegersUnitsEquivHalf hsf5 hd4_5).symm zg = g :=
        (ringOfIntegersUnitsEquivHalf hsf5 hd4_5).symm_apply_apply g
      have h5_mul : (5 - 1 : ℤ) / 4 * b ^ 2 = b ^ 2 := by rw [h5_div, one_mul]
      rw [hg_eq, h5_mul] at h1
      rcases h2 with hn | hn <;> rw [h1] at hn
      · exact Or.inl hn
      · exact Or.inr hn
    have hzg_r : φ ((g : 𝓞 K) : K) = (a : ℝ) + (b : ℝ) * (1 + Real.sqrt 5) / 2 := by
      have hg_eq : (ringOfIntegersUnitsEquivHalf hsf5 hd4_5).symm zg = g :=
        (ringOfIntegersUnitsEquivHalf hsf5 hd4_5).symm_apply_apply g
      rw [← hg_eq, coe_ringOfIntegersUnitsEquivHalf_symm_apply, realAlgHom_apply]
      push_cast [a, b]
      ring
    set r : ℝ := φ ((g : 𝓞 K) : K)
    set r' : ℝ := (a : ℝ) + (b : ℝ) * (1 - Real.sqrt 5) / 2
    have hr_mul : r * r' = ((a ^ 2 + a * b - b ^ 2 : ℤ) : ℝ) := by
      rw [hzg_r]
      dsimp only [r']
      have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      push_cast
      nlinarith
    have hr'_abs : |r'| < 1 := by
      have hr'_eq : |r| * |r'| = 1 := by
        rw [← abs_mul, hr_mul]
        rcases hzg_norm with h | h <;> rw [h] <;> norm_num
      have hr_pos : 0 < r := by linarith
      rw [abs_of_pos hr_pos] at hr'_eq
      nlinarith [hg_gt, abs_nonneg r']
    have hr'_lt : -1 < r' ∧ r' < 1 := abs_lt.mp hr'_abs
    have hb_gt : 0 < (b : ℝ) * Real.sqrt 5 := by
      have : (b : ℝ) * Real.sqrt 5 = r - r' := by rw [hzg_r]; dsimp only [r']; ring
      linarith
    have hs5_gt : 2 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hb_lt : (b : ℝ) * Real.sqrt 5 < 3 := by
      have : (b : ℝ) * Real.sqrt 5 = r - r' := by rw [hzg_r]; dsimp only [r']; ring
      have hs5_lt : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have hb_eq1 : b = 1 := by
      have hb_pos : 0 < b := by
        by_contra! hb0
        have : (b : ℝ) ≤ 0 := Int.cast_nonpos.mpr hb0
        nlinarith [Real.sqrt_nonneg 5]
      have h2b : (b : ℝ) * 2 < 3 := by
        nlinarith [show (1 : ℝ) ≤ b by exact_mod_cast hb_pos]
      have hb_int_lt : b < 2 := by exact_mod_cast (by linarith : (b : ℝ) < 2)
      omega
    have ha_eq0 : a = 0 := by
      have hsum : (2 * a + b : ℝ) = r + r' := by
        rw [hzg_r]; dsimp only [r']; ring
      have hs5_lt : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hr_lt2 : r < 2 := by dsimp only [r]; linarith
      have hlo : (0 : ℝ) < 2 * a + 1 := by rw [hb_eq1] at hsum; push_cast at hsum; linarith
      have hhi : (2 * a + 1 : ℝ) < 3 := by rw [hb_eq1] at hsum; push_cast at hsum; linarith
      have : 0 < 2 * a + 1 ∧ 2 * a + 1 < 3 := ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
      omega
    have hrg_eq : φ ((g : 𝓞 K) : K) = (1 + Real.sqrt 5) / 2 := by
      dsimp only [r] at hzg_r
      rw [hzg_r, ha_eq0, hb_eq1]
      simp
    have hn_eq1 : n = 1 := by
      by_contra! hne
      have hn2 : 2 ≤ n := by omega
      have : φ ((g : 𝓞 K) : K) ^ (1 : ℤ) < φ ((g : 𝓞 K) : K) ^ n :=
        zpow_lt_zpow_right₀ hg_gt (by omega)
      rw [zpow_one, ← hpow_real, hrg_eq] at this
      exact lt_irrefl _ this
    rw [hn_eq1, zpow_one] at hε_eq
    rcases hζ_cases with rfl | rfl
    · rw [mul_one] at hε_eq
      rw [← hε_eq]
      exact hg_gen
    · have hge_g : g = -ε₅ := by
        calc g = (g * (-1)) * (-1 : (𝓞 K)ˣ) := by simp
          _ = ε₅ * (-1) := by rw [hε_eq]
          _ = -ε₅ := mul_neg_one ε₅
      rw [← hg_gen]
      refine le_antisymm ?_ ?_
      · refine sup_le ?_ le_sup_right
        rw [Subgroup.closure_le]
        intro x hx
        have hε_eq' : ε₅ = (-1 : (𝓞 K)ˣ) * g := by rw [hge_g, neg_one_mul, neg_neg]
        rw [Set.mem_singleton_iff.mp hx, hε_eq']
        exact mul_mem (Subgroup.mem_sup_right (neg_one_mem_torsion K))
          (Subgroup.mem_sup_left (Subgroup.subset_closure (Set.mem_singleton _)))
      · refine sup_le ?_ le_sup_right
        rw [Subgroup.closure_le]
        intro x hx
        have hg_eq' : g = (-1 : (𝓞 K)ˣ) * ε₅ := by rw [hge_g, neg_one_mul]
        rw [Set.mem_singleton_iff.mp hx, hg_eq']
        exact mul_mem (Subgroup.mem_sup_right (neg_one_mem_torsion K))
          (Subgroup.mem_sup_left (Subgroup.subset_closure (Set.mem_singleton _)))
  have hreg : NumberField.Units.regulator K = Real.log ((1 + Real.sqrt 5) / 2) := by
    rw [regulator_eq_log_of_closure_sup_torsion (by decide : (0 : ℤ) ≤ 5) ε₅ hclosure
      (by rw [hε₅_real]; exact hε₅_gt), hε₅_real]
  have hnot1 : ¬ ∃ t u : ℤ, ((ε₅ : 𝓞 K) : K) = ⟨(t : ℚ), (u : ℚ)⟩ := by
    rintro ⟨t, u, htu⟩
    rw [hε₅_coe] at htu
    have him : (1 / 2 : ℚ) = (u : ℚ) := congrArg QuadraticAlgebra.im htu
    have him2 : (1 : ℤ) = 2 * u := by exact_mod_cast (by linarith : (1 : ℚ) = 2 * (u : ℚ))
    omega
  have hnot_range : ε₅ ∉ Set.range (zsqrtdUnitsHom 5) :=
    mt (mem_range_zsqrtdUnitsHom_iff 5 ε₅).mp hnot1
  have hε₅_sq : (((ε₅ ^ 2 : (𝓞 K)ˣ) : 𝓞 K) : K) = ⟨3 / 2, 1 / 2⟩ := by
    have : (((ε₅ ^ 2 : (𝓞 K)ˣ) : 𝓞 K) : K) = ((ε₅ : 𝓞 K) : K) ^ 2 := by
      rw [Units.val_pow_eq_pow_val, RingOfIntegers.coe_eq_algebraMap, map_pow,
        ← RingOfIntegers.coe_eq_algebraMap]
    rw [this, hε₅_coe, sq, QuadraticAlgebra.mk_mul_mk]
    ext <;> norm_num
  have hnot2 : ¬ ∃ t u : ℤ, (((ε₅ ^ 2 : (𝓞 K)ˣ) : 𝓞 K) : K) = ⟨(t : ℚ), (u : ℚ)⟩ := by
    rintro ⟨t, u, htu⟩
    rw [hε₅_sq] at htu
    have him : (1 / 2 : ℚ) = (u : ℚ) := congrArg QuadraticAlgebra.im htu
    have him2 : (1 : ℤ) = 2 * u := by exact_mod_cast (by linarith : (1 : ℚ) = 2 * (u : ℚ))
    omega
  have hε₅_cube : (((ε₅ ^ 3 : (𝓞 K)ˣ) : 𝓞 K) : K) = ⟨(2 : ℚ), (1 : ℚ)⟩ := by
    have : (((ε₅ ^ 3 : (𝓞 K)ˣ) : 𝓞 K) : K) =
        (((ε₅ ^ 2 : (𝓞 K)ˣ) : 𝓞 K) : K) * ((ε₅ : 𝓞 K) : K) := by
      rw [pow_succ, Units.val_mul, RingOfIntegers.coe_eq_algebraMap, map_mul,
        ← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap]
    rw [this, hε₅_sq, hε₅_coe, QuadraticAlgebra.mk_mul_mk]
    ext <;> norm_num
  have hε₅_six : (((ε₅ ^ 6 : (𝓞 K)ˣ) : 𝓞 K) : K) = ⟨(9 : ℚ), (4 : ℚ)⟩ := by
    have : (((ε₅ ^ 6 : (𝓞 K)ˣ) : 𝓞 K) : K) =
        (((ε₅ ^ 3 : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2 := by
      rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, Units.val_pow_eq_pow_val,
        RingOfIntegers.coe_eq_algebraMap, map_pow, ← RingOfIntegers.coe_eq_algebraMap]
    rw [this, hε₅_cube, sq, QuadraticAlgebra.mk_mul_mk]
    ext <;> norm_num
  have hfund5 : (pellFundSol 5 (by decide) Fact.out).x = 9 ∧
      (pellFundSol 5 (by decide) Fact.out).y = 4 := by
    have hp94 : (9 : ℤ) ^ 2 - 5 * (4 : ℤ) ^ 2 = 1 := by norm_num
    let a94 : Pell.Solution₁ 5 := Pell.Solution₁.mk 9 4 hp94
    have ha94_fund : Pell.IsFundamental a94 := by
      refine ⟨by norm_num [a94], by norm_num [a94], fun {b} hb ↦ ?_⟩
      have hby_ne : b.y ≠ 0 := Pell.Solution₁.y_ne_zero_of_one_lt_x hb
      have hby_sq : 1 ≤ b.y ^ 2 := by
        have : 0 < b.y ^ 2 := sq_pos_iff.mpr hby_ne
        omega
      by_contra! hlt
      have hbx_le : b.x ≤ 8 := by change b.x < 9 at hlt; omega
      have hbp := b.prop
      have hby_sq_le : b.y ^ 2 ≤ 12 := by nlinarith
      have hby_gt : -4 < b.y := by nlinarith
      have hby_lt : b.y < 4 := by nlinarith
      interval_cases hbx : b.x <;> interval_cases hby : b.y <;> norm_num at hbp
    have heq := (pellFundSol_unique (by decide) Fact.out ha94_fund).symm
    exact ⟨congrArg Pell.Solution₁.x heq, congrArg Pell.Solution₁.y heq⟩
  refine ⟨ε₅, hε₅_coe, hε₅_norm, hclosure, hreg, hnot_range, hnot1, hnot2, hε₅_cube, ?_⟩
  rw [hε₅_six, hfund5.1, hfund5.2]
  norm_num

end ModFourEqOneUnits

/-! ### Dirichlet's Class Number Formula (`pell-twins.tex:529–531`) -/

section DirichletClassNumber

/-- General Dirichlet class number formula for `K = QuadraticAlgebra ℚ (D : ℚ) 0` (`D ≥ 2`
squarefree): `2 * h_K * log ε_K = √(discr K) * L(1, χ_{discr K})`. -/
theorem dirichlet_classNumber_formula_quadratic {D : ℤ} (hD : 2 ≤ D) (hsf : Squarefree D)
    [Fact (¬ IsSquare D)] (ε : (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ)
    (hε : Subgroup.closure {ε} ⊔ NumberField.Units.torsion (QuadraticAlgebra ℚ (D : ℚ) 0) = ⊤)
    (hgt : 1 < realAlgHom (by omega : 0 ≤ D)
      ((ε : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : QuadraticAlgebra ℚ (D : ℚ) 0)) :
    let K := QuadraticAlgebra ℚ (D : ℚ) 0
    have hK : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two (D : ℚ) 0
    2 * (NumberField.classNumber K : ℂ) *
        (Real.log (realAlgHom (by omega : 0 ≤ D) ((ε : 𝓞 K) : K)) : ℂ) =
      (Real.sqrt (NumberField.discr K : ℝ) : ℂ) *
        DirichletCharacter.LFunction
          ((fundamentalDiscriminantChar (NumberField.discr K)
            (isFundamentalDiscr_discr hK)).ringHomComp (Int.castRingHom ℂ)) 1 := by
  intro K hK
  have hreg := regulator_eq_log_of_closure_sup_torsion (by omega : 0 ≤ D) ε hε hgt
  have hformula := TauCeti.NumberField.real_quadratic_classNumber_formula hK
    (discr_quadraticAlgebra_pos hD hsf)
  rw [hreg] at hformula
  exact hformula

/-- Dirichlet's class number formula for squarefree `D ≥ 2` with `D % 4 = 1` (`discr K = D`),
matching `pell-twins.tex:531` verbatim: `h_K = L(1, χ_D) * √D / (2 * log ε_K)`. -/
theorem dirichlet_classNumber_formula_mod_four_eq_one {D : ℤ} (hD : 2 ≤ D) (hsf : Squarefree D)
    (hd4 : D % 4 = 1) [Fact (¬ IsSquare D)]
    (ε : (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ)
    (hε : Subgroup.closure {ε} ⊔ NumberField.Units.torsion (QuadraticAlgebra ℚ (D : ℚ) 0) = ⊤)
    (hgt : 1 < realAlgHom (by omega : 0 ≤ D)
      ((ε : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : QuadraticAlgebra ℚ (D : ℚ) 0)) :
    let K := QuadraticAlgebra ℚ (D : ℚ) 0
    have hK : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two (D : ℚ) 0
    let χ := (fundamentalDiscriminantChar (NumberField.discr K)
      (isFundamentalDiscr_discr hK)).ringHomComp (Int.castRingHom ℂ)
    2 * (NumberField.classNumber K : ℂ) *
        (Real.log (realAlgHom (by omega : 0 ≤ D) ((ε : 𝓞 K) : K)) : ℂ) =
      (Real.sqrt (D : ℝ) : ℂ) * DirichletCharacter.LFunction χ 1 ∧
      (NumberField.classNumber K : ℂ) =
        DirichletCharacter.LFunction χ 1 * (Real.sqrt (D : ℝ) : ℂ) /
          (2 * (Real.log (realAlgHom (by omega : 0 ≤ D) ((ε : 𝓞 K) : K)) : ℂ)) := by
  intro K hK χ
  have hmain := dirichlet_classNumber_formula_quadratic hD hsf ε hε hgt
  dsimp only [K] at hmain
  have hsqrt : (Real.sqrt (NumberField.discr K : ℝ) : ℂ) = Real.sqrt (D : ℝ) := by
    rw [QuadraticAlgebra.discr_eq_of_mod_four_eq_one hsf hd4]
  rw [hsqrt] at hmain
  have hlog_ne : (Real.log (realAlgHom (by omega : 0 ≤ D) ((ε : 𝓞 K) : K)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos hgt).ne'
  refine ⟨hmain, ?_⟩
  field_simp [hlog_ne]
  linear_combination hmain

/-- Repaired Dirichlet class number formula for squarefree `D ≥ 2` with `D % 4 ≠ 1`
(`discr K = 4 * D`, `R_K = log (Pell.fundUnit D)`):
`h_K * log ε_D = √D * L(1, χ_{4D})` (`h_K = L(1, χ_{4D}) * √D / log ε_D`, without `2` in the
denominator). -/
theorem dirichlet_classNumber_formula_mod_four_ne_one {D : ℤ} (hD : 2 ≤ D) (hsf : Squarefree D)
    (hd4 : D % 4 ≠ 1) [Fact (¬ IsSquare D)] :
    let K := QuadraticAlgebra ℚ (D : ℚ) 0
    have hK : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two (D : ℚ) 0
    let χ := (fundamentalDiscriminantChar (NumberField.discr K)
      (isFundamentalDiscr_discr hK)).ringHomComp (Int.castRingHom ℂ)
    (NumberField.classNumber K : ℂ) * (Real.log (Pell.fundUnit D) : ℂ) =
      (Real.sqrt (D : ℝ) : ℂ) * DirichletCharacter.LFunction χ 1 ∧
      (NumberField.classNumber K : ℂ) =
        DirichletCharacter.LFunction χ 1 * (Real.sqrt (D : ℝ) : ℂ) /
          (Real.log (Pell.fundUnit D) : ℂ) := by
  intro K hK χ
  have hformula := TauCeti.NumberField.real_quadratic_classNumber_formula hK
    (discr_quadraticAlgebra_pos hD hsf)
  rw [regulator_eq_log_fundUnit_of_mod_four_ne_one hD hsf hd4] at hformula
  have hsqrt4 : (Real.sqrt (NumberField.discr K : ℝ) : ℂ) = 2 * (Real.sqrt (D : ℝ) : ℂ) := by
    rw [QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one hsf hd4]
    push_cast
    have hr : Real.sqrt (4 * (D : ℝ)) = 2 * Real.sqrt (D : ℝ) := by
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
    rw [hr]
    push_cast
    ring
  rw [hsqrt4] at hformula
  have hprod : (NumberField.classNumber K : ℂ) * (Real.log (Pell.fundUnit D) : ℂ) =
      (Real.sqrt (D : ℝ) : ℂ) * DirichletCharacter.LFunction χ 1 := by
    linear_combination hformula / 2
  have hlog_ne : (Real.log (Pell.fundUnit D) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (Pell.one_lt_fundUnit hD Fact.out)).ne'
  refine ⟨hprod, ?_⟩
  field_simp [hlog_ne]
  linear_combination hprod

/-- Concrete counterexample at `D = 2` (`2 % 4 ≠ 1`, `discr (ℚ(√2)) = 8`, `h(ℚ(√2)) = 1`,
`ε₂ = 1 + √2`): the printed formula `L(χ, 1) * √D / (2 * log ε_D)` evaluates to `1 / 2 ≠ 1`,
whereas `L(χ, 1) * √D / log ε_D = 1 = h(ℚ(√2))`. -/
theorem dirichlet_formula_printed_two_counterexample :
    have : Fact (¬ IsSquare (2 : ℤ)) :=
      ⟨(Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime (2 : ℤ).natAbs)).not_isSquare⟩
    let K := QuadraticAlgebra ℚ ((2 : ℤ) : ℚ) 0
    have hK : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two (2 : ℚ) 0
    let χ := (fundamentalDiscriminantChar (NumberField.discr K)
      (isFundamentalDiscr_discr hK)).ringHomComp (Int.castRingHom ℂ)
    NumberField.classNumber K = 1 ∧
      Pell.fundUnit 2 = 1 + Real.sqrt 2 ∧
      DirichletCharacter.LFunction χ 1 * (Real.sqrt 2 : ℂ) /
        (Real.log (Pell.fundUnit 2) : ℂ) = (NumberField.classNumber K : ℂ) ∧
      DirichletCharacter.LFunction χ 1 * (Real.sqrt 2 : ℂ) /
        (2 * (Real.log (Pell.fundUnit 2) : ℂ)) = 1 / 2 ∧
      DirichletCharacter.LFunction χ 1 * (Real.sqrt 2 : ℂ) /
        (2 * (Real.log (Pell.fundUnit 2) : ℂ)) ≠ (NumberField.classNumber K : ℂ) := by
  have : Fact (¬ IsSquare (2 : ℤ)) :=
    ⟨(Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime (2 : ℤ).natAbs)).not_isSquare⟩
  set K := QuadraticAlgebra ℚ ((2 : ℤ) : ℚ) 0
  have hK : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two (2 : ℚ) 0
  set χ := (fundamentalDiscriminantChar (NumberField.discr K)
    (isFundamentalDiscr_discr hK)).ringHomComp (Int.castRingHom ℂ)
  have hsf2 : Squarefree (2 : ℤ) :=
    (Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime (2 : ℤ).natAbs)).squarefree
  have hcl2 : NumberField.classNumber K = 1 :=
    QuadraticAlgebra.classNumber_eq_one_of_natAbs_le_two (d := 2) (by decide)
  have hfund2 : Pell.fundUnit 2 = 1 + Real.sqrt 2 := by
    have hsol : Pell.IsSignedPellSolution 2 1 1 :=
      Pell.isSignedPellSolution_iff.mpr (Or.inr (by norm_num))
    obtain ⟨hx, hy⟩ := Pell.fundX_and_fundY_eq_of_isSignedPellSolution_one (by decide) hsol le_rfl
    rw [Pell.fundUnit_def, hx, hy]
    norm_num
  have hdir := (dirichlet_classNumber_formula_mod_four_ne_one (D := 2)
    (by decide) hsf2 (by decide)).2
  have hdir1 : DirichletCharacter.LFunction χ 1 * (Real.sqrt 2 : ℂ) /
      (Real.log (Pell.fundUnit 2) : ℂ) = 1 := by
    have hcl2' : NumberField.classNumber (QuadraticAlgebra ℚ ((2 : ℤ) : ℚ) 0) = 1 := hcl2
    simpa only [K, χ, hcl2', Nat.cast_one, Int.cast_ofNat] using hdir.symm
  have hhalf : DirichletCharacter.LFunction χ 1 * (Real.sqrt 2 : ℂ) /
      (2 * (Real.log (Pell.fundUnit 2) : ℂ)) = 1 / 2 := by
    calc
      DirichletCharacter.LFunction χ 1 * (Real.sqrt 2 : ℂ) /
          (2 * (Real.log (Pell.fundUnit 2) : ℂ)) =
          (DirichletCharacter.LFunction χ 1 * (Real.sqrt 2 : ℂ) /
            (Real.log (Pell.fundUnit 2) : ℂ)) / 2 := by ring
      _ = 1 / 2 := by rw [hdir1]
  refine ⟨hcl2, hfund2, by rw [hcl2, Nat.cast_one]; exact hdir1, hhalf, ?_⟩
  rw [hhalf, hcl2, Nat.cast_one]
  norm_num

end DirichletClassNumber

/-! ### Gauss's 1801 Real Quadratic Class Number One Conjecture (`pell-twins.tex:541`) -/

section GaussConjecture

/-- Paper-level equivalence for Gauss's 1801 conjecture (`pell-twins.tex:541`): there are
infinitely many squarefree `D ≥ 2` such that the real quadratic field `ℚ(√D)` has class number
`1` iff arbitrarily large such `D` exist (`NumberField.GaussRealQuadraticClassNumberOneConjecture`),
checked unconditionally at `D = 2, 5` (class number `1`) and `D = 10` (class number `≠ 1`). -/
theorem gauss_conjecture_equiv_paper_statement :
    (NumberField.GaussRealQuadraticClassNumberOneConjecture ↔
      ∀ N : ℕ, ∃ D : ℕ, 2 ≤ D ∧ N ≤ D ∧ Squarefree D ∧
        ∀ [Fact (¬ IsSquare (D : ℤ))],
          NumberField.classNumber (QuadraticAlgebra ℚ ((D : ℤ) : ℚ) 0) = 1) ∧
      NumberField.IsRealQuadraticClassNumberOneRadicand 2 ∧
      NumberField.IsRealQuadraticClassNumberOneRadicand 5 ∧
      ¬ NumberField.IsRealQuadraticClassNumberOneRadicand 10 := by
  refine ⟨?_, NumberField.isRealQuadraticClassNumberOneRadicand_two,
    NumberField.isRealQuadraticClassNumberOneRadicand_five,
    NumberField.not_isRealQuadraticClassNumberOneRadicand_ten⟩
  simp_rw [NumberField.gaussRealQuadraticClassNumberOneConjecture_iff_forall_le,
    NumberField.isRealQuadraticClassNumberOneRadicand_def]
  constructor
  · intro h N
    obtain ⟨D, hND, hD2, hDsf, hDcl⟩ := h N
    exact ⟨D, hD2, hND, hDsf, @fun _ ↦ hDcl⟩
  · intro h N
    obtain ⟨D, hD2, hND, hDsf, hDcl⟩ := h N
    exact ⟨D, hND, hD2, hDsf, @fun _ ↦ hDcl⟩

end GaussConjecture

end Papers.arxiv_2211_04315
