module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang Pham, Steven Senger, Michael Tait, Vu
   Thi Huong Thu, "Geometric structures in pseudo-random graphs", arXiv:2208.04399,
   https://arxiv.org/abs/2208.04399, DOI: https://doi.org/10.4153/s0008414x24000245. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.Additive.DotProductIncidence
import PaperLib.NumberTheory.Kloosterman.DiscriminantSum
import PaperLib.NumberTheory.Kloosterman.WeilBound.SharpBound
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import TauCeti.InformationTheory.Coding.CharacterSum

/-!
# Finite-Field Erdős–Falconer Squared-Distance Sets and Iosevich–Rudnev Threshold

This module formalizes the finite-field squared Euclidean distance `quadDist`, the squared-distance
set `quadDistSet` (`\Delta(E)`), compiling counterexample disproofs for the unguarded
characteristic-`2` and dimension-`1` regimes, and the sharp proof under standard Lean axioms of the
Iosevich–Rudnev distance theorem over odd-characteristic finite fields in
dimension `d ≥ 2` via finite-field Fourier analysis, quadratic Gauss sums, Weil's Kloosterman
bound, and Salié's bound.

## Main declarations

* `Papers.arxiv_2208_04399.quadDist`, `quadDist_def`, `quadDist_self`, `quadDist_comm`,
  `quadDist_add_right`, `quadDist_add_left`: squared Euclidean distance
  `∑ i : Fin d, (x i - y i) ^ 2` over a ring `R` and its symmetry and translation invariance.
* `Papers.arxiv_2208_04399.quadDistSet`, `quadDistSet_def`, `mem_quadDistSet_iff`,
  `quadDistSet_empty`, `zero_mem_quadDistSet_of_nonempty`, `quadDistSet_mono`,
  `quadDistSet_translate`, `quadDistSet_image_add_right`: squared-distance set API.
* `Papers.arxiv_2208_04399.exists_char_two_quadDistSet_ne_univ`: characteristic-`2`
  counterexample showing that for every `C > 0` and every `d ≥ 2`, a trace-zero hyperplane in
  `(𝔽_{2^{2m}})^d` has size `|F|^d / 2 ≥ C * |F|^((d + 1) / 2)` while missing all trace-`1`
  elements of `F`.
* `Papers.arxiv_2208_04399.quadDistSet_univ_fin_one_ne_univ`, `quadDistSet_fin_one_ne_univ`,
  `not_exists_const_dim_one_quadDistSet_eq_univ`: dimension-`1` counterexamples over every
  odd-characteristic finite field.
* `Papers.arxiv_2208_04399.quadDistSet_eq_univ_of_two_mul_rpow_le_card`,
  `exists_const_quadDistSet_eq_univ`: sharp proof under standard Lean axioms of the repaired
  Iosevich–Rudnev theorem (`C = 2` and `∃ C > 0`) for `ringChar F ≠ 2` and `2 ≤ d`.
* `Papers.arxiv_2208_04399.quadDistSet_zmod_five_fin_two_witness`: concrete joint non-vacuity
  witness on `Fin 2 → ZMod 5`.

## Source correspondence

* `main.tex`:
  *  (lines 97–99): `quadDist`, `quadDistSet`,
    `quadDistSet_eq_univ_of_two_mul_rpow_le_card`, `exists_const_quadDistSet_eq_univ`,
    `quadDistSet_zmod_five_fin_two_witness`, together with errata disproofs
    `exists_char_two_quadDistSet_ne_univ`, `quadDistSet_univ_fin_one_ne_univ`, and
    `not_exists_const_dim_one_quadDistSet_eq_univ`.

## Formalization Notes

Lines 96–99 of `main.tex` state  for an
arbitrary prime-power finite field `\mathbb{F}_q` and implicit dimension `d`, omitting the two
hypotheses `ringChar F ≠ 2` and `2 ≤ d` of Iosevich–Rudnev [EF3]. In characteristic `2`,
`exists_char_two_quadDistSet_ne_univ` constructs subsets of size `|F|^d / 2` exceeding
`C * |F|^((d + 1) / 2)` for every `C > 0` and `d ≥ 2` whose squared distances all have trace `0`.
In dimension `d = 1` with `ringChar F ≠ 2`, `quadDistSet_univ_fin_one_ne_univ` and
`not_exists_const_dim_one_quadDistSet_eq_univ` show that even the full space `F^1` misses every
non-square in `F`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2208_04399

open Finset
open scoped BigOperators

/-! ### 1. Finite-field squared Euclidean distance and distance set -/

section Defs

variable {R : Type*} [Ring R] {d : ℕ}

/-- The squared Euclidean distance `∑ i : Fin d, (x i - y i) ^ 2` between vectors
`x, y : Fin d → R` over a ring `R`. -/
def quadDist (x y : Fin d → R) : R := ∑ i : Fin d, (x i - y i) ^ 2

/-- Unfolding identity for `quadDist`. -/
theorem quadDist_def (x y : Fin d → R) : quadDist x y = ∑ i : Fin d, (x i - y i) ^ 2 := by rfl

@[simp, grind =]
theorem quadDist_self (x : Fin d → R) : quadDist x x = 0 := by simp [quadDist_def]

/-- Symmetry of `quadDist` over any ring `R`. -/
theorem quadDist_comm (x y : Fin d → R) : quadDist x y = quadDist y x := by
  simp only [quadDist_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← neg_sub (y i) (x i), neg_sq]

@[simp, grind =]
theorem quadDist_add_right (x y v : Fin d → R) : quadDist (x + v) (y + v) = quadDist x y := by
  simp [quadDist_def, add_sub_add_right_eq_sub]

@[simp, grind =]
theorem quadDist_add_left (v x y : Fin d → R) : quadDist (v + x) (v + y) = quadDist x y := by
  simp [quadDist_def, add_sub_add_left_eq_sub]

/-- The squared-distance set `{quadDist x y | x ∈ E, y ∈ E}` of a finite subset
`E ⊆ Fin d → R` over a ring `R`. -/
noncomputable def quadDistSet (E : Finset (Fin d → R)) : Finset R := by
  classical exact (E ×ˢ E).image fun p ↦ quadDist p.1 p.2

/-- Explicit `Finset.image` characterization of `quadDistSet` under `[DecidableEq R]`. -/
theorem quadDistSet_def [DecidableEq R] (E : Finset (Fin d → R)) :
    quadDistSet E = (E ×ˢ E).image fun p ↦ quadDist p.1 p.2 := by rw [quadDistSet]; congr!

@[simp, grind =]
theorem mem_quadDistSet_iff {E : Finset (Fin d → R)} {t : R} :
    t ∈ quadDistSet E ↔ ∃ x ∈ E, ∃ y ∈ E, quadDist x y = t := by
  classical
  simp only [quadDistSet_def, mem_image, mem_product, Prod.exists]
  exact ⟨fun ⟨x, y, ⟨hx, hy⟩, h⟩ ↦ ⟨x, hx, y, hy, h⟩,
    fun ⟨x, hx, y, hy, h⟩ ↦ ⟨x, y, ⟨hx, hy⟩, h⟩⟩

@[simp, grind =]
theorem quadDistSet_empty : quadDistSet (∅ : Finset (Fin d → R)) = ∅ := by ext t; simp

/-- Zero belongs to `quadDistSet E` whenever `E` is nonempty. -/
theorem zero_mem_quadDistSet_of_nonempty {E : Finset (Fin d → R)} (hE : E.Nonempty) :
    (0 : R) ∈ quadDistSet E :=
  let ⟨x, hx⟩ := hE
  mem_quadDistSet_iff.mpr ⟨x, hx, x, hx, quadDist_self x⟩

/-- Subset monotonicity of `quadDistSet`. -/
theorem quadDistSet_mono {E₁ E₂ : Finset (Fin d → R)} (h : E₁ ⊆ E₂) :
    quadDistSet E₁ ⊆ quadDistSet E₂ := fun _ ht ↦
  let ⟨x, hx, y, hy, heq⟩ := mem_quadDistSet_iff.mp ht
  mem_quadDistSet_iff.mpr ⟨x, h hx, y, h hy, heq⟩

/-- Translation invariance of `quadDistSet` along `Equiv.addRight v`. -/
@[simp, grind =]
theorem quadDistSet_translate (E : Finset (Fin d → R)) (v : Fin d → R) :
    quadDistSet (E.map (Equiv.addRight v).toEmbedding) = quadDistSet E := by
  ext t
  simp only [mem_quadDistSet_iff, mem_map, Equiv.coe_toEmbedding, Equiv.coe_addRight,
    exists_exists_and_eq_and, quadDist_add_right]

/-- Translation invariance of `quadDistSet` under `Finset.image (· + v)`. -/
theorem quadDistSet_image_add_right [DecidableEq R] (E : Finset (Fin d → R)) (v : Fin d → R) :
    quadDistSet (E.image (· + v)) = quadDistSet E := by
  ext t; simp only [mem_quadDistSet_iff, mem_image, exists_exists_and_eq_and, quadDist_add_right]

end Defs

/-! ### 2. Counterexamples in characteristic `2` and in dimension `1` -/

section Counterexamples

private lemma zmod_two_add_one_eq_zero {z : ZMod 2} (hz : z ≠ 0) : z + 1 = 0 := by
  revert z; decide

/-- For every `C > 0` and every dimension `d ≥ 2`, there exists a finite field `F` of
characteristic `2` and a subset `E ⊆ Fin d → F` satisfying `C * |F| ^ ((d + 1) / 2) ≤ |E|`
whose squared-distance set `quadDistSet E` is a proper subset of `F`. -/
theorem exists_char_two_quadDistSet_ne_univ {C : ℝ} (hC : 0 < C) {d : ℕ} (hd : 2 ≤ d) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (E : Finset (Fin d → F)),
      ringChar F = 2 ∧
        C * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ (E.card : ℝ) ∧
        quadDistSet E ≠ Finset.univ := by
  classical
  have hp2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * C)
  have hm_pos : 0 < m := Nat.cast_pos.mp (lt_trans (by positivity) hm)
  let F : Type := GaloisField 2 (2 * m)
  let instFintype : Fintype F := Fintype.ofFinite F
  have hchar : ringChar F = 2 := ringChar.eq F 2
  have hcard_F : Fintype.card F = (2 ^ m) ^ 2 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 (2 * m) (by omega), mul_comm 2 m, pow_mul]
  let tr : F →ₗ[ZMod 2] ZMod 2 := Algebra.trace (ZMod 2) F
  let L : (Fin d → F) → ZMod 2 := fun x ↦ tr (∑ i : Fin d, x i)
  let E : Finset (Fin d → F) := univ.filter fun x ↦ L x = 0
  obtain ⟨a, ha⟩ := Algebra.trace_surjective (ZMod 2) F (1 : ZMod 2)
  let i₀ : Fin d := ⟨0, by omega⟩
  let x₀ : Fin d → F := Pi.single i₀ a
  have hLx₀ : L x₀ = 1 := by
    dsimp [L, x₀]
    rw [Fintype.sum_eq_single i₀ (fun i hi ↦ by simp [hi]), Pi.single_eq_same, ha]
  have hL_add (x y : Fin d → F) : L (x + y) = L x + L y := by
    simp only [L, Pi.add_apply, Finset.sum_add_distrib, map_add]
  have hcompl_le : (univ.filter fun x : Fin d → F ↦ ¬ L x = 0).card ≤ E.card := by
    refine Finset.card_le_card_of_injOn (fun x ↦ x + x₀) (fun x hx ↦ ?_)
      fun _ _ _ _ h ↦ add_right_cancel h
    rw [Finset.mem_coe, Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _, by rw [hL_add, hLx₀]; exact zmod_two_add_one_eq_zero hx.2⟩
  have hpart : E.card + (univ.filter fun x : Fin d → F ↦ ¬ L x = 0).card =
      (univ : Finset (Fin d → F)).card := Finset.card_filter_add_card_filter_not (fun x ↦ L x = 0)
  have huniv_card : (univ : Finset (Fin d → F)).card = Fintype.card F ^ d := by simp
  have hcard_nat : Fintype.card F ^ d ≤ 2 * E.card := by omega
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_eq : q = ((2 : ℝ) ^ m) ^ 2 := by dsimp [q]; rw [hcard_F]; push_cast; rfl
  have hq_ge_one : 1 ≤ q := by
    rw [hq_eq]
    have h2m_ge : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    nlinarith
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq_ge_one
  have h2C_le : 2 * C ≤ q ^ (((d : ℝ) - 1) / 2) := by
    have hm_le_pow : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
    have hpow_eq : (2 : ℝ) ^ m = q ^ ((1 : ℝ) / 2) := by
      rw [hq_eq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    have hexp_le : (1 : ℝ) / 2 ≤ ((d : ℝ) - 1) / 2 := by
      have hd_real : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd; linarith
    exact hm.le.trans (hm_le_pow.trans (hpow_eq.trans_le
      (Real.rpow_le_rpow_of_exponent_le hq_ge_one hexp_le)))
  have hcard_real : C * q ^ (((d : ℝ) + 1) / 2) ≤ (E.card : ℝ) := by
    have hqd : q ^ (((d : ℝ) - 1) / 2) * q ^ (((d : ℝ) + 1) / 2) = q ^ d := by
      rw [← Real.rpow_add hq_pos, ← Real.rpow_natCast]; congr 1; ring
    have hmul := mul_le_mul_of_nonneg_right h2C_le (Real.rpow_nonneg hq_pos.le (((d : ℝ) + 1) / 2))
    rw [hqd] at hmul
    have hE2 : (Fintype.card F : ℝ) ^ d ≤ ((2 * E.card : ℕ) : ℝ) := by exact_mod_cast hcard_nat
    push_cast at hE2; dsimp [q] at hmul; linarith
  refine ⟨F, inferInstance, instFintype, E, hchar, hcard_real, fun huniv ↦ ?_⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := mem_quadDistSet_iff.mp (huniv ▸ Finset.mem_univ a)
  have htr_sq (u : F) : tr (u ^ 2) = tr u := by
    simpa [FiniteField.frobeniusAlgEquivOfAlgebraic] using
      Algebra.trace_eq_of_algEquiv (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) F) u
  have hquad_frob : quadDist x y = (∑ i : Fin d, x i - ∑ i : Fin d, y i) ^ 2 := by
    simpa [quadDist_def, frobenius_def, Finset.sum_sub_distrib] using
      (map_sum (frobenius F 2) (fun i : Fin d ↦ x i - y i) univ).symm
  have htra : tr a = 0 := by
    rw [← hxy, hquad_frob, htr_sq, map_sub]
    change L x - L y = 0
    rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2, sub_self]
  exact one_ne_zero (ha.symm.trans htra)

/-- Over any finite field `F` of odd characteristic, even the full one-dimensional space
`Finset.univ : Finset (Fin 1 → F)` fails to realize every element of `F` as a squared distance. -/
theorem quadDistSet_univ_fin_one_ne_univ {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) :
    quadDistSet (Finset.univ : Finset (Fin 1 → F)) ≠ Finset.univ := by
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hF
  intro huniv
  obtain ⟨x, -, y, -, hxy⟩ := mem_quadDistSet_iff.mp (huniv ▸ Finset.mem_univ a)
  rw [quadDist_def, Fin.sum_univ_one, sq] at hxy
  exact ha ⟨x 0 - y 0, hxy.symm⟩

/-- Over any finite field `F` of odd characteristic, no subset `E ⊆ Fin 1 → F` can satisfy
`quadDistSet E = Finset.univ`. -/
theorem quadDistSet_fin_one_ne_univ {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) (E : Finset (Fin 1 → F)) :
    quadDistSet E ≠ Finset.univ := fun huniv ↦
  quadDistSet_univ_fin_one_ne_univ hF (Finset.eq_univ_of_forall fun t ↦
    quadDistSet_mono (Finset.subset_univ E) (huniv ▸ Finset.mem_univ t))

/-- No positive constant `C > 0` makes the dimension-`1` distance-set threshold implication
non-vacuously valid across odd-characteristic finite fields. -/
theorem not_exists_const_dim_one_quadDistSet_eq_univ :
    ¬ ∃ C : ℝ, 0 < C ∧
      (∃ (F : Type) (_ : Field F) (_ : Fintype F) (E : Finset (Fin 1 → F)),
        ringChar F ≠ 2 ∧
          C * (Fintype.card F : ℝ) ^ (((1 : ℝ) + 1) / 2) ≤ (E.card : ℝ)) ∧
      ∀ (F : Type) [Field F] [Fintype F] (E : Finset (Fin 1 → F)),
        ringChar F ≠ 2 →
        C * (Fintype.card F : ℝ) ^ (((1 : ℝ) + 1) / 2) ≤ (E.card : ℝ) →
        quadDistSet E = Finset.univ := by
  rintro ⟨_, -, ⟨F, hField, hFin, E, hchar, hcard⟩, hall⟩
  exact @quadDistSet_fin_one_ne_univ F hField hFin hchar E (@hall F hField hFin E hchar hcard)

end Counterexamples

/-! ### 3. Sharp proof under standard Lean axioms of the repaired Iosevich–Rudnev theorem -/

section IosevichRudnev

private lemma addChar_sum_eq_prod {ι A M : Type*} [AddCommMonoid A] [CommMonoid M]
    (ψ : AddChar A M) (s : Finset ι) (f : ι → A) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hni ih => rw [Finset.sum_insert hni, ψ.map_add_eq_mul, Finset.prod_insert hni, ih]

private lemma starRingEnd_addChar_apply {F : Type*} [Field F] [Finite F]
    (ψ : AddChar F ℂ) (a : F) : starRingEnd ℂ (ψ a) = ψ (-a) := by
  have hchar : 0 < ringChar F := Nat.pos_of_ne_zero (CharP.ringChar_ne_zero_of_finite F)
  rw [AddChar.starComp_apply hchar, AddChar.inv_apply', AddChar.map_neg_eq_inv]

private lemma norm_sq_fourier_eq_sum {F : Type*} [Field F] [Finite F] {d : ℕ}
    (ψ : AddChar F ℂ) (E : Finset (Fin d → F)) (ξ : Fin d → F) :
    ((‖∑ x ∈ E, ψ (ξ ⬝ᵥ x)‖ ^ 2 : ℝ) : ℂ) = ∑ x ∈ E, ∑ y ∈ E, ψ (ξ ⬝ᵥ (x - y)) := by
  push_cast
  rw [← Complex.conj_mul', mul_comm, map_sum]
  simp_rw [starRingEnd_addChar_apply]
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
    rw [← ψ.map_add_eq_mul, dotProduct_sub, sub_eq_add_neg]

private lemma parseval_fourier_finset {F : Type*} [Field F] [Fintype F] {d : ℕ}
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (E : Finset (Fin d → F)) :
    ∑ ξ : Fin d → F, ‖∑ x ∈ E, ψ (ξ ⬝ᵥ x)‖ ^ 2 = (Fintype.card F : ℝ) ^ d * (E.card : ℝ) := by
  classical
  suffices hC : ((∑ ξ : Fin d → F, ‖∑ x ∈ E, ψ (ξ ⬝ᵥ x)‖ ^ 2 : ℝ) : ℂ) =
      ((Fintype.card F : ℝ) ^ d * (E.card : ℝ) : ℂ) by exact_mod_cast hC
  rw [Complex.ofReal_sum]; simp_rw [norm_sq_fourier_eq_sum]; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
  have hinner (x y : Fin d → F) :
      (∑ ξ : Fin d → F, ψ (ξ ⬝ᵥ (x - y))) = if x = y then (Fintype.card F : ℂ) ^ d else 0 := by
    simp_rw [dotProduct_comm _ (x - y)]
    rw [AddChar.sum_apply_dotProduct hψ (x - y), Fintype.card_fin]; simp only [sub_eq_zero]
  simp_rw [hinner]
  have hrow (x : Fin d → F) (hx : x ∈ E) :
      (∑ y ∈ E, if x = y then (Fintype.card F : ℂ) ^ d else 0) = (Fintype.card F : ℂ) ^ d := by
    rw [Finset.sum_ite_eq E x, ite_eq_left hx]
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul]; push_cast; ring

private lemma complete_square_fourier_unit {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {d : ℕ} (u : Fˣ) (w : Fin d → F) :
    ∑ ξ : Fin d → F, ψ (ξ ⬝ᵥ w) * ψ ((-(4 : F)⁻¹ * ∑ i : Fin d, ξ i ^ 2) * ↑u⁻¹) =
      (quadraticChar F (u : F) : ℂ) ^ d * (ψ.quadGaussSum (-1)) ^ d *
        ψ ((u : F) * ∑ i : Fin d, w i ^ 2) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have h4u : 4 * (u : F) ≠ 0 := mul_ne_zero h4 u.ne_zero
  set c : F := -(4 * (u : F))⁻¹
  have hc_ne : c ≠ 0 := neg_ne_zero.mpr (inv_ne_zero h4u)
  have hc_eq : -(4 : F)⁻¹ * (↑u⁻¹ : F) = c := by
    dsimp [c]; rw [Units.val_inv_eq_inv_val, mul_inv_rev, mul_comm (u : F)⁻¹, neg_mul]
  have hprod : (∑ ξ : Fin d → F, ψ (ξ ⬝ᵥ w) * ψ ((-(4 : F)⁻¹ * ∑ i : Fin d, ξ i ^ 2) * ↑u⁻¹)) =
      ∏ i : Fin d, ∑ z : F, ψ (z * w i + c * z ^ 2) := by
    rw [Fintype.prod_sum]; refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [← ψ.map_add_eq_mul, ← addChar_sum_eq_prod]; congr 1
    rw [dotProduct, mul_right_comm, hc_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hprod]
  have hcoord (b : F) :
      (∑ z : F, ψ (z * b + c * z ^ 2)) = ψ.quadGaussSum c * ψ ((u : F) * b ^ 2) := by
    have hshift := (Fintype.sum_equiv (Equiv.addRight (2 * (u : F) * b))
      (fun z : F ↦ ψ ((z + 2 * (u : F) * b) * b + c * (z + 2 * (u : F) * b) ^ 2))
      (fun z : F ↦ ψ (z * b + c * z ^ 2)) fun _ ↦ rfl).symm
    have hsq_id (z : F) : (z + 2 * (u : F) * b) * b + c * (z + 2 * (u : F) * b) ^ 2 =
        c * z ^ 2 + (u : F) * b ^ 2 := by
      have hinv : (4 * (u : F)) * (4 * (u : F))⁻¹ = 1 := mul_inv_cancel₀ h4u
      dsimp [c]; linear_combination -(z + (u : F) * b) * b * hinv
    simp_rw [hshift, hsq_id, ψ.map_add_eq_mul, ← Finset.sum_mul, ← AddChar.quadGaussSum_def]
  simp_rw [hcoord, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← addChar_sum_eq_prod, ← Finset.mul_sum]
  have hqc : quadraticChar F c = quadraticChar F (u : F) * quadraticChar F (-1) := by
    have hc_fac : c = (-1 : F) * (2⁻¹) ^ 2 * (u : F)⁻¹ := by dsimp [c]; field_simp; ring
    rw [hc_fac, map_mul, map_mul, quadraticChar_sq_one' (inv_ne_zero h2), mul_one,
      ← MulChar.inv_apply', (quadraticChar_isQuadratic F).inv, mul_comm]
  have hg_c : ψ.quadGaussSum c = (quadraticChar F (u : F) : ℂ) * ψ.quadGaussSum (-1) := by
    rw [AddChar.quadGaussSum_eq_quadraticChar_mul hF hψ hc_ne,
      AddChar.quadGaussSum_eq_quadraticChar_mul hF hψ (neg_ne_zero.mpr one_ne_zero),
      hqc, Int.cast_mul, mul_assoc]
  rw [hg_c, mul_pow, mul_assoc]

private lemma quadraticChar_unit_pow_two_mul {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (u : Fˣ) (k : ℕ) : (quadraticChar F (u : F) : ℂ) ^ (2 * k) = 1 := by
  rw [pow_mul, ← Int.cast_pow, quadraticChar_sq_one u.ne_zero, Int.cast_one, one_pow]

private lemma quadraticChar_unit_pow_two_mul_add_one {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (u : Fˣ) (k : ℕ) :
    (quadraticChar F (u : F) : ℂ) ^ (2 * k + 1) = (quadraticChar F (u : F) : ℂ) := by
  rw [pow_add, pow_one, quadraticChar_unit_pow_two_mul, one_mul]

private lemma norm_twisted_unit_sum_zero_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (d : ℕ) {a : F} (ha : a ≠ 0) :
    ‖∑ u : Fˣ, (quadraticChar F (u : F) : ℂ) ^ d * ψ (a * (u : F))‖ ≤
      Real.sqrt (Fintype.card F) := by
  rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
  · simp_rw [quadraticChar_unit_pow_two_mul, one_mul]
    have hkloos : (∑ u : Fˣ, ψ (a * (u : F))) = AddChar.kloostermanSum ψ a 0 := by
      rw [AddChar.kloostermanSum_def]; simp
    rw [hkloos, AddChar.kloostermanSum_zero_right hψ ha, norm_neg, norm_one, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr Fintype.card_pos)
  · simp_rw [quadraticChar_unit_pow_two_mul_add_one]
    let χC : MulChar F ℂ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
    have hsalie :
        (∑ u : Fˣ, (quadraticChar F (u : F) : ℂ) * ψ (a * (u : F))) =
          AddChar.mulCharKloostermanSum ψ χC a 0 := by
      rw [AddChar.mulCharKloostermanSum_def]; simp [χC, MulChar.ringHomComp_apply]
    have hnorm_χ : ‖χC⁻¹ a‖ = 1 := by
      rw [MulChar.inv_apply']
      rcases quadraticChar_dichotomy (inv_ne_zero ha) with h | h <;>
        simp [χC, MulChar.ringHomComp_apply, h]
    rw [hsalie, AddChar.mulCharKloostermanSum_zero_right ψ χC ha, norm_mul, hnorm_χ, one_mul,
      ← AddChar.quadGaussSum_one_eq_gaussSum hF hψ,
      AddChar.norm_quadGaussSum_eq_sqrt hF hψ one_ne_zero]

private lemma norm_twisted_unit_sum_le_two_mul_sqrt {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (d : ℕ)
    {a : F} (ha : a ≠ 0) (b : F) :
    ‖∑ u : Fˣ, (quadraticChar F (u : F) : ℂ) ^ d * ψ (a * (u : F) + b * ↑u⁻¹)‖ ≤
      2 * Real.sqrt (Fintype.card F) := by
  rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
  · simp_rw [quadraticChar_unit_pow_two_mul, one_mul, ← AddChar.kloostermanSum_def]
    exact AddChar.norm_kloostermanSum_le_two_mul_sqrt_card hψ (Or.inl ha)
  · simp_rw [quadraticChar_unit_pow_two_mul_add_one, ← AddChar.salieSum_eq_sum]
    exact AddChar.norm_salieSum_le_two_mul_sqrt_card hF hψ a b

private lemma quadGaussSum_pow_mul_card_sq_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {d : ℕ} (E : Finset (Fin d → F))
    {t : F} (hN0 : ((E ×ˢ E).filter fun p ↦ quadDist p.1 p.2 = t).card = 0) :
    -((ψ.quadGaussSum (-1)) ^ d * (E.card : ℂ) ^ 2) =
      ∑ ξ : Fin d → F, ((‖∑ x ∈ E, ψ (ξ ⬝ᵥ x)‖ ^ 2 : ℝ) : ℂ) *
        ∑ u : Fˣ, (quadraticChar F (u : F) : ℂ) ^ d *
          ψ (-t * (u : F) + (-(4 : F)⁻¹ * ∑ i : Fin d, ξ i ^ 2) * ↑u⁻¹) := by
  have hprim : ψ.IsPrimitive := AddChar.IsPrimitive.of_ne_one hψ
  have horth : -(E.card : ℂ) ^ 2 =
      ∑ u : Fˣ, ψ (-t * (u : F)) * ∑ x ∈ E, ∑ y ∈ E, ψ ((u : F) * quadDist x y) := by
    have hcount : (Fintype.card F : ℂ) * (((E ×ˢ E).filter fun p ↦ quadDist p.1 p.2 = t).card : ℂ) =
        ∑ x ∈ E, ∑ y ∈ E, ∑ s : F, ψ (s * (quadDist x y - t)) := by
      have h1 : (∑ x ∈ E, ∑ y ∈ E, ∑ s : F, ψ (s * (quadDist x y - t))) =
          ∑ p ∈ E ×ˢ E, if quadDist p.1 p.2 = t then (Fintype.card F : ℂ) else 0 := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        rw [AddChar.sum_mulShift (ψ := ψ) (quadDist x y - t) hprim]
        simp only [sub_eq_zero, Nat.cast_ite, Nat.cast_zero]
      rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hsplit : (∑ x ∈ E, ∑ y ∈ E, ∑ s : F, ψ (s * (quadDist x y - t))) =
        (E.card : ℂ) ^ 2 +
          ∑ u : Fˣ, ψ (-t * (u : F)) * ∑ x ∈ E, ∑ y ∈ E, ψ ((u : F) * quadDist x y) := by
      have hstep (x y : Fin d → F) : (∑ s : F, ψ (s * (quadDist x y - t))) =
          1 + ∑ u : Fˣ, ψ (-t * (u : F)) * ψ ((u : F) * quadDist x y) := by
        rw [Fintype.sum_eq_zero_add_sum_units, zero_mul, ψ.map_zero_eq_one]
        exact congrArg (1 + ·) (Finset.sum_congr rfl fun u _ ↦ by
          rw [← ψ.map_add_eq_mul]; congr 1; ring)
      simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [sq]; congr 1; conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ ↦ by simp_rw [← Finset.mul_sum]
    rw [hN0, Nat.cast_zero, mul_zero, hsplit] at hcount; linear_combination hcount
  let fhat : (Fin d → F) → ℂ := fun ξ ↦ ∑ x ∈ E, ψ (ξ ⬝ᵥ x)
  let b : (Fin d → F) → F := fun ξ ↦ -(4 : F)⁻¹ * ∑ i : Fin d, ξ i ^ 2
  have hunit_fourier (u : Fˣ) :
      (ψ.quadGaussSum (-1)) ^ d * ∑ x ∈ E, ∑ y ∈ E, ψ ((u : F) * quadDist x y) =
        ∑ ξ : Fin d → F, ((‖fhat ξ‖ ^ 2 : ℝ) : ℂ) *
          ((quadraticChar F (u : F) : ℂ) ^ d * ψ (b ξ * ↑u⁻¹)) := by
    have hsq_unit :
        ((quadraticChar F (u : F) : ℂ) ^ d) * ((quadraticChar F (u : F) : ℂ) ^ d) = 1 := by
      rw [← mul_pow, ← Int.cast_mul, ← sq, quadraticChar_sq_one u.ne_zero, Int.cast_one, one_pow]
    have hsum_ξ : (∑ ξ : Fin d → F, ((‖fhat ξ‖ ^ 2 : ℝ) : ℂ) * ψ (b ξ * ↑u⁻¹)) =
        (quadraticChar F (u : F) : ℂ) ^ d * (ψ.quadGaussSum (-1)) ^ d *
          ∑ x ∈ E, ∑ y ∈ E, ψ ((u : F) * quadDist x y) := by
      simp_rw [fhat, norm_sq_fourier_eq_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      simpa [b, quadDist_def] using complete_square_fourier_unit hF hψ u (x - y)
    calc
      (ψ.quadGaussSum (-1)) ^ d * ∑ x ∈ E, ∑ y ∈ E, ψ ((u : F) * quadDist x y)
          = (quadraticChar F (u : F) : ℂ) ^ d *
              ∑ ξ : Fin d → F, ((‖fhat ξ‖ ^ 2 : ℝ) : ℂ) * ψ (b ξ * ↑u⁻¹) := by
            rw [hsum_ξ]; linear_combination
              -(ψ.quadGaussSum (-1)) ^ d * (∑ x ∈ E, ∑ y ∈ E, ψ ((u : F) * quadDist x y)) * hsq_unit
      _ = ∑ ξ : Fin d → F, ((‖fhat ξ‖ ^ 2 : ℝ) : ℂ) *
            ((quadraticChar F (u : F) : ℂ) ^ d * ψ (b ξ * ↑u⁻¹)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ξ _ ↦ by ring
  have h1 : -((ψ.quadGaussSum (-1)) ^ d * (E.card : ℂ) ^ 2) =
      ∑ u : Fˣ, (ψ.quadGaussSum (-1)) ^ d *
        (ψ (-t * (u : F)) * ∑ x ∈ E, ∑ y ∈ E, ψ ((u : F) * quadDist x y)) := by
    rw [← mul_neg, horth, Finset.mul_sum]
  have hrew (u : Fˣ) : (ψ.quadGaussSum (-1)) ^ d *
      (ψ (-t * (u : F)) * ∑ x ∈ E, ∑ y ∈ E, ψ ((u : F) * quadDist x y)) =
        ∑ ξ : Fin d → F, ((‖fhat ξ‖ ^ 2 : ℝ) : ℂ) *
          ((quadraticChar F (u : F) : ℂ) ^ d * ψ (-t * (u : F) + b ξ * ↑u⁻¹)) := by
    rw [mul_left_comm, hunit_fourier u, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ξ _ ↦ by rw [ψ.map_add_eq_mul]; ring
  rw [h1]; simp_rw [hrew]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ξ _ ↦ by rw [← Finset.mul_sum]

/-- **Iosevich–Rudnev finite-field distance theorem (explicit `C = 2` bound)**: over any finite
field `F` with `ringChar F ≠ 2` and in any dimension `d ≥ 2`, every subset `E ⊆ Fin d → F` of
cardinality at least `2 * |F| ^ ((d + 1) / 2)` realizes all elements of `F` as squared distances:
`quadDistSet E = Finset.univ`. -/
theorem quadDistSet_eq_univ_of_two_mul_rpow_le_card {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) {d : ℕ} (hd : 2 ≤ d) (E : Finset (Fin d → F))
    (hE : 2 * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ (E.card : ℝ)) :
    quadDistSet E = Finset.univ := by
  classical
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hE_pos_real : 0 < (E.card : ℝ) := lt_of_lt_of_le (by positivity) hE
  have hE_nonempty : E.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hE_pos_real)
  refine Finset.eq_univ_iff_forall.mpr fun t ↦ ?_
  by_cases ht : t = 0
  · subst ht; exact zero_mem_quadDistSet_of_nonempty hE_nonempty
  · have hcard_char : 1 < Fintype.card (AddChar F ℂ) := by
      rw [AddChar.card_eq]; exact Fintype.one_lt_card
    obtain ⟨ψ, hψ⟩ := Fintype.exists_ne_of_one_lt_card hcard_char 1
    let N : ℕ := ((E ×ˢ E).filter fun p ↦ quadDist p.1 p.2 = t).card
    suffices hN_pos : 0 < N by
      obtain ⟨⟨x, y⟩, hxy⟩ := Finset.card_pos.mp hN_pos
      rw [Finset.mem_filter, Finset.mem_product] at hxy
      exact mem_quadDistSet_iff.mpr ⟨x, hxy.1.1, y, hxy.1.2, hxy.2⟩
    by_contra hN_le
    let fhat : (Fin d → F) → ℂ := fun ξ ↦ ∑ x ∈ E, ψ (ξ ⬝ᵥ x)
    let b : (Fin d → F) → F := fun ξ ↦ -(4 : F)⁻¹ * ∑ i : Fin d, ξ i ^ 2
    let S : (Fin d → F) → ℂ := fun ξ ↦
      ∑ u : Fˣ, (quadraticChar F (u : F) : ℂ) ^ d * ψ (-t * (u : F) + b ξ * ↑u⁻¹)
    have hmaster :
        -((ψ.quadGaussSum (-1)) ^ d * (E.card : ℂ) ^ 2) =
          ∑ ξ : Fin d → F, ((‖fhat ξ‖ ^ 2 : ℝ) : ℂ) * S ξ :=
      quadGaussSum_pow_mul_card_sq_eq hF hψ E (Nat.eq_zero_of_not_pos hN_le)
    set s : ℝ := Real.sqrt q
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hq_pos
    have hs_sq : s ^ 2 = q := Real.sq_sqrt hq_pos.le
    have hlhs_norm :
        ‖-((ψ.quadGaussSum (-1)) ^ d * (E.card : ℂ) ^ 2)‖ = s ^ d * (E.card : ℝ) ^ 2 := by
      rw [norm_neg, norm_mul, norm_pow, norm_pow, Complex.norm_natCast,
        AddChar.norm_quadGaussSum_eq_sqrt hF hψ (neg_ne_zero.mpr one_ne_zero)]
    have hS0_le : ‖S 0‖ ≤ s := by
      have hb0 : b 0 = 0 := by simp [b]
      have hS0_eq : S 0 = ∑ u : Fˣ, (quadraticChar F (u : F) : ℂ) ^ d * ψ (-t * (u : F)) := by
        simp [S, hb0]
      rw [hS0_eq]; exact norm_twisted_unit_sum_zero_le hF hψ d (neg_ne_zero.mpr ht)
    have hS_le (ξ : Fin d → F) : ‖S ξ‖ ≤ 2 * s :=
      norm_twisted_unit_sum_le_two_mul_sqrt hF hψ d (neg_ne_zero.mpr ht) (b ξ)
    have hfhat0 : ‖fhat 0‖ ^ 2 = (E.card : ℝ) ^ 2 := by simp [fhat]
    have hparseval :
        ‖fhat 0‖ ^ 2 + ∑ ξ ∈ univ.erase (0 : Fin d → F), ‖fhat ξ‖ ^ 2 = q ^ d * (E.card : ℝ) := by
      rw [Finset.add_sum_erase univ (fun ξ : Fin d → F ↦ ‖fhat ξ‖ ^ 2)
        (Finset.mem_univ (0 : Fin d → F))]
      exact parseval_fourier_finset (AddChar.IsPrimitive.of_ne_one hψ) E
    have hrhs_norm :
        ‖∑ ξ : Fin d → F, ((‖fhat ξ‖ ^ 2 : ℝ) : ℂ) * S ξ‖ ≤
          s * (2 * q ^ d * (E.card : ℝ) - (E.card : ℝ) ^ 2) := by
      rw [← Finset.add_sum_erase univ (fun ξ : Fin d → F ↦ ((‖fhat ξ‖ ^ 2 : ℝ) : ℂ) * S ξ)
        (Finset.mem_univ (0 : Fin d → F))]
      refine (norm_add_le _ _).trans ?_
      have h0_term : ‖((‖fhat 0‖ ^ 2 : ℝ) : ℂ) * S 0‖ ≤ ‖fhat 0‖ ^ 2 * s := by
        rw [norm_mul, Complex.norm_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left hS0_le (sq_nonneg _)
      have hrest_term :
          ‖∑ ξ ∈ univ.erase (0 : Fin d → F), ((‖fhat ξ‖ ^ 2 : ℝ) : ℂ) * S ξ‖ ≤
            (∑ ξ ∈ univ.erase (0 : Fin d → F), ‖fhat ξ‖ ^ 2) * (2 * s) := by
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun ξ _ ↦ ?_
        rw [norm_mul, Complex.norm_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hS_le ξ) (sq_nonneg _)
      nlinarith [h0_term, hrest_term, hfhat0, hparseval, hs_pos]
    have hbound : s ^ d * (E.card : ℝ) ^ 2 ≤ s * (2 * q ^ d * (E.card : ℝ) - (E.card : ℝ) ^ 2) := by
      rw [← hlhs_norm, hmaster]; exact hrhs_norm
    set k : ℕ := d - 2
    have hk : k + 2 = d := Nat.sub_add_cancel hd
    have hrpow_eq : q ^ (((d : ℝ) + 1) / 2) = s ^ (k + 3) := by
      rw [show s = q ^ ((1 : ℝ) / 2) from Real.sqrt_eq_rpow q,
        ← Real.rpow_natCast (q ^ _), ← Real.rpow_mul hq_pos.le, ← hk]
      congr 1; push_cast; ring
    have hsd_eq : s ^ d = s ^ (k + 2) := by rw [hk]
    have hqd_eq : q ^ d = s ^ (2 * (k + 2)) := by rw [← hk, ← hs_sq, ← pow_mul]
    rw [hrpow_eq] at hE; rw [hsd_eq, hqd_eq] at hbound
    have hmul_E : 2 * s ^ (2 * k + 5) * (E.card : ℝ) ≤ s ^ (k + 2) * (E.card : ℝ) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hE
        (mul_nonneg (pow_nonneg hs_pos.le (k + 2)) hE_pos_real.le)
      linarith [show 2 * s ^ (2 * k + 5) * (E.card : ℝ) =
          s ^ (k + 2) * (E.card : ℝ) * (2 * s ^ (k + 3)) by ring,
        show s ^ (k + 2) * (E.card : ℝ) * (E.card : ℝ) = s ^ (k + 2) * (E.card : ℝ) ^ 2 by ring]
    have hstrict_pos : 0 < s * (E.card : ℝ) ^ 2 := by positivity
    have hrhs_expand : s * (2 * s ^ (2 * (k + 2)) * (E.card : ℝ) - (E.card : ℝ) ^ 2) =
        2 * s ^ (2 * k + 5) * (E.card : ℝ) - s * (E.card : ℝ) ^ 2 := by ring
    linarith

/-- **Iosevich–Rudnev finite-field Erdős–Falconer distance theorem (`|E| ≫ q ^ ((d + 1) / 2)`)**:
there exists an absolute constant `C > 0` (`C = 2`) such that for every finite field `F` with
`ringChar F ≠ 2`, every dimension `d ≥ 2`, and every subset `E ⊆ Fin d → F` satisfying
`C * |F| ^ ((d + 1) / 2) ≤ |E|`, the squared-distance set `quadDistSet E` equals `Finset.univ`. -/
theorem exists_const_quadDistSet_eq_univ :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] {d : ℕ} (E : Finset (Fin d → F)),
        ringChar F ≠ 2 → 2 ≤ d →
        C * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ (E.card : ℝ) →
        quadDistSet E = Finset.univ :=
  ⟨2, two_pos, fun _ _ _ _ E hF hd hE ↦
    quadDistSet_eq_univ_of_two_mul_rpow_le_card hF hd E hE⟩

end IosevichRudnev

/-! ### 4. Concrete intended-domain non-vacuity witness -/

section Witness

/-- Concrete intended-domain witness on `F = ZMod 5`, `d = 2`, and
`E = Finset.univ : Finset (Fin 2 → ZMod 5)` (`|E| = 25`): all hypotheses of
`quadDistSet_eq_univ_of_two_mul_rpow_le_card` (`ringChar (ZMod 5) ≠ 2`, `2 ≤ 2`, and
`2 * 5 ^ ((2 + 1) / 2) ≤ 25`, since `(2 * 5 ^ (3 / 2)) ^ 2 = 500 ≤ 625 = 25 ^ 2`) hold
simultaneously, and `quadDistSet E = Finset.univ`. -/
theorem quadDistSet_zmod_five_fin_two_witness :
    ringChar (ZMod 5) ≠ 2 ∧ (2 : ℕ) ≤ 2 ∧
      2 * (Fintype.card (ZMod 5) : ℝ) ^ (((2 : ℝ) + 1) / 2) ≤
        ((Finset.univ : Finset (Fin 2 → ZMod 5)).card : ℝ) ∧
      quadDistSet (Finset.univ : Finset (Fin 2 → ZMod 5)) = Finset.univ := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hchar : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hcard_le : 2 * (Fintype.card (ZMod 5) : ℝ) ^ (((2 : ℝ) + 1) / 2) ≤
      ((Finset.univ : Finset (Fin 2 → ZMod 5)).card : ℝ) := by
    have hcard5 : (Fintype.card (ZMod 5) : ℝ) = 5 := by simp [ZMod.card]
    have hcardE : ((Finset.univ : Finset (Fin 2 → ZMod 5)).card : ℝ) = 25 := by simp [ZMod.card]
    rw [hcard5, hcardE]
    have hsq : (2 * (5 : ℝ) ^ (((2 : ℝ) + 1) / 2)) ^ 2 = 500 := by
      rw [mul_pow, ← Real.rpow_natCast ((5 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]
      rw [show (((2 : ℝ) + 1) / 2) * ((2 : ℕ) : ℝ) = 3 by push_cast; ring]; norm_num
    have hnonneg : 0 ≤ 2 * (5 : ℝ) ^ (((2 : ℝ) + 1) / 2) := by positivity
    nlinarith [sq_nonneg (25 - 2 * (5 : ℝ) ^ (((2 : ℝ) + 1) / 2))]
  exact ⟨hchar, le_rfl, hcard_le,
    quadDistSet_eq_univ_of_two_mul_rpow_le_card hchar le_rfl Finset.univ hcard_le⟩

end Witness

end Papers.arxiv_2208_04399
