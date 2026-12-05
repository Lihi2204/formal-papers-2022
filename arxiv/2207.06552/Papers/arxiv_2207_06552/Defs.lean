module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Akula, Ghaith Hiary, "New Formulas
   for the Riemann Zeta Function", arXiv:2207.06552, https://arxiv.org/abs/2207.06552v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Matrix.Mul
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the Akula--Hiary Zeta Series

This module defines the divisor indexing, periodic divisor-sum weights, moment-vanishing system,
square matrix `A`, infinite block series `Z_m(s)`, divisor Dirichlet polynomial, and truncation
tail estimate from Akula--Hiary (`arXiv:2207.06552`).

## Main declarations

* `Papers.arxiv_2207_06552.divisorOrderEmb` and `Papers.arxiv_2207_06552.divisorAt`: the
  increasing enumeration `d_1 < d_2 < ... < d_{d(m)}` of the positive divisors of `m`.
* `Papers.arxiv_2207_06552.divisorSumWeights` and `Papers.arxiv_2207_06552.divisorWeightsVec`:
  the `m`-periodic divisor-sum weights `b_k = ∑_{d_j ∣ k} a_j`, their restriction to
  `k = 1, ..., m`, and injectivity (`divisorWeightsVec_injective`).
* `Papers.arxiv_2207_06552.VanishesLowMoments`, `Papers.arxiv_2207_06552.vanishingMatrix`, and
  `Papers.arxiv_2207_06552.akulaHiaryMatrix`: the `d(m) × m` moment-vanishing matrix `B`, the
  `d(m) × d(m)` Akula--Hiary matrix `A`, and the equivalence `B *ᵥ b(a) = A *ᵥ a`.
* `Papers.arxiv_2207_06552.innerBlockSum`, `Papers.arxiv_2207_06552.akulaHiarySeries`,
  `Papers.arxiv_2207_06552.divisorDirichletPoly`, and
  `Papers.arxiv_2207_06552.truncationTailBound`: the block inner sum, the series `Z_m(s)`,
  the finite divisor Dirichlet polynomial `∑ a_j d_j^{-s}`, and the integral tail bound
  `\mathcal{T}(s, N)`.

## Source correspondence

* `\eqref{mainformula}` (`arXiv:2207.06552`, Section 1): `divisorDirichletPoly` and
  `akulaHiarySeries` (with inner block `innerBlockSum`).
* `\eqref{bkequation}` and `\eqref{bkvanishing}` (`arXiv:2207.06552`, Sections 2.1--2.2):
  `VanishesLowMoments`, `vanishesLowMoments_iff_cpow`, `vanishesLowMoments_iff_nonpos_int`, and
  `vanishingMatrix`.
* `\eqref{bkaj}` (`arXiv:2207.06552`, Section 2.3): `divisorSumWeights` and `divisorWeightsVec`.
* `\eqref{Aij_entries}` and `\eqref{Aijformula}` (`arXiv:2207.06552`, Section 2.3):
  `akulaHiaryMatrix` and `vanishingMatrix_mulVec_divisorWeightsVec`.
* `\label{numerical_experiments}` (`arXiv:2207.06552`, Section 4.1): `truncationTailBound`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_06552

open scoped BigOperators Matrix

/-! ### Increasing enumeration of positive divisors -/

/-- The order-preserving embedding from `Fin (Nat.divisors m).card` onto `Nat.divisors m`,
enumerating the positive divisors of `m` in strictly increasing order. -/
def divisorOrderEmb (m : ℕ) : Fin (Nat.divisors m).card ↪o ℕ :=
  Finset.orderEmbOfFin (Nat.divisors m) rfl

/-- Definitional unfolding of `divisorOrderEmb`. -/
theorem divisorOrderEmb_def (m : ℕ) :
    divisorOrderEmb m = Finset.orderEmbOfFin (Nat.divisors m) rfl :=
  rfl

/-- The `j`-th positive divisor of `m` (0-indexed) in strictly increasing order. -/
def divisorAt (m : ℕ) (j : Fin (Nat.divisors m).card) : ℕ :=
  divisorOrderEmb m j

/-- Definitional unfolding of `divisorAt`. -/
theorem divisorAt_def (m : ℕ) (j : Fin (Nat.divisors m).card) :
    divisorAt m j = divisorOrderEmb m j :=
  rfl

/-- `divisorAt m` is strictly increasing. -/
theorem divisorAt_strictMono (m : ℕ) : StrictMono (divisorAt m) :=
  (divisorOrderEmb m).strictMono

/-- `divisorAt m` is injective. -/
theorem divisorAt_injective (m : ℕ) : Function.Injective (divisorAt m) :=
  (divisorOrderEmb m).injective

/-- Every value `divisorAt m j` belongs to `Nat.divisors m`. -/
theorem divisorAt_mem_divisors (m : ℕ) (j : Fin (Nat.divisors m).card) :
    divisorAt m j ∈ Nat.divisors m :=
  Finset.orderEmbOfFin_mem (Nat.divisors m) rfl j

/-- Every `divisorAt m j` divides `m`. -/
@[simp]
theorem divisorAt_dvd (m : ℕ) (j : Fin (Nat.divisors m).card) : divisorAt m j ∣ m :=
  Nat.dvd_of_mem_divisors (divisorAt_mem_divisors m j)

/-- Every `divisorAt m j` is strictly positive. -/
theorem divisorAt_pos (m : ℕ) (j : Fin (Nat.divisors m).card) : 0 < divisorAt m j :=
  Nat.pos_of_mem_divisors (divisorAt_mem_divisors m j)

/-- Every `divisorAt m j` is at most `m`. -/
theorem divisorAt_le (m : ℕ) (j : Fin (Nat.divisors m).card) : divisorAt m j ≤ m :=
  Nat.divisor_le (divisorAt_mem_divisors m j)

/-- Every `divisorAt m j` is nonzero. -/
theorem divisorAt_ne_zero (m : ℕ) (j : Fin (Nat.divisors m).card) : divisorAt m j ≠ 0 :=
  (divisorAt_pos m j).ne'

/-- For `1 ≤ m`, the smallest divisor `divisorAt m 0` equals `1`. -/
theorem divisorAt_zero {m : ℕ} (hm : 1 ≤ m) (hcard : 0 < (Nat.divisors m).card) :
    divisorAt m ⟨0, hcard⟩ = 1 := by
  rw [divisorAt_def, divisorOrderEmb_def, Finset.orderEmbOfFin_zero rfl hcard]
  refine le_antisymm ?_ (Nat.pos_of_mem_divisors (Finset.min'_mem _ _))
  exact Finset.min'_le _ 1 (Nat.one_mem_divisors.mpr (by omega))

/-- For `1 ≤ m`, the largest divisor `divisorAt m (d(m) - 1)` equals `m`. -/
theorem divisorAt_last {m : ℕ} (hm : 1 ≤ m) (hcard : 0 < (Nat.divisors m).card) :
    divisorAt m ⟨(Nat.divisors m).card - 1, Nat.sub_lt hcard Nat.one_pos⟩ = m := by
  rw [divisorAt_def, divisorOrderEmb_def, Finset.orderEmbOfFin_last rfl hcard]
  refine le_antisymm (Nat.divisor_le (Finset.max'_mem _ _)) ?_
  exact Finset.le_max' _ m (Nat.mem_divisors_self m (by omega))

/-- Summing `f ∘ divisorAt m` over `Fin (Nat.divisors m).card` equals summing `f` over
`Nat.divisors m`. -/
theorem sum_divisorAt_eq_sum_divisors {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    ∑ j : Fin (Nat.divisors m).card, f (divisorAt m j) = ∑ d ∈ Nat.divisors m, f d := by
  have hmap : Finset.univ.map (divisorOrderEmb m).toEmbedding = Nat.divisors m :=
    Finset.map_orderEmbOfFin_univ (Nat.divisors m) rfl
  conv_rhs => rw [← hmap, Finset.sum_map]
  rfl

/-- Every element of `Nat.divisors m` is of the form `divisorAt m j`. -/
theorem exists_divisorAt_eq {m d : ℕ} (hd : d ∈ Nat.divisors m) :
    ∃ j : Fin (Nat.divisors m).card, divisorAt m j = d := by
  have himg : d ∈ Finset.image (divisorOrderEmb m) Finset.univ := by
    rw [divisorOrderEmb_def, Finset.image_orderEmbOfFin_univ]
    exact hd
  rcases Finset.mem_image.mp himg with ⟨j, _, hj⟩
  exact ⟨j, hj⟩

/-- Identification of `divisorAt m` with a strictly increasing list enumerating `Nat.divisors m`. -/
theorem divisorAt_eq_of_sorted_toFinset {m : ℕ} {l : List ℕ} (hl : l.Pairwise (· < ·))
    (hset : l.toFinset = Nat.divisors m) (hlen : (Nat.divisors m).card = l.length)
    (j : Fin (Nat.divisors m).card) :
    divisorAt m j = l[j.1]'(hlen ▸ j.2) := by
  let f : Fin (Nat.divisors m).card → ℕ := fun i ↦ l[i.1]'(hlen ▸ i.2)
  have hf_mem : ∀ i : Fin (Nat.divisors m).card, f i ∈ Nat.divisors m := by
    intro i
    rw [← hset, List.mem_toFinset]
    exact List.getElem_mem _
  have hf_mono : StrictMono f := by
    intro i₁ i₂ hi
    exact (List.pairwise_iff_getElem.mp hl) i₁.1 i₂.1 (hlen ▸ i₁.2) (hlen ▸ i₂.2) hi
  have huniq : f = divisorOrderEmb m :=
    Finset.orderEmbOfFin_unique (s := Nat.divisors m) rfl hf_mem hf_mono
  exact (congrFun huniq j).symm

/-! ### Periodic divisor-sum weights -/

/-- Periodic divisor-sum weight `b_k = ∑_{d_j ∣ k} a_j` attached to divisor coefficients `a`. -/
def divisorSumWeights {R : Type*} [AddCommMonoid R] (m : ℕ)
    (a : Fin (Nat.divisors m).card → R) (k : ℕ) : R :=
  ∑ j : Fin (Nat.divisors m).card, if divisorAt m j ∣ k then a j else 0

/-- Definitional unfolding of `divisorSumWeights`. -/
theorem divisorSumWeights_def {R : Type*} [AddCommMonoid R] (m : ℕ)
    (a : Fin (Nat.divisors m).card → R) (k : ℕ) :
    divisorSumWeights m a k =
      ∑ j : Fin (Nat.divisors m).card, if divisorAt m j ∣ k then a j else 0 :=
  rfl

/-- Periodicity of `divisorSumWeights` under adding `m * n`. -/
theorem divisorSumWeights_add_mul {R : Type*} [AddCommMonoid R] (m : ℕ)
    (a : Fin (Nat.divisors m).card → R) (k n : ℕ) :
    divisorSumWeights m a (k + m * n) = divisorSumWeights m a k := by
  simp only [divisorSumWeights_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdvd : divisorAt m j ∣ m * n := dvd_mul_of_dvd_left (divisorAt_dvd m j) n
  simp [Nat.dvd_add_left hdvd]

/-- Periodicity of `divisorSumWeights` under adding `m * n` on the left. -/
theorem divisorSumWeights_mul_add {R : Type*} [AddCommMonoid R] (m : ℕ)
    (a : Fin (Nat.divisors m).card → R) (n k : ℕ) :
    divisorSumWeights m a (m * n + k) = divisorSumWeights m a k := by
  rw [Nat.add_comm, divisorSumWeights_add_mul]

/-- Periodicity of `divisorSumWeights` with period `m`. -/
theorem divisorSumWeights_add_self {R : Type*} [AddCommMonoid R] (m : ℕ)
    (a : Fin (Nat.divisors m).card → R) (k : ℕ) :
    divisorSumWeights m a (k + m) = divisorSumWeights m a k := by
  simpa using divisorSumWeights_add_mul m a k 1

/-- Functoriality of `divisorSumWeights` under an additive monoid homomorphism. -/
theorem divisorSumWeights_map {R S : Type*} [AddCommMonoid R] [AddCommMonoid S]
    (f : R →+ S) (m : ℕ) (a : Fin (Nat.divisors m).card → R) (k : ℕ) :
    f (divisorSumWeights m a k) = divisorSumWeights m (f ∘ a) k := by
  simp only [divisorSumWeights_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

/-- The length-`m` weight vector `(b_1, ..., b_m)` defined by `b_k = divisorSumWeights m a k` for
`1 ≤ k ≤ m` (0-indexed at `k.1 + 1`). -/
def divisorWeightsVec {R : Type*} [AddCommMonoid R] (m : ℕ)
    (a : Fin (Nat.divisors m).card → R) : Fin m → R :=
  fun k ↦ divisorSumWeights m a (k.1 + 1)

/-- Definitional unfolding of `divisorWeightsVec`. -/
theorem divisorWeightsVec_def {R : Type*} [AddCommMonoid R] (m : ℕ)
    (a : Fin (Nat.divisors m).card → R) :
    divisorWeightsVec m a = fun k ↦ divisorSumWeights m a (k.1 + 1) :=
  rfl

/-- Evaluation of `divisorWeightsVec` at index `k : Fin m`. -/
@[simp, grind =]
theorem divisorWeightsVec_apply {R : Type*} [AddCommMonoid R] (m : ℕ)
    (a : Fin (Nat.divisors m).card → R) (k : Fin m) :
    divisorWeightsVec m a k = divisorSumWeights m a (k.1 + 1) :=
  rfl

/-- Functoriality of `divisorWeightsVec` under an additive monoid homomorphism. -/
theorem divisorWeightsVec_map {R S : Type*} [AddCommMonoid R] [AddCommMonoid S]
    (f : R →+ S) (m : ℕ) (a : Fin (Nat.divisors m).card → R) :
    f ∘ divisorWeightsVec m a = divisorWeightsVec m (f ∘ a) := by
  ext k
  exact divisorSumWeights_map f m a (k.1 + 1)

/-- Injectivity of `divisorWeightsVec m` when `1 ≤ m`: distinct divisor-coefficient vectors
produce distinct periodic weight vectors. -/
theorem divisorWeightsVec_injective {R : Type*} [AddCommGroup R] {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective
      (divisorWeightsVec m : (Fin (Nat.divisors m).card → R) → Fin m → R) := by
  classical
  intro a₁ a₂ h
  by_contra hne
  have hex : ∃ j, a₁ j ≠ a₂ j := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  let S : Finset (Fin (Nat.divisors m).card) := Finset.univ.filter (fun j ↦ a₁ j ≠ a₂ j)
  have hS : S.Nonempty := by
    rcases hex with ⟨j, hj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let j₀ : Fin (Nat.divisors m).card := S.min' hS
  have hj₀_mem : j₀ ∈ S := Finset.min'_mem S hS
  have hj₀_ne : a₁ j₀ ≠ a₂ j₀ := (Finset.mem_filter.mp hj₀_mem).2
  have hj₀_min : ∀ j : Fin (Nat.divisors m).card, j < j₀ → a₁ j = a₂ j := by
    intro j hj
    by_contra hne_j
    have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne_j⟩
    exact absurd (Finset.min'_le S j hj_mem) (not_le_of_gt hj)
  have hd_pos : 0 < divisorAt m j₀ := divisorAt_pos m j₀
  have hd_le : divisorAt m j₀ ≤ m := divisorAt_le m j₀
  have hk₀_lt : divisorAt m j₀ - 1 < m :=
    lt_of_le_of_lt (Nat.sub_le_sub_right hd_le 1) (Nat.sub_lt hm Nat.one_pos)
  let k₀ : Fin m := ⟨divisorAt m j₀ - 1, hk₀_lt⟩
  have hk₀_eq : k₀.1 + 1 = divisorAt m j₀ := Nat.sub_add_cancel hd_pos
  have hval := congrFun h k₀
  simp only [divisorWeightsVec_apply, divisorSumWeights_def, hk₀_eq] at hval
  rw [← Finset.add_sum_erase Finset.univ
      (fun j ↦ if divisorAt m j ∣ divisorAt m j₀ then a₁ j else 0) (Finset.mem_univ j₀),
    ← Finset.add_sum_erase Finset.univ
      (fun j ↦ if divisorAt m j ∣ divisorAt m j₀ then a₂ j else 0) (Finset.mem_univ j₀)] at hval
  simp only [dvd_refl, ↓reduceIte] at hval
  have htail :
      (∑ j ∈ Finset.univ.erase j₀, if divisorAt m j ∣ divisorAt m j₀ then a₁ j else 0) =
        ∑ j ∈ Finset.univ.erase j₀, if divisorAt m j ∣ divisorAt m j₀ then a₂ j else 0 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_ne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
    rcases lt_trichotomy j j₀ with hj_lt | rfl | hj_gt
    · rw [hj₀_min j hj_lt]
    · exact absurd rfl hj_ne
    · have hndvd : ¬ (divisorAt m j ∣ divisorAt m j₀) :=
        Nat.not_dvd_of_pos_of_lt hd_pos (divisorAt_strictMono m hj_gt)
      simp [hndvd]
  rw [htail] at hval
  exact hj₀_ne (add_right_cancel hval)

/-- Non-vanishing of `divisorWeightsVec m a` when `1 ≤ m` and `a ≠ 0`. -/
theorem divisorWeightsVec_ne_zero {R : Type*} [AddCommGroup R] {m : ℕ} (hm : 1 ≤ m)
    {a : Fin (Nat.divisors m).card → R} (ha : a ≠ 0) :
    divisorWeightsVec m a ≠ 0 := by
  intro h
  refine ha (divisorWeightsVec_injective hm ?_)
  ext k
  rw [h]
  simp [divisorWeightsVec_apply, divisorSumWeights_def]

/-! ### Moment-vanishing conditions and matrices `B` and `A` -/

/-- The low-moment vanishing condition `∑_{k=1}^m b_k k^r = 0` for all `0 ≤ r < d(m)`. -/
def VanishesLowMoments {R : Type*} [Semiring R] (m : ℕ) (b : Fin m → R) : Prop :=
  ∀ r : ℕ, r < (Nat.divisors m).card → ∑ k : Fin m, b k * ((k.1 + 1 : ℕ) : R) ^ r = 0

/-- Definitional unfolding of `VanishesLowMoments`. -/
theorem vanishesLowMoments_def {R : Type*} [Semiring R] (m : ℕ) (b : Fin m → R) :
    VanishesLowMoments m b ↔
      ∀ r : ℕ, r < (Nat.divisors m).card → ∑ k : Fin m, b k * ((k.1 + 1 : ℕ) : R) ^ r = 0 :=
  Iff.rfl

/-- Equivalence between `VanishesLowMoments` over `ℂ` and complex-power vanishing at
`s = 0, -1, ..., 1 - d(m)`. -/
theorem vanishesLowMoments_iff_cpow {m : ℕ} {b : Fin m → ℂ} :
    VanishesLowMoments m b ↔
      ∀ r : ℕ, r < (Nat.divisors m).card →
        ∑ k : Fin m, b k * ((k.1 + 1 : ℕ) : ℂ) ^ (-(-(r : ℂ))) = 0 := by
  rw [vanishesLowMoments_def]
  refine forall₂_congr fun r _ ↦ ?_
  simp [Complex.cpow_natCast]

/-- Equivalence between `VanishesLowMoments` over `ℂ` and complex-power vanishing at
nonpositive integers `1 - d(m) ≤ s ≤ 0` (`\eqref{bkequation}`). -/
theorem vanishesLowMoments_iff_nonpos_int {m : ℕ} {b : Fin m → ℂ} :
    VanishesLowMoments m b ↔
      ∀ s : ℤ, 1 - ((Nat.divisors m).card : ℤ) ≤ s → s ≤ 0 →
        ∑ k : Fin m, b k * ((k.1 + 1 : ℕ) : ℂ) ^ (-s) = 0 := by
  rw [vanishesLowMoments_def]
  constructor
  · intro hb s hs1 hs2
    have hpow :
        ∀ k : Fin m, ((k.1 + 1 : ℕ) : ℂ) ^ (-s) = ((k.1 + 1 : ℕ) : ℂ) ^ (-s).toNat := by
      intro k
      have hs_eq : (-s : ℤ) = ((-s).toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
      conv_lhs => rw [hs_eq, zpow_natCast]
    simp_rw [hpow]
    exact hb (-s).toNat (by omega)
  · intro hs r hr
    have hpow :
        ∀ k : Fin m, ((k.1 + 1 : ℕ) : ℂ) ^ r = ((k.1 + 1 : ℕ) : ℂ) ^ (-(-(r : ℤ))) := by
      intro k
      rw [neg_neg, zpow_natCast]
    simp_rw [hpow]
    exact hs (-(r : ℤ)) (by omega) (by omega)

/-- Preservation of `VanishesLowMoments` under a ring homomorphism. -/
theorem vanishesLowMoments_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    {m : ℕ} {b : Fin m → R} (hb : VanishesLowMoments m b) :
    VanishesLowMoments m (f ∘ b) := by
  rw [vanishesLowMoments_def] at hb ⊢
  intro r hr
  have hsum :
      ∑ k : Fin m, (f ∘ b) k * ((k.1 + 1 : ℕ) : S) ^ r =
        f (∑ k : Fin m, b k * ((k.1 + 1 : ℕ) : R) ^ r) := by
    simp [map_sum]
  rw [hsum, hb r hr, map_zero]

/-- The `d(m) × m` moment-vanishing matrix `B` with entry `(r, k) ↦ (k + 1)^r` (0-indexed). -/
def vanishingMatrix (R : Type*) [Semiring R] (m : ℕ) :
    Matrix (Fin (Nat.divisors m).card) (Fin m) R :=
  Matrix.of fun r k ↦ ((k.1 + 1 : ℕ) : R) ^ r.1

/-- Definitional unfolding of `vanishingMatrix`. -/
theorem vanishingMatrix_def (R : Type*) [Semiring R] (m : ℕ) :
    vanishingMatrix R m = Matrix.of fun r k ↦ ((k.1 + 1 : ℕ) : R) ^ r.1 :=
  rfl

/-- Entry formula for `vanishingMatrix`. -/
@[simp, grind =]
theorem vanishingMatrix_apply (R : Type*) [Semiring R] (m : ℕ)
    (r : Fin (Nat.divisors m).card) (k : Fin m) :
    vanishingMatrix R m r k = ((k.1 + 1 : ℕ) : R) ^ r.1 :=
  rfl

/-- Action of `vanishingMatrix R m` on a vector `b : Fin m → R`. -/
theorem vanishingMatrix_mulVec {R : Type*} [Semiring R] (m : ℕ) (b : Fin m → R)
    (r : Fin (Nat.divisors m).card) :
    (vanishingMatrix R m *ᵥ b) r = ∑ k : Fin m, ((k.1 + 1 : ℕ) : R) ^ r.1 * b k := by
  simp [Matrix.mulVec, dotProduct]

/-- Functoriality of `vanishingMatrix` under a ring homomorphism. -/
theorem vanishingMatrix_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (m : ℕ) :
    (vanishingMatrix R m).map f = vanishingMatrix S m := by
  ext r k
  simp

/-- Characterization of `VanishesLowMoments m b` as membership in the right kernel of
`vanishingMatrix R m`. -/
theorem vanishesLowMoments_iff_vanishingMatrix_mulVec_eq_zero {R : Type*} [CommSemiring R]
    {m : ℕ} {b : Fin m → R} :
    VanishesLowMoments m b ↔ vanishingMatrix R m *ᵥ b = 0 := by
  rw [vanishesLowMoments_def, funext_iff, Fin.forall_iff]
  refine forall₂_congr fun r hr ↦ ?_
  have hmul : (vanishingMatrix R m *ᵥ b) ⟨r, hr⟩ = ∑ k : Fin m, b k * ((k.1 + 1 : ℕ) : R) ^ r := by
    rw [vanishingMatrix_mulVec]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact mul_comm _ _
  rw [hmul, Pi.zero_apply]

/-- The `d(m) × d(m)` Akula--Hiary matrix `A` with `(i, j)`-entry
`∑_{n=1}^{m / d_j} (d_j * n)^i` (0-indexed). -/
def akulaHiaryMatrix (R : Type*) [Semiring R] (m : ℕ) :
    Matrix (Fin (Nat.divisors m).card) (Fin (Nat.divisors m).card) R :=
  Matrix.of fun i j ↦ ∑ n ∈ Finset.Icc 1 (m / divisorAt m j), ((divisorAt m j * n : ℕ) : R) ^ i.1

/-- Definitional unfolding of `akulaHiaryMatrix`. -/
theorem akulaHiaryMatrix_def (R : Type*) [Semiring R] (m : ℕ) :
    akulaHiaryMatrix R m =
      Matrix.of fun i j ↦
        ∑ n ∈ Finset.Icc 1 (m / divisorAt m j), ((divisorAt m j * n : ℕ) : R) ^ i.1 :=
  rfl

/-- Entry formula for `akulaHiaryMatrix`. -/
@[simp, grind =]
theorem akulaHiaryMatrix_apply (R : Type*) [Semiring R] (m : ℕ)
    (i j : Fin (Nat.divisors m).card) :
    akulaHiaryMatrix R m i j =
      ∑ n ∈ Finset.Icc 1 (m / divisorAt m j), ((divisorAt m j * n : ℕ) : R) ^ i.1 :=
  rfl

/-- Functoriality of `akulaHiaryMatrix` under a ring homomorphism. -/
theorem akulaHiaryMatrix_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (m : ℕ) :
    (akulaHiaryMatrix R m).map f = akulaHiaryMatrix S m := by
  ext i j
  simp [map_sum]

/-- Identity `vanishingMatrix R m *ᵥ divisorWeightsVec m a = akulaHiaryMatrix R m *ᵥ a`
relating the `d(m) × m` moment matrix `B` and the `d(m) × d(m)` matrix `A`. -/
theorem vanishingMatrix_mulVec_divisorWeightsVec {R : Type*} [CommSemiring R] (m : ℕ)
    (a : Fin (Nat.divisors m).card → R) :
    vanishingMatrix R m *ᵥ divisorWeightsVec m a = akulaHiaryMatrix R m *ᵥ a := by
  ext i
  rw [vanishingMatrix_mulVec]
  simp only [divisorWeightsVec_apply, divisorSumWeights_def, Matrix.mulVec, dotProduct,
    akulaHiaryMatrix_apply]
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_mul]
  have hd_pos : 0 < divisorAt m j := divisorAt_pos m j
  have hd_dvd : divisorAt m j ∣ m := divisorAt_dvd m j
  refine Finset.sum_bij
    (fun k _ ↦ (k.1 + 1) / divisorAt m j)
    (fun k hk ↦ ?_)
    (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
    (fun n hn ↦ ?_)
    (fun k hk ↦ ?_)
  · rw [Finset.mem_filter] at hk
    have hd_k : divisorAt m j ∣ k.1 + 1 := hk.2
    have hmul : divisorAt m j * ((k.1 + 1) / divisorAt m j) = k.1 + 1 :=
      Nat.mul_div_cancel' hd_k
    have hpos : 0 < (k.1 + 1) / divisorAt m j := by
      by_contra h0
      have h0' : (k.1 + 1) / divisorAt m j = 0 := Nat.eq_zero_of_not_pos h0
      rw [h0', mul_zero] at hmul
      exact Nat.succ_ne_zero k.1 hmul.symm
    have hle : (k.1 + 1) / divisorAt m j ≤ m / divisorAt m j :=
      Nat.div_le_div_right (Nat.succ_le_of_lt k.2)
    exact Finset.mem_Icc.mpr ⟨hpos, hle⟩
  · rw [Finset.mem_filter] at hk₁ hk₂
    have h1 : divisorAt m j * ((k₁.1 + 1) / divisorAt m j) = k₁.1 + 1 :=
      Nat.mul_div_cancel' hk₁.2
    have h2 : divisorAt m j * ((k₂.1 + 1) / divisorAt m j) = k₂.1 + 1 :=
      Nat.mul_div_cancel' hk₂.2
    rw [h, h2] at h1
    exact Fin.ext (Nat.succ.inj h1).symm
  · rw [Finset.mem_Icc] at hn
    have h1 : 1 ≤ divisorAt m j * n := Nat.mul_pos hd_pos hn.1
    have h2 : divisorAt m j * n ≤ m := by
      calc
        divisorAt m j * n ≤ divisorAt m j * (m / divisorAt m j) := Nat.mul_le_mul_left _ hn.2
        _ = m := Nat.mul_div_cancel' hd_dvd
    refine ⟨⟨divisorAt m j * n - 1, by omega⟩, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp [Nat.sub_add_cancel h1]
    · dsimp
      rw [Nat.sub_add_cancel h1, Nat.mul_div_cancel_left _ hd_pos]
  · rw [Finset.mem_filter] at hk
    have hmul : divisorAt m j * ((k.1 + 1) / divisorAt m j) = k.1 + 1 :=
      Nat.mul_div_cancel' hk.2
    rw [hmul, mul_comm]

/-- Equivalence between `VanishesLowMoments m (divisorWeightsVec m a)` and
`akulaHiaryMatrix R m *ᵥ a = 0`. -/
theorem vanishesLowMoments_divisorWeightsVec_iff {R : Type*} [CommSemiring R] {m : ℕ}
    {a : Fin (Nat.divisors m).card → R} :
    VanishesLowMoments m (divisorWeightsVec m a) ↔ akulaHiaryMatrix R m *ᵥ a = 0 := by
  rw [vanishesLowMoments_iff_vanishingMatrix_mulVec_eq_zero,
    vanishingMatrix_mulVec_divisorWeightsVec]

/-- Any right-kernel vector of `akulaHiaryMatrix R m` induces weights satisfying
`VanishesLowMoments`. -/
theorem vanishesLowMoments_divisorWeightsVec_of_mulVec_eq_zero {R : Type*} [CommSemiring R]
    {m : ℕ} {a : Fin (Nat.divisors m).card → R} (h : akulaHiaryMatrix R m *ᵥ a = 0) :
    VanishesLowMoments m (divisorWeightsVec m a) :=
  vanishesLowMoments_divisorWeightsVec_iff.mpr h

/-! ### Akula--Hiary Dirichlet series and truncation tail estimate -/

/-- The `n`-th block inner sum `∑_{k=1}^m b_k / (m * n + k)^s` of `Z_m(s)`. -/
noncomputable def innerBlockSum (m : ℕ) (b : Fin m → ℂ) (s : ℂ) (n : ℕ) : ℂ :=
  ∑ k : Fin m, b k / ((m * n + (k.1 + 1) : ℕ) : ℂ) ^ s

/-- Definitional unfolding of `innerBlockSum`. -/
theorem innerBlockSum_def (m : ℕ) (b : Fin m → ℂ) (s : ℂ) (n : ℕ) :
    innerBlockSum m b s n = ∑ k : Fin m, b k / ((m * n + (k.1 + 1) : ℕ) : ℂ) ^ s :=
  rfl

/-- The Akula--Hiary series `Z_m(s) = ∑'_{n=0}^∞ ∑_{k=1}^m b_k / (m * n + k)^s`. -/
noncomputable def akulaHiarySeries (m : ℕ) (b : Fin m → ℂ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, innerBlockSum m b s n

/-- Definitional unfolding of `akulaHiarySeries`. -/
theorem akulaHiarySeries_def (m : ℕ) (b : Fin m → ℂ) (s : ℂ) :
    akulaHiarySeries m b s = ∑' n : ℕ, innerBlockSum m b s n :=
  rfl

/-- The finite divisor Dirichlet polynomial `∑_{j=1}^{d(m)} a_j / d_j^s` multiplying `ζ(s)`. -/
noncomputable def divisorDirichletPoly (m : ℕ) (a : Fin (Nat.divisors m).card → ℂ)
    (s : ℂ) : ℂ :=
  ∑ j : Fin (Nat.divisors m).card, a j / ((divisorAt m j : ℕ) : ℂ) ^ s

/-- Definitional unfolding of `divisorDirichletPoly`. -/
theorem divisorDirichletPoly_def (m : ℕ) (a : Fin (Nat.divisors m).card → ℂ) (s : ℂ) :
    divisorDirichletPoly m a s =
      ∑ j : Fin (Nat.divisors m).card, a j / ((divisorAt m j : ℕ) : ℂ) ^ s :=
  rfl

/-- The integral truncation tail factor `\mathcal{T}(s, N)` approximating
`∑_{n=N}^∞ (m * n + m / 2)^{-(\mathrm{Re}(s) + d(m))}` on the intended domain `1 ≤ m`,
`1 ≤ N`, and `\mathrm{Re}(s) + d(m) > 1`. -/
noncomputable def truncationTailBound (m : ℕ) (s : ℂ) (N : ℕ) : ℝ :=
  1 / ((m : ℝ) * (s.re + ((Nat.divisors m).card : ℝ) - 1) *
    ((m : ℝ) * (N : ℝ) - (m : ℝ) / 2) ^ (s.re + ((Nat.divisors m).card : ℝ) - 1))

/-- Definitional unfolding of `truncationTailBound`. -/
theorem truncationTailBound_def (m : ℕ) (s : ℂ) (N : ℕ) :
    truncationTailBound m s N =
      1 / ((m : ℝ) * (s.re + ((Nat.divisors m).card : ℝ) - 1) *
        ((m : ℝ) * (N : ℝ) - (m : ℝ) / 2) ^ (s.re + ((Nat.divisors m).card : ℝ) - 1)) :=
  rfl

/-- Positivity of `truncationTailBound m s N` when `1 ≤ m`, `1 ≤ N`, and
`1 < s.re + (Nat.divisors m).card`. -/
theorem truncationTailBound_pos {m N : ℕ} {s : ℂ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    (hs : 1 < s.re + ((Nat.divisors m).card : ℝ)) :
    0 < truncationTailBound m s N := by
  rw [truncationTailBound_def]
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hbase : 0 < (m : ℝ) * (N : ℝ) - (m : ℝ) / 2 := by nlinarith
  have hexp : 0 < s.re + ((Nat.divisors m).card : ℝ) - 1 := by linarith
  positivity

end Papers.arxiv_2207_06552
