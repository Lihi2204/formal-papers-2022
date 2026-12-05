module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhicong Lin, Huan Xiong, Sherry H.F. Yan,
   "Combinatorics of integer partitions with prescribed perimeter", arXiv:2204.02879,
   https://arxiv.org/abs/2204.02879, DOI: https://doi.org/10.1016/j.jcta.2023.105747. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2204_02879.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Geometric

/-!
# Generating Functions for Prescribed-Perimeter Partitions (`rep` and `even`)

This module formalizes the bivariate and univariate generating-function theorems of Section 2.2
(`main.tex:371-413`) of Lin--Xiong--Yan (`arXiv:2204.02879`):

- `distEvenBivSeries`, `fixedLargestPartSeries`: the bivariate generating function for nonempty
  partitions by `(ℓ(λ), λ₁)` weighted by `p ^ dist(λ) * q ^ even(λ)`, together with its
  fixed-largest-part slices `S_{2n}` and `S_{2n+1}`.
- `distEvenBivSeries_eq`: Theorem `gf:rep-even` (`eq:main`), proved over any `[CommRing R]`
  without invertibility hypotheses via `MvPowerSeries.invOfUnit`.
- `repEvenPeriSeries`, `repPeriSeries`, `evenPeriSeries`, `repEvenPeriSeries_eq`,
  `repPeriSeries_eq_evenPeriSeries`, `sum_pow_rep_eq_sum_pow_evenCount`: univariate
  specializations in perimeter `x` and the generating-function proof of Theorem `th:multi_even`
  under standard Lean axioms. (See `GenFunEvenApps` for Remark 2.2 on `h_n(p)` and Corollary
  `thm:diff_even_odd`.)

## Main declarations

- `distEvenBivSeries`, `fixedLargestPartSeries`, `fixedLargestPartSeries_two_mul`,
  `fixedLargestPartSeries_two_mul_add_one`, `distEvenBivSeries_eq`
- `repEvenPeriSeries`, `repPeriSeries`, `evenPeriSeries`, `subst_distEvenBivSeries_poly_eq`,
  `repEvenPeriSeries_eq`, `repPeriSeries_eq`, `evenPeriSeries_eq`,
  `repPeriSeries_eq_evenPeriSeries`, `sum_pow_rep_eq_sum_pow_evenCount`

## Source correspondence

Corresponds to Section 2.2 (`main.tex:371-413`) and the generating-function proof of Theorem 1
(`th:multi_even`, `main.tex:181-186`) of `arXiv:2204.02879`.

## Formalization Notes

None in this module (see `GenFunEvenApps` and `README.md#formalization-notes` for Remark 2.2 at
`n = 1`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2204_02879

/-! ### Part 1: Fixed-largest-part series and bivariate generating function -/

/-- Bivariate generating series $\sum_{\lambda \in \mathcal{P}} p^{\mathrm{dist}(\lambda)}
q^{\mathrm{even}(\lambda)} x^{\ell(\lambda)} y^{\lambda_1}$ over nonempty integer partitions. -/
def distEvenBivSeries {R : Type*} [CommSemiring R] (p q : R) : MvPowerSeries (Fin 2) R :=
  fun e ↦
    if e 0 = 0 ∨ e 1 = 0 then 0
    else
      ∑ lam ∈ (H (e 0 + e 1 - 1)).filter
          (fun lam ↦ lam.2.parts.card = e 0 ∧ lam.2.largestPart = e 1),
        p ^ lam.2.numDistinctParts * q ^ evenCount lam.2

@[simp]
theorem coeff_distEvenBivSeries {R : Type*} [CommSemiring R] (p q : R) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (distEvenBivSeries p q) =
      if e 0 = 0 ∨ e 1 = 0 then 0
      else
        ∑ lam ∈ (H (e 0 + e 1 - 1)).filter
            (fun lam ↦ lam.2.parts.card = e 0 ∧ lam.2.largestPart = e 1),
          p ^ lam.2.numDistinctParts * q ^ evenCount lam.2 := by rfl

theorem distEvenBivSeries_def {R : Type*} [CommSemiring R] (p q : R) :
    distEvenBivSeries p q =
      (fun e : Fin 2 →₀ ℕ ↦
        if e 0 = 0 ∨ e 1 = 0 then 0
        else
          ∑ lam ∈ (H (e 0 + e 1 - 1)).filter
              (fun lam ↦ lam.2.parts.card = e 0 ∧ lam.2.largestPart = e 1),
            p ^ lam.2.numDistinctParts * q ^ evenCount lam.2 : MvPowerSeries (Fin 2) R) := by rfl

@[simp]
theorem coeff_distEvenBivSeries_pair {R : Type*} [CommSemiring R] (p q : R) (a b : ℕ) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![a, b]) (distEvenBivSeries p q) =
      if a = 0 ∨ b = 0 then 0
      else
        ∑ lam ∈ (H (a + b - 1)).filter
            (fun lam ↦ lam.2.parts.card = a ∧ lam.2.largestPart = b),
          p ^ lam.2.numDistinctParts * q ^ evenCount lam.2 := by
  simp

/-- Univariate generating series in `x` (counting number of parts) of nonempty partitions with
largest part `M`, weighted by `p ^ dist(λ) * q ^ even(λ)`. -/
def fixedLargestPartSeries {R : Type*} [CommSemiring R] (M : ℕ) (p q : R) : PowerSeries R :=
  if M = 0 then 0
  else
    PowerSeries.mk fun a ↦
      if a = 0 then 0
      else
        ∑ lam ∈ (H (a + M - 1)).filter
            (fun lam ↦ lam.2.parts.card = a ∧ lam.2.largestPart = M),
          p ^ lam.2.numDistinctParts * q ^ evenCount lam.2

theorem fixedLargestPartSeries_def {R : Type*} [CommSemiring R] (M : ℕ) (p q : R) :
    fixedLargestPartSeries M p q =
      if M = 0 then 0
      else
        PowerSeries.mk fun a ↦
          if a = 0 then 0
          else
            ∑ lam ∈ (H (a + M - 1)).filter
                (fun lam ↦ lam.2.parts.card = a ∧ lam.2.largestPart = M),
              p ^ lam.2.numDistinctParts * q ^ evenCount lam.2 := by rfl

@[simp]
theorem fixedLargestPartSeries_zero {R : Type*} [CommSemiring R] (p q : R) :
    fixedLargestPartSeries 0 p q = 0 := by
  simp [fixedLargestPartSeries_def]

@[simp]
theorem coeff_fixedLargestPartSeries {R : Type*} [CommSemiring R] (M : ℕ) (p q : R) (a : ℕ) :
    PowerSeries.coeff a (fixedLargestPartSeries M p q) =
      if a = 0 ∨ M = 0 then 0
      else
        ∑ lam ∈ (H (a + M - 1)).filter
            (fun lam ↦ lam.2.parts.card = a ∧ lam.2.largestPart = M),
          p ^ lam.2.numDistinctParts * q ^ evenCount lam.2 := by
  rw [fixedLargestPartSeries_def]
  by_cases hM : M = 0
  · simp [hM]
  · by_cases ha : a = 0
    · simp [ha, hM]
    · simp [ha, hM]

private theorem sizedPartition_ext {x y : SizedPartition} (h : x.2.parts = y.2.parts) :
    x = y := by
  have hm : x.1 = y.1 := by rw [← x.2.parts_sum, ← y.2.parts_sum, h]
  rcases x with ⟨m₁, p₁⟩
  rcases y with ⟨m₂, p₂⟩
  dsimp at hm h
  subst hm
  congr 1
  exact Nat.Partition.ext h

private def partsLe (M a : ℕ) : Finset SizedPartition :=
  (Finset.range (a * M + 1)).sigma fun m ↦
    Finset.univ.filter fun p : Nat.Partition m ↦ p.parts.card = a ∧ ∀ r ∈ p.parts, r ≤ M

private theorem mem_partsLe {M a : ℕ} {lam : SizedPartition} :
    lam ∈ partsLe M a ↔ lam.2.parts.card = a ∧ ∀ r ∈ lam.2.parts, r ≤ M := by
  rw [partsLe, Finset.mem_sigma]
  simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h ↦ h.2, fun ⟨hcard, hle⟩ ↦ ⟨?_, hcard, hle⟩⟩
  have hsum : lam.1 ≤ lam.2.parts.card * M := by
    calc lam.1 = lam.2.parts.sum := lam.2.parts_sum.symm
      _ ≤ lam.2.parts.card • M :=
          Multiset.sum_le_card_nsmul lam.2.parts M fun r hr ↦ hle r hr
      _ = lam.2.parts.card * M := smul_eq_mul _ _
  rw [hcard] at hsum
  omega

private theorem partsLe_zero_right (M : ℕ) : partsLe M 0 = {⟨0, default⟩} := by
  ext lam
  rw [mem_partsLe, Finset.mem_singleton]
  exact ⟨fun ⟨hc, _⟩ ↦ sizedPartition_ext (by simp [Multiset.card_eq_zero.mp hc]),
    fun h ↦ h ▸ by simp⟩

private theorem partsLe_zero_succ (a : ℕ) : partsLe 0 (a + 1) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro lam hlam
  obtain ⟨hc, hle⟩ := mem_partsLe.mp hlam
  obtain ⟨r, hr⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < lam.2.parts.card)
  have := lam.2.parts_pos hr
  have := hle r hr
  omega

private theorem partsLe_subset_succ (M a : ℕ) : partsLe M a ⊆ partsLe (M + 1) a :=
  fun _ h ↦ let ⟨hc, hle⟩ := mem_partsLe.mp h
    mem_partsLe.mpr ⟨hc, fun r hr ↦ (hle r hr).trans (Nat.le_succ _)⟩

private theorem partsLe_succ_sdiff_eq {M a : ℕ} (ha : 1 ≤ a) :
    (partsLe (M + 1) a).filter (fun lam ↦ lam ∉ partsLe M a) =
      (H (a + (M + 1) - 1)).filter
        (fun lam ↦ lam.2.parts.card = a ∧ lam.2.largestPart = M + 1) := by
  ext lam
  simp only [Finset.mem_filter, mem_partsLe]
  constructor
  · rintro ⟨⟨hc, hle⟩, hnot⟩
    have ⟨r, hr, hMr⟩ : ∃ r ∈ lam.2.parts, M < r := by
      by_contra hall
      push Not at hall
      exact hnot ⟨hc, hall⟩
    have hr_eq : r = M + 1 := by have := hle r hr; omega
    subst hr_eq
    have hmax : lam.2.largestPart = M + 1 :=
      (Nat.Partition.largestPart_eq_iff (Nat.succ_pos M)).mpr ⟨hr, hle⟩
    have hper : perimeter lam.2 = a + (M + 1) - 1 := by rw [perimeter_def, hmax, hc]; omega
    exact ⟨(mem_H_iff (by omega)).mpr hper, hc, hmax⟩
  · rintro ⟨hmem, hc, hmax⟩
    have hmem_max : M + 1 ∈ lam.2.parts :=
      ((Nat.Partition.largestPart_eq_iff (Nat.succ_pos M)).mp hmax).1
    exact ⟨⟨hc, fun r hr ↦ hmax ▸ Nat.Partition.le_largestPart_of_mem hr⟩,
      fun ⟨_, hleM⟩ ↦ by have := hleM (M + 1) hmem_max; omega⟩

private noncomputable def partsLeSeries {R : Type*} [CommSemiring R] (M : ℕ) (p q : R) :
    PowerSeries R :=
  PowerSeries.mk fun a ↦
    ∑ lam ∈ partsLe M a, p ^ lam.2.numDistinctParts * q ^ evenCount lam.2

private theorem coeff_partsLeSeries {R : Type*} [CommSemiring R] (M : ℕ) (p q : R) (a : ℕ) :
    PowerSeries.coeff a (partsLeSeries M p q) =
      ∑ lam ∈ partsLe M a, p ^ lam.2.numDistinctParts * q ^ evenCount lam.2 := by
  rw [partsLeSeries, PowerSeries.coeff_mk]

private theorem partsLeSeries_zero {R : Type*} [CommSemiring R] (p q : R) :
    partsLeSeries 0 p q = 1 := by
  ext a
  rw [coeff_partsLeSeries, PowerSeries.coeff_one]
  cases a with
  | zero => simp [partsLe_zero_right, evenCount_def]
  | succ a => simp [partsLe_zero_succ]

private theorem partsLeSeries_succ_sub {R : Type*} [CommRing R] (M : ℕ) (p q : R) :
    partsLeSeries (M + 1) p q - partsLeSeries M p q = fixedLargestPartSeries (M + 1) p q := by
  ext a
  rw [map_sub, coeff_partsLeSeries, coeff_partsLeSeries, coeff_fixedLargestPartSeries]
  cases a with
  | zero => simp [partsLe_zero_right]
  | succ a =>
    have hsub := Finset.sum_sdiff_eq_sub
      (f := fun lam : SizedPartition ↦ p ^ lam.2.numDistinctParts * q ^ evenCount lam.2)
      (partsLe_subset_succ M (a + 1))
    rw [← hsub, Finset.sdiff_eq_filter, partsLe_succ_sdiff_eq (Nat.succ_pos a)]
    simp

private def stepCoeff {R : Type*} [CommSemiring R] (M : ℕ) (p q : R) (k : ℕ) : R :=
  if k = 0 then 1 else p * (if Even M then q ^ k else 1)

private noncomputable def stepSeries {R : Type*} [CommRing R] (M : ℕ) (p q : R) :
    PowerSeries R :=
  if Even M then
    1 + PowerSeries.C (p * q) * PowerSeries.X *
      PowerSeries.invOfUnit (1 - PowerSeries.C q * PowerSeries.X) 1
  else
    1 + PowerSeries.C p * PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1

private theorem invOfUnit_one_sub_C_mul_X {R : Type*} [Ring R] (a : R) :
    PowerSeries.invOfUnit (1 - PowerSeries.C a * PowerSeries.X) 1 =
      PowerSeries.mk fun n ↦ a ^ n := by
  have h1 := TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one a
  have h2 : (1 - PowerSeries.C a * PowerSeries.X) *
      PowerSeries.invOfUnit (1 - PowerSeries.C a * PowerSeries.X) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  calc PowerSeries.invOfUnit (1 - PowerSeries.C a * PowerSeries.X) 1
      = (PowerSeries.mk (fun n ↦ a ^ n) * (1 - PowerSeries.C a * PowerSeries.X)) *
          PowerSeries.invOfUnit (1 - PowerSeries.C a * PowerSeries.X) 1 := by rw [h1, one_mul]
    _ = PowerSeries.mk fun n ↦ a ^ n := by rw [mul_assoc, h2, mul_one]

private theorem coeff_stepSeries {R : Type*} [CommRing R] (M : ℕ) (p q : R) (k : ℕ) :
    PowerSeries.coeff k (stepSeries M p q) = stepCoeff M p q k := by
  rw [stepSeries, stepCoeff]
  by_cases hM : Even M
  · simp only [hM, ↓reduceIte, invOfUnit_one_sub_C_mul_X]
    cases k with
    | zero => simp
    | succ k =>
      rw [ite_eq_right_iff.mpr (fun h ↦ by cases h), map_add, PowerSeries.coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ by cases h), zero_add, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, pow_succ']
      ring
  · simp only [hM, ↓reduceIte]
    have h1 : (1 - PowerSeries.X : PowerSeries R) = 1 - PowerSeries.C 1 * PowerSeries.X := by simp
    rw [h1, invOfUnit_one_sub_C_mul_X]
    cases k with
    | zero => simp
    | succ k =>
      rw [ite_eq_right_iff.mpr (fun h ↦ by cases h)]
      simp [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]

private theorem multiset_split_count (s : Multiset ℕ) (v : ℕ) :
    s.filter (· ≠ v) + Multiset.replicate (s.count v) v = s := by
  ext x
  rw [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
  split_ifs with h1 h2 <;> simp_all

private def dropPart (v : ℕ) (lam : SizedPartition) : SizedPartition :=
  ⟨(lam.2.parts.filter (· ≠ v)).sum,
    { parts := lam.2.parts.filter (· ≠ v)
      parts_pos := fun hr ↦ lam.2.parts_pos (Multiset.mem_of_mem_filter hr)
      parts_sum := rfl }⟩

private theorem partsLe_succ_sum {R : Type*} [CommRing R] (M a : ℕ) (p q : R) :
    ∑ lam ∈ partsLe (M + 1) a, p ^ lam.2.numDistinctParts * q ^ evenCount lam.2 =
      ∑ k ∈ Finset.range (a + 1),
        (∑ lam' ∈ partsLe M (a - k), p ^ lam'.2.numDistinctParts * q ^ evenCount lam'.2) *
          stepCoeff (M + 1) p q k := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun lam _ ↦ ⟨lam.2.parts.count (M + 1), dropPart (M + 1) lam⟩)
    ?_ ?_ ?_ ?_
  · intro lam hlam
    obtain ⟨hc, hle⟩ := mem_partsLe.mp hlam
    have hcard := congrArg Multiset.card (multiset_split_count lam.2.parts (M + 1))
    simp only [Multiset.card_add, Multiset.card_replicate, hc, ne_eq] at hcard
    rw [Finset.mem_sigma, Finset.mem_range, mem_partsLe]
    refine ⟨?_, ?_, ?_⟩
    · dsimp only; omega
    · dsimp only [dropPart]; simp only [ne_eq]; omega
    · intro r hr
      dsimp only [dropPart] at hr
      have := Multiset.mem_filter.mp hr
      have := hle r this.1
      omega
  · intro lam₁ _ lam₂ _ heq
    have hk : lam₁.2.parts.count (M + 1) = lam₂.2.parts.count (M + 1) :=
      congrArg Sigma.fst heq
    have hfilt : lam₁.2.parts.filter (· ≠ M + 1) = lam₂.2.parts.filter (· ≠ M + 1) :=
      congrArg (fun x : SizedPartition ↦ x.2.parts) (eq_of_heq (Sigma.ext_iff.mp heq).2)
    exact sizedPartition_ext (by
      rw [← multiset_split_count lam₁.2.parts (M + 1),
        ← multiset_split_count lam₂.2.parts (M + 1), hfilt, hk])
  · rintro ⟨k, lam'⟩ hmem
    rw [Finset.mem_sigma, Finset.mem_range, mem_partsLe] at hmem
    obtain ⟨hk, hc', hle'⟩ := hmem
    dsimp only at hk hc'
    let lam : SizedPartition := ⟨lam'.1 + k * (M + 1),
      { parts := lam'.2.parts + Multiset.replicate k (M + 1)
        parts_pos := fun {r} hr ↦ by
          rcases Multiset.mem_add.mp hr with hr' | hr'
          · exact lam'.2.parts_pos hr'
          · rw [(Multiset.mem_replicate.mp hr').2]; exact Nat.succ_pos M
        parts_sum := by
          rw [Multiset.sum_add, lam'.2.parts_sum, Multiset.sum_replicate, smul_eq_mul] }⟩
    have hnot : M + 1 ∉ lam'.2.parts := fun h ↦ by have := hle' (M + 1) h; omega
    refine ⟨lam, mem_partsLe.mpr ⟨by
        dsimp only [lam]; rw [Multiset.card_add, Multiset.card_replicate, hc']; omega,
      fun r hr ↦ by
        rcases Multiset.mem_add.mp hr with hr' | hr'
        · exact (hle' r hr').trans (Nat.le_succ _)
        · rw [(Multiset.mem_replicate.mp hr').2]⟩, ?_⟩
    have hcnt : lam.2.parts.count (M + 1) = k := by
      dsimp [lam]; rw [Multiset.count_add, Multiset.count_eq_zero.mpr hnot, zero_add,
        Multiset.count_replicate, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    refine Sigma.ext hcnt (heq_of_eq (sizedPartition_ext ?_))
    dsimp only [dropPart, lam]
    have h1 : lam'.2.parts.filter (· ≠ M + 1) = lam'.2.parts :=
      Multiset.filter_eq_self.mpr fun r hr hEq ↦ hnot (hEq ▸ hr)
    have h2 : (Multiset.replicate k (M + 1)).filter (· ≠ M + 1) = 0 :=
      Multiset.filter_eq_nil.mpr fun r hr ↦ by simp [(Multiset.mem_replicate.mp hr).2]
    rw [Multiset.filter_add, h1, h2, add_zero]
  · intro lam _
    set k := lam.2.parts.count (M + 1)
    set qParts := lam.2.parts.filter (· ≠ M + 1)
    let qPart := (dropPart (M + 1) lam).2
    have hqParts : qPart.parts = qParts := rfl
    have hsplit : qParts + Multiset.replicate k (M + 1) = lam.2.parts :=
      multiset_split_count lam.2.parts (M + 1)
    have hnot : M + 1 ∉ qParts := fun h ↦ (Multiset.mem_filter.mp h).2 rfl
    have hdist : lam.2.numDistinctParts = qPart.numDistinctParts + if k = 0 then 0 else 1 := by
      rw [Nat.Partition.numDistinctParts_def, Nat.Partition.numDistinctParts_def, hqParts, ← hsplit]
      by_cases hk : k = 0
      · rw [hk]; simp
      · have hfin : (qParts + Multiset.replicate k (M + 1)).toFinset =
            insert (M + 1) qParts.toFinset := by ext r; simp [hk]
        rw [hfin, Finset.card_insert_of_notMem (by simpa using hnot)]
        simp [hk, add_comm]
    have heven : evenCount lam.2 = evenCount qPart + if Even (M + 1) then k else 0 := by
      rw [evenCount_def, evenCount_def, hqParts, ← hsplit, Multiset.filter_add, Multiset.card_add]
      congr 1
      by_cases hev : Even (M + 1)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h, Multiset.filter_eq_self.mpr (fun r hr ↦ by
          rw [(Multiset.mem_replicate.mp hr).2]; exact hev), Multiset.card_replicate]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hev, Multiset.filter_eq_nil.mpr (fun r hr ↦ by
          rw [(Multiset.mem_replicate.mp hr).2]; exact hev), Multiset.card_zero]
    rw [hdist, heven, stepCoeff]
    dsimp only [qPart]
    by_cases hk : k = 0 <;> by_cases hev : Even (M + 1)
    · simp [hk, hev]
    · simp [hk, hev]
    · simp [hk, hev, pow_add]; ring
    · simp [hk, hev, pow_add]; ring

private theorem partsLeSeries_succ {R : Type*} [CommRing R] (M : ℕ) (p q : R) :
    partsLeSeries (M + 1) p q = partsLeSeries M p q * stepSeries (M + 1) p q := by
  ext a
  rw [coeff_partsLeSeries, partsLe_succ_sum, PowerSeries.coeff_mul,
    ← Finset.Nat.sum_antidiagonal_swap]
  simp_rw [Prod.fst_swap, Prod.snd_swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff j (partsLeSeries M p q) *
      PowerSeries.coeff i (stepSeries (M + 1) p q))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_partsLeSeries, coeff_stepSeries]

private theorem partsLeSeries_even {R : Type*} [CommRing R] (p q : R) (n : ℕ) :
    partsLeSeries (2 * n) p q =
      (1 + PowerSeries.C p * PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1) ^ n *
        (1 + PowerSeries.C (p * q) * PowerSeries.X *
          PowerSeries.invOfUnit (1 - PowerSeries.C q * PowerSeries.X) 1) ^ n := by
  induction n with
  | zero => simp [partsLeSeries_zero]
  | succ n ih =>
    have h1 : stepSeries (2 * n + 1) p q =
        1 + PowerSeries.C p * PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1 := by
      simp [stepSeries]
    have h2 : stepSeries (2 * n + 2) p q =
        1 + PowerSeries.C (p * q) * PowerSeries.X *
          PowerSeries.invOfUnit (1 - PowerSeries.C q * PowerSeries.X) 1 := by
      simp [stepSeries, show Even (2 * n + 2) from ⟨n + 1, by ring⟩]
    rw [Nat.mul_succ, partsLeSeries_succ, partsLeSeries_succ, ih, h1, h2]
    ring

private theorem partsLeSeries_odd {R : Type*} [CommRing R] (p q : R) (n : ℕ) :
    partsLeSeries (2 * n + 1) p q =
      (1 + PowerSeries.C p * PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1) ^
          (n + 1) *
        (1 + PowerSeries.C (p * q) * PowerSeries.X *
          PowerSeries.invOfUnit (1 - PowerSeries.C q * PowerSeries.X) 1) ^ n := by
  have h1 : stepSeries (2 * n + 1) p q =
      1 + PowerSeries.C p * PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1 := by
    simp [stepSeries]
  rw [partsLeSeries_succ, partsLeSeries_even, h1]
  ring

/-- Fixed-largest-part identity (`gf:opar`, `main.tex:387`) for even largest part `M = 2n ≥ 2`. -/
theorem fixedLargestPartSeries_two_mul {R : Type*} [CommRing R] (p q : R)
    {n : ℕ} (hn : 1 ≤ n) :
    fixedLargestPartSeries (2 * n) p q =
      (1 + PowerSeries.C p * PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1) ^ n *
        (1 + PowerSeries.C (p * q) * PowerSeries.X *
          PowerSeries.invOfUnit (1 - PowerSeries.C q * PowerSeries.X) 1) ^ (n - 1) *
        (PowerSeries.C (p * q) * PowerSeries.X *
          PowerSeries.invOfUnit (1 - PowerSeries.C q * PowerSeries.X) 1) := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨k, rfl⟩
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, ← partsLeSeries_succ_sub,
    partsLeSeries_succ, partsLeSeries_odd]
  have hstep : stepSeries ((2 * k + 1) + 1) p q =
      1 + PowerSeries.C (p * q) * PowerSeries.X *
        PowerSeries.invOfUnit (1 - PowerSeries.C q * PowerSeries.X) 1 := by
    simp [stepSeries, show Even ((2 * k + 1) + 1) from ⟨k + 1, by ring⟩]
  rw [hstep, Nat.add_sub_cancel]
  ring

/-- Fixed-largest-part identity (`gf:epar`, `main.tex:391`) for odd largest part `M = 2n + 1`. -/
theorem fixedLargestPartSeries_two_mul_add_one {R : Type*} [CommRing R] (p q : R) (n : ℕ) :
    fixedLargestPartSeries (2 * n + 1) p q =
      (1 + PowerSeries.C p * PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1) ^ n *
        (1 + PowerSeries.C (p * q) * PowerSeries.X *
          PowerSeries.invOfUnit (1 - PowerSeries.C q * PowerSeries.X) 1) ^ n *
        (PowerSeries.C p * PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1) := by
  rw [← partsLeSeries_succ_sub, partsLeSeries_succ, partsLeSeries_even]
  have h1 : stepSeries (2 * n + 1) p q =
      1 + PowerSeries.C p * PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1 := by
    simp [stepSeries]
  rw [h1]
  ring

private theorem fixedLargestPartSeries_recurrence {R : Type*} [CommRing R] (p q : R)
    {b : ℕ} (hb : 3 ≤ b) :
    fixedLargestPartSeries b p q =
      (1 + PowerSeries.C p * PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1) *
        (1 + PowerSeries.C (p * q) * PowerSeries.X *
          PowerSeries.invOfUnit (1 - PowerSeries.C q * PowerSeries.X) 1) *
        fixedLargestPartSeries (b - 2) p q := by
  rcases Nat.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rcases Nat.exists_eq_add_of_le' (by omega : 2 ≤ k) with ⟨m, rfl⟩
    rw [show (m + 2) + (m + 2) - 2 = 2 * (m + 1) by omega,
      show (m + 2) + (m + 2) = 2 * (m + 2) by omega,
      fixedLargestPartSeries_two_mul p q (by omega),
      fixedLargestPartSeries_two_mul p q (by omega),
      show m + 2 - 1 = m + 1 by omega, Nat.add_sub_cancel]
    ring
  · rcases Nat.exists_eq_add_of_le' (by omega : 1 ≤ k) with ⟨m, rfl⟩
    rw [show 2 * (m + 1) + 1 - 2 = 2 * m + 1 by omega,
      fixedLargestPartSeries_two_mul_add_one, fixedLargestPartSeries_two_mul_add_one]
    ring

private noncomputable def pair01 (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![a, b]

private theorem pair01_apply_zero (a b : ℕ) : pair01 a b 0 = a := by simp [pair01]
private theorem pair01_apply_one (a b : ℕ) : pair01 a b 1 = b := by simp [pair01]

private theorem eq_pair01 (e : Fin 2 →₀ ℕ) : e = pair01 (e 0) (e 1) := by
  ext i; fin_cases i <;> simp [pair01]

private noncomputable def substX0 {R : Type*} [CommRing R] :
    PowerSeries R →ₐ[R] MvPowerSeries (Fin 2) R :=
  PowerSeries.substAlgHom (PowerSeries.HasSubst.X 0)

private theorem coeff_substX0 {R : Type*} [CommRing R] (f : PowerSeries R) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (substX0 f) =
      if e 1 = 0 then PowerSeries.coeff (e 0) f else 0 := by
  rw [substX0, PowerSeries.coe_substAlgHom, PowerSeries.coeff_subst_single]
  have heq : e = Finsupp.single 0 (e 0) ↔ e 1 = 0 :=
    ⟨fun h ↦ by rw [h]; simp, fun h ↦ by ext i; fin_cases i <;> simp [h]⟩
  simp only [heq]

private theorem substX0_X {R : Type*} [CommRing R] :
    substX0 (PowerSeries.X : PowerSeries R) = MvPowerSeries.X 0 := by
  rw [substX0, PowerSeries.substAlgHom_X]

private theorem substX0_C {R : Type*} [CommRing R] (r : R) :
    substX0 (PowerSeries.C r) = MvPowerSeries.C r := by
  rw [substX0, PowerSeries.coe_substAlgHom, PowerSeries.subst_C]

private theorem substX0_invOfUnit {R : Type*} [CommRing R] (f : PowerSeries R)
    (hf : PowerSeries.constantCoeff f = 1) :
    substX0 (PowerSeries.invOfUnit f 1) = MvPowerSeries.invOfUnit (substX0 f) 1 := by
  have h1 : f * PowerSeries.invOfUnit f 1 = 1 := PowerSeries.mul_invOfUnit f 1 hf
  have h2 : MvPowerSeries.constantCoeff (substX0 f) = 1 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_substX0]
    simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hf
  calc substX0 (PowerSeries.invOfUnit f 1)
      = (MvPowerSeries.invOfUnit (substX0 f) 1 * substX0 f) *
          substX0 (PowerSeries.invOfUnit f 1) := by
          rw [MvPowerSeries.invOfUnit_mul _ 1 h2, one_mul]
    _ = MvPowerSeries.invOfUnit (substX0 f) 1 := by rw [mul_assoc, ← map_mul, h1, map_one, mul_one]

private theorem coeff_mul_substX0 {R : Type*} [CommRing R]
    (G : MvPowerSeries (Fin 2) R) (f : PowerSeries R) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (G * substX0 f) =
      ∑ x ∈ Finset.antidiagonal (e 0),
        MvPowerSeries.coeff (pair01 x.1 (e 1)) G * PowerSeries.coeff x.2 f := by
  rw [MvPowerSeries.coeff_mul]
  symm
  refine Finset.sum_bij_ne_zero (fun x _ _ ↦ (pair01 x.1 (e 1), Finsupp.single 0 x.2))
    ?_ ?_ ?_ ?_
  · intro x hx _
    rw [Finset.mem_antidiagonal] at hx ⊢
    ext i; fin_cases i <;> simp [pair01_apply_zero, pair01_apply_one, hx]
  · intro x _ _ y _ _ heq
    exact Prod.ext
      (by
        simpa [pair01_apply_zero] using
          congrArg (fun p : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) ↦ p.1 0) heq)
      (by simpa using congrArg (fun p : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) ↦ p.2 0) heq)
  · intro p hp hne
    rw [Finset.mem_antidiagonal] at hp
    rw [coeff_substX0] at hne
    by_cases hp2 : p.2 1 = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp2 h] at hne
      have hp1 : p.1 1 = e 1 := by
        simpa [hp2] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) hp
      have hp1' : pair01 (p.1 0) (e 1) = p.1 := by
        ext i; fin_cases i <;> simp [pair01_apply_zero, pair01_apply_one, hp1]
      refine ⟨(p.1 0, p.2 0),
        Finset.mem_antidiagonal.mpr (by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) hp),
        by simpa [hp1'] using hne, Prod.ext ?_ ?_⟩
      · exact hp1'
      · ext i; fin_cases i <;> simp [hp2]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp2, mul_zero] at hne
      exact absurd rfl hne
  · intro x _ _
    simp [coeff_substX0]

private theorem coeff_substX0_mul_Y_pow {R : Type*} [CommRing R]
    (f : PowerSeries R) (k : ℕ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (substX0 f * (MvPowerSeries.X 1) ^ k) =
      if e 1 = k then PowerSeries.coeff (e 0) f else 0 := by
  rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_mul_monomial, mul_one]
  by_cases hle : Finsupp.single 1 k ≤ e
  · have hle' : k ≤ e 1 := by simpa [Finsupp.single_le_iff] using hle
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, coeff_substX0]
    simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), Nat.sub_zero]
    by_cases heq : e 1 = k
    · simp [heq]
    · simp [heq, show e 1 - k ≠ 0 by omega]
  · have hne : e 1 ≠ k := by
      have : ¬ k ≤ e 1 := by simpa [Finsupp.single_le_iff] using hle
      omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle,
      ite_eq_right_iff.mpr fun h ↦ absurd h hne]

private theorem distEvenBivSeries_mul_denom {R : Type*} [CommRing R] (p q : R) :
    let x : MvPowerSeries (Fin 2) R := MvPowerSeries.X 0
    let y : MvPowerSeries (Fin 2) R := MvPowerSeries.X 1
    let invX := MvPowerSeries.invOfUnit (1 - x) 1
    let invQX := MvPowerSeries.invOfUnit (1 - MvPowerSeries.C q * x) 1
    let A := 1 + MvPowerSeries.C p * x * invX
    let B := 1 + MvPowerSeries.C (p * q) * x * invQX
    distEvenBivSeries p q * (1 - A * B * y ^ 2) =
      (MvPowerSeries.C p * x * invX) * y + A * (MvPowerSeries.C (p * q) * x * invQX) * y ^ 2 := by
  intro x y invX invQX A B
  let A_uni : PowerSeries R :=
    1 + PowerSeries.C p * PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1
  let B_uni : PowerSeries R :=
    1 + PowerSeries.C (p * q) * PowerSeries.X *
      PowerSeries.invOfUnit (1 - PowerSeries.C q * PowerSeries.X) 1
  have hinvX : substX0 (PowerSeries.invOfUnit (1 - PowerSeries.X) 1) = invX := by
    have h := substX0_invOfUnit (1 - PowerSeries.X : PowerSeries R) (by simp)
    rw [map_sub, map_one, substX0_X] at h
    exact h
  have hinvQX : substX0 (PowerSeries.invOfUnit (1 - PowerSeries.C q * PowerSeries.X) 1) =
      invQX := by
    have h := substX0_invOfUnit (1 - PowerSeries.C q * PowerSeries.X) (by simp)
    rw [map_sub, map_one, map_mul, substX0_C, substX0_X] at h
    exact h
  have hA : substX0 A_uni = A := by
    simp [A_uni, A, x, map_add, map_mul, map_one, substX0_C, substX0_X, hinvX]
  have hB : substX0 B_uni = B := by
    simp [B_uni, B, x, map_add, map_mul, map_one, substX0_C, substX0_X, hinvQX]
  have hS1 : fixedLargestPartSeries 1 p q =
      PowerSeries.C p * PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1 := by
    simpa using fixedLargestPartSeries_two_mul_add_one p q 0
  have hS2 : fixedLargestPartSeries 2 p q =
      A_uni * (PowerSeries.C (p * q) * PowerSeries.X *
        PowerSeries.invOfUnit (1 - PowerSeries.C q * PowerSeries.X) 1) := by
    simpa [A_uni] using fixedLargestPartSeries_two_mul p q (by omega : 1 ≤ 1)
  have hrhs : (MvPowerSeries.C p * x * invX) * y +
      A * (MvPowerSeries.C (p * q) * x * invQX) * y ^ 2 =
      substX0 (fixedLargestPartSeries 1 p q) * y ^ 1 +
        substX0 (fixedLargestPartSeries 2 p q) * y ^ 2 := by
    rw [hS1, hS2, pow_one]
    simp [x, map_mul, substX0_C, substX0_X, hinvX, hinvQX, hA]
  rw [hrhs, mul_sub, mul_one, ← hA, ← hB, ← map_mul]
  ext e
  rw [map_sub, map_add, coeff_substX0_mul_Y_pow, coeff_substX0_mul_Y_pow]
  have hG : ∀ f : Fin 2 →₀ ℕ,
      MvPowerSeries.coeff f (distEvenBivSeries p q) =
        PowerSeries.coeff (f 0) (fixedLargestPartSeries (f 1) p q) :=
    fun f ↦ by rw [coeff_distEvenBivSeries, coeff_fixedLargestPartSeries]
  have hmul :
      MvPowerSeries.coeff e (distEvenBivSeries p q * substX0 (A_uni * B_uni) * y ^ 2) =
        if 2 ≤ e 1 then
          PowerSeries.coeff (e 0) (fixedLargestPartSeries (e 1 - 2) p q * (A_uni * B_uni))
        else 0 := by
    rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_mul_monomial, mul_one]
    by_cases hle : Finsupp.single 1 2 ≤ e
    · have hle' : 2 ≤ e 1 := by simpa [Finsupp.single_le_iff] using hle
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, ite_eq_left_iff.mpr fun h ↦ absurd hle' h,
        coeff_mul_substX0, PowerSeries.coeff_mul]
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), Nat.sub_zero]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [hG, pair01_apply_zero, pair01_apply_one]
    · have hle' : ¬ 2 ≤ e 1 := by simpa [Finsupp.single_le_iff] using hle
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle,
        ite_eq_right_iff.mpr fun h ↦ absurd h hle']
  rw [← mul_assoc, hG, hmul]
  rcases h1 : e 1 with _ | _ | k
  · simp
  · simp
  · cases k with
    | zero => simp
    | succ k =>
      have heq : fixedLargestPartSeries (e 1) p q =
          fixedLargestPartSeries (e 1 - 2) p q * (A_uni * B_uni) := by
        rw [fixedLargestPartSeries_recurrence p q (by omega)]
        dsimp [A_uni, B_uni]
        ring
      rw [h1] at heq
      rw [ite_eq_left_iff.mpr (by omega), heq, sub_self,
        ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), add_zero]

/-- **Theorem `gf:rep-even` (`eq:main`, `main.tex:400-404`)**: bivariate generating function for
nonempty integer partitions by length, largest part, distinct parts, and even parts over any
commutative ring `R`. -/
theorem distEvenBivSeries_eq {R : Type*} [CommRing R] (p q : R) :
    let x : MvPowerSeries (Fin 2) R := MvPowerSeries.X 0
    let y : MvPowerSeries (Fin 2) R := MvPowerSeries.X 1
    let invX := MvPowerSeries.invOfUnit (1 - x) 1
    let invQX := MvPowerSeries.invOfUnit (1 - MvPowerSeries.C q * x) 1
    let denom := 1 - (1 + MvPowerSeries.C p * x * invX) *
      (1 + MvPowerSeries.C (p * q) * x * invQX) * y ^ 2
    distEvenBivSeries p q =
      MvPowerSeries.C p * x * y * invX +
        (MvPowerSeries.C (p * q) * x * invQX +
          MvPowerSeries.C p * x * y *
            (1 - MvPowerSeries.C q * x + MvPowerSeries.C (p * q) * x) *
            invX * invQX) *
          (1 + MvPowerSeries.C p * x * invX) * y ^ 2 *
          MvPowerSeries.invOfUnit denom 1 := by
  intro x y invX invQX denom
  have hinvQX : (1 - MvPowerSeries.C q * x) * invQX = 1 :=
    MvPowerSeries.mul_invOfUnit _ 1 (by simp [x])
  have hinvD : denom * MvPowerSeries.invOfUnit denom 1 = 1 :=
    MvPowerSeries.mul_invOfUnit _ 1 (by simp [denom, y])
  have hB_id : (1 - MvPowerSeries.C q * x + MvPowerSeries.C (p * q) * x) * invQX =
      1 + MvPowerSeries.C (p * q) * x * invQX := by
    calc (1 - MvPowerSeries.C q * x + MvPowerSeries.C (p * q) * x) * invQX
        = (1 - MvPowerSeries.C q * x) * invQX + MvPowerSeries.C (p * q) * x * invQX := by ring
      _ = 1 + MvPowerSeries.C (p * q) * x * invQX := by rw [hinvQX]
  have hmain : distEvenBivSeries p q * denom =
      (MvPowerSeries.C p * x * y * invX) * denom +
        (MvPowerSeries.C (p * q) * x * invQX +
          MvPowerSeries.C p * x * y *
            (1 - MvPowerSeries.C q * x + MvPowerSeries.C (p * q) * x) *
            invX * invQX) *
          (1 + MvPowerSeries.C p * x * invX) * y ^ 2 := by
    rw [distEvenBivSeries_mul_denom p q]
    have hmid : MvPowerSeries.C p * x * y *
        (1 - MvPowerSeries.C q * x + MvPowerSeries.C (p * q) * x) * invX * invQX =
        MvPowerSeries.C p * x * invX * y *
          ((1 - MvPowerSeries.C q * x + MvPowerSeries.C (p * q) * x) * invQX) := by ring
    rw [hmid, hB_id]
    dsimp [denom]
    ring
  calc distEvenBivSeries p q
      = (distEvenBivSeries p q * denom) * MvPowerSeries.invOfUnit denom 1 := by
          rw [mul_assoc, hinvD, mul_one]
    _ = ((MvPowerSeries.C p * x * y * invX) * denom +
          (MvPowerSeries.C (p * q) * x * invQX +
            MvPowerSeries.C p * x * y *
              (1 - MvPowerSeries.C q * x + MvPowerSeries.C (p * q) * x) *
              invX * invQX) *
            (1 + MvPowerSeries.C p * x * invX) * y ^ 2) *
          MvPowerSeries.invOfUnit denom 1 := by rw [hmain]
    _ = MvPowerSeries.C p * x * y * invX +
          (MvPowerSeries.C (p * q) * x * invQX +
            MvPowerSeries.C p * x * y *
              (1 - MvPowerSeries.C q * x + MvPowerSeries.C (p * q) * x) *
              invX * invQX) *
            (1 + MvPowerSeries.C p * x * invX) * y ^ 2 *
            MvPowerSeries.invOfUnit denom 1 := by
          calc _ = (MvPowerSeries.C p * x * y * invX) * (denom * MvPowerSeries.invOfUnit denom 1) +
                (MvPowerSeries.C (p * q) * x * invQX +
                  MvPowerSeries.C p * x * y *
                    (1 - MvPowerSeries.C q * x + MvPowerSeries.C (p * q) * x) *
                    invX * invQX) *
                  (1 + MvPowerSeries.C p * x * invX) * y ^ 2 *
                  MvPowerSeries.invOfUnit denom 1 := by ring
            _ = _ := by rw [hinvD, mul_one]

/-! ### Part 2: Univariate specializations and generating-function proof of Theorem 1 -/

/-- Bivariate perimeter generating series $\sum_{\lambda \in \mathcal{P}} p^{\mathrm{rep}(\lambda)}
q^{\mathrm{even}(\lambda)} x^{\Gamma(\lambda)}$ for nonempty partitions. -/
def repEvenPeriSeries {R : Type*} [CommSemiring R] (p q : R) : PowerSeries R :=
  PowerSeries.mk fun n ↦
    if n = 0 then 0 else ∑ lam ∈ H n, p ^ rep lam.2 * q ^ evenCount lam.2

theorem repEvenPeriSeries_def {R : Type*} [CommSemiring R] (p q : R) :
    repEvenPeriSeries p q =
      PowerSeries.mk (fun n ↦
        if n = 0 then 0 else ∑ lam ∈ H n, p ^ rep lam.2 * q ^ evenCount lam.2) := by rfl

@[simp]
theorem coeff_repEvenPeriSeries {R : Type*} [CommSemiring R] (p q : R) (n : ℕ) :
    PowerSeries.coeff n (repEvenPeriSeries p q) =
      if n = 0 then 0 else ∑ lam ∈ H n, p ^ rep lam.2 * q ^ evenCount lam.2 := by
  rw [repEvenPeriSeries_def, PowerSeries.coeff_mk]

/-- Univariate perimeter generating series $\sum_{\lambda \in \mathcal{P}} p^{\mathrm{rep}(\lambda)}
x^{\Gamma(\lambda)}$ for nonempty partitions. -/
def repPeriSeries {R : Type*} [CommSemiring R] (p : R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else ∑ lam ∈ H n, p ^ rep lam.2

theorem repPeriSeries_def {R : Type*} [CommSemiring R] (p : R) :
    repPeriSeries p =
      PowerSeries.mk (fun n ↦ if n = 0 then 0 else ∑ lam ∈ H n, p ^ rep lam.2) := by rfl

@[simp]
theorem coeff_repPeriSeries {R : Type*} [CommSemiring R] (p : R) (n : ℕ) :
    PowerSeries.coeff n (repPeriSeries p) =
      if n = 0 then 0 else ∑ lam ∈ H n, p ^ rep lam.2 := by
  rw [repPeriSeries_def, PowerSeries.coeff_mk]

theorem repPeriSeries_eq_repEvenPeriSeries {R : Type*} [CommSemiring R] (p : R) :
    repPeriSeries p = repEvenPeriSeries p 1 := by ext n; simp

/-- Univariate perimeter generating series $\sum_{\lambda \in \mathcal{P}}
q^{\mathrm{even}(\lambda)} x^{\Gamma(\lambda)}$ for nonempty partitions. -/
def evenPeriSeries {R : Type*} [CommSemiring R] (q : R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else ∑ lam ∈ H n, q ^ evenCount lam.2

theorem evenPeriSeries_def {R : Type*} [CommSemiring R] (q : R) :
    evenPeriSeries q =
      PowerSeries.mk (fun n ↦ if n = 0 then 0 else ∑ lam ∈ H n, q ^ evenCount lam.2) := by rfl

@[simp]
theorem coeff_evenPeriSeries {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    PowerSeries.coeff n (evenPeriSeries q) =
      if n = 0 then 0 else ∑ lam ∈ H n, q ^ evenCount lam.2 := by
  rw [evenPeriSeries_def, PowerSeries.coeff_mk]

theorem evenPeriSeries_eq_repEvenPeriSeries {R : Type*} [CommSemiring R] (q : R) :
    evenPeriSeries q = repEvenPeriSeries 1 q := by ext n; simp

private theorem subst_distEvenBivSeries {R : Type*} [CommRing R] (p₀ q₀ c : R) :
    let a : Fin 2 → PowerSeries R := ![PowerSeries.C c * PowerSeries.X, PowerSeries.X]
    MvPowerSeries.subst a (distEvenBivSeries p₀ q₀) =
      PowerSeries.X * PowerSeries.mk fun n ↦
        if n = 0 then 0
        else
          ∑ lam ∈ H n,
            c ^ lam.2.parts.card * p₀ ^ lam.2.numDistinctParts * q₀ ^ evenCount lam.2 := by
  intro a
  have ha : MvPowerSeries.HasSubst a := MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
    fin_cases i <;> simp [a, ← PowerSeries.constantCoeff_eq]
  ext m
  rw [← PowerSeries.coeff_coeToMvPowerSeries, MvPowerSeries.coeff_subst ha]
  have hterm : ∀ d : Fin 2 →₀ ℕ,
      MvPowerSeries.coeff d (distEvenBivSeries p₀ q₀) •
        MvPowerSeries.coeff (Finsupp.single () m) (d.prod fun s k ↦ (a s) ^ k) =
      if d 0 + d 1 = m then
        MvPowerSeries.coeff d (distEvenBivSeries p₀ q₀) * c ^ d 0
      else 0 := by
    intro d
    have hprod : (d.prod fun s k ↦ (a s) ^ k) =
        PowerSeries.C (c ^ d 0) * PowerSeries.X ^ (d 0 + d 1) := by
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ d.support) _ (fun _ _ ↦ pow_zero _)]
      simp [Fin.prod_univ_two, a, mul_pow, ← map_pow, pow_add, mul_assoc]
    rw [hprod, PowerSeries.coeff_coeToMvPowerSeries, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow]
    by_cases hdm : d 0 + d 1 = m
    · simp [hdm, smul_eq_mul]
    · simp [hdm, show m ≠ d 0 + d 1 by omega]
  simp only [hterm]
  cases m with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, finsum_eq_zero_of_forall_eq_zero]
    intro d
    split_ifs with hd
    · simp [show d 0 = 0 by omega]
    · rfl
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
    cases n with
    | zero =>
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), finsum_eq_zero_of_forall_eq_zero]
      intro d
      split_ifs with hd
      · simp [show d 0 = 0 ∨ d 1 = 0 by omega]
      · rfl
    | succ n =>
      rw [ite_eq_right_iff.mpr (fun h ↦ by cases h)]
      have hfin_supp :
          (Function.support fun d : Fin 2 →₀ ℕ ↦
            if d 0 + d 1 = n + 2 then
              MvPowerSeries.coeff d (distEvenBivSeries p₀ q₀) * c ^ d 0
            else 0) ⊆ (Finset.Icc 1 (n + 1)).image (fun k ↦ pair01 k (n + 2 - k)) := by
        intro d hd
        rw [Function.mem_support] at hd
        have hsum : d 0 + d 1 = n + 2 := by
          by_contra hne
          exact hd (ite_eq_right_iff.mpr fun h ↦ absurd h hne)
        have hd0 : d 0 ≠ 0 := fun h ↦ hd (by
          rw [ite_eq_left_iff.mpr fun hne ↦ absurd hsum hne, coeff_distEvenBivSeries,
            ite_eq_left_iff.mpr fun hne ↦ absurd (Or.inl h) hne, zero_mul])
        have hd1 : d 1 ≠ 0 := fun h ↦ hd (by
          rw [ite_eq_left_iff.mpr fun hne ↦ absurd hsum hne, coeff_distEvenBivSeries,
            ite_eq_left_iff.mpr fun hne ↦ absurd (Or.inr h) hne, zero_mul])
        rw [Finset.coe_image, Set.mem_image]
        refine ⟨d 0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        ext i; fin_cases i
        · simp [pair01_apply_zero]
        · simp [pair01_apply_one]; omega
      rw [finsum_eq_sum_of_support_subset _ hfin_supp, Finset.sum_image]
      · have hsum_bij :
            ∑ lam ∈ H (n + 1),
              c ^ lam.2.parts.card * p₀ ^ lam.2.numDistinctParts * q₀ ^ evenCount lam.2 =
              ∑ k ∈ Finset.Icc 1 (n + 1),
                (∑ lam ∈ (H (n + 1)).filter
                  (fun lam ↦ lam.2.parts.card = k ∧ lam.2.largestPart = n + 2 - k),
                  p₀ ^ lam.2.numDistinctParts * q₀ ^ evenCount lam.2) * c ^ k := by
          have hstep1 :
              ∑ k ∈ Finset.Icc 1 (n + 1),
                (∑ lam ∈ (H (n + 1)).filter
                  (fun lam ↦ lam.2.parts.card = k ∧ lam.2.largestPart = n + 2 - k),
                  p₀ ^ lam.2.numDistinctParts * q₀ ^ evenCount lam.2) * c ^ k =
                ∑ k ∈ Finset.Icc 1 (n + 1),
                  ∑ lam ∈ (H (n + 1)).filter
                    (fun lam ↦ lam.2.parts.card = k ∧ lam.2.largestPart = n + 2 - k),
                    c ^ lam.2.parts.card * p₀ ^ lam.2.numDistinctParts * q₀ ^ evenCount lam.2 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun lam hlam ↦ ?_
            rw [(Finset.mem_filter.mp hlam).2.1]
            ring
          rw [hstep1, ← Finset.sum_biUnion]
          · congr 1
            ext lam
            simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
            refine ⟨fun hm ↦ ?_, fun ⟨_, _, hm, _⟩ ↦ hm⟩
            have hpos := (mem_H_iff_pos.mp hm).1
            have hper := (mem_H_iff_pos.mp hm).2
            have ⟨_, h2⟩ := largestPart_add_card_of_pos hpos lam.2
            rw [perimeter_def] at hper
            exact ⟨lam.2.parts.card, ⟨h2, by omega⟩, hm, rfl, by omega⟩
          · intro k₁ _ k₂ _ hne
            exact Finset.disjoint_left.mpr fun lam h1 h2 ↦
              hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
        rw [hsum_bij]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' := Finset.mem_Icc.mp hk
        have hsum_k : k + (n + 2 - k) = n + 2 := by omega
        simp [pair01_apply_zero, pair01_apply_one, hsum_k,
          Nat.ne_of_gt hk'.1, Nat.ne_of_gt (by omega : 0 < n + 2 - k)]
      · intro k₁ _ k₂ _ heq
        simpa [pair01_apply_zero] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq

theorem subst_distEvenBivSeries_poly_eq {R : Type*} [CommRing R] (p₀ q₀ c : R) :
    (PowerSeries.X * PowerSeries.mk fun n ↦
      if n = 0 then 0
      else ∑ lam ∈ H n,
        c ^ lam.2.parts.card * p₀ ^ lam.2.numDistinctParts * q₀ ^ evenCount lam.2) *
      ((1 - PowerSeries.C c * PowerSeries.X) * (1 - PowerSeries.C (q₀ * c) * PowerSeries.X) -
        (1 + PowerSeries.C ((p₀ - 1) * c) * PowerSeries.X) *
          (1 + PowerSeries.C ((p₀ - 1) * q₀ * c) * PowerSeries.X) * PowerSeries.X ^ 2) =
      PowerSeries.C (p₀ * c) * PowerSeries.X ^ 2 * (1 - PowerSeries.C (q₀ * c) * PowerSeries.X) +
        (1 + PowerSeries.C ((p₀ - 1) * c) * PowerSeries.X) *
          PowerSeries.C (p₀ * q₀ * c) * PowerSeries.X ^ 3 := by
  let a : Fin 2 → PowerSeries R := ![PowerSeries.C c * PowerSeries.X, PowerSeries.X]
  have ha : MvPowerSeries.HasSubst a := MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
    fin_cases i <;> simp [a, ← PowerSeries.constantCoeff_eq]
  let φ : MvPowerSeries (Fin 2) R →ₐ[R] PowerSeries R := MvPowerSeries.substAlgHom ha
  have hφ_X0 : φ (MvPowerSeries.X 0) = PowerSeries.C c * PowerSeries.X := by
    rw [MvPowerSeries.substAlgHom_X]; rfl
  have hφ_X1 : φ (MvPowerSeries.X 1) = PowerSeries.X := by
    rw [MvPowerSeries.substAlgHom_X]; rfl
  have hφ_C : ∀ r : R, φ (MvPowerSeries.C r) = PowerSeries.C r := fun r ↦ by
    rw [MvPowerSeries.substAlgHom_apply, MvPowerSeries.subst_C, PowerSeries.C_apply]
  let u := φ (MvPowerSeries.invOfUnit (1 - MvPowerSeries.X 0) 1)
  let v := φ (MvPowerSeries.invOfUnit (1 - MvPowerSeries.C q₀ * MvPowerSeries.X 0) 1)
  have hmul :
      φ (distEvenBivSeries p₀ q₀) *
          (1 - (1 + PowerSeries.C p₀ * (PowerSeries.C c * PowerSeries.X) * u) *
            (1 + PowerSeries.C (p₀ * q₀) * (PowerSeries.C c * PowerSeries.X) * v) *
            PowerSeries.X ^ 2) =
        PowerSeries.C p₀ * (PowerSeries.C c * PowerSeries.X) * u * PowerSeries.X +
          (1 + PowerSeries.C p₀ * (PowerSeries.C c * PowerSeries.X) * u) *
            (PowerSeries.C (p₀ * q₀) * (PowerSeries.C c * PowerSeries.X) * v) *
            PowerSeries.X ^ 2 := by
    have h0 := congrArg φ (distEvenBivSeries_mul_denom p₀ q₀)
    simpa [u, v, map_mul, map_sub, map_add, map_one, map_pow, hφ_X0, hφ_X1, hφ_C] using h0
  have hu : (1 - PowerSeries.C c * PowerSeries.X) * u = 1 := by
    have h := congrArg φ (MvPowerSeries.mul_invOfUnit
      (1 - MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) 1 (by simp))
    rw [map_mul, map_sub, map_one, hφ_X0] at h
    exact h
  have hv : (1 - PowerSeries.C (q₀ * c) * PowerSeries.X) * v = 1 := by
    have h := congrArg φ (MvPowerSeries.mul_invOfUnit
      (1 - MvPowerSeries.C q₀ * MvPowerSeries.X 0) 1 (by simp))
    rw [map_mul, map_sub, map_one, map_mul, hφ_C, hφ_X0, ← mul_assoc,
      ← PowerSeries.C.map_mul] at h
    exact h
  have hG : φ (distEvenBivSeries p₀ q₀) = PowerSeries.X * PowerSeries.mk fun n ↦
      if n = 0 then 0 else ∑ lam ∈ H n,
        c ^ lam.2.parts.card * p₀ ^ lam.2.numDistinctParts * q₀ ^ evenCount lam.2 := by
    rw [MvPowerSeries.substAlgHom_apply, subst_distEvenBivSeries]
  rw [hG] at hmul
  have hmul' := congrArg (· * ((1 - PowerSeries.C c * PowerSeries.X) *
      (1 - PowerSeries.C (q₀ * c) * PowerSeries.X))) hmul
  have h1 : (1 - PowerSeries.C c * PowerSeries.X) *
      (1 + PowerSeries.C p₀ * (PowerSeries.C c * PowerSeries.X) * u) =
      1 + PowerSeries.C ((p₀ - 1) * c) * PowerSeries.X := by
    calc _ = (1 - PowerSeries.C c * PowerSeries.X) +
          PowerSeries.C p₀ * (PowerSeries.C c * PowerSeries.X) *
            ((1 - PowerSeries.C c * PowerSeries.X) * u) := by ring
      _ = _ := by rw [hu]; simp only [map_mul, map_sub, map_one]; ring
  have h2 : (1 - PowerSeries.C (q₀ * c) * PowerSeries.X) *
      (1 + PowerSeries.C (p₀ * q₀) * (PowerSeries.C c * PowerSeries.X) * v) =
      1 + PowerSeries.C ((p₀ - 1) * q₀ * c) * PowerSeries.X := by
    calc _ = (1 - PowerSeries.C (q₀ * c) * PowerSeries.X) +
          PowerSeries.C (p₀ * q₀) * (PowerSeries.C c * PowerSeries.X) *
            ((1 - PowerSeries.C (q₀ * c) * PowerSeries.X) * v) := by ring
      _ = _ := by rw [hv]; simp only [map_mul, map_sub, map_one]; ring
  have h3 : (1 - PowerSeries.C c * PowerSeries.X) *
      (PowerSeries.C p₀ * (PowerSeries.C c * PowerSeries.X) * u) =
      PowerSeries.C (p₀ * c) * PowerSeries.X := by
    calc _ = PowerSeries.C p₀ * (PowerSeries.C c * PowerSeries.X) *
          ((1 - PowerSeries.C c * PowerSeries.X) * u) := by ring
      _ = _ := by rw [hu]; simp [mul_assoc]
  have h4 : (1 - PowerSeries.C (q₀ * c) * PowerSeries.X) *
      (PowerSeries.C (p₀ * q₀) * (PowerSeries.C c * PowerSeries.X) * v) =
      PowerSeries.C (p₀ * q₀ * c) * PowerSeries.X := by
    calc _ = PowerSeries.C (p₀ * q₀) * (PowerSeries.C c * PowerSeries.X) *
          ((1 - PowerSeries.C (q₀ * c) * PowerSeries.X) * v) := by ring
      _ = _ := by rw [hv]; simp [mul_assoc]
  calc (PowerSeries.X * PowerSeries.mk fun n ↦ if n = 0 then 0 else ∑ lam ∈ H n,
          c ^ lam.2.parts.card * p₀ ^ lam.2.numDistinctParts * q₀ ^ evenCount lam.2) *
        ((1 - PowerSeries.C c * PowerSeries.X) * (1 - PowerSeries.C (q₀ * c) * PowerSeries.X) -
          (1 + PowerSeries.C ((p₀ - 1) * c) * PowerSeries.X) *
            (1 + PowerSeries.C ((p₀ - 1) * q₀ * c) * PowerSeries.X) * PowerSeries.X ^ 2)
      = (PowerSeries.X * PowerSeries.mk fun n ↦ if n = 0 then 0 else ∑ lam ∈ H n,
            c ^ lam.2.parts.card * p₀ ^ lam.2.numDistinctParts * q₀ ^ evenCount lam.2) *
          (1 - (1 + PowerSeries.C p₀ * (PowerSeries.C c * PowerSeries.X) * u) *
            (1 + PowerSeries.C (p₀ * q₀) * (PowerSeries.C c * PowerSeries.X) * v) *
            PowerSeries.X ^ 2) *
          ((1 - PowerSeries.C c * PowerSeries.X) *
            (1 - PowerSeries.C (q₀ * c) * PowerSeries.X)) := by rw [← h1, ← h2]; ring
    _ = ((1 - PowerSeries.C c * PowerSeries.X) *
          (PowerSeries.C p₀ * (PowerSeries.C c * PowerSeries.X) * u)) *
          PowerSeries.X * (1 - PowerSeries.C (q₀ * c) * PowerSeries.X) +
        ((1 - PowerSeries.C c * PowerSeries.X) *
          (1 + PowerSeries.C p₀ * (PowerSeries.C c * PowerSeries.X) * u)) *
          ((1 - PowerSeries.C (q₀ * c) * PowerSeries.X) *
            (PowerSeries.C (p₀ * q₀) * (PowerSeries.C c * PowerSeries.X) * v)) *
          PowerSeries.X ^ 2 := by rw [hmul']; ring
    _ = _ := by rw [h1, h3, h4]; ring

private theorem repEvenPeriSeries_denom_mul_eq_num :
    repEvenPeriSeries (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 1) *
      (1 - PowerSeries.C (MvPolynomial.X 0 * (1 + MvPolynomial.X 1)) * PowerSeries.X -
        PowerSeries.C (1 - MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1) * PowerSeries.X ^ 2 -
        PowerSeries.C ((1 - MvPolynomial.X 0) * (1 + MvPolynomial.X 1)) * PowerSeries.X ^ 3 -
        PowerSeries.C ((MvPolynomial.X 0 - 1) ^ 2 * MvPolynomial.X 1) * PowerSeries.X ^ 4) =
      PowerSeries.X *
        (1 - PowerSeries.C ((MvPolynomial.X 0 - 1) * MvPolynomial.X 1) *
          (PowerSeries.X ^ 2 + PowerSeries.X)) := by
  let A := MvPolynomial (Fin 2) ℤ
  let K := FractionRing A
  let f : A →+* K := algebraMap A K
  have hf_inj : Function.Injective f := IsFractionRing.injective A K
  let P : K := f (MvPolynomial.X 0)
  let Q : K := f (MvPolynomial.X 1)
  have hP_ne : P ≠ 0 := fun h ↦ MvPolynomial.X_ne_zero 0 (hf_inj (h.trans (map_zero f).symm))
  have hPinv : P⁻¹ * P = 1 := inv_mul_cancel₀ hP_ne
  have hPinv' : P * P⁻¹ = 1 := mul_inv_cancel₀ hP_ne
  have hpoly := subst_distEvenBivSeries_poly_eq P⁻¹ Q P
  have hLHS :
      (PowerSeries.mk fun n ↦
        if n = 0 then 0
        else ∑ lam ∈ H n,
          P ^ lam.2.parts.card * (P⁻¹) ^ lam.2.numDistinctParts * Q ^ evenCount lam.2) =
        repEvenPeriSeries P Q := by
    ext n
    rw [coeff_repEvenPeriSeries, PowerSeries.coeff_mk]
    split_ifs with hn
    · rfl
    · refine Finset.sum_congr rfl fun lam _ ↦ ?_
      have hcard : lam.2.parts.card = rep lam.2 + lam.2.numDistinctParts :=
        (rep_add_numDistinctParts lam.2).symm
      calc P ^ lam.2.parts.card * (P⁻¹) ^ lam.2.numDistinctParts * Q ^ evenCount lam.2
          = P ^ (rep lam.2 + lam.2.numDistinctParts) * (P⁻¹) ^ lam.2.numDistinctParts *
              Q ^ evenCount lam.2 := by rw [hcard]
        _ = P ^ rep lam.2 * (P ^ lam.2.numDistinctParts * (P⁻¹) ^ lam.2.numDistinctParts) *
              Q ^ evenCount lam.2 := by rw [pow_add]; ring
        _ = P ^ rep lam.2 * Q ^ evenCount lam.2 := by rw [← mul_pow, hPinv', one_pow, mul_one]
  rw [hLHS] at hpoly
  have h1 : P⁻¹ * P = 1 := hPinv
  have h2 : (P⁻¹ - 1) * P = 1 - P := by rw [sub_mul, one_mul, hPinv]
  have h3 : (P⁻¹ - 1) * Q * P = (1 - P) * Q := by
    calc (P⁻¹ - 1) * Q * P = ((P⁻¹ - 1) * P) * Q := by ring
      _ = (1 - P) * Q := by rw [h2]
  have h4 : P⁻¹ * Q * P = Q := by
    calc P⁻¹ * Q * P = (P⁻¹ * P) * Q := by ring
      _ = Q := by rw [h1, one_mul]
  rw [h1, h2, h3, h4] at hpoly
  have hD_eq :
      (1 - PowerSeries.C P * PowerSeries.X) * (1 - PowerSeries.C (Q * P) * PowerSeries.X) -
        (1 + PowerSeries.C (1 - P) * PowerSeries.X) *
          (1 + PowerSeries.C ((1 - P) * Q) * PowerSeries.X) * PowerSeries.X ^ 2 =
        1 - PowerSeries.C (P * (1 + Q)) * PowerSeries.X -
          PowerSeries.C (1 - P ^ 2 * Q) * PowerSeries.X ^ 2 -
          PowerSeries.C ((1 - P) * (1 + Q)) * PowerSeries.X ^ 3 -
          PowerSeries.C ((P - 1) ^ 2 * Q) * PowerSeries.X ^ 4 := by
    simp only [map_mul, map_sub, map_add, map_one, map_pow]; ring
  have hN_eq :
      PowerSeries.C 1 * PowerSeries.X ^ 2 * (1 - PowerSeries.C (Q * P) * PowerSeries.X) +
        (1 + PowerSeries.C (1 - P) * PowerSeries.X) * PowerSeries.C Q * PowerSeries.X ^ 3 =
        PowerSeries.X *
          (PowerSeries.X *
            (1 - PowerSeries.C ((P - 1) * Q) * (PowerSeries.X ^ 2 + PowerSeries.X))) := by
    simp only [map_mul, map_sub, map_one]; ring
  rw [hD_eq, hN_eq, mul_assoc] at hpoly
  have hK := PowerSeries.X_mul_cancel hpoly
  refine PowerSeries.map_injective f hf_inj ?_
  have hmap : PowerSeries.map f (repEvenPeriSeries (MvPolynomial.X 0 : A) (MvPolynomial.X 1)) =
      repEvenPeriSeries P Q := by
    ext n
    simp only [PowerSeries.coeff_map, coeff_repEvenPeriSeries]
    split_ifs <;> simp [P, Q]
  simpa [map_mul, map_sub, map_add, map_one, map_pow, PowerSeries.map_C, PowerSeries.map_X,
    hmap, P, Q] using hK

/-- **Theorem `gf:rep-even` univariate specialization (`main.tex:407`)**: over any commutative ring
`R` and any `p q : R` (without invertibility assumptions), the perimeter generating series of
`(rep, even)` equals its rational form. -/
theorem repEvenPeriSeries_eq {R : Type*} [CommRing R] (p q : R) :
    repEvenPeriSeries p q =
      (PowerSeries.X * (1 - PowerSeries.C ((p - 1) * q) * (PowerSeries.X ^ 2 + PowerSeries.X))) *
        PowerSeries.invOfUnit
          (1 - PowerSeries.C (p * (1 + q)) * PowerSeries.X -
            PowerSeries.C (1 - p ^ 2 * q) * PowerSeries.X ^ 2 -
            PowerSeries.C ((1 - p) * (1 + q)) * PowerSeries.X ^ 3 -
            PowerSeries.C ((p - 1) ^ 2 * q) * PowerSeries.X ^ 4) 1 := by
  let ev : MvPolynomial (Fin 2) ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) ![p, q]
  have hmap : PowerSeries.map ev
      (repEvenPeriSeries (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 1)) =
      repEvenPeriSeries p q := by
    ext n
    simp only [PowerSeries.coeff_map, coeff_repEvenPeriSeries]
    split_ifs <;> simp [ev]
  have hD : PowerSeries.map ev
      (1 - PowerSeries.C (MvPolynomial.X 0 * (1 + MvPolynomial.X 1) : MvPolynomial (Fin 2) ℤ) *
          PowerSeries.X -
        PowerSeries.C (1 - MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1) * PowerSeries.X ^ 2 -
        PowerSeries.C ((1 - MvPolynomial.X 0) * (1 + MvPolynomial.X 1)) * PowerSeries.X ^ 3 -
        PowerSeries.C ((MvPolynomial.X 0 - 1) ^ 2 * MvPolynomial.X 1) * PowerSeries.X ^ 4) =
      1 - PowerSeries.C (p * (1 + q)) * PowerSeries.X -
        PowerSeries.C (1 - p ^ 2 * q) * PowerSeries.X ^ 2 -
        PowerSeries.C ((1 - p) * (1 + q)) * PowerSeries.X ^ 3 -
        PowerSeries.C ((p - 1) ^ 2 * q) * PowerSeries.X ^ 4 := by
    simp [ev]
  have hN : PowerSeries.map ev
      (PowerSeries.X *
        (1 - PowerSeries.C ((MvPolynomial.X 0 - 1) * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) *
          (PowerSeries.X ^ 2 + PowerSeries.X))) =
      PowerSeries.X * (1 - PowerSeries.C ((p - 1) * q) * (PowerSeries.X ^ 2 + PowerSeries.X)) := by
    simp [ev]
  have hid := congrArg (PowerSeries.map ev) repEvenPeriSeries_denom_mul_eq_num
  rw [map_mul, hmap, hD, hN] at hid
  let denom : PowerSeries R :=
    1 - PowerSeries.C (p * (1 + q)) * PowerSeries.X -
      PowerSeries.C (1 - p ^ 2 * q) * PowerSeries.X ^ 2 -
      PowerSeries.C ((1 - p) * (1 + q)) * PowerSeries.X ^ 3 -
      PowerSeries.C ((p - 1) ^ 2 * q) * PowerSeries.X ^ 4
  have hinv : denom * PowerSeries.invOfUnit denom 1 = 1 :=
    PowerSeries.mul_invOfUnit denom 1 (by simp [denom])
  calc repEvenPeriSeries p q
      = (repEvenPeriSeries p q * denom) * PowerSeries.invOfUnit denom 1 := by
          rw [mul_assoc, hinv, mul_one]
    _ = _ := by rw [hid]

/-- Rational generating function for `repPeriSeries p` (`main.tex:411`). -/
theorem repPeriSeries_eq {R : Type*} [CommRing R] (p : R) :
    repPeriSeries p =
      PowerSeries.X *
        PowerSeries.invOfUnit
          (1 - PowerSeries.C (1 + p) * PowerSeries.X - PowerSeries.C (1 - p) * PowerSeries.X ^ 2)
          1 := by
  let d : PowerSeries R :=
    1 - PowerSeries.C (1 + p) * PowerSeries.X - PowerSeries.C (1 - p) * PowerSeries.X ^ 2
  let f : PowerSeries R := 1 - PowerSeries.C (p - 1) * (PowerSeries.X ^ 2 + PowerSeries.X)
  let D1 : PowerSeries R :=
    1 - PowerSeries.C (p * (1 + 1)) * PowerSeries.X -
      PowerSeries.C (1 - p ^ 2 * 1) * PowerSeries.X ^ 2 -
      PowerSeries.C ((1 - p) * (1 + 1)) * PowerSeries.X ^ 3 -
      PowerSeries.C ((p - 1) ^ 2 * 1) * PowerSeries.X ^ 4
  have hD1_fac : D1 = f * d := by
    simp only [D1, f, d, map_mul, map_sub, map_add, map_one, map_pow]; ring
  have hinvD1 : D1 * PowerSeries.invOfUnit D1 1 = 1 :=
    PowerSeries.mul_invOfUnit D1 1 (by simp [D1])
  have hinvf : f * PowerSeries.invOfUnit f 1 = 1 :=
    PowerSeries.mul_invOfUnit f 1 (by simp [f])
  have hinvd : d * PowerSeries.invOfUnit d 1 = 1 :=
    PowerSeries.mul_invOfUnit d 1 (by simp [d])
  have h1 : repPeriSeries p = PowerSeries.X * f * PowerSeries.invOfUnit D1 1 := by
    have h0 := repEvenPeriSeries_eq p 1
    rw [← repPeriSeries_eq_repEvenPeriSeries p] at h0
    simpa [f, D1] using h0
  have hmul : repPeriSeries p * D1 = PowerSeries.X * f := by
    calc repPeriSeries p * D1
        = PowerSeries.X * f * (PowerSeries.invOfUnit D1 1 * D1) := by rw [h1]; ring
      _ = PowerSeries.X * f := by rw [mul_comm _ D1, hinvD1, mul_one]
  have hmul' : repPeriSeries p * d = PowerSeries.X := by
    calc repPeriSeries p * d
        = (repPeriSeries p * d) * (f * PowerSeries.invOfUnit f 1) := by rw [hinvf, mul_one]
      _ = (repPeriSeries p * D1) * PowerSeries.invOfUnit f 1 := by rw [hD1_fac]; ring
      _ = PowerSeries.X * (f * PowerSeries.invOfUnit f 1) := by rw [hmul, mul_assoc]
      _ = PowerSeries.X := by rw [hinvf, mul_one]
  calc repPeriSeries p
      = (repPeriSeries p * d) * PowerSeries.invOfUnit d 1 := by rw [mul_assoc, hinvd, mul_one]
    _ = PowerSeries.X * PowerSeries.invOfUnit d 1 := by rw [hmul']

/-- Rational generating function for `evenPeriSeries p` (`main.tex:411`). -/
theorem evenPeriSeries_eq {R : Type*} [CommRing R] (p : R) :
    evenPeriSeries p =
      PowerSeries.X *
        PowerSeries.invOfUnit
          (1 - PowerSeries.C (1 + p) * PowerSeries.X - PowerSeries.C (1 - p) * PowerSeries.X ^ 2)
          1 := by
  have h := repEvenPeriSeries_eq 1 p
  rw [← evenPeriSeries_eq_repEvenPeriSeries p] at h
  simpa [sub_self, zero_mul, map_zero, sub_zero, mul_one, one_mul, one_pow] using h

/-- Equality of perimeter generating series for `rep` and `even` (`main.tex:411`). -/
theorem repPeriSeries_eq_evenPeriSeries {R : Type*} [CommRing R] (p : R) :
    repPeriSeries p = evenPeriSeries p := by
  rw [repPeriSeries_eq, evenPeriSeries_eq]

/-- **Theorem `th:multi_even` (`main.tex:181-186`, GF proof at `main.tex:411`)**: for every
positive integer `n` and any commutative semiring `R`, `rep` and `even` are equidistributed over
`H n`. -/
theorem sum_pow_rep_eq_sum_pow_evenCount {R : Type*} [CommSemiring R] {n : ℕ} (hn : 1 ≤ n)
    (t : R) :
    ∑ lam ∈ H n, t ^ rep lam.2 = ∑ lam ∈ H n, t ^ evenCount lam.2 := by
  have hZ : ∑ lam ∈ H n, (MvPolynomial.X () : MvPolynomial Unit ℤ) ^ rep lam.2 =
      ∑ lam ∈ H n, (MvPolynomial.X () : MvPolynomial Unit ℤ) ^ evenCount lam.2 := by
    have hcoeff := congrArg (PowerSeries.coeff n)
      (repPeriSeries_eq_evenPeriSeries (MvPolynomial.X () : MvPolynomial Unit ℤ))
    simpa [Nat.ne_of_gt hn] using hcoeff
  let emb : MvPolynomial Unit ℕ →+* MvPolynomial Unit ℤ := MvPolynomial.map (Nat.castRingHom ℤ)
  have hemb_inj : Function.Injective emb :=
    MvPolynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective
  have hN : ∑ lam ∈ H n, (MvPolynomial.X () : MvPolynomial Unit ℕ) ^ rep lam.2 =
      ∑ lam ∈ H n, (MvPolynomial.X () : MvPolynomial Unit ℕ) ^ evenCount lam.2 := by
    refine hemb_inj ?_
    simpa [emb] using hZ
  let ev : MvPolynomial Unit ℕ →+* R := MvPolynomial.eval₂Hom (Nat.castRingHom R) (fun _ ↦ t)
  simpa [ev] using congrArg ev hN

end Papers.arxiv_2204_02879
