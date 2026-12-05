module

/- Source paper attribution (adapted work):
Mark Holmes and Thomas S. Salisbury, "Percolation of terraces, and enhancements for the orthant
model", Transactions of the American Mathematical Society, Series B (2025), arXiv:2208.13115,
https://arxiv.org/abs/2208.13115, https://doi.org/10.1090/btran/220.
Copyright © 2022–2025 Mark Holmes and Thomas S. Salisbury.
Source licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranty (see Section 5
of CC BY 4.0). This Lean 4 file is an AI-generated formalization adapted from the source preprint.
No endorsement by the authors is implied. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int

/-!
# Sparse Periodic Sublattice $V_d$

Formalizes the sparse periodic sublattice $V_d \subset \mathbb{Z}^d$ used for the disturbed
orthant model and for disjoint dependency neighborhoods in the two-layer slab comparison.

## Main declarations

- `Papers.«arxiv-2208.13115».sublatticePrime`: smallest prime $\rho_d > 2\lceil d/2\rceil$.
- `Papers.«arxiv-2208.13115».sublatticeWeight`: alternating coordinate weights
  $\pm(\lfloor i/2\rfloor+1)$.
- `Papers.«arxiv-2208.13115».sublatticeHash`: linear functional $h(x) = \sum_i w_i x_i$.
- `Papers.«arxiv-2208.13115».sublatticeVd`, `Papers.«arxiv-2208.13115».sublatticeVdAddSubgroup`:
  the sublattice $V_d = \{x \in \mathbb{Z}^d : \rho_d \mid h(x)\}$ as a set and an `AddSubgroup`.
- `Papers.«arxiv-2208.13115».existsUnique_mem_sublatticeVd_on_axisIco`,
  `Papers.«arxiv-2208.13115».exists_mem_sublatticeVd_on_axisIco`,
  `Papers.«arxiv-2208.13115».exists_mem_sublatticeVd_on_axisIcc`,
  `Papers.«arxiv-2208.13115».exists_mem_sublatticeVd_on_axisSegment`,
  `Papers.«arxiv-2208.13115».exists_mem_sublatticeVd_on_negAxisSegment`: axis-parallel
  intersection with $V_d$ on segments of length at least $\rho_d$.
- `Papers.«arxiv-2208.13115».slabWindow`, `Papers.«arxiv-2208.13115».slabWindowFinset`,
  `Papers.«arxiv-2208.13115».sublatticeVd_spreadout`,
  `Papers.«arxiv-2208.13115».disjoint_slabWindow_of_mem_sublatticeVd`: separation of distinct
  points of $V_d$ and pairwise disjointness of their $(d + 1)$-point slab windows
  $\{x\} \cup \{x - e_j\}$.

## Source correspondence

- `Enhancements_Final.tex`, Section 3 (`\label{sec:enhancement}`):
  $\boldsymbol{\rho}_d$, $h(x)$, $V_d$, `\label{lem:Vd}`, and `\label{lem:Edspreadout}`.
-/

@[expose] public section

namespace Papers.arxiv_2208_13115

/-! ### The prime modulus $\boldsymbol{\rho}_d$ -/

/-- The smallest prime strictly greater than $2 \lceil d / 2 \rceil = 2 ((d + 1) / 2)$. -/
def sublatticePrime (d : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes (2 * ((d + 1) / 2) + 1))

/-- The modulus `sublatticePrime d` is prime. -/
theorem sublatticePrime_prime (d : ℕ) : (sublatticePrime d).Prime :=
  (Nat.find_spec (Nat.exists_infinite_primes (2 * ((d + 1) / 2) + 1))).2

/-- The modulus `sublatticePrime d` is strictly greater than $2 \lceil d / 2 \rceil$. -/
theorem two_mul_ceil_half_lt_sublatticePrime (d : ℕ) :
    2 * ((d + 1) / 2) < sublatticePrime d :=
  (Nat.find_spec (Nat.exists_infinite_primes (2 * ((d + 1) / 2) + 1))).1

/-- The modulus `sublatticePrime d` is strictly greater than $\lceil d / 2 \rceil$. -/
theorem ceil_half_lt_sublatticePrime (d : ℕ) : (d + 1) / 2 < sublatticePrime d :=
  lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) (two_mul_ceil_half_lt_sublatticePrime d)

/-- Minimality of `sublatticePrime d` among primes strictly greater than $2\lceil d/2\rceil$. -/
theorem sublatticePrime_min {d p : ℕ} (hp : p.Prime) (hgt : 2 * ((d + 1) / 2) < p) :
    sublatticePrime d ≤ p :=
  Nat.find_min' (Nat.exists_infinite_primes (2 * ((d + 1) / 2) + 1)) ⟨hgt, hp⟩

/-- The modulus `sublatticePrime d` is positive. -/
theorem sublatticePrime_pos (d : ℕ) : 0 < sublatticePrime d :=
  (sublatticePrime_prime d).pos

@[simp]
theorem sublatticePrime_two : sublatticePrime 2 = 3 :=
  le_antisymm (sublatticePrime_min Nat.prime_three (by omega))
    (by have := two_mul_ceil_half_lt_sublatticePrime 2; omega)

/-! ### Alternating coordinate weights -/

/-- The integer weight of coordinate `i : Fin d` in `sublatticeHash`:
even indices `2k` receive `+(k + 1)` and odd indices `2k + 1` receive `-(k + 1)`. -/
def sublatticeWeight {d : ℕ} (i : Fin d) : ℤ :=
  if i.val % 2 = 0 then ((i.val / 2 + 1 : ℕ) : ℤ) else -((i.val / 2 + 1 : ℕ) : ℤ)

/-- Even 0-indexed coordinates receive positive weight `i / 2 + 1`. -/
theorem sublatticeWeight_of_even {d : ℕ} {i : Fin d} (he : i.val % 2 = 0) :
    sublatticeWeight i = ((i.val / 2 + 1 : ℕ) : ℤ) := by simp [sublatticeWeight, he]

/-- Odd 0-indexed coordinates receive negative weight `-(i / 2 + 1)`. -/
theorem sublatticeWeight_of_odd {d : ℕ} {i : Fin d} (ho : i.val % 2 = 1) :
    sublatticeWeight i = -((i.val / 2 + 1 : ℕ) : ℤ) := by simp [sublatticeWeight, ho]

/-- The absolute value of `sublatticeWeight i` is `i.val / 2 + 1`. -/
theorem abs_sublatticeWeight {d : ℕ} (i : Fin d) :
    |sublatticeWeight i| = ((i.val / 2 + 1 : ℕ) : ℤ) := by
  unfold sublatticeWeight
  split_ifs
  · exact abs_of_nonneg (Nat.cast_nonneg _)
  · rw [abs_neg]; exact abs_of_nonneg (Nat.cast_nonneg _)

/-- Every coordinate weight has strictly positive absolute value. -/
theorem abs_sublatticeWeight_pos {d : ℕ} (i : Fin d) : 0 < |sublatticeWeight i| := by
  rw [abs_sublatticeWeight]; omega

/-- Every coordinate weight has absolute value at most $\lceil d / 2 \rceil = (d + 1) / 2$. -/
theorem abs_sublatticeWeight_le {d : ℕ} (i : Fin d) :
    |sublatticeWeight i| ≤ (((d + 1) / 2 : ℕ) : ℤ) := by
  rw [abs_sublatticeWeight]; exact_mod_cast (by omega : i.val / 2 + 1 ≤ (d + 1) / 2)

/-- Distinct coordinates receive distinct integer weights. -/
theorem sublatticeWeight_injective (d : ℕ) : Function.Injective (sublatticeWeight (d := d)) := by
  intro i j hij
  apply Fin.ext
  unfold sublatticeWeight at hij
  split_ifs at hij with hi hj hj <;> omega

/-- Distinct coordinates have distinct weights. -/
theorem sublatticeWeight_ne_of_ne {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    sublatticeWeight i ≠ sublatticeWeight j :=
  (sublatticeWeight_injective d).ne hij

private lemma not_dvd_of_abs_pos_lt {p : ℕ} {z : ℤ} (hpos : 0 < |z|) (hlt : |z| < p) :
    ¬ ((p : ℤ) ∣ z) := fun hdvd ↦ by
  have habs : (p : ℤ) ∣ |z| := by
    rcases le_total 0 z with hz | hz
    · rwa [abs_of_nonneg hz]
    · rw [abs_of_nonpos hz]; exact dvd_neg.mpr hdvd
  exact not_le_of_gt hlt (Int.le_of_dvd hpos habs)

/-- No coordinate weight is divisible by `sublatticePrime d`. -/
theorem not_sublatticePrime_dvd_sublatticeWeight {d : ℕ} (i : Fin d) :
    ¬ ((sublatticePrime d : ℤ) ∣ sublatticeWeight i) :=
  not_dvd_of_abs_pos_lt (abs_sublatticeWeight_pos i)
    (lt_of_le_of_lt (abs_sublatticeWeight_le i) (Nat.cast_lt.mpr (ceil_half_lt_sublatticePrime d)))

/-- The difference of weights at distinct coordinates is not divisible by `sublatticePrime d`. -/
theorem not_sublatticePrime_dvd_sublatticeWeight_sub {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    ¬ ((sublatticePrime d : ℤ) ∣ (sublatticeWeight i - sublatticeWeight j)) := by
  refine not_dvd_of_abs_pos_lt (abs_pos.mpr (sub_ne_zero.mpr (sublatticeWeight_ne_of_ne hij))) ?_
  have hi := abs_sublatticeWeight_le i
  have hj := abs_sublatticeWeight_le j
  have htri : |sublatticeWeight i - sublatticeWeight j| ≤
      |sublatticeWeight i| + |sublatticeWeight j| := abs_sub _ _
  have hlt : ((2 * ((d + 1) / 2) : ℕ) : ℤ) < (sublatticePrime d : ℤ) :=
    Nat.cast_lt.mpr (two_mul_ceil_half_lt_sublatticePrime d)
  push_cast at hlt
  omega

/-! ### Linear functional $h(x)$ -/

/-- The alternating weighted coordinate sum $h(x) = \sum_{i} w_i x_i$ defining $V_d$. -/
def sublatticeHash {d : ℕ} (x : Fin d → ℤ) : ℤ :=
  ∑ i : Fin d, sublatticeWeight i * x i

@[simp]
theorem sublatticeHash_zero {d : ℕ} : sublatticeHash (0 : Fin d → ℤ) = 0 := by simp [sublatticeHash]

@[simp]
theorem sublatticeHash_add {d : ℕ} (x y : Fin d → ℤ) :
    sublatticeHash (x + y) = sublatticeHash x + sublatticeHash y := by
  simp [sublatticeHash, mul_add, Finset.sum_add_distrib]

@[simp]
theorem sublatticeHash_sub {d : ℕ} (x y : Fin d → ℤ) :
    sublatticeHash (x - y) = sublatticeHash x - sublatticeHash y := by
  simp [sublatticeHash, mul_sub, Finset.sum_sub_distrib]

@[simp]
theorem sublatticeHash_neg {d : ℕ} (x : Fin d → ℤ) :
    sublatticeHash (-x) = -sublatticeHash x := by simp [sublatticeHash]

theorem sublatticeHash_smul {d : ℕ} (c : ℤ) (x : Fin d → ℤ) :
    sublatticeHash (c • x) = c * sublatticeHash x := by
  simp only [sublatticeHash, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

@[simp]
theorem sublatticeHash_single {d : ℕ} (i : Fin d) :
    sublatticeHash (Pi.single i (1 : ℤ)) = sublatticeWeight i := by
  rw [sublatticeHash, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Equivalence between `sublatticeHash` and the explicit alternating difference of sums over
even and odd 0-indexed coordinates (corresponding to 1-indexed $2k - 1$ and $2k$). -/
theorem sublatticeHash_eq_sub_sums {d : ℕ} (x : Fin d → ℤ) :
    sublatticeHash x =
      (∑ k : Fin ((d + 1) / 2), ((k.val + 1 : ℕ) : ℤ) * x ⟨2 * k.val, by omega⟩) -
      (∑ k : Fin (d / 2), ((k.val + 1 : ℕ) : ℤ) * x ⟨2 * k.val + 1, by omega⟩) := by
  rw [sublatticeHash,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d ↦ i.val % 2 = 0),
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_bij (fun i _ ↦ ⟨i.val / 2, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun i hi j hj hij ↦ Fin.ext (by
        have := (Finset.mem_filter.mp hi).2; have := (Finset.mem_filter.mp hj).2
        have : i.val / 2 = j.val / 2 := congrArg Fin.val hij; omega))
      (fun k _ ↦ ⟨⟨2 * k.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩) ?_
    intro i hi
    have hi' : i.val % 2 = 0 := (Finset.mem_filter.mp hi).2
    rw [sublatticeWeight_of_even hi',
      (Fin.ext (by dsimp; omega) : (⟨2 * (i.val / 2), by omega⟩ : Fin d) = i)]
  · refine Finset.sum_bij
      (fun i hi ↦ ⟨i.val / 2, by have := (Finset.mem_filter.mp hi).2; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i hi j hj hij ↦ Fin.ext (by
        have := (Finset.mem_filter.mp hi).2; have := (Finset.mem_filter.mp hj).2
        have : i.val / 2 = j.val / 2 := congrArg Fin.val hij; omega))
      (fun k _ ↦ ⟨⟨2 * k.val + 1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩) ?_
    intro i hi
    have hi' : i.val % 2 = 1 := by have := (Finset.mem_filter.mp hi).2; omega
    rw [sublatticeWeight_of_odd hi', neg_mul,
      (Fin.ext (by dsimp; omega) : (⟨2 * (i.val / 2) + 1, by omega⟩ : Fin d) = i)]

/-! ### The periodic sublattice $V_d$ -/

/-- The sparse periodic sublattice $V_d = \{x \in \mathbb{Z}^d : \rho_d \mid h(x)\}$. -/
def sublatticeVd (d : ℕ) : Set (Fin d → ℤ) :=
  {x | (sublatticePrime d : ℤ) ∣ sublatticeHash x}

theorem mem_sublatticeVd_iff {d : ℕ} {x : Fin d → ℤ} :
    x ∈ sublatticeVd d ↔ (sublatticePrime d : ℤ) ∣ sublatticeHash x := Iff.rfl

@[simp]
theorem zero_mem_sublatticeVd (d : ℕ) : (0 : Fin d → ℤ) ∈ sublatticeVd d := by
  rw [mem_sublatticeVd_iff, sublatticeHash_zero]; exact dvd_zero _

/-- $V_d$ is closed under addition. -/
theorem sublatticeVd_add {d : ℕ} {x y : Fin d → ℤ}
    (hx : x ∈ sublatticeVd d) (hy : y ∈ sublatticeVd d) : x + y ∈ sublatticeVd d :=
  by rw [mem_sublatticeVd_iff, sublatticeHash_add]; exact dvd_add hx hy

/-- $V_d$ is closed under subtraction. -/
theorem sublatticeVd_sub {d : ℕ} {x y : Fin d → ℤ}
    (hx : x ∈ sublatticeVd d) (hy : y ∈ sublatticeVd d) : x - y ∈ sublatticeVd d :=
  by rw [mem_sublatticeVd_iff, sublatticeHash_sub]; exact dvd_sub hx hy

/-- $V_d$ is closed under negation. -/
theorem sublatticeVd_neg {d : ℕ} {x : Fin d → ℤ} (hx : x ∈ sublatticeVd d) :
    -x ∈ sublatticeVd d :=
  by rw [mem_sublatticeVd_iff, sublatticeHash_neg]; exact dvd_neg.mpr hx

/-- $V_d$ is closed under integer scalar multiplication. -/
theorem sublatticeVd_zsmul {d : ℕ} {x : Fin d → ℤ} (c : ℤ) (hx : x ∈ sublatticeVd d) :
    c • x ∈ sublatticeVd d :=
  by rw [mem_sublatticeVd_iff, sublatticeHash_smul]; exact dvd_mul_of_dvd_right hx c

/-- The sublattice $V_d$ bundled as an `AddSubgroup` of `Fin d → ℤ`. -/
def sublatticeVdAddSubgroup (d : ℕ) : AddSubgroup (Fin d → ℤ) where
  carrier := sublatticeVd d
  zero_mem' := zero_mem_sublatticeVd d
  add_mem' := sublatticeVd_add
  neg_mem' := sublatticeVd_neg

@[simp]
theorem coe_sublatticeVdAddSubgroup (d : ℕ) :
    (sublatticeVdAddSubgroup d : Set (Fin d → ℤ)) = sublatticeVd d := rfl

@[simp]
theorem mem_sublatticeVdAddSubgroup_iff {d : ℕ} {x : Fin d → ℤ} :
    x ∈ sublatticeVdAddSubgroup d ↔ x ∈ sublatticeVd d := Iff.rfl

/-- Every $\rho_d$-multiple of a lattice vector belongs to $V_d$. -/
theorem prime_smul_mem_sublatticeVd {d : ℕ} (x : Fin d → ℤ) :
    (sublatticePrime d : ℤ) • x ∈ sublatticeVd d := by
  rw [mem_sublatticeVd_iff, sublatticeHash_smul]; exact dvd_mul_right _ _

/-- Translating by an element of $V_d$ preserves membership in $V_d$. -/
theorem add_mem_sublatticeVd_iff_left {d : ℕ} {x y : Fin d → ℤ} (hy : y ∈ sublatticeVd d) :
    x + y ∈ sublatticeVd d ↔ x ∈ sublatticeVd d :=
  ⟨fun hxy ↦ by simpa [add_sub_cancel_right] using sublatticeVd_sub hxy hy,
    fun hx ↦ sublatticeVd_add hx hy⟩

/-- Membership in $V_d$ is periodic with period $\rho_d$ along every coordinate axis. -/
theorem add_prime_smul_single_mem_sublatticeVd {d : ℕ} (x : Fin d → ℤ) (i : Fin d) :
    x ∈ sublatticeVd d ↔ x + (sublatticePrime d : ℤ) • Pi.single i 1 ∈ sublatticeVd d :=
  (add_mem_sublatticeVd_iff_left (prime_smul_mem_sublatticeVd (Pi.single i 1))).symm

/-! ### Axis-parallel intersections with $V_d$ -/

private lemma exists_bezout_sublatticeWeight {d : ℕ} (i : Fin d) :
    ∃ u v : ℤ, u * (sublatticePrime d : ℤ) + v * sublatticeWeight i = 1 := by
  have hcop : Nat.Coprime (sublatticePrime d) (sublatticeWeight i).natAbs :=
    (sublatticePrime_prime d).coprime_iff_not_dvd.mpr fun hdvd ↦
      not_sublatticePrime_dvd_sublatticeWeight i (Int.natCast_dvd.mpr hdvd)
  have hgcd : Int.gcd (sublatticePrime d : ℤ) (sublatticeWeight i) = 1 := by
    simpa [Int.gcd] using hcop
  refine ⟨Int.gcdA (sublatticePrime d : ℤ) (sublatticeWeight i),
    Int.gcdB (sublatticePrime d : ℤ) (sublatticeWeight i), ?_⟩
  have hbez := Int.gcd_eq_gcd_ab (sublatticePrime d : ℤ) (sublatticeWeight i)
  rw [hgcd, Nat.cast_one, mul_comm (sublatticePrime d : ℤ), mul_comm (sublatticeWeight i)] at hbez
  exact hbez.symm

/-- On any half-open integer interval of length $\rho_d$ along a coordinate axis, there is a
unique point belonging to $V_d$. -/
theorem existsUnique_mem_sublatticeVd_on_axisIco {d : ℕ} (x : Fin d → ℤ) (i : Fin d) (a : ℤ) :
    ∃! m : ℤ, m ∈ Set.Ico a (a + (sublatticePrime d : ℤ)) ∧
      x + m • Pi.single i 1 ∈ sublatticeVd d := by
  obtain ⟨u, v, huv⟩ := exists_bezout_sublatticeWeight i
  set p : ℤ := (sublatticePrime d : ℤ)
  have hp_pos : (0 : ℤ) < p := by have := sublatticePrime_pos d; omega
  set m₀ : ℤ := -sublatticeHash x * v
  set m : ℤ := a + (m₀ - a) % p
  have hr_nonneg : 0 ≤ (m₀ - a) % p := Int.emod_nonneg (m₀ - a) (ne_of_gt hp_pos)
  have hr_lt : (m₀ - a) % p < p := Int.emod_lt_of_pos (m₀ - a) hp_pos
  have hm_mem : m ∈ Set.Ico a (a + p) := ⟨by omega, by omega⟩
  have hm_sub_dvd : p ∣ m - m₀ :=
    ⟨-((m₀ - a) / p), by have := Int.emod_def (m₀ - a) p; rw [mul_neg]; omega⟩
  have hm₀_dvd : p ∣ sublatticeHash x + m₀ * sublatticeWeight i := by
    refine ⟨sublatticeHash x * u, ?_⟩
    calc sublatticeHash x + (-sublatticeHash x * v) * sublatticeWeight i
        = sublatticeHash x * (u * p + v * sublatticeWeight i) +
            -(sublatticeHash x * (v * sublatticeWeight i)) := by
          rw [huv, mul_one, neg_mul, neg_mul, mul_assoc]
      _ = p * (sublatticeHash x * u) := by
          rw [mul_add, add_neg_cancel_right, ← mul_assoc, mul_comm _ p]
  have hm_vd : x + m • Pi.single i 1 ∈ sublatticeVd d := by
    rw [mem_sublatticeVd_iff, sublatticeHash_add, sublatticeHash_smul, sublatticeHash_single]
    have hsplit : sublatticeHash x + m * sublatticeWeight i =
        (sublatticeHash x + m₀ * sublatticeWeight i) + (m - m₀) * sublatticeWeight i := by
      rw [sub_mul]; omega
    rw [hsplit]
    exact dvd_add hm₀_dvd (dvd_mul_of_dvd_left hm_sub_dvd _)
  refine ⟨m, ⟨hm_mem, hm_vd⟩, fun m' ⟨hm'_mem, hm'_vd⟩ ↦ ?_⟩
  have hdiff_vd : p ∣ (m' - m) * sublatticeWeight i := by
    simpa [add_sub_add_left_eq_sub, sublatticeHash_smul, sub_mul] using
      mem_sublatticeVd_iff.mp (sublatticeVd_sub hm'_vd hm_vd)
  have hdvd_diff : p ∣ m' - m :=
    ((Nat.prime_iff_prime_int.mp (sublatticePrime_prime d)).dvd_or_dvd hdiff_vd).resolve_right
      (not_sublatticePrime_dvd_sublatticeWeight i)
  by_contra hne
  have habs_lt : |m' - m| < p := by
    rw [abs_lt]; have := hm_mem.1; have := hm_mem.2; have := hm'_mem.1; have := hm'_mem.2; omega
  exact not_dvd_of_abs_pos_lt (abs_pos.mpr (sub_ne_zero.mpr hne)) habs_lt hdvd_diff

/-- Any half-open integer interval of length at least $\rho_d$ along an axis meets $V_d$. -/
theorem exists_mem_sublatticeVd_on_axisIco {d : ℕ} (x : Fin d → ℤ) (i : Fin d) {a b : ℤ}
    (hlen : (sublatticePrime d : ℤ) ≤ b - a) :
    ∃ m ∈ Set.Ico a b, x + m • Pi.single i 1 ∈ sublatticeVd d := by
  obtain ⟨m, ⟨hm, hvd⟩, _⟩ := existsUnique_mem_sublatticeVd_on_axisIco x i a
  exact ⟨m, ⟨hm.1, lt_of_lt_of_le hm.2 (by omega)⟩, hvd⟩

/-- Any closed integer interval with at least $\rho_d$ points along an axis meets $V_d$. -/
theorem exists_mem_sublatticeVd_on_axisIcc {d : ℕ} (x : Fin d → ℤ) (i : Fin d) {a b : ℤ}
    (hlen : (sublatticePrime d : ℤ) ≤ b - a + 1) :
    ∃ m ∈ Set.Icc a b, x + m • Pi.single i 1 ∈ sublatticeVd d := by
  obtain ⟨m, hm, hvd⟩ := exists_mem_sublatticeVd_on_axisIco x i (a := a) (b := b + 1) (by omega)
  exact ⟨m, ⟨hm.1, by have := hm.2; omega⟩, hvd⟩

/-- Any forward axis-parallel segment of length `L ≥ sublatticePrime d` meets $V_d$. -/
theorem exists_mem_sublatticeVd_on_axisSegment {d : ℕ} (x : Fin d → ℤ) (i : Fin d) {L : ℕ}
    (hL : sublatticePrime d ≤ L) :
    ∃ k : ℕ, k < L ∧ x + (k : ℤ) • Pi.single i 1 ∈ sublatticeVd d := by
  obtain ⟨m, hm, hvd⟩ := exists_mem_sublatticeVd_on_axisIco x i (a := 0) (b := (L : ℤ)) (by omega)
  exact ⟨m.toNat, by have := hm.1; have := hm.2; omega, by rwa [Int.toNat_of_nonneg hm.1]⟩

/-- Any backward axis-parallel segment of length `L ≥ sublatticePrime d` meets $V_d$. -/
theorem exists_mem_sublatticeVd_on_negAxisSegment {d : ℕ} (x : Fin d → ℤ) (i : Fin d) {L : ℕ}
    (hL : sublatticePrime d ≤ L) :
    ∃ k : ℕ, k < L ∧ x - (k : ℤ) • Pi.single i 1 ∈ sublatticeVd d := by
  obtain ⟨k, hk, hvd⟩ := exists_mem_sublatticeVd_on_axisSegment (-x) i hL
  exact ⟨k, hk, by simpa [neg_add, add_comm, sub_eq_add_neg] using sublatticeVd_neg hvd⟩

/-! ### Separation of $V_d$ and disjoint slab windows -/

/-- The local $(d + 1)$-point window $\{x\} \cup \{x - e_j : j \in \mathrm{Fin}\ d\}$ associated
with a site $x \in \mathbb{Z}^d$ in the two-layer slab comparison. -/
def slabWindow {d : ℕ} (x : Fin d → ℤ) : Set (Fin d → ℤ) :=
  {x} ∪ {x - Pi.single j (1 : ℤ) | j : Fin d}

theorem mem_slabWindow_iff {d : ℕ} {x y : Fin d → ℤ} :
    y ∈ slabWindow x ↔ y = x ∨ ∃ j : Fin d, y = x - Pi.single j 1 := by
  simp only [slabWindow, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, eq_comm]

@[simp]
theorem self_mem_slabWindow {d : ℕ} (x : Fin d → ℤ) : x ∈ slabWindow x :=
  mem_slabWindow_iff.mpr (Or.inl rfl)

@[simp]
theorem sub_single_mem_slabWindow {d : ℕ} (x : Fin d → ℤ) (j : Fin d) :
    x - Pi.single j 1 ∈ slabWindow x :=
  mem_slabWindow_iff.mpr (Or.inr ⟨j, rfl⟩)

/-- The finite set version of `slabWindow x`. -/
def slabWindowFinset {d : ℕ} (x : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  insert x (Finset.univ.image (fun j : Fin d ↦ x - Pi.single j (1 : ℤ)))

@[simp]
theorem coe_slabWindowFinset {d : ℕ} (x : Fin d → ℤ) :
    (slabWindowFinset x : Set (Fin d → ℤ)) = slabWindow x := by
  ext y; simp [slabWindowFinset, mem_slabWindow_iff, eq_comm]

/-- The local window `slabWindowFinset x` has exact cardinality `d + 1`. -/
theorem card_slabWindowFinset {d : ℕ} (x : Fin d → ℤ) : (slabWindowFinset x).card = d + 1 := by
  have hnotmem : x ∉ Finset.univ.image (fun j : Fin d ↦ x - Pi.single j (1 : ℤ)) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro j hj; have hval := congrFun hj j; simp at hval
  have hinj : Function.Injective (fun j : Fin d ↦ x - Pi.single j (1 : ℤ)) := by
    intro j k hjk; by_contra hne
    have hval := congrFun hjk j; simp [Pi.single_eq_of_ne hne] at hval
  rw [slabWindowFinset, Finset.card_insert_of_notMem hnotmem,
    Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- Two sites in $V_d$ can never differ by a single standard basis vector. -/
theorem sublatticeVd_sub_single_ne {d : ℕ} {x x' : Fin d → ℤ}
    (hx : x ∈ sublatticeVd d) (hx' : x' ∈ sublatticeVd d) (i : Fin d) :
    x' - Pi.single i 1 ≠ x := by
  intro heq
  have hmem := sublatticeVd_sub hx' hx
  rw [show x' - x = Pi.single i (1 : ℤ) by rw [← heq, sub_sub_cancel],
    mem_sublatticeVd_iff, sublatticeHash_single] at hmem
  exact not_sublatticePrime_dvd_sublatticeWeight i hmem

/-- Distinct sites in $V_d$ have no common backward nearest neighbor. -/
theorem sublatticeVd_sub_single_ne_sub_single {d : ℕ} {x x' : Fin d → ℤ}
    (hx : x ∈ sublatticeVd d) (hx' : x' ∈ sublatticeVd d) (hne : x ≠ x') (i j : Fin d) :
    x' - Pi.single i 1 ≠ x - Pi.single j 1 := by
  intro heq
  have hij : i ≠ j := fun h ↦ by subst h; exact hne (sub_left_inj.mp heq).symm
  have hmem := sublatticeVd_sub hx' hx
  rw [sub_eq_sub_iff_sub_eq_sub.mp heq, mem_sublatticeVd_iff, sublatticeHash_sub,
    sublatticeHash_single, sublatticeHash_single] at hmem
  exact not_sublatticePrime_dvd_sublatticeWeight_sub hij hmem

/-- For distinct $x, x' \in V_d$ and any coordinate direction $i$, the shifted site $x' - e_i$
lies outside $\{x\} \cup \{x - e_j : j \in \mathrm{Fin}\ d\}$. -/
theorem sublatticeVd_spreadout {d : ℕ} {x x' : Fin d → ℤ}
    (hx : x ∈ sublatticeVd d) (hx' : x' ∈ sublatticeVd d) (hne : x ≠ x') (i : Fin d) :
    x' - Pi.single i 1 ∉ slabWindow x := by
  rw [mem_slabWindow_iff]
  rintro (h | ⟨j, hj⟩)
  · exact sublatticeVd_sub_single_ne hx hx' i h
  · exact sublatticeVd_sub_single_ne_sub_single hx hx' hne i j hj

/-- Distinct sites of $V_d$ have pairwise disjoint slab windows. -/
theorem disjoint_slabWindow_of_mem_sublatticeVd {d : ℕ} {x x' : Fin d → ℤ}
    (hx : x ∈ sublatticeVd d) (hx' : x' ∈ sublatticeVd d) (hne : x ≠ x') :
    Disjoint (slabWindow x) (slabWindow x') := by
  rw [Set.disjoint_left]
  intro y hyx hyx'
  rcases mem_slabWindow_iff.mp hyx' with rfl | ⟨i, rfl⟩
  · rcases mem_slabWindow_iff.mp hyx with h | ⟨j, hj⟩
    · exact hne h.symm
    · exact sublatticeVd_sub_single_ne hx' hx j hj.symm
  · exact sublatticeVd_spreadout hx hx' hne i hyx

/-- Distinct sites of $V_d$ have pairwise disjoint finite slab windows. -/
theorem disjoint_slabWindowFinset_of_mem_sublatticeVd {d : ℕ} {x x' : Fin d → ℤ}
    (hx : x ∈ sublatticeVd d) (hx' : x' ∈ sublatticeVd d) (hne : x ≠ x') :
    Disjoint (slabWindowFinset x) (slabWindowFinset x') := by
  rw [← Finset.disjoint_coe, coe_slabWindowFinset, coe_slabWindowFinset]
  exact disjoint_slabWindow_of_mem_sublatticeVd hx hx' hne

/-! ### Concrete checks in dimension $2$ -/

/-- In dimension $2$, the hash functional is $h(x) = x_0 - x_1$. -/
theorem sublatticeHash_two (x : Fin 2 → ℤ) : sublatticeHash x = x 0 - x 1 := by
  rw [sublatticeHash, Fin.sum_univ_two]; simp [sublatticeWeight]; omega

/-- Concrete evaluation $h(4, 1) = 3$ in dimension $2$. -/
theorem sublatticeHash_example_two : sublatticeHash (![4, 1] : Fin 2 → ℤ) = 3 := by
  rw [sublatticeHash_two]; decide

/-- Non-vacuity check: $(4, 1) \in V_2$. -/
theorem mem_sublatticeVd_two_example : (![4, 1] : Fin 2 → ℤ) ∈ sublatticeVd 2 := by
  rw [mem_sublatticeVd_iff, sublatticePrime_two, sublatticeHash_example_two]; decide

/-- Negative check: $(1, 0) \notin V_2$. -/
theorem not_mem_sublatticeVd_two_example : (![1, 0] : Fin 2 → ℤ) ∉ sublatticeVd 2 := by
  rw [mem_sublatticeVd_iff, sublatticePrime_two, sublatticeHash_two]; decide

end Papers.arxiv_2208_13115
