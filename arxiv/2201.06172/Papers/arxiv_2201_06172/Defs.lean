module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Zhang, H. D. Yan, "On the c-differential
   spectrum of power functions over finite fields", arXiv:2201.06172 (v1),
   https://arxiv.org/abs/2201.06172. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Multiset.Defs
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Core Definitions for c-Differential Uniformity and c-Differential Spectra

This module defines the $c$-differential distribution table entry ${}_c\delta_F(a, b)$,
the $c$-differential uniformity ${}_c\Delta_F$, the notions of perfect $c$-nonlinear
($\mathrm{P}c\mathrm{N}$) and almost perfect $c$-nonlinear ($\mathrm{AP}c\mathrm{N}$) functions,
the $c$-differential spectrum multiplicities ${}_c\omega_i$ and multiset $\mathbb{S}$, and the
quadratic character partition sets $S_{i,j}$ over finite fields.

## Main declarations

* `Papers.arxiv_2201_06172.cDiffEntry`: the $c$-DDT entry ${}_c\delta_F(a, b)$.
* `Papers.arxiv_2201_06172.cDiffUniformity`: the $c$-differential uniformity ${}_c\Delta_F$.
* `Papers.arxiv_2201_06172.IsPcN`, `Papers.arxiv_2201_06172.IsAPcN`: $\mathrm{P}c\mathrm{N}$
  and $\mathrm{AP}c\mathrm{N}$ predicates.
* `Papers.arxiv_2201_06172.cDiffSpectrumCount`, `Papers.arxiv_2201_06172.cDiffSpectrum`:
  the counts ${}_c\omega_i$ and multiset $\mathbb{S}$.
* `Papers.arxiv_2201_06172.cDiffEntry_pow_eq_one`,
  `Papers.arxiv_2201_06172.cDiffEntry_pow_zero_zero`: power-function scaling and $a = 0$ fibers.
* `Papers.arxiv_2201_06172.chiPairSet`: the sets $S_{i,j}$ partitioning
  $\mathbb{F}_q \setminus \{0, -1\}$.

## Source correspondence

* `arXiv:2201.06172v1`:
  * Section 1, Definition 1: `cDiffEntry`, `cDiffUniformity`, `IsPcN`, `IsAPcN`.
  * Section 1, Definition 2: `cDiffSpectrumCount`, `cDiffSpectrum`.
  * Section 1 power-function scaling identity: `cDiffEntry_pow_eq_one`.
  * Section 2 notation for $S_{i,j}$: `chiPairSet`, `mem_chiPairSet_cases`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2201_06172

section DifferentialDefs

variable {R : Type*} [AddCommGroup R] [Mul R]

/-- The $c$-Differential Distribution Table ($c$-DDT) entry
${}_c\delta_F(a, b) = \#\{x \in R : F(x + a) - c \cdot F(x) = b\}$. -/
noncomputable def cDiffEntry (F : R → R) (c a b : R) : ℕ :=
  Nat.card {x : R // F (x + a) - c * F x = b}

theorem cDiffEntry_def (F : R → R) (c a b : R) :
    cDiffEntry F c a b = Nat.card {x : R // F (x + a) - c * F x = b} := by rfl

/-- Over a finite domain, `cDiffEntry` equals the cardinality of the filtered `Finset.univ`. -/
theorem cDiffEntry_eq_card_filter [Fintype R] [DecidableEq R] (F : R → R) (c a b : R) :
    cDiffEntry F c a b = (Finset.univ.filter fun x : R ↦ F (x + a) - c * F x = b).card := by
  rw [cDiffEntry_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- `cDiffEntry F c a b` is at most `Nat.card R`. -/
theorem cDiffEntry_le_card [Finite R] (F : R → R) (c a b : R) :
    cDiffEntry F c a b ≤ Nat.card R := by
  classical
  let _ := Fintype.ofFinite R
  rw [cDiffEntry_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective _ Subtype.val_injective

/-- Equivalence bridge for `cDiffEntry` along a bijection on `R`. -/
theorem cDiffEntry_eq_card_equiv (F : R → R) (c a b : R) {α : Type*}
    (e : {x : R // F (x + a) - c * F x = b} ≃ α) :
    cDiffEntry F c a b = Nat.card α := by
  rw [cDiffEntry_def, Nat.card_congr e]

variable [One R]

/-- The $i$-th $c$-differential spectrum multiplicity
${}_c\omega_i = \#\{b \in R : {}_c\delta_F(1, b) = i\}$. -/
noncomputable def cDiffSpectrumCount (F : R → R) (c : R) (i : ℕ) : ℕ :=
  Nat.card {b : R // cDiffEntry F c 1 b = i}

theorem cDiffSpectrumCount_def (F : R → R) (c : R) (i : ℕ) :
    cDiffSpectrumCount F c i = Nat.card {b : R // cDiffEntry F c 1 b = i} := by rfl

/-- Over a finite domain, `cDiffSpectrumCount` equals the cardinality of the filtered
`Finset.univ`. -/
theorem cDiffSpectrumCount_eq_card_filter [Fintype R] (F : R → R) (c : R) (i : ℕ) :
    cDiffSpectrumCount F c i =
      let _ := Classical.propDecidable
      (Finset.univ.filter fun b : R ↦ cDiffEntry F c 1 b = i).card := by
  classical
  rw [cDiffSpectrumCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext b
  simp

/-- If `cDiffEntry F c 1 b ≠ i` for all `b`, then `cDiffSpectrumCount F c i = 0`. -/
theorem cDiffSpectrumCount_eq_zero_of_forall_ne (F : R → R) (c : R) (i : ℕ)
    (h : ∀ b : R, cDiffEntry F c 1 b ≠ i) : cDiffSpectrumCount F c i = 0 := by
  rw [cDiffSpectrumCount_def, Nat.card_eq_zero]
  exact Or.inl ⟨fun ⟨b, hb⟩ ↦ h b hb⟩

section Uniformity

variable [Finite R]

/-- The $c$-differential uniformity ${}_c\Delta_F$, defined as the maximum of ${}_c\delta_F(a, b)$
over $a, b \in R$ with $a \ne 0$ when $c = 1$. -/
noncomputable def cDiffUniformity (F : R → R) (c : R) : ℕ :=
  let _ := Classical.propDecidable
  let _ := Fintype.ofFinite R
  ((Finset.univ (α := R × R)).filter fun p ↦ c = 1 → p.1 ≠ 0).sup
    fun p ↦ cDiffEntry F c p.1 p.2

theorem cDiffUniformity_def (F : R → R) (c : R) :
    cDiffUniformity F c =
      let _ := Classical.propDecidable
      let _ := Fintype.ofFinite R
      ((Finset.univ (α := R × R)).filter fun p ↦ c = 1 → p.1 ≠ 0).sup
        fun p ↦ cDiffEntry F c p.1 p.2 := by
  rfl

/-- `cDiffUniformity` expressed as a `Finset.sup` for arbitrary `Fintype` and `DecidableEq`
instances. -/
theorem cDiffUniformity_eq_sup (F : R → R) (c : R) [DecidableEq R] :
    let _ := Fintype.ofFinite R
    cDiffUniformity F c =
      ((Finset.univ (α := R × R)).filter fun p ↦ c = 1 → p.1 ≠ 0).sup
        fun p ↦ cDiffEntry F c p.1 p.2 := by
  rw [cDiffUniformity_def]
  refine Finset.sup_congr ?_ (fun _ _ ↦ rfl)
  ext ⟨a, b⟩
  simp

/-- Every entry `${}_c\delta_F(a, b)` with `c = 1 → a ≠ 0` is at most `cDiffUniformity F c`. -/
theorem le_cDiffUniformity (F : R → R) (c a b : R) (ha : c = 1 → a ≠ 0) :
    cDiffEntry F c a b ≤ cDiffUniformity F c := by
  classical
  let _ := Fintype.ofFinite R
  rw [cDiffUniformity_eq_sup]
  exact Finset.le_sup (f := fun p : R × R ↦ cDiffEntry F c p.1 p.2)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), ha⟩)

/-- `cDiffUniformity F c ≤ k` iff every valid entry `${}_c\delta_F(a, b) ≤ k`. -/
theorem cDiffUniformity_le_iff (F : R → R) (c : R) (k : ℕ) :
    cDiffUniformity F c ≤ k ↔ ∀ a b : R, (c = 1 → a ≠ 0) → cDiffEntry F c a b ≤ k := by
  classical
  let _ := Fintype.ofFinite R
  rw [cDiffUniformity_eq_sup, Finset.sup_le_iff]
  exact ⟨fun h a b ha ↦ h (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩),
    fun h ⟨a, b⟩ hp ↦ h a b (Finset.mem_filter.mp hp).2⟩

/-- Over a nontrivial finite domain, some valid `(a, b)` attains `cDiffUniformity F c`. -/
theorem exists_cDiffEntry_eq_cDiffUniformity [Nontrivial R] (F : R → R) (c : R) :
    ∃ a b : R, (c = 1 → a ≠ 0) ∧ cDiffEntry F c a b = cDiffUniformity F c := by
  classical
  let _ := Fintype.ofFinite R
  obtain ⟨a₀, ha₀⟩ := exists_ne (0 : R)
  have hne : ((Finset.univ (α := R × R)).filter fun p ↦ c = 1 → p.1 ≠ 0).Nonempty :=
    ⟨(a₀, 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ ha₀⟩⟩
  obtain ⟨⟨a, b⟩, hp, hsup⟩ :=
    Finset.exists_mem_eq_sup _ hne fun p : R × R ↦ cDiffEntry F c p.1 p.2
  rw [← cDiffUniformity_eq_sup] at hsup
  exact ⟨a, b, (Finset.mem_filter.mp hp).2, hsup.symm⟩

/-- `cDiffUniformity F c = k` iff all valid entries are `≤ k` and some valid entry equals `k`. -/
theorem cDiffUniformity_eq_iff [Nontrivial R] (F : R → R) (c : R) (k : ℕ) :
    cDiffUniformity F c = k ↔
      (∀ a b : R, (c = 1 → a ≠ 0) → cDiffEntry F c a b ≤ k) ∧
        (∃ a b : R, (c = 1 → a ≠ 0) ∧ cDiffEntry F c a b = k) := by
  constructor
  · rintro rfl
    exact ⟨(cDiffUniformity_le_iff F c _).mp le_rfl, exists_cDiffEntry_eq_cDiffUniformity F c⟩
  · rintro ⟨hle, a, b, ha, hEq⟩
    exact le_antisymm ((cDiffUniformity_le_iff F c k).mpr hle)
      (hEq ▸ le_cDiffUniformity F c a b ha)

/-- A function $F$ is perfect $c$-nonlinear ($\mathrm{P}c\mathrm{N}$) if ${}_c\Delta_F = 1$. -/
def IsPcN (F : R → R) (c : R) : Prop :=
  cDiffUniformity F c = 1

theorem isPcN_def (F : R → R) (c : R) : IsPcN F c = (cDiffUniformity F c = 1) := by rfl

@[simp, grind =]
theorem isPcN_iff (F : R → R) (c : R) : IsPcN F c ↔ cDiffUniformity F c = 1 := by
  rw [isPcN_def]

/-- A function $F$ is almost perfect $c$-nonlinear ($\mathrm{AP}c\mathrm{N}$) if
${}_c\Delta_F = 2$. -/
def IsAPcN (F : R → R) (c : R) : Prop :=
  cDiffUniformity F c = 2

theorem isAPcN_def (F : R → R) (c : R) : IsAPcN F c = (cDiffUniformity F c = 2) := by rfl

@[simp, grind =]
theorem isAPcN_iff (F : R → R) (c : R) : IsAPcN F c ↔ cDiffUniformity F c = 2 := by
  rw [isAPcN_def]

/-- If `cDiffUniformity F c < i` and `(1 : R) ≠ 0`, then `cDiffSpectrumCount F c i = 0`. -/
theorem cDiffSpectrumCount_eq_zero_of_lt_cDiffUniformity (F : R → R)
    (c : R) {i : ℕ} (hi : cDiffUniformity F c < i) (h1 : (1 : R) ≠ 0) :
    cDiffSpectrumCount F c i = 0 := by
  refine cDiffSpectrumCount_eq_zero_of_forall_ne F c i fun b hb ↦ ?_
  have hle := le_cDiffUniformity F c 1 b (fun _ ↦ h1)
  omega

/-- The $c$-differential spectrum multiset
$\mathbb{S} = \{ {}_c\omega_i : 0 \le i \le {}_c\Delta_F \text{ and } {}_c\omega_i > 0 \}$. -/
noncomputable def cDiffSpectrum (F : R → R) (c : R) : Multiset ℕ :=
  let _ := Classical.propDecidable
  ((Finset.Icc 0 (cDiffUniformity F c)).filter
    fun i ↦ 0 < cDiffSpectrumCount F c i).val.map (cDiffSpectrumCount F c)

theorem cDiffSpectrum_def (F : R → R) (c : R) :
    cDiffSpectrum F c =
      let _ := Classical.propDecidable
      ((Finset.Icc 0 (cDiffUniformity F c)).filter
        fun i ↦ 0 < cDiffSpectrumCount F c i).val.map (cDiffSpectrumCount F c) := by
  rfl

/-- Characterization of `cDiffSpectrum F c` when a finset `s` captures exactly the indices
`0 ≤ i ≤ cDiffUniformity F c` with positive multiplicity `cDiffSpectrumCount F c i > 0`. -/
theorem cDiffSpectrum_eq_map_of_finset (F : R → R) (c : R) (s : Finset ℕ)
    (hle : ∀ i ∈ s, i ≤ cDiffUniformity F c)
    (hpos : ∀ i ∈ s, 0 < cDiffSpectrumCount F c i)
    (hzero : ∀ i, i ≤ cDiffUniformity F c → i ∉ s → cDiffSpectrumCount F c i = 0) :
    cDiffSpectrum F c = s.val.map (cDiffSpectrumCount F c) := by
  rw [cDiffSpectrum_def]
  refine congrArg (Multiset.map (cDiffSpectrumCount F c)) (congrArg Finset.val ?_)
  ext i
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.zero_le, true_and]
  constructor
  · rintro ⟨hi_le, hi_pos⟩
    by_contra hi_not
    have := hzero i hi_le hi_not
    omega
  · intro hi
    exact ⟨hle i hi, hpos i hi⟩

/-- Characterization of `cDiffSpectrum` directly from an explicit list of strictly positive
counts at pairwise distinct indices `≤ cDiffUniformity F c`. -/
theorem cDiffSpectrum_eq_of_counts (F : R → R) (c : R) (s : Finset ℕ)
    (hle : ∀ i ∈ s, i ≤ cDiffUniformity F c)
    (hpos : ∀ i ∈ s, 0 < cDiffSpectrumCount F c i)
    (hzero : ∀ i, i ∉ s → cDiffSpectrumCount F c i = 0) :
    cDiffSpectrum F c = s.val.map (cDiffSpectrumCount F c) :=
  cDiffSpectrum_eq_map_of_finset F c s hle hpos (fun i _ hi ↦ hzero i hi)

end Uniformity

end DifferentialDefs

section PowerFunction

variable {K : Type*} [Field K] [Finite K]

omit [Finite K] in
/-- For a power function $F(x) = x^d$ over a field $K$ and any $a \ne 0$,
${}_c\delta_F(a, b) = {}_c\delta_F(1, b / a^d)$. -/
theorem cDiffEntry_pow_eq_one (d : ℕ) (c : K) {a : K} (ha : a ≠ 0) (b : K) :
    cDiffEntry (fun x : K ↦ x ^ d) c a b =
      cDiffEntry (fun x : K ↦ x ^ d) c 1 (b / a ^ d) := by
  have had : a ^ d ≠ 0 := pow_ne_zero d ha
  refine cDiffEntry_eq_card_equiv (fun x : K ↦ x ^ d) c a b ?_
  refine
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x / a, ?_⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨a * y, ?_⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (mul_div_cancel₀ x ha)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (mul_div_cancel_left₀ y ha) }
  · dsimp only
    rw [div_add_one ha, div_pow, div_pow, ← mul_div_assoc, ← sub_div, hx]
  · change (a * y + a) ^ d - c * (a * y) ^ d = b
    have hfactor : (a * y + a) ^ d - c * (a * y) ^ d =
        a ^ d * ((y + 1) ^ d - c * y ^ d) := by
      have ha1 : a * y + a = a * (y + 1) := by ring
      rw [ha1, mul_pow, mul_pow]
      ring
    have hy' : (y + 1) ^ d - c * y ^ d = b / a ^ d := hy
    rw [hfactor, hy', mul_div_cancel₀ b had]

omit [Finite K] in
/-- For a power function $F(x) = x^d$ with $0 < d$ and $c \ne 1$, the $a = 0$ entry
${}_c\delta_F(0, 0)$ equals `1`. -/
theorem cDiffEntry_pow_zero_zero {d : ℕ} (hd : 0 < d) {c : K} (hc : c ≠ 1) :
    cDiffEntry (fun x : K ↦ x ^ d) c 0 0 = 1 := by
  have h1c : (1 : K) - c ≠ 0 := sub_ne_zero.mpr hc.symm
  rw [cDiffEntry_def]
  have e : {x : K // (x + 0) ^ d - c * x ^ d = 0} ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨0, by simp [hd.ne']⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        apply Subtype.ext
        rw [add_zero] at hx
        have hmul : (1 - c) * x ^ d = 0 := by linear_combination hx
        rcases mul_eq_zero.mp hmul with h0 | hx0
        · exact absurd h0 h1c
        · exact ((pow_eq_zero_iff hd.ne').mp hx0).symm
      right_inv := fun () ↦ rfl }
  rw [Nat.card_congr e, Nat.card_unique]

omit [Finite K] in
/-- For a power function $F(x) = x^d$ with $c \ne 1$, `cDiffEntry` at $a = 0$ and $b \ne 0$
equals the number of solutions in $K$ to $(1 - c) x^d = b$. -/
theorem cDiffEntry_pow_zero_eq_card (d : ℕ) (c b : K) :
    cDiffEntry (fun x : K ↦ x ^ d) c 0 b =
      Nat.card {x : K // (1 - c) * x ^ d = b} := by
  rw [cDiffEntry_def]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
  rw [add_zero]
  constructor <;> intro h <;> linear_combination h

omit [Finite K] in
/-- When `c ≠ 1` and `x ↦ x ^ d` is bijective on `K` (e.g. `Nat.Coprime d (Nat.card K - 1)`
with `0 < d`), `${}_c\delta_F(0, b) = 1` for every `b : K`. -/
theorem cDiffEntry_pow_zero_eq_one_of_bijective {d : ℕ}
    (hbij : Function.Bijective (· ^ d : K → K)) {c : K} (hc : c ≠ 1) (b : K) :
    cDiffEntry (fun x : K ↦ x ^ d) c 0 b = 1 := by
  have h1c : (1 : K) - c ≠ 0 := sub_ne_zero.mpr hc.symm
  rw [cDiffEntry_pow_zero_eq_card]
  have e : {x : K // (1 - c) * x ^ d = b} ≃ {x : K // x ^ d = b / (1 - c)} :=
    Equiv.subtypeEquivRight fun x ↦ by
      rw [eq_div_iff h1c, mul_comm]
  rw [Nat.card_congr e]
  obtain ⟨x₀, hx₀⟩ := hbij.surjective (b / (1 - c))
  have eu : {x : K // x ^ d = b / (1 - c)} ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨x₀, hx₀⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (hbij.injective (hx₀.trans hx.symm))
      right_inv := fun () ↦ rfl }
  rw [Nat.card_congr eu, Nat.card_unique]

/-- For a power function $F(x) = x^d$ over $K$ with `0 < d`, if $c \ne 1$ and every $a = 0$
entry satisfies ${}_c\delta_F(0, b) \le k$, then ${}_c\Delta_F$ is determined by $a = 1$ entries. -/
theorem cDiffUniformity_pow_eq_of_zero_le (d : ℕ) (c : K) (k : ℕ)
    (hzero : ∀ b : K, cDiffEntry (fun x : K ↦ x ^ d) c 0 b ≤ k)
    (hone_le : ∀ b : K, cDiffEntry (fun x : K ↦ x ^ d) c 1 b ≤ k)
    (hone_ex : ∃ b : K, cDiffEntry (fun x : K ↦ x ^ d) c 1 b = k) :
    cDiffUniformity (fun x : K ↦ x ^ d) c = k := by
  rw [cDiffUniformity_eq_iff]
  refine ⟨fun a b _ ↦ ?_, ?_⟩
  · rcases eq_or_ne a 0 with rfl | ha
    · exact hzero b
    · rw [cDiffEntry_pow_eq_one d c ha b]
      exact hone_le (b / a ^ d)
  · obtain ⟨b, hb⟩ := hone_ex
    exact ⟨1, b, fun _ ↦ one_ne_zero, hb⟩

/-- Over a finite field, `cDiffSpectrumCount` for $F(x) = x^d$ has sum `Nat.card K` over any
upper bound `k` exceeding all `cDiffEntry F c 1 b`. -/
theorem sum_cDiffSpectrumCount_eq_card_of_le (F : K → K) (c : K) (k : ℕ)
    (hle : ∀ b : K, cDiffEntry F c 1 b ≤ k) :
    ∑ i ∈ Finset.Icc 0 k, cDiffSpectrumCount F c i = Nat.card K := by
  classical
  let _ := Fintype.ofFinite K
  simp_rw [cDiffSpectrumCount_eq_card_filter]
  rw [← Finset.card_biUnion]
  · rw [Nat.card_eq_fintype_card, ← Finset.card_univ (α := K)]
    congr 1
    ext b
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Nat.zero_le, true_and, Finset.mem_filter,
      Finset.mem_univ, iff_true]
    exact ⟨cDiffEntry F c 1 b, hle b, rfl⟩
  · intro i _ j _ hij
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro b hbi hbj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbi hbj
    exact hij (hbi.symm.trans hbj)

end PowerFunction

section QuadraticPartition

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- The quadratic-character pair set
$S_{i,j} = \{x \in F \setminus \{0, -1\} : \chi(x) = i \land \chi(x + 1) = j\}$. -/
def chiPairSet (i j : ℤ) : Finset F :=
  Finset.univ.filter fun x : F ↦
    x ≠ 0 ∧ x ≠ -1 ∧ quadraticChar F x = i ∧ quadraticChar F (x + 1) = j

theorem mem_chiPairSet {i j : ℤ} {x : F} :
    x ∈ chiPairSet F i j ↔
      x ≠ 0 ∧ x ≠ -1 ∧ quadraticChar F x = i ∧ quadraticChar F (x + 1) = j := by
  dsimp only [chiPairSet]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every $x \in F \setminus \{0, -1\}$ belongs to one of the four sets
$S_{1,1}, S_{-1,-1}, S_{1,-1}, S_{-1,1}$. -/
theorem mem_chiPairSet_cases {x : F} (hx0 : x ≠ 0) (hx1 : x ≠ -1) :
    x ∈ chiPairSet F 1 1 ∨ x ∈ chiPairSet F (-1) (-1) ∨
      x ∈ chiPairSet F 1 (-1) ∨ x ∈ chiPairSet F (-1) 1 := by
  have hx1' : x + 1 ≠ 0 := fun h ↦ hx1 (eq_neg_of_add_eq_zero_left h)
  rcases quadraticChar_dichotomy (F := F) hx0 with h1 | h1 <;>
    rcases quadraticChar_dichotomy (F := F) hx1' with h2 | h2
  · exact Or.inl ((mem_chiPairSet F).mpr ⟨hx0, hx1, h1, h2⟩)
  · exact Or.inr (Or.inr (Or.inl ((mem_chiPairSet F).mpr ⟨hx0, hx1, h1, h2⟩)))
  · exact Or.inr (Or.inr (Or.inr ((mem_chiPairSet F).mpr ⟨hx0, hx1, h1, h2⟩)))
  · exact Or.inr (Or.inl ((mem_chiPairSet F).mpr ⟨hx0, hx1, h1, h2⟩))

end QuadraticPartition

end Papers.arxiv_2201_06172

end
