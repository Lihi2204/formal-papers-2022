module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fumio Hazama, "Construction of smooth rhythms
through a monotone invariant measure", arXiv:2209.02868 (v1), https://arxiv.org/abs/2209.02868v1.
Original paper copyright (c) 2022 Fumio Hazama, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md.
-/

public import Papers.arxiv_2209_02868.Defs
public import PaperLib.Dynamics.PeriodicPts.PermOrbit

import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Rhythms, Difference Spaces, Translations, and Orbit Quotients

This module formalizes Section 1.1 of Fumio Hazama, *Construction of smooth rhythms through a
monotone invariant measure* (`arXiv:2209.02868v1`), building on the shared definitions in
`Papers.arxiv_2209_02868.Defs`.

It provides modular arithmetic, floor/ceiling, and integer-shift helpers, finiteness and
decidability instances for `Rhythm` ($\mathbf{R}_N^n$) and `RhythmDiff` ($\mathbf{D}_N^n$), the
difference maps $d$ (`rhythmDiff`) and $\Delta$ (`markedDiff`), the translation permutations
$tr$ (`rhythmTranslate`) and $mtr$ (`markedTranslate`), and the orbit quotient equivalences
$\mathbf{R}_N^n / {\sim_{tr}} \simeq \mathbf{D}_N^n$ (`rhythmQuotientEquivDiff`) and
$m\mathbf{R}_N^n / {\sim_{mtr}} \simeq m\mathbf{D}_N^n$ (`markedQuotientEquivDiff`).

## Source correspondence

- §1.1 (lines 85–130): `Rhythm.mkOfPosDiff`, `Rhythm.le_beats`, `Rhythm.sub_prev_pos`,
  `RhythmDiff.le_beats`, `RhythmDiff.adjacent_sum_lt`, `RhythmDiff.val_add_adjacent`,
  `rhythmDiff`, `markedDiff`, `rhythmTranslate`, `markedTranslate`, `rhythmOfDiff`,
  `rhythmQuotientEquivDiff`, `markedQuotientEquivDiff`.
-/

public section

namespace Papers.arxiv_2209_02868

section ModularHelpers

/-- Integer coercion of modular subtraction on `Fin m` equals integer remainder modulo $m$. -/
lemma coe_fin_sub_eq_emod {m : ℕ} (a b : Fin m) :
    ((a - b).val : ℤ) = ((a.val : ℤ) - (b.val : ℤ)) % (m : ℤ) := by
  have hb : b.val ≤ m := Nat.le_of_lt b.isLt
  rw [Fin.sub_def]
  push_cast [hb]
  have hrew : (m : ℤ) - (b.val : ℤ) + (a.val : ℤ) =
      ((a.val : ℤ) - (b.val : ℤ)) + 1 * (m : ℤ) := by ring
  rw [hrew, Int.add_mul_emod_self_right]

@[simp, grind =]
lemma modRem_add_coe {m : ℕ} [NeZero m] (a b : Fin m) :
    modRem m ((a.val : ℤ) + (b.val : ℤ)) = a + b := by
  apply Fin.ext
  rw [← Nat.cast_inj (R := ℤ), val_modRem,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Nat.cast_ne_zero.mpr (NeZero.ne m))), Fin.val_add]
  push_cast; rfl

@[simp, grind =]
lemma modRem_sub_coe {m : ℕ} [NeZero m] (a b : Fin m) :
    modRem m ((a.val : ℤ) - (b.val : ℤ)) = a - b := by
  apply Fin.ext
  rw [← Nat.cast_inj (R := ℤ), val_modRem,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Nat.cast_ne_zero.mpr (NeZero.ne m))),
    coe_fin_sub_eq_emod]

@[simp, grind =]
lemma addInt_neg_coe {m : ℕ} (a b : Fin m) : addInt a (-(b.val : ℤ)) = a - b := by
  apply Fin.ext
  rw [← Nat.cast_inj (R := ℤ), val_addInt_coe, coe_fin_sub_eq_emod, sub_eq_add_neg]

/-- Modular subtraction on `Fin m` is invariant under simultaneous shift by $z \in \mathbb{Z}$. -/
lemma addInt_sub_addInt {m : ℕ} (a b : Fin m) (z : ℤ) : addInt a z - addInt b z = a - b := by
  apply Fin.ext
  rw [← Nat.cast_inj (R := ℤ), coe_fin_sub_eq_emod, coe_fin_sub_eq_emod,
    val_addInt_coe, val_addInt_coe, Int.sub_emod, Int.emod_emod, Int.emod_emod, ← Int.sub_emod]
  congr 1; ring

@[simp, grind =]
lemma addInt_one_sub_addInt_one {m : ℕ} (a b : Fin m) : addInt a 1 - addInt b 1 = a - b :=
  addInt_sub_addInt a b 1

private lemma fin_sub_self_val {m : ℕ} (a : Fin m) : (a - a).val = 0 := by
  rw [← Nat.cast_inj (R := ℤ), coe_fin_sub_eq_emod, sub_self, Int.zero_emod]; rfl

/-- The left endpoint $a$ belongs to the cyclic closed interval $[a, b]_m$. -/
lemma left_mem_cyclicIcc {m : ℕ} (a b : Fin m) : a ∈ cyclicIcc a b := by
  rw [mem_cyclicIcc, fin_sub_self_val]; exact Nat.zero_le _

/-- The right endpoint $b$ belongs to the cyclic closed interval $[a, b]_m$. -/
lemma right_mem_cyclicIcc {m : ℕ} (a b : Fin m) : b ∈ cyclicIcc a b := by
  rw [mem_cyclicIcc]

/-- Floor of a rational half-integer $z / 2$ equals Euclidean integer division `z / 2`. -/
lemma rat_floor_intCast_div_two (z : ℤ) : ⌊(z : ℚ) / 2⌋ = z / 2 := by
  rw [Int.floor_eq_iff]
  have h1 : (2 : ℚ) * ((z / 2 : ℤ) : ℚ) ≤ (z : ℚ) := by
    exact_mod_cast (by omega : 2 * (z / 2) ≤ z)
  have h2 : (z : ℚ) < (2 : ℚ) * (((z / 2 : ℤ) : ℚ) + 1) := by
    exact_mod_cast (by omega : z < 2 * (z / 2 + 1))
  constructor <;> linarith

/-- Ceiling of a rational half-integer $z / 2$ equals Euclidean integer division `(z + 1) / 2`. -/
lemma rat_ceil_intCast_div_two (z : ℤ) : ⌈(z : ℚ) / 2⌉ = (z + 1) / 2 := by
  rw [Int.ceil_eq_iff]
  have h1 : (2 : ℚ) * ((((z + 1) / 2 : ℤ) : ℚ) - 1) < (z : ℚ) := by
    exact_mod_cast (by omega : 2 * ((z + 1) / 2 - 1) < z)
  have h2 : (z : ℚ) ≤ (2 : ℚ) * (((z + 1) / 2 : ℤ) : ℚ) := by
    exact_mod_cast (by omega : z ≤ 2 * ((z + 1) / 2))
  constructor <;> linarith

/-- Floor and ceiling of $z / 2$ sum to $z$ for every integer $z$. -/
lemma floor_add_ceil_intCast_div_two (z : ℤ) : ⌊(z : ℚ) / 2⌋ + ⌈(z : ℚ) / 2⌉ = z := by
  rw [rat_floor_intCast_div_two, rat_ceil_intCast_div_two]; omega

/-- Floor and ceiling of $m / 2$ sum to $m$ for every natural number $m$. -/
lemma floor_add_ceil_natCast_div_two (m : ℕ) : ⌊(m : ℚ) / 2⌋ + ⌈(m : ℚ) / 2⌉ = (m : ℤ) := by
  rw [← Int.cast_natCast, floor_add_ceil_intCast_div_two]

private lemma int_eq_of_emod_eq_of_bounds {m x y : ℤ} (hx0 : 0 ≤ x) (hx : x < m)
    (hy0 : 0 ≤ y) (hy : y < m) (h : x % m = y % m) : x = y := by
  rw [Int.emod_eq_of_lt hx0 hx, Int.emod_eq_of_lt hy0 hy] at h; exact h

/-- Shifting an index in `Fin n` by a positive natural number $m < n$ does not fix it. -/
lemma addInt_pos_ne_self {n : ℕ} (m : ℕ) (hm0 : 0 < m) (hmn : m < n) (k : Fin n) :
    addInt k (m : ℤ) ≠ k := by
  intro h
  have hval : ((k.val : ℤ) + (m : ℤ)) % (n : ℤ) = (k.val : ℤ) % (n : ℤ) := by
    rw [← val_addInt_coe, h, Int.emod_eq_of_lt (Nat.cast_nonneg k.val) (Nat.cast_lt.mpr k.isLt)]
  have hsub := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hval
  have hrew : ((k.val : ℤ) + (m : ℤ)) - (k.val : ℤ) = (m : ℤ) := by ring
  rw [hrew, Int.emod_eq_of_lt (by omega) (by omega)] at hsub
  omega

/-- Shifting an index in `Fin n` ($n \ge 2$) forward by $1$ does not fix it. -/
lemma addInt_one_ne_self {n : ℕ} (hn : 2 ≤ n) (k : Fin n) : addInt k 1 ≠ k := by
  simpa using addInt_pos_ne_self 1 (by omega) (by omega) k

/-- Shifting an index in `Fin n` ($n \ge 2$) backward by $1$ does not fix it. -/
lemma addInt_neg_one_ne_self {n : ℕ} (hn : 2 ≤ n) (k : Fin n) : addInt k (-1) ≠ k := by
  intro h
  have h1 := congrArg (fun x ↦ addInt x 1) h
  rw [addInt_add, neg_add_cancel, addInt_zero] at h1
  exact addInt_one_ne_self hn k h1.symm

/-- Shifting forward by $1$ then backward by $1$ is the identity on `Fin n`. -/
lemma addInt_succ_prev {n : ℕ} (k : Fin n) : addInt (addInt k 1) (-1) = k := by
  rw [addInt_add, add_neg_cancel, addInt_zero]

/-- Shifting backward by $1$ then forward by $1$ is the identity on `Fin n`. -/
lemma addInt_prev_succ {n : ℕ} (k : Fin n) : addInt (addInt k (-1)) 1 = k := by
  rw [addInt_add, neg_add_cancel, addInt_zero]

/-- Shifting an index in `Fin n` by any integer multiple of $n$ fixes it. -/
lemma addInt_mul_natCast_self {n : ℕ} (k : Fin n) (c : ℤ) : addInt k (c * (n : ℤ)) = k := by
  apply Fin.ext
  rw [← Nat.cast_inj (R := ℤ), val_addInt_coe, Int.add_mul_emod_self_right]
  exact Int.emod_eq_of_lt (Nat.cast_nonneg k.val) (Nat.cast_lt.mpr k.isLt)

/-- Shifting an index in `Fin n` by $n$ fixes it. -/
lemma addInt_natCast_self {n : ℕ} (k : Fin n) : addInt k (n : ℤ) = k := by
  simpa using addInt_mul_natCast_self k 1

/-- Natural-number shifts strictly smaller than $n$ act injectively on any fixed base point in
`Fin n`. -/
lemma addInt_natCast_inj_of_lt {n : ℕ} (k : Fin n) {a b : ℕ} (ha : a < n) (hb : b < n)
    (h : addInt k (a : ℤ) = addInt k (b : ℤ)) : a = b := by
  have hval := congrArg (fun x : Fin n ↦ (x.val : ℤ)) h
  simp only [val_addInt_coe] at hval
  have hsub0 := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hval
  have hrew : ((k.val : ℤ) + (a : ℤ)) - ((k.val : ℤ) + (b : ℤ)) = (a : ℤ) - (b : ℤ) := by ring
  rw [hrew] at hsub0
  exact_mod_cast int_eq_of_emod_eq_of_bounds (by omega) (by omega) (by omega) (by omega)
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hsub0)

end ModularHelpers

section Rhythms

/-- Decidable equality on `Rhythm N n` induced by `onset` extensionality. -/
instance instDecidableEqRhythm (N n : ℕ) : DecidableEq (Rhythm N n) :=
  fun a b ↦ decidable_of_iff (a.onset = b.onset) Rhythm.ext_iff.symm

/-- Computable `Fintype` instance on `Rhythm N n` as a decidable subtype of `Fin n → Fin N`. -/
instance instFintypeRhythm (N n : ℕ) : Fintype (Rhythm N n) :=
  Fintype.ofEquiv
    { f : Fin n → Fin N // Function.Injective f ∧
        (∑ k : Fin n, ((f k - f (addInt k (-1))).val : ℤ)) = (N : ℤ) }
    { toFun := fun ⟨f, h⟩ ↦ ⟨f, h.1, h.2⟩
      invFun := fun a ↦ ⟨a.onset, a.injective, a.sum_sub_eq⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- Finiteness of `Rhythm N n`. -/
instance instFiniteRhythm (N n : ℕ) : Finite (Rhythm N n) := Finite.of_fintype (Rhythm N n)

private lemma fin_sub_val_eq_zero_iff {m : ℕ} {x y : Fin m} : (x - y).val = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ fin_sub_self_val y⟩
  have h0 : ((x - y).val : ℤ) = 0 := by exact_mod_cast h
  rw [coe_fin_sub_eq_emod] at h0
  apply Fin.ext
  exact_mod_cast int_eq_of_emod_eq_of_bounds (Nat.cast_nonneg _) (Nat.cast_lt.mpr x.isLt)
    (Nat.cast_nonneg _) (Nat.cast_lt.mpr y.isLt) (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h0)

private lemma fin_sub_val_pos_iff {m : ℕ} {x y : Fin m} : 0 < (x - y).val ↔ x ≠ y := by
  rw [Nat.pos_iff_ne_zero, not_iff_not, fin_sub_val_eq_zero_iff]

private lemma sum_range_cyclic_diff_emod {N n : ℕ} (f : Fin n → Fin N) (i : Fin n) :
    ∀ t : ℕ,
      (∑ r ∈ Finset.range t,
        ((f (addInt i ((r : ℤ) + 1)) - f (addInt (addInt i ((r : ℤ) + 1)) (-1))).val : ℤ)) %
          (N : ℤ) = (((f (addInt i (t : ℤ))).val : ℤ) - ((f i).val : ℤ)) % (N : ℤ)
  | 0 => by simp [addInt_zero]
  | t + 1 => by
      rw [Finset.sum_range_succ, Int.add_emod, sum_range_cyclic_diff_emod f i t,
        coe_fin_sub_eq_emod, Int.emod_emod, addInt_add, add_neg_cancel_right, ← Int.add_emod]
      have ht : ((t + 1 : ℕ) : ℤ) = (t : ℤ) + 1 := by push_cast; ring
      rw [ht]; congr 1; ring

/-- Any tuple $f : \mathrm{Fin}\; n \to \mathrm{Fin}\; N$ with strictly positive cyclic differences
summing to $N$ is injective. -/
lemma Rhythm.injective_of_pos_diff {N n : ℕ} (f : Fin n → Fin N)
    (hpos : ∀ k : Fin n, 0 < (f k - f (addInt k (-1))).val)
    (hsum : (∑ k : Fin n, ((f k - f (addInt k (-1))).val : ℤ)) = (N : ℤ)) :
    Function.Injective f := by
  intro i j hij
  by_contra hne
  have hm_pos : 0 < (j - i).val := fin_sub_val_pos_iff.mpr (Ne.symm hne)
  have hm_lt : (j - i).val < n := (j - i).isLt
  set m := (j - i).val
  let d : Fin n → ℤ := fun k ↦ ((f k - f (addInt k (-1))).val : ℤ)
  let g : ℕ → Fin n := fun r ↦ addInt i ((r : ℤ) + 1)
  have hg_inj : Set.InjOn g (Finset.range m) := by
    intro r₁ hr₁ r₂ hr₂ hgr
    simp only [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
    have hgr' : addInt (addInt i 1) (r₁ : ℤ) = addInt (addInt i 1) (r₂ : ℤ) := by
      simpa only [g, addInt_add, add_comm (1 : ℤ)] using hgr
    exact addInt_natCast_inj_of_lt (addInt i 1) (lt_trans hr₁ hm_lt) (lt_trans hr₂ hm_lt) hgr'
  set S : Finset (Fin n) := (Finset.range m).image g
  have hS_sum : (∑ k ∈ S, d k) = ∑ r ∈ Finset.range m, d (g r) := Finset.sum_image hg_inj
  have hS_pos : 0 < ∑ k ∈ S, d k := by
    rw [hS_sum]
    exact lt_of_lt_of_le (Nat.cast_pos.mpr (hpos (g 0)))
      (Finset.single_le_sum (f := fun r ↦ d (g r)) (fun r _ ↦ Nat.cast_nonneg _)
        (Finset.mem_range.mpr hm_pos))
  have hS_card : S.card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_image_of_injOn hg_inj, Finset.card_range, Finset.card_univ, Fintype.card_fin]
    exact hm_lt
  obtain ⟨k₀, -, hk₀_not_mem⟩ := Finset.exists_mem_notMem_of_card_lt_card hS_card
  have hS_lt_N : (∑ k ∈ S, d k) < (N : ℤ) := by
    rw [← hsum]
    exact Finset.sum_lt_sum_of_subset (Finset.subset_univ S) (Finset.mem_univ k₀) hk₀_not_mem
      (Nat.cast_pos.mpr (hpos k₀)) (fun k _ _ ↦ Nat.cast_nonneg _)
  have h_add_m : addInt i (m : ℤ) = j := by
    have : NeZero n := ⟨i.pos.ne'⟩
    rw [addInt_coe, add_sub_cancel]
  have h_emod : (∑ k ∈ S, d k) % (N : ℤ) = 0 := by
    rw [hS_sum]; simpa [d, g, h_add_m, hij] using sum_range_cyclic_diff_emod f i m
  have h_eq := Int.emod_eq_of_lt (le_of_lt hS_pos) hS_lt_N
  omega

/-- Constructs a `Rhythm N n` from any onset tuple $f : \mathrm{Fin}\; n \to \mathrm{Fin}\; N$
whose cyclic differences are strictly positive and sum to $N$. -/
@[expose]
def Rhythm.mkOfPosDiff {N n : ℕ} (f : Fin n → Fin N)
    (hpos : ∀ k : Fin n, 0 < (f k - f (addInt k (-1))).val)
    (hsum : (∑ k : Fin n, ((f k - f (addInt k (-1))).val : ℤ)) = (N : ℤ)) : Rhythm N n where
  onset := f
  injective := Rhythm.injective_of_pos_diff f hpos hsum
  sum_sub_eq := hsum

@[simp, grind =]
lemma Rhythm.mkOfPosDiff_onset {N n : ℕ} (f : Fin n → Fin N)
    (hpos : ∀ k : Fin n, 0 < (f k - f (addInt k (-1))).val)
    (hsum : (∑ k : Fin n, ((f k - f (addInt k (-1))).val : ℤ)) = (N : ℤ)) :
    (Rhythm.mkOfPosDiff f hpos hsum).onset = f := rfl

/-- Every rhythm of length $N$ with $n$ onsets satisfies $n \le N$. -/
lemma Rhythm.le_beats {N n : ℕ} (a : Rhythm N n) : n ≤ N := by
  simpa using Fintype.card_le_of_injective a.onset a.injective

/-- Every cyclic adjacent difference $(a_k -_N a_{k-_n 1})$ of a rhythm is strictly positive. -/
lemma Rhythm.sub_prev_pos {N n : ℕ} (a : Rhythm N n) (k : Fin n) :
    0 < (a.onset k - a.onset (addInt k (-1))).val := by
  rw [fin_sub_val_pos_iff]
  intro heq
  have hk_eq : addInt k (-1) = k := (a.injective heq).symm
  have hn1 : n = 1 := by
    have hk_pos : 0 < n := k.pos
    by_contra hn_ne; exact addInt_neg_one_ne_self (by omega) k hk_eq
  subst hn1
  have hN_pos : 0 < N := (a.onset k).pos
  have hsum := a.sum_sub_eq
  have hzero : (∑ j : Fin 1, ((a.onset j - a.onset (addInt j (-1))).val : ℤ)) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Subsingleton.elim j k, Subsingleton.elim (addInt k (-1)) k, fin_sub_self_val]; rfl
  omega

end Rhythms

section DifferencesAndTranslations

/-- Decidable equality on `RhythmDiff N n` induced by `entry` extensionality. -/
instance instDecidableEqRhythmDiff (N n : ℕ) : DecidableEq (RhythmDiff N n) :=
  fun d₁ d₂ ↦ decidable_of_iff (d₁.entry = d₂.entry) RhythmDiff.ext_iff.symm

/-- Computable `Fintype` instance on `RhythmDiff N n` as a decidable subtype of
`Fin n → Fin N`. -/
instance instFintypeRhythmDiff (N n : ℕ) : Fintype (RhythmDiff N n) :=
  Fintype.ofEquiv
    { f : Fin n → Fin N //
        (∀ k : Fin n, 0 < (f k).val) ∧ (∑ k : Fin n, ((f k).val : ℤ)) = (N : ℤ) }
    { toFun := fun ⟨f, h⟩ ↦ ⟨f, h.1, h.2⟩
      invFun := fun d ↦ ⟨d.entry, d.entry_pos, d.sum_entry_eq⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- Finiteness of `RhythmDiff N n`. -/
instance instFiniteRhythmDiff (N n : ℕ) : Finite (RhythmDiff N n) :=
  Finite.of_fintype (RhythmDiff N n)

/-- Every element of `RhythmDiff N n` satisfies $n \le N$. -/
lemma RhythmDiff.le_beats {N n : ℕ} (d : RhythmDiff N n) : n ≤ N := by
  have h1 : ∀ k : Fin n, (1 : ℤ) ≤ ((d.entry k).val : ℤ) := fun k ↦ by
    have hk := d.entry_pos k; omega
  have hsum : (n : ℤ) ≤ (N : ℤ) := calc
    (n : ℤ) = ∑ _k : Fin n, (1 : ℤ) := by simp
    _ ≤ ∑ k : Fin n, ((d.entry k).val : ℤ) := Finset.sum_le_sum (fun k _ ↦ h1 k)
    _ = (N : ℤ) := d.sum_entry_eq
  omega

/-- When $3 \le n$, the sum of any two cyclically adjacent entries of $d \in \mathbf{D}_N^n$ is
strictly smaller than $N$. -/
lemma RhythmDiff.adjacent_sum_lt {N n : ℕ} (hn : 3 ≤ n) (d : RhythmDiff N n) (k : Fin n) :
    (d.entry k).val + (d.entry (addInt k 1)).val < N := by
  have hk1 : k ≠ addInt k 1 := (addInt_one_ne_self (by omega) k).symm
  have hk2_0 : addInt k 2 ≠ k := by simpa using addInt_pos_ne_self 2 (by omega) (by omega) k
  have hk2_1 : addInt k 2 ≠ addInt k 1 := by
    have hrew : addInt k 2 = addInt (addInt k 1) 1 := by rw [addInt_add]; norm_num
    rw [hrew]; exact addInt_one_ne_self (by omega) (addInt k 1)
  have hnot_mem : addInt k 2 ∉ ({k, addInt k 1} : Finset (Fin n)) := by simp [hk2_0, hk2_1]
  have hpair := Finset.sum_pair (f := fun i ↦ ((d.entry i).val : ℤ)) hk1
  have hlt : (∑ i ∈ ({k, addInt k 1} : Finset (Fin n)), ((d.entry i).val : ℤ)) < (N : ℤ) := by
    rw [← d.sum_entry_eq]
    exact Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ (addInt k 2))
      hnot_mem (Nat.cast_pos.mpr (d.entry_pos _)) (fun i _ _ ↦ Nat.cast_nonneg _)
  omega

@[simp]
lemma RhythmDiff.val_add_adjacent {N n : ℕ} (hn : 3 ≤ n) (d : RhythmDiff N n) (k : Fin n) :
    (d.entry k + d.entry (addInt k 1)).val = (d.entry k).val + (d.entry (addInt k 1)).val := by
  rw [Fin.val_add]; exact Nat.mod_eq_of_lt (d.adjacent_sum_lt hn k)

/-- The difference map $d : \mathbf{R}_N^n \to \mathbf{D}_N^n$ sending a rhythm $\boldsymbol{a}$ to
$d(\boldsymbol{a})_k = a_k -_N a_{k-_n 1}$. -/
@[expose]
def rhythmDiff {N n : ℕ} (a : Rhythm N n) : RhythmDiff N n where
  entry k := a.onset k - a.onset (addInt k (-1))
  entry_pos k := a.sub_prev_pos k
  sum_entry_eq := a.sum_sub_eq

/-- Definitional unfolding of `rhythmDiff`. -/
lemma rhythmDiff_def {N n : ℕ} (a : Rhythm N n) :
    rhythmDiff a = ⟨fun k ↦ a.onset k - a.onset (addInt k (-1)), a.sub_prev_pos, a.sum_sub_eq⟩ :=
  rfl

@[simp, grind =]
lemma rhythmDiff_entry {N n : ℕ} (a : Rhythm N n) (k : Fin n) :
    (rhythmDiff a).entry k = a.onset k - a.onset (addInt k (-1)) := rfl

/-- The marked difference map $\Delta : m\mathbf{R}_N^n \to m\mathbf{D}_N^n$ defined by
$\Delta(k, \boldsymbol{a}) = (k, d(\boldsymbol{a}))$. -/
@[expose]
def markedDiff {N n : ℕ} (A : MarkedRhythm N n) : MarkedDiff N n := (A.1, rhythmDiff A.2)

/-- Definitional unfolding of `markedDiff`. -/
lemma markedDiff_def {N n : ℕ} (A : MarkedRhythm N n) : markedDiff A = (A.1, rhythmDiff A.2) := rfl

@[simp, grind =]
lemma markedDiff_fst {N n : ℕ} (A : MarkedRhythm N n) : (markedDiff A).1 = A.1 := rfl

@[simp, grind =]
lemma markedDiff_snd {N n : ℕ} (A : MarkedRhythm N n) : (markedDiff A).2 = rhythmDiff A.2 := rfl

@[simp, grind =]
lemma markedDiff_mk {N n : ℕ} (k : Fin n) (a : Rhythm N n) :
    markedDiff (k, a) = (k, rhythmDiff a) := rfl

/-- Shifting every onset of a rhythm by $z \in \mathbb{Z}$ preserves the cyclic difference sum. -/
lemma Rhythm.sum_sub_addInt_eq {N n : ℕ} (a : Rhythm N n) (z : ℤ) :
    (∑ k : Fin n, ((addInt (a.onset k) z - addInt (a.onset (addInt k (-1))) z).val : ℤ)) =
      (N : ℤ) := by
  simp_rw [addInt_sub_addInt]; exact a.sum_sub_eq

/-- The translation permutation $tr : \mathbf{R}_N^n \simeq \mathbf{R}_N^n$ shifting every onset by
$1$ modulo $N$. -/
@[expose]
def rhythmTranslate {N n : ℕ} : Equiv.Perm (Rhythm N n) where
  toFun a :=
    { onset := fun i ↦ addInt (a.onset i) 1
      injective := (addInt_right_bijective 1).injective.comp a.injective
      sum_sub_eq := a.sum_sub_addInt_eq 1 }
  invFun a :=
    { onset := fun i ↦ addInt (a.onset i) (-1)
      injective := (addInt_right_bijective (-1)).injective.comp a.injective
      sum_sub_eq := a.sum_sub_addInt_eq (-1) }
  left_inv a := by apply Rhythm.ext; funext i; dsimp; rw [addInt_add, add_neg_cancel, addInt_zero]
  right_inv a := by apply Rhythm.ext; funext i; dsimp; rw [addInt_add, neg_add_cancel, addInt_zero]

@[simp, grind =]
lemma rhythmTranslate_onset {N n : ℕ} (a : Rhythm N n) (i : Fin n) :
    (rhythmTranslate a).onset i = addInt (a.onset i) 1 := rfl

@[simp, grind =]
lemma rhythmTranslate_symm_onset {N n : ℕ} (a : Rhythm N n) (i : Fin n) :
    (rhythmTranslate.symm a).onset i = addInt (a.onset i) (-1) := rfl

private lemma rhythmTranslate_zpow_onset {N n : ℕ} (z : ℤ) (a : Rhythm N n) (i : Fin n) :
    ((rhythmTranslate ^ z) a).onset i = addInt (a.onset i) z := by
  induction z using Int.induction_on with
  | zero => simp
  | succ k ih =>
      rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, rhythmTranslate_onset, ih,
        addInt_add, add_comm 1 (k : ℤ)]
  | pred k ih =>
      have hrew : -(k : ℤ) - 1 = (-1 : ℤ) + (-(k : ℤ)) := by ring
      rw [hrew, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
        rhythmTranslate_symm_onset, ih, addInt_add, add_comm (-1 : ℤ)]

@[simp, grind =]
lemma rhythmDiff_rhythmTranslate {N n : ℕ} (a : Rhythm N n) :
    rhythmDiff (rhythmTranslate a) = rhythmDiff a := by ext k; simp

/-- The marked translation permutation $mtr : m\mathbf{R}_N^n \simeq m\mathbf{R}_N^n$ defined by
$mtr(k, \boldsymbol{a}) = (k, tr(\boldsymbol{a}))$. -/
@[expose]
def markedTranslate {N n : ℕ} : Equiv.Perm (MarkedRhythm N n) where
  toFun A := (A.1, rhythmTranslate A.2)
  invFun A := (A.1, rhythmTranslate.symm A.2)
  left_inv A := by apply Prod.ext <;> simp
  right_inv A := by apply Prod.ext <;> simp

@[simp, grind =]
lemma markedTranslate_fst {N n : ℕ} (A : MarkedRhythm N n) : (markedTranslate A).1 = A.1 := rfl

@[simp, grind =]
lemma markedTranslate_snd {N n : ℕ} (A : MarkedRhythm N n) :
    (markedTranslate A).2 = rhythmTranslate A.2 := rfl

@[simp, grind =]
lemma markedTranslate_mk {N n : ℕ} (k : Fin n) (a : Rhythm N n) :
    markedTranslate (k, a) = (k, rhythmTranslate a) := rfl

private lemma markedTranslate_zpow {N n : ℕ} (z : ℤ) (A : MarkedRhythm N n) :
    (markedTranslate ^ z) A = (A.1, (rhythmTranslate ^ z) A.2) := by
  induction z using Int.induction_on with
  | zero => simp
  | succ k ih =>
      rw [add_comm (k : ℤ) 1, zpow_add, zpow_add, zpow_one, zpow_one, Equiv.Perm.mul_apply, ih,
        markedTranslate_mk, Equiv.Perm.mul_apply]
  | pred k ih =>
      have hrew : -(k : ℤ) - 1 = (-1 : ℤ) + (-(k : ℤ)) := by ring
      rw [hrew, zpow_add, zpow_add, zpow_neg_one, zpow_neg_one, Equiv.Perm.mul_apply, ih,
        Equiv.Perm.mul_apply]; rfl

@[simp, grind =]
lemma markedDiff_markedTranslate {N n : ℕ} (A : MarkedRhythm N n) :
    markedDiff (markedTranslate A) = markedDiff A := by apply Prod.ext <;> simp

/-- Any two rhythms in the same `rhythmTranslate` cycle have equal differences. -/
lemma rhythmDiff_eq_of_sameCycle {N n : ℕ} {a b : Rhythm N n}
    (h : rhythmTranslate.SameCycle a b) : rhythmDiff a = rhythmDiff b := by
  obtain ⟨z, rfl⟩ := h; ext k; simp [rhythmTranslate_zpow_onset, addInt_sub_addInt]

private lemma eq_of_rhythmDiff_eq_of_onset_eq {N n : ℕ} {a b : Rhythm N n}
    (hd : rhythmDiff a = rhythmDiff b) {i₀ : Fin n} (hi₀ : a.onset i₀ = b.onset i₀) : a = b := by
  have hstep : ∀ m : ℕ, a.onset (addInt i₀ (m : ℤ)) = b.onset (addInt i₀ (m : ℤ)) := by
    intro m; induction m with
    | zero => simpa using hi₀
    | succ m ih =>
        let k := addInt i₀ ((m : ℤ) + 1)
        have hk_prev : addInt k (-1) = addInt i₀ (m : ℤ) := by simp [k, addInt_add]
        have hdiff_k : (rhythmDiff a).entry k = (rhythmDiff b).entry k := by rw [hd]
        simp only [rhythmDiff_entry, hk_prev, ih] at hdiff_k
        have : NeZero N := ⟨(a.onset i₀).pos.ne'⟩
        exact sub_left_inj.mp hdiff_k
  apply Rhythm.ext; funext i
  have hi : addInt i₀ ((i - i₀).val : ℤ) = i := by
    have : NeZero n := ⟨i₀.pos.ne'⟩; rw [addInt_coe, add_sub_cancel]
  simpa [hi] using hstep (i - i₀).val

private lemma sameCycle_rhythmTranslate_iff {N n : ℕ} (hn : 3 ≤ n) (a b : Rhythm N n) :
    rhythmTranslate.SameCycle a b ↔ rhythmDiff a = rhythmDiff b := by
  refine ⟨rhythmDiff_eq_of_sameCycle, fun hd ↦ ?_⟩
  let i₀ : Fin n := ⟨0, by omega⟩
  let z : ℤ := ((b.onset i₀).val : ℤ) - ((a.onset i₀).val : ℤ)
  refine ⟨z, eq_of_rhythmDiff_eq_of_onset_eq (i₀ := i₀) ?_ ?_⟩
  · rw [← hd]; exact (rhythmDiff_eq_of_sameCycle ⟨z, rfl⟩).symm
  · rw [rhythmTranslate_zpow_onset]; apply Fin.ext
    rw [← Nat.cast_inj (R := ℤ), val_addInt_coe, add_sub_cancel]
    exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr (b.onset i₀).isLt)

/-- Canonical onset function sending $i \in \mathrm{Fin}\; n$ to $\sum_{1 \le j \le i} d_j \bmod N$
for $d \in \mathbf{D}_N^n$ ($3 \le n$). -/
def rhythmOfDiffOnset {N n : ℕ} (hn : 3 ≤ n) (d : RhythmDiff N n) (i : Fin n) : Fin N :=
  let i₀ : Fin n := ⟨0, by omega⟩
  addInt (d.entry i₀ - d.entry i₀)
    (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ j.val ∧ j.val ≤ i.val), ((d.entry j).val : ℤ))

/-- Adjacent cyclic differences of `rhythmOfDiffOnset` recover $d$. -/
lemma rhythmOfDiffOnset_sub_prev {N n : ℕ} (hn : 3 ≤ n) (d : RhythmDiff N n) (k : Fin n) :
    rhythmOfDiffOnset hn d k - rhythmOfDiffOnset hn d (addInt k (-1)) = d.entry k := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let S : Fin n → ℤ := fun i ↦
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ j.val ∧ j.val ≤ i.val), ((d.entry j).val : ℤ)
  have hz0 : ((d.entry i₀ - d.entry i₀).val : ℤ) = 0 := by
    exact_mod_cast fin_sub_self_val (d.entry i₀)
  apply Fin.ext
  rw [← Nat.cast_inj (R := ℤ), coe_fin_sub_eq_emod]
  change (((addInt (d.entry i₀ - d.entry i₀) (S k)).val : ℤ) -
    ((addInt (d.entry i₀ - d.entry i₀) (S (addInt k (-1)))).val : ℤ)) % (N : ℤ) =
    ((d.entry k).val : ℤ)
  rw [val_addInt_coe, val_addInt_coe, hz0, zero_add, zero_add, Int.sub_emod, Int.emod_emod,
    Int.emod_emod, ← Int.sub_emod]
  by_cases hk0 : k.val = 0
  · have hk_eq : k = i₀ := Fin.ext hk0
    have hprev_val : (addInt k (-1)).val = n - 1 := by
      have hcoe : ((addInt k (-1)).val : ℤ) = (n : ℤ) - 1 := by
        rw [val_addInt_coe, hk0]
        have hrew : ((0 : ℕ) : ℤ) + (-1 : ℤ) = ((n : ℤ) - 1) + (-1) * (n : ℤ) := by
          push_cast; ring
        rw [hrew, Int.add_mul_emod_self_right]; exact Int.emod_eq_of_lt (by omega) (by omega)
      omega
    have hS_k : S k = 0 := Finset.sum_eq_zero fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hk0] at hj; omega
    have hfilter_prev :
        Finset.univ.filter (fun j : Fin n ↦ 1 ≤ j.val ∧ j.val ≤ (addInt k (-1)).val) =
          Finset.univ.erase i₀ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hprev_val]
      exact ⟨fun hj ↦ ⟨fun h ↦ by subst h; dsimp [i₀] at hj; omega, trivial⟩,
        fun hj ↦ by have hj0 : j.val ≠ 0 := fun h ↦ hj.1 (Fin.ext h); have := j.isLt; omega⟩
    have hS_prev : S (addInt k (-1)) = (N : ℤ) - ((d.entry i₀).val : ℤ) := by
      have huniv := Finset.add_sum_erase Finset.univ (fun j ↦ ((d.entry j).val : ℤ))
        (Finset.mem_univ i₀)
      rw [d.sum_entry_eq] at huniv; dsimp only [S]; rw [hfilter_prev]; linarith
    rw [hS_k, hS_prev, hk_eq]
    have hrew : (0 : ℤ) - ((N : ℤ) - ((d.entry i₀).val : ℤ)) =
        ((d.entry i₀).val : ℤ) + (-1) * (N : ℤ) := by ring
    rw [hrew, Int.add_mul_emod_self_right]
    exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr (d.entry i₀).isLt)
  · have hprev_val : (addInt k (-1)).val = k.val - 1 := by
      have hcoe : ((addInt k (-1)).val : ℤ) = ((k.val - 1 : ℕ) : ℤ) := by
        rw [val_addInt_coe]
        have hrew : (k.val : ℤ) + (-1 : ℤ) = ((k.val - 1 : ℕ) : ℤ) := by omega
        rw [hrew]; exact Int.emod_eq_of_lt (by omega) (by have := k.isLt; omega)
      omega
    have hfilter_succ :
        Finset.univ.filter (fun j : Fin n ↦ 1 ≤ j.val ∧ j.val ≤ k.val) =
          insert k (Finset.univ.filter
            (fun j : Fin n ↦ 1 ≤ j.val ∧ j.val ≤ (addInt k (-1)).val)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
        hprev_val]; omega
    have hk_not_mem : k ∉ Finset.univ.filter
        (fun j : Fin n ↦ 1 ≤ j.val ∧ j.val ≤ (addInt k (-1)).val) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hprev_val]; omega
    have hS_sub : S k - S (addInt k (-1)) = ((d.entry k).val : ℤ) := by
      dsimp only [S]; rw [hfilter_succ, Finset.sum_insert hk_not_mem]; ring
    rw [hS_sub]
    exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr (d.entry k).isLt)

/-- Canonical rhythm representative in $\mathbf{R}_N^n$ ($3 \le n$) having onset $0$ at index $0$
and cyclic difference vector $d \in \mathbf{D}_N^n$. -/
def rhythmOfDiff {N n : ℕ} (hn : 3 ≤ n) (d : RhythmDiff N n) : Rhythm N n :=
  Rhythm.mkOfPosDiff (rhythmOfDiffOnset hn d)
    (fun k ↦ by rw [rhythmOfDiffOnset_sub_prev hn d k]; exact d.entry_pos k)
    (by simp_rw [rhythmOfDiffOnset_sub_prev hn d]; exact d.sum_entry_eq)

@[simp, grind =]
lemma rhythmDiff_rhythmOfDiff {N n : ℕ} (hn : 3 ≤ n) (d : RhythmDiff N n) :
    rhythmDiff (rhythmOfDiff hn d) = d :=
  RhythmDiff.ext (funext (rhythmOfDiffOnset_sub_prev hn d))

/-- Equivalence $\mathbf{R}_N^n / {\sim_{tr}} \simeq \mathbf{D}_N^n$ identifying the orbit quotient
of `rhythmTranslate` with `RhythmDiff N n`. -/
noncomputable def rhythmQuotientEquivDiff {N n : ℕ} (hn : 3 ≤ n) :
    (rhythmTranslate (N := N) (n := n)).OrbitQuotient ≃ RhythmDiff N n where
  toFun := Quotient.lift rhythmDiff (fun _ _ h ↦ rhythmDiff_eq_of_sameCycle h)
  invFun d := rhythmTranslate.mkOrbitQuotient (rhythmOfDiff hn d)
  left_inv q := by
    obtain ⟨a, rfl⟩ := rhythmTranslate.mkOrbitQuotient_surjective q
    rw [Equiv.Perm.mkOrbitQuotient_eq_iff, sameCycle_rhythmTranslate_iff hn]
    exact rhythmDiff_rhythmOfDiff hn (rhythmDiff a)
  right_inv d := rhythmDiff_rhythmOfDiff hn d

@[simp, grind =]
lemma rhythmQuotientEquivDiff_mkOrbitQuotient {N n : ℕ} (hn : 3 ≤ n) (a : Rhythm N n) :
    rhythmQuotientEquivDiff hn (rhythmTranslate.mkOrbitQuotient a) = rhythmDiff a := by
  dsimp [rhythmQuotientEquivDiff]; rfl

/-- Any two marked rhythms in the same `markedTranslate` cycle have equal marked differences. -/
lemma markedDiff_eq_of_sameCycle {N n : ℕ} {A B : MarkedRhythm N n}
    (h : markedTranslate.SameCycle A B) : markedDiff A = markedDiff B := by
  obtain ⟨z, rfl⟩ := h; rw [markedTranslate_zpow]
  exact Prod.ext rfl (rhythmDiff_eq_of_sameCycle ⟨z, rfl⟩)

private lemma sameCycle_markedTranslate_iff {N n : ℕ} (hn : 3 ≤ n) (A B : MarkedRhythm N n) :
    markedTranslate.SameCycle A B ↔ markedDiff A = markedDiff B := by
  refine ⟨markedDiff_eq_of_sameCycle, fun h ↦ ?_⟩
  have h1 : (markedDiff A).1 = (markedDiff B).1 := congrArg Prod.fst h
  have h2 : (markedDiff A).2 = (markedDiff B).2 := congrArg Prod.snd h
  simp only [markedDiff_fst, markedDiff_snd] at h1 h2
  obtain ⟨z, hz⟩ := (sameCycle_rhythmTranslate_iff hn A.2 B.2).mpr h2
  exact ⟨z, (markedTranslate_zpow z A).trans (Prod.ext h1 hz)⟩

/-- Equivalence $m\mathbf{R}_N^n / {\sim_{mtr}} \simeq m\mathbf{D}_N^n$ identifying the orbit
quotient of `markedTranslate` with `MarkedDiff N n`. -/
noncomputable def markedQuotientEquivDiff {N n : ℕ} (hn : 3 ≤ n) :
    (markedTranslate (N := N) (n := n)).OrbitQuotient ≃ MarkedDiff N n where
  toFun := Quotient.lift markedDiff (fun _ _ h ↦ markedDiff_eq_of_sameCycle h)
  invFun D := markedTranslate.mkOrbitQuotient (D.1, rhythmOfDiff hn D.2)
  left_inv q := by
    obtain ⟨A, rfl⟩ := markedTranslate.mkOrbitQuotient_surjective q
    rw [Equiv.Perm.mkOrbitQuotient_eq_iff, sameCycle_markedTranslate_iff hn]
    exact Prod.ext rfl (rhythmDiff_rhythmOfDiff hn (rhythmDiff A.2))
  right_inv D := Prod.ext rfl (rhythmDiff_rhythmOfDiff hn D.2)

@[simp, grind =]
lemma markedQuotientEquivDiff_mkOrbitQuotient {N n : ℕ} (hn : 3 ≤ n) (A : MarkedRhythm N n) :
    markedQuotientEquivDiff hn (markedTranslate.mkOrbitQuotient A) = markedDiff A := by
  dsimp [markedQuotientEquivDiff]; rfl

end DifferencesAndTranslations

end Papers.arxiv_2209_02868
