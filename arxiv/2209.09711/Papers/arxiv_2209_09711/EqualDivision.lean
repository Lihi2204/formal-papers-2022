module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Chang Yeh, "Development of a Parallel
   BAT and Its Applications in Binary-state Network Reliability Problems", arXiv:2209.09711,
   https://arxiv.org/abs/2209.09711. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Papers.arxiv_2209_09711.BAT
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Bitwise

/-!
# Equal-Division Policy and Prefix-Suffix Structure (`arXiv:2209.09711`, §4.3–4.4)

This module formalizes the equal-division policy at the core of the Parallel BAT (PBAT) from
Sections 4.3–4.4 (Eqs. (6)–(7)) of Wei-Chang Yeh, *Development of a Parallel BAT and Its
Applications in Binary-state Network Reliability Problems* (`arXiv:2209.09711`).

Given $m$ arcs and $\chi = 2^d$ threads ($0 \le d \le m$), the $2^m$ binary-state vectors are
partitioned into $\chi$ equal-sized divisions $B_1, \dots, B_\chi$ of size
$\mu = 2^m / \chi = 2^{m - d}$, indexed by Eq. (6). Using `Cslib.BitString.zeroExtend` and the
backward BAT bijection `decBackInv`, we prove the generalized prefix-suffix characterization
(Eq. (7)): every vector $X_{i, k}$ in division $i$ has its first $d$ coordinates fixed to the
$i$-th vector of $d$-dimensional BAT $B_i^{(d)}$ and its last $m - d$ coordinates equal to the
$k$-th vector of $(m - d)$-dimensional BAT $B_k^{(m - d)}$.

## Main definitions

* `Papers.arxiv_2209_09711.divSize`: division size $\mu = 2^{m - d} = 2^m / 2^d$.
* `Papers.arxiv_2209_09711.divIndex`, `Papers.arxiv_2209_09711.divIndexOne`,
  `Papers.arxiv_2209_09711.divIndexEquiv`: index bijection $\iota = (i - 1)\mu + k$ (Eq. (6)).
* `Papers.arxiv_2209_09711.divVector`, `Papers.arxiv_2209_09711.divisionSet`: $k$-th vector
  $X_{i, k}$ and vector set $B_i$ of the $i$-th equal division.
* `Papers.arxiv_2209_09711.divStartVector`, `Papers.arxiv_2209_09711.divEndVector`: division
  endpoints $X_{i, 1}$ (constructed via `Cslib.BitString.zeroExtend`, STEP 2.1–2.2) and
  $X_{i, \mu}$ (Section 4.4, Eq. (7)).

## Main results

* `divSize_eq_div`, `divIndexOne_eq`: arithmetic exactness of $\mu = 2^m / \chi$ and Eq. (6).
* `divisionSet_card`, `divisionSet_pairwiseDisjoint`, `biUnion_divisionSet`: the equal divisions
  $B_i$ partition $B^{(m)}$ into $\chi = 2^d$ pairwise disjoint subsets of identical size
  $\mu = 2^{m - d}$.
* `divVector_apply_lt`, `divVector_apply_ge`: generalized Eq. (7) prefix-suffix decomposition.
* `divVector_first_eq_divStartVector`, `divVector_last_eq_divEndVector`,
  `divVector_first_last_prefix_eq`: exact endpoint characterization of $X_{i, 1}$ and $X_{i, \mu}$.
* `iterate_batBackNext_divStartVector`, `batBackStepCost_divVector`: running backward BAT from
  $X_{i, 1}$ for $k < \mu$ steps produces $X_{i, k}$ without modifying or even inspecting any
  prefix bit, with bit-examination cost independent of thread index $i$.
-/

public section

namespace Papers.arxiv_2209_09711

open Cslib

/-! ### Equal-Division Index Bijection (§4.3, Eq. (6)) -/

/-- Number of state vectors $\mu = 2^{m - d}$ in each of the $\chi = 2^d$ equal divisions
(§2.2, §4.3). -/
def divSize (d m : ℕ) : ℕ :=
  2 ^ (m - d)

/-- Exponential formula for `divSize`. -/
theorem divSize_eq_pow (d m : ℕ) : divSize d m = 2 ^ (m - d) := by
  simp only [divSize]

/-- When $d \le m$, $\mu = 2^{m - d} = 2^m / 2^d = 2^m / \chi$. -/
theorem divSize_eq_div {d m : ℕ} (h : d ≤ m) : divSize d m = 2 ^ m / 2 ^ d := by
  have hm : m = (m - d) + d := by omega
  rw [divSize]
  conv_rhs => rw [hm, Nat.pow_add]
  exact (Nat.mul_div_cancel (2 ^ (m - d)) (Nat.two_pow_pos d)).symm

/-- Arithmetic identity $2^{m - d} = 2^m / 2^d$ for $d \le m$. -/
theorem two_pow_sub_eq_div {d m : ℕ} (h : d ≤ m) : 2 ^ (m - d) = 2 ^ m / 2 ^ d :=
  divSize_eq_div h

/-- 0-indexed global vector index $i \cdot \mu + k \in \mathrm{Fin}\, (2^m)$ corresponding to
division $i \in \mathrm{Fin}\, (2^d)$ and local offset $k \in \mathrm{Fin}\, (2^{m - d})$. -/
def divIndex {d m : ℕ} (h : d ≤ m) (i : Fin (2 ^ d)) (k : Fin (2 ^ (m - d))) : Fin (2 ^ m) :=
  ⟨i.val * 2 ^ (m - d) + k.val, by
    have hpow : 2 ^ d * 2 ^ (m - d) = 2 ^ m := by
      rw [← Nat.pow_add, Nat.add_sub_of_le h]
    have hi : i.val + 1 ≤ 2 ^ d := i.isLt
    have hmul : (i.val + 1) * 2 ^ (m - d) ≤ 2 ^ m := by
      rw [← hpow]
      exact Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega⟩

/-- Value of `divIndex`. -/
@[simp]
theorem val_divIndex {d m : ℕ} (h : d ≤ m) (i : Fin (2 ^ d)) (k : Fin (2 ^ (m - d))) :
    (divIndex h i k : ℕ) = i.val * 2 ^ (m - d) + k.val := by
  simp only [divIndex]

/-- Literal 1-indexed Eq. (6) formula $\iota = (i - 1) \cdot \mu + k$ for $i = 1, \dots, \chi$
and $k = 1, \dots, \mu$. -/
def divIndexOne (d m i k : ℕ) : ℕ :=
  (i - 1) * divSize d m + k

/-- Explicit formula for `divIndexOne`. -/
theorem divIndexOne_eq_formula (d m i k : ℕ) :
    divIndexOne d m i k = (i - 1) * 2 ^ (m - d) + k := by
  simp only [divIndexOne, divSize]

/-- 1-indexed Eq. (6) agrees with `divIndex` shifted by `1`. -/
theorem divIndexOne_eq {d m : ℕ} (h : d ≤ m) (i : Fin (2 ^ d)) (k : Fin (2 ^ (m - d))) :
    divIndexOne d m (i.val + 1) (k.val + 1) = (divIndex h i k : ℕ) + 1 := by
  simp only [divIndexOne, divSize, val_divIndex, Nat.add_sub_cancel]
  omega

/-- Section 4.3 (Eq. (6)): bijection between `(division, offset)` pairs and global indices
`Fin (2 ^ m)`. -/
def divIndexEquiv {d m : ℕ} (h : d ≤ m) :
    Fin (2 ^ d) × Fin (2 ^ (m - d)) ≃ Fin (2 ^ m) where
  toFun p := divIndex h p.1 p.2
  invFun n :=
    (⟨n.val / 2 ^ (m - d), by
      have hpow : 2 ^ d * 2 ^ (m - d) = 2 ^ m := by
        rw [← Nat.pow_add, Nat.add_sub_of_le h]
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (m - d))).mpr (by rw [hpow]; exact n.isLt)⟩,
     ⟨n.val % 2 ^ (m - d), Nat.mod_lt _ (Nat.two_pow_pos (m - d))⟩)
  left_inv p := by
    ext
    · dsimp only
      rw [val_divIndex, Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos (m - d)),
        Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
    · dsimp only
      rw [val_divIndex, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv n := by
    ext
    dsimp only
    rw [val_divIndex, Nat.mul_comm, Nat.div_add_mod]

/-! ### Equal-Division Partition of $B^{(m)}$ (§4.3) -/

/-- The `k`-th binary-state vector $X_{i, k} = X_\iota$ in the `i`-th equal division (§4.3). -/
def divVector {d m : ℕ} (h : d ≤ m) (i : Fin (2 ^ d)) (k : Fin (2 ^ (m - d))) : BitString m :=
  decBackInv m (divIndex h i k)

/-- `divVector h i k` is the `(divIndex h i k)`-th vector generated by backward BAT. -/
theorem divVector_eq_batBackVector {d m : ℕ} (h : d ≤ m) (i : Fin (2 ^ d))
    (k : Fin (2 ^ (m - d))) :
    divVector h i k = batBackVector m (divIndex h i k).val :=
  (batBackVector_eq_decBackInv m (divIndex h i k)).symm

/-- Decimal value of `divVector h i k`. -/
@[simp]
theorem decBack_divVector {d m : ℕ} (h : d ≤ m) (i : Fin (2 ^ d)) (k : Fin (2 ^ (m - d))) :
    decBack (divVector h i k) = i.val * 2 ^ (m - d) + k.val := by
  rw [divVector, decBack_decBackInv, val_divIndex]

/-- Joint injectivity of `divVector` in `(i, k)`. -/
theorem divVector_injective {d m : ℕ} (h : d ≤ m) :
    Function.Injective (fun p : Fin (2 ^ d) × Fin (2 ^ (m - d)) ↦ divVector h p.1 p.2) := by
  intro p q hpq
  have hidx : divIndex h p.1 p.2 = divIndex h q.1 q.2 := decBackInv_injective m hpq
  exact (divIndexEquiv h).injective hidx

/-- The set $B_i$ of all binary-state vectors belonging to the `i`-th equal division
(§2.2, §4.3). -/
def divisionSet {d m : ℕ} (h : d ≤ m) (i : Fin (2 ^ d)) : Finset (BitString m) :=
  Finset.univ.image (divVector h i)

/-- Membership characterization for `divisionSet`. -/
theorem mem_divisionSet_iff {d m : ℕ} (h : d ≤ m) (i : Fin (2 ^ d)) (X : BitString m) :
    X ∈ divisionSet h i ↔ ∃ k : Fin (2 ^ (m - d)), divVector h i k = X := by
  simp only [divisionSet, Finset.mem_image, Finset.mem_univ, true_and]

/-- Section 4.3 equal-size property: every division $B_i$ has cardinality
$|B_i| = \mu = 2^{m - d} = 2^m / \chi$. -/
theorem divisionSet_card {d m : ℕ} (h : d ≤ m) (i : Fin (2 ^ d)) :
    (divisionSet h i).card = 2 ^ (m - d) := by
  rw [divisionSet, Finset.card_image_of_injective]
  · simp only [Finset.card_univ, Fintype.card_fin]
  · intro k₁ k₂ hk
    have hp := divVector_injective h (a₁ := (i, k₁)) (a₂ := (i, k₂)) hk
    exact congrArg Prod.snd hp

/-- Section 4.3 disjointness property: distinct equal divisions $B_i$ and $B_j$ are disjoint. -/
theorem divisionSet_pairwiseDisjoint {d m : ℕ} (h : d ≤ m) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin (2 ^ d))) (divisionSet h) := by
  intro i _ j _ hij
  change Disjoint (divisionSet h i) (divisionSet h j)
  rw [Finset.disjoint_left]
  intro X hXi hXj
  rw [mem_divisionSet_iff] at hXi hXj
  obtain ⟨ki, rfl⟩ := hXi
  obtain ⟨kj, hkj⟩ := hXj
  have hp := divVector_injective h (a₁ := (j, kj)) (a₂ := (i, ki)) hkj
  exact hij (congrArg Prod.fst hp).symm

/-- Section 4.3 covering property: the equal divisions $B_1, \dots, B_\chi$ cover the entire
binary-state solution space $B^{(m)}$. -/
theorem biUnion_divisionSet {d m : ℕ} (h : d ≤ m) :
    Finset.univ.biUnion (divisionSet h) = Finset.univ := by
  ext X
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_divisionSet_iff, iff_true]
  let idx := decBackEquiv m X
  let p := (divIndexEquiv h).symm idx
  refine ⟨p.1, p.2, ?_⟩
  rw [divVector]
  have h1 : divIndex h p.1 p.2 = idx := (divIndexEquiv h).apply_symm_apply idx
  rw [h1, decBackInv_decBackEquiv]

/-! ### Prefix-Suffix Theorem and Division Endpoints (§4.4, Eq. (7)) -/

/-- Starting vector $X_{i, 1}$ of division `i` constructed via PBAT STEP 2.1–2.2: the first `d`
coordinates are $B_i^{(d)}$ and the remaining `m - d` coordinates are `false`
(directly defined via `Cslib.BitString.zeroExtend`). -/
def divStartVector {d m : ℕ} (i : Fin (2 ^ d)) : BitString m :=
  Cslib.BitString.zeroExtend (batBackVector d i.val)

/-- Ending vector $X_{i, \mu}$ of division `i`: the first `d` coordinates are $B_i^{(d)}$ and the
remaining `m - d` coordinates are `true`. -/
def divEndVector {d m : ℕ} (i : Fin (2 ^ d)) : BitString m :=
  fun l ↦ if hl : l.val < d then batBackVector d i.val ⟨l.val, hl⟩ else true

private theorem testBit_add_mul_two_pow_high (a b r t : ℕ) (hb : b < 2 ^ r) :
    (a * 2 ^ r + b).testBit (r + t) = a.testBit t := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
    Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_comm a (2 ^ r),
    Nat.mul_add_div (Nat.two_pow_pos r), Nat.div_eq_of_lt hb, Nat.add_zero]

private theorem testBit_add_mul_two_pow_low (a b r t : ℕ) (hb : b < 2 ^ r) (ht : t < r) :
    (a * 2 ^ r + b).testBit t = b.testBit t := by
  have hmod : (a * 2 ^ r + b) % 2 ^ r = b := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  have h1 := Nat.testBit_mod_two_pow (a * 2 ^ r + b) r t
  simp only [ht, decide_true, Bool.true_and] at h1
  rw [← h1, hmod]

/-- Generalized Section 4.4 (Eq. (7)), prefix part: for every vector $X_{i, k}$ in division `i`,
every prefix coordinate `l < d` equals the corresponding coordinate of $B_i^{(d)}$. -/
theorem divVector_apply_lt {d m : ℕ} (h : d ≤ m) (i : Fin (2 ^ d)) (k : Fin (2 ^ (m - d)))
    (l : Fin m) (hl : l.val < d) :
    divVector h i k l = batBackVector d i.val ⟨l.val, hl⟩ := by
  rw [divVector, decBackInv_apply, val_divIndex, batBackVector_eq_decBackInv, decBackInv_apply]
  have hexp : m - 1 - l.val = (m - d) + (d - 1 - l.val) := by omega
  rw [hexp]
  exact testBit_add_mul_two_pow_high i.val k.val (m - d) (d - 1 - l.val) k.isLt

/-- Generalized Section 4.4 (Eq. (7)), suffix part: for every vector $X_{i, k}$ in division `i`,
every suffix coordinate `l ≥ d` equals coordinate `l - d` of $B_k^{(m - d)}$. -/
theorem divVector_apply_ge {d m : ℕ} (h : d ≤ m) (i : Fin (2 ^ d)) (k : Fin (2 ^ (m - d)))
    (l : Fin m) (hl : d ≤ l.val) :
    divVector h i k l = batBackVector (m - d) k.val ⟨l.val - d, by omega⟩ := by
  rw [divVector, decBackInv_apply, val_divIndex, batBackVector_eq_decBackInv, decBackInv_apply]
  have hlt : m - 1 - l.val < m - d := by omega
  have hexp : m - d - 1 - (l.val - d) = m - 1 - l.val := by omega
  rw [hexp]
  exact testBit_add_mul_two_pow_low i.val k.val (m - d) (m - 1 - l.val) k.isLt hlt

/-- Section 4.4 (Eq. (7)) for $X_{i, 1}$: the first vector of division `i` equals
`divStartVector i` (prefix $B_i^{(d)}$ padded with zeros). -/
theorem divVector_first_eq_divStartVector {d m : ℕ} (h : d ≤ m) (i : Fin (2 ^ d)) :
    divVector h i ⟨0, Nat.two_pow_pos (m - d)⟩ = divStartVector i := by
  funext l
  simp only [divStartVector, Cslib.BitString.zeroExtend]
  split_ifs with hl
  · exact divVector_apply_lt h i ⟨0, Nat.two_pow_pos (m - d)⟩ l hl
  · rw [divVector_apply_ge h i ⟨0, Nat.two_pow_pos (m - d)⟩ l (by omega)]
    simp only [batBackVector_zero]

/-- Section 4.4 (Eq. (7)) for $X_{i, \mu}$: the last vector of division `i` equals `divEndVector i`
(prefix $B_i^{(d)}$ padded with ones). -/
theorem divVector_last_eq_divEndVector {d m : ℕ} (h : d ≤ m) (i : Fin (2 ^ d)) :
    divVector h i ⟨2 ^ (m - d) - 1, Nat.sub_lt (Nat.two_pow_pos (m - d)) Nat.one_pos⟩ =
      divEndVector i := by
  funext l
  simp only [divEndVector]
  split_ifs with hl
  · exact divVector_apply_lt h i _ l hl
  · rw [divVector_apply_ge h i _ l (by omega)]
    have hall : batBackVector (m - d) (2 ^ (m - d) - 1) = fun _ ↦ true := by
      apply decBack_injective
      rw [decBack_batBackVector (m - d) (Nat.sub_lt (Nat.two_pow_pos (m - d)) Nat.one_pos)]
      have hmax := decBack_allTrue_add_one (m - d)
      omega
    rw [hall]

/-- Section 4.4 (Eq. (7)) prefix agreement: the first and last vectors $X_{i, 1}$ and $X_{i, \mu}$
of division `i` share the same first `d` coordinates $B_i^{(d)}$. -/
theorem divVector_first_last_prefix_eq {d m : ℕ} (h : d ≤ m) (i : Fin (2 ^ d)) (l : Fin m)
    (hl : l.val < d) :
    divVector h i ⟨0, Nat.two_pow_pos (m - d)⟩ l =
      divVector h i ⟨2 ^ (m - d) - 1, Nat.sub_lt (Nat.two_pow_pos (m - d)) Nat.one_pos⟩ l ∧
    divVector h i ⟨0, Nat.two_pow_pos (m - d)⟩ l = batBackVector d i.val ⟨l.val, hl⟩ := by
  rw [divVector_apply_lt h i _ l hl, divVector_apply_lt h i _ l hl]
  exact ⟨rfl, rfl⟩

/-! ### Division BAT Execution & Thread-Independent Step Cost (§5.1) -/

/-- Starting backward BAT from `divStartVector i` (STEP 2.1–2.2) and iterating `k` steps produces
exactly `divVector h i k` for every `k < μ = 2 ^ (m - d)`. -/
theorem iterate_batBackNext_divStartVector {d m : ℕ} (h : d ≤ m) (i : Fin (2 ^ d)) :
    ∀ (k : ℕ) (hk : k < 2 ^ (m - d)),
      batBackNext^[k] (divStartVector (m := m) i) = divVector h i ⟨k, hk⟩
  | 0, hk => by
    simp only [Function.iterate_zero, id_eq]
    exact (divVector_first_eq_divStartVector h i).symm
  | k + 1, hk => by
    have hk' : k < 2 ^ (m - d) := Nat.lt_of_succ_lt hk
    have ih := iterate_batBackNext_divStartVector h i k hk'
    rw [Function.iterate_succ_apply', ih]
    apply decBack_injective
    have hlt : decBack (divVector h i ⟨k, hk'⟩) + 1 < 2 ^ m := by
      rw [decBack_divVector]
      have hfin := (divIndex h i ⟨k + 1, hk⟩).isLt
      rw [val_divIndex] at hfin
      omega
    rw [decBack_batBackNext hlt, decBack_divVector, decBack_divVector]
    dsimp only
    omega

/-- Within a division (for every non-terminal offset `k + 1 < 2 ^ (m - d)`), the backward BAT
step cost on `divVector h i k` equals the `(m - d)`-bit BAT step cost on `batBackVector (m - d) k`,
showing that thread `i` never examines prefix bits `< d` and incurs identical BAT cost regardless
of `i`. -/
theorem batBackStepCost_divVector {d m : ℕ} (h : d ≤ m) (i : Fin (2 ^ d)) (k : Fin (2 ^ (m - d)))
    (hk : k.val + 1 < 2 ^ (m - d)) :
    batBackStepCost (divVector h i k) = batBackStepCost (batBackVector (m - d) k.val) := by
  have hlt_sub : decBack (batBackVector (m - d) k.val) + 1 < 2 ^ (m - d) := by
    rw [decBack_batBackVector (m - d) k.isLt]
    exact hk
  have hstep_sub := batBackStep_eq_some_of_lt hlt_sub
  obtain ⟨p, hsp, hshi, -, -, -, hcost_sub⟩ := batBackStep_spec hstep_sub
  have hlt_full : decBack (divVector h i k) + 1 < 2 ^ m := by
    rw [decBack_divVector]
    have hfin := (divIndex h i ⟨k.val + 1, hk⟩).isLt
    rw [val_divIndex] at hfin
    omega
  have hstep_full := batBackStep_eq_some_of_lt hlt_full
  obtain ⟨q, hXq, hXhi, -, -, -, hcost_full⟩ := batBackStep_spec hstep_full
  have hq_val : q.val = d + p.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · let r : Fin m := ⟨d + p.val, by omega⟩
      have htrue := hXhi r hlt
      have hr_eq := divVector_apply_ge h i k r (by simp [r])
      have hr_sub : (⟨r.val - d, by omega⟩ : Fin (m - d)) = p := by
        ext
        simp [r]
      rw [hr_eq, hr_sub, hsp] at htrue
      exact Bool.false_ne_true htrue
    · have hqd : d ≤ q.val := by omega
      have hq_eq := divVector_apply_ge h i k q hqd
      have htrue := hshi ⟨q.val - d, by omega⟩ (by dsimp only; omega)
      rw [hq_eq, htrue] at hXq
      exact Bool.false_ne_true hXq.symm
  rw [hcost_full, hcost_sub, hq_val]
  omega

end Papers.arxiv_2209_09711
