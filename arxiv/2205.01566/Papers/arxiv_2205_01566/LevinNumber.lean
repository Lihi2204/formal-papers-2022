module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roswitha Hofer, Gerhard Larcher, "The exact
   order of discrepancy for Levin's normal number in base 2", arXiv:2205.01566v3,
   https://arxiv.org/abs/2205.01566v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2205_01566.NormalDiscrepancy
public import Papers.arxiv_2205_01566.PascalMatrix
/-!
# Levin's Normal Number in Base 2 and Dyadic Cell Equidistribution
This module formalizes the construction and dyadic-cell equidistribution theory from Section 2
(`\label{sect_b}`) of Hofer and Larcher (`arXiv:2205.01566`), defining Mordechay B. Levin's
normal number $\alpha \in [0, 1)$ in base $2$ via contiguous Pascal-matrix linear maps on binary
expansions, proving the linear-algebraic cell characterizations needed for Section 4, and
establishing Lemma 2 (`\label{lem_b}`) together with the subblock prefix counting bound. The
cumulative Lemma 1 (`\label{lem_a}`), prefix lower bound, Levin's $O((\log N)^2 / N)$ discrepancy
upper bound, and base-$2$ normality proof live in `Papers.«arxiv-2205.01566».LevinDiscrepancy`.
## Main declarations

* `Papers.«arxiv-2205.01566».levinBlockLen`,
  `Papers.«arxiv-2205.01566».levinBlockStart`:
  block lengths $2^m \cdot 2^{2^m}$ and cumulative starting positions $n_m$.
* `Papers.«arxiv-2205.01566».natBit`, `Papers.«arxiv-2205.01566».natLittleBits`,
  `Papers.«arxiv-2205.01566».natBigBits`:
  little-endian and big-endian $\mathrm{ZMod}\ 2$ bit vectors of natural numbers.
* `Papers.«arxiv-2205.01566».levinSubblockDigit`,
  `Papers.«arxiv-2205.01566».levinDigits`, `Papers.«arxiv-2205.01566».levinNumber`:
  Levin's binary digit sequence $\alpha_1, \alpha_2, \dots$ (`levinDigits s` = $\alpha_{s+1}$),
  properness `isProperDigits_levinDigits`, and real value $\alpha \in [0, 1)$.
* `Papers.«arxiv-2205.01566».fract_block_mem_dyadic_iff_mulVec`,
  `Papers.«arxiv-2205.01566».fract_block_mem_half_dyadic_iff`:
  Section-4 linear system equivalences over $\mathrm{ZMod}\ 2$ for dyadic intervals and
  halved dyadic intervals in Case 1 ($k + t \le 2^m$).
* `Papers.«arxiv-2205.01566».card_exceptional_dyadic_le_two_pow_succ` (`\label{lem_b}`),
  `Papers.«arxiv-2205.01566».subblock_count_Ico_zero_bound`:
  dyadic subblock cell count bounds.

## Source correspondence

* Hofer and Larcher (`arXiv:2205.01566`), Section 2 (`\label{sect_b}`, lines 162–325) and
  Section 4 (`\label{sect_d}`, lines 566–584, 609–618):
  - Block structure and digit construction (lines 164–183): `levinBlockLen`, `levinBlockStart`,
    `levinSubblockDigit`, `levinDigits`, `levinNumber`.
  - Case-1 dyadic system equivalences (lines 220–248, 566–584, 609–618):
    `fract_block_mem_dyadic_iff_mulVec`, `fract_block_mem_half_dyadic_iff`.
  - Lemma 2 (`\label{lem_b}`, lines 207–324): `card_exceptional_dyadic_le_two_pow_succ`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_01566

open scoped Matrix

/-! ### 1. Block lengths and cumulative block starts -/

/-- Length $2^m \cdot 2^{2^m}$ of the $m$-th block $\mathcal{A}_m$ in Levin's construction. -/
def levinBlockLen (m : ℕ) : ℕ :=
  2 ^ m * 2 ^ (2 ^ m)

/-- Definitional expansion of `levinBlockLen`. -/
theorem levinBlockLen_def (m : ℕ) : levinBlockLen m = 2 ^ m * 2 ^ (2 ^ m) :=
  rfl

@[simp, grind =]
theorem levinBlockLen_apply (m : ℕ) : levinBlockLen m = 2 ^ m * 2 ^ (2 ^ m) :=
  rfl

/-- Strict positivity of `levinBlockLen m`. -/
theorem levinBlockLen_pos (m : ℕ) : 0 < levinBlockLen m := by
  rw [levinBlockLen_def]
  exact Nat.mul_pos (Nat.two_pow_pos m) (Nat.two_pow_pos _)

/-- Cumulative $0$-indexed starting position $n_m = \sum_{r=1}^{m-1} 2^r \cdot 2^{2^r}$ of block
$\mathcal{A}_m$. -/
def levinBlockStart (m : ℕ) : ℕ :=
  ∑ r ∈ Finset.Ico 1 m, levinBlockLen r

/-- Definitional expansion of `levinBlockStart`. -/
theorem levinBlockStart_def (m : ℕ) :
    levinBlockStart m = ∑ r ∈ Finset.Ico 1 m, levinBlockLen r :=
  rfl

@[simp, grind =]
theorem levinBlockStart_zero : levinBlockStart 0 = 0 := by
  simp [levinBlockStart_def]

@[simp, grind =]
theorem levinBlockStart_one : levinBlockStart 1 = 0 := by
  simp [levinBlockStart_def]

@[simp, grind =]
theorem levinBlockStart_two : levinBlockStart 2 = 8 := by
  rw [levinBlockStart_def, show Finset.Ico 1 2 = {1} from rfl, Finset.sum_singleton]
  norm_num [levinBlockLen_def]

@[simp, grind =]
theorem levinBlockStart_three : levinBlockStart 3 = 72 := by
  rw [levinBlockStart_def, show Finset.Ico 1 3 = {1, 2} from rfl,
    Finset.sum_pair (by decide)]
  norm_num [levinBlockLen_def]

/-- Recurrence $n_{m+1} = n_m + 2^m \cdot 2^{2^m}$ for $m \ge 1$. -/
theorem levinBlockStart_succ {m : ℕ} (hm : 1 ≤ m) :
    levinBlockStart (m + 1) = levinBlockStart m + levinBlockLen m := by
  rw [levinBlockStart_def, levinBlockStart_def, Finset.sum_Ico_succ_top hm]

/-- Strict single-step growth $n_m < n_{m+1}$ for $m \ge 1$. -/
theorem levinBlockStart_lt_succ {m : ℕ} (hm : 1 ≤ m) :
    levinBlockStart m < levinBlockStart (m + 1) := by
  rw [levinBlockStart_succ hm]
  exact Nat.lt_add_of_pos_right (levinBlockLen_pos m)

/-- Monotonicity of `levinBlockStart` on $[1, \infty)$. -/
theorem levinBlockStart_le_of_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    levinBlockStart a ≤ levinBlockStart b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    exact ih.trans (levinBlockStart_lt_succ (ha.trans hab)).le

/-- Strict monotonicity of `levinBlockStart` on $[1, \infty)$. -/
theorem levinBlockStart_lt_of_lt {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    levinBlockStart a < levinBlockStart b :=
  (levinBlockStart_lt_succ ha).trans_le (levinBlockStart_le_of_le (by omega) hab)

/-- Linear lower bound `m - 1 ≤ levinBlockStart m` for all $m \ge 1$. -/
theorem sub_one_le_levinBlockStart {m : ℕ} (hm : 1 ≤ m) : m - 1 ≤ levinBlockStart m := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [levinBlockStart_succ hm]
    have hlen : 1 ≤ levinBlockLen m := levinBlockLen_pos m
    omega

/-- Bound $n_m \le (m - 1) \cdot \mathrm{levinBlockLen}(m - 1)$ for $m \ge 1$. -/
theorem levinBlockStart_le_mul_blockLen_pred {m : ℕ} (hm : 1 ≤ m) :
    levinBlockStart m ≤ (m - 1) * levinBlockLen (m - 1) := by
  rw [levinBlockStart_def]
  have hle : ∀ r ∈ Finset.Ico 1 m, levinBlockLen r ≤ levinBlockLen (m - 1) := fun r hr ↦ by
    rw [Finset.mem_Ico] at hr
    rw [levinBlockLen_def, levinBlockLen_def]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
      (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)))
  calc ∑ r ∈ Finset.Ico 1 m, levinBlockLen r
      ≤ ∑ _r ∈ Finset.Ico 1 m, levinBlockLen (m - 1) := Finset.sum_le_sum hle
    _ = (m - 1) * levinBlockLen (m - 1) := by simp

/-! ### 2. Binary bit vectors in `ZMod 2` -/

/-- The $j$-th binary digit $e_j(n) = \lfloor n / 2^j \rfloor \bmod 2$ in $\mathrm{ZMod}\ 2$. -/
def natBit (n j : ℕ) : ZMod 2 :=
  (((n / 2 ^ j) % 2 : ℕ) : ZMod 2)

/-- Definitional expansion of `natBit`. -/
theorem natBit_def (n j : ℕ) : natBit n j = (((n / 2 ^ j) % 2 : ℕ) : ZMod 2) :=
  rfl

@[simp, grind =]
theorem natBit_zero (j : ℕ) : natBit 0 j = 0 := by
  simp [natBit_def]

@[simp, grind =]
theorem natBit_val (n j : ℕ) : (natBit n j).val = (n / 2 ^ j) % 2 := by
  rw [natBit_def, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ Nat.zero_lt_two)]

private lemma natBit_cast_val (n j : ℕ) : ((natBit n j).val : ZMod 2) = natBit n j :=
  ZMod.natCast_zmod_val _

/-- If $n < 2^K$, then $\sum_{j=0}^{K-1} e_j(n) \cdot 2^j = n$. -/
theorem sum_natBit_val_mul_two_pow {n K : ℕ} (hn : n < 2 ^ K) :
    ∑ j ∈ Finset.range K, (natBit n j).val * 2 ^ j = n := by
  induction K generalizing n with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hn
    simp [hn]
  | succ K ih =>
    rw [Finset.sum_range_succ']
    have hlow : (natBit n 0).val * 2 ^ 0 = n % 2 := by simp
    have hdiv : n / 2 < 2 ^ K := by rw [pow_succ'] at hn; omega
    have hshift : ∑ j ∈ Finset.range K, (natBit n (j + 1)).val * 2 ^ (j + 1) =
        2 * ∑ j ∈ Finset.range K, (natBit (n / 2) j).val * 2 ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hbit : natBit n (j + 1) = natBit (n / 2) j := by
        rw [natBit_def, natBit_def, pow_succ', Nat.div_div_eq_div_mul]
      rw [hbit, pow_succ']
      ring
    rw [hshift, ih hdiv, hlow]
    omega

private lemma nat_div_two_pow_mod_two_of_lt {n K j : ℕ} (hj : j < K) :
    (n / 2 ^ j) % 2 = ((n % 2 ^ K) / 2 ^ j) % 2 := by
  have hK : K = j + (K - j) := by omega
  have hKj : 1 ≤ K - j := by omega
  have hpow : 2 ^ K = 2 ^ j * 2 ^ (K - j) := by conv_lhs => rw [hK, pow_add]
  have hdiv : n = 2 ^ j * (2 ^ (K - j) * (n / 2 ^ K)) + n % 2 ^ K := by
    have hd := Nat.div_add_mod' n (2 ^ K)
    rw [hpow] at hd
    calc n = n / (2 ^ j * 2 ^ (K - j)) * (2 ^ j * 2 ^ (K - j)) + n % (2 ^ j * 2 ^ (K - j)) :=
          hd.symm
      _ = 2 ^ j * (2 ^ (K - j) * (n / 2 ^ K)) + n % 2 ^ K := by rw [hpow]; ring
  have hdvd : 2 ∣ 2 ^ (K - j) := dvd_pow_self 2 (by omega)
  rcases hdvd with ⟨q, hq⟩
  conv_lhs =>
    rw [hdiv, Nat.mul_add_div (Nat.two_pow_pos j), hq, mul_assoc, Nat.mul_add_mod]

/-- Bit equality on $[0, K)$ depends only on the residue modulo $2^K$. -/
theorem natBit_eq_of_modEq {n m K : ℕ} (h : n % 2 ^ K = m % 2 ^ K) {j : ℕ} (hj : j < K) :
    natBit n j = natBit m j := by
  rw [natBit_def, natBit_def]
  rw [nat_div_two_pow_mod_two_of_lt hj (n := n), nat_div_two_pow_mod_two_of_lt hj (n := m), h]

/-- Bit equality for $j < K$ implies equality when $n, m < 2^K$. -/
theorem eq_of_forall_natBit_eq {n m K : ℕ} (hn : n < 2 ^ K) (hm : m < 2 ^ K)
    (h : ∀ j < K, natBit n j = natBit m j) : n = m := by
  rw [← sum_natBit_val_mul_two_pow hn, ← sum_natBit_val_mul_two_pow hm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [h j (Finset.mem_range.mp hj)]

/-- Shifting index by `s` corresponds to dividing by $2^s$:
`natBit (n / 2 ^ s) j = natBit n (s + j)`. -/
theorem natBit_div_two_pow (n s j : ℕ) : natBit (n / 2 ^ s) j = natBit n (s + j) := by
  rw [natBit_def, natBit_def, Nat.div_div_eq_div_mul, pow_add]

/-- For `low < 2 ^ t`, bits below `t` of `B * 2 ^ t + low` equal those of `low`. -/
theorem natBit_mul_add_lt {B t low j : ℕ} (hlow : low < 2 ^ t) (hj : j < t) :
    natBit (B * 2 ^ t + low) j = natBit low j := by
  refine natBit_eq_of_modEq ?_ hj
  rw [Nat.mul_add_mod_of_lt hlow, Nat.mod_eq_of_lt hlow]

/-- For `low < 2 ^ t`, bit `t + u` of `B * 2 ^ t + low` equals bit `u` of `B`. -/
theorem natBit_mul_add_add {B t low u : ℕ} (hlow : low < 2 ^ t) :
    natBit (B * 2 ^ t + low) (t + u) = natBit B u := by
  rw [← natBit_div_two_pow, mul_comm B, Nat.mul_add_div (Nat.two_pow_pos t),
    Nat.div_eq_of_lt hlow, add_zero]

/-- Little-endian $\mathrm{ZMod}\ 2$ bit vector `(e_0(n), ..., e_{len-1}(n))`. -/
def natLittleBits (len n : ℕ) : Fin len → ZMod 2 :=
  fun j ↦ natBit n j.val

theorem natLittleBits_def (len n : ℕ) :
    natLittleBits len n = fun j ↦ natBit n j.val :=
  rfl

@[simp, grind =]
theorem natLittleBits_apply (len n : ℕ) (j : Fin len) :
    natLittleBits len n j = natBit n j.val :=
  rfl

/-- Big-endian $\mathrm{ZMod}\ 2$ bit vector `(u_{len-1}, ..., u_0)` of $u$. -/
def natBigBits (len u : ℕ) : Fin len → ZMod 2 :=
  fun r ↦ (((u / 2 ^ (len - 1 - r.val)) % 2 : ℕ) : ZMod 2)

theorem natBigBits_def (len u : ℕ) :
    natBigBits len u = fun r ↦ (((u / 2 ^ (len - 1 - r.val)) % 2 : ℕ) : ZMod 2) :=
  rfl

@[simp, grind =]
theorem natBigBits_apply (len u : ℕ) (r : Fin len) :
    natBigBits len u r = (((u / 2 ^ (len - 1 - r.val)) % 2 : ℕ) : ZMod 2) :=
  rfl

/-- `natBigBits len u r` equals `natBit u (len - 1 - r.val)`. -/
theorem natBigBits_eq_natBit (len u : ℕ) (r : Fin len) :
    natBigBits len u r = natBit u (len - 1 - r.val) :=
  rfl

private lemma sum_range_two_pow (len : ℕ) : ∑ j ∈ Finset.range len, 2 ^ j = 2 ^ len - 1 := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [Finset.sum_range_succ, ih, pow_succ']
    have hpos : 0 < 2 ^ len := Nat.two_pow_pos len
    omega

/-- Little-endian binary evaluation of a length-`len` vector over $\mathrm{ZMod}\ 2$ is strictly
less than $2^{\mathrm{len}}$. -/
theorem sum_fin_val_mul_two_pow_lt {len : ℕ} (v : Fin len → ZMod 2) :
    ∑ j : Fin len, (v j).val * 2 ^ j.val < 2 ^ len := by
  have hle : ∀ j : Fin len, (v j).val * 2 ^ j.val ≤ 2 ^ j.val := fun j ↦ by
    have hv : (v j).val ≤ 1 := by have := ZMod.val_lt (v j); omega
    simpa using Nat.mul_le_mul_right (2 ^ j.val) hv
  have hsum_le : ∑ j : Fin len, (v j).val * 2 ^ j.val ≤ ∑ j : Fin len, 2 ^ j.val :=
    Finset.sum_le_sum fun j _ ↦ hle j
  have hgeom : ∑ j : Fin len, 2 ^ j.val = 2 ^ len - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ 2 ^ j)]
    exact sum_range_two_pow len
  have hpos : 0 < 2 ^ len := Nat.two_pow_pos len
  omega

private lemma div_two_pow_mod_two_sum_fin {len : ℕ} (c : Fin len → ZMod 2) (k : Fin len) :
    (∑ i : Fin len, (c i).val * 2 ^ i.val) / 2 ^ k.val % 2 = (c k).val := by
  have hsplit : ∑ i : Fin len, (c i).val * 2 ^ i.val =
      (∑ i ∈ Finset.univ.filter (fun i : Fin len ↦ i.val < k.val), (c i).val * 2 ^ i.val) +
      (c k).val * 2 ^ k.val +
      ∑ i ∈ Finset.univ.filter (fun i : Fin len ↦ k.val < i.val), (c i).val * 2 ^ i.val := by
    have hdisj2 : Disjoint
        (insert k (Finset.univ.filter (fun i : Fin len ↦ i.val < k.val)))
        (Finset.univ.filter (fun i : Fin len ↦ k.val < i.val)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      rcases hx1 with rfl | hx1 <;> omega
    have huniv : Finset.univ =
        insert k (Finset.univ.filter (fun i : Fin len ↦ i.val < k.val)) ∪
        Finset.univ.filter (fun i : Fin len ↦ k.val < i.val) := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_filter,
        true_and, true_iff]
      rcases lt_trichotomy x.val k.val with h1 | h2 | h3
      · exact Or.inl (Or.inr h1)
      · exact Or.inl (Or.inl (Fin.ext h2))
      · exact Or.inr h3
    conv_lhs =>
      rw [huniv, Finset.sum_union hdisj2, Finset.sum_insert (by simp)]
    ring
  have hlt_pow :
      ∑ i ∈ Finset.univ.filter (fun i : Fin len ↦ i.val < k.val), (c i).val * 2 ^ i.val <
        2 ^ k.val := by
    have hsub :
        ∑ i ∈ Finset.univ.filter (fun i : Fin len ↦ i.val < k.val), (c i).val * 2 ^ i.val ≤
        ∑ i ∈ Finset.range k.val, 2 ^ i := by
      have hinj_sum :
          ∑ i ∈ Finset.univ.filter (fun i : Fin len ↦ i.val < k.val), (c i).val * 2 ^ i.val ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin len ↦ i.val < k.val), 2 ^ i.val :=
        Finset.sum_le_sum fun i _ ↦ by
          have hc : (c i).val ≤ 1 := by have := ZMod.val_lt (c i); omega
          simpa using Nat.mul_le_mul_right (2 ^ i.val) hc
      refine hinj_sum.trans_eq ?_
      refine Finset.sum_bij (fun i _ ↦ i.val) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_ (fun _ _ ↦ rfl)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr hi
      · intro m hm
        have hml : m < k.val := Finset.mem_range.mp hm
        refine ⟨⟨m, hml.trans k.isLt⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hml
    rw [sum_range_two_pow] at hsub
    have hpos : 0 < 2 ^ k.val := Nat.two_pow_pos _
    omega
  have hdvd_hi : 2 ^ (k.val + 1) ∣
      ∑ i ∈ Finset.univ.filter (fun i : Fin len ↦ k.val < i.val), (c i).val * 2 ^ i.val := by
    refine Finset.dvd_sum fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega)) _
  rcases hdvd_hi with ⟨q, hq⟩
  have hpow_succ : 2 ^ (k.val + 1) = 2 ^ k.val * 2 := by rw [pow_succ]
  rw [hsplit, hq, hpow_succ]
  have heq_sum :
      (∑ i ∈ Finset.univ.filter (fun i : Fin len ↦ i.val < k.val), (c i).val * 2 ^ i.val) +
      (c k).val * 2 ^ k.val + 2 ^ k.val * 2 * q =
      2 ^ k.val * ((c k).val + 2 * q) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin len ↦ i.val < k.val), (c i).val * 2 ^ i.val := by
    ring
  rw [heq_sum, Nat.mul_add_div (Nat.two_pow_pos k.val), Nat.div_eq_of_lt hlt_pow, add_zero,
    add_comm, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (ZMod.val_lt _)

/-- Canonical bijection from `Fin (2 ^ len)` to `Fin len → ZMod 2` via little-endian bits. -/
def natLittleBitsEquiv (len : ℕ) : Fin (2 ^ len) ≃ (Fin len → ZMod 2) where
  toFun n := natLittleBits len n.val
  invFun v := ⟨∑ j : Fin len, (v j).val * 2 ^ j.val, sum_fin_val_mul_two_pow_lt v⟩
  left_inv n := by
    refine Fin.ext ?_
    dsimp only
    simp only [natLittleBits_apply]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (natBit n.val j).val * 2 ^ j)]
    exact sum_natBit_val_mul_two_pow n.isLt
  right_inv v := by
    funext k
    dsimp only
    rw [natLittleBits_apply, natBit_def]
    exact ZMod.val_injective 2 (by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ Nat.zero_lt_two)]
      exact div_two_pow_mod_two_sum_fin v k)

@[simp, grind =]
theorem natLittleBitsEquiv_apply (len : ℕ) (n : Fin (2 ^ len)) :
    natLittleBitsEquiv len n = natLittleBits len n.val :=
  rfl

/-- Bijection of `natLittleBits len` on `Fin (2 ^ len)`. -/
theorem bijective_natLittleBits (len : ℕ) :
    Function.Bijective (fun n : Fin (2 ^ len) ↦ natLittleBits len n.val) :=
  (natLittleBitsEquiv len).bijective

/-- Canonical bijection from `Fin (2 ^ len)` to `Fin len → ZMod 2` via big-endian bits. -/
def natBigBitsEquiv (len : ℕ) : Fin (2 ^ len) ≃ (Fin len → ZMod 2) :=
  (natLittleBitsEquiv len).trans (Equiv.piCongrLeft (fun _ ↦ ZMod 2) Fin.revPerm)

@[simp, grind =]
theorem natBigBitsEquiv_apply (len : ℕ) (n : Fin (2 ^ len)) :
    natBigBitsEquiv len n = natBigBits len n.val := by
  funext r
  simp only [natBigBitsEquiv, Equiv.trans_apply, natLittleBitsEquiv_apply,
    Equiv.piCongrLeft_apply]
  have hrev : (Fin.rev r).val = len - 1 - r.val := by
    rw [Fin.val_rev]
    omega
  rw [eq_rec_constant, show Fin.revPerm.symm r = Fin.rev r from rfl,
    natLittleBits_apply, natBit_def, natBigBits_apply, hrev]

/-- Bijection of `natBigBits len` on `Fin (2 ^ len)`. -/
theorem bijective_natBigBits (len : ℕ) :
    Function.Bijective (fun n : Fin (2 ^ len) ↦ natBigBits len n.val) := by
  have hfun : (fun n : Fin (2 ^ len) ↦ natBigBits len n.val) = natBigBitsEquiv len := by
    funext n; exact (natBigBitsEquiv_apply len n).symm
  rw [hfun]
  exact (natBigBitsEquiv len).bijective

/-- For `Even u` and `1 ≤ len`, the last coordinate of `natBigBits len u` is `0`. -/
theorem natBigBits_last_of_even {len u : ℕ} (hlen : 1 ≤ len) (hu : Even u) :
    natBigBits len u ⟨len - 1, Nat.sub_one_lt_of_lt hlen⟩ = 0 := by
  simp only [natBigBits_apply, Nat.sub_self, pow_zero, Nat.div_one]
  rw [Nat.even_iff.mp hu]
  rfl

/-- For `Even u` and `1 ≤ len`, `natBigBits len (u + 1)` flips only the last coordinate to `1`. -/
theorem natBigBits_add_one_of_even {len u : ℕ} (hlen : 1 ≤ len) (hu : Even u) (r : Fin len) :
    natBigBits len (u + 1) r = if r.val = len - 1 then 1 else natBigBits len u r := by
  have hmod : u % 2 = 0 := Nat.even_iff.mp hu
  by_cases hr : r.val = len - 1
  · simp only [hr, ↓reduceIte, natBigBits_apply, Nat.sub_self, pow_zero, Nat.div_one]
    have h1 : (u + 1) % 2 = 1 := by omega
    rw [h1]
    rfl
  · simp only [hr, ↓reduceIte, natBigBits_apply]
    have hexp : 1 ≤ len - 1 - r.val := by omega
    have hpow : 2 ^ (len - 1 - r.val) = 2 * 2 ^ (len - 1 - r.val - 1) := by
      conv_lhs => rw [show len - 1 - r.val = (len - 1 - r.val - 1) + 1 by omega, pow_succ']
    have hdiv1 : (u + 1) / 2 = u / 2 := by omega
    have hdiv : (u + 1) / 2 ^ (len - 1 - r.val) = u / 2 ^ (len - 1 - r.val) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv1]
    rw [hdiv]

/-! ### 3. Construction of Levin's digit sequence and `levinNumber` -/

/-- The subblock digit $d_k(n) \in \{0, 1\}$ inside block $\mathcal{A}_m$:
$d_k(n) = \sum_{j = 0}^{2^m - 1} p_{k, j} e_j(n) \pmod 2$. -/
def levinSubblockDigit (m k n : ℕ) : Fin 2 :=
  ⟨(∑ j ∈ Finset.range (2 ^ m), pascalEntry k j * natBit n j).val, ZMod.val_lt _⟩

theorem levinSubblockDigit_def (m k n : ℕ) :
    levinSubblockDigit m k n =
      ⟨(∑ j ∈ Finset.range (2 ^ m), pascalEntry k j * natBit n j).val, ZMod.val_lt _⟩ :=
  rfl

@[simp, grind =]
theorem levinSubblockDigit_val_zmod (m k n : ℕ) :
    ((levinSubblockDigit m k n : ℕ) : ZMod 2) =
      ∑ j ∈ Finset.range (2 ^ m), pascalEntry k j * natBit n j := by
  simp [levinSubblockDigit_def]

@[simp, grind =]
theorem levinSubblockDigit_zero (m k : ℕ) : levinSubblockDigit m k 0 = 0 := by
  simp [levinSubblockDigit_def]

/-- Every natural-number position `s` precedes `levinBlockStart (m + 1)` for some `m`. -/
theorem exists_lt_levinBlockStart_succ (s : ℕ) :
    ∃ m : ℕ, s < levinBlockStart (m + 1) := by
  refine ⟨s + 1, ?_⟩
  have h := sub_one_le_levinBlockStart (show 1 ≤ s + 2 by omega)
  have hadd : s + 1 + 1 = s + 2 := by omega
  rw [hadd]
  omega

/-- Block index `m ≥ 1` containing position `s`
(`levinBlockStart m ≤ s < levinBlockStart (m + 1)`). -/
noncomputable def levinBlockIndex (s : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_lt_levinBlockStart_succ s)

/-- The block index of any position `s` is at least `1`. -/
theorem one_le_levinBlockIndex (s : ℕ) : 1 ≤ levinBlockIndex s := by
  classical
  have hspec : s < levinBlockStart (levinBlockIndex s + 1) := by
    simpa [levinBlockIndex] using Nat.find_spec (exists_lt_levinBlockStart_succ s)
  by_contra h0
  have hzero : levinBlockIndex s = 0 := by omega
  rw [hzero, zero_add, levinBlockStart_one] at hspec
  omega

/-- Every position `s` lies at or after the start of its block `levinBlockIndex s`. -/
theorem levinBlockStart_le_of_index (s : ℕ) :
    levinBlockStart (levinBlockIndex s) ≤ s := by
  classical
  have hpos : 1 ≤ levinBlockIndex s := one_le_levinBlockIndex s
  have hlt : levinBlockIndex s - 1 < Nat.find (exists_lt_levinBlockStart_succ s) := by
    change levinBlockIndex s - 1 < levinBlockIndex s
    omega
  have hmin := Nat.find_min (exists_lt_levinBlockStart_succ s) hlt
  have heq : levinBlockIndex s - 1 + 1 = levinBlockIndex s := Nat.sub_add_cancel hpos
  rw [heq] at hmin
  exact Nat.le_of_not_lt hmin

/-- Every position `s` precedes the start of block `levinBlockIndex s + 1`. -/
theorem lt_levinBlockStart_succ_of_index (s : ℕ) :
    s < levinBlockStart (levinBlockIndex s + 1) := by
  classical
  simpa [levinBlockIndex] using Nat.find_spec (exists_lt_levinBlockStart_succ s)

private lemma levinBlockIndex_eq_of_mem {s m : ℕ} (hm : 1 ≤ m)
    (hlo : levinBlockStart m ≤ s) (hhi : s < levinBlockStart (m + 1)) :
    levinBlockIndex s = m := by
  have h1 : levinBlockIndex s ≤ m := by
    by_contra hgt
    have hle : m + 1 ≤ levinBlockIndex s := by omega
    have hstart := levinBlockStart_le_of_le (by omega) hle
    have hs := levinBlockStart_le_of_index s
    omega
  have h2 : m ≤ levinBlockIndex s := by
    by_contra hlt
    have hle : levinBlockIndex s + 1 ≤ m := by omega
    have hstart := levinBlockStart_le_of_le (by omega) hle
    have hs := lt_levinBlockStart_succ_of_index s
    omega
  omega

/-- The $0$-indexed base-$2$ digit sequence $(\alpha_{s+1})_{s \ge 0}$ of Levin's normal number. -/
noncomputable def levinDigits (s : ℕ) : Fin 2 :=
  let m := levinBlockIndex s
  let offset := s - levinBlockStart m
  levinSubblockDigit m (offset % 2 ^ m) (offset / 2 ^ m)

theorem levinDigits_def (s : ℕ) :
    levinDigits s =
      let m := levinBlockIndex s
      let offset := s - levinBlockStart m
      levinSubblockDigit m (offset % 2 ^ m) (offset / 2 ^ m) :=
  rfl

/-- Inside block $\mathcal{A}_m$ (`1 ≤ m`, `n < 2 ^ (2 ^ m)`, `k < 2 ^ m`),
`levinDigits (n_m + 2 ^ m * n + k) = d_k(n)`. -/
theorem levinDigits_block_eq {m n k : ℕ} (hm : 1 ≤ m) (hn : n < 2 ^ (2 ^ m)) (hk : k < 2 ^ m) :
    levinDigits (levinBlockStart m + 2 ^ m * n + k) = levinSubblockDigit m k n := by
  have hbound : 2 ^ m * n + k < levinBlockLen m := by
    rw [levinBlockLen_def]
    have h1 : 2 ^ m * n + k < 2 ^ m * n + 2 ^ m := by omega
    have h2 : 2 ^ m * n + 2 ^ m = 2 ^ m * (n + 1) := by ring
    have h3 : 2 ^ m * (n + 1) ≤ 2 ^ m * 2 ^ (2 ^ m) := Nat.mul_le_mul_left _ hn
    omega
  have hlo : levinBlockStart m ≤ levinBlockStart m + 2 ^ m * n + k := by omega
  have hhi : levinBlockStart m + 2 ^ m * n + k < levinBlockStart (m + 1) := by
    rw [levinBlockStart_succ hm]
    omega
  have hidx : levinBlockIndex (levinBlockStart m + 2 ^ m * n + k) = m :=
    levinBlockIndex_eq_of_mem hm hlo hhi
  rw [levinDigits_def]
  dsimp only
  rw [hidx]
  have hoff : levinBlockStart m + 2 ^ m * n + k - levinBlockStart m = 2 ^ m * n + k := by omega
  rw [hoff]
  have hmod : (2 ^ m * n + k) % 2 ^ m = k := by
    rw [mul_comm (2 ^ m) n, Nat.mul_add_mod_of_lt hk]
  have hdiv : (2 ^ m * n + k) / 2 ^ m = n := by
    rw [Nat.mul_add_div (Nat.two_pow_pos m), Nat.div_eq_of_lt hk, add_zero]
  rw [hmod, hdiv]

/-- At the start of every block $\mathcal{A}_m$ ($m \ge 1$),
`levinDigits (levinBlockStart m) = 0`. -/
@[simp]
theorem levinDigits_blockStart {m : ℕ} (hm : 1 ≤ m) :
    levinDigits (levinBlockStart m) = 0 := by
  have h := levinDigits_block_eq (n := 0) (k := 0) hm (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  simpa using h

/-- `levinDigits` is a proper base-$2$ digit sequence. -/
theorem isProperDigits_levinDigits : Real.IsProperDigits levinDigits := by
  rw [Real.isProperDigits_iff]
  intro N
  refine ⟨levinBlockStart (N + 1), ?_, ?_⟩
  · have h := sub_one_le_levinBlockStart (show 1 ≤ N + 1 by omega)
    omega
  · rw [levinDigits_blockStart (by omega)]
    decide

/-- Levin's normal number $\alpha \in [0, 1)$ in base $2$. -/
noncomputable def levinNumber : ℝ :=
  Real.ofDigits levinDigits

theorem levinNumber_def : levinNumber = Real.ofDigits levinDigits :=
  rfl

/-- Levin's number $\alpha$ lies in $[0, 1)$. -/
theorem levinNumber_mem_Ico : levinNumber ∈ Set.Ico (0 : ℝ) 1 :=
  isProperDigits_levinDigits.ofDigits_mem_Ico one_lt_two

/-- The greedy binary digits of `levinNumber` coincide with `levinDigits`. -/
theorem digits_levinNumber : Real.digits levinNumber 2 = levinDigits :=
  Real.digits_ofDigits_of_isProperDigits one_lt_two isProperDigits_levinDigits

/-- Shift conjugacy for Levin's number:
$\{2^r \alpha\} = \mathrm{ofDigits}(j \mapsto \alpha_{r+j+1})$. -/
theorem fract_two_pow_mul_levinNumber (r : ℕ) :
    Int.fract ((2 : ℝ) ^ r * levinNumber) = Real.ofDigits (fun j ↦ levinDigits (r + j)) := by
  have h := Real.fract_pow_mul_ofDigits (b := 2) one_lt_two isProperDigits_levinDigits r
  rw [← levinNumber_def] at h
  push_cast at h
  rw [h]
  congr 1
  ext j
  rw [add_comm]

private theorem fract_two_pow_mul_levinNumber_shift (r : ℕ) :
    Int.fract ((2 : ℝ) ^ r * levinNumber) = Real.ofDigits (fun j ↦ levinDigits (j + r)) := by
  rw [fract_two_pow_mul_levinNumber]
  congr 1
  ext j
  rw [add_comm]

/-- Membership of $\{2^r \alpha\}$ in the dyadic cell $[c / 2^i, (c + 1) / 2^i)$ characterized by
the big-endian value of the next $i$ digits. -/
theorem fract_two_pow_mul_levinNumber_mem_dyadic_iff (r i c : ℕ) :
    Int.fract ((2 : ℝ) ^ r * levinNumber) ∈
        Set.Ico ((c : ℝ) / (2 : ℝ) ^ i) (((c : ℝ) + 1) / (2 : ℝ) ^ i) ↔
      ∑ j ∈ Finset.range i, (levinDigits (r + j) : ℕ) * 2 ^ (i - 1 - j) = c := by
  rw [fract_two_pow_mul_levinNumber_shift r]
  have hiff := ofDigits_mem_dyadic_iff (a := fun j ↦ levinDigits (j + r))
    (Real.isProperDigits_shift_iff.mpr isProperDigits_levinDigits) i c
  simpa only [Nat.add_comm] using hiff

/-- Strict inequality $\{2^r \alpha\} < C / 2^i$ characterized by the big-endian value of the next
$i$ digits. -/
theorem fract_two_pow_mul_levinNumber_lt_dyadic_iff (r i C : ℕ) :
    Int.fract ((2 : ℝ) ^ r * levinNumber) < (C : ℝ) / (2 : ℝ) ^ i ↔
      ∑ j ∈ Finset.range i, (levinDigits (r + j) : ℕ) * 2 ^ (i - 1 - j) < C := by
  rw [fract_two_pow_mul_levinNumber_shift r]
  have hiff := ofDigits_lt_dyadic_iff (a := fun j ↦ levinDigits (j + r))
    (Real.isProperDigits_shift_iff.mpr isProperDigits_levinDigits) i C
  simpa only [Nat.add_comm] using hiff

/-! ### 4. Case-1 linear system equivalence and half-dyadic cell split -/

private lemma levinSubblockDigit_eq_mulVec_add_mulVec {m k t B low : ℕ}
    (ht : t ≤ 2 ^ m) (hlow : low < 2 ^ t) :
    ((levinSubblockDigit m k (B * 2 ^ t + low) : ℕ) : ZMod 2) =
      ∑ j : Fin t, pascalEntry k j.val * natLittleBits t low j +
      ∑ u : Fin (2 ^ m - t), pascalEntry k (t + u.val) * natLittleBits (2 ^ m - t) B u := by
  rw [levinSubblockDigit_val_zmod]
  have hsplit : 2 ^ m = t + (2 ^ m - t) := by omega
  conv_lhs =>
    rw [hsplit, Finset.sum_range_add]
  congr 1
  · rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [natLittleBits_apply, natBit_mul_add_lt hlow j.isLt]
  · rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [natLittleBits_apply, natBit_mul_add_add hlow]

private lemma sum_rev_zmod_val_eq {t : ℕ} (d : Fin t → Fin 2) :
    ∑ i : Fin t, (((d (Fin.rev i) : ℕ) : ZMod 2)).val * 2 ^ i.val =
      ∑ i : Fin t, (d i : ℕ) * 2 ^ (t - 1 - i.val) := by
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_
  have hrev_val : (Fin.rev i).val = t - 1 - i.val := by rw [Fin.val_rev]; omega
  have hval : (((d (Fin.rev i) : ℕ) : ZMod 2)).val = (d (Fin.rev i) : ℕ) := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (d (Fin.rev i)).isLt]
  simp only [Fin.revPerm_apply]
  rw [hval, show t - 1 - (Fin.rev i).val = i.val by omega]

private lemma sum_bigEndian_fin_div_two_pow_mod_two {t : ℕ} (d : Fin t → Fin 2) (r : Fin t) :
    (∑ i : Fin t, (d i : ℕ) * 2 ^ (t - 1 - i.val)) / 2 ^ (t - 1 - r.val) % 2 = (d r : ℕ) := by
  let v : Fin t → ZMod 2 := fun i ↦ ((d (Fin.rev i) : ℕ) : ZMod 2)
  rw [← sum_rev_zmod_val_eq d]
  have hrev_r : (Fin.rev r).val = t - 1 - r.val := by rw [Fin.val_rev]; omega
  rw [← hrev_r, div_two_pow_mod_two_sum_fin v (Fin.rev r)]
  dsimp [v]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (d (Fin.rev (Fin.rev r))).isLt, Fin.rev_rev]

private lemma sum_bigEndian_fin_lt {t : ℕ} (d : Fin t → Fin 2) :
    ∑ i : Fin t, (d i : ℕ) * 2 ^ (t - 1 - i.val) < 2 ^ t := by
  rw [← sum_rev_zmod_val_eq d]
  exact sum_fin_val_mul_two_pow_lt (fun i ↦ ((d (Fin.rev i) : ℕ) : ZMod 2))

private lemma sum_digits_block_eq_natBigBits_iff {m t k B low u : ℕ}
    (hm : 1 ≤ m) (hk : k + t ≤ 2 ^ m) (hB : B < 2 ^ (2 ^ m - t))
    (hlow : low < 2 ^ t) (hu : u < 2 ^ t) :
    (∑ j ∈ Finset.range t,
        (levinDigits (levinBlockStart m + 2 ^ m * (B * 2 ^ t + low) + k + j) : ℕ) *
          2 ^ (t - 1 - j)) = u ↔
      pascalBlockA k t *ᵥ natLittleBits t low +
        pascalBlockB m k t *ᵥ natLittleBits (2 ^ m - t) B = natBigBits t u := by
  have hn_lt : B * 2 ^ t + low < 2 ^ (2 ^ m) := by
    have hpow : 2 ^ (2 ^ m) = 2 ^ (2 ^ m - t) * 2 ^ t := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    calc B * 2 ^ t + low < B * 2 ^ t + 2 ^ t := by omega
      _ = (B + 1) * 2 ^ t := by ring
      _ ≤ 2 ^ (2 ^ m - t) * 2 ^ t := Nat.mul_le_mul_right _ hB
      _ = 2 ^ (2 ^ m) := hpow.symm
  have hdigit (j : Fin t) :
      levinDigits (levinBlockStart m + 2 ^ m * (B * 2 ^ t + low) + k + j.val) =
        levinSubblockDigit m (k + j.val) (B * 2 ^ t + low) := by
    rw [add_assoc (levinBlockStart m + 2 ^ m * (B * 2 ^ t + low)) k j.val]
    exact levinDigits_block_eq hm hn_lt (by omega)
  let d : Fin t → Fin 2 := fun r ↦ levinSubblockDigit m (k + r.val) (B * 2 ^ t + low)
  have hbig_sum :
      (∑ j ∈ Finset.range t,
          (levinDigits (levinBlockStart m + 2 ^ m * (B * 2 ^ t + low) + k + j) : ℕ) *
            2 ^ (t - 1 - j)) =
        ∑ r : Fin t, (d r : ℕ) * 2 ^ (t - 1 - r.val) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hdigit r]
  rw [hbig_sum]
  constructor
  · intro heq
    funext r
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, pascalBlockA_apply, pascalBlockB_apply]
    rw [← levinSubblockDigit_eq_mulVec_add_mulVec (k := k + r.val) (by omega) hlow]
    rw [natBigBits_eq_natBit, natBit_def, ← heq, sum_bigEndian_fin_div_two_pow_mod_two d r]
  · intro hvec
    refine eq_of_forall_natBit_eq (sum_bigEndian_fin_lt d) hu fun j hj ↦ ?_
    let r : Fin t := ⟨t - 1 - j, by omega⟩
    have hrj : t - 1 - r.val = j := by dsimp [r]; omega
    have hrow := congrFun hvec r
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, pascalBlockA_apply, pascalBlockB_apply,
      natBigBits_apply] at hrow
    rw [← levinSubblockDigit_eq_mulVec_add_mulVec (k := k + r.val) (by omega) hlow] at hrow
    have hdiv := sum_bigEndian_fin_div_two_pow_mod_two d r
    rw [hrj] at hdiv
    rw [natBit_def, hdiv, natBit_def, ← hrj]
    have hlt2 : (d r : ℕ) < 2 := (d r).isLt
    have hval_lhs : (((d r : ℕ) : ZMod 2)).val = (d r : ℕ) := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt2]
    have hval_rhs : (((u / 2 ^ (t - 1 - r.val) % 2 : ℕ) : ZMod 2)).val =
        (u / 2 ^ (t - 1 - r.val)) % 2 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ Nat.zero_lt_two)]
    have hval_eq := congrArg ZMod.val hrow
    rw [hval_lhs, hval_rhs] at hval_eq
    exact congrArg (fun x : ℕ ↦ (x : ZMod 2)) hval_eq

/-- Non-wrapping linear-system characterization of membership in $[u / 2^t, (u + 1) / 2^t)$ when
$k + t \le 2^m$. -/
theorem fract_block_mem_dyadic_iff_mulVec {m t k B low u : ℕ}
    (hm : 1 ≤ m) (hk : k + t ≤ 2 ^ m) (hB : B < 2 ^ (2 ^ m - t))
    (hlow : low < 2 ^ t) (hu : u < 2 ^ t) :
    Int.fract ((2 : ℝ) ^ (levinBlockStart m + 2 ^ m * (B * 2 ^ t + low) + k) * levinNumber) ∈
        Set.Ico ((u : ℝ) / (2 : ℝ) ^ t) (((u : ℝ) + 1) / (2 : ℝ) ^ t) ↔
      pascalBlockA k t *ᵥ natLittleBits t low +
        pascalBlockB m k t *ᵥ natLittleBits (2 ^ m - t) B = natBigBits t u := by
  rw [fract_two_pow_mul_levinNumber_mem_dyadic_iff]
  simpa only [add_assoc] using sum_digits_block_eq_natBigBits_iff hm hk hB hlow hu

/-- Non-wrapping linear-system characterization of membership in the halved dyadic interval
$[u / 2^t + \gamma / 2^{t+1}, u / 2^t + (\gamma + 1) / 2^{t+1})$ when $k + t < 2^m$. -/
theorem fract_block_mem_half_dyadic_iff {m t k B low u : ℕ}
    (hm : 1 ≤ m) (hkt : k + t < 2 ^ m) (hB : B < 2 ^ (2 ^ m - t))
    (hlow : low < 2 ^ t) (hu : u < 2 ^ t) (γ : Fin 2) :
    Int.fract ((2 : ℝ) ^ (levinBlockStart m + 2 ^ m * (B * 2 ^ t + low) + k) * levinNumber) ∈
        Set.Ico ((u : ℝ) / (2 : ℝ) ^ t + (γ.val : ℝ) / (2 : ℝ) ^ (t + 1))
          ((u : ℝ) / (2 : ℝ) ^ t + ((γ.val : ℝ) + 1) / (2 : ℝ) ^ (t + 1)) ↔
      pascalBlockA k t *ᵥ natLittleBits t low +
          pascalBlockB m k t *ᵥ natLittleBits (2 ^ m - t) B = natBigBits t u ∧
        dotProduct (pascalRowC (k + t) t) (natLittleBits t low) +
          dotProduct (pascalRowD m (k + t) t) (natLittleBits (2 ^ m - t) B) =
            (γ.val : ZMod 2) := by
  have hlo_eq : (u : ℝ) / (2 : ℝ) ^ t + (γ.val : ℝ) / (2 : ℝ) ^ (t + 1) =
      ((2 * u + γ.val : ℕ) : ℝ) / (2 : ℝ) ^ (t + 1) := by
    push_cast; rw [pow_succ']; ring
  have hhi_eq : (u : ℝ) / (2 : ℝ) ^ t + ((γ.val : ℝ) + 1) / (2 : ℝ) ^ (t + 1) =
      (((2 * u + γ.val : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (t + 1) := by
    push_cast; rw [pow_succ']; ring
  rw [hlo_eq, hhi_eq, fract_two_pow_mul_levinNumber_mem_dyadic_iff]
  have hn_lt : B * 2 ^ t + low < 2 ^ (2 ^ m) := by
    have hpow : 2 ^ (2 ^ m) = 2 ^ (2 ^ m - t) * 2 ^ t := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    calc B * 2 ^ t + low < B * 2 ^ t + 2 ^ t := by omega
      _ = (B + 1) * 2 ^ t := by ring
      _ ≤ 2 ^ (2 ^ m - t) * 2 ^ t := Nat.mul_le_mul_right _ hB
      _ = 2 ^ (2 ^ m) := hpow.symm
  have hrange_succ :
      (∑ j ∈ Finset.range (t + 1),
          (levinDigits (levinBlockStart m + 2 ^ m * (B * 2 ^ t + low) + k + j) : ℕ) *
            2 ^ ((t + 1) - 1 - j)) =
        2 * (∑ j ∈ Finset.range t,
            (levinDigits (levinBlockStart m + 2 ^ m * (B * 2 ^ t + low) + k + j) : ℕ) *
              2 ^ (t - 1 - j)) +
          (levinDigits (levinBlockStart m + 2 ^ m * (B * 2 ^ t + low) + k + t) : ℕ) := by
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < t := Finset.mem_range.mp hj
    have hexp : t - j = (t - 1 - j) + 1 := by omega
    rw [hexp, pow_succ']
    ring
  have hlast_digit :
      levinDigits (levinBlockStart m + 2 ^ m * (B * 2 ^ t + low) + k + t) =
        levinSubblockDigit m (k + t) (B * 2 ^ t + low) := by
    rw [add_assoc (levinBlockStart m + 2 ^ m * (B * 2 ^ t + low)) k t]
    exact levinDigits_block_eq hm hn_lt hkt
  have hlast_lt : (levinSubblockDigit m (k + t) (B * 2 ^ t + low) : ℕ) < 2 := Fin.isLt _
  have hlast_eq :
      ((levinSubblockDigit m (k + t) (B * 2 ^ t + low) : ℕ) : ZMod 2) =
        dotProduct (pascalRowC (k + t) t) (natLittleBits t low) +
          dotProduct (pascalRowD m (k + t) t) (natLittleBits (2 ^ m - t) B) := by
    rw [levinSubblockDigit_eq_mulVec_add_mulVec (k := k + t) (by omega) hlow]
    simp only [dotProduct, pascalRowC_apply, pascalRowD_apply]
  rw [hrange_succ, hlast_digit]
  have hsum_iff := sum_digits_block_eq_natBigBits_iff hm (by omega : k + t ≤ 2 ^ m) hB hlow hu
  have hγ_lt : γ.val < 2 := γ.isLt
  constructor
  · intro heq
    have hS :
        (∑ j ∈ Finset.range t,
            (levinDigits (levinBlockStart m + 2 ^ m * (B * 2 ^ t + low) + k + j) : ℕ) *
              2 ^ (t - 1 - j)) = u := by
      omega
    have hD : (levinSubblockDigit m (k + t) (B * 2 ^ t + low) : ℕ) = γ.val := by omega
    refine ⟨hsum_iff.mp hS, ?_⟩
    rw [← hlast_eq, hD]
  · rintro ⟨hvec, hdot⟩
    have hS := hsum_iff.mpr hvec
    have hDz : ((levinSubblockDigit m (k + t) (B * 2 ^ t + low) : ℕ) : ZMod 2) =
        (γ.val : ZMod 2) := by
      rw [hlast_eq, hdot]
    have hval_eq := congrArg ZMod.val hDz
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlast_lt, ZMod.val_natCast,
      Nat.mod_eq_of_lt hγ_lt] at hval_eq
    omega

/-! ### 5. Unified dyadic subblock cell-counting (Case 1 and Case 2) -/

private noncomputable def dyadicCellOfOffset (m k B i low : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i,
    (levinDigits (levinBlockStart m + 2 ^ m * (B * 2 ^ i + low) + k + j) : ℕ) * 2 ^ (i - 1 - j)

private lemma dyadicCellOfOffset_lt (m k B i low : ℕ) :
    dyadicCellOfOffset m k B i low < 2 ^ i := by
  let d : Fin i → Fin 2 := fun j ↦
    levinDigits (levinBlockStart m + 2 ^ m * (B * 2 ^ i + low) + k + j.val)
  have heq : dyadicCellOfOffset m k B i low = ∑ j : Fin i, (d j : ℕ) * 2 ^ (i - 1 - j.val) := by
    rw [dyadicCellOfOffset, ← Fin.sum_univ_eq_sum_range]
  rw [heq]
  exact sum_bigEndian_fin_lt d

private lemma fract_block_mem_dyadic_iff_cell {m k B i low c : ℕ} :
    Int.fract ((2 : ℝ) ^ (levinBlockStart m + 2 ^ m * (B * 2 ^ i + low) + k) * levinNumber) ∈
        Set.Ico ((c : ℝ) / (2 : ℝ) ^ i) (((c : ℝ) + 1) / (2 : ℝ) ^ i) ↔
      dyadicCellOfOffset m k B i low = c := by
  rw [fract_two_pow_mul_levinNumber_mem_dyadic_iff]
  simp only [dyadicCellOfOffset, add_assoc]

private lemma fract_block_lt_dyadic_iff_cell {m k B i low C : ℕ} :
    Int.fract ((2 : ℝ) ^ (levinBlockStart m + 2 ^ m * (B * 2 ^ i + low) + k) * levinNumber) <
        (C : ℝ) / (2 : ℝ) ^ i ↔
      dyadicCellOfOffset m k B i low < C := by
  rw [fract_two_pow_mul_levinNumber_lt_dyadic_iff]
  simp only [dyadicCellOfOffset, add_assoc]

private lemma levinBlock_mul_add_lt {m i B low : ℕ} (hi : i ≤ 2 ^ m)
    (hB : B < 2 ^ (2 ^ m - i)) (hlow : low < 2 ^ i) :
    B * 2 ^ i + low < 2 ^ (2 ^ m) := by
  have hpow : 2 ^ (2 ^ m) = 2 ^ (2 ^ m - i) * 2 ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi]
  calc B * 2 ^ i + low < B * 2 ^ i + 2 ^ i := by omega
    _ = (B + 1) * 2 ^ i := by ring
    _ ≤ 2 ^ (2 ^ m - i) * 2 ^ i := Nat.mul_le_mul_right _ hB
    _ = 2 ^ (2 ^ m) := hpow.symm

private lemma dyadicCellOfOffset_bijective_case1 {m k B i : ℕ} (hm : 1 ≤ m)
    (hk : k + i ≤ 2 ^ m) (hB : B < 2 ^ (2 ^ m - i)) :
    Function.Bijective
      (fun low : Fin (2 ^ i) ↦
        (⟨dyadicCellOfOffset m k B i low.val, dyadicCellOfOffset_lt m k B i low.val⟩ :
          Fin (2 ^ i))) := by
  let f : Fin (2 ^ i) → Fin (2 ^ i) := fun low ↦
    ⟨dyadicCellOfOffset m k B i low.val, dyadicCellOfOffset_lt m k B i low.val⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have hcell : dyadicCellOfOffset m k B i a.val = dyadicCellOfOffset m k B i b.val :=
      congrArg Fin.val hab
    set c : ℕ := dyadicCellOfOffset m k B i b.val
    have hc : c < 2 ^ i := dyadicCellOfOffset_lt m k B i b.val
    have ha := (sum_digits_block_eq_natBigBits_iff hm hk hB a.isLt hc).mp (by
      simpa only [dyadicCellOfOffset, add_assoc] using hcell)
    have hcb : (∑ j ∈ Finset.range i,
        (levinDigits (levinBlockStart m + 2 ^ m * (B * 2 ^ i + b.val) + k + j) : ℕ) *
          2 ^ (i - 1 - j)) = c := by
      change (∑ j ∈ Finset.range i,
        (levinDigits (levinBlockStart m + 2 ^ m * (B * 2 ^ i + b.val) + k + j) : ℕ) *
          2 ^ (i - 1 - j)) =
        dyadicCellOfOffset m k B i b.val
      simp only [dyadicCellOfOffset, add_assoc]
    have hb := (sum_digits_block_eq_natBigBits_iff hm hk hB b.isLt hc).mp hcb
    have hmul : pascalBlockA k i *ᵥ natLittleBits i a.val =
        pascalBlockA k i *ᵥ natLittleBits i b.val :=
      add_right_cancel (ha.trans hb.symm)
    have hvec : natLittleBits i a.val = natLittleBits i b.val :=
      ((mulVec_pascalBlockA_eq_iff k i _ _).mp hmul).trans
        ((mulVec_pascalBlockA_eq_iff k i _ _).mp rfl).symm
    exact (bijective_natLittleBits i).injective hvec
  exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩

private lemma mod_eq_of_natLittleBits_eq {s a b : ℕ} (h : natLittleBits s a = natLittleBits s b) :
    a % 2 ^ s = b % 2 ^ s := by
  let a0 : Fin (2 ^ s) := ⟨a % 2 ^ s, Nat.mod_lt _ (Nat.two_pow_pos s)⟩
  let b0 : Fin (2 ^ s) := ⟨b % 2 ^ s, Nat.mod_lt _ (Nat.two_pow_pos s)⟩
  have ha0 : natLittleBits s a0.val = natLittleBits s a := by
    funext j; rw [natLittleBits_apply, natLittleBits_apply]
    exact natBit_eq_of_modEq (Nat.mod_mod a (2 ^ s)) j.isLt
  have hb0 : natLittleBits s b0.val = natLittleBits s b := by
    funext j; rw [natLittleBits_apply, natLittleBits_apply]
    exact natBit_eq_of_modEq (Nat.mod_mod b (2 ^ s)) j.isLt
  exact congrArg Fin.val ((bijective_natLittleBits s).injective (ha0.trans (h.trans hb0.symm)))

private lemma case2SplitBits_inj {i s a b : ℕ} (hsi : s < i) (ha : a < 2 ^ i - 1)
    (hb : b < 2 ^ i - 1) (heq_e : natLittleBits s a = natLittleBits s b)
    (heq_f : (fun w : Fin (i - s) ↦ natBit (a + 1) (s + w.val)) =
      (fun w : Fin (i - s) ↦ natBit (b + 1) (s + w.val))) : a = b := by
  have ha_mod := mod_eq_of_natLittleBits_eq heq_e
  have hpow_i : 2 ^ i = 2 ^ s * 2 ^ (i - s) := by rw [← pow_add, Nat.add_sub_cancel' hsi.le]
  have hpos_s : 0 < 2 ^ s := Nat.two_pow_pos s
  have ha_div_lt : a / 2 ^ s < 2 ^ (i - s) :=
    (Nat.div_lt_iff_lt_mul hpos_s).mpr (by rw [mul_comm, ← hpow_i]; omega)
  have hb_div_lt : b / 2 ^ s < 2 ^ (i - s) :=
    (Nat.div_lt_iff_lt_mul hpos_s).mpr (by rw [mul_comm, ← hpow_i]; omega)
  have ha_div : a / 2 ^ s = b / 2 ^ s := by
    by_cases hfull : a % 2 ^ s = 2 ^ s - 1
    · have hfull_b : b % 2 ^ s = 2 ^ s - 1 := ha_mod.symm.trans hfull
      have hsucc (x : ℕ) (hx : x % 2 ^ s = 2 ^ s - 1) : (x + 1) / 2 ^ s = x / 2 ^ s + 1 := by
        have hdx := Nat.div_add_mod x (2 ^ s)
        have heqx : x + 1 = (x / 2 ^ s + 1) * 2 ^ s := by
          calc x + 1 = 2 ^ s * (x / 2 ^ s) + (x % 2 ^ s + 1) := by linarith
            _ = 2 ^ s * (x / 2 ^ s) + 2 ^ s := by rw [hx, Nat.sub_add_cancel hpos_s]
            _ = (x / 2 ^ s + 1) * 2 ^ s := by ring
        rw [heqx, Nat.mul_div_left _ hpos_s]
      have hx1_lt (x : ℕ) (hx : x < 2 ^ i - 1) : (x + 1) / 2 ^ s < 2 ^ (i - s) :=
        (Nat.div_lt_iff_lt_mul hpos_s).mpr (by rw [mul_comm, ← hpow_i]; omega)
      have heq1 : (a + 1) / 2 ^ s = (b + 1) / 2 ^ s := by
        refine eq_of_forall_natBit_eq (hx1_lt a ha) (hx1_lt b hb) fun w hw ↦ ?_
        rw [natBit_div_two_pow, natBit_div_two_pow]
        exact congrFun heq_f ⟨w, hw⟩
      rw [hsucc a hfull, hsucc b hfull_b] at heq1; omega
    · have hnot_b : b % 2 ^ s ≠ 2 ^ s - 1 := fun h ↦ hfull (ha_mod.trans h)
      have hsame (x : ℕ) (hx : x % 2 ^ s ≠ 2 ^ s - 1) : (x + 1) / 2 ^ s = x / 2 ^ s := by
        have hdx := Nat.div_add_mod x (2 ^ s)
        have hlt : x % 2 ^ s + 1 < 2 ^ s := by have := Nat.mod_lt x hpos_s; omega
        have heqx : x + 1 = 2 ^ s * (x / 2 ^ s) + (x % 2 ^ s + 1) := by omega
        rw [heqx, Nat.mul_add_div hpos_s, Nat.div_eq_of_lt hlt, add_zero]
      have heq1 : (a + 1) / 2 ^ s = (b + 1) / 2 ^ s := by
        refine eq_of_forall_natBit_eq (hsame a hfull ▸ ha_div_lt) (hsame b hnot_b ▸ hb_div_lt)
          fun w hw ↦ ?_
        rw [natBit_div_two_pow, natBit_div_two_pow]
        exact congrFun heq_f ⟨w, hw⟩
      rwa [hsame a hfull, hsame b hnot_b] at heq1
  calc a = 2 ^ s * (a / 2 ^ s) + a % 2 ^ s := (Nat.div_add_mod a (2 ^ s)).symm
    _ = 2 ^ s * (b / 2 ^ s) + b % 2 ^ s := by rw [ha_div, ha_mod]
    _ = b := Nat.div_add_mod b (2 ^ s)

private lemma levinSubblockDigit_case2_top {m k B i s r low : ℕ}
    (hk : k + i > 2 ^ m) (hs : s = 2 ^ m - k) (hi : i ≤ 2 ^ m)
    (hlow : low < 2 ^ i) (hr : r < s) :
    ((levinSubblockDigit m (k + r) (B * 2 ^ i + low) : ℕ) : ZMod 2) =
      (∑ u : Fin s, pascalEntry (k + r) u.val * natLittleBits s low u) +
      ∑ w : Fin (2 ^ m - i), pascalEntry (k + r) (i + w.val) * natLittleBits (2 ^ m - i) B w := by
  have hrs : k + r < 2 ^ m := by omega
  rw [levinSubblockDigit_val_zmod]
  have hsplit1 : 2 ^ m = i + (2 ^ m - i) := by omega
  have hsplit2 : i = s + (i - s) := by omega
  have htop : ∑ j ∈ Finset.range i, pascalEntry (k + r) j * natBit (B * 2 ^ i + low) j =
      ∑ u : Fin s, pascalEntry (k + r) u.val * natLittleBits s low u := by
    have hsplit_i : ∑ j ∈ Finset.range i, pascalEntry (k + r) j * natBit (B * 2 ^ i + low) j =
        (∑ j ∈ Finset.range s, pascalEntry (k + r) j * natBit (B * 2 ^ i + low) j) +
        ∑ j ∈ Finset.range (i - s),
          pascalEntry (k + r) (s + j) * natBit (B * 2 ^ i + low) (s + j) := by
      nth_rw 1 [hsplit2]; rw [Finset.sum_range_add]
    have hmid : ∑ j ∈ Finset.range (i - s),
        pascalEntry (k + r) (s + j) * natBit (B * 2 ^ i + low) (s + j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_lt : j < i - s := Finset.mem_range.mp hj
      rw [pascalEntry_eq_zero_of_two_pow_le_add hrs (by omega) (by omega), zero_mul]
    rw [hsplit_i, hmid, add_zero, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [natLittleBits_apply, natBit_mul_add_lt hlow (by omega)]
  have hbot : ∑ j ∈ Finset.range (2 ^ m - i),
      pascalEntry (k + r) (i + j) * natBit (B * 2 ^ i + low) (i + j) =
      ∑ w : Fin (2 ^ m - i), pascalEntry (k + r) (i + w.val) * natLittleBits (2 ^ m - i) B w := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [natLittleBits_apply, natBit_mul_add_add hlow]
  have hsum : ∑ j ∈ Finset.range (2 ^ m), pascalEntry (k + r) j * natBit (B * 2 ^ i + low) j =
      (∑ j ∈ Finset.range i, pascalEntry (k + r) j * natBit (B * 2 ^ i + low) j) +
      ∑ j ∈ Finset.range (2 ^ m - i),
        pascalEntry (k + r) (i + j) * natBit (B * 2 ^ i + low) (i + j) := by
    nth_rw 1 [hsplit1]; rw [Finset.sum_range_add]
  rw [hsum, htop, hbot]

private lemma levinSubblockDigit_case2_bot {m k B i s v low : ℕ}
    (hs : s = 2 ^ m - k) (hi : i ≤ 2 ^ m) (hs_le : s ≤ i) (hlow : low < 2 ^ i - 1) :
    ((levinSubblockDigit m v (B * 2 ^ i + low + 1) : ℕ) : ZMod 2) =
      (∑ u : Fin s, pascalEntry v u.val * natBit (low + 1) u.val) +
      (∑ w : Fin (i - s), pascalEntry v (s + w.val) * natBit (low + 1) (s + w.val)) +
      ∑ z : Fin (2 ^ m - i), pascalEntry v (i + z.val) * natLittleBits (2 ^ m - i) B z := by
  have hlow1 : low + 1 < 2 ^ i := by omega
  have hadd_eq : B * 2 ^ i + low + 1 = B * 2 ^ i + (low + 1) := by ring
  rw [hadd_eq, levinSubblockDigit_val_zmod]
  have hsplit1 : 2 ^ m = i + (2 ^ m - i) := by omega
  have hsplit2 : i = s + (i - s) := by omega
  have htop : ∑ j ∈ Finset.range i, pascalEntry v j * natBit (B * 2 ^ i + (low + 1)) j =
      (∑ u : Fin s, pascalEntry v u.val * natBit (low + 1) u.val) +
      (∑ w : Fin (i - s), pascalEntry v (s + w.val) * natBit (low + 1) (s + w.val)) := by
    have hsplit_i : ∑ j ∈ Finset.range i, pascalEntry v j * natBit (B * 2 ^ i + (low + 1)) j =
        (∑ j ∈ Finset.range s, pascalEntry v j * natBit (B * 2 ^ i + (low + 1)) j) +
        ∑ j ∈ Finset.range (i - s),
          pascalEntry v (s + j) * natBit (B * 2 ^ i + (low + 1)) (s + j) := by
      nth_rw 1 [hsplit2]; rw [Finset.sum_range_add]
    rw [hsplit_i, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    congr 1
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [natBit_mul_add_lt hlow1 (by omega)]
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [natBit_mul_add_lt hlow1 (by omega)]
  have hbot : ∑ j ∈ Finset.range (2 ^ m - i),
      pascalEntry v (i + j) * natBit (B * 2 ^ i + (low + 1)) (i + j) =
      ∑ z : Fin (2 ^ m - i), pascalEntry v (i + z.val) * natLittleBits (2 ^ m - i) B z := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [natLittleBits_apply, natBit_mul_add_add hlow1]
  have hsum : ∑ j ∈ Finset.range (2 ^ m), pascalEntry v j * natBit (B * 2 ^ i + (low + 1)) j =
      (∑ j ∈ Finset.range i, pascalEntry v j * natBit (B * 2 ^ i + (low + 1)) j) +
      ∑ j ∈ Finset.range (2 ^ m - i),
        pascalEntry v (i + j) * natBit (B * 2 ^ i + (low + 1)) (i + j) := by
    nth_rw 1 [hsplit1]; rw [Finset.sum_range_add]
  rw [hsum, htop, hbot]

private lemma dyadicCellOfOffset_injOn_case2 {m k B i : ℕ} (hm : 1 ≤ m)
    (hk_lt : k < 2 ^ m) (hi_le : i ≤ 2 ^ m) (hki : 2 ^ m < k + i)
    (hB : B < 2 ^ (2 ^ m - i)) :
    Set.InjOn (dyadicCellOfOffset m k B i) {low : ℕ | low < 2 ^ i - 1} := by
  intro a ha b hb heq_cell
  change a < 2 ^ i - 1 at ha; change b < 2 ^ i - 1 at hb
  set s : ℕ := 2 ^ m - k
  have hsi : s < i := by omega
  have hna : B * 2 ^ i + a < 2 ^ (2 ^ m) := levinBlock_mul_add_lt hi_le hB (by omega)
  have hnb : B * 2 ^ i + b < 2 ^ (2 ^ m) := levinBlock_mul_add_lt hi_le hB (by omega)
  have hna1 : B * 2 ^ i + a + 1 < 2 ^ (2 ^ m) := by
    rw [add_assoc]; exact levinBlock_mul_add_lt hi_le hB (by omega)
  have hnb1 : B * 2 ^ i + b + 1 < 2 ^ (2 ^ m) := by
    rw [add_assoc]; exact levinBlock_mul_add_lt hi_le hB (by omega)
  have hdigit_eq : ∀ j < i,
      levinDigits (levinBlockStart m + 2 ^ m * (B * 2 ^ i + a) + k + j) =
      levinDigits (levinBlockStart m + 2 ^ m * (B * 2 ^ i + b) + k + j) := by
    intro j hj
    let da : Fin i → Fin 2 := fun l ↦
      levinDigits (levinBlockStart m + 2 ^ m * (B * 2 ^ i + a) + k + l.val)
    let db : Fin i → Fin 2 := fun l ↦
      levinDigits (levinBlockStart m + 2 ^ m * (B * 2 ^ i + b) + k + l.val)
    have hsum_eq : ∑ l : Fin i, (da l : ℕ) * 2 ^ (i - 1 - l.val) =
        ∑ l : Fin i, (db l : ℕ) * 2 ^ (i - 1 - l.val) := by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ (levinDigits (levinBlockStart m +
          2 ^ m * (B * 2 ^ i + a) + k + j) : ℕ) * 2 ^ (i - 1 - j)),
        Fin.sum_univ_eq_sum_range (fun j ↦ (levinDigits (levinBlockStart m +
          2 ^ m * (B * 2 ^ i + b) + k + j) : ℕ) * 2 ^ (i - 1 - j))]
      simpa only [dyadicCellOfOffset, add_assoc] using heq_cell
    have hdiv_a := sum_bigEndian_fin_div_two_pow_mod_two da ⟨j, hj⟩
    have hdiv_b := sum_bigEndian_fin_div_two_pow_mod_two db ⟨j, hj⟩
    rw [hsum_eq] at hdiv_a; exact Fin.ext (hdiv_a.symm.trans hdiv_b)
  have heq_e : natLittleBits s a = natLittleBits s b := by
    have hA : pascalBlockA k s *ᵥ natLittleBits s a = pascalBlockA k s *ᵥ natLittleBits s b := by
      funext r
      have hj := hdigit_eq r.val (by omega)
      have ha_d : levinDigits (levinBlockStart m + 2 ^ m * (B * 2 ^ i + a) + k + r.val) =
          levinSubblockDigit m (k + r.val) (B * 2 ^ i + a) := by
        rw [add_assoc (levinBlockStart m + 2 ^ m * (B * 2 ^ i + a)) k r.val]
        exact levinDigits_block_eq hm hna (by omega)
      have hb_d : levinDigits (levinBlockStart m + 2 ^ m * (B * 2 ^ i + b) + k + r.val) =
          levinSubblockDigit m (k + r.val) (B * 2 ^ i + b) := by
        rw [add_assoc (levinBlockStart m + 2 ^ m * (B * 2 ^ i + b)) k r.val]
        exact levinDigits_block_eq hm hnb (by omega)
      rw [ha_d, hb_d] at hj
      have hzc : ((levinSubblockDigit m (k + r.val) (B * 2 ^ i + a) : ℕ) : ZMod 2) =
          ((levinSubblockDigit m (k + r.val) (B * 2 ^ i + b) : ℕ) : ZMod 2) := by rw [hj]
      rw [levinSubblockDigit_case2_top hki rfl hi_le (by omega) r.isLt,
        levinSubblockDigit_case2_top hki rfl hi_le (by omega) r.isLt] at hzc
      simpa only [Matrix.mulVec, dotProduct, pascalBlockA_apply] using add_right_cancel hzc
    exact ((mulVec_pascalBlockA_eq_iff k s _ _).mp hA).trans
      ((mulVec_pascalBlockA_eq_iff k s _ _).mp rfl).symm
  have ha1_mod_s : (a + 1) % 2 ^ s = (b + 1) % 2 ^ s := by
    rw [Nat.add_mod, mod_eq_of_natLittleBits_eq heq_e, ← Nat.add_mod]
  have heq_f : (fun w : Fin (i - s) ↦ natBit (a + 1) (s + w.val)) =
      (fun w : Fin (i - s) ↦ natBit (b + 1) (s + w.val)) := by
    have hT : (pascalBlockA s (i - s))ᵀ *ᵥ (fun w : Fin (i - s) ↦ natBit (a + 1) (s + w.val)) =
        (pascalBlockA s (i - s))ᵀ *ᵥ (fun w : Fin (i - s) ↦ natBit (b + 1) (s + w.val)) := by
      funext v
      have hj := hdigit_eq (s + v.val) (by omega)
      have ha_d : levinDigits (levinBlockStart m + 2 ^ m * (B * 2 ^ i + a) + k + (s + v.val)) =
          levinSubblockDigit m v.val (B * 2 ^ i + a + 1) := by
        have hpos_eq : levinBlockStart m + 2 ^ m * (B * 2 ^ i + a) + k + (s + v.val) =
            levinBlockStart m + 2 ^ m * (B * 2 ^ i + a + 1) + v.val := by
          have hs_eq : k + s = 2 ^ m := by dsimp [s]; omega
          linarith
        rw [hpos_eq]; exact levinDigits_block_eq hm hna1 (by omega)
      have hb_d : levinDigits (levinBlockStart m + 2 ^ m * (B * 2 ^ i + b) + k + (s + v.val)) =
          levinSubblockDigit m v.val (B * 2 ^ i + b + 1) := by
        have hpos_eq : levinBlockStart m + 2 ^ m * (B * 2 ^ i + b) + k + (s + v.val) =
            levinBlockStart m + 2 ^ m * (B * 2 ^ i + b + 1) + v.val := by
          have hs_eq : k + s = 2 ^ m := by dsimp [s]; omega
          linarith
        rw [hpos_eq]; exact levinDigits_block_eq hm hnb1 (by omega)
      rw [ha_d, hb_d] at hj
      have hzc : ((levinSubblockDigit m v.val (B * 2 ^ i + a + 1) : ℕ) : ZMod 2) =
          ((levinSubblockDigit m v.val (B * 2 ^ i + b + 1) : ℕ) : ZMod 2) := by rw [hj]
      rw [levinSubblockDigit_case2_bot rfl hi_le hsi.le ha,
        levinSubblockDigit_case2_bot rfl hi_le hsi.le hb] at hzc
      have hcarry : ∑ u : Fin s, pascalEntry v.val u.val * natBit (a + 1) u.val =
          ∑ u : Fin s, pascalEntry v.val u.val * natBit (b + 1) u.val := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [natBit_eq_of_modEq ha1_mod_s u.isLt]
      rw [hcarry] at hzc
      simpa only [Matrix.mulVec, dotProduct, pascalBlockA_transpose_eq, Matrix.of_apply] using
        add_left_cancel (add_right_cancel hzc)
    exact ((mulVec_transpose_pascalBlockA_eq_iff s (i - s) _ _).mp hT).trans
      ((mulVec_transpose_pascalBlockA_eq_iff s (i - s) _ _).mp rfl).symm
  exact case2SplitBits_inj hsi ha hb heq_e heq_f

private lemma dyadicCell_prefix_count_bounds {m k B i C : ℕ} (hm : 1 ≤ m)
    (hi_le : i ≤ 2 ^ m) (hB : B < 2 ^ (2 ^ m - i)) (hk : k < 2 ^ m) (hC : C ≤ 2 ^ i) :
    let cnt := ((Finset.range (2 ^ i)).filter fun low ↦ dyadicCellOfOffset m k B i low < C).card
    C ≤ cnt + 1 ∧ cnt ≤ C + 1 := by
  intro cnt
  let f : Fin (2 ^ i) → Fin (2 ^ i) := fun low ↦
    ⟨dyadicCellOfOffset m k B i low.val, dyadicCellOfOffset_lt m k B i low.val⟩
  by_cases hki : k + i ≤ 2 ^ m
  · have hbij := dyadicCellOfOffset_bijective_case1 hm hki hB
    have hcard : cnt = C := by
      dsimp only [cnt]
      have h1 : ((Finset.range (2 ^ i)).filter fun low ↦ dyadicCellOfOffset m k B i low < C).card =
          ((Finset.univ : Finset (Fin (2 ^ i))).filter fun low ↦ (f low).val < C).card := by
        refine Finset.card_bij (fun low hl ↦
            ⟨low, Finset.mem_range.mp (Finset.mem_filter.mp hl).1⟩) ?_ ?_ ?_
        · intro low hl; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2⟩
        · intro a _ b _ hab; exact congrArg Fin.val hab
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr x.isLt, hx⟩, rfl⟩
      have h2 : ((Finset.univ : Finset (Fin (2 ^ i))).filter fun low ↦ (f low).val < C).card =
          ((Finset.univ : Finset (Fin (2 ^ i))).filter fun c ↦ c.val < C).card := by
        refine Finset.card_bij (fun low _ ↦ f low) ?_ (fun _ _ _ _ h ↦ hbij.injective h) ?_
        · intro low hl; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2⟩
        · intro c hc; obtain ⟨low, rfl⟩ := hbij.surjective c
          exact ⟨low, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩, rfl⟩
      have h3 : ((Finset.univ : Finset (Fin (2 ^ i))).filter fun c : Fin (2 ^ i) ↦ c.val < C).card =
          C := by
        have hsub : ((Finset.univ : Finset (Fin (2 ^ i))).filter fun c : Fin (2 ^ i) ↦
            c.val < C).card = (Finset.range C).card := by
          refine Finset.card_bij (fun c _ ↦ c.val) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
          · intro c hc; exact Finset.mem_range.mpr (Finset.mem_filter.mp hc).2
          · intro c hc; have hcl : c < C := Finset.mem_range.mp hc
            exact ⟨⟨c, hcl.trans_le hC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl⟩, rfl⟩
        rw [hsub, Finset.card_range]
      rw [h1, h2, h3]
    omega
  · push Not at hki
    have hpow_pos : 0 < 2 ^ i := Nat.two_pow_pos i
    have hinj := dyadicCellOfOffset_injOn_case2 hm hk hi_le hki hB
    let S_good : Finset ℕ := (Finset.range (2 ^ i - 1)).filter fun low ↦
      dyadicCellOfOffset m k B i low < C
    have hS_le_cnt : S_good.card ≤ cnt := Finset.card_le_card fun x hx ↦ by
      simp only [S_good, Finset.mem_filter, Finset.mem_range] at hx ⊢; exact ⟨by omega, hx.2⟩
    have hcnt_le_S : cnt ≤ S_good.card + 1 := by
      have hsub : ((Finset.range (2 ^ i)).filter fun low ↦ dyadicCellOfOffset m k B i low < C) ⊆
          insert (2 ^ i - 1) S_good := by
        intro x hx; simp only [Finset.mem_filter, Finset.mem_range] at hx; rw [Finset.mem_insert]
        by_cases hx_last : x = 2 ^ i - 1
        · exact Or.inl hx_last
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hx.2⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have hS_upper : S_good.card ≤ C := by
      have himg : S_good.card = (S_good.image (dyadicCellOfOffset m k B i)).card := by
        symm; refine Finset.card_image_of_injOn fun a ha b hb hab ↦ ?_
        rw [Finset.coe_filter] at ha hb
        exact hinj (Finset.mem_range.mp ha.1) (Finset.mem_range.mp hb.1) hab
      rw [himg]
      refine (Finset.card_le_card (Finset.image_subset_iff.mpr fun low hlow ↦
        Finset.mem_range.mpr (Finset.mem_filter.mp hlow).2)).trans (by rw [Finset.card_range])
    have hS_lower : C ≤ S_good.card + 1 := by
      let imgAll := (Finset.range (2 ^ i - 1)).image (dyadicCellOfOffset m k B i)
      have himgAll_card : imgAll.card = 2 ^ i - 1 := by
        rw [Finset.card_image_of_injOn fun a ha b hb hab ↦
          hinj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab, Finset.card_range]
      have himgAll_sub : imgAll ⊆ Finset.range (2 ^ i) := fun c hc ↦ by
        rcases Finset.mem_image.mp hc with ⟨low, _, rfl⟩
        exact Finset.mem_range.mpr (dyadicCellOfOffset_lt m k B i low)
      have hdiff_le : (Finset.range (2 ^ i) \ imgAll).card = 1 := by
        have h := Finset.card_sdiff_add_card_eq_card himgAll_sub
        rw [Finset.card_range, himgAll_card] at h; omega
      have hC_sdiff_le : (Finset.range C \ imgAll).card ≤ 1 := by
        refine (Finset.card_le_card fun c hc ↦ ?_).trans_eq hdiff_le
        rw [Finset.mem_sdiff, Finset.mem_range] at hc ⊢; exact ⟨hc.1.trans_le hC, hc.2⟩
      have hC_inter_eq : Finset.range C ∩ imgAll = S_good.image (dyadicCellOfOffset m k B i) := by
        ext c; simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_image, imgAll, S_good,
          Finset.mem_filter]
        exact ⟨fun ⟨hcC, low, hlow, heq⟩ ↦ ⟨low, ⟨hlow, heq ▸ hcC⟩, heq⟩,
          fun ⟨low, ⟨hlow, hlt⟩, heq⟩ ↦ ⟨heq ▸ hlt, low, hlow, heq⟩⟩
      have hC_card := Finset.card_sdiff_add_card_inter (Finset.range C) imgAll
      rw [Finset.card_range, hC_inter_eq] at hC_card
      have himg_S : (S_good.image (dyadicCellOfOffset m k B i)).card = S_good.card := by
        refine Finset.card_image_of_injOn fun a ha b hb hab ↦ ?_
        rw [Finset.coe_filter] at ha hb
        exact hinj (Finset.mem_range.mp ha.1) (Finset.mem_range.mp hb.1) hab
      rw [himg_S] at hC_card; omega
    omega

/-! ### 6. Lemma 2 and subblock prefix counting bound -/

private lemma card_block_dyadic_cell_eq_sum (m i B c : ℕ) :
    ((Finset.range (2 ^ m) ×ˢ Finset.Ico (B * 2 ^ i) (B * 2 ^ i + 2 ^ i)).filter fun p ↦
      Int.fract ((2 : ℝ) ^ (levinBlockStart m + 2 ^ m * p.2 + p.1) * levinNumber) ∈
        Set.Ico ((c : ℝ) / (2 : ℝ) ^ i) (((c : ℝ) + 1) / (2 : ℝ) ^ i)).card =
    ∑ k ∈ Finset.range (2 ^ m),
      ((Finset.range (2 ^ i)).filter fun low ↦ dyadicCellOfOffset m k B i low = c).card := by
  classical
  have hbij :
      ((Finset.range (2 ^ m) ×ˢ Finset.Ico (B * 2 ^ i) (B * 2 ^ i + 2 ^ i)).filter fun p ↦
        Int.fract ((2 : ℝ) ^ (levinBlockStart m + 2 ^ m * p.2 + p.1) * levinNumber) ∈
          Set.Ico ((c : ℝ) / (2 : ℝ) ^ i) (((c : ℝ) + 1) / (2 : ℝ) ^ i)).card =
      ((Finset.range (2 ^ m) ×ˢ Finset.range (2 ^ i)).filter fun p ↦
        dyadicCellOfOffset m p.1 B i p.2 = c).card := by
    refine Finset.card_bij (fun p _ ↦ (p.1, p.2 - B * 2 ^ i)) ?_ ?_ ?_
    · rintro ⟨k, n⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hp ⊢
      rcases hp with ⟨⟨hk, hn1, hn2⟩, hmem⟩
      have hn_eq : B * 2 ^ i + (n - B * 2 ^ i) = n := by omega
      rw [← hn_eq] at hmem
      exact ⟨⟨hk, by omega⟩, fract_block_mem_dyadic_iff_cell.mp hmem⟩
    · rintro ⟨k₁, n₁⟩ h₁ ⟨k₂, n₂⟩ h₂ heq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at h₁ h₂
      simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.1 (by omega)
    · rintro ⟨k, low⟩ hkl
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hkl
      rcases hkl with ⟨⟨hk, hlow⟩, hfc⟩
      refine ⟨(k, B * 2 ^ i + low), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Ico]
      exact ⟨⟨hk, by omega, by omega⟩, fract_block_mem_dyadic_iff_cell.mpr hfc⟩
  rw [hbij, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.card_filter]

private lemma card_bad_cells_for_k_le_two {m i B k : ℕ} (hm : 1 ≤ m) (hi_le : i ≤ 2 ^ m)
    (hB : B < 2 ^ (2 ^ m - i)) (hk_lt : k < 2 ^ m) :
    ((Finset.range (2 ^ i)).filter fun c ↦
      ((Finset.range (2 ^ i)).filter fun low ↦ dyadicCellOfOffset m k B i low = c).card ≠ 1).card ≤
      2 := by
  by_cases hki : k + i ≤ 2 ^ m
  · have hbij := dyadicCellOfOffset_bijective_case1 hm hki hB
    have hempty : ((Finset.range (2 ^ i)).filter fun c ↦
        ((Finset.range (2 ^ i)).filter fun low ↦ dyadicCellOfOffset m k B i low = c).card ≠ 1) =
        ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro c hc heq_ne
      have hc_lt : c < 2 ^ i := Finset.mem_range.mp hc
      apply heq_ne
      obtain ⟨low0, hlow0⟩ := hbij.surjective ⟨c, hc_lt⟩
      have hlow0_val : dyadicCellOfOffset m k B i low0.val = c := congrArg Fin.val hlow0
      have hset : ((Finset.range (2 ^ i)).filter fun low ↦
          dyadicCellOfOffset m k B i low = c) = {low0.val} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        refine ⟨fun ⟨hx, hfx⟩ ↦ ?_, fun hx ↦ hx ▸ ⟨low0.isLt, hlow0_val⟩⟩
        have hfx' : (⟨dyadicCellOfOffset m k B i x,
            dyadicCellOfOffset_lt m k B i x⟩ : Fin (2 ^ i)) = ⟨c, hc_lt⟩ := Fin.ext hfx
        have hfin : (⟨x, hx⟩ : Fin (2 ^ i)) = low0 := hbij.injective (hfx'.trans hlow0.symm)
        exact congrArg Fin.val hfin
      rw [hset, Finset.card_singleton]
    rw [hempty, Finset.card_empty]; omega
  · push Not at hki
    have hinj := dyadicCellOfOffset_injOn_case2 hm hk_lt hi_le hki hB
    have hpow_pos : 0 < 2 ^ i := Nat.two_pow_pos i
    let imgAll := (Finset.range (2 ^ i - 1)).image (dyadicCellOfOffset m k B i)
    have himg_card : imgAll.card = 2 ^ i - 1 := by
      rw [Finset.card_image_of_injOn fun a ha b hb hab ↦
        hinj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab, Finset.card_range]
    have himg_sub : imgAll ⊆ Finset.range (2 ^ i) := fun c hc ↦ by
      rcases Finset.mem_image.mp hc with ⟨low, _, rfl⟩
      exact Finset.mem_range.mpr (dyadicCellOfOffset_lt m k B i low)
    have hmiss_card : (Finset.range (2 ^ i) \ imgAll).card = 1 := by
      have h := Finset.card_sdiff_add_card_eq_card himg_sub
      rw [Finset.card_range, himg_card] at h; omega
    let lastVal := dyadicCellOfOffset m k B i (2 ^ i - 1)
    have hbad_sub : ((Finset.range (2 ^ i)).filter fun c ↦
        ((Finset.range (2 ^ i)).filter fun low ↦ dyadicCellOfOffset m k B i low = c).card ≠ 1) ⊆
        (Finset.range (2 ^ i) \ imgAll) ∪ {lastVal} := by
      intro c hc; simp only [Finset.mem_filter, Finset.mem_range] at hc
      rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton]
      by_cases hmem_img : c ∈ imgAll
      · by_cases hlast : c = lastVal
        · exact Or.inr hlast
        · exfalso; apply hc.2
          rcases Finset.mem_image.mp hmem_img with ⟨low0, hlow0, rfl⟩
          have hlow0_lt : low0 < 2 ^ i - 1 := Finset.mem_range.mp hlow0
          have hset : ((Finset.range (2 ^ i)).filter fun low ↦
              dyadicCellOfOffset m k B i low = dyadicCellOfOffset m k B i low0) = {low0} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
            refine ⟨fun ⟨hx, hfx⟩ ↦ ?_, fun hx ↦ hx ▸ ⟨by omega, rfl⟩⟩
            by_cases hx_last : x = 2 ^ i - 1
            · rw [hx_last] at hfx; exact absurd hfx.symm hlast
            · exact hinj (show x < 2 ^ i - 1 by omega) hlow0_lt hfx
          rw [hset, Finset.card_singleton]
      · exact Or.inl ⟨hc.1, hmem_img⟩
    calc ((Finset.range (2 ^ i)).filter fun c ↦
            ((Finset.range (2 ^ i)).filter fun low ↦
              dyadicCellOfOffset m k B i low = c).card ≠ 1).card
        ≤ ((Finset.range (2 ^ i) \ imgAll) ∪ {lastVal}).card := Finset.card_le_card hbad_sub
      _ ≤ (Finset.range (2 ^ i) \ imgAll).card + ({lastVal} : Finset ℕ).card :=
          Finset.card_union_le _ _
      _ = 2 := by rw [hmiss_card, Finset.card_singleton]

/-- For every $m \ge 1$, $0 \le i < 2^m$, and $0 \le B < 2^{2^m - i}$, at most $2^{m + 1}$ dyadic
cells $[c / 2^i, (c + 1) / 2^i)$ ($0 \le c < 2^i$) fail to contain exactly $2^m$ points
$\{2^{n_m + 2^m n + k} \alpha\}$ ($0 \le k < 2^m$, $B \cdot 2^i \le n < B \cdot 2^i + 2^i$). -/
theorem card_exceptional_dyadic_le_two_pow_succ {m i B : ℕ}
    (hm : 1 ≤ m) (hi : i < 2 ^ m) (hB : B < 2 ^ (2 ^ m - i)) :
    ((Finset.range (2 ^ i)).filter fun c : ℕ ↦
      ((Finset.range (2 ^ m) ×ˢ Finset.Ico (B * 2 ^ i) (B * 2 ^ i + 2 ^ i)).filter fun p ↦
        Int.fract ((2 : ℝ) ^ (levinBlockStart m + 2 ^ m * p.2 + p.1) * levinNumber) ∈
          Set.Ico ((c : ℝ) / (2 : ℝ) ^ i) (((c : ℝ) + 1) / (2 : ℝ) ^ i)).card ≠
        2 ^ m).card ≤ 2 ^ (m + 1) := by
  classical
  have hbad_sub_union :
      ((Finset.range (2 ^ i)).filter fun c : ℕ ↦
        ((Finset.range (2 ^ m) ×ˢ Finset.Ico (B * 2 ^ i) (B * 2 ^ i + 2 ^ i)).filter fun p ↦
          Int.fract ((2 : ℝ) ^ (levinBlockStart m + 2 ^ m * p.2 + p.1) * levinNumber) ∈
            Set.Ico ((c : ℝ) / (2 : ℝ) ^ i) (((c : ℝ) + 1) / (2 : ℝ) ^ i)).card ≠
          2 ^ m) ⊆
      (Finset.range (2 ^ m)).biUnion fun k ↦
        (Finset.range (2 ^ i)).filter fun c ↦
          ((Finset.range (2 ^ i)).filter fun low ↦
            dyadicCellOfOffset m k B i low = c).card ≠ 1 := by
    intro c hc
    rw [Finset.mem_filter, Finset.mem_range, card_block_dyadic_cell_eq_sum] at hc
    by_contra hnone
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, not_exists,
      not_and] at hnone
    have hall : ∀ k ∈ Finset.range (2 ^ m),
        ((Finset.range (2 ^ i)).filter fun low ↦ dyadicCellOfOffset m k B i low = c).card = 1 :=
      fun k hk ↦ by by_contra hne1; exact hnone k (Finset.mem_range.mp hk) hc.1 hne1
    have hsum : ∑ k ∈ Finset.range (2 ^ m),
        ((Finset.range (2 ^ i)).filter fun low ↦
          dyadicCellOfOffset m k B i low = c).card = 2 ^ m := by
      rw [Finset.sum_congr rfl hall]; simp
    exact hc.2 hsum
  calc ((Finset.range (2 ^ i)).filter fun c : ℕ ↦
          ((Finset.range (2 ^ m) ×ˢ Finset.Ico (B * 2 ^ i) (B * 2 ^ i + 2 ^ i)).filter fun p ↦
            Int.fract ((2 : ℝ) ^ (levinBlockStart m + 2 ^ m * p.2 + p.1) * levinNumber) ∈
              Set.Ico ((c : ℝ) / (2 : ℝ) ^ i) (((c : ℝ) + 1) / (2 : ℝ) ^ i)).card ≠
            2 ^ m).card
      ≤ ((Finset.range (2 ^ m)).biUnion fun k ↦
          (Finset.range (2 ^ i)).filter fun c ↦
            ((Finset.range (2 ^ i)).filter fun low ↦
              dyadicCellOfOffset m k B i low = c).card ≠ 1).card :=
          Finset.card_le_card hbad_sub_union
    _ ≤ ∑ k ∈ Finset.range (2 ^ m),
          ((Finset.range (2 ^ i)).filter fun c ↦
            ((Finset.range (2 ^ i)).filter fun low ↦
              dyadicCellOfOffset m k B i low = c).card ≠ 1).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ Finset.range (2 ^ m), 2 := Finset.sum_le_sum fun k hk ↦
          card_bad_cells_for_k_le_two hm hi.le hB (Finset.mem_range.mp hk)
    _ = 2 ^ (m + 1) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, pow_succ]

/-- Subblock prefix count bound for `[0, γ)` over `k < 2 ^ m` and
$B \cdot 2^i \le n < (B + 1) \cdot 2^i$. -/
theorem subblock_count_Ico_zero_bound {m i B : ℕ} (hm : 1 ≤ m) (hi : i ≤ 2 ^ m)
    (hB : B < 2 ^ (2 ^ m - i)) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    let cnt :=
      ((Finset.range (2 ^ m) ×ˢ Finset.Ico (B * 2 ^ i) (B * 2 ^ i + 2 ^ i)).filter fun p ↦
        Int.fract ((2 : ℝ) ^ (levinBlockStart m + 2 ^ m * p.2 + p.1) * levinNumber) ∈
          Set.Ico 0 γ).card
    |(cnt : ℝ) - γ * (2 : ℝ) ^ m * (2 : ℝ) ^ i| ≤ 2 * (2 : ℝ) ^ m := by
  classical
  intro cnt
  have h2i_pos : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  let C₁ : ℕ := ⌊γ * (2 : ℝ) ^ i⌋₊
  let C₂ : ℕ := min (C₁ + 1) (2 ^ i)
  have hC₁_le : C₁ ≤ 2 ^ i := by
    have hfl : ⌊((2 ^ i : ℕ) : ℝ)⌋₊ = 2 ^ i := Nat.floor_natCast _
    rw [← hfl]; exact Nat.floor_mono (by push_cast; nlinarith)
  have hC₂_le : C₂ ≤ 2 ^ i := min_le_right _ _
  have hC₁_real : (C₁ : ℝ) ≤ γ * (2 : ℝ) ^ i := Nat.floor_le (by positivity)
  have hγ_le_C₂ : γ * (2 : ℝ) ^ i ≤ (C₂ : ℝ) := by
    dsimp [C₂, C₁]
    by_cases hlt : ⌊γ * (2 : ℝ) ^ i⌋₊ < 2 ^ i
    · rw [min_eq_left hlt, Nat.cast_add, Nat.cast_one]; exact (Nat.lt_floor_add_one _).le
    · rw [min_eq_right (by omega)]; push_cast; nlinarith
  let cntThresh (C : ℕ) : ℕ :=
    ((Finset.range (2 ^ m) ×ˢ Finset.range (2 ^ i)).filter fun p ↦
      dyadicCellOfOffset m p.1 B i p.2 < C).card
  have hcntThresh_eq (C : ℕ) :
      cntThresh C =
        ∑ k ∈ Finset.range (2 ^ m),
          ((Finset.range (2 ^ i)).filter fun low ↦ dyadicCellOfOffset m k B i low < C).card := by
    dsimp only [cntThresh]; rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.card_filter]
  have hcntThresh_bounds (C : ℕ) (hC : C ≤ 2 ^ i) :
      (2 : ℝ) ^ m * (C : ℝ) - (2 : ℝ) ^ m ≤ (cntThresh C : ℝ) ∧
      (cntThresh C : ℝ) ≤ (2 : ℝ) ^ m * (C : ℝ) + (2 : ℝ) ^ m := by
    rw [hcntThresh_eq]
    have hsum_lo : (2 ^ m * C : ℕ) ≤
        (∑ k ∈ Finset.range (2 ^ m), ((Finset.range (2 ^ i)).filter fun low ↦
          dyadicCellOfOffset m k B i low < C).card) + 2 ^ m := by
      have h1 : ∀ k ∈ Finset.range (2 ^ m), C ≤
          ((Finset.range (2 ^ i)).filter fun low ↦ dyadicCellOfOffset m k B i low < C).card + 1 :=
        fun k hk ↦ (dyadicCell_prefix_count_bounds hm hi hB (Finset.mem_range.mp hk) hC).1
      calc 2 ^ m * C = ∑ _k ∈ Finset.range (2 ^ m), C := by simp
        _ ≤ ∑ k ∈ Finset.range (2 ^ m), (((Finset.range (2 ^ i)).filter fun low ↦
              dyadicCellOfOffset m k B i low < C).card + 1) := Finset.sum_le_sum h1
        _ = (∑ k ∈ Finset.range (2 ^ m), ((Finset.range (2 ^ i)).filter fun low ↦
              dyadicCellOfOffset m k B i low < C).card) + 2 ^ m := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    have hsum_hi :
        ∑ k ∈ Finset.range (2 ^ m), ((Finset.range (2 ^ i)).filter fun low ↦
          dyadicCellOfOffset m k B i low < C).card ≤ 2 ^ m * C + 2 ^ m := by
      have h1 : ∀ k ∈ Finset.range (2 ^ m), ((Finset.range (2 ^ i)).filter fun low ↦
          dyadicCellOfOffset m k B i low < C).card ≤ C + 1 :=
        fun k hk ↦ (dyadicCell_prefix_count_bounds hm hi hB (Finset.mem_range.mp hk) hC).2
      calc ∑ k ∈ Finset.range (2 ^ m), ((Finset.range (2 ^ i)).filter fun low ↦
              dyadicCellOfOffset m k B i low < C).card
          ≤ ∑ _k ∈ Finset.range (2 ^ m), (C + 1) := Finset.sum_le_sum h1
        _ = 2 ^ m * C + 2 ^ m := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
    have hloR : ((2 ^ m * C : ℕ) : ℝ) ≤
        ((∑ k ∈ Finset.range (2 ^ m), ((Finset.range (2 ^ i)).filter fun low ↦
          dyadicCellOfOffset m k B i low < C).card : ℕ) : ℝ) + (2 : ℝ) ^ m := by
      exact_mod_cast hsum_lo
    have hhiR : ((∑ k ∈ Finset.range (2 ^ m), ((Finset.range (2 ^ i)).filter fun low ↦
        dyadicCellOfOffset m k B i low < C).card : ℕ) : ℝ) ≤
        ((2 ^ m * C : ℕ) : ℝ) + (2 : ℝ) ^ m := by exact_mod_cast hsum_hi
    push_cast at hloR hhiR ⊢; exact ⟨by linarith, by linarith⟩
  have hcnt_bij (C : ℕ) :
      ((Finset.range (2 ^ m) ×ˢ Finset.Ico (B * 2 ^ i) (B * 2 ^ i + 2 ^ i)).filter fun p ↦
        Int.fract ((2 : ℝ) ^ (levinBlockStart m + 2 ^ m * p.2 + p.1) * levinNumber) ∈
          Set.Ico 0 ((C : ℝ) / (2 : ℝ) ^ i)).card = cntThresh C := by
    dsimp only [cntThresh]
    refine Finset.card_bij (fun p _ ↦ (p.1, p.2 - B * 2 ^ i)) ?_ ?_ ?_
    · rintro ⟨k, n⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hp ⊢
      rcases hp with ⟨⟨hk, hn1, hn2⟩, _, hlt⟩
      have hn_eq : B * 2 ^ i + (n - B * 2 ^ i) = n := by omega
      rw [← hn_eq] at hlt; exact ⟨⟨hk, by omega⟩, fract_block_lt_dyadic_iff_cell.mp hlt⟩
    · rintro ⟨k₁, n₁⟩ h₁ ⟨k₂, n₂⟩ h₂ heq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at h₁ h₂
      simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.1 (by omega)
    · rintro ⟨k, low⟩ hkl
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hkl
      rcases hkl with ⟨⟨hk, hlow⟩, hlt⟩
      refine ⟨(k, B * 2 ^ i + low), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Ico]
      exact ⟨⟨hk, by omega, by omega⟩, Int.fract_nonneg _, fract_block_lt_dyadic_iff_cell.mpr hlt⟩
  have hcnt_lo : cntThresh C₁ ≤ cnt := by
    rw [← hcnt_bij C₁]; refine Finset.card_le_card fun p hp ↦ ?_
    simp only [Finset.mem_filter, Set.mem_Ico] at hp ⊢
    exact ⟨hp.1, hp.2.1, hp.2.2.trans_le ((div_le_iff₀ h2i_pos).mpr hC₁_real)⟩
  have hcnt_hi : cnt ≤ cntThresh C₂ := by
    rw [← hcnt_bij C₂]; refine Finset.card_le_card fun p hp ↦ ?_
    simp only [Finset.mem_filter, Set.mem_Ico] at hp ⊢
    exact ⟨hp.1, hp.2.1, hp.2.2.trans_le ((le_div_iff₀ h2i_pos).mpr hγ_le_C₂)⟩
  have hloR : (cntThresh C₁ : ℝ) ≤ (cnt : ℝ) := by exact_mod_cast hcnt_lo
  have hhiR : (cnt : ℝ) ≤ (cntThresh C₂ : ℝ) := by exact_mod_cast hcnt_hi
  have hb1 := (hcntThresh_bounds C₁ hC₁_le).1
  have hb2 := (hcntThresh_bounds C₂ hC₂_le).2
  have h2m_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
  have hdiff1 : (2 : ℝ) ^ m * γ * (2 : ℝ) ^ i - (2 : ℝ) ^ m * (C₁ : ℝ) ≤ (2 : ℝ) ^ m := by
    have h : γ * (2 : ℝ) ^ i - (C₁ : ℝ) < 1 := by
      have := Nat.lt_floor_add_one (γ * (2 : ℝ) ^ i); dsimp [C₁]; linarith
    nlinarith
  have hdiff2 : (2 : ℝ) ^ m * (C₂ : ℝ) - (2 : ℝ) ^ m * γ * (2 : ℝ) ^ i ≤ (2 : ℝ) ^ m := by
    have h : (C₂ : ℝ) - γ * (2 : ℝ) ^ i ≤ 1 := by
      have hmin : (C₂ : ℝ) ≤ (C₁ : ℝ) + 1 := by exact_mod_cast (min_le_left (C₁ + 1) (2 ^ i))
      linarith
    nlinarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Papers.arxiv_2205_01566
