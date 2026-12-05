module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Bille, Inge Li Gørtz, Tord
   Stordalen, "The Complexity of the Co-Occurrence Problem", arXiv:2206.10383,
   https://arxiv.org/abs/2206.10383. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10383.Combinatorics
public import CslibFrontier.DataStructure.Dictionary.PerfectHashing.Construction

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Static Y-Fast Trie and Co-Occurrence Data Structure (`arXiv:2206.10383`)

This module formalizes the static predecessor and co-occurrence data structure of Sections 2.2
and 3 of Philip Bille, Inge Li Gørtz, and Tord Stordalen, *The Complexity of the Co-Occurrence
Problem* (`arXiv:2206.10383`, `main.tex`):

* **Carter–Wegman prime-modulus universal hashing** (`cwFamily`, `cwFamily_isTwoUniversal`)
  with $O(1)$-word seeds (`cwSeed_bound`), instantiating
  `Cslib.DataStructure.Dictionary.PerfectHashing`.
* **Verified generic binary search** (`bsearchMax`, `bsearchMax_spec`, `bsearchMax_steps_le`).
* **Willard's (1983) static Y-fast trie** (`YFastTrie`) over `PerfectHashing`, giving exact
  predecessor queries (`Cslib.DataStructure.OrderedSet.predecessor`), $O(\log \log n)$ worst-case
  probes (`YFastTrie.queryProbes_le`), $O(d)$ word space (`YFastTrie.spaceWords`), and expected
  $O(d)$ FKS construction cost (`exists_fksXFast`).
* **Co-occurrence data structure** (`CoOccurrenceDS`, `CoOccurrenceDS.exists_for_string`)
  supporting exact `lmco` and `co` queries on $[0, n]$ in $O(\log \log n)$ worst-case probes
  and $O(d) = O(\sqrt{nq})$ word space.
-/

public section

namespace Papers.arxiv_2206_10383

open Finset
open Cslib.DataStructure.Dictionary
open Cslib.Probability
open scoped ENNReal

/-! ## Part 1: Carter–Wegman Prime-Modulus Universal Hash Family -/

/-- A prime `p` with `U + 1 < p ≤ 2 * (U + 1)` obtained via Bertrand's postulate. -/
noncomputable def cwPrime (U : ℕ) : ℕ :=
  Classical.choose (Nat.exists_prime_lt_and_le_two_mul (U + 1) (Nat.succ_ne_zero U))

theorem cwPrime_prime (U : ℕ) : Nat.Prime (cwPrime U) :=
  (Classical.choose_spec (Nat.exists_prime_lt_and_le_two_mul (U + 1) (Nat.succ_ne_zero U))).1

theorem lt_cwPrime (U : ℕ) : U + 1 < cwPrime U :=
  (Classical.choose_spec (Nat.exists_prime_lt_and_le_two_mul (U + 1) (Nat.succ_ne_zero U))).2.1

theorem cwPrime_le (U : ℕ) : cwPrime U ≤ 2 * (U + 1) :=
  (Classical.choose_spec (Nat.exists_prime_lt_and_le_two_mul (U + 1) (Nat.succ_ne_zero U))).2.2

/-- Seed type for Carter–Wegman prime-modulus hashing: `(a, b)` representing multiplier
`a + 1 ∈ [1, p - 1]` and offset `b ∈ [0, p - 1]`. Both fit in `O(1)` words of `O(log U)` bits. -/
abbrev CWSeed (U : ℕ) : Type := Fin (cwPrime U - 1) × Fin (cwPrime U)

/-- Carter–Wegman linear-congruential hash `((a + 1) * x + b) mod p mod (r + 1)`. -/
noncomputable def cwHash (U r : ℕ) (s : CWSeed U) (x : Fin U) : Fin (r + 1) :=
  ⟨(((s.1.val + 1) * x.val + s.2.val) % cwPrime U) % (r + 1), Nat.mod_lt _ (Nat.succ_pos r)⟩

/-- Range-indexed Carter–Wegman hash family on `Fin U` for `PerfectHashing`. -/
noncomputable def cwFamily (U : ℕ) : PerfectHashing.Family (Fin U) where
  Seed := fun _ => CWSeed U
  seed := fun _ =>
    have : Nonempty (CWSeed U) := by
      have hp := lt_cwPrime U
      exact ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
    PMF.uniformOfFintype (CWSeed U)
  hash := cwHash U

/-- Every seed coordinate of `cwFamily U` is strictly below `cwPrime U ≤ 2 * (U + 1)`. -/
theorem cwSeed_bound (U : ℕ) (s : CWSeed U) :
    s.1.val + 1 < cwPrime U ∧ s.2.val < cwPrime U ∧ cwPrime U ≤ 2 * (U + 1) :=
  ⟨by have := s.1.isLt; have := lt_cwPrime U; omega, s.2.isLt, cwPrime_le U⟩

/-- Auxiliary counting lemma: for any `p ≥ 2` and `m ≥ 1`, the number of ordered pairs
`(u, v) : Fin p × Fin p` with `u ≠ v` and `u % m = v % m` is at most `p * ((p - 1) / m)`. -/
private theorem card_mod_collisions_le (p m : ℕ) (hp : 2 ≤ p) :
    ((Finset.univ : Finset (Fin p × Fin p)).filter
      (fun q => q.1 ≠ q.2 ∧ q.1.val % m = q.2.val % m)).card ≤ p * ((p - 1) / m) := by
  have hfiber : ∀ u : Fin p,
      ((Finset.univ : Finset (Fin p)).filter
        (fun v => u ≠ v ∧ u.val % m = v.val % m)).card ≤ (p - 1) / m := by
    intro u
    let S := (Finset.univ : Finset (Fin p)).filter (fun v => u ≠ v ∧ u.val % m = v.val % m)
    let T := (Finset.range ((p - 1) / m + 1)).erase (u.val / m)
    have hTcard : T.card = (p - 1) / m := by
      have hmem : u.val / m ∈ Finset.range ((p - 1) / m + 1) := by
        rw [mem_range]
        exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : u.val ≤ p - 1))
      rw [Finset.card_erase_of_mem hmem, Finset.card_range, Nat.add_sub_cancel]
    rw [← hTcard]
    refine Finset.card_le_card_of_injOn (fun v => v.val / m) ?_ ?_
    · intro v hv
      have hv' : v ∈ S := Finset.mem_coe.mp hv
      simp only [S, mem_filter, mem_univ, true_and] at hv'
      rw [Finset.mem_coe, Finset.mem_erase, mem_range]
      refine ⟨?_, Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : v.val ≤ p - 1))⟩
      intro hdiv
      dsimp only at hdiv
      have h1 := Nat.div_add_mod v.val m
      have h2 := Nat.div_add_mod u.val m
      rw [hdiv, ← hv'.2] at h1
      exact hv'.1 (Fin.ext (by omega))
    · intro v₁ hv₁ v₂ hv₂ hdiv
      dsimp only at hdiv
      have hv₁' : v₁ ∈ S := Finset.mem_coe.mp hv₁
      have hv₂' : v₂ ∈ S := Finset.mem_coe.mp hv₂
      simp only [S, mem_filter, mem_univ, true_and] at hv₁' hv₂'
      have h1 := Nat.div_add_mod v₁.val m
      have h2 := Nat.div_add_mod v₂.val m
      rw [hdiv, ← hv₁'.2, hv₂'.2] at h1
      exact Fin.ext (by omega)
  have hprod : ((Finset.univ : Finset (Fin p × Fin p)).filter
      (fun q => q.1 ≠ q.2 ∧ q.1.val % m = q.2.val % m)).card =
      ∑ u : Fin p, ((Finset.univ : Finset (Fin p)).filter
        (fun v => u ≠ v ∧ u.val % m = v.val % m)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.card_filter]
  calc
    ((Finset.univ : Finset (Fin p × Fin p)).filter
        (fun q => q.1 ≠ q.2 ∧ q.1.val % m = q.2.val % m)).card
      = ∑ u : Fin p, ((Finset.univ : Finset (Fin p)).filter
          (fun v => u ≠ v ∧ u.val % m = v.val % m)).card := hprod
    _ ≤ ∑ _u : Fin p, (p - 1) / m := Finset.sum_le_sum fun u _ => hfiber u
    _ = p * ((p - 1) / m) := by simp

/-- **Carter–Wegman universality**: for every `U` and every range `r`, `cwFamily U` is
two-universal (`1 / (r + 1)`-universal). -/
theorem cwFamily_isTwoUniversal (U r : ℕ) :
    IsTwoUniversal ((cwFamily U).seed r) ((cwFamily U).hash r) := by
  let p := cwPrime U
  have hp_prime : Nat.Prime p := cwPrime_prime U
  have : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have hUp : U + 1 < p := lt_cwPrime U
  have hp2 : 2 ≤ p := hp_prime.two_le
  have : Nonempty (CWSeed U) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have hcard_seed : Fintype.card (CWSeed U) = (p - 1) * p := by
    simp [CWSeed, p]
  have hbound : ∀ x y : Fin U, x ≠ y →
      ((Finset.univ : Finset (CWSeed U)).filter
        (fun s => cwHash U r s x = cwHash U r s y)).card ≤ p * ((p - 1) / (r + 1)) := by
    intro x y hxy
    let φ : CWSeed U → Fin p × Fin p := fun s =>
      (⟨((s.1.val + 1) * x.val + s.2.val) % p, Nat.mod_lt _ hp_prime.pos⟩,
       ⟨((s.1.val + 1) * y.val + s.2.val) % p, Nat.mod_lt _ hp_prime.pos⟩)
    have hxy_zmod : (x.val : ZMod p) ≠ (y.val : ZMod p) := by
      intro heq
      have h1 : (x.val : ZMod p).val = (y.val : ZMod p).val := congrArg ZMod.val heq
      rw [ZMod.val_natCast, ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
      exact hxy (Fin.ext h1)
    have hφ_zmod : ∀ s : CWSeed U,
        (((φ s).1.val : ZMod p) =
          ((s.1.val + 1 : ℕ) : ZMod p) * (x.val : ZMod p) + (s.2.val : ZMod p)) ∧
        (((φ s).2.val : ZMod p) =
          ((s.1.val + 1 : ℕ) : ZMod p) * (y.val : ZMod p) + (s.2.val : ZMod p)) := by
      intro s
      simp only [φ]
      constructor <;> rw [ZMod.natCast_mod] <;> push_cast <;> rfl
    have hφ_ne : ∀ s : CWSeed U, (φ s).1 ≠ (φ s).2 := by
      intro s heq
      have hz := congrArg (fun t : Fin p => (t.val : ZMod p)) heq
      rw [(hφ_zmod s).1, (hφ_zmod s).2] at hz
      have hmul :
          ((s.1.val + 1 : ℕ) : ZMod p) * ((x.val : ZMod p) - (y.val : ZMod p)) = 0 := by
        linear_combination hz
      have ha_ne : ((s.1.val + 1 : ℕ) : ZMod p) ≠ 0 := by
        intro ha0
        have hv : ((s.1.val + 1 : ℕ) : ZMod p).val = 0 := by rw [ha0]; exact ZMod.val_zero
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := s.1.isLt; omega)] at hv
        omega
      rcases mul_eq_zero.mp hmul with h1 | h2
      · exact ha_ne h1
      · exact hxy_zmod (sub_eq_zero.mp h2)
    have hφ_inj : Function.Injective φ := by
      intro s₁ s₂ heq
      have h1 := congrArg (fun q : Fin p × Fin p => (q.1.val : ZMod p)) heq
      have h2 := congrArg (fun q : Fin p × Fin p => (q.2.val : ZMod p)) heq
      rw [(hφ_zmod s₁).1, (hφ_zmod s₂).1] at h1
      rw [(hφ_zmod s₁).2, (hφ_zmod s₂).2] at h2
      have hdiff : (((s₁.1.val + 1 : ℕ) : ZMod p) - ((s₂.1.val + 1 : ℕ) : ZMod p)) *
          ((x.val : ZMod p) - (y.val : ZMod p)) = 0 := by
        linear_combination h1 - h2
      have ha_eq : ((s₁.1.val + 1 : ℕ) : ZMod p) = ((s₂.1.val + 1 : ℕ) : ZMod p) := by
        rcases mul_eq_zero.mp hdiff with h' | h'
        · exact sub_eq_zero.mp h'
        · exact absurd (sub_eq_zero.mp h') hxy_zmod
      have ha_val : s₁.1.val = s₂.1.val := by
        have hv := congrArg ZMod.val ha_eq
        rw [ZMod.val_natCast, ZMod.val_natCast,
          Nat.mod_eq_of_lt (by have := s₁.1.isLt; omega),
          Nat.mod_eq_of_lt (by have := s₂.1.isLt; omega)] at hv
        omega
      have hb_eq : (s₁.2.val : ZMod p) = (s₂.2.val : ZMod p) := by
        rw [ha_eq] at h1
        linear_combination h1
      have hb_val : s₁.2.val = s₂.2.val := by
        have hv := congrArg ZMod.val hb_eq
        rw [ZMod.val_natCast, ZMod.val_natCast,
          Nat.mod_eq_of_lt s₁.2.isLt, Nat.mod_eq_of_lt s₂.2.isLt] at hv
        exact hv
      exact Prod.ext (Fin.ext ha_val) (Fin.ext hb_val)
    calc
      ((Finset.univ : Finset (CWSeed U)).filter
          (fun s => cwHash U r s x = cwHash U r s y)).card
        ≤ ((Finset.univ : Finset (Fin p × Fin p)).filter
            (fun q => q.1 ≠ q.2 ∧ q.1.val % (r + 1) = q.2.val % (r + 1))).card := by
          refine Finset.card_le_card_of_injOn φ ?_ (fun s₁ _ s₂ _ h => hφ_inj h)
          intro s hs
          have hs' := Finset.mem_coe.mp hs
          simp only [mem_filter, mem_univ, true_and] at hs'
          rw [Finset.mem_coe, mem_filter]
          refine ⟨mem_univ _, hφ_ne s, ?_⟩
          exact congrArg Fin.val hs'
      _ ≤ p * ((p - 1) / (r + 1)) := card_mod_collisions_le p (r + 1) hp2
  change IsUniversalHash (PMF.uniformOfFintype (CWSeed U)) (cwHash U r)
    (Fintype.card (Fin (r + 1)) : ℝ≥0∞)⁻¹
  have h1 : IsUniversalHash (PMF.uniformOfFintype (CWSeed U)) (cwHash U r)
      ((p * ((p - 1) / (r + 1)) : ℕ) / (Fintype.card (CWSeed U) : ℝ≥0∞)) :=
    IsUniversalHash.of_card_le hbound
  refine h1.mono ?_
  rw [hcard_seed, Fintype.card_fin]
  have hpos_seed : ((p - 1) * p : ℕ) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hmul_le : p * ((p - 1) / (r + 1)) * (r + 1) ≤ (p - 1) * p := by
    have hdiv := Nat.div_mul_le_self (p - 1) (r + 1)
    calc p * ((p - 1) / (r + 1)) * (r + 1)
        = p * (((p - 1) / (r + 1)) * (r + 1)) := by ring
      _ ≤ p * (p - 1) := Nat.mul_le_mul_left p hdiv
      _ = (p - 1) * p := Nat.mul_comm _ _
  rw [ENNReal.div_le_iff_le_mul (Or.inl (by exact_mod_cast hpos_seed))
    (Or.inl (ENNReal.natCast_ne_top _))]
  rw [mul_comm ((r + 1 : ℕ) : ℝ≥0∞)⁻¹, ← div_eq_mul_inv]
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast Nat.succ_ne_zero r))
    (Or.inl (ENNReal.natCast_ne_top _))]
  exact_mod_cast hmul_le

/-! ## Part 2: Verified Generic Binary Search -/

/-- Binary search on `[lo, hi)` for the largest `idx ∈ [lo, hi)` satisfying a downward-closed
Boolean predicate `P`. Returns `(idx, probes)`. -/
def bsearchMaxAux (P : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, lo, _ => (lo, 0)
  | fuel + 1, lo, hi =>
    if lo + 1 ≥ hi then (lo, 0)
    else
      let mid := (lo + hi) / 2
      if P mid then
        let res := bsearchMaxAux P fuel mid hi
        (res.1, res.2 + 1)
      else
        let res := bsearchMaxAux P fuel lo mid
        (res.1, res.2 + 1)

theorem bsearchMaxAux_steps_le (P : ℕ → Bool) (fuel lo hi : ℕ) :
    (bsearchMaxAux P fuel lo hi).2 ≤ fuel := by
  induction fuel generalizing lo hi with
  | zero => simp [bsearchMaxAux]
  | succ f ih =>
    simp only [bsearchMaxAux]
    split_ifs
    · omega
    · have := ih ((lo + hi) / 2) hi; omega
    · have := ih lo ((lo + hi) / 2); omega

/-- Correctness and probe bound for `bsearchMaxAux`. -/
theorem bsearchMaxAux_spec (P : ℕ → Bool) (fuel lo hi : ℕ)
    (hlo : lo < hi) (hlen : hi - lo ≤ 2 ^ fuel)
    (hP0 : P lo = true)
    (hdown : ∀ a b, lo ≤ a → a ≤ b → b < hi → P b = true → P a = true) :
    let res := bsearchMaxAux P fuel lo hi
    lo ≤ res.1 ∧ res.1 < hi ∧ P res.1 = true ∧
      (∀ j, res.1 < j → j < hi → P j = false) ∧ res.2 ≤ fuel := by
  induction fuel generalizing lo hi with
  | zero =>
    simp only [bsearchMaxAux]
    have hhi : hi = lo + 1 := by simp at hlen; omega
    refine ⟨le_rfl, hlo, hP0, fun j hj1 hj2 => by omega, le_rfl⟩
  | succ f ih =>
    simp only [bsearchMaxAux]
    split_ifs with hbase hmid
    · refine ⟨le_rfl, hlo, hP0, fun j hj1 hj2 => by omega, Nat.zero_le _⟩
    · have hmid_lo : lo < (lo + hi) / 2 := by omega
      have hmid_hi : (lo + hi) / 2 < hi := by omega
      have hspan : hi - (lo + hi) / 2 ≤ 2 ^ f := by
        have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
      have hrec := ih ((lo + hi) / 2) hi hmid_hi hspan hmid
        (fun a b ha hab hb hPb => hdown a b (by omega) hab hb hPb)
      dsimp only at hrec ⊢
      exact ⟨by omega, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, by omega⟩
    · have hmid_lo : lo < (lo + hi) / 2 := by omega
      have hmid_hi : (lo + hi) / 2 < hi := by omega
      have hspan : (lo + hi) / 2 - lo ≤ 2 ^ f := by
        have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
      have hmid_false : P ((lo + hi) / 2) = false := by
        cases h : P ((lo + hi) / 2)
        · rfl
        · exact absurd h hmid
      have hrec := ih lo ((lo + hi) / 2) hmid_lo hspan hP0
        (fun a b ha hab hb hPb => hdown a b ha hab (by omega) hPb)
      dsimp only at hrec ⊢
      refine ⟨hrec.1, by omega, hrec.2.2.1, ?_, by omega⟩
      intro j hj1 hj2
      by_cases hjm : j < (lo + hi) / 2
      · exact hrec.2.2.2.1 j hj1 hjm
      · cases hPj : P j with
        | false => rfl
        | true =>
          have := hdown ((lo + hi) / 2) j (by omega) (by omega) hj2 hPj
          rw [hmid_false] at this
          cases this

/-- Binary search wrapper with fuel `Nat.clog 2 (hi - lo)`. -/
def bsearchMax (P : ℕ → Bool) (lo hi : ℕ) : ℕ × ℕ :=
  bsearchMaxAux P (Nat.clog 2 (hi - lo)) lo hi

theorem bsearchMax_steps_le (P : ℕ → Bool) (lo hi : ℕ) :
    (bsearchMax P lo hi).2 ≤ Nat.clog 2 (hi - lo) :=
  bsearchMaxAux_steps_le P (Nat.clog 2 (hi - lo)) lo hi

theorem bsearchMax_spec (P : ℕ → Bool) {lo hi : ℕ} (hlo : lo < hi)
    (hP0 : P lo = true)
    (hdown : ∀ a b, lo ≤ a → a ≤ b → b < hi → P b = true → P a = true) :
    let res := bsearchMax P lo hi
    lo ≤ res.1 ∧ res.1 < hi ∧ P res.1 = true ∧
      (∀ j, res.1 < j → j < hi → P j = false) ∧ res.2 ≤ Nat.clog 2 (hi - lo) :=
  bsearchMaxAux_spec P (Nat.clog 2 (hi - lo)) lo hi hlo
    (Nat.le_pow_clog (by decide : 1 < 2) (hi - lo)) hP0 hdown

/-! ## Part 3: Willard's (1983) Static Y-Fast Trie on FKS Perfect Hashing -/

/-- Injective encoding `nodeCode ℓ p = 2^ℓ + p` of a level-`ℓ` binary-trie prefix `p < 2^ℓ`. -/
def nodeCode (ℓ p : ℕ) : ℕ := 2 ^ ℓ + p

theorem nodeCode_lt {k ℓ p : ℕ} (hℓ : ℓ ≤ k) (hp : p < 2 ^ ℓ) :
    nodeCode ℓ p < 2 ^ (k + 1) := by
  have h1 : 2 ^ ℓ + p < 2 ^ (ℓ + 1) := by
    have : 2 ^ (ℓ + 1) = 2 ^ ℓ + 2 ^ ℓ := by ring
    omega
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))

theorem nodeCode_inj {ℓ₁ p₁ ℓ₂ p₂ : ℕ} (hp₁ : p₁ < 2 ^ ℓ₁) (hp₂ : p₂ < 2 ^ ℓ₂)
    (heq : nodeCode ℓ₁ p₁ = nodeCode ℓ₂ p₂) : ℓ₁ = ℓ₂ ∧ p₁ = p₂ := by
  simp only [nodeCode] at heq
  have hℓ : ℓ₁ = ℓ₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 2 ^ (ℓ₁ + 1) ≤ 2 ^ ℓ₂ := Nat.pow_le_pow_right (by decide) (by omega)
      have : 2 ^ (ℓ₁ + 1) = 2 ^ ℓ₁ + 2 ^ ℓ₁ := by ring
      omega
    · have hpow : 2 ^ (ℓ₂ + 1) ≤ 2 ^ ℓ₁ := Nat.pow_le_pow_right (by decide) (by omega)
      have : 2 ^ (ℓ₂ + 1) = 2 ^ ℓ₂ + 2 ^ ℓ₂ := by ring
      omega
  subst hℓ
  exact ⟨rfl, by omega⟩

/-- The `m = ⌈d / k⌉` block-representative keys `rep_j = keys[j * k]` for a key list `keys` and
block size `k ≥ 1`. -/
def blockReps (keys : List ℕ) (k : ℕ) : List ℕ :=
  (List.range ((keys.length + k - 1) / k)).map (fun j => keys.getD (j * k) 0)

theorem blockReps_length (keys : List ℕ) (k : ℕ) :
    (blockReps keys k).length = (keys.length + k - 1) / k := by
  simp [blockReps]

/-- All active X-fast trie node codes for representatives `reps` of `k`-bit integers, as a finset
of `Fin (2^(k + 1))`. -/
def activeNodeFinset (k : ℕ) (reps : List ℕ) (hreps : ∀ r ∈ reps, r < 2 ^ k) :
    Finset (Fin (2 ^ (k + 1))) :=
  (Finset.range (k + 1)).attach.biUnion fun ⟨ℓ, hℓ⟩ =>
    (Finset.range reps.length).image fun j =>
      ⟨nodeCode ℓ ((reps.getD j 0) / 2 ^ (k - ℓ)), by
        have hℓk : ℓ ≤ k := by have := Finset.mem_range.mp hℓ; omega
        apply nodeCode_lt hℓk
        by_cases hj : j < reps.length
        · have hmem : reps.getD j 0 ∈ reps := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
            exact List.getElem_mem hj
          have hr : reps.getD j 0 < 2 ^ k := hreps _ hmem
          have hpow : 2 ^ k = 2 ^ ℓ * 2 ^ (k - ℓ) := by
            rw [← pow_add]; congr 1; omega
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← hpow]
          exact hr
        · have h0 : reps.getD j 0 = 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
          rw [h0, Nat.zero_div]
          exact Nat.two_pow_pos ℓ⟩

/-- Cardinality of `activeNodeFinset` is at most `(k + 1) * reps.length`. -/
theorem card_activeNodeFinset_le (k : ℕ) (reps : List ℕ) (hreps : ∀ r ∈ reps, r < 2 ^ k) :
    (activeNodeFinset k reps hreps).card ≤ (k + 1) * reps.length := by
  calc
    (activeNodeFinset k reps hreps).card
      ≤ ∑ ℓ ∈ (Finset.range (k + 1)).attach,
          ((Finset.range reps.length).image fun j => _).card := Finset.card_biUnion_le
    _ ≤ ∑ _ℓ ∈ (Finset.range (k + 1)).attach, (Finset.range reps.length).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = (k + 1) * reps.length := by simp

/-- For `1 ≤ k < d`, `(k + 1) * ⌈d / k⌉ ≤ 3 * d`. -/
theorem activeNode_count_le_three_mul (k d : ℕ) (hk : 1 ≤ k) (hkd : k < d) :
    (k + 1) * ((d + k - 1) / k) ≤ 3 * d := by
  have hkm : k * ((d + k - 1) / k) ≤ d + k - 1 := by
    rw [mul_comm]; exact Nat.div_mul_le_self (d + k - 1) k
  by_cases hk1 : k = 1
  · subst hk1
    simp only [Nat.add_sub_cancel, Nat.div_one]
    omega
  · have hm_lt : (d + k - 1) / k ≤ d := by
      have h2 : 2 * ((d + k - 1) / k) ≤ k * ((d + k - 1) / k) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hsplit : (k + 1) * ((d + k - 1) / k) = k * ((d + k - 1) / k) + (d + k - 1) / k := by
      ring
    omega

/-- FKS-backed X-fast trie component over the block representatives for `k`-bit keys. -/
structure FksXFast (k : ℕ) where
  /-- Distinct active trie node codes stored in the FKS table. -/
  activeKeys : List (Fin (2 ^ (k + 1)))
  /-- Valid FKS two-level perfect hash table over `activeKeys` using `cwFamily`. -/
  desc : PerfectHashing.Description (cwFamily (2 ^ (k + 1)))
  /-- FKS validity certificate (injective secondary hashes + `size ≤ 5 * activeKeys.length + 2`). -/
  valid : PerfectHashing.Valid desc activeKeys
  /-- Parallel payload array storing `(minRepIdx, maxRepIdx)` at `PerfectHashing.slot`. -/
  payload : Fin (PerfectHashing.size desc activeKeys) → ℕ × ℕ

/-- Lookup a level-`ℓ` prefix `p < 2^ℓ` in an `FksXFast` table using `PerfectHashing.runLookup`
(at most `3` FKS cell probes + `1` payload read = `4` cell probes). -/
noncomputable def FksXFast.lookupNode {k : ℕ} (xf : FksXFast k) (ℓ p : ℕ)
    (hℓ : ℓ ≤ k) (hp : p < 2 ^ ℓ) : Option (ℕ × ℕ) :=
  let code : Fin (2 ^ (k + 1)) := ⟨nodeCode ℓ p, nodeCode_lt hℓ hp⟩
  if PerfectHashing.runLookup (cwFamily (2 ^ (k + 1)))
      (PerfectHashing.memory xf.desc xf.activeKeys) code then
    let s := PerfectHashing.slot xf.desc xf.activeKeys code
    if hs : s < PerfectHashing.size xf.desc xf.activeKeys then
      some (xf.payload ⟨s, hs⟩)
    else none
  else none

/-- Key-bit width `k = Nat.clog 2 (n + 2)` of a `YFastTrie n Val`. -/
def yfastBits (n : ℕ) : ℕ := Nat.clog 2 (n + 2)

theorem one_le_yfastBits (n : ℕ) : 1 ≤ yfastBits n := by
  unfold yfastBits
  have h : 0 < Nat.clog 2 (n + 2) := Nat.clog_pos (by decide : 1 < 2) (by omega)
  omega

theorem lt_two_pow_yfastBits (n : ℕ) : n + 1 < 2 ^ yfastBits n := by
  unfold yfastBits
  have := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
  omega

/-- Willard's (1983) static Y-fast trie over keys in `[0, n]` with arbitrary payload type `Val`. -/
structure YFastTrie (n : ℕ) (Val : Type) where
  /-- Sorted `(key, value)` array. -/
  entries : Array (ℕ × Val)
  /-- Optional FKS-backed X-fast trie on block minima (present when `k < entries.size`). -/
  xfast : Option (FksXFast (yfastBits n))

/-- Word space of a `YFastTrie n Val`: `3` words per `(key, value)` entry + `6` words per FKS
table cell (top/bucket/key + 2-word payload) + `10` header words. -/
noncomputable def YFastTrie.spaceWords {n : ℕ} {Val : Type} (T : YFastTrie n Val) : ℕ :=
  10 + 3 * T.entries.size +
    match T.xfast with
    | none => 0
    | some xf => 6 * PerfectHashing.size xf.desc xf.activeKeys

/-- Helper computing `(jBlock, levelProbes)` in the X-fast trie for `w < 2^k`. -/
noncomputable def FksXFast.findBlock {k : ℕ} (xf : FksXFast k) (w : ℕ) (hw : w < 2 ^ k) :
    ℕ × ℕ :=
  let hasLevel : ℕ → Bool := fun ℓ =>
    if hℓ : ℓ ≤ k then
      (xf.lookupNode ℓ (w / 2 ^ (k - ℓ)) hℓ (by
        have hpow : 2 ^ k = 2 ^ ℓ * 2 ^ (k - ℓ) := by rw [← pow_add]; congr 1; omega
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← hpow]; exact hw)).isSome
    else false
  let lres := bsearchMax hasLevel 0 (k + 1)
  let ℓ := lres.1
  let jBlock : ℕ :=
    if hℓ : ℓ ≤ k then
      match xf.lookupNode ℓ (w / 2 ^ (k - ℓ)) hℓ (by
        have hpow : 2 ^ k = 2 ^ ℓ * 2 ^ (k - ℓ) := by rw [← pow_add]; congr 1; omega
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← hpow]; exact hw) with
      | none => 0
      | some (minIdx, maxIdx) =>
        if ℓ = k then minIdx
        else if (w / 2 ^ (k - 1 - ℓ)) % 2 = 1 then maxIdx
        else minIdx - 1
    else 0
  (jBlock, lres.2)

theorem FksXFast.findBlock_probes_le {k : ℕ} (xf : FksXFast k) (w : ℕ) (hw : w < 2 ^ k) :
    (xf.findBlock w hw).2 ≤ Nat.clog 2 (k + 1) := by
  simp only [FksXFast.findBlock]
  simpa using bsearchMax_steps_le _ 0 (k + 1)

/-- Predecessor query on `YFastTrie n Val`, returning `(Option (ℕ × Val), probes)`. -/
noncomputable def YFastTrie.predQueryWithProbes {n : ℕ} {Val : Type}
    (T : YFastTrie n Val) (w : ℕ) : Option (ℕ × Val) × ℕ :=
  let d := T.entries.size
  let k := yfastBits n
  if hd : d = 0 then (none, 1)
  else
    let e0 := T.entries[0]'(by omega)
    if w < e0.1 then (none, 2)
    else
      let keyLe : ℕ → Bool := fun i =>
        match T.entries[i]? with
        | some e => decide (e.1 ≤ w)
        | none => false
      match T.xfast with
      | none =>
        let res := bsearchMax keyLe 0 d
        (T.entries[res.1]?, res.2 + 2)
      | some xf =>
        if hw : w < 2 ^ k then
          let fb := xf.findBlock w hw
          let lo := fb.1 * k
          let hi := min ((fb.1 + 1) * k) d
          let bres := bsearchMax keyLe lo hi
          (T.entries[bres.1]?, 4 * fb.2 + bres.2 + 6)
        else
          (T.entries[d - 1]?, 2)

/-- Pure predecessor answer of `YFastTrie`. -/
noncomputable def YFastTrie.predQuery {n : ℕ} {Val : Type} (T : YFastTrie n Val) (w : ℕ) :
    Option (ℕ × Val) :=
  (T.predQueryWithProbes w).1

/-- Worst-case probe count of `YFastTrie.predQueryWithProbes` when `xfast = none → d ≤ k`. -/
theorem YFastTrie.queryProbes_le {n : ℕ} {Val : Type} (T : YFastTrie n Val)
    (hsmall : T.xfast = none → T.entries.size ≤ yfastBits n) (w : ℕ) :
    (T.predQueryWithProbes w).2 ≤ 5 * Nat.clog 2 (yfastBits n + 1) + 6 := by
  unfold YFastTrie.predQueryWithProbes
  dsimp only
  by_cases hd : T.entries.size = 0
  · simp [hd]
  · simp only [hd, ↓reduceDIte]
    by_cases hw0 : w < (T.entries[0]'(by omega)).1
    · simp [hw0]
    · simp only [hw0, ↓reduceIte]
      cases hxf : T.xfast with
      | none =>
        dsimp only
        have hd_le : T.entries.size ≤ yfastBits n := hsmall hxf
        have h1 := bsearchMax_steps_le
          (fun i => match T.entries[i]? with | some e => decide (e.1 ≤ w) | none => false)
          0 T.entries.size
        have h2 : Nat.clog 2 (T.entries.size - 0) ≤ Nat.clog 2 (yfastBits n + 1) :=
          Nat.clog_mono_right 2 (by omega)
        omega
      | some xf =>
        dsimp only
        by_cases hwk : w < 2 ^ yfastBits n
        · simp only [hwk, ↓reduceDIte]
          have hl := xf.findBlock_probes_le w hwk
          set jB := (xf.findBlock w hwk).1
          have hb := bsearchMax_steps_le
            (fun i => match T.entries[i]? with | some e => decide (e.1 ≤ w) | none => false)
            (jB * yfastBits n) (min ((jB + 1) * yfastBits n) T.entries.size)
          have hdiff : min ((jB + 1) * yfastBits n) T.entries.size - jB * yfastBits n ≤
              yfastBits n + 1 := by
            have : (jB + 1) * yfastBits n = jB * yfastBits n + yfastBits n := by ring
            omega
          have h2 : Nat.clog 2 (min ((jB + 1) * yfastBits n) T.entries.size - jB * yfastBits n) ≤
              Nat.clog 2 (yfastBits n + 1) := Nat.clog_mono_right 2 hdiff
          omega
        · simp [hwk]

/-- Existence of a valid `FksXFast` table for any duplicate-free list of keys `< 2^(k + 1)` and
arbitrary payload function, backed by `PerfectHashing.build (cwFamily (2^(k + 1)))` with verified
expected `O(m)` seed draws and hash evaluations (`expectedCost_build_draw_le`,
`expectedCost_build_eval_le`). -/
theorem exists_fksXFast {k : ℕ} (keys : List (Fin (2 ^ (k + 1)))) (hnd : keys.Nodup)
    (pay : Fin (2 ^ (k + 1)) → ℕ × ℕ) :
    (∃ xf : FksXFast k,
      xf.activeKeys = keys ∧
      PerfectHashing.size xf.desc keys ≤ 5 * keys.length + 2 ∧
      ∀ ℓ p (hℓ : ℓ ≤ k) (hp : p < 2 ^ ℓ),
        let code : Fin (2 ^ (k + 1)) := ⟨nodeCode ℓ p, nodeCode_lt hℓ hp⟩
        xf.lookupNode ℓ p hℓ hp = if code ∈ keys then some (pay code) else none) ∧
    (∀ fuel,
      Cslib.OracleComp.expectedCost (PerfectHashing.answer (cwFamily (2 ^ (k + 1))))
        PerfectHashing.drawCost (PerfectHashing.build (cwFamily (2 ^ (k + 1))) fuel keys) ≤
          2 * ((keys.length - 1 + 2 : ℕ) : ℝ≥0∞) ∧
      Cslib.OracleComp.expectedCost (PerfectHashing.answer (cwFamily (2 ^ (k + 1))))
        PerfectHashing.evalCost (PerfectHashing.build (cwFamily (2 ^ (k + 1))) fuel keys) ≤
          4 * keys.length) := by
  have hU : ∀ r, IsTwoUniversal ((cwFamily (2 ^ (k + 1))).seed r)
      ((cwFamily (2 ^ (k + 1))).hash r) := cwFamily_isTwoUniversal (2 ^ (k + 1))
  refine ⟨?_, fun fuel =>
    ⟨PerfectHashing.expectedCost_build_draw_le hU fuel hnd,
     PerfectHashing.expectedCost_build_eval_le hU fuel hnd⟩⟩
  let fuel := keys.length + 3
  have hfail := PerfectHashing.evalWith_build_none_le hU fuel hnd
  have hlt1 : (((keys.length - 1 + 2 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ fuel) < 1 := by
    have hpow : keys.length - 1 + 2 < 2 ^ fuel := by
      have h1 : keys.length + 2 < 2 ^ (keys.length + 2) := Nat.lt_two_pow_self
      have h2 : 2 ^ (keys.length + 2) ≤ 2 ^ (keys.length + 3) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      dsimp only [fuel]
      omega
    have h2pos : ((2 : ℝ≥0∞) ^ fuel) ≠ 0 := by positivity
    have h2top : ((2 : ℝ≥0∞) ^ fuel) ≠ ⊤ := ENNReal.pow_ne_top (by simp)
    rw [← ENNReal.inv_pow, ← div_eq_mul_inv, ENNReal.div_lt_iff (Or.inl h2pos) (Or.inl h2top),
      one_mul]
    exact_mod_cast hpow
  have hnone_lt1 :
      Cslib.OracleComp.evalWith (PerfectHashing.answer (cwFamily (2 ^ (k + 1))))
        (PerfectHashing.build (cwFamily (2 ^ (k + 1))) fuel keys) none < 1 :=
    lt_of_le_of_lt hfail hlt1
  have hex_some : ∃ D, some D ∈
      (Cslib.OracleComp.evalWith (PerfectHashing.answer (cwFamily (2 ^ (k + 1))))
        (PerfectHashing.build (cwFamily (2 ^ (k + 1))) fuel keys)).support := by
    by_contra hall
    push Not at hall
    let μ := Cslib.OracleComp.evalWith (PerfectHashing.answer (cwFamily (2 ^ (k + 1))))
      (PerfectHashing.build (cwFamily (2 ^ (k + 1))) fuel keys)
    have htsum : μ none = 1 := by
      have h1 := μ.tsum_coe
      rw [tsum_eq_single none] at h1
      · exact h1
      · intro o ho
        cases o with
        | none => exact absurd rfl ho
        | some D =>
          by_contra hne
          exact hall D (by rw [PMF.mem_support_iff]; exact hne)
    exact (ne_of_lt hnone_lt1) htsum
  obtain ⟨D, hDmem⟩ := hex_some
  have hvalid : PerfectHashing.Valid D keys :=
    PerfectHashing.valid_of_mem_support_build hnd hDmem
  have hsize : PerfectHashing.size D keys ≤ 5 * keys.length + 2 :=
    PerfectHashing.size_le hvalid
  let payload : Fin (PerfectHashing.size D keys) → ℕ × ℕ := fun idx =>
    match keys.find? (fun x => decide (PerfectHashing.slot D keys x = idx.val)) with
    | some x => pay x
    | none => (0, 0)
  refine ⟨⟨keys, D, hvalid, payload⟩, rfl, hsize, ?_⟩
  intro ℓ p hℓ hp
  dsimp only
  simp only [FksXFast.lookupNode]
  set code : Fin (2 ^ (k + 1)) := ⟨nodeCode ℓ p, nodeCode_lt hℓ hp⟩
  rw [PerfectHashing.runLookup_memory hvalid.secondaryInjective code]
  by_cases hmem : code ∈ keys
  · have hsl : PerfectHashing.slot D keys code < PerfectHashing.size D keys :=
      PerfectHashing.slot_lt_size hmem
    simp only [hmem, decide_true, ↓reduceIte, hsl, ↓reduceDIte, payload]
    obtain ⟨y, hy⟩ : ∃ y,
        keys.find? (fun x => decide (PerfectHashing.slot D keys x =
          PerfectHashing.slot D keys code)) = some y :=
      Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨code, hmem, by simp⟩)
    have hy_eq : y = code :=
      PerfectHashing.slot_injOn hvalid.secondaryInjective (List.mem_of_find?_eq_some hy) hmem
        (by simpa using List.find?_some hy)
    rw [hy, hy_eq]
  · simp [hmem]

/-- Helper inequality: if `a / M < b / M` with `0 < M`, then `a < b`. -/
private theorem lt_of_div_lt {a b M : ℕ} (hM : 0 < M) (h : a / M < b / M) : a < b := by
  have h1 := Nat.div_add_mod a M
  have h2 := Nat.div_add_mod b M
  have hm := Nat.mod_lt a hM
  have hmul : M * (a / M + 1) ≤ M * (b / M) := Nat.mul_le_mul_left M h
  have hmul' : M * (a / M + 1) = M * (a / M) + M := by ring
  omega

/-- Main existence and correctness theorem for Willard's static Y-fast trie on any sorted
duplicate-free key list `keys ⊆ [0, n]` with payload `val : ℕ → Val`. -/
theorem YFastTrie.exists_for_sorted {n : ℕ} {Val : Type} (keys : List ℕ)
    (hsorted : keys.Pairwise (· < ·)) (hbound : ∀ z ∈ keys, z ≤ n) (val : ℕ → Val) :
    ∃ T : YFastTrie n Val,
      T.entries.size = keys.length ∧
      T.spaceWords ≤ 100 * keys.length + 22 ∧
      (∀ w, (T.predQueryWithProbes w).2 ≤ 5 * Nat.clog 2 (yfastBits n + 1) + 6) ∧
      (∀ w,
        match Cslib.DataStructure.OrderedSet.predecessor keys.toFinset (w + 1) with
        | none => T.predQuery w = none
        | some z => T.predQuery w = some (z, val z)) := by
  let k := yfastBits n
  have hk1 : 1 ≤ k := one_le_yfastBits n
  have h2k : n + 1 < 2 ^ k := lt_two_pow_yfastBits n
  let entries : Array (ℕ × Val) := (keys.map (fun z => (z, val z))).toArray
  have hent_size : entries.size = keys.length := by simp [entries]
  have hent_get : ∀ i (hi : i < keys.length),
      entries[i]'(by rw [hent_size]; exact hi) = (keys[i]'hi, val (keys[i]'hi)) := by
    intro i hi; simp [entries]
  have hent_get? : ∀ i (hi : i < keys.length),
      entries[i]? = some (keys[i]'hi, val (keys[i]'hi)) := by
    intro i hi
    rw [Array.getElem?_eq_getElem (by rw [hent_size]; exact hi), hent_get i hi]
  have hmono : ∀ a b (ha : a < keys.length) (hb : b < keys.length),
      a < b → keys[a]'ha < keys[b]'hb := List.pairwise_iff_getElem.mp hsorted
  have hmono_le : ∀ a b (ha : a < keys.length) (hb : b < keys.length),
      a ≤ b → keys[a]'ha ≤ keys[b]'hb := fun a b ha hb hab => by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (hmono a b ha hb hlt)
  have hpred_of_idx : ∀ w idx (hidx : idx < keys.length),
      keys[idx]'hidx ≤ w →
      (∀ j (hj : j < keys.length), idx < j → w < keys[j]'hj) →
      Cslib.DataStructure.OrderedSet.predecessor keys.toFinset (w + 1) = some (keys[idx]'hidx) := by
    intro w idx hidx hle hgt
    rw [Cslib.DataStructure.OrderedSet.predecessor_eq_some_iff]
    refine ⟨List.mem_toFinset.mpr (List.getElem_mem hidx), by omega, ?_⟩
    intro y hy hyw
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hy)
    by_cases hji : j ≤ idx
    · exact hmono_le j idx hj hidx hji
    · have := hgt j hj (by omega); omega
  by_cases hsmall : keys.length ≤ k
  · -- Small case: pure binary search on `entries`.
    let T : YFastTrie n Val := ⟨entries, none⟩
    refine ⟨T, hent_size, ?_, ?_, ?_⟩
    · simp only [T, YFastTrie.spaceWords, hent_size]; omega
    · intro w
      exact T.queryProbes_le (fun _ => by rw [hent_size]; exact hsmall) w
    · intro w
      unfold YFastTrie.predQuery YFastTrie.predQueryWithProbes
      dsimp only [T]
      by_cases hd : entries.size = 0
      · simp only [hd, ↓reduceDIte]
        have hd' : keys.length = 0 := by omega
        have hempty : keys.toFinset = ∅ := by
          rw [List.toFinset_eq_empty_iff]; exact List.eq_nil_of_length_eq_zero hd'
        rw [hempty]
        have hnone : Cslib.DataStructure.OrderedSet.predecessor (∅ : Finset ℕ) (w + 1) = none := by
          rw [Cslib.DataStructure.OrderedSet.predecessor_eq_none_iff]; simp
        rw [hnone]; trivial
      · simp only [hd, ↓reduceDIte]
        have h0 : 0 < keys.length := by omega
        by_cases hw0 : w < (entries[0]'(by omega)).1
        · simp only [hw0, ↓reduceIte]
          have hlt0 : w < keys[0]'h0 := by
            have := hent_get 0 h0; simpa [this] using hw0
          have hnone : Cslib.DataStructure.OrderedSet.predecessor keys.toFinset (w + 1) = none := by
            rw [Cslib.DataStructure.OrderedSet.predecessor_eq_none_iff]
            intro y hy
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hy)
            have := hmono_le 0 j h0 hj (Nat.zero_le j)
            omega
          rw [hnone]; trivial
        · simp only [hw0, ↓reduceIte, hent_size]
          have hle0 : keys[0]'h0 ≤ w := by
            have := hent_get 0 h0; simp only [this] at hw0; omega
          let keyLe : ℕ → Bool := fun i =>
            match entries[i]? with
            | some e => decide (e.1 ≤ w)
            | none => false
          have hP0 : keyLe 0 = true := by simp [keyLe, hent_get? 0 h0, hle0]
          have hdown : ∀ a b, 0 ≤ a → a ≤ b → b < keys.length →
              keyLe b = true → keyLe a = true := by
            intro a b _ hab hb hPb
            have ha : a < keys.length := lt_of_le_of_lt hab hb
            simp only [keyLe, hent_get? a ha, hent_get? b hb, decide_eq_true_eq] at hPb ⊢
            exact le_trans (hmono_le a b ha hb hab) hPb
          have hspec := bsearchMax_spec keyLe h0 hP0 hdown
          set idx := (bsearchMax keyLe 0 keys.length).1
          have hidx_lt : idx < keys.length := hspec.2.1
          have hidx_le : keys[idx]'hidx_lt ≤ w := by
            have h1 : keyLe idx = true := hspec.2.2.1
            simp only [keyLe, hent_get? idx hidx_lt, decide_eq_true_eq] at h1
            exact h1
          have hidx_gt : ∀ j (hj : j < keys.length), idx < j → w < keys[j]'hj := by
            intro j hj hij
            have h1 := hspec.2.2.2.1 j hij hj
            simp only [keyLe, hent_get? j hj, decide_eq_false_iff_not, not_le] at h1
            exact h1
          rw [hpred_of_idx w idx hidx_lt hidx_le hidx_gt, hent_get? idx hidx_lt]
  · -- Large case (`k < keys.length`): FKS-backed X-fast trie on block minima.
    have hkd : k < keys.length := by omega
    let m := (keys.length + k - 1) / k
    have hm_pos : 0 < m := Nat.div_pos (by omega) hk1
    have hjk_lt : ∀ j < m, j * k < keys.length := by
      intro j hj
      have hmul : (j + 1) * k ≤ keys.length + k - 1 :=
        le_trans (Nat.mul_le_mul_right k hj) (Nat.div_mul_le_self _ k)
      have : (j + 1) * k = j * k + k := by ring
      omega
    have hcov : keys.length ≤ m * k := by
      have hdiv : k * m + (keys.length + k - 1) % k = keys.length + k - 1 :=
        Nat.div_add_mod (keys.length + k - 1) k
      have hmod : (keys.length + k - 1) % k < k := Nat.mod_lt _ (by omega)
      have hcomm : m * k = k * m := Nat.mul_comm _ _
      omega
    let rep : ℕ → ℕ := fun j => keys.getD (j * k) 0
    have hrep_eq : ∀ j (hj : j < m), rep j = keys[j * k]'(hjk_lt j hj) := by
      intro j hj
      simp [rep, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hjk_lt j hj)]
    have hrep_lt2k : ∀ j < m, rep j < 2 ^ k := by
      intro j hj
      rw [hrep_eq j hj]
      have := hbound _ (List.getElem_mem (hjk_lt j hj))
      omega
    have hrep_mono : ∀ a b, a < b → b < m → rep a < rep b := by
      intro a b hab hb
      have ha : a < m := lt_trans hab hb
      rw [hrep_eq a ha, hrep_eq b hb]
      exact hmono (a * k) (b * k) (hjk_lt a ha) (hjk_lt b hb) (by nlinarith)
    have hrep_mono_le : ∀ a b, a ≤ b → b < m → rep a ≤ rep b := fun a b hab hb => by
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (hrep_mono a b hlt hb)
    let reps := blockReps keys k
    have hreps_len : reps.length = m := blockReps_length keys k
    have hreps_get : ∀ j < m, reps.getD j 0 = rep j := by
      intro j hj
      have hj' : j < (keys.length + k - 1) / k := hj
      simp only [reps, blockReps, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hj', Option.map_some, Option.getD_some, rep]
    have hreps_lt : ∀ r ∈ reps, r < 2 ^ k := by
      intro r hr
      simp only [reps, blockReps, List.mem_map, List.mem_range] at hr
      rcases hr with ⟨j, hj, rfl⟩
      exact hrep_lt2k j hj
    let activeSet := activeNodeFinset k reps hreps_lt
    let activeKeys := activeSet.toList
    have hnd_act : activeKeys.Nodup := Finset.nodup_toList activeSet
    have hact_len : activeKeys.length ≤ 3 * keys.length := by
      rw [Finset.length_toList]
      calc activeSet.card
          ≤ (k + 1) * reps.length := card_activeNodeFinset_le k reps hreps_lt
        _ = (k + 1) * m := by rw [hreps_len]
        _ ≤ 3 * keys.length := activeNode_count_le_three_mul k keys.length hk1 hkd
    let subSet (ℓ p : ℕ) : Finset ℕ :=
      (Finset.range m).filter (fun j => rep j / 2 ^ (k - ℓ) = p)
    let pay : Fin (2 ^ (k + 1)) → ℕ × ℕ := fun c =>
      let ℓ := Nat.log 2 c.val
      let p := c.val - 2 ^ ℓ
      let S := subSet ℓ p
      if hne : S.Nonempty then (S.min' hne, S.max' hne) else (0, 0)
    have hpay_node : ∀ ℓ p (hℓ : ℓ ≤ k) (hp : p < 2 ^ ℓ),
        let code : Fin (2 ^ (k + 1)) := ⟨nodeCode ℓ p, nodeCode_lt hℓ hp⟩
        (code ∈ activeKeys ↔ (subSet ℓ p).Nonempty) ∧
        (∀ hne : (subSet ℓ p).Nonempty,
          pay code = ((subSet ℓ p).min' hne, (subSet ℓ p).max' hne)) := by
      intro ℓ p hℓ hp
      dsimp only
      have hlog : Nat.log 2 (nodeCode ℓ p) = ℓ := by
        apply Nat.log_eq_of_pow_le_of_lt_pow
        · simp only [nodeCode]; omega
        · simp only [nodeCode, Nat.pow_succ]; omega
      have hsub : nodeCode ℓ p - 2 ^ ℓ = p := by simp [nodeCode]
      constructor
      · simp only [activeKeys, Finset.mem_toList, activeSet, activeNodeFinset,
          Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range,
          Finset.mem_image, Fin.ext_iff, subSet, Finset.Nonempty, mem_filter]
        constructor
        · rintro ⟨ℓ', hℓ', j, hj, hcode⟩
          have hj' : j < m := by omega
          have hr' : reps.getD j 0 < 2 ^ k := by rw [hreps_get j hj']; exact hrep_lt2k j hj'
          have hp' : reps.getD j 0 / 2 ^ (k - ℓ') < 2 ^ ℓ' := by
            have hpow : 2 ^ k = 2 ^ ℓ' * 2 ^ (k - ℓ') := by rw [← pow_add]; congr 1; omega
            rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← hpow]; exact hr'
          obtain ⟨rfl, hp_eq⟩ := nodeCode_inj hp' hp hcode
          rw [hreps_get j hj'] at hp_eq
          exact ⟨j, hj', hp_eq⟩
        · rintro ⟨j, hj, hp_eq⟩
          refine ⟨ℓ, by omega, j, by omega, ?_⟩
          rw [hreps_get j hj, hp_eq]
      · intro hne
        simp only [pay, hlog, hsub, hne, ↓reduceDIte]
    obtain ⟨⟨xf, hxf_keys, hxf_size, hxf_lookup⟩, _⟩ := exists_fksXFast activeKeys hnd_act pay
    let T : YFastTrie n Val := ⟨entries, some xf⟩
    refine ⟨T, hent_size, ?_, ?_, ?_⟩
    · simp only [T, YFastTrie.spaceWords, hent_size, hxf_keys]
      omega
    · intro w
      exact T.queryProbes_le (fun h => by simp [T] at h) w
    · intro w
      unfold YFastTrie.predQuery YFastTrie.predQueryWithProbes
      dsimp only [T]
      have hd_ne : entries.size ≠ 0 := by omega
      simp only [hd_ne, ↓reduceDIte]
      have h0 : 0 < keys.length := by omega
      by_cases hw0 : w < (entries[0]'(by omega)).1
      · simp only [hw0, ↓reduceIte]
        have hlt0 : w < keys[0]'h0 := by
          have := hent_get 0 h0; simpa [this] using hw0
        have hnone : Cslib.DataStructure.OrderedSet.predecessor keys.toFinset (w + 1) = none := by
          rw [Cslib.DataStructure.OrderedSet.predecessor_eq_none_iff]
          intro y hy
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hy)
          have := hmono_le 0 j h0 hj (Nat.zero_le j)
          omega
        rw [hnone]; trivial
      · simp only [hw0, ↓reduceIte, hent_size]
        have hle0 : keys[0]'h0 ≤ w := by
          have := hent_get 0 h0; simp only [this] at hw0; omega
        have hrep0_le : rep 0 ≤ w := by
          have h1 : rep 0 = keys[0]'h0 := by
            rw [hrep_eq 0 hm_pos]; congr 1; simp
          exact le_trans (le_of_eq h1) hle0
        by_cases hwk : w < 2 ^ yfastBits n
        · simp only [hwk, ↓reduceDIte]
          -- Analyze `xf.findBlock w hwk`.
          let hasLevel : ℕ → Bool := fun ℓ =>
            if hℓ : ℓ ≤ k then
              (xf.lookupNode ℓ (w / 2 ^ (k - ℓ)) hℓ (by
                have hpow : 2 ^ k = 2 ^ ℓ * 2 ^ (k - ℓ) := by rw [← pow_add]; congr 1; omega
                rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← hpow]; exact hwk)).isSome
            else false
          have hhas_iff : ∀ ℓ (hℓ : ℓ ≤ k),
              hasLevel ℓ = true ↔ (subSet ℓ (w / 2 ^ (k - ℓ))).Nonempty := by
            intro ℓ hℓ
            have hpw : w / 2 ^ (k - ℓ) < 2 ^ ℓ := by
              have hpow : 2 ^ k = 2 ^ ℓ * 2 ^ (k - ℓ) := by rw [← pow_add]; congr 1; omega
              rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← hpow]; exact hwk
            simp only [hasLevel, hℓ, ↓reduceDIte, hxf_lookup ℓ (w / 2 ^ (k - ℓ)) hℓ hpw]
            have hiff := (hpay_node ℓ (w / 2 ^ (k - ℓ)) hℓ hpw).1
            by_cases hmem : (⟨nodeCode ℓ (w / 2 ^ (k - ℓ)), nodeCode_lt hℓ hpw⟩ :
                Fin (2 ^ (k + 1))) ∈ activeKeys
            · simp [hmem, hiff.mp hmem]
            · simp only [hmem, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff]
              exact fun hne => hmem (hiff.mpr hne)
          have hP0 : hasLevel 0 = true := by
            rw [hhas_iff 0 (Nat.zero_le k)]
            refine ⟨0, mem_filter.mpr ⟨mem_range.mpr hm_pos, ?_⟩⟩
            simp only [Nat.sub_zero]
            rw [Nat.div_eq_of_lt (hrep_lt2k 0 hm_pos), Nat.div_eq_of_lt hwk]
          have hdown : ∀ a b, 0 ≤ a → a ≤ b → b < k + 1 →
              hasLevel b = true → hasLevel a = true := by
            intro a b _ hab hb hPb
            have ha : a ≤ k := by omega
            have hb' : b ≤ k := by omega
            rw [hhas_iff b hb'] at hPb
            rw [hhas_iff a ha]
            rcases hPb with ⟨j, hj⟩
            simp only [subSet, mem_filter, mem_range] at hj
            refine ⟨j, mem_filter.mpr ⟨mem_range.mpr hj.1, ?_⟩⟩
            have hpow : 2 ^ (k - a) = 2 ^ (k - b) * 2 ^ (b - a) := by
              rw [← pow_add]; congr 1; omega
            rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hj.2]
          have hlspec := bsearchMax_spec hasLevel (by omega : 0 < k + 1) hP0 hdown
          set ℓ := (bsearchMax hasLevel 0 (k + 1)).1
          have hℓ_le : ℓ ≤ k := by omega
          have hpw : w / 2 ^ (k - ℓ) < 2 ^ ℓ := by
            have hpow : 2 ^ k = 2 ^ ℓ * 2 ^ (k - ℓ) := by rw [← pow_add]; congr 1; omega
            rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← hpow]; exact hwk
          have hne_sub : (subSet ℓ (w / 2 ^ (k - ℓ))).Nonempty :=
            (hhas_iff ℓ hℓ_le).mp hlspec.2.2.1
          let minIdx := (subSet ℓ (w / 2 ^ (k - ℓ))).min' hne_sub
          let maxIdx := (subSet ℓ (w / 2 ^ (k - ℓ))).max' hne_sub
          have hmin_mem : minIdx ∈ subSet ℓ (w / 2 ^ (k - ℓ)) := Finset.min'_mem _ hne_sub
          have hmax_mem : maxIdx ∈ subSet ℓ (w / 2 ^ (k - ℓ)) := Finset.max'_mem _ hne_sub
          have hmin_lt : minIdx < m := (mem_filter.mp hmin_mem).1 |> mem_range.mp
          have hmax_lt : maxIdx < m := (mem_filter.mp hmax_mem).1 |> mem_range.mp
          let jBlock :=
            if ℓ = k then minIdx
            else if (w / 2 ^ (k - 1 - ℓ)) % 2 = 1 then maxIdx
            else minIdx - 1
          have hjBlock_spec : jBlock < m ∧ rep jBlock ≤ w ∧
              (∀ j', jBlock < j' → j' < m → w < rep j') := by
            by_cases hℓk : ℓ = k
            · have hmin_eq : rep minIdx = w := by
                have hdiv := (mem_filter.mp hmin_mem).2
                simp only [hℓk, Nat.sub_self, pow_zero, Nat.div_one] at hdiv
                exact hdiv
              refine ⟨by simp [jBlock, hℓk, hmin_lt], by simp [jBlock, hℓk, hmin_eq], ?_⟩
              intro j' hj'1 hj'2
              simp only [jBlock, hℓk, ↓reduceIte] at hj'1
              rw [← hmin_eq]
              exact hrep_mono minIdx j' hj'1 hj'2
            · have hℓ_lt : ℓ < k := by omega
              have hnext_empty : ¬ (subSet (ℓ + 1) (w / 2 ^ (k - (ℓ + 1)))).Nonempty := by
                intro hne'
                have htr := (hhas_iff (ℓ + 1) (by omega)).mpr hne'
                have hfl := hlspec.2.2.2.1 (ℓ + 1) (by omega) (by omega)
                rw [htr] at hfl; cases hfl
              have hpow_step : 2 ^ (k - ℓ) = 2 * 2 ^ (k - 1 - ℓ) := by
                have : k - ℓ = (k - 1 - ℓ) + 1 := by omega
                rw [this, pow_succ']
              have hdiv_step : ∀ x, x / 2 ^ (k - ℓ) = (x / 2 ^ (k - 1 - ℓ)) / 2 := fun x => by
                rw [hpow_step, mul_comm, ← Nat.div_div_eq_div_mul]
              have hbit_opp : ∀ j ∈ subSet ℓ (w / 2 ^ (k - ℓ)),
                  (rep j / 2 ^ (k - 1 - ℓ)) % 2 ≠ (w / 2 ^ (k - 1 - ℓ)) % 2 := by
                intro j hj heq_bit
                simp only [subSet, mem_filter, mem_range] at hj
                have hdiv_eq : rep j / 2 ^ (k - 1 - ℓ) = w / 2 ^ (k - 1 - ℓ) := by
                  have h1 := Nat.div_add_mod (rep j / 2 ^ (k - 1 - ℓ)) 2
                  have h2 := Nat.div_add_mod (w / 2 ^ (k - 1 - ℓ)) 2
                  have h3 : (rep j / 2 ^ (k - 1 - ℓ)) / 2 = (w / 2 ^ (k - 1 - ℓ)) / 2 := by
                    rw [← hdiv_step, ← hdiv_step, hj.2]
                  omega
                have hsub_eq : k - (ℓ + 1) = k - 1 - ℓ := by omega
                exact hnext_empty ⟨j, mem_filter.mpr ⟨mem_range.mpr hj.1, by rwa [hsub_eq]⟩⟩
              by_cases hbit : (w / 2 ^ (k - 1 - ℓ)) % 2 = 1
              · have hjB : jBlock = maxIdx := by simp [jBlock, hℓk, hbit]
                rw [hjB]
                have hmax_lt_w : rep maxIdx < w := by
                  have h0b : (rep maxIdx / 2 ^ (k - 1 - ℓ)) % 2 = 0 := by
                    have hne := hbit_opp maxIdx hmax_mem; omega
                  have hdiv_lt : rep maxIdx / 2 ^ (k - 1 - ℓ) < w / 2 ^ (k - 1 - ℓ) := by
                    have h1 := Nat.div_add_mod (rep maxIdx / 2 ^ (k - 1 - ℓ)) 2
                    have h2 := Nat.div_add_mod (w / 2 ^ (k - 1 - ℓ)) 2
                    have h3 : (rep maxIdx / 2 ^ (k - 1 - ℓ)) / 2 = (w / 2 ^ (k - 1 - ℓ)) / 2 := by
                      rw [← hdiv_step, ← hdiv_step, (mem_filter.mp hmax_mem).2]
                    omega
                  exact lt_of_div_lt (Nat.two_pow_pos _) hdiv_lt
                refine ⟨hmax_lt, le_of_lt hmax_lt_w, ?_⟩
                intro j' hj'1 hj'2
                have hnot_mem : j' ∉ subSet ℓ (w / 2 ^ (k - ℓ)) := fun hmem => by
                  have := Finset.le_max' _ j' hmem; omega
                have hdiv_ge : w / 2 ^ (k - ℓ) ≤ rep j' / 2 ^ (k - ℓ) := by
                  rw [← (mem_filter.mp hmax_mem).2]
                  exact Nat.div_le_div_right (le_of_lt (hrep_mono maxIdx j' hj'1 hj'2))
                have hdiv_ne : rep j' / 2 ^ (k - ℓ) ≠ w / 2 ^ (k - ℓ) := fun h =>
                  hnot_mem (mem_filter.mpr ⟨mem_range.mpr hj'2, h⟩)
                exact lt_of_div_lt (Nat.two_pow_pos (k - ℓ)) (by omega)
              · have hjB : jBlock = minIdx - 1 := by simp [jBlock, hℓk, hbit]
                rw [hjB]
                have hw_lt_min : w < rep minIdx := by
                  have h1b : (rep minIdx / 2 ^ (k - 1 - ℓ)) % 2 = 1 := by
                    have hne := hbit_opp minIdx hmin_mem; omega
                  have hdiv_lt : w / 2 ^ (k - 1 - ℓ) < rep minIdx / 2 ^ (k - 1 - ℓ) := by
                    have h1 := Nat.div_add_mod (rep minIdx / 2 ^ (k - 1 - ℓ)) 2
                    have h2 := Nat.div_add_mod (w / 2 ^ (k - 1 - ℓ)) 2
                    have h3 : (rep minIdx / 2 ^ (k - 1 - ℓ)) / 2 = (w / 2 ^ (k - 1 - ℓ)) / 2 := by
                      rw [← hdiv_step, ← hdiv_step, (mem_filter.mp hmin_mem).2]
                    omega
                  exact lt_of_div_lt (Nat.two_pow_pos (k - 1 - ℓ)) hdiv_lt
                have hmin_pos : 0 < minIdx := by
                  by_contra h0'
                  have h0eq : minIdx = 0 := by omega
                  rw [h0eq] at hw_lt_min; omega
                have hpred_not : minIdx - 1 ∉ subSet ℓ (w / 2 ^ (k - ℓ)) := fun hmem => by
                  have := Finset.min'_le _ (minIdx - 1) hmem; omega
                have hdiv_le : rep (minIdx - 1) / 2 ^ (k - ℓ) ≤ w / 2 ^ (k - ℓ) := by
                  rw [← (mem_filter.mp hmin_mem).2]
                  exact Nat.div_le_div_right (le_of_lt (hrep_mono (minIdx - 1) minIdx
                    (by omega) hmin_lt))
                have hdiv_ne : rep (minIdx - 1) / 2 ^ (k - ℓ) ≠ w / 2 ^ (k - ℓ) := fun h =>
                  hpred_not (mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩)
                have hpred_lt_w : rep (minIdx - 1) < w :=
                  lt_of_div_lt (Nat.two_pow_pos (k - ℓ)) (by omega)
                refine ⟨by omega, le_of_lt hpred_lt_w, ?_⟩
                intro j' hj'1 hj'2
                have hge : minIdx ≤ j' := by omega
                exact lt_of_lt_of_le hw_lt_min (hrep_mono_le minIdx j' hge hj'2)
          have hlookup_eq : xf.lookupNode ℓ (w / 2 ^ (k - ℓ)) hℓ_le hpw =
              some (minIdx, maxIdx) := by
            rw [hxf_lookup ℓ (w / 2 ^ (k - ℓ)) hℓ_le hpw]
            have hmem_act := (hpay_node ℓ (w / 2 ^ (k - ℓ)) hℓ_le hpw).1.mpr hne_sub
            simp only [hmem_act, ↓reduceIte]
            rw [(hpay_node ℓ (w / 2 ^ (k - ℓ)) hℓ_le hpw).2 hne_sub]
          have hfb_eq : (xf.findBlock w hwk).1 = jBlock := by
            unfold FksXFast.findBlock
            dsimp only
            rw [dite_eq_left_of_eq_true (eq_true hℓ_le), hlookup_eq]
          rw [hfb_eq]
          let lo := jBlock * k
          let hi := min ((jBlock + 1) * k) keys.length
          have hlo_lt : lo < hi := by
            have h1 := hjk_lt jBlock hjBlock_spec.1
            have : (jBlock + 1) * k = jBlock * k + k := by ring
            omega
          let keyLe : ℕ → Bool := fun i =>
            match entries[i]? with
            | some e => decide (e.1 ≤ w)
            | none => false
          have hlo_key_le : keys[lo]'(hjk_lt jBlock hjBlock_spec.1) ≤ w := by
            rw [← hrep_eq jBlock hjBlock_spec.1]
            exact hjBlock_spec.2.1
          have hP0_blk : keyLe lo = true := by
            simp [keyLe, hent_get? lo (hjk_lt jBlock hjBlock_spec.1), hlo_key_le]
          have hdown_blk : ∀ a b, lo ≤ a → a ≤ b → b < hi →
              keyLe b = true → keyLe a = true := by
            intro a b _ hab hb hPb
            have hb' : b < keys.length := lt_of_lt_of_le hb (min_le_right _ _)
            have ha' : a < keys.length := lt_of_le_of_lt hab hb'
            simp only [keyLe, hent_get? a ha', hent_get? b hb', decide_eq_true_eq] at hPb ⊢
            exact le_trans (hmono_le a b ha' hb' hab) hPb
          have hbspec := bsearchMax_spec keyLe hlo_lt hP0_blk hdown_blk
          set idx := (bsearchMax keyLe lo hi).1
          have hidx_lt_hi : idx < hi := hbspec.2.1
          have hidx_lt : idx < keys.length := lt_of_lt_of_le hidx_lt_hi (min_le_right _ _)
          have hidx_le : keys[idx]'hidx_lt ≤ w := by
            have h1 : keyLe idx = true := hbspec.2.2.1
            simp only [keyLe, hent_get? idx hidx_lt, decide_eq_true_eq] at h1
            exact h1
          have hidx_gt : ∀ j (hj : j < keys.length), idx < j → w < keys[j]'hj := by
            intro j hj hij
            by_cases hjhi : j < hi
            · have hfl := hbspec.2.2.2.1 j hij hjhi
              simp only [keyLe, hent_get? j hj, decide_eq_false_iff_not, not_le] at hfl
              exact hfl
            · have hjge : (jBlock + 1) * k ≤ j := by omega
              have hjb1_lt : jBlock + 1 < m := by
                by_contra hge
                have : m * k ≤ (jBlock + 1) * k := Nat.mul_le_mul_right k (by omega)
                omega
              have hrep_gt : w < rep (jBlock + 1) :=
                hjBlock_spec.2.2 (jBlock + 1) (Nat.lt_succ_self jBlock) hjb1_lt
              rw [hrep_eq (jBlock + 1) hjb1_lt] at hrep_gt
              exact lt_of_lt_of_le hrep_gt (hmono_le ((jBlock + 1) * k) j
                (hjk_lt (jBlock + 1) hjb1_lt) hj hjge)
          rw [hpred_of_idx w idx hidx_lt hidx_le hidx_gt, hent_get? idx hidx_lt]
        · simp only [hwk, ↓reduceDIte]
          have hlast_lt : keys.length - 1 < keys.length := by omega
          have hlast_le : keys[keys.length - 1]'hlast_lt ≤ w := by
            have h1 := hbound _ (List.getElem_mem hlast_lt)
            have h2k' : n + 1 < 2 ^ yfastBits n := h2k
            omega
          have hlast_gt : ∀ j (hj : j < keys.length), keys.length - 1 < j → w < keys[j]'hj :=
            fun j hj hlt => by omega
          rw [hpred_of_idx w (keys.length - 1) hlast_lt hlast_le hlast_gt,
            hent_get? (keys.length - 1) hlast_lt]

/-! ## Part 4: Co-Occurrence Data Structure (`main.tex:237-241,294`) -/

/-- The static data structure of Sections 2.2 and 3 for answering both `lmco` and `co` queries:
a Willard Y-fast trie over `Z_{S,Q}` storing `(lmco(z), ∑_{y ∈ Z, y ≤ z} y δ(y))`, plus `r₁`. -/
structure CoOccurrenceDS (n : ℕ) where
  /-- Y-fast trie over `Z_{S,Q}` storing `(lmco(z), weighted prefix sum)`. -/
  trie : YFastTrie n (ℕ × ℤ)
  /-- First minimal right endpoint `r₁` (or `n + 1` if no co-occurrence exists). -/
  r1 : ℕ

/-- Total word space of `CoOccurrenceDS n`. -/
noncomputable def CoOccurrenceDS.spaceWords {n : ℕ} (ds : CoOccurrenceDS n) : ℕ :=
  ds.trie.spaceWords + 2

/-- Answer a `lmco(w)` query (`main.tex:238`), returning `(answer, probes)`. -/
noncomputable def CoOccurrenceDS.queryLmcoWithProbes {n : ℕ} (ds : CoOccurrenceDS n) (w : ℕ) :
    ℕ × ℕ :=
  let res := ds.trie.predQueryWithProbes w
  match res.1 with
  | none => (0, res.2)
  | some (_, (lm, _)) => (lm, res.2)

/-- Answer a `co(w)` query (`main.tex:294`), returning `(answer, probes)`. -/
noncomputable def CoOccurrenceDS.queryCoWithProbes {n : ℕ} (ds : CoOccurrenceDS n) (w : ℕ) :
    ℕ × ℕ :=
  let res := ds.trie.predQueryWithProbes w
  let sumLmco : ℤ :=
    match res.1 with
    | none => 0
    | some (_, (lm, wsum)) => ((w : ℤ) + 1) * (lm : ℤ) - wsum
  let ans : ℤ := sumLmco - max ((w : ℤ) - (ds.r1 : ℤ)) 0
  (ans.toNat, res.2 + 1)

/-- Bridge `Cslib.DataStructure.OrderedSet.predecessor (nonzeroSet S Q) (w + 1)` to `predVal`. -/
private theorem predecessor_nonzeroSet_eq_predVal {α : Type*} (S : List α) (Q : Finset α) (w : ℕ) :
    Cslib.DataStructure.OrderedSet.predecessor (nonzeroSet S Q) (w + 1) = predVal S Q w := by
  cases hp : predVal S Q w with
  | none =>
    rw [Cslib.DataStructure.OrderedSet.predecessor_eq_none_iff]
    intro y hy
    have := (predVal_eq_none_iff.mp hp) y hy
    omega
  | some z =>
    obtain ⟨hz, hzw, hmax⟩ := predVal_eq_some_iff.mp hp
    rw [Cslib.DataStructure.OrderedSet.predecessor_eq_some_iff]
    exact ⟨hz, by omega, fun y hy hyw => hmax y hy (by omega)⟩

/-- **Theorem 1(a) data structure existence** (`main.tex:125-128,237-241,294`):
For every string `S` of length `n` and query set `Q` with `2 ≤ |Q|`, there exists a
`CoOccurrenceDS n` using `O(d)` words (`≤ 100 d + 24`, with `d² ≤ 5 n q`) that answers every
`lmco(w)` and `co(w)` query (`w ≤ n`) exactly in `O(log log n)` worst-case probes. -/
theorem CoOccurrenceDS.exists_for_string {α : Type*} (S : List α) {Q : Finset α}
    (hQ : 2 ≤ Q.card) :
    ∃ ds : CoOccurrenceDS S.length,
      ds.spaceWords ≤ 100 * paramD S Q + 24 ∧
      paramD S Q ^ 2 ≤ 5 * S.length * Q.card ∧
      (∀ w, (ds.queryLmcoWithProbes w).2 ≤ 5 * Nat.clog 2 (yfastBits S.length + 1) + 7) ∧
      (∀ w, (ds.queryCoWithProbes w).2 ≤ 5 * Nat.clog 2 (yfastBits S.length + 1) + 7) ∧
      (∀ w ≤ S.length, (ds.queryLmcoWithProbes w).1 = lmco S Q w) ∧
      (∀ w ≤ S.length, (ds.queryCoWithProbes w).1 = co S Q w) := by
  let keys := nonzeroList S Q
  have hsorted : keys.Pairwise (· < ·) := nonzeroList_pairwise_lt S Q
  have hbound : ∀ z ∈ keys, z ≤ S.length := fun z hz =>
    (mem_nonzeroSet.mp (mem_nonzeroList.mp hz)).2.1
  let val : ℕ → ℕ × ℤ := fun z =>
    (lmco S Q z, ∑ y ∈ (nonzeroSet S Q).filter (· ≤ z), (y : ℤ) * delta S Q y)
  obtain ⟨T, _, hTspace, hTprobes, hTpred⟩ :=
    YFastTrie.exists_for_sorted (n := S.length) keys hsorted hbound val
  have htoFin : keys.toFinset = nonzeroSet S Q := by
    ext x; simp [keys, mem_nonzeroList]
  let ds : CoOccurrenceDS S.length := ⟨T, firstRightEndpoint S Q⟩
  refine ⟨ds, ?_, paramD_sq_le S hQ, ?_, ?_, ?_, ?_⟩
  · simp only [ds, CoOccurrenceDS.spaceWords]
    rw [nonzeroList_length] at hTspace
    omega
  · intro w
    have := hTprobes w
    simp only [ds, CoOccurrenceDS.queryLmcoWithProbes]
    cases h : (T.predQueryWithProbes w).1 <;> simp only [] <;> omega
  · intro w
    have := hTprobes w
    simp only [ds, CoOccurrenceDS.queryCoWithProbes]
    omega
  · intro w hw
    have hp := hTpred w
    rw [htoFin, predecessor_nonzeroSet_eq_predVal] at hp
    simp only [ds, CoOccurrenceDS.queryLmcoWithProbes]
    cases hpv : predVal S Q w with
    | none =>
      rw [hpv] at hp
      have hq : (T.predQueryWithProbes w).1 = none := hp
      rw [hq]
      exact (lmco_eq_zero_of_predVal_none S hQ hw hpv).symm
    | some z =>
      rw [hpv] at hp
      have hq : (T.predQueryWithProbes w).1 = some (z, val z) := hp
      rw [hq]
      exact (lmco_eq_lmco_predVal S hQ hw hpv).symm
  · intro w hw
    have hp := hTpred w
    rw [htoFin, predecessor_nonzeroSet_eq_predVal] at hp
    simp only [ds, CoOccurrenceDS.queryCoWithProbes]
    have hco_eq := co_eq_pred_formula S hQ hw
    cases hpv : predVal S Q w with
    | none =>
      rw [hpv] at hp
      have hq : (T.predQueryWithProbes w).1 = none := hp
      rw [hq]
      have hlm0 := lmco_eq_zero_of_predVal_none S hQ hw hpv
      have hfilt0 : (nonzeroSet S Q).filter (· ≤ w) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        have := (predVal_eq_none_iff.mp hpv) y (mem_filter.mp hy).1
        have := (mem_filter.mp hy).2
        omega
      rw [hlm0, hfilt0, Finset.sum_empty] at hco_eq
      simp only [Nat.cast_zero, mul_zero, sub_zero] at hco_eq
      have hco_int :
          (0 - max ((w : ℤ) - (firstRightEndpoint S Q : ℤ)) 0) = (co S Q w : ℤ) := by
        linarith
      rw [hco_int, Int.toNat_natCast]
    | some z =>
      rw [hpv] at hp
      have hq : (T.predQueryWithProbes w).1 = some (z, val z) := hp
      rw [hq]
      obtain ⟨hzmem, hzw, hmax⟩ := predVal_eq_some_iff.mp hpv
      have hlmz : lmco S Q w = lmco S Q z := lmco_eq_lmco_predVal S hQ hw hpv
      have hfilt_eq : (nonzeroSet S Q).filter (· ≤ w) = (nonzeroSet S Q).filter (· ≤ z) := by
        ext y; simp only [mem_filter]
        exact ⟨fun ⟨hy, hyw⟩ => ⟨hy, hmax y hy hyw⟩, fun ⟨hy, hyz⟩ => ⟨hy, le_trans hyz hzw⟩⟩
      rw [hlmz, hfilt_eq] at hco_eq
      dsimp only [val]
      rw [← hco_eq, Int.toNat_natCast]

end Papers.arxiv_2206_10383
