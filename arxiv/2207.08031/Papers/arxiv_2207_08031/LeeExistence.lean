module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Alderson, Benjamin Morine, "MWS and FWS
   Codes for Coordinate-Wise Weight Functions", arXiv:2207.08031 (v3),
   https://arxiv.org/abs/2207.08031. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08031.Defs
public import Papers.arxiv_2207_08031.GeneralBounds
public import Papers.arxiv_2207_08031.LeeWeight

import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Zify
import TauCeti.InformationTheory.Coding.Elementary.Basic

/-!
# Existence and Length Bounds for Lee MWS and Lee FWS Codes

This module formalizes Subsections 4.2, 4.3, and 4.4 of Alderson–Morine (`arXiv:2207.08031v3`)
under standard Lean axioms, establishing small-parameter Lee weight-spectrum values, the
Lee-weight equality criterion, constructive existence of $[n, k]_q$ $\mathcal{L}$-MWS codes for
all primes $q$ and dimensions $k$, concrete $q = 5, k = 2$ witnesses of lengths $13$ and $11$, the
complete parameter characterization of $\mathcal{L}$-FWS codes, and the classification of codes
that are simultaneously $\mathcal{L}$-MWS and $\mathcal{L}$-FWS.

## Main declarations

* `Papers.arxiv_2207_08031.maxWeightSetCardAtLen_leeWeight_one`,
  `maxWeightSetCardAtLen_leeWeight_one_of_two_lt`, `maxWeightSetCard_leeWeight_two`:
  Subsection 4.2 observations $L_{\mathcal{L}}(n, 1, q) = \lfloor q / 2 \rfloor$ (via the
  repetition code) and $L_{\mathcal{L}}(k, 2) = 2^k - 1$.
* `eq_zero_or_eq_zero_of_leeWeight_sub_eq_add`, `eq_or_neg_of_forall_leeWeight_eq`:
  Lemma `lem: absolute values giving equality` characterizing equal Lee weights of differences and
  sums over odd residue rings $\mathbb{Z}_r$ (stated for odd $r > 2$ in `v3`, proved for all odd
  $q$).
* `maxWeightSetCard_leeWeight`, `maxWeightSetCard_leeWeight_of_two_lt`,
  `minMWSLength_leeWeight_le`, `minMWSLength_leeWeight_two`, `minMWSLength_leeWeight_le_paper`:
  determination of $L_{\mathcal{L}}(k, q)$ for all primes $q$ and dimensions $k$, exact binary
  minimum length $M(\mathcal{L}, k, 2) = 2^k - 1$, repaired odd-prime upper bound on
  $M(\mathcal{L}, k, q)$ via singletons and pair sums $e_i, e_i + e_j$ ($i < j$), and deduction of
  the paper's $2k^2 - 3k + 1$ bound for $k \ge 2$.
* `example_G25_isMWS`, `leeMWS_eleven_two_five`, `minMWSLength_leeWeight_two_five_le`,
  `eight_le_minMWSLength_leeWeight_two_five`, `maxWeightSetCardAtLen_leeWeight_eleven_two_five`:
  the $[13, 2]_5$ example $G_{2,5}$ and the $[11, 2]_5$ $\mathcal{L}$-MWS code establishing
  $8 \le M(\mathcal{L}, 2, 5) \le 11$ and $L_{\mathcal{L}}(11, 2, 5) = 12$.
* `card_le_of_isFWS_leeWeight`, `exists_isFWS_leeWeight_iff`,
  `exists_isFWS_leeWeight_iff_of_two_lt`, `exists_isFWS_leeWeight_two_iff`,
  `maxFWSLength_leeWeight_eq`, `maxFWSLength_leeWeight_eq_div`, `maxFWSLength_leeWeight_two`,
  `exists_isMWS_and_isFWS_leeWeight_iff`:
  Subsection 4.4 length bounds, necessary and sufficient conditions for $\mathcal{L}$-FWS codes,
  and nonexistence of simultaneous $\mathcal{L}$-MWS and $\mathcal{L}$-FWS codes for $q > 2$,
  $k \ge 2$.

## Source correspondence

* `CoordinatewiseRevisedSept23Arxiv.tex` (Subsections 4.2–4.4, lines 577–729):
  Table 4 row 1, $8 \le M(\mathcal{L}, 2, 5) \le 11$ (lines 614–616),
  `lem: absolute values giving equality`, `thm: Lee MWS bound determined`, example $G_{2,5}$,
  `lem: LFWS necessary and sufficient`, and the unlabelled corollary on lines 724–729.
* For the source discrepancies repaired here (specifically the partial-sum generator matrix in
  `thm: Lee MWS bound determined` at $k \ge 3$, $q = 2$, $k = 1$, and $k \le n$), see
  `Papers/arxiv_2207_08031/Errata.lean`.
-/

public section

open Finset Function Matrix Set TauCeti InformationTheory.Coding

namespace Papers.arxiv_2207_08031

/-! ### 1. Small dimensions and binary Lee-MWS codes (Subsection 4.2) -/

section SmallCases

private lemma two_lt_prime_odd {q : ℕ} (hq : q.Prime) (hq2 : 2 < q) : Odd q := by
  rcases hq.eq_two_or_odd with rfl | hodd
  · omega
  · exact Nat.odd_iff.mpr hodd

private lemma neZero_of_prime (q : ℕ) [Fact q.Prime] : NeZero q :=
  ⟨(Fact.out : q.Prime).ne_zero⟩

/-- For any prime `q` and length `n ≥ 1`, `maxWeightSetCardAtLen (ZMod q) ZMod.leeWeight n 1`
equals `1` if `q = 2` and `(q - 1) / 2` if `q` is odd (via `TauCeti.repetitionCode`). -/
theorem maxWeightSetCardAtLen_leeWeight_one {q n : ℕ} [Fact q.Prime] (hn : 1 ≤ n) :
    maxWeightSetCardAtLen (ZMod q) ZMod.leeWeight n 1 = if q = 2 then 1 else (q - 1) / 2 := by
  have hprime : q.Prime := Fact.out
  have : NeZero q := neZero_of_prime q
  have h1q : 1 < q := hprime.one_lt
  have : Fact (1 < q) := ⟨h1q⟩
  let C : LinearCode (ZMod q) (Fin n) := TauCeti.repetitionCode (ZMod q) (Fin n)
  let e0 : Fin n → ZMod q := Function.const (Fin n) 1
  have he0_ne : e0 ≠ 0 := fun h0 ↦
    one_ne_zero (by simpa [e0] using congrFun h0 ⟨0, hn⟩ : (1 : ZMod q) = 0)
  have hC_span : C = Submodule.span (ZMod q) {e0} := by
    ext x; dsimp only [C]
    rw [TauCeti.mem_repetitionCode, Submodule.mem_span_singleton]
    constructor <;> · rintro ⟨a, rfl⟩; exact ⟨a, funext fun _ ↦ by simp [e0]⟩
  have hfull : C.IsFullLength := by
    rw [LinearCode.isFullLength_iff]
    intro _
    refine ⟨e0, ?_, by simp [e0]⟩
    dsimp only [C]; rw [TauCeti.mem_repetitionCode]; exact ⟨1, rfl⟩
  have hdim : Module.finrank (ZMod q) C = 1 := by
    rw [hC_span, finrank_span_singleton he0_ne]
  have hws : weightSet ZMod.leeWeight (C : Set (Fin n → ZMod q)) =
      (fun d ↦ n * d) '' elemWeightSet (ZMod.leeWeight (q := q)) := by
    ext m; dsimp only [C]
    simp only [mem_weightSet, SetLike.mem_coe, TauCeti.mem_repetitionCode, Set.mem_image,
      mem_elemWeightSet]
    constructor
    · rintro ⟨c, ⟨a, rfl⟩, hc0, rfl⟩
      have ha0 : a ≠ 0 := by rintro rfl; exact hc0 rfl
      exact ⟨ZMod.leeWeight a, ⟨a, ha0, rfl⟩, by simp [coordWeight_apply]⟩
    · rintro ⟨d, ⟨a, ha0, rfl⟩, rfl⟩
      exact ⟨Function.const (Fin n) a, ⟨a, rfl⟩,
        fun h0 ↦ ha0 (congrFun h0 ⟨0, hn⟩), by simp [coordWeight_apply]⟩
  have hcard : (weightSet ZMod.leeWeight (C : Set (Fin n → ZMod q))).ncard = q / 2 := by
    have hinj : Function.Injective (fun d : ℕ ↦ n * d) := fun _ _ h ↦
      Nat.eq_of_mul_eq_mul_left hn h
    rw [hws, Set.ncard_image_of_injective _ hinj, elemWeightSet_leeWeight q,
      ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
    omega
  have hub : ∀ D : LinearCode (ZMod q) (Fin n), D.IsFullLength →
      Module.finrank (ZMod q) D = 1 →
      (weightSet ZMod.leeWeight (D : Set (Fin n → ZMod q))).ncard ≤ q / 2 := by
    intro D _ hDdim
    have hle := ncard_weightSet_le_of_finrank ZMod.leeWeight D
    rw [hDdim, ZMod.card, pow_one, Nat.div_self (by omega), one_mul,
      lineMaxWeightCard_leeWeight] at hle
    rcases hprime.eq_two_or_odd with rfl | hodd
    · simpa using hle
    · rw [ite_eq_right_iff.mpr (by omega)] at hle; omega
  have hmax : maxWeightSetCardAtLen (ZMod q) ZMod.leeWeight n 1 = q / 2 := by
    rw [maxWeightSetCardAtLen_def]
    refine le_antisymm
      (csSup_le ⟨q / 2, C, hfull, hdim, hcard⟩ fun _ ⟨D, hf, hd, h⟩ ↦ h ▸ hub D hf hd)
      (le_csSup ⟨q / 2, fun _ ⟨D, hf, hd, h⟩ ↦ h ▸ hub D hf hd⟩ ⟨C, hfull, hdim, hcard⟩)
  rw [hmax]
  rcases hprime.eq_two_or_odd with rfl | hodd
  · simp
  · rw [ite_eq_right_iff.mpr (by omega)]; omega

/-- For an odd prime `q` and `1 ≤ n`, `maxWeightSetCardAtLen (ZMod q) ZMod.leeWeight n 1`
equals `(q - 1) / 2`. -/
theorem maxWeightSetCardAtLen_leeWeight_one_of_two_lt {q n : ℕ} [Fact q.Prime] (hq : 2 < q)
    (hn : 1 ≤ n) :
    maxWeightSetCardAtLen (ZMod q) ZMod.leeWeight n 1 = (q - 1) / 2 := by
  rw [maxWeightSetCardAtLen_leeWeight_one hn, ite_eq_right_iff.mpr (by omega)]

private lemma exists_isMWS_and_isFWS_leeWeight_two (k : ℕ) :
    ∃ C : LinearCode (ZMod 2) (Fin (2 ^ k - 1)),
      C.IsFullLength ∧ Module.finrank (ZMod 2) C = k ∧
      IsMWS ZMod.leeWeight C ∧ IsFWS ZMod.leeWeight (C : Set (Fin (2 ^ k - 1) → ZMod 2)) := by
  have helem : elemWeightSet (ZMod.leeWeight (q := 2)) = Set.Icc 1 1 := by
    simpa using elemWeightSet_leeWeight 2
  have hsum : ∑ i ∈ Finset.range k, (1 + 1) ^ i = 2 ^ k - 1 := by
    rw [← pow_sub_one_div_eq_geomSum (by decide : 1 < 2) k]
    simp
  have hk_le : k ≤ ∑ i ∈ Finset.range k, (1 + 1) ^ i := by
    calc
      k = ∑ _i ∈ Finset.range k, 1 := by simp
      _ ≤ ∑ i ∈ Finset.range k, (1 + 1) ^ i :=
            Finset.sum_le_sum fun i _ ↦ Nat.one_le_pow i 2 (by decide)
  rw [hsum] at hk_le
  obtain ⟨C, hfull, hdim, hfws⟩ :=
    (exists_isFWS_iff (ZMod 2) isCoordWeight_leeWeight (m := 1) (n := 2 ^ k - 1) (k := k)
      helem).mpr ⟨hk_le, by rw [hsum]⟩
  have hcard : (weightSet ZMod.leeWeight (C : Set (Fin (2 ^ k - 1) → ZMod 2))).ncard =
      2 ^ k - 1 := by
    have h := (isFWS_iff_ncard_weightSet_eq isCoordWeight_leeWeight helem
      (C : Set (Fin (2 ^ k - 1) → ZMod 2))).mp hfws
    simpa using h
  have hmws : IsMWS ZMod.leeWeight C := by
    rw [isMWS_leeWeight_two_iff, hdim, hcard]
  exact ⟨C, hfull, hdim, hmws, hfws⟩

/-- For `q = 2` and any dimension `k : ℕ`,
`maxWeightSetCard (ZMod 2) ZMod.leeWeight k = 2 ^ k - 1`. -/
theorem maxWeightSetCard_leeWeight_two (k : ℕ) :
    maxWeightSetCard (ZMod 2) ZMod.leeWeight k = 2 ^ k - 1 := by
  have hub : maxWeightSetCard (ZMod 2) ZMod.leeWeight k ≤ 2 ^ k - 1 := by
    have hle := maxWeightSetCard_le (ZMod 2) ZMod.leeWeight k
    rw [ZMod.card, lineMaxWeightCard_leeWeight] at hle
    simpa using hle
  obtain ⟨C, hfull, hdim, hmws, _⟩ := exists_isMWS_and_isFWS_leeWeight_two k
  have hcard : (weightSet ZMod.leeWeight (C : Set (Fin (2 ^ k - 1) → ZMod 2))).ncard =
      2 ^ k - 1 := by
    have h := (isMWS_leeWeight_two_iff C).mp hmws
    rwa [hdim] at h
  have hlb : 2 ^ k - 1 ≤ maxWeightSetCard (ZMod 2) ZMod.leeWeight k := by
    rw [maxWeightSetCard_def]
    exact le_csSup (bddAbove_weightSetCard (ZMod 2) ZMod.leeWeight k)
      ⟨2 ^ k - 1, C, hfull, hdim, hcard⟩
  exact le_antisymm hub hlb

end SmallCases

/-! ### 2. Lee-weight equality lemma (Subsection 4.3, `lem: absolute values giving equality`) -/

section EqualityLemma

private lemma eq_zero_of_add_self_eq_zero {q : ℕ} (hq : Odd q) {x : ZMod q}
    (hx : x + x = 0) : x = 0 := by
  have : NeZero q := ⟨hq.pos.ne'⟩
  have hval := congrArg ZMod.val hx
  rw [ZMod.val_add, ZMod.val_zero] at hval
  have hlt : x.val < q := x.val_lt
  rcases Nat.lt_or_ge (x.val + x.val) q with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at hval
    exact (ZMod.val_eq_zero x).mp (by omega)
  · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)] at hval
    obtain ⟨m, hm⟩ := hq
    omega

/-- Equal Lee weights of differences and sums over an odd modulus `q`:
`ZMod.leeWeight (u₁ - u₂) = ZMod.leeWeight (u₁ + u₂)` implies `u₁ = 0 ∨ u₂ = 0`. -/
theorem eq_zero_or_eq_zero_of_leeWeight_sub_eq_add {q : ℕ} (hq : Odd q) (u₁ u₂ : ZMod q)
    (h : ZMod.leeWeight (u₁ - u₂) = ZMod.leeWeight (u₁ + u₂)) :
    u₁ = 0 ∨ u₂ = 0 := by
  have : NeZero q := ⟨hq.pos.ne'⟩
  rcases (leeWeight_eq_iff (u₁ - u₂) (u₁ + u₂)).mp h with heq | heq
  · right
    have hsub := congrArg (u₁ - ·) heq
    rw [sub_sub_cancel, sub_add_cancel_left] at hsub
    exact eq_zero_of_add_self_eq_zero hq (add_eq_zero_iff_eq_neg.mpr hsub)
  · left
    have hadd := congrArg (· + u₂) heq
    rw [sub_add_cancel, show -(u₁ + u₂) + u₂ = -u₁ by ring] at hadd
    exact eq_zero_of_add_self_eq_zero hq (add_eq_zero_iff_eq_neg.mpr hadd)

/-- Sign equivalence from coordinatewise and pairwise-sum Lee weights over an odd modulus `q`:
if `ZMod.leeWeight (u i) = ZMod.leeWeight (v i)` for all `i` and
`ZMod.leeWeight (u i + u j) = ZMod.leeWeight (v i + v j)` for all `i, j`, then
`u = v ∨ u = -v`. -/
theorem eq_or_neg_of_forall_leeWeight_eq {q : ℕ} (hq : Odd q) {ι : Type*} (u v : ι → ZMod q)
    (h1 : ∀ i : ι, ZMod.leeWeight (u i) = ZMod.leeWeight (v i))
    (h2 : ∀ i j : ι, ZMod.leeWeight (u i + u j) = ZMod.leeWeight (v i + v j)) :
    u = v ∨ u = -v := by
  have : NeZero q := ⟨hq.pos.ne'⟩
  by_cases huv : ∀ i : ι, u i = v i
  · exact Or.inl (funext huv)
  · push Not at huv
    obtain ⟨i0, hi0⟩ := huv
    have hi0_neg : u i0 = -v i0 :=
      ((leeWeight_eq_iff (u i0) (v i0)).mp (h1 i0)).resolve_left hi0
    have hvi0 : v i0 = -u i0 := by rw [hi0_neg, neg_neg]
    have hui0_ne : u i0 ≠ 0 := fun hu0 ↦ by
      apply hi0; rw [hu0]; rw [hu0, neg_zero] at hvi0; exact hvi0.symm
    right
    ext j
    rcases (leeWeight_eq_iff (u j) (v j)).mp (h1 j) with huj | huj
    · have hsub_eq : ZMod.leeWeight (u i0 - u j) = ZMod.leeWeight (u i0 + u j) := by
        rw [← ZMod.leeWeight_neg (u i0 - u j), neg_sub, sub_eq_neg_add, ← hvi0, h2 i0 j, huj]
      have huj0 : u j = 0 :=
        (eq_zero_or_eq_zero_of_leeWeight_sub_eq_add hq (u i0) (u j) hsub_eq).resolve_left hui0_ne
      have hvj0 : v j = 0 := huj.symm.trans huj0
      simp [huj0, hvj0]
    · exact huj

end EqualityLemma

/-! ### 3. General existence of Lee-MWS codes (Subsection 4.3, `thm: Lee MWS bound determined`) -/

section ExistenceMWS

private lemma base_pow_sum_inj {r α : ℕ} {a b : ℕ → ℕ}
    (ha : ∀ t < r, a t < α) (hb : ∀ t < r, b t < α)
    (hsum : ∑ t ∈ Finset.range r, α ^ t * a t = ∑ t ∈ Finset.range r, α ^ t * b t) :
    ∀ t < r, a t = b t := by
  induction r generalizing a b with
  | zero => intro _ ht; exact (Nat.not_lt_zero _ ht).elim
  | succ r ih =>
    have hα : 0 < α := lt_of_le_of_lt (Nat.zero_le _) (ha 0 (Nat.succ_pos r))
    have hsplit : ∀ f : ℕ → ℕ,
        ∑ t ∈ Finset.range (r + 1), α ^ t * f t =
          α * (∑ t ∈ Finset.range r, α ^ t * f (t + 1)) + f 0 := fun f ↦ by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, one_mul, Nat.add_right_cancel_iff, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [pow_succ']; ring
    rw [hsplit a, hsplit b] at hsum
    have ha0 : a 0 < α := ha 0 (Nat.succ_pos r)
    have hb0 : b 0 < α := hb 0 (Nat.succ_pos r)
    have hmod : a 0 = b 0 := by
      have hm := congrArg (· % α) hsum
      simp only [Nat.mul_add_mod] at hm
      rwa [Nat.mod_eq_of_lt ha0, Nat.mod_eq_of_lt hb0] at hm
    have hrest : ∑ t ∈ Finset.range r, α ^ t * a (t + 1) =
        ∑ t ∈ Finset.range r, α ^ t * b (t + 1) :=
      Nat.eq_of_mul_eq_mul_left hα (by omega)
    have hih := ih (a := fun t ↦ a (t + 1)) (b := fun t ↦ b (t + 1))
      (fun t ht ↦ ha (t + 1) (Nat.succ_lt_succ ht))
      (fun t ht ↦ hb (t + 1) (Nat.succ_lt_succ ht)) hrest
    intro t ht
    cases t with
    | zero => exact hmod
    | succ t => exact hih t (Nat.lt_of_succ_lt_succ ht)

private abbrev LeePairIdx (k : ℕ) :=
  Fin k ⊕ {p : Fin k × Fin k // p.1 < p.2}

private def upperTriEquiv (k : ℕ) :
    {p : Fin k × Fin k // p.1 < p.2} ≃ (j : Fin k) × Fin j.1 where
  toFun p := ⟨p.1.2, ⟨p.1.1.1, p.2⟩⟩
  invFun s := ⟨(⟨s.2.1, lt_trans s.2.2 s.1.isLt⟩, s.1), s.2.2⟩
  left_inv p := by rcases p with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩; rfl
  right_inv s := by rcases s with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl

private lemma two_mul_sum_range_id (k : ℕ) :
    2 * ∑ j ∈ Finset.range k, j = k * (k - 1) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.succ_sub_one]
    cases n with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; ring

private lemma card_leePairIdx (k : ℕ) :
    Fintype.card (LeePairIdx k) = k * (k + 1) / 2 := by
  have htri : Fintype.card {p : Fin k × Fin k // p.1 < p.2} = ∑ j ∈ Finset.range k, j := by
    rw [Fintype.card_congr (upperTriEquiv k), Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Fin.sum_univ_eq_sum_range (fun j ↦ j) k
  rw [Fintype.card_sum, Fintype.card_fin, htri]
  have hmul : 2 * (k + ∑ j ∈ Finset.range k, j) = k * (k + 1) := by
    rw [mul_add, two_mul_sum_range_id]
    cases k with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; ring
  rw [← hmul, Nat.mul_div_right _ (by decide)]

private noncomputable def leeMWSCols (q k : ℕ) :
    Fin (Fintype.card (LeePairIdx k)) → Fin k → ZMod q :=
  let e := (Fintype.equivFin (LeePairIdx k)).symm
  fun idx t ↦ match e idx with
    | Sum.inl i => if t = i then 1 else 0
    | Sum.inr p => (if t = p.1.1 then 1 else 0) + (if t = p.1.2 then 1 else 0)

private lemma dotProduct_leeMWSCols_inl {q k : ℕ} (u : Fin k → ZMod q) (i : Fin k) :
    dotProduct u (leeMWSCols q k ((Fintype.equivFin (LeePairIdx k)) (Sum.inl i))) = u i := by
  simp [dotProduct, leeMWSCols]

private lemma dotProduct_leeMWSCols_inr {q k : ℕ} (u : Fin k → ZMod q)
    (p : {p : Fin k × Fin k // p.1 < p.2}) :
    dotProduct u (leeMWSCols q k ((Fintype.equivFin (LeePairIdx k)) (Sum.inr p))) =
      u p.1.1 + u p.1.2 := by
  simp only [dotProduct, leeMWSCols, Equiv.symm_apply_apply, mul_add]
  rw [Finset.sum_add_distrib]
  simp

private lemma exists_isMWS_leeWeight_of_two_lt {q k : ℕ} [Fact q.Prime] (hq : 2 < q) :
    ∃ C : LinearCode (ZMod q)
        (Fin ((((q + 1) / 2) ^ (k * (k + 1) / 2) - 1) / ((q + 1) / 2 - 1))),
      C.IsFullLength ∧ Module.finrank (ZMod q) C = k ∧ IsMWS ZMod.leeWeight C := by
  classical
  have hprime : q.Prime := Fact.out
  have : NeZero q := neZero_of_prime q
  have : Fact (1 < q) := ⟨hprime.one_lt⟩
  have hodd : Odd q := two_lt_prime_odd hprime hq
  let α := (q + 1) / 2
  have hα : 1 < α := by dsimp only [α]; omega
  let r := Fintype.card (LeePairIdx k)
  have hr : r = k * (k + 1) / 2 := card_leePairIdx k
  let mult : Fin r → ℕ := fun idx ↦ α ^ idx.1
  let cols : Fin r → Fin k → ZMod q := leeMWSCols q k
  have hmult_ne : ∀ idx : Fin r, mult idx ≠ 0 := fun _ ↦
    Nat.ne_of_gt (Nat.pow_pos (by omega : 0 < α))
  have hcols_ne : ∀ idx : Fin r, mult idx ≠ 0 → cols idx ≠ 0 := by
    intro idx _ h0; dsimp only [cols, leeMWSCols] at h0
    rcases hcase : (Fintype.equivFin (LeePairIdx k)).symm idx with i | p
    · have hi := congrFun h0 i; simp [hcase] at hi
    · have hp := congrFun h0 p.1.1; simp [hcase, ne_of_lt p.2] at hp
  have hinj : ∀ u : Fin k → ZMod q,
      (∀ idx : Fin r, mult idx ≠ 0 → dotProduct u (cols idx) = 0) → u = 0 := by
    intro u hu; ext i
    simpa [cols, dotProduct_leeMWSCols_inl] using
      hu ((Fintype.equivFin (LeePairIdx k)) (Sum.inl i)) (hmult_ne _)
  let C0 := repeatColCode cols mult
  have hlen : ∑ idx : Fin r, mult idx = (α ^ (k * (k + 1) / 2) - 1) / (α - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun t ↦ α ^ t) r,
      ← pow_sub_one_div_eq_geomSum hα r, hr]
  let C := TauCeti.reindex C0 (finCongr hlen.symm)
  have hfull : C.IsFullLength := by
    rw [LinearCode.isFullLength_reindex_iff]; exact isFullLength_repeatColCode hcols_ne
  have hdim : Module.finrank (ZMod q) C = k := by
    rw [TauCeti.finrank_reindex]; exact finrank_repeatColCode_of_inj hinj
  let S : Finset (Fin k → ZMod q) := Finset.univ.erase 0
  let f : (Fin k → ZMod q) → ℕ :=
    fun u ↦ ∑ idx : Fin r, mult idx * ZMod.leeWeight (dotProduct u (cols idx))
  have hws_eq : weightSet ZMod.leeWeight
      (C : Set (Fin ((α ^ (k * (k + 1) / 2) - 1) / (α - 1)) → ZMod q)) =
      (S.image f : Set ℕ) := by
    rw [weightSet_reindex, weightSet_repeatColCode_eq_of_inj ZMod.leeWeight hinj]
    ext d
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image,
      Finset.mem_erase, Finset.mem_univ, and_true, S, f]
  have hf_neg : ∀ u : Fin k → ZMod q, f (-u) = f u := fun u ↦ by
    simp only [f, neg_dotProduct, ZMod.leeWeight_neg]
  have hneg_ne : ∀ u ∈ S, -u ≠ u := fun u huS heq ↦
    (Finset.mem_erase.mp huS).1 <| funext fun i ↦
      eq_zero_of_add_self_eq_zero hodd (add_eq_zero_iff_eq_neg.mpr (congrFun heq i).symm)
  have hf_inj_sign : ∀ u w : Fin k → ZMod q, f u = f w → u = w ∨ u = -w := by
    intro u w hfuw
    let a_of : (Fin k → ZMod q) → ℕ → ℕ := fun x t ↦
      if h : t < r then ZMod.leeWeight (dotProduct x (cols ⟨t, h⟩)) else 0
    have ha_lt : ∀ x : Fin k → ZMod q, ∀ t < r, a_of x t < α := fun x t ht ↦ by
      have hle := ZMod.leeWeight_le_maxElemLeeWeight (dotProduct x (cols ⟨t, ht⟩))
      rw [ZMod.maxElemLeeWeight_def] at hle
      obtain ⟨m, hm⟩ := hodd; dsimp only [a_of, α]; split_ifs; omega
    have hsum : ∑ t ∈ Finset.range r, α ^ t * a_of u t =
        ∑ t ∈ Finset.range r, α ^ t * a_of w t := by
      have hconv : ∀ x : Fin k → ZMod q,
          f x = ∑ t ∈ Finset.range r, α ^ t * a_of x t := fun x ↦ by
        rw [← Fin.sum_univ_eq_sum_range (fun t : ℕ ↦ α ^ t * a_of x t) r]
        exact Finset.sum_congr rfl fun idx _ ↦ by simp [a_of, mult, idx.isLt]
      rw [← hconv u, ← hconv w]; exact hfuw
    have hcoeff := base_pow_sum_inj (ha_lt u) (ha_lt w) hsum
    have hidx : ∀ idx : Fin r,
        ZMod.leeWeight (dotProduct u (cols idx)) = ZMod.leeWeight (dotProduct w (cols idx)) :=
      fun idx ↦ by simpa [a_of, idx.isLt] using hcoeff idx.1 idx.isLt
    refine eq_or_neg_of_forall_leeWeight_eq hodd u w ?_ ?_
    · intro i
      simpa [cols, dotProduct_leeMWSCols_inl] using
        hidx ((Fintype.equivFin (LeePairIdx k)) (Sum.inl i))
    · intro i j
      rcases lt_trichotomy i j with hij | rfl | hji
      · simpa [cols, dotProduct_leeMWSCols_inr] using
          hidx ((Fintype.equivFin (LeePairIdx k)) (Sum.inr ⟨(i, j), hij⟩))
      · have hi := hidx ((Fintype.equivFin (LeePairIdx k)) (Sum.inl i))
        simp only [cols, dotProduct_leeMWSCols_inl] at hi
        rcases (leeWeight_eq_iff (u i) (w i)).mp hi with h | h
        · rw [h]
        · rw [h, ← neg_add, ZMod.leeWeight_neg]
      · rw [add_comm (u i) (u j), add_comm (w i) (w j)]
        simpa [cols, dotProduct_leeMWSCols_inr] using
          hidx ((Fintype.equivFin (LeePairIdx k)) (Sum.inr ⟨(j, i), hji⟩))
  have hfib_card : ∀ d ∈ S.image f, (S.filter (fun w ↦ f w = d)).card = 2 := by
    intro d hd; obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hd
    have hu0 : u ≠ 0 := (Finset.mem_erase.mp huS).1
    have hnuS : -u ∈ S := Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hu0, Finset.mem_univ _⟩
    have hfilt : S.filter (fun w ↦ f w = f u) = {u, -u} := by
      ext w; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hfw⟩
        rcases hf_inj_sign u w hfw.symm with h | h
        · exact Or.inl h.symm
        · exact Or.inr (by rw [h, neg_neg])
      · rintro (rfl | rfl) <;> [exact ⟨huS, rfl⟩; exact ⟨hnuS, hf_neg u⟩]
    rw [hfilt, Finset.card_pair (hneg_ne u huS).symm]
  have hScard : S.card = q ^ k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, ZMod.card]
  have htwo_mul : 2 * (S.image f).card = q ^ k - 1 := by
    rw [← hScard, Finset.card_eq_sum_card_fiberwise (f := f) (s := S) (t := S.image f)
      (fun x hx ↦ Finset.mem_image_of_mem f hx)]
    symm
    calc ∑ _d ∈ S.image f, (S.filter (fun w ↦ f w = _d)).card
        = ∑ _d ∈ S.image f, 2 := Finset.sum_congr rfl hfib_card
      _ = 2 * (S.image f).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard : (weightSet ZMod.leeWeight
      (C : Set (Fin ((α ^ (k * (k + 1) / 2) - 1) / (α - 1)) → ZMod q))).ncard =
      (q ^ k - 1) / 2 := by
    rw [hws_eq, Set.ncard_coe_finset, ← htwo_mul, Nat.mul_div_right _ (by decide)]
  exact ⟨C, hfull, hdim, by rw [isMWS_leeWeight_iff hq C, hdim, hcard]⟩

/-- Extremal Lee weight-set cardinality `L_L(k, q)`: for every prime `q` and dimension `k : ℕ`,
`maxWeightSetCard (ZMod q) ZMod.leeWeight k` equals `2 ^ k - 1` if `q = 2` and `(q ^ k - 1) / 2` if
`q` is odd. -/
theorem maxWeightSetCard_leeWeight {q : ℕ} [Fact q.Prime] (k : ℕ) :
    maxWeightSetCard (ZMod q) ZMod.leeWeight k =
      if q = 2 then 2 ^ k - 1 else (q ^ k - 1) / 2 := by
  have hprime : q.Prime := Fact.out
  rcases hprime.eq_two_or_odd with rfl | _
  · simpa using maxWeightSetCard_leeWeight_two k
  · have hq : 2 < q := by have := hprime.two_le; omega
    rw [ite_eq_right_iff.mpr (by omega)]
    obtain ⟨C, hfull, hdim, hmws⟩ := exists_isMWS_leeWeight_of_two_lt (k := k) hq
    have hcard : (weightSet ZMod.leeWeight
        (C : Set (Fin ((((q + 1) / 2) ^ (k * (k + 1) / 2) - 1) / ((q + 1) / 2 - 1)) →
          ZMod q))).ncard = (q ^ k - 1) / 2 := by
      have h := (isMWS_leeWeight_iff hq C).mp hmws; rwa [hdim] at h
    have hlb : (q ^ k - 1) / 2 ≤ maxWeightSetCard (ZMod q) ZMod.leeWeight k := by
      rw [maxWeightSetCard_def]
      exact le_csSup (bddAbove_weightSetCard (ZMod q) ZMod.leeWeight k)
        ⟨_, C, hfull, hdim, hcard⟩
    have hub : maxWeightSetCard (ZMod q) ZMod.leeWeight k ≤ (q ^ k - 1) / 2 := by
      have hle := maxWeightSetCard_le (ZMod q) ZMod.leeWeight k
      have h1 := isMWS_iff.mp hmws
      have h2 := (isMWS_leeWeight_iff hq C).mp hmws
      rw [ZMod.card, hdim] at h1; rw [hdim] at h2; rw [ZMod.card, ← h1, h2] at hle; exact hle
    exact le_antisymm hub hlb

/-- For an odd prime `q` and any `k : ℕ`,
`maxWeightSetCard (ZMod q) ZMod.leeWeight k = (q ^ k - 1) / 2`. -/
theorem maxWeightSetCard_leeWeight_of_two_lt {q : ℕ} [Fact q.Prime] (hq : 2 < q) (k : ℕ) :
    maxWeightSetCard (ZMod q) ZMod.leeWeight k = (q ^ k - 1) / 2 := by
  rw [maxWeightSetCard_leeWeight, ite_eq_right_iff.mpr (by omega)]

/-- Repaired upper bound on minimum Lee-MWS code length: for an odd prime `q` and `1 ≤ k`,
`minMWSLength (ZMod q) ZMod.leeWeight k` is at most
`(((q + 1) / 2) ^ (k * (k + 1) / 2) - 1) / ((q + 1) / 2 - 1)`. -/
theorem minMWSLength_leeWeight_le {q k : ℕ} [Fact q.Prime] (hq : 2 < q) (hk : 1 ≤ k) :
    minMWSLength (ZMod q) ZMod.leeWeight k ≤
      (((q + 1) / 2) ^ (k * (k + 1) / 2) - 1) / ((q + 1) / 2 - 1) := by
  cases k with
  | zero => exact absurd hk (by decide)
  | succ k' =>
    obtain ⟨C, hfull, hdim, hmws⟩ := exists_isMWS_leeWeight_of_two_lt (k := k' + 1) hq
    exact minMWSLength_le hfull hdim hmws

/-- For `q = 2` and any `k : ℕ`, `minMWSLength (ZMod 2) ZMod.leeWeight k = 2 ^ k - 1`. -/
theorem minMWSLength_leeWeight_two (k : ℕ) :
    minMWSLength (ZMod 2) ZMod.leeWeight k = 2 ^ k - 1 := by
  obtain ⟨C, hfull, hdim, hmws, _⟩ := exists_isMWS_and_isFWS_leeWeight_two k
  have hle : minMWSLength (ZMod 2) ZMod.leeWeight k ≤ 2 ^ k - 1 :=
    minMWSLength_le hfull hdim hmws
  have hge : 2 ^ k - 1 ≤ minMWSLength (ZMod 2) ZMod.leeWeight k :=
    le_minMWSLength ⟨2 ^ k - 1, C, hfull, hdim, hmws⟩ fun _ _ _ hDdim hDmws ↦
      le_length_of_isMWS_leeWeight_two hDdim hDmws
  exact le_antisymm hle hge

/-- Quadratic-exponent upper bound on minimum Lee-MWS code length for `2 ≤ k`: for an odd prime
`q` and `2 ≤ k`, `minMWSLength (ZMod q) ZMod.leeWeight k` is at most
`(((q + 1) / 2) ^ (2 * k ^ 2 - 3 * k + 1) - 1) / ((q + 1) / 2 - 1)`. -/
theorem minMWSLength_leeWeight_le_paper {q k : ℕ} [Fact q.Prime] (hq : 2 < q) (hk : 2 ≤ k) :
    minMWSLength (ZMod q) ZMod.leeWeight k ≤
      (((q + 1) / 2) ^ (2 * k ^ 2 - 3 * k + 1) - 1) / ((q + 1) / 2 - 1) := by
  have hsub : 3 * k ≤ 2 * k ^ 2 := by nlinarith
  have hle_mul : k * (k + 1) ≤ 2 * (2 * k ^ 2 - 3 * k + 1) := by zify [hsub]; nlinarith
  have hexp : k * (k + 1) / 2 ≤ 2 * k ^ 2 - 3 * k + 1 := by
    set A := k * (k + 1); set B := 2 * k ^ 2 - 3 * k + 1; omega
  have hpow : ((q + 1) / 2) ^ (k * (k + 1) / 2) ≤ ((q + 1) / 2) ^ (2 * k ^ 2 - 3 * k + 1) :=
    Nat.pow_le_pow_right (by omega) hexp
  exact (minMWSLength_leeWeight_le hq (by omega)).trans
    (Nat.div_le_div_right (Nat.sub_le_sub_right hpow 1))

/-- Section 2 Table 3 lower bound: for an odd prime `q` and any `k : ℕ`,
`((q ^ k - 1) / (q - 1) : ℤ) + ⌈(2 * ((k : ℚ) - 1)) / ((q : ℚ) - 1)⌉ ≤
minMWSLength (ZMod q) ZMod.leeWeight k`. -/
theorem le_minMWSLength_leeWeight {q k : ℕ} [Fact q.Prime] (hq : 2 < q) :
    (((q ^ k - 1) / (q - 1) : ℕ) : ℤ) + ⌈(2 * ((k : ℚ) - 1)) / ((q : ℚ) - 1)⌉ ≤
      (minMWSLength (ZMod q) ZMod.leeWeight k : ℤ) := by
  obtain ⟨C, hfull, hdim, hmws⟩ := exists_isMWS_leeWeight_of_two_lt (q := q) (k := k) hq
  set L : ℤ := (((q ^ k - 1) / (q - 1) : ℕ) : ℤ) + ⌈(2 * ((k : ℚ) - 1)) / ((q : ℚ) - 1)⌉
  rcases le_or_gt L 0 with hL | hL
  · exact hL.trans (Int.natCast_nonneg _)
  · have hnat : L.toNat ≤ minMWSLength (ZMod q) ZMod.leeWeight k :=
      le_minMWSLength ⟨_, C, hfull, hdim, hmws⟩ fun n D _ hDdim hDmws ↦ by
        have h := le_length_of_isMWS_leeWeight hq hDdim hDmws
        omega
    omega

end ExistenceMWS

/-! ### 4. Concrete `q = 5, k = 2` Lee-MWS witnesses (`G_{2,5}` and `[11, 2]_5`) -/

section ExamplesQ5K2

local instance instFactPrimeFiveLeeExistence : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private def fin2ZMod5Equiv : (Fin 2 → ZMod 5) ≃ ZMod 5 × ZMod 5 where
  toFun u := (u 0, u 1)
  invFun p := ![p.1, p.2]
  left_inv u := funext fun i ↦ by fin_cases i <;> rfl
  right_inv _ := rfl

private lemma repeatCol_weightSet_eq_image_pair {r : ℕ} (cols : Fin r → Fin 2 → ZMod 5)
    (mult : Fin r → ℕ)
    (hinj : ∀ u : Fin 2 → ZMod 5, (∀ j : Fin r, mult j ≠ 0 → dotProduct u (cols j) = 0) →
      u = 0)
    (g : ZMod 5 × ZMod 5 → ℕ)
    (hfg : ∀ u : Fin 2 → ZMod 5,
      (∑ j : Fin r, mult j * ZMod.leeWeight (dotProduct u (cols j))) = g (fin2ZMod5Equiv u)) :
    weightSet ZMod.leeWeight
      (repeatColCode cols mult : Set (Fin (∑ j : Fin r, mult j) → ZMod 5)) =
      (((Finset.univ.erase ((0 : ZMod 5), (0 : ZMod 5))).image g : Finset ℕ) : Set ℕ) := by
  rw [weightSet_repeatColCode_eq_of_inj ZMod.leeWeight hinj]
  ext d
  simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image,
    Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨fin2ZMod5Equiv u, fun he ↦ hu (fin2ZMod5Equiv.injective
      (he.trans (by ext <;> rfl))), (hfg u).symm⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨fin2ZMod5Equiv.symm p, fun he ↦ hp (by
      rw [← fin2ZMod5Equiv.apply_symm_apply p, he]; ext <;> rfl), ?_⟩
    rw [hfg, fin2ZMod5Equiv.apply_symm_apply]

private lemma example_G25_image_vals :
    (Finset.univ.erase ((0 : ZMod 5), (0 : ZMod 5))).image
        (fun p : ZMod 5 × ZMod 5 ↦
          1 * ZMod.leeWeight p.1 + 3 * ZMod.leeWeight p.2 + 9 * ZMod.leeWeight (p.1 + p.2)) =
      ({4, 8, 10, 12, 14, 16, 17, 20, 22, 23, 24, 25} : Finset ℕ) := by
  decide

private lemma eleven_two_five_image_vals :
    (Finset.univ.erase ((0 : ZMod 5), (0 : ZMod 5))).image
        (fun p : ZMod 5 × ZMod 5 ↦
          1 * ZMod.leeWeight (p.1 + 2 * p.2) + 6 * ZMod.leeWeight (p.1 + 3 * p.2) +
            4 * ZMod.leeWeight (p.1 + 4 * p.2)) =
      ({5, 8, 10, 11, 12, 13, 14, 15, 16, 18, 21, 22} : Finset ℕ) := by
  decide

/-- Constructive `[13, 2]_5` `L`-MWS witness `G_{2,5}`: the generator matrix
`[e_0 | e_1^3 | (e_0 + e_1)^9]` generates a full-length `[13, 2]_5` `L`-MWS code. -/
theorem example_G25_isMWS :
    let cols : Fin 3 → Fin 2 → ZMod 5 := ![![1, 0], ![0, 1], ![1, 1]]
    let mult : Fin 3 → ℕ := ![1, 3, 9]
    let C := repeatColCode cols mult
    ∑ j : Fin 3, mult j = 13 ∧
      C.IsFullLength ∧ Module.finrank (ZMod 5) C = 2 ∧ IsMWS ZMod.leeWeight C := by
  intro cols mult C
  have hlen : ∑ j : Fin 3, mult j = 13 := by decide
  have hfull : C.IsFullLength :=
    isFullLength_repeatColCode (F := ZMod 5) fun j _ ↦ by fin_cases j <;> decide
  have hinj : ∀ u : Fin 2 → ZMod 5,
      (∀ j : Fin 3, mult j ≠ 0 → dotProduct u (cols j) = 0) → u = 0 := by
    intro u hu
    ext i
    fin_cases i
    · simpa [cols, dotProduct, Fin.sum_univ_two] using hu 0 (by decide)
    · simpa [cols, dotProduct, Fin.sum_univ_two] using hu 1 (by decide)
  have hdim : Module.finrank (ZMod 5) C = 2 := finrank_repeatColCode_of_inj hinj
  let g : ZMod 5 × ZMod 5 → ℕ := fun p ↦
    1 * ZMod.leeWeight p.1 + 3 * ZMod.leeWeight p.2 + 9 * ZMod.leeWeight (p.1 + p.2)
  have hfg : ∀ u : Fin 2 → ZMod 5,
      (∑ j : Fin 3, mult j * ZMod.leeWeight (dotProduct u (cols j))) = g (fin2ZMod5Equiv u) :=
    fun u ↦ by
      have he : fin2ZMod5Equiv u = (u 0, u 1) := rfl
      rw [he]
      simp [g, Fin.sum_univ_three, mult, cols, dotProduct, Fin.sum_univ_two]
  have hcard : (weightSet ZMod.leeWeight
      (C : Set (Fin (∑ j : Fin 3, mult j) → ZMod 5))).ncard = 12 := by
    rw [repeatCol_weightSet_eq_image_pair cols mult hinj g hfg,
      show (Finset.univ.erase ((0 : ZMod 5), (0 : ZMod 5))).image g =
        ({4, 8, 10, 12, 14, 16, 17, 20, 22, 23, 24, 25} : Finset ℕ) from
        example_G25_image_vals,
      Set.ncard_coe_finset]
    decide
  have hmws : IsMWS ZMod.leeWeight C := by
    rw [isMWS_leeWeight_iff (by decide : 2 < 5) C, hdim, hcard]
    decide
  exact ⟨hlen, hfull, hdim, hmws⟩

/-- Explicit `[11, 2]_5` `L`-MWS witness generated by `e_0 + 2e_1`, `(e_0 + 3e_1)^6`, and
`(e_0 + 4e_1)^4`, with nonzero Lee-weight spectrum
`{5, 8, 10, 11, 12, 13, 14, 15, 16, 18, 21, 22}`. -/
theorem leeMWS_eleven_two_five :
    let cols : Fin 3 → Fin 2 → ZMod 5 := ![![1, 2], ![1, 3], ![1, 4]]
    let mult : Fin 3 → ℕ := ![1, 6, 4]
    let C := repeatColCode cols mult
    ∑ j : Fin 3, mult j = 11 ∧
      C.IsFullLength ∧ Module.finrank (ZMod 5) C = 2 ∧ IsMWS ZMod.leeWeight C ∧
      (weightSet ZMod.leeWeight
        (C : Set (Fin (∑ j : Fin 3, mult j) → ZMod 5))).ncard = 12 := by
  intro cols mult C
  have hlen : ∑ j : Fin 3, mult j = 11 := by decide
  have hfull : C.IsFullLength :=
    isFullLength_repeatColCode (F := ZMod 5) fun j _ ↦ by fin_cases j <;> decide
  have hinj : ∀ u : Fin 2 → ZMod 5,
      (∀ j : Fin 3, mult j ≠ 0 → dotProduct u (cols j) = 0) → u = 0 := by
    intro u hu
    have h0 : u 0 + 2 * u 1 = 0 := by
      simpa [cols, dotProduct, Fin.sum_univ_two, mul_comm] using hu 0 (by decide)
    have h1 : u 0 + 3 * u 1 = 0 := by
      simpa [cols, dotProduct, Fin.sum_univ_two, mul_comm] using hu 1 (by decide)
    have hu1 : u 1 = 0 := by
      have hsub := congrArg₂ (· - ·) h1 h0
      ring_nf at hsub
      exact hsub
    have hu0 : u 0 = 0 := by simpa [hu1] using h0
    ext i
    fin_cases i <;> assumption
  have hdim : Module.finrank (ZMod 5) C = 2 := finrank_repeatColCode_of_inj hinj
  let g : ZMod 5 × ZMod 5 → ℕ := fun p ↦
    1 * ZMod.leeWeight (p.1 + 2 * p.2) + 6 * ZMod.leeWeight (p.1 + 3 * p.2) +
      4 * ZMod.leeWeight (p.1 + 4 * p.2)
  have hfg : ∀ u : Fin 2 → ZMod 5,
      (∑ j : Fin 3, mult j * ZMod.leeWeight (dotProduct u (cols j))) = g (fin2ZMod5Equiv u) :=
    fun u ↦ by
      have he : fin2ZMod5Equiv u = (u 0, u 1) := rfl
      rw [he]
      simp [g, Fin.sum_univ_three, mult, cols, dotProduct, Fin.sum_univ_two, mul_comm (u 1)]
  have hcard : (weightSet ZMod.leeWeight
      (C : Set (Fin (∑ j : Fin 3, mult j) → ZMod 5))).ncard = 12 := by
    rw [repeatCol_weightSet_eq_image_pair cols mult hinj g hfg,
      show (Finset.univ.erase ((0 : ZMod 5), (0 : ZMod 5))).image g =
        ({5, 8, 10, 11, 12, 13, 14, 15, 16, 18, 21, 22} : Finset ℕ) from
        eleven_two_five_image_vals,
      Set.ncard_coe_finset]
    decide
  have hmws : IsMWS ZMod.leeWeight C := by
    rw [isMWS_leeWeight_iff (by decide : 2 < 5) C, hdim, hcard]
    decide
  exact ⟨hlen, hfull, hdim, hmws, hcard⟩

private lemma exists_leeMWS_eleven_two_five :
    ∃ C : LinearCode (ZMod 5) (Fin 11),
      C.IsFullLength ∧ Module.finrank (ZMod 5) C = 2 ∧ IsMWS ZMod.leeWeight C ∧
        (weightSet ZMod.leeWeight (C : Set (Fin 11 → ZMod 5))).ncard = 12 := by
  obtain ⟨hlen, hfull, hdim, hmws, hcard⟩ := leeMWS_eleven_two_five
  let cols : Fin 3 → Fin 2 → ZMod 5 := ![![1, 2], ![1, 3], ![1, 4]]
  let mult : Fin 3 → ℕ := ![1, 6, 4]
  let C : LinearCode (ZMod 5) (Fin 11) :=
    TauCeti.reindex (repeatColCode cols mult) (finCongr hlen.symm)
  refine ⟨C, (LinearCode.isFullLength_reindex_iff (finCongr hlen.symm)).mpr hfull,
    by rw [TauCeti.finrank_reindex]; exact hdim,
    (isMWS_reindex_iff _ _).mpr hmws,
    by simpa [C, weightSet_reindex] using hcard⟩

/-- Upper bound `M(L, 2, 5) ≤ 11` from the `[11, 2]_5` `L`-MWS code `leeMWS_eleven_two_five`. -/
theorem minMWSLength_leeWeight_two_five_le :
    minMWSLength (ZMod 5) ZMod.leeWeight 2 ≤ 11 := by
  obtain ⟨C, hfull, hdim, hmws, _⟩ := exists_leeMWS_eleven_two_five
  exact minMWSLength_le hfull hdim hmws

private lemma sum_leeWeight_coord_fullLength_fin_seven {C : LinearCode (ZMod 5) (Fin 7)}
    [Fintype C] (hfull : C.IsFullLength) (hdim : Module.finrank (ZMod 5) C = 2) (j : Fin 7) :
    (∑ x : C, ZMod.leeWeight (x.1 j)) = 30 := by
  classical
  obtain ⟨c0, hc0C, hc0j⟩ := LinearCode.isFullLength_iff.mp hfull j
  let v0 : C := (c0 j)⁻¹ • ⟨c0, hc0C⟩
  have hv0j : v0.1 j = 1 := by
    change (c0 j)⁻¹ * c0 j = 1
    exact inv_mul_cancel₀ hc0j
  let ev : C →ₗ[ZMod 5] ZMod 5 :=
    { toFun := fun x ↦ x.1 j
      map_add' := fun x y ↦ rfl
      map_smul' := fun a x ↦ rfl }
  have hev_v0 : ev v0 = 1 := hv0j
  have hker_card : Fintype.card (LinearMap.ker ev) = 5 := by
    have hrng : LinearMap.range ev = ⊤ := by
      rw [eq_top_iff]
      intro a _
      exact ⟨a • v0, by simp [ev.map_smul, hev_v0]⟩
    have hrank := ev.finrank_range_add_finrank_ker
    rw [hrng, finrank_top, Module.finrank_self, hdim] at hrank
    have hker_dim : Module.finrank (ZMod 5) (LinearMap.ker ev) = 1 := by omega
    have h := Module.card_eq_pow_finrank (K := ZMod 5) (V := LinearMap.ker ev)
    rw [hker_dim, ZMod.card, pow_one] at h
    exact h
  let g : ZMod 5 × LinearMap.ker ev → C := fun p ↦ p.1 • v0 + p.2.1
  have hg_bij : Function.Bijective g := by
    constructor
    · rintro ⟨a1, k1⟩ ⟨a2, k2⟩ h
      have heva := congrArg ev h
      simp only [g, map_add, map_smul, hev_v0, LinearMap.mem_ker.mp k1.2,
        LinearMap.mem_ker.mp k2.2, smul_eq_mul, mul_one, add_zero] at heva
      subst heva
      have hk : k1.1 = k2.1 := add_left_cancel h
      exact Prod.ext rfl (Subtype.ext hk)
    · intro x
      refine ⟨(ev x, ⟨x - ev x • v0, ?_⟩), ?_⟩
      · rw [LinearMap.mem_ker, map_sub, map_smul, hev_v0, smul_eq_mul, mul_one, sub_self]
      · simp [g]
  rw [← Fintype.sum_bijective g hg_bij (fun p ↦ ZMod.leeWeight p.1)
    (fun x : C ↦ ZMod.leeWeight (x.1 j)) fun p ↦ by
      have hk0 : p.2.1.1 j = 0 := LinearMap.mem_ker.mp p.2.2
      change ZMod.leeWeight p.1 = ZMod.leeWeight (p.1 * v0.1 j + p.2.1.1 j)
      rw [hv0j, mul_one, hk0, add_zero]]
  rw [Fintype.sum_prod_type]
  have hsum5 : (∑ a : ZMod 5, ZMod.leeWeight a) = 6 := by decide
  have hker5 : Fintype.card (LinearMap.ker ev) = 5 :=
    (Fintype.card_congr (Equiv.refl _)).trans hker_card
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Finset.mul_sum]
  rw [hker5, hsum5]; decide

private lemma not_isMWS_leeWeight_fin_seven_two_five {C : LinearCode (ZMod 5) (Fin 7)}
    (hfull : C.IsFullLength) (hdim : Module.finrank (ZMod 5) C = 2)
    (hmws : IsMWS ZMod.leeWeight C) : False := by
  classical
  have htot : (∑ x : C, leeNorm x.1) = 210 := by
    have hrew : ∀ x : C, leeNorm x.1 = ∑ j : Fin 7, ZMod.leeWeight (x.1 j) := fun x ↦ by
      rw [← coordWeight_leeWeight, coordWeight_apply]
    simp_rw [hrew]
    rw [Finset.sum_comm]
    calc
      ∑ j : Fin 7, ∑ x : C, ZMod.leeWeight (x.1 j)
        = ∑ _j : Fin 7, 30 :=
            Finset.sum_congr rfl fun j _ ↦ sum_leeWeight_coord_fullLength_fin_seven hfull hdim j
      _ = 210 := by decide
  let S : Finset C := Finset.univ.erase 0
  let f : C → ℕ := fun x ↦ leeNorm x.1
  have htot_nz : (∑ x ∈ S, f x) = 210 := by
    have h0 : (0 : C) ∈ (Finset.univ : Finset C) := Finset.mem_univ 0
    have hs := Finset.add_sum_erase (Finset.univ : Finset C) f h0
    have hz : f 0 = 0 := by simp [f, leeNorm_zero]
    rw [hz, zero_add] at hs
    change (∑ x : C, f x) = 210 at htot
    exact hs.trans htot
  let W : Finset ℕ := S.image f
  have hW_eq : (W : Set ℕ) = weightSet ZMod.leeWeight (C : Set (Fin 7 → ZMod 5)) := by
    ext d
    dsimp only [W, S, f]
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_erase, Finset.mem_univ,
      and_true, mem_weightSet, SetLike.mem_coe]
    constructor
    · rintro ⟨x, hx0, rfl⟩
      exact ⟨x.1, x.2, fun h ↦ hx0 (Subtype.ext h), coordWeight_leeWeight x.1⟩
    · rintro ⟨c, hcC, hc0, rfl⟩
      exact ⟨⟨c, hcC⟩, fun h ↦ hc0 (congrArg Subtype.val h), (coordWeight_leeWeight c).symm⟩
  have hW_card : W.card = 12 := by
    have hm := (isMWS_leeWeight_iff (by decide : 2 < 5) C).mp hmws
    rw [hdim] at hm
    rw [← Set.ncard_coe_finset, hW_eq]
    simpa using hm
  have hfib : ∀ d ∈ W, (S.filter fun x ↦ f x = d).card ≤ 2 := by
    intro d hd
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hd
    have hsub : S.filter (fun y ↦ f y = f x) ⊆ {x, -x} := by
      intro y hy
      obtain ⟨-, hfy⟩ := Finset.mem_filter.mp hy
      have heq := (leeNorm_eq_iff_eq_or_neg_of_isMWS (by decide : 2 < 5) hmws y.2 x.2).mp hfy
      rcases heq with h | h
      · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext h))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Subtype.ext h)))
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hsum_le : ∑ x ∈ S, f x ≤ 2 * ∑ d ∈ W, d := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (s := S) (t := W)
      (fun x hx ↦ Finset.mem_image_of_mem f hx) f]
    calc
      ∑ d ∈ W, ∑ x ∈ S with f x = d, f x
        = ∑ d ∈ W, ∑ _x ∈ S.filter (fun x ↦ f x = d), d :=
            Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun x hx ↦
              (Finset.mem_filter.mp hx).2
      _ = ∑ d ∈ W, (S.filter fun x ↦ f x = d).card * d := by
            simp [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ d ∈ W, 2 * d :=
            Finset.sum_le_sum fun d hd ↦ Nat.mul_le_mul_right d (hfib d hd)
      _ = 2 * ∑ d ∈ W, d := by rw [← Finset.mul_sum]
  have hW_sub : W ⊆ Finset.Icc 2 14 := by
    intro d hd
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hd
    have hx0 : x.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hxS).1 (Subtype.ext h)
    have hlow : 2 ≤ leeNorm x.1 := by
      have hs := finrank_le_ncard_support_of_isMWS_leeWeight (by decide : 2 < 5) hmws x.2 hx0
      rw [hdim] at hs
      have hcard_le : (Function.support x.1).ncard ≤ leeNorm x.1 := by
        rw [← hammingNorm_eq_ncard_support, hammingNorm, ← coordWeight_leeWeight, coordWeight_apply,
          Finset.card_filter]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split_ifs with h
        · exact isCoordWeight_leeWeight.one_le h
        · exact Nat.zero_le _
      exact hs.trans hcard_le
    have hhigh : leeNorm x.1 ≤ 14 := by
      have hle := coordWeight_le_card_mul (w := (ZMod.leeWeight : ZMod 5 → ℕ))
        isCoordWeight_leeWeight.map_zero x.1
      rw [coordWeight_leeWeight, Fintype.card_fin, maxElemWeight_leeWeight] at hle
      exact hle.trans (by decide)
    exact Finset.mem_Icc.mpr ⟨hlow, hhigh⟩
  have hdiff_ne : (Finset.Icc 2 14 \ W).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hW_sub, Nat.card_Icc, hW_card]
    decide
  obtain ⟨d0, hd0⟩ := hdiff_ne
  obtain ⟨hd0_icc, hd0_not⟩ := Finset.mem_sdiff.mp hd0
  have hW_erase : W ⊆ (Finset.Icc 2 14).erase d0 :=
    Finset.subset_erase.mpr ⟨hW_sub, hd0_not⟩
  have hsum_W : ∑ d ∈ W, d ≤ 102 := by
    have h1 := Finset.sum_le_sum_of_subset (f := fun d : ℕ ↦ d) hW_erase
    have h2 := Finset.add_sum_erase (Finset.Icc 2 14) (fun d : ℕ ↦ d) hd0_icc
    have htot14 : ∑ d ∈ Finset.Icc 2 14, d = 104 := by decide
    have hd0_ge : 2 ≤ d0 := (Finset.mem_Icc.mp hd0_icc).1
    omega
  omega

/-- Sharp lower bound `8 ≤ M(L, 2, 5)` for dimension-2 quinary Lee-MWS codes: any `[n, 2]_5`
`L`-MWS code satisfies `7 ≤ n`, and `n = 7` is impossible because total Lee weight `210` exceeds
`2 * (104 - 2) = 204`. -/
theorem eight_le_minMWSLength_leeWeight_two_five :
    8 ≤ minMWSLength (ZMod 5) ZMod.leeWeight 2 := by
  obtain ⟨C, hfull, hdim, hmws, _⟩ := exists_leeMWS_eleven_two_five
  refine le_minMWSLength ⟨11, C, hfull, hdim, hmws⟩ ?_
  intro n D hDfull hDdim hDmws
  have h7 : 7 ≤ n := by
    have h := le_length_of_isMWS_leeWeight_nat (by decide : 2 < 5) (by decide : 1 ≤ 2) hDdim hDmws
    simpa using h
  by_contra hlt
  have hn7 : n = 7 := by omega
  subst hn7
  exact not_isMWS_leeWeight_fin_seven_two_five hDfull hDdim hDmws

/-- Exact fixed-length optimum: `maxWeightSetCardAtLen (ZMod 5) ZMod.leeWeight 11 2 = 12`. -/
theorem maxWeightSetCardAtLen_leeWeight_eleven_two_five :
    maxWeightSetCardAtLen (ZMod 5) ZMod.leeWeight 11 2 = 12 := by
  have hub : maxWeightSetCardAtLen (ZMod 5) ZMod.leeWeight 11 2 ≤ 12 := by
    have h1 := maxWeightSetCardAtLen_le_maxWeightSetCard (ZMod 5) ZMod.leeWeight 11 2
    rw [maxWeightSetCard_leeWeight_of_two_lt (by decide : 2 < 5)] at h1
    simpa using h1
  obtain ⟨C, hfull, hdim, _, hcard⟩ := exists_leeMWS_eleven_two_five
  have hbdd : BddAbove {d : ℕ | ∃ D : LinearCode (ZMod 5) (Fin 11),
      D.IsFullLength ∧ Module.finrank (ZMod 5) D = 2 ∧
        (weightSet ZMod.leeWeight (D : Set (Fin 11 → ZMod 5))).ncard = d} := by
    refine ⟨12, ?_⟩
    rintro d ⟨D, hf, hd, rfl⟩
    exact (le_csSup (bddAbove_weightSetCard (ZMod 5) ZMod.leeWeight 2)
      ⟨11, D, hf, hd, rfl⟩).trans (by
        rw [← maxWeightSetCard_def, maxWeightSetCard_leeWeight_of_two_lt (by decide : 2 < 5)]
        decide)
  have hlb : 12 ≤ maxWeightSetCardAtLen (ZMod 5) ZMod.leeWeight 11 2 := by
    rw [maxWeightSetCardAtLen_def]
    exact le_csSup hbdd ⟨C, hfull, hdim, hcard⟩
  exact le_antisymm hub hlb

end ExamplesQ5K2

/-! ### 5. Lee FWS codes and nonexistence of simultaneous MWS/FWS codes (Subsection 4.4) -/

section LeeFWS

/-- Initial length upper bound: for an odd prime `q`, any `L`-FWS linear code
`C : LinearCode (ZMod q) (Fin n)` satisfies `n ≤ (q ^ k - 1) / (q - 1)`. -/
theorem card_le_of_isFWS_leeWeight {q n : ℕ} [Fact q.Prime] (hq : 2 < q)
    {C : LinearCode (ZMod q) (Fin n)} (hfws : IsFWS ZMod.leeWeight (C : Set (Fin n → ZMod q))) :
    n ≤ (q ^ Module.finrank (ZMod q) C - 1) / (q - 1) := by
  have hprime : q.Prime := Fact.out
  have : NeZero q := neZero_of_prime q
  have hodd : Odd q := two_lt_prime_odd hprime hq
  have helem : elemWeightSet (ZMod.leeWeight (q := q)) = Set.Icc 1 (q / 2) :=
    elemWeightSet_leeWeight q
  have hfull : C.IsFullLength := isFullLength_of_isFWS isCoordWeight_leeWeight helem hfws
  have hmul := mul_le_maxWeightSetCard_of_isFWS isCoordWeight_leeWeight helem hfull rfl hfws
  rw [maxWeightSetCard_leeWeight_of_two_lt hq] at hmul
  have h2_mul : n * (q - 1) ≤ q ^ Module.finrank (ZMod q) C - 1 := by
    obtain ⟨m, hm⟩ := hodd
    have hq_div : q - 1 = 2 * (q / 2) := by omega
    calc
      n * (q - 1) = n * (2 * (q / 2)) := by rw [hq_div]
      _ = 2 * (n * (q / 2)) := by ring
      _ ≤ 2 * ((q ^ Module.finrank (ZMod q) C - 1) / 2) := Nat.mul_le_mul_left 2 hmul
      _ ≤ q ^ Module.finrank (ZMod q) C - 1 := Nat.mul_div_le _ 2
  exact (Nat.le_div_iff_mul_le (by omega : 0 < q - 1)).mpr h2_mul

/-- Existence characterization for Lee-FWS codes (general prime form): for any prime `q`, a
full-length `[n, k]_q` `L`-FWS linear code exists iff
`k ≤ n ∧ n ≤ ∑ i ∈ Finset.range k, (q / 2 + 1) ^ i`. -/
theorem exists_isFWS_leeWeight_iff {q n k : ℕ} [Fact q.Prime] :
    (∃ C : LinearCode (ZMod q) (Fin n),
      C.IsFullLength ∧ Module.finrank (ZMod q) C = k ∧
        IsFWS ZMod.leeWeight (C : Set (Fin n → ZMod q))) ↔
      k ≤ n ∧ n ≤ ∑ i ∈ Finset.range k, (q / 2 + 1) ^ i := by
  have : NeZero q := neZero_of_prime q
  exact exists_isFWS_iff (ZMod q) isCoordWeight_leeWeight (elemWeightSet_leeWeight q)

/-- Existence characterization for Lee-FWS codes (odd-prime closed form): for an odd prime `q`, a
full-length `[n, k]_q` `L`-FWS linear code exists iff
`k ≤ n ∧ n ≤ (((q + 1) / 2) ^ k - 1) / ((q + 1) / 2 - 1)`. -/
theorem exists_isFWS_leeWeight_iff_of_two_lt {q n k : ℕ} [Fact q.Prime] (hq : 2 < q) :
    (∃ C : LinearCode (ZMod q) (Fin n),
      C.IsFullLength ∧ Module.finrank (ZMod q) C = k ∧
        IsFWS ZMod.leeWeight (C : Set (Fin n → ZMod q))) ↔
      k ≤ n ∧ n ≤ (((q + 1) / 2) ^ k - 1) / ((q + 1) / 2 - 1) := by
  have hprime : q.Prime := Fact.out
  have hodd : Odd q := two_lt_prime_odd hprime hq
  have hdiv1 : q / 2 + 1 = (q + 1) / 2 := by obtain ⟨m, rfl⟩ := hodd; omega
  have hsum : ∑ i ∈ Finset.range k, (q / 2 + 1) ^ i =
      (((q + 1) / 2) ^ k - 1) / ((q + 1) / 2 - 1) := by
    rw [hdiv1, pow_sub_one_div_eq_geomSum (by omega : 1 < (q + 1) / 2) k]
  rw [exists_isFWS_leeWeight_iff, hsum]

/-- Binary `L`-FWS existence characterization: a full-length `[n, k]_2` `L`-FWS linear code
exists iff `k ≤ n ∧ n ≤ 2 ^ k - 1`. -/
theorem exists_isFWS_leeWeight_two_iff {n k : ℕ} :
    (∃ C : LinearCode (ZMod 2) (Fin n),
      C.IsFullLength ∧ Module.finrank (ZMod 2) C = k ∧
        IsFWS ZMod.leeWeight (C : Set (Fin n → ZMod 2))) ↔
      k ≤ n ∧ n ≤ 2 ^ k - 1 := by
  have hsum : ∑ i ∈ Finset.range k, (2 / 2 + 1) ^ i = 2 ^ k - 1 := by
    rw [show 2 / 2 + 1 = 2 by decide, ← pow_sub_one_div_eq_geomSum (by decide : 1 < 2) k]
    simp
  rw [exists_isFWS_leeWeight_iff, hsum]

/-- Geometric-sum formula for `N(L, k, q)`: for any prime `q` and `k : ℕ`,
`maxFWSLength (ZMod q) ZMod.leeWeight k = ∑ i ∈ Finset.range k, (q / 2 + 1) ^ i`. -/
theorem maxFWSLength_leeWeight_eq {q : ℕ} [Fact q.Prime] (k : ℕ) :
    maxFWSLength (ZMod q) ZMod.leeWeight k = ∑ i ∈ Finset.range k, (q / 2 + 1) ^ i := by
  have : NeZero q := neZero_of_prime q
  exact maxFWSLength_eq (ZMod q) isCoordWeight_leeWeight (elemWeightSet_leeWeight q) k

/-- Odd-prime closed form for `N(L, k, q)`: for an odd prime `q` and `k : ℕ`,
`maxFWSLength (ZMod q) ZMod.leeWeight k = (((q + 1) / 2) ^ k - 1) / ((q + 1) / 2 - 1)`. -/
theorem maxFWSLength_leeWeight_eq_div {q : ℕ} [Fact q.Prime] (hq : 2 < q) (k : ℕ) :
    maxFWSLength (ZMod q) ZMod.leeWeight k =
      (((q + 1) / 2) ^ k - 1) / ((q + 1) / 2 - 1) := by
  have hprime : q.Prime := Fact.out
  have : NeZero q := neZero_of_prime q
  have hodd : Odd q := two_lt_prime_odd hprime hq
  have h := maxFWSLength_eq_div (ZMod q) isCoordWeight_leeWeight (elemWeightSet_leeWeight q) k
  have hdiv1 : q / 2 + 1 = (q + 1) / 2 := by obtain ⟨m, rfl⟩ := hodd; omega
  have hdiv2 : (q + 1) / 2 - 1 = q / 2 := by omega
  rwa [hdiv1, ← hdiv2] at h

/-- Binary maximum Lee-FWS code length: `maxFWSLength (ZMod 2) ZMod.leeWeight k = 2 ^ k - 1`. -/
theorem maxFWSLength_leeWeight_two (k : ℕ) :
    maxFWSLength (ZMod 2) ZMod.leeWeight k = 2 ^ k - 1 := by
  have h := maxFWSLength_eq_div (ZMod 2) isCoordWeight_leeWeight (elemWeightSet_leeWeight 2) k
  simpa using h

/-- Simultaneous `L`-MWS and `L`-FWS existence criterion: for a prime `q` and dimension `k ≥ 2`,
there exists a full-length `[n, k]_q` linear code that is both `L`-MWS and `L`-FWS if and only if
`q = 2`. -/
theorem exists_isMWS_and_isFWS_leeWeight_iff {q k : ℕ} [Fact q.Prime] (hk : 2 ≤ k) :
    (∃ (n : ℕ) (C : LinearCode (ZMod q) (Fin n)),
      C.IsFullLength ∧ Module.finrank (ZMod q) C = k ∧
        IsMWS ZMod.leeWeight C ∧ IsFWS ZMod.leeWeight (C : Set (Fin n → ZMod q))) ↔
      q = 2 := by
  have hprime : q.Prime := Fact.out
  have : NeZero q := neZero_of_prime q
  constructor
  · rintro ⟨n, C, -, hdim, hmws, hfws⟩
    have h := eq_of_isFWS_of_isMWS isCoordWeight_leeWeight (elemWeightSet_leeWeight q)
      hdim hk hfws hmws
    rw [ZMod.card] at h
    have hq2 := hprime.two_le
    omega
  · rintro rfl
    obtain ⟨C, hfull, hdim, hmws, hfws⟩ := exists_isMWS_and_isFWS_leeWeight_two k
    exact ⟨2 ^ k - 1, C, hfull, hdim, hmws, hfws⟩

end LeeFWS

end Papers.arxiv_2207_08031

end
