module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ikenmeyer, Igor Pak, Greta
   Panova, "Positivity of the Symmetric Group Characters Is as Hard as the Polynomial Time
   Hierarchy", arXiv:2207.05423, https://arxiv.org/abs/2207.05423, DOI:
   https://doi.org/10.1093/imrn/rnad273. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_05423.CharEncoding
public import Papers.arxiv_2207_05423.MatchingGadgets
public import PaperLib.Computability.CountingComplexity.CountingProblems
public import PaperLib.Computability.Complexity.Partition
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import PaperLib.Computability.Complexity.KarpReduction.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import all Papers.arxiv_2207_05423.CharEncoding

/-!
# Polynomial-Time Binary Arithmetic, Exact Division, and Join Multiplicity Factor

Implements the polynomial-time binary arithmetic required for the strong `GapP`-hardness Turing
reduction (`thm:strongGapPhard`) of Ikenmeyer, Pak, and Panova (`arXiv:2207.05423`):

* `signedTruncDiv`: truncating signed integer division `z / d` by a natural divisor `d`, together
  with `signedTruncDiv_def` and `signedTruncDiv_mul_left`.
* `computableInPolyTime_signedTruncDiv_binary`: polynomial-time binary long division of an
  `encodeIntBinary`-encoded integer by an `encodeBinaryNat`-encoded natural number.
* `computableInPolyTime_deltaFactor_binary`: polynomial-time binary computation of
  `deltaFactor (joinHypergraph E₁.edges E₂.edges)` from a pair `(E₁, E₂)` of `ThreeDMHypergraph`s.

All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* Section 4.4 and Section 5 (`thm:strongGapPhard`, `main.tex`): polynomial-time binary computation
  of the multiplicity factor $\delta$ of $\mathrm{join}(E_1, E_2)$ and exact integer division by
  $\delta$.
-/

public section

namespace Papers.arxiv_2207_05423

open Computability

/-! ### Section 1: Signed Truncating Integer Division -/
section SignedTruncDiv

/-- Signed truncating division of `z : ℤ` by `d : ℕ`, returning `0` when `d = 0` and
`sign(z) * (|z| / d)` otherwise. -/
def signedTruncDiv (z : ℤ) (d : ℕ) : ℤ :=
  if d = 0 then 0
  else if 0 ≤ z then ((z.natAbs / d : ℕ) : ℤ)
  else -((z.natAbs / d : ℕ) : ℤ)

/-- Unfolding lemma for `signedTruncDiv`. -/
theorem signedTruncDiv_def (z : ℤ) (d : ℕ) :
    signedTruncDiv z d =
      if d = 0 then 0
      else if 0 ≤ z then ((z.natAbs / d : ℕ) : ℤ)
      else -((z.natAbs / d : ℕ) : ℤ) := by
  rfl

/-- Exact cancellation of a positive natural factor on the left under `signedTruncDiv`. -/
theorem signedTruncDiv_mul_left {d : ℕ} (hd : 0 < d) (g : ℤ) :
    signedTruncDiv ((d : ℤ) * g) d = g := by
  have hd0 : d ≠ 0 := Nat.ne_of_gt hd
  have habs : ((d : ℤ) * g).natAbs / d = g.natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_div_cancel_left _ hd]
  rw [signedTruncDiv_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hd0), habs]
  by_cases hg : 0 ≤ g
  · have hdg : 0 ≤ (d : ℤ) * g := mul_nonneg (Nat.cast_nonneg d) hg
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdg h), Int.natAbs_of_nonneg hg]
  · have hdg : ¬ (0 : ℤ) ≤ (d : ℤ) * g :=
      not_le.mpr (mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hd) (Int.lt_of_not_ge hg))
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdg)]; omega

end SignedTruncDiv

/-! ### Section 2: Polynomial-Time Combinator Shorthands -/
section PolyTimeComb

private abbrev BoolListEnc : List Bool → List Bool := id
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (ea : α → List αΓ) (eb : β → List βΓ) (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pmax {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ max (f x) (g x)) :=
  (ComputableInPolyTime.ite (ple hf hg) hg hf).of_eq fun x ↦ by
    by_cases h : f x ≤ g x
    · simp [h]
    · simp [h, max_eq_left (Nat.le_of_not_le h)]
private lemma pxor {f g : α → Bool} (hf : ComputableInPolyTime ea encodeBool f)
    (hg : ComputableInPolyTime ea encodeBool g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ xor (f x) (g x)) :=
  (hf.prodMk hg).comp (computableInPolyTime_iff.mpr ⟨Turing.binaryBoolComputableInPolyTime xor⟩)
private lemma pgetD {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea BoolListEnc f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma pappend {f g : α → List Bool} (hf : ComputableInPolyTime ea BoolListEnc f)
    (hg : ComputableInPolyTime ea BoolListEnc g) :
    ComputableInPolyTime ea BoolListEnc (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma pcons {b : α → Bool} {f : α → List Bool}
    (hb : ComputableInPolyTime ea encodeBool b) (hf : ComputableInPolyTime ea BoolListEnc f) :
    ComputableInPolyTime ea BoolListEnc (fun x ↦ b x :: f x) :=
  (hb.prodMk hf).comp computableInPolyTime_list_cons
private lemma pslice [Finite αΓ] {w : α → List Bool} {start len : α → ℕ}
    (hw : ComputableInPolyTime ea BoolListEnc w) (hstart : ComputableInPolyTime ea unaryUnit start)
    (hlen : ComputableInPolyTime ea unaryUnit len) :
    ComputableInPolyTime ea BoolListEnc (fun x ↦ ((w x).drop (start x)).take (len x)) := by
  have hrem := psub (hw.comp (computableInPolyTime_length BoolListEnc)) hstart
  have hmin : ComputableInPolyTime ea unaryUnit (fun x ↦ min (len x) ((w x).length - start x)) :=
    (ComputableInPolyTime.ite (ple hlen hrem) hlen hrem).of_eq fun x ↦ by
      by_cases h : len x ≤ (w x).length - start x
      · simp [h]
      · simp [h, min_eq_right (Nat.le_of_not_le h)]
  refine (hmin.build_bool_list
    (pgetD (pfst.comp hw) (padd (pfst.comp hstart) psnd))).of_eq fun x ↦ ?_
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.length_map, List.length_range, lt_min_iff] at hi
  simp [List.getElem_take, List.getElem_drop, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show start x + i < (w x).length by omega)]
private lemma ptake [Finite αΓ] {w : α → List Bool} {len : α → ℕ}
    (hw : ComputableInPolyTime ea BoolListEnc w) (hlen : ComputableInPolyTime ea unaryUnit len) :
    ComputableInPolyTime ea BoolListEnc (fun x ↦ (w x).take (len x)) :=
  (pslice hw (pconst ea unaryUnit 0) hlen).of_eq fun _ ↦ rfl
private lemma pdrop [Finite αΓ] {w : α → List Bool} {start : α → ℕ}
    (hw : ComputableInPolyTime ea BoolListEnc w)
    (hstart : ComputableInPolyTime ea unaryUnit start) :
    ComputableInPolyTime ea BoolListEnc (fun x ↦ (w x).drop (start x)) :=
  (pslice hw hstart (hw.comp (computableInPolyTime_length BoolListEnc))).of_eq fun _ ↦
    List.take_of_length_le (by simp)

end PolyTimeComb

/-! ### Section 3: Binary Bit Evaluation, Normalization, Comparison, Add, Sub, and Small Mul -/
section BinaryArithmetic

private def evalBits : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * evalBits bs

private lemma evalBits_append (a b : List Bool) :
    evalBits (a ++ b) = evalBits a + 2 ^ a.length * evalBits b := by
  induction a with
  | nil => simp [evalBits]
  | cons x xs ih => simp only [List.cons_append, evalBits, List.length_cons, pow_succ', ih]; ring

private lemma evalBits_lt_two_pow (bs : List Bool) : evalBits bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [evalBits]
  | cons b bs ih => simp only [evalBits, List.length_cons, pow_succ']; cases b <;> simp <;> omega

private lemma encodeBinaryNat_eq_cons_local (n : ℕ) (hn : n ≠ 0) :
    encodeBinaryNat n = decide (n % 2 = 1) :: encodeBinaryNat (n / 2) := by
  rw [encodeBinaryNat_def, encodeBinaryNat_def]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega, show (2 * k) % 2 = 0 by omega, Nat.bit0_bits k (by omega)]
    rfl
  · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega, Nat.bit1_bits k]
    rfl

private lemma evalBits_encodeBinaryNat (n : ℕ) : evalBits (encodeBinaryNat n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp [encodeBinaryNat_zero, evalBits]
    · rw [encodeBinaryNat_eq_cons_local n hn, evalBits,
        ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))]
      by_cases h : n % 2 = 1 <;> simp [h] <;> omega

private lemma length_encodeBinaryNat_le_of_lt_two_pow {n k : ℕ} (h : n < 2 ^ k) :
    (encodeBinaryNat n).length ≤ k := by
  induction k generalizing n with
  | zero =>
    have hn : n = 0 := by simp at h; omega
    subst hn; simp [encodeBinaryNat_zero]
  | succ k ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp [encodeBinaryNat_zero]
    · rw [encodeBinaryNat_eq_cons_local n hn, List.length_cons]
      have := ih (show n / 2 < 2 ^ k by rw [pow_succ'] at h; omega); omega

private lemma encodeBinaryNat_evalBits_of_last_ne_false :
    ∀ bs : List Bool, bs.getLast? ≠ some false → encodeBinaryNat (evalBits bs) = bs
  | [], _ => by simp [evalBits, encodeBinaryNat_zero]
  | b :: [], hlast => by
    cases b with
    | false => exact absurd rfl hlast
    | true =>
      simp [evalBits, encodeBinaryNat_eq_cons_local 1 (by decide), encodeBinaryNat_zero]
  | b :: c :: rest, hlast => by
    have ih := encodeBinaryNat_evalBits_of_last_ne_false (c :: rest) (by simpa using hlast)
    have hne : evalBits (c :: rest) ≠ 0 := fun h0 ↦ by
      rw [h0, encodeBinaryNat_zero] at ih; simp at ih
    have hpos : evalBits (b :: c :: rest) ≠ 0 := by rw [evalBits]; omega
    rw [encodeBinaryNat_eq_cons_local _ hpos, evalBits]
    have hmod : decide (((if b then 1 else 0) + 2 * evalBits (c :: rest)) % 2 = 1) = b := by
      cases b <;> simp
    have hdiv : ((if b then 1 else 0) + 2 * evalBits (c :: rest)) / 2 = evalBits (c :: rest) := by
      cases b <;> simp; omega
    rw [hmod, hdiv, ih]

private lemma filter_antitone_length (n : ℕ) (f : ℕ → Bool)
    (hanti : ∀ i j, i ≤ j → j < n → f j = true → f i = true) :
    ((List.range n).filter f).length ≤ n ∧
      ∀ i < n, f i = true ↔ i < ((List.range n).filter f).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hc_le, hc_iff⟩ := ih fun i j hij hjn ↦ hanti i j hij (by omega)
    rw [List.range_succ, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
    cases hfn : f n with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil, add_zero]
      refine ⟨by omega, fun i hi ↦ ?_⟩
      by_cases hin : i < n
      · exact hc_iff i hin
      · have hieq : i = n := by omega
        subst hieq; simp [hfn, Nat.not_lt.mpr hc_le]
    | true =>
      have hall : ∀ i ∈ List.range n, f i = true := fun i hi ↦
        hanti i n (by have := List.mem_range.mp hi; omega) (by omega) hfn
      rw [List.filter_eq_self.mpr hall, List.length_range]
      simp only [↓reduceIte, List.length_singleton]
      refine ⟨le_rfl, fun i hi ↦ ?_⟩
      by_cases hin : i < n
      · simp [hall i (List.mem_range.mpr hin), hi]
      · have hieq : i = n := by omega
        subst hieq; simp [hfn]

private def hasTrueFrom (bs : List Bool) (i : ℕ) : Bool :=
  (List.range (bs.length - i)).any fun j ↦ bs.getD (i + j) false

private def lastTrueLen (bs : List Bool) : ℕ :=
  ((List.range bs.length).filter (hasTrueFrom bs)).length

private def stripBits (bs : List Bool) : List Bool :=
  bs.take (lastTrueLen bs)

private lemma hasTrueFrom_iff (bs : List Bool) (i : ℕ) :
    hasTrueFrom bs i = true ↔ ∃ k, i ≤ k ∧ k < bs.length ∧ bs.getD k false = true := by
  simp only [hasTrueFrom, List.any_eq_true, List.mem_range]
  exact ⟨fun ⟨j, hj, hg⟩ ↦ ⟨i + j, by omega, by omega, hg⟩,
    fun ⟨k, hik, hkl, hg⟩ ↦ ⟨k - i, by omega, by rwa [show i + (k - i) = k by omega]⟩⟩

private lemma evalBits_eq_zero_of_all_false :
    ∀ cs : List Bool, (∀ k < cs.length, cs.getD k false = false) → evalBits cs = 0
  | [], _ => rfl
  | b :: cs, h => by
    have hb : b = false := by simpa using h 0 (by simp)
    rw [evalBits, hb, evalBits_eq_zero_of_all_false cs
      fun k hk ↦ by simpa using h (k + 1) (by simp; omega)]
    rfl

private lemma stripBits_eq_encodeBinaryNat (bs : List Bool) :
    stripBits bs = encodeBinaryNat (evalBits bs) := by
  have hanti : ∀ i j, i ≤ j → j < bs.length → hasTrueFrom bs j = true →
      hasTrueFrom bs i = true := fun i j hij _ hj ↦ by
    rcases (hasTrueFrom_iff bs j).mp hj with ⟨k, hjk, hkl, hg⟩
    exact (hasTrueFrom_iff bs i).mpr ⟨k, le_trans hij hjk, hkl, hg⟩
  obtain ⟨hc_le, hc_iff⟩ := filter_antitone_length bs.length (hasTrueFrom bs) hanti
  have hc_le' : lastTrueLen bs ≤ bs.length := hc_le
  have hc_iff' : ∀ i < bs.length, hasTrueFrom bs i = true ↔ i < lastTrueLen bs := hc_iff
  have hdrop0 : evalBits (bs.drop (lastTrueLen bs)) = 0 := by
    refine evalBits_eq_zero_of_all_false _ fun k hk ↦ ?_
    have hck : lastTrueLen bs + k < bs.length := by simp at hk; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
    by_contra hne
    have ht : bs.getD (lastTrueLen bs + k) false = true := by
      cases hval : bs.getD (lastTrueLen bs + k) false
      · exact absurd hval hne
      · rfl
    have hlt := (hc_iff' (lastTrueLen bs + k) hck).mp
      ((hasTrueFrom_iff bs _).mpr ⟨lastTrueLen bs + k, le_rfl, hck, ht⟩)
    omega
  have heval : evalBits (bs.take (lastTrueLen bs)) = evalBits bs := by
    conv_rhs => rw [← List.take_append_drop (lastTrueLen bs) bs, evalBits_append, hdrop0]
    simp
  have hlast : (bs.take (lastTrueLen bs)).getLast? ≠ some false := by
    cases hc : lastTrueLen bs with
    | zero => simp
    | succ m =>
      have hm_lt : m < bs.length := by omega
      have hm_ht : hasTrueFrom bs m = true := (hc_iff' m hm_lt).mpr (by omega)
      rcases (hasTrueFrom_iff bs m).mp hm_ht with ⟨k, hmk, hkl, hget⟩
      have hkm : k = m := by
        by_contra hne
        have hlt := (hc_iff' k hkl).mp ((hasTrueFrom_iff bs k).mpr ⟨k, le_rfl, hkl, hget⟩)
        omega
      rw [hkm] at hget
      have hlen : (bs.take (m + 1)).length = m + 1 := List.length_take_of_le (by omega)
      have hne_nil : bs.take (m + 1) ≠ [] := fun h ↦ by simp [h] at hlen
      rw [List.getLast?_eq_some_getLast hne_nil]
      have hgl : (bs.take (m + 1)).getLast hne_nil = true := by
        rw [List.getLast_eq_getElem]
        simp only [hlen, Nat.add_sub_cancel, List.getElem_take]
        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_lt, Option.getD_some] at hget
      rw [hgl]; decide
  rw [stripBits, ← heval]
  exact (encodeBinaryNat_evalBits_of_last_ne_false _ hlast).symm

private lemma pstripBits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f : α → List Bool}
    (hf : ComputableInPolyTime ea BoolListEnc f) :
    ComputableInPolyTime ea BoolListEnc (fun x ↦ stripBits (f x)) := by
  have hlen := hf.comp (computableInPolyTime_length BoolListEnc)
  have hht : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun p : α × ℕ ↦ hasTrueFrom (f p.1) p.2) :=
    (psub (pfst.comp hlen) psnd).exists_lt
      (pgetD ((pfst.comp pfst).comp hf) (padd (pfst.comp psnd) psnd))
  exact ptake hf (hlen.count_lt hht)

private lemma evalBits_take_succ (bs : List Bool) (n : ℕ) :
    evalBits (bs.take (n + 1)) =
      evalBits (bs.take n) + 2 ^ n * (if bs.getD n false then 1 else 0) := by
  by_cases hn : n < bs.length
  · rw [List.take_add_one, List.getElem?_eq_getElem hn, Option.toList_some, evalBits_append,
      List.length_take_of_le (le_of_lt hn), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hn, Option.getD_some]
    simp [evalBits]
  · have hge : bs.length ≤ n := Nat.le_of_not_lt hn
    rw [List.take_of_length_le (by omega), List.take_of_length_le hge,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; simp

private def binLtAux (a b : List Bool) (L : ℕ) : Bool :=
  (List.range L).any fun i ↦
    !(a.getD i false) && b.getD i false &&
      (List.range (L - (i + 1))).all fun d ↦
        a.getD (i + 1 + d) false == b.getD (i + 1 + d) false

private def binLe (a b : List Bool) : Bool := !(binLtAux b a (max b.length a.length))

private lemma binLtAux_eq (a b : List Bool) (L : ℕ) :
    binLtAux a b L = decide (evalBits (a.take L) < evalBits (b.take L)) := by
  induction L with
  | zero => simp [binLtAux, evalBits]
  | succ L ih =>
    have ha_lt : evalBits (a.take L) < 2 ^ L :=
      lt_of_lt_of_le (evalBits_lt_two_pow _)
        (Nat.pow_le_pow_right (by decide) (List.length_take_le L a))
    have hb_lt : evalBits (b.take L) < 2 ^ L :=
      lt_of_lt_of_le (evalBits_lt_two_pow _)
        (Nat.pow_le_pow_right (by decide) (List.length_take_le L b))
    rw [evalBits_take_succ a L, evalBits_take_succ b L]
    have hstep : binLtAux a b (L + 1) =
        ((!(a.getD L false) && b.getD L false) ||
          ((a.getD L false == b.getD L false) && binLtAux a b L)) := by
      rw [Bool.eq_iff_iff]
      simp only [binLtAux, List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
        List.all_eq_true, beq_iff_eq, Bool.or_eq_true]
      constructor
      · rintro ⟨i, hi, ⟨hai, hbi⟩, hall⟩
        by_cases hil : i = L
        · subst hil; exact Or.inl ⟨hai, hbi⟩
        · have htop := hall (L - (i + 1)) (by omega)
          rw [show i + 1 + (L - (i + 1)) = L by omega] at htop
          exact Or.inr ⟨htop, i, by omega, ⟨hai, hbi⟩, fun d hd ↦ hall d (by omega)⟩
      · rintro (⟨haL, hbL⟩ | ⟨heqL, i, hi, ⟨hai, hbi⟩, hall⟩)
        · exact ⟨L, by omega, ⟨haL, hbL⟩, fun d hd ↦ by omega⟩
        · refine ⟨i, by omega, ⟨hai, hbi⟩, fun d hd ↦ ?_⟩
          by_cases hdl : d < L - (i + 1)
          · exact hall d hdl
          · rwa [show i + 1 + d = L by omega]
    rw [hstep, ih]
    cases a.getD L false <;> cases b.getD L false <;> simp <;> omega

private lemma binLe_eq (a b : List Bool) : binLe a b = decide (evalBits a ≤ evalBits b) := by
  rw [binLe, binLtAux_eq, List.take_of_length_le (le_max_left _ _),
    List.take_of_length_le (le_max_right _ _)]
  by_cases h : evalBits a ≤ evalBits b
  · simp [h, Nat.not_lt.mpr h]
  · simp [h, Nat.lt_of_not_le h]

private lemma pbinLe {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea BoolListEnc f) (hg : ComputableInPolyTime ea BoolListEnc g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ binLe (f x) (g x)) := by
  let enc1 := encodeProdList ea unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hL : ComputableInPolyTime ea unaryUnit (fun x ↦ max (g x).length (f x).length) :=
    pmax (hg.comp (computableInPolyTime_length BoolListEnc))
      (hf.comp (computableInPolyTime_length BoolListEnc))
  have hlt : ComputableInPolyTime ea encodeBool
      (fun x ↦ binLtAux (g x) (f x) (max (g x).length (f x).length)) := by
    have hrem := psub (pfst.comp hL) (padd psnd (pconst enc1 unaryUnit 1))
    have hall := hrem.forall_lt
      ((pgetD ((pfst.comp pfst).comp hg)
          (padd (padd (pfst.comp psnd) (pconst enc2 unaryUnit 1)) psnd)).beq_bool
        (pgetD ((pfst.comp pfst).comp hf)
          (padd (padd (pfst.comp psnd) (pconst enc2 unaryUnit 1)) psnd)))
    have hP := (((pgetD (pfst.comp hg) psnd).not).and (pgetD (pfst.comp hf) psnd)).and hall
    exact (hL.exists_lt hP).of_eq fun _ ↦ rfl
  exact hlt.not

private def carryIn (a b : List Bool) (i : ℕ) : Bool :=
  (List.range i).any fun k ↦
    a.getD k false && b.getD k false &&
      (List.range (i - (k + 1))).all fun d ↦
        a.getD (k + 1 + d) false || b.getD (k + 1 + d) false

private lemma carryIn_succ (a b : List Bool) (i : ℕ) :
    carryIn a b (i + 1) =
      ((a.getD i false && b.getD i false) ||
        ((a.getD i false || b.getD i false) && carryIn a b i)) := by
  rw [Bool.eq_iff_iff]
  simp only [carryIn, List.any_eq_true, List.mem_range, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true]
  constructor
  · rintro ⟨k, hk, ⟨hak, hbk⟩, hall⟩
    by_cases hki : k = i
    · subst hki; exact Or.inl ⟨hak, hbk⟩
    · have htop := hall (i - (k + 1)) (by omega)
      rw [show k + 1 + (i - (k + 1)) = i by omega] at htop
      exact Or.inr ⟨htop, k, by omega, ⟨hak, hbk⟩, fun d hd ↦ hall d (by omega)⟩
  · rintro (⟨hai, hbi⟩ | ⟨hor, k, hk, ⟨hak, hbk⟩, hall⟩)
    · exact ⟨i, by omega, ⟨hai, hbi⟩, fun d hd ↦ by omega⟩
    · refine ⟨k, by omega, ⟨hak, hbk⟩, fun d hd ↦ ?_⟩
      by_cases hdi : d < i - (k + 1)
      · exact hall d hdi
      · rwa [show k + 1 + d = i by omega]

private def binAddBits (a b : List Bool) (n : ℕ) : List Bool :=
  (List.range n).map fun i ↦ xor (xor (a.getD i false) (b.getD i false)) (carryIn a b i)

private lemma evalBits_binAddBits (a b : List Bool) (n : ℕ) :
    evalBits (binAddBits a b n) + 2 ^ n * (if carryIn a b n then 1 else 0) =
      evalBits (a.take n) + evalBits (b.take n) := by
  induction n with
  | zero => simp [binAddBits, carryIn, evalBits]
  | succ n ih =>
    have hmap : binAddBits a b (n + 1) =
        binAddBits a b n ++ [xor (xor (a.getD n false) (b.getD n false)) (carryIn a b n)] := by
      simp [binAddBits, List.range_succ]
    rw [hmap, evalBits_append, show (binAddBits a b n).length = n by simp [binAddBits],
      evalBits_take_succ a n, evalBits_take_succ b n, carryIn_succ a b n, pow_succ']
    simp only [evalBits, mul_zero, add_zero]
    cases ha : a.getD n false <;> cases hb : b.getD n false <;>
      cases hc : carryIn a b n <;> simp [hc] at ih ⊢ <;> omega

private def binAdd (a b : List Bool) : List Bool :=
  stripBits (binAddBits a b (max a.length b.length + 1))

private lemma binAdd_eq (a b : List Bool) :
    binAdd a b = encodeBinaryNat (evalBits a + evalBits b) := by
  set M := max a.length b.length
  have haM : a.getD M false = false := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (le_max_left _ _)]; rfl
  have hbM : b.getD M false = false := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (le_max_right _ _)]; rfl
  have hcM : carryIn a b (M + 1) = false := by rw [carryIn_succ, haM, hbM]; simp
  have hev := evalBits_binAddBits a b (M + 1)
  rw [hcM, List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at hev
  simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] at hev
  rw [binAdd, stripBits_eq_encodeBinaryNat]; exact congrArg encodeBinaryNat hev

private lemma pbinAdd {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea BoolListEnc f) (hg : ComputableInPolyTime ea BoolListEnc g) :
    ComputableInPolyTime ea BoolListEnc (fun x ↦ binAdd (f x) (g x)) := by
  let enc1 := encodeProdList ea unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  let enc3 := encodeProdList enc2 unaryUnit
  have hM : ComputableInPolyTime ea unaryUnit (fun x ↦ max (f x).length (g x).length + 1) :=
    padd (pmax (hf.comp (computableInPolyTime_length BoolListEnc))
      (hg.comp (computableInPolyTime_length BoolListEnc))) (pconst ea unaryUnit 1)
  have hcarry : ComputableInPolyTime enc1 encodeBool
      (fun p : α × ℕ ↦ carryIn (f p.1) (g p.1) p.2) := by
    have hf' : ComputableInPolyTime enc2 BoolListEnc (fun q ↦ f q.1.1) := (pfst.comp pfst).comp hf
    have hg' : ComputableInPolyTime enc2 BoolListEnc (fun q ↦ g q.1.1) := (pfst.comp pfst).comp hg
    have hrem := psub (pfst.comp psnd) (padd psnd (pconst enc2 unaryUnit 1))
    have hprop := hrem.forall_lt
      ((pgetD (pfst.comp hf') (padd (padd (pfst.comp psnd) (pconst enc3 unaryUnit 1)) psnd)).or
        (pgetD (pfst.comp hg') (padd (padd (pfst.comp psnd) (pconst enc3 unaryUnit 1)) psnd)))
    have hP := ((pgetD hf' psnd).and (pgetD hg' psnd)).and hprop
    exact ((psnd (ea := ea) (eb := unaryUnit)).exists_lt hP).of_eq fun _ ↦ rfl
  exact pstripBits (hM.build_bool_list
    (pxor (pxor (pgetD (pfst.comp hf) psnd) (pgetD (pfst.comp hg) psnd)) hcarry))

private def borrowIn (a b : List Bool) (i : ℕ) : Bool :=
  (List.range i).any fun k ↦
    !(a.getD k false) && b.getD k false &&
      (List.range (i - (k + 1))).all fun d ↦
        !(a.getD (k + 1 + d) false) || b.getD (k + 1 + d) false

private lemma borrowIn_succ (a b : List Bool) (i : ℕ) :
    borrowIn a b (i + 1) =
      ((!(a.getD i false) && b.getD i false) ||
        ((!(a.getD i false) || b.getD i false) && borrowIn a b i)) := by
  rw [Bool.eq_iff_iff]
  simp only [borrowIn, List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
    List.all_eq_true, Bool.or_eq_true]
  constructor
  · rintro ⟨k, hk, ⟨hak, hbk⟩, hall⟩
    by_cases hki : k = i
    · subst hki; exact Or.inl ⟨hak, hbk⟩
    · have htop := hall (i - (k + 1)) (by omega)
      rw [show k + 1 + (i - (k + 1)) = i by omega] at htop
      exact Or.inr ⟨htop, k, by omega, ⟨hak, hbk⟩, fun d hd ↦ hall d (by omega)⟩
  · rintro (⟨hai, hbi⟩ | ⟨hor, k, hk, ⟨hak, hbk⟩, hall⟩)
    · exact ⟨i, by omega, ⟨hai, hbi⟩, fun d hd ↦ by omega⟩
    · refine ⟨k, by omega, ⟨hak, hbk⟩, fun d hd ↦ ?_⟩
      by_cases hdi : d < i - (k + 1)
      · exact hall d hdi
      · rwa [show k + 1 + d = i by omega]

private def binSubBits (a b : List Bool) (n : ℕ) : List Bool :=
  (List.range n).map fun i ↦ xor (xor (a.getD i false) (b.getD i false)) (borrowIn a b i)

private lemma evalBits_binSubBits (a b : List Bool) (n : ℕ) :
    evalBits (a.take n) + 2 ^ n * (if borrowIn a b n then 1 else 0) =
      evalBits (b.take n) + evalBits (binSubBits a b n) := by
  induction n with
  | zero => simp [binSubBits, borrowIn, evalBits]
  | succ n ih =>
    have hmap : binSubBits a b (n + 1) =
        binSubBits a b n ++ [xor (xor (a.getD n false) (b.getD n false)) (borrowIn a b n)] := by
      simp [binSubBits, List.range_succ]
    rw [hmap, evalBits_append, show (binSubBits a b n).length = n by simp [binSubBits],
      evalBits_take_succ a n, evalBits_take_succ b n, borrowIn_succ a b n, pow_succ']
    simp only [evalBits, mul_zero, add_zero]
    cases ha : a.getD n false <;> cases hb : b.getD n false <;>
      cases hbr : borrowIn a b n <;> simp [hbr] at ih ⊢ <;> omega

private def binSub (a b : List Bool) : List Bool :=
  stripBits (binSubBits a b (max a.length b.length))

private lemma binSub_eq {a b : List Bool} (hle : evalBits b ≤ evalBits a) :
    binSub a b = encodeBinaryNat (evalBits a - evalBits b) := by
  set M := max a.length b.length
  have hev := evalBits_binSubBits a b M
  rw [List.take_of_length_le (le_max_left _ _), List.take_of_length_le (le_max_right _ _)] at hev
  have hsub_lt : evalBits (binSubBits a b M) < 2 ^ M := by
    simpa [show (binSubBits a b M).length = M by simp [binSubBits]] using
      evalBits_lt_two_pow (binSubBits a b M)
  have hbr : borrowIn a b M = false := by
    by_contra h
    have ht : borrowIn a b M = true := by
      cases hval : borrowIn a b M
      · exact absurd hval h
      · rfl
    rw [ht] at hev; simp only [↓reduceIte, mul_one] at hev; omega
  rw [hbr] at hev; simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] at hev
  rw [binSub, stripBits_eq_encodeBinaryNat]
  exact congrArg encodeBinaryNat (by change evalBits (binSubBits a b M) = _; omega)

private lemma pbinSub {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea BoolListEnc f) (hg : ComputableInPolyTime ea BoolListEnc g) :
    ComputableInPolyTime ea BoolListEnc (fun x ↦ binSub (f x) (g x)) := by
  let enc1 := encodeProdList ea unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  let enc3 := encodeProdList enc2 unaryUnit
  have hM : ComputableInPolyTime ea unaryUnit (fun x ↦ max (f x).length (g x).length) :=
    pmax (hf.comp (computableInPolyTime_length BoolListEnc))
      (hg.comp (computableInPolyTime_length BoolListEnc))
  have hborrow : ComputableInPolyTime enc1 encodeBool
      (fun p : α × ℕ ↦ borrowIn (f p.1) (g p.1) p.2) := by
    have hf' : ComputableInPolyTime enc2 BoolListEnc (fun q ↦ f q.1.1) := (pfst.comp pfst).comp hf
    have hg' : ComputableInPolyTime enc2 BoolListEnc (fun q ↦ g q.1.1) := (pfst.comp pfst).comp hg
    have hrem := psub (pfst.comp psnd) (padd psnd (pconst enc2 unaryUnit 1))
    have hprop := hrem.forall_lt
      ((pgetD (pfst.comp hf') (padd (padd (pfst.comp psnd) (pconst enc3 unaryUnit 1)) psnd)).not.or
        (pgetD (pfst.comp hg') (padd (padd (pfst.comp psnd) (pconst enc3 unaryUnit 1)) psnd)))
    have hP := ((pgetD hf' psnd).not.and (pgetD hg' psnd)).and hprop
    exact ((psnd (ea := ea) (eb := unaryUnit)).exists_lt hP).of_eq fun _ ↦ rfl
  exact pstripBits (hM.build_bool_list
    (pxor (pxor (pgetD (pfst.comp hf) psnd) (pgetD (pfst.comp hg) psnd)) hborrow))

private def mulSmallStep (p : ((List Bool × ℕ) × ℕ) × List Bool) : List Bool :=
  binAdd p.2 p.1.1.1

private def binMulSmall (a : List Bool) (c : ℕ) : List Bool :=
  iterUnary mulSmallStep (fun _ ↦ []) (a, c) c

private lemma iterUnary_mulSmallStep (a : List Bool) (c j : ℕ) :
    iterUnary mulSmallStep (fun _ ↦ []) (a, c) j = encodeBinaryNat (j * evalBits a) := by
  induction j with
  | zero => simp [encodeBinaryNat_zero]
  | succ j ih =>
    rw [iterUnary_succ, ih, mulSmallStep, binAdd_eq, evalBits_encodeBinaryNat, Nat.succ_mul]

private lemma binMulSmall_eq (a : List Bool) (c : ℕ) :
    binMulSmall a c = encodeBinaryNat (c * evalBits a) :=
  iterUnary_mulSmallStep a c c

private lemma pbinMulSmall :
    ComputableInPolyTime (encodeProdList BoolListEnc unaryUnit) BoolListEnc
      (fun p : List Bool × ℕ ↦ binMulSmall p.1 p.2) := by
  let enc := encodeProdList BoolListEnc unaryUnit
  have hstep : ComputableInPolyTime (encodeProdList (encodeProdList enc unaryUnit) BoolListEnc)
      BoolListEnc mulSmallStep := pbinAdd psnd ((pfst.comp pfst).comp pfst)
  refine psnd.iterate_unary (pconst enc BoolListEnc []) hstep Polynomial.X fun ⟨a, c⟩ j hj ↦ ?_
  rw [iterUnary_mulSmallStep]
  have hlt : j * evalBits a < 2 ^ (c + a.length) := by
    calc j * evalBits a ≤ c * evalBits a := Nat.mul_le_mul_right _ hj
      _ < 2 ^ c * 2 ^ a.length := by
        rcases eq_or_ne (evalBits a) 0 with h0 | h0
        · rw [h0, mul_zero]; positivity
        · exact Nat.mul_lt_mul_of_lt_of_lt Nat.lt_two_pow_self (evalBits_lt_two_pow a)
      _ = 2 ^ (c + a.length) := (pow_add 2 c a.length).symm
  have hlen := length_encodeBinaryNat_le_of_lt_two_pow hlt
  simp only [Polynomial.eval_X, length_encodeProdList, id_eq, length_unaryUnit]; omega

end BinaryArithmetic

/-! ### Section 4: Binary Long Division and Signed Exact Division -/
section BinaryDivisionCore

private def divStep (p : ((List Bool × List Bool) × ℕ) × List Bool) : List Bool :=
  let a := p.1.1.1; let b := p.1.1.2; let j := p.1.2; let st := p.2
  if decide ((stripBits b).length = 0) then []
  else
    let q := st.take j; let r := st.drop j
    let r' := stripBits (a.getD (a.length - 1 - j) false :: r)
    if binLe b r' then (true :: q) ++ binSub r' b else (false :: q) ++ r'

private def binDiv (a b : List Bool) : List Bool :=
  stripBits ((iterUnary divStep (fun _ ↦ []) (a, b) a.length).take a.length)

private lemma stripBits_length_eq_zero_iff (b : List Bool) :
    (stripBits b).length = 0 ↔ evalBits b = 0 := by
  rw [stripBits_eq_encodeBinaryNat, List.length_eq_zero_iff]
  exact ⟨fun h ↦ by simpa [evalBits_encodeBinaryNat, evalBits] using congrArg evalBits h,
    fun h ↦ by rw [h, encodeBinaryNat_zero]⟩

private lemma iterUnary_divStep_zero_divisor (a b : List Bool) (hb : evalBits b = 0) (j : ℕ) :
    iterUnary divStep (fun _ ↦ []) (a, b) j = [] := by
  cases j with
  | zero => simp [iterUnary_zero]
  | succ j => rw [iterUnary_succ]; simp [divStep, (stripBits_length_eq_zero_iff b).mpr hb]

private lemma iterUnary_divStep_pos (a b : List Bool) (hb : 0 < evalBits b) (j : ℕ)
    (hj : j ≤ a.length) :
    ∃ q : List Bool, q.length = j ∧
      evalBits q = evalBits (a.drop (a.length - j)) / evalBits b ∧
      iterUnary divStep (fun _ ↦ []) (a, b) j =
        q ++ encodeBinaryNat (evalBits (a.drop (a.length - j)) % evalBits b) := by
  induction j with
  | zero => refine ⟨[], rfl, by simp [evalBits], by simp [evalBits, encodeBinaryNat_zero]⟩
  | succ j ih =>
    obtain ⟨q, hqlen, hqval, hst⟩ := ih (by omega)
    have hbne : (stripBits b).length ≠ 0 := fun h0 ↦ by
      have := (stripBits_length_eq_zero_iff b).mp h0; omega
    have hidx : a.length - 1 - j < a.length := by omega
    have hdrop_eq : a.drop (a.length - (j + 1)) =
        a.getD (a.length - 1 - j) false :: a.drop (a.length - j) := by
      rw [show a.length - (j + 1) = a.length - 1 - j by omega,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some,
        List.drop_eq_getElem_cons hidx]
      congr 2; omega
    set pref := evalBits (a.drop (a.length - j))
    set bit := a.getD (a.length - 1 - j) false
    have hpref_succ : evalBits (a.drop (a.length - (j + 1))) =
        (if bit then 1 else 0) + 2 * pref := by rw [hdrop_eq, evalBits]
    have htake : (q ++ encodeBinaryNat (pref % evalBits b)).take j = q := by
      rw [← hqlen, List.take_left]
    have hdrop : (q ++ encodeBinaryNat (pref % evalBits b)).drop j =
        encodeBinaryNat (pref % evalBits b) := by rw [← hqlen, List.drop_left]
    set r' := stripBits (bit :: encodeBinaryNat (pref % evalBits b))
    have hr'_eq : evalBits r' = (if bit then 1 else 0) + 2 * (pref % evalBits b) := by
      dsimp only [r']
      rw [stripBits_eq_encodeBinaryNat, evalBits_encodeBinaryNat, evalBits,
        evalBits_encodeBinaryNat]
    have hrem_lt : pref % evalBits b < evalBits b := Nat.mod_lt _ hb
    have hdiv_mod : pref = evalBits b * (pref / evalBits b) + pref % evalBits b :=
      (Nat.div_add_mod pref (evalBits b)).symm
    have hstep_eq : iterUnary divStep (fun _ ↦ []) (a, b) (j + 1) =
        if binLe b r' then (true :: q) ++ binSub r' b else (false :: q) ++ r' := by
      rw [iterUnary_succ, hst]; dsimp only [divStep]
      rw [ite_eq_right_iff.mpr (by simp [hbne]), htake, hdrop]
    by_cases hle : evalBits b ≤ evalBits r'
    · have hr'_sub_lt : evalBits r' - evalBits b < evalBits b := by
        have hbit_le : (if bit then 1 else 0) ≤ 1 := by split_ifs <;> omega
        omega
      have heuclid : evalBits (a.drop (a.length - (j + 1))) =
          evalBits b * (2 * (pref / evalBits b) + 1) + (evalBits r' - evalBits b) := by
        have hmul : evalBits b * (2 * (pref / evalBits b) + 1) =
            2 * (evalBits b * (pref / evalBits b)) + evalBits b := by ring
        rw [hpref_succ, hmul]; omega
      have hq_new : evalBits (a.drop (a.length - (j + 1))) / evalBits b =
          2 * (pref / evalBits b) + 1 := by
        rw [heuclid, Nat.mul_add_div hb, Nat.div_eq_of_lt hr'_sub_lt, add_zero]
      have hr_new : evalBits (a.drop (a.length - (j + 1))) % evalBits b =
          evalBits r' - evalBits b := by
        rw [heuclid, Nat.mul_add_mod, Nat.mod_eq_of_lt hr'_sub_lt]
      refine ⟨true :: q, by simp [hqlen], by rw [evalBits, hqval, hq_new]; simp; omega, ?_⟩
      rw [hstep_eq, binLe_eq, ite_eq_left_iff.mpr (by simp [hle]), binSub_eq hle, hr_new]
    · have hr'_lt : evalBits r' < evalBits b := Nat.lt_of_not_le hle
      have heuclid : evalBits (a.drop (a.length - (j + 1))) =
          evalBits b * (2 * (pref / evalBits b)) + evalBits r' := by
        have hmul : evalBits b * (2 * (pref / evalBits b)) =
            2 * (evalBits b * (pref / evalBits b)) := by ring
        rw [hpref_succ, hmul]; omega
      have hq_new : evalBits (a.drop (a.length - (j + 1))) / evalBits b =
          2 * (pref / evalBits b) := by
        rw [heuclid, Nat.mul_add_div hb, Nat.div_eq_of_lt hr'_lt, add_zero]
      have hr_new : evalBits (a.drop (a.length - (j + 1))) % evalBits b = evalBits r' := by
        rw [heuclid, Nat.mul_add_mod, Nat.mod_eq_of_lt hr'_lt]
      refine ⟨false :: q, by simp [hqlen], by rw [evalBits, hqval, hq_new]; simp, ?_⟩
      rw [hstep_eq, binLe_eq, ite_eq_right_iff.mpr (by simp [hle]), hr_new,
        ← stripBits_eq_encodeBinaryNat]
      dsimp only [r']; rw [stripBits_eq_encodeBinaryNat, stripBits_eq_encodeBinaryNat,
        evalBits_encodeBinaryNat]

private lemma binDiv_eq (a b : List Bool) :
    binDiv a b = encodeBinaryNat (evalBits a / evalBits b) := by
  rcases eq_or_ne (evalBits b) 0 with hb0 | hbne
  · rw [binDiv, iterUnary_divStep_zero_divisor a b hb0, List.take_nil,
      stripBits_eq_encodeBinaryNat, hb0, Nat.div_zero, evalBits]
  · obtain ⟨q, hqlen, hqval, hst⟩ :=
      iterUnary_divStep_pos a b (Nat.pos_of_ne_zero hbne) a.length le_rfl
    rw [binDiv, hst, ← hqlen, List.take_left, stripBits_eq_encodeBinaryNat, hqval]; simp

private lemma pbinDiv :
    ComputableInPolyTime (encodeProdList BoolListEnc BoolListEnc) BoolListEnc
      (fun p : List Bool × List Bool ↦ binDiv p.1 p.2) := by
  let enc := encodeProdList BoolListEnc BoolListEnc
  let encStep := encodeProdList (encodeProdList enc unaryUnit) BoolListEnc
  have ha : ComputableInPolyTime encStep BoolListEnc
      (fun p : ((List Bool × List Bool) × ℕ) × List Bool ↦ p.1.1.1) := (pfst.comp pfst).comp pfst
  have hb : ComputableInPolyTime encStep BoolListEnc
      (fun p : ((List Bool × List Bool) × ℕ) × List Bool ↦ p.1.1.2) := (pfst.comp pfst).comp psnd
  have hj : ComputableInPolyTime encStep unaryUnit
      (fun p : ((List Bool × List Bool) × ℕ) × List Bool ↦ p.1.2) := pfst.comp psnd
  have hst : ComputableInPolyTime encStep BoolListEnc
      (fun p : ((List Bool × List Bool) × ℕ) × List Bool ↦ p.2) := psnd
  have hq := ptake hst hj
  have hbit := pgetD ha (psub (psub (ha.comp (computableInPolyTime_length BoolListEnc))
    (pconst encStep unaryUnit 1)) hj)
  have hr' := pstripBits (pcons hbit (pdrop hst hj))
  have hstep : ComputableInPolyTime encStep BoolListEnc divStep :=
    ComputableInPolyTime.ite
      (peq ((pstripBits hb).comp (computableInPolyTime_length BoolListEnc))
        (pconst encStep unaryUnit 0))
      (pconst encStep BoolListEnc [])
      (ComputableInPolyTime.ite (pbinLe hb hr')
        (pappend (pcons (pconst encStep encodeBool true) hq) (pbinSub hr' hb))
        (pappend (pcons (pconst encStep encodeBool false) hq) hr'))
  have halen : ComputableInPolyTime enc unaryUnit (fun p : List Bool × List Bool ↦ p.1.length) :=
    pfst.comp (computableInPolyTime_length BoolListEnc)
  have hiter : ComputableInPolyTime enc BoolListEnc
      (fun p : List Bool × List Bool ↦ iterUnary divStep (fun _ ↦ []) p p.1.length) := by
    refine halen.iterate_unary (pconst enc BoolListEnc []) hstep Polynomial.X fun ⟨a, b⟩ j hj ↦ ?_
    dsimp only at hj
    simp only [enc, Polynomial.eval_X, length_encodeProdList, id_eq]
    rcases eq_or_ne (evalBits b) 0 with hb0 | hbne
    · rw [iterUnary_divStep_zero_divisor a b hb0 j]; simp
    · have hbpos : 0 < evalBits b := Nat.pos_of_ne_zero hbne
      obtain ⟨q, hqlen, _, hst_eq⟩ := iterUnary_divStep_pos a b hbpos j hj
      rw [hst_eq, List.length_append, hqlen]
      have hrem_len := length_encodeBinaryNat_le_of_lt_two_pow
        (lt_trans (Nat.mod_lt (evalBits (a.drop (a.length - j))) hbpos) (evalBits_lt_two_pow b))
      omega
  exact pstripBits (ptake hiter halen)

private lemma encodeIntBinary_eq (z : ℤ) :
    encodeIntBinary z = decide (0 ≤ z) :: encodeBinaryNat z.natAbs := rfl

/-- Polynomial-time binary exact/truncating division of a binary-encoded integer `z : ℤ` by a
binary-encoded natural number `d : ℕ`. -/
theorem computableInPolyTime_signedTruncDiv_binary :
    ComputableInPolyTime
      (Computability.encodeProdList encodeIntBinary Computability.encodeBinaryNat)
      encodeIntBinary
      (fun p : ℤ × ℕ ↦ signedTruncDiv p.1 p.2) := by
  let enc := encodeProdList encodeIntBinary encodeBinaryNat
  have hencInt : ComputableInPolyTime encodeIntBinary BoolListEnc encodeIntBinary :=
    (computableInPolyTime_id BoolListEnc).reencode fun _ ↦ rfl
  have hsign0 : ComputableInPolyTime encodeIntBinary encodeBool (fun z : ℤ ↦ decide (0 ≤ z)) :=
    (hencInt.comp computableInPolyTime_list_headD).of_eq fun z ↦ by
      simp [encodeIntBinary_eq]
  have habs0 : ComputableInPolyTime encodeIntBinary BoolListEnc
      (fun z : ℤ ↦ encodeBinaryNat z.natAbs) :=
    (hencInt.comp computableInPolyTime_list_tail).of_eq fun z ↦ by
      simp [encodeIntBinary_eq]
  have hsign : ComputableInPolyTime enc encodeBool (fun p : ℤ × ℕ ↦ decide (0 ≤ p.1)) :=
    pfst.comp hsign0
  have habs : ComputableInPolyTime enc BoolListEnc
      (fun p : ℤ × ℕ ↦ encodeBinaryNat p.1.natAbs) :=
    pfst.comp habs0
  have hdivbits : ComputableInPolyTime enc BoolListEnc
      (fun p : ℤ × ℕ ↦ binDiv (encodeBinaryNat p.1.natAbs) (encodeBinaryNat p.2)) :=
    (habs.prodMk (psnd.comp ((computableInPolyTime_id BoolListEnc).reencode fun _ ↦ rfl))).comp
      pbinDiv
  have hzero : ComputableInPolyTime enc encodeBool
      (fun p : ℤ × ℕ ↦
        decide ((binDiv (encodeBinaryNat p.1.natAbs) (encodeBinaryNat p.2)).length = 0)) :=
    peq (hdivbits.comp (computableInPolyTime_length BoolListEnc)) (pconst enc unaryUnit 0)
  have hraw : ComputableInPolyTime enc BoolListEnc
      (fun p : ℤ × ℕ ↦
        (decide (0 ≤ p.1) ||
          decide ((binDiv (encodeBinaryNat p.1.natAbs) (encodeBinaryNat p.2)).length = 0)) ::
          binDiv (encodeBinaryNat p.1.natAbs) (encodeBinaryNat p.2)) :=
    pcons (hsign.or hzero) hdivbits
  rcases computableInPolyTime_iff.mp hraw with ⟨M⟩
  refine computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun ⟨z, d⟩ ↦ ?_ }⟩
  have hout := M.outputsFun (z, d)
  have hq : binDiv (encodeBinaryNat z.natAbs) (encodeBinaryNat d) =
      encodeBinaryNat (z.natAbs / d) := by
    rw [binDiv_eq, evalBits_encodeBinaryNat, evalBits_encodeBinaryNat]
  have heq : encodeIntBinary (signedTruncDiv z d) =
      (decide (0 ≤ z) ||
        decide ((binDiv (encodeBinaryNat z.natAbs) (encodeBinaryNat d)).length = 0)) ::
        binDiv (encodeBinaryNat z.natAbs) (encodeBinaryNat d) := by
    rw [hq, encodeIntBinary_eq, signedTruncDiv_def]
    have hlen0 : (encodeBinaryNat (z.natAbs / d)).length = 0 ↔ z.natAbs / d = 0 := by
      rw [List.length_eq_zero_iff]
      exact ⟨fun h ↦ by simpa [evalBits_encodeBinaryNat, evalBits] using congrArg evalBits h,
        fun h ↦ by rw [h, encodeBinaryNat_zero]⟩
    by_cases hd0 : d = 0
    · subst hd0; simp [encodeBinaryNat_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd0)]
      set q := z.natAbs / d
      by_cases hq0 : q = 0
      · by_cases hz : 0 ≤ z <;> simp [hz, hq0, encodeBinaryNat_zero]
      · have hlen_f : (encodeBinaryNat q).length ≠ 0 := fun h ↦ hq0 (hlen0.mp h)
        by_cases hz : 0 ≤ z
        · simp [hz, hlen_f]
        · simp [hz, hlen_f, hq0]
  rw [heq]; exact hout

end BinaryDivisionCore

/-! ### Section 5: Polynomial-Time Binary Computation of `deltaFactor` -/
section DeltaFactorBinary

private lemma idx3_coords_local {k : ℕ} (x y z : Fin k) :
    let idx := (x.val * k + y.val) * k + z.val
    idx < k * k * k ∧ idx / (k * k) % k = x.val ∧ idx / k % k = y.val ∧ idx % k = z.val := by
  intro idx
  have hk : 0 < k := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 x
  have hxy : x.val * k + y.val < k * k :=
    calc x.val * k + y.val < x.val * k + k := Nat.add_lt_add_left y.isLt _
      _ = (x.val + 1) * k := by rw [Nat.succ_mul]
      _ ≤ k * k := Nat.mul_le_mul_right k x.isLt
  have hlt : idx < k * k * k :=
    calc idx < (x.val * k + y.val) * k + k := Nat.add_lt_add_left z.isLt _
      _ = (x.val * k + y.val + 1) * k := by rw [Nat.succ_mul]
      _ ≤ (k * k) * k := Nat.mul_le_mul_right k hxy
  have hdivk : idx / k = x.val * k + y.val := by
    dsimp only [idx]; rw [Nat.mul_comm _ k, Nat.mul_add_div hk, Nat.div_eq_of_lt z.isLt, add_zero]
  have hdivk2 : idx / (k * k) = x.val := by
    rw [← Nat.div_div_eq_div_mul, hdivk, Nat.mul_comm _ k, Nat.mul_add_div hk,
      Nat.div_eq_of_lt y.isLt, add_zero]
  exact ⟨hlt, by rw [hdivk2, Nat.mod_eq_of_lt x.isLt],
    by rw [hdivk, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt y.isLt],
    by simp only [idx, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt z.isLt]⟩

private lemma getD_encodeThreeDM_edge (E : ThreeDMHypergraph) {x y z : ℕ}
    (hx : x < E.k) (hy : y < E.k) (hz : z < E.k) :
    (encodeThreeDMHypergraph E).getD (E.k + 1 + ((x * E.k + y) * E.k + z)) false =
      decide ((⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩) ∈ E.edges) := by
  have hk0 : E.k ≠ 0 := by omega
  obtain ⟨hlt, hx', hy', hz'⟩ := idx3_coords_local ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩
  set idx := (x * E.k + y) * E.k + z
  rw [encodeThreeDMHypergraph_def, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [length_encodeUnaryToken]; omega),
    length_encodeUnaryToken, Nat.add_sub_cancel_left,
    List.getElem?_map, List.getElem?_eq_getElem (by simpa using hlt)]
  simp only [List.getElem_range, Option.map_some, Option.getD_some]
  split_ifs with h
  · exact absurd h hk0
  · have h1 : (⟨idx / (E.k * E.k) % E.k, Nat.mod_lt _ (Nat.pos_of_ne_zero hk0)⟩ : Fin E.k) =
        ⟨x, hx⟩ := Fin.ext hx'
    have h2 : (⟨idx / E.k % E.k, Nat.mod_lt _ (Nat.pos_of_ne_zero hk0)⟩ : Fin E.k) =
        ⟨y, hy⟩ := Fin.ext hy'
    have h3 : (⟨idx % E.k, Nat.mod_lt _ (Nat.pos_of_ne_zero hk0)⟩ : Fin E.k) =
        ⟨z, hz⟩ := Fin.ext hz'
    rw [h1, h2, h3]

private lemma k_le_length_encodeThreeDM (E : ThreeDMHypergraph) :
    E.k ≤ (encodeThreeDMHypergraph E).length := by
  rw [encodeThreeDMHypergraph_def, List.length_append, length_encodeUnaryToken]; omega

private def inPadThreeD (E : ThreeDMHypergraph) (x y z : ℕ) : Bool :=
  (decide (x < E.k) && decide (y < E.k) && decide (z < E.k) &&
    (encodeThreeDMHypergraph E).getD (E.k + 1 + ((x * E.k + y) * E.k + z)) false) ||
  (decide (E.k ≤ x) && decide (x = y) && decide (y = z))

private lemma inPadThreeD_iff (E : ThreeDMHypergraph) {u : ℕ} (hku : E.k ≤ u) (x y z : Fin u) :
    inPadThreeD E x.1 y.1 z.1 = true ↔ (x, y, z) ∈ padThreeD E.edges u hku := by
  rw [mem_padThreeD_iff]
  simp only [inPadThreeD, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (⟨⟨⟨hx, hy⟩, hz⟩, hget⟩ | ⟨⟨hkx, hxy⟩, hyz⟩)
    · rw [getD_encodeThreeDM_edge E hx hy hz, decide_eq_true_eq] at hget
      exact Or.inl ⟨(⟨x.1, hx⟩, ⟨y.1, hy⟩, ⟨z.1, hz⟩), hget, by ext <;> rfl⟩
    · exact Or.inr ⟨x, hkx, by ext <;> simp [hxy, hyz]⟩
  · rintro (⟨⟨a, b, c⟩, habc, heq⟩ | ⟨v, hkv, heq⟩)
    · left
      have hx : a.1 = x.1 := by simpa [embedTriple_apply] using congrArg (fun t ↦ t.1.1) heq
      have hy : b.1 = y.1 := by simpa [embedTriple_apply] using congrArg (fun t ↦ t.2.1.1) heq
      have hz : c.1 = z.1 := by simpa [embedTriple_apply] using congrArg (fun t ↦ t.2.2.1) heq
      have hxlt : x.1 < E.k := hx ▸ a.2
      have hylt : y.1 < E.k := hy ▸ b.2
      have hzlt : z.1 < E.k := hz ▸ c.2
      refine ⟨⟨⟨hxlt, hylt⟩, hzlt⟩, ?_⟩
      rw [getD_encodeThreeDM_edge E hxlt hylt hzlt, decide_eq_true_eq]
      have htri : (⟨x.1, hxlt⟩, ⟨y.1, hylt⟩, ⟨z.1, hzlt⟩) = (a, b, c) := by
        ext <;> simp [hx, hy, hz]
      rwa [htri]
    · right
      have hx : x = v := (Prod.mk.inj heq).1
      have hy : y = v := (Prod.mk.inj (Prod.mk.inj heq).2).1
      have hz : z = v := (Prod.mk.inj (Prod.mk.inj heq).2).2
      exact ⟨⟨hx ▸ hkv, congrArg Fin.val (hx.trans hy.symm)⟩, congrArg Fin.val (hy.trans hz.symm)⟩

private def inJoinQuad (E₁ E₂ : ThreeDMHypergraph) (w x y z : ℕ) : Bool :=
  let u := joinSize E₁.k E₂.k
  (decide (w = x) && inPadThreeD E₁ x y z) ||
  (decide (w = (x + 1) % u) && inPadThreeD E₂ x y z)

private lemma inJoinQuad_iff (E₁ E₂ : ThreeDMHypergraph) (w x y z : Fin (joinSize E₁.k E₂.k)) :
    inJoinQuad E₁ E₂ w.1 x.1 y.1 z.1 = true ↔
      (w, x, y, z) ∈ joinHypergraph E₁.edges E₂.edges := by
  rw [mem_joinHypergraph_iff]
  simp only [inJoinQuad, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    inPadThreeD_iff E₁ (left_le_joinSize E₁.k E₂.k) x y z,
    inPadThreeD_iff E₂ (right_le_joinSize E₁.k E₂.k) x y z]
  constructor
  · rintro (⟨hwx, hpad⟩ | ⟨hwx, hpad⟩)
    · exact Or.inl ⟨(x, y, z), hpad, by
        rw [joinLeftLift_apply]; exact Prod.ext (Fin.ext hwx.symm) rfl⟩
    · exact Or.inr ⟨(x, y, z), hpad, by
        rw [joinRightLift_apply]
        exact Prod.ext (Fin.ext (by rw [val_shiftOne, hwx])) rfl⟩
  · rintro (⟨⟨a, b, c⟩, hpad, heq⟩ | ⟨⟨a, b, c⟩, hpad, heq⟩)
    · simp only [joinLeftLift_apply, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl, rfl⟩; exact Or.inl ⟨rfl, hpad⟩
    · simp only [joinRightLift_apply, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl, rfl⟩; exact Or.inr ⟨val_shiftOne _ a, hpad⟩

private def idx4Decode (u idx : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (idx / (u * u * u) % u, idx / (u * u) % u, idx / u % u, idx % u)

private lemma idx4_coords {u : ℕ} (w x y z : Fin u) :
    let idx := ((w.1 * u + x.1) * u + y.1) * u + z.1
    idx < u * u * u * u ∧ idx4Decode u idx = (w.1, x.1, y.1, z.1) := by
  intro idx
  have hu : 0 < u := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 w
  have hwx : w.1 * u + x.1 < u * u :=
    calc w.1 * u + x.1 < w.1 * u + u := Nat.add_lt_add_left x.2 _
      _ = (w.1 + 1) * u := by rw [Nat.succ_mul]
      _ ≤ u * u := Nat.mul_le_mul_right u w.2
  have hwxy : (w.1 * u + x.1) * u + y.1 < u * u * u :=
    calc (w.1 * u + x.1) * u + y.1 < (w.1 * u + x.1) * u + u := Nat.add_lt_add_left y.2 _
      _ = (w.1 * u + x.1 + 1) * u := by rw [Nat.succ_mul]
      _ ≤ (u * u) * u := Nat.mul_le_mul_right u hwx
  have hlt : idx < u * u * u * u :=
    calc idx < ((w.1 * u + x.1) * u + y.1) * u + u := Nat.add_lt_add_left z.2 _
      _ = ((w.1 * u + x.1) * u + y.1 + 1) * u := by rw [Nat.succ_mul]
      _ ≤ (u * u * u) * u := Nat.mul_le_mul_right u hwxy
  have hd1 : idx / u = (w.1 * u + x.1) * u + y.1 := by
    dsimp only [idx]; rw [Nat.mul_comm _ u, Nat.mul_add_div hu, Nat.div_eq_of_lt z.2, add_zero]
  have hd2 : idx / (u * u) = w.1 * u + x.1 := by
    rw [← Nat.div_div_eq_div_mul, hd1, Nat.mul_comm _ u, Nat.mul_add_div hu,
      Nat.div_eq_of_lt y.2, add_zero]
  have hd3 : idx / (u * u * u) = w.1 := by
    rw [← Nat.div_div_eq_div_mul, hd2, Nat.mul_comm _ u, Nat.mul_add_div hu,
      Nat.div_eq_of_lt x.2, add_zero]
  refine ⟨hlt, ?_⟩
  simp only [idx4Decode, hd3, hd2, hd1, Nat.mod_eq_of_lt w.2, Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt x.2, Nat.mod_eq_of_lt y.2, Nat.mod_eq_of_lt z.2, idx]

private lemma card_finset_eq_range_filter {u : ℕ}
    (P : Fin u × Fin u × Fin u × Fin u → Prop) [DecidablePred P] (f : ℕ → Bool)
    (hf : ∀ w x y z : Fin u,
      f (((w.1 * u + x.1) * u + y.1) * u + z.1) = decide (P (w, x, y, z))) :
    (Finset.univ.filter P).card = ((List.range (u * u * u * u)).filter f).length := by
  have h1 : ((List.range (u * u * u * u)).filter f).length =
      ((Finset.range (u * u * u * u)).filter fun idx ↦ f idx = true).card := by
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter f)]; congr 1; ext idx; simp
  rw [h1]
  refine Finset.card_bij
    (fun e _ ↦ ((e.1.1 * u + e.2.1.1) * u + e.2.2.1.1) * u + e.2.2.2.1) ?_ ?_ ?_
  · intro ⟨w, x, y, z⟩ he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at he ⊢
    exact ⟨(idx4_coords w x y z).1, by rw [hf, decide_eq_true he]⟩
  · intro ⟨w₁, x₁, y₁, z₁⟩ _ ⟨w₂, x₂, y₂, z₂⟩ _ heq
    have hdec := congrArg (idx4Decode u) heq
    rw [(idx4_coords w₁ x₁ y₁ z₁).2, (idx4_coords w₂ x₂ y₂ z₂).2] at hdec
    rcases Prod.mk.inj hdec with ⟨hw, hrest⟩
    rcases Prod.mk.inj hrest with ⟨hx, hrest2⟩
    rcases Prod.mk.inj hrest2 with ⟨hy, hz⟩
    exact Prod.ext (Fin.ext hw) (Prod.ext (Fin.ext hx) (Prod.ext (Fin.ext hy) (Fin.ext hz)))
  · intro idx hidx
    simp only [Finset.mem_filter, Finset.mem_range] at hidx
    rcases hidx with ⟨hlt, hft⟩
    have hu : 0 < u := Nat.pos_of_ne_zero fun h ↦ by subst h; simp at hlt
    let w : Fin u := ⟨idx / (u * u * u) % u, Nat.mod_lt _ hu⟩
    let x : Fin u := ⟨idx / (u * u) % u, Nat.mod_lt _ hu⟩
    let y : Fin u := ⟨idx / u % u, Nat.mod_lt _ hu⟩
    let z : Fin u := ⟨idx % u, Nat.mod_lt _ hu⟩
    have hre : ((w.1 * u + x.1) * u + y.1) * u + z.1 = idx := by
      have hw : idx / (u * u * u) < u := by
        rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < u * u * u)]; linarith
      have h1 : idx / (u * u * u) % u = idx / (u * u * u) := Nat.mod_eq_of_lt hw
      have h2 : idx / (u * u * u) * u + idx / (u * u) % u = idx / (u * u) := by
        rw [← Nat.div_div_eq_div_mul, mul_comm, Nat.div_add_mod]
      have h3 : idx / (u * u) * u + idx / u % u = idx / u := by
        rw [← Nat.div_div_eq_div_mul, mul_comm, Nat.div_add_mod]
      have h4 : idx / u * u + idx % u = idx := by rw [mul_comm, Nat.div_add_mod]
      dsimp only [w, x, y, z]; rw [h1, h2, h3, h4]
    refine ⟨(w, x, y, z), ?_, hre⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact decide_eq_true_eq.mp (by rw [← hf w x y z, hre]; exact hft)

private def inJoinIdx (p : ThreeDMHypergraph × ThreeDMHypergraph) (idx : ℕ) : Bool :=
  let d := idx4Decode (joinSize p.1.k p.2.k) idx
  inJoinQuad p.1 p.2 d.1 d.2.1 d.2.2.1 d.2.2.2

private def quadCoordAt (u idx j : ℕ) : ℕ :=
  let d := idx4Decode u idx
  if decide (j = 0) then d.1
  else if decide (j = 1) then d.2.1
  else if decide (j = 2) then d.2.2.1
  else d.2.2.2

private lemma joinHypergraph_card_eq_filter (p : ThreeDMHypergraph × ThreeDMHypergraph) :
    (joinHypergraph p.1.edges p.2.edges).card =
      ((List.range (joinSize p.1.k p.2.k * joinSize p.1.k p.2.k *
        joinSize p.1.k p.2.k * joinSize p.1.k p.2.k)).filter (inJoinIdx p)).length := by
  have hJ : (joinHypergraph p.1.edges p.2.edges).card =
      (Finset.univ.filter fun e ↦ e ∈ joinHypergraph p.1.edges p.2.edges).card := by
    congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hJ]
  refine card_finset_eq_range_filter _ (inJoinIdx p) fun w x y z ↦ ?_
  simp only [inJoinIdx, (idx4_coords w x y z).2]
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  exact inJoinQuad_iff p.1 p.2 w x y z

private lemma vertexMult_join_eq_filter (p : ThreeDMHypergraph × ThreeDMHypergraph)
    (i : Fin (joinSize p.1.k p.2.k)) (j : Fin 4) :
    vertexMult (joinHypergraph p.1.edges p.2.edges) i j =
      ((List.range (joinSize p.1.k p.2.k * joinSize p.1.k p.2.k *
        joinSize p.1.k p.2.k * joinSize p.1.k p.2.k)).filter fun idx ↦
          inJoinIdx p idx && decide (quadCoordAt (joinSize p.1.k p.2.k) idx j.1 = i.1)).length := by
  rw [vertexMult_def]
  have hF : ((joinHypergraph p.1.edges p.2.edges).filter fun e ↦ fourTupleCoord e j = i).card =
      (Finset.univ.filter
        fun e ↦ e ∈ joinHypergraph p.1.edges p.2.edges ∧ fourTupleCoord e j = i).card := by
    congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hF]
  refine card_finset_eq_range_filter _ _ fun w x y z ↦ ?_
  have hcoord : quadCoordAt (joinSize p.1.k p.2.k)
      (((w.1 * joinSize p.1.k p.2.k + x.1) * joinSize p.1.k p.2.k + y.1) *
        joinSize p.1.k p.2.k + z.1) j.1 = (fourTupleCoord (w, x, y, z) j).1 := by
    simp only [quadCoordAt, (idx4_coords w x y z).2]
    fin_cases j <;> rfl
  rw [hcoord]
  simp only [inJoinIdx, (idx4_coords w x y z).2]
  rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    inJoinQuad_iff, Fin.ext_iff]

private def vertexMultNat (p : ThreeDMHypergraph × ThreeDMHypergraph) (i j : ℕ) : ℕ :=
  let u := joinSize p.1.k p.2.k
  ((List.range (u * u * u * u)).filter fun idx ↦
    inJoinIdx p idx && decide (quadCoordAt u idx j = i)).length

private def deltaSlotFactor (p : ThreeDMHypergraph × ThreeDMHypergraph) (t : ℕ) : ℕ :=
  let m := (joinHypergraph p.1.edges p.2.edges).card
  let slot := t / m; let step := t % m + 1
  let cap := if decide (slot = 0) then m else vertexMultNat p ((slot - 1) / 4) ((slot - 1) % 4) - 1
  if decide (step ≤ cap) then step else 1

private def deltaIterStep (p : ((ThreeDMHypergraph × ThreeDMHypergraph) × ℕ) × List Bool) :
    List Bool :=
  binMulSmall p.2 (deltaSlotFactor p.1.1 p.1.2)

private lemma iterUnary_deltaIterStep (p : ThreeDMHypergraph × ThreeDMHypergraph) (n : ℕ) :
    iterUnary deltaIterStep (fun _ ↦ [true]) p n =
      encodeBinaryNat (∏ t ∈ Finset.range n, deltaSlotFactor p t) := by
  induction n with
  | zero => simp [encodeBinaryNat_eq_cons_local 1 (by decide), encodeBinaryNat_zero]
  | succ n ih =>
    rw [iterUnary_succ, ih, deltaIterStep, binMulSmall_eq, evalBits_encodeBinaryNat,
      Finset.prod_range_succ, mul_comm]

private lemma prod_factorial_step (m c : ℕ) (hcm : c ≤ m) :
    (∏ s ∈ Finset.range m, if decide (s + 1 ≤ c) then s + 1 else 1) = c.factorial := by
  induction m generalizing c with
  | zero =>
    have hc : c = 0 := by omega
    subst hc; simp
  | succ m ih =>
    rw [Finset.prod_range_succ]
    by_cases hle : c ≤ m
    · rw [ih c hle, ite_eq_right_iff.mpr (by simp; omega), mul_one]
    · have hceq : c = m + 1 := by omega
      subst hceq
      have hall : (∏ s ∈ Finset.range m, if decide (s + 1 ≤ m + 1) then s + 1 else 1) =
          ∏ s ∈ Finset.range m, if decide (s + 1 ≤ m) then s + 1 else 1 := by
        refine Finset.prod_congr rfl fun s hs ↦ ?_
        have hsm : s < m := Finset.mem_range.mp hs
        simp [show s + 1 ≤ m by omega, show s + 1 ≤ m + 1 by omega]
      rw [hall, ih m le_rfl, ite_eq_left_iff.mpr (by simp), Nat.factorial_succ, mul_comm]

private lemma prod_range_mul (a m : ℕ) (f : ℕ → ℕ) :
    (∏ t ∈ Finset.range (a * m), f t) =
      ∏ q ∈ Finset.range a, ∏ r ∈ Finset.range m, f (q * m + r) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, Finset.prod_range_add, ih, Finset.prod_range_succ]

private lemma prod_deltaSlotFactor_eq_deltaFactor (p : ThreeDMHypergraph × ThreeDMHypergraph) :
    (∏ t ∈ Finset.range ((4 * joinSize p.1.k p.2.k + 1) *
        (joinHypergraph p.1.edges p.2.edges).card), deltaSlotFactor p t) =
      deltaFactor (joinHypergraph p.1.edges p.2.edges) := by
  set u := joinSize p.1.k p.2.k
  set J := joinHypergraph p.1.edges p.2.edges
  set m := J.card
  have hm : 0 < m := Finset.card_pos.mpr ⟨joinFirstEdge p.1.k p.2.k,
    joinFirstEdge_mem_joinHypergraph p.1.edges p.2.edges⟩
  rw [prod_range_mul (4 * u + 1) m]
  have hslot : ∀ q r, r < m →
      deltaSlotFactor p (q * m + r) =
        if decide (r + 1 ≤
          (if decide (q = 0) then m else vertexMultNat p ((q - 1) / 4) ((q - 1) % 4) - 1))
        then r + 1 else 1 := fun q r hr ↦ by
    simp only [deltaSlotFactor]
    rw [show (q * m + r) / m = q by
          rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hr, add_zero],
      show (q * m + r) % m = r by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]]
  have houter : (∏ q ∈ Finset.range (4 * u + 1),
      ∏ r ∈ Finset.range m, deltaSlotFactor p (q * m + r)) =
      m.factorial *
        ∏ q ∈ Finset.range (4 * u), (vertexMultNat p (q / 4) (q % 4) - 1).factorial := by
    rw [Finset.prod_range_succ']
    have h0 : (∏ r ∈ Finset.range m, deltaSlotFactor p (0 * m + r)) = m.factorial := by
      have hc : (∏ r ∈ Finset.range m, deltaSlotFactor p (0 * m + r)) =
          ∏ r ∈ Finset.range m, if decide (r + 1 ≤ m) then r + 1 else 1 :=
        Finset.prod_congr rfl fun r hr ↦ by rw [hslot 0 r (Finset.mem_range.mp hr)]; simp
      rw [hc, prod_factorial_step m m le_rfl]
    rw [h0, mul_comm]; congr 1
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    have hqlt : q < 4 * u := Finset.mem_range.mp hq
    have hc : (∏ r ∈ Finset.range m, deltaSlotFactor p ((q + 1) * m + r)) =
        ∏ r ∈ Finset.range m,
          if decide (r + 1 ≤ vertexMultNat p (q / 4) (q % 4) - 1) then r + 1 else 1 :=
      Finset.prod_congr rfl fun r hr ↦ by rw [hslot (q + 1) r (Finset.mem_range.mp hr)]; simp
    rw [hc]
    have hle : vertexMultNat p (q / 4) (q % 4) - 1 ≤ m := by
      have hvm : vertexMultNat p (q / 4) (q % 4) =
          vertexMult J ⟨q / 4, by omega⟩ ⟨q % 4, Nat.mod_lt q (by decide)⟩ :=
        (vertexMult_join_eq_filter p ⟨q / 4, by omega⟩ ⟨q % 4, Nat.mod_lt q (by decide)⟩).symm
      rw [hvm, vertexMult_def]; exact Nat.le_trans (Nat.sub_le _ _) (Finset.card_filter_le _ _)
    exact prod_factorial_step m _ hle
  rw [houter, deltaFactor_def]; congr 1
  rw [show 4 * u = u * 4 by omega, prod_range_mul u 4, Fintype.prod_prod_type]
  symm
  refine Finset.prod_bij (fun (i : Fin u) _ ↦ i.1) (fun i _ ↦ Finset.mem_range.mpr i.2)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun i hi ↦ ⟨⟨i, Finset.mem_range.mp hi⟩, Finset.mem_univ _, rfl⟩)
    fun i _ ↦ ?_
  rw [Fin.prod_univ_four]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  have hv : ∀ (r : ℕ) (hr : r < 4),
      vertexMultNat p ((i.1 * 4 + r) / 4) ((i.1 * 4 + r) % 4) = vertexMult J i ⟨r, hr⟩ :=
    fun r hr ↦ by
      have hd : (i.1 * 4 + r) / 4 = i.1 := by omega
      have hm' : (i.1 * 4 + r) % 4 = r := by omega
      rw [hd, hm']; exact (vertexMult_join_eq_filter p i ⟨r, hr⟩).symm
  rw [hv 0 (by decide), hv 1 (by decide), hv 2 (by decide), hv 3 (by decide)]; rfl

private lemma pthreeDM_enc :
    ComputableInPolyTime encodeThreeDMHypergraph BoolListEnc encodeThreeDMHypergraph :=
  (computableInPolyTime_id BoolListEnc).reencode fun _ ↦ rfl

private lemma pthreeDM_k :
    ComputableInPolyTime encodeThreeDMHypergraph unaryUnit (fun E : ThreeDMHypergraph ↦ E.k) :=
  ((pthreeDM_enc.prodMk (pconst encodeThreeDMHypergraph unaryUnit 0)).comp
    computableInPolyTime_nthUnaryTok).of_eq fun E ↦ by
      dsimp only [Function.comp_apply]
      rw [encodeThreeDMHypergraph_def, nthUnaryTok_encodeUnaryToken_append]

private lemma pinPadThreeD {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fE : α → ThreeDMHypergraph} {fx fy fz : α → ℕ}
    (hE : ComputableInPolyTime ea encodeThreeDMHypergraph fE)
    (hx : ComputableInPolyTime ea unaryUnit fx)
    (hy : ComputableInPolyTime ea unaryUnit fy) (hz : ComputableInPolyTime ea unaryUnit fz) :
    ComputableInPolyTime ea encodeBool (fun a ↦ inPadThreeD (fE a) (fx a) (fy a) (fz a)) := by
  have hk := hE.comp pthreeDM_k
  have hidx := padd (padd hk (pconst ea unaryUnit 1)) (padd (pmul (padd (pmul hx hk) hy) hk) hz)
  exact ((((plt hx hk).and (plt hy hk)).and (plt hz hk)).and
    (pgetD (hE.comp pthreeDM_enc) hidx)).or (((ple hk hx).and (peq hx hy)).and (peq hy hz))

private lemma pinJoinIdx :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeThreeDMHypergraph encodeThreeDMHypergraph) unaryUnit)
      encodeBool
      (fun q : (ThreeDMHypergraph × ThreeDMHypergraph) × ℕ ↦ inJoinIdx q.1 q.2) := by
  let enc :=
    encodeProdList (encodeProdList encodeThreeDMHypergraph encodeThreeDMHypergraph) unaryUnit
  have hE1 : ComputableInPolyTime enc encodeThreeDMHypergraph (fun q ↦ q.1.1) := pfst.comp pfst
  have hE2 : ComputableInPolyTime enc encodeThreeDMHypergraph (fun q ↦ q.1.2) := pfst.comp psnd
  have hu : ComputableInPolyTime enc unaryUnit (fun q ↦ joinSize q.1.1.k q.1.2.k) :=
    padd (pmax (hE1.comp pthreeDM_k) (hE2.comp pthreeDM_k)) (pconst enc unaryUnit 1)
  have hu2 := pmul hu hu; have hu3 := pmul hu2 hu
  have hw := pmod (pdiv psnd hu3) hu; have hx := pmod (pdiv psnd hu2) hu
  have hy := pmod (pdiv psnd hu) hu; have hz := pmod psnd hu
  exact (((peq hw hx).and (pinPadThreeD hE1 hx hy hz)).or
    ((peq hw (pmod (padd hx (pconst enc unaryUnit 1)) hu)).and
      (pinPadThreeD hE2 hx hy hz))).of_eq fun _ ↦ rfl

private lemma pquadCoordAt {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fu fidx fj : α → ℕ} (hu : ComputableInPolyTime ea unaryUnit fu)
    (hidx : ComputableInPolyTime ea unaryUnit fidx) (hj : ComputableInPolyTime ea unaryUnit fj) :
    ComputableInPolyTime ea unaryUnit (fun a ↦ quadCoordAt (fu a) (fidx a) (fj a)) := by
  have hu2 := pmul hu hu; have hu3 := pmul hu2 hu
  exact ComputableInPolyTime.ite (peq hj (pconst ea unaryUnit 0)) (pmod (pdiv hidx hu3) hu)
    (ComputableInPolyTime.ite (peq hj (pconst ea unaryUnit 1)) (pmod (pdiv hidx hu2) hu)
      (ComputableInPolyTime.ite (peq hj (pconst ea unaryUnit 2)) (pmod (pdiv hidx hu) hu)
        (pmod hidx hu)))

/-- Polynomial-time binary computation of `deltaFactor (joinHypergraph E₁.edges E₂.edges)` from
two `encodeThreeDMHypergraph`-encoded `ThreeDMHypergraph`s `(E₁, E₂)`. -/
theorem computableInPolyTime_deltaFactor_binary :
    ComputableInPolyTime
      (Computability.encodeProdList
        Computability.encodeThreeDMHypergraph Computability.encodeThreeDMHypergraph)
      Computability.encodeBinaryNat
      (fun p : Computability.ThreeDMHypergraph × Computability.ThreeDMHypergraph ↦
        deltaFactor (joinHypergraph p.1.edges p.2.edges)) := by
  let enc := encodeProdList encodeThreeDMHypergraph encodeThreeDMHypergraph
  have hu : ComputableInPolyTime enc unaryUnit (fun p ↦ joinSize p.1.k p.2.k) :=
    padd (pmax (pfst.comp pthreeDM_k) (psnd.comp pthreeDM_k)) (pconst enc unaryUnit 1)
  have hu4 : ComputableInPolyTime enc unaryUnit
      (fun p ↦ joinSize p.1.k p.2.k * joinSize p.1.k p.2.k *
        joinSize p.1.k p.2.k * joinSize p.1.k p.2.k) := pmul (pmul (pmul hu hu) hu) hu
  have hm : ComputableInPolyTime enc unaryUnit
      (fun p ↦ (joinHypergraph p.1.edges p.2.edges).card) :=
    (hu4.count_lt pinJoinIdx).of_eq fun p ↦ (joinHypergraph_card_eq_filter p).symm
  have hvm : ComputableInPolyTime
      (encodeProdList (encodeProdList enc unaryUnit) unaryUnit) unaryUnit
      (fun q : ((ThreeDMHypergraph × ThreeDMHypergraph) × ℕ) × ℕ ↦
        vertexMultNat q.1.1 q.1.2 q.2) := by
    let encQ := encodeProdList (encodeProdList enc unaryUnit) unaryUnit
    have hp : ComputableInPolyTime encQ enc (fun q ↦ q.1.1) := pfst.comp pfst
    have hi : ComputableInPolyTime encQ unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
    have hj : ComputableInPolyTime encQ unaryUnit (fun q ↦ q.2) := psnd
    exact (hp.comp hu4).count_lt
      ((((pfst.comp hp).prodMk psnd).comp pinJoinIdx).and
        (peq (pquadCoordAt ((pfst.comp hp).comp hu) psnd (pfst.comp hj)) (pfst.comp hi)))
  have hfac : ComputableInPolyTime (encodeProdList enc unaryUnit) unaryUnit
      (fun q : (ThreeDMHypergraph × ThreeDMHypergraph) × ℕ ↦ deltaSlotFactor q.1 q.2) := by
    let encT := encodeProdList enc unaryUnit
    have hmT : ComputableInPolyTime encT unaryUnit
        (fun q : (ThreeDMHypergraph × ThreeDMHypergraph) × ℕ ↦
          (joinHypergraph q.1.1.edges q.1.2.edges).card) := pfst.comp hm
    have hslot := pdiv psnd hmT
    have hstep := padd (pmod psnd hmT) (pconst encT unaryUnit 1)
    have hsm1 := psub hslot (pconst encT unaryUnit 1)
    have hcap := ComputableInPolyTime.ite (peq hslot (pconst encT unaryUnit 0)) hmT
      (psub (((pfst.prodMk (pdiv hsm1 (pconst encT unaryUnit 4))).prodMk
        (pmod hsm1 (pconst encT unaryUnit 4))).comp hvm) (pconst encT unaryUnit 1))
    exact ComputableInPolyTime.ite (ple hstep hcap) hstep (pconst encT unaryUnit 1)
  have hstepP : ComputableInPolyTime (encodeProdList (encodeProdList enc unaryUnit) BoolListEnc)
      BoolListEnc deltaIterStep := (psnd.prodMk (pfst.comp hfac)).comp pbinMulSmall
  have hbound : ComputableInPolyTime enc unaryUnit
      (fun p ↦ (4 * joinSize p.1.k p.2.k + 1) * (joinHypergraph p.1.edges p.2.edges).card) :=
    pmul (padd (pmul (pconst enc unaryUnit 4) hu) (pconst enc unaryUnit 1)) hm
  let S : Polynomial ℕ :=
    (Polynomial.X + Polynomial.C 1) ^ 8 * (Polynomial.C 4 * Polynomial.X + Polynomial.C 5) +
      Polynomial.C 1
  have hiter : ComputableInPolyTime enc BoolListEnc
      (fun p ↦ iterUnary deltaIterStep (fun _ ↦ [true]) p
        ((4 * joinSize p.1.k p.2.k + 1) * (joinHypergraph p.1.edges p.2.edges).card)) := by
    refine hbound.iterate_unary (pconst enc BoolListEnc [true]) hstepP S fun p t ht ↦ ?_
    rw [iterUnary_deltaIterStep]
    set u := joinSize p.1.k p.2.k
    set m := (joinHypergraph p.1.edges p.2.edges).card
    set L := (enc p).length
    have hL1 : p.1.k ≤ L := by
      have := k_le_length_encodeThreeDM p.1; simp only [L, enc, length_encodeProdList]; omega
    have hL2 : p.2.k ≤ L := by
      have := k_le_length_encodeThreeDM p.2; simp only [L, enc, length_encodeProdList]; omega
    have huL : u ≤ L + 1 := by simp only [u, joinSize_def]; omega
    have hm_le_u4 : m ≤ u ^ 4 := by
      have hcard := Finset.card_le_univ (joinHypergraph p.1.edges p.2.edges)
      have hcf : Fintype.card (Fin u × Fin u × Fin u × Fin u) = u ^ 4 := by
        simp [Fintype.card_prod, Fintype.card_fin]; ring
      exact hcard.trans hcf.le
    have hmL : m ≤ (L + 1) ^ 4 := le_trans hm_le_u4 (Nat.pow_le_pow_left huL 4)
    have hfac_le : ∀ s, deltaSlotFactor p s ≤ m := fun s ↦ by
      simp only [deltaSlotFactor]
      have hm_pos : 0 < m := Finset.card_pos.mpr ⟨joinFirstEdge p.1.k p.2.k,
        joinFirstEdge_mem_joinHypergraph p.1.edges p.2.edges⟩
      have hs_le : s % m + 1 ≤ m := Nat.succ_le_of_lt (Nat.mod_lt s hm_pos)
      split_ifs <;> omega
    have hprod_le : (∏ s ∈ Finset.range t, deltaSlotFactor p s) ≤ m ^ t := by
      calc (∏ s ∈ Finset.range t, deltaSlotFactor p s)
          ≤ ∏ _s ∈ Finset.range t, m := Finset.prod_le_prod fun s _ ↦ hfac_le s
        _ = m ^ t := by simp
    have hlt_pow : (∏ s ∈ Finset.range t, deltaSlotFactor p s) < 2 ^ (m * t + 1) := by
      calc (∏ s ∈ Finset.range t, deltaSlotFactor p s)
          ≤ m ^ t := hprod_le
        _ ≤ (2 ^ m) ^ t := Nat.pow_le_pow_left (le_of_lt Nat.lt_two_pow_self) t
        _ = 2 ^ (m * t) := (pow_mul 2 m t).symm
        _ < 2 ^ (m * t + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
    have hlen_le := length_encodeBinaryNat_le_of_lt_two_pow hlt_pow
    have hmt : m * t + 1 ≤ S.eval L := by
      have ht_le : t ≤ (4 * L + 5) * (L + 1) ^ 4 := by
        calc t ≤ (4 * u + 1) * m := ht
          _ ≤ (4 * (L + 1) + 1) * (L + 1) ^ 4 := Nat.mul_le_mul (by omega) hmL
          _ = (4 * L + 5) * (L + 1) ^ 4 := by ring
      have hmt_le : m * t ≤ (L + 1) ^ 8 * (4 * L + 5) := by
        calc m * t ≤ (L + 1) ^ 4 * ((4 * L + 5) * (L + 1) ^ 4) := Nat.mul_le_mul hmL ht_le
          _ = (L + 1) ^ 8 * (4 * L + 5) := by ring
      simp only [S, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C]
      omega
    exact le_trans hlen_le hmt
  rcases computableInPolyTime_iff.mp hiter with ⟨M⟩
  refine computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun p ↦ ?_ }⟩
  have hout := M.outputsFun p
  have heq : iterUnary deltaIterStep (fun _ ↦ [true]) p
      ((4 * joinSize p.1.k p.2.k + 1) * (joinHypergraph p.1.edges p.2.edges).card) =
      encodeBinaryNat (deltaFactor (joinHypergraph p.1.edges p.2.edges)) := by
    rw [iterUnary_deltaIterStep, prod_deltaSlotFactor_eq_deltaFactor]
  rw [← heq]; exact hout

end DeltaFactorBinary

end Papers.arxiv_2207_05423
