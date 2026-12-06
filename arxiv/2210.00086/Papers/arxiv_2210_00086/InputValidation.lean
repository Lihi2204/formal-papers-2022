module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Mandel, Alexander Ushakov, "The
   Diophantine problem for systems of algebraic equations with exponents", arXiv:2210.00086,
   https://arxiv.org/abs/2210.00086, DOI: https://doi.org/10.1016/j.jalgebra.2023.08.025.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.IntPolyIrreducibility
public import Papers.arxiv_2210_00086.EvalPolyTime

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Syntactic Input Validation (`arXiv:2210.00086`, §1.2 & §5)

This module constructs the deterministic polynomial-time structural validator for raw binary
encodings `encodeRawExpSystem : RawExpSystemInput → List Bool` under standard Lean axioms alone
(`propext`, `Classical.choice`, `Quot.sound`), with zero new megatheorems:

1. **Stein binary coprimality (`steinIsCoprime`, `computableInPolyTime_steinIsCoprime`)**:
   tests `Nat.Coprime a b` on `encodeBinaryNat × encodeBinaryNat` in polynomial time using only
   parity (`headD`), binary halving (`tail`), comparison, and subtraction.
2. **Algebraic `0` / `1` base exclusion (`primitiveMinpoly_eval_int_eq_zero_iff`)**: proves that
   for `cs ∈ primitiveMinpolyCoeffListSet` encoding `TauCeti.primitiveMinpoly α`, `α = 0` iff
   `cs.getD 0 0 = 0` and `α = 1` iff `cs.sum = 0`.
3. **Round-trip bitstring validator (`isWellFormedSysBytes`, `isWellFormedFixedBaseBytes`)**:
   decides canonical framing, non-zero/non-one base conditions, positive reduced rational pairs,
   and exact `encodeRawExpSystem` round-trip equality in polynomial time.
-/

public section

namespace Papers.arxiv_2210_00086

open Computability Polynomial PaperLib.Computability

section InputValCombinators
local notation "CPT" => ComputableInPolyTime
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] : CPT (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] : CPT (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) : CPT ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : CPT ea unaryUnit f) (hg : CPT ea unaryUnit g) :
    CPT ea unaryUnit (fun x ↦ f x + g x) := (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma psub {f g : α → ℕ} (hf : CPT ea unaryUnit f) (hg : CPT ea unaryUnit g) :
    CPT ea unaryUnit (fun x ↦ f x - g x) := (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma peq {f g : α → ℕ} (hf : CPT ea unaryUnit f) (hg : CPT ea unaryUnit g) :
    CPT ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma ple {f g : α → ℕ} (hf : CPT ea unaryUnit f) (hg : CPT ea unaryUnit g) :
    CPT ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plen {f : α → List Bool} (hf : CPT ea id f) :
    CPT ea unaryUnit (fun x ↦ (f x).length) :=
  hf.comp (computableInPolyTime_length (id : List Bool → List Bool))
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : CPT ea id f) (hg : CPT ea unaryUnit g) :
    CPT ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma papp {f g : α → List Bool} (hf : CPT ea id f) (hg : CPT ea id g) :
    CPT ea id (fun x ↦ f x ++ g x) := (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma pbint_eq {f g : α → ℤ} (hf : CPT ea encodeBinaryInt f)
    (hg : CPT ea encodeBinaryInt g) : CPT ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binaryInt_eq
private lemma pbint_lt {f g : α → ℤ} (hf : CPT ea encodeBinaryInt f)
    (hg : CPT ea encodeBinaryInt g) : CPT ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binaryInt_lt
private lemma pbint_le {f g : α → ℤ} (hf : CPT ea encodeBinaryInt f)
    (hg : CPT ea encodeBinaryInt g) : CPT ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binaryInt_le
private lemma pbintL_len {f : α → List ℤ} (hf : CPT ea encodeBinaryIntList f) :
    CPT ea unaryUnit (fun x ↦ (f x).length) := hf.comp computableInPolyTime_binaryIntList_length
private lemma pbintL_getD {f : α → List ℤ} {g : α → ℕ} (hf : CPT ea encodeBinaryIntList f)
    (hg : CPT ea unaryUnit g) : CPT ea encodeBinaryInt (fun x ↦ (f x).getD (g x) 0) :=
  (hf.prodMk hg).comp computableInPolyTime_binaryIntList_getD
private lemma pbnat_eq {f g : α → ℕ} (hf : CPT ea encodeBinaryNat f)
    (hg : CPT ea encodeBinaryNat g) : CPT ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binaryNat_eq
private lemma pbnat_le {f g : α → ℕ} (hf : CPT ea encodeBinaryNat f)
    (hg : CPT ea encodeBinaryNat g) : CPT ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binaryNat_le
private lemma pbnat_add {f g : α → ℕ} (hf : CPT ea encodeBinaryNat f)
    (hg : CPT ea encodeBinaryNat g) : CPT ea encodeBinaryNat (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_binaryNat_add
private lemma pbnat_sub {f g : α → ℕ} (hf : CPT ea encodeBinaryNat f)
    (hg : CPT ea encodeBinaryNat g) : CPT ea encodeBinaryNat (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_binaryNat_sub
private lemma to_raw {f : α → β} (hf : CPT ea eb f) :
    CPT ea (id : List βΓ → List βΓ) (fun x ↦ eb (f x)) := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun a ↦ M.outputsFun a }⟩
private lemma of_raw {f : α → β}
    (hf : CPT ea (id : List βΓ → List βΓ) (fun x ↦ eb (f x))) : CPT ea eb f := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun a ↦ M.outputsFun a }⟩
private lemma pIntSingle [Finite αΓ] {f : α → ℤ} (hf : CPT ea encodeBinaryInt f) :
    CPT ea (id : List Bool → List Bool) (fun x ↦ encodeBinaryIntList [f x]) :=
  to_raw ((computableInPolyTime_build_intList (pconst 1) (pfst.comp hf)).of_eq fun _ ↦ rfl)
end InputValCombinators

/-! ### Section 1: Stein Binary Coprimality in Polynomial Time -/

private lemma computableInPolyTime_binaryNat_isOdd :
    ComputableInPolyTime encodeBinaryNat encodeBool (fun n ↦ decide (n % 2 = 1)) :=
  ((to_raw (computableInPolyTime_id encodeBinaryNat)).comp computableInPolyTime_list_headD).of_eq
    fun n ↦ by
      dsimp only [Function.comp_apply, id_eq]
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · rw [encodeBinaryNat_eq_cons hn]; rfl

private lemma computableInPolyTime_binaryNat_div2 :
    ComputableInPolyTime encodeBinaryNat encodeBinaryNat (fun n ↦ n / 2) :=
  of_raw (((to_raw (computableInPolyTime_id encodeBinaryNat)).comp
    computableInPolyTime_list_tail).of_eq fun n ↦ by
      dsimp only [Function.comp_apply, id_eq]
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · rw [encodeBinaryNat_eq_cons hn]; rfl)

private def steinStep (p : ℕ × ℕ) : ℕ × ℕ :=
  let a := p.1; let b := p.2
  if a = 0 ∨ b = 0 then p
  else if a % 2 ≠ 1 ∧ b % 2 ≠ 1 then (0, 0)
  else if a % 2 ≠ 1 then (a / 2, b)
  else if b % 2 ≠ 1 then (a, b / 2)
  else if a ≤ b then (a, (b - a) / 2)
  else ((a - b) / 2, b)

private def steinIter (p : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => p
  | t + 1 => steinStep (steinIter p t)

/-- Binary coprimality test via Stein's shift-and-subtract algorithm. -/
def steinIsCoprime (a b : ℕ) : Bool :=
  let q := steinIter (a, b) ((encodeBinaryNat a).length + (encodeBinaryNat b).length)
  decide (q.1 + q.2 = 1)

private lemma coprime_two_of_odd {b : ℕ} (hb : b % 2 = 1) : Nat.Coprime 2 b := by
  rw [Nat.Coprime]
  have h1 : Nat.gcd 2 b ∣ 2 := Nat.gcd_dvd_left 2 b
  have h2 : Nat.gcd 2 b ∣ b := Nat.gcd_dvd_right 2 b
  have hle : Nat.gcd 2 b ≤ 2 := Nat.le_of_dvd (by decide) h1
  have hpos : 0 < Nat.gcd 2 b := Nat.gcd_pos_of_pos_left b (by decide)
  rcases (show Nat.gcd 2 b = 1 ∨ Nat.gcd 2 b = 2 by omega) with h | h
  · exact h
  · rw [h] at h2; omega

private lemma coprime_div2_of_even_odd {a b : ℕ} (ha : a % 2 ≠ 1) (hb : b % 2 = 1) :
    Nat.Coprime (a / 2) b ↔ Nat.Coprime a b := by
  have ha2 : a = 2 * (a / 2) := by omega
  conv_rhs => rw [ha2]
  rw [Nat.coprime_mul_iff_left, and_iff_right (coprime_two_of_odd hb)]

private lemma gcd_add_self_left (a m : ℕ) : Nat.gcd a (a + m) = Nat.gcd a m :=
  Nat.dvd_antisymm
    (Nat.dvd_gcd (Nat.gcd_dvd_left a (a + m))
      ((Nat.dvd_add_right (Nat.gcd_dvd_left a (a + m))).mp (Nat.gcd_dvd_right a (a + m))))
    (Nat.dvd_gcd (Nat.gcd_dvd_left a m)
      (Nat.dvd_add (Nat.gcd_dvd_left a m) (Nat.gcd_dvd_right a m)))

private lemma steinStep_coprime_iff (p : ℕ × ℕ) :
    Nat.Coprime (steinStep p).1 (steinStep p).2 ↔ Nat.Coprime p.1 p.2 := by
  rcases p with ⟨a, b⟩
  dsimp only [steinStep]
  split_ifs with h0 h1 h2 h3 h4
  · rfl
  · simp only [Nat.coprime_zero_left, zero_ne_one, false_iff]
    exact Nat.not_coprime_of_dvd_of_dvd (d := 2) (by decide) (by omega) (by omega)
  · exact coprime_div2_of_even_odd h2 (by omega)
  · rw [Nat.coprime_comm, coprime_div2_of_even_odd h3 (by omega), Nat.coprime_comm]
  · have ha : a % 2 = 1 := by omega
    have hb_eq : b = a + 2 * ((b - a) / 2) := by omega
    have hgcd : Nat.Coprime a b ↔ Nat.Coprime a (2 * ((b - a) / 2)) := by
      conv_lhs => rw [hb_eq]
      simp only [Nat.Coprime, gcd_add_self_left]
    rw [hgcd, Nat.coprime_mul_iff_right, and_iff_right (coprime_two_of_odd ha).symm]
  · have hb : b % 2 = 1 := by omega
    have ha_eq : a = b + 2 * ((a - b) / 2) := by omega
    have hgcd : Nat.Coprime a b ↔ Nat.Coprime (2 * ((a - b) / 2)) b := by
      conv_lhs => rw [ha_eq]
      rw [Nat.coprime_comm, Nat.Coprime, gcd_add_self_left, ← Nat.Coprime, Nat.coprime_comm]
    rw [hgcd, Nat.coprime_mul_iff_left, and_iff_right (coprime_two_of_odd hb)]

private def steinMeasure (p : ℕ × ℕ) : ℕ :=
  if p.1 = 0 ∨ p.2 = 0 then 0 else (encodeBinaryNat p.1).length + (encodeBinaryNat p.2).length

private lemma length_encodeBinaryNat_mono {x y : ℕ} (h : x ≤ y) :
    (encodeBinaryNat x).length ≤ (encodeBinaryNat y).length :=
  length_encodeBinaryNat_le_of_lt_two_pow x _
    (lt_of_le_of_lt h (lt_two_pow_length_encodeBinaryNat y))

private lemma steinMeasure_step (p : ℕ × ℕ) :
    steinMeasure (steinStep p) ≤ steinMeasure p - 1 := by
  rcases p with ⟨a, b⟩
  by_cases h0 : a = 0 ∨ b = 0
  · simp [steinStep, steinMeasure, h0]
  push Not at h0; obtain ⟨ha0, hb0⟩ := h0
  have hal : (encodeBinaryNat a).length = (encodeBinaryNat (a / 2)).length + 1 := by
    rw [encodeBinaryNat_eq_cons ha0, List.length_cons]
  have hbl : (encodeBinaryNat b).length = (encodeBinaryNat (b / 2)).length + 1 := by
    rw [encodeBinaryNat_eq_cons hb0, List.length_cons]
  have hmeas : steinMeasure (a, b) = (encodeBinaryNat a).length + (encodeBinaryNat b).length := by
    simp [steinMeasure, ha0, hb0]
  rw [hmeas]
  dsimp only [steinStep]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by simp [ha0, hb0])]
  split_ifs with h1 h2 h3 h4
  · simp [steinMeasure]
  · dsimp only [steinMeasure]; split_ifs <;> omega
  · dsimp only [steinMeasure]; split_ifs <;> omega
  · have hle := length_encodeBinaryNat_mono (show (b - a) / 2 ≤ b / 2 by omega)
    dsimp only [steinMeasure]; split_ifs <;> omega
  · have hle := length_encodeBinaryNat_mono (show (a - b) / 2 ≤ a / 2 by omega)
    dsimp only [steinMeasure]; split_ifs <;> omega

private lemma steinIter_props (p : ℕ × ℕ) (t : ℕ) :
    (Nat.Coprime (steinIter p t).1 (steinIter p t).2 ↔ Nat.Coprime p.1 p.2) ∧
      steinMeasure (steinIter p t) ≤ steinMeasure p - t ∧
      (steinIter p t).1 ≤ p.1 ∧ (steinIter p t).2 ≤ p.2 := by
  induction t with
  | zero => simp [steinIter]
  | succ t ih =>
    obtain ⟨hcop, hm, h1, h2⟩ := ih
    rw [steinIter]
    refine ⟨(steinStep_coprime_iff _).trans hcop, (steinMeasure_step _).trans (by omega), ?_⟩
    have hs : (steinStep (steinIter p t)).1 ≤ (steinIter p t).1 ∧
        (steinStep (steinIter p t)).2 ≤ (steinIter p t).2 := by
      dsimp only [steinStep]; split_ifs <;> exact ⟨by omega, by omega⟩
    exact ⟨hs.1.trans h1, hs.2.trans h2⟩

/-- Exactness of `steinIsCoprime`: `steinIsCoprime a b = true ↔ Nat.Coprime a b`. -/
theorem steinIsCoprime_eq_true_iff (a b : ℕ) : steinIsCoprime a b = true ↔ Nat.Coprime a b := by
  let N := (encodeBinaryNat a).length + (encodeBinaryNat b).length
  obtain ⟨hcop, hm, _, _⟩ := steinIter_props (a, b) N
  have hm_le : steinMeasure (a, b) ≤ N := by dsimp only [steinMeasure, N]; split_ifs <;> omega
  have hm0 : steinMeasure (steinIter (a, b) N) = 0 := by omega
  set q := steinIter (a, b) N
  have hq0 : q.1 = 0 ∨ q.2 = 0 := by
    by_contra hne; push Not at hne
    simp only [steinMeasure, hne.1, hne.2, or_self, ↓reduceIte] at hm0
    have hpos : 0 < (encodeBinaryNat q.1).length :=
      Nat.pos_of_ne_zero (mt (length_encodeBinaryNat_eq_zero_iff q.1).mp hne.1)
    omega
  rw [steinIsCoprime, decide_eq_true_eq, ← hcop]
  rcases hq0 with h1 | h2
  · rw [h1, zero_add, Nat.coprime_zero_left]
  · rw [h2, add_zero, Nat.coprime_zero_right]

/-- `steinIsCoprime` is computable in deterministic polynomial time on `encodeBinaryNat` pairs. -/
theorem computableInPolyTime_steinIsCoprime :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBool
      (fun p ↦ steinIsCoprime p.1 p.2) := by
  let enc := encodeProdList encodeBinaryNat encodeBinaryNat
  let encS := encodeProdList (encodeProdList enc unaryUnit) encodeBinaryIntList
  let F : ℕ × ℕ → ℕ → List ℤ := fun p t ↦ [(steinIter p t).1, (steinIter p t).2]
  let stepL : ((ℕ × ℕ) × ℕ) × List ℤ → List ℤ := fun r ↦
    let q := steinStep ((r.2.getD 0 0).natAbs, (r.2.getD 1 0).natAbs)
    [(q.1 : ℤ), (q.2 : ℤ)]
  have hpairInt : ∀ {γ γΓ : Type} [Finite γΓ] {eγ : γ → List γΓ} {f g : γ → ℕ},
      ComputableInPolyTime eγ encodeBinaryNat f → ComputableInPolyTime eγ encodeBinaryNat g →
      ComputableInPolyTime eγ encodeBinaryIntList (fun x ↦ [(f x : ℤ), (g x : ℤ)]) :=
    fun hf hg ↦ of_raw ((papp (pIntSingle (hf.comp computableInPolyTime_int_ofNat))
      (pIntSingle (hg.comp computableInPolyTime_int_ofNat))).of_eq fun _ ↦ by
        rw [← encodeBinaryIntList_append]; rfl)
  have haS : ComputableInPolyTime encS encodeBinaryNat (fun r ↦ (r.2.getD 0 0).natAbs) :=
    (pbintL_getD psnd (pconst 0)).comp computableInPolyTime_int_natAbs
  have hbS : ComputableInPolyTime encS encodeBinaryNat (fun r ↦ (r.2.getD 1 0).natAbs) :=
    (pbintL_getD psnd (pconst 1)).comp computableInPolyTime_int_natAbs
  have ha0 := pbnat_eq haS (pconst 0); have hb0 := pbnat_eq hbS (pconst 0)
  have haEven := (haS.comp computableInPolyTime_binaryNat_isOdd).not
  have hbEven := (hbS.comp computableInPolyTime_binaryNat_isOdd).not
  have haDiv := haS.comp computableInPolyTime_binaryNat_div2
  have hbDiv := hbS.comp computableInPolyTime_binaryNat_div2
  have hstep : ComputableInPolyTime encS encodeBinaryIntList stepL :=
    (ComputableInPolyTime.ite (ha0.or hb0) (hpairInt haS hbS)
      (ComputableInPolyTime.ite (haEven.and hbEven) (hpairInt (pconst 0) (pconst 0))
        (ComputableInPolyTime.ite haEven (hpairInt haDiv hbS)
          (ComputableInPolyTime.ite hbEven (hpairInt haS hbDiv)
            (ComputableInPolyTime.ite (pbnat_le haS hbS)
              (hpairInt haS ((pbnat_sub hbS haS).comp computableInPolyTime_binaryNat_div2))
              (hpairInt ((pbnat_sub haS hbS).comp
                computableInPolyTime_binaryNat_div2) hbS)))))).of_eq
      fun ⟨_, _⟩ ↦ by
        dsimp only [stepL, steinStep, Function.comp_apply]
        simp only [Ne, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
          decide_eq_false_iff_not]
        split_ifs <;> rfl
  have hbound := padd (pfst.comp computableInPolyTime_binaryNat_bitLen)
    (psnd.comp computableInPolyTime_binaryNat_bitLen)
  let S : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + Polynomial.C 12
  have hiter := computableInPolyTime_iterate_binaryIntList F (fun _ ↦ rfl)
    (fun p t ↦ by simp [F, steinIter, stepL]) hbound (hpairInt pfst psnd) hstep S
    fun ⟨a, b⟩ j _ ↦ by
      obtain ⟨_, _, h1, h2⟩ := steinIter_props (a, b) j
      have hl1 : (encodeBinaryNat (steinIter (a, b) j).1).length ≤ (encodeBinaryNat a).length :=
        length_encodeBinaryNat_mono h1
      have hl2 : (encodeBinaryNat (steinIter (a, b) j).2).length ≤ (encodeBinaryNat b).length :=
        length_encodeBinaryNat_mono h2
      have hlen_p : (enc (a, b)).length = (encodeBinaryNat a).length + (encodeBinaryNat b).length :=
        length_encodeProdList _ _ _
      rw [hlen_p]
      simp only [F, encodeBinaryIntList_cons, encodeBinaryIntList_nil, List.append_assoc,
        List.length_append, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul,
        List.length_cons, List.length_nil, length_encodeBinaryInt, Int.natAbs_natCast, S,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      omega
  have hq1 := (pbintL_getD hiter (pconst 0)).comp computableInPolyTime_int_natAbs
  have hq2 := (pbintL_getD hiter (pconst 1)).comp computableInPolyTime_int_natAbs
  exact (pbnat_eq (pbnat_add hq1 hq2) (pconst 1)).of_eq fun ⟨a, b⟩ ↦ by
    simp [F, steinIsCoprime]

/-! ### Section 2: Algebraic `0` and `1` Base Exclusion -/

private lemma aeval_intCast_eq {K : Type*} [CommRing K] (Q : ℤ[X]) (r : ℤ) :
    aeval (r : K) Q = ((Q.eval r : ℤ) : K) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, eval_add, hp, hq]
  | monomial n a => simp [eval_monomial]

private lemma eval_zero_ofCoeffList (cs : List ℤ) : (ofCoeffList cs).eval 0 = cs.getD 0 0 := by
  cases cs with
  | nil => simp
  | cons c cs => simp [ofCoeffList_cons]

private lemma eval_one_ofCoeffList (cs : List ℤ) : (ofCoeffList cs).eval 1 = cs.sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [ofCoeffList_cons, eval_add, eval_C, eval_mul, eval_X, one_mul, ih, List.sum_cons]

/-- For every `α : AlgebraicClosure ℚ` and integer `r : ℤ`,
`(TauCeti.primitiveMinpoly α).eval r = 0` if and only if `α = (r : AlgebraicClosure ℚ)`. -/
theorem primitiveMinpoly_eval_int_eq_zero_iff (α : AlgebraicClosure ℚ) (r : ℤ) :
    (TauCeti.primitiveMinpoly α).eval r = 0 ↔ α = (r : AlgebraicClosure ℚ) := by
  set P := TauCeti.primitiveMinpoly α
  have halg : IsAlgebraic ℚ α := Algebra.IsAlgebraic.isAlgebraic α
  constructor
  · intro heval
    rcases dvd_iff_isRoot.mpr heval with ⟨Q, hPQ⟩
    have hnotU : ¬IsUnit (X - C r : ℤ[X]) := fun hu ↦
      not_isUnit_zero (by simpa using hu.map (evalRingHom r) : IsUnit (0 : ℤ))
    have hUQ : IsUnit Q := ((TauCeti.irreducible_primitiveMinpoly halg).isUnit_or_isUnit hPQ
      ).resolve_left hnotU
    have haev : aeval α P = 0 := TauCeti.aeval_primitiveMinpoly halg
    rw [hPQ, map_mul, map_sub, aeval_X, aeval_C, eq_intCast] at haev
    exact sub_eq_zero.mp ((mul_eq_zero.mp haev).resolve_right (hUQ.map (aeval α)).ne_zero)
  · rintro rfl
    have haev : aeval (r : AlgebraicClosure ℚ) P = 0 := TauCeti.aeval_primitiveMinpoly halg
    have haev' : ((P.eval r : ℤ) : AlgebraicClosure ℚ) = 0 :=
      (aeval_intCast_eq P r).symm.trans haev
    exact_mod_cast haev'

/-! ### Section 3: Candidate Reconstruction & Round-Trip Validation -/

/-- Reconstruct the candidate `RawExpSystemInput` extracted from a decoded integer list `xs`. -/
def candRawInput (xs : List ℤ) : RawExpSystemInput where
  numEqs := rawNumEqs xs
  numVars := (xs.getD 1 0).toNat
  basePolyCoeffs := (List.range (rawNumEqs xs)).map (rawBasePolySlice xs)
  lhsCoords := (List.range (rawNumEqs xs)).map fun i ↦
    (List.range (rawNumVarsClamped xs)).map fun j ↦
      (List.range ((rawBasePolySlice xs i).length - 1)).map fun h ↦
        (rawLhsCoordNum xs i j h, rawLhsCoordDen xs i j h)
  rhsCoords := (List.range (rawNumEqs xs)).map fun i ↦
    (List.range ((rawBasePolySlice xs i).length - 1)).map fun h ↦
      (rawRhsCoordNum xs i h, rawRhsCoordDen xs i h)

private lemma map_finRange_val (n : ℕ) : (List.finRange n).map Fin.val = List.range n :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp

private lemma map_range_eq_map_finRange {α : Type*} (n : ℕ) (g : ℕ → α) (f : Fin n → α)
    (h : ∀ i : Fin n, g i.1 = f i) :
    (List.range n).map g = (List.finRange n).map f := by
  rw [← map_finRange_val n, List.map_map]
  exact List.map_congr_left fun i _ ↦ h i

/-- On any valid encoding `inp.Encodes E`, `candRawInput inp.toIntList = inp`. -/
theorem candRawInput_eq_of_encodes {s k : ℕ} {E : ExpSystem s k} {inp : RawExpSystemInput}
    (henc : inp.Encodes E) : candRawInput inp.toIntList = inp := by
  have henc' := henc
  rcases henc with ⟨hs_eq, hk_eq, hbase, hlhs, hrhs⟩
  have hnumEqs : rawNumEqs inp.toIntList = inp.numEqs :=
    (rawNumEqs_eq_of_encodes henc').trans hs_eq.symm
  have hx1 : (inp.toIntList.getD 1 0).toNat = inp.numVars := by
    change ((inp.numVars : ℤ)).toNat = inp.numVars; simp
  have hb_eq : (List.range (rawNumEqs inp.toIntList)).map (rawBasePolySlice inp.toIntList) =
      inp.basePolyCoeffs := by
    rw [rawNumEqs_eq_of_encodes henc', hbase]
    exact map_range_eq_map_finRange s _ _ (rawBasePolySlice_eq_of_encodes henc')
  have hl_eq : ((List.range (rawNumEqs inp.toIntList)).map fun i ↦
      (List.range (rawNumVarsClamped inp.toIntList)).map fun j ↦
        (List.range ((rawBasePolySlice inp.toIntList i).length - 1)).map fun h ↦
          (rawLhsCoordNum inp.toIntList i j h, rawLhsCoordDen inp.toIntList i j h)) =
      inp.lhsCoords := by
    rw [rawNumEqs_eq_of_encodes henc', hlhs]
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · simp
    · rw [rawNumVarsClamped_eq_of_encodes henc' hs_pos]
      refine map_range_eq_map_finRange s _ _ fun i ↦ ?_
      have hd_eq : (rawBasePolySlice inp.toIntList i.1).length - 1 =
          (minpoly ℚ (E.base i)).natDegree := by
        rw [rawBasePolySlice_eq_of_encodes henc' i, List.length_map, List.length_range,
          Nat.add_sub_cancel, TauCeti.natDegree_primitiveMinpoly]
      rw [hd_eq]
      exact map_range_eq_map_finRange k _ _ fun j ↦
        map_range_eq_map_finRange _ _ _ fun h ↦
          Prod.ext (rawLhsCoordNum_eq_of_encodes henc' i j h)
            (rawLhsCoordDen_eq_of_encodes henc' i j h)
  have hr_eq : ((List.range (rawNumEqs inp.toIntList)).map fun i ↦
      (List.range ((rawBasePolySlice inp.toIntList i).length - 1)).map fun h ↦
        (rawRhsCoordNum inp.toIntList i h, rawRhsCoordDen inp.toIntList i h)) =
      inp.rhsCoords := by
    rw [rawNumEqs_eq_of_encodes henc', hrhs]
    refine map_range_eq_map_finRange s _ _ fun i ↦ ?_
    have hd_eq : (rawBasePolySlice inp.toIntList i.1).length - 1 =
        (minpoly ℚ (E.base i)).natDegree := by
      rw [rawBasePolySlice_eq_of_encodes henc' i, List.length_map, List.length_range,
        Nat.add_sub_cancel, TauCeti.natDegree_primitiveMinpoly]
    rw [hd_eq]
    exact map_range_eq_map_finRange _ _ _ fun h ↦
      Prod.ext (rawRhsCoordNum_eq_of_encodes henc' i h)
        (rawRhsCoordDen_eq_of_encodes henc' i h)
  cases inp
  simp only [candRawInput, RawExpSystemInput.mk.injEq]
  exact ⟨hnumEqs, hx1, hb_eq, hl_eq, hr_eq⟩

private lemma encodeBinaryIntList_flatMap {α : Type*} (l : List α) (g : α → List ℤ) :
    encodeBinaryIntList (l.flatMap g) = l.flatMap (fun x ↦ encodeBinaryIntList (g x)) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, encodeBinaryIntList_append, ih]

private def listBoolEq (L₁ L₂ : List Bool) : Bool :=
  decide (L₁.length = L₂.length) &&
    (List.range L₁.length).all fun t ↦ decide (L₁.getD t false = L₂.getD t false)

private lemma listBoolEq_eq_true_iff (L₁ L₂ : List Bool) :
    listBoolEq L₁ L₂ = true ↔ L₁ = L₂ := by
  rw [listBoolEq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨fun ⟨hlen, hall⟩ ↦ List.ext_getElem hlen fun t ht1 ht2 ↦ ?_, fun h ↦ by simp [h]⟩
  have h := decide_eq_true_eq.mp (hall t (List.mem_range.mpr ht1))
  simpa [List.getD_eq_getElem?_getD, ht1, ht2] using h

private lemma computableInPolyTime_listBoolEq :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      encodeBool (fun p ↦ listBoolEq p.1 p.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  let encT := encodeProdList enc unaryUnit
  have h1 : ComputableInPolyTime enc id Prod.fst := pfst
  have h2 : ComputableInPolyTime enc id Prod.snd := psnd
  have hfT : ComputableInPolyTime encT enc Prod.fst := pfst
  have hb1 := pgetD (hfT.comp h1) psnd; have hb2 := pgetD (hfT.comp h2) psnd
  exact ((peq (plen h1) (plen h2)).and
    ((plen h1).forall_lt ((hb1.and hb2).or (hb1.not.and hb2.not)))).of_eq fun ⟨L₁, L₂⟩ ↦ by
      rw [listBoolEq]; congr 1
      refine congrArg (List.all (List.range L₁.length)) (funext fun t ↦ ?_)
      dsimp only [Function.comp_apply]
      cases L₁.getD t false <;> cases L₂.getD t false <;> rfl

/-- Re-encoding `candRawInput xs` via `encodeRawExpSystem` is computable in polynomial time. -/
theorem computableInPolyTime_encode_candRawInput :
    ComputableInPolyTime encodeBinaryIntList (id : List Bool → List Bool)
      (fun xs ↦ encodeRawExpSystem (candRawInput xs)) := by
  let enc := encodeBinaryIntList
  let encI := encodeProdList enc unaryUnit
  let encIJ := encodeProdList encI unaryUnit
  let encIJH := encodeProdList encIJ unaryUnit
  have u2z : ∀ {γ γΓ : Type} {eγ : γ → List γΓ} {f : γ → ℕ},
      ComputableInPolyTime eγ unaryUnit f →
      ComputableInPolyTime eγ encodeBinaryInt (fun x ↦ (f x : ℤ)) := fun hf ↦
    (hf.comp computableInPolyTime_unaryUnit_to_binaryNat).comp computableInPolyTime_int_ofNat
  have hs := computableInPolyTime_rawNumEqs
  have hkc := computableInPolyTime_rawNumVarsClamped
  have hx1 := pbintL_getD (computableInPolyTime_id enc) (pconst 1)
  have hkZ := ComputableInPolyTime.ite (pbint_lt hx1 (pconst 0)) (pconst 0) hx1
  have hsB := pIntSingle (u2z hs)
  have hbaseI : ComputableInPolyTime encI id (fun p ↦
      encodeBinaryIntList (((rawBasePolySlice p.1 p.2).length : ℤ) :: rawBasePolySlice p.1 p.2)) :=
    (papp (pIntSingle (u2z (pbintL_len computableInPolyTime_rawBasePolySlice)))
      (to_raw computableInPolyTime_rawBasePolySlice)).of_eq fun _ ↦ by
        simp only [encodeBinaryIntList_cons]
        simp [List.append_assoc]
  have hbaseAll := hs.build_flatMap_bool hbaseI
  have hdI := psub (pbintL_len computableInPolyTime_rawBasePolySlice) (pconst 1)
  have hdIJ := (pfst : ComputableInPolyTime encIJ encI Prod.fst).comp hdI
  have hlhsPair : ComputableInPolyTime encIJH id (fun q ↦
      encodeBinaryIntList [rawLhsCoordNum q.1.1.1 q.1.1.2 q.1.2 q.2,
        rawLhsCoordDen q.1.1.1 q.1.1.2 q.1.2 q.2]) :=
    (papp (pIntSingle computableInPolyTime_rawLhsCoordNum)
      (pIntSingle computableInPolyTime_rawLhsCoordDen)).of_eq fun _ ↦ by
        rw [← encodeBinaryIntList_append]; rfl
  have hlhsVec : ComputableInPolyTime encIJ id (fun p ↦
      encodeBinaryIntList ((((rawBasePolySlice p.1.1 p.1.2).length - 1 : ℕ) : ℤ) ::
        (List.range ((rawBasePolySlice p.1.1 p.1.2).length - 1)).flatMap fun h ↦
          [rawLhsCoordNum p.1.1 p.1.2 p.2 h, rawLhsCoordDen p.1.1 p.1.2 p.2 h])) :=
    (papp (pIntSingle (u2z hdIJ)) (hdIJ.build_flatMap_bool hlhsPair)).of_eq
      fun ⟨⟨xs, i⟩, j⟩ ↦ by
        dsimp only [Function.comp_apply]
        rw [← encodeBinaryIntList_flatMap, ← encodeBinaryIntList_append]; rfl
  have hkcI := (pfst : ComputableInPolyTime encI enc Prod.fst).comp hkc
  have hlhsRow : ComputableInPolyTime encI id (fun p ↦
      encodeBinaryIntList ((rawNumVarsClamped p.1 : ℤ) ::
        (List.range (rawNumVarsClamped p.1)).flatMap fun j ↦
          (((rawBasePolySlice p.1 p.2).length - 1 : ℕ) : ℤ) ::
            (List.range ((rawBasePolySlice p.1 p.2).length - 1)).flatMap fun h ↦
              [rawLhsCoordNum p.1 p.2 j h, rawLhsCoordDen p.1 p.2 j h])) :=
    (papp (pIntSingle (u2z hkcI)) (hkcI.build_flatMap_bool hlhsVec)).of_eq
      fun ⟨xs, i⟩ ↦ by
        dsimp only [Function.comp_apply]
        rw [← encodeBinaryIntList_flatMap, ← encodeBinaryIntList_append]; rfl
  have hlhsAll := hs.build_flatMap_bool hlhsRow
  have hrhsPair : ComputableInPolyTime encIJ id (fun q ↦
      encodeBinaryIntList [rawRhsCoordNum q.1.1 q.1.2 q.2, rawRhsCoordDen q.1.1 q.1.2 q.2]) :=
    (papp (pIntSingle computableInPolyTime_rawRhsCoordNum)
      (pIntSingle computableInPolyTime_rawRhsCoordDen)).of_eq fun _ ↦ by
        rw [← encodeBinaryIntList_append]; rfl
  have hrhsVec : ComputableInPolyTime encI id (fun p ↦
      encodeBinaryIntList ((((rawBasePolySlice p.1 p.2).length - 1 : ℕ) : ℤ) ::
        (List.range ((rawBasePolySlice p.1 p.2).length - 1)).flatMap fun h ↦
          [rawRhsCoordNum p.1 p.2 h, rawRhsCoordDen p.1 p.2 h])) :=
    (papp (pIntSingle (u2z hdI)) (hdI.build_flatMap_bool hrhsPair)).of_eq
      fun ⟨xs, i⟩ ↦ by
        dsimp only [Function.comp_apply]
        rw [← encodeBinaryIntList_flatMap, ← encodeBinaryIntList_append]; rfl
  have hrhsAll := hs.build_flatMap_bool hrhsVec
  have htoInt : ∀ inp : RawExpSystemInput, inp.toIntList =
      [(inp.numEqs : ℤ), (inp.numVars : ℤ), (inp.basePolyCoeffs.length : ℤ)] ++
        inp.basePolyCoeffs.flatMap (fun cs ↦ (cs.length : ℤ) :: cs) ++
        [(inp.lhsCoords.length : ℤ)] ++
        inp.lhsCoords.flatMap (fun row ↦ (row.length : ℤ) :: row.flatMap (fun vec ↦
          (vec.length : ℤ) :: vec.flatMap (fun p ↦ [p.1, p.2]))) ++
        [(inp.rhsCoords.length : ℤ)] ++
        inp.rhsCoords.flatMap (fun vec ↦
          (vec.length : ℤ) :: vec.flatMap (fun p ↦ [p.1, p.2])) := fun _ ↦ rfl
  exact (papp (papp (papp (papp (papp (papp (papp hsB (pIntSingle hkZ)) hsB) hbaseAll) hsB)
    hlhsAll) hsB) hrhsAll).of_eq fun xs ↦ by
      have hk_eq : (if xs.getD 1 0 < 0 then 0 else xs.getD 1 0) = ((xs.getD 1 0).toNat : ℤ) := by
        split_ifs <;> omega
      rw [encodeRawExpSystem_def, htoInt]
      dsimp only [candRawInput, Function.comp_apply, id_eq]
      simp only [decide_eq_true_eq, hk_eq, List.length_map, List.length_range,
        List.flatMap_map, encodeBinaryIntList_append, encodeBinaryIntList_flatMap,
        encodeBinaryIntList_cons, encodeBinaryIntList_nil, List.append_assoc, List.nil_append]

/-- Polynomial-time structural validator on raw bitstrings `bs : List Bool`, checking canonical
framing, round-trip equality, non-zero/non-one base conditions, and reduced rational pairs. -/
def isWellFormedSysBytes (bs : List Bool) : Bool :=
  let xs := decodeBinaryIntList bs
  let s := rawNumEqs xs
  let kc := rawNumVarsClamped xs
  decide (0 ≤ xs.getD 1 0) &&
    (decide (s = 0) || decide (xs.getD 1 0 = (kc : ℤ))) &&
    listBoolEq (encodeRawExpSystem (candRawInput xs)) bs &&
    ((List.range s).all fun i ↦
      let cs := rawBasePolySlice xs i
      decide (2 ≤ cs.length) && decide (0 < cs.getLastD 0) &&
        !decide (cs.getD 0 0 = 0) && !decide (cs.sum = 0)) &&
    ((List.range s).all fun i ↦
      let d := (rawBasePolySlice xs i).length - 1
      (List.range kc).all fun j ↦
        (List.range d).all fun h ↦
          decide (1 ≤ rawLhsCoordDen xs i j h) &&
            steinIsCoprime (rawLhsCoordNum xs i j h).natAbs (rawLhsCoordDen xs i j h).natAbs) &&
    ((List.range s).all fun i ↦
      let d := (rawBasePolySlice xs i).length - 1
      (List.range d).all fun h ↦
        decide (1 ≤ rawRhsCoordDen xs i h) &&
          steinIsCoprime (rawRhsCoordNum xs i h).natAbs (rawRhsCoordDen xs i h).natAbs)

/-- `isWellFormedSysBytes` runs in deterministic polynomial time on `List Bool`. -/
theorem computableInPolyTime_isWellFormedSysBytes :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBool isWellFormedSysBytes := by
  let enc := (id : List Bool → List Bool)
  let encI := encodeProdList enc unaryUnit
  let encIJ := encodeProdList encI unaryUnit
  let encIJH := encodeProdList encIJ unaryUnit
  have hxs := computableInPolyTime_decodeBinaryIntList
  have hs := hxs.comp computableInPolyTime_rawNumEqs
  have hkc := hxs.comp computableInPolyTime_rawNumVarsClamped
  have hx1 := pbintL_getD hxs (pconst 1)
  have hkcZ := (hkc.comp computableInPolyTime_unaryUnit_to_binaryNat).comp
    computableInPolyTime_int_ofNat
  have hc1 := pbint_le (pconst 0) hx1
  have hc2 := (peq hs (pconst 0)).or (pbint_eq hx1 hkcZ)
  have hc3 := ((hxs.comp computableInPolyTime_encode_candRawInput).prodMk
    (computableInPolyTime_id enc)).comp computableInPolyTime_listBoolEq
  have hxsI := (pfst : ComputableInPolyTime encI enc Prod.fst).comp hxs
  have hcsI := (hxsI.prodMk psnd).comp computableInPolyTime_rawBasePolySlice
  have hcsLen := pbintL_len hcsI
  have hcsLast := pbintL_getD hcsI (psub hcsLen (pconst 1))
  have hc4 := hs.forall_lt ((((ple (pconst 2) hcsLen).and (pbint_lt (pconst 0) hcsLast)).and
    (pbint_eq (pbintL_getD hcsI (pconst 0)) (pconst 0)).not).and
    (pbint_eq (hcsI.comp computableInPolyTime_binaryIntList_sum) (pconst 0)).not)
  have hdI := psub hcsLen (pconst 1)
  have hkcI := (pfst : ComputableInPolyTime encI enc Prod.fst).comp hkc
  have hdIJ := (pfst : ComputableInPolyTime encIJ encI Prod.fst).comp hdI
  have hxsIJH := ((pfst.comp pfst : ComputableInPolyTime encIJH encI _)).comp hxsI
  have hiIJH : ComputableInPolyTime encIJH unaryUnit (fun q ↦ q.1.1.2) := (pfst.comp pfst).comp psnd
  have hjIJH : ComputableInPolyTime encIJH unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hlNum := (((hxsIJH.prodMk hiIJH).prodMk hjIJH).prodMk psnd).comp
    computableInPolyTime_rawLhsCoordNum
  have hlDen := (((hxsIJH.prodMk hiIJH).prodMk hjIJH).prodMk psnd).comp
    computableInPolyTime_rawLhsCoordDen
  have hlCop := (((hlNum.comp computableInPolyTime_int_natAbs).prodMk
    (hlDen.comp computableInPolyTime_int_natAbs)).comp computableInPolyTime_steinIsCoprime)
  have hc5 := hs.forall_lt (hkcI.forall_lt (hdIJ.forall_lt ((pbint_le (pconst 1) hlDen).and hlCop)))
  have hxsIJ := (pfst : ComputableInPolyTime encIJ encI Prod.fst).comp hxsI
  have hiIJ : ComputableInPolyTime encIJ unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hrNum := ((hxsIJ.prodMk hiIJ).prodMk psnd).comp computableInPolyTime_rawRhsCoordNum
  have hrDen := ((hxsIJ.prodMk hiIJ).prodMk psnd).comp computableInPolyTime_rawRhsCoordDen
  have hrCop := (((hrNum.comp computableInPolyTime_int_natAbs).prodMk
    (hrDen.comp computableInPolyTime_int_natAbs)).comp computableInPolyTime_steinIsCoprime)
  have hc6 := hs.forall_lt (hdI.forall_lt ((pbint_le (pconst 1) hrDen).and hrCop))
  exact (((((hc1.and hc2).and hc3).and hc4).and hc5).and hc6).of_eq fun bs ↦ by
    have hlast_eq : ∀ l : List ℤ, l.getD (l.length - 1) 0 = l.getLastD 0 := fun l ↦ by
      cases l with
      | nil => rfl
      | cons a t => induction t generalizing a with | nil => simp | cons b t ih => simpa using ih b
    simp only [isWellFormedSysBytes, Function.comp_apply, hlast_eq]
    rfl

private lemma ofCoeffList_map_primitiveMinpoly (α : AlgebraicClosure ℚ) :
    ofCoeffList ((List.range ((TauCeti.primitiveMinpoly α).natDegree + 1)).map
      (TauCeti.primitiveMinpoly α).coeff) = TauCeti.primitiveMinpoly α := by
  set P := TauCeti.primitiveMinpoly α
  have hP0 : P ≠ 0 := TauCeti.primitiveMinpoly_ne_zero α
  have hrev : (List.range (P.natDegree + 1)).map P.coeff = P.coeffList.reverse := by
    rw [coeffList_of_ne_zero hP0, List.map_reverse, List.reverse_reverse]
  rw [hrev, ofCoeffList_reverse_coeffList]

/-- Helper constructing a valid `ExpSystem s k` from `xs` and a validated `baseFn : Fin s → ℚ̄`. -/
private noncomputable def buildValidatedExpSystem (xs : List ℤ) {s : ℕ}
    (hs_eq : rawNumEqs xs = s)
    (hkc_or : rawNumEqs xs = 0 ∨ xs.getD 1 0 = (rawNumVarsClamped xs : ℤ))
    (baseFn : Fin s → AlgebraicClosure ℚ)
    (hbase0 : ∀ i, baseFn i ≠ 0) (hbase1 : ∀ i, baseFn i ≠ 1)
    (hbase_spec : ∀ i : Fin s, rawBasePolySlice xs i.1 =
      (List.range ((TauCeti.primitiveMinpoly (baseFn i)).natDegree + 1)).map
        (TauCeti.primitiveMinpoly (baseFn i)).coeff)
    (hlhs_ok : ∀ i < rawNumEqs xs, ∀ j < rawNumVarsClamped xs,
      ∀ h < (rawBasePolySlice xs i).length - 1,
        1 ≤ rawLhsCoordDen xs i j h ∧
          Nat.Coprime (rawLhsCoordNum xs i j h).natAbs (rawLhsCoordDen xs i j h).natAbs)
    (hrhs_ok : ∀ i < rawNumEqs xs, ∀ h < (rawBasePolySlice xs i).length - 1,
      1 ≤ rawRhsCoordDen xs i h ∧
        Nat.Coprime (rawRhsCoordNum xs i h).natAbs (rawRhsCoordDen xs i h).natAbs) :
    { E : ExpSystem s (xs.getD 1 0).toNat // E.base = baseFn ∧ (candRawInput xs).Encodes E } := by
  have hd_eq : ∀ i : Fin s, (rawBasePolySlice xs i.1).length - 1 =
      (minpoly ℚ (baseFn i)).natDegree := fun i ↦ by
    rw [hbase_spec i, List.length_map, List.length_range, Nat.add_sub_cancel,
      TauCeti.natDegree_primitiveMinpoly]
  have hkc_eq : 0 < s → rawNumVarsClamped xs = (xs.getD 1 0).toNat := fun hs_pos ↦ by
    rcases hkc_or with hs0 | hkeq
    · omega
    · rw [hkeq]; exact (Int.toNat_natCast _).symm
  let mkRat' : ∀ (n d : ℤ), 1 ≤ d → Nat.Coprime n.natAbs d.natAbs → ℚ :=
    fun n d hd hcop ↦ { num := n, den := d.natAbs, den_nz := by omega, reduced := hcop }
  let E : ExpSystem s (xs.getD 1 0).toNat := {
    base := baseFn
    base_ne_zero := hbase0
    base_ne_one := hbase1
    lhsCoord := fun i j h ↦
      have hs_pos : 0 < s := Nat.pos_of_ne_zero fun h0 ↦ absurd i.2 (by omega)
      have hok := hlhs_ok i.1 (by omega) j.1 (by have := hkc_eq hs_pos; omega) h.1
        (by have := hd_eq i; omega)
      mkRat' (rawLhsCoordNum xs i.1 j.1 h.1) (rawLhsCoordDen xs i.1 j.1 h.1) hok.1 hok.2
    rhsCoord := fun i h ↦
      have hok := hrhs_ok i.1 (by omega) h.1 (by have := hd_eq i; omega)
      mkRat' (rawRhsCoordNum xs i.1 h.1) (rawRhsCoordDen xs i.1 h.1) hok.1 hok.2
  }
  refine ⟨E, rfl, ⟨hs_eq, rfl, ?_, ?_, ?_⟩⟩
  · dsimp only [candRawInput]; rw [hs_eq]
    exact map_range_eq_map_finRange s _ _ hbase_spec
  · dsimp only [candRawInput]; rw [hs_eq]
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · simp
    · rw [hkc_eq hs_pos]
      refine map_range_eq_map_finRange s _ _ fun i ↦ ?_
      rw [hd_eq i]
      refine map_range_eq_map_finRange _ _ _ fun j ↦
        map_range_eq_map_finRange _ _ _ fun h ↦ ?_
      have hden := (hlhs_ok i.1 (by omega) j.1 (by have := hkc_eq hs_pos; omega) h.1
        (by have := hd_eq i; omega)).1
      exact Prod.ext rfl (Int.natAbs_of_nonneg (by omega)).symm
  · dsimp only [candRawInput]; rw [hs_eq]
    refine map_range_eq_map_finRange s _ _ fun i ↦ ?_
    rw [hd_eq i]
    refine map_range_eq_map_finRange _ _ _ fun h ↦ ?_
    have hden := (hrhs_ok i.1 (by omega) h.1 (by have := hd_eq i; omega)).1
    exact Prod.ext rfl (Int.natAbs_of_nonneg (by omega)).symm

/-- Exact characterization of valid uniform system bitstrings: `bs` encodes a genuine
`E : ExpSystem s k` via `encodeRawExpSystem` if and only if `isWellFormedSysBytes bs = true`
and every base polynomial slice lies in `primitiveMinpolyCoeffListSet`. -/
theorem isWellFormedSysBytes_and_irred_iff (bs : List Bool) :
    (isWellFormedSysBytes bs = true ∧
      ∀ i < rawNumEqs (decodeBinaryIntList bs),
        rawBasePolySlice (decodeBinaryIntList bs) i ∈ primitiveMinpolyCoeffListSet) ↔
      ∃ (s k : ℕ) (E : ExpSystem s k) (inp : RawExpSystemInput),
        inp.Encodes E ∧ encodeRawExpSystem inp = bs := by
  constructor
  · rintro ⟨hwf, hirr⟩
    dsimp only [isWellFormedSysBytes] at hwf
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, List.all_eq_true, List.mem_range, listBoolEq_eq_true_iff,
      steinIsCoprime_eq_true_iff] at hwf
    obtain ⟨⟨⟨⟨⟨_, hkc_or⟩, hrt⟩, hbase_ok⟩, hlhs_ok⟩, hrhs_ok⟩ := hwf
    let xs := decodeBinaryIntList bs
    let s := rawNumEqs xs
    let baseFn : Fin s → AlgebraicClosure ℚ := fun i ↦ Classical.choose (hirr i.1 i.2)
    have hbaseFn_spec : ∀ i : Fin s, rawBasePolySlice xs i.1 =
        (List.range ((TauCeti.primitiveMinpoly (baseFn i)).natDegree + 1)).map
          (TauCeti.primitiveMinpoly (baseFn i)).coeff :=
      fun i ↦ Classical.choose_spec (hirr i.1 i.2)
    have hbase_of : ∀ i : Fin s, ofCoeffList (rawBasePolySlice xs i.1) =
        TauCeti.primitiveMinpoly (baseFn i) := fun i ↦ by
      rw [hbaseFn_spec i, ofCoeffList_map_primitiveMinpoly]
    have hbase0 : ∀ i : Fin s, baseFn i ≠ 0 := fun i h0 ↦ by
      have h := (hbase_ok i.1 i.2).1.2
      have hev : (ofCoeffList (rawBasePolySlice xs i.1)).eval 0 = 0 := by
        rw [hbase_of i, primitiveMinpoly_eval_int_eq_zero_iff]; simpa using h0
      rw [eval_zero_ofCoeffList] at hev; exact h hev
    have hbase1 : ∀ i : Fin s, baseFn i ≠ 1 := fun i h1 ↦ by
      have h := (hbase_ok i.1 i.2).2
      have hev : (ofCoeffList (rawBasePolySlice xs i.1)).eval 1 = 0 := by
        rw [hbase_of i, primitiveMinpoly_eval_int_eq_zero_iff]; simpa using h1
      rw [eval_one_ofCoeffList] at hev; exact h hev
    obtain ⟨E, _, henc⟩ :=
      buildValidatedExpSystem xs rfl hkc_or baseFn hbase0 hbase1 hbaseFn_spec hlhs_ok hrhs_ok
    exact ⟨s, (xs.getD 1 0).toNat, E, candRawInput xs, henc, hrt⟩
  · rintro ⟨s, k, E, inp, henc, rfl⟩
    have hdec : decodeBinaryIntList (encodeRawExpSystem inp) = inp.toIntList := by
      simp [encodeRawExpSystem_def]
    have hs_eq : rawNumEqs inp.toIntList = s := rawNumEqs_eq_of_encodes henc
    have hx1 : inp.toIntList.getD 1 0 = (k : ℤ) := by rcases henc with ⟨_, rfl, _, _, _⟩; rfl
    have hirr : ∀ i < rawNumEqs (decodeBinaryIntList (encodeRawExpSystem inp)),
        rawBasePolySlice (decodeBinaryIntList (encodeRawExpSystem inp)) i ∈
          primitiveMinpolyCoeffListSet := by
      rw [hdec, hs_eq]; intro i hi; rw [rawBasePolySlice_eq_of_encodes henc ⟨i, hi⟩]
      exact ⟨E.base ⟨i, hi⟩, rfl⟩
    refine ⟨?_, hirr⟩
    dsimp only [isWellFormedSysBytes]
    rw [hdec]
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, List.all_eq_true, List.mem_range, listBoolEq_eq_true_iff,
      steinIsCoprime_eq_true_iff, hs_eq, hx1, candRawInput_eq_of_encodes henc]
    refine ⟨⟨⟨⟨⟨by positivity, ?_⟩, True.intro⟩, fun i hi ↦ ?_⟩, fun i hi j hj h hh ↦ ?_⟩,
      fun i hi h hh ↦ ?_⟩
    · rcases Nat.eq_zero_or_pos s with rfl | hs_pos
      · exact Or.inl rfl
      · exact Or.inr (by rw [rawNumVarsClamped_eq_of_encodes henc hs_pos])
    · have hmem0 : rawBasePolySlice inp.toIntList i ∈ primitiveMinpolyCoeffListSet := by
        rw [rawBasePolySlice_eq_of_encodes henc ⟨i, hi⟩]; exact ⟨E.base ⟨i, hi⟩, rfl⟩
      have hmem := (mem_primitiveMinpolyCoeffListSet_iff _).mp hmem0
      have h2 := (mem_nonconstIrreducibleIntPolyCoeffs_iff _).mp hmem.1
      have hof : ofCoeffList (rawBasePolySlice inp.toIntList i) =
          TauCeti.primitiveMinpoly (E.base ⟨i, hi⟩) := by
        rw [rawBasePolySlice_eq_of_encodes henc ⟨i, hi⟩, ofCoeffList_map_primitiveMinpoly]
      have h0 : (rawBasePolySlice inp.toIntList i).getD 0 0 ≠ 0 := by
        rw [← eval_zero_ofCoeffList, hof]
        exact mt (primitiveMinpoly_eval_int_eq_zero_iff (E.base ⟨i, hi⟩) 0).mp
          (by simpa using E.base_ne_zero ⟨i, hi⟩)
      have h1 : (rawBasePolySlice inp.toIntList i).sum ≠ 0 := by
        rw [← eval_one_ofCoeffList, hof]
        exact mt (primitiveMinpoly_eval_int_eq_zero_iff (E.base ⟨i, hi⟩) 1).mp
          (by simpa using E.base_ne_one ⟨i, hi⟩)
      exact ⟨⟨⟨h2.1, hmem.2⟩, h0⟩, h1⟩
    · have hs_pos : 0 < s := Nat.pos_of_ne_zero (fun h0 ↦ by omega)
      rw [rawNumVarsClamped_eq_of_encodes henc hs_pos] at hj
      have hd : (rawBasePolySlice inp.toIntList i).length - 1 =
          (minpoly ℚ (E.base ⟨i, hi⟩)).natDegree := by
        rw [rawBasePolySlice_eq_of_encodes henc ⟨i, hi⟩, List.length_map, List.length_range,
          Nat.add_sub_cancel, TauCeti.natDegree_primitiveMinpoly]
      rw [hd] at hh
      rw [rawLhsCoordNum_eq_of_encodes henc ⟨i, hi⟩ ⟨j, hj⟩ ⟨h, hh⟩,
        rawLhsCoordDen_eq_of_encodes henc ⟨i, hi⟩ ⟨j, hj⟩ ⟨h, hh⟩, Int.natAbs_natCast]
      exact ⟨by exact_mod_cast (E.lhsCoord ⟨i, hi⟩ ⟨j, hj⟩ ⟨h, hh⟩).pos,
        (E.lhsCoord ⟨i, hi⟩ ⟨j, hj⟩ ⟨h, hh⟩).reduced⟩
    · have hd : (rawBasePolySlice inp.toIntList i).length - 1 =
          (minpoly ℚ (E.base ⟨i, hi⟩)).natDegree := by
        rw [rawBasePolySlice_eq_of_encodes henc ⟨i, hi⟩, List.length_map, List.length_range,
          Nat.add_sub_cancel, TauCeti.natDegree_primitiveMinpoly]
      rw [hd] at hh
      rw [rawRhsCoordNum_eq_of_encodes henc ⟨i, hi⟩ ⟨h, hh⟩,
        rawRhsCoordDen_eq_of_encodes henc ⟨i, hi⟩ ⟨h, hh⟩, Int.natAbs_natCast]
      exact ⟨by exact_mod_cast (E.rhsCoord ⟨i, hi⟩ ⟨h, hh⟩).pos,
        (E.rhsCoord ⟨i, hi⟩ ⟨h, hh⟩).reduced⟩

/-! ### Section 4: Fixed-Base Polynomial-Time Bitstring Validation (Zero Megatheorems) -/

/-- Polynomial-time structural validator for a fixed tuple of bases `baseVec : Fin s → ℚ̄`
(requiring zero irreducibility megatheorems). -/
noncomputable def isWellFormedFixedBaseBytes {s : ℕ} (baseVec : Fin s → AlgebraicClosure ℚ)
    (bs : List Bool) : Bool :=
  let xs := decodeBinaryIntList bs
  isWellFormedSysBytes bs && decide (rawNumEqs xs = s) &&
    (List.finRange s).all fun i ↦
      decide (rawBasePolySlice xs i.1 =
        (List.range ((TauCeti.primitiveMinpoly (baseVec i)).natDegree + 1)).map
          (TauCeti.primitiveMinpoly (baseVec i)).coeff)

/-- `isWellFormedFixedBaseBytes baseVec` runs in deterministic polynomial time under standard Lean
axioms alone. -/
theorem computableInPolyTime_isWellFormedFixedBaseBytes {s : ℕ}
    (baseVec : Fin s → AlgebraicClosure ℚ) :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBool
      (isWellFormedFixedBaseBytes baseVec) := by
  let enc := (id : List Bool → List Bool)
  have hxs := computableInPolyTime_decodeBinaryIntList
  have hs := peq (hxs.comp computableInPolyTime_rawNumEqs) (pconst s)
  have hlistEq : ∀ c : List ℤ,
      ComputableInPolyTime encodeBinaryIntList encodeBool (fun l ↦ decide (l = c)) := fun c ↦
    (((to_raw (computableInPolyTime_id encodeBinaryIntList)).prodMk
      (pconst (encodeBinaryIntList c))).comp computableInPolyTime_listBoolEq).of_eq fun l ↦ by
        rw [Bool.eq_iff_iff]
        simp only [Function.comp_apply, id_eq, listBoolEq_eq_true_iff, decide_eq_true_eq]
        exact ⟨fun h ↦ encodeBinaryIntList_injective h, congrArg encodeBinaryIntList⟩
  have hall : ∀ l : List (Fin s), ComputableInPolyTime enc encodeBool
      (fun bs ↦ l.all fun i ↦ decide (rawBasePolySlice (decodeBinaryIntList bs) i.1 =
        (List.range ((TauCeti.primitiveMinpoly (baseVec i)).natDegree + 1)).map
          (TauCeti.primitiveMinpoly (baseVec i)).coeff)) := fun l ↦ by
    induction l with
    | nil => exact pconst true
    | cons i l ih =>
      have hi := ((hxs.prodMk (pconst i.1)).comp computableInPolyTime_rawBasePolySlice).comp
        (hlistEq ((List.range ((TauCeti.primitiveMinpoly (baseVec i)).natDegree + 1)).map
          (TauCeti.primitiveMinpoly (baseVec i)).coeff))
      exact (hi.and ih).of_eq fun _ ↦ rfl
  exact ((computableInPolyTime_isWellFormedSysBytes.and hs).and (hall (List.finRange s))).of_eq
    fun _ ↦ rfl

/-- Exact characterization of `isWellFormedFixedBaseBytes` when `baseVec` avoids `0` and `1`. -/
theorem isWellFormedFixedBaseBytes_eq_true_iff {s : ℕ} (baseVec : Fin s → AlgebraicClosure ℚ)
    (hb0 : ∀ i, baseVec i ≠ 0) (hb1 : ∀ i, baseVec i ≠ 1) (bs : List Bool) :
    isWellFormedFixedBaseBytes baseVec bs = true ↔
      ∃ (k : ℕ) (E : ExpSystem s k) (inp : RawExpSystemInput),
        E.base = baseVec ∧ inp.Encodes E ∧ encodeRawExpSystem inp = bs := by
  constructor
  · intro h
    dsimp only [isWellFormedFixedBaseBytes] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange] at h
    obtain ⟨⟨hwf, hs_eq⟩, hslices⟩ := h
    dsimp only [isWellFormedSysBytes] at hwf
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, List.all_eq_true, List.mem_range, listBoolEq_eq_true_iff,
      steinIsCoprime_eq_true_iff] at hwf
    obtain ⟨⟨⟨⟨⟨_, hkc_or⟩, hrt⟩, _⟩, hlhs_ok⟩, hrhs_ok⟩ := hwf
    obtain ⟨E, hbase, henc⟩ := buildValidatedExpSystem (decodeBinaryIntList bs) hs_eq hkc_or
      baseVec hb0 hb1 (fun i ↦ hslices i True.intro) hlhs_ok hrhs_ok
    exact ⟨((decodeBinaryIntList bs).getD 1 0).toNat, E, candRawInput (decodeBinaryIntList bs),
      hbase, henc, hrt⟩
  · rintro ⟨k, E, inp, hbase, henc, rfl⟩
    have hwf := ((isWellFormedSysBytes_and_irred_iff (encodeRawExpSystem inp)).mpr
      ⟨s, k, E, inp, henc, rfl⟩).1
    have hdec : decodeBinaryIntList (encodeRawExpSystem inp) = inp.toIntList := by
      simp [encodeRawExpSystem_def]
    dsimp only [isWellFormedFixedBaseBytes]
    rw [hdec]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange]
    refine ⟨⟨hwf, rawNumEqs_eq_of_encodes henc⟩, fun i _ ↦ ?_⟩
    rw [rawBasePolySlice_eq_of_encodes henc i, hbase]

end Papers.arxiv_2210_00086

end
