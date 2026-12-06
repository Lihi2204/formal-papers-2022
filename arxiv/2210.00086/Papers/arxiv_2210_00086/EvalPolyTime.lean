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

public import PaperLib.Computability.Complexity.BinaryArith.PolyTime
public import PaperLib.NumberTheory.Polynomial.LacunaryPolynomial
public import Mathlib.Algebra.Polynomial.CoeffList
public import Papers.arxiv_2210_00086.CheckSolution

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.NumberTheory.Cyclotomic.Evaluation
import Mathlib.RingTheory.RootsOfUnity.Minpoly

/-!
# Polynomial-Time Solution Verification for Exponential Systems (`arXiv:2210.00086`, §3)

This module formalizes Lemma 3.1 (`le:check-sol`, Mandel–Ushakov `arXiv:2210.00086v2`) under
standard Lean axioms alone (`propext`, `Classical.choice`, `Quot.sound`), constructing a
polynomial-time verifier `checkExpSystemSol : RawExpSystemInput × List ℤ → Bool` for candidate
integer solutions of `ExpSystem s k`:

1. **Raw framed bitstring decoding & bounded-state combinators**: `rawFramedLength`,
   `rawFramedGetD`, `decodeBinaryIntList`, and bounded `iterate_unaryNat` /
   `iterate_binaryIntList` combinators on `ComputableInPolyTime`.
2. **Polynomial pseudo-division divisibility checker**: `polyPseudoDivStep`,
   `polyPseudoDivRem`, `polyPseudoDivIsZero`, proving algebraic equivalence with
   `TauCeti.primitiveMinpoly α ∣ Polynomial.ofCoeffList G` and polynomial-time computability.
3. **Exact root-of-unity order detection**: `xPowSubOneCoeffs` and `detectROUOrder`, computing
   `if IsOfFinOrder α then orderOf α else 0` in polynomial time.
4. **Raw input cursor extraction & structural validation**: `clampedNatAt`, `rawBasePos`,
   `rawLhsRowPos`, `rawLhsVecPos`, `rawRhsVecPos`, and `isStructValidIntList` on
   `RawExpSystemInput.toIntList`.
5. **Lacunary cluster splitting & sparse verification (`checkExpSystemSol`)**: denominator
   clearing without division, exponent shifting, root-of-unity modular bucket reduction, and
   non-ROU lacunary cluster splitting via `absLogHeight₁_ge_div_natDegree_cube` and
   `aeval_add_X_pow_mul_eq_zero_iff_of_absLogHeight₁`.
-/

public section

namespace Papers.arxiv_2210_00086

open Computability NumberField Polynomial

/-! ### Private Combinator Shorthands -/

section Combinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b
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
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma plen {f : α → List Bool} (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (f x).length) :=
  hf.comp (computableInPolyTime_length (id : List Bool → List Bool))
private lemma prepl {n : α → ℕ} {b : α → Bool} (hn : ComputableInPolyTime ea unaryUnit n)
    (hb : ComputableInPolyTime ea encodeBool b) :
    ComputableInPolyTime ea id (fun x ↦ List.replicate (n x) (b x)) :=
  (hn.prodMk hb).comp computableInPolyTime_list_replicate
private lemma pbit {b : α → Bool} (hb : ComputableInPolyTime ea encodeBool b) :
    ComputableInPolyTime ea id (fun x ↦ [b x]) :=
  hb.comp computableInPolyTime_list_encodeBool_to_list
private lemma pbint_eq {f g : α → ℤ} (hf : ComputableInPolyTime ea encodeBinaryInt f)
    (hg : ComputableInPolyTime ea encodeBinaryInt g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binaryInt_eq
private lemma pbint_lt {f g : α → ℤ} (hf : ComputableInPolyTime ea encodeBinaryInt f)
    (hg : ComputableInPolyTime ea encodeBinaryInt g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binaryInt_lt
private lemma pbint_le {f g : α → ℤ} (hf : ComputableInPolyTime ea encodeBinaryInt f)
    (hg : ComputableInPolyTime ea encodeBinaryInt g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binaryInt_le
private lemma pbint_sub {f g : α → ℤ} (hf : ComputableInPolyTime ea encodeBinaryInt f)
    (hg : ComputableInPolyTime ea encodeBinaryInt g) :
    ComputableInPolyTime ea encodeBinaryInt (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_binaryInt_sub
private lemma pbint_mul {f g : α → ℤ} (hf : ComputableInPolyTime ea encodeBinaryInt f)
    (hg : ComputableInPolyTime ea encodeBinaryInt g) :
    ComputableInPolyTime ea encodeBinaryInt (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_binaryInt_mul
private lemma pbintL_len {f : α → List ℤ}
    (hf : ComputableInPolyTime ea encodeBinaryIntList f) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (f x).length) :=
  hf.comp computableInPolyTime_binaryIntList_length
private lemma pbintL_getD {f : α → List ℤ} {g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryIntList f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBinaryInt (fun x ↦ (f x).getD (g x) 0) :=
  (hf.prodMk hg).comp computableInPolyTime_binaryIntList_getD
private lemma pbnat_eq {f g : α → ℕ} (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binaryNat_eq
private lemma pbnat_lt {f g : α → ℕ} (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binaryNat_lt
private lemma pbnat_add {f g : α → ℕ} (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_binaryNat_add
private lemma pbnat_sub {f g : α → ℕ} (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_binaryNat_sub
private lemma pbnat_min {f g : α → ℕ} (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ min (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binaryNat_min_unary
private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea id (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma pbnat_mod {f : α → ℕ} {g : α → ℕ} (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ if g x = 0 then 0 else f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_binaryNat_mod_unary_pos
private lemma punary_to_bnat {f : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea encodeBinaryNat f :=
  hf.comp computableInPolyTime_unaryUnit_to_binaryNat
private lemma to_raw {f : α → β} (hf : ComputableInPolyTime ea eb f) :
    ComputableInPolyTime ea (id : List βΓ → List βΓ) (fun x ↦ eb (f x)) := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun a ↦ M.outputsFun a }⟩
private lemma of_raw {f : α → β}
    (hf : ComputableInPolyTime ea (id : List βΓ → List βΓ) (fun x ↦ eb (f x))) :
    ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun a ↦ M.outputsFun a }⟩

end Combinators

/-! ### Section 1: Raw Framed Bitstring Decoding and Bounded-State Combinators -/

/-- Number of framed bitstring entries encoded in `L : List Bool`. -/
def rawFramedLength (L : List Bool) : ℕ := framedDelimCount L (L.length / 2)

theorem rawFramedLength_def (L : List Bool) :
    rawFramedLength L = framedDelimCount L (L.length / 2) := by rfl

@[simp] theorem rawFramedLength_encodeFramedBoolLists (ls : List (List Bool)) :
    rawFramedLength (encodeFramedBoolLists ls) = ls.length :=
  framedDelimCount_encodeFramedBoolLists_half_len ls

/-- Pair-scan extractor returning the `idx`-th bitstring from `L : List Bool`. -/
def rawFramedGetD (L : List Bool) (idx : ℕ) : List Bool :=
  (List.range (L.length / 2)).flatMap fun p ↦
    if L.getD (2 * p) false && decide (framedDelimCount L p = idx) then
      [L.getD (2 * p + 1) false]
    else []

theorem rawFramedGetD_def (L : List Bool) (idx : ℕ) :
    rawFramedGetD L idx = (List.range (L.length / 2)).flatMap fun p ↦
      if L.getD (2 * p) false && decide (framedDelimCount L p = idx) then
        [L.getD (2 * p + 1) false]
      else [] := by rfl

@[simp] theorem rawFramedGetD_encodeFramedBoolLists (ls : List (List Bool)) (idx : ℕ) :
    rawFramedGetD (encodeFramedBoolLists ls) idx = ls.getD idx [] :=
  framedGetD_encodeFramedBoolLists ls idx

/-- Decode any `List Bool` as a `List ℤ` via framed pair extraction and `evalIntBits`. -/
def decodeBinaryIntList (L : List Bool) : List ℤ :=
  (List.range (rawFramedLength L)).map fun i ↦ evalIntBits (rawFramedGetD L i)

theorem decodeBinaryIntList_def (L : List Bool) :
    decodeBinaryIntList L =
      (List.range (rawFramedLength L)).map fun i ↦ evalIntBits (rawFramedGetD L i) := by rfl

@[simp] theorem decodeBinaryIntList_encodeBinaryIntList (zs : List ℤ) :
    decodeBinaryIntList (encodeBinaryIntList zs) = zs := by
  rw [decodeBinaryIntList_def, encodeBinaryIntList_def, rawFramedLength_encodeFramedBoolLists,
    List.length_map]
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.length_map, List.length_range] at hi
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- Evaluating LSB-first bitstrings `L ↦ evalBits L` is polynomial-time computable. -/
theorem computableInPolyTime_evalBits :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryNat evalBits := by
  let step : (List Bool × ℕ) × List Bool → List Bool :=
    fun p ↦ if p.1.1.getD p.1.2 false then List.replicate (p.1.2 + 1) true else p.2
  have hinv : ∀ L k, iterUnary step (fun _ ↦ []) L k = List.replicate (effBitLenAux L k) true :=
    fun L k ↦ by
      induction k with
      | zero => simp [effBitLenAux_zero]
      | succ k ih =>
        rw [iterUnary_succ, ih]; simp only [step, effBitLenAux_succ]; split_ifs <;> rfl
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit)
        (id : List Bool → List Bool)) (id : List Bool → List Bool) step :=
    ComputableInPolyTime.ite (pgetD (pfst.comp pfst) (pfst.comp psnd))
      (prepl (padd (pfst.comp psnd) (pconst 1)) (pconst true)) psnd
  have heff : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
      (fun L ↦ effBitLenAux L L.length) :=
    (plen ((plen (computableInPolyTime_id id)).iterate_unary (pconst []) hstep Polynomial.X
      fun L j hj ↦ by
        rw [hinv L j, List.length_replicate]
        exact (effBitLenAux_le L j).trans (by simpa using hj)
      )).of_eq fun L ↦ by simp only [id_eq]; rw [hinv L L.length, List.length_replicate]
  exact of_raw ((heff.build_bool_list (pgetD pfst psnd)).of_eq fun L ↦ by
    rw [← trimTrailingFalse_def, trimTrailingFalse_eq_encodeBinaryNat])

/-- Evaluating signed bitstrings `Z ↦ evalIntBits Z` is polynomial-time computable. -/
theorem computableInPolyTime_evalIntBits :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryInt evalIntBits := by
  have hmag := (((computableInPolyTime_id id).comp computableInPolyTime_list_tail).comp
    computableInPolyTime_evalBits).comp computableInPolyTime_int_ofNat
  have hhead := (computableInPolyTime_id id).comp computableInPolyTime_list_headD
  exact (ComputableInPolyTime.ite hhead (hmag.comp computableInPolyTime_binaryInt_neg) hmag).of_eq
    fun Z ↦ (evalIntBits_def Z).symm

/-- Computing `rawFramedLength` on raw bitstrings is polynomial-time computable. -/
theorem computableInPolyTime_rawFramedLength :
    ComputableInPolyTime (id : List Bool → List Bool) unaryUnit rawFramedLength :=
  ((pdiv (plen (computableInPolyTime_id id)) (pconst 2)).count_lt
    (pgetD pfst (pmul (pconst 2) psnd)).not).of_eq fun L ↦ by
      simp only [id_eq]; rw [rawFramedLength_def, framedDelimCount_def]

/-- Computing `rawFramedGetD` on `(L, idx)` is polynomial-time computable. -/
theorem computableInPolyTime_rawFramedGetD :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) (fun p ↦ rawFramedGetD p.1 p.2) := by
  let enc1 := encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
  have hL1 : ComputableInPolyTime enc1 (id : List Bool → List Bool) (fun q ↦ q.1.1) :=
    pfst.comp pfst
  have hdelim : ComputableInPolyTime enc1 unaryUnit (fun q ↦ framedDelimCount q.1.1 q.2) :=
    (psnd.count_lt (pgetD (pfst.comp hL1) (pmul (pconst 2) psnd)).not).of_eq fun q ↦ by
      simp only [Function.comp_apply]; rw [← framedDelimCount_def]
  have hcond := (pgetD hL1 (pmul (pconst 2) psnd)).and (peq hdelim (pfst.comp psnd))
  have hchunk := ComputableInPolyTime.ite hcond
    (pbit (pgetD hL1 (padd (pmul (pconst 2) psnd) (pconst 1)))) (pconst [])
  exact ((pdiv (plen pfst) (pconst 2)).build_flatMap_bool hchunk).of_eq fun ⟨L, idx⟩ ↦
    (rawFramedGetD_def L idx).symm

/-- Decoding any raw bitstring `L` via `decodeBinaryIntList` is polynomial-time computable. -/
theorem computableInPolyTime_decodeBinaryIntList :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryIntList decodeBinaryIntList :=
  of_raw ((computableInPolyTime_framedBoolLists_build computableInPolyTime_rawFramedLength
    (to_raw (computableInPolyTime_rawFramedGetD.comp computableInPolyTime_evalIntBits))).of_eq
    fun L ↦ by rw [encodeBinaryIntList_def, decodeBinaryIntList_def, List.map_map]; rfl)

/-- Building `(List.range (bound x)).map (fun i ↦ f (x, i))` in `encodeBinaryIntList`. -/
theorem computableInPolyTime_build_intList {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {f : α × ℕ → ℤ} (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hf : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBinaryInt f) :
    ComputableInPolyTime ea encodeBinaryIntList
      (fun x ↦ (List.range (bound x)).map fun i ↦ f (x, i)) :=
  of_raw ((computableInPolyTime_framedBoolLists_build hbound (to_raw hf)).of_eq fun x ↦ by
    rw [encodeBinaryIntList_def, List.map_map]; rfl)

/-- Building `(List.range (bound x)).map (fun i ↦ f (x, i))` in `encodeBinaryNatList`. -/
theorem computableInPolyTime_build_natList {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {f : α × ℕ → ℕ} (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hf : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBinaryNat f) :
    ComputableInPolyTime ea encodeBinaryNatList
      (fun x ↦ (List.range (bound x)).map fun i ↦ f (x, i)) :=
  of_raw ((computableInPolyTime_framedBoolLists_build hbound (to_raw hf)).of_eq fun x ↦ by
    rw [encodeBinaryNatList_eq_encodeFramedBoolLists, List.map_map]; rfl)

/-- Bounded unary natural-number iteration. -/
theorem computableInPolyTime_iterate_unaryNat {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {bound : α → ℕ} {init : α → ℕ} {step : (α × ℕ) × ℕ → ℕ}
    (F : α → ℕ → ℕ) (hF0 : ∀ x, F x 0 = init x)
    (hFs : ∀ x k, F x (k + 1) = step ((x, k), F x k))
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hinit : ComputableInPolyTime ea unaryUnit init)
    (hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) unaryUnit) unaryUnit step)
    (S : Polynomial ℕ) (hS : ∀ x j, j ≤ bound x → F x j ≤ S.eval (ea x).length) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ F x (bound x)) := by
  let stepB : (α × ℕ) × List Bool → List Bool :=
    fun p ↦ List.replicate ((step ∘ fun a ↦ (a.1, a.2.length)) p) true
  have hinv : ∀ x j, iterUnary stepB (fun x ↦ List.replicate (init x) true) x j =
      List.replicate (F x j) true := fun x j ↦ by
    induction j with
    | zero => rw [iterUnary_zero, hF0]
    | succ k ih =>
      rw [iterUnary_succ, ih, hFs]; dsimp only [stepB, Function.comp_apply]
      rw [List.length_replicate]
  have hstepB := prepl ((pfst.prodMk (plen psnd)).comp hstep) (pconst true)
  have hiter := hbound.iterate_unary (prepl hinit (pconst true)) hstepB S fun x j hj ↦ by
    change (iterUnary stepB _ x j).length ≤ S.eval (ea x).length
    rw [hinv x j, List.length_replicate]; exact hS x j hj
  exact (plen hiter).of_eq fun x ↦ by
    change (iterUnary stepB _ x (bound x)).length = F x (bound x)
    rw [hinv x (bound x), List.length_replicate]

/-- Bounded `List ℤ` iteration. -/
theorem computableInPolyTime_iterate_binaryIntList {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {bound : α → ℕ} {init : α → List ℤ} {step : (α × ℕ) × List ℤ → List ℤ}
    (F : α → ℕ → List ℤ) (hF0 : ∀ x, F x 0 = init x)
    (hFs : ∀ x k, F x (k + 1) = step ((x, k), F x k))
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hinit : ComputableInPolyTime ea encodeBinaryIntList init)
    (hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) encodeBinaryIntList) encodeBinaryIntList step)
    (S : Polynomial ℕ)
    (hS : ∀ x j, j ≤ bound x → (encodeBinaryIntList (F x j)).length ≤ S.eval (ea x).length) :
    ComputableInPolyTime ea encodeBinaryIntList (fun x ↦ F x (bound x)) := by
  let stepB : (α × ℕ) × List Bool → List Bool :=
    fun p ↦ encodeBinaryIntList ((step ∘ fun a ↦ (a.1, (decodeBinaryIntList ∘ Prod.snd) a)) p)
  have hinv : ∀ x j, iterUnary stepB (fun x ↦ encodeBinaryIntList (init x)) x j =
      encodeBinaryIntList (F x j) := fun x j ↦ by
    induction j with
    | zero => rw [iterUnary_zero, hF0]
    | succ k ih =>
      rw [iterUnary_succ, ih, hFs]; dsimp only [stepB, Function.comp_apply]
      rw [decodeBinaryIntList_encodeBinaryIntList]
  have hstepB :=
    to_raw ((pfst.prodMk (psnd.comp computableInPolyTime_decodeBinaryIntList)).comp hstep)
  have hiter := hbound.iterate_unary (to_raw hinit) hstepB S fun x j hj ↦ by
    rw [hinv x j]; exact hS x j hj
  exact of_raw (hiter.of_eq fun x ↦ by rw [hinv x (bound x)])

/-! ### Section 2: Binary Polynomial Pseudo-Division Divisibility Checker -/

private def polyPseudoDivStep (P G : List ℤ) (m : ℕ) : List ℤ :=
  (List.range m).map fun idx ↦
    P.getLastD 0 * G.getD idx 0 -
      if m - (P.length - 1) ≤ idx then G.getD m 0 * P.getD (idx - (m - (P.length - 1))) 0 else 0

private def polyPseudoDivAux (P G : List ℤ) : ℕ → List ℤ
  | 0 => G
  | t + 1 => polyPseudoDivStep P (polyPseudoDivAux P G t) (G.length - 1 - t)

private def polyPseudoDivRem (P G : List ℤ) : List ℤ :=
  polyPseudoDivAux P G (G.length - (P.length - 1))

/-- Exact divisibility checker via polynomial pseudo-division on dense coefficient lists. -/
def polyPseudoDivIsZero (P G : List ℤ) : Bool :=
  decide (2 ≤ P.length) && decide (0 < P.getLastD 0) && (polyPseudoDivRem P G).all (· == 0)

private lemma polyPseudoDivIsZero_def (P G : List ℤ) :
    polyPseudoDivIsZero P G = (decide (2 ≤ P.length) && decide (0 < P.getLastD 0) &&
      (polyPseudoDivRem P G).all (· == 0)) := rfl

private lemma getLastD_eq_getD_length_sub_one {α : Type*} (l : List α) (d : α) :
    l.getLastD d = l.getD (l.length - 1) d := by
  cases l with
  | nil => rfl
  | cons a t => induction t generalizing a with | nil => simp | cons b t ih => simpa using ih b

private lemma natAbs_getD_le_sum (l : List ℤ) (i : ℕ) :
    (l.getD i 0).natAbs ≤ (l.map Int.natAbs).sum := by
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.single_le_sum (fun x _ ↦ Nat.zero_le x) _
      (List.mem_map.mpr ⟨l[i], List.getElem_mem hi, rfl⟩)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none,
      Int.natAbs_zero]; exact Nat.zero_le _

private lemma ofCoeffList_eq_zero_iff_all (l : List ℤ) :
    ofCoeffList l = 0 ↔ l.all (· == 0) = true := by
  rw [List.all_eq_true]
  refine ⟨fun h x hx ↦ ?_, fun h ↦ by
    ext i; rw [coeff_ofCoeffList, coeff_zero]
    by_cases hi : i < l.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact beq_iff_eq.mp (h l[i] (List.getElem_mem hi))
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have hc := congrArg (fun p : ℤ[X] ↦ p.coeff i) h
  rw [coeff_ofCoeffList, coeff_zero, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some] at hc; simp [hc]

private lemma ofCoeffList_polyPseudoDivStep {P H : List ℤ} {m : ℕ}
    (hP2 : 2 ≤ P.length) (hH : H.length ≤ m + 1) (hm : P.length - 1 ≤ m) :
    ofCoeffList (polyPseudoDivStep P H m) =
      C (P.getLastD 0) * ofCoeffList H -
        C (H.getD m 0) * X ^ (m - (P.length - 1)) * ofCoeffList P := by
  set d := P.length - 1; ext idx
  rw [coeff_ofCoeffList, coeff_sub, coeff_C_mul, coeff_ofCoeffList, mul_assoc, coeff_C_mul,
    coeff_X_pow_mul', coeff_ofCoeffList]
  by_cases hlt : idx < m
  · rw [polyPseudoDivStep, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hlt, Option.map_some, Option.getD_some]; split_ifs <;> simp [d]
  · rw [polyPseudoDivStep, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simp; omega), Option.getD_none]
    by_cases heq : idx = m
    · subst heq
      simp only [show idx - d ≤ idx by omega, ↓reduceIte, show idx - (idx - d) = d by omega]
      rw [getLastD_eq_getD_length_sub_one]; change 0 = P.getD d 0 * H.getD idx 0 - _; ring
    · have hH0 : H.getD idx 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      rw [hH0, mul_zero, zero_sub]; split_ifs
      · have hP0 : P.getD (idx - (m - d)) 0 = 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        rw [hP0, mul_zero, neg_zero]
      · rw [mul_zero, neg_zero]

private lemma polyPseudoDivRem_inv (P G : List ℤ) (α : AlgebraicClosure ℚ)
    (hP2 : 2 ≤ P.length) (hPeq : ofCoeffList P = TauCeti.primitiveMinpoly α)
    {t : ℕ} (ht : t ≤ G.length - (P.length - 1)) :
    (polyPseudoDivAux P G t).length = G.length - t ∧
      aeval α (ofCoeffList (polyPseudoDivAux P G t)) =
        (P.getLastD 0 : AlgebraicClosure ℚ) ^ t * aeval α (ofCoeffList G) := by
  induction t with
  | zero => simp [polyPseudoDivAux]
  | succ t ih =>
    obtain ⟨hlen, haev⟩ := ih (Nat.le_of_succ_le ht); rw [polyPseudoDivAux]
    set m := G.length - 1 - t
    have hpoly := ofCoeffList_polyPseudoDivStep (m := m) hP2 (by rw [hlen]; omega) (by omega)
    have hP_aev : aeval α (ofCoeffList P) = 0 := by
      rw [hPeq]; exact TauCeti.aeval_primitiveMinpoly (Algebra.IsAlgebraic.isAlgebraic α)
    refine ⟨by rw [polyPseudoDivStep, List.length_map, List.length_range]; omega, ?_⟩
    rw [hpoly, map_sub, map_mul, map_mul, map_mul, aeval_C, eq_intCast, hP_aev, mul_zero,
      sub_zero, haev, pow_succ']; ring

private lemma ofCoeffList_primitiveMinpoly_eq (α : AlgebraicClosure ℚ) :
    ofCoeffList ((List.range ((TauCeti.primitiveMinpoly α).natDegree + 1)).map
      (TauCeti.primitiveMinpoly α).coeff) = TauCeti.primitiveMinpoly α := by
  have hrev : ((List.range ((TauCeti.primitiveMinpoly α).natDegree + 1)).map
      (TauCeti.primitiveMinpoly α).coeff) = (TauCeti.primitiveMinpoly α).coeffList.reverse := by
    rw [coeffList_of_ne_zero (TauCeti.primitiveMinpoly_ne_zero α), List.map_reverse,
      List.reverse_reverse]
  rw [hrev, ofCoeffList_reverse_coeffList]

/-- Algebraic correctness of `polyPseudoDivIsZero` on `TauCeti.primitiveMinpoly α`. -/
theorem polyPseudoDivIsZero_eq_true_iff_dvd (α : AlgebraicClosure ℚ) (G : List ℤ) :
    let P := (List.range ((TauCeti.primitiveMinpoly α).natDegree + 1)).map
      (TauCeti.primitiveMinpoly α).coeff
    polyPseudoDivIsZero P G = true ↔ ofCoeffList P ∣ ofCoeffList G := by
  intro P
  have hPeq : ofCoeffList P = TauCeti.primitiveMinpoly α := ofCoeffList_primitiveMinpoly_eq α
  have hdeg : 1 ≤ (TauCeti.primitiveMinpoly α).natDegree := by
    rw [TauCeti.natDegree_primitiveMinpoly]
    exact minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral α)
  have hP2 : 2 ≤ P.length := by dsimp only [P]; rw [List.length_map, List.length_range]; omega
  have hcd_pos : 0 < P.getLastD 0 := by
    dsimp only [P]
    rw [getLastD_eq_getD_length_sub_one, List.length_map, List.length_range,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    simpa [Polynomial.leadingCoeff] using TauCeti.leadingCoeff_primitiveMinpoly_pos α
  obtain ⟨hlen, haev⟩ := polyPseudoDivRem_inv P G α hP2 hPeq le_rfl
  change polyPseudoDivIsZero P G = true ↔ ofCoeffList P ∣ ofCoeffList G
  rw [polyPseudoDivIsZero_def, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    decide_eq_true_eq, ← ofCoeffList_eq_zero_iff_all, hPeq,
    TauCeti.primitiveMinpoly_dvd_iff (Algebra.IsAlgebraic.isAlgebraic α)]
  have hcd_ne : ((P.getLastD 0 : AlgebraicClosure ℚ) ^ (G.length - (P.length - 1))) ≠ 0 :=
    pow_ne_zero _ (Int.cast_ne_zero.mpr hcd_pos.ne')
  refine ⟨fun ⟨_, hrem0⟩ ↦ ?_, fun hG0 ↦ ⟨⟨hP2, hcd_pos⟩, ?_⟩⟩
  · rw [polyPseudoDivRem] at hrem0; rw [hrem0, map_zero] at haev
    exact (mul_eq_zero.mp haev.symm).resolve_left hcd_ne
  · rw [polyPseudoDivRem]; have hG0' : aeval α (ofCoeffList G) = 0 := hG0
    rw [hG0', mul_zero] at haev
    have hdvd := (TauCeti.primitiveMinpoly_dvd_iff (Algebra.IsAlgebraic.isAlgebraic α)).mpr haev
    by_contra hne0
    have hdeg_le := natDegree_le_of_dvd hdvd hne0
    have hrem_len : (polyPseudoDivAux P G (G.length - (P.length - 1))).length ≤ P.length - 1 := by
      rw [hlen]; omega
    have hP_len : P.length - 1 = (TauCeti.primitiveMinpoly α).natDegree := by
      dsimp only [P]; rw [List.length_map, List.length_range]; omega
    have hdeg_lt : (ofCoeffList (polyPseudoDivAux P G (G.length - (P.length - 1)))).natDegree <
        P.length - 1 := by
      by_contra hge
      exact (leadingCoeff_ne_zero.mpr hne0) (by
        rw [Polynomial.leadingCoeff, coeff_ofCoeffList, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (le_trans hrem_len (by omega)), Option.getD_none])
    omega

/-- Root-evaluation characterization of `polyPseudoDivIsZero` for `TauCeti.primitiveMinpoly α`. -/
theorem polyPseudoDivIsZero_eq_true_iff_aeval (α : AlgebraicClosure ℚ) (G : List ℤ) :
    let P := (List.range ((TauCeti.primitiveMinpoly α).natDegree + 1)).map
      (TauCeti.primitiveMinpoly α).coeff
    polyPseudoDivIsZero P G = true ↔ aeval α (ofCoeffList G) = 0 := by
  intro P; have h := polyPseudoDivIsZero_eq_true_iff_dvd α G; dsimp only at h
  rw [h, ofCoeffList_primitiveMinpoly_eq α]
  exact TauCeti.primitiveMinpoly_dvd_iff (Algebra.IsAlgebraic.isAlgebraic α)

private lemma computableInPolyTime_polyPseudoDivStep :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeBinaryIntList encodeBinaryIntList) unaryUnit)
      encodeBinaryIntList (fun q ↦ polyPseudoDivStep q.1.1 q.1.2 q.2) := by
  let enc := encodeProdList (encodeProdList encodeBinaryIntList encodeBinaryIntList) unaryUnit
  let encI := encodeProdList enc unaryUnit
  have hP : ComputableInPolyTime encI encodeBinaryIntList (fun q ↦ q.1.1.1) :=
    pfst.comp (pfst.comp pfst)
  have hG : ComputableInPolyTime encI encodeBinaryIntList (fun q ↦ q.1.1.2) :=
    pfst.comp (pfst.comp psnd)
  have hm : ComputableInPolyTime encI unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hd := psub (pbintL_len hP) (pconst 1)
  have hcd : ComputableInPolyTime encI encodeBinaryInt (fun q ↦ q.1.1.1.getLastD 0) :=
    (pbintL_getD hP hd).of_eq fun q ↦ (getLastD_eq_getD_length_sub_one q.1.1.1 0).symm
  have hshift := psub hm hd
  have hcoeff := pbint_sub (pbint_mul hcd (pbintL_getD hG psnd))
    (ComputableInPolyTime.ite (ple hshift psnd)
      (pbint_mul (pbintL_getD hG hm) (pbintL_getD hP (psub psnd hshift))) (pconst 0))
  exact (computableInPolyTime_build_intList psnd hcoeff).of_eq fun ⟨⟨P, G⟩, m⟩ ↦ by
    rw [polyPseudoDivStep]; refine List.ext_getElem (by simp) fun idx hi _ ↦ ?_
    simp only [List.length_map, List.length_range] at hi; simp

private lemma polyPseudoDivRem_bound (P G : List ℤ) (t : ℕ) :
    (∀ z ∈ polyPseudoDivAux P G t,
      z.natAbs ≤ (2 * (P.map Int.natAbs).sum) ^ t * (G.map Int.natAbs).sum) ∧
      (polyPseudoDivAux P G t).length ≤ G.length := by
  set SP := (P.map Int.natAbs).sum; set MG := (G.map Int.natAbs).sum
  induction t with
  | zero =>
    refine ⟨fun z hz ↦ ?_, le_rfl⟩; simp only [pow_zero, one_mul]
    exact List.single_le_sum (fun x _ ↦ Nat.zero_le x) _ (List.mem_map.mpr ⟨z, hz, rfl⟩)
  | succ t ih =>
    obtain ⟨ihz, ihlen⟩ := ih; rw [polyPseudoDivAux]
    set H := polyPseudoDivAux P G t; set m := G.length - 1 - t
    have hget : ∀ i, (H.getD i 0).natAbs ≤ (2 * SP) ^ t * MG := fun i ↦ by
      by_cases hi : i < H.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact ihz H[i] (List.getElem_mem hi)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none,
          Int.natAbs_zero]; exact Nat.zero_le _
    have hcd : (P.getLastD 0).natAbs ≤ SP := by
      rw [getLastD_eq_getD_length_sub_one]; exact natAbs_getD_le_sum P _
    refine ⟨fun z hz ↦ ?_,
        by rw [polyPseudoDivStep, List.length_map, List.length_range]; omega⟩
    rw [polyPseudoDivStep, List.mem_map] at hz; obtain ⟨idx, _, rfl⟩ := hz
    have h1 : (P.getLastD 0 * H.getD idx 0).natAbs ≤ SP * ((2 * SP) ^ t * MG) := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul hcd (hget idx)
    have h2 : (if m - (P.length - 1) ≤ idx then
        H.getD m 0 * P.getD (idx - (m - (P.length - 1))) 0 else 0).natAbs ≤
        SP * ((2 * SP) ^ t * MG) := by
      split_ifs
      · rw [Int.natAbs_mul, mul_comm (H.getD m 0).natAbs]
        exact Nat.mul_le_mul (natAbs_getD_le_sum P _) (hget m)
      · rw [Int.natAbs_zero]; exact Nat.zero_le _
    exact ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add h1 h2)).trans_eq
      (by rw [pow_succ']; ring)

private lemma length_encodeBinaryIntList_le_of_bound {H : List ℤ} {K : ℕ}
    (hH : ∀ z ∈ H, (encodeBinaryInt z).length ≤ K) :
    (encodeBinaryIntList H).length ≤ 2 * H.length * K + 2 * H.length := by
  rw [encodeBinaryIntList_def, length_encodeFramedBoolLists, List.map_map, List.length_map]
  have hsum : (H.map (List.length ∘ encodeBinaryInt)).sum ≤ H.length * K := by
    induction H with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, Function.comp_apply, List.sum_cons, List.length_cons]
      have ha := hH a (List.mem_cons_self ..)
      have hl := ih fun z hz ↦ hH z (List.mem_cons_of_mem a hz); nlinarith
  nlinarith

/-- Polynomial-time computability of `polyPseudoDivIsZero` on `(P, G)`. -/
theorem computableInPolyTime_polyPseudoDivIsZero :
    ComputableInPolyTime (encodeProdList encodeBinaryIntList encodeBinaryIntList) encodeBool
      (fun p ↦ polyPseudoDivIsZero p.1 p.2) := by
  let enc := encodeProdList encodeBinaryIntList encodeBinaryIntList
  let encS := encodeProdList (encodeProdList enc unaryUnit) encodeBinaryIntList
  have hstep : ComputableInPolyTime encS encodeBinaryIntList
      (fun q ↦ polyPseudoDivStep q.1.1.1 q.2 (q.1.1.2.length - 1 - q.1.2)) :=
    ((((pfst.comp pfst).comp pfst).prodMk psnd).prodMk
      (psub (psub (pbintL_len ((pfst.comp pfst).comp psnd)) (pconst 1)) (pfst.comp psnd))).comp
      computableInPolyTime_polyPseudoDivStep
  let S : Polynomial ℕ := Polynomial.C 2 * Polynomial.X *
      (Polynomial.X * Polynomial.X + Polynomial.C 2 * Polynomial.X + Polynomial.C 1) +
      Polynomial.C 2 * Polynomial.X
  have hrem : ComputableInPolyTime enc encodeBinaryIntList (fun p ↦ polyPseudoDivRem p.1 p.2) :=
    (computableInPolyTime_iterate_binaryIntList (ea := enc)
      (fun p t ↦ polyPseudoDivAux p.1 p.2 t) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
      (psub (pbintL_len psnd) (psub (pbintL_len pfst) (pconst 1)))
      psnd hstep S fun ⟨P, G⟩ j hj ↦ by
      set L := (enc (P, G)).length
      have hL_eq : L = (encodeBinaryIntList P).length + (encodeBinaryIntList G).length :=
        length_encodeProdList _ _ (P, G)
      have hG_len : G.length ≤ L := (length_le_length_encodeBinaryIntList G).trans (by omega)
      have hj_le : j ≤ L := (hj.trans (Nat.sub_le _ _)).trans hG_len
      obtain ⟨hz_bnd, hH_len⟩ := polyPseudoDivRem_bound P G j
      have hSP : (P.map Int.natAbs).sum < 2 ^ L :=
        (intList_abs_sum_lt_two_pow P).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      have hMG : (G.map Int.natAbs).sum < 2 ^ L :=
        (intList_abs_sum_lt_two_pow G).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      have h2SP : 2 * (P.map Int.natAbs).sum < 2 ^ (L + 1) := by rw [pow_succ']; omega
      have hz_len : ∀ z ∈ polyPseudoDivAux P G j,
          (encodeBinaryInt z).length ≤ L * L + 2 * L + 1 :=
        fun z hz ↦ by
          have hnat : z.natAbs < 2 ^ ((L + 1) * j + L) := by
            calc z.natAbs
                ≤ (2 * (P.map Int.natAbs).sum) ^ j * (G.map Int.natAbs).sum := hz_bnd z hz
              _ ≤ (2 ^ (L + 1)) ^ j * (G.map Int.natAbs).sum :=
                  Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2SP.le j)
              _ < (2 ^ (L + 1)) ^ j * 2 ^ L := Nat.mul_lt_mul_of_pos_left hMG (by positivity)
              _ = 2 ^ ((L + 1) * j + L) := by rw [← pow_mul, ← pow_add]
          have hlen_nat := length_encodeBinaryNat_le_of_lt_two_pow _ _ hnat
          rw [length_encodeBinaryInt]
          have hmul : (L + 1) * j ≤ (L + 1) * L := Nat.mul_le_mul_left _ hj_le; nlinarith
      have hlist := length_encodeBinaryIntList_le_of_bound hz_len
      have hHL : (polyPseudoDivAux P G j).length ≤ L := hH_len.trans hG_len
      simp only [S, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      have hm1 : 2 * (polyPseudoDivAux P G j).length * (L * L + 2 * L + 1) ≤
          2 * L * (L * L + 2 * L + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hHL)
      omega).of_eq fun ⟨P, G⟩ ↦ rfl
  have hcd0 : ComputableInPolyTime enc encodeBinaryInt (fun p ↦ p.1.getLastD 0) :=
    (pbintL_getD pfst (psub (pbintL_len pfst) (pconst 1))).of_eq fun ⟨P, _⟩ ↦ by
      rw [getLastD_eq_getD_length_sub_one]
  have hchk := ((ple (pconst 2) (pbintL_len pfst)).and (pbint_lt (pconst 0) hcd0)).and
    ((pbintL_len hrem).forall_lt (pbint_eq (pbintL_getD (pfst.comp hrem) psnd) (pconst 0)))
  refine hchk.of_eq fun ⟨P, G⟩ ↦ ?_
  rw [polyPseudoDivIsZero_def]; simp only [Function.comp_apply]; congr 1
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  simp only [List.mem_range, decide_eq_true_eq]
  exact ⟨fun h z hz ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using h i hi,
    fun h i hi ↦ by
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using
        h _ (List.getElem_mem hi)⟩

/-! ### Section 3: Exact Root-of-Unity Order Detection (`detectROUOrder`) -/

private def xPowSubOneCoeffs (n : ℕ) : List ℤ :=
  if n = 0 then []
  else (List.range (n + 1)).map fun i ↦ if i = 0 then -1 else if i = n then 1 else 0

private lemma ofCoeffList_xPowSubOneCoeffs {n : ℕ} (hn : 0 < n) :
    ofCoeffList (xPowSubOneCoeffs n) = X ^ n - 1 := by
  rw [xPowSubOneCoeffs, ite_eq_right_iff.mpr (fun h ↦ absurd h hn.ne')]
  ext idx; rw [coeff_ofCoeffList, coeff_sub, coeff_X_pow, coeff_one]
  by_cases hle : idx < n + 1
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hle, Option.map_some,
      Option.getD_some]; split_ifs <;> omega
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
    split_ifs <;> omega

private lemma computableInPolyTime_xPowSubOneCoeffs :
    ComputableInPolyTime unaryUnit encodeBinaryIntList xPowSubOneCoeffs := by
  have hbody := computableInPolyTime_build_intList
    (padd (computableInPolyTime_id unaryUnit) (pconst 1))
    (ComputableInPolyTime.ite (peq psnd (pconst 0)) (pconst (-1))
      (ComputableInPolyTime.ite (peq psnd pfst) (pconst 1) (pconst 0)))
  exact (ComputableInPolyTime.ite (peq (computableInPolyTime_id unaryUnit) (pconst 0))
    (pconst []) hbody).of_eq fun n ↦ by
      rw [xPowSubOneCoeffs]; by_cases hn : n = 0 <;> simp [hn]

private def detectROUOrderAux (P : List ℤ) : ℕ → ℕ
  | 0 => 0
  | t + 1 =>
    let prev := detectROUOrderAux P t
    if prev ≠ 0 then prev
    else if polyPseudoDivIsZero P (xPowSubOneCoeffs (t + 1)) then t + 1 else 0

/-- Exact multiplicative order detector for the base encoded by `P`, returning `orderOf α` if `α`
is a root of unity and `0` otherwise. -/
def detectROUOrder (P : List ℤ) : ℕ := detectROUOrderAux P (2 * (P.length - 1) ^ 2)

private lemma detectROUOrder_def (P : List ℤ) :
    detectROUOrder P = detectROUOrderAux P (2 * (P.length - 1) ^ 2) := rfl

private lemma detectROUOrderAux_le (P : List ℤ) (t : ℕ) : detectROUOrderAux P t ≤ t := by
  induction t with | zero => simp [detectROUOrderAux] | succ t ih =>
    rw [detectROUOrderAux]; split_ifs <;> omega

private lemma detectROUOrderAux_spec (P : List ℤ) (t : ℕ) :
    (detectROUOrderAux P t = 0 →
      ∀ m, 1 ≤ m → m ≤ t → polyPseudoDivIsZero P (xPowSubOneCoeffs m) = false) ∧
    (detectROUOrderAux P t ≠ 0 →
      1 ≤ detectROUOrderAux P t ∧ detectROUOrderAux P t ≤ t ∧
      polyPseudoDivIsZero P (xPowSubOneCoeffs (detectROUOrderAux P t)) = true ∧
      ∀ m, 1 ≤ m → m < detectROUOrderAux P t →
        polyPseudoDivIsZero P (xPowSubOneCoeffs m) = false) := by
  induction t with
  | zero => exact ⟨fun _ m hm1 hm0 ↦ by omega, fun h ↦ absurd rfl h⟩
  | succ t ih =>
    rcases ih with ⟨ih0, ihpos⟩; rw [detectROUOrderAux]
    by_cases hp : detectROUOrderAux P t = 0
    · simp only [hp, ne_eq, not_true_eq_false, ↓reduceIte]
      by_cases hdiv : polyPseudoDivIsZero P (xPowSubOneCoeffs (t + 1)) = true
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdiv h)]
        exact ⟨fun h ↦ by omega,
          fun _ ↦ ⟨by omega, le_rfl, hdiv, fun m hm1 hm ↦ ih0 hp m hm1 (by omega)⟩⟩
      · have hdivF := Bool.eq_false_iff.mpr hdiv
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdiv)]
        exact ⟨fun _ m hm1 hm ↦ by
            rcases eq_or_lt_of_le hm with rfl | _
            · exact hdivF
            · exact ih0 hp m hm1 (by omega),
          fun h ↦ absurd rfl h⟩
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]
      obtain ⟨h1, h2, h3, h4⟩ := ihpos hp
      exact ⟨fun h ↦ absurd h hp, fun _ ↦ ⟨h1, h2.trans (Nat.le_succ t), h3, h4⟩⟩

private lemma orderOf_le_two_mul_natDegree_sq_local {α : AlgebraicClosure ℚ}
    (h : IsOfFinOrder α) :
    1 ≤ orderOf α ∧ orderOf α ≤ 2 * (minpoly ℚ α).natDegree ^ 2 := by
  have hpos := orderOf_pos_iff.mpr h
  have hprim := IsPrimitiveRoot.orderOf α
  have hζ_intZ := hprim.isIntegral hpos
  have htot := hprim.totient_le_degree_minpoly
  have hdeg : (minpoly ℚ α).natDegree = (minpoly ℤ α).natDegree := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hζ_intZ,
      (minpoly.monic hζ_intZ).natDegree_map]; rfl
  exact ⟨hpos, (Nat.le_two_mul_totient_sq (orderOf α)).trans
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (htot.trans_eq hdeg.symm) 2))⟩

/-- Exact correctness of `detectROUOrder` on the primitive minimal polynomial encoding of `α`. -/
theorem detectROUOrder_eq (α : AlgebraicClosure ℚ) [Decidable (IsOfFinOrder α)] :
    let P := (List.range ((TauCeti.primitiveMinpoly α).natDegree + 1)).map
      (TauCeti.primitiveMinpoly α).coeff
    detectROUOrder P = if IsOfFinOrder α then orderOf α else 0 := by
  intro P
  have hP_len : P.length - 1 = (minpoly ℚ α).natDegree := by
    dsimp only [P]; rw [List.length_map, List.length_range, Nat.add_sub_cancel,
      TauCeti.natDegree_primitiveMinpoly]
  have hchar : ∀ m, 1 ≤ m → (polyPseudoDivIsZero P (xPowSubOneCoeffs m) = true ↔ α ^ m = 1) := by
    intro m hm
    have h := polyPseudoDivIsZero_eq_true_iff_aeval α (xPowSubOneCoeffs m); dsimp only at h
    rw [h, ofCoeffList_xPowSubOneCoeffs hm, map_sub, map_pow, map_one, aeval_X, sub_eq_zero]
  rw [detectROUOrder_def, hP_len]
  obtain ⟨hspec0, hspecPos⟩ := detectROUOrderAux_spec P (2 * (minpoly ℚ α).natDegree ^ 2)
  split_ifs with hfin
  · obtain ⟨h1, hle⟩ := orderOf_le_two_mul_natDegree_sq_local hfin
    by_cases h0 : detectROUOrderAux P (2 * (minpoly ℚ α).natDegree ^ 2) = 0
    · have hfalse := hspec0 h0 (orderOf α) h1 hle
      have htrue := (hchar (orderOf α) h1).mpr (pow_orderOf_eq_one α)
      simp [hfalse] at htrue
    · obtain ⟨hn1, _, hdiv, hmin⟩ := hspecPos h0
      have hdvd : orderOf α ∣ _ := orderOf_dvd_of_pow_eq_one ((hchar _ hn1).mp hdiv)
      rcases eq_or_lt_of_le (Nat.le_of_dvd hn1 hdvd) with heq | hlt
      · exact heq.symm
      · have hfalse := hmin (orderOf α) h1 hlt
        have htrue := (hchar (orderOf α) h1).mpr (pow_orderOf_eq_one α)
        simp [hfalse] at htrue
  · by_cases h0 : detectROUOrderAux P (2 * (minpoly ℚ α).natDegree ^ 2) = 0
    · exact h0
    · obtain ⟨hn1, _, hdiv, _⟩ := hspecPos h0
      exact absurd (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, hn1, (hchar _ hn1).mp hdiv⟩) hfin

/-- Computing `detectROUOrder` on `encodeBinaryIntList P` is polynomial-time computable. -/
theorem computableInPolyTime_detectROUOrder :
    ComputableInPolyTime encodeBinaryIntList unaryUnit detectROUOrder := by
  let encS := encodeProdList (encodeProdList encodeBinaryIntList unaryUnit) unaryUnit
  have hd := psub computableInPolyTime_binaryIntList_length (pconst 1)
  have hk1 : ComputableInPolyTime encS unaryUnit (fun q : (List ℤ × ℕ) × ℕ ↦ q.1.2 + 1) :=
    padd (pfst.comp psnd) (pconst 1)
  have htest := (((pfst.comp pfst).prodMk (hk1.comp computableInPolyTime_xPowSubOneCoeffs)).comp
    computableInPolyTime_polyPseudoDivIsZero)
  have hstep : ComputableInPolyTime encS unaryUnit
      (fun q : (List ℤ × ℕ) × ℕ ↦ if q.2 ≠ 0 then q.2
        else if polyPseudoDivIsZero q.1.1 (xPowSubOneCoeffs (q.1.2 + 1)) then q.1.2 + 1 else 0) :=
    (ComputableInPolyTime.ite (peq psnd (pconst 0)).not psnd
      (ComputableInPolyTime.ite htest hk1 (pconst 0))).of_eq fun ⟨⟨_, _⟩, _⟩ ↦ by
        simp [Function.comp_apply]
  let S : Polynomial ℕ := Polynomial.C 2 * Polynomial.X * Polynomial.X
  exact (computableInPolyTime_iterate_unaryNat (bound := fun P : List ℤ ↦ 2 * (P.length - 1) ^ 2)
    detectROUOrderAux (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    ((pmul (pconst 2) (pmul hd hd)).of_eq fun P ↦ by ring) (pconst 0) hstep S fun P j hj ↦ by
      have hlen_le := length_le_length_encodeBinaryIntList P
      have hj1 := (detectROUOrderAux_le P j).trans hj
      simp only [S, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      nlinarith [Nat.sub_le P.length 1]).of_eq fun P ↦ (detectROUOrder_def P).symm

/-! ### Section 4: Raw Input Cursor Extraction and Alignment -/

private def clampedNatAt (xs : List ℤ) (idx : ℕ) : ℕ :=
  let z := xs.getD idx 0; if 0 ≤ z then min z.natAbs xs.length else 0

private lemma clampedNatAt_le (xs : List ℤ) (idx : ℕ) : clampedNatAt xs idx ≤ xs.length := by
  rw [clampedNatAt]; split_ifs <;> [exact min_le_right _ _; exact Nat.zero_le _]

private lemma clampedNatAt_eq_of_le {xs : List ℤ} {idx n : ℕ}
    (hget : xs.getD idx 0 = (n : ℤ)) (hle : n ≤ xs.length) : clampedNatAt xs idx = n := by
  rw [clampedNatAt, hget]; simp [hle]

private lemma computableInPolyTime_clampedNatAt :
    ComputableInPolyTime (encodeProdList encodeBinaryIntList unaryUnit) unaryUnit
      (fun p ↦ clampedNatAt p.1 p.2) := by
  have hz := computableInPolyTime_binaryIntList_getD
  exact (ComputableInPolyTime.ite (pbint_le (pconst 0) hz)
    (pbnat_min (hz.comp computableInPolyTime_int_natAbs) (pbintL_len pfst)) (pconst 0)).of_eq
    fun ⟨xs, idx⟩ ↦ by rw [clampedNatAt]; simp only [Function.comp_apply, decide_eq_true_eq]

private def rawBasePos (xs : List ℤ) : ℕ → ℕ
  | 0 => 3
  | t + 1 => let p := rawBasePos xs t; p + 1 + clampedNatAt xs p

private def rawLhsStart (xs : List ℤ) : ℕ := rawBasePos xs (clampedNatAt xs 0) + 1

private def rawVecPosAux (xs : List ℤ) (base : ℕ) : ℕ → ℕ
  | 0 => base
  | t + 1 => let q := rawVecPosAux xs base t; q + 1 + 2 * clampedNatAt xs q

private def rawLhsRowPos (xs : List ℤ) : ℕ → ℕ
  | 0 => rawLhsStart xs
  | t + 1 => let p := rawLhsRowPos xs t; rawVecPosAux xs (p + 1) (clampedNatAt xs p)

private def rawLhsVecPos (xs : List ℤ) (i j : ℕ) : ℕ := rawVecPosAux xs (rawLhsRowPos xs i + 1) j

private def rawRhsStart (xs : List ℤ) : ℕ := rawLhsRowPos xs (clampedNatAt xs 0) + 1

private def rawRhsVecPos (xs : List ℤ) (i : ℕ) : ℕ := rawVecPosAux xs (rawRhsStart xs) i

/-- Slice of `basePolyCoeffs[i]` extracted from `RawExpSystemInput.toIntList`. -/
def rawBasePolySlice (xs : List ℤ) (i : ℕ) : List ℤ :=
  let p := rawBasePos xs i
  (List.range (clampedNatAt xs p)).map fun h ↦ xs.getD (p + 1 + h) 0

private lemma rawBasePolySlice_def (xs : List ℤ) (i : ℕ) :
    rawBasePolySlice xs i =
      let p := rawBasePos xs i
      (List.range (clampedNatAt xs p)).map fun h ↦ xs.getD (p + 1 + h) 0 := rfl

private lemma rawBasePos_le (xs : List ℤ) (t : ℕ) :
    rawBasePos xs t ≤ 3 + t * (1 + xs.length) := by
  induction t with | zero => simp [rawBasePos] | succ t ih =>
    have := clampedNatAt_le xs (rawBasePos xs t); simp [rawBasePos]; nlinarith

private lemma rawVecPosAux_le (xs : List ℤ) (base t : ℕ) :
    rawVecPosAux xs base t ≤ base + t * (1 + 2 * xs.length) := by
  induction t with | zero => simp [rawVecPosAux] | succ t ih =>
    have := clampedNatAt_le xs (rawVecPosAux xs base t); simp [rawVecPosAux]; nlinarith

private lemma rawLhsRowPos_le (xs : List ℤ) (t : ℕ) :
    rawLhsRowPos xs t ≤
      4 + xs.length * (1 + xs.length) + t * (1 + xs.length * (1 + 2 * xs.length)) := by
  induction t with
  | zero =>
    rw [rawLhsRowPos, rawLhsStart]
    have h1 := rawBasePos_le xs (clampedNatAt xs 0); have h2 := clampedNatAt_le xs 0; nlinarith
  | succ t ih =>
    rw [rawLhsRowPos]
    have h1 := rawVecPosAux_le xs (rawLhsRowPos xs t + 1) (clampedNatAt xs (rawLhsRowPos xs t))
    have h2 := clampedNatAt_le xs (rawLhsRowPos xs t)
    have h3 := Nat.mul_le_mul_right (1 + 2 * xs.length) h2; nlinarith

private lemma computableInPolyTime_rawBasePos :
    ComputableInPolyTime (encodeProdList encodeBinaryIntList unaryUnit) unaryUnit
      (fun p ↦ rawBasePos p.1 p.2) := by
  let enc := encodeProdList encodeBinaryIntList unaryUnit
  let encS := encodeProdList (encodeProdList enc unaryUnit) unaryUnit
  have hxs : ComputableInPolyTime encS encodeBinaryIntList (fun q ↦ q.1.1.1) :=
    (pfst.comp pfst).comp pfst
  have hstep :=
    padd (padd psnd (pconst 1)) ((hxs.prodMk psnd).comp computableInPolyTime_clampedNatAt)
  let S : Polynomial ℕ := Polynomial.C 3 + Polynomial.X * (Polynomial.C 1 + Polynomial.X)
  exact computableInPolyTime_iterate_unaryNat (fun p k ↦ rawBasePos p.1 k)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) psnd (pconst 3) hstep S fun ⟨xs, t⟩ j hj ↦ by
      dsimp only [enc] at *
      have hL : (encodeProdList encodeBinaryIntList unaryUnit (xs, t)).length =
          (encodeBinaryIntList xs).length + t := by
        rw [length_encodeProdList, length_unaryUnit]
      have hx : xs.length ≤ (encodeProdList encodeBinaryIntList unaryUnit (xs, t)).length :=
        (length_le_length_encodeBinaryIntList xs).trans (by omega)
      have hjL : j ≤ (encodeProdList encodeBinaryIntList unaryUnit (xs, t)).length :=
        hj.trans (by omega)
      have hb := rawBasePos_le xs j
      simp only [S, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
      nlinarith

private lemma computableInPolyTime_rawLhsStart :
    ComputableInPolyTime encodeBinaryIntList unaryUnit rawLhsStart :=
  (padd (((computableInPolyTime_id encodeBinaryIntList).prodMk
    (((computableInPolyTime_id encodeBinaryIntList).prodMk (pconst 0)).comp
      computableInPolyTime_clampedNatAt)).comp computableInPolyTime_rawBasePos) (pconst 1)).of_eq
    fun _ ↦ rfl

private lemma computableInPolyTime_rawVecPosAux :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeBinaryIntList unaryUnit) unaryUnit) unaryUnit
      (fun p ↦ rawVecPosAux p.1.1 p.1.2 p.2) := by
  let enc := encodeProdList (encodeProdList encodeBinaryIntList unaryUnit) unaryUnit
  let encS := encodeProdList (encodeProdList enc unaryUnit) unaryUnit
  have hxs : ComputableInPolyTime encS encodeBinaryIntList (fun q ↦ q.1.1.1.1) :=
    ((pfst.comp pfst).comp pfst).comp pfst
  have hstep := padd (padd psnd (pconst 1))
    (pmul (pconst 2) ((hxs.prodMk psnd).comp computableInPolyTime_clampedNatAt))
  let S : Polynomial ℕ :=
    Polynomial.X + Polynomial.X * (Polynomial.C 1 + Polynomial.C 2 * Polynomial.X)
  exact computableInPolyTime_iterate_unaryNat (fun p k ↦ rawVecPosAux p.1.1 p.1.2 k)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) psnd (pfst.comp psnd) hstep S fun ⟨⟨xs, b⟩, t⟩ j hj ↦ by
      set L := (enc ((xs, b), t)).length
      have hL : L = (encodeBinaryIntList xs).length + (b + t) := by
        dsimp only [L, enc]
        rw [length_encodeProdList, length_encodeProdList, length_unaryUnit, length_unaryUnit,
          add_assoc]
      have hx : xs.length ≤ L :=
        (length_le_length_encodeBinaryIntList xs).trans (by omega)
      have hbL : b ≤ L := by omega
      have hjL : j ≤ L := hj.trans (by omega)
      have hb := rawVecPosAux_le xs b j
      change rawVecPosAux xs b j ≤ S.eval L
      simp only [S, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
      have hm := Nat.mul_le_mul hjL (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hx) 1); omega

private lemma computableInPolyTime_rawLhsRowPos :
    ComputableInPolyTime (encodeProdList encodeBinaryIntList unaryUnit) unaryUnit
      (fun p ↦ rawLhsRowPos p.1 p.2) := by
  let enc := encodeProdList encodeBinaryIntList unaryUnit
  let encS := encodeProdList (encodeProdList enc unaryUnit) unaryUnit
  have hxs : ComputableInPolyTime encS encodeBinaryIntList (fun q ↦ q.1.1.1) :=
    (pfst.comp pfst).comp pfst
  have hstep := ((hxs.prodMk (padd psnd (pconst 1))).prodMk
    ((hxs.prodMk psnd).comp computableInPolyTime_clampedNatAt)).comp
    computableInPolyTime_rawVecPosAux
  let S : Polynomial ℕ :=
    Polynomial.C 4 + Polynomial.X * (Polynomial.C 1 + Polynomial.X) +
      Polynomial.X *
        (Polynomial.C 1 + Polynomial.X * (Polynomial.C 1 + Polynomial.C 2 * Polynomial.X))
  exact computableInPolyTime_iterate_unaryNat (fun p k ↦ rawLhsRowPos p.1 k)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) psnd (pfst.comp computableInPolyTime_rawLhsStart) hstep S
    fun ⟨xs, t⟩ j hj ↦ by
      set L := (enc (xs, t)).length
      have hL : L = (encodeBinaryIntList xs).length + t := by
        simp [L, enc, length_encodeProdList, length_unaryUnit]
      have hx : xs.length ≤ L := (length_le_length_encodeBinaryIntList xs).trans (by omega)
      have hjL : j ≤ L := hj.trans (by omega); have hb := rawLhsRowPos_le xs j
      simp only [S, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
      have h1 : xs.length * (1 + xs.length) ≤ L * (1 + L) := Nat.mul_le_mul hx (by omega)
      have h2 : xs.length * (1 + 2 * xs.length) ≤ L * (1 + 2 * L) := Nat.mul_le_mul hx (by omega)
      have h3 := Nat.mul_le_mul hjL (Nat.add_le_add_left h2 1); omega

private lemma computableInPolyTime_rawLhsVecPos :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeBinaryIntList unaryUnit) unaryUnit) unaryUnit
      (fun p ↦ rawLhsVecPos p.1.1 p.1.2 p.2) :=
  ((((pfst.comp pfst).prodMk (padd (pfst.comp computableInPolyTime_rawLhsRowPos)
    (pconst 1))).prodMk psnd).comp computableInPolyTime_rawVecPosAux).of_eq
    fun ⟨⟨_, _⟩, _⟩ ↦ rfl

private lemma computableInPolyTime_rawRhsStart :
    ComputableInPolyTime encodeBinaryIntList unaryUnit rawRhsStart :=
  (padd (((computableInPolyTime_id encodeBinaryIntList).prodMk
    (((computableInPolyTime_id encodeBinaryIntList).prodMk (pconst 0)).comp
      computableInPolyTime_clampedNatAt)).comp computableInPolyTime_rawLhsRowPos)
    (pconst 1)).of_eq fun _ ↦ rfl

private lemma computableInPolyTime_rawRhsVecPos :
    ComputableInPolyTime (encodeProdList encodeBinaryIntList unaryUnit) unaryUnit
      (fun p ↦ rawRhsVecPos p.1 p.2) :=
  (((pfst.prodMk (pfst.comp computableInPolyTime_rawRhsStart)).prodMk psnd).comp
    computableInPolyTime_rawVecPosAux).of_eq fun ⟨_, _⟩ ↦ rfl

/-- Extracting `basePolyCoeffs[i]` from `RawExpSystemInput.toIntList` is poly-time computable. -/
theorem computableInPolyTime_rawBasePolySlice :
    ComputableInPolyTime (encodeProdList encodeBinaryIntList unaryUnit) encodeBinaryIntList
      (fun p ↦ rawBasePolySlice p.1 p.2) := by
  have hp := computableInPolyTime_rawBasePos
  have hlen := (pfst.prodMk hp).comp computableInPolyTime_clampedNatAt
  have hget := pbintL_getD (pfst.comp pfst) (padd (padd (pfst.comp hp) (pconst 1)) psnd)
  exact (computableInPolyTime_build_intList hlen hget).of_eq fun ⟨xs, i⟩ ↦
    (rawBasePolySlice_def xs i).symm

private def encBasePoly (cs : List ℤ) : List ℤ := (cs.length : ℤ) :: cs
private def encPairVec (vec : List (ℤ × ℤ)) : List ℤ :=
  (vec.length : ℤ) :: vec.flatMap (fun p ↦ [p.1, p.2])
private def encLhsRow (row : List (List (ℤ × ℤ))) : List ℤ :=
  (row.length : ℤ) :: row.flatMap encPairVec
private def rawP0 (inp : RawExpSystemInput) : List ℤ :=
  [(inp.numEqs : ℤ), (inp.numVars : ℤ), (inp.basePolyCoeffs.length : ℤ)]
private def rawP1 (inp : RawExpSystemInput) : List ℤ :=
  rawP0 inp ++ inp.basePolyCoeffs.flatMap encBasePoly ++ [(inp.lhsCoords.length : ℤ)]
private def rawP2 (inp : RawExpSystemInput) : List ℤ :=
  rawP1 inp ++ inp.lhsCoords.flatMap encLhsRow ++ [(inp.rhsCoords.length : ℤ)]

private lemma encBasePoly_len (cs : List ℤ) : (encBasePoly cs).length = 1 + cs.length := by
  simp [encBasePoly]; omega

private lemma encPairVec_len (vec : List (ℤ × ℤ)) :
    (encPairVec vec).length = 1 + 2 * vec.length := by
  have hfm : (vec.flatMap (fun p ↦ [p.1, p.2])).length = 2 * vec.length := by
    induction vec with | nil => rfl | cons _ _ ih => simp [ih]; omega
  simp [encPairVec, hfm]; omega

private lemma encLhsRow_len (row : List (List (ℤ × ℤ))) :
    (encLhsRow row).length = 1 + (row.flatMap encPairVec).length := by simp [encLhsRow]; omega

private lemma encPairVec_getD {vec : List (ℤ × ℤ)} {m : ℕ} (hm : m < vec.length) :
    (encPairVec vec).getD (1 + 2 * m) 0 = vec[m].1 ∧
      (encPairVec vec).getD (1 + 2 * m + 1) 0 = vec[m].2 := by
  have hfm : ∀ (l : List (ℤ × ℤ)) (r : ℕ) (hr : r < l.length),
      (l.flatMap (fun p ↦ [p.1, p.2])).getD (2 * r) 0 = l[r].1 ∧
      (l.flatMap (fun p ↦ [p.1, p.2])).getD (2 * r + 1) 0 = l[r].2 := fun l ↦ by
    induction l with
    | nil => intro _ hr; cases hr
    | cons p ps ih =>
      intro r hr; cases r with | zero => simp | succ r =>
        simpa [show 2 * (r + 1) = 2 * r + 2 by omega,
          show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega] using ih r (by simpa using hr)
  obtain ⟨h1, h2⟩ := hfm vec m hm
  have hc : ∀ idx, (encPairVec vec).getD (1 + idx) 0 =
      (vec.flatMap (fun p ↦ [p.1, p.2])).getD idx 0 := fun idx ↦ by
    simp [encPairVec, Nat.add_comm 1 idx]
  exact ⟨(hc (2 * m)).trans h1,
    by rw [show 1 + 2 * m + 1 = 1 + (2 * m + 1) by omega]; exact (hc (2 * m + 1)).trans h2⟩

private lemma getD_append_flatMap {α : Type*} (g : α → List ℤ) :
    ∀ (m : ℕ) (L : List α) (pref suff : List ℤ) (r : ℕ) (hm : m < L.length),
      r < (g L[m]).length →
      (pref ++ L.flatMap g ++ suff).getD (pref.length + ((L.take m).flatMap g).length + r) 0 =
        (g L[m]).getD r 0
  | 0, a :: _, pref, suff, r, _, hr => by
    simp only [List.take_zero, List.flatMap_nil, List.length_nil, add_zero, List.flatMap_cons,
      List.append_assoc, List.getElem_cons_zero] at hr ⊢
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left hr]
  | m + 1, a :: L', pref, suff, r, hm, hr => by
    simpa only [List.flatMap_cons, List.take_succ_cons, List.length_append, List.append_assoc,
      add_assoc, List.getElem_cons_succ] using
      getD_append_flatMap g m L' (pref ++ g a) suff r (by simpa using hm) hr

private lemma list_take_split {α : Type*} {L : List α} {t : ℕ} (ht : t < L.length) :
    L = L.take t ++ L[t] :: L.drop (t + 1) :=
  (List.take_append_drop t L).symm.trans
    (congrArg (L.take t ++ ·) (List.cons_getElem_drop_succ (h := ht)).symm)

private lemma length_flatMap_ge_single {α : Type*} (g : α → List ℤ) {L : List α} {t : ℕ}
    (ht : t < L.length) : (g L[t]).length ≤ (L.flatMap g).length := by
  have hsplit := congrArg (List.length ∘ List.flatMap g) (list_take_split ht)
  simp only [Function.comp_apply, List.flatMap_append, List.flatMap_cons,
    List.length_append] at hsplit; omega

private lemma length_encPairVec_list_ge (l : List (List (ℤ × ℤ))) :
    l.length ≤ (l.flatMap encPairVec).length := by
  induction l with | nil => simp | cons v vs ih => simp [encPairVec_len]; omega

private lemma toIntList_eq_parts (inp : RawExpSystemInput) :
    inp.toIntList = rawP0 inp ++ inp.basePolyCoeffs.flatMap encBasePoly ++
      [(inp.lhsCoords.length : ℤ)] ++ inp.lhsCoords.flatMap encLhsRow ++
      [(inp.rhsCoords.length : ℤ)] ++ inp.rhsCoords.flatMap encPairVec := rfl

private lemma rawVecPosAux_eq_of_flatMap (xs pref suff : List ℤ) (vecs : List (List (ℤ × ℤ)))
    (hxs : xs = pref ++ vecs.flatMap encPairVec ++ suff) :
    ∀ t ≤ vecs.length, rawVecPosAux xs pref.length t =
      pref.length + ((vecs.take t).flatMap encPairVec).length := by
  intro t ht; induction t with
  | zero => simp [rawVecPosAux]
  | succ t ih =>
    rw [rawVecPosAux, ih (Nat.le_of_succ_le ht)]
    have hget := getD_append_flatMap encPairVec t vecs pref suff 0 ht (by simp [encPairVec])
    rw [← hxs, add_zero] at hget
    have h1 := length_flatMap_ge_single encPairVec ht; have h2 := encPairVec_len vecs[t]
    have hle : vecs[t].length ≤ xs.length := by
      rw [hxs, List.length_append, List.length_append]; omega
    have hget' : xs.getD (pref.length + ((vecs.take t).flatMap encPairVec).length) 0 =
        (vecs[t].length : ℤ) := by simpa [encPairVec] using hget
    rw [clampedNatAt_eq_of_le hget' hle, List.take_succ_eq_append_getElem ht,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append, encPairVec_len]; omega

private lemma rawBasePos_eq_of_encodes {s k : ℕ} {E : ExpSystem s k} {inp : RawExpSystemInput}
    (henc : inp.Encodes E) :
    ∀ t ≤ s, rawBasePos inp.toIntList t =
      (rawP0 inp).length + ((inp.basePolyCoeffs.take t).flatMap encBasePoly).length := by
  rcases henc with ⟨rfl, rfl, hbase, _, _⟩
  have hB_len : inp.basePolyCoeffs.length = inp.numEqs := by simp [hbase]
  let suff := [(inp.lhsCoords.length : ℤ)] ++ inp.lhsCoords.flatMap encLhsRow ++
    [(inp.rhsCoords.length : ℤ)] ++ inp.rhsCoords.flatMap encPairVec
  have hxs : inp.toIntList = rawP0 inp ++ inp.basePolyCoeffs.flatMap encBasePoly ++ suff := by
    rw [toIntList_eq_parts]; simp [suff, List.append_assoc]
  intro t ht; induction t with
  | zero => simp [rawBasePos, rawP0]
  | succ t ih =>
    rw [rawBasePos, ih (Nat.le_of_succ_le ht)]
    have ht_lt : t < inp.basePolyCoeffs.length := by omega
    have hget := getD_append_flatMap encBasePoly t inp.basePolyCoeffs (rawP0 inp) suff 0 ht_lt
      (by simp [encBasePoly])
    rw [← hxs, add_zero] at hget
    have hget' : inp.toIntList.getD
        ((rawP0 inp).length + ((inp.basePolyCoeffs.take t).flatMap encBasePoly).length) 0 =
        (inp.basePolyCoeffs[t].length : ℤ) := by simpa [encBasePoly] using hget
    have h1 := length_flatMap_ge_single encBasePoly ht_lt
    have h2 := encBasePoly_len inp.basePolyCoeffs[t]
    have hle : inp.basePolyCoeffs[t].length ≤ inp.toIntList.length := by
      rw [hxs, List.length_append, List.length_append]; omega
    rw [clampedNatAt_eq_of_le hget' hle, List.take_succ_eq_append_getElem ht_lt,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append, encBasePoly_len]; omega

private lemma clampedNatAt_zero_of_encodes {s k : ℕ} {E : ExpSystem s k} {inp : RawExpSystemInput}
    (henc : inp.Encodes E) : clampedNatAt inp.toIntList 0 = s := by
  rcases henc with ⟨rfl, _, hbase, _, _⟩
  have hB_len : inp.basePolyCoeffs.length = inp.numEqs := by simp [hbase]
  have hs_le : inp.numEqs ≤ inp.toIntList.length := by
    rw [toIntList_eq_parts]
    have h1 : inp.basePolyCoeffs.length ≤ (inp.basePolyCoeffs.flatMap encBasePoly).length := by
      induction inp.basePolyCoeffs with | nil => simp | cons _ _ _ =>
        simp [encBasePoly_len]; omega
    simp only [List.length_append]; omega
  exact clampedNatAt_eq_of_le (by rw [toIntList_eq_parts]; rfl) hs_le

private lemma rawLhsStart_eq_of_encodes {s k : ℕ} {E : ExpSystem s k} {inp : RawExpSystemInput}
    (henc : inp.Encodes E) : rawLhsStart inp.toIntList = (rawP1 inp).length := by
  have henc' := henc; rcases henc with ⟨rfl, _, hbase, _, _⟩
  have hB_len : inp.basePolyCoeffs.length = inp.numEqs := by simp [hbase]
  rw [rawLhsStart, clampedNatAt_zero_of_encodes henc', rawBasePos_eq_of_encodes henc' _ le_rfl,
    List.take_of_length_le hB_len.le]
  simp [rawP1, rawP0, List.length_append]; omega

private lemma rawLhsRowPos_eq_of_encodes {s k : ℕ} {E : ExpSystem s k} {inp : RawExpSystemInput}
    (henc : inp.Encodes E) :
    ∀ t ≤ s, rawLhsRowPos inp.toIntList t =
      (rawP1 inp).length + ((inp.lhsCoords.take t).flatMap encLhsRow).length := by
  have henc' := henc; rcases henc with ⟨rfl, _, _, hlhs, _⟩
  let suff := [(inp.rhsCoords.length : ℤ)] ++ inp.rhsCoords.flatMap encPairVec
  have hxs : inp.toIntList = rawP1 inp ++ inp.lhsCoords.flatMap encLhsRow ++ suff := by
    rw [toIntList_eq_parts]; simp [rawP1, suff, List.append_assoc]
  have hL_len : inp.lhsCoords.length = inp.numEqs := by simp [hlhs]
  have hstart := rawLhsStart_eq_of_encodes henc'
  intro t ht; induction t with
  | zero => simp [rawLhsRowPos, hstart]
  | succ t ih =>
    rw [rawLhsRowPos, ih (Nat.le_of_succ_le ht)]
    have ht_lt : t < inp.lhsCoords.length := by omega
    have hget := getD_append_flatMap encLhsRow t inp.lhsCoords (rawP1 inp) suff 0 ht_lt
      (by simp [encLhsRow])
    rw [← hxs, add_zero] at hget
    have hget' : inp.toIntList.getD
        ((rawP1 inp).length + ((inp.lhsCoords.take t).flatMap encLhsRow).length) 0 =
        (inp.lhsCoords[t].length : ℤ) := by simpa [encLhsRow] using hget
    have h1 := length_flatMap_ge_single encLhsRow ht_lt
    have h2 := length_encPairVec_list_ge inp.lhsCoords[t]; have h3 := encLhsRow_len inp.lhsCoords[t]
    have hle : inp.lhsCoords[t].length ≤ inp.toIntList.length := by
      rw [hxs, List.length_append, List.length_append]; omega
    rw [clampedNatAt_eq_of_le hget' hle]
    let pref2 :=
      rawP1 inp ++ (inp.lhsCoords.take t).flatMap encLhsRow ++ [(inp.lhsCoords[t].length : ℤ)]
    let suff2 := (inp.lhsCoords.drop (t + 1)).flatMap encLhsRow ++ suff
    have hsplit2 : inp.toIntList = pref2 ++ inp.lhsCoords[t].flatMap encPairVec ++ suff2 := by
      have hL := congrArg (List.flatMap encLhsRow) (list_take_split ht_lt)
      simp only [List.flatMap_append, List.flatMap_cons] at hL
      rw [hxs, hL]; simp [pref2, encLhsRow, suff2, suff, List.append_assoc]
    have hpref2 : pref2.length =
        (rawP1 inp).length + ((inp.lhsCoords.take t).flatMap encLhsRow).length + 1 := by
      simp only [pref2, List.length_append, List.length_cons, List.length_nil]
    have haux :=
      rawVecPosAux_eq_of_flatMap inp.toIntList pref2 suff2 inp.lhsCoords[t] hsplit2 _ le_rfl
    rw [hpref2, List.take_length] at haux
    rw [haux, List.take_succ_eq_append_getElem ht_lt, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]; simp only [List.length_append, encLhsRow_len]; omega

private lemma clampedNatAt_one_of_encodes {s k : ℕ} {E : ExpSystem s k} {inp : RawExpSystemInput}
    (henc : inp.Encodes E) (hs : 0 < s) : clampedNatAt inp.toIntList 1 = k := by
  rcases henc with ⟨rfl, rfl, _, hlhs, _⟩
  have h0 : 0 < inp.lhsCoords.length := by simp [hlhs, hs]
  have hrow0 : inp.lhsCoords[0].length = inp.numVars := by simp [hlhs]
  have h1 := length_flatMap_ge_single encLhsRow h0
  have h2 := length_encPairVec_list_ge inp.lhsCoords[0]; have h3 := encLhsRow_len inp.lhsCoords[0]
  have hk_le : inp.numVars ≤ inp.toIntList.length := by
    rw [toIntList_eq_parts]; simp only [List.length_append]; omega
  exact clampedNatAt_eq_of_le (by rw [toIntList_eq_parts]; rfl) hk_le

private lemma getD_map_finRange {α : Type*} (d : α) {n : ℕ} (f : Fin n → α) (x : Fin n) :
    ((List.finRange n).map f).getD x.1 d = f x := by simp [List.getD_eq_getElem?_getD]

/-- On a valid raw encoding `inp.Encodes E`, `rawBasePolySlice inp.toIntList i` equals the dense
coefficient list of `TauCeti.primitiveMinpoly (E.base i)`. -/
theorem rawBasePolySlice_eq_of_encodes {s k : ℕ} {E : ExpSystem s k}
    {inp : RawExpSystemInput} (henc : inp.Encodes E) (i : Fin s) :
    rawBasePolySlice inp.toIntList i =
      (List.range ((TauCeti.primitiveMinpoly (E.base i)).natDegree + 1)).map
        (TauCeti.primitiveMinpoly (E.base i)).coeff := by
  have henc' := henc; rcases henc with ⟨rfl, rfl, hbase, _, _⟩
  let suff := [(inp.lhsCoords.length : ℤ)] ++ inp.lhsCoords.flatMap encLhsRow ++
    [(inp.rhsCoords.length : ℤ)] ++ inp.rhsCoords.flatMap encPairVec
  have hxs : inp.toIntList = rawP0 inp ++ inp.basePolyCoeffs.flatMap encBasePoly ++ suff := by
    rw [toIntList_eq_parts]; simp [suff, List.append_assoc]
  have hp := rawBasePos_eq_of_encodes henc' i (Nat.le_of_lt i.isLt)
  have hi_lt : (i : ℕ) < inp.basePolyCoeffs.length := by simp [hbase, i.isLt]
  have hget0 := getD_append_flatMap encBasePoly i inp.basePolyCoeffs (rawP0 inp) suff 0 hi_lt
    (by simp [encBasePoly])
  rw [← hxs, ← hp, add_zero] at hget0
  have hget0' : inp.toIntList.getD (rawBasePos inp.toIntList i) 0 =
      (inp.basePolyCoeffs[(i : ℕ)].length : ℤ) := by simpa [encBasePoly] using hget0
  have h1 := length_flatMap_ge_single encBasePoly hi_lt
  have h2 := encBasePoly_len inp.basePolyCoeffs[(i : ℕ)]
  have hle : inp.basePolyCoeffs[(i : ℕ)].length ≤ inp.toIntList.length := by
    rw [hxs, List.length_append, List.length_append]; omega
  have hslice : rawBasePolySlice inp.toIntList i = inp.basePolyCoeffs[(i : ℕ)] := by
    rw [rawBasePolySlice_def]; dsimp only; rw [clampedNatAt_eq_of_le hget0' hle]
    refine List.ext_getElem (by simp) fun h hh _ ↦ ?_
    simp only [List.length_map, List.length_range] at hh
    simp only [List.getElem_map, List.getElem_range]
    have hgeth := getD_append_flatMap encBasePoly i inp.basePolyCoeffs (rawP0 inp) suff (h + 1)
      hi_lt (by simp [encBasePoly]; omega)
    rw [← hxs, ← hp, ← add_assoc] at hgeth
    rw [show rawBasePos inp.toIntList i + 1 + h = rawBasePos inp.toIntList i + h + 1 by omega,
      hgeth]
    simp [encBasePoly, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hh]
  rw [hslice]; simp [hbase]

private lemma getD_pairVec_of_flatMap {xs pref suff : List ℤ} {vecs : List (List (ℤ × ℤ))}
    (hxs : xs = pref ++ vecs.flatMap encPairVec ++ suff) {idx m : ℕ}
    (hi : idx < vecs.length) (hm : m < vecs[idx].length) :
    let q := rawVecPosAux xs pref.length idx
    xs.getD (q + 1 + 2 * m) 0 = vecs[idx][m].1 ∧
      xs.getD (q + 1 + 2 * m + 1) 0 = vecs[idx][m].2 := by
  have hq := rawVecPosAux_eq_of_flatMap xs pref suff vecs hxs idx (Nat.le_of_lt hi)
  have hlen : (encPairVec vecs[idx]).length = 1 + 2 * vecs[idx].length := encPairVec_len _
  have hg1 := getD_append_flatMap encPairVec idx vecs pref suff (1 + 2 * m) hi (by omega)
  have hg2 := getD_append_flatMap encPairVec idx vecs pref suff (1 + 2 * m + 1) hi (by omega)
  rw [← hxs, ← hq, ← add_assoc] at hg1 hg2
  obtain ⟨h1, h2⟩ := encPairVec_getD (vec := vecs[idx]) (m := m) hm
  dsimp only; rw [hg1, h1]; rw [← add_assoc] at hg2; rw [hg2, h2]; exact ⟨rfl, rfl⟩

private lemma rawLhsCoord_eq_of_encodes {s k : ℕ} {E : ExpSystem s k} {inp : RawExpSystemInput}
    (henc : inp.Encodes E) (i : Fin s) (j : Fin k)
    (h : Fin (minpoly ℚ (E.base i)).natDegree) :
    let q := rawLhsVecPos inp.toIntList i j
    inp.toIntList.getD (q + 1 + 2 * h) 0 = (E.lhsCoord i j h).num ∧
      inp.toIntList.getD (q + 1 + 2 * h + 1) 0 = ((E.lhsCoord i j h).den : ℤ) := by
  have henc' := henc; rcases henc with ⟨rfl, rfl, _, hlhs, _⟩
  let suff0 := [(inp.rhsCoords.length : ℤ)] ++ inp.rhsCoords.flatMap encPairVec
  have hxs0 : inp.toIntList = rawP1 inp ++ inp.lhsCoords.flatMap encLhsRow ++ suff0 := by
    rw [toIntList_eq_parts]; simp [rawP1, suff0, List.append_assoc]
  have hi_lt : (i : ℕ) < inp.lhsCoords.length := by simp [hlhs, i.isLt]
  let pref :=
    rawP1 inp ++ (inp.lhsCoords.take i).flatMap encLhsRow ++ [(inp.lhsCoords[i].length : ℤ)]
  let suff := (inp.lhsCoords.drop (i + 1)).flatMap encLhsRow ++ suff0
  have hsplit : inp.toIntList = pref ++ inp.lhsCoords[i].flatMap encPairVec ++ suff := by
    have hL := congrArg (List.flatMap encLhsRow) (list_take_split hi_lt)
    simp only [List.flatMap_append, List.flatMap_cons] at hL
    rw [hxs0, hL]; simp [pref, encLhsRow, suff, suff0, List.append_assoc]
  have hpref_len : pref.length = rawLhsRowPos inp.toIntList i + 1 := by
    rw [rawLhsRowPos_eq_of_encodes henc' i (Nat.le_of_lt i.isLt)]
    simp only [pref, List.length_append, List.length_cons, List.length_nil]
  have hj_lt : (j : ℕ) < inp.lhsCoords[i].length := by simp [hlhs, j.isLt]
  have hh_lt : (h : ℕ) < inp.lhsCoords[i][(j : ℕ)].length := by simp [hlhs, h.isLt]
  have hpair := getD_pairVec_of_flatMap hsplit hj_lt hh_lt
  rw [rawLhsVecPos, ← hpref_len]
  have hvec : inp.lhsCoords[i][(j : ℕ)][(h : ℕ)] =
      ((E.lhsCoord i j h).num, ((E.lhsCoord i j h).den : ℤ)) := by
    have hg : ((inp.lhsCoords.getD i.1 []).getD j.1 []).getD h.1 (0, 0) =
        inp.lhsCoords[i][(j : ℕ)][(h : ℕ)] := by
      have hi1 : inp.lhsCoords.getD i.1 [] = inp.lhsCoords[i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt, Option.getD_some]; rfl
      have hj1 : inp.lhsCoords[i].getD j.1 [] = inp.lhsCoords[i][(j : ℕ)] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt, Option.getD_some]
      rw [hi1, hj1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hh_lt, Option.getD_some]
    rw [← hg, hlhs, getD_map_finRange, getD_map_finRange, getD_map_finRange]
  dsimp only at hpair ⊢; rw [hpair.1, hpair.2, hvec]; exact ⟨rfl, rfl⟩

private lemma rawRhsCoord_eq_of_encodes {s k : ℕ} {E : ExpSystem s k} {inp : RawExpSystemInput}
    (henc : inp.Encodes E) (i : Fin s) (h : Fin (minpoly ℚ (E.base i)).natDegree) :
    let q := rawRhsVecPos inp.toIntList i
    inp.toIntList.getD (q + 1 + 2 * h) 0 = (E.rhsCoord i h).num ∧
      inp.toIntList.getD (q + 1 + 2 * h + 1) 0 = ((E.rhsCoord i h).den : ℤ) := by
  have henc' := henc; rcases henc with ⟨rfl, rfl, _, hlhs, hrhs⟩
  have hxs : inp.toIntList = rawP2 inp ++ inp.rhsCoords.flatMap encPairVec ++ [] := by
    rw [toIntList_eq_parts]; simp [rawP2, rawP1, List.append_assoc]
  have hL_len : inp.lhsCoords.length = inp.numEqs := by simp [hlhs]
  have hstart : rawRhsStart inp.toIntList = (rawP2 inp).length := by
    rw [rawRhsStart, clampedNatAt_zero_of_encodes henc',
      rawLhsRowPos_eq_of_encodes henc' _ le_rfl, List.take_of_length_le hL_len.le]
    simp [rawP2, List.length_append, add_assoc]
  have hi_lt : (i : ℕ) < inp.rhsCoords.length := by simp [hrhs, i.isLt]
  have hh_lt : (h : ℕ) < inp.rhsCoords[(i : ℕ)].length := by simp [hrhs, h.isLt]
  have hpair := getD_pairVec_of_flatMap hxs hi_lt hh_lt
  rw [rawRhsVecPos, hstart]
  have hvec : inp.rhsCoords[(i : ℕ)][(h : ℕ)] =
      ((E.rhsCoord i h).num, ((E.rhsCoord i h).den : ℤ)) := by
    have hg : (inp.rhsCoords.getD i.1 []).getD h.1 (0, 0) =
        inp.rhsCoords[(i : ℕ)][(h : ℕ)] := by
      simp [List.getD_eq_getElem?_getD, hi_lt, hh_lt]
    rw [← hg, hrhs, getD_map_finRange, getD_map_finRange]
  dsimp only at hpair ⊢; rw [hpair.1, hpair.2, hvec]; exact ⟨rfl, rfl⟩

/-- Clamped equation count extracted from `RawExpSystemInput.toIntList`. -/
def rawNumEqs (xs : List ℤ) : ℕ := clampedNatAt xs 0

private lemma rawNumEqs_def (xs : List ℤ) : rawNumEqs xs = clampedNatAt xs 0 := rfl

theorem rawNumEqs_eq_of_encodes {s k : ℕ} {E : ExpSystem s k} {inp : RawExpSystemInput}
    (henc : inp.Encodes E) : rawNumEqs inp.toIntList = s :=
  clampedNatAt_zero_of_encodes henc

theorem computableInPolyTime_rawNumEqs :
    ComputableInPolyTime encodeBinaryIntList unaryUnit rawNumEqs :=
  (((computableInPolyTime_id encodeBinaryIntList).prodMk (pconst 0)).comp
    computableInPolyTime_clampedNatAt).of_eq fun _ ↦ rfl

/-- Clamped variable count extracted from `RawExpSystemInput.toIntList` (exact when `0 < s`). -/
def rawNumVarsClamped (xs : List ℤ) : ℕ := clampedNatAt xs 1

private lemma rawNumVarsClamped_def (xs : List ℤ) : rawNumVarsClamped xs = clampedNatAt xs 1 := rfl

theorem rawNumVarsClamped_eq_of_encodes {s k : ℕ} {E : ExpSystem s k} {inp : RawExpSystemInput}
    (henc : inp.Encodes E) (hs : 0 < s) : rawNumVarsClamped inp.toIntList = k :=
  clampedNatAt_one_of_encodes henc hs

theorem computableInPolyTime_rawNumVarsClamped :
    ComputableInPolyTime encodeBinaryIntList unaryUnit rawNumVarsClamped :=
  (((computableInPolyTime_id encodeBinaryIntList).prodMk (pconst 1)).comp
    computableInPolyTime_clampedNatAt).of_eq fun _ ↦ rfl

/-- Numerator of `lhsCoords[i][j][h]` extracted from `RawExpSystemInput.toIntList`. -/
def rawLhsCoordNum (xs : List ℤ) (i j h : ℕ) : ℤ :=
  xs.getD (rawLhsVecPos xs i j + 1 + 2 * h) 0

/-- Denominator of `lhsCoords[i][j][h]` extracted from `RawExpSystemInput.toIntList`. -/
def rawLhsCoordDen (xs : List ℤ) (i j h : ℕ) : ℤ :=
  xs.getD (rawLhsVecPos xs i j + 1 + 2 * h + 1) 0

/-- Numerator of `rhsCoords[i][h]` extracted from `RawExpSystemInput.toIntList`. -/
def rawRhsCoordNum (xs : List ℤ) (i h : ℕ) : ℤ :=
  xs.getD (rawRhsVecPos xs i + 1 + 2 * h) 0

/-- Denominator of `rhsCoords[i][h]` extracted from `RawExpSystemInput.toIntList`. -/
def rawRhsCoordDen (xs : List ℤ) (i h : ℕ) : ℤ :=
  xs.getD (rawRhsVecPos xs i + 1 + 2 * h + 1) 0

theorem rawLhsCoordNum_eq_of_encodes {s k : ℕ} {E : ExpSystem s k} {inp : RawExpSystemInput}
    (henc : inp.Encodes E) (i : Fin s) (j : Fin k) (h : Fin (minpoly ℚ (E.base i)).natDegree) :
    rawLhsCoordNum inp.toIntList i j h = (E.lhsCoord i j h).num :=
  (rawLhsCoord_eq_of_encodes henc i j h).1

theorem rawLhsCoordDen_eq_of_encodes {s k : ℕ} {E : ExpSystem s k} {inp : RawExpSystemInput}
    (henc : inp.Encodes E) (i : Fin s) (j : Fin k) (h : Fin (minpoly ℚ (E.base i)).natDegree) :
    rawLhsCoordDen inp.toIntList i j h = ((E.lhsCoord i j h).den : ℤ) :=
  (rawLhsCoord_eq_of_encodes henc i j h).2

theorem rawRhsCoordNum_eq_of_encodes {s k : ℕ} {E : ExpSystem s k} {inp : RawExpSystemInput}
    (henc : inp.Encodes E) (i : Fin s) (h : Fin (minpoly ℚ (E.base i)).natDegree) :
    rawRhsCoordNum inp.toIntList i h = (E.rhsCoord i h).num :=
  (rawRhsCoord_eq_of_encodes henc i h).1

theorem rawRhsCoordDen_eq_of_encodes {s k : ℕ} {E : ExpSystem s k} {inp : RawExpSystemInput}
    (henc : inp.Encodes E) (i : Fin s) (h : Fin (minpoly ℚ (E.base i)).natDegree) :
    rawRhsCoordDen inp.toIntList i h = ((E.rhsCoord i h).den : ℤ) :=
  (rawRhsCoord_eq_of_encodes henc i h).2

theorem computableInPolyTime_rawLhsCoordNum :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeProdList encodeBinaryIntList unaryUnit) unaryUnit)
        unaryUnit) encodeBinaryInt
      (fun q ↦ rawLhsCoordNum q.1.1.1 q.1.1.2 q.1.2 q.2) :=
  (pbintL_getD ((pfst.comp pfst).comp pfst)
    (padd (padd (pfst.comp computableInPolyTime_rawLhsVecPos) (pconst 1))
      (pmul (pconst 2) psnd))).of_eq fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl

theorem computableInPolyTime_rawLhsCoordDen :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeProdList encodeBinaryIntList unaryUnit) unaryUnit)
        unaryUnit) encodeBinaryInt
      (fun q ↦ rawLhsCoordDen q.1.1.1 q.1.1.2 q.1.2 q.2) :=
  (pbintL_getD ((pfst.comp pfst).comp pfst)
    (padd (padd (padd (pfst.comp computableInPolyTime_rawLhsVecPos) (pconst 1))
      (pmul (pconst 2) psnd)) (pconst 1))).of_eq fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl

theorem computableInPolyTime_rawRhsCoordNum :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeBinaryIntList unaryUnit) unaryUnit) encodeBinaryInt
      (fun q ↦ rawRhsCoordNum q.1.1 q.1.2 q.2) :=
  (pbintL_getD (pfst.comp pfst)
    (padd (padd (pfst.comp computableInPolyTime_rawRhsVecPos) (pconst 1))
      (pmul (pconst 2) psnd))).of_eq fun ⟨⟨_, _⟩, _⟩ ↦ rfl

theorem computableInPolyTime_rawRhsCoordDen :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeBinaryIntList unaryUnit) unaryUnit) encodeBinaryInt
      (fun q ↦ rawRhsCoordDen q.1.1 q.1.2 q.2) :=
  (pbintL_getD (pfst.comp pfst)
    (padd (padd (padd (pfst.comp computableInPolyTime_rawRhsVecPos) (pconst 1))
      (pmul (pconst 2) psnd)) (pconst 1))).of_eq fun ⟨⟨_, _⟩, _⟩ ↦ rfl

end Papers.arxiv_2210_00086
