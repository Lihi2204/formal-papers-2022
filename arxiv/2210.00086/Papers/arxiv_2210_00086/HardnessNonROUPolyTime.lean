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

public import Papers.arxiv_2210_00086.HardnessNonROU
public import PaperLib.Computability.Complexity.ThreePartition.PolyTime

import PaperLib.Computability.Complexity.BinaryArith.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Reduction and Fixed-Base $\mathrm{NP}$-Hardness (`arXiv:2210.00086`, §2.2)

This module completes Section 2.2 of Mandel–Ushakov (`arXiv:2210.00086v2`), proving deterministic
polynomial-time computability of the `3-Partition` reduction into `fixedBaseSingleEqLanguage α`
for every non-root-of-unity base $\alpha \in \overline{\mathbb{Q}}^\times \setminus \mathcal{U}$
and combining it with `Papers.arxiv_2210_00086.Hardness` (`§2.1`) to obtain unconditional
fixed-base $\mathrm{NP}$-hardness (`Corollary 2.6`):

- `threePartToRawInput` and `computableInPolyTime_threePartToRawInput`: polynomial-time mapping
  from `ThreePartitionInstance` (under `encodeUnaryThreePartition`) to `encodeRawExpSystem`.
- `polyTimeManyOneReducible_threePartition_fixedBaseSingleEq`: polynomial-time many-one reduction
  from `threePartitionLanguage` to `fixedBaseSingleEqLanguage α` when `¬IsOfFinOrder α`.
- `fixedBaseSingleEqLanguage_isNPHard_of_not_isOfFinOrder` and unconditional
  `fixedBaseSingleEqLanguage_isNPHard` (`Corollary 2.6`).
-/

public section

namespace Papers.arxiv_2210_00086

open Polynomial Computability PaperLib

section NonROUPolyTimeHelpers
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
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
private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea id (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma pcons {b : α → Bool} {f : α → List Bool} (hb : ComputableInPolyTime ea encodeBool b)
    (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea id (fun x ↦ b x :: f x) :=
  (hb.prodMk hf).comp computableInPolyTime_list_cons
private lemma phead {f : α → List Bool} (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).headD false) :=
  hf.comp computableInPolyTime_list_headD
private lemma ptail {f : α → List Bool} (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea id (fun x ↦ (f x).tail) :=
  hf.comp computableInPolyTime_list_tail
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
private lemma to_raw {f : α → β} (hf : ComputableInPolyTime ea eb f) :
    ComputableInPolyTime ea (id : List βΓ → List βΓ) (fun x ↦ eb (f x)) := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun a ↦ M.outputsFun a }⟩
private lemma of_raw {f : α → β}
    (hf : ComputableInPolyTime ea (id : List βΓ → List βΓ) (fun x ↦ eb (f x))) :
    ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun a ↦ M.outputsFun a }⟩
private lemma encodeBinaryIntList_append_eq (a b : List ℤ) :
    encodeBinaryIntList (a ++ b) = encodeBinaryIntList a ++ encodeBinaryIntList b := by
  simp [encodeBinaryIntList_def]
private lemma pIntSingleton {f : α → ℤ} [Finite αΓ]
    (hf : ComputableInPolyTime ea encodeBinaryInt f) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeBinaryIntList [f x]) := by
  have hcons := ((to_raw hf).prodMk
    (pconst (eb := encodeFramedBoolLists) ([] : List (List Bool)))).comp
      (to_raw computableInPolyTime_framedBoolLists_cons)
  exact hcons.of_eq fun x ↦ by simp [encodeBinaryIntList_def]
end NonROUPolyTimeHelpers

private lemma computableInPolyTime_sum_unaryNatList :
    ComputableInPolyTime encodeUnaryNatList unaryUnit List.sum :=
  (psub (plen unaryNatList_encode_id) computableInPolyTime_length_unaryNatList).of_eq fun ds ↦ by
    have := length_encodeUnaryNatList ds; omega

private lemma computableInPolyTime_trimTrailingFalse_nonrou :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      trimTrailingFalse := by
  let step : (List Bool × ℕ) × List Bool → List Bool :=
    fun p ↦ if p.1.1.getD p.1.2 false then List.replicate (p.1.2 + 1) true else p.2
  have hinv : ∀ L k, iterUnary step (fun _ ↦ []) L k = List.replicate (effBitLenAux L k) true := by
    intro L k; induction k with
    | zero => simp [effBitLenAux_zero]
    | succ k ih => rw [iterUnary_succ, ih]; simp only [step, effBitLenAux_succ]; split_ifs <;> rfl
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit)
        (id : List Bool → List Bool))
      (id : List Bool → List Bool) step :=
    ComputableInPolyTime.ite (pgetD (pfst.comp pfst) (pfst.comp psnd))
      (prepl (padd (pfst.comp psnd) (pconst 1)) (pconst true)) psnd
  have heff : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
      (fun L ↦ effBitLenAux L L.length) :=
    (plen ((plen (computableInPolyTime_id (id : List Bool → List Bool))).iterate_unary (pconst [])
      hstep Polynomial.X fun L j hj ↦ by
        rw [hinv L j, List.length_replicate]
        exact (effBitLenAux_le L j).trans (by simpa using hj))).of_eq fun L ↦ by
      dsimp only [Function.comp_apply, id_eq]; rw [hinv L L.length, List.length_replicate]
  exact (heff.build_bool_list (pgetD pfst psnd)).of_eq fun L ↦ (trimTrailingFalse_def L).symm

private def rawFramedGet (st : List Bool) (idx : ℕ) : List Bool :=
  (List.range (st.length / 2)).flatMap fun p ↦
    if st.getD (2 * p) false && decide (framedDelimCount st p = idx) then
      [st.getD (2 * p + 1) false]
    else []

private lemma evalIntBits_rawFramedGet (zs : List ℤ) (idx : ℕ) :
    evalIntBits (rawFramedGet (encodeBinaryIntList zs) idx) = zs.getD idx 0 := by
  have h : rawFramedGet (encodeBinaryIntList zs) idx = (zs.map encodeBinaryInt).getD idx [] := by
    dsimp only [rawFramedGet]; rw [encodeBinaryIntList_def]
    exact framedGetD_encodeFramedBoolLists (zs.map encodeBinaryInt) idx
  rw [h]; by_cases hi : idx < zs.length
  · simp [List.getD_eq_getElem?_getD, hi, evalIntBits_encodeBinaryInt]
  · simp [List.getD_eq_getElem?_getD, show zs.length ≤ idx by omega, evalIntBits_def]

private lemma computableInPolyTime_rawFramedGetInt (idx : ℕ) :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryInt
      (fun st ↦ evalIntBits (rawFramedGet st idx)) := by
  let enc1 := encodeProdList (id : List Bool → List Bool) unaryUnit
  have hdel : ComputableInPolyTime enc1 unaryUnit (fun q ↦ framedDelimCount q.1 q.2) :=
    (psnd.count_lt (pgetD (pfst.comp pfst) (pmul (pconst 2) psnd)).not).of_eq fun q ↦ by
      dsimp only [Function.comp_apply]; rw [← framedDelimCount_def]
  have hget : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun st ↦ rawFramedGet st idx) :=
    (pdiv (plen (computableInPolyTime_id (id : List Bool → List Bool)))
      (pconst 2)).build_flatMap_bool
      (ComputableInPolyTime.ite
        ((pgetD pfst (pmul (pconst 2) psnd)).and (peq hdel (pconst idx)))
        (pbit (pgetD pfst (padd (pmul (pconst 2) psnd) (pconst 1)))) (pconst []))
  have hmag := (ptail hget).comp computableInPolyTime_trimTrailingFalse_nonrou
  have hsgn := (phead hget).and (peq (plen hmag) (pconst 0)).not
  refine of_raw ((pcons hsgn hmag).of_eq fun st ↦ ?_)
  dsimp only [Function.comp_apply, id_eq]
  have hst : trimTrailingFalse (rawFramedGet st idx).tail =
      encodeBinaryNat (evalBits (rawFramedGet st idx).tail) :=
    trimTrailingFalse_eq_encodeBinaryNat _
  have hlen0 : decide ((trimTrailingFalse (rawFramedGet st idx).tail).length = 0) =
      decide (evalBits (rawFramedGet st idx).tail = 0) := by simp [hst]
  rw [hlen0, hst, encodeBinaryInt_def, evalIntBits_def]
  cases (rawFramedGet st idx).headD false <;>
    by_cases h : evalBits (rawFramedGet st idx).tail = 0 <;>
    simp [h, Nat.pos_iff_ne_zero]

private lemma computableInPolyTime_map_binaryIntList {αx αΓ ι : Type}
    {ea : αx → List αΓ} [Finite αΓ] (l : List ι) (f : ι → αx → ℤ)
    (hf : ∀ i ∈ l, ComputableInPolyTime ea encodeBinaryInt (f i)) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeBinaryIntList (l.map fun i ↦ f i x)) := by
  induction l with
  | nil => exact (pconst []).of_eq fun _ ↦ by simp
  | cons a l ih =>
    exact (papp (pIntSingleton (hf a (List.mem_cons_self ..)))
      (ih fun i hi ↦ hf i (List.mem_cons_of_mem _ hi))).of_eq fun x ↦ by
        rw [← encodeBinaryIntList_append_eq]; rfl

private lemma computableInPolyTime_flatMap_pairOne {αx αΓ ι : Type}
    {ea : αx → List αΓ} [Finite αΓ] (l : List ι) (f : ι → αx → ℤ)
    (hf : ∀ i ∈ l, ComputableInPolyTime ea encodeBinaryInt (f i)) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeBinaryIntList (l.flatMap fun i ↦ [f i x, 1])) := by
  induction l with
  | nil => exact (pconst []).of_eq fun _ ↦ by simp
  | cons a l ih =>
    exact (papp (papp (pIntSingleton (hf a (List.mem_cons_self ..)))
      (pconst (encodeBinaryIntList [1])))
      (ih fun i hi ↦ hf i (List.mem_cons_of_mem _ hi))).of_eq fun x ↦ by
        rw [← encodeBinaryIntList_append_eq, ← encodeBinaryIntList_append_eq]; rfl

private noncomputable def nonROUSeparationBound (α : AlgebraicClosure ℚ) (s : ℕ) : ℕ :=
  Nat.ceil (6 / NumberField.voutierSimpleLowerBound (minpoly ℚ α).natDegree) *
    ((encodeBinaryNat s).length + 1)

private lemma one_le_nonROUSeparationBound (α : AlgebraicClosure ℚ) (s : ℕ) :
    1 ≤ nonROUSeparationBound α s := by
  have hκ : 0 < NumberField.voutierSimpleLowerBound (minpoly ℚ α).natDegree :=
    NumberField.voutierSimpleLowerBound_pos
      (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral α))
  have h1 : 1 ≤ Nat.ceil (6 / NumberField.voutierSimpleLowerBound (minpoly ℚ α).natDegree) :=
    Nat.one_le_ceil_iff.mpr (div_pos (by norm_num) hκ)
  exact Nat.mul_pos h1 (Nat.succ_pos _)

private lemma lenstraSeparationConstant_le_nonROUSeparationBound (α : AlgebraicClosure ℚ)
    (s : ℕ) : lenstraSeparationConstant α s ≤ nonROUSeparationBound α s := by
  rw [lenstraSeparationConstant_def, nonROUSeparationBound]
  refine Nat.ceil_le.mpr ?_
  have hκ : 0 < NumberField.voutierSimpleLowerBound (minpoly ℚ α).natDegree :=
    NumberField.voutierSimpleLowerBound_pos
      (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral α))
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hlogs : Real.log (s : ℝ) ≤ ((encodeBinaryNat s).length : ℝ) := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp
    · have h1 := Real.log_le_log (by exact_mod_cast hs)
        (by exact_mod_cast (lt_two_pow_length_encodeBinaryNat s).le : (s : ℝ) ≤ (2 : ℝ) ^ _)
      rw [Real.log_pow] at h1
      nlinarith
  have hnum : 3 * (Real.log 2 + 2 * Real.log (s : ℝ)) ≤
      6 * (((encodeBinaryNat s).length + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hdiv : 3 * (Real.log 2 + 2 * Real.log (s : ℝ)) /
      NumberField.voutierSimpleLowerBound (minpoly ℚ α).natDegree ≤
      (6 / NumberField.voutierSimpleLowerBound (minpoly ℚ α).natDegree) *
        (((encodeBinaryNat s).length + 1 : ℕ) : ℝ) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    calc _ ≤ (6 * (((encodeBinaryNat s).length + 1 : ℕ) : ℝ)) *
          (NumberField.voutierSimpleLowerBound (minpoly ℚ α).natDegree)⁻¹ :=
        mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr hκ.le)
      _ = _ := by ring
  have hmul : (6 / NumberField.voutierSimpleLowerBound (minpoly ℚ α).natDegree) *
      (((encodeBinaryNat s).length + 1 : ℕ) : ℝ) ≤
      (Nat.ceil (6 / NumberField.voutierSimpleLowerBound (minpoly ℚ α).natDegree) : ℝ) *
        (((encodeBinaryNat s).length + 1 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)
  have hfin := hdiv.trans hmul
  push_cast at hfin ⊢
  exact hfin

private def isValidThreePartCand (S : List ℕ) : Bool :=
  let k := S.length / 3
  let L := S.sum / k
  decide (1 ≤ k) && decide (S.length = 3 * k) && decide (S.sum = k * L) &&
    (List.range S.length).all fun j ↦
      decide (L < 4 * S.getD j 0) && decide (2 * S.getD j 0 < L)

private lemma isValidThreePartCand_eq_true_iff (S : List ℕ) :
    isValidThreePartCand S = true ↔
      1 ≤ S.length / 3 ∧ S.length = 3 * (S.length / 3) ∧
        S.sum = (S.length / 3) * (S.sum / (S.length / 3)) ∧
        ∀ a ∈ S, S.sum / (S.length / 3) < 4 * a ∧ 2 * a < S.sum / (S.length / 3) := by
  simp only [isValidThreePartCand, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
  refine ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, fun a ha ↦ ?_⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨⟨h1, h2⟩, h3⟩, fun j hj ↦ ?_⟩⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using h4 j hj
  · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using
      h4 S[j] (List.getElem_mem hj)

private lemma computableInPolyTime_isValidThreePartCand :
    ComputableInPolyTime encodeUnaryNatList encodeBool isValidThreePartCand := by
  let enc := encodeUnaryNatList
  have hlen := computableInPolyTime_length_unaryNatList
  have hsum := computableInPolyTime_sum_unaryNatList
  have hk := pdiv hlen (pconst 3)
  have hL := pdiv hsum hk
  have hpred : ComputableInPolyTime (encodeProdList enc unaryUnit) encodeBool
      (fun p : List ℕ × ℕ ↦
        decide (p.1.sum / (p.1.length / 3) < 4 * p.1.getD p.2 0) &&
          decide (2 * p.1.getD p.2 0 < p.1.sum / (p.1.length / 3))) :=
    (plt (pfst.comp hL) (pmul (pconst 4) computableInPolyTime_getD_unaryNatList)).and
      (plt (pmul (pconst 2) computableInPolyTime_getD_unaryNatList) (pfst.comp hL))
  exact ((((ple (pconst 1) hk).and (peq hlen (pmul (pconst 3) hk))).and
    (peq hsum (pmul hk hL))).and (hlen.forall_lt hpred)).of_eq fun _ ↦ rfl

private def polyModInit (d : ℕ) : List ℤ :=
  (1 :: List.replicate (d - 1) 0) ++ List.replicate d 0

private def polyModStep (P : ℤ[X]) (d : ℕ) (sel : Bool) (st : List ℤ) : List ℤ :=
  let cur := (List.finRange d).map fun h : Fin d ↦
    (if (h : ℕ) = 0 then 0 else P.leadingCoeff * st.getD (h.1 - 1) 0) -
      st.getD (d - 1) 0 * P.coeff h.1
  let acc := (List.finRange d).map fun h : Fin d ↦
    P.leadingCoeff * st.getD (d + h.1) 0 + (if sel then st.getD h.1 0 else 0)
  cur ++ acc

private def stepState (P : ℤ[X]) (d : ℕ) (sel : ℕ → Bool) : ℕ → List ℤ
  | 0 => polyModInit d
  | k + 1 => polyModStep P d (sel k) (stepState P d sel k)

private def polyModStepReal (P : ℤ[X]) (d : ℕ) (sel : Bool) (st : List Bool) : List Bool :=
  let getZ : ℕ → ℤ := fun i ↦ evalIntBits (rawFramedGet st i)
  let cur := (List.finRange d).map fun h : Fin d ↦
    (if (h : ℕ) = 0 then 0 else P.leadingCoeff * getZ (h.1 - 1)) - getZ (d - 1) * P.coeff h.1
  let acc := (List.finRange d).map fun h : Fin d ↦
    P.leadingCoeff * getZ (d + h.1) + (if sel then getZ h.1 else 0)
  encodeBinaryIntList (cur ++ acc)

private lemma polyModStepReal_encode (P : ℤ[X]) (d : ℕ) (sel : Bool) (zs : List ℤ) :
    polyModStepReal P d sel (encodeBinaryIntList zs) =
      encodeBinaryIntList (polyModStep P d sel zs) := by
  simp only [polyModStepReal, polyModStep, evalIntBits_rawFramedGet]

private lemma polyModInit_getD_lt {d i : ℕ} (hd : 1 ≤ d) (hi : i < d) :
    (polyModInit d).getD i 0 = if i = 0 then 1 else 0 := by
  rcases i with _ | i
  · rfl
  · rw [polyModInit, List.getD_eq_getElem?_getD, List.cons_append, List.getElem?_cons_succ,
      List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
    simp [show i < d - 1 by omega]

private lemma polyModInit_getD_add {d i : ℕ} (hi : i < d) :
    (polyModInit d).getD (d + i) 0 = 0 := by
  rw [polyModInit, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp; omega), List.getElem?_replicate]
  simp [show d + i - (d - 1 + 1) < d by omega]

private lemma polyModStep_getD_lt (P : ℤ[X]) (d : ℕ) (sel : Bool) (st : List ℤ) (h : Fin d) :
    (polyModStep P d sel st).getD h.1 0 =
      (if (h : ℕ) = 0 then 0 else P.leadingCoeff * st.getD (h.1 - 1) 0) -
        st.getD (d - 1) 0 * P.coeff h.1 := by
  rw [polyModStep, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [h.2]),
    List.getElem?_map, List.getElem?_eq_getElem (by simp [h.2])]
  simp

private lemma polyModStep_getD_add (P : ℤ[X]) (d : ℕ) (sel : Bool) (st : List ℤ) (h : Fin d) :
    (polyModStep P d sel st).getD (d + h.1) 0 =
      P.leadingCoeff * st.getD (d + h.1) 0 + (if sel then st.getD h.1 0 else 0) := by
  rw [polyModStep, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp),
    List.getElem?_map, List.getElem?_eq_getElem (by simp [h.2])]
  simp

private lemma stepState_length {P : ℤ[X]} {d : ℕ} (hd : 1 ≤ d) (sel : ℕ → Bool) (k : ℕ) :
    (stepState P d sel k).length = 2 * d := by
  cases k with
  | zero => simp only [stepState, polyModInit, List.length_append, List.length_cons,
      List.length_replicate]; omega
  | succ k => simp [stepState, polyModStep]; omega

private lemma stepState_bound {P : ℤ[X]} {d : ℕ} (hd : 1 ≤ d) (hdeg : P.natDegree = d)
    (sel : ℕ → Bool) (k : ℕ) :
    let B := 1 + ∑ h ∈ Finset.range (d + 1), (P.coeff h).natAbs
    (∀ i, ((stepState P d sel k).getD i 0).natAbs ≤ (k + 1) * B ^ k) ∧
      (∀ h : Fin d, ((stepState P d sel k).getD h.1 0).natAbs ≤ B ^ k) := by
  intro B
  have hB1 : 1 ≤ B := by dsimp only [B]; omega
  induction k with
  | zero =>
    refine ⟨fun i ↦ ?_, fun h ↦ ?_⟩
    · by_cases hi1 : i < d
      · rw [stepState, polyModInit_getD_lt hd hi1]; split_ifs <;> simp
      · by_cases hi2 : i < 2 * d
        · rw [stepState, show i = d + (i - d) by omega, polyModInit_getD_add (by omega)]; simp
        · rw [stepState, List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by simp [polyModInit]; omega)]; simp
    · rw [stepState, polyModInit_getD_lt hd h.2]; split_ifs <;> simp
  | succ k ih =>
    set st := stepState P d sel k
    have hlc_sum (h : Fin d) : P.leadingCoeff.natAbs + (P.coeff h.1).natAbs ≤ B := by
      rw [← P.coeff_natDegree, hdeg]
      have hsub : {d, h.1} ⊆ Finset.range (d + 1) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · simp [Finset.mem_range]
        · exact Finset.mem_range.mpr (by have := h.2; omega)
      have hpair := Finset.sum_le_sum_of_subset (f := fun i ↦ (P.coeff i).natAbs) hsub
      rw [Finset.sum_pair (by have := h.2; omega)] at hpair; omega
    have hcur_bd : ∀ h : Fin d, ((polyModStep P d (sel k) st).getD h.1 0).natAbs ≤
        B ^ (k + 1) := fun h ↦ by
      rw [polyModStep_getD_lt]
      have h1 : (if (h : ℕ) = 0 then (0 : ℤ) else P.leadingCoeff * st.getD (h.1 - 1) 0).natAbs ≤
          P.leadingCoeff.natAbs * B ^ k := by
        by_cases h0 : (h : ℕ) = 0
        · simp [h0]
        · simp only [h0, ↓reduceIte, Int.natAbs_mul]
          exact Nat.mul_le_mul_left _ (ih.2 ⟨h.1 - 1, by omega⟩)
      have h2 : (st.getD (d - 1) 0 * P.coeff h.1).natAbs ≤ B ^ k * (P.coeff h.1).natAbs := by
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul_right _ (ih.2 ⟨d - 1, by omega⟩)
      have hsub := Int.natAbs_sub_le
        (if (h : ℕ) = 0 then 0 else P.leadingCoeff * st.getD (h.1 - 1) 0)
        (st.getD (d - 1) 0 * P.coeff h.1)
      have hsum : (P.leadingCoeff.natAbs + (P.coeff h.1).natAbs) * B ^ k ≤ B * B ^ k :=
        Nat.mul_le_mul_right _ (hlc_sum h)
      calc _ ≤ (P.leadingCoeff.natAbs + (P.coeff h.1).natAbs) * B ^ k := by nlinarith
        _ ≤ B * B ^ k := hsum
        _ = B ^ (k + 1) := (pow_succ' B k).symm
    have hacc_bd : ∀ h : Fin d, ((polyModStep P d (sel k) st).getD (d + h.1) 0).natAbs ≤
        (k + 2) * B ^ (k + 1) := fun h ↦ by
      rw [polyModStep_getD_add]
      have h1 : (P.leadingCoeff * st.getD (d + h.1) 0).natAbs ≤ B * ((k + 1) * B ^ k) := by
        rw [Int.natAbs_mul]; have := hlc_sum h; exact Nat.mul_le_mul (by omega) (ih.1 (d + h.1))
      have h2 : (if sel k then st.getD h.1 0 else 0).natAbs ≤ B ^ k := by
        split_ifs <;> [exact ih.2 h; simp]
      have hadd := Int.natAbs_add_le (P.leadingCoeff * st.getD (d + h.1) 0)
        (if sel k then st.getD h.1 0 else 0)
      have hBk : B ^ k ≤ B ^ (k + 1) := Nat.pow_le_pow_right hB1 (Nat.le_succ k)
      have hBsucc : B * ((k + 1) * B ^ k) = (k + 1) * B ^ (k + 1) := by
        rw [← mul_assoc, mul_comm B (k + 1), mul_assoc, ← pow_succ']
      linarith
    refine ⟨fun i ↦ ?_, hcur_bd⟩
    by_cases hi1 : i < d
    · exact (hcur_bd ⟨i, hi1⟩).trans (Nat.le_mul_of_pos_left _ (by omega))
    · by_cases hi2 : i < 2 * d
      · rw [show i = d + (i - d) by omega]; exact hacc_bd ⟨i - d, by omega⟩
      · have hnone : (stepState P d sel (k + 1)).getD i 0 = 0 := by
          rw [stepState, List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by simp [polyModStep]; omega)]; rfl
        rw [hnone]; simp

private lemma list_sum_le_mul (l : List ℕ) (M : ℕ) (h : ∀ x ∈ l, x ≤ M) :
    l.sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    have ha := h a (List.mem_cons_self ..)
    have hl := ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    omega

private lemma length_encodeBinaryIntList_stepState_le {P : ℤ[X]} {d : ℕ} (hd : 1 ≤ d)
    (hdeg : P.natDegree = d) (sel : ℕ → Bool) {k N : ℕ} (hkN : k ≤ N) :
    let B := 1 + ∑ h ∈ Finset.range (d + 1), (P.coeff h).natAbs
    (encodeBinaryIntList (stepState P d sel k)).length ≤ 4 * d * (1 + B) * N + 12 * d := by
  intro B
  have hB1 : 1 ≤ B := by dsimp only [B]; omega
  set zs := stepState P d sel k
  have hlen : zs.length = 2 * d := stepState_length hd sel k
  have hz_len : ∀ z ∈ zs, (encodeBinaryInt z).length ≤ N + 2 + N * B := fun z hz ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
    have hbd_i := (stepState_bound hd hdeg sel k).1 i
    have hget_i : zs.getD i 0 = zs[i] := by simp [List.getD_eq_getElem?_getD, hi]
    rw [hget_i] at hbd_i
    have hpow : B ^ k ≤ B ^ N := Nat.pow_le_pow_right hB1 hkN
    have hle : zs[i].natAbs ≤ (N + 1) * B ^ N := hbd_i.trans (Nat.mul_le_mul (by omega) hpow)
    have h1 : N + 1 < 2 ^ (N + 1) := Nat.lt_two_pow_self
    have h2 : B ^ N ≤ 2 ^ (N * B) := by
      calc B ^ N ≤ (2 ^ B) ^ N := Nat.pow_le_pow_left Nat.lt_two_pow_self.le N
        _ = 2 ^ (B * N) := (Nat.pow_mul 2 B N).symm
        _ = 2 ^ (N * B) := by rw [mul_comm]
    have hlt : zs[i].natAbs < 2 ^ (N + 1 + N * B) := by
      rw [Nat.pow_add]
      exact lt_of_le_of_lt hle (Nat.mul_lt_mul_of_lt_of_le' h1 h2 (by positivity))
    rw [length_encodeBinaryInt]
    have := length_encodeBinaryNat_le_of_lt_two_pow _ _ hlt
    omega
  have hsum : (zs.map (List.length ∘ encodeBinaryInt)).sum ≤ 2 * d * (N + 2 + N * B) := by
    have h := list_sum_le_mul (zs.map (List.length ∘ encodeBinaryInt)) (N + 2 + N * B)
      fun x hx ↦ by obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx; exact hz_len z hz
    simpa [hlen] using h
  rw [encodeBinaryIntList_def, length_encodeFramedBoolLists, List.map_map]
  simp only [List.length_map, hlen] at hsum ⊢
  nlinarith

private lemma sum_shift_fin {R : Type*} [CommRing R] {d : ℕ} (hd : 1 ≤ d) (f : ℕ → R) (α : R) :
    (∑ h : Fin d, (if (h : ℕ) = 0 then 0 else f (h.1 - 1)) * α ^ (h : ℕ)) =
      α * (∑ h : Fin d, f h.1 * α ^ (h : ℕ)) - f (d - 1) * α ^ d := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  rw [Fin.sum_univ_succ]
  simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, ↓reduceIte, zero_mul, zero_add]
  have hcongr : (∑ i : Fin m, (if (i.succ : ℕ) = 0 then 0 else f (i.succ.1 - 1)) *
      α ^ (i.succ : ℕ)) = ∑ i : Fin m, f i.1 * α ^ (i.1 + 1) :=
    Finset.sum_congr rfl fun i _ ↦ by simp
  have hcast : α * (∑ i : Fin (m + 1), f i.1 * α ^ (i : ℕ)) =
      (∑ i : Fin m, f i.1 * α ^ (i.1 + 1)) + f m * α ^ (m + 1) := by
    rw [Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
    have hc : ∑ i : Fin m, α * (f (Fin.castSucc i).1 * α ^ (Fin.castSucc i : ℕ)) =
        ∑ i : Fin m, f i.1 * α ^ (i.1 + 1) :=
      Finset.sum_congr rfl fun i _ ↦ by simp [pow_succ]; ring
    rw [hc]; simp [pow_succ]; ring
  rw [hcongr, Nat.add_sub_cancel, hcast]; ring

private lemma stepState_aeval (α : AlgebraicClosure ℚ) (sel : ℕ → Bool) (k : ℕ) :
    let P := TauCeti.primitiveMinpoly α
    let lc := P.leadingCoeff
    let d := (minpoly ℚ α).natDegree
    (∑ h : Fin d, ((stepState P d sel k).getD h.1 0 : AlgebraicClosure ℚ) * α ^ (h : ℕ)) =
      (lc : AlgebraicClosure ℚ) ^ k * α ^ k ∧
    (∑ h : Fin d, ((stepState P d sel k).getD (d + h.1) 0 : AlgebraicClosure ℚ) * α ^ (h : ℕ)) =
      if k = 0 then 0 else
        (lc : AlgebraicClosure ℚ) ^ (k - 1) *
          ∑ r ∈ Finset.range k, (if sel r then (1 : AlgebraicClosure ℚ) else 0) * α ^ r := by
  intro P lc d
  have hint : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
  have hd : 1 ≤ d := minpoly.natDegree_pos hint
  have hdeg : P.natDegree = d := TauCeti.natDegree_primitiveMinpoly α
  have hP0 : aeval α P = 0 := TauCeti.aeval_primitiveMinpoly (Algebra.IsAlgebraic.isAlgebraic α)
  have hP_sum : ∑ h : Fin d, (P.coeff h.1 : AlgebraicClosure ℚ) * α ^ (h : ℕ) =
      -(lc : AlgebraicClosure ℚ) * α ^ d := by
    have ha := Polynomial.aeval_eq_sum_range (p := P) α
    have hPd : P.coeff d = lc := hdeg ▸ P.coeff_natDegree.symm
    rw [hdeg, Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range, hPd] at ha
    have ha' : (∑ h : Fin d, (P.coeff h.1 : AlgebraicClosure ℚ) * α ^ (h : ℕ)) +
        (lc : AlgebraicClosure ℚ) * α ^ d = aeval α P := by
      rw [ha]; simp [Algebra.smul_def]
    rw [hP0] at ha'; linear_combination ha'
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp only [pow_zero, mul_one, stepState]
      rw [Finset.sum_eq_single ⟨0, hd⟩
        (fun h _ hne ↦ by
          rw [polyModInit_getD_lt hd h.2, ite_eq_right_iff.mpr (fun h0 ↦ absurd (Fin.ext h0) hne)]
          simp)
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      rw [polyModInit_getD_lt hd hd]; simp
    · simp only [↓reduceIte, stepState]
      exact Finset.sum_eq_zero fun h _ ↦ by rw [polyModInit_getD_add h.2]; simp
  | succ k ih =>
    set st := stepState P d sel k
    have hcur_step : ∀ h : Fin d, ((stepState P d sel (k + 1)).getD h.1 0 : AlgebraicClosure ℚ) =
        (if (h : ℕ) = 0 then 0 else (lc : AlgebraicClosure ℚ) * (st.getD (h.1 - 1) 0 : ℚ)) -
          (st.getD (d - 1) 0 : AlgebraicClosure ℚ) * (P.coeff h.1 : ℚ) := fun h ↦ by
      rw [stepState, polyModStep_getD_lt]; split_ifs <;> push_cast <;> rfl
    have hacc_step : ∀ h : Fin d,
        ((stepState P d sel (k + 1)).getD (d + h.1) 0 : AlgebraicClosure ℚ) =
        (lc : AlgebraicClosure ℚ) * (st.getD (d + h.1) 0 : AlgebraicClosure ℚ) +
          (if sel k then (st.getD h.1 0 : AlgebraicClosure ℚ) else 0) := fun h ↦ by
      rw [stepState, polyModStep_getD_add]; split_ifs <;> push_cast <;> rfl
    refine ⟨?_, ?_⟩
    · simp_rw [hcur_step, sub_mul, Finset.sum_sub_distrib]
      have hS1 := sum_shift_fin hd (fun j ↦ (lc : AlgebraicClosure ℚ) * (st.getD j 0 : ℚ)) α
      have hS1_rew : (∑ h : Fin d,
          (if (h : ℕ) = 0 then (0 : AlgebraicClosure ℚ)
            else (lc : AlgebraicClosure ℚ) * (st.getD (h.1 - 1) 0 : ℚ)) * α ^ (h : ℕ)) =
          α * ((lc : AlgebraicClosure ℚ) *
            ∑ h : Fin d, (st.getD h.1 0 : AlgebraicClosure ℚ) * α ^ (h : ℕ)) -
          (lc : AlgebraicClosure ℚ) * (st.getD (d - 1) 0 : AlgebraicClosure ℚ) * α ^ d := by
        rw [hS1]
        have hpull : (∑ h : Fin d, (lc : AlgebraicClosure ℚ) * (st.getD h.1 0 : ℚ) * α ^ (h : ℕ)) =
            (lc : AlgebraicClosure ℚ) *
              ∑ h : Fin d, (st.getD h.1 0 : AlgebraicClosure ℚ) * α ^ (h : ℕ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun h _ ↦ by simp only [Rat.cast_intCast]; ring
        rw [hpull]; simp only [Rat.cast_intCast]
      have hS2 : (∑ h : Fin d, (st.getD (d - 1) 0 : AlgebraicClosure ℚ) *
          (P.coeff h.1 : ℚ) * α ^ (h : ℕ)) =
          -(lc : AlgebraicClosure ℚ) * (st.getD (d - 1) 0 : AlgebraicClosure ℚ) * α ^ d := by
        have hmul : (∑ h : Fin d, (st.getD (d - 1) 0 : AlgebraicClosure ℚ) *
            (P.coeff h.1 : ℚ) * α ^ (h : ℕ)) =
            (st.getD (d - 1) 0 : AlgebraicClosure ℚ) *
              ∑ h : Fin d, (P.coeff h.1 : AlgebraicClosure ℚ) * α ^ (h : ℕ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun h _ ↦ by simp only [Rat.cast_intCast]; ring
        rw [hmul, hP_sum]; ring
      rw [hS1_rew, hS2, ih.1, pow_succ, pow_succ]; ring
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      simp_rw [hacc_step, add_mul, Finset.sum_add_distrib]
      have h1 : (∑ h : Fin d, (lc : AlgebraicClosure ℚ) *
          (st.getD (d + h.1) 0 : AlgebraicClosure ℚ) * α ^ (h : ℕ)) =
          (lc : AlgebraicClosure ℚ) *
            ∑ h : Fin d, (st.getD (d + h.1) 0 : AlgebraicClosure ℚ) * α ^ (h : ℕ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun h _ ↦ by ring
      have h2 : (∑ h : Fin d, (if sel k then (st.getD h.1 0 : AlgebraicClosure ℚ) else 0) *
          α ^ (h : ℕ)) =
          (if sel k then (1 : AlgebraicClosure ℚ) else 0) *
            ∑ h : Fin d, (st.getD h.1 0 : AlgebraicClosure ℚ) * α ^ (h : ℕ) := by
        by_cases hs : sel k <;> simp [hs]
      rw [h1, h2, ih.1, ih.2]
      cases k with
      | zero => simp
      | succ k' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Finset.sum_range_succ]
        rw [pow_succ]; ring

private lemma stepState_acc_eq_scaled_coeff {α : AlgebraicClosure ℚ} (sel : ℕ → Bool) (M : ℕ)
    (Q : ℚ[X])
    (hQ : aeval α Q = ∑ r ∈ Finset.range (M + 1),
      (if sel r then (1 : AlgebraicClosure ℚ) else 0) * α ^ r) :
    let P := TauCeti.primitiveMinpoly α
    let d := (minpoly ℚ α).natDegree
    ∀ h : Fin d,
      ((stepState P d sel (M + 1)).getD (d + h.1) 0 : ℚ) =
        (P.leadingCoeff : ℚ) ^ M * (Q %ₘ minpoly ℚ α).coeff h.1 := by
  intro P d h
  have hint : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
  have hmon : (minpoly ℚ α).Monic := minpoly.monic hint
  have hne1 : minpoly ℚ α ≠ 1 := fun h1 ↦ by
    have := congrArg Polynomial.natDegree h1
    have hd := minpoly.natDegree_pos hint; rw [natDegree_one] at this; omega
  have hdeg_rem : (Q %ₘ minpoly ℚ α).natDegree < d :=
    Polynomial.natDegree_modByMonic_lt Q hmon hne1
  let A : ℚ[X] := ∑ h' : Fin d,
    C (((stepState P d sel (M + 1)).getD (d + h'.1) 0 : ℤ) : ℚ) * X ^ (h' : ℕ)
  let B : ℚ[X] := C ((P.leadingCoeff : ℚ) ^ M) * (Q %ₘ minpoly ℚ α)
  have hA_deg : A.natDegree < d := by
    have hd1 : 1 ≤ d := minpoly.natDegree_pos hint
    have hle : A.natDegree ≤ d - 1 :=
      Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun h' _ ↦
        (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    omega
  have hB_deg : B = 0 ∨ B.natDegree < d := by
    by_cases h0 : B = 0
    · exact Or.inl h0
    · right; exact (natDegree_C_mul_le _ _).trans_lt hdeg_rem
  have haevA : aeval α A = (P.leadingCoeff : AlgebraicClosure ℚ) ^ M * aeval α Q := by
    have ha := (stepState_aeval α sel (M + 1)).2
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at ha
    simp only [A, map_sum, map_mul, aeval_C, map_pow, aeval_X,
      Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_intCast]
    rw [ha, hQ]
  have haevB : aeval α B = (P.leadingCoeff : AlgebraicClosure ℚ) ^ M * aeval α Q := by
    simp only [B, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one,
      Rat.smul_one_eq_cast, Rat.cast_pow, Rat.cast_intCast]
    rw [Polynomial.aeval_modByMonic_eq_self_of_root (p := Q) (minpoly.aeval ℚ α)]
  have hAB_zero : A - B = 0 := by
    by_contra hne
    have haev_sub : aeval α (A - B) = 0 := by rw [map_sub, haevA, haevB, sub_self]
    have hle := natDegree_le_of_dvd (minpoly.dvd ℚ α haev_sub) hne
    have hlt_sub : (A - B).natDegree < d := by
      rcases hB_deg with hB | hB
      · simpa [hB] using hA_deg
      · exact (natDegree_sub_le A B).trans_lt (max_lt hA_deg hB)
    omega
  have hcoeff := congrArg (fun R : ℚ[X] ↦ R.coeff h.1) (sub_eq_zero.mp hAB_zero)
  have hA_coeff : A.coeff h.1 = ((stepState P d sel (M + 1)).getD (d + h.1) 0 : ℚ) := by
    simp only [A, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single h
      (fun h' _ hne ↦ ite_eq_right_iff.mpr fun eq ↦ absurd (Fin.ext eq.symm) hne)
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp
  have hB_coeff : B.coeff h.1 = (P.leadingCoeff : ℚ) ^ M * (Q %ₘ minpoly ℚ α).coeff h.1 := by
    dsimp only [B]; rw [coeff_C_mul]
  rw [← hA_coeff, ← hB_coeff, hcoeff]

private lemma computableInPolyTime_evalScaledPolyCoords
    {αx αΓ : Type} {ea : αx → List αΓ} [Finite αΓ] (α : AlgebraicClosure ℚ)
    (bound : αx → ℕ) (hbound : ComputableInPolyTime ea unaryUnit bound)
    (sel : αx × ℕ → Bool)
    (hsel : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool sel) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeBinaryIntList
        ((List.finRange (minpoly ℚ α).natDegree).flatMap fun h ↦
          [((stepState (TauCeti.primitiveMinpoly α) (minpoly ℚ α).natDegree
            (fun m ↦ sel (x, m)) (bound x + 1)).getD ((minpoly ℚ α).natDegree + h.1) 0), 1])) := by
  let P := TauCeti.primitiveMinpoly α
  let d := (minpoly ℚ α).natDegree
  have hd : 1 ≤ d := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral α)
  have hdeg : P.natDegree = d := TauCeti.natDegree_primitiveMinpoly α
  let encS := encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
  let realStep : (αx × ℕ) × List Bool → List Bool :=
    fun q ↦ polyModStepReal P d (sel q.1) q.2
  have hgetZ : ∀ i : ℕ, ComputableInPolyTime encS encodeBinaryInt
      (fun q : (αx × ℕ) × List Bool ↦ evalIntBits (rawFramedGet q.2 i)) := fun i ↦
    psnd.comp (computableInPolyTime_rawFramedGetInt i)
  have hselS : ComputableInPolyTime encS encodeBool (fun q : (αx × ℕ) × List Bool ↦ sel q.1) :=
    pfst.comp hsel
  have hcurS : ComputableInPolyTime encS (id : List Bool → List Bool)
      (fun q : (αx × ℕ) × List Bool ↦ encodeBinaryIntList
        ((List.finRange d).map fun h : Fin d ↦
          (if (h : ℕ) = 0 then 0 else P.leadingCoeff * evalIntBits (rawFramedGet q.2 (h.1 - 1))) -
            evalIntBits (rawFramedGet q.2 (d - 1)) * P.coeff h.1)) := by
    refine computableInPolyTime_map_binaryIntList (List.finRange d) _ fun h _ ↦ ?_
    have h2 := ((hgetZ (d - 1)).prodMk (pconst (P.coeff h.1))).comp
      computableInPolyTime_binaryInt_mul
    by_cases h0 : (h : ℕ) = 0
    · exact (((pconst (0 : ℤ)).prodMk h2).comp computableInPolyTime_binaryInt_sub).of_eq fun q ↦ by
        simp [h0]
    · have h1 := ((pconst P.leadingCoeff).prodMk (hgetZ (h.1 - 1))).comp
        computableInPolyTime_binaryInt_mul
      exact ((h1.prodMk h2).comp computableInPolyTime_binaryInt_sub).of_eq fun q ↦ by simp [h0]
  have haccS : ComputableInPolyTime encS (id : List Bool → List Bool)
      (fun q : (αx × ℕ) × List Bool ↦ encodeBinaryIntList
        ((List.finRange d).map fun h : Fin d ↦
          P.leadingCoeff * evalIntBits (rawFramedGet q.2 (d + h.1)) +
            (if sel q.1 then evalIntBits (rawFramedGet q.2 h.1) else 0))) := by
    refine computableInPolyTime_map_binaryIntList (List.finRange d) _ fun h _ ↦ ?_
    have h1 := ((pconst P.leadingCoeff).prodMk (hgetZ (d + h.1))).comp
      computableInPolyTime_binaryInt_mul
    have h2 := ComputableInPolyTime.ite hselS (hgetZ h.1) (pconst (0 : ℤ))
    exact (h1.prodMk h2).comp computableInPolyTime_binaryInt_add
  have hstep : ComputableInPolyTime encS (id : List Bool → List Bool) realStep :=
    (papp hcurS haccS).of_eq fun q ↦ by
      dsimp only [realStep, polyModStepReal]; rw [← encodeBinaryIntList_append_eq]
  have hinv : ∀ x k, iterUnary realStep (fun _ ↦ encodeBinaryIntList (polyModInit d)) x k =
      encodeBinaryIntList (stepState P d (fun m ↦ sel (x, m)) k) := fun x k ↦ by
    induction k with
    | zero => rw [iterUnary_zero]; rfl
    | succ k ih =>
      rw [iterUnary_succ, ih]
      exact polyModStepReal_encode P d (sel (x, k)) (stepState P d (fun m ↦ sel (x, m)) k)
  have hbound1 : ComputableInPolyTime ea unaryUnit (fun x ↦ bound x + 1) := padd hbound (pconst 1)
  rcases hbound1.exists_output_length_poly with ⟨Bb, hBb⟩
  let B : ℕ := 1 + ∑ h ∈ Finset.range (d + 1), (P.coeff h).natAbs
  let C : Polynomial ℕ := (Polynomial.C (4 * d * (1 + B)) * Polynomial.X +
    Polynomial.C (12 * d)).comp Bb
  have hiter := hbound1.iterate_unary (pconst (encodeBinaryIntList (polyModInit d))) hstep C
    fun x j hj ↦ by
      rw [hinv x j]
      have hBb_x : bound x + 1 ≤ Bb.eval (ea x).length := by
        simpa [length_unaryUnit] using hBb x
      have hlen_le := length_encodeBinaryIntList_stepState_le hd hdeg (fun m ↦ sel (x, m))
        (hj.trans hBb_x)
      simpa only [C, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X] using hlen_le
  have hextr : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun st ↦ encodeBinaryIntList
        ((List.finRange d).flatMap fun h : Fin d ↦
          [evalIntBits (rawFramedGet st (d + h.1)), 1])) :=
    computableInPolyTime_flatMap_pairOne (List.finRange d) _ fun h _ ↦
      computableInPolyTime_rawFramedGetInt (d + h.1)
  exact (hiter.comp hextr).of_eq fun x ↦ by
    dsimp only [Function.comp_apply]
    rw [hinv x (bound x + 1)]
    refine congrArg encodeBinaryIntList (List.flatMap_congr fun h _ ↦ ?_)
    rw [evalIntBits_rawFramedGet]

private noncomputable def threePartItemsToRawInput (α : AlgebraicClosure ℚ) (hα0 : α ≠ 0)
    (hα1 : α ≠ 1) (S : List ℕ) : RawExpSystemInput :=
  if isValidThreePartCand S then
    let c := nonROUSeparationBound α S.sum
    let M := 2 * c * S.sum
    (threePartToExpEqScaled α hα0 hα1 c
      ((TauCeti.primitiveMinpoly α).leadingCoeff ^ M) S).toRawInput
  else
    (unsolvableExpEq α hα0 hα1).toRawInput

private lemma computableInPolyTime_threePartItemsToRawInput {α : AlgebraicClosure ℚ} (hα0 : α ≠ 0)
    (hα1 : α ≠ 1) :
    ComputableInPolyTime encodeUnaryNatList (id : List Bool → List Bool)
      (fun S ↦ encodeRawExpSystem (threePartItemsToRawInput α hα0 hα1 S)) := by
  let P := TauCeti.primitiveMinpoly α
  let d := (minpoly ℚ α).natDegree
  let c₀ := Nat.ceil (6 / NumberField.voutierSimpleLowerBound d)
  let cPoly : List ℤ := (List.range (P.natDegree + 1)).map P.coeff
  let enc := encodeUnaryNatList
  have hlen := computableInPolyTime_length_unaryNatList
  have hsum := computableInPolyTime_sum_unaryNatList
  have hbitLen : ComputableInPolyTime enc unaryUnit (fun S ↦ (encodeBinaryNat S.sum).length) :=
    (hsum.comp computableInPolyTime_unaryUnit_to_binaryNat).comp
      computableInPolyTime_binaryNat_bitLen
  have hc : ComputableInPolyTime enc unaryUnit (fun S ↦ nonROUSeparationBound α S.sum) :=
    (pmul (pconst c₀) (padd hbitLen (pconst 1))).of_eq fun _ ↦ rfl
  have hM : ComputableInPolyTime enc unaryUnit
      (fun S ↦ 2 * nonROUSeparationBound α S.sum * S.sum) :=
    pmul (pmul (pconst 2) hc) hsum
  have hk := pdiv hlen (pconst 3)
  have hL := pdiv hsum hk
  let lhsSel : (List ℕ × ℕ) × ℕ → Bool := fun q ↦
    let S := q.1.1; let j := q.1.2; let m := q.2
    let c := nonROUSeparationBound α S.sum
    let a := S.getD j 0
    decide (1 ≤ a) && decide (m ≤ (a - 1) * c) && decide (m % c = 0)
  have hlhsSel : ComputableInPolyTime (encodeProdList (encodeProdList enc unaryUnit) unaryUnit)
      encodeBool lhsSel := by
    have hS : ComputableInPolyTime (encodeProdList (encodeProdList enc unaryUnit) unaryUnit) enc
        (fun q ↦ q.1.1) := pfst.comp pfst
    have ha : ComputableInPolyTime (encodeProdList (encodeProdList enc unaryUnit) unaryUnit)
        unaryUnit (fun q ↦ q.1.1.getD q.1.2 0) :=
      pfst.comp computableInPolyTime_getD_unaryNatList
    have hc' := hS.comp hc
    have hsub : ComputableInPolyTime (encodeProdList (encodeProdList enc unaryUnit) unaryUnit)
        unaryUnit (fun q ↦ q.1.1.getD q.1.2 0 - 1) :=
      (ha.prodMk (pconst 1)).comp computableInPolyTime_sub_unary
    exact ((ple (pconst 1) ha).and (ple psnd (pmul hsub hc'))).and
      (peq (pmod psnd hc') (pconst 0))
  have hlhsEntry : ComputableInPolyTime (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
      (fun p ↦ encodeBinaryIntList
        ((d : ℤ) :: ((List.finRange d).flatMap fun h ↦
          [((stepState P d (fun m ↦ lhsSel (p, m))
            (2 * nonROUSeparationBound α p.1.sum * p.1.sum + 1)).getD (d + h.1) 0), 1]))) :=
    (papp (pconst (encodeBinaryIntList [(d : ℤ)]))
      (computableInPolyTime_evalScaledPolyCoords α
        (fun p : List ℕ × ℕ ↦ 2 * nonROUSeparationBound α p.1.sum * p.1.sum)
        (pfst.comp hM) lhsSel hlhsSel)).of_eq fun _ ↦ by
      rw [← encodeBinaryIntList_append_eq]; rfl
  have hlhsAll : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun S ↦ encodeBinaryIntList
        ((List.range S.length).flatMap fun j ↦
          (d : ℤ) :: ((List.finRange d).flatMap fun h ↦
            [((stepState P d (fun m ↦ lhsSel ((S, j), m))
              (2 * nonROUSeparationBound α S.sum * S.sum + 1)).getD (d + h.1) 0), 1]))) := by
    refine (hlen.build_flatMap_bool hlhsEntry).of_eq fun S ↦ ?_
    induction (List.range S.length) with
    | nil => simp
    | cons j js ih => simp only [List.flatMap_cons, encodeBinaryIntList_append_eq, ih]
  let rhsSel : List ℕ × ℕ → Bool := fun q ↦
    let S := q.1; let m := q.2
    let c := nonROUSeparationBound α S.sum
    let k := S.length / 3
    let L := S.sum / k
    decide (m < 2 * c * k * L) && decide (m % (2 * c * L) < c * L) && decide (m % c = 0)
  have hrhsSel : ComputableInPolyTime (encodeProdList enc unaryUnit) encodeBool rhsSel := by
    have hS : ComputableInPolyTime (encodeProdList enc unaryUnit) enc Prod.fst := pfst
    have hc' := hS.comp hc
    have hk' := hS.comp hk
    have hL' := hS.comp hL
    have h2cL := pmul (pmul (pconst 2) hc') hL'
    exact ((plt psnd (pmul (pmul (pmul (pconst 2) hc') hk') hL')).and
      (plt (pmod psnd h2cL) (pmul hc' hL'))).and (peq (pmod psnd hc') (pconst 0))
  have hrhsCoords := computableInPolyTime_evalScaledPolyCoords (ea := enc) α
    (fun S ↦ 2 * nonROUSeparationBound α S.sum * S.sum) hM rhsSel hrhsSel
  have hSlenZ : ComputableInPolyTime enc encodeBinaryInt (fun S ↦ (S.length : ℤ)) :=
    hlen.comp (computableInPolyTime_unaryUnit_to_binaryNat.comp computableInPolyTime_int_ofNat)
  have hvalidBranch : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun S ↦ encodeBinaryIntList
        ([(1 : ℤ), (S.length : ℤ), 1, (cPoly.length : ℤ)] ++ cPoly ++
          [(1 : ℤ), (S.length : ℤ)] ++
          ((List.range S.length).flatMap fun j ↦
            (d : ℤ) :: ((List.finRange d).flatMap fun h ↦
              [((stepState P d (fun m ↦ lhsSel ((S, j), m))
                (2 * nonROUSeparationBound α S.sum * S.sum + 1)).getD (d + h.1) 0), 1])) ++
          [(1 : ℤ), (d : ℤ)] ++
          ((List.finRange d).flatMap fun h ↦
            [((stepState P d (fun m ↦ rhsSel (S, m))
              (2 * nonROUSeparationBound α S.sum * S.sum + 1)).getD (d + h.1) 0), 1]))) :=
    (papp (papp (papp (pconst (encodeBinaryIntList [(1 : ℤ)]))
        (papp (pIntSingleton hSlenZ)
          (pconst (encodeBinaryIntList ([(1 : ℤ), (cPoly.length : ℤ)] ++ cPoly ++ [(1 : ℤ)])))))
      (papp (pIntSingleton hSlenZ) hlhsAll))
      (papp (pconst (encodeBinaryIntList [(1 : ℤ), (d : ℤ)])) hrhsCoords)).of_eq fun S ↦ by
      dsimp only [P, d]
      simp only [← encodeBinaryIntList_append_eq, List.append_assoc, List.cons_append,
        List.nil_append]
  have hres := ComputableInPolyTime.ite computableInPolyTime_isValidThreePartCand hvalidBranch
    (pconst (encodeRawExpSystem (unsolvableExpEq α hα0 hα1).toRawInput))
  refine hres.of_eq fun S ↦ ?_
  dsimp only [threePartItemsToRawInput]
  by_cases hv : isValidThreePartCand S = true
  · simp only [hv, ↓reduceIte]
    obtain ⟨hk1, hlen3, hsumL, hbd⟩ := (isValidThreePartCand_eq_true_iff S).mp hv
    let c := nonROUSeparationBound α S.sum
    let k := S.length / 3
    let L := S.sum / k
    let M := 2 * c * S.sum
    let D : ℤ := P.leadingCoeff ^ M
    have hc1 : 1 ≤ c := one_le_nonROUSeparationBound α S.sum
    have hL1 : 1 ≤ L := by
      have hS0 : 0 < S.length := by omega
      have h1 := (hbd S[0] (List.getElem_mem hS0)).1
      have hle := List.single_le_sum (fun _ _ ↦ Nat.zero_le _) S[0] (List.getElem_mem hS0)
      dsimp only [L, k]
      exact Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, mul_zero] at hsumL; omega
    have ha_lt_L : ∀ j : Fin S.length, S[j.1] < L := fun j ↦ by
      have h2 := (hbd S[j.1] (List.getElem_mem j.2)).2
      dsimp only [L, k]; omega
    have ha_pos : ∀ j : Fin S.length, 1 ≤ S[j.1] := fun j ↦ by
      have h1 := (hbd S[j.1] (List.getElem_mem j.2)).1
      exact Nat.pos_of_ne_zero fun h0 ↦ by rw [h0] at h1; simp at h1
    have hM_eq : M = 2 * c * k * L := by dsimp only [M]; rw [hsumL]; ring
    have hlhs_aeval : ∀ j : Fin S.length,
        aeval α (lacunaryGeomPoly c S[j.1]) = ∑ r ∈ Finset.range (M + 1),
          (if lhsSel ((S, j.1), r) then (1 : AlgebraicClosure ℚ) else 0) * α ^ r := fun j ↦ by
      have haj := ha_pos j
      have hajL := ha_lt_L j
      have ha_get : S.getD j.1 0 = S[j.1] := by simp [List.getD_eq_getElem?_getD]
      have hsub : (S[j.1] - 1) * c ≤ M := by
        have h1 : S[j.1] - 1 ≤ L := by omega
        have h2 : L ≤ k * L := Nat.le_mul_of_pos_left L hk1
        have h3 : (S[j.1] - 1) * c ≤ c * (k * L) := by
          rw [mul_comm]; exact Nat.mul_le_mul_left c (h1.trans h2)
        nlinarith [hM_eq]
      simp only [lacunaryGeomPoly_def, map_sum, map_pow, aeval_X]
      have hbij : (∑ t ∈ Finset.range S[j.1], α ^ (c * t)) =
          ∑ r ∈ (Finset.range (M + 1)).filter (fun r ↦ lhsSel ((S, j.1), r) = true),
            α ^ r := by
        refine Finset.sum_bij (fun t _ ↦ c * t) (fun t ht ↦ ?_) (fun t₁ _ t₂ _ h ↦ ?_)
          (fun r hr ↦ ?_) (fun _ _ ↦ rfl)
        · rw [Finset.mem_range] at ht
          rw [Finset.mem_filter, Finset.mem_range]
          have hrc : c * t ≤ (S[j.1] - 1) * c := by
            rw [mul_comm c t]; exact Nat.mul_le_mul_right c (by omega)
          refine ⟨by omega, ?_⟩
          simp only [lhsSel, ha_get, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨haj, hrc⟩, Nat.mul_mod_right c t⟩
        · exact mul_left_cancel₀ (by omega : c ≠ 0) h
        · rw [Finset.mem_filter, Finset.mem_range] at hr
          simp only [lhsSel, ha_get, Bool.and_eq_true, decide_eq_true_eq] at hr
          rcases Nat.dvd_of_mod_eq_zero hr.2.2 with ⟨t, ht⟩
          refine ⟨t, Finset.mem_range.mpr ?_, ht.symm⟩
          have hct : t * c ≤ (S[j.1] - 1) * c := by rw [← mul_comm c t, ← ht]; exact hr.2.1.2
          have ht_le : t ≤ S[j.1] - 1 := Nat.le_of_mul_le_mul_right hct hc1
          omega
      rw [hbij, Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hb : lhsSel ((S, j.1), r) = true <;> simp [hb]
    have hrhs_aeval : aeval α (threePartRhsPoly c k L) = ∑ r ∈ Finset.range (M + 1),
        (if rhsSel (S, r) then (1 : AlgebraicClosure ℚ) else 0) * α ^ r := by
      simp only [threePartRhsPoly_def, lacunaryGeomPoly_def, map_mul, map_sum, map_pow, aeval_X,
        Finset.sum_mul, Finset.mul_sum]
      have hprod : (∑ b ∈ Finset.range k, ∑ t ∈ Finset.range L,
          α ^ (c * t) * α ^ (2 * c * L * b)) =
          ∑ p ∈ Finset.range k ×ˢ Finset.range L, α ^ (2 * c * L * p.1 + c * p.2) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
        rw [← pow_add, add_comm]
      rw [hprod]
      have hbij : (∑ p ∈ Finset.range k ×ˢ Finset.range L, α ^ (2 * c * L * p.1 + c * p.2)) =
          ∑ r ∈ (Finset.range (M + 1)).filter (fun r ↦ rhsSel (S, r) = true), α ^ r := by
        refine Finset.sum_bij (fun p _ ↦ 2 * c * L * p.1 + c * p.2) (fun ⟨b, t⟩ hp ↦ ?_)
          (fun ⟨b₂, t₂⟩ hp₁ ⟨b₃, t₃⟩ hp₂ h ↦ ?_) (fun r hr ↦ ?_) (fun _ _ ↦ rfl)
        · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
          rw [Finset.mem_filter, Finset.mem_range]
          have hltM : 2 * c * L * b + c * t < 2 * c * k * L := by
            have h1 : 2 * c * L * b + c * t < 2 * c * L * b + c * L := by nlinarith [hp.2]
            have h3 : 2 * c * L * (b + 1) ≤ 2 * c * L * k := Nat.mul_le_mul_left _ hp.1
            nlinarith
          have hmod2cL : (2 * c * L * b + c * t) % (2 * c * L) = c * t := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by nlinarith [hp.2])]
          have hmodc : (2 * c * L * b + c * t) % c = 0 := by
            have hd : 2 * c * L * b + c * t = c * (2 * L * b + t) := by ring
            rw [hd]; exact Nat.mul_mod_right _ _
          refine ⟨lt_of_lt_of_le hltM (by rw [hM_eq]; omega), ?_⟩
          simp only [rhsSel, Bool.and_eq_true, decide_eq_true_eq]
          change (_ < 2 * c * k * L ∧ _ % (2 * c * L) < c * L) ∧ _ % c = 0
          exact ⟨⟨hltM, by rw [hmod2cL]; nlinarith [hp.2]⟩, hmodc⟩
        · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp₁ hp₂
          change 2 * c * L * b₂ + c * t₂ = 2 * c * L * b₃ + c * t₃ at h
          have hdiv : ∀ b t, t < L → (2 * c * L * b + c * t) / (2 * c * L) = b := fun b t ht ↦ by
            rw [Nat.mul_add_div (by nlinarith), Nat.div_eq_of_lt (by nlinarith), add_zero]
          have hb : b₂ = b₃ := by rw [← hdiv b₂ t₂ hp₁.2, ← hdiv b₃ t₃ hp₂.2, h]
          subst hb
          exact Prod.ext rfl (mul_left_cancel₀ (by omega : c ≠ 0) (add_left_cancel h))
        · rw [Finset.mem_filter, Finset.mem_range] at hr
          simp only [rhsSel, Bool.and_eq_true, decide_eq_true_eq] at hr
          let b := r / (2 * c * L)
          let rem := r % (2 * c * L)
          change r < M + 1 ∧ (r < 2 * c * k * L ∧ rem < c * L) ∧ r % c = 0 at hr
          have hr_dec : 2 * c * L * b + rem = r := Nat.div_add_mod r (2 * c * L)
          have hb_lt : b < k := by
            by_contra hge
            have : 2 * c * k * L ≤ 2 * c * L * b := by
              calc 2 * c * k * L = 2 * c * L * k := by ring
                _ ≤ 2 * c * L * b := Nat.mul_le_mul_left _ (not_lt.mp hge)
            omega
          have hrem_mod : rem % c = 0 := by
            have hc_dvd_2cL : c ∣ 2 * c * L := ⟨2 * L, by ring⟩
            have hc_dvd_r : c ∣ r := Nat.dvd_of_mod_eq_zero hr.2.2
            have hc_dvd_mul : c ∣ 2 * c * L * b := dvd_mul_of_dvd_left hc_dvd_2cL b
            exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_add_right hc_dvd_mul).mp (hr_dec ▸ hc_dvd_r))
          rcases Nat.dvd_of_mod_eq_zero hrem_mod with ⟨t, ht⟩
          have ht_lt : t < L := Nat.lt_of_mul_lt_mul_left (ht ▸ hr.2.1.2)
          refine ⟨(b, t), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hb_lt,
            Finset.mem_range.mpr ht_lt⟩, ?_⟩
          rw [← ht, hr_dec]
      rw [hbij, Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hb : rhsSel (S, r) = true <;> simp [hb]
    have hlhs_coord_eq : ∀ (j : Fin S.length) (h : Fin d),
        ((stepState P d (fun m ↦ lhsSel ((S, j.1), m)) (M + 1)).getD (d + h.1) 0 : ℤ) =
          (((threePartToExpEqScaled α hα0 hα1 c D S).lhsCoord 0 j h).num) ∧
          (((threePartToExpEqScaled α hα0 hα1 c D S).lhsCoord 0 j h).den : ℤ) = 1 := by
      intro j h
      have hsc := stepState_acc_eq_scaled_coeff (fun m ↦ lhsSel ((S, j.1), m)) M
        (lacunaryGeomPoly c S[j.1]) (hlhs_aeval j) h
      have hq : (threePartToExpEqScaled α hα0 hα1 c D S).lhsCoord 0 j h =
          (((stepState P d (fun m ↦ lhsSel ((S, j.1), m)) (M + 1)).getD (d + h.1) 0 : ℤ) : ℚ) := by
        simp only [threePartToExpEqScaled_lhsCoord, D, Int.cast_pow]; exact hsc.symm
      rw [hq]; exact ⟨rfl, by simp⟩
    have hrhs_coord_eq : ∀ h : Fin d,
        ((stepState P d (fun m ↦ rhsSel (S, m)) (M + 1)).getD (d + h.1) 0 : ℤ) =
          (((threePartToExpEqScaled α hα0 hα1 c D S).rhsCoord 0 h).num) ∧
          (((threePartToExpEqScaled α hα0 hα1 c D S).rhsCoord 0 h).den : ℤ) = 1 := by
      intro h
      have hsc := stepState_acc_eq_scaled_coeff (fun m ↦ rhsSel (S, m)) M
        (threePartRhsPoly c k L) hrhs_aeval h
      have hq : (threePartToExpEqScaled α hα0 hα1 c D S).rhsCoord 0 h =
          (((stepState P d (fun m ↦ rhsSel (S, m)) (M + 1)).getD (d + h.1) 0 : ℤ) : ℚ) := by
        simp only [threePartToExpEqScaled_rhsCoord, D, Int.cast_pow]; exact hsc.symm
      rw [hq]; exact ⟨rfl, by simp⟩
    rw [encodeRawExpSystem_def, toRawInput_toIntList_singleEq]
    refine congrArg encodeBinaryIntList ?_
    have hlhs_list : ((List.range S.length).flatMap fun j ↦
        (d : ℤ) :: ((List.finRange d).flatMap fun h ↦
          [((stepState P d (fun m ↦ lhsSel ((S, j), m)) (M + 1)).getD (d + h.1) 0), 1])) =
        (List.finRange S.length).flatMap fun j : Fin S.length ↦
          ((d : ℤ) :: (List.finRange d).flatMap fun h ↦
            [((threePartToExpEqScaled α hα0 hα1 c D S).lhsCoord 0 j h).num,
              (((threePartToExpEqScaled α hα0 hα1 c D S).lhsCoord 0 j h).den : ℤ)]) := by
      have hfin_S : (List.finRange S.length).map Fin.val = List.range S.length :=
        List.ext_getElem (by simp) fun i _ _ ↦ by simp
      rw [← hfin_S, List.flatMap_map]
      refine List.flatMap_congr fun j _ ↦ congrArg ((d : ℤ) :: ·) (List.flatMap_congr fun h _ ↦ ?_)
      rw [(hlhs_coord_eq j h).1, (hlhs_coord_eq j h).2]
    have hrhs_list : ((List.finRange d).flatMap fun h ↦
        [((stepState P d (fun m ↦ rhsSel (S, m)) (M + 1)).getD (d + h.1) 0), 1]) =
        (List.finRange d).flatMap fun h ↦
          [((threePartToExpEqScaled α hα0 hα1 c D S).rhsCoord 0 h).num,
            (((threePartToExpEqScaled α hα0 hα1 c D S).rhsCoord 0 h).den : ℤ)] :=
      List.flatMap_congr fun h _ ↦ by rw [(hrhs_coord_eq h).1, (hrhs_coord_eq h).2]
    simp only [M, c, P, d, cPoly] at hlhs_list hrhs_list ⊢
    change [(1 : ℤ), (S.length : ℤ), 1,
        (((List.range (P.natDegree + 1)).map P.coeff).length : ℤ)] ++
        ((List.range (P.natDegree + 1)).map P.coeff) ++
        [(1 : ℤ), (S.length : ℤ)] ++
        ((List.range S.length).flatMap fun j ↦ (d : ℤ) :: ((List.finRange d).flatMap fun h ↦
          [((stepState P d (fun m ↦ lhsSel ((S, j), m)) (M + 1)).getD (d + h.1) 0), 1])) ++
        [(1 : ℤ), (d : ℤ)] ++
        ((List.finRange d).flatMap fun h ↦
          [((stepState P d (fun m ↦ rhsSel (S, m)) (M + 1)).getD (d + h.1) 0), 1]) = _
    rw [hlhs_list, hrhs_list]
    simp only [threePartToExpEqScaled_base, List.length_map, List.length_range, List.cons_append,
      List.nil_append, List.append_assoc]
    rfl
  · simp [hv]

private def trivialSolvableExpEq (α : AlgebraicClosure ℚ) (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    ExpEquation 0 where
  base _ := α
  base_ne_zero _ := hα0
  base_ne_one _ := hα1
  lhsCoord _ j := j.elim0
  rhsCoord _ _ := 0

private lemma trivialSolvableExpEq_hasSolution {α : AlgebraicClosure ℚ} (hα0 : α ≠ 0)
    (hα1 : α ≠ 1) : (trivialSolvableExpEq α hα0 hα1).HasSolution :=
  ⟨Fin.elim0, fun i ↦ by rw [Subsingleton.elim i 0]; simp [ExpSystem.rhsCoeff_def,
    trivialSolvableExpEq]⟩

private def isZeroWellFormedThreePart (I : ThreePartitionInstance) : Bool :=
  decide (I.numTriples = 0) && decide (I.items.length = 0)

private def isPosWellFormedThreePart (I : ThreePartitionInstance) : Bool :=
  decide (1 ≤ I.numTriples) && decide (I.items.length = 3 * I.numTriples) &&
    decide (I.items.sum = I.numTriples * I.bound) &&
    (List.range I.items.length).all fun j ↦
      decide (0 < I.items.getD j 0) && decide (I.bound < 4 * I.items.getD j 0) &&
        decide (2 * I.items.getD j 0 < I.bound)

private lemma isPosWellFormedThreePart_eq_true_iff (I : ThreePartitionInstance) :
    isPosWellFormedThreePart I = true ↔ 1 ≤ I.numTriples ∧ I.IsWellFormed := by
  simp only [isPosWellFormedThreePart, ThreePartitionInstance.isWellFormed_iff, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ ⟨h1, h2, fun a ha ↦ ?_, h3⟩,
    fun ⟨h1, h2, h4, h3⟩ ↦ ⟨⟨⟨h1, h2⟩, h3⟩, fun j hj ↦ ?_⟩⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
    obtain ⟨⟨ha0, ha1⟩, ha2⟩ := h4 j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at ha0 ha1 ha2
    exact ⟨ha0, ha1, ha2⟩
  · obtain ⟨ha0, ha1, ha2⟩ := h4 I.items[j] (List.getElem_mem hj)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    exact ⟨⟨ha0, ha1⟩, ha2⟩

private lemma computableInPolyTime_items_threePartition :
    ComputableInPolyTime encodeUnaryThreePartition encodeUnaryNatList
      ThreePartitionInstance.items := by
  have hToList : ComputableInPolyTime encodeUnaryThreePartition encodeUnaryNatList
      ThreePartitionInstance.toNatList :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hLen := psub (hToList.comp computableInPolyTime_length_unaryNatList) (pconst 2)
  have hGet : ComputableInPolyTime (encodeProdList encodeUnaryThreePartition unaryUnit) unaryUnit
      (fun p ↦ p.1.toNatList.getD (p.2 + 2) 0) :=
    ((pfst.comp hToList).prodMk (padd psnd (pconst 2))).comp computableInPolyTime_getD_unaryNatList
  refine of_raw ((hLen.build_flatMap_bool
    (papp (prepl hGet (pconst true)) (pconst [false]))).of_eq fun I ↦ ?_)
  dsimp only [Function.comp_apply]
  have hlen : I.toNatList.length - 2 = I.items.length := by
    simp [ThreePartitionInstance.toNatList_def]
  rw [hlen, encodeUnaryNatList_def]
  have hrng : I.items = (List.range I.items.length).map fun j ↦ I.items.getD j 0 :=
    List.ext_getElem (by simp) fun j hj _ ↦ by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  conv_rhs => rw [hrng]
  rw [List.flatMap_map]
  refine List.flatMap_congr fun j hj ↦ ?_
  have hj' : j < I.items.length := List.mem_range.mp hj
  have hget : I.toNatList.getD (j + 2) 0 = I.items.getD j 0 := by
    simp [ThreePartitionInstance.toNatList_def, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj']
  rw [hget, encodeUnaryNat_def]

/-- Raw polynomial-time reduction input for `ThreePartitionInstance` over a fixed
non-root-of-unity base `α`. -/
noncomputable def threePartToRawInput (α : AlgebraicClosure ℚ) (hα0 : α ≠ 0) (hα1 : α ≠ 1)
    (I : ThreePartitionInstance) : RawExpSystemInput :=
  if isZeroWellFormedThreePart I then
    (trivialSolvableExpEq α hα0 hα1).toRawInput
  else if isPosWellFormedThreePart I then
    threePartItemsToRawInput α hα0 hα1 I.items
  else
    (unsolvableExpEq α hα0 hα1).toRawInput

/-- Computing `I ↦ encodeRawExpSystem (threePartToRawInput α hα0 hα1 I)` is polynomial-time
computable from `encodeUnaryThreePartition` to `id : List Bool → List Bool`. -/
theorem computableInPolyTime_threePartToRawInput {α : AlgebraicClosure ℚ} (hα0 : α ≠ 0)
    (hα1 : α ≠ 1) :
    ComputableInPolyTime encodeUnaryThreePartition (id : List Bool → List Bool)
      (fun I ↦ encodeRawExpSystem (threePartToRawInput α hα0 hα1 I)) := by
  let enc := encodeUnaryThreePartition
  have hToList : ComputableInPolyTime enc encodeUnaryNatList ThreePartitionInstance.toNatList :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hm : ComputableInPolyTime enc unaryUnit ThreePartitionInstance.numTriples :=
    ((hToList.prodMk (pconst 0)).comp computableInPolyTime_getD_unaryNatList).of_eq fun _ ↦ rfl
  have hB : ComputableInPolyTime enc unaryUnit ThreePartitionInstance.bound :=
    ((hToList.prodMk (pconst 1)).comp computableInPolyTime_getD_unaryNatList).of_eq fun _ ↦ rfl
  have hItems := computableInPolyTime_items_threePartition
  have hILen := hItems.comp computableInPolyTime_length_unaryNatList
  have hISum := hItems.comp computableInPolyTime_sum_unaryNatList
  have hZeroWF : ComputableInPolyTime enc encodeBool isZeroWellFormedThreePart :=
    ((peq hm (pconst 0)).and (peq hILen (pconst 0))).of_eq fun _ ↦ rfl
  have hItemAt : ComputableInPolyTime (encodeProdList enc unaryUnit) unaryUnit
      (fun p ↦ p.1.items.getD p.2 0) :=
    ((pfst.comp hItems).prodMk psnd).comp computableInPolyTime_getD_unaryNatList
  have hItemPred : ComputableInPolyTime (encodeProdList enc unaryUnit) encodeBool
      (fun p ↦ decide (0 < p.1.items.getD p.2 0) &&
        decide (p.1.bound < 4 * p.1.items.getD p.2 0) &&
        decide (2 * p.1.items.getD p.2 0 < p.1.bound)) :=
    ((plt (pconst 0) hItemAt).and (plt (pfst.comp hB) (pmul (pconst 4) hItemAt))).and
      (plt (pmul (pconst 2) hItemAt) (pfst.comp hB))
  have hPosWF : ComputableInPolyTime enc encodeBool isPosWellFormedThreePart :=
    ((((ple (pconst 1) hm).and (peq hILen (pmul (pconst 3) hm))).and
      (peq hISum (pmul hm hB))).and (hILen.forall_lt hItemPred)).of_eq fun _ ↦ rfl
  exact (ComputableInPolyTime.ite hZeroWF
    (pconst (encodeRawExpSystem (trivialSolvableExpEq α hα0 hα1).toRawInput))
    (ComputableInPolyTime.ite hPosWF
      (hItems.comp (computableInPolyTime_threePartItemsToRawInput hα0 hα1))
      (pconst (encodeRawExpSystem (unsolvableExpEq α hα0 hα1).toRawInput)))).of_eq fun I ↦ by
        dsimp only [threePartToRawInput]; split_ifs <;> rfl

/-- **Corollary 2.6 (`PolyTimeManyOneReducible`, non-root-of-unity case)**: `3-Partition`
polynomial-time many-one reduces to `fixedBaseSingleEqLanguage α` for every non-root-of-unity
base `α ∈ ℚ̄ \ ({0} ∪ 𝒰)`. -/
theorem polyTimeManyOneReducible_threePartition_fixedBaseSingleEq {α : AlgebraicClosure ℚ}
    (hα0 : α ≠ 0) (hα1 : α ≠ 1) (hord : ¬IsOfFinOrder α) :
    PolyTimeManyOneReducible encodeUnaryThreePartition (id : List Bool → List Bool)
      threePartitionLanguage (fixedBaseSingleEqLanguage α) := by
  refine polyTimeManyOneReducible_iff.mpr
    ⟨fun I ↦ encodeRawExpSystem (threePartToRawInput α hα0 hα1 I),
      computableInPolyTime_threePartToRawInput hα0 hα1, fun I ↦ ?_⟩
  dsimp only [threePartToRawInput]
  by_cases hz : isZeroWellFormedThreePart I = true
  · simp only [hz, ↓reduceIte]
    have hmem := encodeRawExpSystem_toRawInput_mem_fixedBase_iff
      (E₀ := trivialSolvableExpEq α hα0 hα1) (α := α) rfl
    rw [hmem]
    simp only [isZeroWellFormedThreePart, Bool.and_eq_true, decide_eq_true_eq] at hz
    have hnil : I.items = [] := List.length_eq_zero_iff.mp hz.2
    have hwf : I.IsWellFormed := ⟨by simp [hz.1, hz.2], fun a ha ↦ by simp [hnil] at ha,
      by simp [hz.1, hnil]⟩
    have hpart : I.HasThreePartition := ⟨fun i ↦ by exfalso; simpa [hz.2] using i.2,
      fun j ↦ by exfalso; simpa [hz.1] using j.2⟩
    exact ⟨fun _ ↦ trivialSolvableExpEq_hasSolution hα0 hα1,
      fun _ ↦ mem_threePartitionLanguage_iff.mpr ⟨hwf, hpart⟩⟩
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    by_cases hp : isPosWellFormedThreePart I = true
    · simp only [hp, ↓reduceIte]
      obtain ⟨hm, hI⟩ := (isPosWellFormedThreePart_eq_true_iff I).mp hp
      have hk_eq : I.items.length / 3 = I.numTriples := by rw [hI.1]; omega
      have hL_eq : I.items.sum / (I.items.length / 3) = I.bound := by
        rw [hk_eq, hI.2.2, Nat.mul_div_cancel_left _ hm]
      have hv : isValidThreePartCand I.items = true :=
        (isValidThreePartCand_eq_true_iff I.items).mpr
          ⟨hk_eq ▸ hm, hk_eq ▸ hI.1, by rw [hL_eq, hk_eq]; exact hI.2.2,
            fun a ha ↦ by rw [hL_eq]; exact (hI.2.1 a ha).2⟩
      dsimp only [threePartItemsToRawInput]
      simp only [hv, ↓reduceIte]
      let c := nonROUSeparationBound α I.items.sum
      let M := 2 * c * I.items.sum
      let D := (TauCeti.primitiveMinpoly α).leadingCoeff ^ M
      have hD : D ≠ 0 := pow_ne_zero M (TauCeti.leadingCoeff_primitiveMinpoly_pos α).ne'
      have hmem := encodeRawExpSystem_toRawInput_mem_fixedBase_iff
        (E₀ := threePartToExpEqScaled α hα0 hα1 c D I.items) (α := α)
        (threePartToExpEqScaled_base α hα0 hα1 c D I.items 0)
      rw [hmem, threePartToExpEqScaled_hasSolution_iff α hα0 hα1 c hD I.items]
      exact (threePartToExpEqGap_hasSolution_iff hα0 hα1 hord I
        (lenstraSeparationConstant_le_nonROUSeparationBound α I.items.sum) hm hI).1
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      have hmem := encodeRawExpSystem_toRawInput_mem_fixedBase_iff
        (E₀ := unsolvableExpEq α hα0 hα1) (α := α) (unsolvableExpEq_base α hα0 hα1 0)
      rw [hmem]
      refine ⟨fun hImem ↦ ?_, fun hsol ↦ absurd hsol (unsolvableExpEq_not_hasSolution hα0 hα1)⟩
      exfalso
      have hwf := (mem_threePartitionLanguage_iff.mp hImem).1
      rcases Nat.eq_zero_or_pos I.numTriples with hm0 | hm1
      · apply hz
        simp only [isZeroWellFormedThreePart, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hm0, by rw [hwf.1, hm0, mul_zero]⟩
      · exact hp ((isPosWellFormedThreePart_eq_true_iff I).mpr ⟨hm1, hwf⟩)

/-- **Corollary 2.6 (Part 2, non-root-of-unity case)**: for every non-root-of-unity base
`α ∈ AlgebraicClosure ℚ` (`α ≠ 0`, `α ≠ 1`, `¬IsOfFinOrder α`), `fixedBaseSingleEqLanguage α`
is $\mathrm{NP}$-hard under binary encoding `id : List Bool → List Bool`. -/
theorem fixedBaseSingleEqLanguage_isNPHard_of_not_isOfFinOrder {α : AlgebraicClosure ℚ}
    (hα0 : α ≠ 0) (hα1 : α ≠ 1) (hord : ¬IsOfFinOrder α) :
    IsNPHard (id : List Bool → List Bool) (fixedBaseSingleEqLanguage α) :=
  IsStronglyNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_threePartition.trans
      (polyTimeManyOneReducible_threePartition_fixedBaseSingleEq hα0 hα1 hord))

/-- **Corollary 2.6 (Unconditional Fixed-Base $\mathrm{NP}$-Hardness)**: for every algebraic base
`α ∈ AlgebraicClosure ℚ` with `α ≠ 0` and `α ≠ 1`, the fixed-base single-equation Diophantine
problem `fixedBaseSingleEqLanguage α` is $\mathrm{NP}$-hard under `id : List Bool → List Bool`. -/
theorem fixedBaseSingleEqLanguage_isNPHard {α : AlgebraicClosure ℚ} (hα0 : α ≠ 0)
    (hα1 : α ≠ 1) : IsNPHard (id : List Bool → List Bool) (fixedBaseSingleEqLanguage α) := by
  by_cases hord : IsOfFinOrder α
  · exact fixedBaseSingleEqLanguage_isNPHard_of_isOfFinOrder hα0 hα1 hord
  · exact fixedBaseSingleEqLanguage_isNPHard_of_not_isOfFinOrder hα0 hα1 hord

end Papers.arxiv_2210_00086
