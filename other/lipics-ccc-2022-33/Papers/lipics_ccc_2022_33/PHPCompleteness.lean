/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Alexandros Hollender, Siddhartha
   Jain, Gilbert Maystre, William Pires, Robert Robere, Ran Tao, "Further Collapses in TFNP",
   lipics-ccc-2022-33, DOI: https://doi.org/10.4230/LIPIcs.CCC.2022.33. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2022_33.Defs
import Papers.lipics_ccc_2022_33.GridBasics
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Nat.Size

/-!
# Completeness of Grid Pigeonhole Problems (Lemma 5)

This module proves that the two pigeonhole restrictions of the `Grid` problem from Göös, Hollender,
Jain, Maystre, Pires, Robere, and Tao (CCC 2022, Lemma 5) are complete for `PPADS` and `PPAD` under
polynomial-time search reductions:

* `InjPHP` is `PPADS`-complete (`InjPHP_searchComplete`);
* `BijPHP` is `PPAD`-complete (`BijPHP_searchComplete`).
-/

public section

namespace Papers.lipics_ccc_2022_33

open Cslib.Complexity Cslib.BitString Cslib.Circuits.Boolean Turing.MultiTapeTM
open ComputableInPolyTime

/-! ### Shared binary word and circuit consistency helpers -/

private theorem binaryValue_zeroVertex (k : ℕ) : binaryValue (zeroVertex k) = 0 := by
  have h := binaryValue_replicate_false_append k []; simp only [List.append_nil] at h; exact h

private theorem binaryWord_binaryValue_of_length_eq {k : ℕ} {u : List Bool} (hu : u.length = k) :
    binaryWord k (binaryValue u) = u :=
  binaryValue_injective_of_length_eq
    ((length_binaryWord (hu ▸ binaryValue_lt_two_pow u)).trans hu.symm)
    (binaryValue_binaryWord k (binaryValue u))

private theorem binaryValue_eq_zero_iff {k : ℕ} {u : List Bool} (hu : u.length = k) :
    binaryValue u = 0 ↔ u = zeroVertex k :=
  ⟨fun h => binaryValue_injective_of_length_eq (hu.trans (length_zeroVertex k).symm)
    (h.trans (binaryValue_zeroVertex k).symm), fun h => h ▸ binaryValue_zeroVertex k⟩

private theorem succBar_predBar_of_consistent {N M : ℕ} {cS cP : CircuitCode}
    {FS FP : ℕ → ℕ → Option ℕ}
    (hsemS : ∀ x y, x ≤ N → y ≤ M → evalRaw N M cS x y = FS x y)
    (hsemP : ∀ x y, x ≤ N → y ≤ M → evalRaw N M cP x y = FP x y)
    (hFS_dom : ∀ x y v, FS x y = some v → 1 ≤ x ∧ x ≤ N ∧ 1 ≤ y ∧ y + 1 ≤ M ∧ 1 ≤ v ∧ v ≤ N)
    (hFP_dom : ∀ x y v, FP x y = some v → 1 ≤ x ∧ x ≤ N ∧ 2 ≤ y ∧ y ≤ M ∧ 1 ≤ v ∧ v ≤ N)
    (hcons : ∀ x x' y, FS x y = some x' ↔ FP x' (y + 1) = some x) :
    (∀ x y, succBar N M true cS cP x y = FS x y) ∧
    (∀ x y, predBar N M true cS cP x y = FP x y) := by
  refine ⟨fun x y => Option.ext fun x' => ?_, fun x y => Option.ext fun x' => ?_⟩
  · rw [succBar_eq_some_iff]
    refine ⟨fun ⟨_, h2, _, _h4, hS, _⟩ => by rwa [hsemS x y h2 (by omega)] at hS, fun hF => ?_⟩
    obtain ⟨h1, h2, h3, h4, _, h6⟩ := hFS_dom x y x' hF
    exact ⟨h1, h2, h3, h4, by rw [hsemS x y h2 (by omega), hF],
      fun _ => by rw [hsemP x' (y + 1) h6 h4, (hcons x x' y).mp hF]⟩
  · rw [predBar_eq_some_iff]
    refine ⟨fun ⟨_, _, h2, _, h4, hP, _⟩ => by rwa [hsemP x y h2 h4] at hP, fun hF => ?_⟩
    obtain ⟨h1, h2, h3, h4, _, h6⟩ := hFP_dom x y x' hF
    exact ⟨rfl, h1, h2, h3, h4, by rw [hsemP x y h2 h4, hF],
      by rw [hsemS x' (y - 1) h6 (by omega),
        (hcons x' x (y - 1)).mpr (by rwa [show y - 1 + 1 = y by omega])]⟩

/-! ### Lemma 5: `InjPHP` is `PPADS`-complete and `BijPHP` is `PPAD`-complete -/

private def phpWidth (I : GridInstance) : ℕ := 1 + I.N.size
private def phpRow (N k : ℕ) : ℕ := if decide (k = 0) then N else k
private def phpIdx (N x : ℕ) : ℕ := if decide (x = N) then 0 else x
private def phpEnc (N : ℕ) (col : Bool) (x : ℕ) : List Bool := col :: binaryWord N.size (phpIdx N x)

private theorem phpRow_bounds {N k : ℕ} (hk : k < N) : 1 ≤ phpRow N k ∧ phpRow N k ≤ N := by
  unfold phpRow; split_ifs <;> simp_all <;> omega

private theorem phpIdx_lt {N x : ℕ} (hx1 : 1 ≤ x) (hxN : x ≤ N) : phpIdx N x < N := by
  unfold phpIdx; split_ifs <;> simp_all <;> omega

private theorem phpIdx_phpRow {N k : ℕ} (hk : k < N) : phpIdx N (phpRow N k) = k := by
  unfold phpRow phpIdx; split_ifs <;> simp_all

private theorem phpRow_phpIdx {N x : ℕ} (hx1 : 1 ≤ x) : phpRow N (phpIdx N x) = x := by
  unfold phpRow phpIdx; split_ifs <;> simp_all

private theorem length_phpEnc {N x : ℕ} (col : Bool) (hx1 : 1 ≤ x) (hxN : x ≤ N) :
    (phpEnc N col x).length = 1 + N.size := by
  unfold phpEnc
  rw [List.length_cons, length_binaryWord ((phpIdx_lt hx1 hxN).trans (Nat.lt_size_self N))]; omega

private theorem phpEnc_decode {I : GridInstance} {u : List Bool} (hu : u.length = phpWidth I)
    (hk : binaryValue u.tail < I.N) :
    phpEnc I.N (u.headD false) (phpRow I.N (binaryValue u.tail)) = u := by
  cases u with
  | nil => simp only [List.length_nil, phpWidth] at hu; omega
  | cons b t =>
    simp only [List.headD_cons, List.tail_cons] at hk ⊢; unfold phpEnc
    rw [phpIdx_phpRow hk, binaryWord_binaryValue_of_length_eq (by simp [phpWidth] at hu; omega)]

private theorem eq_zeroVertex_phpWidth_iff {I : GridInstance} {u : List Bool}
    (hu : u.length = phpWidth I) :
    u = zeroVertex (phpWidth I) ↔ u.headD false = false ∧ binaryValue u.tail = 0 := by
  cases u with
  | nil => simp only [List.length_nil, phpWidth] at hu; omega
  | cons b t =>
    have ht : t.length = I.N.size := by simp [phpWidth] at hu; omega
    have hz : zeroVertex (phpWidth I) = false :: zeroVertex I.N.size := by
      unfold zeroVertex phpWidth; rw [show 1 + I.N.size =
        I.N.size + 1 by omega, List.replicate_succ]
    rw [hz, List.cons.injEq, List.headD_cons, List.tail_cons, binaryValue_eq_zero_iff ht]

private def phpSucc (p : GridInstance × List Bool) : List Bool :=
  let I := p.1; let u := p.2; let k := binaryValue u.tail; let x := phpRow I.N k
  if decide (k < I.N) then
    if u.headD false then if decide (k = 0) then u else phpEnc I.N false x
    else if (I.succ x 1).isSome then phpEnc I.N true ((I.succ x 1).getD 0) else u
  else u

private def phpPred (p : GridInstance × List Bool) : List Bool :=
  let I := p.1; let u := p.2; let k := binaryValue u.tail; let x := phpRow I.N k
  if decide (k < I.N) then
    if u.headD false then
      if (I.pred x 2).isSome then phpEnc I.N false ((I.pred x 2).getD 0) else u
    else if decide (k = 0) then u else phpEnc I.N true x
  else u

private def phpBack (p : GridInstance × List Bool) : List Bool :=
  let I := p.1; let u := p.2; let k := binaryValue u.tail; let x := phpRow I.N k
  if u.headD false then
    if decide (k = 0) then encodeSolBits I.N I.M false false true ((I.pred I.N 2).getD 0) 0 0
    else encodeSolBits I.N I.M true false false x 0 0
  else encodeSolBits I.N I.M false false false x 0 0

private theorem preservesWidth_phpSucc : PreservesWidth phpWidth phpSucc := by
  intro I u hu; unfold phpSucc; dsimp only
  split_ifs with hk hcol hk0 hsome
  · exact hu
  · simp only [decide_eq_true_eq] at hk
    exact length_phpEnc false (phpRow_bounds hk).1 (phpRow_bounds hk).2
  · cases hS : I.succ (phpRow I.N (binaryValue u.tail)) 1 with
    | none => simp [hS] at hsome
    | some _ =>
      have hb := succBar_eq_some_bounds hS
      simp only [Option.getD_some]; exact length_phpEnc true hb.2.2.2.2.1 hb.2.2.2.2.2
  · exact hu
  · exact hu

private theorem preservesWidth_phpPred : PreservesWidth phpWidth phpPred := by
  intro I u hu; unfold phpPred; dsimp only
  split_ifs with hk hcol hsome hk0
  · cases hP : I.pred (phpRow I.N (binaryValue u.tail)) 2 with
    | none => simp [hP] at hsome
    | some _ =>
      have hb := predBar_eq_some_bounds hP
      simp only [Option.getD_some]; exact length_phpEnc false hb.2.2.2.2.2.1 hb.2.2.2.2.2.2
  · exact hu
  · exact hu
  · simp only [decide_eq_true_eq] at hk
    exact length_phpEnc true (phpRow_bounds hk).1 (phpRow_bounds hk).2
  · exact hu

private theorem hasOut_php_iff {I : GridInstance} (hr : I.r = true) {u : List Bool}
    (hu : u.length = phpWidth I) :
    hasOut phpWidth phpPred phpSucc I u = true ↔
      binaryValue u.tail < I.N ∧
        if u.headD false then binaryValue u.tail ≠ 0
        else (I.succ (phpRow I.N (binaryValue u.tail)) 1).isSome = true := by
  set k := binaryValue u.tail with hk_def; set x := phpRow I.N k with hx_def
  constructor
  · intro hout; obtain ⟨_, hne, _⟩ := of_decide_eq_true hout
    by_cases hk : k < I.N
    · refine ⟨hk, ?_⟩
      cases hcol : u.headD false
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hS : I.succ x 1 with
        | none =>
          exact (hne (by
            unfold phpSucc; dsimp only; rw [← hk_def, ← hx_def, hcol, hS]; simp [hk])).elim
        | some _ => rfl
      · simp only [↓reduceIte]; intro hk0
        exact hne (by unfold phpSucc; dsimp only; rw [← hk_def, hcol]; simp [hk0])
    · exact (hne (by unfold phpSucc; dsimp only; rw [← hk_def]; simp [hk])).elim
  · rintro ⟨hk, hbr⟩; have hb := phpRow_bounds hk; have hdec := phpEnc_decode hu hk
    cases hcol : u.headD false
    · rw [hcol] at hbr hdec; simp only [Bool.false_eq_true, ↓reduceIte] at hbr
      cases hS : I.succ x 1 with
      | none => simp [hS] at hbr
      | some x' =>
        have hsb := succBar_eq_some_bounds hS
        have hP : I.pred x' 2 = some x := by
          change predBar I.N I.M I.r I.S I.P x' 2 = some x
          rw [hr]; exact succBar_eq_some_iff_predBar_eq_some.mp (hr ▸ hS)
        have hSv : phpSucc (I, u) = phpEnc I.N true x' := by
          unfold phpSucc; dsimp only; rw [← hk_def, ← hx_def, hcol, hS]; simp [hk]
        have hPv : phpPred (I, phpEnc I.N true x') = u := by
          unfold phpPred; dsimp only
          have hkt : binaryValue (phpEnc I.N true x').tail = phpIdx I.N x' := by simp [phpEnc]
          rw [hkt, phpRow_phpIdx hsb.2.2.2.2.1]
          simp only [phpEnc, List.headD_cons, ↓reduceIte,
            decide_eq_true (phpIdx_lt hsb.2.2.2.2.1 hsb.2.2.2.2.2), hP, Option.isSome_some,
            Option.getD_some]; exact hdec
        refine decide_eq_true ⟨by rw [hSv, hPv], fun heq => by
          have := congrArg (fun v => v.headD false) heq; rw [hSv,
            hcol] at this; simp [phpEnc] at this,
          fun heq => by
            rw [hSv] at heq
            have hz := (eq_zeroVertex_phpWidth_iff
              (length_phpEnc true hsb.2.2.2.2.1 hsb.2.2.2.2.2)).mp heq
            simp [phpEnc] at hz⟩
    · rw [hcol] at hbr hdec; simp only [↓reduceIte] at hbr
      have hSv : phpSucc (I, u) = phpEnc I.N false x := by
        unfold phpSucc; dsimp only; rw [← hk_def, ← hx_def, hcol]; simp [hk, hbr]
      have hPv : phpPred (I, phpEnc I.N false x) = u := by
        unfold phpPred; dsimp only
        have hkt : binaryValue (phpEnc I.N false x).tail = k := by
          simp [phpEnc, hx_def, phpIdx_phpRow hk]
        rw [hkt, ← hx_def]
        simp only [phpEnc, List.headD_cons, Bool.false_eq_true, ↓reduceIte,
          decide_eq_true hk, decide_eq_false hbr]; exact hdec
      refine decide_eq_true ⟨by rw [hSv, hPv], fun heq => by
        have := congrArg (fun v => v.headD false) heq; rw [hSv,
          hcol] at this; simp [phpEnc] at this,
        fun heq => by
          rw [hSv] at heq
          have hz := (eq_zeroVertex_phpWidth_iff (length_phpEnc false hb.1 hb.2)).mp heq
          simp [phpEnc, phpIdx_phpRow hk, hbr] at hz⟩

private theorem hasIn_php_iff {I : GridInstance} (hr : I.r = true) {u : List Bool}
    (hu : u.length = phpWidth I) :
    hasIn phpWidth phpPred phpSucc I u = true ↔
      binaryValue u.tail < I.N ∧
        if u.headD false then (I.pred (phpRow I.N (binaryValue u.tail)) 2).isSome = true
        else binaryValue u.tail ≠ 0 := by
  set k := binaryValue u.tail with hk_def; set x := phpRow I.N k with hx_def
  constructor
  · intro hin; obtain ⟨_, hne, _⟩ := of_decide_eq_true hin
    by_cases hk : k < I.N
    · refine ⟨hk, ?_⟩
      cases hcol : u.headD false
      · simp only [Bool.false_eq_true, ↓reduceIte]; intro hk0
        exact hne (by unfold phpPred; dsimp only; rw [← hk_def, hcol]; simp [hk0])
      · simp only [↓reduceIte]
        cases hP : I.pred x 2 with
        | none =>
          exact (hne (by
            unfold phpPred; dsimp only; rw [← hk_def, ← hx_def, hcol, hP]; simp [hk])).elim
        | some _ => rfl
    · exact (hne (by unfold phpPred; dsimp only; rw [← hk_def]; simp [hk])).elim
  · rintro ⟨hk, hbr⟩; have hb := phpRow_bounds hk; have hdec := phpEnc_decode hu hk
    cases hcol : u.headD false
    · rw [hcol] at hbr hdec; simp only [Bool.false_eq_true, ↓reduceIte] at hbr
      let v := phpEnc I.N true x
      have hv_len : v.length = phpWidth I := length_phpEnc true hb.1 hb.2
      have hkt : binaryValue v.tail = k := by simp [v, phpEnc, hx_def, phpIdx_phpRow hk]
      have hout_v : hasOut phpWidth phpPred phpSucc I v = true :=
        (hasOut_php_iff hr hv_len).mpr
          ⟨by rw [hkt]; exact hk,
            by rw [hkt]; simp only [v, phpEnc, List.headD_cons, ↓reduceIte]; exact hbr⟩
      have hSv : phpSucc (I, v) = u := by
        unfold phpSucc; dsimp only; rw [hkt, ← hx_def]
        simp only [v, phpEnc, List.headD_cons, ↓reduceIte, decide_eq_true hk,
          decide_eq_false hbr]; exact hdec
      exact hSv ▸ hasIn_of_hasOut hout_v
    · rw [hcol] at hbr hdec; simp only [↓reduceIte] at hbr
      cases hP : I.pred x 2 with
      | none => simp [hP] at hbr
      | some x' =>
        have hpb := predBar_eq_some_bounds hP
        have hS : I.succ x' 1 = some x := by
          change succBar I.N I.M I.r I.S I.P x' 1 = some x
          rw [hr]; exact succBar_eq_some_iff_predBar_eq_some.mpr (hr ▸ hP)
        let v := phpEnc I.N false x'
        have hv_len : v.length = phpWidth I :=
          length_phpEnc false hpb.2.2.2.2.2.1 hpb.2.2.2.2.2.2
        have hkt : binaryValue v.tail = phpIdx I.N x' := by simp [v, phpEnc]
        have hlt := phpIdx_lt hpb.2.2.2.2.2.1 hpb.2.2.2.2.2.2
        have hout_v : hasOut phpWidth phpPred phpSucc I v = true :=
          (hasOut_php_iff hr hv_len).mpr
            ⟨by rw [hkt]; exact hlt, by simp [v, phpEnc, phpRow_phpIdx hpb.2.2.2.2.2.1, hS]⟩
        have hSv : phpSucc (I, v) = u := by
          unfold phpSucc; dsimp only; rw [hkt, phpRow_phpIdx hpb.2.2.2.2.2.1]
          simp only [v, phpEnc, List.headD_cons, Bool.false_eq_true, ↓reduceIte,
            decide_eq_true hlt, hS, Option.isSome_some, Option.getD_some]; exact hdec
        exact hSv ▸ hasIn_of_hasOut hout_v

private theorem computableInPolyTime_phpBase :
    ComputableInPolyTime phpWidth encGridInstance encUnary ∧
    ComputableInPolyTime phpSucc (encPair encGridInstance encBits) encBits ∧
    ComputableInPolyTime phpPred (encPair encGridInstance encBits) encBits ∧
    ComputableInPolyTime phpBack (encPair encGridInstance encBits) encBits := by
  have hw : ComputableInPolyTime phpWidth encGridInstance encUnary :=
    unary_add.comp ((const 1).prod
      (binary_size.comp (encGridInstance_N_polyTime (id' (encIn := encGridInstance)))))
  have hI := fst encGridInstance encBits; have hu := snd encGridInstance encBits
  have hN := encGridInstance_N_polyTime hI; have hM := encGridInstance_M_polyTime hI
  have hr := encGridInstance_r_polyTime hI
  have hS := encGridInstance_S_polyTime hI; have hP := encGridInstance_P_polyTime hI
  have hNs := binary_size.comp hN
  have _hk := computableInPolyTime_binaryValue_comp
    (w := fun p : GridInstance × List Bool => p.2.tail) (by polytime)
  have hx : ComputableInPolyTime
      (fun p : GridInstance × List Bool => phpRow p.1.N (binaryValue p.2.tail))
      (encPair encGridInstance encBits) encNat := by unfold phpRow; polytime
  have hsucc := computableInPolyTime_succBar hN hM hr hS hP hx (const 1)
  have hpred := computableInPolyTime_predBar hN hM hr hS hP hx (const 2)
  have hpredN := computableInPolyTime_predBar hN hM hr hS hP hN (const 2)
  have hEnc : ∀ (b : Bool) (fx : GridInstance × List Bool → ℕ),
      ComputableInPolyTime fx (encPair encGridInstance encBits) encNat →
      ComputableInPolyTime (fun p : GridInstance × List Bool => phpEnc p.1.N b (fx p))
        (encPair encGridInstance encBits) encBits := fun b fx hfx =>
    bitsCons (const b) (binaryWord_polyTime hNs (by unfold phpIdx; polytime))
  have hphpSucc : ComputableInPolyTime phpSucc (encPair encGridInstance encBits) encBits := by
    have _ := hEnc false _ hx
    have _ := hEnc true _ (optionGetDWithInput hsucc (const 0))
    unfold phpSucc; polytime
  have hphpPred : ComputableInPolyTime phpPred (encPair encGridInstance encBits) encBits := by
    have _ := hEnc false _ (optionGetDWithInput hpred (const 0))
    have _ := hEnc true _ hx
    unfold phpPred; polytime
  have hback : ComputableInPolyTime phpBack (encPair encGridInstance encBits) encBits := by
    have _ := optionGetDWithInput hpredN (const 0); unfold phpBack; polytime
  exact ⟨hw, hphpSucc, hphpPred, hback⟩

private theorem gridRel_phpBack_of_endOfLineRel {I : GridInstance} (hr : I.r = true)
    (hM : I.M = 2) (hNA : I.N = I.A) (hAB : I.A = I.B + 1) {u : List Bool}
    (h : endOfLineRel phpWidth phpPred phpSucc I u)
    (hb_or : I.b = true ∨ hasOut phpWidth phpPred phpSucc I u = false) :
    GridRel I (phpBack (I, u)) := by
  obtain ⟨hu, hpar⟩ := h
  set k := binaryValue u.tail with hk_def; set x := phpRow I.N k with hx_def
  have hklt : k < I.N := by
    by_contra hge
    have hout : hasOut phpWidth phpPred phpSucc I u = false :=
      Bool.eq_false_iff.mpr fun ho => hge ((hasOut_php_iff hr hu).mp ho).1
    have hin : hasIn phpWidth phpPred phpSucc I u = false :=
      Bool.eq_false_iff.mpr fun hi => hge ((hasIn_php_iff hr hu).mp hi).1
    have hnez : u ≠ zeroVertex (phpWidth I) := fun hz => by
      have h0 := ((eq_zeroVertex_phpWidth_iff hu).mp hz).2; rw [← hk_def] at h0; omega
    simp [hout, hin, hnez] at hpar
  have hxb := phpRow_bounds hklt
  cases hcol : u.headD false
  · have hout : hasOut phpWidth phpPred phpSucc I u = false :=
      Bool.eq_false_iff.mpr fun ho => by
        by_cases hk0 : k = 0
        · have hz := (eq_zeroVertex_phpWidth_iff hu).mpr ⟨hcol, hk0⟩
          have hin0 := hasIn_zeroVertex phpWidth phpPred phpSucc I
          rw [hz] at hpar ho; simp [hin0, ho] at hpar
        · have hin := (hasIn_php_iff hr hu).mpr ⟨hklt, by rw [hcol]; exact hk0⟩
          have hnez : u ≠ zeroVertex (phpWidth I) :=
            fun hz => hk0 ((eq_zeroVertex_phpWidth_iff hu).mp hz).2
          simp [hin, ho, hnez] at hpar
    have hSnone : I.succ x 1 = none := by
      cases hS : I.succ x 1 with
      | none => rfl
      | some _ =>
        have ht := (hasOut_php_iff hr hu).mpr ⟨hklt, by rw [hcol, ← hk_def, ← hx_def, hS]; rfl⟩
        rw [hout] at ht; cases ht
    refine gridRel_iff.mpr ⟨.missingPigeon x, ?_,
      isGridSolution_missingPigeon_iff.mpr ⟨hxb.1, by omega, hSnone⟩⟩
    unfold phpBack; dsimp only; rw [hcol, ← hk_def, ← hx_def, encodeGridSolution_missingPigeon]; rfl
  · have hnez : u ≠ zeroVertex (phpWidth I) := fun hz => by
      have := ((eq_zeroVertex_phpWidth_iff hu).mp hz).1; rw [hcol] at this; cases this
    by_cases hk0 : k = 0
    · have hxN : x = I.N := by simp [hx_def, phpRow, hk0]
      have hout : hasOut phpWidth phpPred phpSucc I u = false :=
        Bool.eq_false_iff.mpr fun ho => by
          have hne := ((hasOut_php_iff hr hu).mp ho).2; rw [hcol] at hne; exact hne hk0
      have hin : hasIn phpWidth phpPred phpSucc I u = true := by
        cases hi : hasIn phpWidth phpPred phpSucc I u
        · simp [hi, hout, hnez] at hpar
        · rfl
      have hpsome := ((hasIn_php_iff hr hu).mp hin).2
      rw [hcol, ← hk_def, ← hx_def, hxN] at hpsome; simp only [↓reduceIte] at hpsome
      cases hP : I.pred I.N 2 with
      | none => simp [hP] at hpsome
      | some x₀ =>
        have hpb := predBar_eq_some_bounds hP
        have hS : I.succ x₀ (I.M - 1) = some I.N := by
          rw [hM]; change succBar I.N I.M I.r I.S I.P x₀ 1 = some I.N
          rw [hr]; exact succBar_eq_some_iff_predBar_eq_some.mpr (hr ▸ hP)
        refine gridRel_iff.mpr ⟨.invalidHole x₀, ?_,
          isGridSolution_invalidHole_iff.mpr ⟨hpb.2.2.2.2.2.1, hpb.2.2.2.2.2.2, I.N, hS, by omega⟩⟩
        unfold phpBack; dsimp only
        rw [hcol, ← hk_def, hk0, hP, encodeGridSolution_invalidHole]; rfl
    · have hout := (hasOut_php_iff hr hu).mpr ⟨hklt, by rw [hcol]; exact hk0⟩
      have hb : I.b = true := hb_or.resolve_right (by rw [hout]; decide)
      have hin : hasIn phpWidth phpPred phpSucc I u = false :=
        Bool.eq_false_iff.mpr fun hi => by simp [hi, hout, hnez] at hpar
      have hPnone : I.pred x I.M = none := by
        rw [hM]
        cases hP : I.pred x 2 with
        | none => rfl
        | some _ =>
          have ht := (hasIn_php_iff hr hu).mpr ⟨hklt, by rw [hcol, ← hk_def, ← hx_def, hP]; rfl⟩
          rw [hin] at ht; cases ht
      have hxB : x ≤ I.B := by
        have hxk : x = k := by simp [hx_def, phpRow, hk0]
        omega
      refine gridRel_iff.mpr ⟨.emptyHole x, ?_,
        isGridSolution_emptyHole_iff.mpr ⟨hr, hb, hxb.1, hxB, hPnone⟩⟩
      unfold phpBack; dsimp only; rw [hcol, ← hk_def, ← hx_def, encodeGridSolution_emptyHole]
      simp [hk0]

/-- Grid `INJ-PHP` belongs to `PPADS`. -/
theorem InjPHP_mem_PPADS : InjPHP ∈ PPADS encInjPHP := by
  obtain ⟨hw, hS, hP, hback⟩ := computableInPolyTime_phpBase
  have hval := computableInPolyTime_gridSubtype_val (P := GridInstance.IsInjPHP)
  have hpair := (hval.comp (fst encInjPHP encBits)).prod (snd encInjPHP encBits)
  exact mem_PPADS.mpr ⟨InjPHP_mem_FNP, fun I => phpWidth I.1, fun p => phpPred (p.1.1, p.2),
    fun p => phpSucc (p.1.1, p.2), hw.comp hval, hP.comp hpair, hS.comp hpair,
    fun I _ hu => preservesWidth_phpPred I.1 _ hu, fun I _ hu => preservesWidth_phpSucc I.1 _ hu,
    SearchReducible.of_isTotalSearch
      (isTotalSearch_sinkOfLineRel fun I _ hu => preservesWidth_phpSucc I.1 _ hu)
      ComputableInPolyTime.id' (hback.comp hpair) fun I _ hu =>
        gridRel_phpBack_of_endOfLineRel I.2.2.1 I.2.2.2.2.1 I.2.2.2.2.2.1 I.2.2.2.2.2.2
          (endOfLineRel_of_sinkOfLineRel hu) (.inr hu.2.1)⟩

/-- Grid `BIJ-PHP` belongs to `PPAD`. -/
theorem BijPHP_mem_PPAD : BijPHP ∈ PPAD encBijPHP := by
  obtain ⟨hw, hS, hP, hback⟩ := computableInPolyTime_phpBase
  have hval := computableInPolyTime_gridSubtype_val (P := GridInstance.IsBijPHP)
  have hpair := (hval.comp (fst encBijPHP encBits)).prod (snd encBijPHP encBits)
  exact mem_PPAD.mpr ⟨BijPHP_mem_FNP, fun I => phpWidth I.1, fun p => phpPred (p.1.1, p.2),
    fun p => phpSucc (p.1.1, p.2), hw.comp hval, hP.comp hpair, hS.comp hpair,
    fun I _ hu => preservesWidth_phpPred I.1 _ hu, fun I _ hu => preservesWidth_phpSucc I.1 _ hu,
    SearchReducible.of_isTotalSearch
      (isTotalSearch_endOfLineRel fun I _ hu => preservesWidth_phpSucc I.1 _ hu)
      ComputableInPolyTime.id' (hback.comp hpair) fun I _ hu =>
        gridRel_phpBack_of_endOfLineRel I.2.2.1 I.2.2.2.2.1 I.2.2.2.2.2.1 I.2.2.2.2.2.2
          hu (.inl I.2.2.2.1)⟩

private def lineToRow (k : ℕ) (u : List Bool) : ℕ := phpRow (2 ^ k) (binaryValue u)
private def lineFromRow (k x : ℕ) : List Bool := binaryWord k (phpIdx (2 ^ k) x)

private theorem lineToRow_bounds {k : ℕ} {u : List Bool} (hu : u.length = k) :
    1 ≤ lineToRow k u ∧ lineToRow k u ≤ 2 ^ k := phpRow_bounds (hu ▸ binaryValue_lt_two_pow u)

private theorem length_lineFromRow {k x : ℕ} (hx1 : 1 ≤ x) (hxN : x ≤ 2 ^ k) :
    (lineFromRow k x).length = k := length_binaryWord (phpIdx_lt hx1 hxN)

private theorem lineFromRow_lineToRow {k : ℕ} {u : List Bool} (hu : u.length = k) :
    lineFromRow k (lineToRow k u) = u := by
  unfold lineFromRow lineToRow
  rw [phpIdx_phpRow (hu ▸ binaryValue_lt_two_pow u), binaryWord_binaryValue_of_length_eq hu]

private theorem lineToRow_lineFromRow {k x : ℕ} (hx1 : 1 ≤ x) :
    lineToRow k (lineFromRow k x) = x := by
  unfold lineToRow lineFromRow; rw [binaryValue_binaryWord, phpRow_phpIdx hx1]

private theorem lineFromRow_eq_zeroVertex_iff {k x : ℕ} (hx1 : 1 ≤ x) (hxN : x ≤ 2 ^ k) :
    lineFromRow k x = zeroVertex k ↔ x = 2 ^ k := by
  rw [← binaryValue_eq_zero_iff (length_lineFromRow hx1 hxN)]
  unfold lineFromRow phpIdx; rw [binaryValue_binaryWord]
  split_ifs with h
  · simp only [decide_eq_true_eq] at h; simp [h]
  · simp only [decide_eq_true_eq] at h; omega

private def lineToGridSucc {α : Type} (n : α → ℕ) (P S : α × List Bool → List Bool)
    (p : α × ℕ × ℕ) : Option ℕ :=
  let a := p.1; let x := p.2.1; let y := p.2.2
  if decide (1 ≤ x) && decide (x ≤ 2 ^ n a) && decide (y = 1) then
    let u := lineFromRow (n a) x
    if hasOut n P S a u then some (lineToRow (n a) (S (a, u)))
    else if decide (x < 2 ^ n a) then if hasIn n P S a u then none else some x
    else none
  else none

private def lineToGridPred {α : Type} (n : α → ℕ) (P S : α × List Bool → List Bool)
    (p : α × ℕ × ℕ) : Option ℕ :=
  let a := p.1; let x := p.2.1; let y := p.2.2
  if decide (1 ≤ x) && decide (x ≤ 2 ^ n a) && decide (y = 2) then
    let v := lineFromRow (n a) x
    if hasIn n P S a v then some (lineToRow (n a) (P (a, v)))
    else if decide (x < 2 ^ n a) then if hasOut n P S a v then none else some x
    else none
  else none

private theorem lineToGridSucc_dom {α : Type} {n : α → ℕ} {P S : α × List Bool → List Bool}
    (hS_len : PreservesWidth n S) (a : α) (x y v : ℕ)
    (h : lineToGridSucc n P S (a, x, y) = some v) :
    1 ≤ x ∧ x ≤ 2 ^ n a ∧ 1 ≤ y ∧ y + 1 ≤ 2 ∧ 1 ≤ v ∧ v ≤ 2 ^ n a := by
  unfold lineToGridSucc at h; dsimp only at h
  split_ifs at h with hdom hout hlt hin
  · cases h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hdom
    have hb := lineToRow_bounds (hS_len a _ (length_lineFromRow hdom.1.1 hdom.1.2))
    exact ⟨hdom.1.1, hdom.1.2, by omega, by omega, hb.1, hb.2⟩
  · cases h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hdom
    exact ⟨hdom.1.1, hdom.1.2, by omega, by omega, hdom.1.1, hdom.1.2⟩

private theorem lineToGridPred_dom {α : Type} {n : α → ℕ} {P S : α × List Bool → List Bool}
    (hP_len : PreservesWidth n P) (a : α) (x y v : ℕ)
    (h : lineToGridPred n P S (a, x, y) = some v) :
    1 ≤ x ∧ x ≤ 2 ^ n a ∧ 2 ≤ y ∧ y ≤ 2 ∧ 1 ≤ v ∧ v ≤ 2 ^ n a := by
  unfold lineToGridPred at h; dsimp only at h
  split_ifs at h with hdom hin hlt hout
  · cases h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hdom
    have hb := lineToRow_bounds (hP_len a _ (length_lineFromRow hdom.1.1 hdom.1.2))
    exact ⟨hdom.1.1, hdom.1.2, by omega, by omega, hb.1, hb.2⟩
  · cases h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hdom
    exact ⟨hdom.1.1, hdom.1.2, by omega, by omega, hdom.1.1, hdom.1.2⟩

private theorem lineToGridSucc_iff_lineToGridPred {α : Type} {n : α → ℕ}
    {P S : α × List Bool → List Bool} (hP_len : PreservesWidth n P) (hS_len : PreservesWidth n S)
    (a : α) (x x' y : ℕ) :
    lineToGridSucc n P S (a, x, y) = some x' ↔ lineToGridPred n P S (a, x', y + 1) = some x := by
  constructor
  · intro hS
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := lineToGridSucc_dom hS_len a x y x' hS
    have hy1 : y = 1 := by omega
    subst hy1; unfold lineToGridSucc at hS; dsimp only at hS
    split_ifs at hS with _ hout hlt hin
    · cases hS
      have hfrom := lineFromRow_lineToRow (hS_len a _ (length_lineFromRow h1 h2))
      unfold lineToGridPred; dsimp only
      simp only [h5, h6, decide_true, Bool.and_self, ↓reduceIte, hfrom, hasIn_of_hasOut hout,
        (of_decide_eq_true hout).1, lineToRow_lineFromRow h1]
    · cases hS; simp only [decide_eq_true_eq] at hlt
      unfold lineToGridPred; dsimp only
      simp only [h1, h2, decide_true, Bool.and_self, ↓reduceIte, Bool.eq_false_iff.mpr hin,
        Bool.false_eq_true, hlt, Bool.eq_false_iff.mpr hout]
  · intro hP
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := lineToGridPred_dom hP_len a x' (y + 1) x hP
    have hy1 : y = 1 := by omega
    subst hy1; unfold lineToGridPred at hP; dsimp only at hP
    split_ifs at hP with _ hin hlt hout
    · cases hP
      have hfrom := lineFromRow_lineToRow (hP_len a _ (length_lineFromRow h1 h2))
      unfold lineToGridSucc; dsimp only
      simp only [h5, h6, decide_true, Bool.and_self, ↓reduceIte, hfrom, hasOut_of_hasIn hin,
        (of_decide_eq_true hin).1, lineToRow_lineFromRow h1]
    · cases hP; simp only [decide_eq_true_eq] at hlt
      unfold lineToGridSucc; dsimp only
      simp only [h1, h2, decide_true, Bool.and_self, ↓reduceIte, Bool.eq_false_iff.mpr hout,
        Bool.false_eq_true, hlt, Bool.eq_false_iff.mpr hin]

private theorem computableInPolyTime_lineToGrid {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {P S : α × List Bool → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hP : ComputableInPolyTime P (encPair enc encBits) encBits)
    (hS : ComputableInPolyTime S (encPair enc encBits) encBits) :
    ComputableInPolyTime (lineToGridSucc n P S)
      (encPair enc (encPair encNat encNat)) (encOption encNat) ∧
    ComputableInPolyTime (lineToGridPred n P S)
      (encPair enc (encPair encNat encNat)) (encOption encNat) := by
  have ha := fst enc (encPair encNat encNat)
  have _hx := (fst encNat encNat).comp (snd enc (encPair encNat encNat))
  have _hy := (snd encNat encNat).comp (snd enc (encPair encNat encNat))
  have hna := hn.comp ha
  have hu : ComputableInPolyTime (fun p : α × ℕ × ℕ => lineFromRow (n p.1) p.2.1)
      (encPair enc (encPair encNat encNat)) encBits :=
    binaryWord_polyTime hna (by unfold phpIdx; polytime)
  have hpair := ha.prod hu; have _hSu := hS.comp hpair; have _hPu := hP.comp hpair
  have htoS : ComputableInPolyTime
      (fun p : α × ℕ × ℕ => lineToRow (n p.1) (S (p.1, lineFromRow (n p.1) p.2.1)))
      (encPair enc (encPair encNat encNat)) encNat := by unfold lineToRow phpRow; polytime
  have htoP : ComputableInPolyTime
      (fun p : α × ℕ × ℕ => lineToRow (n p.1) (P (p.1, lineFromRow (n p.1) p.2.1)))
      (encPair enc (encPair encNat encNat)) encNat := by unfold lineToRow phpRow; polytime
  have _hout := (computableInPolyTime_hasOut hn hP hS).comp hpair
  have _hin := (computableInPolyTime_hasIn hn hP hS).comp hpair
  exact ⟨by unfold lineToGridSucc; polytime, by unfold lineToGridPred; polytime⟩

private theorem lineGrid_of_sol {α : Type} {n : α → ℕ} {P S : α × List Bool → List Bool}
    (hS_len : PreservesWidth n S) {a : α} {b : Bool} {cS cP : CircuitCode}
    (hsuccEq : ∀ x y, succBar (2 ^ n a) 2 true cS cP x y = lineToGridSucc n P S (a, x, y))
    (hpredEq : ∀ x y, predBar (2 ^ n a) 2 true cS cP x y = lineToGridPred n P S (a, x, y))
    {s : GridSolution}
    (hs : IsGridSolution ⟨2 ^ n a, 2, 2 ^ n a, 2 ^ n a - 1, true, b, cS, cP⟩ s) :
    match s with
    | .missingPigeon x => sinkOfLineRel n P S a (lineFromRow (n a) x)
    | .emptyHole x => b = true ∧ endOfLineRel n P S a (lineFromRow (n a) x)
    | _ => False := by
  cases s with
  | missingPigeon x =>
    obtain ⟨hx1, hxA, hS1⟩ := isGridSolution_missingPigeon_iff.mp hs
    change x ≤ 2 ^ n a at hxA; change succBar (2 ^ n a) 2 true cS cP x 1 = none at hS1
    rw [hsuccEq] at hS1
    have hout : hasOut n P S a (lineFromRow (n a) x) = false :=
      Bool.eq_false_iff.mpr fun ho => by unfold lineToGridSucc at hS1; simp [hx1, hxA, ho] at hS1
    refine ⟨length_lineFromRow hx1 hxA, hout, ?_⟩
    by_cases hlt : x < 2 ^ n a
    · right; cases hi : hasIn n P S a (lineFromRow (n a) x)
      · unfold lineToGridSucc at hS1; simp [hx1, hxA, hout, hlt, hi] at hS1
      · rfl
    · exact .inl ((lineFromRow_eq_zeroVertex_iff hx1 hxA).mpr (by omega))
  | invalidHole x =>
    obtain ⟨hx1, hxN, x', hS1, hgt⟩ := isGridSolution_invalidHole_iff.mp hs
    change x ≤ 2 ^ n a at hxN; change 2 ^ n a - 1 < x' at hgt
    change succBar (2 ^ n a) 2 true cS cP x 1 = some x' at hS1; rw [hsuccEq] at hS1
    have hxb := lineToGridSucc_dom hS_len a x 1 x' hS1
    have hx'eq : x' = 2 ^ n a := by omega
    subst hx'eq; unfold lineToGridSucc at hS1; dsimp only at hS1
    split_ifs at hS1 with _ hout hlt _
    · have hEq := Option.some.inj hS1
      have hv_len := hS_len a _ (length_lineFromRow hx1 hxN)
      have hz : S (a, lineFromRow (n a) x) = zeroVertex (n a) := by
        rw [← lineFromRow_lineToRow hv_len, hEq]
        exact (lineFromRow_eq_zeroVertex_iff Nat.one_le_two_pow le_rfl).mpr rfl
      exact (of_decide_eq_true hout).2.2 hz
    · have hEq := Option.some.inj hS1; simp only [decide_eq_true_eq] at hlt; omega
  | interception _ y =>
    obtain ⟨_, _, _, hyM, _⟩ := isGridSolution_interception_iff.mp hs; dsimp only at hyM; omega
  | genesis x y =>
    obtain ⟨_, _, _, hxN, _, hyM, hnot, _⟩ := isGridSolution_genesis_iff.mp hs
    dsimp only at hxN hyM hnot; exact hnot ⟨hxN, by omega⟩
  | emptyHole x =>
    obtain ⟨_, hb, hx1, hxB, hP2⟩ := isGridSolution_emptyHole_iff.mp hs
    change x ≤ 2 ^ n a - 1 at hxB; have hpow : 1 ≤ 2 ^ n a := Nat.one_le_two_pow
    have hxlt : x < 2 ^ n a := by omega
    change predBar (2 ^ n a) 2 true cS cP x 2 = none at hP2; rw [hpredEq] at hP2
    have hin : hasIn n P S a (lineFromRow (n a) x) = false :=
      Bool.eq_false_iff.mpr fun hi => by unfold lineToGridPred at hP2; simp [hx1, hxlt.le,
        hi] at hP2
    have hout : hasOut n P S a (lineFromRow (n a) x) = true := by
      cases ho : hasOut n P S a (lineFromRow (n a) x)
      · unfold lineToGridPred at hP2; simp [hx1, hxlt.le, hin, hxlt, ho] at hP2
      · rfl
    have hnez : lineFromRow (n a) x ≠ zeroVertex (n a) := by
      rw [ne_eq, lineFromRow_eq_zeroVertex_iff hx1 hxlt.le]; omega
    exact ⟨hb, length_lineFromRow hx1 hxlt.le, by simp [hin, hout, hnez]⟩

private theorem exists_lineGrid_codes {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {P S : α × List Bool → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hP : ComputableInPolyTime P (encPair enc encBits) encBits)
    (hS : ComputableInPolyTime S (encPair enc encBits) encBits)
    (hP_len : PreservesWidth n P) (hS_len : PreservesWidth n S) :
    ∃ cS cP : α → CircuitCode,
      ComputableInPolyTime cS enc encCode ∧ ComputableInPolyTime cP enc encCode ∧
      (∀ a x y, succBar (2 ^ n a) 2 true (cS a) (cP a) x y = lineToGridSucc n P S (a, x, y)) ∧
      (∀ a x y, predBar (2 ^ n a) 2 true (cS a) (cP a) x y = lineToGridPred n P S (a, x, y)) := by
  have hNg : ComputableInPolyTime (fun a => 2 ^ n a) enc encNat := binary_two_pow.comp hn
  obtain ⟨hFS, hFP⟩ := computableInPolyTime_lineToGrid hn hP hS
  obtain ⟨cS, hcS, hsemS⟩ := exists_gridCircuitCode hNg (const 2) hFS fun a x y v h =>
    ⟨(lineToGridSucc_dom hS_len a x y v h).2.2.2.2.1,
      (lineToGridSucc_dom hS_len a x y v h).2.2.2.2.2⟩
  obtain ⟨cP, hcP, hsemP⟩ := exists_gridCircuitCode hNg (const 2) hFP fun a x y v h =>
    ⟨(lineToGridPred_dom hP_len a x y v h).2.2.2.2.1,
      (lineToGridPred_dom hP_len a x y v h).2.2.2.2.2⟩
  have hcons := fun a => succBar_predBar_of_consistent (hsemS a) (hsemP a)
    (lineToGridSucc_dom hS_len a) (lineToGridPred_dom hP_len a)
    (lineToGridSucc_iff_lineToGridPred hP_len hS_len a)
  exact ⟨cS, cP, hcS, hcP, fun a => (hcons a).1, fun a => (hcons a).2⟩

/-- **Lemma 5 (`PPADS`)**: Grid `INJ-PHP` is `PPADS`-complete. -/
theorem InjPHP_searchComplete : SearchComplete @PPADS encInjPHP InjPHP := by
  refine ⟨InjPHP_mem_PPADS, fun α enc R hR => ?_⟩
  obtain ⟨-, n, P, S, hn, hP, hS, hP_len, hS_len, hred⟩ := mem_PPADS.mp hR
  obtain ⟨cS, cP, hcS, hcP, hsuccEq, hpredEq⟩ := exists_lineGrid_codes hn hP hS hP_len hS_len
  have hNg : ComputableInPolyTime (fun a => 2 ^ n a) enc encNat := binary_two_pow.comp hn
  have hBg : ComputableInPolyTime (fun a => 2 ^ n a - 1) enc encNat := binary_sub' hNg (const 1)
  let mkInst (a : α) : GridInstance := ⟨2 ^ n a, 2, 2 ^ n a, 2 ^ n a - 1, true, false, cS a, cP a⟩
  have hvalid : ∀ a, (mkInst a).IsInjPHP := fun a =>
    ⟨⟨by dsimp [mkInst]; have := @Nat.one_le_two_pow (n a); omega, le_rfl, le_rfl,
      fun h => by cases h⟩, rfl, rfl, rfl, rfl,
      by dsimp [mkInst]; have := @Nat.one_le_two_pow (n a); omega⟩
  have hf := computableInPolyTime_gridSubtype_mk
    (encGridInstance_mk_polyTime hNg (const 2) hNg hBg (const true) (const false) hcS hcP) hvalid
  let g (p : α × List Bool) : List Bool := lineFromRow (n p.1) (decodeSolX1 (2 ^ n p.1) p.2)
  have hg : ComputableInPolyTime g (encPair enc encBits) encBits := by
    have ha := fst enc encBits; have hw := snd enc encBits
    have hx := computableInPolyTime_decodeSolX1 (hNg.comp ha) hw
    exact binaryWord_polyTime (hn.comp ha) (by unfold phpIdx; polytime)
  refine hred.trans (SearchReducible.of_isTotalSearch isTotalSearch_InjPHP hf hg fun a w hw => ?_)
  rcases gridRel_iff.mp hw with ⟨s, rfl, hs⟩
  have hres := lineGrid_of_sol hS_len (hsuccEq a) (hpredEq a) hs
  cases s with
  | missingPigeon x =>
    have hb := isGridSolution_bounds (hvalid a).1 hs
    have hrt := decodeSolBits_roundtrip (N := 2 ^ n a) (M := 2)
      (b₀ := false) (b₁ := false) (b₂ := false) (x₁ := x) (x₂ := 0) (y := 0)
      hb (Nat.zero_le _) (Nat.zero_le _)
    dsimp only [g, mkInst]; rw [encodeGridSolution_missingPigeon, hrt.2.1]; exact hres
  | emptyHole _ => exact (Bool.false_ne_true hres.1).elim
  | invalidHole _ => exact hres.elim
  | interception _ _ => exact hres.elim
  | genesis _ _ => exact hres.elim

/-- **Lemma 5 (`PPAD`)**: Grid `BIJ-PHP` is `PPAD`-complete. -/
theorem BijPHP_searchComplete : SearchComplete @PPAD encBijPHP BijPHP := by
  refine ⟨BijPHP_mem_PPAD, fun α enc R hR => ?_⟩
  obtain ⟨-, n, P, S, hn, hP, hS, hP_len, hS_len, hred⟩ := mem_PPAD.mp hR
  obtain ⟨cS, cP, hcS, hcP, hsuccEq, hpredEq⟩ := exists_lineGrid_codes hn hP hS hP_len hS_len
  have hNg : ComputableInPolyTime (fun a => 2 ^ n a) enc encNat := binary_two_pow.comp hn
  have hBg : ComputableInPolyTime (fun a => 2 ^ n a - 1) enc encNat := binary_sub' hNg (const 1)
  let mkInst (a : α) : GridInstance := ⟨2 ^ n a, 2, 2 ^ n a, 2 ^ n a - 1, true, true, cS a, cP a⟩
  have hvalid : ∀ a, (mkInst a).IsBijPHP := fun a =>
    ⟨⟨by dsimp [mkInst]; have := @Nat.one_le_two_pow (n a); omega, le_rfl, le_rfl,
      fun h => by cases h⟩, rfl, rfl, rfl, rfl,
      by dsimp [mkInst]; have := @Nat.one_le_two_pow (n a); omega⟩
  have hf := computableInPolyTime_gridSubtype_mk
    (encGridInstance_mk_polyTime hNg (const 2) hNg hBg (const true) (const true) hcS hcP) hvalid
  let g (p : α × List Bool) : List Bool := lineFromRow (n p.1) (decodeSolX1 (2 ^ n p.1) p.2)
  have hg : ComputableInPolyTime g (encPair enc encBits) encBits := by
    have ha := fst enc encBits; have hw := snd enc encBits
    have hx := computableInPolyTime_decodeSolX1 (hNg.comp ha) hw
    exact binaryWord_polyTime (hn.comp ha) (by unfold phpIdx; polytime)
  refine hred.trans (SearchReducible.of_isTotalSearch isTotalSearch_BijPHP hf hg fun a w hw => ?_)
  rcases gridRel_iff.mp hw with ⟨s, rfl, hs⟩
  have hres := lineGrid_of_sol hS_len (hsuccEq a) (hpredEq a) hs
  cases s with
  | missingPigeon x =>
    have hb := isGridSolution_bounds (hvalid a).1 hs
    have hrt := decodeSolBits_roundtrip (N := 2 ^ n a) (M := 2)
      (b₀ := false) (b₁ := false) (b₂ := false) (x₁ := x) (x₂ := 0) (y := 0)
      hb (Nat.zero_le _) (Nat.zero_le _)
    dsimp only [g, mkInst]; rw [encodeGridSolution_missingPigeon, hrt.2.1]
    exact endOfLineRel_of_sinkOfLineRel hres
  | emptyHole x =>
    have hb := isGridSolution_bounds (hvalid a).1 hs
    have hrt := decodeSolBits_roundtrip (N := 2 ^ n a) (M := 2)
      (b₀ := true) (b₁ := false) (b₂ := false) (x₁ := x) (x₂ := 0) (y := 0)
      hb (Nat.zero_le _) (Nat.zero_le _)
    dsimp only [g, mkInst]; rw [encodeGridSolution_emptyHole, hrt.2.1]; exact hres.2
  | invalidHole _ => exact hres.elim
  | interception _ _ => exact hres.elim
  | genesis _ _ => exact hres.elim

end Papers.lipics_ccc_2022_33
