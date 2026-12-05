module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans L. Bodlaender, Carla Groenland, Michał
   Pilipczuk, "Parameterized Complexity of Binary CSP: Vertex Cover, Treedepth, and Related
   Parameters", arXiv:2208.12543, https://arxiv.org/abs/2208.12543. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12543.XSLPLogicEval
public import Papers.arxiv_2208_12543.XSLPLogicHardPL
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logic Characterization of `XSLP` (`arXiv:2208.12543`, Theorem `thm:logic-characterization`)

Completes Section 4.2 of `arXiv:2208.12543`:

* Streams the `domains` and `constraints` lists of `forestFOMCToBinCSPTD` via
  `emitRange_inTimeAndSpace` and `its_logSpace1`, establishing `forestFOMCToBinCSPTD_pl` and
  `forestFOMC_mem_XSLP`.
* Combines `(1) ⇒ (2)` (`binCSPTD_plReducible_forestFOMC`) and `(2) ⇒ (1)` (`forestFOMC_mem_XSLP`)
  into the headline theorem `thm_logic_characterization`.
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Logarithmic output-length helpers for `its_frame` -/

private theorem log2_mono_l {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · exact Nat.le_of_lt_succ ((Nat.log2_lt ha.ne').2 (lt_of_le_of_lt h Nat.lt_log2_self))

private theorem log2_pow_le_l (x d : ℕ) : Nat.log2 (x ^ d) ≤ d * (Nat.log2 x + 2) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ]
    have h1 := log2_mul_le_l (x ^ d) x
    have : (d + 1) * (Nat.log2 x + 2) = d * (Nat.log2 x + 2) + Nat.log2 x + 2 := by ring
    omega

private theorem log2_two_pow_le_l (k : ℕ) : Nat.log2 (2 ^ k) ≤ k := by
  rw [Nat.log2_two_pow]

private theorem encList_len_le_mul {β : Type} {enc : β ↪ List Bool} (l : List β) (M : ℕ)
    (h : ∀ x ∈ l, (enc x).length ≤ M) :
    (encList enc l).length ≤ l.length * (2 * M + 1) := by
  induction l with
  | nil => simp [encList_nil]
  | cons a as ih =>
    rw [encList_cons, List.length_append, length_frame, List.length_cons, Nat.add_mul, Nat.one_mul]
    have ha := h a List.mem_cons_self
    have has := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    omega

private theorem flatMap_length_le_of_le_one {α β : Type} (l : List α) (f : α → List β)
    (h : ∀ x ∈ l, (f x).length ≤ 1) : (l.flatMap f).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have ha := h a List.mem_cons_self
    have has := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    omega

private theorem log2_const_mul_add_le (c x k : ℕ) :
    Nat.log2 (c * x + k) ≤ Nat.log2 c + Nat.log2 x + k + 3 := by
  have h1 := log2_add_le_l (c * x) k
  have h2 := log2_mul_le_l c x
  have h3 := Nat.log2_le_self k
  omega

/-! ### Index-based streaming reduction and equivalence with `forestFOMCToBinCSPTD` -/

private def fomcDomainsAlg (I : ForestFOMCInstance) : List (ℕ × ℕ) :=
  let A := I.struct
  let U := A.univ
  let n := U.length
  let k := I.sentence.blocks
  let toks := I.sentence.matrix.toTokens
  let pow2m := 2 ^ toks.length
  let uids := fomcUniqueVIdx I
  (List.range (uids.length * n * pow2m)).flatMap fun idx =>
    let uIdx := idx / (n * pow2m)
    let rem := idx % (n * pow2m)
    let yIdx := rem / pow2m
    let mask := rem % pow2m
    let ui := uids.getD uIdx 0
    if domMaskOkIdx A toks k (depthInStructIdx A ui) ui yIdx mask then
      [(U.getD ui 0, yIdx * pow2m + mask)]
    else []

private def fomcConstraintsAlg (I : ForestFOMCInstance) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  let A := I.struct
  let U := A.univ
  let n := U.length
  let k := I.sentence.blocks
  let toks := I.sentence.matrix.toTokens
  let pow2m := 2 ^ toks.length
  let uids := fomcUniqueVIdx I
  (List.range (uids.length * k * n * pow2m * n * pow2m)).flatMap fun idx =>
    let mask2 := idx % pow2m
    let r1 := idx / pow2m
    let y2Idx := r1 % n
    let r2 := r1 / n
    let mask1 := r2 % pow2m
    let r3 := r2 / pow2m
    let y1Idx := r3 % n
    let r4 := r3 / n
    let step := r4 % k
    let uIdx := r4 / k
    let u2i := uids.getD uIdx 0
    let d2 := depthInStructIdx A u2i
    if step < d2 then
      let u1i := (parentStructIdx A)^[min (step + 1) n] (min u2i n)
      let d1 := d2 - (step + 1)
      if domMaskOkIdx A toks k d1 u1i y1Idx mask1 &&
         domMaskOkIdx A toks k d2 u2i y2Idx mask2 &&
         pairMaskOkIdx A toks d1 u1i y1Idx mask1 d2 u2i y2Idx mask2 then
        [((U.getD u1i 0, U.getD u2i 0), (y1Idx * pow2m + mask1, y2Idx * pow2m + mask2))]
      else []
    else []

private def fomcMainAlg (I : ForestFOMCInstance) : BinCSPTDInstance :=
  let A := I.struct
  let U := A.univ
  let uids := fomcUniqueVIdx I
  let uniqueV := uids.map fun i => U.getD i 0
  let parents := uids.map fun i => (U.getD i 0, U.getD (parentStructIdx A i) 0)
  let edges := uids.flatMap fun i =>
    (List.range (depthInStructIdx A i)).map fun step =>
      (U.getD ((parentStructIdx A)^[min (step + 1) U.length] (min i U.length)) 0, U.getD i 0)
  ⟨⟨⟨uniqueV, edges⟩, fomcDomainsAlg I, fomcConstraintsAlg I⟩, ⟨parents, I.sentence.blocks⟩⟩

private def forestFOMCToBinCSPTDAlg (sig : RelSig) (I : ForestFOMCInstance) : BinCSPTDInstance :=
  if !checkForestShaped sig I.struct || !checkGuidedValid sig I.sentence then noBinCSPTD
  else if I.sentence.blocks == 0 then
    if evalClosedSentence I.struct I.sentence.matrix.toTokens then yesBinCSPTD else noBinCSPTD
  else if I.struct.univ.isEmpty then yesBinCSPTD
  else fomcMainAlg I

private theorem forestFOMCToBinCSPTDAlg_eq {sig : RelSig} (hsig : IsForestBinarySig sig)
    (I : ForestFOMCInstance) :
    forestFOMCToBinCSPTDAlg sig I = forestFOMCToBinCSPTD sig I := by
  unfold forestFOMCToBinCSPTDAlg; simp only [forestFOMCToBinCSPTD_eq]
  by_cases hbad : (!checkForestShaped sig I.struct || !checkGuidedValid sig I.sentence) = true
  · simp only [hbad, ↓reduceIte]
  · have hbadf : (!checkForestShaped sig I.struct || !checkGuidedValid sig I.sentence) = false :=
      Bool.eq_false_iff.2 hbad
    simp only [hbadf, Bool.false_eq_true, ↓reduceIte]
    have hgv : checkGuidedValid sig I.sentence = true := by
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hbadf; exact hbadf.2
    by_cases hk0 : (I.sentence.blocks == 0) = true
    · simp only [hk0, ↓reduceIte]
    · have hk0f : (I.sentence.blocks == 0) = false := Bool.eq_false_iff.2 hk0
      simp only [hk0f, Bool.false_eq_true, ↓reduceIte]
      have hk_pos : 0 < I.sentence.blocks := by
        have hne : I.sentence.blocks ≠ 0 := beq_eq_false_iff_ne.1 hk0f; omega
      by_cases hU0 : I.struct.univ.isEmpty = true
      · simp only [hU0, ↓reduceIte]
      · have hU0f : I.struct.univ.isEmpty = false := Bool.eq_false_iff.2 hU0
        simp only [hU0f, Bool.false_eq_true, ↓reduceIte]
        have hn_pos : 0 < I.struct.univ.length :=
          List.length_pos_of_ne_nil (List.isEmpty_eq_false_iff.1 hU0f)
        have hpow_pos : 0 < 2 ^ I.sentence.matrix.toTokens.length := Nat.two_pow_pos _
        have har := valid_toks_arity_le_two hsig hgv
        have hU_eq := fomcUniqueVIdx_map_eq I
        have huid_lt : ∀ i ∈ fomcUniqueVIdx I, i < I.struct.univ.length := fun i hi => by
          simp only [fomcUniqueVIdx_eq] at hi
          exact List.mem_range.1 (List.mem_filter.1 hi).1
        have hget_uid : ∀ uIdx, uIdx < (fomcUniqueVIdx I).length →
            (fomcUniqueVIdx I).getD uIdx 0 < I.struct.univ.length ∧
            ((fomcUniqueVIdx I).map fun i => I.struct.univ.getD i 0).getD uIdx 0 =
              I.struct.univ.getD ((fomcUniqueVIdx I).getD uIdx 0) 0 := by
          intro uIdx hu
          have hmem : (fomcUniqueVIdx I).getD uIdx 0 ∈ fomcUniqueVIdx I := by
            rw [List.getD_eq_getElem _ _ hu]; exact List.getElem_mem hu
          refine ⟨huid_lt _ hmem, ?_⟩
          rw [List.getD_eq_getElem _ _ (by simpa using hu), List.getElem_map,
            List.getD_eq_getElem _ _ hu]
        have hpar_eq :
            ((fomcUniqueVIdx I).map fun i =>
              (I.struct.univ.getD i 0, I.struct.univ.getD (parentStructIdx I.struct i) 0)) =
            ((fomcUniqueVIdx I).map fun i => I.struct.univ.getD i 0).map
              fun u => (u, parentInStruct I.struct u) := by
          rw [List.map_map]
          refine List.map_congr_left fun i hi => ?_
          have h1 := (iterParentStructIdx_valid I.struct (huid_lt i hi) 1).2
          simp only [Function.iterate_one] at h1
          dsimp only [Function.comp_apply]
          rw [h1]
        have hedge_eq :
            ((fomcUniqueVIdx I).flatMap fun i =>
              (List.range (depthInStructIdx I.struct i)).map fun step =>
                (I.struct.univ.getD
                  ((parentStructIdx I.struct)^[min (step + 1) I.struct.univ.length]
                    (min i I.struct.univ.length)) 0,
                  I.struct.univ.getD i 0)) =
            ((fomcUniqueVIdx I).map fun i => I.struct.univ.getD i 0).flatMap fun u =>
              (List.range (depthInStruct I.struct u)).map fun step =>
                ((parentInStruct I.struct)^[step + 1] u, u) := by
          rw [List.flatMap_map]
          refine List.flatMap_congr fun i hi => ?_
          have hilt := huid_lt i hi
          rw [depthInStructIdx_eq I.struct hilt]
          refine List.map_congr_left fun step hstep => ?_
          rw [List.mem_range] at hstep
          have hdle : depthInStruct I.struct (I.struct.univ.getD i 0) ≤ I.struct.univ.length := by
            simp only [depthInStruct_eq]
            cases hf : (List.range I.struct.univ.length).find? _ with
            | none => exact le_rfl
            | some d => exact Nat.le_of_lt (List.mem_range.1 (List.mem_of_find?_eq_some hf))
          rw [Nat.min_eq_left (by omega), Nat.min_eq_left (Nat.le_of_lt hilt),
            (iterParentStructIdx_valid I.struct hilt (step + 1)).2]
        have hdom_eq : fomcDomainsAlg I =
            (List.range (((fomcUniqueVIdx I).map fun i => I.struct.univ.getD i 0).length *
              I.struct.univ.length * 2 ^ I.sentence.matrix.toTokens.length)).flatMap fun idx =>
              let n := I.struct.univ.length
              let pow2m := 2 ^ I.sentence.matrix.toTokens.length
              let uIdx := idx / (n * pow2m)
              let rem := idx % (n * pow2m)
              let yIdx := rem / pow2m
              let mask := rem % pow2m
              let u := ((fomcUniqueVIdx I).map fun i => I.struct.univ.getD i 0).getD uIdx 0
              let y := I.struct.univ.getD yIdx 0
              if domMaskOk I.struct I.sentence.matrix.toTokens I.sentence.blocks
                  (depthInStruct I.struct u) u y mask then
                [(u, yIdx * pow2m + mask)]
              else [] := by
          unfold fomcDomainsAlg
          simp only [List.length_map]
          refine List.flatMap_congr fun idx hidx => ?_
          rw [List.mem_range] at hidx
          have hmul_pos : 0 < I.struct.univ.length * 2 ^ I.sentence.matrix.toTokens.length :=
            Nat.mul_pos hn_pos hpow_pos
          have huIdx_lt : idx / (I.struct.univ.length * 2 ^ I.sentence.matrix.toTokens.length) <
              (fomcUniqueVIdx I).length := by
            rw [Nat.div_lt_iff_lt_mul hmul_pos]
            simpa [Nat.mul_assoc] using hidx
          obtain ⟨hui_lt, hu_eq⟩ := hget_uid _ huIdx_lt
          rw [hu_eq, depthInStructIdx_eq I.struct hui_lt, domMaskOkIdx_eq I.struct har]
        have hcon_eq : fomcConstraintsAlg I =
            (List.range (((fomcUniqueVIdx I).map fun i => I.struct.univ.getD i 0).length *
              I.sentence.blocks * I.struct.univ.length * 2 ^ I.sentence.matrix.toTokens.length *
              I.struct.univ.length * 2 ^ I.sentence.matrix.toTokens.length)).flatMap fun idx =>
              let n := I.struct.univ.length
              let k := I.sentence.blocks
              let pow2m := 2 ^ I.sentence.matrix.toTokens.length
              let mask2 := idx % pow2m
              let r1 := idx / pow2m
              let y2Idx := r1 % n
              let r2 := r1 / n
              let mask1 := r2 % pow2m
              let r3 := r2 / pow2m
              let y1Idx := r3 % n
              let r4 := r3 / n
              let step := r4 % k
              let uIdx := r4 / k
              let u2 := ((fomcUniqueVIdx I).map fun i => I.struct.univ.getD i 0).getD uIdx 0
              let d2 := depthInStruct I.struct u2
              if step < d2 then
                let u1 := (parentInStruct I.struct)^[step + 1] u2
                let d1 := d2 - (step + 1)
                let y1 := I.struct.univ.getD y1Idx 0
                let y2 := I.struct.univ.getD y2Idx 0
                if domMaskOk I.struct I.sentence.matrix.toTokens k d1 u1 y1 mask1 &&
                   domMaskOk I.struct I.sentence.matrix.toTokens k d2 u2 y2 mask2 &&
                   pairMaskOk I.struct I.sentence.matrix.toTokens d1 u1 y1 mask1 d2 u2 y2 mask2 then
                  [((u1, u2), (y1Idx * pow2m + mask1, y2Idx * pow2m + mask2))]
                else []
              else [] := by
          unfold fomcConstraintsAlg
          simp only [List.length_map]
          refine List.flatMap_congr fun idx hidx => ?_
          rw [List.mem_range] at hidx
          set n := I.struct.univ.length
          set k := I.sentence.blocks
          set pow2m := 2 ^ I.sentence.matrix.toTokens.length
          have hdiv_all :
              idx / pow2m / n / pow2m / n / k = idx / (k * n * pow2m * n * pow2m) := by
            simp only [Nat.div_div_eq_div_mul]; congr 1; ring
          have huIdx_lt : idx / pow2m / n / pow2m / n / k < (fomcUniqueVIdx I).length := by
            rw [hdiv_all, Nat.div_lt_iff_lt_mul (by positivity)]
            have : (fomcUniqueVIdx I).length * (k * n * pow2m * n * pow2m) =
                (fomcUniqueVIdx I).length * k * n * pow2m * n * pow2m := by ring
            omega
          obtain ⟨hu2_lt, hu2_eq⟩ := hget_uid _ huIdx_lt
          rw [hu2_eq, depthInStructIdx_eq I.struct hu2_lt]
          by_cases hst : idx / pow2m / n / pow2m / n % k <
              depthInStruct I.struct (I.struct.univ.getD
                ((fomcUniqueVIdx I).getD (idx / pow2m / n / pow2m / n / k) 0) 0)
          · simp only [hst, ↓reduceIte]
            have hdle : depthInStruct I.struct (I.struct.univ.getD
                ((fomcUniqueVIdx I).getD (idx / pow2m / n / pow2m / n / k) 0) 0) ≤ n := by
              simp only [depthInStruct_eq]
              cases hf : (List.range n).find? _ with
              | none => exact le_rfl
              | some d => exact Nat.le_of_lt (List.mem_range.1 (List.mem_of_find?_eq_some hf))
            have hmin1 : min (idx / pow2m / n / pow2m / n % k + 1) n =
                idx / pow2m / n / pow2m / n % k + 1 := Nat.min_eq_left (by omega)
            have hmin2 : min ((fomcUniqueVIdx I).getD (idx / pow2m / n / pow2m / n / k) 0) n =
                (fomcUniqueVIdx I).getD (idx / pow2m / n / pow2m / n / k) 0 :=
              Nat.min_eq_left (Nat.le_of_lt hu2_lt)
            rw [hmin1, hmin2, domMaskOkIdx_eq I.struct har, domMaskOkIdx_eq I.struct har,
              pairMaskOkIdx_eq I.struct har,
              (iterParentStructIdx_valid I.struct hu2_lt _).2]
          · simp only [hst, ↓reduceIte]
        unfold fomcMainAlg
        dsimp only
        rw [← hU_eq, hpar_eq, hedge_eq, hdom_eq, hcon_eq]

/-! ### Streaming `fomcDomainsAlg` and `fomcConstraintsAlg` in `PL` space -/

private theorem its_fomcDomainsAlg :
    ∃ t c, ComputableInTimeAndSpace fomcDomainsAlg encForestFOMC
      (encList (encPair encNat encNat)) t
      fun I => c * (I.param + Nat.log2 (encForestFOMC I).length + 1) := by
  let Bs : ForestFOMCInstance → ℕ := fun I => I.param + Nat.log2 (encForestFOMC I).length + 1
  have hlogI : ∀ I : ForestFOMCInstance, Nat.log2 (encForestFOMC I).length ≤ 1 * (Bs I + 1) :=
    fun I => by dsimp only [Bs]; omega
  have huLen : ComputableInSpace (fun I : ForestFOMCInstance => (fomcUniqueVIdx I).length)
      encForestFOMC encNat Bs :=
    inSpace_of_logSpace
      (ComputableInLogSpace.unaryToBinary
        (ComputableInLogSpace.listLength.comp logSpace_fomcUniqueVIdx))
      hlogI (cout := 1) fun I => by
        have h1 : (fomcUniqueVIdx I).length ≤ I.struct.univ.length := by
          simp only [fomcUniqueVIdx_eq]; exact (List.length_filter_le _ _).trans (by simp)
        have h2 := encNat_le_log2_enc I (h1.trans (structUniv_len_le_enc I))
        dsimp only [Function.comp_apply, Bs]; omega
  have hnSp : ComputableInSpace (fun I : ForestFOMCInstance => I.struct.univ.length)
      encForestFOMC encNat Bs :=
    inSpace_of_logSpace
      (ComputableInLogSpace.unaryToBinary
        (ComputableInLogSpace.listLength.comp (logSpace_structUniv.comp logSpace_instStruct)))
      hlogI (cout := 1) fun I => by
        have h2 := encNat_le_log2_enc I (structUniv_len_le_enc I)
        dsimp only [Function.comp_apply, Bs]; omega
  have hmSp : ComputableInSpace (fun I : ForestFOMCInstance => I.sentence.matrix.toTokens.length)
      encForestFOMC encNat Bs :=
    inSpace_of_logSpace
      (ComputableInLogSpace.unaryToBinary
        (ComputableInLogSpace.listLength.comp (logSpace_sentToks.comp logSpace_instSent)))
      hlogI (cout := 1) fun I => by
        have h1 := toks_length_le_param I
        have h2 := encNat_len_le_self_l I.sentence.matrix.toTokens.length
        dsimp only [Function.comp_apply, Bs]; omega
  have hpowSp : ComputableInSpace
      (fun I : ForestFOMCInstance => 2 ^ I.sentence.matrix.toTokens.length)
      encForestFOMC encNat Bs :=
    budget_twoPow hmSp (cm := 1) fun I => by
      have := toks_length_le_param I; dsimp only [Bs]; omega
  have hbound : ComputableInSpace
      (fun I : ForestFOMCInstance =>
        (fomcUniqueVIdx I).length * I.struct.univ.length * 2 ^ I.sentence.matrix.toTokens.length)
      encForestFOMC encNat Bs :=
    ComputableInSpace.budget_natMul (ComputableInSpace.budget_natMul huLen hnSp) hpowSp
  let encP := encPair encNat encForestFOMC
  let Bp : ℕ × ForestFOMCInstance → ℕ := fun p => (encNat p.1).length + Bs p.2 + 1
  have hlogP : ∀ p, Nat.log2 (encP p).length ≤ 4 * (Bp p + 1) := fun p => by
    have h1 := log2_pair_bound_l (encNat p.1).length (encForestFOMC p.2).length
    simp only [encP, length_encPair, Bp, Bs]; omega
  have hparamP : ∀ p : ℕ × ForestFOMCInstance, p.2.param ≤ 4 * (Bp p + 1) := fun p => by
    dsimp only [Bp, Bs]; omega
  have hI_p := ComputableInLogSpace.snd encNat encForestFOMC
  have hidxP : ComputableInSpace (fun p : ℕ × ForestFOMCInstance => p.1) encP encNat Bp :=
    inSpace_of_logSpace (ComputableInLogSpace.fst encNat encForestFOMC) hlogP (cout := 1)
      fun p => by dsimp only [Bp]; omega
  have hnP := lift_snd_inSpace hnSp hlogI
  have hpowP := lift_snd_inSpace hpowSp hlogI
  have hnpP := ComputableInSpace.budget_natMul hnP hpowP
  have huIdxP := ComputableInSpace.budget_natDiv hidxP hnpP
  have hremP := ComputableInSpace.budget_natMod hidxP hnpP
  have hyIdxP := ComputableInSpace.budget_natDiv hremP hpowP
  have hmaskP := ComputableInSpace.budget_natMod hremP hpowP
  have hui_log : ComputableInLogSpace
      (fun q : ℕ × (ℕ × ForestFOMCInstance) => (fomcUniqueVIdx q.2.2).getD q.1 0)
      (encPair encUnary encP) encNat :=
    ComputableInLogSpace.unaryToBinary
      (((ComputableInLogSpace.optionGetD 0).comp
        ((ComputableInLogSpace.getElem? encUnary).comp
          (ComputableInLogSpace.pair
            (logSpace_fomcUniqueVIdx.comp (hI_p.comp (ComputableInLogSpace.snd encUnary encP)))
            (ComputableInLogSpace.fst encUnary encP)))).congr_fun fun _ => by
        simp only [Function.comp_apply, List.getD_eq_getElem?_getD])
  have huiP : ComputableInSpace
      (fun p : ℕ × ForestFOMCInstance =>
        (fomcUniqueVIdx p.2).getD
          (p.1 / (p.2.struct.univ.length * 2 ^ p.2.sentence.matrix.toTokens.length)) 0)
      encP encNat Bp :=
    inSpace_of_logSpace1 huIdxP hui_log hlogP (cout := 1) fun p => by
      dsimp only
      set uidx := p.1 / (p.2.struct.univ.length * 2 ^ p.2.sentence.matrix.toTokens.length)
      have hle : (fomcUniqueVIdx p.2).getD uidx 0 ≤ (encForestFOMC p.2).length := by
        by_cases h : uidx < (fomcUniqueVIdx p.2).length
        · rw [List.getD_eq_getElem _ _ h]
          have hm := List.getElem_mem h
          simp only [fomcUniqueVIdx_eq] at hm
          exact (Nat.le_of_lt (List.mem_range.1 (List.mem_filter.1 hm).1)).trans
            (structUniv_len_le_enc p.2)
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h)]; exact Nat.zero_le _
      have := encNat_le_log2_enc p.2 hle
      dsimp only [Bp, Bs]; omega
  have hdu_log : ComputableInLogSpace
      (fun q : ℕ × (ℕ × ForestFOMCInstance) => depthInStructIdx q.2.2.struct q.1)
      (encPair encUnary encP) encNat :=
    ComputableInLogSpace.unaryToBinary
      (logSpace_depthInStructIdx.comp
        (ComputableInLogSpace.pair
          (logSpace_instStruct.comp (hI_p.comp (ComputableInLogSpace.snd encUnary encP)))
          (ComputableInLogSpace.fst encUnary encP)))
  have hduP : ComputableInSpace
      (fun p : ℕ × ForestFOMCInstance =>
        depthInStructIdx p.2.struct
          ((fomcUniqueVIdx p.2).getD
            (p.1 / (p.2.struct.univ.length * 2 ^ p.2.sentence.matrix.toTokens.length)) 0))
      encP encNat Bp :=
    inSpace_of_logSpace1 huiP hdu_log hlogP (cout := 1) fun p => by
      dsimp only
      set ui := (fomcUniqueVIdx p.2).getD
        (p.1 / (p.2.struct.univ.length * 2 ^ p.2.sentence.matrix.toTokens.length)) 0
      have h1 := encNat_le_log2_enc p.2 ((depthInStructIdx_le p.2.struct ui).trans
        (structUniv_len_le_enc p.2))
      dsimp only [Bp, Bs]; omega
  have hokP := inSpace_domMaskOkIdx hI_p hduP huiP hyIdxP hmaskP hparamP hlogP
  have hvalP := ComputableInSpace.budget_natAdd
    (ComputableInSpace.budget_natMul hyIdxP hpowP) hmaskP
  have hu_log : ComputableInLogSpace
      (fun q : ℕ × (ℕ × ForestFOMCInstance) => q.2.2.struct.univ.getD q.1 0)
      (encPair encUnary encP) encNat :=
    ((ComputableInLogSpace.optionGetD 0).comp
      ((ComputableInLogSpace.getElem? encNat).comp
        (ComputableInLogSpace.pair
          ((logSpace_structUniv.comp logSpace_instStruct).comp
            (hI_p.comp (ComputableInLogSpace.snd encUnary encP)))
          (ComputableInLogSpace.fst encUnary encP)))).congr_fun fun _ => by
      simp only [Function.comp_apply, List.getD_eq_getElem?_getD]
  obtain ⟨tu, cu, htu⟩ := its_logSpace1 huiP hu_log
  let B1 : ℕ × ForestFOMCInstance → ℕ := fun p => Bp p + Nat.log2 (encP p).length
  have hlogP1 : ∀ p, Nat.log2 (encP p).length ≤ 1 * (B1 p + 1) := fun p => by
    dsimp only [B1]; omega
  obtain ⟨tfu, cfu, htfu⟩ := its_frame (B := B1) htu hlogP1 (cl := 1) fun p => by
    dsimp only
    set ui := (fomcUniqueVIdx p.2).getD
      (p.1 / (p.2.struct.univ.length * 2 ^ p.2.sentence.matrix.toTokens.length)) 0
    have h1 := log2_mono_l (univ_elem_len_le_enc p.2 ui)
    dsimp only [B1, Bp, Bs]; omega
  obtain ⟨tv, cv, htv, hvl⟩ := hvalP
  have htv' : ComputableInTimeAndSpace _ encP encNat tv fun p => cv * (B1 p + 1) :=
    htv.mono (fun _ => le_rfl) fun p => Nat.mul_le_mul_left cv (by dsimp only [B1]; omega)
  obtain ⟨tpair, cpair, hpair⟩ := its_append htfu htv'
    (encOut := encPair encNat encNat)
    (g := fun p =>
      let n := p.2.struct.univ.length
      let pow2m := 2 ^ p.2.sentence.matrix.toTokens.length
      let uIdx := p.1 / (n * pow2m)
      let rem := p.1 % (n * pow2m)
      let ui := (fomcUniqueVIdx p.2).getD uIdx 0
      (p.2.struct.univ.getD ui 0, rem / pow2m * pow2m + rem % pow2m))
    fun p => by simp [encPair_apply, encBits_apply]
  obtain ⟨titem, citem, hitem⟩ := its_frame (B := B1) hpair hlogP1 (cl := cv + 5) fun p => by
    dsimp only
    rw [length_encPair]
    set ui := (fomcUniqueVIdx p.2).getD
      (p.1 / (p.2.struct.univ.length * 2 ^ p.2.sentence.matrix.toTokens.length)) 0
    set val := p.1 % (p.2.struct.univ.length * 2 ^ p.2.sentence.matrix.toTokens.length) /
        2 ^ p.2.sentence.matrix.toTokens.length * 2 ^ p.2.sentence.matrix.toTokens.length +
      p.1 % (p.2.struct.univ.length * 2 ^ p.2.sentence.matrix.toTokens.length) %
        2 ^ p.2.sentence.matrix.toTokens.length
    have hu1 := univ_elem_len_le_enc p.2 ui
    have hv1 : (encNat val).length ≤ cv * (Bp p + 1) := hvl p
    have h1 := log2_add_le_l (2 * (encNat (p.2.struct.univ.getD ui 0)).length + 1)
      (encNat val).length
    have h2 := log2_const_mul_add_le 2 (encNat (p.2.struct.univ.getD ui 0)).length 1
    have h3 := log2_mono_l hu1
    have h4 := Nat.log2_le_self (encNat val).length
    have hlog2 : Nat.log2 2 = 1 := by decide
    rw [hlog2] at h2
    dsimp only [B1, Bp, Bs] at hv1 ⊢
    have : (cv + 5) * ((encNat p.1).length + (p.2.param + Nat.log2 (encForestFOMC p.2).length + 1) +
        1 + Nat.log2 (encP p).length + 1) =
        cv * ((encNat p.1).length + (p.2.param + Nat.log2 (encForestFOMC p.2).length + 1) + 1 + 1) +
        cv * Nat.log2 (encP p).length +
        5 * (encNat p.1).length + 5 * p.2.param + 5 * Nat.log2 (encForestFOMC p.2).length +
        5 * Nat.log2 (encP p).length + 15 := by ring
    omega
  obtain ⟨tnil, cnil, hnil, _⟩ := ComputableInSpace.budget_const
    (encIn := encP) (encB := encBits) (Bs := B1) []
  obtain ⟨tok, cok, hok_its, _⟩ := hokP
  obtain ⟨tbody, cbody, hbody⟩ := its_ite
    (hok_its.mono (fun _ => le_rfl) fun p => Nat.mul_le_mul_left cok (by dsimp only [B1]; omega))
    hitem hnil
  have hbody' : ComputableInTimeAndSpace _ encP encBits tbody
      fun p => (11 * cbody) * ((encNat p.1).length + Bs p.2 + 1) :=
    hbody.mono (fun _ => le_rfl) fun p => by
      have hlp := hlogP p
      dsimp only [B1, Bp] at hlp ⊢
      rw [show (11 * cbody) * ((encNat p.1).length + Bs p.2 + 1) =
        cbody * (11 * ((encNat p.1).length + Bs p.2 + 1)) by ring]
      refine Nat.mul_le_mul_left cbody ?_
      omega
  obtain ⟨tem, cem, hem⟩ := emitRange_inTimeAndSpace hbound hbody'
  have henc_eq : ∀ I : ForestFOMCInstance,
      encList (encPair encNat encNat) (fomcDomainsAlg I) =
        ((List.range ((fomcUniqueVIdx I).length * I.struct.univ.length *
          2 ^ I.sentence.matrix.toTokens.length)).map fun idx =>
          if domMaskOkIdx I.struct I.sentence.matrix.toTokens I.sentence.blocks
              (depthInStructIdx I.struct
                ((fomcUniqueVIdx I).getD
                  (idx / (I.struct.univ.length * 2 ^ I.sentence.matrix.toTokens.length)) 0))
              ((fomcUniqueVIdx I).getD
                (idx / (I.struct.univ.length * 2 ^ I.sentence.matrix.toTokens.length)) 0)
              (idx % (I.struct.univ.length * 2 ^ I.sentence.matrix.toTokens.length) /
                2 ^ I.sentence.matrix.toTokens.length)
              (idx % (I.struct.univ.length * 2 ^ I.sentence.matrix.toTokens.length) %
                2 ^ I.sentence.matrix.toTokens.length) = true then
            Turing.MultiTapeTM.frame (encPair encNat encNat
              (I.struct.univ.getD ((fomcUniqueVIdx I).getD
                  (idx / (I.struct.univ.length * 2 ^ I.sentence.matrix.toTokens.length)) 0) 0,
                idx % (I.struct.univ.length * 2 ^ I.sentence.matrix.toTokens.length) /
                  2 ^ I.sentence.matrix.toTokens.length * 2 ^ I.sentence.matrix.toTokens.length +
                idx % (I.struct.univ.length * 2 ^ I.sentence.matrix.toTokens.length) %
                  2 ^ I.sentence.matrix.toTokens.length))
          else []).flatten := by
    intro I
    unfold fomcDomainsAlg
    change ((List.range _).flatMap _).flatMap (Turing.MultiTapeTM.frame ∘ encPair encNat encNat) = _
    rw [List.flatMap_assoc, List.flatMap_def]
    congr 1
    refine List.map_congr_left fun idx _ => ?_
    dsimp only
    split_ifs <;> simp
  obtain ⟨k, Q, hfin, tm, htm⟩ := hem
  refine ⟨tem, 2 * cem, k, Q, hfin, tm, fun I => ?_⟩
  have hrun := htm I
  simp only [encBits_apply] at hrun
  rw [← henc_eq I] at hrun
  refine ⟨hrun.1, hrun.2.1, hrun.2.2.mono ?_⟩
  dsimp only
  have h1 : Bs I + Nat.log2 (encForestFOMC I).length + 1 ≤
      2 * (I.param + Nat.log2 (encForestFOMC I).length + 1) := by dsimp only [Bs]; omega
  rw [show 2 * cem * (I.param + Nat.log2 (encForestFOMC I).length + 1) =
    cem * (2 * (I.param + Nat.log2 (encForestFOMC I).length + 1)) by ring]
  exact Nat.mul_le_mul_left cem h1

private theorem its_fomcConstraintsAlg :
    ∃ t c, ComputableInTimeAndSpace fomcConstraintsAlg encForestFOMC
      (encList (encPair (encPair encNat encNat) (encPair encNat encNat))) t
      fun I => c * (I.param + Nat.log2 (encForestFOMC I).length + 1) := by
  let Bs : ForestFOMCInstance → ℕ := fun I => I.param + Nat.log2 (encForestFOMC I).length + 1
  have hlogI : ∀ I : ForestFOMCInstance, Nat.log2 (encForestFOMC I).length ≤ 1 * (Bs I + 1) :=
    fun I => by dsimp only [Bs]; omega
  have huLen : ComputableInSpace (fun I : ForestFOMCInstance => (fomcUniqueVIdx I).length)
      encForestFOMC encNat Bs :=
    inSpace_of_logSpace
      (ComputableInLogSpace.unaryToBinary
        (ComputableInLogSpace.listLength.comp logSpace_fomcUniqueVIdx))
      hlogI (cout := 1) fun I => by
        have h1 : (fomcUniqueVIdx I).length ≤ I.struct.univ.length := by
          simp only [fomcUniqueVIdx_eq]; exact (List.length_filter_le _ _).trans (by simp)
        have h2 := encNat_le_log2_enc I (h1.trans (structUniv_len_le_enc I))
        dsimp only [Function.comp_apply, Bs]; omega
  have hkSp : ComputableInSpace (fun I : ForestFOMCInstance => I.sentence.blocks)
      encForestFOMC encNat Bs :=
    inSpace_of_logSpace
      (ComputableInLogSpace.unaryToBinary (logSpace_sentBlocks.comp logSpace_instSent))
      hlogI (cout := 1) fun I => by
        have h1 := blocks_le_param I
        have h2 := encNat_len_le_self_l I.sentence.blocks
        dsimp only [Function.comp_apply, Bs]; omega
  have hnSp : ComputableInSpace (fun I : ForestFOMCInstance => I.struct.univ.length)
      encForestFOMC encNat Bs :=
    inSpace_of_logSpace
      (ComputableInLogSpace.unaryToBinary
        (ComputableInLogSpace.listLength.comp (logSpace_structUniv.comp logSpace_instStruct)))
      hlogI (cout := 1) fun I => by
        have h2 := encNat_le_log2_enc I (structUniv_len_le_enc I)
        dsimp only [Function.comp_apply, Bs]; omega
  have hmSp : ComputableInSpace (fun I : ForestFOMCInstance => I.sentence.matrix.toTokens.length)
      encForestFOMC encNat Bs :=
    inSpace_of_logSpace
      (ComputableInLogSpace.unaryToBinary
        (ComputableInLogSpace.listLength.comp (logSpace_sentToks.comp logSpace_instSent)))
      hlogI (cout := 1) fun I => by
        have h1 := toks_length_le_param I
        have h2 := encNat_len_le_self_l I.sentence.matrix.toTokens.length
        dsimp only [Function.comp_apply, Bs]; omega
  have hpowSp : ComputableInSpace
      (fun I : ForestFOMCInstance => 2 ^ I.sentence.matrix.toTokens.length)
      encForestFOMC encNat Bs :=
    budget_twoPow hmSp (cm := 1) fun I => by
      have := toks_length_le_param I; dsimp only [Bs]; omega
  have hbound : ComputableInSpace
      (fun I : ForestFOMCInstance =>
        (fomcUniqueVIdx I).length * I.sentence.blocks * I.struct.univ.length *
          2 ^ I.sentence.matrix.toTokens.length * I.struct.univ.length *
          2 ^ I.sentence.matrix.toTokens.length)
      encForestFOMC encNat Bs :=
    ComputableInSpace.budget_natMul
      (ComputableInSpace.budget_natMul
        (ComputableInSpace.budget_natMul
          (ComputableInSpace.budget_natMul
            (ComputableInSpace.budget_natMul huLen hkSp) hnSp) hpowSp) hnSp) hpowSp
  let encP := encPair encNat encForestFOMC
  let Bp : ℕ × ForestFOMCInstance → ℕ := fun p => (encNat p.1).length + Bs p.2 + 1
  have hlogP : ∀ p, Nat.log2 (encP p).length ≤ 4 * (Bp p + 1) := fun p => by
    have h1 := log2_pair_bound_l (encNat p.1).length (encForestFOMC p.2).length
    simp only [encP, length_encPair, Bp, Bs]; omega
  have hparamP : ∀ p : ℕ × ForestFOMCInstance, p.2.param ≤ 4 * (Bp p + 1) := fun p => by
    dsimp only [Bp, Bs]; omega
  have hI_p := ComputableInLogSpace.snd encNat encForestFOMC
  have hidxP : ComputableInSpace (fun p : ℕ × ForestFOMCInstance => p.1) encP encNat Bp :=
    inSpace_of_logSpace (ComputableInLogSpace.fst encNat encForestFOMC) hlogP (cout := 1)
      fun p => by dsimp only [Bp]; omega
  have hkP := lift_snd_inSpace hkSp hlogI
  have hnP := lift_snd_inSpace hnSp hlogI
  have hpowP := lift_snd_inSpace hpowSp hlogI
  have hmask2P := ComputableInSpace.budget_natMod hidxP hpowP
  have hr1P := ComputableInSpace.budget_natDiv hidxP hpowP
  have hy2P := ComputableInSpace.budget_natMod hr1P hnP
  have hr2P := ComputableInSpace.budget_natDiv hr1P hnP
  have hmask1P := ComputableInSpace.budget_natMod hr2P hpowP
  have hr3P := ComputableInSpace.budget_natDiv hr2P hpowP
  have hy1P := ComputableInSpace.budget_natMod hr3P hnP
  have hr4P := ComputableInSpace.budget_natDiv hr3P hnP
  have hstepP := ComputableInSpace.budget_natMod hr4P hkP
  have huIdxP := ComputableInSpace.budget_natDiv hr4P hkP
  have hui_log : ComputableInLogSpace
      (fun q : ℕ × (ℕ × ForestFOMCInstance) => (fomcUniqueVIdx q.2.2).getD q.1 0)
      (encPair encUnary encP) encNat :=
    ComputableInLogSpace.unaryToBinary
      (((ComputableInLogSpace.optionGetD 0).comp
        ((ComputableInLogSpace.getElem? encUnary).comp
          (ComputableInLogSpace.pair
            (logSpace_fomcUniqueVIdx.comp (hI_p.comp (ComputableInLogSpace.snd encUnary encP)))
            (ComputableInLogSpace.fst encUnary encP)))).congr_fun fun _ => by
        simp only [Function.comp_apply, List.getD_eq_getElem?_getD])
  have hu2iP : ComputableInSpace
      (fun p : ℕ × ForestFOMCInstance =>
        let n := p.2.struct.univ.length
        let k := p.2.sentence.blocks
        let pow2m := 2 ^ p.2.sentence.matrix.toTokens.length
        (fomcUniqueVIdx p.2).getD (p.1 / pow2m / n / pow2m / n / k) 0)
      encP encNat Bp :=
    inSpace_of_logSpace1 huIdxP hui_log hlogP (cout := 1) fun p => by
      dsimp only
      set uidx := p.1 / 2 ^ p.2.sentence.matrix.toTokens.length / p.2.struct.univ.length /
        2 ^ p.2.sentence.matrix.toTokens.length / p.2.struct.univ.length / p.2.sentence.blocks
      have hle : (fomcUniqueVIdx p.2).getD uidx 0 ≤ (encForestFOMC p.2).length := by
        by_cases h : uidx < (fomcUniqueVIdx p.2).length
        · rw [List.getD_eq_getElem _ _ h]
          have hm := List.getElem_mem h
          simp only [fomcUniqueVIdx_eq] at hm
          exact (Nat.le_of_lt (List.mem_range.1 (List.mem_filter.1 hm).1)).trans
            (structUniv_len_le_enc p.2)
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h)]; exact Nat.zero_le _
      have := encNat_le_log2_enc p.2 hle
      dsimp only [Bp, Bs]; omega
  have hdu_log : ComputableInLogSpace
      (fun q : ℕ × (ℕ × ForestFOMCInstance) => depthInStructIdx q.2.2.struct q.1)
      (encPair encUnary encP) encNat :=
    ComputableInLogSpace.unaryToBinary
      (logSpace_depthInStructIdx.comp
        (ComputableInLogSpace.pair
          (logSpace_instStruct.comp (hI_p.comp (ComputableInLogSpace.snd encUnary encP)))
          (ComputableInLogSpace.fst encUnary encP)))
  have hd2P : ComputableInSpace
      (fun p : ℕ × ForestFOMCInstance =>
        let n := p.2.struct.univ.length
        let k := p.2.sentence.blocks
        let pow2m := 2 ^ p.2.sentence.matrix.toTokens.length
        depthInStructIdx p.2.struct
          ((fomcUniqueVIdx p.2).getD (p.1 / pow2m / n / pow2m / n / k) 0))
      encP encNat Bp :=
    inSpace_of_logSpace1 hu2iP hdu_log hlogP (cout := 1) fun p => by
      dsimp only
      set u2i := (fomcUniqueVIdx p.2).getD
        (p.1 / 2 ^ p.2.sentence.matrix.toTokens.length / p.2.struct.univ.length /
          2 ^ p.2.sentence.matrix.toTokens.length / p.2.struct.univ.length / p.2.sentence.blocks) 0
      have h1 := encNat_le_log2_enc p.2 ((depthInStructIdx_le p.2.struct u2i).trans
        (structUniv_len_le_enc p.2))
      dsimp only [Bp, Bs]; omega
  have hiter_log : ComputableInLogSpace
      (fun q : ℕ × (ℕ × (ℕ × ForestFOMCInstance)) =>
        (parentStructIdx q.2.2.2.struct)^[min q.1 q.2.2.2.struct.univ.length]
          (min q.2.1 q.2.2.2.struct.univ.length))
      (encPair encUnary (encPair encUnary encP)) encNat :=
    ComputableInLogSpace.unaryToBinary
      (logSpace_iterParentStructIdx.comp
        (ComputableInLogSpace.pair
          (logSpace_instStruct.comp (hI_p.comp ((ComputableInLogSpace.snd encUnary encP).comp
            (ComputableInLogSpace.snd encUnary (encPair encUnary encP)))))
          (ComputableInLogSpace.pair
            (ComputableInLogSpace.fst encUnary (encPair encUnary encP))
            ((ComputableInLogSpace.fst encUnary encP).comp
              (ComputableInLogSpace.snd encUnary (encPair encUnary encP))))))
  have hstep1P := ComputableInSpace.budget_natSucc hstepP
  have hu1iP : ComputableInSpace
      (fun p : ℕ × ForestFOMCInstance =>
        let n := p.2.struct.univ.length
        let k := p.2.sentence.blocks
        let pow2m := 2 ^ p.2.sentence.matrix.toTokens.length
        let step := p.1 / pow2m / n / pow2m / n % k
        let u2i := (fomcUniqueVIdx p.2).getD (p.1 / pow2m / n / pow2m / n / k) 0
        (parentStructIdx p.2.struct)^[min (step + 1) n] (min u2i n))
      encP encNat Bp :=
    inSpace_of_logSpace2 hstep1P hu2iP hiter_log hlogP (cout := 1) fun p => by
      dsimp only
      set st1 := p.1 / 2 ^ p.2.sentence.matrix.toTokens.length / p.2.struct.univ.length /
        2 ^ p.2.sentence.matrix.toTokens.length / p.2.struct.univ.length % p.2.sentence.blocks + 1
      set u2i := (fomcUniqueVIdx p.2).getD
        (p.1 / 2 ^ p.2.sentence.matrix.toTokens.length / p.2.struct.univ.length /
          2 ^ p.2.sentence.matrix.toTokens.length / p.2.struct.univ.length / p.2.sentence.blocks) 0
      have h1 := encNat_le_log2_enc p.2
        ((iter_parentStructIdx_le p.2.struct (min st1 p.2.struct.univ.length) u2i).trans
          (structUniv_len_le_enc p.2))
      dsimp only [Bp, Bs]; omega
  have hd1P := ComputableInSpace.budget_natSub hd2P hstep1P
  have hltP := ComputableInSpace.budget_natLt hstepP hd2P
  have hdom1P := inSpace_domMaskOkIdx hI_p hd1P hu1iP hy1P hmask1P hparamP hlogP
  have hdom2P := inSpace_domMaskOkIdx hI_p hd2P hu2iP hy2P hmask2P hparamP hlogP
  have hpairOkP := inSpace_pairMaskOkIdx hI_p hd1P hu1iP hy1P hmask1P
    hd2P hu2iP hy2P hmask2P hparamP hlogP
  have hcondP := budget_boolAnd hltP (budget_boolAnd (budget_boolAnd hdom1P hdom2P) hpairOkP)
  have hval1P := ComputableInSpace.budget_natAdd
    (ComputableInSpace.budget_natMul hy1P hpowP) hmask1P
  have hval2P := ComputableInSpace.budget_natAdd
    (ComputableInSpace.budget_natMul hy2P hpowP) hmask2P
  have hvalsP := ComputableInSpace.budget_prod hval1P hval2P
  have hu_log : ComputableInLogSpace
      (fun q : ℕ × (ℕ × ForestFOMCInstance) => q.2.2.struct.univ.getD q.1 0)
      (encPair encUnary encP) encNat :=
    ((ComputableInLogSpace.optionGetD 0).comp
      ((ComputableInLogSpace.getElem? encNat).comp
        (ComputableInLogSpace.pair
          ((logSpace_structUniv.comp logSpace_instStruct).comp
            (hI_p.comp (ComputableInLogSpace.snd encUnary encP)))
          (ComputableInLogSpace.fst encUnary encP)))).congr_fun fun _ => by
      simp only [Function.comp_apply, List.getD_eq_getElem?_getD]
  let B1 : ℕ × ForestFOMCInstance → ℕ := fun p => Bp p + Nat.log2 (encP p).length
  have hlogP1 : ∀ p, Nat.log2 (encP p).length ≤ 1 * (B1 p + 1) := fun p => by
    dsimp only [B1]; omega
  obtain ⟨tu1, cu1, htu1⟩ := its_logSpace1 hu1iP hu_log
  obtain ⟨tu2, cu2, htu2⟩ := its_logSpace1 hu2iP hu_log
  obtain ⟨tfu1, cfu1, htfu1⟩ := its_frame (B := B1) htu1 hlogP1 (cl := 1) fun p => by
    dsimp only
    set u1i := (parentStructIdx p.2.struct)^[min
      (p.1 / 2 ^ p.2.sentence.matrix.toTokens.length / p.2.struct.univ.length /
        2 ^ p.2.sentence.matrix.toTokens.length / p.2.struct.univ.length % p.2.sentence.blocks + 1)
      p.2.struct.univ.length] (min ((fomcUniqueVIdx p.2).getD
        (p.1 / 2 ^ p.2.sentence.matrix.toTokens.length / p.2.struct.univ.length /
          2 ^ p.2.sentence.matrix.toTokens.length / p.2.struct.univ.length / p.2.sentence.blocks) 0)
        p.2.struct.univ.length)
    have h1 := log2_mono_l (univ_elem_len_le_enc p.2 u1i)
    dsimp only [B1, Bp, Bs]; omega
  obtain ⟨tu12, cu12, htu12⟩ := its_append htfu1 htu2
    (encOut := encPair encNat encNat)
    (g := fun p =>
      let n := p.2.struct.univ.length
      let k := p.2.sentence.blocks
      let pow2m := 2 ^ p.2.sentence.matrix.toTokens.length
      let step := p.1 / pow2m / n / pow2m / n % k
      let u2i := (fomcUniqueVIdx p.2).getD (p.1 / pow2m / n / pow2m / n / k) 0
      let u1i := (parentStructIdx p.2.struct)^[min (step + 1) n] (min u2i n)
      (p.2.struct.univ.getD u1i 0, p.2.struct.univ.getD u2i 0))
    fun p => by simp [encPair_apply, encBits_apply]
  obtain ⟨tfu12, cfu12, htfu12⟩ := its_frame (B := B1) htu12 hlogP1 (cl := 5) fun p => by
    dsimp only
    rw [length_encPair]
    set u2i := (fomcUniqueVIdx p.2).getD
      (p.1 / 2 ^ p.2.sentence.matrix.toTokens.length / p.2.struct.univ.length /
        2 ^ p.2.sentence.matrix.toTokens.length / p.2.struct.univ.length / p.2.sentence.blocks) 0
    set u1i := (parentStructIdx p.2.struct)^[min
      (p.1 / 2 ^ p.2.sentence.matrix.toTokens.length / p.2.struct.univ.length /
        2 ^ p.2.sentence.matrix.toTokens.length / p.2.struct.univ.length % p.2.sentence.blocks + 1)
      p.2.struct.univ.length] (min u2i p.2.struct.univ.length)
    have h1 := univ_elem_len_le_enc p.2 u1i
    have h2 := univ_elem_len_le_enc p.2 u2i
    have h3 : 2 * (encNat (p.2.struct.univ.getD u1i 0)).length + 1 +
        (encNat (p.2.struct.univ.getD u2i 0)).length ≤ 3 * (encForestFOMC p.2).length + 1 := by
      omega
    have h4 := (log2_mono_l h3).trans (log2_const_mul_add_le 3 (encForestFOMC p.2).length 1)
    have hlog3 : Nat.log2 3 = 1 := by decide
    rw [hlog3] at h4
    dsimp only [B1, Bp, Bs]; omega
  obtain ⟨tvs, cvs, htvs, hvsl⟩ := hvalsP
  have htvs' : ComputableInTimeAndSpace _ encP (encPair encNat encNat) tvs
      fun p => cvs * (B1 p + 1) :=
    htvs.mono (fun _ => le_rfl) fun p => Nat.mul_le_mul_left cvs (by dsimp only [B1]; omega)
  obtain ⟨tentry, centry, hentry⟩ := its_append htfu12 htvs'
    (encOut := encPair (encPair encNat encNat) (encPair encNat encNat))
    (g := fun p =>
      let n := p.2.struct.univ.length
      let k := p.2.sentence.blocks
      let pow2m := 2 ^ p.2.sentence.matrix.toTokens.length
      let mask2 := p.1 % pow2m
      let r1 := p.1 / pow2m
      let y2Idx := r1 % n
      let r2 := r1 / n
      let mask1 := r2 % pow2m
      let r3 := r2 / pow2m
      let y1Idx := r3 % n
      let r4 := r3 / n
      let step := r4 % k
      let u2i := (fomcUniqueVIdx p.2).getD (r4 / k) 0
      let u1i := (parentStructIdx p.2.struct)^[min (step + 1) n] (min u2i n)
      ((p.2.struct.univ.getD u1i 0, p.2.struct.univ.getD u2i 0),
       (y1Idx * pow2m + mask1, y2Idx * pow2m + mask2)))
    fun p => by simp [encPair_apply, encBits_apply]
  obtain ⟨titem, citem, hitem⟩ := its_frame (B := B1) hentry hlogP1 (cl := cvs + 7) fun p => by
    dsimp only
    rw [length_encPair, length_encPair]
    set n := p.2.struct.univ.length
    set k := p.2.sentence.blocks
    set pow2m := 2 ^ p.2.sentence.matrix.toTokens.length
    set u2i := (fomcUniqueVIdx p.2).getD (p.1 / pow2m / n / pow2m / n / k) 0
    set u1i := (parentStructIdx p.2.struct)^[min
      (p.1 / pow2m / n / pow2m / n % k + 1) n] (min u2i n)
    set vpair := (p.1 / pow2m / n / pow2m % n * pow2m + p.1 / pow2m / n % pow2m,
      p.1 / pow2m % n * pow2m + p.1 % pow2m)
    have hu1 := univ_elem_len_le_enc p.2 u1i
    have hu2 := univ_elem_len_le_enc p.2 u2i
    have hvs : (encPair encNat encNat vpair).length ≤ cvs * (Bp p + 1) := hvsl p
    have hsum : 2 * (2 * (encNat (p.2.struct.univ.getD u1i 0)).length + 1 +
          (encNat (p.2.struct.univ.getD u2i 0)).length) + 1 +
        (encPair encNat encNat vpair).length ≤
        6 * (encForestFOMC p.2).length + (cvs * (Bp p + 1) + 3) := by omega
    have h1 := (log2_mono_l hsum).trans
      (log2_const_mul_add_le 6 (encForestFOMC p.2).length (cvs * (Bp p + 1) + 3))
    have hlog6 : Nat.log2 6 = 2 := by decide
    rw [hlog6] at h1
    dsimp only [B1, Bp, Bs] at h1 hvs ⊢
    have : (cvs + 7) * ((encNat p.1).length +
        (p.2.param + Nat.log2 (encForestFOMC p.2).length + 1) +
        1 + Nat.log2 (encP p).length + 1) =
        cvs * ((encNat p.1).length +
          (p.2.param + Nat.log2 (encForestFOMC p.2).length + 1) + 1 + 1) +
        cvs * Nat.log2 (encP p).length +
        7 * (encNat p.1).length + 7 * p.2.param + 7 * Nat.log2 (encForestFOMC p.2).length +
        7 * Nat.log2 (encP p).length + 21 := by ring
    omega
  obtain ⟨tnil, cnil, hnil, _⟩ := ComputableInSpace.budget_const
    (encIn := encP) (encB := encBits) (Bs := B1) []
  obtain ⟨tcond, ccond, hcond_its, _⟩ := hcondP
  obtain ⟨tbody, cbody, hbody⟩ := its_ite
    (hcond_its.mono (fun _ => le_rfl) fun p =>
      Nat.mul_le_mul_left ccond (by dsimp only [B1]; omega))
    hitem hnil
  have hbody' : ComputableInTimeAndSpace _ encP encBits tbody
      fun p => (11 * cbody) * ((encNat p.1).length + Bs p.2 + 1) :=
    hbody.mono (fun _ => le_rfl) fun p => by
      have hlp := hlogP p
      dsimp only [B1, Bp] at hlp ⊢
      rw [show (11 * cbody) * ((encNat p.1).length + Bs p.2 + 1) =
        cbody * (11 * ((encNat p.1).length + Bs p.2 + 1)) by ring]
      refine Nat.mul_le_mul_left cbody ?_
      omega
  obtain ⟨tem, cem, hem⟩ := emitRange_inTimeAndSpace hbound hbody'
  have henc_eq : ∀ I : ForestFOMCInstance,
      encList (encPair (encPair encNat encNat) (encPair encNat encNat)) (fomcConstraintsAlg I) =
        ((List.range ((fomcUniqueVIdx I).length * I.sentence.blocks * I.struct.univ.length *
          2 ^ I.sentence.matrix.toTokens.length * I.struct.univ.length *
          2 ^ I.sentence.matrix.toTokens.length)).map fun idx =>
          let n := I.struct.univ.length
          let k := I.sentence.blocks
          let pow2m := 2 ^ I.sentence.matrix.toTokens.length
          let mask2 := idx % pow2m
          let r1 := idx / pow2m
          let y2Idx := r1 % n
          let r2 := r1 / n
          let mask1 := r2 % pow2m
          let r3 := r2 / pow2m
          let y1Idx := r3 % n
          let r4 := r3 / n
          let step := r4 % k
          let u2i := (fomcUniqueVIdx I).getD (r4 / k) 0
          let d2 := depthInStructIdx I.struct u2i
          let u1i := (parentStructIdx I.struct)^[min (step + 1) n] (min u2i n)
          let d1 := d2 - (step + 1)
          if (decide (step < d2) &&
              ((domMaskOkIdx I.struct I.sentence.matrix.toTokens k d1 u1i y1Idx mask1 &&
                domMaskOkIdx I.struct I.sentence.matrix.toTokens k d2 u2i y2Idx mask2) &&
                pairMaskOkIdx I.struct I.sentence.matrix.toTokens
                  d1 u1i y1Idx mask1 d2 u2i y2Idx mask2)) = true then
            Turing.MultiTapeTM.frame (encPair (encPair encNat encNat) (encPair encNat encNat)
              ((I.struct.univ.getD u1i 0, I.struct.univ.getD u2i 0),
               (y1Idx * pow2m + mask1, y2Idx * pow2m + mask2)))
          else []).flatten := by
    intro I
    unfold fomcConstraintsAlg
    change ((List.range _).flatMap _).flatMap
      (Turing.MultiTapeTM.frame ∘ encPair (encPair encNat encNat) (encPair encNat encNat)) = _
    rw [List.flatMap_assoc, List.flatMap_def]
    congr 1
    refine List.map_congr_left fun idx _ => ?_
    dsimp only
    by_cases hst : idx / 2 ^ I.sentence.matrix.toTokens.length / I.struct.univ.length /
        2 ^ I.sentence.matrix.toTokens.length / I.struct.univ.length % I.sentence.blocks <
      depthInStructIdx I.struct
        ((fomcUniqueVIdx I).getD
          (idx / 2 ^ I.sentence.matrix.toTokens.length / I.struct.univ.length /
            2 ^ I.sentence.matrix.toTokens.length / I.struct.univ.length / I.sentence.blocks) 0)
    · simp only [hst, decide_true, Bool.true_and, ↓reduceIte]
      split_ifs <;> simp
    · simp only [hst, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        List.flatMap_nil]
  obtain ⟨k, Q, hfin, tm, htm⟩ := hem
  refine ⟨tem, 2 * cem, k, Q, hfin, tm, fun I => ?_⟩
  have hrun := htm I
  simp only [encBits_apply] at hrun
  rw [← henc_eq I] at hrun
  refine ⟨hrun.1, hrun.2.1, hrun.2.2.mono ?_⟩
  dsimp only
  have h1 : Bs I + Nat.log2 (encForestFOMC I).length + 1 ≤
      2 * (I.param + Nat.log2 (encForestFOMC I).length + 1) := by dsimp only [Bs]; omega
  rw [show 2 * cem * (I.param + Nat.log2 (encForestFOMC I).length + 1) =
    cem * (2 * (I.param + Nat.log2 (encForestFOMC I).length + 1)) by ring]
  exact Nat.mul_le_mul_left cem h1

private theorem log2_domains_len_le (I : ForestFOMCInstance) :
    Nat.log2 (encList (encPair encNat encNat) (fomcDomainsAlg I)).length ≤
      25 * (I.param + Nat.log2 (encForestFOMC I).length + 1) := by
  set n := I.struct.univ.length
  set m := I.sentence.matrix.toTokens.length
  set pow2m := 2 ^ m
  have hn_le : n ≤ (encForestFOMC I).length := structUniv_len_le_enc I
  have hm_le : m ≤ I.param := toks_length_le_param I
  have huid_le : (fomcUniqueVIdx I).length ≤ n := by
    simp only [fomcUniqueVIdx_eq];
      exact (List.length_filter_le _ _).trans (by rw [List.length_range])
  have hlen_dom : (fomcDomainsAlg I).length ≤ (encForestFOMC I).length ^ 2 * 2 ^ I.param := by
    have h1 : (fomcDomainsAlg I).length ≤
        (List.range ((fomcUniqueVIdx I).length * n * pow2m)).length := by
      unfold fomcDomainsAlg
      refine flatMap_length_le_of_le_one _ _ fun idx _ => ?_
      dsimp only
      split_ifs <;> simp
    rw [List.length_range] at h1
    have h2 : (fomcUniqueVIdx I).length * n ≤ (encForestFOMC I).length ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (huid_le.trans hn_le) hn_le
    have h3 : pow2m ≤ 2 ^ I.param := Nat.pow_le_pow_right (by norm_num) hm_le
    exact h1.trans (Nat.mul_le_mul h2 h3)
  have helem_le : ∀ x ∈ fomcDomainsAlg I,
      (encPair encNat encNat x).length ≤
        3 * (encForestFOMC I).length + I.param + 5 := by
    intro x hx
    unfold fomcDomainsAlg at hx
    rw [List.mem_flatMap] at hx
    obtain ⟨idx, hidx, hmx⟩ := hx
    rw [List.mem_range] at hidx
    dsimp only at hmx
    split_ifs at hmx with hcond
    · rw [List.mem_singleton] at hmx
      subst hmx
      rw [length_encPair]
      have hu : (encNat (I.struct.univ.getD
          ((fomcUniqueVIdx I).getD
            (idx / (I.struct.univ.length * 2 ^ I.sentence.matrix.toTokens.length)) 0) 0)).length ≤
          (encForestFOMC I).length :=
        univ_elem_len_le_enc I _
      have hnp : 0 < n * pow2m := by
        by_contra h0
        have hmul0 : n * pow2m = 0 := by omega
        have hidx' : idx < (fomcUniqueVIdx I).length * (n * pow2m) := by
          simpa only [n, pow2m, m, Nat.mul_assoc] using hidx
        rw [hmul0, Nat.mul_zero] at hidx'; exact Nat.not_lt_zero _ hidx'
      have hrem_lt : idx % (n * pow2m) < n * pow2m := Nat.mod_lt _ hnp
      have hval_eq : idx % (n * pow2m) / pow2m * pow2m + idx % (n * pow2m) % pow2m =
          idx % (n * pow2m) := by
        rw [Nat.mul_comm, Nat.div_add_mod]
      dsimp only
      change 2 * (encNat (I.struct.univ.getD
          ((fomcUniqueVIdx I).getD
            (idx / (I.struct.univ.length * 2 ^ I.sentence.matrix.toTokens.length)) 0) 0)).length +
          1 + (encNat (idx % (n * pow2m) / pow2m * pow2m +
            idx % (n * pow2m) % pow2m)).length ≤ _
      rw [hval_eq]
      have hval_lt : idx % (n * pow2m) < 2 ^ (Nat.log2 (encForestFOMC I).length + 1 + I.param) := by
        rw [pow_add]
        have hnlt : n < 2 ^ (Nat.log2 (encForestFOMC I).length + 1) :=
          lt_of_le_of_lt hn_le Nat.lt_log2_self
        have hp_le : pow2m ≤ 2 ^ I.param := Nat.pow_le_pow_right (by norm_num) hm_le
        have hpos : 0 < pow2m := Nat.two_pow_pos m
        exact lt_of_lt_of_le hrem_lt (Nat.mul_le_mul (Nat.le_of_lt hnlt) hp_le)
      have hvlen : (encNat (idx % (n * pow2m))).length ≤
          Nat.log2 (encForestFOMC I).length + 1 + I.param := by
        rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]; exact hval_lt
      have hlogle := Nat.log2_le_self (encForestFOMC I).length
      omega
    · exact False.elim (List.not_mem_nil hmx)
  have hlist := (encList_len_le_mul _ _ helem_le).trans
    (Nat.mul_le_mul_right _ hlen_dom)
  have h1 := (log2_mono_l hlist).trans (log2_mul_le_l _ _)
  have h2 := log2_mul_le_l ((encForestFOMC I).length ^ 2) (2 ^ I.param)
  have h3 := log2_pow_le_l (encForestFOMC I).length 2
  have h4 := log2_two_pow_le_l I.param
  have h5 := log2_const_mul_add_le 6 (encForestFOMC I).length (2 * I.param + 11)
  have hlog6 : Nat.log2 6 = 2 := by decide
  rw [hlog6] at h5
  have h6 : 2 * (3 * (encForestFOMC I).length + I.param + 5) + 1 =
      6 * (encForestFOMC I).length + (2 * I.param + 11) := by ring
  rw [h6] at h1
  omega

private theorem log2_constraints_len_le (I : ForestFOMCInstance) :
    Nat.log2 (encList (encPair (encPair encNat encNat) (encPair encNat encNat))
      (fomcConstraintsAlg I)).length ≤
      50 * (I.param + Nat.log2 (encForestFOMC I).length + 1) := by
  set n := I.struct.univ.length
  set k := I.sentence.blocks
  set m := I.sentence.matrix.toTokens.length
  set pow2m := 2 ^ m
  have hn_le : n ≤ (encForestFOMC I).length := structUniv_len_le_enc I
  have hk_le : k ≤ I.param := blocks_le_param I
  have hm_le : m ≤ I.param := toks_length_le_param I
  have huid_le : (fomcUniqueVIdx I).length ≤ n := by
    simp only [fomcUniqueVIdx_eq];
      exact (List.length_filter_le _ _).trans (by rw [List.length_range])
  have hlen_con : (fomcConstraintsAlg I).length ≤
      ((encForestFOMC I).length ^ 3 * I.param) * 2 ^ (2 * I.param) := by
    have h1 : (fomcConstraintsAlg I).length ≤
        (List.range ((fomcUniqueVIdx I).length * k * n * pow2m * n * pow2m)).length := by
      unfold fomcConstraintsAlg
      refine flatMap_length_le_of_le_one _ _ fun idx _ => ?_
      dsimp only
      split_ifs <;> simp
    rw [List.length_range] at h1
    have hpow2 : pow2m * pow2m ≤ 2 ^ (2 * I.param) := by
      rw [← pow_add, show 2 * I.param = I.param + I.param by ring]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hrearr : (fomcUniqueVIdx I).length * k * n * pow2m * n * pow2m =
        (((fomcUniqueVIdx I).length * n * n) * k) * (pow2m * pow2m) := by ring
    have h3n : (fomcUniqueVIdx I).length * n * n ≤ (encForestFOMC I).length ^ 3 := by
      rw [pow_succ, sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (huid_le.trans hn_le) hn_le) hn_le
    rw [hrearr] at h1
    exact h1.trans (Nat.mul_le_mul (Nat.mul_le_mul h3n hk_le) hpow2)
  have helem_le : ∀ x ∈ fomcConstraintsAlg I,
      (encPair (encPair encNat encNat) (encPair encNat encNat) x).length ≤
        9 * (encForestFOMC I).length + 3 * I.param + 12 := by
    intro x hx
    unfold fomcConstraintsAlg at hx
    rw [List.mem_flatMap] at hx
    obtain ⟨idx, hidx, hmx⟩ := hx
    rw [List.mem_range] at hidx
    dsimp only at hmx
    split_ifs at hmx with hst hcond
    · rw [List.mem_singleton] at hmx
      subst hmx
      rw [length_encPair, length_encPair, length_encPair]
      dsimp only
      set u2i := (fomcUniqueVIdx I).getD (idx / pow2m / n / pow2m / n / k) 0
      set u1i := (parentStructIdx I.struct)^[min
        (idx / pow2m / n / pow2m / n % k + 1) n] (min u2i n)
      have hu1 := univ_elem_len_le_enc I u1i
      have hu2 := univ_elem_len_le_enc I u2i
      have hn_pos : 0 < n := by
        by_contra h0
        have hn0 : I.struct.univ.length = 0 := by omega
        simp [hn0] at hidx
      have hp_pos : 0 < pow2m := Nat.two_pow_pos m
      have hv_bound : ∀ y ms, y < n → ms < pow2m →
          (encNat (y * pow2m + ms)).length ≤ Nat.log2 (encForestFOMC I).length + 1 + I.param := by
        intro y ms hy hms
        rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le, pow_add]
        have hlt1 : y * pow2m + ms < n * pow2m := by
          have : (y + 1) * pow2m ≤ n * pow2m := Nat.mul_le_mul_right _ hy
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        have hnlt : n < 2 ^ (Nat.log2 (encForestFOMC I).length + 1) :=
          lt_of_le_of_lt hn_le Nat.lt_log2_self
        have hple : pow2m ≤ 2 ^ I.param := Nat.pow_le_pow_right (by norm_num) hm_le
        exact lt_of_lt_of_le hlt1 (Nat.mul_le_mul (Nat.le_of_lt hnlt) hple)
      have hv1 := hv_bound (idx / pow2m / n / pow2m % n) (idx / pow2m / n % pow2m)
        (Nat.mod_lt _ hn_pos) (Nat.mod_lt _ hp_pos)
      have hv2 := hv_bound (idx / pow2m % n) (idx % pow2m)
        (Nat.mod_lt _ hn_pos) (Nat.mod_lt _ hp_pos)
      have hlogle := Nat.log2_le_self (encForestFOMC I).length
      dsimp only [n, pow2m, m] at hv1 hv2
      omega
    · exact False.elim (List.not_mem_nil hmx)
    · exact False.elim (List.not_mem_nil hmx)
  have hlist := (encList_len_le_mul _ _ helem_le).trans (Nat.mul_le_mul_right _ hlen_con)
  have h1 := (log2_mono_l hlist).trans (log2_mul_le_l _ _)
  have h2 := log2_mul_le_l ((encForestFOMC I).length ^ 3 * I.param) (2 ^ (2 * I.param))
  have h3 := log2_mul_le_l ((encForestFOMC I).length ^ 3) I.param
  have h4 := log2_pow_le_l (encForestFOMC I).length 3
  have h5 := Nat.log2_le_self I.param
  have h6 := log2_two_pow_le_l (2 * I.param)
  have h7 := log2_const_mul_add_le 18 (encForestFOMC I).length (6 * I.param + 25)
  have hlog18 : Nat.log2 18 = 4 := by decide
  rw [hlog18] at h7
  have h8 : 2 * (9 * (encForestFOMC I).length + 3 * I.param + 12) + 1 =
      18 * (encForestFOMC I).length + (6 * I.param + 25) := by ring
  rw [h8] at h1
  omega

private theorem forestFOMCToBinCSPTDAlg_pl (sig : RelSig) :
    ComputableInPL (forestFOMCToBinCSPTDAlg sig) encForestFOMC encBinCSPTD
      ForestFOMCInstance.param := by
  let B : ForestFOMCInstance → ℕ := fun I => I.param + Nat.log2 (encForestFOMC I).length
  have hlogB : ∀ I : ForestFOMCInstance, Nat.log2 (encForestFOMC I).length ≤ 1 * (B I + 1) :=
    fun I => by dsimp only [B]; omega
  have hgraph_log : ComputableInLogSpace
      (fun I : ForestFOMCInstance =>
        (⟨(fomcUniqueVIdx I).map fun i => I.struct.univ.getD i 0,
          (fomcUniqueVIdx I).flatMap fun i =>
            (List.range (depthInStructIdx I.struct i)).map fun step =>
              (I.struct.univ.getD
                ((parentStructIdx I.struct)^[min (step + 1) I.struct.univ.length]
                  (min i I.struct.univ.length)) 0,
                I.struct.univ.getD i 0)⟩ : Cslib.Complexity.Graph))
      encForestFOMC encGraph :=
    (ComputableInLogSpace.pair logSpace_fomcUniqueV logSpace_fomcEdges).congr fun _ => rfl
  obtain ⟨Cg, dg, hg_poly⟩ := hgraph_log.polyBounded_length.exists_le
  have hlogG : ∀ I : ForestFOMCInstance,
      Nat.log2 (encGraph (fomcMainAlg I).csp.graph).length ≤
        (Nat.log2 Cg + 3 * dg + 3) * (B I + 1) := by
    intro I
    have h1 := hg_poly I
    have h2 : Nat.log2 (encGraph (fomcMainAlg I).csp.graph).length ≤
        Nat.log2 Cg + Nat.log2 (((encForestFOMC I).length + 1) ^ dg) + 2 :=
      (log2_mono_l h1).trans (log2_mul_le_l Cg (((encForestFOMC I).length + 1) ^ dg))
    have h3 := log2_pow_le_l ((encForestFOMC I).length + 1) dg
    have h4 := log2_add_le_l (encForestFOMC I).length 1
    have hlog1 : Nat.log2 1 = 0 := by decide
    rw [hlog1] at h4
    have h5 : dg * (Nat.log2 ((encForestFOMC I).length + 1) + 2) ≤
        dg * (Nat.log2 (encForestFOMC I).length + 3) :=
      Nat.mul_le_mul_left dg (by omega)
    have h6 : dg * (Nat.log2 (encForestFOMC I).length + 3) ≤
        3 * dg * (B I + 1) := by
      dsimp only [B]
      have : 3 * dg * (I.param + Nat.log2 (encForestFOMC I).length + 1) =
          dg * (Nat.log2 (encForestFOMC I).length + 3) +
          dg * (3 * I.param + 2 * Nat.log2 (encForestFOMC I).length) := by ring
      omega
    have h7 : Nat.log2 Cg ≤ Nat.log2 Cg * (B I + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h8 : (Nat.log2 Cg + 3 * dg + 3) * (B I + 1) =
        Nat.log2 Cg * (B I + 1) + 3 * dg * (B I + 1) + 3 * (B I + 1) := by ring
    omega
  have hforest_log : ComputableInLogSpace
      (fun I : ForestFOMCInstance =>
        (⟨(fomcUniqueVIdx I).map fun i =>
            (I.struct.univ.getD i 0, I.struct.univ.getD (parentStructIdx I.struct i) 0),
          I.sentence.blocks⟩ : ElimForestData))
      encForestFOMC encElimForestData :=
    (ComputableInLogSpace.pair logSpace_fomcParents
      (ComputableInLogSpace.unaryToBinary
        (logSpace_sentBlocks.comp logSpace_instSent))).congr fun _ => rfl
  obtain ⟨tg, cg, htg⟩ := hgraph_log
  obtain ⟨tfg, cfg, htfg⟩ := its_frame (B := B)
    (htg.mono (fun _ => le_rfl) fun I => Nat.mul_le_mul_left cg (by dsimp only [B]; omega))
    hlogB hlogG
  obtain ⟨td, cd, htd⟩ := its_fomcDomainsAlg
  obtain ⟨tfd, cfd, htfd⟩ := its_frame (B := B)
    (htd.mono (fun _ => le_rfl) fun I => Nat.mul_le_mul_left cd (by dsimp only [B]; omega))
    hlogB log2_domains_len_le
  obtain ⟨tc, cc, htc⟩ := its_fomcConstraintsAlg
  have htc' : ComputableInTimeAndSpace fomcConstraintsAlg encForestFOMC
      (encList (encPair (encPair encNat encNat) (encPair encNat encNat))) tc
      fun I => cc * (B I + 1) :=
    htc.mono (fun _ => le_rfl) fun I => Nat.mul_le_mul_left cc (by dsimp only [B]; omega)
  obtain ⟨tdc, cdc, htdc⟩ := its_append htfd htc'
    (encOut := encPair (encList (encPair encNat encNat))
      (encList (encPair (encPair encNat encNat) (encPair encNat encNat))))
    (g := fun I => (fomcDomainsAlg I, fomcConstraintsAlg I))
    fun I => by simp [encPair_apply, encBits_apply]
  obtain ⟨tcsp, ccsp, htcsp⟩ := its_append htfg htdc
    (encOut := encBinCSP)
    (g := fun I => (fomcMainAlg I).csp)
    fun I => by simp [encBinCSP_eq, encPair_apply, encBits_apply, fomcMainAlg]
  have hlogCSP : ∀ I : ForestFOMCInstance,
      Nat.log2 (encBinCSP (fomcMainAlg I).csp).length ≤
        (Nat.log2 Cg + 3 * dg + 100) * (B I + 1) := by
    intro I
    change Nat.log2 (encPair encGraph
      (encPair (encList (encPair encNat encNat))
        (encList (encPair (encPair encNat encNat) (encPair encNat encNat))))
      ((fomcMainAlg I).csp.graph, (fomcDomainsAlg I, fomcConstraintsAlg I))).length ≤ _
    rw [length_encPair, length_encPair]
    have h1 := log2_add_le_l (2 * (encGraph (fomcMainAlg I).csp.graph).length + 1)
      (2 * (encList (encPair encNat encNat) (fomcDomainsAlg I)).length + 1 +
        (encList (encPair (encPair encNat encNat) (encPair encNat encNat))
          (fomcConstraintsAlg I)).length)
    have h2 := log2_add_le_l (2 * (encList (encPair encNat encNat) (fomcDomainsAlg I)).length + 1)
      (encList (encPair (encPair encNat encNat) (encPair encNat encNat))
        (fomcConstraintsAlg I)).length
    have h3 := log2_const_mul_add_le 2 (encGraph (fomcMainAlg I).csp.graph).length 1
    have h4 := log2_const_mul_add_le 2 (encList (encPair encNat encNat) (fomcDomainsAlg I)).length 1
    have hlog2 : Nat.log2 2 = 1 := by decide
    rw [hlog2] at h3 h4
    have hG := hlogG I
    have hD := log2_domains_len_le I
    have hC := log2_constraints_len_le I
    dsimp only [B] at hG ⊢
    have : (Nat.log2 Cg + 3 * dg + 100) * (I.param + Nat.log2 (encForestFOMC I).length + 1) =
        (Nat.log2 Cg + 3 * dg + 3) * (I.param + Nat.log2 (encForestFOMC I).length + 1) +
        97 * (I.param + Nat.log2 (encForestFOMC I).length + 1) := by ring
    omega
  obtain ⟨tfcsp, cfcsp, htfcsp⟩ := its_frame (B := B) htcsp hlogB hlogCSP
  obtain ⟨tf, cf, htf⟩ := hforest_log
  have htf' : ComputableInTimeAndSpace (fun I => (fomcMainAlg I).forest) encForestFOMC
      encElimForestData tf fun I => cf * (B I + 1) :=
    htf.mono (fun _ => le_rfl) fun I => Nat.mul_le_mul_left cf (by dsimp only [B]; omega)
  obtain ⟨tmain, cmain, hmain⟩ := its_append htfcsp htf'
    (encOut := encBinCSPTD) (g := fomcMainAlg)
    fun I => by simp [encBinCSPTD_eq, encPair_apply, encBits_apply]
  have hbad_log : ComputableInLogSpace
      (fun I : ForestFOMCInstance =>
        !checkForestShaped sig I.struct || !checkGuidedValid sig I.sentence)
      encForestFOMC encBool :=
    (ComputableInLogSpace.of_finite (encIn := encPair encBool encBool) (encMid := encBool)
      (fun p : Bool × Bool => !p.1 || !p.2)).comp
      (ComputableInLogSpace.pair
        ((logSpace_checkForestShaped sig).comp logSpace_instStruct)
        ((logSpace_checkGuidedValid sig).comp logSpace_instSent))
  have hbad_sp : ComputableInSpace
      (fun I : ForestFOMCInstance =>
        !checkForestShaped sig I.struct || !checkGuidedValid sig I.sentence)
      encForestFOMC encBool B :=
    inSpace_of_logSpace hbad_log hlogB (cout := 1) fun _ => by simp [encBool_apply]
  have hk0_log : ComputableInLogSpace
      (fun I : ForestFOMCInstance => I.sentence.blocks == 0) encForestFOMC encBool :=
    (ComputableInLogSpace.unaryEq (logSpace_sentBlocks.comp logSpace_instSent)
      (ComputableInLogSpace.const (encMid := encUnary) 0)).congr_fun fun _ =>
      Bool.eq_iff_iff.2 (by simp)
  have hk0_sp : ComputableInSpace
      (fun I : ForestFOMCInstance => I.sentence.blocks == 0) encForestFOMC encBool B :=
    inSpace_of_logSpace hk0_log hlogB (cout := 1) fun _ => by simp [encBool_apply]
  have hU0_log : ComputableInLogSpace
      (fun I : ForestFOMCInstance => I.struct.univ.isEmpty) encForestFOMC encBool :=
    (ComputableInLogSpace.unaryEq
      (ComputableInLogSpace.listLength.comp (logSpace_structUniv.comp logSpace_instStruct))
      (ComputableInLogSpace.const (encMid := encUnary) 0)).congr_fun fun I =>
      Bool.eq_iff_iff.2 (by simp)
  have hU0_sp : ComputableInSpace
      (fun I : ForestFOMCInstance => I.struct.univ.isEmpty) encForestFOMC encBool B :=
    inSpace_of_logSpace hU0_log hlogB (cout := 1) fun _ => by simp [encBool_apply]
  have hclosed_sp : ComputableInSpace
      (fun I : ForestFOMCInstance => evalClosedSentence I.struct I.sentence.matrix.toTokens)
      encForestFOMC encBool B := by
    obtain ⟨t, c, htm, hlen⟩ := inSpace_evalClosedSentence
    refine ⟨t, 2 * c, htm.mono (fun _ => le_rfl) fun I => ?_, fun I => (hlen I).trans ?_⟩
    · dsimp only [B]
      rw [show 2 * c * (I.param + Nat.log2 (encForestFOMC I).length + 1) =
        c * (2 * (I.param + Nat.log2 (encForestFOMC I).length + 1)) by ring]
      exact Nat.mul_le_mul_left c (by omega)
    · dsimp only [B]
      rw [show 2 * c * (I.param + Nat.log2 (encForestFOMC I).length + 1) =
        c * (2 * (I.param + Nat.log2 (encForestFOMC I).length + 1)) by ring]
      exact Nat.mul_le_mul_left c (by omega)
  obtain ⟨tyes, cyes, hyes, _⟩ := ComputableInSpace.budget_const
    (encIn := encForestFOMC) (encB := encBinCSPTD) (Bs := B) yesBinCSPTD
  obtain ⟨tno, cno, hno, _⟩ := ComputableInSpace.budget_const
    (encIn := encForestFOMC) (encB := encBinCSPTD) (Bs := B) noBinCSPTD
  obtain ⟨tU0, cU0, hU0_its, _⟩ := hU0_sp
  obtain ⟨tcl, ccl, hcl_its, _⟩ := hclosed_sp
  obtain ⟨tk0, ck0, hk0_its, _⟩ := hk0_sp
  obtain ⟨tbd, cbd, hbd_its, _⟩ := hbad_sp
  obtain ⟨t1, c1, h1⟩ := its_ite hU0_its hyes hmain
  obtain ⟨t2, c2, h2⟩ := its_ite hcl_its hyes hno
  obtain ⟨t3, c3, h3⟩ := its_ite hk0_its h2 h1
  obtain ⟨t4, c4, h4⟩ := its_ite hbd_its hno h3
  refine ⟨t4, fun k => c4 * (k + 1), c4,
    (ComputableNat.const c4).mul (ComputableNat.id.add (ComputableNat.const 1)), ?_⟩
  refine h4.mono (fun _ => le_rfl) fun I => ?_
  dsimp only [B]
  have : c4 * (I.param + Nat.log2 (encForestFOMC I).length + 1) ≤
      c4 * (I.param + 1) + c4 * (Nat.log2 (encForestFOMC I).length + 1) := by nlinarith
  exact this

public section

/-- `forestFOMCToBinCSPTD sig` is computable in parameterized logarithmic space (`ComputableInPL`)
for every forest binary signature `sig`. -/
theorem forestFOMCToBinCSPTD_pl {sig : RelSig} (hsig : IsForestBinarySig sig) :
    ComputableInPL (forestFOMCToBinCSPTD sig) encForestFOMC encBinCSPTD
      ForestFOMCInstance.param :=
  (forestFOMCToBinCSPTDAlg_pl sig).congr_fun fun I => (forestFOMCToBinCSPTDAlg_eq hsig I).symm

/-- Direction `(2) ⇒ (1)` of Theorem `thm:logic-characterization`: for every forest binary
signature `sig`, `ForestFOMC sig` belongs to `XSLP`. -/
theorem forestFOMC_mem_XSLP {sig : RelSig} (hsig : IsForestBinarySig sig) :
    ForestFOMC sig ∈ XSLP encForestFOMC ForestFOMCInstance.param :=
  ⟨forestFOMCToBinCSPTD sig, fun k => k, ComputableNat.id,
    forestFOMCToBinCSPTD_pl hsig,
    forestFOMCToBinCSPTD_param_le sig,
    fun I => (forestFOMCToBinCSPTD_mem_iff hsig I).symm⟩

/-- **Theorem `thm:logic-characterization`** (`arXiv:2208.12543`, Section 4.2, lines 751–757):
for every forest binary signature `sig`, first-order model checking of `∀∃`-guided sentences on
forest-shaped `sig`-structures (`ForestFOMC sig`, parameterized by `|φ|`) belongs to `XSLP`,
and there exists a fixed forest binary signature `sig₅` (`[2, 1, 2, 2, 1]`) for which
`ForestFOMC sig₅` is `XSLP`-complete under `pl`-reductions. -/
theorem thm_logic_characterization :
    (∀ sig : RelSig, IsForestBinarySig sig →
      ForestFOMC sig ∈ XSLP encForestFOMC ForestFOMCInstance.param) ∧
    (IsForestBinarySig sig₅ ∧
      XSLPComplete encForestFOMC ForestFOMCInstance.param (ForestFOMC sig₅)) :=
  ⟨fun _ hsig => forestFOMC_mem_XSLP hsig,
    isForestBinarySig_sig₅,
    forestFOMC_mem_XSLP isForestBinarySig_sig₅,
    binCSPTD_plReducible_forestFOMC⟩

end

end Papers.arxiv_2208_12543
