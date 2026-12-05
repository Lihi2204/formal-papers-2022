module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Reflections in an
   octagonal mirror maze", arXiv:2206.11413, https://arxiv.org/abs/2206.11413. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11413.IntervalExchangePolyTimeSteps
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Size
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Tape Turing Machine Polynomial-Time Computability for Iterated IETs (Lemma 2)

This module completes the formal multi-tape Turing-machine polynomial-time computability proofs
(`Turing.MultiTapeTM.ComputableInPolyTime`) for `completeIETIterate` and `solvePartialIET`
(**Lemma 2**, `lem:partial-alg`).

## Main results

* `Papers.arxiv_2206_11413.completeIETIterate_polyTime`: multi-tape TM polynomial-time
  computability of `completeIETIterate`.
* `Papers.arxiv_2206_11413.solvePartialIET_polyTime`: multi-tape TM polynomial-time
  computability of `solvePartialIET` (**Lemma 2**).
-/

namespace Papers.arxiv_2206_11413

open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

public section

/-! ### Bit-Length Bounds & Polynomial-Time `completeIETIterate` -/

/-- Uniform bound predicate for every `MoveFrame` pushed onto `st.stack`. -/
private def MoveFrameBounded (m M W : ℕ) : MoveFrame → Prop
  | .move1 bands R wA =>
    bands.length ≤ m ∧ R ≤ M ∧ wA ≤ W ∧
    ∀ b ∈ bands, b.srcStart ≤ M ∧ b.tgtStart ≤ M ∧ b.len ≤ M ∧ b.weight ≤ W
  | .move2 cut S q wB => cut ≤ M ∧ S ≤ M ∧ q ≤ M ∧ q * S ≤ M ∧ wB ≤ W ∧ 1 ≤ wB
  | .move3 bands =>
    bands.length ≤ m ∧
    ∀ b ∈ bands, b.srcStart ≤ M ∧ b.tgtStart ≤ M ∧ b.len ≤ M ∧ b.weight ≤ W

private theorem ietForwardStep_frame_bounds {M₀ : ℕ} {bands₀ : List WeightedBand} {x₀ K₀ : ℕ}
    (hv₀ : IsValidWeightedIET M₀ bands₀) (hx₀ : x₀ < M₀) (n : ℕ) :
    let init : AdvanceState :=
      { bands := bands₀, rangeLen := M₀, pos := x₀, budget := K₀, done := false, stack := [] }
    ∀ fr ∈ (ietForwardStep^[n] init).stack,
      MoveFrameBounded bands₀.length M₀ (totalWeight bands₀) fr := by
  intro init
  induction n with
  | zero => intro fr hfr; simp [init] at hfr
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    set st := ietForwardStep^[k] init
    have hinv0 : ForwardInv M₀ bands₀ x₀ K₀ init :=
      ⟨hv₀, le_refl M₀, le_refl bands₀.length, le_refl _, Or.inr hx₀,
        fun h => by dsimp only [init] at h; omega, fun h => by simp [init] at h, rfl⟩
    obtain ⟨hinv, _⟩ := ietForwardStep_iterate_spec hinv0 k
    have hbnds := ietForwardStep_iterate_bounds hv₀ (K := K₀) hx₀ k
    intro fr hfr
    rw [ietForwardStep_eq] at hfr
    by_cases hdone : (st.done || decide (st.rangeLen = 0)) = true
    · simp only [hdone, ite_true] at hfr; exact ih fr hfr
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte] at hfr
      have hM_pos : 0 < st.rangeLen := by
        by_contra h0
        have hrz : st.rangeLen = 0 := by omega
        simp [hrz] at hdone
      cases hsrc : findRightSrc st.rangeLen st.bands with
      | none => rw [hsrc] at hfr; exact ih fr hfr
      | some bA =>
        cases htgt : findRightTgt st.rangeLen st.bands with
        | none => rw [hsrc, htgt] at hfr; exact ih fr hfr
        | some bB =>
          rw [hsrc, htgt] at hfr
          dsimp only at hfr
          obtain ⟨bA', hbA_mem, hsrc', _, _⟩ := findRightSrc_spec hinv.valid hM_pos
          change findRightSrc st.rangeLen st.bands = some bA' at hsrc'
          rw [hsrc] at hsrc'; cases hsrc'
          obtain ⟨bB', hbB_mem, htgt', _, _⟩ := findRightTgt_spec hinv.valid hM_pos
          change findRightTgt st.rangeLen st.bands = some bB' at htgt'
          rw [htgt] at htgt'; cases htgt'
          have hbA_b := hbnds.2.2.2.2.1 bA hbA_mem
          have hbB_b := hbnds.2.2.2.2.1 bB hbB_mem
          have hrl_le : st.rangeLen ≤ M₀ := hbnds.1
          have hwB_pos : 1 ≤ bB.weight := hinv.valid.weight_pos bB hbB_mem
          have hm1 : MoveFrameBounded bands₀.length M₀ (totalWeight bands₀)
              (.move1 st.bands (st.rangeLen - (bA.tgtStart + bA.len)) bA.weight) :=
            ⟨hbnds.2.1, by omega, hbA_b.2.2.2, hbnds.2.2.2.2.1⟩
          have hm2 : MoveFrameBounded bands₀.length M₀ (totalWeight bands₀)
              (.move2 (st.rangeLen -
                (bB.len / (st.rangeLen - (bB.srcStart + bB.len))) *
                  (st.rangeLen - (bB.srcStart + bB.len)))
                (st.rangeLen - (bB.srcStart + bB.len))
                (bB.len / (st.rangeLen - (bB.srcStart + bB.len))) bB.weight) :=
            ⟨by omega, by omega, (Nat.div_le_self _ _).trans hbB_b.2.2.1,
              le_trans (Nat.div_mul_le_self _ _) hbB_b.2.2.1, hbB_b.2.2.2, hwB_pos⟩
          have hm3 : MoveFrameBounded bands₀.length M₀ (totalWeight bands₀) (.move3 st.bands) :=
            ⟨hbnds.2.1, hbnds.2.2.2.2.1⟩
          by_cases h0 : bA.tgtStart + bA.len = st.rangeLen
          · simp only [h0, ↓reduceIte] at hfr
            by_cases hc : st.rangeLen - bA.len ≤ st.pos <;>
              simp only [hc, ↓reduceIte] at hfr <;> exact ih fr hfr
          · simp only [h0, ↓reduceIte] at hfr
            by_cases h1 : st.rangeLen - (bA.tgtStart + bA.len) ≤ bA.len
            · simp only [h1, ↓reduceIte] at hfr
              set R := st.rangeLen - (bA.tgtStart + bA.len)
              set cut := st.rangeLen - bA.len / R * R
              by_cases hc : cut ≤ st.pos
              · simp only [hc, ↓reduceIte] at hfr
                by_cases hbud : st.budget < (1 + (st.pos - cut) / R) * bA.weight
                · simp only [hbud, ↓reduceIte] at hfr; exact ih fr hfr
                · simp only [hbud, ↓reduceIte] at hfr
                  rcases List.mem_cons.mp hfr with rfl | htail
                  · exact hm1
                  · exact ih fr htail
              · simp only [hc, ↓reduceIte] at hfr
                rcases List.mem_cons.mp hfr with rfl | htail
                · exact hm1
                · exact ih fr htail
            · simp only [h1, ↓reduceIte] at hfr
              by_cases h2 : st.rangeLen - (bB.srcStart + bB.len) ≤ bB.len
              · simp only [h2, ↓reduceIte] at hfr
                by_cases hc : st.rangeLen -
                    (bB.len / (st.rangeLen - (bB.srcStart + bB.len))) *
                      (st.rangeLen - (bB.srcStart + bB.len)) ≤ st.pos
                · simp only [hc, ↓reduceIte] at hfr
                  generalize htrip : (if st.pos < st.rangeLen - (st.rangeLen - (bB.srcStart +
                    bB.len))
                    then _ else (st.pos, st.budget, false)) = trip at hfr
                  rcases trip with ⟨x', K', stopped⟩
                  dsimp only at hfr
                  by_cases hst : stopped = true
                  · simp only [hst, ite_true] at hfr; exact ih fr hfr
                  · simp only [hst, Bool.false_eq_true, ↓reduceIte] at hfr
                    by_cases hbud : K' < (weightedStep st.bands x').2
                    · simp only [hbud, ↓reduceIte] at hfr; exact ih fr hfr
                    · simp only [hbud, ↓reduceIte] at hfr
                      rcases List.mem_cons.mp hfr with rfl | htail
                      · exact hm2
                      · exact ih fr htail
                · simp only [hc, ↓reduceIte] at hfr
                  rcases List.mem_cons.mp hfr with rfl | htail
                  · exact hm2
                  · exact ih fr htail
              · simp only [h2, ↓reduceIte] at hfr
                by_cases h3 : bB.len ≤ bA.len
                · simp only [h3, ↓reduceIte] at hfr
                  by_cases hc : st.rangeLen - bA.len ≤ st.pos
                  · simp only [hc, ↓reduceIte] at hfr
                    by_cases hbud : st.budget < bA.weight
                    · simp only [hbud, ↓reduceIte] at hfr; exact ih fr hfr
                    · simp only [hbud, ↓reduceIte] at hfr
                      rcases List.mem_cons.mp hfr with rfl | htail
                      · exact hm3
                      · exact ih fr htail
                  · simp only [hc, ↓reduceIte] at hfr
                    rcases List.mem_cons.mp hfr with rfl | htail
                    · exact hm3
                    · exact ih fr htail
                · simp only [h3, ↓reduceIte] at hfr
                  by_cases hc : st.rangeLen - bB.len ≤ st.pos
                  · simp only [hc, ↓reduceIte] at hfr
                    by_cases hbud : st.budget < (weightedStep st.bands st.pos).2
                    · simp only [hbud, ↓reduceIte] at hfr; exact ih fr hfr
                    · simp only [hbud, ↓reduceIte] at hfr
                      rcases List.mem_cons.mp hfr with rfl | htail
                      · exact hm3
                      · exact ih fr htail
                  · simp only [hc, ↓reduceIte] at hfr
                    rcases List.mem_cons.mp hfr with rfl | htail
                    · exact hm3
                    · exact ih fr htail

private theorem length_encWeightedBand_le (b : WeightedBand) {M W : ℕ}
    (hs : b.srcStart ≤ M) (ht : b.tgtStart ≤ M) (hl : b.len ≤ M) (hw : b.weight ≤ W) :
    (encWeightedBand b).length ≤ 10 * (Nat.log2 M + Nat.log2 W + 2) := by
  have h1 := length_encNat_le_log2 hs
  have h2 := length_encNat_le_log2 ht
  have h3 := length_encNat_le_log2 hl
  have h4 := length_encNat_le_log2 hw
  rw [encWeightedBand_apply]
  simp only [length_encPair]; omega

private theorem length_encMoveFrame_le {m M W : ℕ} {fr : MoveFrame}
    (hfr : MoveFrameBounded m M W fr) :
    (encMoveFrame fr).length ≤
      (m + 1) * (60 * (Nat.log2 M + Nat.log2 W + 2)) + 100 := by
  set B := 10 * (Nat.log2 M + Nat.log2 W + 2)
  rw [encMoveFrame_apply]
  cases fr with
  | move1 bands R wA =>
    obtain ⟨hlen, hR, hwA, hbnds⟩ := hfr
    have hlist : (encList encWeightedBand bands).length ≤ bands.length * (2 * B + 1) :=
      length_encList_le encWeightedBand bands fun b hb =>
        length_encWeightedBand_le b (hbnds b hb).1 (hbnds b hb).2.1
          (hbnds b hb).2.2.1 (hbnds b hb).2.2.2
    have hmul : bands.length * (2 * B + 1) ≤ m * (2 * B + 1) := Nat.mul_le_mul_right _ hlen
    have h1 := length_encNat_le_log2 hR
    have h2 := length_encNat_le_log2 hwA
    have h0 : (encNat 0).length = 0 := by rw [encNat_apply]; rfl
    simp only [moveFrameToTuple_move1, length_encPair, encBool_apply, List.length_singleton, h0]
    dsimp only [B] at hlist hmul
    nlinarith
  | move2 cut S q wB =>
    obtain ⟨hcut, hS, hq, _, hwB, _⟩ := hfr
    have h1 := length_encNat_le_log2 hcut
    have h2 := length_encNat_le_log2 hS
    have h3 := length_encNat_le_log2 hq
    have h4 := length_encNat_le_log2 hwB
    have hnil : (encList encWeightedBand []).length = 0 := rfl
    simp only [moveFrameToTuple_move2, length_encPair, encBool_apply, List.length_singleton, hnil]
    nlinarith
  | move3 bands =>
    obtain ⟨hlen, hbnds⟩ := hfr
    have hlist : (encList encWeightedBand bands).length ≤ bands.length * (2 * B + 1) :=
      length_encList_le encWeightedBand bands fun b hb =>
        length_encWeightedBand_le b (hbnds b hb).1 (hbnds b hb).2.1
          (hbnds b hb).2.2.1 (hbnds b hb).2.2.2
    have hmul : bands.length * (2 * B + 1) ≤ m * (2 * B + 1) := Nat.mul_le_mul_right _ hlen
    have h0 : (encNat 0).length = 0 := by rw [encNat_apply]; rfl
    simp only [moveFrameToTuple_move3, length_encPair, encBool_apply, List.length_singleton, h0]
    dsimp only [B] at hlist hmul
    nlinarith

private theorem totalWeight_map_toWeighted_complete (μ : CompleteIET) :
    totalWeight (μ.bands.map Band.toWeighted) = μ.rangeLen := by
  have hmap : (μ.bands.map Band.toWeighted).map (fun b => b.len * b.weight) =
      μ.bands.map Band.len := by
    rw [List.map_map]; apply List.map_congr_left; intro b _; simp [Band.toWeighted_mk]
  change ((μ.bands.map Band.toWeighted).map fun b => b.len * b.weight).sum = μ.rangeLen
  rw [hmap]
  have hpart : (Finset.univ : Finset (Fin μ.bands.length)).biUnion
      (fun i => Finset.Ico μ.bands[i].srcStart (μ.bands[i].srcStart + μ.bands[i].len)) =
      Finset.range μ.rangeLen := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Ico, Finset.mem_range]
    constructor
    · rintro ⟨i, hx1, hx2⟩
      have hle := μ.src_le _ (List.getElem_mem i.2)
      simp only [Fin.getElem_fin] at hx1 hx2
      omega
    · intro hx
      obtain ⟨b, hb, hbx⟩ := μ.src_cover x hx
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
      rw [Band.inSrc_iff] at hbx
      exact ⟨⟨k, hk⟩, hbx.1, hbx.2⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin μ.bands.length)) :
      Set (Fin μ.bands.length))
      (fun i : Fin μ.bands.length =>
        Finset.Ico μ.bands[i].srcStart (μ.bands[i].srcStart + μ.bands[i].len)) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxi hxj
    rw [Finset.mem_Ico] at hxi hxj
    exact μ.src_disjoint i j hij x ⟨(Band.inSrc_iff _ _).mpr hxi, (Band.inSrc_iff _ _).mpr hxj⟩
  have hcard := congrArg Finset.card hpart
  rw [Finset.card_biUnion hdisj, Finset.card_range] at hcard
  have hsum : (μ.bands.map Band.len).sum =
      ∑ i : Fin μ.bands.length,
        (Finset.Ico μ.bands[i].srcStart (μ.bands[i].srcStart + μ.bands[i].len)).card := by
    rw [← List.sum_ofFn]
    have hof : List.ofFn (fun i : Fin μ.bands.length =>
        (Finset.Ico μ.bands[i].srcStart (μ.bands[i].srcStart + μ.bands[i].len)).card) =
        μ.bands.map Band.len := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp [Nat.card_Ico]
    rw [hof]
  rw [hsum, hcard]

private theorem log2_le_length_encNat (n : ℕ) : Nat.log2 n ≤ (encNat n).length := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  cases n with
  | zero => simp [Nat.log2]
  | succ m =>
    have h1 : (m + 1).log2 < (m + 1).size :=
      Nat.lt_size.mpr (Nat.log2_self_le (Nat.succ_ne_zero m))
    omega

private theorem ietFuel_polyTime_complete :
    ComputableInPolyTime (fun q : CompleteIETQuery => ietFuel q.iet.bands.length q.iet.rangeLen)
      encCompleteIETQuery encUnary := by
  have hqUnpack : ComputableInPolyTime (fun q : CompleteIETQuery => ((q.iet, q.start), q.steps))
      encCompleteIETQuery (encPair (encPair encCompleteIET encNat) encNat) :=
    .of_eq fun q => (encCompleteIETQuery_apply q).symm
  have hietUnpack : ComputableInPolyTime (fun μ : CompleteIET => (μ.rangeLen, μ.bands))
      encCompleteIET (encPair encNat (encList encBand)) :=
    .of_eq fun μ => (encCompleteIET_apply μ).symm
  have hiet : ComputableInPolyTime (fun q : CompleteIETQuery => q.iet)
      encCompleteIETQuery encCompleteIET :=
    ((fst encCompleteIET encNat).comp (fst _ _)).comp hqUnpack
  have hM : ComputableInPolyTime (fun q : CompleteIETQuery => q.iet.rangeLen)
      encCompleteIETQuery encNat :=
    ((fst encNat (encList encBand)).comp hietUnpack).comp hiet
  have hbs : ComputableInPolyTime (fun q : CompleteIETQuery => q.iet.bands)
      encCompleteIETQuery (encList encBand) :=
    ((snd encNat (encList encBand)).comp hietUnpack).comp hiet
  have hm : ComputableInPolyTime (fun q : CompleteIETQuery => q.iet.bands.length)
      encCompleteIETQuery encUnary := (listLength_unary encBand).comp hbs
  have hlog : ComputableInPolyTime (fun q : CompleteIETQuery => Nat.log 2 q.iet.rangeLen)
      encCompleteIETQuery encUnary := binary_log_two.comp hM
  exact unary_add'
    (unary_add' hm (unary_mul' (unary_mul' (const 2) hm) (unary_add' hlog (const 1))))
    (const 1)

private theorem ietUnwindStep_bound {m M : ℕ} {acc : ℕ × ℕ} {fr : MoveFrame}
    (hfr : MoveFrameBounded m M M fr) :
    (ietUnwindStep acc fr).1 ≤ acc.1 + M ∧ (ietUnwindStep acc fr).2 ≤ acc.2 := by
  have hwstep_le : ∀ (bs : List WeightedBand) (x : ℕ),
      (∀ b ∈ bs, b.tgtStart ≤ M) → (weightedStep bs x).1 ≤ x + M := by
    intro bs x hbs
    induction bs with
    | nil => simp [weightedStep_nil]
    | cons b rest ih =>
      simp only [weightedStep_cons]
      split_ifs
      · have := hbs b List.mem_cons_self; dsimp only; omega
      · exact ih fun c hc => hbs c (List.mem_cons_of_mem _ hc)
  cases fr with
  | move1 bands R wA =>
    obtain ⟨_, _, _, hbnds⟩ := hfr
    have hp := hwstep_le bands acc.1 fun b hb => (hbnds b hb).2.1
    simp only [ietUnwindStep_move1]
    split_ifs
    · exact ⟨by omega, le_refl _⟩
    · refine ⟨by dsimp only; omega, ?_⟩
      dsimp only
      by_cases hw0 : wA = 0
      · subst hw0; simp
      · exact le_trans (Nat.mod_le _ _) (Nat.sub_le _ _)
  | move2 cut S q wB =>
    obtain ⟨_, _, _, hqS, _, hwB⟩ := hfr
    simp only [ietUnwindStep_move2]
    split_ifs with h1 h2
    · have hdiv : acc.2 / wB ≤ q := by
        have hlt : acc.2 < q * wB := h2
        have hle : acc.2 / wB * wB ≤ acc.2 := Nat.div_mul_le_self _ _
        have hlt2 : acc.2 / wB * wB < q * wB := lt_of_le_of_lt hle hlt
        exact Nat.le_of_lt (lt_of_mul_lt_mul_right hlt2 (Nat.zero_le _))
      have hmul : (acc.2 / wB) * S ≤ q * S := Nat.mul_le_mul_right S hdiv
      exact ⟨by dsimp only; omega, by dsimp only; exact Nat.mod_le _ _⟩
    · exact ⟨by dsimp only; omega, by dsimp only; exact Nat.sub_le _ _⟩
    · exact ⟨by omega, le_refl _⟩
  | move3 bands =>
    obtain ⟨_, hbnds⟩ := hfr
    have hp := hwstep_le bands acc.1 fun b hb => (hbnds b hb).2.1
    simp only [ietUnwindStep_move3]
    split_ifs
    · exact ⟨by omega, le_refl _⟩
    · exact ⟨hp, Nat.sub_le _ _⟩

private theorem ietForwardStep_pos_le {M : ℕ} {bands : List WeightedBand} {x₀ K : ℕ}
    (hv : IsValidWeightedIET M bands) (hx₀ : x₀ < M) (t : ℕ) :
    (ietForwardStep^[t] (AdvanceState.mk bands M x₀ K false [])).pos ≤ M := by
  induction t with
  | zero => exact le_of_lt hx₀
  | succ r ihr =>
    have hr := (ietForwardStep_iterate_bounds hv (K := K) hx₀ (r + 1)).2.2.2.2.2.1
    rcases hr with hr0 | hrlt
    · rw [Function.iterate_succ_apply']
      set s := ietForwardStep^[r] (AdvanceState.mk bands M x₀ K false [])
      have hs_b := ietForwardStep_iterate_bounds hv (K := K) hx₀ r
      have hinv0 : ForwardInv M bands x₀ K (AdvanceState.mk bands M x₀ K false []) :=
        ⟨hv, le_refl _, le_refl _, le_refl _, Or.inr hx₀,
          fun h => by dsimp only at h; omega, fun h => by simp at h, rfl⟩
      have hs_v := (ietForwardStep_iterate_spec hinv0 r).1.valid
      have hws : ∀ x ≤ M, (weightedStep s.bands x).1 ≤ M := by
        intro x hxM
        by_cases hxr : x < s.rangeLen
        · obtain ⟨idx, hidx, _⟩ := hs_v.src_part x hxr
          have hstep := weightedStep_eq_of_mem hs_v hidx
          have hle := hs_v.tgt_le _ (List.getElem_mem idx.2)
          have hsrc_le := hs_b.1
          rw [hstep]; dsimp only
          have hidx' := (WeightedBand.inSrc_iff _ _).mp hidx
          simp only [Fin.getElem_fin] at hle hidx' ⊢
          omega
        · have hnone : ∀ b ∈ s.bands, ¬ (b.srcStart ≤ x ∧ x < b.srcStart + b.len) := by
            intro b hb ⟨_, h2⟩
            have hle := hs_v.src_le b hb
            dsimp only [s] at hxr ⊢
            omega
          have hident : ∀ bs : List WeightedBand,
              (∀ b ∈ bs, ¬ (b.srcStart ≤ x ∧ x < b.srcStart + b.len)) →
              (weightedStep bs x).1 = x := by
            intro bs hbs_n
            induction bs with
            | nil => rfl
            | cons c cs ihc =>
              simp only [weightedStep_cons, hbs_n c List.mem_cons_self, ↓reduceIte]
              exact ihc fun d hd => hbs_n d (List.mem_cons_of_mem _ hd)
          rw [hident s.bands hnone]; exact hxM
      rw [ietForwardStep_eq]
      by_cases hd : (s.done || decide (s.rangeLen = 0)) = true
      · simp only [hd, ite_true]; exact ihr
      · simp only [hd, Bool.false_eq_true, ↓reduceIte]
        have hM_pos : 0 < s.rangeLen := by
          by_contra h0
          have hrz : s.rangeLen = 0 := by omega
          simp [hrz] at hd
        cases hsrc : findRightSrc s.rangeLen s.bands with
        | none => exact ihr
        | some bA =>
          cases htgt : findRightTgt s.rangeLen s.bands with
          | none => exact ihr
          | some bB =>
            dsimp only
            obtain ⟨bA', hbA_mem, hsrc', hbA_end, _⟩ := findRightSrc_spec hs_v hM_pos
            change findRightSrc s.rangeLen s.bands = some bA' at hsrc'
            rw [hsrc] at hsrc'; cases hsrc'
            obtain ⟨bB', hbB_mem, htgt', _, _⟩ := findRightTgt_spec hs_v hM_pos
            change findRightTgt s.rangeLen s.bands = some bB' at htgt'
            rw [htgt] at htgt'; cases htgt'
            have hrl_le : s.rangeLen ≤ M := hs_b.1
            have hpos_le_M : s.pos ≤ M := ihr
            by_cases h0 : bA.tgtStart + bA.len = s.rangeLen
            · simp only [h0, ↓reduceIte]
              by_cases hc : s.rangeLen - bA.len ≤ s.pos <;> simp only [hc, ↓reduceIte] <;> exact ihr
            · simp only [h0, ↓reduceIte]
              by_cases h1 : s.rangeLen - (bA.tgtStart + bA.len) ≤ bA.len
              · simp only [h1, ↓reduceIte]
                set R := s.rangeLen - (bA.tgtStart + bA.len)
                set cut := s.rangeLen - bA.len / R * R
                by_cases hc : cut ≤ s.pos
                · simp only [hc, ↓reduceIte]
                  by_cases hbud : s.budget < (1 + (s.pos - cut) / R) * bA.weight <;>
                    simp only [hbud, ↓reduceIte] <;> omega
                · simp only [hc, ↓reduceIte]; exact ihr
              · simp only [h1, ↓reduceIte]
                by_cases h2 : s.rangeLen - (bB.srcStart + bB.len) ≤ bB.len
                · simp only [h2, ↓reduceIte]
                  by_cases hc : s.rangeLen -
                      (bB.len / (s.rangeLen - (bB.srcStart + bB.len))) *
                        (s.rangeLen - (bB.srcStart + bB.len)) ≤ s.pos
                  · simp only [hc, ↓reduceIte]
                    set S := s.rangeLen - (bB.srcStart + bB.len)
                    have htrip_le :
                        (if s.pos < s.rangeLen - S then
                          let stp := 1 + (s.rangeLen - S - 1 - s.pos) / S
                          if s.budget < stp * bB.weight then
                            (s.pos + (s.budget / bB.weight) * S, s.budget % bB.weight, true)
                          else (s.pos + stp * S, s.budget - stp * bB.weight, false)
                        else (s.pos, s.budget, false)).1 ≤ M := by
                      by_cases hlt : s.pos < s.rangeLen - S
                      · simp only [hlt, ↓reduceIte]
                        have hstp_le :
                            s.pos + (1 + (s.rangeLen - S - 1 - s.pos) / S) * S ≤ M := by
                          by_cases hS0 : S = 0
                          · rw [hS0]
                            simp only [tsub_zero, Nat.div_zero, add_zero, mul_zero]; exact ihr
                          · have hdm := Nat.div_mul_le_self (s.rangeLen - S - 1 - s.pos) S
                            rw [add_mul, one_mul]; omega
                        by_cases hbud : s.budget <
                            (1 + (s.rangeLen - S - 1 - s.pos) / S) * bB.weight
                        · simp only [hbud, ↓reduceIte]
                          have hwB_pos : 0 < bB.weight := hs_v.weight_pos bB hbB_mem
                          have hdiv : s.budget / bB.weight ≤
                              1 + (s.rangeLen - S - 1 - s.pos) / S := by
                            have h1' := Nat.div_mul_le_self s.budget bB.weight
                            have h2' : s.budget / bB.weight * bB.weight <
                                (1 + (s.rangeLen - S - 1 - s.pos) / S) * bB.weight :=
                              lt_of_le_of_lt h1' hbud
                            exact Nat.le_of_lt (lt_of_mul_lt_mul_right h2' (Nat.zero_le _))
                          have hmul := Nat.mul_le_mul_right S hdiv
                          omega
                        · simp only [hbud, ↓reduceIte]; exact hstp_le
                      · simp only [hlt, ↓reduceIte]; exact ihr
                    generalize hteq : (if s.pos < s.rangeLen - S then _ else _) = trip
                    rw [hteq] at htrip_le
                    rcases trip with ⟨x', K', stopped⟩
                    dsimp only at htrip_le ⊢
                    by_cases hst : stopped = true
                    · simp only [hst, ite_true]; exact htrip_le
                    · simp only [hst, Bool.false_eq_true, ↓reduceIte]
                      by_cases hbud : K' < (weightedStep s.bands x').2
                      · simp only [hbud, ↓reduceIte]; exact htrip_le
                      · simp only [hbud, ↓reduceIte]; exact hws x' htrip_le
                  · simp only [hc, ↓reduceIte]; exact ihr
                · simp only [h2, ↓reduceIte]
                  by_cases h3 : bB.len ≤ bA.len
                  · simp only [h3, ↓reduceIte]
                    by_cases hc : s.rangeLen - bA.len ≤ s.pos
                    · simp only [hc, ↓reduceIte]
                      by_cases hbud : s.budget < bA.weight
                      · simp only [hbud, ↓reduceIte]; exact ihr
                      · simp only [hbud, ↓reduceIte]
                        have hsrcA := hs_v.src_le bA hbA_mem
                        have htgtA := hs_v.tgt_le bA hbA_mem
                        have hpos_r : s.pos < s.rangeLen := by
                          have hdisj : s.rangeLen = 0 ∨ s.pos < s.rangeLen := hs_b.2.2.2.2.2.1
                          rcases hdisj with h0' | hlt'
                          · omega
                          · exact hlt'
                        omega
                    · simp only [hc, ↓reduceIte]; exact ihr
                  · simp only [h3, ↓reduceIte]
                    by_cases hc : s.rangeLen - bB.len ≤ s.pos
                    · simp only [hc, ↓reduceIte]
                      by_cases hbud : s.budget < (weightedStep s.bands s.pos).2
                      · simp only [hbud, ↓reduceIte]; exact ihr
                      · simp only [hbud, ↓reduceIte]; exact hws s.pos ihr
                    · simp only [hc, ↓reduceIte]; exact ihr
    · exact le_of_lt (lt_of_lt_of_le hrlt (ietForwardStep_iterate_bounds hv (K := K) hx₀ (r + 1)).1)

/-- **Multi-Tape TM Polynomial-Time Computability of `completeIETIterate`**. -/
theorem completeIETIterate_polyTime :
    ComputableInPolyTime (fun q : CompleteIETQuery => completeIETIterate q.iet q.start q.steps)
      encCompleteIETQuery encNat := by
  have hqUnpack : ComputableInPolyTime (fun q : CompleteIETQuery => ((q.iet, q.start), q.steps))
      encCompleteIETQuery (encPair (encPair encCompleteIET encNat) encNat) :=
    .of_eq fun q => (encCompleteIETQuery_apply q).symm
  have hietUnpack : ComputableInPolyTime (fun μ : CompleteIET => (μ.rangeLen, μ.bands))
      encCompleteIET (encPair encNat (encList encBand)) :=
    .of_eq fun μ => (encCompleteIET_apply μ).symm
  have hiet : ComputableInPolyTime (fun q : CompleteIETQuery => q.iet)
      encCompleteIETQuery encCompleteIET :=
    ((fst encCompleteIET encNat).comp (fst _ _)).comp hqUnpack
  have hM : ComputableInPolyTime (fun q : CompleteIETQuery => q.iet.rangeLen)
      encCompleteIETQuery encNat :=
    ((fst encNat (encList encBand)).comp hietUnpack).comp hiet
  have hbs : ComputableInPolyTime (fun q : CompleteIETQuery => q.iet.bands)
      encCompleteIETQuery (encList encBand) :=
    ((snd encNat (encList encBand)).comp hietUnpack).comp hiet
  have hwbs : ComputableInPolyTime (fun q : CompleteIETQuery => q.iet.bands.map Band.toWeighted)
      encCompleteIETQuery (encList encWeightedBand) :=
    (ComputableInPolyTime.map band_toWeighted_polyTime).comp hbs
  have hx : ComputableInPolyTime (fun q : CompleteIETQuery => q.start)
      encCompleteIETQuery encNat :=
    ((snd encCompleteIET encNat).comp (fst _ _)).comp hqUnpack
  have hK : ComputableInPolyTime (fun q : CompleteIETQuery => q.steps)
      encCompleteIETQuery encNat :=
    (snd (encPair encCompleteIET encNat) encNat).comp hqUnpack
  have hinit : ComputableInPolyTime
      (fun q : CompleteIETQuery =>
        AdvanceState.mk (q.iet.bands.map Band.toWeighted) q.iet.rangeLen q.start q.steps false [])
      encCompleteIETQuery encAdvanceState :=
    advState_mk_polyTime hwbs hM hx hK (const false) (const [])
  have hcount : ComputableInPolyTime
      (fun q : CompleteIETQuery => ietFuel (q.iet.bands.map Band.toWeighted).length q.iet.rangeLen)
      encCompleteIETQuery encUnary := by
    have heq : (fun q : CompleteIETQuery =>
        ietFuel (q.iet.bands.map Band.toWeighted).length q.iet.rangeLen) =
        fun q => ietFuel q.iet.bands.length q.iet.rangeLen := by
      funext q; simp
    rw [heq]; exact ietFuel_polyTime_complete
  -- Polynomial size bound for intermediate `AdvanceState` encodings
  let sizeFn : CompleteIETQuery → ℕ :=
    fun q => 10000 * ((encCompleteIETQuery q).length + 1) ^ 4
  have hsize_poly : PolyBounded (fun q => (encCompleteIETQuery q).length) sizeFn :=
    PolyBounded.of_forall_le 10000 4 (fun _ => le_refl _)
  have hfwd := iterate_spec (encIn := encCompleteIETQuery) (encState := encAdvanceState)
    (count := fun q => ietFuel (q.iet.bands.map Band.toWeighted).length q.iet.rangeLen)
    (init := fun q => AdvanceState.mk (q.iet.bands.map Band.toWeighted) q.iet.rangeLen
      q.start q.steps false [])
    (step := ietForwardStep)
    hcount hinit ietForwardStep_polyTime
    (invariant := fun q i st =>
      st = ietForwardStep^[i] (AdvanceState.mk (q.iet.bands.map Band.toWeighted) q.iet.rangeLen
        q.start q.steps false []))
    (fun _ => rfl)
    (fun _ i st _ h => by rw [Function.iterate_succ_apply', h])
    hsize_poly
    (fun q i st hi hst => by
      subst hst
      set M := q.iet.rangeLen
      set m := q.iet.bands.length
      set K := q.steps
      set L := (encCompleteIETQuery q).length
      have hM_len : (encNat M).length ≤ L := by
        have h1 := length_le_encPair_left (encPair encCompleteIET encNat) encNat
          ((q.iet, q.start), q.steps)
        have h2 := length_le_encPair_left encCompleteIET encNat (q.iet, q.start)
        have h3 := length_le_encPair_left encNat (encList encBand) (q.iet.rangeLen, q.iet.bands)
        rw [← encCompleteIETQuery_apply] at h1
        rw [← encCompleteIET_apply] at h3
        exact le_trans h3 (le_trans h2 h1)
      have hm_le : m ≤ L := by
        have h1 := length_le_encPair_left (encPair encCompleteIET encNat) encNat
          ((q.iet, q.start), q.steps)
        have h2 := length_le_encPair_left encCompleteIET encNat (q.iet, q.start)
        have h3 := length_le_encPair_right encNat (encList encBand) (q.iet.rangeLen, q.iet.bands)
        have h4 := SizedListEncoding.length_le (encA := encBand) (encL := encList encBand)
          q.iet.bands
        rw [← encCompleteIETQuery_apply] at h1
        rw [← encCompleteIET_apply] at h3
        exact le_trans h4 (le_trans h3 (le_trans h2 h1))
      have hK_len : (encNat K).length ≤ L := by
        have h1 := length_le_encPair_right (encPair encCompleteIET encNat) encNat
          ((q.iet, q.start), q.steps)
        rwa [← encCompleteIETQuery_apply] at h1
      have hlogM : Nat.log2 M ≤ L := le_trans (log2_le_length_encNat M) hM_len
      have hlogK : Nat.log2 K ≤ L := le_trans (log2_le_length_encNat K) hK_len
      have hlog2_eq : Nat.log 2 M ≤ Nat.log2 M := by
        cases M with
        | zero => simp
        | succ n =>
          rw [Nat.log2_eq_log_two]
      have hfuel_le : ietFuel (q.iet.bands.map Band.toWeighted).length M ≤ 3 * (L + 1) ^ 2 := by
        simp only [ietFuel_eq, List.length_map]
        have h1 : m * (Nat.log 2 M + 1) ≤ (L + 1) * (L + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        nlinarith
      have hi_le : i ≤ 3 * (L + 1) ^ 2 := le_trans hi hfuel_le
      have hv := q.iet.isValidWeightedIET
      have hw_eq := totalWeight_map_toWeighted_complete q.iet
      have hbnds := ietForwardStep_iterate_bounds hv (K := K) q.start_lt i
      rw [hw_eq, List.length_map] at hbnds
      have hfrs := ietForwardStep_frame_bounds hv (K₀ := K) q.start_lt i
      rw [hw_eq, List.length_map] at hfrs
      set cur := ietForwardStep^[i] (AdvanceState.mk (q.iet.bands.map Band.toWeighted) M
        q.start K false [])
      have hcur_pos : cur.pos ≤ M := ietForwardStep_pos_le hv q.start_lt i
      have hbands_len : (encList encWeightedBand cur.bands).length ≤
          m * (2 * (10 * (Nat.log2 M + Nat.log2 M + 2)) + 1) := by
        have h1 := length_encList_le encWeightedBand cur.bands fun b hb =>
          length_encWeightedBand_le b (hbnds.2.2.2.2.1 b hb).1 (hbnds.2.2.2.2.1 b hb).2.1
            (hbnds.2.2.2.2.1 b hb).2.2.1 (hbnds.2.2.2.2.1 b hb).2.2.2
        exact le_trans h1 (Nat.mul_le_mul_right _ hbnds.2.1)
      have hstk_len : (encList encMoveFrame cur.stack).length ≤
          i * (2 * ((m + 1) * (60 * (Nat.log2 M + Nat.log2 M + 2)) + 100) + 1) := by
        have h1 := length_encList_le encMoveFrame cur.stack fun fr hfr =>
          length_encMoveFrame_le (hfrs fr hfr)
        exact le_trans h1 (Nat.mul_le_mul_right _ hbnds.2.2.2.1)
      have hrl_len := length_encNat_le_log2 hbnds.1
      have hpos_len := length_encNat_le_log2 hcur_pos
      have hbud_len := length_encNat_le_log2 hbnds.2.2.2.2.2.2
      rw [encAdvanceState_apply]
      simp only [length_encPair, encBool_apply, List.length_singleton, sizeFn]
      have hpow1 : (L + 1) ^ 2 ≤ (L + 1) ^ 4 :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hpow2 : (L + 1) ^ 3 ≤ (L + 1) ^ 4 :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hbands_le2 : (encList encWeightedBand cur.bands).length ≤ 60 * (L + 1) ^ 2 := by
        have h1 : m * (2 * (10 * (Nat.log2 M + Nat.log2 M + 2)) + 1) ≤
            (L + 1) * (45 * (L + 1)) := Nat.mul_le_mul (by omega) (by omega)
        nlinarith
      have hstk_elem : 2 * ((m + 1) * (60 * (Nat.log2 M + Nat.log2 M + 2)) + 100) + 1 ≤
          450 * (L + 1) ^ 2 := by
        have h1 : (m + 1) * (60 * (Nat.log2 M + Nat.log2 M + 2)) ≤
            (L + 1) * (120 * (L + 1)) := Nat.mul_le_mul (by omega) (by omega)
        nlinarith
      have hstk_le2 : (encList encMoveFrame cur.stack).length ≤ 1350 * (L + 1) ^ 4 := by
        have h1 : i * (2 * ((m + 1) * (60 * (Nat.log2 M + Nat.log2 M + 2)) + 100) + 1) ≤
            (3 * (L + 1) ^ 2) * (450 * (L + 1) ^ 2) := Nat.mul_le_mul hi_le hstk_elem
        have h2 : (3 * (L + 1) ^ 2) * (450 * (L + 1) ^ 2) = 1350 * (L + 1) ^ 4 := by ring
        omega
      nlinarith)
  -- Unwind phase via `foldl_spec`
  have hunw := foldl_spec (encIn := encCompleteIETQuery) (encA := encMoveFrame)
    (encB := encPair encNat encNat)
    (list := fun q => (ietForwardStep^[ietFuel (q.iet.bands.map Band.toWeighted).length
      q.iet.rangeLen] (AdvanceState.mk (q.iet.bands.map Band.toWeighted) q.iet.rangeLen
        q.start q.steps false [])).stack)
    (init := fun q =>
      let st := ietForwardStep^[ietFuel (q.iet.bands.map Band.toWeighted).length q.iet.rangeLen]
        (AdvanceState.mk (q.iet.bands.map Band.toWeighted) q.iet.rangeLen q.start q.steps false [])
      (st.pos, st.budget))
    (step := ietUnwindStep)
    (advState_stack_polyTime.comp hfwd.1)
    ((advState_pos_polyTime.comp hfwd.1).prod (advState_budget_polyTime.comp hfwd.1))
    ietUnwindStep_polyTime
    (invariant := fun q k acc =>
      acc.1 ≤ (k.length + 1) * q.iet.rangeLen ∧ acc.2 ≤ q.steps)
    (fun q => by
      set M := q.iet.rangeLen
      have hv := q.iet.isValidWeightedIET
      have hbnds := ietForwardStep_iterate_bounds hv (K := q.steps) q.start_lt
        (ietFuel (q.iet.bands.map Band.toWeighted).length M)
      refine ⟨?_, hbnds.2.2.2.2.2.2⟩
      simp only [List.length_nil, zero_add, one_mul]
      exact ietForwardStep_pos_le hv q.start_lt _)
    (fun q k acc fr hfr hinv => by
      have hv := q.iet.isValidWeightedIET
      have hw_eq := totalWeight_map_toWeighted_complete q.iet
      have hfr_mem : fr ∈ (ietForwardStep^[ietFuel (q.iet.bands.map Band.toWeighted).length
          q.iet.rangeLen] (AdvanceState.mk (q.iet.bands.map Band.toWeighted) q.iet.rangeLen
            q.start q.steps false [])).stack :=
        hfr.subset (List.mem_append_right _ List.mem_cons_self)
      have hfrs := ietForwardStep_frame_bounds hv (K₀ := q.steps) q.start_lt
        (ietFuel (q.iet.bands.map Band.toWeighted).length q.iet.rangeLen) fr hfr_mem
      rw [hw_eq, List.length_map] at hfrs
      obtain ⟨h1, h2⟩ := ietUnwindStep_bound (acc := acc) hfrs
      simp only [List.length_append, List.length_singleton]
      exact ⟨by nlinarith, le_trans h2 hinv.2⟩)
    (size := fun q => 20 * ((encCompleteIETQuery q).length + 1) + 20)
    (((PolyBounded.const 20).mul (PolyBounded.self.add (PolyBounded.const 1))).add
      (PolyBounded.const 20))
    (fun q k acc hk hinv => by
      set L := (encCompleteIETQuery q).length
      set M := q.iet.rangeLen
      have hM_len : (encNat M).length ≤ L := by
        have h1 := length_le_encPair_left (encPair encCompleteIET encNat) encNat
          ((q.iet, q.start), q.steps)
        have h2 := length_le_encPair_left encCompleteIET encNat (q.iet, q.start)
        have h3 := length_le_encPair_left encNat (encList encBand) (q.iet.rangeLen, q.iet.bands)
        rw [← encCompleteIETQuery_apply] at h1
        rw [← encCompleteIET_apply] at h3
        exact le_trans h3 (le_trans h2 h1)
      have hK_len : (encNat q.steps).length ≤ L := by
        have h1 := length_le_encPair_right (encPair encCompleteIET encNat) encNat
          ((q.iet, q.start), q.steps)
        rwa [← encCompleteIETQuery_apply] at h1
      have hm_le : q.iet.bands.length ≤ L := by
        have h1 := length_le_encPair_left (encPair encCompleteIET encNat) encNat
          ((q.iet, q.start), q.steps)
        have h2 := length_le_encPair_left encCompleteIET encNat (q.iet, q.start)
        have h3 := length_le_encPair_right encNat (encList encBand) (q.iet.rangeLen, q.iet.bands)
        have h4 := SizedListEncoding.length_le (encA := encBand) (encL := encList encBand)
          q.iet.bands
        rw [← encCompleteIETQuery_apply] at h1
        rw [← encCompleteIET_apply] at h3
        exact le_trans h4 (le_trans h3 (le_trans h2 h1))
      have hlogM : Nat.log2 M ≤ L := le_trans (log2_le_length_encNat M) hM_len
      have hlogK : Nat.log2 q.steps ≤ L := le_trans (log2_le_length_encNat q.steps) hK_len
      have hlog2_eq : Nat.log 2 M ≤ Nat.log2 M := by
        cases M with | zero => simp | succ n => rw [Nat.log2_eq_log_two]
      have hfuel_le : ietFuel (q.iet.bands.map Band.toWeighted).length M ≤ 3 * (L + 1) ^ 2 := by
        simp only [ietFuel_eq, List.length_map]
        have h1 : q.iet.bands.length * (Nat.log 2 M + 1) ≤ (L + 1) * (L + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        nlinarith
      have hstk_le : (ietForwardStep^[ietFuel (q.iet.bands.map Band.toWeighted).length M]
          (AdvanceState.mk (q.iet.bands.map Band.toWeighted) M
            q.start q.steps false [])).stack.length ≤
          3 * (L + 1) ^ 2 :=
        le_trans (ietForwardStep_iterate_bounds q.iet.isValidWeightedIET (K := q.steps)
          q.start_lt _).2.2.2.1 hfuel_le
      have hk_len : k.length ≤ 3 * (L + 1) ^ 2 := le_trans hk.length_le hstk_le
      have hk_le : k.length + 1 ≤ 4 * (L + 1) ^ 2 := by
        have : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow 2 (L + 1) (by omega)
        omega
      have hM_lt : M < 2 ^ (L + 1) := by
        have h1 := Nat.lt_pow_succ_log_self (b := 2) (by omega) M
        have h2 : Nat.log 2 M + 1 ≤ L + 1 := by omega
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) h2)
      have hk_lt : k.length + 1 < 2 ^ (2 * L + 4) := by
        have hlin : ∀ t : ℕ, 4 * (t + 1) ^ 2 < 2 ^ (2 * t + 4) := by
          intro t
          induction t with
          | zero => norm_num
          | succ r ihr =>
            have hpow : 2 ^ (2 * (r + 1) + 4) = 4 * 2 ^ (2 * r + 4) := by
              rw [show 2 * (r + 1) + 4 = 2 * r + 4 + 2 by omega, pow_add]; norm_num; ring
            have heq1 : (r + 1 + 1) ^ 2 = r * r + 4 * r + 4 := by ring
            have heq2 : 4 * (r + 1) ^ 2 = 4 * (r * r) + 8 * r + 4 := by ring
            have hsq : (r + 1 + 1) ^ 2 ≤ 4 * (r + 1) ^ 2 := by rw [heq1, heq2]; omega
            rw [hpow]; omega
        exact lt_of_le_of_lt hk_le (hlin L)
      have hacc1_lt : acc.1 < 2 ^ (3 * L + 5) := by
        have hmul : (k.length + 1) * M < 2 ^ (2 * L + 4) * 2 ^ (L + 1) := by
          by_cases hM0 : M = 0
          · rw [hM0, mul_zero]; positivity
          · exact Nat.mul_lt_mul'' hk_lt hM_lt
        have hpow : 2 ^ (2 * L + 4) * 2 ^ (L + 1) = 2 ^ (3 * L + 5) := by
          rw [← pow_add]; congr 1; omega
        omega
      have hlen1 : (encNat acc.1).length ≤ 3 * L + 5 :=
        length_encNat_le_of_lt_two_pow hacc1_lt
      have hlen2 : (encNat acc.2).length ≤ L + 1 :=
        le_trans (length_encNat_le_log2 hinv.2) (by omega)
      simp only [length_encPair]
      omega)
  exact hunw.1.fst'

/-! ### Polynomial-Time Completion & `solvePartialIET` (Lemma 2) -/

private theorem sortIntervals_eq_insertionSort (l : List (ℕ × ℕ)) :
    sortIntervals l = l.insertionSort (fun a b => a.1 ≤ b.1) := by
  induction l with
  | nil => simp [sortIntervals_nil]
  | cons a as ih =>
    simp only [sortIntervals_cons, List.insertionSort_cons, ih]
    generalize as.insertionSort (fun x y => x.1 ≤ y.1) = xs
    induction xs with
    | nil => simp [insertInterval_nil]
    | cons h t iht =>
      simp only [insertInterval_cons, List.orderedInsert_cons]
      split_ifs
      · rfl
      · rw [iht]

private theorem sortIntervals_perm (l : List (ℕ × ℕ)) : (sortIntervals l).Perm l := by
  rw [sortIntervals_eq_insertionSort]
  exact List.perm_insertionSort _ l

private theorem sortIntervals_polyTime :
    ComputableInPolyTime sortIntervals
      (encList (encPair encNat encNat)) (encList (encPair encNat encNat)) := by
  have heq : sortIntervals = fun l : List (ℕ × ℕ) => l.insertionSort (fun a b => a.1 ≤ b.1) := by
    funext l; exact sortIntervals_eq_insertionSort l
  rw [heq]
  refine insertionSortWithInput (encIn := encList (encPair encNat encNat))
    (encA := encPair encNat encNat) (r := fun _ a b => a.1 ≤ b.1) id' ?_
  exact binary_le'
    ((fst encNat encNat).comp ((snd _ _).comp (fst _ _)))
    ((fst encNat encNat).comp (snd _ _))

private theorem extractGapsAux_eq_foldl (cur M : ℕ) (l : List (ℕ × ℕ)) :
    extractGapsAux cur M l =
      let res := l.foldl
        (fun (st : ℕ × List (ℕ × ℕ)) (iv : ℕ × ℕ) =>
          (iv.1 + iv.2, if st.1 < iv.1 then (st.1, iv.1 - st.1) :: st.2 else st.2))
        (cur, [])
      (if res.1 < M then (res.1, M - res.1) :: res.2 else res.2).reverse := by
  have hgen : ∀ (acc : List (ℕ × ℕ)) (c : ℕ) (xs : List (ℕ × ℕ)),
      let res := xs.foldl
        (fun (st : ℕ × List (ℕ × ℕ)) (iv : ℕ × ℕ) =>
          (iv.1 + iv.2, if st.1 < iv.1 then (st.1, iv.1 - st.1) :: st.2 else st.2))
        (c, acc)
      (if res.1 < M then (res.1, M - res.1) :: res.2 else res.2).reverse =
        acc.reverse ++ extractGapsAux c M xs := by
    intro acc c xs
    induction xs generalizing acc c with
    | nil =>
      simp only [List.foldl_nil, extractGapsAux_nil]
      by_cases hc : c < M <;> simp [hc]
    | cons iv rest ih =>
      rcases iv with ⟨s, len⟩
      simp only [List.foldl_cons, extractGapsAux_cons]
      by_cases hcs : c < s
      · simp only [hcs, ↓reduceIte]
        have h1 := ih ((c, s - c) :: acc) (s + len)
        simpa [List.append_assoc] using h1
      · simp only [hcs, ↓reduceIte]
        exact ih acc (s + len)
  simpa using (hgen [] cur l).symm

private theorem lt_two_pow_of_encNat_length_le {n B : ℕ} (h : (encNat n).length ≤ B) :
    n < 2 ^ B := by
  rw [encNat_apply, Nat.size_eq_bits_len] at h
  exact lt_of_lt_of_le (Nat.lt_size_self n) (Nat.pow_le_pow_right (by omega) h)

private theorem extractGaps_polyTime :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => extractGaps p.1 p.2)
      (encPair encNat (encList (encPair encNat encNat))) (encList (encPair encNat encNat)) := by
  set encI := encPair encNat (encList (encPair encNat encNat))
  set encS := encPair encNat (encList (encPair encNat encNat))
  have hsorted : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => sortIntervals p.2)
      encI (encList (encPair encNat encNat)) :=
    sortIntervals_polyTime.comp (snd _ _)
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) =>
        (q.2.1 + q.2.2, if q.1.1 < q.2.1 then (q.1.1, q.2.1 - q.1.1) :: q.1.2 else q.1.2))
      (encPair encS (encPair encNat encNat)) encS := by
    have hc : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => q.1.1)
        (encPair encS (encPair encNat encNat)) encNat :=
      (fst encNat (encList (encPair encNat encNat))).comp (fst encS (encPair encNat encNat))
    have hacc : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => q.1.2)
        (encPair encS (encPair encNat encNat)) (encList (encPair encNat encNat)) :=
      (snd encNat (encList (encPair encNat encNat))).comp (fst encS (encPair encNat encNat))
    have hs : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => q.2.1)
        (encPair encS (encPair encNat encNat)) encNat :=
      (fst encNat encNat).comp (snd encS (encPair encNat encNat))
    have hl : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => q.2.2)
        (encPair encS (encPair encNat encNat)) encNat :=
      (snd encNat encNat).comp (snd encS (encPair encNat encNat))
    exact (binary_add' hs hl).prod
      (ite_decide (binary_lt' hc hs) (cons' (hc.prod (binary_sub' hs hc)) hacc) hacc)
  have hfold := foldl_spec (encIn := encI) (encA := encPair encNat encNat) (encB := encS)
    (list := fun p => sortIntervals p.2)
    (init := fun _ => (0, ([] : List (ℕ × ℕ))))
    (step := fun st iv =>
      (iv.1 + iv.2, if st.1 < iv.1 then (st.1, iv.1 - st.1) :: st.2 else st.2))
    hsorted (const (0, [])) hstep
    (invariant := fun p k st =>
      st.2.length ≤ k.length ∧
      (st.1 = 0 ∨ ∃ iv ∈ p.2, st.1 = iv.1 + iv.2) ∧
      ∀ g ∈ st.2, (g.1 = 0 ∨ ∃ iv ∈ p.2, g.1 = iv.1 + iv.2) ∧ ∃ iv ∈ p.2, g.2 ≤ iv.1)
    (fun _ => ⟨le_refl _, Or.inl rfl, fun _ h => by cases h⟩)
    (fun p k st iv hiv hinv => by
      have hiv_s : iv ∈ sortIntervals p.2 := hiv.subset (List.mem_append_right _ List.mem_cons_self)
      have hiv' : iv ∈ p.2 := (sortIntervals_perm p.2).mem_iff.mp hiv_s
      refine ⟨?_, Or.inr ⟨iv, hiv', rfl⟩, ?_⟩
      · simp only [List.length_append, List.length_singleton]
        split_ifs
        · simp only [List.length_cons]; omega
        · omega
      · intro g hg
        split_ifs at hg
        · rcases List.mem_cons.mp hg with rfl | htail
          · exact ⟨hinv.2.1, ⟨iv, hiv', Nat.sub_le _ _⟩⟩
          · exact hinv.2.2 g htail
        · exact hinv.2.2 g hg)
    (size := fun p => 100 * ((encI p).length + 1) ^ 2)
    (PolyBounded.of_forall_le 100 2 (fun _ => le_refl _))
    (fun p k st hk hinv => by
      set L := (encI p).length
      have hlist_len : (encList (encPair encNat encNat) p.2).length ≤ L :=
        length_le_encPair_right encNat (encList (encPair encNat encNat)) p
      have hnat_bound : ∀ iv ∈ p.2, (encNat iv.1).length ≤ L ∧ (encNat iv.2).length ≤ L := by
        intro iv hiv
        have h1 := SizedListEncoding.length_elem_le (encA := encPair encNat encNat)
          (encL := encList (encPair encNat encNat)) p.2 iv hiv
        have h2 := length_le_encPair_left encNat encNat iv
        have h3 := length_le_encPair_right encNat encNat iv
        exact ⟨le_trans h2 (le_trans h1 hlist_len), le_trans h3 (le_trans h1 hlist_len)⟩
      have hadd_len : ∀ a b : ℕ, (encNat a).length ≤ L → (encNat b).length ≤ L →
          (encNat (a + b)).length ≤ L + 1 := by
        intro a b ha hb
        have hlt1 : a < 2 ^ L := lt_two_pow_of_encNat_length_le ha
        have hlt2 : b < 2 ^ L := lt_two_pow_of_encNat_length_le hb
        have hsum : a + b < 2 ^ (L + 1) := by rw [pow_succ]; omega
        exact length_encNat_le_of_lt_two_pow hsum
      have h0len : (encNat 0).length = 0 := by rw [encNat_apply]; rfl
      have hst1 : (encNat st.1).length ≤ L + 1 := by
        rcases hinv.2.1 with h0 | ⟨iv, hiv, heq⟩
        · rw [h0, h0len]; omega
        · rw [heq]; exact hadd_len _ _ (hnat_bound iv hiv).1 (hnat_bound iv hiv).2
      have hk_le : k.length ≤ L := by
        have h0 : k.length ≤ (sortIntervals p.2).length := hk.length_le
        have h1 : (sortIntervals p.2).length = p.2.length := (sortIntervals_perm p.2).length_eq
        have h2 := SizedListEncoding.length_le (encA := encPair encNat encNat)
          (encL := encList (encPair encNat encNat)) p.2
        omega
      have hst2_elem : ∀ g ∈ st.2, (encPair encNat encNat g).length ≤ 3 * (L + 1) + 1 := by
        intro g hg
        obtain ⟨hg1, ⟨iv, hiv, hg2⟩⟩ := hinv.2.2 g hg
        have hlen1 : (encNat g.1).length ≤ L + 1 := by
          rcases hg1 with h0 | ⟨iv', hiv', heq⟩
          · rw [h0, h0len]; omega
          · rw [heq]; exact hadd_len _ _ (hnat_bound iv' hiv').1 (hnat_bound iv' hiv').2
        have hlen2 : (encNat g.2).length ≤ L + 1 := by
          have := length_encNat_le_log2 hg2
          have := log2_le_length_encNat iv.1
          have := (hnat_bound iv hiv).1
          omega
        simp only [length_encPair]; omega
      have hst2_len : (encList (encPair encNat encNat) st.2).length ≤
          L * (2 * (3 * (L + 1) + 1) + 1) := by
        have h1 := length_encList_le (encPair encNat encNat) st.2 hst2_elem
        exact le_trans h1 (Nat.mul_le_mul_right _ (le_trans hinv.1 hk_le))
      dsimp only [encS]
      simp only [length_encPair]
      nlinarith)
  have hM := fst encNat (encList (encPair encNat encNat))
  have hfinal := listReverseWithInput
    (ite_decide (binary_lt' hfold.1.fst' hM)
      (cons' (hfold.1.fst'.prod (binary_sub' hM hfold.1.fst')) hfold.1.snd')
      hfold.1.snd')
  have heq : (fun p : ℕ × List (ℕ × ℕ) => extractGaps p.1 p.2) =
      fun p =>
        let res := (sortIntervals p.2).foldl
          (fun (st : ℕ × List (ℕ × ℕ)) (iv : ℕ × ℕ) =>
            (iv.1 + iv.2, if st.1 < iv.1 then (st.1, iv.1 - st.1) :: st.2 else st.2))
          (0, [])
        (if res.1 < p.1 then (res.1, p.1 - res.1) :: res.2 else res.2).reverse := by
    funext ⟨M, ivs⟩
    exact extractGapsAux_eq_foldl 0 M (sortIntervals ivs)
  rw [heq]; exact hfinal

private theorem packSrcGaps_eq_foldl (off : ℕ) (l : List (ℕ × ℕ)) :
    packSrcGaps off l =
      (l.foldl (fun (st : ℕ × List Band) (iv : ℕ × ℕ) =>
        (st.1 + iv.2, Band.mk iv.1 st.1 iv.2 :: st.2)) (off, [])).2.reverse := by
  have hgen : ∀ (acc : List Band) (o : ℕ) (xs : List (ℕ × ℕ)),
      (xs.foldl (fun (st : ℕ × List Band) (iv : ℕ × ℕ) =>
        (st.1 + iv.2, Band.mk iv.1 st.1 iv.2 :: st.2)) (o, acc)).2.reverse =
        acc.reverse ++ packSrcGaps o xs := by
    intro acc o xs
    induction xs generalizing acc o with
    | nil => simp [packSrcGaps_nil]
    | cons iv rest ih =>
      rcases iv with ⟨s, len⟩
      simpa [packSrcGaps_cons, List.append_assoc] using ih (Band.mk s o len :: acc) (o + len)
  simpa using (hgen [] off l).symm

private theorem packTgtGaps_eq_foldl (off : ℕ) (l : List (ℕ × ℕ)) :
    packTgtGaps off l =
      (l.foldl (fun (st : ℕ × List Band) (iv : ℕ × ℕ) =>
        (st.1 + iv.2, Band.mk st.1 iv.1 iv.2 :: st.2)) (off, [])).2.reverse := by
  have hgen : ∀ (acc : List Band) (o : ℕ) (xs : List (ℕ × ℕ)),
      (xs.foldl (fun (st : ℕ × List Band) (iv : ℕ × ℕ) =>
        (st.1 + iv.2, Band.mk st.1 iv.1 iv.2 :: st.2)) (o, acc)).2.reverse =
        acc.reverse ++ packTgtGaps o xs := by
    intro acc o xs
    induction xs generalizing acc o with
    | nil => simp [packTgtGaps_nil]
    | cons iv rest ih =>
      rcases iv with ⟨t, len⟩
      simpa [packTgtGaps_cons, List.append_assoc] using ih (Band.mk o t len :: acc) (o + len)
  simpa using (hgen [] off l).symm

private theorem packSrcGaps_polyTime :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => packSrcGaps p.1 p.2)
      (encPair encNat (encList (encPair encNat encNat))) (encList encBand) := by
  set encI := encPair encNat (encList (encPair encNat encNat))
  set encS := encPair encNat (encList encBand)
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × List Band) × (ℕ × ℕ) =>
        (q.1.1 + q.2.2, Band.mk q.2.1 q.1.1 q.2.2 :: q.1.2))
      (encPair encS (encPair encNat encNat)) encS := by
    have ho : ComputableInPolyTime (fun q : (ℕ × List Band) × (ℕ × ℕ) => q.1.1)
        (encPair encS (encPair encNat encNat)) encNat :=
      (fst encNat (encList encBand)).comp (fst encS (encPair encNat encNat))
    have hacc : ComputableInPolyTime (fun q : (ℕ × List Band) × (ℕ × ℕ) => q.1.2)
        (encPair encS (encPair encNat encNat)) (encList encBand) :=
      (snd encNat (encList encBand)).comp (fst encS (encPair encNat encNat))
    have hs : ComputableInPolyTime (fun q : (ℕ × List Band) × (ℕ × ℕ) => q.2.1)
        (encPair encS (encPair encNat encNat)) encNat :=
      (fst encNat encNat).comp (snd encS (encPair encNat encNat))
    have hl : ComputableInPolyTime (fun q : (ℕ × List Band) × (ℕ × ℕ) => q.2.2)
        (encPair encS (encPair encNat encNat)) encNat :=
      (snd encNat encNat).comp (snd encS (encPair encNat encNat))
    exact (binary_add' ho hl).prod (cons' (encBand_mk hs ho hl) hacc)
  have hfold := foldl_spec (encIn := encI) (encA := encPair encNat encNat) (encB := encS)
    (list := Prod.snd) (init := fun p => (p.1, ([] : List Band)))
    (step := fun st iv => (st.1 + iv.2, Band.mk iv.1 st.1 iv.2 :: st.2))
    (snd _ _) ((fst _ _).prod (const [])) hstep
    (invariant := fun p k st =>
      st.2.length ≤ k.length ∧
      st.1 ≤ p.1 + k.length * (p.2.map Prod.snd).sum ∧
      ∀ b ∈ st.2, b.tgtStart ≤ p.1 + k.length * (p.2.map Prod.snd).sum ∧
        ∃ iv ∈ p.2, b.srcStart = iv.1 ∧ b.len = iv.2)
    (fun p => ⟨le_refl _, by simp, fun _ h => by cases h⟩)
    (fun p k st iv hiv hinv => by
      have hiv_mem : iv ∈ p.2 := hiv.subset (List.mem_append_right _ List.mem_cons_self)
      have hiv_le : iv.2 ≤ (p.2.map Prod.snd).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨iv, hiv_mem, rfl⟩)
      simp only [List.length_append, List.length_singleton]
      refine ⟨by simp only [List.length_cons]; omega, by nlinarith, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | htail
      · exact ⟨by nlinarith, ⟨iv, hiv_mem, rfl, rfl⟩⟩
      · obtain ⟨ht, hrest⟩ := hinv.2.2 b htail
        exact ⟨by nlinarith, hrest⟩)
    (size := fun p => 200 * ((encI p).length + 1) ^ 2)
    (PolyBounded.of_forall_le 200 2 (fun _ => le_refl _))
    (fun p k st hk hinv => by
      set L := (encI p).length
      have hlist_len : (encList (encPair encNat encNat) p.2).length ≤ L :=
        length_le_encPair_right encNat (encList (encPair encNat encNat)) p
      have hp1_len : (encNat p.1).length ≤ L :=
        length_le_encPair_left encNat (encList (encPair encNat encNat)) p
      have hlen_le : p.2.length ≤ L :=
        le_trans (SizedListEncoding.length_le (encA := encPair encNat encNat)
          (encL := encList (encPair encNat encNat)) p.2) hlist_len
      have hnat_bound : ∀ iv ∈ p.2, (encNat iv.1).length ≤ L ∧ (encNat iv.2).length ≤ L := by
        intro iv hiv
        have h1 := SizedListEncoding.length_elem_le (encA := encPair encNat encNat)
          (encL := encList (encPair encNat encNat)) p.2 iv hiv
        exact ⟨le_trans (length_le_encPair_left _ _ iv) (le_trans h1 hlist_len),
          le_trans (length_le_encPair_right _ _ iv) (le_trans h1 hlist_len)⟩
      have hsum_lt : (p.2.map Prod.snd).sum < (L + 1) * 2 ^ L := by
        have haux : ∀ (xs : List (ℕ × ℕ)), (∀ iv ∈ xs, iv.2 < 2 ^ L) →
            (xs.map Prod.snd).sum ≤ xs.length * 2 ^ L := by
          intro xs hxs
          induction xs with
          | nil => simp
          | cons a as ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have ha := hxs a List.mem_cons_self
            have has := ih fun x hx => hxs x (List.mem_cons_of_mem _ hx)
            nlinarith
        have h1 := haux p.2 fun iv hiv => lt_two_pow_of_encNat_length_le (hnat_bound iv hiv).2
        have hpos : 0 < 2 ^ L := by positivity
        nlinarith
      have hbound_nat : ∀ v : ℕ, v ≤ p.1 + k.length * (p.2.map Prod.snd).sum →
          (encNat v).length ≤ 3 * L + 5 := by
        intro v hv
        have hp1_lt : p.1 < 2 ^ L := lt_two_pow_of_encNat_length_le hp1_len
        have hk_le : k.length ≤ L := le_trans hk.length_le hlen_le
        have hlin : ∀ t : ℕ, (t + 1) * (t + 1) + 1 < 2 ^ (2 * t + 5) := by
          intro t
          induction t with
          | zero => norm_num
          | succ r ihr =>
            have hpow : 2 ^ (2 * (r + 1) + 5) = 4 * 2 ^ (2 * r + 5) := by
              rw [show 2 * (r + 1) + 5 = 2 * r + 5 + 2 by omega, pow_add]; norm_num; ring
            rw [hpow]; nlinarith
        have hv_lt : v < 2 ^ (3 * L + 5) := by
          have h1 : k.length * (p.2.map Prod.snd).sum ≤ (L + 1) * ((L + 1) * 2 ^ L) :=
            Nat.mul_le_mul (by omega) (le_of_lt hsum_lt)
          have h2 : p.1 + k.length * (p.2.map Prod.snd).sum < ((L + 1) * (L + 1) + 1) * 2 ^ L := by
            nlinarith
          have h3 := Nat.mul_lt_mul_of_pos_right (hlin L) (by positivity : 0 < 2 ^ L)
          have hpow : 2 ^ (2 * L + 5) * 2 ^ L = 2 ^ (3 * L + 5) := by
            rw [← pow_add]; congr 1; omega
          omega
        exact length_encNat_le_of_lt_two_pow hv_lt
      have hst1_len := hbound_nat st.1 hinv.2.1
      have hband_len : ∀ b ∈ st.2, (encBand b).length ≤ 14 * (L + 1) + 20 := by
        intro b hb
        obtain ⟨ht, ⟨iv, hiv, hs_eq, hl_eq⟩⟩ := hinv.2.2 b hb
        have h1 := (hnat_bound iv hiv).1
        have h2 := hbound_nat b.tgtStart ht
        have h3 := (hnat_bound iv hiv).2
        rw [encBand_apply]
        simp only [length_encPair, hs_eq, hl_eq]; omega
      have hst2_len : (encList encBand st.2).length ≤ L * (2 * (14 * (L + 1) + 20) + 1) :=
        le_trans (length_encList_le encBand st.2 hband_len)
          (Nat.mul_le_mul_right _ (le_trans hinv.1 (le_trans hk.length_le hlen_le)))
      dsimp only [encS]
      simp only [length_encPair]; nlinarith)
  have hres := listReverseWithInput hfold.1.snd'
  have heq : (fun p : ℕ × List (ℕ × ℕ) => packSrcGaps p.1 p.2) =
      fun p => (p.2.foldl (fun (st : ℕ × List Band) (iv : ℕ × ℕ) =>
        (st.1 + iv.2, Band.mk iv.1 st.1 iv.2 :: st.2)) (p.1, [])).2.reverse := by
    funext ⟨off, l⟩; exact packSrcGaps_eq_foldl off l
  rw [heq]; exact hres

private theorem packTgtGaps_polyTime :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => packTgtGaps p.1 p.2)
      (encPair encNat (encList (encPair encNat encNat))) (encList encBand) := by
  have hflip : ComputableInPolyTime (fun b : Band => Band.mk b.tgtStart b.srcStart b.len)
      encBand encBand :=
    encBand_mk encBand_tgtStart encBand_srcStart encBand_len
  have heq : (fun p : ℕ × List (ℕ × ℕ) => packTgtGaps p.1 p.2) =
      fun p => (packSrcGaps p.1 p.2).map (fun b => Band.mk b.tgtStart b.srcStart b.len) := by
    funext ⟨off, l⟩
    induction l generalizing off with
    | nil => rfl
    | cons iv rest ih =>
      rcases iv with ⟨t, len⟩
      simp [packTgtGaps_cons, packSrcGaps_cons, ih]
  rw [heq]
  exact (ComputableInPolyTime.map hflip).comp packSrcGaps_polyTime

private theorem invEvalGapBands_eq_find? (y : ℕ) (bs : List Band) :
    invEvalGapBands y bs =
      match bs.find? (fun b => decide (b.tgtStart ≤ y ∧ y < b.tgtStart + b.len)) with
      | some b => b.invApply y
      | none => y := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [invEvalGapBands_cons, List.find?_cons]
    by_cases h : b.tgtStart ≤ y ∧ y < b.tgtStart + b.len <;> simp [h, ih]

private theorem invEvalGapBands_polyTime :
    ComputableInPolyTime (fun p : ℕ × List Band => invEvalGapBands p.1 p.2)
      (encPair encNat (encList encBand)) encNat := by
  have hfind : ComputableInPolyTime
      (fun p : ℕ × List Band =>
        p.2.find? (fun b => decide (b.tgtStart ≤ p.1 ∧ p.1 < b.tgtStart + b.len)))
      (encPair encNat (encList encBand)) (encOption encBand) := by
    refine findWithInput (snd _ _) ?_
    exact decide_and
      (binary_le' (encBand_tgtStart.comp (snd _ _)) ((fst _ _).comp (fst _ _)))
      (binary_lt' ((fst _ _).comp (fst _ _))
        (binary_add' (encBand_tgtStart.comp (snd _ _)) (encBand_len.comp (snd _ _))))
  have hbody : ComputableInPolyTime (fun p : (ℕ × List Band) × Band => p.2.invApply p.1.1)
      (encPair (encPair encNat (encList encBand)) encBand) encNat :=
    binary_add'
      (binary_sub' ((fst encNat (encList encBand)).comp (fst _ _))
        (encBand_tgtStart.comp (snd _ _)))
      (encBand_srcStart.comp (snd _ _))
  have hres := optionElimWithInput (body := fun (a : ℕ × List Band) (b : Band) => b.invApply a.1)
    hfind (fst encNat (encList encBand)) hbody
  have heq : (fun p : ℕ × List Band => invEvalGapBands p.1 p.2) =
      fun p => Option.elim
        (p.2.find? (fun b => decide (b.tgtStart ≤ p.1 ∧ p.1 < b.tgtStart + b.len)))
        p.1 (fun b => b.invApply p.1) := by
    funext ⟨y, bs⟩
    rw [invEvalGapBands_eq_find?]
    cases bs.find? (fun b => decide (b.tgtStart ≤ y ∧ y < b.tgtStart + b.len)) <;> rfl
  rw [heq]; exact hres

private theorem completePartialIET_polyTime :
    ComputableInPolyTime completePartialIET encPartialIET encCompleteIET := by
  have hfUnpack : ComputableInPolyTime (fun f : PartialIET => (f.rangeLen, f.bands))
      encPartialIET (encPair encNat (encList encBand)) :=
    .of_eq fun f => (encPartialIET_apply f).symm
  have hM : ComputableInPolyTime (fun f : PartialIET => f.rangeLen) encPartialIET encNat :=
    (fst encNat (encList encBand)).comp hfUnpack
  have hbs : ComputableInPolyTime (fun f : PartialIET => f.bands)
      encPartialIET (encList encBand) :=
    (snd encNat (encList encBand)).comp hfUnpack
  have hsum : ComputableInPolyTime (fun f : PartialIET => (f.bands.map Band.len).sum)
      encPartialIET encNat :=
    binary_sum.comp ((ComputableInPolyTime.map encBand_len).comp hbs)
  have hm : ComputableInPolyTime PartialIET.missingCount encPartialIET encNat :=
    binary_sub' hM hsum
  have hsrcIvs : ComputableInPolyTime
      (fun f : PartialIET => f.bands.map fun b => (b.srcStart, b.len))
      encPartialIET (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.map (encBand_srcStart.prod encBand_len)).comp hbs
  have htgtIvs : ComputableInPolyTime
      (fun f : PartialIET => f.bands.map fun b => (b.tgtStart, b.len))
      encPartialIET (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.map (encBand_tgtStart.prod encBand_len)).comp hbs
  have hsrcGaps := extractGaps_polyTime.comp (hM.prod hsrcIvs)
  have htgtGaps := extractGaps_polyTime.comp (hM.prod htgtIvs)
  have hpart2 := packSrcGaps_polyTime.comp (hM.prod hsrcGaps)
  have hMm := binary_mul' hM hm
  have hpart3 : ComputableInPolyTime
      (fun f : PartialIET =>
        if 0 < f.rangeLen * f.missingCount then
          [Band.mk f.rangeLen (f.rangeLen + f.missingCount) (f.rangeLen * f.missingCount)]
        else [])
      encPartialIET (encList encBand) :=
    ite_decide (binary_lt' (const 0) hMm)
      (cons' (encBand_mk hM (binary_add' hM hm) hMm) (const [])) (const [])
  have hpart4 := packTgtGaps_polyTime.comp ((binary_add' hMm hM).prod htgtGaps)
  have hcompBands : ComputableInPolyTime completePartialIETBands encPartialIET (encList encBand) :=
    listAppend' (listAppend' (listAppend' hbs hpart2) hpart3) hpart4
  have hcompRange : ComputableInPolyTime completePartialIETRange encPartialIET encNat :=
    binary_add' (binary_add' hMm hM) hm
  exact of_enc_eq (hcompRange.prod hcompBands) fun f => by
    rw [encCompleteIET_apply, completePartialIET_rangeLen, completePartialIET_bands]

/-- **Lemma 2 (`lem:partial-alg`) — Multi-Tape TM Polynomial-Time Computability**:
`solvePartialIET` is computable in polynomial time on a multi-tape Turing machine under standard
binary encodings of the partial IET `(rangeLen, bands)` and starting point `x < rangeLen`. -/
theorem solvePartialIET_polyTime :
    ComputableInPolyTime (fun q : PartialIETQuery => solvePartialIET q.iet q.start)
      encPartialIETQuery (encPair encNat encNat) := by
  have hqUnpack : ComputableInPolyTime (fun q : PartialIETQuery => (q.iet, q.start))
      encPartialIETQuery (encPair encPartialIET encNat) :=
    .of_eq fun q => (encPartialIETQuery_apply q).symm
  have hfUnpack : ComputableInPolyTime (fun f : PartialIET => (f.rangeLen, f.bands))
      encPartialIET (encPair encNat (encList encBand)) :=
    .of_eq fun f => (encPartialIET_apply f).symm
  have hf : ComputableInPolyTime (fun q : PartialIETQuery => q.iet)
      encPartialIETQuery encPartialIET :=
    (fst encPartialIET encNat).comp hqUnpack
  have hx : ComputableInPolyTime (fun q : PartialIETQuery => q.start)
      encPartialIETQuery encNat :=
    (snd encPartialIET encNat).comp hqUnpack
  have hM : ComputableInPolyTime (fun q : PartialIETQuery => q.iet.rangeLen)
      encPartialIETQuery encNat :=
    ((fst encNat (encList encBand)).comp hfUnpack).comp hf
  have hbs : ComputableInPolyTime (fun q : PartialIETQuery => q.iet.bands)
      encPartialIETQuery (encList encBand) :=
    ((snd encNat (encList encBand)).comp hfUnpack).comp hf
  have hsum : ComputableInPolyTime (fun q : PartialIETQuery => (q.iet.bands.map Band.len).sum)
      encPartialIETQuery encNat :=
    binary_sum.comp ((ComputableInPolyTime.map encBand_len).comp hbs)
  have hm : ComputableInPolyTime (fun q : PartialIETQuery => q.iet.missingCount)
      encPartialIETQuery encNat := binary_sub' hM hsum
  have hsrcIvs : ComputableInPolyTime
      (fun q : PartialIETQuery => q.iet.bands.map fun b => (b.srcStart, b.len))
      encPartialIETQuery (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.map (encBand_srcStart.prod encBand_len)).comp hbs
  have hsrcGaps := extractGaps_polyTime.comp (hM.prod hsrcIvs)
  have hpart2 := packSrcGaps_polyTime.comp (hM.prod hsrcGaps)
  let mkQ : PartialIETQuery → CompleteIETQuery := fun q =>
    CompleteIETQuery.mk (completePartialIET q.iet) q.start q.iet.rangeLen (by
      rw [completePartialIET_rangeLen]; simp only [completePartialIETRange_eq]
      have := q.start_lt; omega)
  have hcompQ : ComputableInPolyTime mkQ encPartialIETQuery encCompleteIETQuery :=
    of_enc_eq (((completePartialIET_polyTime.comp hf).prod hx).prod hM)
      (fun q => encCompleteIETQuery_apply (mkQ q))
  have hz : ComputableInPolyTime
      (fun q : PartialIETQuery =>
        (ietFastAdvance ((completePartialIETBands q.iet).map Band.toWeighted)
          (completePartialIETRange q.iet) q.start q.iet.rangeLen).1)
      encPartialIETQuery encNat := by
    have h1 := completeIETIterate_polyTime.comp hcompQ
    have heq : ((fun q : CompleteIETQuery => completeIETIterate q.iet q.start q.steps) ∘ mkQ) =
        fun q => (ietFastAdvance ((completePartialIETBands q.iet).map Band.toWeighted)
          (completePartialIETRange q.iet) q.start q.iet.rangeLen).1 := by
      funext q
      simp only [Function.comp_def, mkQ, completeIETIterate_eq, completePartialIET_bands,
        completePartialIET_rangeLen]
    rwa [heq] at h1
  have hzM := binary_sub' hz hM
  have hy' := binary_add' hM (binary_mod' hzM hm)
  have ht := binary_sub' (binary_sub' hM (const 1)) (binary_div' hzM hm)
  have hy := invEvalGapBands_polyTime.comp (hy'.prod hpart2)
  exact hy.prod ht

end

end Papers.arxiv_2206_11413

