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

public import Papers.arxiv_2208_12543.DowneyFellowsPoly
import CslibFrontier.Computability.Circuit.Depth
import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Clique
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Downey–Fellows Normalization Theorems (`W[t]`-Completeness of Normalized SAT)

This module proves the three classical Downey–Fellows completeness theorems cited in Sections 2 and
Appendix B of the source paper (`theorem:df`, `theorem:df2`, `theorem:df2even`):

* `WeightedAntiMonotoneNormSAT_wComplete` (`theorem:df2`): for every odd `t ≥ 3`,
  `WeightedAntiMonotoneNormSAT t` is `W[t]`-complete.
* `WeightedMonotoneNormSAT_wComplete` (`theorem:df2even`): for every even `t ≥ 4`,
  `WeightedMonotoneNormSAT t` is `W[t]`-complete.
* `WeightedNormSAT_wComplete` (`theorem:df`): for every `t ≥ 2`,
  `WeightedNormSAT t` is `W[t]`-complete.
-/

namespace Papers.arxiv_2208_12543

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Turing.MultiTapeTM
open Cslib.Complexity.WCS.ToClique

public section

/-! ### Lifting literals, evaluating on all-false, and expanding `DF` -/

/-- Lift a variable index `v` to `PureNormFormula k` via singleton wrappers. -/
@[expose] def pureLift : (k : ℕ) → ℕ → PureNormFormula k
  | 0, v => v
  | k + 1, v => [pureLift k v]

theorem evalPureNorm_pureLift (topAnd pos : Bool) (v : ℕ) (α : ℕ → Bool) :
    ∀ k : ℕ, evalPureNorm topAnd pos (pureLift k v) α = if pos then α v else !(α v)
  | 0 => rfl
  | k + 1 => by
    cases topAnd <;> simp [pureLift, evalPureNorm, evalPureNorm_pureLift _ pos v α k]

theorem computableInPolyTime_pureLift :
    ∀ k : ℕ, ComputableInPolyTime (pureLift k) encNat (encPureNormFormula k)
  | 0 => .id'
  | k + 1 =>
    ComputableInPolyTime.cons' (computableInPolyTime_pureLift k)
      (ComputableInPolyTime.const (encOut := encPureNormFormula (k + 1)) [])

/-- Evaluate a `SmallDNF` on the all-false assignment. -/
@[expose] def evalDNFFalse (D : SmallDNF) : Bool :=
  D.any fun term => term.all fun lit => !lit.2

/-- Evaluate a `GenNorm s` on the all-false assignment. -/
@[expose] def evalGenFalse (topAnd : Bool) : {s : ℕ} → GenNorm s → Bool
  | 0, D => evalDNFFalse D
  | _ + 1, fs =>
    if topAnd then fs.all (evalGenFalse false) else fs.any (evalGenFalse true)

theorem evalGenFalse_eq (topAnd : Bool) :
    ∀ {s : ℕ} (F : GenNorm s), evalGenFalse topAnd F = evalGen topAnd F (fun _ => false)
  | 0, D => by
    simp only [evalGenFalse, evalDNFFalse, evalGen, evalDNF]
    congr 1; funext term; congr 1; funext lit; cases lit.2 <;> rfl
  | s + 1, fs => by
    cases topAnd <;> simp only [evalGenFalse, evalGen, Bool.false_eq_true, ↓reduceIte]
    · congr 1; funext f; exact evalGenFalse_eq true f
    · congr 1; funext f; exact evalGenFalse_eq false f

theorem computableInPolyTime_evalDNFFalse :
    ComputableInPolyTime evalDNFFalse encSmallDNF encBool := by
  have hneg : ComputableInPolyTime (fun lit : ℕ × Bool => !lit.2)
      (encPair encUnary encBool) encBool :=
    (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBool) (!·)).comp
      (ComputableInPolyTime.snd _ _)
  have hterm : ComputableInPolyTime (fun term : List (ℕ × Bool) => term.all fun lit => !lit.2)
      (encList (encPair encUnary encBool)) encBool :=
    ComputableInPolyTime.allWith
      (test := fun p : Bool × (ℕ × Bool) => !p.2.2)
      (hneg.comp (ComputableInPolyTime.snd encBool (encPair encUnary encBool)))
      (ComputableInPolyTime.const (encOut := encBool) true) .id'
  exact ComputableInPolyTime.anyWithInput .id'
    (hterm.comp (ComputableInPolyTime.snd _ _))

theorem computableInPolyTime_evalGenFalse :
    ∀ (s : ℕ) (topAnd : Bool), ComputableInPolyTime (evalGenFalse topAnd (s := s))
      (encGenNorm s) encBool
  | 0, _ => computableInPolyTime_evalDNFFalse
  | s + 1, true =>
    ComputableInPolyTime.allWith
      (test := fun p : Bool × GenNorm s => evalGenFalse false p.2)
      ((computableInPolyTime_evalGenFalse s false).comp
        (ComputableInPolyTime.snd encBool (encGenNorm s)))
      (ComputableInPolyTime.const (encOut := encBool) true) .id'
  | s + 1, false =>
    ComputableInPolyTime.anyWithInput .id'
      ((computableInPolyTime_evalGenFalse s true).comp (ComputableInPolyTime.snd _ _))

/-- Expand a `DF (s + 1)` into a disjunction of `Π_{s+1}` formulas. -/
@[expose] def expandDF {s : ℕ} (df : PairList (s + 1)) : List (GenNorm (s + 1)) :=
  df.flatMap fun p => p.2.map fun R => andPi p.1 (liftPi R)

theorem evalDF_eq_any_expandDF {s : ℕ} (df : PairList (s + 1)) (α : ℕ → Bool) :
    evalDF df α = (expandDF df).any (fun F => evalGen true F α) := by
  rw [Bool.eq_iff_iff]
  simp only [evalDF_eq, expandDF, List.any_eq_true, List.mem_flatMap, List.mem_map,
    Bool.and_eq_true]
  constructor
  · rintro ⟨⟨P, Q⟩, hp, hP, hQ⟩
    simp only [evalGen_succ, Bool.false_eq_true, ↓reduceIte, List.any_eq_true] at hQ
    obtain ⟨R, hR, hRe⟩ := hQ
    exact ⟨andPi P (liftPi R), ⟨(P, Q), hp, R, hR, rfl⟩, by
      rw [evalGen_andPi, evalGen_liftPi, hP, hRe]; rfl⟩
  · rintro ⟨_, ⟨⟨P, Q⟩, hp, R, hR, rfl⟩, hF⟩
    rw [evalGen_andPi, evalGen_liftPi, Bool.and_eq_true] at hF
    refine ⟨(P, Q), hp, hF.1, ?_⟩
    simp only [evalGen_succ, Bool.false_eq_true, ↓reduceIte, List.any_eq_true]
    exact ⟨R, hR, hF.2⟩

theorem genLeafBound_expandDF {s n B : ℕ} {df : PairList (s + 1)}
    (hdf : ∀ q ∈ df, GenLeafBound n B q.1 ∧ GenLeafBound n B q.2) :
    ∀ F ∈ expandDF df, GenLeafBound n B F := by
  intro F hF
  simp only [expandDF, List.mem_flatMap, List.mem_map] at hF
  obtain ⟨⟨P, Q⟩, hp, R, hR, rfl⟩ := hF
  have hPQ := hdf (P, Q) hp
  have h1 := hPQ.1
  have h2 := (genLeafBound_lift).1 (hPQ.2 R hR)
  intro f hf
  rcases List.mem_append.1 hf with h | h
  · exact h1 f h
  · exact h2 f h

theorem computableInPolyTime_expandDF (s : ℕ) :
    ComputableInPolyTime (expandDF (s := s)) (encPairList (s + 1))
      (encList (encGenNorm (s + 1))) := by
  unfold expandDF
  refine ComputableInPolyTime.flatMapWithInput .id' ?_
  have hQ : ComputableInPolyTime
      (fun x : PairList (s + 1) × (GenNorm (s + 1) × GenNorm (s + 1)) => x.2.2)
      (encPair (encPairList (s + 1)) (encPair (encGenNorm (s + 1)) (encGenNorm (s + 1))))
      (encList (encGenNorm s)) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  refine ComputableInPolyTime.mapWithInput hQ ?_
  have hP : ComputableInPolyTime
      (fun x : (PairList (s + 1) × (GenNorm (s + 1) × GenNorm (s + 1))) × GenNorm s => x.1.2.1)
      (encPair (encPair (encPairList (s + 1)) (encPair (encGenNorm (s + 1)) (encGenNorm (s + 1))))
        (encGenNorm s))
      (encGenNorm (s + 1)) :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hR : ComputableInPolyTime
      (fun x : (PairList (s + 1) × (GenNorm (s + 1) × GenNorm (s + 1))) × GenNorm s =>
        liftPi x.2)
      (encPair (encPair (encPairList (s + 1)) (encPair (encGenNorm (s + 1)) (encGenNorm (s + 1))))
        (encGenNorm s))
      (encGenNorm (s + 1)) :=
    (computableInPolyTime_lift s).1.comp (ComputableInPolyTime.snd _ _)
  exact (computableInPolyTime_andPi (s + 1)).comp (hP.prod hR)

/-! ### Unified leaf-to-bracket translation `transGen` -/

/-- Translate `GenNorm (s + 1)` into `PureNormFormula (s + 1)` by replacing each leaf `SmallDNF`
with the bracket variables `M + i` where `dnfKleene kk brks[i] D = some pos`. -/
@[expose] def transGen (pos : Bool) :
    (s : ℕ) → ℕ → ℕ → List (List (ℕ × ℕ)) → GenNorm (s + 1) → PureNormFormula (s + 1)
  | 0, kk, M, brks, fs =>
    fs.flatMap fun D =>
      ((List.range brks.length).filter fun i =>
        dnfKleene kk (brks.getD i []) D == some pos).map (M + ·)
  | s + 1, kk, M, brks, fs =>
    fs.map (transGen pos s kk M brks)

/-- Correctness of `transGen` under any assignment `α` whose bracket variables decode to a
consistent bracket family for `(u, brks)`. -/
theorem evalPureNorm_transGen {B₀ n kk M : ℕ} {brks : List (List (ℕ × ℕ))}
    {u : ℕ → ℕ} {α : ℕ → Bool}
    (hu : StrictMonoOn u (Set.Iio kk)) (hu_lt : ∀ j < kk, u j < n)
    (hbrks : brks = bracketsB (2 * B₀) n kk)
    (hα_sound : ∀ i < brks.length, α (M + i) = true →
      ∀ p ∈ brks.getD i [], p.1 < kk ∧ p.2 = u p.1)
    (hα_complete : ∀ C ∈ indexListsB (2 * B₀) kk,
      ∃ i < brks.length, brks.getD i [] = C.map (fun j => (j, u j)) ∧ α (M + i) = true)
    (pos : Bool) :
    ∀ (s : ℕ) (topAnd : Bool), topAnd = (decide (s % 2 = 0) != pos) →
      ∀ {F : GenNorm (s + 1)}, GenLeafBound n B₀ F →
        evalPureNorm topAnd pos (transGen pos s kk M brks F) α =
          evalGen topAnd F (selAssign kk u)
  | 0, topAnd, hpar, F, hF => by
    have htop : topAnd = !pos := by simpa using hpar
    subst htop
    cases pos
    · -- `pos = false`, `topAnd = true` (`⋀` of `¬y`)
      rw [Bool.eq_iff_iff]
      simp only [transGen, evalPureNorm_zero, evalPureNorm_succ, evalGen_zero, evalGen_succ,
        Bool.not_false, ↓reduceIte, Bool.false_eq_true,
        List.all_eq_true, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
        Bool.not_eq_true', beq_iff_eq]
      constructor
      · intro h D hD
        by_contra hne
        have hfalse : evalDNF D (selAssign kk u) = false := Bool.eq_false_iff.2 hne
        obtain ⟨C, hC, _, hkl⟩ := exists_indexList_decides_dnf hu hu_lt (hF D hD).1
        rw [hfalse] at hkl
        obtain ⟨i, hi, hget, hαi⟩ := hα_complete C hC
        have := h (M + i) ⟨D, hD, i, ⟨hi, by rw [hget]; exact hkl⟩, rfl⟩
        rw [hαi] at this
        exact Bool.noConfusion this
      · rintro hall _ ⟨D, hD, i, ⟨hi, hkl⟩, rfl⟩
        by_contra hne
        have hαi : α (M + i) = true := Bool.eq_true_of_not_eq_false hne
        have hval := dnfKleene_sound hu (hα_sound i hi hαi) hkl
        rw [hall D hD] at hval
        exact Bool.noConfusion hval
    · -- `pos = true`, `topAnd = false` (`⋁` of `y`)
      rw [Bool.eq_iff_iff]
      simp only [transGen, evalPureNorm_zero, evalPureNorm_succ, evalGen_zero, evalGen_succ,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.any_eq_true, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
        beq_iff_eq]
      constructor
      · rintro ⟨_, ⟨D, hD, i, ⟨hi, hkl⟩, rfl⟩, hαi⟩
        have hval := dnfKleene_sound hu (hα_sound i hi hαi) hkl
        exact ⟨D, hD, hval.symm⟩
      · rintro ⟨D, hD, hDt⟩
        obtain ⟨C, hC, _, hkl⟩ := exists_indexList_decides_dnf hu hu_lt (hF D hD).1
        rw [hDt] at hkl
        obtain ⟨i, hi, hget, hαi⟩ := hα_complete C hC
        exact ⟨M + i, ⟨D, hD, i, ⟨hi, by rw [hget]; exact hkl⟩, rfl⟩, hαi⟩
  | s + 1, topAnd, hpar, F, hF => by
    have hpar' : (!topAnd) = (decide (s % 2 = 0) != pos) := by
      rw [hpar]
      rcases Nat.mod_two_eq_zero_or_one s with h | h <;> cases pos <;> simp [Nat.add_mod, h]
    cases hta : topAnd
    · rw [transGen, evalPureNorm_succ, evalGen_succ]
      simp only [Bool.false_eq_true, ↓reduceIte, List.any_map]
      rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true, Function.comp_apply]
      refine exists_congr fun f => and_congr_right fun hf => ?_
      rw [evalPureNorm_transGen hu hu_lt hbrks hα_sound hα_complete pos s true
        (by simpa [hta] using hpar') (hF f hf)]
    · rw [transGen, evalPureNorm_succ, evalGen_succ]
      simp only [↓reduceIte, List.all_map]
      rw [Bool.eq_iff_iff]
      simp only [List.all_eq_true, Function.comp_apply]
      refine forall_congr' fun f => imp_congr_right fun hf => ?_
      rw [evalPureNorm_transGen hu hu_lt hbrks hα_sound hα_complete pos s false
        (by simpa [hta] using hpar') (hF f hf)]

/-- Input tuple for polynomial-time `transGen`. -/
abbrev TransIn (s : ℕ) := (ℕ × (ℕ × List (List (ℕ × ℕ)))) × GenNorm (s + 1)

/-- Binary encoding of `TransIn s`. -/
abbrev encTransIn (s : ℕ) : TransIn s ↪ List Bool :=
  encPair (encPair encUnary (encPair encUnary (encList (encList (encPair encUnary encUnary)))))
    (encGenNorm (s + 1))

theorem computableInPolyTime_transGen (pos : Bool) :
    ∀ s : ℕ, ComputableInPolyTime
      (fun p : TransIn s => transGen pos s p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encTransIn s) (encPureNormFormula (s + 1))
  | 0 => by
    unfold transGen
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.snd _ _) ?_
    have hbrks : ComputableInPolyTime
        (fun x : TransIn 0 × SmallDNF => x.1.1.2.2)
        (encPair (encTransIn 0) encSmallDNF)
        (encList (encList (encPair encUnary encUnary))) :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    have hkk : ComputableInPolyTime
        (fun x : TransIn 0 × SmallDNF => x.1.1.1)
        (encPair (encTransIn 0) encSmallDNF) encUnary :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hM : ComputableInPolyTime
        (fun x : TransIn 0 × SmallDNF => x.1.1.2.1)
        (encPair (encTransIn 0) encSmallDNF) encUnary :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    have hrange : ComputableInPolyTime
        (fun x : TransIn 0 × SmallDNF => List.range x.1.1.2.2.length)
        (encPair (encTransIn 0) encSmallDNF) (encList encUnary) :=
      ComputableInPolyTime.range.comp
        ((ComputableInPolyTime.length_list _).comp hbrks)
    have hfilt : ComputableInPolyTime
        (fun x : TransIn 0 × SmallDNF =>
          (List.range x.1.1.2.2.length).filter fun i =>
            dnfKleene x.1.1.1 (x.1.1.2.2.getD i []) x.2 == some pos)
        (encPair (encTransIn 0) encSmallDNF) (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput hrange ?_
      have hP : ComputableInPolyTime
          (fun y : (TransIn 0 × SmallDNF) × ℕ => y.1.1.1.2.2.getD y.2 [])
          (encPair (encPair (encTransIn 0) encSmallDNF) encUnary)
          (encList (encPair encUnary encUnary)) :=
        ComputableInPolyTime.listGetDWithInput (fallback := [])
          (hbrks.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _)
      have hkl := computableInPolyTime_dnfKleene
        (hkk.comp (ComputableInPolyTime.fst _ _)) hP
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      have heq : ComputableInPolyTime (fun o : Option Bool => o == some pos)
          (encOption encBool) encBool := ComputableInPolyTime.of_finite _
      exact (heq.comp hkl).of_enc_eq fun _ => rfl
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    exact ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add'
        (hM.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _))
  | s + 1 => by
    unfold transGen
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.snd _ _) ?_
    exact (computableInPolyTime_transGen pos s).comp
      (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _))

/-! ### Block pigeonhole decoders and canonical forward assignment -/

theorem nodup_pairs (n kk : ℕ) : (WCS.ToClique.pairs n kk).Nodup := by
  unfold WCS.ToClique.pairs
  rw [List.nodup_flatMap]
  refine ⟨fun j _ => List.nodup_range.map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
  exact List.nodup_range.imp fun hne p hp₁ hp₂ => by
    obtain ⟨s₁, _, rfl⟩ := List.mem_map.1 hp₁
    obtain ⟨s₂, _, h⟩ := List.mem_map.1 hp₂
    exact hne (Prod.mk.inj h).1.symm

theorem nodup_bracketsB (B n kk : ℕ) : (bracketsB B n kk).Nodup :=
  List.nodup_listsUpTo (nodup_pairs n kk) _

/-- Block identifier of variable `v < M + brks.length`: `none` for formula selectors `v < M`,
`some (brks[v - M].map Prod.fst)` for bracket variables. -/
private def blockOf (M : ℕ) (brks : List (List (ℕ × ℕ))) (v : Fin (M + brks.length)) :
    Option (List ℕ) :=
  if v.val < M then none
  else some ((brks.getD (v.val - M) []).map Prod.fst)

private theorem blockOf_mem {B n kk M : ℕ} {brks : List (List (ℕ × ℕ))}
    (hbrks : brks = bracketsB B n kk) (v : Fin (M + brks.length)) :
    blockOf M brks v ∈ insert none ((indexListsB B kk).toFinset.image some) := by
  unfold blockOf
  split_ifs with h
  · exact Finset.mem_insert_self _ _
  · refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨_, ?_, rfl⟩)
    have hlt : v.val - M < brks.length := by omega
    have hmem : brks.getD (v.val - M) [] ∈ bracketsB B n kk := by
      rw [← hbrks, List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
    have hbr := mem_bracketsB.1 hmem
    rw [List.mem_toFinset, mem_indexListsB]
    refine ⟨by simpa using hbr.1, fun j hj => ?_⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hj
    exact (hbr.2 p hp).1

private theorem card_allBlocks (B kk : ℕ) :
    (insert (none : Option (List ℕ)) ((indexListsB B kk).toFinset.image some)).card =
      1 + (indexListsB B kk).length := by
  rw [Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (fun _ _ h => Option.some.inj h),
    List.toFinset_card_of_nodup (nodup_indexListsB B kk)]
  omega

/-- **At-most-one pigeonhole decoder**: if `y` has weight `1 + |idxs|` and at most one `true`
variable per block, then EVERY block has a UNIQUE `true` variable. -/
theorem decode_atMostOne_blocks {B n kk M : ℕ} {brks : List (List (ℕ × ℕ))}
    (hbrks : brks = bracketsB B n kk)
    (y : Cslib.BitString (M + brks.length))
    (hwt : Cslib.BitString.weight y = 1 + (indexListsB B kk).length)
    (hnoZ : ∀ a₁ a₂ : Fin (M + brks.length), a₁.val < M → a₂.val < M → a₁ ≠ a₂ →
      y a₁ = true → y a₂ = false)
    (hnoB : ∀ i₁ i₂ (h₁ : i₁ < brks.length) (h₂ : i₂ < brks.length), i₁ ≠ i₂ →
      (brks.getD i₁ []).map Prod.fst = (brks.getD i₂ []).map Prod.fst →
      y ⟨M + i₁, by omega⟩ = true → y ⟨M + i₂, by omega⟩ = false) :
    (∃ a : Fin M, y ⟨a.val, by omega⟩ = true ∧
      ∀ a' : Fin M, y ⟨a'.val, by omega⟩ = true → a' = a) ∧
    (∀ C ∈ indexListsB B kk, ∃ (i : ℕ) (hi : i < brks.length),
      (brks.getD i []).map Prod.fst = C ∧ y ⟨M + i, by omega⟩ = true ∧
      ∀ j (hj : j < brks.length), (brks.getD j []).map Prod.fst = C →
        y ⟨M + j, by omega⟩ = true → j = i) := by
  let T : Finset (Fin (M + brks.length)) := Finset.univ.filter fun v => y v = true
  let U : Finset (Option (List ℕ)) := insert none ((indexListsB B kk).toFinset.image some)
  have hTcard : T.card = 1 + (indexListsB B kk).length := by
    simpa [T, Cslib.BitString.weight] using hwt
  have hUcard : U.card = 1 + (indexListsB B kk).length := card_allBlocks B kk
  have hinj : Set.InjOn (blockOf M brks) T := by
    intro v₁ hv₁ v₂ hv₂ heq
    have hy₁ : y v₁ = true := (Finset.mem_filter.1 hv₁).2
    have hy₂ : y v₂ = true := (Finset.mem_filter.1 hv₂).2
    by_contra hne
    unfold blockOf at heq
    by_cases h₁ : v₁.val < M <;> by_cases h₂ : v₂.val < M
    · exact Bool.noConfusion ((hnoZ v₁ v₂ h₁ h₂ hne hy₁).symm.trans hy₂)
    · simp only [h₁, h₂, ↓reduceIte] at heq; nomatch heq
    · simp only [h₁, h₂, ↓reduceIte] at heq; nomatch heq
    · simp only [h₁, h₂, ↓reduceIte] at heq
      injection heq with hC
      have hi₁ : v₁.val - M < brks.length := by omega
      have hi₂ : v₂.val - M < brks.length := by omega
      have hne' : v₁.val - M ≠ v₂.val - M := by
        intro h; apply hne; exact Fin.ext (by omega)
      have hv₁' : (⟨M + (v₁.val - M), by omega⟩ : Fin (M + brks.length)) = v₁ :=
        Fin.ext (by dsimp; omega)
      have hv₂' : (⟨M + (v₂.val - M), by omega⟩ : Fin (M + brks.length)) = v₂ :=
        Fin.ext (by dsimp; omega)
      have := hnoB (v₁.val - M) (v₂.val - M) hi₁ hi₂ hne' hC (by rwa [hv₁'])
      rw [hv₂', hy₂] at this
      exact Bool.noConfusion this
  have hsub : T.image (blockOf M brks) ⊆ U := by
    intro b hb
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hb
    exact blockOf_mem hbrks v
  have himg_eq : T.image (blockOf M brks) = U :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj, hTcard, hUcard])
  constructor
  · have hnone : (none : Option (List ℕ)) ∈ T.image (blockOf M brks) := by
      rw [himg_eq]; exact Finset.mem_insert_self _ _
    obtain ⟨v, hvT, hbv⟩ := Finset.mem_image.1 hnone
    have hvlt : v.val < M := by
      by_contra hge; simp [blockOf, hge] at hbv
    refine ⟨⟨v.val, hvlt⟩, (Finset.mem_filter.1 hvT).2, fun a' ha' => ?_⟩
    have hv' : (⟨a'.val, by omega⟩ : Fin (M + brks.length)) ∈ T :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, ha'⟩
    have hbv' : blockOf M brks ⟨a'.val, by omega⟩ = none := by simp [blockOf, a'.isLt]
    have hfin := hinj hv' hvT (hbv'.trans hbv.symm)
    exact Fin.ext (by simpa using congrArg Fin.val hfin)
  · intro C hC
    have hsome : some C ∈ T.image (blockOf M brks) := by
      rw [himg_eq]
      exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨C, List.mem_toFinset.2 hC, rfl⟩)
    obtain ⟨v, hvT, hbv⟩ := Finset.mem_image.1 hsome
    have hvge : ¬ v.val < M := by intro h; simp [blockOf, h] at hbv
    have hCeq : (brks.getD (v.val - M) []).map Prod.fst = C := by
      simpa [blockOf, hvge] using hbv
    have hlt : v.val - M < brks.length := by omega
    have hveq : (⟨M + (v.val - M), by omega⟩ : Fin (M + brks.length)) = v :=
      Fin.ext (by dsimp; omega)
    refine ⟨v.val - M, hlt, hCeq, by rw [hveq]; exact (Finset.mem_filter.1 hvT).2,
      fun j hj hjC hyj => ?_⟩
    have hvj : (⟨M + j, by omega⟩ : Fin (M + brks.length)) ∈ T :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hyj⟩
    have hbvj : blockOf M brks ⟨M + j, by omega⟩ = some C := by
      dsimp only [blockOf]
      have hnot : ¬ M + j < M := by omega
      simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left, hjC]
    have hfin := hinj hvj hvT (hbvj.trans hbv.symm)
    have hval := congrArg Fin.val hfin
    dsimp at hval; omega

/-- **At-least-one pigeonhole decoder**: if `y` has weight `1 + |idxs|` and at least one `true`
variable per block, then EVERY block has a UNIQUE `true` variable. -/
theorem decode_atLeastOne_blocks {B n kk M : ℕ} {brks : List (List (ℕ × ℕ))}
    (hbrks : brks = bracketsB B n kk)
    (y : Cslib.BitString (M + brks.length))
    (hwt : Cslib.BitString.weight y = 1 + (indexListsB B kk).length)
    (hhasZ : ∃ a : Fin M, y ⟨a.val, by omega⟩ = true)
    (hhasB : ∀ C ∈ indexListsB B kk, ∃ (i : ℕ) (hi : i < brks.length),
      (brks.getD i []).map Prod.fst = C ∧ y ⟨M + i, by omega⟩ = true) :
    (∃ a : Fin M, y ⟨a.val, by omega⟩ = true ∧
      ∀ a' : Fin M, y ⟨a'.val, by omega⟩ = true → a' = a) ∧
    (∀ C ∈ indexListsB B kk, ∃ (i : ℕ) (hi : i < brks.length),
      (brks.getD i []).map Prod.fst = C ∧ y ⟨M + i, by omega⟩ = true ∧
      ∀ j (hj : j < brks.length), (brks.getD j []).map Prod.fst = C →
        y ⟨M + j, by omega⟩ = true → j = i) := by
  let T : Finset (Fin (M + brks.length)) := Finset.univ.filter fun v => y v = true
  let U : Finset (Option (List ℕ)) := insert none ((indexListsB B kk).toFinset.image some)
  have hTcard : T.card = 1 + (indexListsB B kk).length := by
    simpa [T, Cslib.BitString.weight] using hwt
  have hUcard : U.card = 1 + (indexListsB B kk).length := card_allBlocks B kk
  have hsub1 : T.image (blockOf M brks) ⊆ U := by
    intro b hb; obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hb; exact blockOf_mem hbrks v
  have hsub2 : U ⊆ T.image (blockOf M brks) := by
    intro b hb
    rcases Finset.mem_insert.1 hb with rfl | hb'
    · obtain ⟨a, ha⟩ := hhasZ
      exact Finset.mem_image.2 ⟨⟨a.val, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩,
        by simp [blockOf, a.isLt]⟩
    · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hb'
      obtain ⟨i, hi, hCi, hyi⟩ := hhasB C (List.mem_toFinset.1 hC)
      refine Finset.mem_image.2 ⟨⟨M + i, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hyi⟩,
        ?_⟩
      dsimp only [blockOf]
      have hnot : ¬ M + i < M := by omega
      simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left, hCi]
  have himg_eq : T.image (blockOf M brks) = U := Finset.Subset.antisymm hsub1 hsub2
  have hinj : Set.InjOn (blockOf M brks) T :=
    Finset.card_image_iff.1 (by rw [himg_eq, hUcard, hTcard])
  constructor
  · obtain ⟨a, ha⟩ := hhasZ
    refine ⟨a, ha, fun a' ha' => ?_⟩
    have h1 : (⟨a'.val, by omega⟩ : Fin (M + brks.length)) ∈ T :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, ha'⟩
    have h2 : (⟨a.val, by omega⟩ : Fin (M + brks.length)) ∈ T :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩
    have heq : blockOf M brks ⟨a'.val, by omega⟩ = blockOf M brks ⟨a.val, by omega⟩ := by
      simp [blockOf, a.isLt, a'.isLt]
    exact Fin.ext (by simpa using congrArg Fin.val (hinj h1 h2 heq))
  · intro C hC
    obtain ⟨i, hi, hCi, hyi⟩ := hhasB C hC
    refine ⟨i, hi, hCi, hyi, fun j hj hCj hyj => ?_⟩
    have h1 : (⟨M + j, by omega⟩ : Fin (M + brks.length)) ∈ T :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hyj⟩
    have h2 : (⟨M + i, by omega⟩ : Fin (M + brks.length)) ∈ T :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hyi⟩
    have hnot1 : ¬ M + j < M := by omega
    have hnot2 : ¬ M + i < M := by omega
    have heq : blockOf M brks ⟨M + j, by omega⟩ = blockOf M brks ⟨M + i, by omega⟩ := by
      dsimp only [blockOf]
      simp only [hnot1, hnot2, ↓reduceIte, Nat.add_sub_cancel_left, hCj, hCi]
    have hval := congrArg Fin.val (hinj h1 h2 heq)
    dsimp at hval; omega

/-- Canonical forward assignment on `M + brks.length` variables selecting formula `a < M` and
the correct bracket `C.map (j ↦ (j, u j))` for every `C ∈ indexListsB B kk`. -/
@[expose] def canonAssign (M : ℕ) (brks : List (List (ℕ × ℕ))) (a : ℕ) (_kk : ℕ) (u : ℕ → ℕ) :
    Cslib.BitString (M + brks.length) :=
  fun v =>
    if v.val < M then decide (v.val = a)
    else decide (brks.getD (v.val - M) [] =
      ((brks.getD (v.val - M) []).map Prod.fst).map fun j => (j, u j))

theorem canonAssign_spec {B n kk M : ℕ} {brks : List (List (ℕ × ℕ))}
    (hbrks : brks = bracketsB B n kk) {a : ℕ} (ha : a < M)
    {u : ℕ → ℕ} (hu_lt : ∀ j < kk, u j < n) :
    let y := canonAssign M brks a kk u
    Cslib.BitString.weight y = 1 + (indexListsB B kk).length ∧
    (∀ a' < M, bitAssign y a' = decide (a' = a)) ∧
    (∀ i < brks.length, bitAssign y (M + i) = true →
      ∀ p ∈ brks.getD i [], p.1 < kk ∧ p.2 = u p.1) ∧
    (∀ C ∈ indexListsB B kk, ∃ i < brks.length,
      brks.getD i [] = C.map (fun j => (j, u j)) ∧ bitAssign y (M + i) = true) := by
  intro y
  have hZ : ∀ a' < M, bitAssign y a' = decide (a' = a) := fun a' ha' => by
    have hlt : a' < M + brks.length := by omega
    simp [bitAssign_eq, hlt, y, canonAssign, ha']
  have hBs : ∀ i < brks.length, bitAssign y (M + i) = true →
      ∀ p ∈ brks.getD i [], p.1 < kk ∧ p.2 = u p.1 := by
    intro i hi hbi p hp
    have hlt : M + i < M + brks.length := by omega
    have hnot : ¬ M + i < M := by omega
    simp only [bitAssign_eq, hlt, ↓reduceDIte, y, canonAssign, hnot, ↓reduceIte,
      Nat.add_sub_cancel_left, decide_eq_true_eq] at hbi
    have hmem : brks.getD i [] ∈ bracketsB B n kk := by
      rw [← hbrks, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    have hp1 := ((mem_bracketsB.1 hmem).2 p hp).1
    rw [hbi] at hp
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hp
    exact ⟨hp1, rfl⟩
  have hBc : ∀ C ∈ indexListsB B kk, ∃ i < brks.length,
      brks.getD i [] = C.map (fun j => (j, u j)) ∧ bitAssign y (M + i) = true := by
    intro C hC
    have hC' := mem_indexListsB.1 hC
    let P := C.map fun j => (j, u j)
    have hPin : P ∈ brks := by
      rw [hbrks, mem_bracketsB]
      refine ⟨by simpa [P] using hC'.1, fun p hp => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
      exact ⟨hC'.2 j hj, hu_lt j (hC'.2 j hj)⟩
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.1 hPin
    have hgetD : brks.getD i [] = P := by rw [List.getD_eq_getElem _ _ hi, hget]
    have hlt : M + i < M + brks.length := by omega
    have hnot : ¬ M + i < M := by omega
    have hmap : P.map Prod.fst = C := by
      simp [P, List.map_map, Function.comp_def]
    refine ⟨i, hi, hgetD, ?_⟩
    simp only [bitAssign_eq, hlt, ↓reduceDIte, y, canonAssign, hnot, ↓reduceIte,
      Nat.add_sub_cancel_left, hgetD, hmap, decide_eq_true_eq]
    rfl
  have hwt : Cslib.BitString.weight y = 1 + (indexListsB B kk).length := by
    rw [Cslib.BitString.weight]
    let T := Finset.univ.filter fun v : Fin (M + brks.length) => y v = true
    let U : Finset (Option (List ℕ)) := insert none ((indexListsB B kk).toFinset.image some)
    have hsub1 : T.image (blockOf M brks) ⊆ U := by
      intro b hb; obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hb; exact blockOf_mem hbrks v
    have hsub2 : U ⊆ T.image (blockOf M brks) := by
      intro b hb
      rcases Finset.mem_insert.1 hb with rfl | hb'
      · refine Finset.mem_image.2 ⟨⟨a, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
          by simp [blockOf, ha]⟩
        simp [y, canonAssign, ha]
      · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hb'
        obtain ⟨i, hi, hget, hyi⟩ := hBc C (List.mem_toFinset.1 hC)
        have hlt : M + i < M + brks.length := by omega
        have hnot : ¬ M + i < M := by omega
        have hyi' : y ⟨M + i, hlt⟩ = true := by simpa [bitAssign_eq, hlt] using hyi
        refine Finset.mem_image.2 ⟨⟨M + i, hlt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hyi'⟩,
          ?_⟩
        dsimp only [blockOf]
        simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left, hget, List.map_map, Function.comp_def,
          List.map_id']
    have hinj : Set.InjOn (blockOf M brks) T := by
      intro v₁ hv₁ v₂ hv₂ heq
      have hy₁ : y v₁ = true := (Finset.mem_filter.1 hv₁).2
      have hy₂ : y v₂ = true := (Finset.mem_filter.1 hv₂).2
      unfold blockOf at heq
      by_cases h₁ : v₁.val < M <;> by_cases h₂ : v₂.val < M
      · simp only [y, canonAssign, h₁, ↓reduceIte, decide_eq_true_eq] at hy₁
        simp only [y, canonAssign, h₂, ↓reduceIte, decide_eq_true_eq] at hy₂
        exact Fin.ext (hy₁.trans hy₂.symm)
      · simp only [h₁, h₂, ↓reduceIte] at heq; nomatch heq
      · simp only [h₁, h₂, ↓reduceIte] at heq; nomatch heq
      · simp only [h₁, h₂, ↓reduceIte] at heq
        injection heq with hC
        simp only [y, canonAssign, h₁, ↓reduceIte, decide_eq_true_eq] at hy₁
        simp only [y, canonAssign, h₂, ↓reduceIte, decide_eq_true_eq] at hy₂
        have hEqP : brks.getD (v₁.val - M) [] = brks.getD (v₂.val - M) [] := by
          rw [hy₁, hy₂, hC]
        have hi₁ : v₁.val - M < brks.length := by omega
        have hi₂ : v₂.val - M < brks.length := by omega
        simp only [List.getD_eq_getElem, hi₁, hi₂] at hEqP
        have hnd : brks.Nodup := by rw [hbrks]; exact nodup_bracketsB B n kk
        have hidx := (List.Nodup.getElem_inj_iff hnd).1 hEqP
        exact Fin.ext (by omega)
    rw [← Finset.card_image_of_injOn hinj, Finset.Subset.antisymm hsub1 hsub2, card_allBlocks]
  exact ⟨hwt, hZ, hBs, hBc⟩

/-! ### Part 1: Odd `t ≥ 3`, `WeightedAntiMonotoneNormSAT t` (`theorem:df2`) -/

/-- Anti-monotone pair-exclusion clause `¬u ∨ ¬v` lifted to `PureNormFormula (2 * s + 2)`. -/
@[expose] def antiNegPair (s u v : ℕ) : PureNormFormula (2 * s + 2) :=
  [pureLift (2 * s + 1) u, pureLift (2 * s + 1) v]

theorem antiNegPair_eq (s u v : ℕ) :
    antiNegPair s u v = ([pureLift (2 * s + 1) u, pureLift (2 * s + 1) v]) := rfl

theorem evalPureNorm_antiNegPair (s u v : ℕ) (α : ℕ → Bool) :
    evalPureNorm false false (antiNegPair s u v) α = (!(α u) || !(α v)) := by
  unfold antiNegPair
  rw [evalPureNorm_succ]
  simp only [Bool.false_eq_true, ↓reduceIte, List.any_cons, List.any_nil, Bool.or_false,
    evalPureNorm_pureLift]

/-- Anti-monotone formula for the main case (`1 ≤ k ≤ n`, `F_list ≠ []`). -/
@[expose] def antiMainFormula (s d n kk : ℕ) (F_list : List (GenNorm (2 * s + 3))) :
    PureNormFormula (2 * s + 3) :=
  let B := 2 * leafCap d
  let M := F_list.length
  let brks := bracketsB B n kk
  let N := brks.length
  -- At most one formula selector `z_a`
  let cZ : PureNormFormula (2 * s + 3) :=
    (List.range M).flatMap fun a₁ =>
      ((List.range M).filter (a₁ < ·)).map fun a₂ => antiNegPair s a₁ a₂
  -- At most one bracket per index list AND pairwise consistency
  let cB : PureNormFormula (2 * s + 3) :=
    (List.range N).flatMap fun i₁ =>
      ((List.range N).filter fun i₂ =>
        (i₁ < i₂ && decide ((brks.getD i₁ []).map Prod.fst = (brks.getD i₂ []).map Prod.fst)) ||
        !consistent (brks.getD i₁ []) (brks.getD i₂ [])).map fun i₂ =>
          antiNegPair s (M + i₁) (M + i₂)
  -- Formula clauses gated by `¬z_a`
  let cF : PureNormFormula (2 * s + 3) :=
    (List.range M).flatMap fun a =>
      let G : PureNormFormula (2 * s + 3) :=
        transGen false (2 * s + 2) kk M brks (F_list.getD a [])
      G.map fun H => pureLift (2 * s + 1) a :: H
  cZ ++ cB ++ cF

/-- Reduction from `WCSInstance (2 * s + 3) d` to `PureNormSATInstance (2 * s + 3)`
(anti-monotone). -/
@[expose] def wcsToAntiMonotone (s d : ℕ) (x : WCSInstance (2 * s + 3) d) :
    PureNormSATInstance (2 * s + 3) :=
  let n := x.circuit.toCircuit.1
  let gates := x.circuit.toCircuit.2.code.1
  let o := x.circuit.toCircuit.2.code.2.getD 0 0
  let k := x.weight
  let df := (normalize (2 * s + 3) d n gates o true).2
  let F_list := expandDF df
  if k == 0 then
    if F_list.any (evalGenFalse true) then ⟨0, [], 0⟩ else ⟨0, [[]], 0⟩
  else if n < k || F_list.isEmpty then
    ⟨0, [[]], 0⟩
  else
    let kk := min n k
    let B := 2 * leafCap d
    let brks := bracketsB B n kk
    let idxs := indexListsB B kk
    ⟨F_list.length + brks.length, antiMainFormula s d n kk F_list, 1 + idxs.length⟩

theorem wcsToAntiMonotone_eq (s d : ℕ) (x : WCSInstance (2 * s + 3) d) :
    wcsToAntiMonotone s d x = (
  let n := x.circuit.toCircuit.1
  let gates := x.circuit.toCircuit.2.code.1
  let o := x.circuit.toCircuit.2.code.2.getD 0 0
  let k := x.weight
  let df := (normalize (2 * s + 3) d n gates o true).2
  let F_list := expandDF df
  if k == 0 then
    if F_list.any (evalGenFalse true) then ⟨0, [], 0⟩ else ⟨0, [[]], 0⟩
  else if n < k || F_list.isEmpty then
    ⟨0, [[]], 0⟩
  else
    let kk := min n k
    let B := 2 * leafCap d
    let brks := bracketsB B n kk
    let idxs := indexListsB B kk
    ⟨F_list.length + brks.length, antiMainFormula s d n kk F_list, 1 + idxs.length⟩
    ) := rfl

/-- `evalGen` depends only on variables `< n` when `GenLeafBound n B F`. -/
theorem evalGen_congr_of_leafBound {n B : ℕ} {α β : ℕ → Bool}
    (h : ∀ s < n, α s = β s) :
    ∀ {s : ℕ} {topAnd : Bool} {F : GenNorm s}, GenLeafBound n B F →
      evalGen topAnd F α = evalGen topAnd F β
  | 0, _, D, ⟨_, hvars⟩ => by
    rw [Bool.eq_iff_iff]
    simp only [evalGen, evalDNF, List.any_eq_true, List.all_eq_true]
    refine exists_congr fun term => and_congr_right fun ht =>
      forall_congr' fun lit => imp_congr_right fun hl => ?_
    rw [h lit.1 (hvars term ht lit hl)]
  | s + 1, topAnd, fs, hfs => by
    cases topAnd <;> simp only [evalGen, Bool.false_eq_true, ↓reduceIte]
    · rw [Bool.eq_iff_iff]; simp only [List.any_eq_true]
      exact exists_congr fun f => and_congr_right fun hf =>
        by rw [evalGen_congr_of_leafBound h (hfs f hf)]
    · rw [Bool.eq_iff_iff]; simp only [List.all_eq_true]
      exact forall_congr' fun f => imp_congr_right fun hf =>
        by rw [evalGen_congr_of_leafBound h (hfs f hf)]

theorem wcs_expandDF_spec {t d : ℕ} (x : WCSInstance t d) :
    let n := x.circuit.toCircuit.1
    let c := x.circuit.toCircuit.2
    let df := (normalize t d n c.code.1 (c.code.2.getD 0 0) true).2
    (∀ q ∈ df, GenLeafBound n (leafCap d) q.1 ∧ GenLeafBound n (leafCap d) q.2) ∧
    ∀ b : Cslib.BitString n,
      evalDF df (bitAssign b) = c.eval Unbounded.interpretation b 0 := by
  intro n c df
  have hdep : c.program.wireDepths (c.outputs 0) ≤ d := by
    have h1 := Circuit.wireDepthsWith_outputs_le_depthWith 1 c 0
    have h2 : c.program.wireDepths (c.outputs 0) ≤ c.depth := by
      simpa [Program.wireDepthsWith_one, Circuit.depth] using h1
    exact h2.trans x.circuit.depth_le
  have hweft : c.program.wireDepthsWith (largeGateCost Unbounded.signature) (c.outputs 0) ≤ t := by
    have := Circuit.wireDepthsWith_outputs_le_depthWith (largeGateCost Unbounded.signature) c 0
    exact this.trans x.circuit.weft_le
  have hspec := normalize_spec d t c.program (c.outputs 0) true hdep hweft
  have hcode1 : c.code.1 = c.program.code := rfl
  have hcode2 : c.code.2.getD 0 0 = (c.outputs 0).toNat := by simp [Circuit.code]
  have hdf_eq : df = (normalize t d n c.program.code (c.outputs 0).toNat true).2 := by
    simp only [df, hcode1, hcode2]
  rw [hdf_eq]
  refine ⟨hspec.2.2.2.1, fun b => ?_⟩
  have hx := (hspec.2.2.2.2 b).2
  simpa [Circuit.eval] using hx

theorem wcs_zero_weight_iff {s d : ℕ} (x : WCSInstance (s + 1) d) (hk0 : x.weight = 0) :
    x ∈ WCS (s + 1) d ↔
      (expandDF (normalize (s + 1) d x.circuit.toCircuit.1 x.circuit.toCircuit.2.code.1
        (x.circuit.toCircuit.2.code.2.getD 0 0) true).2).any (evalGenFalse true) = true := by
  set n := x.circuit.toCircuit.1
  set c := x.circuit.toCircuit.2
  set df := (normalize (s + 1) d n c.code.1 (c.code.2.getD 0 0) true).2
  set F_list := expandDF df
  have ⟨_, hdf_eval⟩ := wcs_expandDF_spec x
  have hF_eval : ∀ b : Cslib.BitString n,
      F_list.any (fun F => evalGen true F (bitAssign b)) = c.eval Unbounded.interpretation b 0 :=
    fun b => by rw [← evalDF_eq_any_expandDF, hdf_eval b]
  have h0_eq : F_list.any (evalGenFalse true) =
      F_list.any (fun F => evalGen true F (bitAssign (fun _ : Fin n => false))) := by
    congr 1; funext F
    rw [evalGenFalse_eq]
    have hba : bitAssign (fun _ : Fin n => false) = fun _ => false := by
      funext v; simp [bitAssign_eq]
    rw [hba]
  rw [h0_eq]
  simp only [WCS, Set.mem_ofPred_eq, hF_eval]
  constructor
  · rintro ⟨b, hwb, hfb⟩
    have hb0 : b = fun _ => false := by
      funext i
      by_contra h
      have ht : b i = true := Bool.eq_true_of_not_eq_false h
      have hpos : 0 < Cslib.BitString.weight b := by
        rw [Cslib.BitString.weight, Finset.card_pos]
        exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩⟩
      omega
    rwa [← hb0]
  · intro h
    exact ⟨fun _ => false, by simp [Cslib.BitString.weight, hk0], h⟩

/-- Shared bracket consistency helper: from a decoded family `idx` and pairwise consistency of
selected brackets, recover `(u, b)` and both `hα_sound` and `hα_complete` for `transGen`. -/
theorem decode_to_bitString {B n k M : ℕ} (hB1 : 1 ≤ B)
    {brks : List (List (ℕ × ℕ))} (hbrks : brks = bracketsB B n k)
    {y : Cslib.BitString (M + brks.length)}
    (hBdec : ∀ C ∈ indexListsB B k, ∃ (i : ℕ) (hi : i < brks.length),
      (brks.getD i []).map Prod.fst = C ∧ y ⟨M + i, by omega⟩ = true ∧
      ∀ j (hj : j < brks.length), (brks.getD j []).map Prod.fst = C →
        y ⟨M + j, by omega⟩ = true → j = i)
    (hcons_y : ∀ i₁ i₂ (h₁ : i₁ < brks.length) (h₂ : i₂ < brks.length),
      y ⟨M + i₁, by omega⟩ = true → y ⟨M + i₂, by omega⟩ = true →
      consistent (brks.getD i₁ []) (brks.getD i₂ []) = true) :
    ∃ (u : ℕ → ℕ) (b : Cslib.BitString n),
      StrictMonoOn u (Set.Iio k) ∧ (∀ j < k, u j < n) ∧
      Cslib.BitString.weight b = k ∧ (∀ s < n, bitAssign b s = selAssign k u s) ∧
      (∀ i < brks.length, bitAssign y (M + i) = true →
        ∀ p ∈ brks.getD i [], p.1 < k ∧ p.2 = u p.1) ∧
      (∀ C ∈ indexListsB B k, ∃ i < brks.length,
        brks.getD i [] = C.map (fun j => (j, u j)) ∧ bitAssign y (M + i) = true) := by
  classical
  choose idx hidx_lt hidx_map hidx_y hidx_uniq using hBdec
  let pick : List ℕ → List (ℕ × ℕ) := fun C =>
    if hC : C ∈ indexListsB B k then brks.getD (idx C hC) [] else []
  have hpick_mem : ∀ C ∈ indexListsB B k, pick C ∈ bracketsB B n k ∧ (pick C).map Prod.fst = C := by
    intro C hC
    simp only [pick, hC, ↓reduceDIte, hidx_map C hC, and_true]
    rw [← hbrks, List.getD_eq_getElem _ _ (hidx_lt C hC)]
    exact List.getElem_mem (hidx_lt C hC)
  have hpick_cons : ∀ C₁ ∈ indexListsB B k, ∀ C₂ ∈ indexListsB B k,
      consistent (pick C₁) (pick C₂) = true := by
    intro C₁ hC₁ C₂ hC₂
    simp only [pick, hC₁, hC₂, ↓reduceDIte]
    exact hcons_y (idx C₁ hC₁) (idx C₂ hC₂) (hidx_lt C₁ hC₁) (hidx_lt C₂ hC₂)
      (hidx_y C₁ hC₁) (hidx_y C₂ hC₂)
  obtain ⟨u, hu_mono, hu_lt, hu_pick⟩ := decode_consistent_brackets hB1 pick hpick_mem hpick_cons
  obtain ⟨b, hwb, hbeq⟩ := exists_bitString_of_strictMono hu_mono hu_lt
  refine ⟨u, b, hu_mono, hu_lt, hwb, hbeq, ?_, ?_⟩
  · intro i hi hbi
    have hlt : M + i < M + brks.length := by omega
    have hyi : y ⟨M + i, hlt⟩ = true := by simpa [bitAssign_eq, hlt] using hbi
    have hmem : brks.getD i [] ∈ bracketsB B n k := by
      rw [← hbrks, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    have hbr := mem_bracketsB.1 hmem
    have hCin : (brks.getD i []).map Prod.fst ∈ indexListsB B k := by
      rw [mem_indexListsB]
      refine ⟨by simpa using hbr.1, fun j hj => ?_⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hj
      exact (hbr.2 p hp).1
    have heq_idx := hidx_uniq _ hCin i hi rfl hyi
    have hpeq : pick ((brks.getD i []).map Prod.fst) = brks.getD i [] := by
      simp only [pick, hCin, ↓reduceDIte]
      rw [← heq_idx]
    rw [← hpeq]
    exact hu_pick _ hCin
  · intro C hC
    refine ⟨idx C hC, hidx_lt C hC, ?_, ?_⟩
    · have hmap := hidx_map C hC
      have hcorr : ∀ p ∈ brks.getD (idx C hC) [], p.1 < k ∧ p.2 = u p.1 := by
        simpa [pick, hC] using hu_pick C hC
      have hlenC : (brks.getD (idx C hC) []).length = C.length := by
        have := congrArg List.length hmap; simpa using this
      apply List.ext_getElem (by rw [List.length_map, hlenC])
      intro m hm1 hm2
      have hp := hcorr _ (List.getElem_mem hm1)
      have hmC : m < C.length := hlenC ▸ hm1
      have hfst : C[m]'hmC = (brks.getD (idx C hC) [])[m].1 := by
        have hgetm := congrArg (fun L => L[m]?) hmap
        rw [List.getElem?_eq_getElem (by rw [List.length_map]; exact hm1),
          List.getElem?_eq_getElem hmC, List.getElem_map] at hgetm
        exact (Option.some.inj hgetm).symm
      simp only [List.getElem_map]
      exact Prod.ext hfst.symm (by rw [hfst]; exact hp.2)
    · have hi' := hidx_lt C hC
      have hlt : M + idx C hC < M + brks.length := by omega
      simp [bitAssign_eq, hlt, hidx_y C hC]

theorem consistent_of_correct {kk : ℕ} {u : ℕ → ℕ} (hu : StrictMonoOn u (Set.Iio kk))
    {P₁ P₂ : List (ℕ × ℕ)} (h₁ : ∀ p ∈ P₁, p.1 < kk ∧ p.2 = u p.1)
    (h₂ : ∀ q ∈ P₂, q.1 < kk ∧ q.2 = u q.1) : consistent P₁ P₂ = true := by
  rw [consistent_iff]
  intro p hp q hq
  obtain ⟨hp1, hp2⟩ := h₁ p hp
  obtain ⟨hq1, hq2⟩ := h₂ q hq
  rw [pairOk_iff, hp2, hq2]
  exact ⟨⟨fun h => by rw [h], fun h => hu.injOn hp1 hq1 h⟩, (hu.lt_iff_lt hp1 hq1).symm⟩

theorem wcsToAntiMonotone_mem_iff (s d : ℕ) (x : WCSInstance (2 * s + 3) d) :
    x ∈ WCS (2 * s + 3) d ↔ wcsToAntiMonotone s d x ∈ WeightedAntiMonotoneNormSAT (2 * s + 3) := by
  dsimp only [wcsToAntiMonotone]
  set c := x.circuit.toCircuit.2
  set k := x.weight
  set df := (normalize (2 * s + 3) d x.circuit.toCircuit.1 c.code.1 (c.code.2.getD 0 0) true).2
  set F_list := expandDF df
  have ⟨hdf_leaf, hdf_eval⟩ := wcs_expandDF_spec x
  have hF_leaf : ∀ F ∈ F_list, GenLeafBound x.circuit.toCircuit.1 (leafCap d) F :=
    genLeafBound_expandDF hdf_leaf
  have hF_eval : ∀ b : Cslib.BitString x.circuit.toCircuit.1,
      F_list.any (fun F => evalGen true F (bitAssign b)) = c.eval Unbounded.interpretation b 0 :=
    fun b => by rw [← evalDF_eq_any_expandDF, hdf_eval b]
  have hWCS_iff : x ∈ WCS (2 * s + 3) d ↔
      ∃ b : Cslib.BitString x.circuit.toCircuit.1, Cslib.BitString.weight b = k ∧
        F_list.any (fun F => evalGen true F (bitAssign b)) = true := by
    simp only [WCS, Set.mem_ofPred_eq, hF_eval]; rfl
  by_cases hk0 : k = 0
  · simp only [hk0, beq_self_eq_true, ↓reduceIte]
    rw [wcs_zero_weight_iff x hk0]
    cases F_list.any (evalGenFalse true)
    · simp only [Bool.false_eq_true, ↓reduceIte, WeightedAntiMonotoneNormSAT_eq, Set.mem_ofPred_eq,
        false_iff, not_exists, not_and]
      intro y _; simp [evalPureNorm_succ]
    · simp only [↓reduceIte, WeightedAntiMonotoneNormSAT_eq, Set.mem_ofPred_eq, true_iff]
      exact ⟨fun i => i.elim0, by simp [Cslib.BitString.weight], by simp [
        evalPureNorm_succ]⟩
  · have hk0b : (k == 0) = false := beq_false_of_ne hk0
    simp only [hk0b, Bool.false_eq_true, ↓reduceIte]
    by_cases hbad : x.circuit.toCircuit.1 < k ∨ F_list.isEmpty = true
    · have hbadb : (decide (x.circuit.toCircuit.1 < k) || F_list.isEmpty) = true := by
        rcases hbad with h | h <;> simp [h]
      rw [hbadb]
      simp only [↓reduceIte, WeightedAntiMonotoneNormSAT_eq, Set.mem_ofPred_eq]
      constructor
      · intro hx
        obtain ⟨b, hwb, hfb⟩ := hWCS_iff.1 hx
        rcases hbad with hlt | hemp
        · have hle : Cslib.BitString.weight b ≤ x.circuit.toCircuit.1 := by
            simpa [Fintype.card_fin] using Cslib.BitString.weight_le b
          omega
        · rw [List.isEmpty_iff.1 hemp] at hfb; simp at hfb
      · rintro ⟨y, _, hev⟩; simp [evalPureNorm_succ] at hev
    · push Not at hbad
      have hbadb : (decide (x.circuit.toCircuit.1 < k) || F_list.isEmpty) = false := by
        simp [Nat.not_lt.2 hbad.1, Bool.eq_false_iff.2 hbad.2]
      have hkk : min x.circuit.toCircuit.1 k = k := Nat.min_eq_right hbad.1
      rw [hbadb]
      simp only [Bool.false_eq_true, ↓reduceIte, hkk, WeightedAntiMonotoneNormSAT_eq,
        Set.mem_ofPred_eq]
      dsimp only [antiMainFormula]
      set B := 2 * leafCap d
      set M := F_list.length
      set brks := bracketsB B x.circuit.toCircuit.1 k
      have hB1 : 1 ≤ B := by have := leafCap_ge_two d; omega
      rw [hWCS_iff]
      constructor
      · rintro ⟨b, hwb, hfb⟩
        obtain ⟨F, hFin, hFval⟩ := List.any_eq_true.1 hfb
        obtain ⟨a, haM, hFget⟩ := List.mem_iff_getElem.1 hFin
        obtain ⟨u, hu_mono, hu_lt, hu_eq⟩ := exists_strictMono_of_weight b hwb
        let y := canonAssign M brks a k u
        have ⟨hwt, hZ, hBs, hBc⟩ :=
          canonAssign_spec (B := B) (n := x.circuit.toCircuit.1) (kk := k) rfl haM hu_lt
        refine ⟨y, hwt, ?_⟩
        rw [evalPureNorm_succ]
        simp only [↓reduceIte, List.all_append, Bool.and_eq_true, List.all_eq_true,
          List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rintro _ ⟨a₁, ha₁, a₂, ⟨ha₂, hlt⟩, rfl⟩
          have hlt' : a₁ < a₂ := of_decide_eq_true hlt
          rw [evalPureNorm_antiNegPair, hZ a₁ ha₁, hZ a₂ ha₂]
          by_cases h1 : a₁ = a
          · subst h1
            have hne : a₂ ≠ a₁ := by omega
            simp [hne]
          · simp [h1]
        · rintro _ ⟨i₁, hi₁, i₂, ⟨hi₂, hcond⟩, rfl⟩
          rw [evalPureNorm_antiNegPair]
          by_cases h1 : bitAssign y (M + i₁) = true
          · by_cases h2 : bitAssign y (M + i₂) = true
            · exfalso
              have hc1 := hBs i₁ hi₁ h1
              have hc2 := hBs i₂ hi₂ h2
              rw [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hcond
              rcases hcond with ⟨hlt, hmap⟩ | hinc
              · have hlt' : i₁ < i₂ := of_decide_eq_true hlt
                have hEq : brks.getD i₁ [] = brks.getD i₂ [] := by
                  have hmk : ∀ i (hi : i < brks.length),
                      (∀ p ∈ brks.getD i [], p.1 < k ∧ p.2 = u p.1) →
                      brks.getD i [] =
                        ((brks.getD i []).map Prod.fst).map (fun j => (j, u j)) := by
                    intro i hi hci
                    apply List.ext_getElem (by simp)
                    intro idx hidx1 hidx2
                    have hp := hci _ (List.getElem_mem hidx1)
                    simp only [List.map_map, List.getElem_map, Function.comp_apply]
                    exact Prod.ext rfl hp.2
                  rw [hmk i₁ hi₁ hc1, hmk i₂ hi₂ hc2, of_decide_eq_true hmap]
                rw [List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi₂] at hEq
                have :=
                  (List.Nodup.getElem_inj_iff (nodup_bracketsB B x.circuit.toCircuit.1 k)).1 hEq
                omega
              · rw [consistent_of_correct hu_mono hc1 hc2] at hinc; exact Bool.noConfusion hinc
            · rw [Bool.eq_false_iff.2 h2]; simp
          · rw [Bool.eq_false_iff.2 h1]; simp
        · rintro _ ⟨a', ha', H, hH, rfl⟩
          rw [evalPureNorm_succ]
          simp only [List.any_cons, evalPureNorm_pureLift, Bool.false_eq_true, ↓reduceIte,
            Bool.or_eq_true]
          rw [hZ a' ha']
          by_cases heq : a' = a
          · right; subst heq
            have hF' : F_list.getD a' [] = F := by rw [List.getD_eq_getElem _ _ ha', hFget]
            have htr := evalPureNorm_transGen (B₀ := leafCap d) hu_mono hu_lt (brks := brks) rfl
              hBs hBc false (2 * s + 2) true (by simp) (hF_leaf F hFin)
            have heval_eq : evalGen true F (selAssign k u) = evalGen true F (bitAssign b) :=
              evalGen_congr_of_leafBound (fun s hs => by simp [bitAssign_eq, hs, hu_eq s hs])
                (hF_leaf F hFin)
            rw [heval_eq, hFval] at htr
            rw [hF'] at hH
            rw [evalPureNorm_succ] at htr
            simp only [↓reduceIte, List.all_eq_true] at htr
            exact htr H hH
          · left; simp [heq]
      · rintro ⟨y, hwt, hev⟩
        rw [evalPureNorm_succ] at hev
        simp only [↓reduceIte, List.all_append, Bool.and_eq_true, List.all_eq_true,
          List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range] at hev
        obtain ⟨⟨hcZ, hcB⟩, hcF⟩ := hev
        have hnoZ : ∀ a₁ a₂ : Fin (M + brks.length), a₁.val < M → a₂.val < M → a₁ ≠ a₂ →
            y a₁ = true → y a₂ = false := by
          intro a₁ a₂ h₁ h₂ hne hy₁
          have hne' : a₁.val ≠ a₂.val := fun h => hne (Fin.ext h)
          by_cases hlt : a₁.val < a₂.val
          · have hcl := hcZ _ ⟨a₁.val, h₁, a₂.val, ⟨h₂, decide_eq_true hlt⟩, rfl⟩
            rw [evalPureNorm_antiNegPair] at hcl
            simp only [bitAssign_eq, a₁.isLt, a₂.isLt, ↓reduceDIte, hy₁, Bool.not_true,
              Bool.false_or, Bool.not_eq_true'] at hcl
            exact hcl
          · have hlt' : a₂.val < a₁.val := by omega
            have hcl := hcZ _ ⟨a₂.val, h₂, a₁.val, ⟨h₁, decide_eq_true hlt'⟩, rfl⟩
            rw [evalPureNorm_antiNegPair] at hcl
            simp only [bitAssign_eq, a₁.isLt, a₂.isLt, ↓reduceDIte, hy₁, Bool.not_true,
              Bool.or_false, Bool.not_eq_true'] at hcl
            exact hcl
        have hnoB : ∀ i₁ i₂ (h₁ : i₁ < brks.length) (h₂ : i₂ < brks.length), i₁ ≠ i₂ →
            (brks.getD i₁ []).map Prod.fst = (brks.getD i₂ []).map Prod.fst →
            y ⟨M + i₁, by omega⟩ = true → y ⟨M + i₂, by omega⟩ = false := by
          intro i₁ i₂ h₁ h₂ hne hmap hy₁
          by_cases hlt : i₁ < i₂
          · have hcl := hcB _ ⟨i₁, h₁, i₂, ⟨h₂, by rw [hmap]; simp [hlt]⟩, rfl⟩
            rw [evalPureNorm_antiNegPair] at hcl
            have hlt1 : M + i₁ < M + brks.length := by omega
            have hlt2 : M + i₂ < M + brks.length := by omega
            simp only [bitAssign_eq, hlt1, hlt2, ↓reduceDIte, hy₁, Bool.not_true, Bool.false_or,
              Bool.not_eq_true'] at hcl
            exact hcl
          · have hlt' : i₂ < i₁ := by omega
            have hcl := hcB _ ⟨i₂, h₂, i₁, ⟨h₁, by rw [hmap.symm]; simp [hlt']⟩, rfl⟩
            rw [evalPureNorm_antiNegPair] at hcl
            have hlt1 : M + i₁ < M + brks.length := by omega
            have hlt2 : M + i₂ < M + brks.length := by omega
            simp only [bitAssign_eq, hlt1, hlt2, ↓reduceDIte, hy₁, Bool.not_true, Bool.or_false,
              Bool.not_eq_true'] at hcl
            exact hcl
        obtain ⟨⟨a, hya, _⟩, hBdec⟩ := decode_atMostOne_blocks (B := B) rfl y hwt hnoZ hnoB
        have hcons_y : ∀ i₁ i₂ (h₁ : i₁ < brks.length) (h₂ : i₂ < brks.length),
            y ⟨M + i₁, by omega⟩ = true → y ⟨M + i₂, by omega⟩ = true →
            consistent (brks.getD i₁ []) (brks.getD i₂ []) = true := by
          intro i₁ i₂ h₁ h₂ hy₁ hy₂
          by_contra hinc
          have hinc' : consistent (brks.getD i₁ []) (brks.getD i₂ []) = false :=
            Bool.eq_false_iff.2 hinc
          have hcl := hcB _ ⟨i₁, h₁, i₂, ⟨h₂, by rw [hinc']; simp⟩, rfl⟩
          rw [evalPureNorm_antiNegPair] at hcl
          have hlt1 : M + i₁ < M + brks.length := by omega
          have hlt2 : M + i₂ < M + brks.length := by omega
          simp only [bitAssign_eq, hlt1, hlt2, ↓reduceDIte, hy₁, hy₂] at hcl
          exact Bool.noConfusion hcl
        obtain ⟨u, b, hu_mono, hu_lt, hwb, hbeq, hα_sound, hα_complete⟩ :=
          decode_to_bitString hB1 rfl hBdec hcons_y
        have hFin : F_list.getD a.val [] ∈ F_list := by
          rw [List.getD_eq_getElem _ _ a.isLt]; exact List.getElem_mem a.isLt
        refine ⟨b, hwb, List.any_eq_true.2 ⟨F_list.getD a.val [], hFin, ?_⟩⟩
        have htr := evalPureNorm_transGen (B₀ := leafCap d) hu_mono hu_lt (brks := brks) rfl
          hα_sound hα_complete false (2 * s + 2) true (by simp) (hF_leaf _ hFin)
        have hGtrue : evalPureNorm true false
            (transGen false (2 * s + 2) k M brks (F_list.getD a.val [])) (bitAssign y) = true := by
          rw [evalPureNorm_succ]
          simp only [↓reduceIte, List.all_eq_true]
          intro H hH
          have hcl := hcF _ ⟨a.val, a.isLt, H, hH, rfl⟩
          have hlt : a.val < M + brks.length := by omega
          rw [evalPureNorm_succ] at hcl
          simp only [List.any_cons, evalPureNorm_pureLift, Bool.false_eq_true, ↓reduceIte,
            bitAssign_eq, hlt, ↓reduceDIte, hya, Bool.not_true, Bool.false_or] at hcl
          exact hcl
        rw [hGtrue] at htr
        rw [evalGen_congr_of_leafBound hbeq (hF_leaf _ hFin), ← htr]


end

end Papers.arxiv_2208_12543
