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

public import Papers.arxiv_2208_12543.DowneyFellowsTrans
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

This module proves the three classical Downey–Fellows completeness theorems cited in Section 2 and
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

/-! ### Part 2: Even `t ≥ 4`, `WeightedMonotoneNormSAT t` (`theorem:df2even`) -/

/-- Monotone pair-conjunction `u ∧ v` lifted to `PureNormFormula (2 * s + 2)`. -/
@[expose] def monoPosPair (s u v : ℕ) : PureNormFormula (2 * s + 2) :=
  [pureLift (2 * s + 1) u, pureLift (2 * s + 1) v]

theorem evalPureNorm_monoPosPair (s u v : ℕ) (α : ℕ → Bool) :
    evalPureNorm true true (monoPosPair s u v) α = (α u && α v) := by
  unfold monoPosPair
  rw [evalPureNorm_succ]
  simp only [↓reduceIte, List.all_cons, List.all_nil, Bool.and_true, evalPureNorm_pureLift]

/-- Monotone formula for the main case (`1 ≤ k ≤ n`, `F_list ≠ []`). -/
@[expose] def monoMainFormula (s d n kk : ℕ) (F_list : List (GenNorm (2 * s + 4))) :
    PureNormFormula (2 * s + 4) :=
  let B := 2 * leafCap d
  let M := F_list.length
  let brks := bracketsB B n kk
  let idxs := indexListsB B kk
  let N := brks.length
  -- At least one formula selector `z_a`
  let cZ : PureNormFormula (2 * s + 4) :=
    [(List.range M).map fun a => pureLift (2 * s + 2) a]
  -- At least one bracket per index list `C ∈ idxs`
  let cB : PureNormFormula (2 * s + 4) :=
    idxs.map fun C =>
      ((List.range N).filter fun i => decide ((brks.getD i []).map Prod.fst = C)).map fun i =>
        pureLift (2 * s + 2) (M + i)
  -- Pairwise consistency: for every `(C₁, C₂)`, some consistent pair `(y_i ∧ y_j)` holds
  let cCons : PureNormFormula (2 * s + 4) :=
    idxs.flatMap fun C₁ =>
      idxs.map fun C₂ =>
        let is₁ := (List.range N).filter fun i => decide ((brks.getD i []).map Prod.fst = C₁)
        let is₂ := (List.range N).filter fun j => decide ((brks.getD j []).map Prod.fst = C₂)
        is₁.flatMap fun i =>
          (is₂.filter fun j => consistent (brks.getD i []) (brks.getD j [])).map fun j =>
            monoPosPair s (M + i) (M + j)
  -- Formula clauses gated by `⋁_{a' ≠ a} z_{a'}`
  let cF : PureNormFormula (2 * s + 4) :=
    (List.range M).flatMap fun a =>
      let otherZ := ((List.range M).filter (· != a)).map fun a' => pureLift (2 * s + 2) a'
      let G : PureNormFormula (2 * s + 4) :=
        transGen true (2 * s + 3) kk M brks (F_list.getD a [])
      G.map fun H => otherZ ++ H
  cZ ++ cB ++ cCons ++ cF

/-- Reduction from `WCSInstance (2 * s + 4) d` to `PureNormSATInstance (2 * s + 4)`
(monotone). -/
@[expose] def wcsToMonotone (s d : ℕ) (x : WCSInstance (2 * s + 4) d) :
    PureNormSATInstance (2 * s + 4) :=
  let n := x.circuit.toCircuit.1
  let gates := x.circuit.toCircuit.2.code.1
  let o := x.circuit.toCircuit.2.code.2.getD 0 0
  let k := x.weight
  let df := (normalize (2 * s + 4) d n gates o true).2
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
    ⟨F_list.length + brks.length, monoMainFormula s d n kk F_list, 1 + idxs.length⟩

theorem wcsToMonotone_mem_iff (s d : ℕ) (x : WCSInstance (2 * s + 4) d) :
    x ∈ WCS (2 * s + 4) d ↔ wcsToMonotone s d x ∈ WeightedMonotoneNormSAT (2 * s + 4) := by
  dsimp only [wcsToMonotone]
  set c := x.circuit.toCircuit.2
  set k := x.weight
  set df := (normalize (2 * s + 4) d x.circuit.toCircuit.1 c.code.1 (c.code.2.getD 0 0) true).2
  set F_list := expandDF df
  have ⟨hdf_leaf, hdf_eval⟩ := wcs_expandDF_spec x
  have hF_leaf : ∀ F ∈ F_list, GenLeafBound x.circuit.toCircuit.1 (leafCap d) F :=
    genLeafBound_expandDF hdf_leaf
  have hF_eval : ∀ b : Cslib.BitString x.circuit.toCircuit.1,
      F_list.any (fun F => evalGen true F (bitAssign b)) = c.eval Unbounded.interpretation b 0 :=
    fun b => by rw [← evalDF_eq_any_expandDF, hdf_eval b]
  have hWCS_iff : x ∈ WCS (2 * s + 4) d ↔
      ∃ b : Cslib.BitString x.circuit.toCircuit.1, Cslib.BitString.weight b = k ∧
        F_list.any (fun F => evalGen true F (bitAssign b)) = true := by
    simp only [WCS, Set.mem_ofPred_eq, hF_eval]; rfl
  by_cases hk0 : k = 0
  · simp only [hk0, beq_self_eq_true, ↓reduceIte]
    rw [wcs_zero_weight_iff x hk0]
    cases F_list.any (evalGenFalse true)
    · simp only [Bool.false_eq_true, ↓reduceIte, WeightedMonotoneNormSAT_eq, Set.mem_ofPred_eq,
        false_iff, not_exists, not_and]
      intro y _; simp [evalPureNorm_succ]
    · simp only [↓reduceIte, WeightedMonotoneNormSAT_eq, Set.mem_ofPred_eq, true_iff]
      exact ⟨fun i => i.elim0, by simp [Cslib.BitString.weight], by simp [evalPureNorm_succ]⟩
  · have hk0b : (k == 0) = false := beq_false_of_ne hk0
    simp only [hk0b, Bool.false_eq_true, ↓reduceIte]
    by_cases hbad : x.circuit.toCircuit.1 < k ∨ F_list.isEmpty = true
    · have hbadb : (decide (x.circuit.toCircuit.1 < k) || F_list.isEmpty) = true := by
        rcases hbad with h | h <;> simp [h]
      rw [hbadb]
      simp only [↓reduceIte, WeightedMonotoneNormSAT_eq, Set.mem_ofPred_eq]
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
      simp only [Bool.false_eq_true, ↓reduceIte, hkk, WeightedMonotoneNormSAT_eq, Set.mem_ofPred_eq]
      dsimp only [monoMainFormula]
      set B := 2 * leafCap d
      set M := F_list.length
      set brks := bracketsB B x.circuit.toCircuit.1 k
      set idxs := indexListsB B k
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
          List.mem_singleton, List.mem_flatMap, List.mem_map, List.mem_range]
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · rintro _ rfl
          rw [evalPureNorm_succ]
          simp only [Bool.false_eq_true, ↓reduceIte, List.any_map, List.any_eq_true,
            List.mem_range, Function.comp_apply, evalPureNorm_pureLift]
          exact ⟨a, haM, by rw [hZ a haM]; simp⟩
        · rintro _ ⟨C, hC, rfl⟩
          obtain ⟨i, hi, hget, hyi⟩ := hBc C hC
          rw [evalPureNorm_succ]
          simp only [Bool.false_eq_true, ↓reduceIte, List.any_map, List.any_eq_true,
            List.mem_filter, List.mem_range, Function.comp_apply, evalPureNorm_pureLift,
            decide_eq_true_eq]
          exact ⟨i, ⟨hi, by rw [hget]; simp [List.map_map, Function.comp_def]⟩, hyi⟩
        · rintro _ ⟨C₁, hC₁, C₂, hC₂, rfl⟩
          obtain ⟨i₁, hi₁, hget₁, hy₁⟩ := hBc C₁ hC₁
          obtain ⟨i₂, hi₂, hget₂, hy₂⟩ := hBc C₂ hC₂
          have hcons := consistent_of_correct hu_mono (hBs i₁ hi₁ hy₁) (hBs i₂ hi₂ hy₂)
          rw [evalPureNorm_succ]
          simp only [Bool.false_eq_true, ↓reduceIte, List.any_eq_true, List.mem_flatMap,
            List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
          exact ⟨monoPosPair s (M + i₁) (M + i₂),
            ⟨i₁, ⟨hi₁, by rw [hget₁]; simp [List.map_map, Function.comp_def]⟩,
              i₂, ⟨⟨hi₂, by rw [hget₂]; simp [List.map_map, Function.comp_def]⟩, hcons⟩, rfl⟩,
            by rw [evalPureNorm_monoPosPair, hy₁, hy₂]; rfl⟩
        · rintro _ ⟨a', ha', H, hH, rfl⟩
          rw [evalPureNorm_succ]
          simp only [Bool.false_eq_true, ↓reduceIte, List.any_append, Bool.or_eq_true,
            List.any_map, List.any_eq_true, List.mem_filter, List.mem_range, Function.comp_apply,
            evalPureNorm_pureLift, bne_iff_ne]
          by_cases heq : a' = a
          · right; subst heq
            have hF' : F_list.getD a' [] = F := by rw [List.getD_eq_getElem _ _ ha', hFget]
            have htr := evalPureNorm_transGen (B₀ := leafCap d) hu_mono hu_lt (brks := brks) rfl
              hBs hBc true (2 * s + 3) true (by
                have : (2 * s + 3) % 2 = 1 := by omega
                simp [this]) (hF_leaf F hFin)
            have heval_eq : evalGen true F (selAssign k u) = evalGen true F (bitAssign b) :=
              evalGen_congr_of_leafBound (fun s hs => by simp [bitAssign_eq, hs, hu_eq s hs])
                (hF_leaf F hFin)
            rw [heval_eq, hFval] at htr
            rw [hF'] at hH
            rw [evalPureNorm_succ] at htr
            simp only [↓reduceIte, List.all_eq_true] at htr
            have hH' := htr H hH
            rw [evalPureNorm_succ] at hH'
            simpa only [Bool.false_eq_true, ↓reduceIte, List.any_eq_true] using hH'
          · left
            exact ⟨a, ⟨haM, Ne.symm heq⟩, by rw [hZ a haM]; simp⟩
      · rintro ⟨y, hwt, hev⟩
        rw [evalPureNorm_succ] at hev
        simp only [↓reduceIte, List.all_append, Bool.and_eq_true, List.all_eq_true,
          List.mem_singleton, List.mem_flatMap, List.mem_map, List.mem_range] at hev
        obtain ⟨⟨⟨hcZ, hcB⟩, hcCons⟩, hcF⟩ := hev
        have hhasZ : ∃ a : Fin M, y ⟨a.val, by omega⟩ = true := by
          have hz := hcZ _ rfl
          rw [evalPureNorm_succ] at hz
          simp only [Bool.false_eq_true, ↓reduceIte, List.any_map, List.any_eq_true,
            List.mem_range, Function.comp_apply, evalPureNorm_pureLift] at hz
          obtain ⟨a, haM, hba⟩ := hz
          have hlt : a < M + brks.length := by omega
          exact ⟨⟨a, haM⟩, by simpa [bitAssign_eq, hlt] using hba⟩
        have hhasB : ∀ C ∈ idxs, ∃ (i : ℕ) (hi : i < brks.length),
            (brks.getD i []).map Prod.fst = C ∧ y ⟨M + i, by omega⟩ = true := by
          intro C hC
          have hb := hcB _ ⟨C, hC, rfl⟩
          rw [evalPureNorm_succ] at hb
          simp only [Bool.false_eq_true, ↓reduceIte, List.any_map, List.any_eq_true,
            List.mem_filter, List.mem_range, Function.comp_apply, evalPureNorm_pureLift,
            decide_eq_true_eq] at hb
          obtain ⟨i, ⟨hi, hmap⟩, hbi⟩ := hb
          have hlt : M + i < M + brks.length := by omega
          exact ⟨i, hi, hmap, by simpa [bitAssign_eq, hlt] using hbi⟩
        obtain ⟨⟨a, hya, huniqZ⟩, hBdec⟩ :=
          decode_atLeastOne_blocks (B := B) rfl y hwt hhasZ hhasB
        have hcons_y : ∀ i₁ i₂ (h₁ : i₁ < brks.length) (h₂ : i₂ < brks.length),
            y ⟨M + i₁, by omega⟩ = true → y ⟨M + i₂, by omega⟩ = true →
            consistent (brks.getD i₁ []) (brks.getD i₂ []) = true := by
          intro i₁ i₂ h₁ h₂ hy₁ hy₂
          have hCin : ∀ i (hi : i < brks.length), (brks.getD i []).map Prod.fst ∈ idxs := by
            intro i hi
            have hmem : brks.getD i [] ∈ bracketsB B x.circuit.toCircuit.1 k := by
              rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
            have hbr := mem_bracketsB.1 hmem
            rw [mem_indexListsB]
            refine ⟨by simpa using hbr.1, fun j hj => ?_⟩
            obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hj
            exact (hbr.2 p hp).1
          have hC₁ := hCin i₁ h₁
          have hC₂ := hCin i₂ h₂
          have hcl := hcCons _ ⟨_, hC₁, _, hC₂, rfl⟩
          rw [evalPureNorm_succ] at hcl
          simp only [Bool.false_eq_true, ↓reduceIte, List.any_eq_true, List.mem_flatMap,
            List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hcl
          obtain ⟨_, ⟨j₁, ⟨hj₁, hmap₁⟩, j₂, ⟨⟨hj₂, hmap₂⟩, hcons⟩, rfl⟩, hpair⟩ := hcl
          rw [evalPureNorm_monoPosPair, Bool.and_eq_true] at hpair
          have hlt1 : M + j₁ < M + brks.length := by omega
          have hlt2 : M + j₂ < M + brks.length := by omega
          have hyj₁ : y ⟨M + j₁, hlt1⟩ = true := by simpa [bitAssign_eq, hlt1] using hpair.1
          have hyj₂ : y ⟨M + j₂, hlt2⟩ = true := by simpa [bitAssign_eq, hlt2] using hpair.2
          obtain ⟨_, _, _, _, hu₁⟩ := hBdec _ hC₁
          obtain ⟨_, _, _, _, hu₂⟩ := hBdec _ hC₂
          have e1 : j₁ = i₁ :=
            (hu₁ j₁ hj₁ hmap₁ hyj₁).trans (hu₁ i₁ h₁ rfl hy₁).symm
          have e2 : j₂ = i₂ :=
            (hu₂ j₂ hj₂ hmap₂ hyj₂).trans (hu₂ i₂ h₂ rfl hy₂).symm
          rwa [e1, e2] at hcons
        obtain ⟨u, b, hu_mono, hu_lt, hwb, hbeq, hα_sound, hα_complete⟩ :=
          decode_to_bitString hB1 rfl hBdec hcons_y
        have hFin : F_list.getD a.val [] ∈ F_list := by
          rw [List.getD_eq_getElem _ _ a.isLt]; exact List.getElem_mem a.isLt
        refine ⟨b, hwb, List.any_eq_true.2 ⟨F_list.getD a.val [], hFin, ?_⟩⟩
        have htr := evalPureNorm_transGen (B₀ := leafCap d) hu_mono hu_lt (brks := brks) rfl
          hα_sound hα_complete true (2 * s + 3) true (by
            have : (2 * s + 3) % 2 = 1 := by omega
            simp [this]) (hF_leaf _ hFin)
        have hGtrue : evalPureNorm true true
            (transGen true (2 * s + 3) k M brks (F_list.getD a.val [])) (bitAssign y) = true := by
          rw [evalPureNorm_succ]
          simp only [↓reduceIte, List.all_eq_true]
          intro H hH
          have hcl := hcF _ ⟨a.val, a.isLt, H, hH, rfl⟩
          rw [evalPureNorm_succ] at hcl
          simp only [Bool.false_eq_true, ↓reduceIte, List.any_append, Bool.or_eq_true,
            List.any_map, List.any_eq_true, List.mem_filter, List.mem_range, Function.comp_apply,
            evalPureNorm_pureLift, bne_iff_ne] at hcl
          rcases hcl with ⟨a', ⟨ha', hne⟩, hba'⟩ | hHt
          · have hlt : a' < M + brks.length := by omega
            have hya' : y ⟨a', hlt⟩ = true := by simpa [bitAssign_eq, hlt] using hba'
            have := huniqZ ⟨a', ha'⟩ hya'
            exact (hne (congrArg Fin.val this)).elim
          · rw [evalPureNorm_succ]
            simpa only [Bool.false_eq_true, ↓reduceIte, List.any_eq_true] using hHt
        rw [hGtrue] at htr
        rw [evalGen_congr_of_leafBound hbeq (hF_leaf _ hFin), ← htr]

/-! ### Part 3: `t = 2`, `WeightedNormSAT 2` -/

/-- `2`-CNF formula for the main case (`1 ≤ k ≤ n`, `F_list ≠ []`). -/
@[expose] def normTwoMainFormula (d n kk : ℕ) (F_list : List (GenNorm 2)) : NormFormula 2 :=
  let B := 2 * leafCap d
  let M := F_list.length
  let brks := bracketsB B n kk
  let idxs := indexListsB B kk
  let N := brks.length
  let cZ : NormFormula 2 := [(List.range M).map fun a => (a, true)]
  let cB : NormFormula 2 :=
    idxs.map fun C =>
      ((List.range N).filter fun i => decide ((brks.getD i []).map Prod.fst = C)).map fun i =>
        (M + i, true)
  let cCons : NormFormula 2 :=
    (List.range N).flatMap fun i₁ =>
      ((List.range N).filter fun i₂ => !consistent (brks.getD i₁ []) (brks.getD i₂ [])).map
        fun i₂ => [(M + i₁, false), (M + i₂, false)]
  let cF : NormFormula 2 :=
    (List.range M).flatMap fun a =>
      let G : NormFormula 2 := (transGen true 1 kk M brks (F_list.getD a [])).toNorm true
      G.map fun H => (a, false) :: H
  cZ ++ cB ++ cCons ++ cF

/-- Reduction from `WCSInstance 2 d` to `NormSATInstance 2`. -/
@[expose] def wcsToNormTwo (d : ℕ) (x : WCSInstance 2 d) : NormSATInstance 2 :=
  let n := x.circuit.toCircuit.1
  let gates := x.circuit.toCircuit.2.code.1
  let o := x.circuit.toCircuit.2.code.2.getD 0 0
  let k := x.weight
  let df := (normalize 2 d n gates o true).2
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
    ⟨F_list.length + brks.length, normTwoMainFormula d n kk F_list, 1 + idxs.length⟩

theorem wcsToNormTwo_mem_iff (d : ℕ) (x : WCSInstance 2 d) :
    x ∈ WCS 2 d ↔ wcsToNormTwo d x ∈ WeightedNormSAT 2 := by
  dsimp only [wcsToNormTwo]
  set c := x.circuit.toCircuit.2
  set k := x.weight
  set df := (normalize 2 d x.circuit.toCircuit.1 c.code.1 (c.code.2.getD 0 0) true).2
  set F_list := expandDF df
  have ⟨hdf_leaf, hdf_eval⟩ := wcs_expandDF_spec x
  have hF_leaf : ∀ F ∈ F_list, GenLeafBound x.circuit.toCircuit.1 (leafCap d) F :=
    genLeafBound_expandDF hdf_leaf
  have hF_eval : ∀ b : Cslib.BitString x.circuit.toCircuit.1,
      F_list.any (fun F => evalGen true F (bitAssign b)) = c.eval Unbounded.interpretation b 0 :=
    fun b => by rw [← evalDF_eq_any_expandDF, hdf_eval b]
  have hWCS_iff : x ∈ WCS 2 d ↔
      ∃ b : Cslib.BitString x.circuit.toCircuit.1, Cslib.BitString.weight b = k ∧
        F_list.any (fun F => evalGen true F (bitAssign b)) = true := by
    simp only [WCS, Set.mem_ofPred_eq, hF_eval]; rfl
  by_cases hk0 : k = 0
  · simp only [hk0, beq_self_eq_true, ↓reduceIte]
    rw [wcs_zero_weight_iff x hk0]
    cases F_list.any (evalGenFalse true)
    · simp only [Bool.false_eq_true, ↓reduceIte, WeightedNormSAT_eq, Set.mem_ofPred_eq,
        false_iff, not_exists, not_and]
      intro y _; simp [evalNorm_succ]
    · simp only [↓reduceIte, WeightedNormSAT_eq, Set.mem_ofPred_eq, true_iff]
      exact ⟨fun i => i.elim0, by simp [Cslib.BitString.weight], by simp [evalNorm_succ]⟩
  · have hk0b : (k == 0) = false := beq_false_of_ne hk0
    simp only [hk0b, Bool.false_eq_true, ↓reduceIte]
    by_cases hbad : x.circuit.toCircuit.1 < k ∨ F_list.isEmpty = true
    · have hbadb : (decide (x.circuit.toCircuit.1 < k) || F_list.isEmpty) = true := by
        rcases hbad with h | h <;> simp [h]
      rw [hbadb]
      simp only [↓reduceIte, WeightedNormSAT_eq, Set.mem_ofPred_eq]
      constructor
      · intro hx
        obtain ⟨b, hwb, hfb⟩ := hWCS_iff.1 hx
        rcases hbad with hlt | hemp
        · have hle : Cslib.BitString.weight b ≤ x.circuit.toCircuit.1 := by
            simpa [Fintype.card_fin] using Cslib.BitString.weight_le b
          omega
        · rw [List.isEmpty_iff.1 hemp] at hfb; simp at hfb
      · rintro ⟨y, _, hev⟩; simp [evalNorm_succ] at hev
    · push Not at hbad
      have hbadb : (decide (x.circuit.toCircuit.1 < k) || F_list.isEmpty) = false := by
        simp [Nat.not_lt.2 hbad.1, Bool.eq_false_iff.2 hbad.2]
      have hkk : min x.circuit.toCircuit.1 k = k := Nat.min_eq_right hbad.1
      rw [hbadb]
      simp only [Bool.false_eq_true, ↓reduceIte, hkk, WeightedNormSAT_eq, Set.mem_ofPred_eq]
      dsimp only [normTwoMainFormula]
      set B := 2 * leafCap d
      set M := F_list.length
      set brks := bracketsB B x.circuit.toCircuit.1 k
      set idxs := indexListsB B k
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
        rw [evalNorm_succ]
        simp only [↓reduceIte, List.all_append, Bool.and_eq_true, List.all_eq_true,
          List.mem_singleton, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · rintro _ rfl
          rw [evalNorm_succ]
          simp only [Bool.false_eq_true, ↓reduceIte, List.any_map, List.any_eq_true,
            List.mem_range, Function.comp_apply, evalNorm_zero]
          exact ⟨a, haM, by rw [hZ a haM]; simp⟩
        · rintro _ ⟨C, hC, rfl⟩
          obtain ⟨i, hi, hget, hyi⟩ := hBc C hC
          rw [evalNorm_succ]
          simp only [Bool.false_eq_true, ↓reduceIte, List.any_map, List.any_eq_true,
            List.mem_filter, List.mem_range, Function.comp_apply, evalNorm_zero, decide_eq_true_eq]
          exact ⟨i, ⟨hi, by rw [hget]; simp [List.map_map, Function.comp_def]⟩, hyi⟩
        · rintro _ ⟨i₁, hi₁, i₂, ⟨hi₂, hinc⟩, rfl⟩
          rw [evalNorm_succ]
          simp only [Bool.false_eq_true, ↓reduceIte, List.any_cons, List.any_nil, evalNorm_zero,
            Bool.or_false, Bool.or_eq_true, Bool.not_eq_true']
          by_cases h1 : bitAssign y (M + i₁) = true
          · by_cases h2 : bitAssign y (M + i₂) = true
            · exfalso
              rw [Bool.not_eq_true',
                consistent_of_correct hu_mono (hBs i₁ hi₁ h1) (hBs i₂ hi₂ h2)] at hinc
              exact Bool.noConfusion hinc
            · exact Or.inr (Bool.eq_false_iff.2 h2)
          · exact Or.inl (Bool.eq_false_iff.2 h1)
        · rintro _ ⟨a', ha', H, hH, rfl⟩
          rw [evalNorm_succ]
          simp only [Bool.false_eq_true, ↓reduceIte, List.any_cons, evalNorm_zero, Bool.or_eq_true]
          rw [hZ a' ha']
          by_cases heq : a' = a
          · right; subst heq
            have hF' : F_list.getD a' [] = F := by rw [List.getD_eq_getElem _ _ ha', hFget]
            have htr := evalPureNorm_transGen (B₀ := leafCap d) hu_mono hu_lt (brks := brks) rfl
              hBs hBc true 1 true (by decide) (hF_leaf F hFin)
            have heval_eq : evalGen true F (selAssign k u) = evalGen true F (bitAssign b) :=
              evalGen_congr_of_leafBound (fun s hs => by simp [bitAssign_eq, hs, hu_eq s hs])
                (hF_leaf F hFin)
            rw [heval_eq, hFval, ← evalNorm_toNorm] at htr
            rw [hF'] at hH
            rw [evalNorm_succ] at htr
            simp only [↓reduceIte, List.all_eq_true] at htr
            exact htr H hH
          · left; simp [heq]
      · rintro ⟨y, hwt, hev⟩
        rw [evalNorm_succ] at hev
        simp only [↓reduceIte, List.all_append, Bool.and_eq_true, List.all_eq_true,
          List.mem_singleton, List.mem_flatMap, List.mem_map, List.mem_filter,
          List.mem_range] at hev
        obtain ⟨⟨⟨hcZ, hcB⟩, hcCons⟩, hcF⟩ := hev
        have hhasZ : ∃ a : Fin M, y ⟨a.val, by omega⟩ = true := by
          have hz := hcZ _ rfl
          rw [evalNorm_succ] at hz
          simp only [Bool.false_eq_true, ↓reduceIte, List.any_map, List.any_eq_true,
            List.mem_range, Function.comp_apply, evalNorm_zero] at hz
          obtain ⟨a, haM, hba⟩ := hz
          have hlt : a < M + brks.length := by omega
          exact ⟨⟨a, haM⟩, by simpa [bitAssign_eq, hlt] using hba⟩
        have hhasB : ∀ C ∈ idxs, ∃ (i : ℕ) (hi : i < brks.length),
            (brks.getD i []).map Prod.fst = C ∧ y ⟨M + i, by omega⟩ = true := by
          intro C hC
          have hb := hcB _ ⟨C, hC, rfl⟩
          rw [evalNorm_succ] at hb
          simp only [Bool.false_eq_true, ↓reduceIte, List.any_map, List.any_eq_true,
            List.mem_filter, List.mem_range, Function.comp_apply, evalNorm_zero,
              decide_eq_true_eq] at hb
          obtain ⟨i, ⟨hi, hmap⟩, hbi⟩ := hb
          have hlt : M + i < M + brks.length := by omega
          exact ⟨i, hi, hmap, by simpa [bitAssign_eq, hlt] using hbi⟩
        obtain ⟨⟨a, hya, _⟩, hBdec⟩ :=
          decode_atLeastOne_blocks (B := B) rfl y hwt hhasZ hhasB
        have hcons_y : ∀ i₁ i₂ (h₁ : i₁ < brks.length) (h₂ : i₂ < brks.length),
            y ⟨M + i₁, by omega⟩ = true → y ⟨M + i₂, by omega⟩ = true →
            consistent (brks.getD i₁ []) (brks.getD i₂ []) = true := by
          intro i₁ i₂ h₁ h₂ hy₁ hy₂
          by_contra hinc
          have hinc' : consistent (brks.getD i₁ []) (brks.getD i₂ []) = false :=
            Bool.eq_false_iff.2 hinc
          have hcl := hcCons _ ⟨i₁, h₁, i₂, ⟨h₂, by rw [hinc']; simp⟩, rfl⟩
          have hlt1 : M + i₁ < M + brks.length := by omega
          have hlt2 : M + i₂ < M + brks.length := by omega
          rw [evalNorm_succ] at hcl
          simp only [Bool.false_eq_true, ↓reduceIte, List.any_cons, List.any_nil, evalNorm_zero,
            Bool.or_false, bitAssign_eq, hlt1, hlt2, ↓reduceDIte, hy₁, hy₂] at hcl
          exact Bool.noConfusion hcl
        obtain ⟨u, b, hu_mono, hu_lt, hwb, hbeq, hα_sound, hα_complete⟩ :=
          decode_to_bitString hB1 rfl hBdec hcons_y
        have hFin : F_list.getD a.val [] ∈ F_list := by
          rw [List.getD_eq_getElem _ _ a.isLt]; exact List.getElem_mem a.isLt
        refine ⟨b, hwb, List.any_eq_true.2 ⟨F_list.getD a.val [], hFin, ?_⟩⟩
        have htr := evalPureNorm_transGen (B₀ := leafCap d) hu_mono hu_lt (brks := brks) rfl
          hα_sound hα_complete true 1 true (by decide) (hF_leaf _ hFin)
        rw [← evalNorm_toNorm] at htr
        have hGtrue : evalNorm true
            ((transGen true 1 k M brks (F_list.getD a.val [])).toNorm true)
            (bitAssign y) = true := by
          rw [evalNorm_succ]
          simp only [↓reduceIte, List.all_eq_true]
          intro H hH
          have hcl := hcF _ ⟨a.val, a.isLt, H, hH, rfl⟩
          have hlt : a.val < M + brks.length := by omega
          rw [evalNorm_succ] at hcl
          simp only [Bool.false_eq_true, ↓reduceIte, List.any_cons, evalNorm_zero,
            bitAssign_eq, hlt, ↓reduceDIte, hya, Bool.not_true, Bool.false_or] at hcl
          exact hcl
        rw [hGtrue] at htr
        rw [evalGen_congr_of_leafBound hbeq (hF_leaf _ hFin), ← htr]

/-! ### Polynomial-time computability of the three reductions -/

section PolyReductions

attribute [local fun_prop] computableInPolyTime_consistent computableInPolyTime_pureLift

private theorem computableInPolyTime_wcs_expandDF (s d : ℕ) :
    ComputableInPolyTime
      (fun x : WCSInstance (s + 1) d =>
        expandDF (normalize (s + 1) d x.circuit.toCircuit.1 x.circuit.toCircuit.2.code.1
          (x.circuit.toCircuit.2.code.2.getD 0 0) true).2)
      (encWCS (s + 1) d) (encList (encGenNorm (s + 1))) := by
  have hwc := encWCS_circuit_polyTime (t := s + 1) (d := d) .id'
  have hn := WeftCircuit.computableInPolyTime_numInputs hwc
  have hg := WeftCircuit.computableInPolyTime_gates hwc
  have houts := WeftCircuit.computableInPolyTime_outputs hwc
  have ho : ComputableInPolyTime
      (fun x : WCSInstance (s + 1) d => x.circuit.toCircuit.2.code.2.getD 0 0)
      (encWCS (s + 1) d) encNat :=
    ComputableInPolyTime.listGetDWithInput (fallback := 0) houts
      (ComputableInPolyTime.const (encOut := encUnary) 0)
  have hnorm := (computableInPolyTime_normalize d (s + 1)).comp
    ((hn.prod hg).prod (ho.prod (ComputableInPolyTime.const (encOut := encBool) true)))
  exact (computableInPolyTime_expandDF s).comp ((ComputableInPolyTime.snd _ _).comp hnorm)

private theorem computableInPolyTime_antiNegPair (s : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => antiNegPair s p.1 p.2)
      (encPair encNat encNat) (encPureNormFormula (2 * s + 2)) := by
  simp only [antiNegPair_eq]
  exact ComputableInPolyTime.cons'
    ((computableInPolyTime_pureLift (2 * s + 1)).comp (ComputableInPolyTime.fst _ _))
    (ComputableInPolyTime.cons'
      ((computableInPolyTime_pureLift (2 * s + 1)).comp (ComputableInPolyTime.snd _ _))
      (ComputableInPolyTime.const (encOut := encPureNormFormula (2 * s + 2)) []))

private theorem computableInPolyTime_monoPosPair (s : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => monoPosPair s p.1 p.2)
      (encPair encNat encNat) (encPureNormFormula (2 * s + 2)) := by
  unfold monoPosPair
  exact ComputableInPolyTime.cons'
    ((computableInPolyTime_pureLift (2 * s + 1)).comp (ComputableInPolyTime.fst _ _))
    (ComputableInPolyTime.cons'
      ((computableInPolyTime_pureLift (2 * s + 1)).comp (ComputableInPolyTime.snd _ _))
      (ComputableInPolyTime.const (encOut := encPureNormFormula (2 * s + 2)) []))

private theorem computableInPolyTime_antiMainFormula (s d : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (GenNorm (2 * s + 3)) =>
        antiMainFormula s d p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList (encGenNorm (2 * s + 3))))
      (encPureNormFormula (2 * s + 3)) := by
  let γ := (ℕ × ℕ) × List (GenNorm (2 * s + 3))
  let encIn : γ ↪ List Bool :=
    encPair (encPair encUnary encUnary) (encList (encGenNorm (2 * s + 3)))
  have hn : ComputableInPolyTime (fun p : γ => p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hkk : ComputableInPolyTime (fun p : γ => p.1.2) encIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hF : ComputableInPolyTime (fun p : γ => p.2) encIn (encList (encGenNorm (2 * s + 3))) :=
    ComputableInPolyTime.snd _ _
  have hM : ComputableInPolyTime (fun p : γ => p.2.length) encIn encUnary :=
    (ComputableInPolyTime.length_list (encGenNorm (2 * s + 3))).comp hF
  have hbrks := computableInPolyTime_bracketsB (2 * leafCap d) hn hkk
  have hN : ComputableInPolyTime (fun p : γ => (bracketsB (2 * leafCap d) p.1.1 p.1.2).length)
      encIn encUnary :=
    (ComputableInPolyTime.length_list _).comp hbrks
  have hcZ : ComputableInPolyTime
      (fun p : γ =>
        (List.range p.2.length).flatMap fun a₁ =>
          ((List.range p.2.length).filter (a₁ < ·)).map fun a₂ => antiNegPair s a₁ a₂)
      encIn (encList (encPureNormFormula (2 * s + 2))) := by
    have hrM : ComputableInPolyTime (fun p : γ => List.range p.2.length)
        encIn (encList encUnary) :=
      ComputableInPolyTime.range.comp hM
    refine ComputableInPolyTime.flatMapWithInput hrM ?_
    have hfilt : ComputableInPolyTime
        (fun x : γ × ℕ => (List.range x.1.2.length).filter (x.2 < ·))
        (encPair encIn encUnary) (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (hrM.comp (ComputableInPolyTime.fst _ _)) ?_
      exact (ComputableInPolyTime.binary_lt'
        (ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))).of_enc_eq
          fun _ => rfl
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    have h1 : ComputableInPolyTime
        (fun x : (γ × ℕ) × ℕ => x.1.2)
        (encPair (encPair encIn encUnary) encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    have h2 : ComputableInPolyTime
        (fun x : (γ × ℕ) × ℕ => x.2)
        (encPair (encPair encIn encUnary) encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
    exact ((computableInPolyTime_antiNegPair s).comp (h1.prod h2)).of_enc_eq fun _ => rfl
  have hcB : ComputableInPolyTime
      (fun p : γ =>
        let brks := bracketsB (2 * leafCap d) p.1.1 p.1.2
        (List.range brks.length).flatMap fun i₁ =>
          ((List.range brks.length).filter fun i₂ =>
            (i₁ < i₂ && decide ((brks.getD i₁ []).map Prod.fst =
              (brks.getD i₂ []).map Prod.fst)) ||
            !consistent (brks.getD i₁ []) (brks.getD i₂ [])).map fun i₂ =>
              antiNegPair s (p.2.length + i₁) (p.2.length + i₂))
      encIn (encList (encPureNormFormula (2 * s + 2))) := by
    have hrN : ComputableInPolyTime
        (fun p : γ => List.range (bracketsB (2 * leafCap d) p.1.1 p.1.2).length)
        encIn (encList encUnary) := ComputableInPolyTime.range.comp hN
    refine ComputableInPolyTime.flatMapWithInput hrN ?_
    have hfilt : ComputableInPolyTime
        (fun x : γ × ℕ =>
          let brks := bracketsB (2 * leafCap d) x.1.1.1 x.1.1.2
          (List.range brks.length).filter fun i₂ =>
            (x.2 < i₂ && decide ((brks.getD x.2 []).map Prod.fst =
              (brks.getD i₂ []).map Prod.fst)) ||
            !consistent (brks.getD x.2 []) (brks.getD i₂ []))
        (encPair encIn encUnary) (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (hrN.comp (ComputableInPolyTime.fst _ _)) ?_
      have hbr' : ComputableInPolyTime
          (fun y : (γ × ℕ) × ℕ => bracketsB (2 * leafCap d) y.1.1.1.1 y.1.1.1.2)
          (encPair (encPair encIn encUnary) encUnary)
          (encList (encList (encPair encUnary encUnary))) :=
        hbrks.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
      have hi1 : ComputableInPolyTime (fun y : (γ × ℕ) × ℕ => y.1.2)
          (encPair (encPair encIn encUnary) encUnary) encUnary :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hi2 : ComputableInPolyTime (fun y : (γ × ℕ) × ℕ => y.2)
          (encPair (encPair encIn encUnary) encUnary) encUnary :=
        ComputableInPolyTime.snd _ _
      have hP1 : ComputableInPolyTime
          (fun y : (γ × ℕ) × ℕ =>
            (bracketsB (2 * leafCap d) y.1.1.1.1 y.1.1.1.2).getD y.1.2 [])
          (encPair (encPair encIn encUnary) encUnary) (encList (encPair encUnary encUnary)) :=
        ComputableInPolyTime.listGetDWithInput (fallback := []) hbr' hi1
      have hP2 : ComputableInPolyTime
          (fun y : (γ × ℕ) × ℕ =>
            (bracketsB (2 * leafCap d) y.1.1.1.1 y.1.1.1.2).getD y.2 [])
          (encPair (encPair encIn encUnary) encUnary) (encList (encPair encUnary encUnary)) :=
        ComputableInPolyTime.listGetDWithInput (fallback := []) hbr' hi2
      polytime
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    have hM' : ComputableInPolyTime (fun y : (γ × ℕ) × ℕ => y.1.1.2.length)
        (encPair (encPair encIn encUnary) encUnary) encUnary :=
      hM.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have h1 := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' hM'
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
    have h2 := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' hM' (ComputableInPolyTime.snd _ _))
    exact ((computableInPolyTime_antiNegPair s).comp (h1.prod h2)).of_enc_eq fun _ => rfl
  have hcF : ComputableInPolyTime
      (fun p : γ =>
        (List.range p.2.length).flatMap fun a =>
          (transGen false (2 * s + 2) p.1.2 p.2.length (bracketsB (2 * leafCap d) p.1.1 p.1.2)
            (p.2.getD a [])).map fun H => pureLift (2 * s + 1) a :: H)
      encIn (encList (encPureNormFormula (2 * s + 2))) := by
    have hrM := ComputableInPolyTime.range.comp hM
    refine ComputableInPolyTime.flatMapWithInput hrM ?_
    have hFa : ComputableInPolyTime (fun x : γ × ℕ => x.1.2.getD x.2 [])
        (encPair encIn encUnary) (encGenNorm (2 * s + 3)) :=
      ComputableInPolyTime.listGetDWithInput (fallback := [])
        (hF.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _)
    have hG : ComputableInPolyTime
        (fun x : γ × ℕ =>
          transGen false (2 * s + 2) x.1.1.2 x.1.2.length
            (bracketsB (2 * leafCap d) x.1.1.1 x.1.1.2) (x.1.2.getD x.2 []))
        (encPair encIn encUnary) (encPureNormFormula (2 * s + 3)) :=
      (computableInPolyTime_transGen false (2 * s + 2)).comp
        (((hkk.comp (ComputableInPolyTime.fst _ _)).prod
          ((hM.comp (ComputableInPolyTime.fst _ _)).prod
            (hbrks.comp (ComputableInPolyTime.fst _ _)))).prod hFa)
    refine ComputableInPolyTime.mapWithInput hG ?_
    exact ComputableInPolyTime.cons'
      ((computableInPolyTime_pureLift (2 * s + 1)).comp
        (ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))))
      (ComputableInPolyTime.snd _ _)
  exact (hcZ.listAppend' hcB).listAppend' hcF

private lemma poly_wcs_weight_zero (t d : ℕ) :
    ComputableInPolyTime (fun x : WCSInstance t d => x.weight == 0) (encWCS t d) encBool :=
  ((ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBool) (!·)).comp
    (ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.const (encOut := encNat) 0)
      (encWCS_weight_polyTime (t := t) (d := d) .id'))).of_enc_eq fun x =>
        congrArg encBool (by dsimp only [Function.comp_apply]; cases x.weight <;> rfl)

theorem computableInPolyTime_wcsToAntiMonotone (s d : ℕ) :
    ComputableInPolyTime (wcsToAntiMonotone s d)
      (encWCS (2 * s + 3) d) (encPureNormSAT (2 * s + 3)) := by
  have hwc := encWCS_circuit_polyTime (t := 2 * s + 3) (d := d) .id'
  have hn := WeftCircuit.computableInPolyTime_numInputs hwc
  have hk := encWCS_weight_polyTime (t := 2 * s + 3) (d := d) .id'
  have hF := computableInPolyTime_wcs_expandDF (2 * s + 2) d
  have hkk : ComputableInPolyTime
      (fun x : WCSInstance (2 * s + 3) d => min x.circuit.toCircuit.1 x.weight)
      (encWCS (2 * s + 3) d) encUnary :=
    ComputableInPolyTime.binary_min_unary' hn hk
  have hbrks := computableInPolyTime_bracketsB (2 * leafCap d) hn hkk
  have hidxs := computableInPolyTime_indexListsB (2 * leafCap d) hkk
  have hM := (ComputableInPolyTime.length_list (encGenNorm (2 * s + 3))).comp hF
  have hN := (ComputableInPolyTime.length_list _).comp hbrks
  have hI := (ComputableInPolyTime.length_list _).comp hidxs
  have hmain := computableInPolyTime_pureNormSAT_mk
    (ComputableInPolyTime.unary_add' hM hN)
    ((computableInPolyTime_antiMainFormula s d).comp ((hn.prod hkk).prod hF))
    (ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const (encOut := encUnary) 1) hI))
  have hk0 := poly_wcs_weight_zero (2 * s + 3) d
  have hany0 : ComputableInPolyTime
      (fun x : WCSInstance (2 * s + 3) d =>
        (expandDF (normalize (2 * s + 3) d x.circuit.toCircuit.1 x.circuit.toCircuit.2.code.1
          (x.circuit.toCircuit.2.code.2.getD 0 0) true).2).any (evalGenFalse true))
      (encWCS (2 * s + 3) d) encBool :=
    ComputableInPolyTime.anyWithInput hF
      ((computableInPolyTime_evalGenFalse (2 * s + 3) true).comp (ComputableInPolyTime.snd _ _))
  have hbad : ComputableInPolyTime
      (fun x : WCSInstance (2 * s + 3) d =>
        decide (x.circuit.toCircuit.1 < x.weight) ||
        (expandDF (normalize (2 * s + 3) d x.circuit.toCircuit.1 x.circuit.toCircuit.2.code.1
          (x.circuit.toCircuit.2.code.2.getD 0 0) true).2).isEmpty)
      (encWCS (2 * s + 3) d) encBool := by
    have hlt := ComputableInPolyTime.binary_lt' (ComputableInPolyTime.unary_to_binary.comp hn) hk
    have hemp := (ComputableInPolyTime.listIsEmpty' (encGenNorm (2 * s + 3))).comp hF
    exact (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool) (encOut := encBool)
      (fun p : Bool × Bool => p.1 || p.2)).comp (hlt.prod hemp)
  have hsat : ComputableInPolyTime
      (fun _ : WCSInstance (2 * s + 3) d => (⟨0, [], 0⟩ : PureNormSATInstance (2 * s + 3)))
      (encWCS (2 * s + 3) d) (encPureNormSAT (2 * s + 3)) := ComputableInPolyTime.const _
  have hunsat : ComputableInPolyTime
      (fun _ : WCSInstance (2 * s + 3) d => (⟨0, [[]], 0⟩ : PureNormSATInstance (2 * s + 3)))
      (encWCS (2 * s + 3) d) (encPureNormSAT (2 * s + 3)) := ComputableInPolyTime.const _
  exact (ComputableInPolyTime.ite' hk0
    (ComputableInPolyTime.ite' hany0 hsat hunsat)
    (ComputableInPolyTime.ite' hbad hunsat hmain)).of_enc_eq fun x =>
      congrArg (encPureNormSAT (2 * s + 3)) <| by
        dsimp only [wcsToAntiMonotone_eq]; rfl

private theorem computableInPolyTime_monoMainFormula (s d : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (GenNorm (2 * s + 4)) =>
        monoMainFormula s d p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList (encGenNorm (2 * s + 4))))
      (encPureNormFormula (2 * s + 4)) := by
  let γ := (ℕ × ℕ) × List (GenNorm (2 * s + 4))
  let encIn : γ ↪ List Bool :=
    encPair (encPair encUnary encUnary) (encList (encGenNorm (2 * s + 4)))
  have hn : ComputableInPolyTime (fun p : γ => p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hkk : ComputableInPolyTime (fun p : γ => p.1.2) encIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hF : ComputableInPolyTime (fun p : γ => p.2) encIn (encList (encGenNorm (2 * s + 4))) :=
    ComputableInPolyTime.snd _ _
  have hM : ComputableInPolyTime (fun p : γ => p.2.length) encIn encUnary :=
    (ComputableInPolyTime.length_list (encGenNorm (2 * s + 4))).comp hF
  have hbrks := computableInPolyTime_bracketsB (2 * leafCap d) hn hkk
  have hidxs := computableInPolyTime_indexListsB (2 * leafCap d) hkk
  have hN : ComputableInPolyTime (fun p : γ => (bracketsB (2 * leafCap d) p.1.1 p.1.2).length)
      encIn encUnary := (ComputableInPolyTime.length_list _).comp hbrks
  have hrM := ComputableInPolyTime.range.comp hM
  have hrN := ComputableInPolyTime.range.comp hN
  have hcZ : ComputableInPolyTime
      (fun p : γ => [(List.range p.2.length).map fun a => pureLift (2 * s + 2) a])
      encIn (encPureNormFormula (2 * s + 4)) :=
    ComputableInPolyTime.cons'
      (ComputableInPolyTime.mapWithInput hrM
        ((computableInPolyTime_pureLift (2 * s + 2)).comp
          (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))))
      (ComputableInPolyTime.const (encOut := encPureNormFormula (2 * s + 4)) [])
  have hmatch : ComputableInPolyTime
      (fun x : γ × List ℕ =>
        let brks := bracketsB (2 * leafCap d) x.1.1.1 x.1.1.2
        (List.range brks.length).filter fun i => decide ((brks.getD i []).map Prod.fst = x.2))
      (encPair encIn (encList encUnary)) (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (hrN.comp (ComputableInPolyTime.fst _ _)) ?_
    have hP : ComputableInPolyTime
        (fun y : (γ × List ℕ) × ℕ =>
          (bracketsB (2 * leafCap d) y.1.1.1.1 y.1.1.1.2).getD y.2 [])
        (encPair (encPair encIn (encList encUnary)) encUnary)
        (encList (encPair encUnary encUnary)) :=
      ComputableInPolyTime.listGetDWithInput (fallback := [])
        (hbrks.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
        (ComputableInPolyTime.snd _ _)
    polytime
  have hcB : ComputableInPolyTime
      (fun p : γ =>
        let brks := bracketsB (2 * leafCap d) p.1.1 p.1.2
        (indexListsB (2 * leafCap d) p.1.2).map fun C =>
          ((List.range brks.length).filter fun i =>
            decide ((brks.getD i []).map Prod.fst = C)).map fun i =>
            pureLift (2 * s + 2) (p.2.length + i))
      encIn (encPureNormFormula (2 * s + 4)) := by
    refine ComputableInPolyTime.mapWithInput hidxs ?_
    refine ComputableInPolyTime.mapWithInput hmatch ?_
    exact (computableInPolyTime_pureLift (2 * s + 2)).comp
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add'
          (hM.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
          (ComputableInPolyTime.snd _ _)))
  have hcCons : ComputableInPolyTime
      (fun p : γ =>
        let brks := bracketsB (2 * leafCap d) p.1.1 p.1.2
        let idxs := indexListsB (2 * leafCap d) p.1.2
        idxs.flatMap fun C₁ =>
          idxs.map fun C₂ =>
            let is₁ := (List.range brks.length).filter fun i =>
              decide ((brks.getD i []).map Prod.fst = C₁)
            let is₂ := (List.range brks.length).filter fun j =>
              decide ((brks.getD j []).map Prod.fst = C₂)
            is₁.flatMap fun i =>
              (is₂.filter fun j => consistent (brks.getD i []) (brks.getD j [])).map fun j =>
                monoPosPair s (p.2.length + i) (p.2.length + j))
      encIn (encPureNormFormula (2 * s + 4)) := by
    refine ComputableInPolyTime.flatMapWithInput hidxs ?_
    refine ComputableInPolyTime.mapWithInput (hidxs.comp (ComputableInPolyTime.fst _ _)) ?_
    have his1 : ComputableInPolyTime
        (fun y : (γ × List ℕ) × List ℕ =>
          let brks := bracketsB (2 * leafCap d) y.1.1.1.1 y.1.1.1.2
          (List.range brks.length).filter fun i =>
            decide ((brks.getD i []).map Prod.fst = y.1.2))
        (encPair (encPair encIn (encList encUnary)) (encList encUnary)) (encList encUnary) :=
      hmatch.comp (ComputableInPolyTime.fst _ _)
    refine ComputableInPolyTime.flatMapWithInput his1 ?_
    have his2 : ComputableInPolyTime
        (fun z : ((γ × List ℕ) × List ℕ) × ℕ =>
          let brks := bracketsB (2 * leafCap d) z.1.1.1.1.1 z.1.1.1.1.2
          (List.range brks.length).filter fun j =>
            decide ((brks.getD j []).map Prod.fst = z.1.2))
        (encPair (encPair (encPair encIn (encList encUnary)) (encList encUnary)) encUnary)
        (encList encUnary) :=
      hmatch.comp
        ((((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).comp
          (ComputableInPolyTime.fst _ _)).prod
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
    have hfilt2 : ComputableInPolyTime
        (fun z : ((γ × List ℕ) × List ℕ) × ℕ =>
          let brks := bracketsB (2 * leafCap d) z.1.1.1.1.1 z.1.1.1.1.2
          ((List.range brks.length).filter fun j =>
            decide ((brks.getD j []).map Prod.fst = z.1.2)).filter fun j =>
              consistent (brks.getD z.2 []) (brks.getD j []))
        (encPair (encPair (encPair encIn (encList encUnary)) (encList encUnary)) encUnary)
        (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput his2 ?_
      have hbr' : ComputableInPolyTime
          (fun y : (((γ × List ℕ) × List ℕ) × ℕ) × ℕ =>
            bracketsB (2 * leafCap d) y.1.1.1.1.1.1 y.1.1.1.1.1.2)
          (encPair (encPair (encPair (encPair encIn (encList encUnary)) (encList encUnary))
            encUnary) encUnary)
          (encList (encList (encPair encUnary encUnary))) :=
        hbrks.comp
          ((((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).comp
            (ComputableInPolyTime.fst _ _)).comp (ComputableInPolyTime.fst _ _))
      have hP1 := ComputableInPolyTime.listGetDWithInput (fallback := []) hbr'
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      have hP2 := ComputableInPolyTime.listGetDWithInput (fallback := []) hbr'
        (ComputableInPolyTime.snd _ _)
      exact computableInPolyTime_consistent hP1 hP2
    refine ComputableInPolyTime.mapWithInput hfilt2 ?_
    have hM' : ComputableInPolyTime
        (fun y : (((γ × List ℕ) × List ℕ) × ℕ) × ℕ => y.1.1.1.1.2.length)
        (encPair (encPair (encPair (encPair encIn (encList encUnary)) (encList encUnary))
          encUnary) encUnary)
        encUnary :=
      hM.comp
        ((((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).comp
          (ComputableInPolyTime.fst _ _)).comp (ComputableInPolyTime.fst _ _))
    have h1 := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' hM'
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
    have h2 := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' hM' (ComputableInPolyTime.snd _ _))
    exact ((computableInPolyTime_monoPosPair s).comp (h1.prod h2)).of_enc_eq fun _ => rfl
  have hcF : ComputableInPolyTime
      (fun p : γ =>
        (List.range p.2.length).flatMap fun a =>
          let otherZ := ((List.range p.2.length).filter (· != a)).map fun a' =>
            pureLift (2 * s + 2) a'
          (transGen true (2 * s + 3) p.1.2 p.2.length (bracketsB (2 * leafCap d) p.1.1 p.1.2)
            (p.2.getD a [])).map fun H => otherZ ++ H)
      encIn (encPureNormFormula (2 * s + 4)) := by
    refine ComputableInPolyTime.flatMapWithInput hrM ?_
    have hother : ComputableInPolyTime
        (fun x : γ × ℕ =>
          ((List.range x.1.2.length).filter (· != x.2)).map fun a' => pureLift (2 * s + 2) a')
        (encPair encIn encUnary) (encPureNormFormula (2 * s + 3)) := by
      have hf : ComputableInPolyTime
          (fun x : γ × ℕ => (List.range x.1.2.length).filter (· != x.2))
          (encPair encIn encUnary) (encList encUnary) := by
        refine ComputableInPolyTime.filterWithInput (hrM.comp (ComputableInPolyTime.fst _ _)) ?_
        have hbeq : ComputableInPolyTime
            (fun y : (γ × ℕ) × ℕ => y.2 == y.1.2)
            (encPair (encPair encIn encUnary) encUnary) encBool :=
          ComputableInPolyTime.unary_beq'
            (ComputableInPolyTime.snd _ _)
            ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
        exact ((ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBool) (!·)).comp
          hbeq).of_enc_eq fun _ => rfl
      refine ComputableInPolyTime.mapWithInput hf ?_
      exact (computableInPolyTime_pureLift (2 * s + 2)).comp
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))
    have hFa : ComputableInPolyTime (fun x : γ × ℕ => x.1.2.getD x.2 [])
        (encPair encIn encUnary) (encGenNorm (2 * s + 4)) :=
      ComputableInPolyTime.listGetDWithInput (fallback := [])
        (hF.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _)
    have hG : ComputableInPolyTime
        (fun x : γ × ℕ =>
          transGen true (2 * s + 3) x.1.1.2 x.1.2.length
            (bracketsB (2 * leafCap d) x.1.1.1 x.1.1.2) (x.1.2.getD x.2 []))
        (encPair encIn encUnary) (encPureNormFormula (2 * s + 4)) :=
      (computableInPolyTime_transGen true (2 * s + 3)).comp
        (((hkk.comp (ComputableInPolyTime.fst _ _)).prod
          ((hM.comp (ComputableInPolyTime.fst _ _)).prod
            (hbrks.comp (ComputableInPolyTime.fst _ _)))).prod hFa)
    refine ComputableInPolyTime.mapWithInput hG ?_
    exact (hother.comp (ComputableInPolyTime.fst _ _)).listAppend'
      (ComputableInPolyTime.snd _ _)
  exact ((hcZ.listAppend' hcB).listAppend' hcCons).listAppend' hcF

theorem computableInPolyTime_wcsToMonotone (s d : ℕ) :
    ComputableInPolyTime (wcsToMonotone s d)
      (encWCS (2 * s + 4) d) (encPureNormSAT (2 * s + 4)) := by
  have hwc := encWCS_circuit_polyTime (t := 2 * s + 4) (d := d) .id'
  have hn := WeftCircuit.computableInPolyTime_numInputs hwc
  have hk := encWCS_weight_polyTime (t := 2 * s + 4) (d := d) .id'
  have hF := computableInPolyTime_wcs_expandDF (2 * s + 3) d
  have hkk := ComputableInPolyTime.binary_min_unary' hn hk
  have hbrks := computableInPolyTime_bracketsB (2 * leafCap d) hn hkk
  have hidxs := computableInPolyTime_indexListsB (2 * leafCap d) hkk
  have hM := (ComputableInPolyTime.length_list (encGenNorm (2 * s + 4))).comp hF
  have hN := (ComputableInPolyTime.length_list _).comp hbrks
  have hI := (ComputableInPolyTime.length_list _).comp hidxs
  have hmain := computableInPolyTime_pureNormSAT_mk
    (ComputableInPolyTime.unary_add' hM hN)
    ((computableInPolyTime_monoMainFormula s d).comp ((hn.prod hkk).prod hF))
    (ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const (encOut := encUnary) 1) hI))
  have hk0 := poly_wcs_weight_zero (2 * s + 4) d
  have hany0 : ComputableInPolyTime
      (fun x : WCSInstance (2 * s + 4) d =>
        (expandDF (normalize (2 * s + 4) d x.circuit.toCircuit.1 x.circuit.toCircuit.2.code.1
          (x.circuit.toCircuit.2.code.2.getD 0 0) true).2).any (evalGenFalse true))
      (encWCS (2 * s + 4) d) encBool :=
    ComputableInPolyTime.anyWithInput hF
      ((computableInPolyTime_evalGenFalse (2 * s + 4) true).comp (ComputableInPolyTime.snd _ _))
  have hbad : ComputableInPolyTime
      (fun x : WCSInstance (2 * s + 4) d =>
        decide (x.circuit.toCircuit.1 < x.weight) ||
        (expandDF (normalize (2 * s + 4) d x.circuit.toCircuit.1 x.circuit.toCircuit.2.code.1
          (x.circuit.toCircuit.2.code.2.getD 0 0) true).2).isEmpty)
      (encWCS (2 * s + 4) d) encBool := by
    have hlt := ComputableInPolyTime.binary_lt' (ComputableInPolyTime.unary_to_binary.comp hn) hk
    have hemp := (ComputableInPolyTime.listIsEmpty' (encGenNorm (2 * s + 4))).comp hF
    exact (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool) (encOut := encBool)
      (fun p : Bool × Bool => p.1 || p.2)).comp (hlt.prod hemp)
  have hsat : ComputableInPolyTime
      (fun _ : WCSInstance (2 * s + 4) d => (⟨0, [], 0⟩ : PureNormSATInstance (2 * s + 4)))
      (encWCS (2 * s + 4) d) (encPureNormSAT (2 * s + 4)) := ComputableInPolyTime.const _
  have hunsat : ComputableInPolyTime
      (fun _ : WCSInstance (2 * s + 4) d => (⟨0, [[]], 0⟩ : PureNormSATInstance (2 * s + 4)))
      (encWCS (2 * s + 4) d) (encPureNormSAT (2 * s + 4)) := ComputableInPolyTime.const _
  exact (ComputableInPolyTime.ite' hk0
    (ComputableInPolyTime.ite' hany0 hsat hunsat)
    (ComputableInPolyTime.ite' hbad hunsat hmain)).of_enc_eq fun x =>
      congrArg (encPureNormSAT (2 * s + 4)) <| by
        dsimp only [wcsToMonotone]; rfl

private theorem computableInPolyTime_normTwoMainFormula (d : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (GenNorm 2) => normTwoMainFormula d p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList (encGenNorm 2))) (encNormFormula 2) := by
  let γ := (ℕ × ℕ) × List (GenNorm 2)
  let encIn : γ ↪ List Bool := encPair (encPair encUnary encUnary) (encList (encGenNorm 2))
  have hn : ComputableInPolyTime (fun p : γ => p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hkk : ComputableInPolyTime (fun p : γ => p.1.2) encIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hF : ComputableInPolyTime (fun p : γ => p.2) encIn (encList (encGenNorm 2)) :=
    ComputableInPolyTime.snd _ _
  have hM : ComputableInPolyTime (fun p : γ => p.2.length) encIn encUnary :=
    (ComputableInPolyTime.length_list (encGenNorm 2)).comp hF
  have hbrks := computableInPolyTime_bracketsB (2 * leafCap d) hn hkk
  have hidxs := computableInPolyTime_indexListsB (2 * leafCap d) hkk
  have hN : ComputableInPolyTime (fun p : γ => (bracketsB (2 * leafCap d) p.1.1 p.1.2).length)
      encIn encUnary := (ComputableInPolyTime.length_list _).comp hbrks
  have hrM := ComputableInPolyTime.range.comp hM
  have hrN := ComputableInPolyTime.range.comp hN
  have hcZ : ComputableInPolyTime
      (fun p : γ => ([(List.range p.2.length).map fun a => (a, true)] : NormFormula 2))
      encIn (encNormFormula 2) :=
    ComputableInPolyTime.cons'
      (ComputableInPolyTime.mapWithInput hrM
        ((ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)).prod
          (ComputableInPolyTime.const (encOut := encBool) true)))
      (ComputableInPolyTime.const (encOut := encNormFormula 2) [])
  have hcB : ComputableInPolyTime
      (fun p : γ =>
        let brks := bracketsB (2 * leafCap d) p.1.1 p.1.2
        ((indexListsB (2 * leafCap d) p.1.2).map fun C =>
          ((List.range brks.length).filter fun i =>
            decide ((brks.getD i []).map Prod.fst = C)).map fun i => (p.2.length + i, true) :
          NormFormula 2))
      encIn (encNormFormula 2) := by
    refine ComputableInPolyTime.mapWithInput hidxs ?_
    have hfilt : ComputableInPolyTime
        (fun x : γ × List ℕ =>
          let brks := bracketsB (2 * leafCap d) x.1.1.1 x.1.1.2
          (List.range brks.length).filter fun i => decide ((brks.getD i []).map Prod.fst = x.2))
        (encPair encIn (encList encUnary)) (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (hrN.comp (ComputableInPolyTime.fst _ _)) ?_
      have hP : ComputableInPolyTime
          (fun y : (γ × List ℕ) × ℕ =>
            (bracketsB (2 * leafCap d) y.1.1.1.1 y.1.1.1.2).getD y.2 [])
          (encPair (encPair encIn (encList encUnary)) encUnary)
          (encList (encPair encUnary encUnary)) :=
        ComputableInPolyTime.listGetDWithInput (fallback := [])
          (hbrks.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
          (ComputableInPolyTime.snd _ _)
      polytime
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    exact (ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add'
        (hM.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
        (ComputableInPolyTime.snd _ _))).prod
      (ComputableInPolyTime.const (encOut := encBool) true)
  have hcCons : ComputableInPolyTime
      (fun p : γ =>
        let brks := bracketsB (2 * leafCap d) p.1.1 p.1.2
        ((List.range brks.length).flatMap fun i₁ =>
          ((List.range brks.length).filter fun i₂ =>
            !consistent (brks.getD i₁ []) (brks.getD i₂ [])).map fun i₂ =>
              [(p.2.length + i₁, false), (p.2.length + i₂, false)] : NormFormula 2))
      encIn (encNormFormula 2) := by
    refine ComputableInPolyTime.flatMapWithInput hrN ?_
    have hfilt : ComputableInPolyTime
        (fun x : γ × ℕ =>
          let brks := bracketsB (2 * leafCap d) x.1.1.1 x.1.1.2
          (List.range brks.length).filter fun i₂ =>
            !consistent (brks.getD x.2 []) (brks.getD i₂ []))
        (encPair encIn encUnary) (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (hrN.comp (ComputableInPolyTime.fst _ _)) ?_
      have hbr' : ComputableInPolyTime
          (fun y : (γ × ℕ) × ℕ => bracketsB (2 * leafCap d) y.1.1.1.1 y.1.1.1.2)
          (encPair (encPair encIn encUnary) encUnary)
          (encList (encList (encPair encUnary encUnary))) :=
        hbrks.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
      have hP1 := ComputableInPolyTime.listGetDWithInput (fallback := []) hbr'
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      have hP2 := ComputableInPolyTime.listGetDWithInput (fallback := []) hbr'
        (ComputableInPolyTime.snd _ _)
      exact ((ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBool) (!·)).comp
        (computableInPolyTime_consistent hP1 hP2)).of_enc_eq fun _ => rfl
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    have hM' : ComputableInPolyTime (fun y : (γ × ℕ) × ℕ => y.1.1.2.length)
        (encPair (encPair encIn encUnary) encUnary) encUnary :=
      hM.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have h1 := (ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' hM'
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))).prod
      (ComputableInPolyTime.const (encOut := encBool) false)
    have h2 := (ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' hM' (ComputableInPolyTime.snd _ _))).prod
      (ComputableInPolyTime.const (encOut := encBool) false)
    exact ComputableInPolyTime.cons' h1
      (ComputableInPolyTime.cons' h2 (ComputableInPolyTime.const (encOut := encNormFormula 1) []))
  have hcF : ComputableInPolyTime
      (fun p : γ =>
        ((List.range p.2.length).flatMap fun a =>
          ((transGen true 1 p.1.2 p.2.length (bracketsB (2 * leafCap d) p.1.1 p.1.2)
            (p.2.getD a [])).toNorm true).map fun H => (a, false) :: H : NormFormula 2))
      encIn (encNormFormula 2) := by
    refine ComputableInPolyTime.flatMapWithInput hrM ?_
    have hFa : ComputableInPolyTime (fun x : γ × ℕ => x.1.2.getD x.2 [])
        (encPair encIn encUnary) (encGenNorm 2) :=
      ComputableInPolyTime.listGetDWithInput (fallback := [])
        (hF.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _)
    have hG : ComputableInPolyTime
        (fun x : γ × ℕ =>
          (transGen true 1 x.1.1.2 x.1.2.length
            (bracketsB (2 * leafCap d) x.1.1.1 x.1.1.2) (x.1.2.getD x.2 [])).toNorm true)
        (encPair encIn encUnary) (encNormFormula 2) :=
      (computableInPolyTime_pureToNorm true 2).comp
        ((computableInPolyTime_transGen true 1).comp
          (((hkk.comp (ComputableInPolyTime.fst _ _)).prod
            ((hM.comp (ComputableInPolyTime.fst _ _)).prod
              (hbrks.comp (ComputableInPolyTime.fst _ _)))).prod hFa))
    refine ComputableInPolyTime.mapWithInput hG ?_
    exact ComputableInPolyTime.cons'
      ((ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))).prod
        (ComputableInPolyTime.const (encOut := encBool) false))
      (ComputableInPolyTime.snd _ _)
  exact ((hcZ.listAppend' hcB).listAppend' hcCons).listAppend' hcF

theorem computableInPolyTime_wcsToNormTwo (d : ℕ) :
    ComputableInPolyTime (wcsToNormTwo d) (encWCS 2 d) (encNormSAT 2) := by
  have hwc := encWCS_circuit_polyTime (t := 2) (d := d) .id'
  have hn := WeftCircuit.computableInPolyTime_numInputs hwc
  have hk := encWCS_weight_polyTime (t := 2) (d := d) .id'
  have hF := computableInPolyTime_wcs_expandDF 1 d
  have hkk := ComputableInPolyTime.binary_min_unary' hn hk
  have hbrks := computableInPolyTime_bracketsB (2 * leafCap d) hn hkk
  have hidxs := computableInPolyTime_indexListsB (2 * leafCap d) hkk
  have hM := (ComputableInPolyTime.length_list (encGenNorm 2)).comp hF
  have hN := (ComputableInPolyTime.length_list _).comp hbrks
  have hI := (ComputableInPolyTime.length_list _).comp hidxs
  have hmain := computableInPolyTime_normSAT_mk
    (ComputableInPolyTime.unary_add' hM hN)
    ((computableInPolyTime_normTwoMainFormula d).comp ((hn.prod hkk).prod hF))
    (ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const (encOut := encUnary) 1) hI))
  have hk0 := poly_wcs_weight_zero 2 d
  have hany0 : ComputableInPolyTime
      (fun x : WCSInstance 2 d =>
        (expandDF (normalize 2 d x.circuit.toCircuit.1 x.circuit.toCircuit.2.code.1
          (x.circuit.toCircuit.2.code.2.getD 0 0) true).2).any (evalGenFalse true))
      (encWCS 2 d) encBool :=
    ComputableInPolyTime.anyWithInput hF
      ((computableInPolyTime_evalGenFalse 2 true).comp (ComputableInPolyTime.snd _ _))
  have hbad : ComputableInPolyTime
      (fun x : WCSInstance 2 d =>
        decide (x.circuit.toCircuit.1 < x.weight) ||
        (expandDF (normalize 2 d x.circuit.toCircuit.1 x.circuit.toCircuit.2.code.1
          (x.circuit.toCircuit.2.code.2.getD 0 0) true).2).isEmpty)
      (encWCS 2 d) encBool := by
    have hlt := ComputableInPolyTime.binary_lt' (ComputableInPolyTime.unary_to_binary.comp hn) hk
    have hemp := (ComputableInPolyTime.listIsEmpty' (encGenNorm 2)).comp hF
    exact (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool) (encOut := encBool)
      (fun p : Bool × Bool => p.1 || p.2)).comp (hlt.prod hemp)
  have hsat : ComputableInPolyTime
      (fun _ : WCSInstance 2 d => (⟨0, [], 0⟩ : NormSATInstance 2))
      (encWCS 2 d) (encNormSAT 2) := ComputableInPolyTime.const _
  have hunsat : ComputableInPolyTime
      (fun _ : WCSInstance 2 d => (⟨0, [[]], 0⟩ : NormSATInstance 2))
      (encWCS 2 d) (encNormSAT 2) := ComputableInPolyTime.const _
  exact (ComputableInPolyTime.ite' hk0
    (ComputableInPolyTime.ite' hany0 hsat hunsat)
    (ComputableInPolyTime.ite' hbad hunsat hmain)).of_enc_eq fun x =>
      congrArg (encNormSAT 2) <| by
        dsimp only [wcsToNormTwo]; rfl

end PolyReductions

/-! ### Headline Downey–Fellows `W[t]`-completeness theorems -/

/-- **`W[t]`-completeness**: membership in `W[t]` together with `W[t]`-hardness. -/
abbrev WComplete (t : ℕ) {β : Type} (enc : β ↪ List Bool) (κ : β → ℕ)
    (B : Set β) : Prop :=
  B ∈ W t enc κ ∧ WHard t enc κ B

private theorem weight_bound_helper (B n k : ℕ) :
    1 + (indexListsB B (min n k)).length ≤ 1 + (k + 1) ^ B := by
  have h1 := length_indexListsB_le B (min n k)
  have h2 : (min n k + 1) ^ B ≤ (k + 1) ^ B :=
    Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.min_le_right n k) 1) B
  omega

/-- **Downey–Fellows Theorem (`theorem:df2`)**: for every odd `t ≥ 3`,
`WeightedAntiMonotoneNormSAT t` is `W[t]`-hard. -/
theorem WeightedAntiMonotoneNormSAT_wHard {t : ℕ} (ht : 3 ≤ t) (hodd : Odd t) :
    WHard t (encPureNormSAT t) PureNormSATInstance.weight (WeightedAntiMonotoneNormSAT t) := by
  obtain ⟨m, rfl⟩ := hodd
  have hm : 1 ≤ m := by omega
  obtain ⟨s, rfl⟩ : ∃ s, m = s + 1 := ⟨m - 1, by omega⟩
  have heq : 2 * (s + 1) + 1 = 2 * s + 3 := by omega
  rw [heq]
  refine wHard_iff.2 fun d =>
    FPTReducible.of_computableInPolyTime (computableInPolyTime_wcsToAntiMonotone s d)
      (h := fun k => 1 + (k + 1) ^ (2 * leafCap d)) (fun x => ?_) (wcsToAntiMonotone_mem_iff s d)
  dsimp only [wcsToAntiMonotone_eq]
  split_ifs <;> first | exact Nat.zero_le _ | exact weight_bound_helper _ _ _

/-- **Downey–Fellows Theorem (`theorem:df2`)**: for every odd `t ≥ 3`,
`WeightedAntiMonotoneNormSAT t` is `W[t]`-complete. -/
theorem WeightedAntiMonotoneNormSAT_wComplete {t : ℕ} (ht : 3 ≤ t) (hodd : Odd t) :
    WComplete t (encPureNormSAT t) PureNormSATInstance.weight (WeightedAntiMonotoneNormSAT t) :=
  ⟨WeightedAntiMonotoneNormSAT_mem_W t, WeightedAntiMonotoneNormSAT_wHard ht hodd⟩

/-- **Downey–Fellows Theorem (`theorem:df2even`)**: for every even `t ≥ 4`,
`WeightedMonotoneNormSAT t` is `W[t]`-hard. -/
theorem WeightedMonotoneNormSAT_wHard {t : ℕ} (ht : 4 ≤ t) (heven : Even t) :
    WHard t (encPureNormSAT t) PureNormSATInstance.weight (WeightedMonotoneNormSAT t) := by
  obtain ⟨m, rfl⟩ := heven
  have hm : 2 ≤ m := by omega
  obtain ⟨s, rfl⟩ : ∃ s, m = s + 2 := ⟨m - 2, by omega⟩
  have heq : s + 2 + (s + 2) = 2 * s + 4 := by omega
  rw [heq]
  refine wHard_iff.2 fun d =>
    FPTReducible.of_computableInPolyTime (computableInPolyTime_wcsToMonotone s d)
      (h := fun k => 1 + (k + 1) ^ (2 * leafCap d)) (fun x => ?_) (wcsToMonotone_mem_iff s d)
  dsimp only [wcsToMonotone]
  split_ifs <;> first | exact Nat.zero_le _ | exact weight_bound_helper _ _ _

/-- **Downey–Fellows Theorem (`theorem:df2even`)**: for every even `t ≥ 4`,
`WeightedMonotoneNormSAT t` is `W[t]`-complete. -/
theorem WeightedMonotoneNormSAT_wComplete {t : ℕ} (ht : 4 ≤ t) (heven : Even t) :
    WComplete t (encPureNormSAT t) PureNormSATInstance.weight (WeightedMonotoneNormSAT t) :=
  ⟨WeightedMonotoneNormSAT_mem_W t, WeightedMonotoneNormSAT_wHard ht heven⟩

/-- **Downey–Fellows Theorem (`theorem:df`)**: for every `t ≥ 2`,
`WeightedNormSAT t` is `W[t]`-hard. -/
theorem WeightedNormSAT_wHard {t : ℕ} (ht : 2 ≤ t) :
    WHard t (encNormSAT t) NormSATInstance.weight (WeightedNormSAT t) := by
  rcases eq_or_lt_of_le ht with rfl | hgt
  · refine wHard_iff.2 fun d =>
      FPTReducible.of_computableInPolyTime (computableInPolyTime_wcsToNormTwo d)
        (h := fun k => 1 + (k + 1) ^ (2 * leafCap d)) (fun x => ?_) (wcsToNormTwo_mem_iff d)
    dsimp only [wcsToNormTwo]
    split_ifs <;> first | exact Nat.zero_le _ | exact weight_bound_helper _ _ _
  · rcases Nat.even_or_odd t with heven | hodd
    · have ht4 : 4 ≤ t := by
        obtain ⟨m, rfl⟩ := heven; omega
      exact (WeightedMonotoneNormSAT_wHard ht4 heven).trans (fptReducible_monotone_normSAT t)
    · exact (WeightedAntiMonotoneNormSAT_wHard (by omega) hodd).trans
        (fptReducible_antiMonotone_normSAT t)

/-- **Downey–Fellows Theorem (`theorem:df`)**: for every `t ≥ 2`,
`WeightedNormSAT t` is `W[t]`-complete. -/
theorem WeightedNormSAT_wComplete {t : ℕ} (ht : 2 ≤ t) :
    WComplete t (encNormSAT t) NormSATInstance.weight (WeightedNormSAT t) :=
  ⟨WeightedNormSAT_mem_W t, WeightedNormSAT_wHard ht⟩

end

end Papers.arxiv_2208_12543
