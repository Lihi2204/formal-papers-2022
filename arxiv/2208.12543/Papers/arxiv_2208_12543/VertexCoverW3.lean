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

public import Papers.arxiv_2208_12543.Defs
public import Papers.arxiv_2208_12543.DowneyFellows
import Papers.arxiv_2208_12543.WSATNNF
public import CslibFrontier.Computability.Complexity.Problems.VertexCover.Approximation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# `W[3]`-Completeness of Binary CSP Parameterized by Vertex Cover

Formalizes Section 3 of `arXiv:2208.12543`:

* `anti3ToBinCSP` and `anti3ToBinCSP_mem_iff` (Claim `cl:membershipw3`): parameterized reduction
  from `WeightedAntiMonotoneNormSAT 3` to `BinCSP` parameterized by `Graph.vertexCoverNum`.
* `lemma_w3hard` (Lemma `lemma:w3hard`): `BinCSP / vertexCoverNum` is `W[3]`-hard.
* `binCSPToNorm3` and `binCSPToNorm3_mem_iff`: polynomial-time parameterized reduction from
  `BinCSP / vertexCoverNum` to `WeightedNormSAT 3` using the 2-approximation `approxCover`.
* `lem_vc_membership` (Lemma `lem:vc_membership`): `BinCSP / vertexCoverNum ∈ W[3]`.
* `thm_vertex_cover` (Theorem `thm:vertex_cover`): `BinCSP / vertexCoverNum` is `W[3]`-complete.
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Cslib.Complexity.VertexCover Turing.MultiTapeTM

public section

/-! ### Part 1: `W[3]`-hardness (`lemma:w3hard`) -/

/-- Unsatisfiable dummy `BinCSPInstance` (single vertex with empty domain, vertex cover `0`). -/
@[expose] def unsatBinCSP : BinCSPInstance :=
  ⟨⟨[0], []⟩, [], []⟩

theorem unsatBinCSP_eq :
    unsatBinCSP = (⟨⟨[0], []⟩, [], []⟩) := rfl

theorem unsatBinCSP_not_mem : unsatBinCSP ∉ BinCSP := by
  rintro ⟨η, hdom, _⟩
  exact List.not_mem_nil (hdom 0 List.mem_cons_self)

theorem unsatBinCSP_vc_zero : unsatBinCSP.graph.vertexCoverNum = 0 := by
  refine Nat.le_zero.1 (Graph.vertexCoverNum_le_of_mem_VertexCover (mem_VertexCover_iff.2 ?_))
  refine ⟨∅, by simp, fun u _ v _ huv => ?_, rfl⟩
  rw [Graph.toSimpleGraph_adj] at huv
  simp [unsatBinCSP] at huv

/-- Parameterized reduction from `WeightedAntiMonotoneNormSAT 3` to `BinCSP`
(`arXiv:2208.12543` Section 3, Lemma `lemma:w3hard`).
Vertices `0, …, k - 1` form the vertex cover `W` (domain `{0, …, n - 1}`), and vertices
`k, …, k + r - 1` form the independent set `S` representing the `r` disjunctions of `F`. -/
@[expose] def anti3ToBinCSP (I : PureNormSATInstance 3) : BinCSPInstance :=
  if decide (I.numVars < I.weight) then unsatBinCSP
  else
    let k := min I.numVars I.weight
    let n := I.numVars
    let r := I.formula.length
    let verts := List.range (k + r)
    let edges :=
      (List.range k).flatMap fun w =>
        ((List.range (k + r)).filter (· != w)).map fun u => (w, u)
    let domW :=
      (List.range k).flatMap fun w =>
        (List.range n).map fun a => (w, a)
    let domS :=
      (List.range r).flatMap fun i =>
        (List.range (I.formula.getD i []).length).map fun j => (k + i, j)
    let conWW :=
      (List.range k).flatMap fun w₁ =>
        ((List.range k).filter (· != w₁)).flatMap fun w₂ =>
          (List.range n).flatMap fun a =>
            ((List.range n).filter (· != a)).map fun b =>
              ((w₁, w₂), (a, b))
    let conSW :=
      (List.range r).flatMap fun i =>
        let disj := I.formula.getD i []
        (List.range k).flatMap fun w =>
          (List.range disj.length).flatMap fun j =>
            let term := disj.getD j []
            ((List.range n).filter fun a => term.all (· != a)).map fun a =>
              ((k + i, w), (j, a))
    ⟨⟨verts, edges⟩, domW ++ domS, conWW ++ conSW⟩

/-- Parameter bound for `anti3ToBinCSP`: `vertexCoverNum ≤ I.weight`. -/
theorem anti3ToBinCSP_vc_le (I : PureNormSATInstance 3) :
    (anti3ToBinCSP I).graph.vertexCoverNum ≤ I.weight := by
  unfold anti3ToBinCSP
  split_ifs with hlt
  · rw [unsatBinCSP_vc_zero]; exact Nat.zero_le _
  · have hle : I.weight ≤ I.numVars := Nat.le_of_not_lt (by simpa using hlt)
    have hk : min I.numVars I.weight = I.weight := Nat.min_eq_right hle
    dsimp only
    rw [hk]
    refine Graph.vertexCoverNum_le_of_mem_VertexCover (mem_VertexCover_iff.2 ?_)
    refine ⟨Finset.range I.weight, ?_, ?_, Finset.card_range I.weight⟩
    · intro u hu
      simp only [Finset.mem_range] at hu
      exact List.mem_range.2 (by omega)
    · intro u _ v _ huv
      rw [Graph.toSimpleGraph_adj] at huv
      rcases huv.2 with he | he
      · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
          Prod.mk.injEq] at he
        obtain ⟨w, hw, u', _, rfl, rfl⟩ := he
        exact Or.inl (Finset.mem_range.2 hw)
      · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
          Prod.mk.injEq] at he
        obtain ⟨w, hw, u', _, rfl, rfl⟩ := he
        exact Or.inr (Finset.mem_range.2 hw)

/-- **Claim `cl:membershipw3`**: `I ∈ WeightedAntiMonotoneNormSAT 3` iff
`anti3ToBinCSP I ∈ BinCSP`. -/
theorem anti3ToBinCSP_mem_iff (I : PureNormSATInstance 3) :
    I ∈ WeightedAntiMonotoneNormSAT 3 ↔ anti3ToBinCSP I ∈ BinCSP := by
  unfold anti3ToBinCSP
  by_cases hlt : I.numVars < I.weight
  · simp only [hlt, decide_true, ↓reduceIte]
    refine iff_of_false ?_ unsatBinCSP_not_mem
    rintro ⟨x, hwx, _⟩
    have hle : Cslib.BitString.weight x ≤ I.numVars := by
      simpa [Fintype.card_fin] using Cslib.BitString.weight_le x
    omega
  · have hle : I.weight ≤ I.numVars := Nat.le_of_not_lt hlt
    have hk : min I.numVars I.weight = I.weight := Nat.min_eq_right hle
    simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, hk]
    set k := I.weight
    set n := I.numVars
    set r := I.formula.length
    constructor
    · rintro ⟨x, hwx, hev⟩
      -- Enumerate the `k` variables set to true by `x`
      let S : Finset ℕ := (Finset.univ.filter fun i : Fin n => x i = true).map
        ⟨Fin.val, Fin.val_injective⟩
      have hScard : S.card = k := by
        rw [Finset.card_map]; simpa [Cslib.BitString.weight] using hwx
      let L := S.sort (· ≤ ·)
      have hLlen : L.length = k := by rw [Finset.length_sort, hScard]
      have hLnodup : L.Nodup := S.sort_nodup (· ≤ ·)
      have hLmem : ∀ w < k, L.getD w 0 < n ∧ bitAssign x (L.getD w 0) = true := by
        intro w hw
        have hwL : w < L.length := by omega
        have hmem : L[w]'hwL ∈ S := (Finset.mem_sort _).1 (List.getElem_mem hwL)
        obtain ⟨i, hiT, hi⟩ := Finset.mem_map.1 hmem
        rw [List.getD_eq_getElem _ _ hwL, ← hi]
        have hiLt : i.val < I.numVars := i.isLt
        exact ⟨hiLt, by simp [bitAssign_eq, hiLt, (Finset.mem_filter.1 hiT).2]⟩
      -- For each conjunct `i < r`, pick a satisfied term `j_i < (I.formula[i]).length`
      have hterm : ∀ i < r, ∃ j < (I.formula.getD i []).length,
          ∀ v ∈ (I.formula.getD i []).getD j [], bitAssign x v = false := by
        intro i hi
        simp only [evalPureNorm_zero, evalPureNorm_succ, ↓reduceIte, Bool.false_eq_true,
          List.all_eq_true, List.any_eq_true] at hev
        have hdi := hev I.formula[i] (List.getElem_mem hi)
        obtain ⟨term, hterm_mem, hterm_sat⟩ := hdi
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hterm_mem
        refine ⟨j, ?_, ?_⟩
        · simpa only [List.getD_eq_getElem _ _ hi] using hj
        · intro v hv
          simp only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hv
          have := hterm_sat v hv
          simpa using this
      classical
      choose tIdx htIdx_lt htIdx_sat using hterm
      let η : ℕ → ℕ := fun u =>
        if u < k then L.getD u 0
        else if h : u - k < r then tIdx (u - k) h
        else 0
      refine ⟨η, ?_, ?_⟩
      · intro u hu
        have hult : u < k + r := List.mem_range.1 hu
        rw [List.mem_append]
        by_cases huk : u < k
        · left
          simp only [η, huk, ↓reduceIte, List.mem_flatMap, List.mem_map, List.mem_range,
            Prod.mk.injEq]
          exact ⟨u, huk, L.getD u 0, (hLmem u huk).1, rfl, rfl⟩
        · right
          have hi : u - k < r := by omega
          simp only [η, huk, hi, ↓reduceIte, ↓reduceDIte, List.mem_flatMap, List.mem_map,
            List.mem_range, Prod.mk.injEq]
          exact ⟨u - k, hi, tIdx (u - k) hi, htIdx_lt (u - k) hi, by omega, rfl⟩
      · intro u hu v hv huv
        rw [Graph.toSimpleGraph_adj] at huv
        have hne : u ≠ v := huv.1
        have hult : u < k + r := List.mem_range.1 hu
        have hvlt : v < k + r := List.mem_range.1 hv
        -- Every edge has at least one endpoint in `W = {0, …, k - 1}`
        have hW : u < k ∨ v < k := by
          rcases huv.2 with he | he <;>
            simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
              Prod.mk.injEq] at he
          · obtain ⟨w, hw, _, _, rfl, _⟩ := he; exact Or.inl hw
          · obtain ⟨w, hw, _, _, rfl, _⟩ := he; exact Or.inr hw
        by_cases huk : u < k <;> by_cases hvk : v < k
        · -- Both in `W`: distinct elements of `L`
          left; rw [List.mem_append]; left
          simp only [η, huk, hvk, ↓reduceIte, List.mem_flatMap, List.mem_map, List.mem_filter,
            List.mem_range, bne_iff_ne, Prod.mk.injEq]
          have hneL : L.getD u 0 ≠ L.getD v 0 := by
            rw [List.getD_eq_getElem _ _ (by omega : u < L.length),
              List.getD_eq_getElem _ _ (by omega : v < L.length)]
            intro heq
            exact hne ((List.Nodup.getElem_inj_iff hLnodup).1 heq)
          exact ⟨u, huk, v, ⟨hvk, hne.symm⟩, L.getD u 0, (hLmem u huk).1,
            L.getD v 0, ⟨(hLmem v hvk).1, hneL.symm⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
        · -- `u ∈ W`, `v ∈ S`
          right; rw [List.mem_append]; right
          have hi : v - k < r := by omega
          simp only [η, huk, hvk, hi, ↓reduceIte, ↓reduceDIte, List.mem_flatMap, List.mem_map,
            List.mem_filter, List.mem_range, List.all_eq_true, bne_iff_ne, Prod.mk.injEq]
          refine ⟨v - k, hi, u, huk, tIdx (v - k) hi, htIdx_lt (v - k) hi,
            L.getD u 0, ⟨(hLmem u huk).1, ?_⟩, ⟨by omega, rfl⟩, ⟨rfl, rfl⟩⟩
          intro var hvar heq
          have hf := htIdx_sat (v - k) hi var hvar
          have ht := (hLmem u huk).2
          rw [heq, ht] at hf; exact Bool.noConfusion hf
        · -- `u ∈ S`, `v ∈ W`
          left; rw [List.mem_append]; right
          have hi : u - k < r := by omega
          simp only [η, huk, hvk, hi, ↓reduceIte, ↓reduceDIte, List.mem_flatMap, List.mem_map,
            List.mem_filter, List.mem_range, List.all_eq_true, bne_iff_ne, Prod.mk.injEq]
          refine ⟨u - k, hi, v, hvk, tIdx (u - k) hi, htIdx_lt (u - k) hi,
            L.getD v 0, ⟨(hLmem v hvk).1, ?_⟩, ⟨by omega, rfl⟩, ⟨rfl, rfl⟩⟩
          intro var hvar heq
          have hf := htIdx_sat (u - k) hi var hvar
          have ht := (hLmem v hvk).2
          rw [heq, ht] at hf; exact Bool.noConfusion hf
        · omega
    · rintro ⟨η, hdom, hcon⟩
      -- Domain of `w < k` is `{0, …, n - 1}`
      have hdomW : ∀ w < k, η w < n := by
        intro w hw
        have hd := hdom w (List.mem_range.2 (by omega))
        rcases List.mem_append.1 hd with h1 | h2
        · simp only [List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq] at h1
          obtain ⟨_, _, a, ha, _, rfl⟩ := h1; exact ha
        · simp only [List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq] at h2
          obtain ⟨i, _, _, _, heq, _⟩ := h2; omega
      -- Domain of `k + i` (`i < r`) is `{0, …, (I.formula[i]).length - 1}`
      have hdomS : ∀ i < r, η (k + i) < (I.formula.getD i []).length := by
        intro i hi
        have hd := hdom (k + i) (List.mem_range.2 (by omega))
        rcases List.mem_append.1 hd with h1 | h2
        · simp only [List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq] at h1
          obtain ⟨w, hw, _, _, heq, _⟩ := h1; omega
        · simp only [List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq] at h2
          obtain ⟨i', _, j, hj, heq1, heq2⟩ := h2
          have : i' = i := by omega
          subst this; rw [← heq2]; exact hj
      -- Injectivity of `η` on `{0, …, k - 1}`
      have hinj : ∀ w₁ < k, ∀ w₂ < k, η w₁ = η w₂ → w₁ = w₂ := by
        intro w₁ hw₁ w₂ hw₂ heq
        by_contra hne
        have hadj : (⟨List.range (k + r), (List.range k).flatMap fun w =>
              ((List.range (k + r)).filter (· != w)).map fun u => (w, u)⟩ :
              Graph).toSimpleGraph.Adj w₁ w₂ := by
          rw [Graph.toSimpleGraph_adj]
          refine ⟨hne, Or.inl ?_⟩
          simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            bne_iff_ne, Prod.mk.injEq]
          exact ⟨w₁, hw₁, w₂, ⟨by omega, Ne.symm hne⟩, rfl, rfl⟩
        have hall := hcon w₁ (List.mem_range.2 (by omega)) w₂ (List.mem_range.2 (by omega)) hadj
        rcases hall with h | h <;> rcases List.mem_append.1 h with ha | hb
        · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            bne_iff_ne, Prod.mk.injEq] at ha
          obtain ⟨_, _, _, _, a, _, b, ⟨_, hneab⟩, _, ⟨rfl, rfl⟩⟩ := ha
          exact hneab heq.symm
        · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Prod.mk.injEq] at hb
          obtain ⟨i, _, _, _, _, _, _, _, ⟨heq1, _⟩, _⟩ := hb; omega
        · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            bne_iff_ne, Prod.mk.injEq] at ha
          obtain ⟨_, _, _, _, a, _, b, ⟨_, hneab⟩, _, ⟨rfl, rfl⟩⟩ := ha
          exact hneab heq
        · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Prod.mk.injEq] at hb
          obtain ⟨i, _, _, _, _, _, _, _, ⟨heq1, _⟩, _⟩ := hb; omega
      -- Define weight-`k` assignment `x` setting `x_a = true` iff `∃ w < k, η w = a`
      classical
      let x : Cslib.BitString n := fun a => decide (∃ w < k, η w = a.val)
      have hwx : Cslib.BitString.weight x = k := by
        rw [Cslib.BitString.weight]
        have hbi : (Finset.univ.filter fun a : Fin n => x a = true) =
            (Finset.univ : Finset (Fin k)).map
              ⟨fun w => ⟨η w.val, hdomW w.val w.isLt⟩,
               fun w₁ w₂ h => Fin.ext (hinj w₁.val w₁.isLt w₂.val w₂.isLt
                 (by simpa using congrArg Fin.val h))⟩ := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            x, decide_eq_true_eq]
          constructor
          · rintro ⟨w, hw, hη⟩; exact ⟨⟨w, hw⟩, Fin.ext hη⟩
          · rintro ⟨w, rfl⟩; exact ⟨w.val, w.isLt, rfl⟩
        rw [hbi, Finset.card_map, Finset.card_fin]
      refine ⟨x, hwx, ?_⟩
      simp only [evalPureNorm_zero, evalPureNorm_succ, ↓reduceIte, Bool.false_eq_true,
        List.all_eq_true, List.any_eq_true, Bool.not_eq_true']
      intro disj hdisj
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hdisj
      have hj : η (k + i) < I.formula[i].length := by
        simpa only [List.getD_eq_getElem _ _ hi] using hdomS i hi
      refine ⟨I.formula[i][η (k + i)]'hj, List.getElem_mem hj, fun v hv => ?_⟩
      by_cases hvn : v < I.numVars
      · simp only [bitAssign_eq, hvn, ↓reduceDIte, x, decide_eq_false_iff_not, not_exists, not_and]
        intro w hw hηw
        have hadj : (⟨List.range (k + r), (List.range k).flatMap fun w' =>
              ((List.range (k + r)).filter (· != w')).map fun u => (w', u)⟩ :
              Graph).toSimpleGraph.Adj (k + i) w := by
          rw [Graph.toSimpleGraph_adj]
          refine ⟨by omega, Or.inr ?_⟩
          simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            bne_iff_ne, Prod.mk.injEq]
          exact ⟨w, hw, k + i, ⟨by omega, by omega⟩, rfl, rfl⟩
        have hall := hcon (k + i) (List.mem_range.2 (by omega)) w
          (List.mem_range.2 (by omega)) hadj
        rcases hall with h | h <;> rcases List.mem_append.1 h with ha | hb
        · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Prod.mk.injEq] at ha
          obtain ⟨w₁, hw₁, _, _, _, _, _, _, ⟨heq1, _⟩, _⟩ := ha; omega
        · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            List.all_eq_true, bne_iff_ne, Prod.mk.injEq] at hb
          obtain ⟨i', hi', w', _, j', hj', a', ⟨_, hall_ne⟩, ⟨heq1, _⟩, ⟨heq2, heq3⟩⟩ := hb
          have hi_eq : i' = i := by omega
          subst hi_eq
          rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ (by
            simpa only [List.getD_eq_getElem _ _ hi'] using hj')] at hall_ne
          have hjeq : j' = η (k + i') := heq2
          subst hjeq
          exact hall_ne v hv (heq3.trans hηw).symm
        · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Prod.mk.injEq] at ha
          obtain ⟨_, _, w₂, hw₂, _, _, _, _, ⟨_, heq2⟩, _⟩ := ha; omega
        · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Prod.mk.injEq] at hb
          obtain ⟨i', _, _, _, _, _, _, _, ⟨heq1, _⟩, _⟩ := hb; omega
      · simp [bitAssign_eq, hvn]

private theorem computableInPolyTime_anti3ToBinCSP :
    ComputableInPolyTime anti3ToBinCSP (encPureNormSAT 3) encBinCSP := by
  let encI := encPureNormSAT 3
  have hn : ComputableInPolyTime PureNormSATInstance.numVars encI encUnary :=
    (ComputableInDegree.fst' (ComputableInDegree.of_eq
      (f := fun I : PureNormSATInstance 3 => (I.numVars, (I.formula, I.weight)))
      (fun _ => rfl))).computableInPolyTime
  have hf : ComputableInPolyTime PureNormSATInstance.formula encI
      (encList (encList (encList encNat))) :=
    (ComputableInDegree.fst' (ComputableInDegree.snd' (ComputableInDegree.of_eq
      (f := fun I : PureNormSATInstance 3 => (I.numVars, (I.formula, I.weight)))
      (fun _ => rfl)))).computableInPolyTime
  have hwt : ComputableInPolyTime PureNormSATInstance.weight encI encNat :=
    (ComputableInDegree.snd' (ComputableInDegree.snd' (ComputableInDegree.of_eq
      (f := fun I : PureNormSATInstance 3 => (I.numVars, (I.formula, I.weight)))
      (fun _ => rfl)))).computableInPolyTime
  have hlt : ComputableInPolyTime
      (fun I : PureNormSATInstance 3 => decide (I.numVars < I.weight)) encI encBool :=
    ComputableInPolyTime.binary_lt' (ComputableInPolyTime.unary_to_binary.comp hn) hwt
  have hk : ComputableInPolyTime (fun I : PureNormSATInstance 3 => min I.numVars I.weight)
      encI encUnary := ComputableInPolyTime.binary_min_unary' hn hwt
  have hr : ComputableInPolyTime (fun I : PureNormSATInstance 3 => I.formula.length)
      encI encUnary := (ComputableInPolyTime.length_list _).comp hf
  have hkr : ComputableInPolyTime
      (fun I : PureNormSATInstance 3 => min I.numVars I.weight + I.formula.length)
      encI encUnary := ComputableInPolyTime.unary_add' hk hr
  have hrk := ComputableInPolyTime.range.comp hk
  have hrn := ComputableInPolyTime.range.comp hn
  have hrr := ComputableInPolyTime.range.comp hr
  have hrkr := ComputableInPolyTime.range.comp hkr
  have hverts : ComputableInPolyTime
      (fun I : PureNormSATInstance 3 => List.range (min I.numVars I.weight + I.formula.length))
      encI (encList encNat) :=
    (ComputableInPolyTime.mapWithInput (f := fun (_ : PureNormSATInstance 3) (x : ℕ) => x) hrkr
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.snd encI encUnary))).of_enc_eq fun I =>
      congrArg (encList encNat) (by simp)
  have hedges : ComputableInPolyTime
      (fun I : PureNormSATInstance 3 =>
        (List.range (min I.numVars I.weight)).flatMap fun w =>
          ((List.range (min I.numVars I.weight + I.formula.length)).filter (· != w)).map fun u =>
            (w, u))
      encI (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hrk ?_
    have hfilt : ComputableInPolyTime
        (fun x : PureNormSATInstance 3 × ℕ =>
          (List.range (min x.1.numVars x.1.weight + x.1.formula.length)).filter (· != x.2))
        (encPair encI encUnary) (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (hrkr.comp (ComputableInPolyTime.fst _ _)) ?_
      have hu : ComputableInPolyTime (fun y : (PureNormSATInstance 3 × ℕ) × ℕ => y.2)
          (encPair (encPair encI encUnary) encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
      have hw : ComputableInPolyTime (fun y : (PureNormSATInstance 3 × ℕ) × ℕ => y.1.2)
          (encPair (encPair encI encUnary) encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      exact ((ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBool) (!·)).comp
        (poly_binary_beq hu hw)).of_enc_eq fun y => congrArg encBool <| by simp [bne]
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    exact (ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))).prod
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))
  have hdomW : ComputableInPolyTime
      (fun I : PureNormSATInstance 3 =>
        (List.range (min I.numVars I.weight)).flatMap fun w =>
          (List.range I.numVars).map fun a => (w, a))
      encI (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hrk ?_
    refine ComputableInPolyTime.mapWithInput (hrn.comp (ComputableInPolyTime.fst _ _)) ?_
    exact (ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))).prod
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))
  have hdomS : ComputableInPolyTime
      (fun I : PureNormSATInstance 3 =>
        (List.range I.formula.length).flatMap fun i =>
          (List.range (I.formula.getD i []).length).map fun j =>
            (min I.numVars I.weight + i, j))
      encI (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hrr ?_
    have hdi := ComputableInPolyTime.listGetDWithInput (fallback := ([] : List (List ℕ)))
      (hf.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _)
    have hrdi := ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list _).comp hdi)
    refine ComputableInPolyTime.mapWithInput hrdi ?_
    have hki : ComputableInPolyTime
        (fun y : (PureNormSATInstance 3 × ℕ) × ℕ => min y.1.1.numVars y.1.1.weight + y.1.2)
        (encPair (encPair encI encUnary) encUnary) encNat :=
      ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.unary_to_binary.comp
          (hk.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
        (ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
    exact hki.prod (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))
  have hconWW : ComputableInPolyTime
      (fun I : PureNormSATInstance 3 =>
        (List.range (min I.numVars I.weight)).flatMap fun w₁ =>
          ((List.range (min I.numVars I.weight)).filter (· != w₁)).flatMap fun w₂ =>
            (List.range I.numVars).flatMap fun a =>
              ((List.range I.numVars).filter (· != a)).map fun b =>
                ((w₁, w₂), (a, b)))
      encI (encList (encPair (encPair encNat encNat) (encPair encNat encNat))) := by
    refine ComputableInPolyTime.flatMapWithInput hrk ?_
    have hfw2 : ComputableInPolyTime
        (fun x : PureNormSATInstance 3 × ℕ =>
          (List.range (min x.1.numVars x.1.weight)).filter (· != x.2))
        (encPair encI encUnary) (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (hrk.comp (ComputableInPolyTime.fst _ _)) ?_
      have hw2 : ComputableInPolyTime (fun y : (PureNormSATInstance 3 × ℕ) × ℕ => y.2)
          (encPair (encPair encI encUnary) encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
      have hw1 : ComputableInPolyTime (fun y : (PureNormSATInstance 3 × ℕ) × ℕ => y.1.2)
          (encPair (encPair encI encUnary) encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      exact ((ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBool) (!·)).comp
        (poly_binary_beq hw2 hw1)).of_enc_eq fun y => congrArg encBool <| by simp [bne]
    refine ComputableInPolyTime.flatMapWithInput hfw2 ?_
    refine ComputableInPolyTime.flatMapWithInput
      (hrn.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))) ?_
    have hfb : ComputableInPolyTime
        (fun x : ((PureNormSATInstance 3 × ℕ) × ℕ) × ℕ =>
          (List.range x.1.1.1.numVars).filter (· != x.2))
        (encPair (encPair (encPair encI encUnary) encUnary) encUnary) (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput
        (hrn.comp (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).comp
          (ComputableInPolyTime.fst _ _))) ?_
      have hb : ComputableInPolyTime
          (fun y : (((PureNormSATInstance 3 × ℕ) × ℕ) × ℕ) × ℕ => y.2)
          (encPair (encPair (encPair (encPair encI encUnary) encUnary) encUnary) encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
      have ha : ComputableInPolyTime
          (fun y : (((PureNormSATInstance 3 × ℕ) × ℕ) × ℕ) × ℕ => y.1.2)
          (encPair (encPair (encPair (encPair encI encUnary) encUnary) encUnary) encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      exact ((ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBool) (!·)).comp
        (poly_binary_beq hb ha)).of_enc_eq fun y => congrArg encBool <| by simp [bne]
    refine ComputableInPolyTime.mapWithInput hfb ?_
    let enc4 := encPair (encPair (encPair (encPair encI encUnary) encUnary) encUnary) encUnary
    have hw1 : ComputableInPolyTime
        (fun y : (((PureNormSATInstance 3 × ℕ) × ℕ) × ℕ) × ℕ => y.1.1.1.2) enc4 encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp
            ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
    have hw2 : ComputableInPolyTime
        (fun y : (((PureNormSATInstance 3 × ℕ) × ℕ) × ℕ) × ℕ => y.1.1.2) enc4 encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    have ha : ComputableInPolyTime
        (fun y : (((PureNormSATInstance 3 × ℕ) × ℕ) × ℕ) × ℕ => y.1.2) enc4 encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    have hb : ComputableInPolyTime
        (fun y : (((PureNormSATInstance 3 × ℕ) × ℕ) × ℕ) × ℕ => y.2) enc4 encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
    exact (hw1.prod hw2).prod (ha.prod hb)
  have hconSW : ComputableInPolyTime
      (fun I : PureNormSATInstance 3 =>
        (List.range I.formula.length).flatMap fun i =>
          let disj := I.formula.getD i []
          (List.range (min I.numVars I.weight)).flatMap fun w =>
            (List.range disj.length).flatMap fun j =>
              let term := disj.getD j []
              ((List.range I.numVars).filter fun a => term.all (· != a)).map fun a =>
                ((min I.numVars I.weight + i, w), (j, a)))
      encI (encList (encPair (encPair encNat encNat) (encPair encNat encNat))) := by
    refine ComputableInPolyTime.flatMapWithInput hrr ?_
    refine ComputableInPolyTime.flatMapWithInput (hrk.comp (ComputableInPolyTime.fst _ _)) ?_
    have hdi : ComputableInPolyTime
        (fun x : (PureNormSATInstance 3 × ℕ) × ℕ => x.1.1.formula.getD x.1.2 [])
        (encPair (encPair encI encUnary) encUnary) (encList (encList encNat)) :=
      ComputableInPolyTime.listGetDWithInput (fallback := ([] : List (List ℕ)))
        (hf.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list _).comp hdi)) ?_
    have hfa : ComputableInPolyTime
        (fun x : ((PureNormSATInstance 3 × ℕ) × ℕ) × ℕ =>
          (List.range x.1.1.1.numVars).filter fun a =>
            ((x.1.1.1.formula.getD x.1.1.2 []).getD x.2 []).all (· != a))
        (encPair (encPair (encPair encI encUnary) encUnary) encUnary) (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput
        (hrn.comp (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).comp
          (ComputableInPolyTime.fst _ _))) ?_
      let enc4 := encPair (encPair (encPair (encPair encI encUnary) encUnary) encUnary) encUnary
      have hterm : ComputableInPolyTime
          (fun y : (((PureNormSATInstance 3 × ℕ) × ℕ) × ℕ) × ℕ =>
            (y.1.1.1.1.formula.getD y.1.1.1.2 []).getD y.1.2 [])
          enc4 (encList encNat) :=
        ComputableInPolyTime.listGetDWithInput (fallback := ([] : List ℕ))
          (hdi.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      refine computableInPolyTime_allWithInput hterm ?_
      have hv : ComputableInPolyTime
          (fun z : ((((PureNormSATInstance 3 × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => z.2)
          (encPair enc4 encNat) encNat := ComputableInPolyTime.snd _ _
      have ha : ComputableInPolyTime
          (fun z : ((((PureNormSATInstance 3 × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => z.1.2)
          (encPair enc4 encNat) encNat :=
        ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      exact ((ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBool) (!·)).comp
        (poly_binary_beq hv ha)).of_enc_eq fun z => congrArg encBool <| by simp [bne]
    refine ComputableInPolyTime.mapWithInput hfa ?_
    let enc4 := encPair (encPair (encPair (encPair encI encUnary) encUnary) encUnary) encUnary
    have hki : ComputableInPolyTime
        (fun y : (((PureNormSATInstance 3 × ℕ) × ℕ) × ℕ) × ℕ =>
          min y.1.1.1.1.numVars y.1.1.1.1.weight + y.1.1.1.2) enc4 encNat :=
      ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.unary_to_binary.comp
          (hk.comp (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).comp
            ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))))
        (ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.snd _ _).comp
            ((ComputableInPolyTime.fst _ _).comp
              ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))))
    have hw : ComputableInPolyTime
        (fun y : (((PureNormSATInstance 3 × ℕ) × ℕ) × ℕ) × ℕ => y.1.1.2) enc4 encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    have hj : ComputableInPolyTime
        (fun y : (((PureNormSATInstance 3 × ℕ) × ℕ) × ℕ) × ℕ => y.1.2) enc4 encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    have ha : ComputableInPolyTime
        (fun y : (((PureNormSATInstance 3 × ℕ) × ℕ) × ℕ) × ℕ => y.2) enc4 encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
    exact (hki.prod hw).prod (hj.prod ha)
  have hgraph : ComputableInPolyTime
      (fun I : PureNormSATInstance 3 =>
        (⟨List.range (min I.numVars I.weight + I.formula.length),
          (List.range (min I.numVars I.weight)).flatMap fun w =>
            ((List.range (min I.numVars I.weight + I.formula.length)).filter (· != w)).map fun u =>
              (w, u)⟩ : Graph))
      encI encGraph :=
    (hverts.prod hedges).of_enc_eq fun _ => rfl
  have hmain := computableInPolyTime_binCSPMk hgraph (hdomW.listAppend' hdomS)
    (hconWW.listAppend' hconSW)
  exact (ComputableInPolyTime.ite' hlt
    (ComputableInPolyTime.const (encOut := encBinCSP) unsatBinCSP) hmain).of_enc_eq fun _ =>
    congrArg encBinCSP rfl

/-- **Lemma `lemma:w3hard`**: `BinCSP` parameterized by `Graph.vertexCoverNum` is `W[3]`-hard. -/
theorem lemma_w3hard :
    WHard 3 encBinCSP (fun I => I.graph.vertexCoverNum) BinCSP :=
  (WeightedAntiMonotoneNormSAT_wHard (by omega) ⟨1, rfl⟩).trans
    (FPTReducible.of_computableInPolyTime computableInPolyTime_anti3ToBinCSP
      (h := id) anti3ToBinCSP_vc_le anti3ToBinCSP_mem_iff)

/-! ### Part 2: Membership in `W[3]` (`lem:vc_membership`) and Theorem `thm:vertex_cover` -/

/-- Decidable adjacency check matching `G.toSimpleGraph.Adj u v`. -/
@[expose] def isAdjB (G : Graph) (u v : ℕ) : Bool :=
  (u != v) && G.edges.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)

theorem isAdjB_eq (G : Graph) (u v : ℕ) :
    isAdjB G u v =
      ((u != v) && G.edges.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)) := rfl

theorem isAdjB_eq_true_iff (G : Graph) (u v : ℕ) :
    isAdjB G u v = true ↔ G.toSimpleGraph.Adj u v := by
  rw [Graph.toSimpleGraph_adj]
  simp only [isAdjB, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, List.any_eq_true]
  constructor
  · rintro ⟨hne, e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨hne, Or.inl he⟩
    · exact ⟨hne, Or.inr he⟩
  · rintro ⟨hne, he | he⟩
    · exact ⟨hne, (u, v), he, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨hne, (v, u), he, Or.inr ⟨rfl, rfl⟩⟩

/-- Decidable constraint check matching `I.allows u v a b`. -/
@[expose] def allowsB (I : BinCSPInstance) (u v a b : ℕ) : Bool :=
  I.constraints.any fun c =>
    ((c.1.1 == u && c.1.2 == v) && (c.2.1 == a && c.2.2 == b)) ||
    ((c.1.1 == v && c.1.2 == u) && (c.2.1 == b && c.2.2 == a))

theorem allowsB_eq (I : BinCSPInstance) (u v a b : ℕ) :
    allowsB I u v a b = (
  I.constraints.any fun c =>
    ((c.1.1 == u && c.1.2 == v) && (c.2.1 == a && c.2.2 == b)) ||
    ((c.1.1 == v && c.1.2 == u) && (c.2.1 == b && c.2.2 == a))
    ) := rfl

theorem allowsB_eq_true_iff (I : BinCSPInstance) (u v a b : ℕ) :
    allowsB I u v a b = true ↔ I.allows u v a b := by
  simp only [allowsB, BinCSPInstance.allows_eq, List.any_eq_true, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨u', v'⟩, ⟨a', b'⟩⟩, hc, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
    · exact Or.inl hc
    · exact Or.inr hc
  · rintro (hc | hc)
    · exact ⟨((u, v), (a, b)), hc, Or.inl ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
    · exact ⟨((v, u), (b, a)), hc, Or.inr ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩

/-- Indexed domain entries `(idx, c)` for vertices `W[idx]` in a vertex cover `W`. -/
@[expose] def vcEntries (W : List ℕ) (domains : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range W.length).flatMap fun idx =>
    let w := W.getD idx 0
    (domains.filter fun p => p.1 == w).map fun p => (idx, p.2)

theorem vcEntries_eq (W : List ℕ) (domains : List (ℕ × ℕ)) :
    vcEntries W domains = (
  (List.range W.length).flatMap fun idx =>
    let w := W.getD idx 0
    (domains.filter fun p => p.1 == w).map fun p => (idx, p.2)
    ) := rfl

/-- Polynomial-time parameterized reduction from `BinCSP / vertexCoverNum` to `WeightedNormSAT 3`
(`arXiv:2208.12543` Section 3, Lemma `lem:vc_membership`), using the polytime 2-approximate
vertex cover `W = approxCover I.graph`. -/
@[expose] def binCSPToNorm3 (I : BinCSPInstance) : NormSATInstance 3 :=
  let W := approxCover I.graph
  let k := W.length
  let entries := vcEntries W I.domains
  let M := entries.length
  let F1 : NormFormula 3 :=
    (List.range k).map fun idx =>
      ((List.range M).filter fun m => (entries.getD m (0, 0)).1 == idx).map fun m =>
        [(m, true)]
  let F2 : NormFormula 3 :=
    (List.range k).flatMap fun idx₁ =>
      ((List.range k).filter fun idx₂ =>
        isAdjB I.graph (W.getD idx₁ 0) (W.getD idx₂ 0)).map fun idx₂ =>
          ((List.range M).filter fun m₁ => (entries.getD m₁ (0, 0)).1 == idx₁).flatMap fun m₁ =>
            ((List.range M).filter fun m₂ =>
              (entries.getD m₂ (0, 0)).1 == idx₂ &&
              allowsB I (W.getD idx₁ 0) (W.getD idx₂ 0)
                (entries.getD m₁ (0, 0)).2 (entries.getD m₂ (0, 0)).2).map fun m₂ =>
              [(m₁, true), (m₂, true)]
  let F4 : NormFormula 3 :=
    (I.graph.vertices.filter fun v => !(W.any (· == v))).map fun v =>
      ((I.domains.filter fun p => p.1 == v).map Prod.snd).map fun c =>
        ((List.range M).filter fun m =>
          let e := entries.getD m (0, 0)
          let w := W.getD e.1 0
          isAdjB I.graph v w && !(allowsB I v w c e.2)).map fun m =>
            (m, false)
  ⟨M, F1 ++ F2 ++ F4, k⟩

theorem binCSPToNorm3_weight_le (I : BinCSPInstance) :
    (binCSPToNorm3 I).weight ≤ 2 * I.graph.vertexCoverNum :=
  length_approxCover_le_two_mul_vertexCoverNum I.graph

private theorem mem_vcEntries_iff {W : List ℕ} {domains : List (ℕ × ℕ)} {idx c : ℕ} :
    (idx, c) ∈ vcEntries W domains ↔
      idx < W.length ∧ (W.getD idx 0, c) ∈ domains := by
  simp only [vcEntries, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    beq_iff_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, ⟨u, a⟩, ⟨hmem, rfl⟩, rfl, rfl⟩
    exact ⟨hi, hmem⟩
  · rintro ⟨hi, hmem⟩
    exact ⟨idx, hi, (W.getD idx 0, c), ⟨hmem, rfl⟩, rfl, rfl⟩

/-- Correctness of `binCSPToNorm3`: `I ∈ BinCSP ↔ binCSPToNorm3 I ∈ WeightedNormSAT 3`. -/
theorem binCSPToNorm3_mem_iff (I : BinCSPInstance) :
    I ∈ BinCSP ↔ binCSPToNorm3 I ∈ WeightedNormSAT 3 := by
  set W := approxCover I.graph
  set k := W.length
  set entries := vcEntries W I.domains
  set M := entries.length
  have hWnodup : W.Nodup := nodup_approxCover I.graph
  have hWsub : ∀ w ∈ W, w ∈ I.graph.vertices := fun _ hw => mem_vertices_of_mem_approxCover hw
  have hWcov := isCover_approxCover I.graph
  have hEntryDom : ∀ m < M, (entries.getD m (0, 0)).1 < k ∧
      (W.getD (entries.getD m (0, 0)).1 0, (entries.getD m (0, 0)).2) ∈ I.domains := by
    intro m hm
    rw [List.getD_eq_getElem _ _ hm]
    exact mem_vcEntries_iff.1 (List.getElem_mem hm)
  constructor
  · rintro ⟨η, hdom, hcon⟩
    -- For each `idx < k`, pick an index `mOf idx < M` with `entries[mOf idx] = (idx, η W[idx])`
    have hexM : ∀ idx < k, ∃ m < M, entries.getD m (0, 0) = (idx, η (W.getD idx 0)) := by
      intro idx hidx
      have hwV : W.getD idx 0 ∈ I.graph.vertices := by
        rw [List.getD_eq_getElem _ _ hidx]; exact hWsub _ (List.getElem_mem hidx)
      have hmem : (idx, η (W.getD idx 0)) ∈ entries :=
        mem_vcEntries_iff.2 ⟨hidx, hdom _ hwV⟩
      obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.1 hmem
      exact ⟨m, hm, by rw [List.getD_eq_getElem _ _ hm, hget]⟩
    classical
    choose mOf hmOf_lt hmOf_eq using hexM
    have hmOf_inj : ∀ i₁ (h₁ : i₁ < k) i₂ (h₂ : i₂ < k), mOf i₁ h₁ = mOf i₂ h₂ → i₁ = i₂ := by
      intro i₁ h₁ i₂ h₂ heq
      have h1 := hmOf_eq i₁ h₁
      have h2 := hmOf_eq i₂ h₂
      rw [heq] at h1
      exact congrArg Prod.fst (h1.symm.trans h2)
    let x : Cslib.BitString M := fun m => decide (∃ idx, ∃ h : idx < k, mOf idx h = m.val)
    have hwx : Cslib.BitString.weight x = k := by
      rw [Cslib.BitString.weight]
      have hbi : (Finset.univ.filter fun m : Fin M => x m = true) =
          (Finset.univ : Finset (Fin k)).map
            ⟨fun idx => ⟨mOf idx.val idx.isLt, hmOf_lt idx.val idx.isLt⟩,
             fun a b h => Fin.ext (hmOf_inj a.val a.isLt b.val b.isLt
               (by simpa using congrArg Fin.val h))⟩ := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          x, decide_eq_true_eq]
        constructor
        · rintro ⟨idx, hidx, heq⟩; exact ⟨⟨idx, hidx⟩, Fin.ext heq⟩
        · rintro ⟨idx, rfl⟩; exact ⟨idx.val, idx.isLt, rfl⟩
      rw [hbi, Finset.card_map, Finset.card_fin]
    have hbit_true : ∀ idx (hidx : idx < k), bitAssign x (mOf idx hidx) = true := by
      intro idx hidx
      simp only [bitAssign_eq, hmOf_lt idx hidx, ↓reduceDIte, x, decide_eq_true_eq]
      exact ⟨idx, hidx, rfl⟩
    refine ⟨x, hwx, ?_⟩
    simp only [binCSPToNorm3, evalNorm_succ, ↓reduceIte, Bool.false_eq_true, List.all_append,
      Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · -- F1
      simp only [List.all_map, List.all_eq_true, List.mem_range, Function.comp_apply,
        List.any_map, List.any_eq_true, List.mem_filter, beq_iff_eq, List.all_cons, List.all_nil,
        Bool.and_true]
      intro idx hidx
      exact ⟨mOf idx hidx, ⟨hmOf_lt idx hidx, by rw [hmOf_eq idx hidx]⟩, hbit_true idx hidx⟩
    · -- F2
      simp only [List.all_flatMap, List.all_map, List.all_eq_true, List.mem_range,
        List.mem_filter, Function.comp_apply, List.any_flatMap, List.any_map, List.any_eq_true,
        Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, Bool.and_true]
      intro idx₁ hidx₁ idx₂ ⟨hidx₂, hadjB⟩
      have hadj := (isAdjB_eq_true_iff I.graph _ _).1 hadjB
      have hw1 : W.getD idx₁ 0 ∈ I.graph.vertices := by
        rw [List.getD_eq_getElem _ _ hidx₁]; exact hWsub _ (List.getElem_mem hidx₁)
      have hw2 : W.getD idx₂ 0 ∈ I.graph.vertices := by
        rw [List.getD_eq_getElem _ _ hidx₂]; exact hWsub _ (List.getElem_mem hidx₂)
      have hall := (allowsB_eq_true_iff I _ _ _ _).2 (hcon _ hw1 _ hw2 hadj)
      refine ⟨mOf idx₁ hidx₁, ⟨hmOf_lt idx₁ hidx₁, by rw [hmOf_eq idx₁ hidx₁]⟩,
        mOf idx₂ hidx₂, ⟨hmOf_lt idx₂ hidx₂, by rw [hmOf_eq idx₂ hidx₂], ?_⟩,
        hbit_true idx₁ hidx₁, hbit_true idx₂ hidx₂⟩
      rw [hmOf_eq idx₁ hidx₁, hmOf_eq idx₂ hidx₂]; exact hall
    · -- F4
      simp only [List.all_map, List.all_eq_true, List.mem_filter, Function.comp_apply,
        List.any_map, List.any_eq_true, List.mem_range, beq_iff_eq, Bool.and_eq_true,
        evalNorm_zero, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true']
      intro v ⟨hvV, _⟩
      refine ⟨(v, η v), ⟨hdom v hvV, rfl⟩, ?_⟩
      intro m ⟨hm, hadjB, hnall⟩
      have hadj := (isAdjB_eq_true_iff I.graph _ _).1 hadjB
      by_contra htrue
      have hbt : bitAssign x m = true := Bool.eq_true_of_not_eq_false htrue
      have hbt' : decide (∃ idx, ∃ (_ : idx < k), mOf idx ‹_› = m) = true := by
        rw [bitAssign_eq, dite_eq_left hm] at hbt; exact hbt
      rw [decide_eq_true_eq] at hbt'
      obtain ⟨idx, hidx, rfl⟩ := hbt'
      rw [hmOf_eq idx hidx] at hadj hnall
      have hwV : W.getD idx 0 ∈ I.graph.vertices := by
        rw [List.getD_eq_getElem _ _ hidx]; exact hWsub _ (List.getElem_mem hidx)
      have hall := (allowsB_eq_true_iff I _ _ _ _).2 (hcon v hvV _ hwV hadj)
      rw [hall] at hnall; exact Bool.noConfusion hnall
  · rintro ⟨x, hwx, hev⟩
    dsimp only [binCSPToNorm3] at x hwx
    simp only [binCSPToNorm3, evalNorm_succ, ↓reduceIte, Bool.false_eq_true, List.all_append,
      Bool.and_eq_true] at hev
    obtain ⟨⟨hF1, hF2⟩, hF4⟩ := hev
    -- From F1 and weight = k, each row `idx < k` has a unique `m < M` with `x m = true`
    have hrow_ex : ∀ idx < k, ∃ m < M, (entries.getD m (0, 0)).1 = idx ∧ bitAssign x m = true := by
      simp only [List.all_map, List.all_eq_true, List.mem_range, Function.comp_apply,
        List.any_map, List.any_eq_true, List.mem_filter, beq_iff_eq, List.all_cons, List.all_nil,
        Bool.and_true] at hF1
      intro idx hidx
      obtain ⟨m, ⟨hm, hfst⟩, hx⟩ := hF1 idx hidx
      exact ⟨m, hm, hfst, hx⟩
    classical
    let T : Finset (Fin M) := Finset.univ.filter fun m : Fin M => x m = true
    have hTcard : T.card = k := by
      change T.card = (approxCover I.graph).length
      rw [← hwx]; unfold Cslib.BitString.weight; congr 1
    let rowOf : Fin M → Fin k := fun m =>
      ⟨(entries.getD m.val (0, 0)).1, (hEntryDom m.val m.isLt).1⟩
    have hsurj : T.image rowOf = Finset.univ := by
      ext idx
      simp only [Finset.mem_image, Finset.mem_univ, iff_true]
      obtain ⟨m, hm, hfst, hbx⟩ := hrow_ex idx.val idx.isLt
      have hxm : x ⟨m, hm⟩ = true := by rw [bitAssign_eq, dite_eq_left hm] at hbx; exact hbx
      exact ⟨⟨m, hm⟩, Finset.mem_filter.2 ⟨Finset.mem_univ (⟨m, hm⟩ : Fin M), hxm⟩, Fin.ext hfst⟩
    have hinj : Set.InjOn rowOf T := by
      have hcard_eq : (T.image rowOf).card = T.card := by
        rw [hsurj, Finset.card_univ, Fintype.card_fin, hTcard]
      exact Finset.injOn_of_card_image_eq hcard_eq
    choose mOf hmOf_lt hmOf_fst hmOf_true using hrow_ex
    have hrow_uniq : ∀ m (hm : m < M), bitAssign x m = true →
        m = mOf (entries.getD m (0, 0)).1 (hEntryDom m hm).1 := by
      intro m hm hbx
      set idx := (entries.getD m (0, 0)).1
      have hidx := (hEntryDom m hm).1
      have hxm : x ⟨m, hm⟩ = true := by rw [bitAssign_eq, dite_eq_left hm] at hbx; exact hbx
      have hm2 : x ⟨mOf idx hidx, hmOf_lt idx hidx⟩ = true := by
        have ht := hmOf_true idx hidx
        rw [bitAssign_eq, dite_eq_left (hmOf_lt idx hidx)] at ht; exact ht
      have heq := hinj (Finset.mem_filter.2 ⟨Finset.mem_univ (⟨m, hm⟩ : Fin M), hxm⟩)
        (Finset.mem_filter.2 ⟨Finset.mem_univ (⟨mOf idx hidx, hmOf_lt idx hidx⟩ : Fin M), hm2⟩)
        (Fin.ext (hmOf_fst idx hidx).symm)
      exact congrArg Fin.val heq
    -- Value chosen for each `idx < k`
    let valW : (idx : ℕ) → idx < k → ℕ := fun idx hidx =>
      (entries.getD (mOf idx hidx) (0, 0)).2
    have hvalW_dom : ∀ idx (hidx : idx < k), (W.getD idx 0, valW idx hidx) ∈ I.domains := by
      intro idx hidx
      have hd := (hEntryDom (mOf idx hidx) (hmOf_lt idx hidx)).2
      rwa [hmOf_fst idx hidx] at hd
    -- For each `v ∈ G.vertices \ W`, extract a conflict-free color `valS v` from F4
    have hS_ex : ∀ v ∈ I.graph.vertices, v ∉ W → ∃ c : ℕ, (v, c) ∈ I.domains ∧
        ∀ idx (hidx : idx < k), I.graph.toSimpleGraph.Adj v (W.getD idx 0) →
          I.allows v (W.getD idx 0) c (valW idx hidx) := by
      simp only [List.all_map, List.all_eq_true, List.mem_filter, Function.comp_apply,
        List.any_map, List.any_eq_true, List.mem_range, beq_iff_eq, Bool.and_eq_true,
        evalNorm_zero, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hF4
      intro v hvV hvW
      have hvWf : (W.any (· == v)) = false := by
        rw [Bool.eq_false_iff]; intro h
        obtain ⟨w, hw, heq⟩ := List.any_eq_true.1 h
        rw [beq_iff_eq] at heq; subst heq; exact hvW hw
      obtain ⟨⟨v', c⟩, ⟨hdom_vc, hv'⟩, hall⟩ := hF4 v ⟨hvV, hvWf⟩
      dsimp only at hv'; subst v'
      refine ⟨c, hdom_vc, fun idx hidx hadj => ?_⟩
      by_contra hnall
      have hnallB : allowsB I v (W.getD idx 0) c (valW idx hidx) = false :=
        Bool.eq_false_iff.2 fun h => hnall ((allowsB_eq_true_iff I _ _ _ _).1 h)
      have hadjB : isAdjB I.graph v (W.getD idx 0) = true :=
        (isAdjB_eq_true_iff I.graph _ _).2 hadj
      have hbf := hall (mOf idx hidx) ⟨hmOf_lt idx hidx, by rw [hmOf_fst idx hidx]; exact hadjB,
        by rw [hmOf_fst idx hidx]; exact hnallB⟩
      exact Bool.noConfusion ((hmOf_true idx hidx).symm.trans hbf)
    choose valS hvalS_dom hvalS_con using hS_ex
    -- Assemble full assignment `η : ℕ → ℕ`
    let η : ℕ → ℕ := fun u =>
      if hW : u ∈ W then
        let idx := W.idxOf u
        valW idx (List.idxOf_lt_length_iff.2 hW)
      else if hV : u ∈ I.graph.vertices then
        valS u hV hW
      else 0
    have hη_W : ∀ idx (hidx : idx < k), η (W.getD idx 0) = valW idx hidx := by
      intro idx hidx
      rw [List.getD_eq_getElem _ _ hidx]
      have hmem : W[idx]'hidx ∈ W := List.getElem_mem hidx
      simp only [η, hmem, ↓reduceDIte]
      have hidxEq : W.idxOf W[idx] = idx := List.Nodup.idxOf_getElem hWnodup idx hidx
      congr 1
    refine ⟨η, ?_, ?_⟩
    · intro u hu
      by_cases hW : u ∈ W
      · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hW
        have h1 := hη_W idx hidx
        rw [List.getD_eq_getElem _ _ hidx] at h1
        rw [h1]
        have h2 := hvalW_dom idx hidx
        rwa [List.getD_eq_getElem _ _ hidx] at h2
      · simp only [η, hW, hu, ↓reduceDIte]
        exact hvalS_dom u hu hW
    · intro u hu v hv huv
      by_cases huW : u ∈ W <;> by_cases hvW : v ∈ W
      · -- Both in `W`: follows from `hF2`
        obtain ⟨idx₁, hidx₁, rfl⟩ := List.mem_iff_getElem.1 huW
        obtain ⟨idx₂, hidx₂, rfl⟩ := List.mem_iff_getElem.1 hvW
        have h1 := hη_W idx₁ hidx₁
        have h2 := hη_W idx₂ hidx₂
        rw [List.getD_eq_getElem _ _ hidx₁] at h1
        rw [List.getD_eq_getElem _ _ hidx₂] at h2
        rw [h1, h2]
        simp only [List.all_flatMap, List.all_map, List.all_eq_true, List.mem_range,
          List.mem_filter, Function.comp_apply, List.any_flatMap, List.any_map, List.any_eq_true,
          Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, Bool.and_true] at hF2
        have hadjB : isAdjB I.graph (W.getD idx₁ 0) (W.getD idx₂ 0) = true := by
          rw [List.getD_eq_getElem _ _ hidx₁, List.getD_eq_getElem _ _ hidx₂]
          exact (isAdjB_eq_true_iff I.graph _ _).2 huv
        obtain ⟨m₁, ⟨hm₁, hfst₁⟩, m₂, ⟨hm₂, hfst₂, hallB⟩, hbx₁, hbx₂⟩ :=
          hF2 idx₁ hidx₁ idx₂ ⟨hidx₂, hadjB⟩
        have hm1eq : m₁ = mOf idx₁ hidx₁ := by
          have hu1 := hrow_uniq m₁ hm₁ hbx₁
          generalize_proofs hlt1 at hu1; revert hlt1 hu1; rw [hfst₁]; intro hlt1 hu1; exact hu1
        have hm2eq : m₂ = mOf idx₂ hidx₂ := by
          have hu2 := hrow_uniq m₂ hm₂ hbx₂
          generalize_proofs hlt2 at hu2; revert hlt2 hu2; rw [hfst₂]; intro hlt2 hu2; exact hu2
        subst hm1eq; subst hm2eq
        have hall := (allowsB_eq_true_iff I _ _ _ _).1 hallB
        rwa [List.getD_eq_getElem _ _ hidx₁, List.getD_eq_getElem _ _ hidx₂] at hall
      · -- `u ∈ W`, `v ∉ W`
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 huW
        have h1 := hη_W idx hidx
        rw [List.getD_eq_getElem _ _ hidx] at h1
        rw [h1]
        simp only [η, hvW, hv, ↓reduceDIte]
        rw [BinCSPInstance.allows_symm]
        have h3 := hvalS_con v hv hvW idx hidx (by
          rw [List.getD_eq_getElem _ _ hidx]; exact huv.symm)
        rwa [List.getD_eq_getElem _ _ hidx] at h3
      · -- `u ∉ W`, `v ∈ W`
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hvW
        have h1 := hη_W idx hidx
        rw [List.getD_eq_getElem _ _ hidx] at h1
        rw [h1]
        simp only [η, huW, hu, ↓reduceDIte]
        have h3 := hvalS_con u hu huW idx hidx (by
          rw [List.getD_eq_getElem _ _ hidx]; exact huv)
        rwa [List.getD_eq_getElem _ _ hidx] at h3
      · -- Neither in `W`: impossible since `W` is a vertex cover
        rcases hWcov u hu v hv huv with h | h
        · exact absurd h huW
        · exact absurd h hvW

section PolyVC

theorem poly_bool_not {α : Type} {encIn : α ↪ List Bool} {f : α → Bool}
    (hf : ComputableInPolyTime f encIn encBool) :
    ComputableInPolyTime (fun x => !f x) encIn encBool :=
  (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBool) (!·)).comp hf

theorem poly_bool_and {α : Type} {encIn : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f encIn encBool) (hg : ComputableInPolyTime g encIn encBool) :
    ComputableInPolyTime (fun x => f x && g x) encIn encBool :=
  (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool) (encOut := encBool)
    (fun p : Bool × Bool => p.1 && p.2)).comp (hf.prod hg)

theorem poly_bool_or {α : Type} {encIn : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f encIn encBool) (hg : ComputableInPolyTime g encIn encBool) :
    ComputableInPolyTime (fun x => f x || g x) encIn encBool :=
  (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool) (encOut := encBool)
    (fun p : Bool × Bool => p.1 || p.2)).comp (hf.prod hg)

theorem computableInPolyTime_isAdjB :
    ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => isAdjB p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encNat) encNat) encBool := by
  unfold isAdjB
  let γ := (Graph × ℕ) × ℕ
  let encIn : γ ↪ List Bool := encPair (encPair encGraph encNat) encNat
  have hG : ComputableInPolyTime (fun p : γ => p.1.1) encIn encGraph :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hu : ComputableInPolyTime (fun p : γ => p.1.2) encIn encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hv : ComputableInPolyTime (fun p : γ => p.2) encIn encNat :=
    ComputableInPolyTime.snd _ _
  have hE : ComputableInPolyTime (fun p : γ => p.1.1.edges) encIn
      (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.snd _ _).comp (hG.of_enc_eq fun _ => rfl)
  have hne : ComputableInPolyTime (fun p : γ => p.1.2 != p.2) encIn encBool :=
    (poly_bool_not (poly_binary_beq hu hv)).of_enc_eq fun _ => congrArg encBool <| by simp [bne]
  have heE : ComputableInPolyTime
      (fun p : γ => p.1.1.edges.any fun e => (e.1 == p.1.2 && e.2 == p.2) ||
        (e.1 == p.2 && e.2 == p.1.2)) encIn encBool := by
    refine ComputableInPolyTime.anyWithInput hE ?_
    let encE := encPair encIn (encPair encNat encNat)
    have hf1 : ComputableInPolyTime (fun y : γ × (ℕ × ℕ) => y.1) encE encIn :=
      ComputableInPolyTime.fst _ _
    have he1 : ComputableInPolyTime (fun y : γ × (ℕ × ℕ) => y.2.1) encE encNat :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have he2 : ComputableInPolyTime (fun y : γ × (ℕ × ℕ) => y.2.2) encE encNat :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    exact poly_bool_or
      (poly_bool_and (poly_binary_beq he1 (hu.comp hf1)) (poly_binary_beq he2 (hv.comp hf1)))
      (poly_bool_and (poly_binary_beq he1 (hv.comp hf1)) (poly_binary_beq he2 (hu.comp hf1)))
  exact poly_bool_and hne heE

theorem computableInPolyTime_allowsB :
    ComputableInPolyTime
      (fun p : BinCSPInstance × ((ℕ × ℕ) × (ℕ × ℕ)) =>
        allowsB p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      (encPair encBinCSP (encPair (encPair encNat encNat) (encPair encNat encNat))) encBool := by
  unfold allowsB
  let γ := BinCSPInstance × ((ℕ × ℕ) × (ℕ × ℕ))
  let encIn : γ ↪ List Bool :=
    encPair encBinCSP (encPair (encPair encNat encNat) (encPair encNat encNat))
  have hI : ComputableInPolyTime (fun p : γ => p.1) encIn encBinCSP :=
    ComputableInPolyTime.fst _ _
  have hC := computableInPolyTime_binCSPConstraints hI
  have hu : ComputableInPolyTime (fun p : γ => p.2.1.1) encIn encNat :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hv : ComputableInPolyTime (fun p : γ => p.2.1.2) encIn encNat :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have ha : ComputableInPolyTime (fun p : γ => p.2.2.1) encIn encNat :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hb : ComputableInPolyTime (fun p : γ => p.2.2.2) encIn encNat :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  refine ComputableInPolyTime.anyWithInput hC ?_
  let encC := encPair encIn (encPair (encPair encNat encNat) (encPair encNat encNat))
  have hf1 : ComputableInPolyTime (fun y : γ × ((ℕ × ℕ) × (ℕ × ℕ)) => y.1) encC encIn :=
    ComputableInPolyTime.fst _ _
  have hc11 : ComputableInPolyTime (fun y : γ × ((ℕ × ℕ) × (ℕ × ℕ)) => y.2.1.1) encC encNat :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hc12 : ComputableInPolyTime (fun y : γ × ((ℕ × ℕ) × (ℕ × ℕ)) => y.2.1.2) encC encNat :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hc21 : ComputableInPolyTime (fun y : γ × ((ℕ × ℕ) × (ℕ × ℕ)) => y.2.2.1) encC encNat :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hc22 : ComputableInPolyTime (fun y : γ × ((ℕ × ℕ) × (ℕ × ℕ)) => y.2.2.2) encC encNat :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  exact poly_bool_or
    (poly_bool_and
      (poly_bool_and (poly_binary_beq hc11 (hu.comp hf1)) (poly_binary_beq hc12 (hv.comp hf1)))
      (poly_bool_and (poly_binary_beq hc21 (ha.comp hf1)) (poly_binary_beq hc22 (hb.comp hf1))))
    (poly_bool_and
      (poly_bool_and (poly_binary_beq hc11 (hv.comp hf1)) (poly_binary_beq hc12 (hu.comp hf1)))
      (poly_bool_and (poly_binary_beq hc21 (hb.comp hf1)) (poly_binary_beq hc22 (ha.comp hf1))))

private theorem computableInPolyTime_binCSPToNorm3 :
    ComputableInPolyTime binCSPToNorm3 encBinCSP (encNormSAT 3) := by
  have hG : ComputableInPolyTime BinCSPInstance.graph encBinCSP encGraph :=
    computableInPolyTime_binCSPGraph (ComputableInPolyTime.id' (encIn := encBinCSP))
  have hD : ComputableInPolyTime BinCSPInstance.domains encBinCSP
      (encList (encPair encNat encNat)) :=
    computableInPolyTime_binCSPDomains (ComputableInPolyTime.id' (encIn := encBinCSP))
  have hW : ComputableInPolyTime (fun I : BinCSPInstance => approxCover I.graph)
      encBinCSP (encList encNat) := computableInPolyTime_approxCover.comp hG
  have hk : ComputableInPolyTime (fun I : BinCSPInstance => (approxCover I.graph).length)
      encBinCSP encUnary := (ComputableInPolyTime.length_list encNat).comp hW
  have hrk := ComputableInPolyTime.range.comp hk
  have hentries : ComputableInPolyTime
      (fun I : BinCSPInstance => vcEntries (approxCover I.graph) I.domains)
      encBinCSP (encList (encPair encNat encNat)) := by
    unfold vcEntries
    refine ComputableInPolyTime.flatMapWithInput hrk ?_
    have hw : ComputableInPolyTime (fun x : BinCSPInstance × ℕ =>
        (approxCover x.1.graph).getD x.2 0) (encPair encBinCSP encUnary) encNat :=
      ComputableInPolyTime.listGetDWithInput (fallback := 0)
        (hW.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _)
    have hfilt : ComputableInPolyTime
        (fun x : BinCSPInstance × ℕ =>
          x.1.domains.filter fun p => p.1 == (approxCover x.1.graph).getD x.2 0)
        (encPair encBinCSP encUnary) (encList (encPair encNat encNat)) := by
      refine ComputableInPolyTime.filterWithInput (hD.comp (ComputableInPolyTime.fst _ _)) ?_
      exact poly_binary_beq
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
        (hw.comp (ComputableInPolyTime.fst _ _))
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    exact (ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))).prod
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hM : ComputableInPolyTime
      (fun I : BinCSPInstance => (vcEntries (approxCover I.graph) I.domains).length)
      encBinCSP encUnary := (ComputableInPolyTime.length_list _).comp hentries
  have hrM := ComputableInPolyTime.range.comp hM
  have hF1 : ComputableInPolyTime
      (fun I : BinCSPInstance =>
        let W := approxCover I.graph
        let entries := vcEntries W I.domains
        (List.range W.length).map fun idx =>
          ((List.range entries.length).filter fun m =>
            (entries.getD m (0, 0)).1 == idx).map fun m => [(m, true)])
      encBinCSP (encList (encList (encList (encPair encNat encBool)))) := by
    refine ComputableInPolyTime.mapWithInput hrk ?_
    have hfilt : ComputableInPolyTime
        (fun x : BinCSPInstance × ℕ =>
          (List.range (vcEntries (approxCover x.1.graph) x.1.domains).length).filter fun m =>
            ((vcEntries (approxCover x.1.graph) x.1.domains).getD m (0, 0)).1 == x.2)
        (encPair encBinCSP encUnary) (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (hrM.comp (ComputableInPolyTime.fst _ _)) ?_
      let enc2 := encPair (encPair encBinCSP encUnary) encUnary
      have hI2 : ComputableInPolyTime (fun y : (BinCSPInstance × ℕ) × ℕ => y.1.1) enc2 encBinCSP :=
        (ComputableInPolyTime.fst encBinCSP encUnary).comp
          (ComputableInPolyTime.fst (encPair encBinCSP encUnary) encUnary)
      have he : ComputableInPolyTime
          (fun y : (BinCSPInstance × ℕ) × ℕ =>
            (vcEntries (approxCover y.1.1.graph) y.1.1.domains).getD y.2 (0, 0))
          enc2 (encPair encNat encNat) :=
        ComputableInPolyTime.listGetDWithInput (fallback := (0, 0))
          (hentries.comp hI2) (ComputableInPolyTime.snd _ _)
      exact poly_binary_beq ((ComputableInPolyTime.fst _ _).comp he)
        (ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    exact ComputableInPolyTime.cons'
      ((ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)).prod
        (ComputableInPolyTime.const (encOut := encBool) true))
      (ComputableInPolyTime.const (encOut := encList (encPair encNat encBool)) [])
  have hF2 : ComputableInPolyTime
      (fun I : BinCSPInstance =>
        let W := approxCover I.graph
        let entries := vcEntries W I.domains
        (List.range W.length).flatMap fun idx₁ =>
          ((List.range W.length).filter fun idx₂ =>
            isAdjB I.graph (W.getD idx₁ 0) (W.getD idx₂ 0)).map fun idx₂ =>
              ((List.range entries.length).filter fun m₁ =>
                (entries.getD m₁ (0, 0)).1 == idx₁).flatMap fun m₁ =>
                ((List.range entries.length).filter fun m₂ =>
                  (entries.getD m₂ (0, 0)).1 == idx₂ &&
                  allowsB I (W.getD idx₁ 0) (W.getD idx₂ 0)
                    (entries.getD m₁ (0, 0)).2 (entries.getD m₂ (0, 0)).2).map fun m₂ =>
                  [(m₁, true), (m₂, true)])
      encBinCSP (encList (encList (encList (encPair encNat encBool)))) := by
    refine ComputableInPolyTime.flatMapWithInput hrk ?_
    have hfilt2 : ComputableInPolyTime
        (fun x : BinCSPInstance × ℕ =>
          (List.range (approxCover x.1.graph).length).filter fun idx₂ =>
            isAdjB x.1.graph ((approxCover x.1.graph).getD x.2 0)
              ((approxCover x.1.graph).getD idx₂ 0))
        (encPair encBinCSP encUnary) (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (hrk.comp (ComputableInPolyTime.fst _ _)) ?_
      let enc2 := encPair (encPair encBinCSP encUnary) encUnary
      have hI2 : ComputableInPolyTime (fun y : (BinCSPInstance × ℕ) × ℕ => y.1.1) enc2 encBinCSP :=
        (ComputableInPolyTime.fst encBinCSP encUnary).comp
          (ComputableInPolyTime.fst (encPair encBinCSP encUnary) encUnary)
      have hG' := hG.comp hI2
      have hW' := hW.comp hI2
      have hw1 := ComputableInPolyTime.listGetDWithInput (fallback := 0) hW'
        ((ComputableInPolyTime.snd encBinCSP encUnary).comp
          (ComputableInPolyTime.fst (encPair encBinCSP encUnary) encUnary))
      have hw2 := ComputableInPolyTime.listGetDWithInput (fallback := 0) hW'
        (ComputableInPolyTime.snd (encPair encBinCSP encUnary) encUnary)
      exact computableInPolyTime_isAdjB.comp ((hG'.prod hw1).prod hw2)
    refine ComputableInPolyTime.mapWithInput hfilt2 ?_
    let enc2 := encPair (encPair encBinCSP encUnary) encUnary
    have hI2 : ComputableInPolyTime (fun x : (BinCSPInstance × ℕ) × ℕ => x.1.1) enc2 encBinCSP :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hfm1 : ComputableInPolyTime
        (fun x : (BinCSPInstance × ℕ) × ℕ =>
          (List.range (vcEntries (approxCover x.1.1.graph) x.1.1.domains).length).filter fun m₁ =>
            ((vcEntries (approxCover x.1.1.graph) x.1.1.domains).getD m₁ (0, 0)).1 == x.1.2)
        enc2 (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (hrM.comp hI2) ?_
      have he1 := ComputableInPolyTime.listGetDWithInput (fallback := (0, 0))
        (hentries.comp (hI2.comp (ComputableInPolyTime.fst enc2 encUnary)))
        (ComputableInPolyTime.snd enc2 encUnary)
      exact poly_binary_beq ((ComputableInPolyTime.fst _ _).comp he1)
        (ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.snd _ _).comp
            ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
    refine ComputableInPolyTime.flatMapWithInput hfm1 ?_
    let enc3 := encPair enc2 encUnary
    have hI3 : ComputableInPolyTime (fun x : ((BinCSPInstance × ℕ) × ℕ) × ℕ => x.1.1.1)
        enc3 encBinCSP := hI2.comp (ComputableInPolyTime.fst _ _)
    have hfm2 : ComputableInPolyTime
        (fun x : ((BinCSPInstance × ℕ) × ℕ) × ℕ =>
          let W := approxCover x.1.1.1.graph
          let entries := vcEntries W x.1.1.1.domains
          (List.range entries.length).filter fun m₂ =>
            (entries.getD m₂ (0, 0)).1 == x.1.2 &&
            allowsB x.1.1.1 (W.getD x.1.1.2 0) (W.getD x.1.2 0)
              (entries.getD x.2 (0, 0)).2 (entries.getD m₂ (0, 0)).2)
        enc3 (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (hrM.comp hI3) ?_
      let enc4 := encPair enc3 encUnary
      have hI4 : ComputableInPolyTime (fun y : (((BinCSPInstance × ℕ) × ℕ) × ℕ) × ℕ => y.1.1.1.1)
          enc4 encBinCSP := hI3.comp (ComputableInPolyTime.fst _ _)
      have hW4 := hW.comp hI4
      have hE4 := hentries.comp hI4
      have hi1 : ComputableInPolyTime (fun y : (((BinCSPInstance × ℕ) × ℕ) × ℕ) × ℕ => y.1.1.1.2)
          enc4 encUnary :=
        (ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp
            ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
      have hi2 : ComputableInPolyTime (fun y : (((BinCSPInstance × ℕ) × ℕ) × ℕ) × ℕ => y.1.1.2)
          enc4 encUnary :=
        (ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
      have hm1 : ComputableInPolyTime (fun y : (((BinCSPInstance × ℕ) × ℕ) × ℕ) × ℕ => y.1.2)
          enc4 encUnary :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hm2 : ComputableInPolyTime (fun y : (((BinCSPInstance × ℕ) × ℕ) × ℕ) × ℕ => y.2)
          enc4 encUnary := ComputableInPolyTime.snd _ _
      have he1 := ComputableInPolyTime.listGetDWithInput (fallback := (0, 0)) hE4 hm1
      have he2 := ComputableInPolyTime.listGetDWithInput (fallback := (0, 0)) hE4 hm2
      have hw1 := ComputableInPolyTime.listGetDWithInput (fallback := 0) hW4 hi1
      have hw2 := ComputableInPolyTime.listGetDWithInput (fallback := 0) hW4 hi2
      have hrow := poly_binary_beq ((ComputableInPolyTime.fst _ _).comp he2)
        (ComputableInPolyTime.unary_to_binary.comp hi2)
      have hall := computableInPolyTime_allowsB.comp
        (hI4.prod ((hw1.prod hw2).prod
          (((ComputableInPolyTime.snd _ _).comp he1).prod
            ((ComputableInPolyTime.snd _ _).comp he2))))
      exact poly_bool_and hrow hall
    refine ComputableInPolyTime.mapWithInput hfm2 ?_
    have hm1b := ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.snd enc2 encUnary).comp (ComputableInPolyTime.fst enc3 encUnary))
    have hm2b := ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd enc3 encUnary)
    exact ComputableInPolyTime.cons'
      (hm1b.prod (ComputableInPolyTime.const (encOut := encBool) true))
      (ComputableInPolyTime.cons'
        (hm2b.prod (ComputableInPolyTime.const (encOut := encBool) true))
        (ComputableInPolyTime.const (encOut := encList (encPair encNat encBool)) []))
  have hF4 : ComputableInPolyTime
      (fun I : BinCSPInstance =>
        let W := approxCover I.graph
        let entries := vcEntries W I.domains
        (I.graph.vertices.filter fun v => !(W.any (· == v))).map fun v =>
          ((I.domains.filter fun p => p.1 == v).map Prod.snd).map fun c =>
            ((List.range entries.length).filter fun m =>
              let e := entries.getD m (0, 0)
              let w := W.getD e.1 0
              isAdjB I.graph v w && !(allowsB I v w c e.2)).map fun m =>
                (m, false))
      encBinCSP (encList (encList (encList (encPair encNat encBool)))) := by
    have hV : ComputableInPolyTime (fun I : BinCSPInstance => I.graph.vertices)
        encBinCSP (encList encNat) :=
      (ComputableInPolyTime.fst _ _).comp (hG.of_enc_eq fun _ => rfl)
    have hS : ComputableInPolyTime
        (fun I : BinCSPInstance =>
          I.graph.vertices.filter fun v => !((approxCover I.graph).any (· == v)))
        encBinCSP (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput hV ?_
      refine poly_bool_not
        (ComputableInPolyTime.anyWithInput (hW.comp (ComputableInPolyTime.fst _ _)) ?_)
      exact poly_binary_beq (ComputableInPolyTime.snd _ _)
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    refine ComputableInPolyTime.mapWithInput hS ?_
    have hdomV : ComputableInPolyTime
        (fun x : BinCSPInstance × ℕ => (x.1.domains.filter fun p => p.1 == x.2).map Prod.snd)
        (encPair encBinCSP encNat) (encList encNat) := by
      have hfd : ComputableInPolyTime
          (fun x : BinCSPInstance × ℕ => x.1.domains.filter fun p => p.1 == x.2)
          (encPair encBinCSP encNat) (encList (encPair encNat encNat)) := by
        refine ComputableInPolyTime.filterWithInput (hD.comp (ComputableInPolyTime.fst _ _)) ?_
        exact poly_binary_beq
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      exact ComputableInPolyTime.mapWithInput hfd
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
    refine ComputableInPolyTime.mapWithInput hdomV ?_
    let enc2 := encPair (encPair encBinCSP encNat) encNat
    have hI2 : ComputableInPolyTime (fun x : (BinCSPInstance × ℕ) × ℕ => x.1.1) enc2 encBinCSP :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hfm : ComputableInPolyTime
        (fun x : (BinCSPInstance × ℕ) × ℕ =>
          let W := approxCover x.1.1.graph
          let entries := vcEntries W x.1.1.domains
          (List.range entries.length).filter fun m =>
            let e := entries.getD m (0, 0)
            let w := W.getD e.1 0
            isAdjB x.1.1.graph x.1.2 w && !(allowsB x.1.1 x.1.2 w x.2 e.2))
        enc2 (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (hrM.comp hI2) ?_
      let enc3 := encPair enc2 encUnary
      have hI3 : ComputableInPolyTime (fun y : ((BinCSPInstance × ℕ) × ℕ) × ℕ => y.1.1.1)
          enc3 encBinCSP := hI2.comp (ComputableInPolyTime.fst _ _)
      have hv3 : ComputableInPolyTime (fun y : ((BinCSPInstance × ℕ) × ℕ) × ℕ => y.1.1.2)
          enc3 encNat :=
        (ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
      have hc3 : ComputableInPolyTime (fun y : ((BinCSPInstance × ℕ) × ℕ) × ℕ => y.1.2)
          enc3 encNat :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hW3 := hW.comp hI3
      have hE3 := hentries.comp hI3
      have he3 := ComputableInPolyTime.listGetDWithInput (fallback := (0, 0)) hE3
        (ComputableInPolyTime.snd _ _)
      have hidxU : ComputableInPolyTime
          (fun y : ((BinCSPInstance × ℕ) × ℕ) × ℕ =>
            min (approxCover y.1.1.1.graph).length
              ((vcEntries (approxCover y.1.1.1.graph) y.1.1.1.domains).getD y.2 (0, 0)).1)
          enc3 encUnary :=
        ComputableInPolyTime.binary_min_unary' (hk.comp hI3)
          ((ComputableInPolyTime.fst _ _).comp he3)
      have hw3 : ComputableInPolyTime
          (fun y : ((BinCSPInstance × ℕ) × ℕ) × ℕ =>
            (approxCover y.1.1.1.graph).getD
              ((vcEntries (approxCover y.1.1.1.graph) y.1.1.1.domains).getD y.2 (0, 0)).1 0)
          enc3 encNat :=
        (ComputableInPolyTime.listGetDWithInput (fallback := 0) hW3 hidxU).of_enc_eq fun y =>
          congrArg encNat <| by
            dsimp only [Function.comp_apply]
            set W := approxCover y.1.1.1.graph
            set entries := vcEntries W y.1.1.1.domains
            by_cases hlt : (entries.getD y.2 (0, 0)).1 < W.length
            · rw [Nat.min_eq_right hlt.le]
            · have hge : W.length ≤ (entries.getD y.2 (0, 0)).1 := Nat.le_of_not_lt hlt
              rw [Nat.min_eq_left hge, List.getD_eq_default _ _ (le_refl _),
                List.getD_eq_default _ _ hge]
      have hadj := computableInPolyTime_isAdjB.comp (((hG.comp hI3).prod hv3).prod hw3)
      have hall := computableInPolyTime_allowsB.comp
        (hI3.prod ((hv3.prod hw3).prod (hc3.prod ((ComputableInPolyTime.snd _ _).comp he3))))
      exact poly_bool_and hadj (poly_bool_not hall)
    refine ComputableInPolyTime.mapWithInput hfm ?_
    exact (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)).prod
      (ComputableInPolyTime.const (encOut := encBool) false)
  have hF : ComputableInPolyTime (fun I : BinCSPInstance => (binCSPToNorm3 I).formula)
      encBinCSP (encNormFormula 3) :=
    ((hF1.listAppend' hF2).listAppend' hF4).of_enc_eq fun _ => rfl
  exact (hM.prod (hF.prod (ComputableInPolyTime.unary_to_binary.comp hk))).of_enc_eq fun _ => rfl

end PolyVC

/-- **Lemma `lem:vc_membership`**: `BinCSP` parameterized by `Graph.vertexCoverNum` is in `W[3]`. -/
theorem lem_vc_membership :
    BinCSP ∈ W 3 encBinCSP (fun I => I.graph.vertexCoverNum) := by
  obtain ⟨d, hd⟩ := WeightedNormSAT_mem_W 3
  exact ⟨d, (FPTReducible.of_computableInPolyTime computableInPolyTime_binCSPToNorm3
    (h := fun k => 2 * k) binCSPToNorm3_weight_le binCSPToNorm3_mem_iff).trans hd⟩

/-- **Theorem `thm:vertex_cover`** (`arXiv:2208.12543` Theorem 1):
Binary CSP parameterized by the vertex cover number is `W[3]`-complete. -/
theorem thm_vertex_cover :
    WComplete 3 encBinCSP (fun I => I.graph.vertexCoverNum) BinCSP :=
  ⟨lem_vc_membership, lemma_w3hard⟩

end

end Papers.arxiv_2208_12543
