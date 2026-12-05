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

public import Papers.arxiv_2208_12543.ListColoringHard
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredLoop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import Mathlib.Data.List.GetD

/-!
# `XSLP`-Completeness of List Coloring Parameterized by Treedepth (Appendix C.1)

Formalizes the `XSLP`-completeness of `ListColoringTD` (Appendix C.1, line 1421 of
`arXiv:2208.12543`):

* `listColoringTD_mem_XSLP`: `ListColoringTD ∈ XSLP` via logspace `ListColoringInstance.toBinCSP`.
* `binCSPTDToListColoringTD` and `binCSPTD_plReducible_listColoringTD`: logspace (hence `PL`)
  reduction from `BinCSPTD` to `ListColoringTD`, increasing elimination forest depth by at most `1`.
* `cor_listcol_td_xslp_complete`: `ListColoringTD` is `XSLP`-complete.
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing.MultiTapeTM SimpleGraph

public section

/-- Logspace reduction from `ListColoringTD` to `BinCSPTD` preserving the elimination forest. -/
theorem listColoringTD_mem_XSLP :
    ListColoringTD ∈ XSLP encListColoringTD ListColoringTDInstance.param := by
  let f : ListColoringTDInstance → BinCSPTDInstance := fun I => ⟨I.lc.toBinCSP, I.forest⟩
  have hlc : ComputableInLogSpace ListColoringTDInstance.lc encListColoringTD encListColoring :=
    (ComputableInLogSpace.fst _ _).comp
      (ComputableInLogSpace.of_eq (f := fun I : ListColoringTDInstance => (I.lc, I.forest))
        fun _ => rfl)
  have hfor : ComputableInLogSpace ListColoringTDInstance.forest encListColoringTD
      encElimForestData :=
    (ComputableInLogSpace.snd _ _).comp
      (ComputableInLogSpace.of_eq (f := fun I : ListColoringTDInstance => (I.lc, I.forest))
        fun _ => rfl)
  have htoBin : ComputableInLogSpace ListColoringInstance.toBinCSP encListColoring encBinCSP := by
    have hcons : ComputableInLogSpace
        (fun I : ListColoringInstance => I.toBinCSP.constraints)
        encListColoring (encList (encPair (encPair encNat encNat) (encPair encNat encNat))) := by
      simp only [ListColoringInstance.toBinCSP_constraints]
      let enc1 := encPair encListColoring (encPair encNat encNat)
      have hI1 : ComputableInLogSpace (fun a : ListColoringInstance × (ℕ × ℕ) => a.1)
          enc1 encListColoring := ComputableInLogSpace.fst _ _
      have he1 : ComputableInLogSpace (fun a : ListColoringInstance × (ℕ × ℕ) => a.2)
          enc1 (encPair encNat encNat) := ComputableInLogSpace.snd _ _
      have he11 := (ComputableInLogSpace.fst encNat encNat).comp he1
      have he12 := (ComputableInLogSpace.snd encNat encNat).comp he1
      have hfiltP := ComputableInLogSpace.listFilter (logSpace_lcLists.comp hI1)
        (ComputableInLogSpace.equal
          ((ComputableInLogSpace.fst encNat encNat).comp
            (ComputableInLogSpace.snd enc1 (encPair encNat encNat)))
          (he11.comp (ComputableInLogSpace.fst enc1 (encPair encNat encNat))))
      let enc2 := encPair enc1 (encPair encNat encNat)
      have ha2 : ComputableInLogSpace (fun b : (ListColoringInstance × (ℕ × ℕ)) × (ℕ × ℕ) => b.1)
          enc2 enc1 := ComputableInLogSpace.fst _ _
      have hI2 := hI1.comp ha2
      have he21 := he11.comp ha2
      have he22 := he12.comp ha2
      have hp22 := (ComputableInLogSpace.snd encNat encNat).comp
        (ComputableInLogSpace.snd enc1 (encPair encNat encNat))
      have hfiltQ := ComputableInLogSpace.listFilter (logSpace_lcLists.comp hI2)
        (logSpace_boolAnd
          (ComputableInLogSpace.equal
            ((ComputableInLogSpace.fst encNat encNat).comp
              (ComputableInLogSpace.snd enc2 (encPair encNat encNat)))
            (he22.comp (ComputableInLogSpace.fst enc2 (encPair encNat encNat))))
          (logSpace_boolNot (ComputableInLogSpace.equal
            (hp22.comp (ComputableInLogSpace.fst enc2 (encPair encNat encNat)))
            ((ComputableInLogSpace.snd encNat encNat).comp
              (ComputableInLogSpace.snd enc2 (encPair encNat encNat))))))
      let enc3 := encPair enc2 (encPair encNat encNat)
      have hb3 : ComputableInLogSpace
          (fun c : ((ListColoringInstance × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) => c.1)
          enc3 enc2 := ComputableInLogSpace.fst _ _
      have hinner3 := ComputableInLogSpace.listMap hfiltQ
        (ComputableInLogSpace.pair
          (ComputableInLogSpace.pair (he21.comp hb3) (he22.comp hb3))
          (ComputableInLogSpace.pair (hp22.comp hb3)
            ((ComputableInLogSpace.snd encNat encNat).comp (ComputableInLogSpace.snd _ _))))
      have hinner2 := ComputableInLogSpace.listFlatMap hfiltP hinner3
      exact (ComputableInLogSpace.listFlatMap (logSpace_graphEdges.comp logSpace_lcGraph)
        hinner2).congr_fun fun _ => rfl
    exact logSpace_binCSPMk logSpace_lcGraph logSpace_lcLists hcons
  have hf_ls : ComputableInLogSpace f encListColoringTD encBinCSPTD :=
    (ComputableInLogSpace.pair (htoBin.comp hlc) hfor).congr fun _ => rfl
  refine ⟨f, id, ComputableNat.id, ComputableInLogSpace.computableInPL hf_ls,
    fun _ => le_rfl, fun I => ?_⟩
  change (I.forest.IsValidFor I.lc.graph ∧ I.lc ∈ ListColoring) ↔
    (I.forest.IsValidFor I.lc.toBinCSP.graph ∧ I.lc.toBinCSP ∈ BinCSP)
  exact and_congr Iff.rfl I.lc.toBinCSP_mem_iff.symm

/-- Pigeonhole bound for orbits inside a finite vertex list: if `F.parentOf` maps `G.vertices` into
`G.vertices` and `v ∈ G.vertices` reaches a fixed point in `< F.depth` steps, it reaches one in
`< min F.depth G.vertices.length` steps. -/
private theorem reaches_root_lt_min {F : ElimForestData} {G : Cslib.Complexity.Graph}
    (hclosed : ∀ v ∈ G.vertices, F.parentOf v ∈ G.vertices) {v : ℕ} (hv : v ∈ G.vertices)
    {m : ℕ} (hm : m < F.depth)
    (hfix : F.parentOf ((F.parentOf)^[m] v) = (F.parentOf)^[m] v) :
    ∃ m' < min F.depth G.vertices.length,
      F.parentOf ((F.parentOf)^[m'] v) = (F.parentOf)^[m'] v := by
  classical
  have hex : ∃ k, k < F.depth ∧ F.parentOf ((F.parentOf)^[k] v) = (F.parentOf)^[k] v :=
    ⟨m, hm, hfix⟩
  let m₀ := Nat.find hex
  obtain ⟨hm₀_lt, hm₀_fix⟩ := Nat.find_spec hex
  have hm₀_min : ∀ k < m₀, F.parentOf ((F.parentOf)^[k] v) ≠ (F.parentOf)^[k] v :=
    fun k hk hfk => Nat.find_min hex hk ⟨lt_trans hk hm₀_lt, hfk⟩
  have hmem_iter : ∀ k, (F.parentOf)^[k] v ∈ G.vertices := fun k => by
    induction k with
    | zero => exact hv
    | succ k ih => rw [Function.iterate_succ_apply']; exact hclosed _ ih
  have hinj : Set.InjOn (fun k => (F.parentOf)^[k] v) (Finset.range (m₀ + 1) : Set ℕ) := by
    intro a ha b hb hab
    by_contra hne
    have hlt_case : ∀ i j, i < j → j ≤ m₀ → (F.parentOf)^[i] v = (F.parentOf)^[j] v → False := by
      intro i j hij hjm heq
      have hd_pos : 0 < j - i := by omega
      have hmod_eq : ∀ q, (F.parentOf)^[i + q * (j - i)] v = (F.parentOf)^[i] v := fun q => by
        induction q with
        | zero => simp
        | succ q ih =>
          rw [Nat.succ_mul, ← Nat.add_assoc, show i + q * (j - i) + (j - i) =
            (j - i) + (i + q * (j - i)) by omega, Function.iterate_add_apply, ih,
            ← Function.iterate_add_apply, show (j - i) + i = j by omega, ← heq]
      have hrem : (F.parentOf)^[i + (m₀ - i) % (j - i)] v = (F.parentOf)^[m₀] v := by
        have hq : m₀ = i + (m₀ - i) / (j - i) * (j - i) + (m₀ - i) % (j - i) := by
          have := Nat.div_add_mod (m₀ - i) (j - i)
          rw [Nat.mul_comm] at this; omega
        have h2 : (F.parentOf)^[m₀] v =
            (F.parentOf)^[(m₀ - i) % (j - i)]
              ((F.parentOf)^[i + (m₀ - i) / (j - i) * (j - i)] v) := by
          conv_lhs => rw [hq, Nat.add_comm (i + _), Function.iterate_add_apply]
        rw [h2, hmod_eq, ← Function.iterate_add_apply, Nat.add_comm]
      have hlt_m₀ : i + (m₀ - i) % (j - i) < m₀ := by
        have := Nat.mod_lt (m₀ - i) hd_pos; omega
      exact hm₀_min _ hlt_m₀ (by rw [hrem, hm₀_fix])
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt_case a b hlt (Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)) hab
    · exact hlt_case b a hgt (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)) hab.symm
  have hcard : m₀ + 1 ≤ G.vertices.length := by
    calc m₀ + 1 = ((Finset.range (m₀ + 1)).image fun k => (F.parentOf)^[k] v).card := by
          rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      _ ≤ G.vertices.toFinset.card := Finset.card_le_card fun x hx => by
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hx; exact List.mem_toFinset.2 (hmem_iter k)
      _ ≤ G.vertices.length := List.toFinset_card_le _
  exact ⟨m₀, lt_min hm₀_lt (by omega), hm₀_fix⟩

/-- Index-based parent step on `G.vertices` (always `≤ G.vertices.length`). -/
@[expose] def parentIdxOf (F : ElimForestData) (G : Cslib.Complexity.Graph) (idx : ℕ) : ℕ :=
  let v := (G.vertices[idx]?).getD 0
  let p := F.parentOf v
  ((List.range G.vertices.length).filter fun j =>
    decide (((G.vertices[j]?).getD 0) = p)).headD G.vertices.length

theorem parentIdxOf_eq (F : ElimForestData) (G : Cslib.Complexity.Graph) (idx : ℕ) :
    parentIdxOf F G idx = (
  let v := (G.vertices[idx]?).getD 0
  let p := F.parentOf v
  ((List.range G.vertices.length).filter fun j =>
    decide (((G.vertices[j]?).getD 0) = p)).headD G.vertices.length
    ) := rfl

private theorem parentIdxOf_le (F : ElimForestData) (G : Cslib.Complexity.Graph) (idx : ℕ) :
    parentIdxOf F G idx ≤ G.vertices.length := by
  unfold parentIdxOf
  dsimp only
  cases h : (List.range G.vertices.length).filter (fun j =>
      decide ((G.vertices[j]?).getD 0 = F.parentOf ((G.vertices[idx]?).getD 0))) with
  | nil => simp
  | cons hd tl =>
    have hmem : hd ∈ (List.range G.vertices.length).filter fun j =>
        decide ((G.vertices[j]?).getD 0 = F.parentOf ((G.vertices[idx]?).getD 0)) := by
      rw [h]; exact List.mem_cons_self
    have hlt := List.mem_range.1 (List.mem_filter.1 hmem).1
    rw [List.headD_cons]; omega

/-- Decidable check that `u` is an ancestor of `v` in `F` within `steps` parent steps. -/
@[expose] def isAncInSteps (F : ElimForestData) (G : Cslib.Complexity.Graph) (steps : ℕ)
    (uIdx vIdx : ℕ) : Bool :=
  (List.range (steps + 1)).any fun m =>
    let curIdx := (parentIdxOf F G)^[min m G.vertices.length] (min vIdx G.vertices.length)
    decide (curIdx < G.vertices.length) &&
      decide (((G.vertices[curIdx]?).getD 0) = ((G.vertices[uIdx]?).getD 0))

theorem isAncInSteps_eq (F : ElimForestData) (G : Cslib.Complexity.Graph) (steps : ℕ)
    (uIdx vIdx : ℕ) :
    isAncInSteps F G steps uIdx vIdx = (
  (List.range (steps + 1)).any fun m =>
    let curIdx := (parentIdxOf F G)^[min m G.vertices.length] (min vIdx G.vertices.length)
    decide (curIdx < G.vertices.length) &&
      decide (((G.vertices[curIdx]?).getD 0) = ((G.vertices[uIdx]?).getD 0))
    ) := rfl

/-- Decidable check for `F.IsValidFor G`. -/
@[expose] def checkValidForest (F : ElimForestData) (G : Cslib.Complexity.Graph) : Bool :=
  let L := G.vertices.length
  let steps := min F.depth L
  let closedB := G.vertices.all fun v => decide (F.parentOf v ∈ G.vertices)
  let reachB := (List.range L).all fun idx =>
    (List.range steps).any fun m =>
      let c := (parentIdxOf F G)^[min m L] (min idx L)
      decide (c < L) && decide (F.parentOf ((G.vertices[c]?).getD 0) = (G.vertices[c]?).getD 0)
  let edgeB := (List.range L).all fun i =>
    (List.range L).all fun j =>
      !isAdjB G ((G.vertices[i]?).getD 0) ((G.vertices[j]?).getD 0) ||
        isAncInSteps F G steps i j || isAncInSteps F G steps j i
  closedB && reachB && edgeB

private theorem parentIdxOf_spec {F : ElimForestData} {G : Cslib.Complexity.Graph}
    (hclosed : ∀ v ∈ G.vertices, F.parentOf v ∈ G.vertices) {idx : ℕ}
    (hidx : idx < G.vertices.length) :
    parentIdxOf F G idx < G.vertices.length ∧
      (G.vertices[parentIdxOf F G idx]?).getD 0 = F.parentOf ((G.vertices[idx]?).getD 0) := by
  have hv : (G.vertices[idx]?).getD 0 ∈ G.vertices := by
    rw [List.getElem?_eq_getElem hidx, Option.getD_some]; exact List.getElem_mem hidx
  have hp : F.parentOf ((G.vertices[idx]?).getD 0) ∈ G.vertices := hclosed _ hv
  obtain ⟨j₀, hj₀, hval⟩ := List.getElem_of_mem hp
  have hmem : j₀ ∈ (List.range G.vertices.length).filter fun j =>
      decide ((G.vertices[j]?).getD 0 = F.parentOf ((G.vertices[idx]?).getD 0)) := by
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq, List.getElem?_eq_getElem hj₀,
      Option.getD_some]
    exact ⟨hj₀, hval⟩
  cases hfilt : (List.range G.vertices.length).filter (fun j =>
      decide ((G.vertices[j]?).getD 0 = F.parentOf ((G.vertices[idx]?).getD 0))) with
  | nil => rw [hfilt] at hmem; simp at hmem
  | cons hd tl =>
    have hhd : hd ∈ (List.range G.vertices.length).filter fun j =>
        decide ((G.vertices[j]?).getD 0 = F.parentOf ((G.vertices[idx]?).getD 0)) := by
      rw [hfilt]; exact List.mem_cons_self
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hhd
    have hpeq : parentIdxOf F G idx = hd := by simp [parentIdxOf, hfilt]
    rw [hpeq]; exact hhd

private theorem iter_parentIdxOf_spec {F : ElimForestData} {G : Cslib.Complexity.Graph}
    (hclosed : ∀ v ∈ G.vertices, F.parentOf v ∈ G.vertices) {idx : ℕ}
    (hidx : idx < G.vertices.length) :
    ∀ m, (parentIdxOf F G)^[m] idx < G.vertices.length ∧
      (G.vertices[(parentIdxOf F G)^[m] idx]?).getD 0 =
        (F.parentOf)^[m] ((G.vertices[idx]?).getD 0)
  | 0 => ⟨hidx, rfl⟩
  | m + 1 => by
    obtain ⟨h1, h2⟩ := iter_parentIdxOf_spec hclosed hidx m
    obtain ⟨h3, h4⟩ := parentIdxOf_spec hclosed h1
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨h3, h4.trans (congrArg F.parentOf h2)⟩

theorem checkValidForest_eq_true_iff (F : ElimForestData) (G : Cslib.Complexity.Graph) :
    checkValidForest F G = true ↔ F.IsValidFor G := by
  unfold checkValidForest; simp only [ElimForestData.IsValidFor_eq]
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    isAdjB_eq_true_iff]
  constructor
  · rintro ⟨⟨hclosed, hreach⟩, hedge⟩
    refine ⟨hclosed, ?_, ?_⟩
    · intro v hv
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hv
      obtain ⟨m, hm, _, hfix⟩ := hreach idx hidx
      have hmL : min m G.vertices.length = m := Nat.min_eq_left (by omega)
      have hiL : min idx G.vertices.length = idx := Nat.min_eq_left (by omega)
      rw [hmL, hiL] at hfix
      obtain ⟨_, hval⟩ := iter_parentIdxOf_spec hclosed hidx m
      rw [List.getElem?_eq_getElem hidx, Option.getD_some] at hval
      rw [hval] at hfix
      exact ⟨m, lt_of_lt_of_le hm (Nat.min_le_left _ _), hfix⟩
    · intro u hu v hv huv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      have h := hedge i hi j hj
      rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some,
        Option.getD_some] at h
      rcases h with (hnot | hanc1) | hanc2
      · exact absurd huv hnot
      · simp only [isAncInSteps, List.any_eq_true, List.mem_range, Bool.and_eq_true,
          decide_eq_true_eq] at hanc1
        obtain ⟨m, hm, _, heq⟩ := hanc1
        have hmL : min m G.vertices.length = m := Nat.min_eq_left (by omega)
        have hjL : min j G.vertices.length = j := Nat.min_eq_left (by omega)
        rw [hmL, hjL] at heq
        obtain ⟨_, hval⟩ := iter_parentIdxOf_spec hclosed hj m
        rw [List.getElem?_eq_getElem hi, Option.getD_some] at heq
        rw [List.getElem?_eq_getElem hj, Option.getD_some] at hval
        exact Or.inl ⟨m, hval.symm.trans heq⟩
      · simp only [isAncInSteps, List.any_eq_true, List.mem_range, Bool.and_eq_true,
          decide_eq_true_eq] at hanc2
        obtain ⟨m, hm, _, heq⟩ := hanc2
        have hmL : min m G.vertices.length = m := Nat.min_eq_left (by omega)
        have hiL : min i G.vertices.length = i := Nat.min_eq_left (by omega)
        rw [hmL, hiL] at heq
        obtain ⟨_, hval⟩ := iter_parentIdxOf_spec hclosed hi m
        rw [List.getElem?_eq_getElem hj, Option.getD_some] at heq
        rw [List.getElem?_eq_getElem hi, Option.getD_some] at hval
        exact Or.inr ⟨m, hval.symm.trans heq⟩
  · rintro ⟨hclosed, hreach, hedge⟩
    refine ⟨⟨hclosed, ?_⟩, ?_⟩
    · intro idx hidx
      have hv : G.vertices[idx] ∈ G.vertices := List.getElem_mem hidx
      obtain ⟨m, hm, hfix⟩ := hreach _ hv
      obtain ⟨m', hm', hfix'⟩ := reaches_root_lt_min hclosed hv hm hfix
      obtain ⟨hlt', hval'⟩ := iter_parentIdxOf_spec hclosed hidx m'
      rw [List.getElem?_eq_getElem hidx, Option.getD_some] at hval'
      have hmL : min m' G.vertices.length = m' := Nat.min_eq_left (by omega)
      have hiL : min idx G.vertices.length = idx := Nat.min_eq_left (by omega)
      exact ⟨m', hm', by rw [hmL, hiL]; exact hlt', by rw [hmL, hiL, hval']; exact hfix'⟩
    · intro i hi j hj
      rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some,
        Option.getD_some]
      by_cases huv : G.toSimpleGraph.Adj G.vertices[i] G.vertices[j]
      · have hreach_step : ∀ (a b : ℕ) (ha : a < G.vertices.length) (hb : b < G.vertices.length),
            F.IsAncestor G.vertices[a] G.vertices[b] →
            isAncInSteps F G (min F.depth G.vertices.length) a b = true := by
          intro a b ha hb ⟨m, hm⟩
          obtain ⟨r, hr, hfix⟩ := hreach _ (List.getElem_mem hb)
          obtain ⟨r', hr', hfix'⟩ := reaches_root_lt_min hclosed (List.getElem_mem hb) hr hfix
          have hiter_ge : ∀ t ≥ r', (F.parentOf)^[t] G.vertices[b] =
              (F.parentOf)^[r'] G.vertices[b] := by
            intro t ht
            obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
            induction k with
            | zero => rfl
            | succ k ih =>
              rw [← Nat.add_assoc, Function.iterate_succ_apply', ih (Nat.le_add_right r' k)]
              exact hfix'
          let m' := min m r'
          have hm'_le : m' < min F.depth G.vertices.length + 1 := by omega
          have hm'_eq : (F.parentOf)^[m'] G.vertices[b] = G.vertices[a] := by
            by_cases hmr : m ≤ r'
            · simp [m', Nat.min_eq_left hmr, hm]
            · simp only [m', Nat.min_eq_right (Nat.le_of_not_le hmr)]
              rw [← hiter_ge m (by omega), hm]
          obtain ⟨hlt, hval⟩ := iter_parentIdxOf_spec hclosed hb m'
          rw [List.getElem?_eq_getElem hb, Option.getD_some] at hval
          have hmL : min m' G.vertices.length = m' := Nat.min_eq_left (by omega)
          have hbL : min b G.vertices.length = b := Nat.min_eq_left (by omega)
          simp only [isAncInSteps, List.any_eq_true, List.mem_range, Bool.and_eq_true,
            decide_eq_true_eq]
          exact ⟨m', hm'_le, by rw [hmL, hbL]; exact hlt, by
            rw [hmL, hbL, hval, hm'_eq, List.getElem?_eq_getElem ha, Option.getD_some]⟩
        rcases hedge _ (List.getElem_mem hi) _ (List.getElem_mem hj) huv with h1 | h2
        · exact Or.inl (Or.inr (hreach_step i j hi hj h1))
        · exact Or.inr (hreach_step j i hj hi h2)
      · exact Or.inl (Or.inl huv)

/-- Invalid dummy `ListColoringTDInstance` with depth `0` (never in `ListColoringTD`). -/
@[expose] def invalidLCTD : ListColoringTDInstance :=
  ⟨⟨⟨[0], []⟩, []⟩, ⟨[], 0⟩⟩

theorem invalidLCTD_not_mem : invalidLCTD ∉ ListColoringTD := by
  rintro ⟨⟨_, hreach, _⟩, _⟩
  obtain ⟨m, hm, _⟩ := hreach 0 List.mem_cons_self
  simp [invalidLCTD] at hm

/-- Reduction from `BinCSPTD` to `ListColoringTD` (`arXiv:2208.12543` Appendix C.1, line 1421). -/
@[expose] def binCSPTDToListColoringTD (I : BinCSPTDInstance) : ListColoringTDInstance :=
  if !checkValidForest I.forest I.csp.graph then invalidLCTD
  else
    let G := I.csp.graph
    let F := I.forest
    let steps := min F.depth G.vertices.length
    let origParents := G.vertices.map fun u => (2 * u, 2 * F.parentOf u)
    let gadParents := (forbiddenPairs I.csp).map fun pq =>
      let i := ((List.range G.vertices.length).filter fun k =>
        decide ((G.vertices[k]?).getD 0 = pq.1.1)).headD G.vertices.length
      let j := ((List.range G.vertices.length).filter fun k =>
        decide ((G.vertices[k]?).getD 0 = pq.2.1)).headD G.vertices.length
      (gadgetVertex pq.1 pq.2, if isAncInSteps F G steps i j then 2 * pq.2.1 else 2 * pq.1.1)
    ⟨binCSPToListColoring I.csp, ⟨origParents ++ gadParents, F.depth + 1⟩⟩

theorem binCSPTDToListColoringTD_param_le (I : BinCSPTDInstance) :
    (binCSPTDToListColoringTD I).param ≤ I.param + 1 := by
  unfold binCSPTDToListColoringTD; simp only [ListColoringTDInstance.param_eq,
    BinCSPTDInstance.param_eq]
  split_ifs
  · simp [invalidLCTD]
  · exact le_rfl

theorem binCSPTDToListColoringTD_mem_iff (I : BinCSPTDInstance) :
    binCSPTDToListColoringTD I ∈ ListColoringTD ↔ I ∈ BinCSPTD := by
  unfold binCSPTDToListColoringTD
  by_cases hval : checkValidForest I.forest I.csp.graph = true
  · simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hF : I.forest.IsValidFor I.csp.graph := (checkValidForest_eq_true_iff _ _).1 hval
    have hF' : (⟨I.csp.graph.vertices.map (fun u => (2 * u, 2 * I.forest.parentOf u)) ++
        (forbiddenPairs I.csp).map (fun pq =>
          let i := ((List.range I.csp.graph.vertices.length).filter fun k =>
            decide ((I.csp.graph.vertices[k]?).getD 0 = pq.1.1)).headD I.csp.graph.vertices.length
          let j := ((List.range I.csp.graph.vertices.length).filter fun k =>
            decide ((I.csp.graph.vertices[k]?).getD 0 = pq.2.1)).headD I.csp.graph.vertices.length
          (gadgetVertex pq.1 pq.2, if isAncInSteps I.forest I.csp.graph
              (min I.forest.depth I.csp.graph.vertices.length) i j
            then 2 * pq.2.1 else 2 * pq.1.1)),
        I.forest.depth + 1⟩ : ElimForestData).IsValidFor (binCSPToListColoring I.csp).graph := by
      set G := I.csp.graph
      set F := I.forest
      set steps := min F.depth G.vertices.length
      set F' : ElimForestData :=
        ⟨G.vertices.map (fun u => (2 * u, 2 * F.parentOf u)) ++
          (forbiddenPairs I.csp).map (fun pq =>
            let i := ((List.range G.vertices.length).filter fun k =>
              decide ((G.vertices[k]?).getD 0 = pq.1.1)).headD G.vertices.length
            let j := ((List.range G.vertices.length).filter fun k =>
              decide ((G.vertices[k]?).getD 0 = pq.2.1)).headD G.vertices.length
            (gadgetVertex pq.1 pq.2,
              if isAncInSteps F G steps i j then 2 * pq.2.1 else 2 * pq.1.1)), F.depth + 1⟩
      obtain ⟨hclosed, hreach, hedge⟩ := hF
      have hpar_even : ∀ u ∈ G.vertices, F'.parentOf (2 * u) = 2 * F.parentOf u := by
        intro u hu
        rw [ElimForestData.parentOf_eq]; dsimp only [F']; rw [List.find?_append]
        have hsome : (G.vertices.map fun v => (2 * v, 2 * F.parentOf v)).find?
            (fun p => p.1 == 2 * u) = some (2 * u, 2 * F.parentOf u) := by
          cases hf : (G.vertices.map fun v => (2 * v, 2 * F.parentOf v)).find?
              (fun p => p.1 == 2 * u) with
          | none =>
            exfalso
            have h1 := List.find?_eq_none.1 hf (2 * u, 2 * F.parentOf u)
              (List.mem_map.2 ⟨u, hu, rfl⟩)
            simp at h1
          | some p =>
            have hmem := List.mem_of_find?_eq_some hf
            have hpred := List.find?_some hf
            obtain ⟨v, _, rfl⟩ := List.mem_map.1 hmem
            simp only [beq_iff_eq] at hpred
            have hvu : v = u := by omega
            subst hvu; rfl
        rw [hsome]; rfl
      have hpar_gad : ∀ pq ∈ forbiddenPairs I.csp, F'.parentOf (gadgetVertex pq.1 pq.2) =
            let i := ((List.range G.vertices.length).filter fun k =>
              decide ((G.vertices[k]?).getD 0 = pq.1.1)).headD G.vertices.length
            let j := ((List.range G.vertices.length).filter fun k =>
              decide ((G.vertices[k]?).getD 0 = pq.2.1)).headD G.vertices.length
            if isAncInSteps F G steps i j then 2 * pq.2.1 else 2 * pq.1.1 := by
        intro pq hpq
        rw [ElimForestData.parentOf_eq]; dsimp only [F']; rw [List.find?_append]
        have hnone : (G.vertices.map fun v => (2 * v, 2 * F.parentOf v)).find?
            (fun p => p.1 == gadgetVertex pq.1 pq.2) = none := by
          refine List.find?_eq_none.2 fun p hp => ?_
          obtain ⟨v, _, rfl⟩ := List.mem_map.1 hp
          simp [beq_iff_eq, (gadgetVertex_ne_two_mul pq.1 pq.2 v).symm]
        rw [hnone]; dsimp only [Option.or]
        set tgt :=
          let i := ((List.range G.vertices.length).filter fun k =>
            decide ((G.vertices[k]?).getD 0 = pq.1.1)).headD G.vertices.length
          let j := ((List.range G.vertices.length).filter fun k =>
            decide ((G.vertices[k]?).getD 0 = pq.2.1)).headD G.vertices.length
          if isAncInSteps F G steps i j then 2 * pq.2.1 else 2 * pq.1.1
        cases hf : ((forbiddenPairs I.csp).map fun pq' =>
            let i := ((List.range G.vertices.length).filter fun k =>
              decide ((G.vertices[k]?).getD 0 = pq'.1.1)).headD G.vertices.length
            let j := ((List.range G.vertices.length).filter fun k =>
              decide ((G.vertices[k]?).getD 0 = pq'.2.1)).headD G.vertices.length
            (gadgetVertex pq'.1 pq'.2,
              if isAncInSteps F G steps i j then 2 * pq'.2.1 else 2 * pq'.1.1)).find?
            (fun p => p.1 == gadgetVertex pq.1 pq.2) with
        | none =>
          exfalso
          have h1 := List.find?_eq_none.1 hf (gadgetVertex pq.1 pq.2, tgt)
            (List.mem_map.2 ⟨pq, hpq, rfl⟩)
          simp at h1
        | some p =>
          have hmem := List.mem_of_find?_eq_some hf
          have hpred := List.find?_some hf
          obtain ⟨pq', _, rfl⟩ := List.mem_map.1 hmem
          simp only [beq_iff_eq] at hpred
          obtain ⟨h1, h2⟩ := gadgetVertex_inj hpred
          have heq : pq' = pq := Prod.ext h1 h2
          subst heq; rfl
      have hiter_even : ∀ m u, u ∈ G.vertices →
          (F'.parentOf)^[m] (2 * u) = 2 * (F.parentOf)^[m] u := by
        intro m u hu
        induction m with
        | zero => rfl
        | succ m ih =>
          have hmem : (F.parentOf)^[m] u ∈ G.vertices := by
            clear ih; induction m with
            | zero => exact hu
            | succ k ihk => rw [Function.iterate_succ_apply']; exact hclosed _ ihk
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hpar_even _ hmem]
      refine ⟨?_, ?_, ?_⟩
      · intro v hv
        simp only [binCSPToListColoring_eq, List.mem_append, List.mem_map] at hv
        rcases hv with ⟨u, hu, rfl⟩ | ⟨pq, hpq, rfl⟩
        · rw [hpar_even u hu]
          exact List.mem_append_left _ (List.mem_map.2 ⟨F.parentOf u, hclosed u hu, rfl⟩)
        · rw [hpar_gad pq hpq]
          obtain ⟨_, _, hpv, hqv, _, _⟩ := mem_forbiddenPairs_iff.1 hpq
          dsimp only; split_ifs
          · exact List.mem_append_left _ (List.mem_map.2 ⟨pq.2.1, hqv, rfl⟩)
          · exact List.mem_append_left _ (List.mem_map.2 ⟨pq.1.1, hpv, rfl⟩)
      · intro v hv
        simp only [binCSPToListColoring_eq, List.mem_append, List.mem_map] at hv
        rcases hv with ⟨u, hu, rfl⟩ | ⟨pq, hpq, rfl⟩
        · obtain ⟨m, hm, hfix⟩ := hreach u hu
          have hmem : (F.parentOf)^[m] u ∈ G.vertices := by
            clear hfix hm; induction m with
            | zero => exact hu
            | succ k ihk => rw [Function.iterate_succ_apply']; exact hclosed _ ihk
          refine ⟨m, by change m < F.depth + 1; omega, ?_⟩
          rw [hiter_even m u hu, hpar_even _ hmem, hfix]
        · obtain ⟨_, _, hpv, hqv, _, _⟩ := mem_forbiddenPairs_iff.1 hpq
          have hstep : ∃ w ∈ G.vertices, F'.parentOf (gadgetVertex pq.1 pq.2) = 2 * w := by
            rw [hpar_gad pq hpq]
            dsimp only; split_ifs
            · exact ⟨pq.2.1, hqv, rfl⟩
            · exact ⟨pq.1.1, hpv, rfl⟩
          obtain ⟨w, hw, hpw⟩ := hstep
          obtain ⟨m, hm, hfix⟩ := hreach w hw
          have hmem : (F.parentOf)^[m] w ∈ G.vertices := by
            clear hfix hm; induction m with
            | zero => exact hw
            | succ k ihk => rw [Function.iterate_succ_apply']; exact hclosed _ ihk
          refine ⟨m + 1, by change m + 1 < F.depth + 1; omega, ?_⟩
          rw [Function.iterate_succ_apply, hpw, hiter_even m w hw, hpar_even _ hmem, hfix]
      · intro x _ y _ hxy
        rw [adj_binCSPToListColoring_iff] at hxy
        have haux : ∀ pq ∈ forbiddenPairs I.csp,
            F'.IsAncestor (2 * pq.1.1) (gadgetVertex pq.1 pq.2) ∧
            F'.IsAncestor (2 * pq.2.1) (gadgetVertex pq.1 pq.2) := by
          intro pq hpq
          obtain ⟨_, _, hpv, hqv, hadj_pq, _⟩ := mem_forbiddenPairs_iff.1 hpq
          have hfind : ∀ u ∈ G.vertices, let idx := ((List.range G.vertices.length).filter fun k =>
                decide ((G.vertices[k]?).getD 0 = u)).headD G.vertices.length
              idx < G.vertices.length ∧ (G.vertices[idx]?).getD 0 = u := by
            intro u hu
            obtain ⟨k₀, hk₀, hval₀⟩ := List.getElem_of_mem hu
            have hmem : k₀ ∈ (List.range G.vertices.length).filter fun k =>
                decide ((G.vertices[k]?).getD 0 = u) := by
              rw [List.mem_filter, List.mem_range, decide_eq_true_eq,
                List.getElem?_eq_getElem hk₀, Option.getD_some]
              exact ⟨hk₀, hval₀⟩
            cases hf : (List.range G.vertices.length).filter (fun k =>
                decide ((G.vertices[k]?).getD 0 = u)) with
            | nil => rw [hf] at hmem; simp at hmem
            | cons hd tl =>
              have hhd : hd ∈ (List.range G.vertices.length).filter fun k =>
                  decide ((G.vertices[k]?).getD 0 = u) := by rw [hf]; exact List.mem_cons_self
              rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hhd
              simpa [List.headD_cons] using hhd
          obtain ⟨hi_lt, hi_val⟩ := hfind pq.1.1 hpv
          obtain ⟨hj_lt, hj_val⟩ := hfind pq.2.1 hqv
          set i := ((List.range G.vertices.length).filter fun k =>
            decide ((G.vertices[k]?).getD 0 = pq.1.1)).headD G.vertices.length
          set j := ((List.range G.vertices.length).filter fun k =>
            decide ((G.vertices[k]?).getD 0 = pq.2.1)).headD G.vertices.length
          by_cases hancB : isAncInSteps F G steps i j = true
          · have hpg : F'.parentOf (gadgetVertex pq.1 pq.2) = 2 * pq.2.1 := by
              rw [hpar_gad pq hpq]
              change (if isAncInSteps F G steps i j = true then 2 * pq.2.1 else 2 * pq.1.1) = _
              simp only [hancB, ↓reduceIte]
            simp only [isAncInSteps, List.any_eq_true, List.mem_range, Bool.and_eq_true,
              decide_eq_true_eq] at hancB
            obtain ⟨m, hm, _, heq⟩ := hancB
            have hmL : min m G.vertices.length = m := Nat.min_eq_left (by omega)
            have hjL : min j G.vertices.length = j := Nat.min_eq_left (by omega)
            rw [hmL, hjL] at heq
            obtain ⟨_, hiter⟩ := iter_parentIdxOf_spec hclosed hj_lt m
            rw [hj_val] at hiter; rw [hiter, hi_val] at heq
            refine ⟨⟨m + 1, ?_⟩, ⟨1, hpg⟩⟩
            rw [Function.iterate_succ_apply, hpg, hiter_even m pq.2.1 hqv, heq]
          · have hpg : F'.parentOf (gadgetVertex pq.1 pq.2) = 2 * pq.1.1 := by
              rw [hpar_gad pq hpq]
              change (if isAncInSteps F G steps i j = true then 2 * pq.2.1 else 2 * pq.1.1) = _
              simp only [hancB, Bool.false_eq_true, ↓reduceIte]
            have hnot1 : ¬ F.IsAncestor pq.1.1 pq.2.1 := by
              rintro ⟨m, hm⟩
              obtain ⟨r, hr, hfix⟩ := hreach pq.2.1 hqv
              obtain ⟨r', hr', hfix'⟩ := reaches_root_lt_min hclosed hqv hr hfix
              have hiter_ge : ∀ t ≥ r', (F.parentOf)^[t] pq.2.1 = (F.parentOf)^[r'] pq.2.1 := by
                intro t ht
                obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
                induction k with
                | zero => rfl
                | succ k ih =>
                  rw [← Nat.add_assoc, Function.iterate_succ_apply', ih (Nat.le_add_right r' k)]
                  exact hfix'
              let m' := min m r'
              have hm'_eq : (F.parentOf)^[m'] pq.2.1 = pq.1.1 := by
                by_cases hmr : m ≤ r'
                · simp [m', Nat.min_eq_left hmr, hm]
                · simp only [m', Nat.min_eq_right (Nat.le_of_not_le hmr)]
                  rw [← hiter_ge m (by omega), hm]
              obtain ⟨hlt, hiter⟩ := iter_parentIdxOf_spec hclosed hj_lt m'
              rw [hj_val] at hiter
              have hmL : min m' G.vertices.length = m' := Nat.min_eq_left (by omega)
              have hjL : min j G.vertices.length = j := Nat.min_eq_left (by omega)
              apply hancB
              simp only [isAncInSteps, List.any_eq_true, List.mem_range, Bool.and_eq_true,
                decide_eq_true_eq]
              exact ⟨m', by omega, by rw [hmL, hjL]; exact hlt, by
                rw [hmL, hjL, hiter, hm'_eq, hi_val]⟩
            obtain ⟨m, hm⟩ := (hedge pq.1.1 hpv pq.2.1 hqv hadj_pq).resolve_left hnot1
            refine ⟨⟨1, hpg⟩, ⟨m + 1, ?_⟩⟩
            rw [Function.iterate_succ_apply, hpg, hiter_even m pq.1.1 hpv, hm]
        rcases hxy with ⟨pq, hpq, rfl | rfl, rfl⟩ | ⟨pq, hpq, rfl, rfl | rfl⟩
        · exact Or.inl (haux pq hpq).1
        · exact Or.inl (haux pq hpq).2
        · exact Or.inr (haux pq hpq).1
        · exact Or.inr (haux pq hpq).2
    change (_ ∧ binCSPToListColoring I.csp ∈ ListColoring) ↔
      (I.forest.IsValidFor I.csp.graph ∧ I.csp ∈ BinCSP)
    exact ⟨fun ⟨_, h2⟩ => ⟨hF, (binCSPToListColoring_mem_iff I.csp).1 h2⟩,
      fun ⟨_, h2⟩ => ⟨hF', (binCSPToListColoring_mem_iff I.csp).2 h2⟩⟩
  · have hfalse : checkValidForest I.forest I.csp.graph = false :=
      Bool.eq_false_iff.2 hval
    simp only [hfalse, Bool.not_false, ↓reduceIte]
    have hnot : ¬ I.forest.IsValidFor I.csp.graph := fun hv =>
      hval ((checkValidForest_eq_true_iff _ _).2 hv)
    exact ⟨fun h => absurd h invalidLCTD_not_mem, fun ⟨hv, _⟩ => absurd hv hnot⟩

/-! ### Logspace computability of `binCSPTDToListColoringTD` -/

theorem logSpace_elimParents :
    ComputableInLogSpace ElimForestData.parents encElimForestData
      (encList (encPair encNat encNat)) :=
  (ComputableInLogSpace.fst _ _).comp
    (ComputableInLogSpace.of_eq (f := fun F : ElimForestData => (F.parents, F.depth)) fun _ => rfl)

theorem logSpace_elimDepth :
    ComputableInLogSpace ElimForestData.depth encElimForestData encNat :=
  (ComputableInLogSpace.snd _ _).comp
    (ComputableInLogSpace.of_eq (f := fun F : ElimForestData => (F.parents, F.depth)) fun _ => rfl)

theorem logSpace_listIsEmpty {α : Type} {encA : α ↪ List Bool} :
    ComputableInLogSpace (List.isEmpty : List α → Bool) (encList encA) encBool :=
  ComputableInLogSpace.of_isEmpty fun l => by
    cases l with
    | nil => rfl
    | cons x xs =>
      rw [List.isEmpty_cons, encList_cons]
      symm
      rw [List.isEmpty_eq_false_iff]
      intro h
      have hlen := congrArg List.length h
      rw [List.length_append, length_frame] at hlen
      simp at hlen

theorem logSpace_parentOf :
    ComputableInLogSpace (fun p : ElimForestData × ℕ => p.1.parentOf p.2)
      (encPair encElimForestData encNat) encNat := by
  let enc0 := encPair encElimForestData encNat
  have hF : ComputableInLogSpace (fun p : ElimForestData × ℕ => p.1) enc0 encElimForestData :=
    ComputableInLogSpace.fst _ _
  have hu : ComputableInLogSpace (fun p : ElimForestData × ℕ => p.2) enc0 encNat :=
    ComputableInLogSpace.snd _ _
  have hfilt := ComputableInLogSpace.listFilter (logSpace_elimParents.comp hF)
    (ComputableInLogSpace.equal
      ((ComputableInLogSpace.fst encNat encNat).comp
        (ComputableInLogSpace.snd enc0 (encPair encNat encNat)))
      (hu.comp (ComputableInLogSpace.fst enc0 (encPair encNat encNat))))
  have hisEmp : ComputableInLogSpace
      (fun p : ElimForestData × ℕ => (p.1.parents.filter fun q => decide (q.1 = p.2)).isEmpty)
      enc0 encBool :=
    logSpace_listIsEmpty.comp hfilt
  have hhd := (ComputableInLogSpace.snd encNat encNat).comp
    ((ComputableInLogSpace.listHeadD (0, 0)).comp hfilt)
  refine (ComputableInLogSpace.ite hisEmp hu hhd).congr_fun fun ⟨F, u⟩ => ?_
  dsimp only [ElimForestData.parentOf_eq, Function.comp_apply]
  induction F.parents with
  | nil => simp
  | cons q qs ih =>
    simp only [List.filter_cons, List.find?_cons]
    by_cases h : q.1 = u
    · simp [h]
    · have hbeq : (q.1 == u) = false := beq_eq_false_iff_ne.2 h
      simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, hbeq]
      exact ih

theorem logSpace_minDepthLen {α : Type} {encA : α ↪ List Bool}
    {fd fl : α → ℕ} (hfd : ComputableInLogSpace fd encA encNat)
    (hfl : ComputableInLogSpace fl encA encUnary) :
    ComputableInLogSpace (fun a => min (fd a) (fl a)) encA encUnary := by
  have hlt : ComputableInLogSpace (fun p : ℕ × α => decide (p.1 < fd p.2))
      (encPair encUnary encA) encBool := by
    let enc1 := encPair encUnary encA
    have hi1 : ComputableInLogSpace (fun p : ℕ × α => p.1) enc1 encUnary :=
      ComputableInLogSpace.fst _ _
    have ha1 : ComputableInLogSpace (fun p : ℕ × α => p.2) enc1 encA :=
      ComputableInLogSpace.snd _ _
    have hi1_succ := ComputableInLogSpace.unaryAdd hi1
      (ComputableInLogSpace.const (encMid := encUnary) 1)
    have hle := ComputableInLogSpace.anyRangeUnary hi1_succ
      (ComputableInLogSpace.equal
        (hfd.comp (ha1.comp (ComputableInLogSpace.snd encUnary enc1)))
        (ComputableInLogSpace.unaryToBinary (ComputableInLogSpace.fst encUnary enc1)))
    refine (logSpace_boolNot hle).congr_fun fun ⟨i, a⟩ => Bool.eq_iff_iff.2 ?_
    simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true, List.mem_range,
      decide_eq_true_eq, Function.comp_apply, not_exists, not_and]
    exact ⟨fun h j hj heq => by omega,
      fun h => Nat.lt_of_not_ge fun hle' => h (fd a) (by omega) rfl⟩
  have hfilt := ComputableInLogSpace.listFilter (ComputableInLogSpace.range.comp hfl)
    (hlt.comp (ComputableInLogSpace.pair
      (ComputableInLogSpace.snd encA encUnary) (ComputableInLogSpace.fst encA encUnary)))
  refine (ComputableInLogSpace.listLength.comp hfilt).congr_fun fun a => ?_
  dsimp only [Function.comp_apply]
  have haux : ∀ n d : ℕ, ((List.range n).filter fun i => decide (i < d)).length = min d n := by
    intro n d
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih, List.filter_cons,
        List.filter_nil]
      by_cases h : n < d <;> simp [h] <;> omega
  exact (haux (fl a) (fd a)).symm

theorem logSpace_findVertexIdx :
    ComputableInLogSpace
      (fun p : Cslib.Complexity.Graph × ℕ =>
        ((List.range p.1.vertices.length).filter fun j =>
          decide ((p.1.vertices[j]?).getD 0 = p.2)).headD p.1.vertices.length)
      (encPair encGraph encNat) encUnary := by
  let enc0 := encPair encGraph encNat
  have hG : ComputableInLogSpace (fun p : Cslib.Complexity.Graph × ℕ => p.1) enc0 encGraph :=
    ComputableInLogSpace.fst _ _
  have hu : ComputableInLogSpace (fun p : Cslib.Complexity.Graph × ℕ => p.2) enc0 encNat :=
    ComputableInLogSpace.snd _ _
  have hV := logSpace_graphVertices.comp hG
  have hL := ComputableInLogSpace.listLength.comp hV
  have hfilt := ComputableInLogSpace.listFilter (ComputableInLogSpace.range.comp hL) (by
    have ha1 := ComputableInLogSpace.fst enc0 encUnary
    have hj1 := ComputableInLogSpace.snd enc0 encUnary
    have hvj := (ComputableInLogSpace.optionGetD 0).comp
      ((ComputableInLogSpace.getElem? encNat).comp (ComputableInLogSpace.pair (hV.comp ha1) hj1))
    exact ComputableInLogSpace.equal hvj (hu.comp ha1))
  have hisEmp : ComputableInLogSpace
      (fun p : Cslib.Complexity.Graph × ℕ =>
        ((List.range p.1.vertices.length).filter fun j =>
          decide ((p.1.vertices[j]?).getD 0 = p.2)).isEmpty)
      enc0 encBool :=
    logSpace_listIsEmpty.comp hfilt
  have hhd := (ComputableInLogSpace.listHeadD (encOut := encUnary) 0).comp hfilt
  refine (ComputableInLogSpace.ite hisEmp hL hhd).congr_fun fun p => ?_
  dsimp only [Function.comp_apply]
  cases ((List.range p.1.vertices.length).filter fun j =>
    decide ((p.1.vertices[j]?).getD 0 = p.2)) <;> rfl

theorem logSpace_parentIdxOf :
    ComputableInLogSpace
      (fun p : (ElimForestData × Cslib.Complexity.Graph) × ℕ => parentIdxOf p.1.1 p.1.2 p.2)
      (encPair (encPair encElimForestData encGraph) encUnary) encUnary := by
  let encFG := encPair encElimForestData encGraph
  let enc0 := encPair encFG encUnary
  have hF := (ComputableInLogSpace.fst _ _).comp (ComputableInLogSpace.fst encFG encUnary)
  have hG := (ComputableInLogSpace.snd _ _).comp (ComputableInLogSpace.fst encFG encUnary)
  have hidx := ComputableInLogSpace.snd encFG encUnary
  have hv := (ComputableInLogSpace.optionGetD 0).comp
    ((ComputableInLogSpace.getElem? encNat).comp
      (ComputableInLogSpace.pair (logSpace_graphVertices.comp hG) hidx))
  have hp := logSpace_parentOf.comp (ComputableInLogSpace.pair hF hv)
  exact logSpace_findVertexIdx.comp (ComputableInLogSpace.pair hG hp)

/-- Iterating `parentIdxOf F G` for `min m L` steps from `min idx L` is in LogSpace, via
`ComputableInSpace.loopWith_of_invariant` with binary registers `(stepCount, curIdx) ≤ L`. -/
theorem logSpace_iterParentIdx :
    ComputableInLogSpace
      (fun p : (ElimForestData × Cslib.Complexity.Graph) × (ℕ × ℕ) =>
        (parentIdxOf p.1.1 p.1.2)^[min p.2.1 p.1.2.vertices.length]
          (min p.2.2 p.1.2.vertices.length))
      (encPair (encPair encElimForestData encGraph) (encPair encUnary encUnary)) encUnary := by
  let A := (ElimForestData × Cslib.Complexity.Graph) × (ℕ × ℕ)
  let encFG := encPair encElimForestData encGraph
  let encA : A ↪ List Bool := encPair encFG (encPair encUnary encUnary)
  let encR := encPair encNat encNat
  let encP := encPair encR encA
  have hFG : ComputableInLogSpace (fun a : A => a.1) encA encFG := ComputableInLogSpace.fst _ _
  have hG := (ComputableInLogSpace.snd _ _).comp hFG
  have hL := ComputableInLogSpace.listLength.comp (logSpace_graphVertices.comp hG)
  have hm0 := ComputableInLogSpace.unaryMin
    ((ComputableInLogSpace.fst _ _).comp
      (ComputableInLogSpace.snd encFG (encPair encUnary encUnary)))
    hL
  have hi0 := ComputableInLogSpace.unaryMin
    ((ComputableInLogSpace.snd _ _).comp
      (ComputableInLogSpace.snd encFG (encPair encUnary encUnary)))
    hL
  have hL_le (a : A) : a.1.2.vertices.length ≤ (encA a).length := by
    have h1 : a.1.2.vertices.length ≤ (encList encNat a.1.2.vertices).length := by
      have : ∀ l : List ℕ, l.length ≤ (encList encNat l).length := fun l => by
        induction l with
        | nil => simp [encList]
        | cons x xs ih => rw [encList_cons, List.length_append, length_frame]; simp; omega
      exact this _
    have h2 : (encList encNat a.1.2.vertices).length ≤ (encGraph a.1.2).length := by
      change (encList encNat a.1.2.vertices).length ≤
        (encPair (encList encNat) (encList (encPair encNat encNat))
          (a.1.2.vertices, a.1.2.edges)).length
      simp only [length_encPair]; omega
    have h3 : (encGraph a.1.2).length ≤ (encA a).length := by
      have h3a : (encGraph a.1.2).length ≤ (encFG a.1).length := by
        simp only [encFG, length_encPair]; omega
      have h3b : (encFG a.1).length ≤ (encA a).length := by
        change (encFG a.1).length ≤ (encPair encFG (encPair encUnary encUnary) (a.1, a.2)).length
        simp only [length_encPair]; omega
      exact h3a.trans h3b
    exact h1.trans (h2.trans h3)
  have hlen_le_log {x n : ℕ} (h : x ≤ n) : (encNat x).length ≤ Nat.log2 n + 1 := by
    rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
    exact lt_of_le_of_lt h Nat.lt_log2_self
  let init (a : A) : ℕ × ℕ := (0, min a.2.2 a.1.2.vertices.length)
  have hinit_ls : ComputableInLogSpace init encA encR :=
    ComputableInLogSpace.pair (ComputableInLogSpace.const (encMid := encNat) 0)
      (ComputableInLogSpace.unaryToBinary hi0)
  have hinit_sp : ComputableInSpace init encA encR fun a => Nat.log2 (encA a).length := by
    obtain ⟨t, c, htm⟩ := hinit_ls
    refine ⟨t, max c 2,
      htm.mono (fun _ => le_rfl) fun a => Nat.mul_le_mul_right _ (le_max_left _ _), fun a => ?_⟩
    dsimp only [init, encR]
    rw [length_encPair]
    have h0 : (encNat 0).length = 0 := rfl
    rw [h0]
    have h2 := hlen_le_log ((Nat.min_le_right a.2.2 _).trans (hL_le a))
    have hm2 : 2 ≤ max c 2 := le_max_right c 2
    generalize Nat.log2 (encA a).length = L at h2 ⊢
    nlinarith
  let T (p : (ℕ × ℕ) × A) : ℕ := (encR p.1).length + Nat.log2 (encA p.2).length
  have hlog_add_le (a b : ℕ) : Nat.log2 (a + b) ≤ max (Nat.log2 a) (Nat.log2 b) + 1 := by
    by_cases h0 : a + b = 0
    · simp [h0]
    · refine Nat.le_of_lt_succ ((Nat.log2_lt h0).2 ?_)
      have ha : a < 2 ^ (max (Nat.log2 a) (Nat.log2 b) + 1) :=
        lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by omega) (by omega))
      have hb : b < 2 ^ (max (Nat.log2 a) (Nat.log2 b) + 1) :=
        lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by omega) (by omega))
      have : 2 ^ (max (Nat.log2 a) (Nat.log2 b) + 1 + 1) =
          2 ^ (max (Nat.log2 a) (Nat.log2 b) + 1) + 2 ^ (max (Nat.log2 a) (Nat.log2 b) + 1) := by
        rw [Nat.pow_succ]; omega
      omega
  have hlogP_le (p : (ℕ × ℕ) × A) : Nat.log2 (encP p).length + 1 ≤ 3 * (T p + 1) := by
    have h1 : (encP p).length = 2 * (encR p.1).length + 1 + (encA p.2).length := by
      simp [encP]
    rw [h1]
    have h2 := hlog_add_le (2 * (encR p.1).length + 1) (encA p.2).length
    have h3 : Nat.log2 (2 * (encR p.1).length + 1) ≤ 2 * (encR p.1).length + 1 :=
      Nat.log2_le_self _
    dsimp only [T]; omega
  let step (p : (ℕ × ℕ) × A) : Option (ℕ × ℕ) :=
    if p.1.1 < min p.2.2.1 p.2.1.2.vertices.length then
      some (p.1.1 + 1, parentIdxOf p.2.1.1 p.2.1.2 p.1.2)
    else none
  have hstep : ComputableInSpace step encP (encOption encR) T := by
    have hr1 : ComputableInSpace (fun p : (ℕ × ℕ) × A => p.1.1) encP encNat T := by
      obtain ⟨t, c, htm⟩ := (ComputableInLogSpace.fst encNat encNat).comp
        (ComputableInLogSpace.fst encR encA)
      refine ⟨t, 3 * c + 1, htm.mono (fun _ => le_rfl) fun p => ?_, fun p => ?_⟩
      · have := hlogP_le p; nlinarith
      · have : (encNat p.1.1).length ≤ (encR p.1).length := by simp [encR]; omega
        dsimp only [T]; nlinarith
    have hlim : ComputableInSpace
        (fun p : (ℕ × ℕ) × A => min p.2.2.1 p.2.1.2.vertices.length) encP encNat T := by
      obtain ⟨t, c, htm⟩ := (ComputableInLogSpace.unaryToBinary hm0).comp
        (ComputableInLogSpace.snd encR encA)
      refine ⟨t, 3 * c + 1, htm.mono (fun _ => le_rfl) fun p => ?_, fun p => ?_⟩
      · have := hlogP_le p; nlinarith
      · have h1 := hlen_le_log ((Nat.min_le_right p.2.2.1 _).trans (hL_le p.2))
        dsimp only [T]; nlinarith
    have hpar : ComputableInSpace
        (fun p : (ℕ × ℕ) × A => parentIdxOf p.2.1.1 p.2.1.2 p.1.2) encP encNat T := by
      have hmin_u : ComputableInLogSpace
          (fun p : (ℕ × ℕ) × A => min p.1.2 p.2.1.2.vertices.length) encP encUnary :=
        logSpace_minDepthLen
          ((ComputableInLogSpace.snd encNat encNat).comp (ComputableInLogSpace.fst encR encA))
          (hL.comp (ComputableInLogSpace.snd encR encA))
      have hpar_ls : ComputableInLogSpace
          (fun p : (ℕ × ℕ) × A =>
            parentIdxOf p.2.1.1 p.2.1.2 (min p.1.2 p.2.1.2.vertices.length)) encP encNat :=
        ComputableInLogSpace.unaryToBinary
          (logSpace_parentIdxOf.comp
            (ComputableInLogSpace.pair (hFG.comp (ComputableInLogSpace.snd encR encA)) hmin_u))
      have heq_par : ∀ p : (ℕ × ℕ) × A,
          parentIdxOf p.2.1.1 p.2.1.2 (min p.1.2 p.2.1.2.vertices.length) =
            parentIdxOf p.2.1.1 p.2.1.2 p.1.2 := fun p => by
        by_cases h : p.1.2 ≤ p.2.1.2.vertices.length
        · rw [Nat.min_eq_left h]
        · rw [Nat.min_eq_right (Nat.le_of_not_le h)]
          unfold parentIdxOf
          rw [List.getElem?_eq_none le_rfl, List.getElem?_eq_none (by omega)]
      obtain ⟨t, c, htm⟩ := hpar_ls.congr_fun fun p => (heq_par p).symm
      refine ⟨t, 3 * c + 1, htm.mono (fun _ => le_rfl) fun p => ?_, fun p => ?_⟩
      · have := hlogP_le p; nlinarith
      · have h1 := hlen_le_log ((parentIdxOf_le p.2.1.1 p.2.1.2 p.1.2).trans (hL_le p.2))
        dsimp only [T]; nlinarith
    have hlt := ComputableInSpace.budget_natLt hr1 hlim
    have hnext := ComputableInSpace.budget_optionSome
      (ComputableInSpace.budget_prod (ComputableInSpace.budget_natSucc hr1) hpar)
    exact (ComputableInSpace.budget_ite hlt hnext (ComputableInSpace.budget_const none)).of_enc_eq
      fun p => by
        by_cases h : p.1.1 < min p.2.2.1 p.2.1.2.vertices.length
        · simp only [step, h, decide_true, ↓reduceIte, encR]
        · simp only [step, h, decide_false, Bool.false_eq_true, ↓reduceIte, encR]
  let Inv (a : A) (m : ℕ) (r : ℕ × ℕ) : Prop :=
    r.1 ≤ min a.2.1 a.1.2.vertices.length ∧
    m = min a.2.1 a.1.2.vertices.length - r.1 ∧
    r.2 = (parentIdxOf a.1.1 a.1.2)^[r.1] (min a.2.2 a.1.2.vertices.length) ∧
    r.2 ≤ a.1.2.vertices.length
  let B (a : A) : ℕ := 4 * Nat.log2 (encA a).length + 4
  have hloop := ComputableInSpace.loopWith_of_invariant
    (f := fun a : A =>
      (min a.2.1 a.1.2.vertices.length, (parentIdxOf a.1.1 a.1.2)^[min a.2.1 a.1.2.vertices.length]
          (min a.2.2 a.1.2.vertices.length)))
    Inv hinit_sp hstep
    (fun a => ⟨min a.2.1 a.1.2.vertices.length, by
      dsimp only [Inv, init]
      exact ⟨Nat.zero_le _, by omega, rfl, Nat.min_le_right _ _⟩⟩)
    (fun a m r r' ⟨h1, h2, h3, _⟩ hst => by
      dsimp only [step] at hst
      split_ifs at hst with hlt
      injection hst with hr'
      subst hr'
      refine ⟨min a.2.1 a.1.2.vertices.length - (r.1 + 1), by omega, by omega, rfl, ?_,
        parentIdxOf_le _ _ _⟩
      dsimp only
      rw [Function.iterate_succ_apply', h3])
    (fun a m r ⟨h1, _, h3, _⟩ hst => by
      dsimp only [step] at hst
      split_ifs at hst with hlt
      have hreq : r.1 = min a.2.1 a.1.2.vertices.length := by omega
      ext <;> simp [hreq, h3])
    (B := B)
    (fun a m r ⟨h1, _, _, h4⟩ => by
      dsimp only [T, B, encR]
      simp only [length_encPair]
      have hl1 := hlen_le_log ((h1.trans (Nat.min_le_right _ _)).trans (hL_le a))
      have hl2 := hlen_le_log (h4.trans (hL_le a))
      omega)
  have hres_nat : ComputableInLogSpace
      (fun a : A =>
        (parentIdxOf a.1.1 a.1.2)^[min a.2.1 a.1.2.vertices.length]
          (min a.2.2 a.1.2.vertices.length))
      encA encNat := by
    obtain ⟨t, c, htm, _⟩ := ComputableInSpace.snd' hloop
    exact ⟨t, 6 * c, htm.mono (fun _ => le_rfl) fun a => by dsimp only [B]; nlinarith⟩
  refine (logSpace_minDepthLen hres_nat hL).congr_fun fun a => ?_
  have hle : (parentIdxOf a.1.1 a.1.2)^[min a.2.1 a.1.2.vertices.length]
      (min a.2.2 a.1.2.vertices.length) ≤ a.1.2.vertices.length := by
    cases h : min a.2.1 a.1.2.vertices.length with
    | zero => exact Nat.min_le_right _ _
    | succ k => rw [Function.iterate_succ_apply']; exact parentIdxOf_le _ _ _
  exact (Nat.min_eq_left hle).symm

theorem logSpace_isAncInSteps :
    ComputableInLogSpace
      (fun p : ((ElimForestData × Cslib.Complexity.Graph) × ℕ) × (ℕ × ℕ) =>
        isAncInSteps p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encElimForestData encGraph) encUnary) (encPair encUnary encUnary))
      encBool := by
  let encFG := encPair encElimForestData encGraph
  let encFGS := encPair encFG encUnary
  let enc0 := encPair encFGS (encPair encUnary encUnary)
  have hFG : ComputableInLogSpace
      (fun p : ((ElimForestData × Cslib.Complexity.Graph) × ℕ) × (ℕ × ℕ) => p.1.1) enc0 encFG :=
    (ComputableInLogSpace.fst _ _).comp (ComputableInLogSpace.fst _ _)
  have hG := (ComputableInLogSpace.snd _ _).comp hFG
  have hS : ComputableInLogSpace
      (fun p : ((ElimForestData × Cslib.Complexity.Graph) × ℕ) × (ℕ × ℕ) => p.1.2) enc0 encUnary :=
    (ComputableInLogSpace.snd _ _).comp (ComputableInLogSpace.fst _ _)
  have hu : ComputableInLogSpace
      (fun p : ((ElimForestData × Cslib.Complexity.Graph) × ℕ) × (ℕ × ℕ) => p.2.1) enc0 encUnary :=
    (ComputableInLogSpace.fst _ _).comp (ComputableInLogSpace.snd _ _)
  have hv : ComputableInLogSpace
      (fun p : ((ElimForestData × Cslib.Complexity.Graph) × ℕ) × (ℕ × ℕ) => p.2.2) enc0 encUnary :=
    (ComputableInLogSpace.snd _ _).comp (ComputableInLogSpace.snd _ _)
  have hS1 := ComputableInLogSpace.unaryAdd hS (ComputableInLogSpace.const (encMid := encUnary) 1)
  have hm := ComputableInLogSpace.fst encUnary enc0
  have ha := ComputableInLogSpace.snd encUnary enc0
  have hV := logSpace_graphVertices.comp (hG.comp ha)
  have hL := ComputableInLogSpace.listLength.comp hV
  have hcur := logSpace_iterParentIdx.comp
    (ComputableInLogSpace.pair (hFG.comp ha) (ComputableInLogSpace.pair hm (hv.comp ha)))
  have hlt := ComputableInLogSpace.unaryLt hcur hL
  have hvcur := (ComputableInLogSpace.optionGetD 0).comp
    ((ComputableInLogSpace.getElem? encNat).comp (ComputableInLogSpace.pair hV hcur))
  have hvu := (ComputableInLogSpace.optionGetD 0).comp
    ((ComputableInLogSpace.getElem? encNat).comp (ComputableInLogSpace.pair hV (hu.comp ha)))
  exact (ComputableInLogSpace.anyRangeUnary hS1
    (logSpace_boolAnd hlt (ComputableInLogSpace.equal hvcur hvu))).congr_fun fun _ => rfl

theorem logSpace_checkValidForest :
    ComputableInLogSpace
      (fun p : ElimForestData × Cslib.Complexity.Graph => checkValidForest p.1 p.2)
      (encPair encElimForestData encGraph) encBool := by
  let encFG := encPair encElimForestData encGraph
  have hF : ComputableInLogSpace (fun p : ElimForestData × Cslib.Complexity.Graph => p.1)
      encFG encElimForestData := ComputableInLogSpace.fst _ _
  have hG : ComputableInLogSpace (fun p : ElimForestData × Cslib.Complexity.Graph => p.2)
      encFG encGraph := ComputableInLogSpace.snd _ _
  have hV := logSpace_graphVertices.comp hG
  have hL := ComputableInLogSpace.listLength.comp hV
  have hSteps := logSpace_minDepthLen (logSpace_elimDepth.comp hF) hL
  have hClosed := ComputableInLogSpace.listAll hV (by
    have ha := ComputableInLogSpace.fst encFG encNat
    have hv := ComputableInLogSpace.snd encFG encNat
    exact ComputableInLogSpace.listMem (hV.comp ha)
      (logSpace_parentOf.comp (ComputableInLogSpace.pair (hF.comp ha) hv)))
  have hReachInner : ComputableInLogSpace
      (fun a : ℕ × (ElimForestData × Cslib.Complexity.Graph) =>
        (List.range (min a.2.1.depth a.2.2.vertices.length)).any fun m =>
          let c := (parentIdxOf a.2.1 a.2.2)^[min m a.2.2.vertices.length]
            (min a.1 a.2.2.vertices.length)
          decide (c < a.2.2.vertices.length) &&
            decide (a.2.1.parentOf ((a.2.2.vertices[c]?).getD 0) =
              (a.2.2.vertices[c]?).getD 0))
      (encPair encUnary encFG) encBool := by
    let enc1 := encPair encUnary encFG
    have hidx := ComputableInLogSpace.fst encUnary encFG
    have hp := ComputableInLogSpace.snd encUnary encFG
    have hm := ComputableInLogSpace.fst encUnary enc1
    have ha := ComputableInLogSpace.snd encUnary enc1
    have hp2 := hp.comp ha
    have hV2 := hV.comp hp2
    have hL2 := hL.comp hp2
    have hc := logSpace_iterParentIdx.comp
      (ComputableInLogSpace.pair hp2 (ComputableInLogSpace.pair hm (hidx.comp ha)))
    have hlt := ComputableInLogSpace.unaryLt hc hL2
    have hvc := (ComputableInLogSpace.optionGetD 0).comp
      ((ComputableInLogSpace.getElem? encNat).comp (ComputableInLogSpace.pair hV2 hc))
    have hpc := logSpace_parentOf.comp (ComputableInLogSpace.pair (hF.comp hp2) hvc)
    exact (ComputableInLogSpace.anyRangeUnary (hSteps.comp hp)
      (logSpace_boolAnd hlt (ComputableInLogSpace.equal hpc hvc))).congr_fun fun _ => rfl
  have hReach := ComputableInLogSpace.allRangeUnary hL hReachInner
  have hEdgeInner : ComputableInLogSpace
      (fun a : ℕ × (ElimForestData × Cslib.Complexity.Graph) =>
        (List.range a.2.2.vertices.length).all fun j =>
          !isAdjB a.2.2 ((a.2.2.vertices[a.1]?).getD 0) ((a.2.2.vertices[j]?).getD 0) ||
            isAncInSteps a.2.1 a.2.2 (min a.2.1.depth a.2.2.vertices.length) a.1 j ||
            isAncInSteps a.2.1 a.2.2 (min a.2.1.depth a.2.2.vertices.length) j a.1)
      (encPair encUnary encFG) encBool := by
    let enc1 := encPair encUnary encFG
    have hi := ComputableInLogSpace.fst encUnary encFG
    have hp := ComputableInLogSpace.snd encUnary encFG
    have hj := ComputableInLogSpace.fst encUnary enc1
    have ha := ComputableInLogSpace.snd encUnary enc1
    have hp2 := hp.comp ha
    have hi2 := hi.comp ha
    have hV2 := hV.comp hp2
    have hvi := (ComputableInLogSpace.optionGetD 0).comp
      ((ComputableInLogSpace.getElem? encNat).comp (ComputableInLogSpace.pair hV2 hi2))
    have hvj := (ComputableInLogSpace.optionGetD 0).comp
      ((ComputableInLogSpace.getElem? encNat).comp (ComputableInLogSpace.pair hV2 hj))
    have hnotAdj := logSpace_boolNot
      (computableInLogSpace_isAdjB.comp
        (ComputableInLogSpace.pair (ComputableInLogSpace.pair (hG.comp hp2) hvi) hvj))
    have hFGS := ComputableInLogSpace.pair hp2 (hSteps.comp hp2)
    have hanc1 := logSpace_isAncInSteps.comp
      (ComputableInLogSpace.pair hFGS (ComputableInLogSpace.pair hi2 hj))
    have hanc2 := logSpace_isAncInSteps.comp
      (ComputableInLogSpace.pair hFGS (ComputableInLogSpace.pair hj hi2))
    exact (ComputableInLogSpace.allRangeUnary (hL.comp hp)
      (logSpace_boolOr (logSpace_boolOr hnotAdj hanc1) hanc2)).congr_fun fun _ => rfl
  have hEdge := ComputableInLogSpace.allRangeUnary hL hEdgeInner
  exact (logSpace_boolAnd (logSpace_boolAnd hClosed hReach) hEdge).congr_fun fun _ => rfl

theorem logSpace_natSucc :
    ComputableInLogSpace (fun n : ℕ => n + 1) encNat encNat := by
  -- Count the leading `true` bits `k` of `encNat n` (in unary, `≤ |encNat n|`),
  -- emit `k` copies of `false`, then `true`, then `bitsDrop (k + 1) (encNat n)`.
  have hbits : ComputableInLogSpace (fun n : ℕ => encNat n) encNat encBits :=
    ComputableInLogSpace.id.congr fun _ => rfl
  have hlen : ComputableInLogSpace (fun n : ℕ => (encNat n).length) encNat encUnary :=
    ComputableInLogSpace.bitsLength.comp hbits
  have hheadDrop : ∀ (w : List Bool) (j : ℕ), (w.drop j).headD false = (w[j]?).getD false := by
    intro w j
    induction w generalizing j with
    | nil => simp
    | cons b bs ih =>
      cases j with
      | zero => simp
      | succ j' => exact ih j'
  -- `k = count of positions i < |bits| such that all j ≤ i have bit j = true`
  have hallTrue : ComputableInLogSpace
      (fun p : ℕ × ℕ => (List.range (p.1 + 1)).all fun j => ((encNat p.2)[j]?).getD false)
      (encPair encUnary encNat) encBool := by
    let enc1 := encPair encUnary encNat
    have hi := ComputableInLogSpace.fst encUnary encNat
    have hn := ComputableInLogSpace.snd encUnary encNat
    have hi1 := ComputableInLogSpace.unaryAdd hi (ComputableInLogSpace.const (encMid := encUnary) 1)
    have hallDrop : ComputableInLogSpace
        (fun p : ℕ × ℕ => (List.range (p.1 + 1)).all fun j => ((encNat p.2).drop j).headD false)
        (encPair encUnary encNat) encBool := by
      have hj := ComputableInLogSpace.fst encUnary enc1
      have ha := ComputableInLogSpace.snd encUnary enc1
      have hbody := (ComputableInLogSpace.bitsHeadD false).comp
        (ComputableInLogSpace.bitsDrop.comp
          (ComputableInLogSpace.pair (hbits.comp (hn.comp ha)) hj))
      exact (ComputableInLogSpace.allRangeUnary hi1 hbody).congr_fun fun _ => rfl
    refine hallDrop.congr_fun fun ⟨i, n⟩ => ?_
    simp only [hheadDrop]
  have hk : ComputableInLogSpace
      (fun n : ℕ => ((List.range (encNat n).length).filter fun i =>
        (List.range (i + 1)).all fun j => ((encNat n)[j]?).getD false).length)
      encNat encUnary :=
    ComputableInLogSpace.listLength.comp
      (ComputableInLogSpace.listFilter (ComputableInLogSpace.range.comp hlen)
        (hallTrue.comp (ComputableInLogSpace.pair
          (ComputableInLogSpace.snd encNat encUnary) (ComputableInLogSpace.fst encNat encUnary))))
  have hzeros := ComputableInLogSpace.bitsReplicate hk
    (ComputableInLogSpace.const (encMid := encBool) false)
  have hrest := ComputableInLogSpace.bitsDrop.comp
    (ComputableInLogSpace.pair hbits
      (ComputableInLogSpace.unaryAdd hk (ComputableInLogSpace.const (encMid := encUnary) 1)))
  have hout := ComputableInLogSpace.bitsAppend hzeros
    (ComputableInLogSpace.bitsAppend (ComputableInLogSpace.const (encMid := encBits) [true]) hrest)
  refine hout.congr fun n => ?_
  simp only [encBits_apply, Function.comp_apply, List.singleton_append]
  have haux : ∀ m : ℕ, let k := ((List.range m.bits.length).filter fun i =>
        (List.range (i + 1)).all fun j => (m.bits[j]?).getD false).length
      (m + 1).bits = List.replicate k false ++ (true :: m.bits.drop (k + 1)) := by
    intro m
    induction m using Nat.binaryRec with
    | zero => decide
    | bit b m ih =>
      by_cases hbm : b = false ∧ m = 0
      · rcases hbm with ⟨rfl, rfl⟩; decide
      · have hne : m = 0 → b = true := by cases b <;> simp_all
        have hbits_eq : (Nat.bit b m).bits = b :: m.bits := Nat.bits_append_bit m b hne
        cases b with
        | false =>
          have h1 : Nat.bit false m + 1 = Nat.bit true m := by simp [Nat.bit]
          rw [h1, Nat.bits_append_bit m true fun _ => rfl, hbits_eq]
          have hfilt : ((List.range (false :: m.bits).length).filter fun i =>
              (List.range (i + 1)).all fun j => ((false :: m.bits)[j]?).getD false) = [] := by
            rw [List.filter_eq_nil_iff]
            intro i _
            simp only [List.all_eq_true, List.mem_range, not_forall]
            exact ⟨0, Nat.succ_pos i, by simp⟩
          dsimp only
          rw [hfilt]; simp
        | true =>
          have h1 : Nat.bit true m + 1 = Nat.bit false (m + 1) := by simp [Nat.bit]; omega
          rw [h1, Nat.bits_append_bit (m + 1) false fun h => absurd h (Nat.succ_ne_zero m),
            hbits_eq]
          have hlen_f : ((List.range (true :: m.bits).length).filter fun i =>
              (List.range (i + 1)).all fun j => ((true :: m.bits)[j]?).getD false).length =
              ((List.range m.bits.length).filter fun i =>
                (List.range (i + 1)).all fun j => (m.bits[j]?).getD false).length + 1 := by
            rw [List.length_cons, List.range_succ_eq_map, List.filter_cons]
            simp only [Nat.zero_add, List.range_one, List.all_cons, List.all_nil, Bool.and_true,
              List.getElem?_cons_zero, Option.getD_some, ↓reduceIte, List.length_cons,
              List.filter_map, List.length_map]
            congr 1; congr 1
            refine List.filter_congr fun i _ => ?_
            apply Bool.eq_iff_iff.2
            simp only [Function.comp_apply, List.all_eq_true, List.mem_range]
            constructor
            · intro h j hj
              simpa using h (j + 1) (by omega)
            · intro h j hj
              cases j with
              | zero => simp
              | succ j' => simpa using h j' (by omega)
          dsimp only
          rw [hlen_f, List.replicate_succ, List.cons_append, List.drop_succ_cons]
          exact congrArg (false :: ·) ih
  simpa [encNat_apply] using haux n

theorem computableInLogSpace_binCSPTDToListColoringTD :
    ComputableInLogSpace binCSPTDToListColoringTD encBinCSPTD encListColoringTD := by
  have hCsp : ComputableInLogSpace BinCSPTDInstance.csp encBinCSPTD encBinCSP :=
    (ComputableInLogSpace.fst _ _).comp
      (ComputableInLogSpace.of_eq (f := fun I : BinCSPTDInstance => (I.csp, I.forest)) fun _ => rfl)
  have hFor : ComputableInLogSpace BinCSPTDInstance.forest encBinCSPTD encElimForestData :=
    (ComputableInLogSpace.snd _ _).comp
      (ComputableInLogSpace.of_eq (f := fun I : BinCSPTDInstance => (I.csp, I.forest)) fun _ => rfl)
  have hG := logSpace_binCSPGraph.comp hCsp
  have hV := logSpace_graphVertices.comp hG
  have hL := ComputableInLogSpace.listLength.comp hV
  have hFG := ComputableInLogSpace.pair hFor hG
  have hSteps := logSpace_minDepthLen (logSpace_elimDepth.comp hFor) hL
  have hValid := logSpace_checkValidForest.comp hFG
  have hOrigParents := ComputableInLogSpace.listMap hV (by
    have hI := ComputableInLogSpace.fst encBinCSPTD encNat
    have hu := ComputableInLogSpace.snd encBinCSPTD encNat
    have hp := logSpace_parentOf.comp (ComputableInLogSpace.pair (hFor.comp hI) hu)
    exact ComputableInLogSpace.pair (computableInLogSpace_twoMul.comp hu)
      (computableInLogSpace_twoMul.comp hp))
  let encPairPair := encPair (encPair encNat encNat) (encPair encNat encNat)
  have hGadParents := ComputableInLogSpace.listMap
    (computableInLogSpace_forbiddenPairs.comp hCsp) (by
      have hI := ComputableInLogSpace.fst encBinCSPTD encPairPair
      have hpq := ComputableInLogSpace.snd encBinCSPTD encPairPair
      have hp1 := (ComputableInLogSpace.fst encNat encNat).comp
        ((ComputableInLogSpace.fst _ _).comp hpq)
      have hq1 := (ComputableInLogSpace.fst encNat encNat).comp
        ((ComputableInLogSpace.snd _ _).comp hpq)
      have hi := logSpace_findVertexIdx.comp (ComputableInLogSpace.pair (hG.comp hI) hp1)
      have hj := logSpace_findVertexIdx.comp (ComputableInLogSpace.pair (hG.comp hI) hq1)
      have hanc := logSpace_isAncInSteps.comp
        (ComputableInLogSpace.pair
          (ComputableInLogSpace.pair (hFG.comp hI) (hSteps.comp hI))
          (ComputableInLogSpace.pair hi hj))
      have hpar := ComputableInLogSpace.ite hanc
        (computableInLogSpace_twoMul.comp hq1) (computableInLogSpace_twoMul.comp hp1)
      exact ComputableInLogSpace.pair (computableInLogSpace_gadgetVertex.comp hpq) hpar)
  have hNewForest : ComputableInLogSpace
      (fun I : BinCSPTDInstance =>
        (⟨I.csp.graph.vertices.map (fun u => (2 * u, 2 * I.forest.parentOf u)) ++
          (forbiddenPairs I.csp).map (fun pq =>
            let i := ((List.range I.csp.graph.vertices.length).filter fun k =>
              decide ((I.csp.graph.vertices[k]?).getD 0 = pq.1.1)).headD I.csp.graph.vertices.length
            let j := ((List.range I.csp.graph.vertices.length).filter fun k =>
              decide ((I.csp.graph.vertices[k]?).getD 0 = pq.2.1)).headD I.csp.graph.vertices.length
            (gadgetVertex pq.1 pq.2,
              if isAncInSteps I.forest I.csp.graph (min I.forest.depth I.csp.graph.vertices.length)
                i j
              then 2 * pq.2.1 else 2 * pq.1.1)), I.forest.depth + 1⟩ : ElimForestData))
      encBinCSPTD encElimForestData :=
    (ComputableInLogSpace.pair (ComputableInLogSpace.listAppend hOrigParents hGadParents)
      (logSpace_natSucc.comp (logSpace_elimDepth.comp hFor))).congr fun _ => rfl
  have hMain : ComputableInLogSpace
      (fun I : BinCSPTDInstance =>
        (⟨binCSPToListColoring I.csp,
          ⟨I.csp.graph.vertices.map (fun u => (2 * u, 2 * I.forest.parentOf u)) ++
            (forbiddenPairs I.csp).map (fun pq =>
              let i := ((List.range I.csp.graph.vertices.length).filter fun k =>
                decide ((I.csp.graph.vertices[k]?).getD 0 = pq.1.1)).headD
                I.csp.graph.vertices.length
              let j := ((List.range I.csp.graph.vertices.length).filter fun k =>
                decide ((I.csp.graph.vertices[k]?).getD 0 = pq.2.1)).headD
                I.csp.graph.vertices.length
              (gadgetVertex pq.1 pq.2, if isAncInSteps I.forest I.csp.graph
                  (min I.forest.depth I.csp.graph.vertices.length) i j
                then 2 * pq.2.1 else 2 * pq.1.1)), I.forest.depth + 1⟩⟩ : ListColoringTDInstance))
      encBinCSPTD encListColoringTD :=
    (ComputableInLogSpace.pair (computableInLogSpace_binCSPToListColoring.comp hCsp)
      hNewForest).congr fun _ => rfl
  exact (ComputableInLogSpace.ite (logSpace_boolNot hValid)
    (ComputableInLogSpace.const (encMid := encListColoringTD) invalidLCTD) hMain).congr_fun
    fun _ => rfl

theorem binCSPTD_plReducible_listColoringTD :
    XSLPHard encListColoringTD ListColoringTDInstance.param ListColoringTD :=
  ⟨binCSPTDToListColoringTD, fun k => k + 1, ComputableNat.id.add (ComputableNat.const 1),
    ComputableInLogSpace.computableInPL computableInLogSpace_binCSPTDToListColoringTD,
    binCSPTDToListColoringTD_param_le, fun I => (binCSPTDToListColoringTD_mem_iff I).symm⟩

/-- **Corollary (Appendix C.1, line 1421)**: `ListColoringTD` parameterized by elimination forest
depth is `XSLP`-complete. -/
theorem cor_listcol_td_xslp_complete :
    XSLPComplete encListColoringTD ListColoringTDInstance.param ListColoringTD :=
  ⟨listColoringTD_mem_XSLP, binCSPTD_plReducible_listColoringTD⟩

end

end Papers.arxiv_2208_12543
