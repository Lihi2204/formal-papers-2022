module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Shakiba, "Online Correlation Clustering
   for Dynamic Complete Signed Graphs", arXiv:2211.07000, https://arxiv.org/abs/2211.07000.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.WordRAM.DFS.CSR
public import CslibFrontier.Computability.WordRAM.Realization.Basic
public import CslibFrontier.DataStructure.Memory.Spec
public import Papers.arxiv_2211_07000.CSRSubroutines
public import Papers.arxiv_2211_07000.Defs

import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import Mathlib.Tactic.Linarith
import Papers.arxiv_2211_07000.EdgeFlipAnalysis

/-!
# Local Subgraph Layout and RAM Subroutines for Dynamic Lightness Maintenance

This module defines the local induced subgraph $H^+[S]$, the word-RAM memory layout
`LocalFlipLayout`, and the explicit `Cslib.DataStructure.Memory.Prog` subroutines
(`verifyEdgeProg`, `scanIncidentEndpointProg`, `updateLightnessAfterFlipProg`) used to prove
Theorem `thm:flip:edge:time:complexity:updating:g:plus` (`main.tex:346-349`) of Ali Shakiba,
"Online Correlation Clustering for Dynamic Complete Signed Graphs" (`arXiv:2211.07000`).

## Main definitions

- `inducedLocalGraph`: the local induced subgraph $H^+[S]$ along `emb : Fin sSize ↪ V`.
- `LocalFlipLayout`, `LocalFlipLayout.Disjoint`: CSR + vertex/incident-agreement array layout
  for $H^+[S]$.
- `verifyEdgeProg`: Algorithm 4 (`alg:verify:edge:sign:flip`, `main.tex:407-418`).
- `scanIncidentEndpointProg`, `updateLightnessAfterFlipProg`: repaired RAM implementation of
  Algorithms 3 and 6 (`main.tex:354-400`, `main.tex:626-662`).

## Main results

- `local_common_neighbors_eq`: for $x \in \{u, v\}$ and $w \in S$, common neighbors in
  $H^+[S]$ equal global common neighbors in $H^+$.
- `verifyEdgeProg_spec`, `scanIncidentEndpointProg_spec`: correctness and memory-cost
  specifications for the incident-edge update subroutines.

## References

- Ali Shakiba, "Online Correlation Clustering for Dynamic Complete Signed Graphs",
  `arXiv:2211.07000` (2022), Section 3.1.3 (`thm:flip:edge:time:complexity:updating:g:plus`,
  Algorithms 3, 4, and 6).
-/

public section

namespace Papers.arxiv_2211_07000

open Cslib.DataStructure
open Cslib.WordRAM.Realization
open Cslib.Algorithms.WordRAM.DFS

section LocalLocalityAndRelationUpdates

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Local induced subgraph $H^+[S]$ on `Fin sSize` along an embedding `emb : Fin sSize ↪ V`. -/
@[expose]
public def inducedLocalGraph {sSize : ℕ} (H : SimpleGraph V) (emb : Fin sSize ↪ V) :
    SimpleGraph (Fin sSize) :=
  H.comap emb

public instance instDecidableRelInducedLocalGraph {sSize : ℕ} (H : SimpleGraph V)
    [DecidableRel H.Adj] (emb : Fin sSize ↪ V) :
    DecidableRel (inducedLocalGraph H emb).Adj := fun i j =>
  inferInstanceAs (Decidable (H.Adj (emb i) (emb j)))

/-- For any endpoint `x ∈ {uIdx, vIdx}` and any vertex `w ∈ S`, every global common neighbor
of `emb x` and `emb w` in `H = flipEdge G u v` lies inside `S`, so the common-neighbor count
in $H^+[S]$ equals the global common-neighbor count in $H^+$. -/
public theorem local_common_neighbors_eq {sSize : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (emb : Fin sSize ↪ V)
    (hemb : ∀ z : V, z ∈ affectedSet G u v ↔ ∃ i : Fin sSize, emb i = z)
    {uIdx vIdx x w : Fin sSize} (hu : emb uIdx = u) (hv : emb vIdx = v)
    (hx : x = uIdx ∨ x = vIdx) :
    let H := flipEdge G u v
    let localH := inducedLocalGraph H emb
    (localH.neighborFinset x ∩ localH.neighborFinset w).card =
      (H.neighborFinset (emb x) ∩ H.neighborFinset (emb w)).card := by
  intro H localH
  refine Finset.card_bij (fun k _ => emb k) ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hk ⊢
    exact hk
  · intro k₁ _ k₂ _ heq
    exact emb.injective heq
  · intro z hz
    have hx_eq : emb x = u ∨ emb x = v := by
      rcases hx with rfl | rfl
      · exact Or.inl hu
      · exact Or.inr hv
    have hz_S : z ∈ affectedSet G u v := by
      rw [← affectedSet_flipEdge G u v]
      exact inter_neighborFinset_subset_affectedSet H hx_eq hz
    obtain ⟨k, rfl⟩ := (hemb z).mp hz_S
    refine ⟨k, ?_, rfl⟩
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hz ⊢
    exact hz

/-- Number of vertices `y` related to `x` under a relation `R`. -/
public noncomputable def relCount (R : V → V → Prop) (x : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun y => R x y)).card

/-- Update a single unordered pair `s(a, b)` in a relation `R` to `val`. -/
public def relSetPair (R : V → V → Prop) (a b : V) (val : Prop) : V → V → Prop :=
  fun x y => if s(x, y) = s(a, b) then val else R x y

omit [Fintype V] in
public theorem relSetPair_iff (R : V → V → Prop) (a b : V) (val : Prop) (x y : V) :
    relSetPair R a b val x y ↔ if s(x, y) = s(a, b) then val else R x y := by
  rfl

omit [Fintype V] in
public theorem relSetPair_symm {R : V → V → Prop} (hsym : ∀ x y, R x y ↔ R y x)
    (a b : V) (val : Prop) (x y : V) :
    relSetPair R a b val x y ↔ relSetPair R a b val y x := by
  unfold relSetPair
  rw [Sym2.eq_swap (a := y) (b := x)]
  split_ifs
  · exact Iff.rfl
  · exact hsym x y

omit [Fintype V] in
public theorem relSetPair_irrefl {R : V → V → Prop} (hirr : ∀ x, ¬ R x x)
    {a b : V} (hab : a ≠ b) (val : Prop) (x : V) :
    ¬ relSetPair R a b val x x := by
  unfold relSetPair
  have hne : s(x, x) ≠ s(a, b) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hab rfl
  rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
  exact hirr x

public theorem relCount_isEpsAgreement (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (x : V) :
    relCount (IsEpsAgreement G ε) x = agreeCount G ε x := by
  classical
  rw [relCount, agreeCount_eq_card]
  congr 1
  ext y
  simp [mem_agreeFinset]

public theorem relCount_relSetPair_add {R : V → V → Prop} (hsym : ∀ x y, R x y ↔ R y x)
    {a b : V} (hab : a ≠ b) (hnot : ¬ R a b) {val : Prop} (hval : val) :
    relCount (relSetPair R a b val) a = relCount R a + 1 ∧
    relCount (relSetPair R a b val) b = relCount R b + 1 ∧
    (∀ z : V, z ≠ a → z ≠ b → relCount (relSetPair R a b val) z = relCount R z) := by
  classical
  have hA : Finset.univ.filter (fun y => relSetPair R a b val a y) =
      insert b (Finset.univ.filter (fun y => R a y)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    unfold relSetPair
    by_cases hyb : y = b
    · subst hyb
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      exact ⟨fun _ => Or.inl rfl, fun _ => hval⟩
    · have hne : s(a, y) ≠ s(a, b) := by
        intro h
        rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hyb h2
        · exact hab h1
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
      exact ⟨Or.inr, fun h => h.resolve_left hyb⟩
  have hB : Finset.univ.filter (fun y => relSetPair R a b val b y) =
      insert a (Finset.univ.filter (fun y => R b y)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    unfold relSetPair
    by_cases hya : y = a
    · subst hya
      rw [ite_eq_left_of_eq_true _ _ (eq_true Sym2.eq_swap)]
      exact ⟨fun _ => Or.inl rfl, fun _ => hval⟩
    · have hne : s(b, y) ≠ s(a, b) := by
        intro h
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hab h1.symm
        · exact hya h2
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
      exact ⟨Or.inr, fun h => h.resolve_left hya⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold relCount
    rw [hA, Finset.card_insert_of_notMem (by simp [hnot])]
  · unfold relCount
    have hnot' : ¬ R b a := fun h => hnot ((hsym b a).mp h)
    rw [hB, Finset.card_insert_of_notMem (by simp [hnot'])]
  · intro z hza hzb
    unfold relCount
    congr 1
    refine Finset.filter_congr fun y _ => ?_
    have hne : s(z, y) ≠ s(a, b) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hza h1
      · exact hzb h1
    unfold relSetPair
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]

public theorem relCount_relSetPair_remove {R : V → V → Prop} (hsym : ∀ x y, R x y ↔ R y x)
    {a b : V} (hab : a ≠ b) (hrel : R a b) {val : Prop} (hnval : ¬ val) :
    1 ≤ relCount R a ∧ 1 ≤ relCount R b ∧
    relCount (relSetPair R a b val) a = relCount R a - 1 ∧
    relCount (relSetPair R a b val) b = relCount R b - 1 ∧
    (∀ z : V, z ≠ a → z ≠ b → relCount (relSetPair R a b val) z = relCount R z) := by
  classical
  have hA : Finset.univ.filter (fun y => relSetPair R a b val a y) =
      (Finset.univ.filter (fun y => R a y)).erase b := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    unfold relSetPair
    by_cases hyb : y = b
    · subst hyb
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      exact ⟨fun h => absurd h hnval, fun h => absurd rfl h.1⟩
    · have hne : s(a, y) ≠ s(a, b) := by
        intro h
        rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hyb h2
        · exact hab h1
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
      exact ⟨fun h => ⟨hyb, h⟩, fun h => h.2⟩
  have hB : Finset.univ.filter (fun y => relSetPair R a b val b y) =
      (Finset.univ.filter (fun y => R b y)).erase a := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    unfold relSetPair
    by_cases hya : y = a
    · subst hya
      rw [ite_eq_left_of_eq_true _ _ (eq_true Sym2.eq_swap)]
      exact ⟨fun h => absurd h hnval, fun h => absurd rfl h.1⟩
    · have hne : s(b, y) ≠ s(a, b) := by
        intro h
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hab h1.symm
        · exact hya h2
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
      exact ⟨fun h => ⟨hya, h⟩, fun h => h.2⟩
  have hb_mem : b ∈ Finset.univ.filter (fun y => R a y) := by simp [hrel]
  have ha_mem : a ∈ Finset.univ.filter (fun y => R b y) := by simp [(hsym a b).mp hrel]
  refine ⟨Finset.card_pos.mpr ⟨b, hb_mem⟩, Finset.card_pos.mpr ⟨a, ha_mem⟩, ?_, ?_, ?_⟩
  · unfold relCount; rw [hA, Finset.card_erase_of_mem hb_mem]
  · unfold relCount; rw [hB, Finset.card_erase_of_mem ha_mem]
  · intro z hza hzb
    unfold relCount
    congr 1
    refine Finset.filter_congr fun y _ => ?_
    have hne : s(z, y) ≠ s(a, b) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hza h1
      · exact hzb h1
    unfold relSetPair
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]

public theorem relCount_relSetPair_same {R : V → V → Prop} (hsym : ∀ x y, R x y ↔ R y x)
    (a b : V) {val : Prop} (hiff : R a b ↔ val) (z : V) :
    relCount (relSetPair R a b val) z = relCount R z := by
  classical
  unfold relCount
  congr 1
  refine Finset.filter_congr fun y _ => ?_
  unfold relSetPair
  by_cases h : s(z, y) = s(a, b)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact hiff.symm
    · rw [h1, h2]; exact hiff.symm.trans (hsym a b)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]

end LocalLocalityAndRelationUpdates

section DynamicLightnessPrograms

/-- Memory layout for the local induced subgraph $H^+[S]$ in CSR form (`offBase`, `edgeBase`)
together with the $|S|$-element arrays storing post-flip global degrees (`degBase`),
agreement counts (`agreeCntBase`), lightness flags (`isLightBase`), and incident-edge
agreement flags for `u` and `v` (`uAgreeBase`, `vAgreeBase`). -/
@[ext]
public structure LocalFlipLayout where
  /-- Cardinality $|S|$ of $S = N_{G^+}(u) \cup N_{G^+}(v) \cup \{u, v\}$. -/
  sSize : ℕ
  /-- Base address of CSR offsets of $H^+[S]$ (length `sSize + 1`). -/
  offBase : ℕ
  /-- Base address of CSR edges of $H^+[S]$ (length `numEdges`). -/
  edgeBase : ℕ
  /-- Base address of global post-flip degrees $\deg_{H^+}(\mathrm{emb}(w))$ (length `sSize`). -/
  degBase : ℕ
  /-- Base address of vertex agreement counts (length `sSize`). -/
  agreeCntBase : ℕ
  /-- Base address of vertex $\varepsilon$-lightness flags (`0`/`1`, length `sSize`). -/
  isLightBase : ℕ
  /-- Base address of incident-agreement flags for `u` with each `w ∈ S` (length `sSize`). -/
  uAgreeBase : ℕ
  /-- Base address of incident-agreement flags for `v` with each `w ∈ S` (length `sSize`). -/
  vAgreeBase : ℕ

/-- Disjointness of all array regions in `LocalFlipLayout` below `frontier`. -/
@[expose]
public def LocalFlipLayout.Disjoint (L : LocalFlipLayout) (numEdges frontier : ℕ) : Prop :=
  L.offBase + (L.sSize + 1) ≤ L.edgeBase ∧
  L.edgeBase + numEdges ≤ L.degBase ∧
  L.degBase + L.sSize ≤ L.agreeCntBase ∧
  L.agreeCntBase + L.sSize ≤ L.isLightBase ∧
  L.isLightBase + L.sSize ≤ L.uAgreeBase ∧
  L.uAgreeBase + L.sSize ≤ L.vAgreeBase ∧
  L.vAgreeBase + L.sSize ≤ frontier

/-- Explicit RAM implementation of Algorithm 4 (`alg:verify:edge:sign:flip`, `main.tex:407-418`):
compares the stored agreement flag at `agreeFlagAddr` with the updated `< ε` agreement test
for `{x, w}` and updates `agreeFlagAddr`, `agreeCntXAddr`, and `agreeCntWAddr` accordingly. -/
public noncomputable def verifyEdgeProg
    (agreeFlagAddr agreeCntXAddr agreeCntWAddr : ℕ)
    (degX degW common : ℕ) (ε : ℝ) : Memory.Prog Unit := by
  classical
  exact Memory.read agreeFlagAddr >>= fun oldFlag =>
    let sym := degX + degW - 2 * common
    let newAgree := ((sym : ℝ) / ((max degX degW : ℕ) : ℝ) < ε)
    if oldFlag = 0 ∧ newAgree then
      Memory.write agreeFlagAddr 1 >>= fun _ =>
      Memory.read agreeCntXAddr >>= fun cx =>
      Memory.write agreeCntXAddr (cx + 1) >>= fun _ =>
      Memory.read agreeCntWAddr >>= fun cw =>
      Memory.write agreeCntWAddr (cw + 1)
    else if oldFlag = 1 ∧ ¬ newAgree then
      Memory.write agreeFlagAddr 0 >>= fun _ =>
      Memory.read agreeCntXAddr >>= fun cx =>
      Memory.write agreeCntXAddr (cx - 1) >>= fun _ =>
      Memory.read agreeCntWAddr >>= fun cw =>
      Memory.write agreeCntWAddr (cw - 1)
    else
      pure ()

/-- Scans all CSR neighbors `w` of `xIdx` in $H^+[S]$ (`w ≠ otherIdx`), computes the exact
common-neighbor count via `countCommonNeighborsProg`, and calls `verifyEdgeProg` to update
`agreeBase + w`, `agreeCntBase + xIdx`, and `agreeCntBase + w`. -/
public noncomputable def scanIncidentEndpointProg
    (L : LocalFlipLayout) (markBase xIdx otherIdx agreeBase : ℕ) (ε : ℝ) :
    Memory.Prog Unit :=
  Memory.read (L.offBase + xIdx) >>= fun startX =>
  Memory.read (L.offBase + (xIdx + 1)) >>= fun endX =>
  Memory.read (L.degBase + xIdx) >>= fun degX =>
  forRangeProg startX (endX - startX) fun idx =>
    Memory.read (L.edgeBase + idx) >>= fun w =>
    if w = otherIdx then
      pure ()
    else
      Memory.read (L.degBase + w) >>= fun degW =>
      countCommonNeighborsProg L.offBase L.edgeBase markBase xIdx w >>= fun common =>
      verifyEdgeProg (agreeBase + w) (L.agreeCntBase + xIdx) (L.agreeCntBase + w)
        degX degW common ε

/-- Complete RAM implementation of dynamic lightness maintenance after an edge sign flip
(Theorem `thm:flip:edge:time:complexity:updating:g:plus`, repaired Algorithms 3, 4, and 6):
allocates a single `mark` array of length `L.sSize`, updates `{u, v}` (on `+` to `-` or
`-` to `+`), scans incident edges of `u` and `v` in $H^+[S]$, and refreshes `isLight` for
every vertex in $S$. -/
public noncomputable def updateLightnessAfterFlipProg
    (L : LocalFlipLayout) (uIdx vIdx : ℕ) (isNegToPos : Bool) (ε : ℝ) :
    Memory.Prog Unit :=
  Memory.alloc L.sSize >>= fun markBase =>
  (if isNegToPos then
     pure ()
   else
     Memory.read (L.uAgreeBase + vIdx) >>= fun oldFlag =>
     if oldFlag = 1 then
       Memory.write (L.uAgreeBase + vIdx) 0 >>= fun _ =>
       Memory.write (L.vAgreeBase + uIdx) 0 >>= fun _ =>
       Memory.read (L.agreeCntBase + uIdx) >>= fun cu =>
       Memory.write (L.agreeCntBase + uIdx) (cu - 1) >>= fun _ =>
       Memory.read (L.agreeCntBase + vIdx) >>= fun cv =>
       Memory.write (L.agreeCntBase + vIdx) (cv - 1)
     else
       pure ()) >>= fun _ =>
  scanIncidentEndpointProg L markBase uIdx vIdx L.uAgreeBase ε >>= fun _ =>
  scanIncidentEndpointProg L markBase vIdx uIdx L.vAgreeBase ε >>= fun _ =>
  (if isNegToPos then
     Memory.read (L.degBase + uIdx) >>= fun degU =>
     Memory.read (L.degBase + vIdx) >>= fun degV =>
     countCommonNeighborsProg L.offBase L.edgeBase markBase uIdx vIdx >>= fun common =>
     let sym := degU + degV - 2 * common
     @ite (Memory.Prog Unit)
       (((sym : ℝ) / ((max degU degV : ℕ) : ℝ) < ε)) (Classical.propDecidable _)
       (Memory.write (L.uAgreeBase + vIdx) 1 >>= fun _ =>
        Memory.write (L.vAgreeBase + uIdx) 1 >>= fun _ =>
        Memory.read (L.agreeCntBase + uIdx) >>= fun cu =>
        Memory.write (L.agreeCntBase + uIdx) (cu + 1) >>= fun _ =>
        Memory.read (L.agreeCntBase + vIdx) >>= fun cv =>
        Memory.write (L.agreeCntBase + vIdx) (cv + 1))
       (pure ())
   else
     pure ()) >>= fun _ =>
  forRangeProg 0 L.sSize fun w =>
    Memory.read (L.degBase + w) >>= fun degW =>
    Memory.read (L.agreeCntBase + w) >>= fun cntW =>
    let flag := @ite ℕ ((cntW : ℝ) < ε * (degW : ℝ)) (Classical.propDecidable _) 1 0
    Memory.write (L.isLightBase + w) flag

public theorem updateLightnessAfterFlipProg_eq_bind
    (L : LocalFlipLayout) (uIdx vIdx : ℕ) (isNegToPos : Bool) (ε : ℝ) :
    updateLightnessAfterFlipProg L uIdx vIdx isNegToPos ε =
      (Memory.alloc L.sSize >>= fun markBase =>
       (if isNegToPos then
          pure ()
        else
          Memory.read (L.uAgreeBase + vIdx) >>= fun oldFlag =>
          if oldFlag = 1 then
            Memory.write (L.uAgreeBase + vIdx) 0 >>= fun _ =>
            Memory.write (L.vAgreeBase + uIdx) 0 >>= fun _ =>
            Memory.read (L.agreeCntBase + uIdx) >>= fun cu =>
            Memory.write (L.agreeCntBase + uIdx) (cu - 1) >>= fun _ =>
            Memory.read (L.agreeCntBase + vIdx) >>= fun cv =>
            Memory.write (L.agreeCntBase + vIdx) (cv - 1)
          else
            pure ()) >>= fun _ =>
       scanIncidentEndpointProg L markBase uIdx vIdx L.uAgreeBase ε >>= fun _ =>
       scanIncidentEndpointProg L markBase vIdx uIdx L.vAgreeBase ε >>= fun _ =>
       (if isNegToPos then
          Memory.read (L.degBase + uIdx) >>= fun degU =>
          Memory.read (L.degBase + vIdx) >>= fun degV =>
          countCommonNeighborsProg L.offBase L.edgeBase markBase uIdx vIdx >>= fun common =>
          let sym := degU + degV - 2 * common
          @ite (Memory.Prog Unit)
            (((sym : ℝ) / ((max degU degV : ℕ) : ℝ) < ε)) (Classical.propDecidable _)
            (Memory.write (L.uAgreeBase + vIdx) 1 >>= fun _ =>
             Memory.write (L.vAgreeBase + uIdx) 1 >>= fun _ =>
             Memory.read (L.agreeCntBase + uIdx) >>= fun cu =>
             Memory.write (L.agreeCntBase + uIdx) (cu + 1) >>= fun _ =>
             Memory.read (L.agreeCntBase + vIdx) >>= fun cv =>
             Memory.write (L.agreeCntBase + vIdx) (cv + 1))
            (pure ())
        else
          pure ()) >>= fun _ =>
       forRangeProg 0 L.sSize fun w =>
         Memory.read (L.degBase + w) >>= fun degW =>
         Memory.read (L.agreeCntBase + w) >>= fun cntW =>
         let flag := @ite ℕ ((cntW : ℝ) < ε * (degW : ℝ)) (Classical.propDecidable _) 1 0
         Memory.write (L.isLightBase + w) flag) := by
  rfl

end DynamicLightnessPrograms

section SubroutineSpecs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- State invariant connecting RAM arrays at `L` to an intermediate symmetric irreflexive
agreement relation `R : V → V → Prop` during the update pass. -/
public structure FlipStateInv (L : LocalFlipLayout) (H : SimpleGraph V) [DecidableRel H.Adj]
    (emb : Fin L.sSize ↪ V) (adj : Fin L.sSize → List (Fin L.sSize))
    (uIdx vIdx : Fin L.sSize) (markBase : ℕ) (R : V → V → Prop) (s : Memory.State) : Prop where
  symm : ∀ x y, R x y ↔ R y x
  irrefl : ∀ x, ¬ R x x
  csr : CSRAt adj L.offBase L.edgeBase s.mem
  zero_mark : ∀ w < L.sSize, s.mem (markBase + w) = 0
  deg_ok : ∀ w : Fin L.sSize, s.mem (L.degBase + w.val) = H.degree (emb w)
  cnt_ok : ∀ w : Fin L.sSize, s.mem (L.agreeCntBase + w.val) = relCount R (emb w)
  uAgree_ok : ∀ w : Fin L.sSize,
    s.mem (L.uAgreeBase + w.val) = @ite ℕ (R (emb uIdx) (emb w)) (Classical.propDecidable _) 1 0
  vAgree_ok : ∀ w : Fin L.sSize,
    s.mem (L.vAgreeBase + w.val) = @ite ℕ (R (emb vIdx) (emb w)) (Classical.propDecidable _) 1 0

omit [DecidableEq V] in
/-- Reusable frame helper: any memory `mem'` agreeing with `s.mem` outside the `agreeCnt`,
`uAgree`, and `vAgree` arrays automatically preserves `csr`, `zero_mark`, and `deg_ok`. -/
public theorem flipStateInv_frame {L : LocalFlipLayout} {H : SimpleGraph V} [DecidableRel H.Adj]
    {emb : Fin L.sSize ↪ V} {adj : Fin L.sSize → List (Fin L.sSize)}
    {uIdx vIdx : Fin L.sSize} {markBase : ℕ} {R R' : V → V → Prop} {s : Memory.State}
    {mem' : ℕ → ℕ} {fr' : ℕ}
    (hdisj : L.Disjoint (csrOffset adj L.sSize) markBase)
    (hinv : FlipStateInv L H emb adj uIdx vIdx markBase R s)
    (hsym' : ∀ x y, R' x y ↔ R' y x)
    (hirr' : ∀ x, ¬ R' x x)
    (hpres : ∀ a, a < L.agreeCntBase ∨ markBase ≤ a → mem' a = s.mem a)
    (hcnt' : ∀ w : Fin L.sSize, mem' (L.agreeCntBase + w.val) = relCount R' (emb w))
    (hu' : ∀ w : Fin L.sSize,
      mem' (L.uAgreeBase + w.val) = @ite ℕ (R' (emb uIdx) (emb w)) (Classical.propDecidable _) 1 0)
    (hv' : ∀ w : Fin L.sSize,
      mem' (L.vAgreeBase + w.val) =
        @ite ℕ (R' (emb vIdx) (emb w)) (Classical.propDecidable _) 1 0) :
    FlipStateInv L H emb adj uIdx vIdx markBase R' ⟨mem', fr'⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hdisj
  refine ⟨hsym', hirr', ?_, ?_, ?_, hcnt', hu', hv'⟩
  · refine ⟨fun i hi => ?_, fun i k hk => ?_⟩
    · dsimp only; rw [hpres _ (Or.inl (by omega))]; exact hinv.csr.1 i hi
    · have hk_lt : csrOffset adj i.val + k < csrOffset adj L.sSize := by
        have ha := csrOffset_succ adj i.isLt
        simp only [Fin.eta] at ha
        have hb := csrOffset_mono adj (by omega : i.val + 1 ≤ L.sSize)
        omega
      dsimp only; rw [hpres _ (Or.inl (by omega))]; exact hinv.csr.2 i k hk
  · intro w hw; dsimp only; rw [hpres _ (Or.inr (by omega))]; exact hinv.zero_mark w hw
  · intro w; dsimp only; rw [hpres _ (Or.inl (by omega))]; exact hinv.deg_ok w

public theorem verifyEdgeProg_spec {L : LocalFlipLayout} {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} (emb : Fin L.sSize ↪ V) {adj : Fin L.sSize → List (Fin L.sSize)}
    {uIdx vIdx xIdx wIdx : Fin L.sSize} {markBase agreeBase : ℕ} {ε : ℝ}
    {R : V → V → Prop} {s : Memory.State}
    (huvIdx : uIdx ≠ vIdx)
    (hdisj : L.Disjoint (csrOffset adj L.sSize) markBase)
    (hinv : FlipStateInv L (flipEdge G u v) emb adj uIdx vIdx markBase R s)
    (hx_ne_w : xIdx ≠ wIdx)
    (hagree_cfg :
      (xIdx = uIdx ∧ agreeBase = L.uAgreeBase ∧ wIdx ≠ vIdx) ∨
      (xIdx = vIdx ∧ agreeBase = L.vAgreeBase ∧ wIdx ≠ uIdx))
    (hadjH : (flipEdge G u v).Adj (emb xIdx) (emb wIdx))
    {common : ℕ}
    (hcommon : common =
      ((flipEdge G u v).neighborFinset (emb xIdx) ∩
        (flipEdge G u v).neighborFinset (emb wIdx)).card) :
    let H := flipEdge G u v
    let p := verifyEdgeProg (agreeBase + wIdx.val) (L.agreeCntBase + xIdx.val)
      (L.agreeCntBase + wIdx.val) (H.degree (emb xIdx)) (H.degree (emb wIdx)) common ε
    let R' := relSetPair R (emb xIdx) (emb wIdx) (IsEpsAgreement H ε (emb xIdx) (emb wIdx))
    let s' := (Memory.spec 0).clientState s p
    s'.frontier = s.frontier ∧
    FlipStateInv L H emb adj uIdx vIdx markBase R' s' ∧
    memoryCost p s ≤ 6 := by
  classical
  intro H p R' s'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hdisj
  have hxw_ne : emb xIdx ≠ emb wIdx := fun h => hx_ne_w (emb.injective h)
  have hiff : (((H.degree (emb xIdx) + H.degree (emb wIdx) - 2 * common : ℕ) : ℝ) /
      ((max (H.degree (emb xIdx)) (H.degree (emb wIdx)) : ℕ) : ℝ) < ε) ↔
      IsEpsAgreement H ε (emb xIdx) (emb wIdx) := by
    rw [hcommon, isEpsAgreement_iff, nonAgreement_eq, card_symmDiff_neighborFinset_eq H]
    exact ⟨fun h => ⟨hadjH, h⟩, fun h => h.2⟩
  have hold : s.mem (agreeBase + wIdx.val) = if R (emb xIdx) (emb wIdx) then 1 else 0 := by
    rcases hagree_cfg with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    · exact hinv.uAgree_ok wIdx
    · exact hinv.vAgree_ok wIdx
  have hdisj_agree_cnt : agreeBase + wIdx.val ≠ L.agreeCntBase + xIdx.val ∧
      agreeBase + wIdx.val ≠ L.agreeCntBase + wIdx.val := by
    rcases hagree_cfg with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> constructor <;> omega
  have hagree_bounds : L.agreeCntBase ≤ agreeBase + wIdx.val ∧ agreeBase + wIdx.val < markBase := by
    rcases hagree_cfg with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> omega
  have hcnt_ne : L.agreeCntBase + xIdx.val ≠ L.agreeCntBase + wIdx.val := by
    intro h; exact hx_ne_w (Fin.ext (by omega))
  have hsym' : ∀ a b, R' a b ↔ R' b a := relSetPair_symm hinv.symm _ _ _
  have hirr' : ∀ a, ¬ R' a a := relSetPair_irrefl hinv.irrefl hxw_ne _
  have hflag_update : ∀ (mem : ℕ → ℕ) (newFlag : ℕ),
      (∀ z : Fin L.sSize, mem (L.uAgreeBase + z.val) =
        if L.uAgreeBase + z.val = agreeBase + wIdx.val then newFlag
        else s.mem (L.uAgreeBase + z.val)) →
      (∀ z : Fin L.sSize, mem (L.vAgreeBase + z.val) =
        if L.vAgreeBase + z.val = agreeBase + wIdx.val then newFlag
        else s.mem (L.vAgreeBase + z.val)) →
      (newFlag = if IsEpsAgreement H ε (emb xIdx) (emb wIdx) then 1 else 0) →
      (∀ z : Fin L.sSize, mem (L.uAgreeBase + z.val) = if R' (emb uIdx) (emb z) then 1 else 0) ∧
      (∀ z : Fin L.sSize, mem (L.vAgreeBase + z.val) = if R' (emb vIdx) (emb z) then 1 else 0) := by
    intro mem newFlag hu_mem hv_mem hnf
    rcases hagree_cfg with ⟨rfl, rfl, hwv⟩ | ⟨rfl, rfl, hwu⟩
    · refine ⟨fun z => ?_, fun z => ?_⟩
      · rw [hu_mem z]
        by_cases hzw : z = wIdx
        · subst z; simp only [↓reduceIte, hnf, R', relSetPair]
        · have hne_addr : L.uAgreeBase + z.val ≠ L.uAgreeBase + wIdx.val := by
            intro h; exact hzw (Fin.ext (by omega))
          have hne_pair : s(emb xIdx, emb z) ≠ s(emb xIdx, emb wIdx) := by
            intro h
            rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hzw (emb.injective h2)
            · exact hx_ne_w (emb.injective h1)
          rw [ite_eq_right_of_eq_false _ _ (eq_false hne_addr), hinv.uAgree_ok z]
          simp only [R', relSetPair, hne_pair, ↓reduceIte]
      · rw [hv_mem z]
        have hne_addr : L.vAgreeBase + z.val ≠ L.uAgreeBase + wIdx.val := by omega
        have hne_pair : s(emb vIdx, emb z) ≠ s(emb xIdx, emb wIdx) := by
          intro h
          rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact huvIdx (emb.injective h1).symm
          · exact hwv (emb.injective h1).symm
        rw [ite_eq_right_of_eq_false _ _ (eq_false hne_addr), hinv.vAgree_ok z]
        simp only [R', relSetPair, hne_pair, ↓reduceIte]
    · refine ⟨fun z => ?_, fun z => ?_⟩
      · rw [hu_mem z]
        have hne_addr : L.uAgreeBase + z.val ≠ L.vAgreeBase + wIdx.val := by omega
        have hne_pair : s(emb uIdx, emb z) ≠ s(emb xIdx, emb wIdx) := by
          intro h
          rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact huvIdx (emb.injective h1)
          · exact hwu (emb.injective h1).symm
        rw [ite_eq_right_of_eq_false _ _ (eq_false hne_addr), hinv.uAgree_ok z]
        simp only [R', relSetPair, hne_pair, ↓reduceIte]
      · rw [hv_mem z]
        by_cases hzw : z = wIdx
        · subst z; simp only [↓reduceIte, hnf, R', relSetPair]
        · have hne_addr : L.vAgreeBase + z.val ≠ L.vAgreeBase + wIdx.val := by
            intro h; exact hzw (Fin.ext (by omega))
          have hne_pair : s(emb xIdx, emb z) ≠ s(emb xIdx, emb wIdx) := by
            intro h
            rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hzw (emb.injective h2)
            · exact hx_ne_w (emb.injective h1)
          rw [ite_eq_right_of_eq_false _ _ (eq_false hne_addr), hinv.vAgree_ok z]
          simp only [R', relSetPair, hne_pair, ↓reduceIte]
  have hmem_upd_inv : ∀ (newFlag cxNew cwNew : ℕ),
      (newFlag = if IsEpsAgreement H ε (emb xIdx) (emb wIdx) then 1 else 0) →
      cxNew = relCount R' (emb xIdx) →
      cwNew = relCount R' (emb wIdx) →
      (∀ z : V, z ≠ emb xIdx → z ≠ emb wIdx → relCount R' z = relCount R z) →
      FlipStateInv L H emb adj uIdx vIdx markBase R'
        ⟨Function.update
          (Function.update (Function.update s.mem (agreeBase + wIdx.val) newFlag)
            (L.agreeCntBase + xIdx.val) cxNew)
          (L.agreeCntBase + wIdx.val) cwNew, s.frontier⟩ := by
    intro newFlag cxNew cwNew hnf hcx hcw hoth
    let mem' := Function.update
      (Function.update (Function.update s.mem (agreeBase + wIdx.val) newFlag)
        (L.agreeCntBase + xIdx.val) cxNew)
      (L.agreeCntBase + wIdx.val) cwNew
    have hflags := hflag_update mem' newFlag
      (fun z => by
        dsimp only [mem']
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        by_cases heq : L.uAgreeBase + z.val = agreeBase + wIdx.val
        · rw [heq, Function.update_self]; simp
        · rw [Function.update_of_ne heq, ite_eq_right_of_eq_false _ _ (eq_false heq)])
      (fun z => by
        dsimp only [mem']
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        by_cases heq : L.vAgreeBase + z.val = agreeBase + wIdx.val
        · rw [heq, Function.update_self]; simp
        · rw [Function.update_of_ne heq, ite_eq_right_of_eq_false _ _ (eq_false heq)])
      hnf
    refine flipStateInv_frame ⟨h1, h2, h3, h4, h5, h6, h7⟩ hinv hsym' hirr'
      (fun a ha => by
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)])
      (fun z => by
        by_cases hzw : z = wIdx
        · subst z; rw [Function.update_self, hcw]
        · have hne1 : L.agreeCntBase + z.val ≠ L.agreeCntBase + wIdx.val := by
            intro h; exact hzw (Fin.ext (by omega))
          rw [Function.update_of_ne hne1]
          by_cases hzx : z = xIdx
          · subst z; rw [Function.update_self, hcx]
          · have hne2 : L.agreeCntBase + z.val ≠ L.agreeCntBase + xIdx.val := by
              intro h; exact hzx (Fin.ext (by omega))
            have hne3 : L.agreeCntBase + z.val ≠ agreeBase + wIdx.val := by
              rcases hagree_cfg with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> omega
            rw [Function.update_of_ne hne2, Function.update_of_ne hne3, hinv.cnt_ok z]
            exact (hoth (emb z) (fun h => hzx (emb.injective h))
              (fun h => hzw (emb.injective h))).symm)
      hflags.1 hflags.2
  classical
  by_cases hR : R (emb xIdx) (emb wIdx) <;>
  by_cases hA : IsEpsAgreement H ε (emb xIdx) (emb wIdx)
  · have hold1 : s.mem (agreeBase + wIdx.val) = 1 := by simpa [hR] using hold
    have hcond1 : ¬ (s.mem (agreeBase + wIdx.val) = 0 ∧
        (((H.degree (emb xIdx) + H.degree (emb wIdx) - 2 * common : ℕ) : ℝ) /
          ((max (H.degree (emb xIdx)) (H.degree (emb wIdx)) : ℕ) : ℝ) < ε)) := by omega
    have hcond2 : ¬ (s.mem (agreeBase + wIdx.val) = 1 ∧
        ¬ (((H.degree (emb xIdx) + H.degree (emb wIdx) - 2 * common : ℕ) : ℝ) /
          ((max (H.degree (emb xIdx)) (H.degree (emb wIdx)) : ℕ) : ℝ) < ε)) :=
      fun h => h.2 (hiff.mpr hA)
    have hs'_eq : s' = s := by
      dsimp only [s', p, verifyEdgeProg]
      rw [clientState_bind_read, ite_eq_right_of_eq_false _ _ (eq_false hcond1),
        ite_eq_right_of_eq_false _ _ (eq_false hcond2), clientState_pure_eq]
    have hcost : memoryCost p s ≤ 6 := by
      dsimp only [p, verifyEdgeProg]
      rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
        ite_eq_right_of_eq_false _ _ (eq_false hcond1),
        ite_eq_right_of_eq_false _ _ (eq_false hcond2), memoryCost_pure]
      omega
    have hflags := hflag_update s.mem 1
      (fun z => by
        by_cases heq : L.uAgreeBase + z.val = agreeBase + wIdx.val
        · rw [ite_eq_left_of_eq_true _ _ (eq_true heq), heq, hold1]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false heq)])
      (fun z => by
        by_cases heq : L.vAgreeBase + z.val = agreeBase + wIdx.val
        · rw [ite_eq_left_of_eq_true _ _ (eq_true heq), heq, hold1]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false heq)])
      (by simp [hA])
    refine ⟨hs'_eq ▸ rfl, hs'_eq ▸ ⟨hsym', hirr', hinv.csr, hinv.zero_mark, hinv.deg_ok,
      fun z => (hinv.cnt_ok z).trans
        (relCount_relSetPair_same hinv.symm _ _ ⟨fun _ => hA, fun _ => hR⟩ (emb z)).symm,
      hflags.1, hflags.2⟩, hcost⟩
  · have hold1 : s.mem (agreeBase + wIdx.val) = 1 := by simpa [hR] using hold
    have hnot_lt : ¬ (((H.degree (emb xIdx) + H.degree (emb wIdx) - 2 * common : ℕ) : ℝ) /
        ((max (H.degree (emb xIdx)) (H.degree (emb wIdx)) : ℕ) : ℝ) < ε) :=
      fun h => hA (hiff.mp h)
    have hcond1 : ¬ (s.mem (agreeBase + wIdx.val) = 0 ∧
        (((H.degree (emb xIdx) + H.degree (emb wIdx) - 2 * common : ℕ) : ℝ) /
          ((max (H.degree (emb xIdx)) (H.degree (emb wIdx)) : ℕ) : ℝ) < ε)) := by omega
    have hcond2 : s.mem (agreeBase + wIdx.val) = 1 ∧
        ¬ (((H.degree (emb xIdx) + H.degree (emb wIdx) - 2 * common : ℕ) : ℝ) /
          ((max (H.degree (emb xIdx)) (H.degree (emb wIdx)) : ℕ) : ℝ) < ε) :=
      ⟨hold1, hnot_lt⟩
    have hs'_eq : s' = ⟨Function.update
        (Function.update (Function.update s.mem (agreeBase + wIdx.val) 0)
          (L.agreeCntBase + xIdx.val) (s.mem (L.agreeCntBase + xIdx.val) - 1))
        (L.agreeCntBase + wIdx.val) (s.mem (L.agreeCntBase + wIdx.val) - 1), s.frontier⟩ := by
      dsimp only [s', p, verifyEdgeProg]
      rw [clientState_bind_read, ite_eq_right_of_eq_false _ _ (eq_false hcond1),
        ite_eq_left_of_eq_true _ _ (eq_true hcond2), clientState_bind_write,
        clientState_bind_read]
      dsimp only
      rw [Function.update_of_ne hdisj_agree_cnt.1.symm, clientState_bind_write,
        clientState_bind_read]
      dsimp only
      rw [Function.update_of_ne hcnt_ne.symm, Function.update_of_ne hdisj_agree_cnt.2.symm,
        clientState_write]
    have hcost : memoryCost p s ≤ 6 := by
      dsimp only [p, verifyEdgeProg]
      rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
        ite_eq_right_of_eq_false _ _ (eq_false hcond1),
        ite_eq_left_of_eq_true _ _ (eq_true hcond2), memoryCost_bind', memoryCost_write,
        memoryCost_bind', memoryCost_read, memoryCost_bind', memoryCost_write,
        memoryCost_bind', memoryCost_read, memoryCost_write]
    have hrem := relCount_relSetPair_remove hinv.symm hxw_ne hR hA
    exact ⟨hs'_eq ▸ rfl, hs'_eq ▸ hmem_upd_inv 0 _ _ (by simp [hA])
      (by rw [hinv.cnt_ok xIdx, hrem.2.2.1]) (by rw [hinv.cnt_ok wIdx, hrem.2.2.2.1])
      hrem.2.2.2.2, hcost⟩
  · have hold0 : s.mem (agreeBase + wIdx.val) = 0 := by simpa [hR] using hold
    have hcond1 : s.mem (agreeBase + wIdx.val) = 0 ∧
        (((H.degree (emb xIdx) + H.degree (emb wIdx) - 2 * common : ℕ) : ℝ) /
          ((max (H.degree (emb xIdx)) (H.degree (emb wIdx)) : ℕ) : ℝ) < ε) :=
      ⟨hold0, hiff.mpr hA⟩
    have hs'_eq : s' = ⟨Function.update
        (Function.update (Function.update s.mem (agreeBase + wIdx.val) 1)
          (L.agreeCntBase + xIdx.val) (s.mem (L.agreeCntBase + xIdx.val) + 1))
        (L.agreeCntBase + wIdx.val) (s.mem (L.agreeCntBase + wIdx.val) + 1), s.frontier⟩ := by
      dsimp only [s', p, verifyEdgeProg]
      rw [clientState_bind_read, ite_eq_left_of_eq_true _ _ (eq_true hcond1),
        clientState_bind_write, clientState_bind_read]
      dsimp only
      rw [Function.update_of_ne hdisj_agree_cnt.1.symm, clientState_bind_write,
        clientState_bind_read]
      dsimp only
      rw [Function.update_of_ne hcnt_ne.symm, Function.update_of_ne hdisj_agree_cnt.2.symm,
        clientState_write]
    have hcost : memoryCost p s ≤ 6 := by
      dsimp only [p, verifyEdgeProg]
      rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
        ite_eq_left_of_eq_true _ _ (eq_true hcond1), memoryCost_bind', memoryCost_write,
        memoryCost_bind', memoryCost_read, memoryCost_bind', memoryCost_write,
        memoryCost_bind', memoryCost_read, memoryCost_write]
    have hadd := relCount_relSetPair_add hinv.symm hxw_ne hR hA
    exact ⟨hs'_eq ▸ rfl, hs'_eq ▸ hmem_upd_inv 1 _ _ (by simp [hA])
      (by rw [hinv.cnt_ok xIdx, hadd.1]) (by rw [hinv.cnt_ok wIdx, hadd.2.1])
      hadd.2.2, hcost⟩
  · have hold0 : s.mem (agreeBase + wIdx.val) = 0 := by simpa [hR] using hold
    have hnot_lt : ¬ (((H.degree (emb xIdx) + H.degree (emb wIdx) - 2 * common : ℕ) : ℝ) /
        ((max (H.degree (emb xIdx)) (H.degree (emb wIdx)) : ℕ) : ℝ) < ε) :=
      fun h => hA (hiff.mp h)
    have hcond1 : ¬ (s.mem (agreeBase + wIdx.val) = 0 ∧
        (((H.degree (emb xIdx) + H.degree (emb wIdx) - 2 * common : ℕ) : ℝ) /
          ((max (H.degree (emb xIdx)) (H.degree (emb wIdx)) : ℕ) : ℝ) < ε)) :=
      fun h => hnot_lt h.2
    have hcond2 : ¬ (s.mem (agreeBase + wIdx.val) = 1 ∧
        ¬ (((H.degree (emb xIdx) + H.degree (emb wIdx) - 2 * common : ℕ) : ℝ) /
          ((max (H.degree (emb xIdx)) (H.degree (emb wIdx)) : ℕ) : ℝ) < ε)) := by omega
    have hs'_eq : s' = s := by
      dsimp only [s', p, verifyEdgeProg]
      rw [clientState_bind_read, ite_eq_right_of_eq_false _ _ (eq_false hcond1),
        ite_eq_right_of_eq_false _ _ (eq_false hcond2), clientState_pure_eq]
    have hcost : memoryCost p s ≤ 6 := by
      dsimp only [p, verifyEdgeProg]
      rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
        ite_eq_right_of_eq_false _ _ (eq_false hcond1),
        ite_eq_right_of_eq_false _ _ (eq_false hcond2), memoryCost_pure]
      omega
    have hflags := hflag_update s.mem 0
      (fun z => by
        by_cases heq : L.uAgreeBase + z.val = agreeBase + wIdx.val
        · rw [ite_eq_left_of_eq_true _ _ (eq_true heq), heq, hold0]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false heq)])
      (fun z => by
        by_cases heq : L.vAgreeBase + z.val = agreeBase + wIdx.val
        · rw [ite_eq_left_of_eq_true _ _ (eq_true heq), heq, hold0]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false heq)])
      (by simp [hA])
    refine ⟨hs'_eq ▸ rfl, hs'_eq ▸ ⟨hsym', hirr', hinv.csr, hinv.zero_mark, hinv.deg_ok,
      fun z => (hinv.cnt_ok z).trans
        (relCount_relSetPair_same hinv.symm _ _ ⟨fun h => absurd h hR, fun h => absurd h hA⟩
          (emb z)).symm,
      hflags.1, hflags.2⟩, hcost⟩

/-- Relation obtained by updating all pairs `{emb xIdx, emb w}` for `w ∈ l` (`w ≠ otherIdx`)
to their post-flip agreement status in `H`. -/
public def relUpdateList {sSize : ℕ} (H : SimpleGraph V) [DecidableRel H.Adj] (ε : ℝ)
    (emb : Fin sSize ↪ V) (xIdx otherIdx : Fin sSize)
    (R : V → V → Prop) (l : List (Fin sSize)) : V → V → Prop :=
  fun a b =>
    if ∃ w ∈ l, w ≠ otherIdx ∧ s(a, b) = s(emb xIdx, emb w) then
      IsEpsAgreement H ε a b
    else R a b

public theorem relUpdateList_iff {sSize : ℕ} (H : SimpleGraph V) [DecidableRel H.Adj] (ε : ℝ)
    (emb : Fin sSize ↪ V) (xIdx otherIdx : Fin sSize)
    (R : V → V → Prop) (l : List (Fin sSize)) (a b : V) :
    relUpdateList H ε emb xIdx otherIdx R l a b ↔
      if ∃ w ∈ l, w ≠ otherIdx ∧ s(a, b) = s(emb xIdx, emb w) then
        IsEpsAgreement H ε a b
      else R a b := by
  rfl

private theorem relUpdateList_nil {sSize : ℕ} (H : SimpleGraph V) [DecidableRel H.Adj] (ε : ℝ)
    (emb : Fin sSize ↪ V) (xIdx otherIdx : Fin sSize) (R : V → V → Prop) :
    relUpdateList H ε emb xIdx otherIdx R [] = R := by
  funext a b; simp [relUpdateList]

private theorem relUpdateList_append_singleton {sSize : ℕ} (H : SimpleGraph V) [DecidableRel H.Adj]
    (ε : ℝ) (emb : Fin sSize ↪ V) (xIdx otherIdx w : Fin sSize) (R : V → V → Prop)
    (l : List (Fin sSize)) (hw : w ≠ otherIdx) :
    relUpdateList H ε emb xIdx otherIdx R (l ++ [w]) =
      relSetPair (relUpdateList H ε emb xIdx otherIdx R l) (emb xIdx) (emb w)
        (IsEpsAgreement H ε (emb xIdx) (emb w)) := by
  funext a b
  apply propext
  unfold relUpdateList relSetPair
  dsimp only
  by_cases hp : s(a, b) = s(emb xIdx, emb w)
  · have hex : ∃ w' ∈ l ++ [w], w' ≠ otherIdx ∧ s(a, b) = s(emb xIdx, emb w') :=
      ⟨w, by simp, hw, hp⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hex), ite_eq_left_of_eq_true _ _ (eq_true hp)]
    rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Iff.rfl
    · exact isEpsAgreement_comm H ε _ _
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hp)]
    have hiff_ex : (∃ w' ∈ l ++ [w], w' ≠ otherIdx ∧ s(a, b) = s(emb xIdx, emb w')) ↔
        (∃ w' ∈ l, w' ≠ otherIdx ∧ s(a, b) = s(emb xIdx, emb w')) := by
      constructor
      · rintro ⟨w', hw', hne, hsq⟩
        simp only [List.mem_append, List.mem_singleton] at hw'
        rcases hw' with hl | rfl
        · exact ⟨w', hl, hne, hsq⟩
        · exact absurd hsq hp
      · rintro ⟨w', hw', hne, hsq⟩
        exact ⟨w', List.mem_append_left _ hw', hne, hsq⟩
    by_cases h : ∃ w' ∈ l, w' ≠ otherIdx ∧ s(a, b) = s(emb xIdx, emb w')
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff_ex.mpr h)),
        ite_eq_left_of_eq_true _ _ (eq_true h)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h (hiff_ex.mp h'))),
        ite_eq_right_of_eq_false _ _ (eq_false h)]

private theorem relUpdateList_append_other {sSize : ℕ} (H : SimpleGraph V) [DecidableRel H.Adj]
    (ε : ℝ) (emb : Fin sSize ↪ V) (xIdx otherIdx : Fin sSize) (R : V → V → Prop)
    (l : List (Fin sSize)) :
    relUpdateList H ε emb xIdx otherIdx R (l ++ [otherIdx]) =
      relUpdateList H ε emb xIdx otherIdx R l := by
  funext a b
  apply propext
  unfold relUpdateList
  have hiff : (∃ w' ∈ l ++ [otherIdx], w' ≠ otherIdx ∧ s(a, b) = s(emb xIdx, emb w')) ↔
      (∃ w' ∈ l, w' ≠ otherIdx ∧ s(a, b) = s(emb xIdx, emb w')) := by
    constructor
    · rintro ⟨w', hw', hne, hsq⟩
      simp only [List.mem_append, List.mem_singleton] at hw'
      rcases hw' with hl | rfl
      · exact ⟨w', hl, hne, hsq⟩
      · exact absurd rfl hne
    · rintro ⟨w', hw', hne, hsq⟩
      exact ⟨w', List.mem_append_left _ hw', hne, hsq⟩
  by_cases h : ∃ w' ∈ l, w' ≠ otherIdx ∧ s(a, b) = s(emb xIdx, emb w')
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr h)), ite_eq_left_of_eq_true _ _ (eq_true h)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h (hiff.mp h'))),
      ite_eq_right_of_eq_false _ _ (eq_false h)]

public theorem scanIncidentEndpointProg_spec {L : LocalFlipLayout} {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (emb : Fin L.sSize ↪ V)
    (hemb : ∀ z : V, z ∈ affectedSet G u v ↔ ∃ i : Fin L.sSize, emb i = z)
    {adj : Fin L.sSize → List (Fin L.sSize)}
    (hA : AdjListRepresents adj (inducedLocalGraph (flipEdge G u v) emb))
    {uIdx vIdx xIdx otherIdx : Fin L.sSize} {markBase agreeBase : ℕ} {ε : ℝ}
    {R : V → V → Prop} {s : Memory.State}
    (huvIdx : uIdx ≠ vIdx) (hu : emb uIdx = u) (hv : emb vIdx = v)
    (hdisj : L.Disjoint (csrOffset adj L.sSize) markBase)
    (hinv : FlipStateInv L (flipEdge G u v) emb adj uIdx vIdx markBase R s)
    (hcfg :
      (xIdx = uIdx ∧ otherIdx = vIdx ∧ agreeBase = L.uAgreeBase) ∨
      (xIdx = vIdx ∧ otherIdx = uIdx ∧ agreeBase = L.vAgreeBase)) :
    let H := flipEdge G u v
    let p := scanIncidentEndpointProg L markBase xIdx.val otherIdx.val agreeBase ε
    let R' := relUpdateList H ε emb xIdx otherIdx R (adj xIdx)
    let s' := (Memory.spec 0).clientState s p
    s'.frontier = s.frontier ∧
    FlipStateInv L H emb adj uIdx vIdx markBase R' s' ∧
    memoryCost p s ≤ 3 + L.sSize * (12 + 6 * L.sSize) := by
  intro H p R' s'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hdisj
  have hdisj_edge : ∀ e < csrOffset adj L.sSize, ∀ w < L.sSize,
      L.edgeBase + e ≠ markBase + w := fun e he w hw => by omega
  have hstartX : s.mem (L.offBase + xIdx.val) = csrOffset adj xIdx.val :=
    hinv.csr.1 xIdx.val (le_of_lt xIdx.isLt)
  have hendX : s.mem (L.offBase + (xIdx.val + 1)) = csrOffset adj (xIdx.val + 1) :=
    hinv.csr.1 _ xIdx.isLt
  have hlenX : csrOffset adj (xIdx.val + 1) - csrOffset adj xIdx.val = (adj xIdx).length :=
    csrOffset_sub adj xIdx
  have hdegX : s.mem (L.degBase + xIdx.val) = H.degree (emb xIdx) := hinv.deg_ok xIdx
  let localH := inducedLocalGraph H emb
  have hlen_le_s : (adj xIdx).length ≤ L.sSize := by
    rw [hA.length_adj_eq_degree xIdx, ← SimpleGraph.card_neighborFinset_eq_degree]
    exact le_trans (Finset.card_le_univ _) (by simp)
  let loopBody : ℕ → Memory.Prog Unit := fun idx =>
    Memory.read (L.edgeBase + idx) >>= fun w =>
    if w = otherIdx.val then
      pure ()
    else
      Memory.read (L.degBase + w) >>= fun degW =>
      countCommonNeighborsProg L.offBase L.edgeBase markBase xIdx.val w >>= fun common =>
      verifyEdgeProg (agreeBase + w) (L.agreeCntBase + xIdx.val) (L.agreeCntBase + w)
        (H.degree (emb xIdx)) degW common ε
  have hloop := forRangeProg_inv (csrOffset adj xIdx.val) (adj xIdx).length loopBody
    (fun j t =>
      t.frontier = s.frontier ∧
      FlipStateInv L H emb adj uIdx vIdx markBase
        (relUpdateList H ε emb xIdx otherIdx R ((adj xIdx).take j)) t)
    (fun _ => 12 + 6 * L.sSize)
    (fun j hj t ⟨hfr_t, hinv_t⟩ => by
      let w : Fin L.sSize := (adj xIdx)[j]'hj
      have hread_w : t.mem (L.edgeBase + (csrOffset adj xIdx.val + j)) = w.val := by
        rw [← Nat.add_assoc]; exact hinv_t.csr.2 xIdx j hj
      have hadj_loc : localH.Adj xIdx w := (hA.mem_adj_iff xIdx w).mp (List.getElem_mem hj)
      have hadj_H : H.Adj (emb xIdx) (emb w) := hadj_loc
      have hx_ne_w : xIdx ≠ w := hadj_loc.ne
      rw [List.take_succ_eq_append_getElem hj]
      by_cases hwo : w = otherIdx
      · have hval_eq : w.val = otherIdx.val := congrArg Fin.val hwo
        have hst_eq :
            (Memory.spec 0).clientState t (loopBody (csrOffset adj xIdx.val + j)) = t := by
          dsimp only [loopBody]
          rw [clientState_bind_read, hread_w, ite_eq_left_of_eq_true _ _ (eq_true hval_eq),
            clientState_pure_eq]
        have hcost_t :
            memoryCost (loopBody (csrOffset adj xIdx.val + j)) t ≤ 12 + 6 * L.sSize := by
          dsimp only [loopBody]
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hread_w,
            ite_eq_left_of_eq_true _ _ (eq_true hval_eq), memoryCost_pure]
          omega
        refine ⟨?_, hcost_t⟩
        rw [hst_eq]
        refine ⟨hfr_t, ?_⟩
        have hrel_eq : relUpdateList H ε emb xIdx otherIdx R ((adj xIdx).take j ++ [w]) =
            relUpdateList H ε emb xIdx otherIdx R ((adj xIdx).take j) := by
          subst hwo; exact relUpdateList_append_other H ε emb xIdx w R _
        exact hrel_eq.symm ▸ hinv_t
      · have hval_ne : w.val ≠ otherIdx.val := fun h => hwo (Fin.ext h)
        have hdegW : t.mem (L.degBase + w.val) = H.degree (emb w) := hinv_t.deg_ok w
        have hcc := countCommonNeighborsProg_spec hA hinv_t.csr hdisj_edge hinv_t.zero_mark xIdx w
        have hx_uv : xIdx = uIdx ∨ xIdx = vIdx := by
          rcases hcfg with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        have hcomm_eq : (localH.neighborFinset xIdx ∩ localH.neighborFinset w).card =
            (H.neighborFinset (emb xIdx) ∩ H.neighborFinset (emb w)).card :=
          local_common_neighbors_eq G emb hemb hu hv hx_uv
        have hagree_cfg :
            (xIdx = uIdx ∧ agreeBase = L.uAgreeBase ∧ w ≠ vIdx) ∨
            (xIdx = vIdx ∧ agreeBase = L.vAgreeBase ∧ w ≠ uIdx) := by
          rcases hcfg with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl, hwo⟩
          · exact Or.inr ⟨rfl, rfl, hwo⟩
        have hv_spec := verifyEdgeProg_spec emb (u := u) (v := v) (ε := ε)
          huvIdx ⟨h1, h2, h3, h4, h5, h6, h7⟩ hinv_t hx_ne_w hagree_cfg hadj_H hcomm_eq
        have hst_eq : (Memory.spec 0).clientState t (loopBody (csrOffset adj xIdx.val + j)) =
            (Memory.spec 0).clientState t
              (verifyEdgeProg (agreeBase + w.val) (L.agreeCntBase + xIdx.val)
                (L.agreeCntBase + w.val) (H.degree (emb xIdx)) (H.degree (emb w))
                (localH.neighborFinset xIdx ∩ localH.neighborFinset w).card ε) := by
          dsimp only [loopBody]
          rw [clientState_bind_read, hread_w, ite_eq_right_of_eq_false _ _ (eq_false hval_ne),
            clientState_bind_read, hdegW, clientState_bind_eq, hcc.1, hcc.2.1]
        have hcost_t : memoryCost (loopBody (csrOffset adj xIdx.val + j)) t ≤ 12 + 6 * L.sSize := by
          dsimp only [loopBody]
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hread_w,
            ite_eq_right_of_eq_false _ _ (eq_false hval_ne),
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hdegW,
            memoryCost_bind', hcc.1, hcc.2.1]
          have hdx_le : (inducedLocalGraph (flipEdge G u v) emb).degree xIdx ≤ L.sSize := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact le_trans (Finset.card_le_univ _) (by simp)
          have hdw_le : (inducedLocalGraph (flipEdge G u v) emb).degree w ≤ L.sSize := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact le_trans (Finset.card_le_univ _) (by simp)
          have h1c := hcc.2.2
          have h2c : memoryCost
              (verifyEdgeProg (agreeBase + w.val) (L.agreeCntBase + xIdx.val)
                (L.agreeCntBase + w.val) ((flipEdge G u v).degree (emb xIdx))
                ((flipEdge G u v).degree (emb w))
                ((inducedLocalGraph (flipEdge G u v) emb).neighborFinset xIdx ∩
                  (inducedLocalGraph (flipEdge G u v) emb).neighborFinset w).card ε) t ≤ 6 :=
            hv_spec.2.2
          dsimp only [H]
          omega
        have hrel_eq := relUpdateList_append_singleton H ε emb xIdx otherIdx w R
          ((adj xIdx).take j) hwo
        refine ⟨?_, hcost_t⟩
        rw [hst_eq]
        exact ⟨hv_spec.1.trans hfr_t, hrel_eq.symm ▸ hv_spec.2.1⟩)
    (s := s)
    ⟨rfl, by simpa [relUpdateList_nil] using hinv⟩
  obtain ⟨⟨hfr_end, hinv_end⟩, hcost_end⟩ := hloop
  rw [List.take_length] at hinv_end
  have hst_full : s' = (Memory.spec 0).clientState s
      (forRangeProg (csrOffset adj xIdx.val) (adj xIdx).length loopBody) := by
    dsimp only [s', p, scanIncidentEndpointProg]
    rw [clientState_bind_read, hstartX, clientState_bind_read, hendX, hlenX,
      clientState_bind_read, hdegX]
  have hcost_full : memoryCost p s ≤ 3 + L.sSize * (12 + 6 * L.sSize) := by
    dsimp only [p, scanIncidentEndpointProg]
    rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hstartX,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hendX, hlenX,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hdegX]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hcost_end
    have hmul : (adj xIdx).length * (12 + 6 * L.sSize) ≤ L.sSize * (12 + 6 * L.sSize) :=
      Nat.mul_le_mul_right _ hlen_le_s
    change 1 + (1 + (1 + memoryCost (forRangeProg (csrOffset adj xIdx.val) (adj xIdx).length
      loopBody) s)) ≤ _
    omega
  exact ⟨hst_full ▸ hfr_end, hst_full ▸ hinv_end, hcost_full⟩

/-- Helper updating both `uAgree[vIdx]` and `vAgree[uIdx]` plus `agreeCnt[uIdx]` and
`agreeCnt[vIdx]` when adding or removing the single edge `{u, v}` from relation `R`. -/
public theorem flipStateInv_update_uv {L : LocalFlipLayout} {H : SimpleGraph V}
    [DecidableRel H.Adj] {emb : Fin L.sSize ↪ V} {adj : Fin L.sSize → List (Fin L.sSize)}
    {uIdx vIdx : Fin L.sSize} {markBase : ℕ} {R : V → V → Prop} {s : Memory.State}
    {u v : V} (huv : u ≠ v) (hu : emb uIdx = u) (hv : emb vIdx = v)
    (hdisj : L.Disjoint (csrOffset adj L.sSize) markBase)
    (hinv : FlipStateInv L H emb adj uIdx vIdx markBase R s)
    (val : Prop) (flag cuNew cvNew : ℕ)
    (hflag : flag = @ite ℕ val (Classical.propDecidable _) 1 0)
    (hcu : cuNew = relCount (relSetPair R u v val) u)
    (hcv : cvNew = relCount (relSetPair R u v val) v)
    (hother : ∀ z : V, z ≠ u → z ≠ v → relCount (relSetPair R u v val) z = relCount R z) :
    let mem' := Function.update
      (Function.update
        (Function.update (Function.update s.mem (L.uAgreeBase + vIdx.val) flag)
          (L.vAgreeBase + uIdx.val) flag)
        (L.agreeCntBase + uIdx.val) cuNew)
      (L.agreeCntBase + vIdx.val) cvNew
    FlipStateInv L H emb adj uIdx vIdx markBase (relSetPair R u v val) ⟨mem', s.frontier⟩ := by
  intro mem'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hdisj
  classical
  refine flipStateInv_frame ⟨h1, h2, h3, h4, h5, h6, h7⟩ hinv
    (relSetPair_symm hinv.symm u v val) (relSetPair_irrefl hinv.irrefl huv val)
    (fun a ha => by
      dsimp only [mem']
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
    (fun w => by
      dsimp only [mem']
      by_cases hwv : w = vIdx
      · subst w; rw [Function.update_self, hv, hcv]
      · have hne1 : L.agreeCntBase + w.val ≠ L.agreeCntBase + vIdx.val := by
          intro h; exact hwv (Fin.ext (by omega))
        rw [Function.update_of_ne hne1]
        by_cases hwu : w = uIdx
        · subst w; rw [Function.update_self, hu, hcu]
        · have hne2 : L.agreeCntBase + w.val ≠ L.agreeCntBase + uIdx.val := by
            intro h; exact hwu (Fin.ext (by omega))
          rw [Function.update_of_ne hne2, Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), hinv.cnt_ok w]
          exact (hother (emb w) (fun h => hwu (emb.injective (h.trans hu.symm)))
            (fun h => hwv (emb.injective (h.trans hv.symm)))).symm)
    (fun w => by
      dsimp only [mem']
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      by_cases hwv : w = vIdx
      · subst w; rw [Function.update_self, hu, hv, hflag]; simp only [relSetPair, ↓reduceIte]
      · have hne : L.uAgreeBase + w.val ≠ L.uAgreeBase + vIdx.val := by
          intro h; exact hwv (Fin.ext (by omega))
        rw [Function.update_of_ne hne, hinv.uAgree_ok w, hu]
        have hne_p : s(u, emb w) ≠ s(u, v) := by
          intro h
          rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hwv (emb.injective (h2.trans hv.symm))
          · exact huv h1
        simp only [relSetPair, hne_p, ↓reduceIte])
    (fun w => by
      dsimp only [mem']
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      by_cases hwu : w = uIdx
      · subst w; rw [Function.update_self, hu, hv, hflag]
        simp only [relSetPair, Sym2.eq_swap, ↓reduceIte]
      · have hne : L.vAgreeBase + w.val ≠ L.vAgreeBase + uIdx.val := by
          intro h; exact hwu (Fin.ext (by omega))
        rw [Function.update_of_ne hne, Function.update_of_ne (by omega), hinv.vAgree_ok w, hv]
        have hne_p : s(v, emb w) ≠ s(u, v) := by
          intro h
          rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact huv h1.symm
          · exact hwu (emb.injective (h2.trans hu.symm))
        simp only [relSetPair, hne_p, ↓reduceIte])

end SubroutineSpecs

end Papers.arxiv_2211_07000
