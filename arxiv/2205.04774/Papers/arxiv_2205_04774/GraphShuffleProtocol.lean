module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazumasa Shinagawa, Kengo Miyamoto,
   "Automorphism Shuffles for Graphs and Hypergraphs and Its Applications", arXiv:2205.04774
   (v1), https://arxiv.org/abs/2205.04774, DOI: https://doi.org/10.1587/transfun.2022CIP0020.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04774.ShufflesAndDigraphs

/-!
# The `2n + m`-Card Graph Shuffle Protocol

Formalization of Section 3 of Shinagawa and Miyamoto (2022), presenting the `2n + m`-card
graph shuffle protocol for an arbitrary finite directed multigraph:

1. **Resource Counts (Subsection 3.2 & Remark 3.1)**:
   - `graphProtocolCardCount`, `graphProtocolCardCount_eq` (`2 * |V| + |E|`), and
     `sum_outDegree_add_two_eq`.
   - Exact pile-scramble shuffle (PSS) counts `graphProtocolRawPSSCount` (`k_in + k_out + n`
     rather than `2 * k_out + n`) and `graphProtocolNontrivialPSSCount`, with
     `graphProtocolNontrivialPSSCount_le_raw`.
2. **Protocol Execution (Steps 1–8)**:
   - Sample space `GraphProtocolRand V`, uniform randomness `graphProtocolPMF V`, marginal
     equivalence with Steps (2), (4), and (5) (`graphProtocolPMF_map_alpha`,
     `graphProtocolPMF_map_rho`, `graphProtocolPMF_map_beta`), edge-target label permutation
     `edgeTargetSymbols`, visible opened-card trace `graphProtocolTrace`, reconstructed quiver
     `openedQuiverOfTrace`, Step (7) isomorphism `step7_mem_quiverIso₀`, deterministic Step (8)
     isomorphism choice `chooseStep8Iso`, arbitrary selector generalizations
     `graphProtocolOutPermOf` and `graphProtocolOutCardOf`, output automorphism
     `graphProtocolOutPerm`, and output card sequence `graphProtocolOutCard`.
3. **Correctness & Security (Subsection 3.3)**:
   - Trace-preserving right action `graphProtocolAct` of `QuiverAut₀ V` on `GraphProtocolRand V`,
     proving `graphProtocol_isCorrect_of_selector`, `graphProtocol_isSecure_of_selector`, and
     `graphProtocol_indepFun_of_selector` for any valid Step (8) selector `ψ`, and instantiating
     them at `chooseStep8Iso` to obtain `graphProtocol_isCorrect`, `graphProtocol_isSecure`, and
     `graphProtocol_indepFun`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2205_04774

/-! ### 1. Card and PSS resource counts (Subsection 3.2 & Remark 3.1) -/

section ResourceCounts

/-- Total number of cards used in Step (1) of the graph shuffle protocol: `n` input cards plus
`in(v) + 1` vertex-label cards for each `v : V`. -/
def graphProtocolCardCount (V : Type*) [Quiver V] [Fintype V]
    [∀ u v : V, Fintype (u ⟶ v)] : ℕ :=
  Fintype.card V + ∑ v : V, (inDegree v + 1)

lemma graphProtocolCardCount_def (V : Type*) [Quiver V] [Fintype V]
    [∀ u v : V, Fintype (u ⟶ v)] :
    graphProtocolCardCount V = Fintype.card V + ∑ v : V, (inDegree v + 1) := rfl

/-- The protocol uses `2n + m` cards in Step (1). -/
theorem graphProtocolCardCount_eq (V : Type*) [Quiver V] [Fintype V]
    [∀ u v : V, Fintype (u ⟶ v)] :
    graphProtocolCardCount V = 2 * Fintype.card V + edgeCount V := by
  simp only [graphProtocolCardCount, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one, sum_inDegree_eq_edgeCount]
  omega

/-- The rearranged vertex piles in Steps (3)–(5) likewise contain `2n + m` cards in total. -/
theorem sum_outDegree_add_two_eq (V : Type*) [Quiver V] [Fintype V]
    [∀ u v : V, Fintype (u ⟶ v)] :
    ∑ v : V, (outDegree v + 2) = 2 * Fintype.card V + edgeCount V := by
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    sum_outDegree_eq_edgeCount]
  omega

/-- Exact raw number of pile-scramble shuffles (PSSs) invoked across Steps (2), (5), and (4)
when every size class and every vertex executes a PSS:
`|{in(v) | v ∈ V}| + |{out(v) | v ∈ V}| + |V|`. -/
def graphProtocolRawPSSCount (V : Type*) [Quiver V] [Fintype V]
    [∀ u v : V, Fintype (u ⟶ v)] : ℕ :=
  genPileScrambleClassCount (inDegree (V := V)) +
    genPileScrambleClassCount (outDegree (V := V)) + Fintype.card V

lemma graphProtocolRawPSSCount_def (V : Type*) [Quiver V] [Fintype V]
    [∀ u v : V, Fintype (u ⟶ v)] :
    graphProtocolRawPSSCount V =
      genPileScrambleClassCount (inDegree (V := V)) +
        genPileScrambleClassCount (outDegree (V := V)) + Fintype.card V := rfl

/-- Exact number of nontrivial PSSs when skipping 1-pile classes in Steps (2) and (5) and
vertices with `out(v) ≤ 1` in Step (4). -/
def graphProtocolNontrivialPSSCount (V : Type*) [Quiver V] [Fintype V]
    [∀ u v : V, Fintype (u ⟶ v)] : ℕ :=
  genPileScrambleNontrivialCount (inDegree (V := V)) +
    genPileScrambleNontrivialCount (outDegree (V := V)) +
    (Finset.univ.filter fun v : V ↦ 2 ≤ outDegree v).card

lemma graphProtocolNontrivialPSSCount_def (V : Type*) [Quiver V] [Fintype V]
    [∀ u v : V, Fintype (u ⟶ v)] :
    graphProtocolNontrivialPSSCount V =
      genPileScrambleNontrivialCount (inDegree (V := V)) +
        genPileScrambleNontrivialCount (outDegree (V := V)) +
        (Finset.univ.filter fun v : V ↦ 2 ≤ outDegree v).card := rfl

theorem graphProtocolNontrivialPSSCount_le_raw (V : Type*) [Quiver V] [Fintype V]
    [∀ u v : V, Fintype (u ⟶ v)] :
    graphProtocolNontrivialPSSCount V ≤ graphProtocolRawPSSCount V := by
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
  · exact genPileScrambleNontrivialCount_le_classCount _
  · exact genPileScrambleNontrivialCount_le_classCount _
  · simpa using (Finset.card_filter_le (Finset.univ : Finset V) fun v ↦ 2 ≤ outDegree v)

/-- Number of PSSs when keeping all size-class PSSs in Steps (2) and (5) while skipping
vertices with `out(v) ≤ 1` in Step (4) (Remark 3.1). -/
def graphProtocolStep4TrimmedPSSCount (V : Type*) [Quiver V] [Fintype V]
    [∀ u v : V, Fintype (u ⟶ v)] : ℕ :=
  genPileScrambleClassCount (inDegree (V := V)) +
    genPileScrambleClassCount (outDegree (V := V)) +
    (Finset.univ.filter fun v : V ↦ 2 ≤ outDegree v).card

lemma graphProtocolStep4TrimmedPSSCount_def (V : Type*) [Quiver V] [Fintype V]
    [∀ u v : V, Fintype (u ⟶ v)] :
    graphProtocolStep4TrimmedPSSCount V =
      genPileScrambleClassCount (inDegree (V := V)) +
        genPileScrambleClassCount (outDegree (V := V)) +
        (Finset.univ.filter fun v : V ↦ 2 ≤ outDegree v).card := rfl

/-- The fully nontrivial PSS count is bounded above by the Step-(4)-trimmed PSS count. -/
theorem graphProtocolNontrivialPSSCount_le_step4Trimmed (V : Type*) [Quiver V] [Fintype V]
    [∀ u v : V, Fintype (u ⟶ v)] :
    graphProtocolNontrivialPSSCount V ≤ graphProtocolStep4TrimmedPSSCount V :=
  Nat.add_le_add
    (Nat.add_le_add (genPileScrambleNontrivialCount_le_classCount _)
      (genPileScrambleNontrivialCount_le_classCount _))
    le_rfl

/-- The Step-(4)-trimmed PSS count is bounded above by the raw PSS count. -/
theorem graphProtocolStep4TrimmedPSSCount_le_raw (V : Type*) [Quiver V] [Fintype V]
    [∀ u v : V, Fintype (u ⟶ v)] :
    graphProtocolStep4TrimmedPSSCount V ≤ graphProtocolRawPSSCount V :=
  Nat.add_le_add le_rfl
    ((Finset.card_filter_le (Finset.univ : Finset V) fun v ↦ 2 ≤ outDegree v).trans_eq
      Finset.card_univ)

/-- Card count `2(n + m)` of Miyamoto--Shinagawa's `2(n + m)`-card protocol
(Subsection 2.5 & Table 1). -/
def miyamotoShinagawaCardCount (V : Type*) [Quiver V] [Fintype V]
    [∀ u v : V, Fintype (u ⟶ v)] : ℕ :=
  2 * (Fintype.card V + edgeCount V)

lemma miyamotoShinagawaCardCount_def (V : Type*) [Quiver V] [Fintype V]
    [∀ u v : V, Fintype (u ⟶ v)] :
    miyamotoShinagawaCardCount V = 2 * (Fintype.card V + edgeCount V) := rfl

/-- Raw PSS count `d + 1` of Miyamoto--Shinagawa's `2(n + m)`-card protocol, where
`d = |{in(v) + out(v) | v ∈ V}|` (Table 1). -/
def miyamotoShinagawaRawPSSCount (V : Type*) [Quiver V] [Fintype V]
    [∀ u v : V, Fintype (u ⟶ v)] : ℕ :=
  genPileScrambleClassCount (fun v : V ↦ inDegree v + outDegree v + 1) + 1

lemma miyamotoShinagawaRawPSSCount_def (V : Type*) [Quiver V] [Fintype V]
    [∀ u v : V, Fintype (u ⟶ v)] :
    miyamotoShinagawaRawPSSCount V =
      genPileScrambleClassCount (fun v : V ↦ inDegree v + outDegree v + 1) + 1 := rfl

/-- The `2n + m`-card protocol uses at most as many cards as Miyamoto--Shinagawa's
`2(n + m)`-card protocol (Table 1). -/
theorem graphProtocolCardCount_le_miyamotoShinagawa (V : Type*) [Quiver V] [Fintype V]
    [∀ u v : V, Fintype (u ⟶ v)] :
    graphProtocolCardCount V ≤ miyamotoShinagawaCardCount V := by
  rw [graphProtocolCardCount_eq, miyamotoShinagawaCardCount_def]
  omega

end ResourceCounts

/-! ### 2. Protocol steps (1)–(8) -/

section ProtocolSteps

private theorem uniformFintypePMF_map_fst {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] :
    (uniformFintypePMF (α × β)).map Prod.fst = uniformFintypePMF α := by
  classical
  ext a
  rw [uniformFintypePMF_map_apply, uniformFintypePMF_apply, Fintype.card_prod]
  have hfilt : (Finset.univ.filter fun p : α × β ↦ p.1 = a) =
      ({a} : Finset α) ×ˢ (Finset.univ : Finset β) := by
    ext ⟨a', b'⟩; simp [eq_comm]
  rw [hfilt, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'))
      (Or.inl (ENNReal.natCast_ne_top _))]
  calc (Fintype.card β : ℝ≥0∞) *
        ((Fintype.card α : ℝ≥0∞)⁻¹ * (Fintype.card β : ℝ≥0∞)⁻¹)
      = ((Fintype.card β : ℝ≥0∞) * (Fintype.card β : ℝ≥0∞)⁻¹) *
          (Fintype.card α : ℝ≥0∞)⁻¹ := by ring
    _ = (Fintype.card α : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
          (ENNReal.natCast_ne_top _), one_mul]

private theorem uniformFintypePMF_map_snd {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] :
    (uniformFintypePMF (α × β)).map Prod.snd = uniformFintypePMF β := by
  have hswap : (Prod.snd : α × β → β) = Prod.fst ∘ (Equiv.prodComm α β) := rfl
  rw [hswap, ← PMF.map_comp, uniformFintypePMF_map_equiv]
  exact uniformFintypePMF_map_fst

instance instFintypeInDegreeSubgroup (V : Type*) [Quiver V] [Fintype V]
    [∀ u v : V, Fintype (u ⟶ v)] : Fintype (inDegreeSubgroup V) :=
  Fintype.ofFinite _

instance instFintypeOutDegreeSubgroup (V : Type*) [Quiver V] [Fintype V]
    [∀ u v : V, Fintype (u ⟶ v)] : Fintype (outDegreeSubgroup V) :=
  Fintype.ofFinite _

/-- Total randomness space of the graph shuffle protocol:
- `ω.1 : inDegreeSubgroup V` (`α` from the generalized PSS in Step 2),
- `ω.2.1 : ∀ v : V, Equiv.Perm (Fin (outDegree v))` (`ρ` from the local PSSs in Step 4),
- `ω.2.2 : outDegreeSubgroup V` (`β` from the generalized PSS in Step 5). -/
abbrev GraphProtocolRand (V : Type*) [Quiver V] [Fintype V] [∀ u v : V, Fintype (u ⟶ v)] :=
  inDegreeSubgroup V × (∀ v : V, Equiv.Perm (Fin (outDegree v))) × outDegreeSubgroup V

/-- Joint uniform randomness distribution on `GraphProtocolRand V`. -/
def graphProtocolPMF (V : Type*) [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] : PMF (GraphProtocolRand V) :=
  uniformFintypePMF (GraphProtocolRand V)

/-- Step (2) marginal distribution of `graphProtocolPMF V` is `genPileScramblePMF inDegree`. -/
theorem graphProtocolPMF_map_alpha (V : Type*) [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] :
    (graphProtocolPMF V).map (fun ω ↦ ω.1.1) = genPileScramblePMF (inDegree (V := V)) := by
  have _ : Nonempty (inDegreeSubgroup V) := ⟨1⟩
  have _ : Nonempty (outDegreeSubgroup V) := ⟨1⟩
  have hcomp : (fun ω : GraphProtocolRand V ↦ ω.1.1) = Subtype.val ∘ Prod.fst := rfl
  rw [graphProtocolPMF, hcomp, ← PMF.map_comp]
  unfold GraphProtocolRand
  rw [uniformFintypePMF_map_fst, map_subtype_uniformFintypePMF]
  exact (genPileScramblePMF_eq_uniformSubgroupPMF (inDegree (V := V))).symm

/-- Step (4) marginal distribution of `graphProtocolPMF V` is the independent product of local
uniform pile-scramble shuffles on each vertex's outgoing edge cards. -/
theorem graphProtocolPMF_map_rho (V : Type*) [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] :
    (graphProtocolPMF V).map (fun ω ↦ ω.2.1) =
      piPMF fun v : V ↦ uniformFintypePMF (Equiv.Perm (Fin (outDegree v))) := by
  have _ : Nonempty (inDegreeSubgroup V) := ⟨1⟩
  have _ : Nonempty (outDegreeSubgroup V) := ⟨1⟩
  have hcomp : (fun ω : GraphProtocolRand V ↦ ω.2.1) = Prod.fst ∘ Prod.snd := rfl
  rw [graphProtocolPMF, hcomp, ← PMF.map_comp]
  unfold GraphProtocolRand
  rw [uniformFintypePMF_map_snd, uniformFintypePMF_map_fst, piPMF_uniformFintypePMF]

/-- Step (5) marginal distribution of `graphProtocolPMF V` is `genPileScramblePMF outDegree`. -/
theorem graphProtocolPMF_map_beta (V : Type*) [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] :
    (graphProtocolPMF V).map (fun ω ↦ ω.2.2.1) = genPileScramblePMF (outDegree (V := V)) := by
  have _ : Nonempty (inDegreeSubgroup V) := ⟨1⟩
  have _ : Nonempty (outDegreeSubgroup V) := ⟨1⟩
  have hcomp : (fun ω : GraphProtocolRand V ↦ ω.2.2.1) =
      Subtype.val ∘ (Prod.snd ∘ Prod.snd) := rfl
  rw [graphProtocolPMF, hcomp, ← PMF.map_comp, ← PMF.map_comp]
  unfold GraphProtocolRand
  rw [uniformFintypePMF_map_snd, uniformFintypePMF_map_snd, map_subtype_uniformFintypePMF]
  exact (genPileScramblePMF_eq_uniformSubgroupPMF (outDegree (V := V))).symm

/-- Equivalence enumerating outgoing edges of vertex `v` by `Fin (outDegree v)`. -/
abbrev starEquivFin {V : Type*} [Quiver V] [Fintype V] [∀ u v : V, Fintype (u ⟶ v)]
    (v : V) : Quiver.Star v ≃ Fin (outDegree v) :=
  Fintype.equivFin (Quiver.Star v)

/-- Outgoing-edge target labels in `vertex'[v]` after Steps (3)–(4). -/
def edgeTargetSymbols (V : Type*) [Quiver V] [Fintype V] [∀ u v : V, Fintype (u ⟶ v)]
    (α : inDegreeSubgroup V) (ρ : ∀ v : V, Equiv.Perm (Fin (outDegree v)))
    (v : V) (k : Fin (outDegree v)) : V :=
  α.1 ((starEquivFin v).symm (ρ v k)).1

lemma edgeTargetSymbols_def (V : Type*) [Quiver V] [Fintype V] [∀ u v : V, Fintype (u ⟶ v)]
    (α : inDegreeSubgroup V) (ρ : ∀ v : V, Equiv.Perm (Fin (outDegree v)))
    (v : V) (k : Fin (outDegree v)) :
    edgeTargetSymbols V α ρ v k = α.1 ((starEquivFin v).symm (ρ v k)).1 := rfl

/-- Visible opened-card trace produced in Step (6) before sorting: for each pile position `i : V`,
records the opened second card `α (β i)` and the `outDegree i` opened outgoing target labels. -/
def graphProtocolTrace (V : Type*) [Quiver V] [Fintype V] [∀ u v : V, Fintype (u ⟶ v)]
    (ω : GraphProtocolRand V) (i : V) : V × (Fin (outDegree i) → V) :=
  (ω.1.1 (ω.2.2.1 i),
    fun k ↦ edgeTargetSymbols V ω.1 ω.2.1 (ω.2.2.1 i) (k.cast (ω.2.2.2 i).symm))

/-- Reconstructed directed multigraph `G'` defined in Step (7) from the opened-card trace `tr`:
each pile `i` with opened second card `u` and `k`-th opened outgoing card `w` contributes a
directed edge `u ⟶ w`. -/
@[instance_reducible] def openedQuiverOfTrace (V : Type*) [Quiver V] [Fintype V]
    [∀ u v : V, Fintype (u ⟶ v)] (tr : ∀ i : V, V × (Fin (outDegree i) → V)) : Quiver V where
  Hom u w := {p : Σ i : V, Fin (outDegree i) // (tr p.1).1 = u ∧ (tr p.1).2 p.2 = w}

instance instFintypeOpenedQuiverHom (V : Type*) [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] (tr : ∀ i : V, V × (Fin (outDegree i) → V)) (u w : V) :
    Fintype (@Quiver.Hom V (openedQuiverOfTrace V tr) u w) :=
  Subtype.fintype _

private lemma edgeTargetSymbols_cast (V : Type*) [Quiver V] [Fintype V]
    [∀ u v : V, Fintype (u ⟶ v)] (α : inDegreeSubgroup V)
    (ρ : ∀ v : V, Equiv.Perm (Fin (outDegree v))) {v a : V} (hv : v = a)
    (k : Fin (outDegree a)) :
    edgeTargetSymbols V α ρ v (k.cast (congrArg outDegree hv.symm)) =
      edgeTargetSymbols V α ρ a k := by
  subst hv; rfl

private def starHomEquiv {V : Type*} [Quiver V] (a b : V) :
    (a ⟶ b) ≃ {s : Quiver.Star a // s.1 = b} where
  toFun f := ⟨⟨b, f⟩, rfl⟩
  invFun s := s.2 ▸ s.1.2
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨w, f⟩, rfl⟩; rfl

private def step7StarEquiv (V : Type*) [Quiver V] [Fintype V]
    [∀ u v : V, Fintype (u ⟶ v)] (ω : GraphProtocolRand V) (a b : V) :
    {s : Quiver.Star a // s.1 = b} ≃
      @Quiver.Hom V (openedQuiverOfTrace V (graphProtocolTrace V ω)) (ω.1.1 a) (ω.1.1 b) :=
  let α := ω.1
  let ρ := ω.2.1
  let β := ω.2.2
  let eStar : Quiver.Star a ≃ Fin (outDegree a) := (starEquivFin a).trans (ρ a).symm
  { toFun := fun s ↦
      let k : Fin (outDegree a) := eStar s.1
      let i : V := β.1.symm a
      let hv : β.1 i = a := β.1.apply_symm_apply a
      let hi : outDegree a = outDegree i := (congrArg outDegree hv.symm).trans (β.2 i)
      ⟨⟨i, k.cast hi⟩,
        congrArg α.1 hv,
        by
          change edgeTargetSymbols V α ρ (β.1 i) ((k.cast hi).cast (β.2 i).symm) = α.1 b
          rw [Fin.cast_cast, edgeTargetSymbols_cast V α ρ hv k, edgeTargetSymbols]
          have hs : (starEquivFin a).symm (ρ a k) = s.1 := by
            change (starEquivFin a).symm (ρ a (((starEquivFin a).trans (ρ a).symm) s.1)) = s.1
            rw [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
          rw [hs, s.2]⟩
    invFun := fun p ↦
      let hv : β.1 p.1.1 = a := α.1.injective p.2.1
      let hi : outDegree p.1.1 = outDegree a := (β.2 p.1.1).symm.trans (congrArg outDegree hv)
      let k : Fin (outDegree a) := p.1.2.cast hi
      ⟨eStar.symm k, by
        have hk : edgeTargetSymbols V α ρ a k = α.1 b := by
          have hcast := edgeTargetSymbols_cast V α ρ hv k
          simp only [k, Fin.cast_cast] at hcast
          exact hcast.symm.trans p.2.2
        rw [edgeTargetSymbols] at hk
        have h1 : ((starEquivFin a).symm (ρ a k)).1 = b := α.1.injective hk
        change (((starEquivFin a).trans (ρ a).symm).symm k).1 = b
        rw [Equiv.symm_trans_apply, Equiv.symm_symm]
        exact h1⟩
    left_inv := fun s ↦ by
      apply Subtype.ext
      dsimp only
      simp only [Fin.cast_cast, Fin.cast_refl, id_eq, Equiv.symm_apply_apply]
    right_inv := fun p ↦ by
      obtain ⟨⟨i, k'⟩, h1, h2⟩ := p
      have hv : β.1 i = a := α.1.injective h1
      have hi : β.1.symm a = i := β.1.symm_apply_eq.mpr hv.symm
      apply Subtype.ext
      dsimp only
      subst hi
      refine Sigma.ext rfl (heq_of_eq ?_)
      dsimp only
      simp only [Equiv.apply_symm_apply, Fin.cast_cast, Fin.cast_refl, id_eq] }

private def step7HomEquiv (V : Type*) [Quiver V] [Fintype V]
    [∀ u v : V, Fintype (u ⟶ v)] (ω : GraphProtocolRand V) (a b : V) :
    (a ⟶ b) ≃
      @Quiver.Hom V (openedQuiverOfTrace V (graphProtocolTrace V ω)) (ω.1.1 a) (ω.1.1 b) :=
  (starHomEquiv a b).trans (step7StarEquiv V ω a b)

/-- At Step (7), the Step (2) permutation `α` is a vertex-level quiver isomorphism from `G` to
the opened graph `G'`. -/
theorem step7_mem_quiverIso₀ (V : Type*) [Quiver V] [Fintype V]
    [∀ u v : V, Fintype (u ⟶ v)] (ω : GraphProtocolRand V) :
    ω.1.1 ∈ @QuiverIso₀ V V ‹Quiver V› (openedQuiverOfTrace V (graphProtocolTrace V ω)) := by
  classical
  exact (@mem_quiverIso₀_iff_card V V ‹Quiver V› (openedQuiverOfTrace V (graphProtocolTrace V ω))
    ‹_› (instFintypeOpenedQuiverHom V (graphProtocolTrace V ω)) ω.1.1).mpr fun a b ↦
    Fintype.card_congr (step7HomEquiv V ω a b)

theorem quiverIso₀_symm {V W : Type*} [Quiver V] [Quiver W] {f : V ≃ W}
    (hf : f ∈ QuiverIso₀ V W) : f.symm ∈ QuiverIso₀ W V := by
  rcases hf with ⟨e, rfl⟩; exact ⟨e.symm, rfl⟩

theorem quiverIso₀_trans {V W X : Type*} [Quiver V] [Quiver W] [Quiver X]
    {f : V ≃ W} {g : W ≃ X} (hf : f ∈ QuiverIso₀ V W) (hg : g ∈ QuiverIso₀ W X) :
    f.trans g ∈ QuiverIso₀ V X := by
  rcases hf with ⟨e₁, rfl⟩; rcases hg with ⟨e₂, rfl⟩; exact ⟨quiverEquivTrans e₁ e₂, rfl⟩

/-- Set of vertex-level quiver isomorphisms from the opened graph `G'` to `G`. -/
abbrev step8IsoSet (V : Type*) [Quiver V] [Fintype V] [∀ u v : V, Fintype (u ⟶ v)]
    (tr : ∀ i : V, V × (Fin (outDegree i) → V)) : Set (V ≃ V) :=
  @QuiverIso₀ V V (openedQuiverOfTrace V tr) ‹Quiver V›

/-- Deterministic Step (8) choice of a vertex-level quiver isomorphism `ψ₀ : G' → G` from the
opened quiver `G' = openedQuiverOfTrace V tr` to `G` (falling back to `1` if none exists). -/
def chooseStep8Iso (V : Type*) [Quiver V] [Fintype V] [∀ u v : V, Fintype (u ⟶ v)]
    (tr : ∀ i : V, V × (Fin (outDegree i) → V)) : V ≃ V := by
  classical
  exact if h : (step8IsoSet V tr).Nonempty then Classical.choose h else 1

theorem chooseStep8Iso_mem_quiverIso₀ (V : Type*) [Quiver V] [Fintype V]
    [∀ u v : V, Fintype (u ⟶ v)] (ω : GraphProtocolRand V) :
    chooseStep8Iso V (graphProtocolTrace V ω) ∈
      @QuiverIso₀ V V (openedQuiverOfTrace V (graphProtocolTrace V ω)) ‹Quiver V› := by
  classical
  have hne : (step8IsoSet V (graphProtocolTrace V ω)).Nonempty :=
    ⟨ω.1.1.symm, @quiverIso₀_symm V V ‹Quiver V›
      (openedQuiverOfTrace V (graphProtocolTrace V ω)) ω.1.1 (step7_mem_quiverIso₀ V ω)⟩
  change chooseStep8Iso V (graphProtocolTrace V ω) ∈ step8IsoSet V (graphProtocolTrace V ω)
  dsimp only [chooseStep8Iso]
  split_ifs
  exact Classical.choose_spec hne

/-- Net vertex automorphism `ψ (trace ω) * α ∈ Aut₀(G)` applied to the input cards in Step (8)
for an arbitrary deterministic Step (8) isomorphism selector `ψ`. -/
def graphProtocolOutPermOf (V : Type*) [Quiver V] [Fintype V] [∀ u v : V, Fintype (u ⟶ v)]
    (ψ : (∀ i : V, V × (Fin (outDegree i) → V)) → V ≃ V)
    (hψ : ∀ ω : GraphProtocolRand V,
      ψ (graphProtocolTrace V ω) ∈ step8IsoSet V (graphProtocolTrace V ω))
    (ω : GraphProtocolRand V) : QuiverAut₀ V :=
  ⟨ψ (graphProtocolTrace V ω) * ω.1.1, by
    change ω.1.1.trans (ψ (graphProtocolTrace V ω)) ∈ QuiverAut₀ V
    exact @quiverIso₀_trans V V V ‹Quiver V›
      (openedQuiverOfTrace V (graphProtocolTrace V ω)) ‹Quiver V› _ _
      (step7_mem_quiverIso₀ V ω) (hψ ω)⟩

/-- Net vertex automorphism `ψ₀ * α ∈ Aut₀(G)` applied to the input cards in Step (8). -/
def graphProtocolOutPerm (V : Type*) [Quiver V] [Fintype V]
    [∀ u v : V, Fintype (u ⟶ v)] (ω : GraphProtocolRand V) : QuiverAut₀ V :=
  graphProtocolOutPermOf V (chooseStep8Iso V) (chooseStep8Iso_mem_quiverIso₀ V) ω

/-- Output card sequence produced in Step (8) from input `x : V → Card` and randomness `ω` under
an arbitrary deterministic Step (8) isomorphism selector `ψ`. -/
def graphProtocolOutCardOf {Card : Type*} (V : Type*) [Quiver V] [Fintype V]
    [∀ u v : V, Fintype (u ⟶ v)]
    (ψ : (∀ i : V, V × (Fin (outDegree i) → V)) → V ≃ V)
    (ω : GraphProtocolRand V) (x : V → Card) : V → Card :=
  permAction (ψ (graphProtocolTrace V ω)) (permAction ω.1.1 x)

/-- Output card sequence produced in Step (8) from input `x : V → Card` and randomness `ω`:
Step (6) sorts piles by their second card `α (β i)` to yield `y = permAction α x`, and
Step (8) permutes `y` by `ψ₀ = chooseStep8Iso V (graphProtocolTrace V ω)`. -/
def graphProtocolOutCard {Card : Type*} (V : Type*) [Quiver V] [Fintype V]
    [∀ u v : V, Fintype (u ⟶ v)] (ω : GraphProtocolRand V) (x : V → Card) : V → Card :=
  graphProtocolOutCardOf V (chooseStep8Iso V) ω x

/-- The output card sequence for selector `ψ` equals
`permAction (graphProtocolOutPermOf V ψ hψ ω).1 x`. -/
theorem graphProtocolOutCardOf_eq_permAction {Card : Type*} (V : Type*) [Quiver V] [Fintype V]
    [∀ u v : V, Fintype (u ⟶ v)]
    (ψ : (∀ i : V, V × (Fin (outDegree i) → V)) → V ≃ V)
    (hψ : ∀ ω : GraphProtocolRand V,
      ψ (graphProtocolTrace V ω) ∈ step8IsoSet V (graphProtocolTrace V ω))
    (ω : GraphProtocolRand V) (x : V → Card) :
    graphProtocolOutCardOf V ψ ω x = permAction (graphProtocolOutPermOf V ψ hψ ω).1 x := by
  rw [graphProtocolOutCardOf, graphProtocolOutPermOf, permAction_mul]

/-- The output card sequence equals `permAction (graphProtocolOutPerm V ω).1 x`. -/
theorem graphProtocolOutCard_eq_permAction {Card : Type*} (V : Type*) [Quiver V] [Fintype V]
    [∀ u v : V, Fintype (u ⟶ v)] (ω : GraphProtocolRand V) (x : V → Card) :
    graphProtocolOutCard V ω x = permAction (graphProtocolOutPerm V ω).1 x :=
  graphProtocolOutCardOf_eq_permAction V (chooseStep8Iso V) (chooseStep8Iso_mem_quiverIso₀ V) ω x

end ProtocolSteps

/-! ### 3. Correctness and security (Subsection 3.3) -/

section CorrectnessAndSecurity

/-- Witness quiver isomorphism underlying an element `g : QuiverAut₀ V`. -/
def autQuiverEquiv {V : Type*} [Quiver V] (g : QuiverAut₀ V) : Quiver.Equiv V V :=
  Classical.choose g.2

lemma autQuiverEquiv_objEquiv {V : Type*} [Quiver V] (g : QuiverAut₀ V) :
    (autQuiverEquiv g).objEquiv = g.1 :=
  Classical.choose_spec g.2

/-- Transport an outgoing star along a vertex equality. -/
def starObjCast {V : Type*} [Quiver V] {u w : V} (h : u = w) :
    Quiver.Star u ≃ Quiver.Star w :=
  h ▸ Equiv.refl _

lemma starObjCast_fst {V : Type*} [Quiver V] {u w : V} (h : u = w)
    (s : Quiver.Star u) : (starObjCast h s).1 = s.1 := by subst h; rfl

/-- Bijection between outgoing-star indices at `v` and at `g v` induced by a quiver
automorphism `g : QuiverAut₀ V`. -/
def starFinEquiv {V : Type*} [Quiver V] [Fintype V] [∀ u v : V, Fintype (u ⟶ v)]
    (g : QuiverAut₀ V) (v : V) : Fin (outDegree v) ≃ Fin (outDegree (g.1 v)) :=
  (starEquivFin v).symm.trans
    (((autQuiverEquiv g).starEquiv v).trans
      ((@starObjCast V ‹Quiver V› _ _
          (congrArg (fun e : V ≃ V ↦ e v) (autQuiverEquiv_objEquiv g))).trans
        (starEquivFin (g.1 v))))

private lemma starFinEquiv_target {V : Type*} [Quiver V] [Fintype V]
    [∀ u v : V, Fintype (u ⟶ v)] (g : QuiverAut₀ V) (v : V) (j : Fin (outDegree v)) :
    ((starEquivFin (g.1 v)).symm (starFinEquiv g v j)).1 =
      g.1 ((starEquivFin v).symm j).1 := by
  conv_lhs => rw [starFinEquiv]
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, starObjCast_fst]
  change (autQuiverEquiv g).objEquiv ((starEquivFin v).symm j).1 = _
  rw [autQuiverEquiv_objEquiv]

/-- Bijection between outgoing-star indices at `g⁻¹ u` and at `u`. -/
def starFinEquivAt {V : Type*} [Quiver V] [Fintype V] [∀ u v : V, Fintype (u ⟶ v)]
    (g : QuiverAut₀ V) (u : V) : Fin (outDegree (g.1.symm u)) ≃ Fin (outDegree u) :=
  (starFinEquiv g (g.1.symm u)).trans
    (finCongr (congrArg outDegree (g.1.apply_symm_apply u)))

lemma outDegree_symm_eq {V : Type*} [Quiver V] [Fintype V] [∀ u v : V, Fintype (u ⟶ v)]
    (g : QuiverAut₀ V) (u : V) : outDegree u = outDegree (g.1.symm u) :=
  (congrArg outDegree (g.1.apply_symm_apply u)).symm.trans
    ((quiverAut₀_le_inDegreeSubgroup_inf_outDegreeSubgroup V g.2).2 (g.1.symm u))

private lemma starFinEquiv_congr_left {V : Type*} [Quiver V] [Fintype V]
    [∀ u v : V, Fintype (u ⟶ v)] (g : QuiverAut₀ V) (ρ : ∀ v : V, Equiv.Perm (Fin (outDegree v)))
    {x v : V} (hx : x = v) (hfx : g.1 x = g.1 v) (j : Fin (outDegree x))
    (k : Fin (outDegree v)) (hj : j = k.cast (congrArg outDegree hx.symm)) :
    (starFinEquiv g v).symm
      (Fin.cast (congrArg outDegree hfx) (starFinEquiv g x (ρ x j))) = ρ v k := by
  subst hx hj; simp only [Fin.cast_refl, id_eq, Equiv.symm_apply_apply]

private lemma starFinEquiv_congr_right {V : Type*} [Quiver V] [Fintype V]
    [∀ u v : V, Fintype (u ⟶ v)] (g : QuiverAut₀ V) (ρ' : ∀ v : V, Equiv.Perm (Fin (outDegree v)))
    {x u : V} (hx : g.1 x = u) (j : Fin (outDegree (g.1 x))) (k : Fin (outDegree u))
    (hj : j = k.cast (congrArg outDegree hx.symm)) :
    Fin.cast (congrArg outDegree hx)
      (starFinEquiv g x ((starFinEquiv g x).symm (ρ' (g.1 x) j))) = ρ' u k := by
  subst hx hj; simp only [Fin.cast_refl, id_eq, Equiv.apply_symm_apply]

/-- Right action of `QuiverAut₀ V` on `GraphProtocolRand V`: sends `(α, ρ, β)` to
`(α * g⁻¹, ρ', g * β)` where `ρ' u` transports local outgoing-edge indices along `g`. -/
def graphProtocolAct (V : Type*) [Quiver V] [Fintype V] [∀ u v : V, Fintype (u ⟶ v)]
    (g : QuiverAut₀ V) : GraphProtocolRand V ≃ GraphProtocolRand V where
  toFun ω :=
    ⟨ω.1 * ⟨g.1⁻¹, (inDegreeSubgroup V).inv_mem
        (quiverAut₀_le_inDegreeSubgroup_inf_outDegreeSubgroup V g.2).1⟩,
      fun u ↦ (finCongr (outDegree_symm_eq g u)).trans
        ((ω.2.1 (g.1.symm u)).trans (starFinEquivAt g u)),
      ⟨g.1, (quiverAut₀_le_inDegreeSubgroup_inf_outDegreeSubgroup V g.2).2⟩ * ω.2.2⟩
  invFun ω' :=
    ⟨ω'.1 * ⟨g.1, (quiverAut₀_le_inDegreeSubgroup_inf_outDegreeSubgroup V g.2).1⟩,
      fun v ↦
        (finCongr ((quiverAut₀_le_inDegreeSubgroup_inf_outDegreeSubgroup V g.2).2 v).symm).trans
          ((ω'.2.1 (g.1 v)).trans (starFinEquiv g v).symm),
      ⟨g.1⁻¹, (outDegreeSubgroup V).inv_mem
        (quiverAut₀_le_inDegreeSubgroup_inf_outDegreeSubgroup V g.2).2⟩ * ω'.2.2⟩
  left_inv ω := by
    rcases ω with ⟨α, ρ, β⟩
    refine Prod.ext (Subtype.ext ?_) (Prod.ext ?_ (Subtype.ext ?_))
    · change (α.1 * g.1⁻¹) * g.1 = α.1; exact inv_mul_cancel_right α.1 g.1
    · funext v; ext k
      simp only [Equiv.trans_apply, finCongr_apply, starFinEquivAt]
      exact congrArg Fin.val (starFinEquiv_congr_left g ρ (g.1.symm_apply_apply v)
        (g.1.apply_symm_apply (g.1 v)) _ k (Fin.cast_cast _ _))
    · change g.1⁻¹ * (g.1 * β.1) = β.1; exact inv_mul_cancel_left g.1 β.1
  right_inv ω' := by
    rcases ω' with ⟨α', ρ', β'⟩
    refine Prod.ext (Subtype.ext ?_) (Prod.ext ?_ (Subtype.ext ?_))
    · change (α'.1 * g.1) * g.1⁻¹ = α'.1; exact mul_inv_cancel_right α'.1 g.1
    · funext u; ext k
      simp only [Equiv.trans_apply, finCongr_apply, starFinEquivAt]
      exact congrArg Fin.val
        (starFinEquiv_congr_right g ρ' (g.1.apply_symm_apply u) _ k (Fin.cast_cast _ _))
    · change g.1 * (g.1⁻¹ * β'.1) = β'.1; exact mul_inv_cancel_left g.1 β'.1

private lemma starFinEquiv_congr_apply {V : Type*} [Quiver V] [Fintype V]
    [∀ u v : V, Fintype (u ⟶ v)] (g : QuiverAut₀ V) (ρ : ∀ v : V, Equiv.Perm (Fin (outDegree v)))
    {x v : V} (hx : x = v) (hfx : g.1 x = g.1 v)
    (h₁ : outDegree v = outDegree (g.1 v)) (h₂ : outDegree (g.1 v) = outDegree x)
    (k : Fin (outDegree v)) :
    Fin.cast (congrArg outDegree hfx) (starFinEquiv g x (ρ x ((k.cast h₁).cast h₂))) =
      starFinEquiv g v (ρ v k) := by
  subst hx; simp only [Fin.cast_cast, Fin.cast_refl, id_eq]

private lemma edgeTargetSymbols_act {V : Type*} [Quiver V] [Fintype V]
    [∀ u v : V, Fintype (u ⟶ v)] (g : QuiverAut₀ V) (α : inDegreeSubgroup V)
    (ρ : ∀ v : V, Equiv.Perm (Fin (outDegree v))) (v : V) (k : Fin (outDegree v)) :
    edgeTargetSymbols V
      (α * ⟨g.1⁻¹, (inDegreeSubgroup V).inv_mem
        (quiverAut₀_le_inDegreeSubgroup_inf_outDegreeSubgroup V g.2).1⟩)
      (fun u ↦ (finCongr (outDegree_symm_eq g u)).trans
        ((ρ (g.1.symm u)).trans (starFinEquivAt g u)))
      (g.1 v)
      (k.cast ((quiverAut₀_le_inDegreeSubgroup_inf_outDegreeSubgroup V g.2).2 v).symm) =
    edgeTargetSymbols V α ρ v k := by
  simp only [edgeTargetSymbols, Subgroup.coe_mul, Equiv.Perm.coe_mul,
    Function.comp_apply, Equiv.Perm.inv_def, Equiv.trans_apply, finCongr_apply, starFinEquivAt]
  rw [starFinEquiv_congr_apply g ρ (g.1.symm_apply_apply v) (g.1.apply_symm_apply (g.1 v)) _ _ k,
    starFinEquiv_target, g.1.symm_apply_apply]

/-- The visible opened-card trace at Step (6) is invariant under `graphProtocolAct`. -/
theorem graphProtocolTrace_act (V : Type*) [Quiver V] [Fintype V] [∀ u v : V, Fintype (u ⟶ v)]
    (g : QuiverAut₀ V) (ω : GraphProtocolRand V) :
    graphProtocolTrace V (graphProtocolAct V g ω) = graphProtocolTrace V ω := by
  funext i
  rcases ω with ⟨α, ρ, β⟩
  refine Prod.ext ?_ ?_
  · change α.1 (g.1.symm (g.1 (β.1 i))) = α.1 (β.1 i); simp
  · funext k
    dsimp only [graphProtocolTrace, graphProtocolAct]
    have hcast :
        (k.cast (outDegreeSubgroup V |>.mul_mem
          (quiverAut₀_le_inDegreeSubgroup_inf_outDegreeSubgroup V g.2).2 β.2 i).symm) =
        (k.cast (β.2 i).symm).cast
          ((quiverAut₀_le_inDegreeSubgroup_inf_outDegreeSubgroup V g.2).2 (β.1 i)).symm := by
      simp [Fin.cast_cast]
    rw [hcast]
    exact edgeTargetSymbols_act g α ρ (β.1 i) (k.cast (β.2 i).symm)

/-- For any valid Step (8) selector `ψ`, the output automorphism in `QuiverAut₀ V` is
right-equivariant under `graphProtocolAct`. -/
theorem graphProtocolOutPermOf_act (V : Type*) [Quiver V] [Fintype V] [∀ u v : V, Fintype (u ⟶ v)]
    (ψ : (∀ i : V, V × (Fin (outDegree i) → V)) → V ≃ V)
    (hψ : ∀ ω : GraphProtocolRand V,
      ψ (graphProtocolTrace V ω) ∈ step8IsoSet V (graphProtocolTrace V ω))
    (g : QuiverAut₀ V) (ω : GraphProtocolRand V) :
    graphProtocolOutPermOf V ψ hψ (graphProtocolAct V g ω) =
      graphProtocolOutPermOf V ψ hψ ω * g⁻¹ := by
  apply Subtype.ext
  change ψ (graphProtocolTrace V (graphProtocolAct V g ω)) * (ω.1.1 * g.1⁻¹) =
    (ψ (graphProtocolTrace V ω) * ω.1.1) * g.1⁻¹
  rw [graphProtocolTrace_act, mul_assoc]

/-- The output automorphism in `QuiverAut₀ V` is right-equivariant under `graphProtocolAct`. -/
theorem graphProtocolOutPerm_act (V : Type*) [Quiver V] [Fintype V] [∀ u v : V, Fintype (u ⟶ v)]
    (g : QuiverAut₀ V) (ω : GraphProtocolRand V) :
    graphProtocolOutPerm V (graphProtocolAct V g ω) = graphProtocolOutPerm V ω * g⁻¹ :=
  graphProtocolOutPermOf_act V (chooseStep8Iso V) (chooseStep8Iso_mem_quiverIso₀ V) g ω

/-- Correctness of the `2n + m`-card graph shuffle protocol for an arbitrary valid Step (8)
isomorphism selector `ψ`: the induced output permutation distribution equals `graphShufflePMF V`. -/
theorem graphProtocol_isCorrect_of_selector (V : Type*) [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)]
    (ψ : (∀ i : V, V × (Fin (outDegree i) → V)) → V ≃ V)
    (hψ : ∀ ω : GraphProtocolRand V,
      ψ (graphProtocolTrace V ω) ∈ step8IsoSet V (graphProtocolTrace V ω)) :
    IsCorrectProtocol (graphProtocolPMF V) (fun ω ↦ (graphProtocolOutPermOf V ψ hψ ω).1) := by
  rw [graphProtocolPMF]
  exact (isCorrect_and_isSecure_of_trace_equivariant (graphProtocolTrace V)
    (graphProtocolOutPermOf V ψ hψ) (graphProtocolAct V)
    (graphProtocolTrace_act V) (graphProtocolOutPermOf_act V ψ hψ)).1

/-- Security of the `2n + m`-card graph shuffle protocol for an arbitrary valid Step (8)
isomorphism selector `ψ`: the output permutation and the visible opened-card trace at Step (6)
are stochastically independent. -/
theorem graphProtocol_isSecure_of_selector (V : Type*) [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)]
    (ψ : (∀ i : V, V × (Fin (outDegree i) → V)) → V ≃ V)
    (hψ : ∀ ω : GraphProtocolRand V,
      ψ (graphProtocolTrace V ω) ∈ step8IsoSet V (graphProtocolTrace V ω)) :
    IsSecureProtocol (graphProtocolPMF V) (fun ω ↦ (graphProtocolOutPermOf V ψ hψ ω).1)
      (graphProtocolTrace V) := by
  rw [graphProtocolPMF]
  exact (isCorrect_and_isSecure_of_trace_equivariant (graphProtocolTrace V)
    (graphProtocolOutPermOf V ψ hψ) (graphProtocolAct V)
    (graphProtocolTrace_act V) (graphProtocolOutPermOf_act V ψ hψ)).2

/-- Measure-theoretic `ProbabilityTheory.IndepFun` security corollary for the graph shuffle
protocol under an arbitrary valid Step (8) isomorphism selector `ψ`. -/
theorem graphProtocol_indepFun_of_selector (V : Type*) [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)]
    (ψ : (∀ i : V, V × (Fin (outDegree i) → V)) → V ≃ V)
    (hψ : ∀ ω : GraphProtocolRand V,
      ψ (graphProtocolTrace V ω) ∈ step8IsoSet V (graphProtocolTrace V ω))
    [MeasurableSpace (GraphProtocolRand V)] [MeasurableSingletonClass (GraphProtocolRand V)]
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    [MeasurableSpace (∀ i : V, V × (Fin (outDegree i) → V))]
    [MeasurableSingletonClass (∀ i : V, V × (Fin (outDegree i) → V))] :
    ProbabilityTheory.IndepFun (fun ω ↦ (graphProtocolOutPermOf V ψ hψ ω).1)
      (graphProtocolTrace V) (graphProtocolPMF V).toMeasure := by
  classical
  exact (isSecureProtocol_iff_indepFun _ _ _).mp
    (graphProtocol_isSecure_of_selector V ψ hψ)

/-- Correctness of the `2n + m`-card graph shuffle protocol: the induced output permutation
distribution equals `graphShufflePMF V` (the uniform distribution on `QuiverAut₀ V`). -/
theorem graphProtocol_isCorrect (V : Type*) [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] :
    IsCorrectProtocol (graphProtocolPMF V) (fun ω ↦ (graphProtocolOutPerm V ω).1) :=
  graphProtocol_isCorrect_of_selector V (chooseStep8Iso V) (chooseStep8Iso_mem_quiverIso₀ V)

/-- Security of the `2n + m`-card graph shuffle protocol: the output permutation and the
visible opened-card trace at Step (6) are stochastically independent. -/
theorem graphProtocol_isSecure (V : Type*) [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] :
    IsSecureProtocol (graphProtocolPMF V) (fun ω ↦ (graphProtocolOutPerm V ω).1)
      (graphProtocolTrace V) :=
  graphProtocol_isSecure_of_selector V (chooseStep8Iso V) (chooseStep8Iso_mem_quiverIso₀ V)

/-- Measure-theoretic `ProbabilityTheory.IndepFun` security corollary for the graph shuffle
protocol. -/
theorem graphProtocol_indepFun (V : Type*) [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)]
    [MeasurableSpace (GraphProtocolRand V)] [MeasurableSingletonClass (GraphProtocolRand V)]
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    [MeasurableSpace (∀ i : V, V × (Fin (outDegree i) → V))]
    [MeasurableSingletonClass (∀ i : V, V × (Fin (outDegree i) → V))] :
    ProbabilityTheory.IndepFun (fun ω ↦ (graphProtocolOutPerm V ω).1)
      (graphProtocolTrace V) (graphProtocolPMF V).toMeasure :=
  graphProtocol_indepFun_of_selector V (chooseStep8Iso V) (chooseStep8Iso_mem_quiverIso₀ V)

end CorrectnessAndSecurity

end Papers.arxiv_2205_04774
