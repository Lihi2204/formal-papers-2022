module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Cros, Pierre-Olivier Amblard,
   Christophe Prieur, Jean-François Da Rocha, "Conic Frameworks Infinitesimal Rigidity",
   arXiv:2207.03310 (arXiv:2207.03310v1), https://arxiv.org/abs/2207.03310. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2207_03310.Decomposition

/-!
# Necessary Condition (Implication I.2) and Decomposition Theorem (Theorem 4.2)

Formalizes the minimal sub-conic reduction, Implication I.2 (every conic graph rigid in
$\mathbb{R}^d$, $d \ge 2$, decomposes as $C = G \cup H$ with $G$ rigid in $\mathbb{R}^d$ and $H$
connected), and Theorem 4.2 (complete decomposition characterization of multidimensional conic
rigidity) of Cros, Amblard, Prieur, and Da Rocha, *Conic Frameworks Infinitesimal Rigidity*
(`arXiv:2207.03310v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2207.03310».exists_isSubconicOf_isMinimallyRigidIn`: WLOG reduction from a
  rigid conic graph to a minimally rigid sub-conic graph (L848).
* `Papers.«arxiv-2207.03310».exists_isConicDecomposition_of_isRigidIn`: Implication I.2.
* `Papers.«arxiv-2207.03310».isRigidIn_iff_exists_isConicDecomposition`: Theorem 4.2.

## Source correspondence

* `article.tex` (`arXiv:2207.03310v1`):
  - Implication I.2 (`\label{it: Direct sense}`, L524 & L847–852):
    `exists_isSubconicOf_isMinimallyRigidIn`, `exists_isConicDecomposition_of_isRigidIn`.
  - Theorem 4.2 (`\label{the: Decomposition of conic rigid graph}`, L429–432):
    `isRigidIn_iff_exists_isConicDecomposition`.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2207_03310

section ImplicationI2AndTheorem42

private lemma isSubconicOf_toConicGraph_of_le {V : Type*} {Γ₁ Γ₂ : Digraph V}
    (hle : Γ₁ ≤ Γ₂) :
    (toConicGraph Γ₁).IsSubconicOf (toConicGraph Γ₂) := by
  rw [ConicGraph.isSubconicOf_iff]
  refine ⟨?_, ?_⟩
  · intro u w h
    rw [toConicGraph_doubleGraph, Digraph.toSimpleGraphStrict] at h ⊢
    exact ⟨h.1, hle h.2.1, hle h.2.2⟩
  · intro u w h
    rw [toConicGraph_sup_eq_inclusive Γ₁, Digraph.toSimpleGraphInclusive,
      SimpleGraph.fromRel_adj] at h
    rw [toConicGraph_sup_eq_inclusive Γ₂, Digraph.toSimpleGraphInclusive,
      SimpleGraph.fromRel_adj]
    exact ⟨h.1, h.2.imp (@hle u w) (@hle w u)⟩

private lemma isMinimallyRigidIn_of_isConicInfinitesimallyRigid_reduce {V : Type*} [Fintype V]
    {d : ℕ} (hd : 2 ≤ d) :
    ∀ (n : ℕ) (Γ : Digraph V) (p : V → EuclideanSpace ℝ (Fin d) × ℝ),
      Γ.IsLoopless → IsGenericConicConfig p → IsConicInfinitesimallyRigid Γ p →
      Nat.card {e : V × V // Γ.Adj e.1 e.2} ≤ n →
      ∃ Γ₀ : Digraph V, Γ₀ ≤ Γ ∧ (toConicGraph Γ₀).IsMinimallyRigidIn d := by
  classical
  intro n
  induction n with
  | zero =>
    intro Γ p hloop hp hrig hcard
    have hempty : IsEmpty {e : V × V // Γ.Adj e.1 e.2} := by
      let _ : Fintype {e : V × V // Γ.Adj e.1 e.2} := Subtype.fintype _
      rw [Nat.card_eq_fintype_card, Nat.le_zero] at hcard
      exact Fintype.card_eq_zero_iff.mp hcard
    have hli : LinearIndependent ℝ (conicRigidityMatrix Γ p).row :=
      linearIndependent_empty_type
    refine ⟨Γ, le_rfl, (ConicGraph.isMinimallyRigidIn_iff).mpr ⟨?_, ?_⟩⟩
    · exact (ConicGraph.isIndependentIn_iff_exists hd (toConicGraph Γ)).mpr
        ⟨Γ, p, hloop, rfl, hp, hli⟩
    · rw [← natCard_arcs_eq_edgeCount_toConicGraph hloop,
        ← (linearIndependent_row_iff_rank_eq_natCard (conicRigidityMatrix Γ p)).mp hli]
      exact isConicInfinitesimallyRigid_iff.mp hrig
  | succ n ih =>
    intro Γ p hloop hp hrig hcard
    let _ : Fintype {e : V × V // Γ.Adj e.1 e.2} := Subtype.fintype _
    by_cases hli : LinearIndependent ℝ (conicRigidityMatrix Γ p).row
    · refine ⟨Γ, le_rfl, (ConicGraph.isMinimallyRigidIn_iff).mpr ⟨?_, ?_⟩⟩
      · exact (ConicGraph.isIndependentIn_iff_exists hd (toConicGraph Γ)).mpr
          ⟨Γ, p, hloop, rfl, hp, hli⟩
      · rw [← natCard_arcs_eq_edgeCount_toConicGraph hloop,
          ← (linearIndependent_row_iff_rank_eq_natCard (conicRigidityMatrix Γ p)).mp hli]
        exact isConicInfinitesimallyRigid_iff.mp hrig
    · rw [Fintype.linearIndependent_iff] at hli
      push Not at hli
      obtain ⟨c, hc_sum, a₀, hc_ne⟩ := hli
      let Γ' : Digraph V := ⟨fun u w ↦ Γ.Adj u w ∧ (u, w) ≠ a₀.1⟩
      have hΓ'_le : Γ' ≤ Γ := fun _ _ h ↦ h.1
      have hloop' : Γ'.IsLoopless := hloop.anti hΓ'_le
      have hker' : LinearMap.ker (conicRigidityMap Γ' p) = trivialConicVelocitySubmodule p := by
        refine le_antisymm ?_ (trivialConicVelocitySubmodule_le_ker Γ' p)
        intro q hq
        rw [← isConicInfinitesimallyRigid_iff_ker_eq.mp hrig, LinearMap.mem_ker]
        ext ⟨⟨u, w⟩, huw⟩
        by_cases heq : (u, w) = a₀.1
        · have hdot : ∀ a : {e : V × V // Γ.Adj e.1 e.2},
              (conicRigidityMatrix Γ p).row a ⬝ᵥ stackConicVelocityEquiv q =
                conicRigidityMap Γ p q a := fun a ↦ by
            rw [Matrix.row_def]
            exact congrFun (conicRigidityMatrix_mulVec_stack Γ p q) a
          have hsum_dot : ∑ a : {e : V × V // Γ.Adj e.1 e.2},
              c a * conicRigidityMap Γ p q a = 0 := by
            have h0 := congrArg (fun v ↦ v ⬝ᵥ stackConicVelocityEquiv q) hc_sum
            simpa only [sum_dotProduct, smul_dotProduct, zero_dotProduct, hdot, smul_eq_mul]
              using h0
          have ha₀_eq : (⟨(u, w), huw⟩ : {e : V × V // Γ.Adj e.1 e.2}) = a₀ := Subtype.ext heq
          have hsingle : ∑ a : {e : V × V // Γ.Adj e.1 e.2},
              c a * conicRigidityMap Γ p q a = c a₀ * conicRigidityMap Γ p q a₀ := by
            refine Finset.sum_eq_single a₀ (fun a _ hne ↦ ?_)
              (fun hm ↦ (hm (Finset.mem_univ _)).elim)
            have hne' : a.1 ≠ a₀.1 := fun h ↦ hne (Subtype.ext h)
            have h0' : conicRigidityMap Γ' p q ⟨a.1, a.2, hne'⟩ = 0 :=
              congrFun (LinearMap.mem_ker.mp hq) ⟨a.1, a.2, hne'⟩
            have h_eq : conicRigidityMap Γ p q a = conicRigidityMap Γ' p q ⟨a.1, a.2, hne'⟩ := by
              rw [conicRigidityMap_apply, conicRigidityMap_apply]
            rw [h_eq, h0', mul_zero]
          rw [hsingle, mul_eq_zero] at hsum_dot
          change conicRigidityMap Γ p q ⟨(u, w), huw⟩ = 0
          rw [ha₀_eq]
          exact hsum_dot.resolve_left hc_ne
        · have h0' : conicRigidityMap Γ' p q ⟨(u, w), huw, heq⟩ = 0 :=
            congrFun (LinearMap.mem_ker.mp hq) ⟨(u, w), huw, heq⟩
          rw [conicRigidityMap_apply] at h0' ⊢
          exact h0'
      have hrig' : IsConicInfinitesimallyRigid Γ' p :=
        isConicInfinitesimallyRigid_iff_ker_eq.mpr hker'
      let _ : Fintype {e : V × V // Γ'.Adj e.1 e.2} := Subtype.fintype _
      let S := Finset.univ.filter fun e : V × V ↦ Γ.Adj e.1 e.2
      let S' := Finset.univ.filter fun e : V × V ↦ Γ'.Adj e.1 e.2
      have hcard_lt : Nat.card {e : V × V // Γ'.Adj e.1 e.2} <
          Nat.card {e : V × V // Γ.Adj e.1 e.2} := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          Fintype.card_of_subtype S (fun _ ↦ Finset.mem_filter_univ _),
          Fintype.card_of_subtype S' (fun _ ↦ Finset.mem_filter_univ _)]
        refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hle ↦ ?_⟩
        · simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact hx.1
        · have ha_mem : a₀.1 ∈ S := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact a₀.2
          have ha_mem' := hle ha_mem
          simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at ha_mem'
          exact ha_mem'.2 rfl
      obtain ⟨Γ₀, hΓ₀_le, hmin₀⟩ :=
        ih Γ' p hloop' hp hrig' (Nat.le_of_lt_succ (lt_of_lt_of_le hcard_lt hcard))
      exact ⟨Γ₀, hΓ₀_le.trans hΓ'_le, hmin₀⟩

/-- Every rigid conic graph in $\mathbb{R}^d$ ($d \ge 2$) contains a minimally rigid sub-conic
graph in $\mathbb{R}^d$ (L848). -/
theorem exists_isSubconicOf_isMinimallyRigidIn {V : Type*} [Fintype V] {d : ℕ}
    (hd : 2 ≤ d) {C : ConicGraph V} (hC : C.IsRigidIn d) :
    ∃ C₀ : ConicGraph V, C₀.IsSubconicOf C ∧ C₀.IsMinimallyRigidIn d := by
  classical
  obtain ⟨Γ, p, hloop, hΓ, hp, hrig⟩ := (ConicGraph.isRigidIn_iff_exists hd C).mp hC
  obtain ⟨Γ₀, hle, hmin₀⟩ :=
    isMinimallyRigidIn_of_isConicInfinitesimallyRigid_reduce hd
      (Nat.card {e : V × V // Γ.Adj e.1 e.2}) Γ p hloop hp hrig le_rfl
  exact ⟨toConicGraph Γ₀, hΓ ▸ isSubconicOf_toConicGraph_of_le hle, hmin₀⟩

private lemma exists_isConicDecomposition_connected_of_isMinimallyRigidIn {V : Type*} [Fintype V]
    [Nonempty V] {d : ℕ} {C : ConicGraph V} (hmin : C.IsMinimallyRigidIn d) :
    ∃ G H : SimpleGraph V,
      IsConicDecomposition C G H ∧ G.IsMinimallyRigidGraph d ∧ H.Connected := by
  classical
  suffices ∀ (m : ℕ) (G H : SimpleGraph V),
      IsConicDecomposition C G H → G.IsMinimallyRigidGraph d →
      Nat.card H.ConnectedComponent ≤ m + 1 →
      ∃ G' H' : SimpleGraph V,
        IsConicDecomposition C G' H' ∧ G'.IsMinimallyRigidGraph d ∧ H'.Connected by
    obtain ⟨G, H, hdec, hG⟩ := exists_isConicDecomposition_isMinimallyRigidGraph C hmin
    have hpos : 1 ≤ Nat.card H.ConnectedComponent := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_pos
    exact this (Nat.card H.ConnectedComponent - 1) G H hdec hG (by omega)
  intro m
  induction m with
  | zero =>
    intro G H hdec hG hle
    refine ⟨G, H, hdec, hG, ?_⟩
    rw [Nat.card_eq_fintype_card] at hle
    have hpos : 1 ≤ Fintype.card H.ConnectedComponent := Fintype.card_pos
    have hcard : Fintype.card H.ConnectedComponent = 1 := by omega
    rw [Fintype.card_eq_one_iff] at hcard
    obtain ⟨c, hc⟩ := hcard
    exact ⟨fun u w ↦ SimpleGraph.ConnectedComponent.eq.mp ((hc _).trans (hc _).symm)⟩
  | succ m ih =>
    intro G H hdec hG hle
    by_cases hcomp : Nat.card H.ConnectedComponent ≤ m + 1
    · exact ih G H hdec hG hcomp
    · obtain ⟨G', H', hdec', hG', hpred⟩ :=
        exists_isConicDecomposition_connected_pred hdec hmin hG (by omega)
      exact ih G' H' hdec' hG' (by omega)

/-- Implication I.2 (`\label{it: Direct sense}`, `article.tex` L524 & L847–852): for $d \ge 2$,
if a conic graph $C$ on a nonempty finite vertex set is rigid in $\mathbb{R}^d$, then there exists
a decomposition $(G, H)$ of $C$ such that $G$ is rigid in $\mathbb{R}^d$ and $H$ is connected. -/
theorem exists_isConicDecomposition_of_isRigidIn {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}
    (hd : 2 ≤ d) {C : ConicGraph V} (hC : C.IsRigidIn d) :
    ∃ G H : SimpleGraph V, IsConicDecomposition C G H ∧ G.IsRigidGraph d ∧ H.Connected := by
  obtain ⟨C₀, hsub, hmin₀⟩ := exists_isSubconicOf_isMinimallyRigidIn hd hC
  obtain ⟨G₀, H₀, hdec₀, hG₀, hH₀⟩ :=
    exists_isConicDecomposition_connected_of_isMinimallyRigidIn hmin₀
  rw [ConicGraph.isSubconicOf_iff] at hsub
  let G : SimpleGraph V := G₀ ⊔ C.doubleGraph
  let H : SimpleGraph V := H₀ ⊔ C.doubleGraph ⊔ (C.simpleGraph \ (G₀ ⊔ H₀))
  have hdec : IsConicDecomposition C G H := by
    have hdisj : ∀ u w : V, ¬ (C.simpleGraph.Adj u w ∧ C.doubleGraph.Adj u w) :=
      fun u w ⟨hs, hd'⟩ ↦ SimpleGraph.disjoint_left.mp C.disjoint u w hs hd'
    have hsup₀ : (C₀.simpleGraph ⊔ C₀.doubleGraph) = G₀ ⊔ H₀ := by
      rw [← isConicDecomposition_iff.mp hdec₀]
      ext a b
      simp only [ConicGraph.ofUnion_simpleGraph, ConicGraph.ofUnion_doubleGraph,
        SimpleGraph.sup_adj, SimpleGraph.sdiff_adj, SimpleGraph.inf_adj]
      tauto
    have hinc₀ : ∀ u w : V, (G₀ ⊔ H₀).Adj u w →
        C.simpleGraph.Adj u w ∨ C.doubleGraph.Adj u w := fun u w h ↦
      hsub.2 (by rw [hsup₀]; exact h)
    have hdoub₀ : ∀ u w : V, G₀.Adj u w → H₀.Adj u w → C.doubleGraph.Adj u w := by
      intro u w hg hh
      have h' : C₀.doubleGraph.Adj u w := by
        rw [← isConicDecomposition_iff.mp hdec₀, ConicGraph.ofUnion_doubleGraph,
          SimpleGraph.inf_adj]
        exact ⟨hg, hh⟩
      exact hsub.1 h'
    rw [isConicDecomposition_iff]
    ext u w
    · simp only [ConicGraph.ofUnion_simpleGraph, SimpleGraph.sdiff_adj, SimpleGraph.sup_adj, G, H]
      by_cases hg₀ : G₀.Adj u w <;> by_cases hh₀ : H₀.Adj u w <;>
        by_cases hds : C.simpleGraph.Adj u w <;> by_cases hdd : C.doubleGraph.Adj u w
      · exact absurd ⟨hds, hdd⟩ (hdisj u w)
      · exact absurd (hdoub₀ u w hg₀ hh₀) hdd
      · simp [hg₀, hh₀, hds, hdd]
      · exact absurd (hdoub₀ u w hg₀ hh₀) hdd
      · exact absurd ⟨hds, hdd⟩ (hdisj u w)
      · simp [hg₀, hh₀, hds, hdd]
      · simp [hg₀, hh₀, hds, hdd]
      · exact absurd (hinc₀ u w (.inl hg₀)) (fun h ↦ h.elim hds hdd)
      · exact absurd ⟨hds, hdd⟩ (hdisj u w)
      · simp [hg₀, hh₀, hds, hdd]
      · simp [hg₀, hh₀, hds, hdd]
      · exact absurd (hinc₀ u w (.inr hh₀)) (fun h ↦ h.elim hds hdd)
      · exact absurd ⟨hds, hdd⟩ (hdisj u w)
      · simp [hg₀, hh₀, hds, hdd]
      · simp [hg₀, hh₀, hds, hdd]
      · simp [hg₀, hh₀, hds, hdd]
    · simp only [ConicGraph.ofUnion_doubleGraph, SimpleGraph.inf_adj, SimpleGraph.sup_adj,
        SimpleGraph.sdiff_adj, G, H]
      by_cases hg₀ : G₀.Adj u w <;> by_cases hh₀ : H₀.Adj u w <;>
        by_cases hds : C.simpleGraph.Adj u w <;> by_cases hdd : C.doubleGraph.Adj u w
      · exact absurd ⟨hds, hdd⟩ (hdisj u w)
      · exact absurd (hdoub₀ u w hg₀ hh₀) hdd
      · simp [hg₀, hh₀, hds, hdd]
      · exact absurd (hdoub₀ u w hg₀ hh₀) hdd
      · exact absurd ⟨hds, hdd⟩ (hdisj u w)
      · simp [hg₀, hh₀, hds, hdd]
      · simp [hg₀, hh₀, hds, hdd]
      · exact absurd (hinc₀ u w (.inl hg₀)) (fun h ↦ h.elim hds hdd)
      · exact absurd ⟨hds, hdd⟩ (hdisj u w)
      · simp [hg₀, hh₀, hds, hdd]
      · simp [hg₀, hh₀, hds, hdd]
      · exact absurd (hinc₀ u w (.inr hh₀)) (fun h ↦ h.elim hds hdd)
      · exact absurd ⟨hds, hdd⟩ (hdisj u w)
      · simp [hg₀, hh₀, hds, hdd]
      · simp [hg₀, hh₀, hds, hdd]
      · simp [hg₀, hh₀, hds, hdd]
  exact ⟨G, H, hdec, hG₀.isRigidGraph.mono (le_sup_left : G₀ ≤ G),
    hH₀.mono ((le_sup_left : H₀ ≤ H₀ ⊔ C.doubleGraph).trans le_sup_left)⟩

/-- Theorem 4.2 (`\label{the: Decomposition of conic rigid graph}`, `article.tex` L429–432): for
$d \ge 2$, a conic graph $C$ on a nonempty finite vertex set is rigid in $\mathbb{R}^d$ if and only
if there exists a decomposition $(G, H)$ of $C$ such that $G$ is rigid in $\mathbb{R}^d$ and $H$ is
connected. -/
theorem isRigidIn_iff_exists_isConicDecomposition {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}
    (hd : 2 ≤ d) (C : ConicGraph V) :
    C.IsRigidIn d ↔
      ∃ G H : SimpleGraph V, IsConicDecomposition C G H ∧ G.IsRigidGraph d ∧ H.Connected := by
  refine ⟨exists_isConicDecomposition_of_isRigidIn hd, ?_⟩
  rintro ⟨G, H, hdec, hG, hH⟩
  rw [← isConicDecomposition_iff.mp hdec]
  exact isRigidIn_ofUnion_of_isRigidGraph_of_connected hd hG hH

end ImplicationI2AndTheorem42

end Papers.arxiv_2207_03310
