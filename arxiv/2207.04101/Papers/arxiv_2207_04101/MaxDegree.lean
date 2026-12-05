module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akbar Ali, Abeer M. Albalahi, Abdulaziz M.
   Alanazi, Akhlaq A. Bhatti, Amjad E. Hamza, "On the Maximum Sigma Index of k-Cyclic Graphs",
   arXiv:2207.04101, https://arxiv.org/abs/2207.04101. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_04101.Defs
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Maximum Degree of Sigma-Extremal Connected $k$-Cyclic Graphs

Proves Lemma 2 of Ali, Albalahi, Alanazi, Bhatti, and Hamza,
*On the Maximum Sigma Index of $k$-Cyclic Graphs* (`arXiv:2207.04101`):
every connected $k$-cyclic graph of order $n$ attaining the maximum $\sigma$-irregularity
has maximum degree $n - 1$.

The proof uses a unified edge-shifting operation `shiftEdges G x y M` that transfers edges
incident to `y` (for vertices in `M`) to a maximum-degree vertex `x`, preserving connectivity
and edge count while strictly increasing $\sigma(G)$ across three structural cases.
All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2207_04101

open SimpleGraph Finset

section EdgeShift

variable {V : Type*}

/-- Edge-shifting transformation: given a simple graph `G`, vertices `x, y`, and a finset `M`,
`shiftEdges G x y M` deletes all edges `{y, u}` with `u ∈ M` and adds all edges `{x, u}` with
`u ∈ M` (excluding any self-loop at `x`). -/
def shiftEdges (G : SimpleGraph V) (x y : V) (M : Finset V) : SimpleGraph V where
  Adj a b :=
    (G.Adj a b ∧ ¬((a = y ∧ b ∈ M) ∨ (b = y ∧ a ∈ M))) ∨
    (a = x ∧ b ∈ M ∧ b ≠ x) ∨ (b = x ∧ a ∈ M ∧ a ≠ x)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨hab, hnot⟩ | h1 | h2
    · exact Or.inl ⟨hab.symm, fun h => hnot h.symm⟩
    · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl h2)⟩
  loopless := ⟨fun a h => by
    rcases h with ⟨haa, _⟩ | ⟨rfl, _, hne⟩ | ⟨rfl, _, hne⟩
    · exact G.loopless.irrefl a haa
    · exact hne rfl
    · exact hne rfl⟩

@[simp]
theorem shiftEdges_adj (G : SimpleGraph V) (x y : V) (M : Finset V) (a b : V) :
    (shiftEdges G x y M).Adj a b ↔
      (G.Adj a b ∧ ¬((a = y ∧ b ∈ M) ∨ (b = y ∧ a ∈ M))) ∨
      (a = x ∧ b ∈ M ∧ b ≠ x) ∨ (b = x ∧ a ∈ M ∧ a ≠ x) :=
  Iff.rfl

instance instDecidableRelShiftEdgesAdj [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) (M : Finset V) : DecidableRel (shiftEdges G x y M).Adj :=
  fun a b => decidable_of_iff _ (shiftEdges_adj G x y M a b).symm

private lemma shiftEdges_adj_x_iff {G : SimpleGraph V} {x y : V} {M : Finset V}
    (hxy : x ≠ y) (hM : ∀ u ∈ M, G.Adj y u ∧ u ≠ x ∧ ¬G.Adj x u) (b : V) :
    (shiftEdges G x y M).Adj x b ↔ G.Adj x b ∨ b ∈ M := by
  rw [shiftEdges_adj]
  constructor
  · rintro (⟨h, _⟩ | ⟨_, hb, _⟩ | ⟨_, hx, hne⟩)
    · exact Or.inl h
    · exact Or.inr hb
    · exact False.elim (hne rfl)
  · rintro (h | hb)
    · refine Or.inl ⟨h, ?_⟩
      rintro (⟨h1, _⟩ | ⟨_, hx⟩)
      · exact hxy h1
      · exact (hM x hx).2.1 rfl
    · exact Or.inr (Or.inl ⟨rfl, hb, (hM b hb).2.1⟩)

private lemma shiftEdges_adj_y_iff {G : SimpleGraph V} {x y : V} {M : Finset V}
    (hxy : x ≠ y) (hM : ∀ u ∈ M, G.Adj y u ∧ u ≠ x ∧ ¬G.Adj x u) (b : V) :
    (shiftEdges G x y M).Adj y b ↔ G.Adj y b ∧ b ∉ M := by
  rw [shiftEdges_adj]
  have hyM : y ∉ M := fun hy => G.loopless.irrefl y (hM y hy).1
  constructor
  · rintro (⟨h, hnot⟩ | ⟨h1, _, _⟩ | ⟨_, hy, _⟩)
    · exact ⟨h, fun hb => hnot (Or.inl ⟨rfl, hb⟩)⟩
    · exact False.elim (hxy h1.symm)
    · exact False.elim (hyM hy)
  · rintro ⟨h, hb⟩
    refine Or.inl ⟨h, ?_⟩
    rintro (⟨_, h1⟩ | ⟨_, h2⟩)
    · exact hb h1
    · exact hyM h2

private lemma shiftEdges_adj_other_iff [DecidableEq V] {G : SimpleGraph V} {x y : V}
    {M : Finset V} (hM : ∀ u ∈ M, G.Adj y u ∧ u ≠ x ∧ ¬G.Adj x u) {z : V}
    (hzx : z ≠ x) (hzy : z ≠ y) (b : V) :
    (shiftEdges G x y M).Adj z b ↔
      if z ∈ M then (G.Adj z b ∧ b ≠ y) ∨ b = x else G.Adj z b := by
  rw [shiftEdges_adj]
  split_ifs with hzM
  · constructor
    · rintro (⟨h, hnot⟩ | ⟨h1, _, _⟩ | ⟨rfl, _, _⟩)
      · exact Or.inl ⟨h, fun hby => hnot (Or.inr ⟨hby, hzM⟩)⟩
      · exact False.elim (hzx h1)
      · exact Or.inr rfl
    · rintro (⟨h, hby⟩ | rfl)
      · refine Or.inl ⟨h, ?_⟩
        rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact hzy h1
        · exact hby h1
      · exact Or.inr (Or.inr ⟨rfl, hzM, hzx⟩)
  · constructor
    · rintro (⟨h, _⟩ | ⟨h1, _, _⟩ | ⟨_, h1, _⟩)
      · exact h
      · exact False.elim (hzx h1)
      · exact False.elim (hzM h1)
    · intro h
      refine Or.inl ⟨h, ?_⟩
      rintro (⟨h1, _⟩ | ⟨_, h1⟩)
      · exact hzy h1
      · exact hzM h1

private lemma two_mul_sigmaIrregularity_eq_sum_pairs [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    2 * G.sigmaIrregularity =
      ∑ u : V, ∑ v : V, if G.Adj u v then ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 else 0 := by
  classical
  let f : V → V → ℝ := fun u v => ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2
  have hfiber : ∀ {u v : V} (huv : G.Adj u v),
      (Finset.univ.filter fun d : G.Dart => d.edge = s(u, v)) =
        {⟨(u, v), huv⟩, ⟨(v, u), huv.symm⟩} := by
    intro u v huv
    ext ⟨⟨a, b⟩, hab⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro h
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (h | h)
      · cases h; rfl
      · cases h; exact Sym2.eq_swap
  have h1 : ∑ d : G.Dart, f d.fst d.snd = 2 * G.sigmaIrregularity := by
    rw [SimpleGraph.sigmaIrregularity_eq_sum_edgeFinset, Finset.mul_sum,
      ← Finset.sum_fiberwise_of_maps_to (g := Dart.edge) (t := G.edgeFinset)
        (fun d _ => G.mem_edgeFinset.mpr d.edge_mem)]
    refine Finset.sum_congr rfl fun e he => ?_
    induction e using Sym2.ind with | _ u v =>
      have huv : G.Adj u v := G.mem_edgeFinset.mp he
      have hne : (⟨(u, v), huv⟩ : G.Dart) ≠ ⟨(v, u), huv.symm⟩ := fun h =>
        G.ne_of_adj huv (congrArg (fun d : G.Dart => d.fst) h)
      rw [hfiber huv, Finset.sum_pair hne]
      simp only [Sym2.lift_mk, f]
      ring
  have h2 : ∑ d : G.Dart, f d.fst d.snd =
      ∑ u : V, ∑ v : V, if G.Adj u v then f u v else 0 := by
    rw [← Finset.sum_product', Finset.univ_product_univ, ← Finset.sum_filter]
    refine Finset.sum_bij (fun d _ => d.toProd)
      (fun d _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj⟩)
      (fun d₁ _ d₂ _ h => by rcases d₁ with ⟨p₁, _⟩; rcases d₂ with ⟨p₂, _⟩; cases h; rfl)
      (fun p hp => ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  exact h1.symm.trans h2

variable [Fintype V] [DecidableEq V]

theorem degree_shiftEdges_x (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V} {M : Finset V}
    (hxy : x ≠ y) (hM : ∀ u ∈ M, G.Adj y u ∧ u ≠ x ∧ ¬G.Adj x u) :
    (shiftEdges G x y M).degree x = G.degree x + #M := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  have hsub : (shiftEdges G x y M).neighborFinset x = G.neighborFinset x ∪ M := by
    ext b
    simp only [mem_neighborFinset, Finset.mem_union, shiftEdges_adj_x_iff hxy hM]
  have hdisj : Disjoint (G.neighborFinset x) M := by
    rw [Finset.disjoint_right]
    intro u hu hmem
    exact (hM u hu).2.2 ((G.mem_neighborFinset x u).mp hmem)
  rw [hsub, Finset.card_union_of_disjoint hdisj]

theorem degree_shiftEdges_y (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V} {M : Finset V}
    (hxy : x ≠ y) (hM : ∀ u ∈ M, G.Adj y u ∧ u ≠ x ∧ ¬G.Adj x u) :
    (shiftEdges G x y M).degree y + #M = G.degree y := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  have hsub : (shiftEdges G x y M).neighborFinset y = G.neighborFinset y \ M := by
    ext b
    simp only [mem_neighborFinset, Finset.mem_sdiff, shiftEdges_adj_y_iff hxy hM]
  have hMsub : M ⊆ G.neighborFinset y :=
    fun u hu => (G.mem_neighborFinset y u).mpr (hM u hu).1
  rw [hsub, Finset.card_sdiff_of_subset hMsub]
  have hle : #M ≤ #(G.neighborFinset y) := Finset.card_le_card hMsub
  omega

theorem degree_shiftEdges_other (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V} {M : Finset V}
    (hM : ∀ u ∈ M, G.Adj y u ∧ u ≠ x ∧ ¬G.Adj x u)
    {z : V} (hzx : z ≠ x) (hzy : z ≠ y) :
    (shiftEdges G x y M).degree z = G.degree z := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  by_cases hzM : z ∈ M
  · have hsub : (shiftEdges G x y M).neighborFinset z =
        insert x ((G.neighborFinset z).erase y) := by
      ext b
      simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_erase,
        shiftEdges_adj_other_iff hM hzx hzy, hzM, ↓reduceIte]
      tauto
    have hx_not : x ∉ (G.neighborFinset z).erase y := by
      simp only [Finset.mem_erase, mem_neighborFinset, not_and]
      intro _ hzx'
      exact (hM z hzM).2.2 hzx'.symm
    have hy_mem : y ∈ G.neighborFinset z := (G.mem_neighborFinset z y).mpr (hM z hzM).1.symm
    have hpos : 1 ≤ #(G.neighborFinset z) := Finset.card_pos.mpr ⟨y, hy_mem⟩
    rw [hsub, Finset.card_insert_of_notMem hx_not, Finset.card_erase_of_mem hy_mem]
    omega
  · have hsub : (shiftEdges G x y M).neighborFinset z = G.neighborFinset z := by
      ext b
      simp only [mem_neighborFinset, shiftEdges_adj_other_iff hM hzx hzy, hzM, ↓reduceIte]
    rw [hsub]

theorem card_edgeFinset_shiftEdges (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V}
    {M : Finset V} (hxy : x ≠ y) (hM : ∀ u ∈ M, G.Adj y u ∧ u ≠ x ∧ ¬G.Adj x u) :
    #(shiftEdges G x y M).edgeFinset = #G.edgeFinset := by
  have h1 := SimpleGraph.sum_degrees_eq_twice_card_edges (shiftEdges G x y M)
  have h2 := SimpleGraph.sum_degrees_eq_twice_card_edges G
  have hsum : ∑ v : V, (shiftEdges G x y M).degree v = ∑ v : V, G.degree v := by
    let R : Finset V := (Finset.univ.erase x).erase y
    have hsplit : ∀ f : V → ℕ, ∑ v : V, f v = f x + f y + ∑ v ∈ R, f v := by
      intro f
      have hy_mem : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ x),
        ← Finset.add_sum_erase (Finset.univ.erase x) f hy_mem, add_assoc]
    rw [hsplit, hsplit]
    have hR : ∑ v ∈ R, (shiftEdges G x y M).degree v = ∑ v ∈ R, G.degree v := by
      refine Finset.sum_congr rfl fun v hv => ?_
      simp only [R, Finset.mem_erase, Finset.mem_univ, and_true] at hv
      exact degree_shiftEdges_other G hM hv.2 hv.1
    have hdx := degree_shiftEdges_x G hxy hM
    have hdy := degree_shiftEdges_y G hxy hM
    omega
  omega

private lemma sum_pairs_symm_zero_outside {x y : V} (hxy : x ≠ y)
    (Δ : V → V → ℝ) (hsymm : ∀ u v, Δ u v = Δ v u) (hdiag : ∀ u, Δ u u = 0)
    (hzero : ∀ u v, u ≠ x → u ≠ y → v ≠ x → v ≠ y → Δ u v = 0) :
    ∑ u : V, ∑ v : V, Δ u v =
      2 * ((∑ v ∈ (Finset.univ.erase x).erase y, (Δ x v + Δ y v)) + Δ x y) := by
  let R : Finset V := (Finset.univ.erase x).erase y
  have hy_mem : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
  have hsplit : ∀ g : V → ℝ, ∑ v : V, g v = g x + g y + ∑ v ∈ R, g v := by
    intro g
    rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ x),
      ← Finset.add_sum_erase (Finset.univ.erase x) g hy_mem, add_assoc]
  rw [hsplit (fun u => ∑ v : V, Δ u v)]
  rw [hsplit (fun v => Δ x v), hsplit (fun v => Δ y v)]
  have hR_inner : ∑ u ∈ R, ∑ v : V, Δ u v = ∑ u ∈ R, (Δ x u + Δ y u) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    simp only [R, Finset.mem_erase, Finset.mem_univ, and_true] at hu
    rw [hsplit (fun v => Δ u v)]
    have hR0 : ∑ v ∈ R, Δ u v = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      simp only [R, Finset.mem_erase, Finset.mem_univ, and_true] at hv
      exact hzero u v hu.2 hu.1 hv.2 hv.1
    rw [hR0, add_zero, hsymm u x, hsymm u y]
  rw [hR_inner, hdiag x, hdiag y, hsymm y x, Finset.sum_add_distrib]
  ring

/-- Master difference formula for the change in $\sigma$-irregularity under `shiftEdges G x y M`.
-/
theorem sigmaIrregularity_shiftEdges_sub (G : SimpleGraph V) [DecidableRel G.Adj]
    {x y : V} {M : Finset V}
    (hxy : x ≠ y) (hM : ∀ u ∈ M, G.Adj y u ∧ u ≠ x ∧ ¬G.Adj x u) :
    let A := (G.neighborFinset x \ G.neighborFinset y).erase y
    let B := G.neighborFinset x ∩ G.neighborFinset y
    let C := ((G.neighborFinset y \ G.neighborFinset x).erase x) \ M
    let p : ℝ := (#M : ℝ)
    let dx : ℝ := (G.degree x : ℝ)
    let dy : ℝ := (G.degree y : ℝ)
    (shiftEdges G x y M).sigmaIrregularity - G.sigmaIrregularity =
      (∑ a ∈ A, ((dx + p - (G.degree a : ℝ)) ^ 2 - (dx - (G.degree a : ℝ)) ^ 2))
      + (∑ _b ∈ B, 2 * p * (dx - dy + p))
      + (∑ u ∈ M, ((dx + p - (G.degree u : ℝ)) ^ 2 - (dy - (G.degree u : ℝ)) ^ 2))
      + (∑ c ∈ C, ((dy - p - (G.degree c : ℝ)) ^ 2 - (dy - (G.degree c : ℝ)) ^ 2))
      + if G.Adj x y then 4 * p * (dx - dy + p) else 0 := by
  intro A B C p dx dy
  set G' := shiftEdges G x y M
  have hdx' : (G'.degree x : ℝ) = dx + p := by
    dsimp only [dx, p]
    exact_mod_cast degree_shiftEdges_x G hxy hM
  have hdy' : (G'.degree y : ℝ) = dy - p := by
    have h := degree_shiftEdges_y G hxy hM
    have h' : (G'.degree y : ℝ) + p = dy := by
      dsimp only [dy, p]
      exact_mod_cast h
    linarith
  have hd_other : ∀ {z : V}, z ≠ x → z ≠ y → (G'.degree z : ℝ) = (G.degree z : ℝ) := by
    intro z hzx hzy
    exact_mod_cast degree_shiftEdges_other G hM hzx hzy
  let Δ : V → V → ℝ := fun u v =>
    (if G'.Adj u v then ((G'.degree u : ℝ) - (G'.degree v : ℝ)) ^ 2 else 0) -
    (if G.Adj u v then ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 else 0)
  have h2σ : 2 * (G'.sigmaIrregularity - G.sigmaIrregularity) = ∑ u : V, ∑ v : V, Δ u v := by
    rw [mul_sub, two_mul_sigmaIrregularity_eq_sum_pairs G',
      two_mul_sigmaIrregularity_eq_sum_pairs G, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_sub_distrib]
  have hsymm : ∀ u v, Δ u v = Δ v u := by
    intro u v
    dsimp only [Δ]
    have h1 : G'.Adj u v ↔ G'.Adj v u := G'.adj_comm u v
    have h2 : G.Adj u v ↔ G.Adj v u := G.adj_comm u v
    simp only [h1, h2]
    split_ifs <;> ring
  have hdiag : ∀ u, Δ u u = 0 := by
    intro u
    simp [Δ]
  have hzero : ∀ u v, u ≠ x → u ≠ y → v ≠ x → v ≠ y → Δ u v = 0 := by
    intro u v hux huy hvx hvy
    dsimp only [Δ]
    have hadj : G'.Adj u v ↔ G.Adj u v := by
      rw [shiftEdges_adj_other_iff hM hux huy v]
      split_ifs with huM
      · simp [hvy, hvx]
      · rfl
    simp only [hadj, hd_other hux huy, hd_other hvx hvy, sub_self]
  let R : Finset V := (Finset.univ.erase x).erase y
  have hsum_eq : G'.sigmaIrregularity - G.sigmaIrregularity =
      (∑ v ∈ R, (Δ x v + Δ y v)) + Δ x y := by
    have h := sum_pairs_symm_zero_outside hxy Δ hsymm hdiag hzero
    linarith
  have hΔxy : Δ x y = if G.Adj x y then 4 * p * (dx - dy + p) else 0 := by
    dsimp only [Δ]
    have hyM : y ∉ M := fun hy => G.loopless.irrefl y (hM y hy).1
    have hadj : G'.Adj x y ↔ G.Adj x y := by
      rw [shiftEdges_adj_x_iff hxy hM y]
      simp [hyM]
    simp only [hadj, hdx', hdy']
    split_ifs <;> ring
  have hsubA : A ⊆ R := by
    intro v hv
    simp only [A, Finset.mem_erase, Finset.mem_sdiff, mem_neighborFinset] at hv
    exact Finset.mem_erase.mpr ⟨hv.1, Finset.mem_erase.mpr ⟨hv.2.1.ne.symm, Finset.mem_univ v⟩⟩
  have hsubB : B ⊆ R := by
    intro v hv
    simp only [B, Finset.mem_inter, mem_neighborFinset] at hv
    exact Finset.mem_erase.mpr
      ⟨hv.2.ne.symm, Finset.mem_erase.mpr ⟨hv.1.ne.symm, Finset.mem_univ v⟩⟩
  have hsubM : M ⊆ R := by
    intro v hv
    have h := hM v hv
    exact Finset.mem_erase.mpr ⟨h.1.ne.symm, Finset.mem_erase.mpr ⟨h.2.1, Finset.mem_univ v⟩⟩
  have hsubC : C ⊆ R := by
    intro v hv
    simp only [C, Finset.mem_sdiff, Finset.mem_erase, mem_neighborFinset] at hv
    exact Finset.mem_erase.mpr ⟨hv.1.2.1.ne.symm, Finset.mem_erase.mpr ⟨hv.1.1, Finset.mem_univ v⟩⟩
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    simp only [A, Finset.mem_erase, Finset.mem_sdiff] at hvA
    simp only [B, Finset.mem_inter] at hvB
    exact hvA.2.2 hvB.2
  have hAB_M : Disjoint (A ∪ B) M := by
    rw [Finset.disjoint_right]
    intro v hvM hvAB
    have h := (hM v hvM).2.2
    simp only [Finset.mem_union, A, B, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_inter,
      mem_neighborFinset] at hvAB
    rcases hvAB with ⟨_, hxv, _⟩ | ⟨hxv, _⟩ <;> exact h hxv
  have hABM_C : Disjoint (A ∪ B ∪ M) C := by
    rw [Finset.disjoint_right]
    intro v hvC hvABM
    simp only [C, Finset.mem_sdiff, Finset.mem_erase, mem_neighborFinset] at hvC
    simp only [Finset.mem_union, A, B, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_inter,
      mem_neighborFinset] at hvABM
    rcases hvABM with (⟨_, hxv, _⟩ | ⟨hxv, _⟩) | hvM
    · exact hvC.1.2.2 hxv
    · exact hvC.1.2.2 hxv
    · exact hvC.2 hvM
  have hR_sub : A ∪ B ∪ M ∪ C ⊆ R :=
    Finset.union_subset (Finset.union_subset (Finset.union_subset hsubA hsubB) hsubM) hsubC
  have hR_zero : ∀ v ∈ R, v ∉ A ∪ B ∪ M ∪ C → Δ x v + Δ y v = 0 := by
    intro v hvR hv_not
    simp only [R, Finset.mem_erase, Finset.mem_univ, and_true] at hvR
    have hnotA : v ∉ A := fun h => hv_not (by simp [h])
    have hnotB : v ∉ B := fun h => hv_not (by simp [h])
    have hnotM : v ∉ M := fun h => hv_not (by simp [h])
    have hnotC : v ∉ C := fun h => hv_not (by simp [h])
    have hnx : ¬G.Adj x v := by
      intro hxv
      by_cases hyv : G.Adj y v
      · exact hnotB (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x v).mpr hxv,
          (G.mem_neighborFinset y v).mpr hyv⟩)
      · exact hnotA (Finset.mem_erase.mpr ⟨hvR.1, Finset.mem_sdiff.mpr
          ⟨(G.mem_neighborFinset x v).mpr hxv, by simpa [mem_neighborFinset] using hyv⟩⟩)
    have hny : ¬G.Adj y v := by
      intro hyv
      exact hnotC (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvR.2, Finset.mem_sdiff.mpr
        ⟨(G.mem_neighborFinset y v).mpr hyv, by simpa [mem_neighborFinset] using hnx⟩⟩, hnotM⟩)
    have hnx' : ¬G'.Adj x v := by
      rw [shiftEdges_adj_x_iff hxy hM v]; exact not_or.mpr ⟨hnx, hnotM⟩
    have hny' : ¬G'.Adj y v := by
      rw [shiftEdges_adj_y_iff hxy hM v]; exact fun h => hny h.1
    simp [Δ, hnx, hny, hnx', hny']
  have hR_sum : ∑ v ∈ R, (Δ x v + Δ y v) = ∑ v ∈ A ∪ B ∪ M ∪ C, (Δ x v + Δ y v) :=
    (Finset.sum_subset hR_sub hR_zero).symm
  rw [hsum_eq, hΔxy, hR_sum, Finset.sum_union hABM_C, Finset.sum_union hAB_M,
    Finset.sum_union hAB]
  have hsumA : ∑ a ∈ A, (Δ x a + Δ y a) =
      ∑ a ∈ A, ((dx + p - (G.degree a : ℝ)) ^ 2 - (dx - (G.degree a : ℝ)) ^ 2) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have haR := hsubA ha
    simp only [R, Finset.mem_erase, Finset.mem_univ, and_true] at haR
    simp only [A, Finset.mem_erase, Finset.mem_sdiff, mem_neighborFinset] at ha
    have haM : a ∉ M := fun h => (hM a h).2.2 ha.2.1
    have hxa' : G'.Adj x a := (shiftEdges_adj_x_iff hxy hM a).mpr (Or.inl ha.2.1)
    have hya' : ¬G'.Adj y a := by rw [shiftEdges_adj_y_iff hxy hM a]; exact fun h => ha.2.2 h.1
    dsimp only [Δ]
    simp only [hxa', ha.2.1, hya', ha.2.2, ↓reduceIte, hdx', hd_other haR.2 haR.1]
    ring
  have hsumB : ∑ b ∈ B, (Δ x b + Δ y b) = ∑ _b ∈ B, 2 * p * (dx - dy + p) := by
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbR := hsubB hb
    simp only [R, Finset.mem_erase, Finset.mem_univ, and_true] at hbR
    simp only [B, Finset.mem_inter, mem_neighborFinset] at hb
    have hbM : b ∉ M := fun h => (hM b h).2.2 hb.1
    have hxb' : G'.Adj x b := (shiftEdges_adj_x_iff hxy hM b).mpr (Or.inl hb.1)
    have hyb' : G'.Adj y b := (shiftEdges_adj_y_iff hxy hM b).mpr ⟨hb.2, hbM⟩
    dsimp only [Δ]
    simp only [hxb', hb.1, hyb', hb.2, ↓reduceIte, hdx', hdy', hd_other hbR.2 hbR.1]
    ring
  have hsumM : ∑ u ∈ M, (Δ x u + Δ y u) =
      ∑ u ∈ M, ((dx + p - (G.degree u : ℝ)) ^ 2 - (dy - (G.degree u : ℝ)) ^ 2) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    have huR := hsubM hu
    simp only [R, Finset.mem_erase, Finset.mem_univ, and_true] at huR
    have hu_prop := hM u hu
    have hxu' : G'.Adj x u := (shiftEdges_adj_x_iff hxy hM u).mpr (Or.inr hu)
    have hyu' : ¬G'.Adj y u := by rw [shiftEdges_adj_y_iff hxy hM u]; exact fun h => h.2 hu
    dsimp only [Δ]
    simp only [hxu', hu_prop.2.2, hyu', hu_prop.1, ↓reduceIte, hdx', hd_other huR.2 huR.1]
    ring
  have hsumC : ∑ c ∈ C, (Δ x c + Δ y c) =
      ∑ c ∈ C, ((dy - p - (G.degree c : ℝ)) ^ 2 - (dy - (G.degree c : ℝ)) ^ 2) := by
    refine Finset.sum_congr rfl fun c hc => ?_
    have hcR := hsubC hc
    simp only [R, Finset.mem_erase, Finset.mem_univ, and_true] at hcR
    simp only [C, Finset.mem_sdiff, Finset.mem_erase, mem_neighborFinset] at hc
    have hxc' : ¬G'.Adj x c := by
      rw [shiftEdges_adj_x_iff hxy hM c]; exact not_or.mpr ⟨hc.1.2.2, hc.2⟩
    have hyc' : G'.Adj y c := (shiftEdges_adj_y_iff hxy hM c).mpr ⟨hc.1.2.1, hc.2⟩
    dsimp only [Δ]
    simp only [hxc', hc.1.2.2, hyc', hc.1.2.1, ↓reduceIte, hdy', hd_other hcR.2 hcR.1]
    ring
  rw [hsumA, hsumB, hsumM, hsumC]

end EdgeShift

section Connectivity

variable {V : Type*}

private lemma connected_of_adj_reachable {G G' : SimpleGraph V}
    (hG : G.Connected) (hbridge : ∀ a b, G.Adj a b → G'.Reachable a b) :
    G'.Connected := by
  have : Nonempty V := hG.nonempty
  refine SimpleGraph.Connected.mk fun u v => ?_
  obtain ⟨w⟩ := hG u v
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons hadj _ ih => exact (hbridge _ _ hadj).trans ih

private lemma shiftEdges_connected_of_reachable_y_M {G : SimpleGraph V} {x y : V} {M : Finset V}
    (hG : G.Connected) (hbridge : ∀ u ∈ M, (shiftEdges G x y M).Reachable y u) :
    (shiftEdges G x y M).Connected := by
  refine connected_of_adj_reachable hG fun a b hab => ?_
  by_cases hdel : (a = y ∧ b ∈ M) ∨ (b = y ∧ a ∈ M)
  · rcases hdel with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
    · exact hbridge b hb
    · exact (hbridge a ha).symm
  · exact SimpleGraph.Adj.reachable (Or.inl ⟨hab, hdel⟩)

private lemma shiftEdges_connected_of_adj {G : SimpleGraph V} {x y : V} {M : Finset V}
    (hG : G.Connected) (hxy : x ≠ y) (hM : ∀ u ∈ M, G.Adj y u ∧ u ≠ x ∧ ¬G.Adj x u)
    (hadj : G.Adj x y) :
    (shiftEdges G x y M).Connected := by
  refine shiftEdges_connected_of_reachable_y_M hG fun u hu => ?_
  have hyx' : (shiftEdges G x y M).Adj y x :=
    ((shiftEdges_adj_x_iff hxy hM y).mpr (Or.inl hadj)).symm
  have hxu' : (shiftEdges G x y M).Adj x u :=
    (shiftEdges_adj_x_iff hxy hM u).mpr (Or.inr hu)
  exact hyx'.reachable.trans hxu'.reachable

private lemma shiftEdges_connected_of_common_neighbor {G : SimpleGraph V} {x y b : V}
    {M : Finset V} (hG : G.Connected) (hxy : x ≠ y)
    (hM : ∀ u ∈ M, G.Adj y u ∧ u ≠ x ∧ ¬G.Adj x u)
    (hxb : G.Adj x b) (hyb : G.Adj y b) :
    (shiftEdges G x y M).Connected := by
  refine shiftEdges_connected_of_reachable_y_M hG fun u hu => ?_
  have hbM : b ∉ M := fun hb => (hM b hb).2.2 hxb
  have hyb' : (shiftEdges G x y M).Adj y b :=
    (shiftEdges_adj_y_iff hxy hM b).mpr ⟨hyb, hbM⟩
  have hbx' : (shiftEdges G x y M).Adj b x :=
    ((shiftEdges_adj_x_iff hxy hM b).mpr (Or.inl hxb)).symm
  have hxu' : (shiftEdges G x y M).Adj x u :=
    (shiftEdges_adj_x_iff hxy hM u).mpr (Or.inr hu)
  exact hyb'.reachable.trans (hbx'.reachable.trans hxu'.reachable)

private lemma walk_avoiding_y_reachable {G : SimpleGraph V} {x y : V} {M : Finset V}
    {a b : V} (w : G.Walk a b) (hy : y ∉ w.support) :
    (shiftEdges G x y M).Reachable a b := by
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v c huv q ih =>
    have huy : u ≠ y := fun h => hy (by simp [h])
    have hyq : y ∉ q.support := fun h => hy (List.mem_cons_of_mem u h)
    have hvy : v ≠ y := fun h => hyq (h ▸ q.start_mem_support)
    have huv' : (shiftEdges G x y M).Adj u v := by
      refine Or.inl ⟨huv, ?_⟩
      rintro (⟨h1, _⟩ | ⟨h1, _⟩)
      · exact huy h1
      · exact hvy h1
    exact huv'.reachable.trans (ih hyq)

private lemma exists_neighbor_with_avoiding_walk {G : SimpleGraph V} {x y : V}
    (hG : G.Connected) (hxy : x ≠ y) :
    ∃ u₀ : V, G.Adj y u₀ ∧ ∃ q : G.Walk x u₀, y ∉ q.support := by
  classical
  obtain ⟨w⟩ := hG x y
  let p := w.toPath
  let r := p.val.reverse
  have hr : r.IsPath := p.property.reverse
  cases h : r with
  | nil => exact False.elim (hxy rfl)
  | @cons _ u₀ _ hadj q =>
    have hnodup : (y :: q.support).Nodup := by
      have hsup : r.support = y :: q.support := by rw [h]; rfl
      rw [← hsup]
      exact hr.support_nodup
    have hyq : y ∉ q.support := (List.nodup_cons.mp hnodup).1
    refine ⟨u₀, hadj, q.reverse, ?_⟩
    simpa [SimpleGraph.Walk.support_reverse] using hyq

private lemma shiftEdges_connected_of_avoiding_walk {G : SimpleGraph V} {x y u₀ : V}
    {M : Finset V} (hG : G.Connected) (hxy : x ≠ y)
    (hM : ∀ u ∈ M, G.Adj y u ∧ u ≠ x ∧ ¬G.Adj x u)
    (hyu₀ : G.Adj y u₀) (hu₀M : u₀ ∉ M)
    (q : G.Walk x u₀) (hyq : y ∉ q.support) :
    (shiftEdges G x y M).Connected := by
  refine shiftEdges_connected_of_reachable_y_M hG fun u hu => ?_
  have hxu₀' : (shiftEdges G x y M).Reachable x u₀ := walk_avoiding_y_reachable q hyq
  have hyu₀' : (shiftEdges G x y M).Adj y u₀ :=
    (shiftEdges_adj_y_iff hxy hM u₀).mpr ⟨hyu₀, hu₀M⟩
  have hxu' : (shiftEdges G x y M).Adj x u :=
    (shiftEdges_adj_x_iff hxy hM u).mpr (Or.inr hu)
  exact hyu₀'.reachable.trans (hxu₀'.symm.trans hxu'.reachable)

end Connectivity

section MainTheorem

private lemma exists_boundary_edge {V : Type*} {G : SimpleGraph V} {W : Finset V}
    {a b : V} (p : G.Walk a b) (ha : a ∉ W) (hb : b ∈ W) :
    ∃ z w, z ∉ W ∧ w ∈ W ∧ G.Adj z w := by
  induction p with
  | nil => exact False.elim (ha hb)
  | @cons u v _ huv _ ih =>
    by_cases hv : v ∈ W
    · exact ⟨u, v, ha, hv, huv⟩
    · exact ih hv hb

private lemma isConnectedKCyclic_congr_decidable {V : Type*} [Fintype V] (G : SimpleGraph V)
    (inst₁ inst₂ : DecidableRel G.Adj) (k : ℕ) :
    @IsConnectedKCyclic V _ G inst₁ k ↔ @IsConnectedKCyclic V _ G inst₂ k := by
  simp only [isConnectedKCyclic_iff]
  have heq :
      @Finset.card (Sym2 V) (@SimpleGraph.edgeFinset V G (by let _ := inst₁; infer_instance)) =
      @Finset.card (Sym2 V) (@SimpleGraph.edgeFinset V G (by let _ := inst₂; infer_instance)) := by
    congr 1
    ext e
    simp only [SimpleGraph.mem_edgeFinset]
  rw [heq]

private lemma maxDegree_le_card_sub_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) :
    G.maxDegree ≤ Fintype.card V - 1 := by
  have : Nonempty V := hG.nonempty
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  have hlt : G.degree v < Fintype.card V := G.degree_lt_card_verts v
  omega

/-- Strict improvement step for Lemma 2: if a finite connected graph `G` has maximum degree
strictly less than `|V| - 1`, then there exists a connected graph `G'` on the same vertex set
with the same number of edges and strictly larger $\sigma$-irregularity. -/
theorem exists_connected_same_size_sigmaIrregularity_gt {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hΔ : G.maxDegree < Fintype.card V - 1) :
    ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
      G'.Connected ∧ #G'.edgeFinset = #G.edgeFinset ∧
      G.sigmaIrregularity < G'.sigmaIrregularity := by
  classical
  have : Nonempty V := hG.nonempty
  obtain ⟨x, hx_deg⟩ := G.exists_maximal_degree_vertex
  have hdeg_le_x : ∀ v : V, G.degree v ≤ G.degree x := fun v =>
    hx_deg.symm ▸ G.degree_le_maxDegree v
  let W : Finset V := Finset.univ.filter (fun w => w ≠ x ∧ ¬G.Adj x w)
  have hW_ne : W.Nonempty := by
    have hsplit : Finset.univ.erase x = G.neighborFinset x ∪ W := by
      ext w
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        mem_neighborFinset, W, Finset.mem_filter, true_and]
      constructor
      · intro hwx
        by_cases hadj : G.Adj x w
        · exact Or.inl hadj
        · exact Or.inr ⟨hwx, hadj⟩
      · rintro (hadj | ⟨hwx, _⟩)
        · exact hadj.ne.symm
        · exact hwx
    have hdisj : Disjoint (G.neighborFinset x) W := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rw [mem_neighborFinset] at hw1
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hw2
      exact hw2.2 hw1
    have hcard : Fintype.card V - 1 = G.degree x + #W := by
      rw [← card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint hdisj, ← hsplit,
        Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
    exact Finset.card_pos.mp (by omega)
  let S : Finset V := Finset.univ.filter (fun z => z ≠ x ∧ ∃ w ∈ W, G.Adj z w)
  have hS_deg2 : ∃ z ∈ S, 2 ≤ G.degree z := by
    obtain ⟨w₀, hw₀⟩ := hW_ne
    obtain ⟨p⟩ := hG x w₀
    have hxW : x ∉ W := by simp [W]
    obtain ⟨z, w, hzW, hwW, hzw⟩ := exists_boundary_edge p hxW hw₀
    have hw_prop : w ≠ x ∧ ¬G.Adj x w := (Finset.mem_filter.mp hwW).2
    have hzx : z ≠ x := fun h => hw_prop.2 (h ▸ hzw)
    have hxz : G.Adj x z := by
      by_contra h
      exact hzW (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzx, h⟩)
    have hzS : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzx, w, hwW, hzw⟩
    refine ⟨z, hzS, ?_⟩
    rw [← card_neighborFinset_eq_degree]
    have hpair : ({x, w} : Finset V) ⊆ G.neighborFinset z := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rw [mem_neighborFinset]
      rcases hv with rfl | rfl
      · exact hxz.symm
      · exact hzw
    have hcard_pair : #({x, w} : Finset V) = 2 := Finset.card_pair hw_prop.1.symm
    exact hcard_pair ▸ Finset.card_le_card hpair
  obtain ⟨z₀, hz₀S, hz₀_deg⟩ := hS_deg2
  obtain ⟨y, hyS, hy_max⟩ := Finset.exists_max_image S (fun v => G.degree v) ⟨z₀, hz₀S⟩
  have hy_prop : y ≠ x ∧ ∃ w ∈ W, G.Adj y w := (Finset.mem_filter.mp hyS).2
  have hxy : x ≠ y := hy_prop.1.symm
  have hdy_ge2 : 2 ≤ G.degree y := le_trans hz₀_deg (hy_max z₀ hz₀S)
  have hdy_le_dx : G.degree y ≤ G.degree x := hdeg_le_x y
  let U : Finset V := (G.neighborFinset y).filter (· ∈ W)
  have hU_ne : U.Nonempty := by
    obtain ⟨w, hwW, hyw⟩ := hy_prop.2
    exact ⟨w, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset y w).mpr hyw, hwW⟩⟩
  have hU_prop : ∀ u ∈ U, G.Adj y u ∧ u ≠ x ∧ ¬G.Adj x u := by
    intro u hu
    simp only [U, Finset.mem_filter, mem_neighborFinset, W, Finset.mem_univ, true_and] at hu
    exact ⟨hu.1, hu.2.1, hu.2.2⟩
  have hC_empty_U : ((G.neighborFinset y \ G.neighborFinset x).erase x) \ U = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro c hc
    simp only [Finset.mem_sdiff, Finset.mem_erase, mem_neighborFinset, U, Finset.mem_filter, W,
      Finset.mem_univ, true_and] at hc
    exact hc.2 ⟨hc.1.2.1, hc.1.1, hc.1.2.2⟩
  set dx : ℝ := (G.degree x : ℝ)
  set dy : ℝ := (G.degree y : ℝ)
  have hdx_ge_dy : dy ≤ dx := by dsimp only [dx, dy]; exact_mod_cast hdy_le_dx
  have hdy_ge2_r : (2 : ℝ) ≤ dy := by dsimp only [dy]; exact_mod_cast hdy_ge2
  -- Case A: x and y are adjacent
  by_cases hxy_adj : G.Adj x y
  · refine ⟨shiftEdges G x y U, inferInstance,
      shiftEdges_connected_of_adj hG hxy hU_prop hxy_adj,
      card_edgeFinset_shiftEdges G hxy hU_prop, ?_⟩
    have hdiff := sigmaIrregularity_shiftEdges_sub G hxy hU_prop
    dsimp only at hdiff
    rw [hC_empty_U, Finset.sum_empty, add_zero] at hdiff
    simp only [hxy_adj, ↓reduceIte] at hdiff
    set A := (G.neighborFinset x \ G.neighborFinset y).erase y
    set B := G.neighborFinset x ∩ G.neighborFinset y
    set p : ℝ := (#U : ℝ)
    have hp_ge1 : (1 : ℝ) ≤ p := by dsimp only [p]; exact_mod_cast Finset.card_pos.mpr hU_ne
    have hA_nonneg : ∀ a ∈ A,
        0 ≤ (dx + p - (G.degree a : ℝ)) ^ 2 - (dx - (G.degree a : ℝ)) ^ 2 := by
      intro a _
      have hda : (G.degree a : ℝ) ≤ dx := by dsimp only [dx]; exact_mod_cast hdeg_le_x a
      nlinarith
    have hB_term_nonneg : 0 ≤ 2 * p * (dx - dy + p) := by nlinarith
    let Ugt : Finset V := U.filter (fun u => G.degree y < G.degree u)
    by_cases hUgt : Ugt.Nonempty
    · -- Subcase A2: some u ∈ U has degree > dy
      obtain ⟨uStar, huStar_mem, huStar_max⟩ :=
        Finset.exists_max_image Ugt (fun v => G.degree v) hUgt
      have huStar_U : uStar ∈ U := (Finset.mem_filter.mp huStar_mem).1
      have huStar_gt : G.degree y < G.degree uStar := (Finset.mem_filter.mp huStar_mem).2
      have huStar_W : uStar ∈ W := (Finset.mem_filter.mp huStar_U).2
      have huStar_adj : G.Adj y uStar := (hU_prop uStar huStar_U).1
      have hNuStar_sub : G.neighborFinset uStar ⊆ G.neighborFinset x := by
        intro w hw
        rw [mem_neighborFinset] at hw ⊢
        have hwx : w ≠ x := fun h => (hU_prop uStar huStar_U).2.2 (h ▸ hw.symm)
        have hw_notW : w ∉ W := by
          intro hwW
          have huStar_S : uStar ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_univ uStar, (hU_prop uStar huStar_U).2.1, w, hwW, hw⟩
          have hle := hy_max uStar huStar_S
          omega
        by_contra hnxw
        exact hw_notW (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwx, hnxw⟩)
      have hNuStar_deg : ∀ w ∈ G.neighborFinset uStar, G.degree w ≤ G.degree y := by
        intro w hw
        have hwx : w ≠ x := ((G.mem_neighborFinset x w).mp (hNuStar_sub hw)).ne.symm
        have hwu : G.Adj w uStar := ((G.mem_neighborFinset uStar w).mp hw).symm
        have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwx, uStar, huStar_W, hwu⟩
        exact hy_max w hwS
      let T : Finset V := (G.neighborFinset uStar).erase y
      have hT_card : #T = G.degree uStar - 1 := by
        rw [Finset.card_erase_of_mem ((G.mem_neighborFinset uStar y).mpr huStar_adj.symm),
          card_neighborFinset_eq_degree]
      have hT_sub_AB : T ⊆ A ∪ B := by
        intro w hw
        have hw_er := Finset.mem_erase.mp hw
        have hwx : w ∈ G.neighborFinset x := hNuStar_sub hw_er.2
        by_cases hwy : w ∈ G.neighborFinset y
        · exact Finset.mem_union_right A (Finset.mem_inter.mpr ⟨hwx, hwy⟩)
        · exact Finset.mem_union_left B
            (Finset.mem_erase.mpr ⟨hw_er.1, Finset.mem_sdiff.mpr ⟨hwx, hwy⟩⟩)
      have hAB_disj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro w hwA hwB
        exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hwA).2).2 (Finset.mem_inter.mp hwB).2
      have hT_inter_card : #(T ∩ A) + #(T ∩ B) = #T := by
        rw [← Finset.card_union_of_disjoint (hAB_disj.mono Finset.inter_subset_right
          Finset.inter_subset_right), ← Finset.inter_union_distrib_left,
          Finset.inter_eq_left.mpr hT_sub_AB]
      have hA_lb : (#(T ∩ A) : ℝ) * (p * (2 * (dx - dy) + p)) ≤
          ∑ a ∈ A, ((dx + p - (G.degree a : ℝ)) ^ 2 - (dx - (G.degree a : ℝ)) ^ 2) := by
        calc (#(T ∩ A) : ℝ) * (p * (2 * (dx - dy) + p))
            = ∑ _a ∈ T ∩ A, (p * (2 * (dx - dy) + p)) := by simp
          _ ≤ ∑ a ∈ T ∩ A, ((dx + p - (G.degree a : ℝ)) ^ 2 - (dx - (G.degree a : ℝ)) ^ 2) := by
              refine Finset.sum_le_sum fun a ha => ?_
              have haT : a ∈ T := (Finset.mem_inter.mp ha).1
              have hda : (G.degree a : ℝ) ≤ dy := by
                dsimp only [dy]
                exact_mod_cast hNuStar_deg a (Finset.mem_erase.mp haT).2
              nlinarith
          _ ≤ ∑ a ∈ A, ((dx + p - (G.degree a : ℝ)) ^ 2 - (dx - (G.degree a : ℝ)) ^ 2) :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
                (fun a ha _ => hA_nonneg a ha)
      have hB_lb : (#(T ∩ B) : ℝ) * (p * (2 * (dx - dy) + p)) ≤
          ∑ _b ∈ B, 2 * p * (dx - dy + p) := by
        calc (#(T ∩ B) : ℝ) * (p * (2 * (dx - dy) + p))
            = ∑ _b ∈ T ∩ B, (p * (2 * (dx - dy) + p)) := by simp
          _ ≤ ∑ _b ∈ T ∩ B, 2 * p * (dx - dy + p) :=
              Finset.sum_le_sum fun _ _ => by nlinarith
          _ ≤ ∑ _b ∈ B, 2 * p * (dx - dy + p) :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
                (fun _ _ _ => hB_term_nonneg)
      set dStar : ℝ := (G.degree uStar : ℝ)
      have hU_lb : -p * (dStar - dy) ^ 2 ≤
          ∑ u ∈ U, ((dx + p - (G.degree u : ℝ)) ^ 2 - (dy - (G.degree u : ℝ)) ^ 2) := by
        have hsplitU : U = Ugt ∪ (U \ Ugt) := by
          ext u
          simp only [Finset.mem_union, Finset.mem_sdiff, Ugt, Finset.mem_filter]
          tauto
        have hdisjU : Disjoint Ugt (U \ Ugt) := disjoint_sdiff_self_right
        have hrest_nonneg : 0 ≤ ∑ u ∈ U \ Ugt,
            ((dx + p - (G.degree u : ℝ)) ^ 2 - (dy - (G.degree u : ℝ)) ^ 2) := by
          refine Finset.sum_nonneg fun u hu => ?_
          simp only [Finset.mem_sdiff, Ugt, Finset.mem_filter, not_and, not_lt] at hu
          have hdu : (G.degree u : ℝ) ≤ dy := by dsimp only [dy]; exact_mod_cast hu.2 hu.1
          nlinarith
        have hUgt_lb : -(#Ugt : ℝ) * (dStar - dy) ^ 2 ≤
            ∑ u ∈ Ugt, ((dx + p - (G.degree u : ℝ)) ^ 2 - (dy - (G.degree u : ℝ)) ^ 2) := by
          calc -(#Ugt : ℝ) * (dStar - dy) ^ 2
              = ∑ _u ∈ Ugt, (-(dStar - dy) ^ 2) := by simp [neg_mul]
            _ ≤ ∑ u ∈ Ugt, ((dx + p - (G.degree u : ℝ)) ^ 2 - (dy - (G.degree u : ℝ)) ^ 2) := by
                refine Finset.sum_le_sum fun u hu => ?_
                have hgt : dy < (G.degree u : ℝ) := by
                  dsimp only [dy]
                  exact_mod_cast (Finset.mem_filter.mp hu).2
                have hle : (G.degree u : ℝ) ≤ dStar := by
                  dsimp only [dStar]
                  exact_mod_cast huStar_max u hu
                nlinarith
        have hUgt_le : (#Ugt : ℝ) ≤ p := by
          dsimp only [p]
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ U)
        have hneg_le : -p * (dStar - dy) ^ 2 ≤ -(#Ugt : ℝ) * (dStar - dy) ^ 2 := by
          have hsq : 0 ≤ (dStar - dy) ^ 2 := sq_nonneg _
          nlinarith
        conv_rhs => rw [hsplitU]
        rw [Finset.sum_union hdisjU]
        linarith
      have hT_r : (#(T ∩ A) : ℝ) + (#(T ∩ B) : ℝ) = dStar - 1 := by
        have h1 : (#(T ∩ A) : ℝ) + (#(T ∩ B) : ℝ) = (#T : ℝ) := by exact_mod_cast hT_inter_card
        have h2 : (#T : ℝ) = dStar - 1 := by
          dsimp only [dStar]
          rw [hT_card, Nat.cast_sub (by omega : 1 ≤ G.degree uStar), Nat.cast_one]
        exact h1.trans h2
      have hdStar_gt : dy + 1 ≤ dStar := by dsimp only [dy, dStar]; exact_mod_cast huStar_gt
      have hdStar_le : dStar ≤ dx := by dsimp only [dx, dStar]; exact_mod_cast hdeg_le_x uStar
      have hAB_lb : (dStar - 1) * (p * (2 * (dx - dy) + p)) ≤
          (∑ a ∈ A, ((dx + p - (G.degree a : ℝ)) ^ 2 - (dx - (G.degree a : ℝ)) ^ 2)) +
          (∑ _b ∈ B, 2 * p * (dx - dy + p)) := by
        have h := add_le_add hA_lb hB_lb
        rw [← add_mul, hT_r] at h
        exact h
      have hpos : 0 < (dStar - 1) * (p * (2 * (dx - dy) + p)) +
          (-p * (dStar - dy) ^ 2) + 4 * p * (dx - dy + p) := by
        have hfactor : (dStar - 1) * (p * (2 * (dx - dy) + p)) +
            (-p * (dStar - dy) ^ 2) + 4 * p * (dx - dy + p) =
            p * ((dStar - 1) * (2 * (dx - dy) + p) + 4 * (dx - dy + p) - (dStar - dy) ^ 2) := by
          ring
        rw [hfactor]
        refine mul_pos (by linarith) ?_
        have hstep : (dStar - 1) * (2 * (dStar - dy) + 1) + 4 * (dStar - dy + 1) -
            (dStar - dy) ^ 2 = (dStar - dy) ^ 2 + 2 * (dStar - dy) * (dy + 1) + dStar + 3 := by
          ring
        nlinarith
      linarith
    · -- Subcase A1: every u ∈ U has degree ≤ dy
      have hU_le : ∀ u ∈ U, G.degree u ≤ G.degree y := by
        intro u hu
        by_contra hlt
        push Not at hlt
        exact hUgt ⟨u, Finset.mem_filter.mpr ⟨hu, hlt⟩⟩
      have hAsum : 0 ≤ ∑ a ∈ A,
          ((dx + p - (G.degree a : ℝ)) ^ 2 - (dx - (G.degree a : ℝ)) ^ 2) :=
        Finset.sum_nonneg hA_nonneg
      have hBsum : 0 ≤ ∑ _b ∈ B, 2 * p * (dx - dy + p) :=
        Finset.sum_nonneg fun _ _ => hB_term_nonneg
      have hUsum : 0 ≤ ∑ u ∈ U,
          ((dx + p - (G.degree u : ℝ)) ^ 2 - (dy - (G.degree u : ℝ)) ^ 2) := by
        refine Finset.sum_nonneg fun u hu => ?_
        have hdu : (G.degree u : ℝ) ≤ dy := by dsimp only [dy]; exact_mod_cast hU_le u hu
        nlinarith
      have hxy_pos : 0 < 4 * p * (dx - dy + p) := by nlinarith
      linarith
  · -- ¬G.Adj x y, so y ∈ W
    have hyW : y ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy.symm, hxy_adj⟩
    have hU_deg_le : ∀ u ∈ U, G.degree u ≤ G.degree y := by
      intro u hu
      have hu_prop := hU_prop u hu
      have huS : u ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_univ u, hu_prop.2.1, y, hyW, hu_prop.1.symm⟩
      exact hy_max u huS
    by_cases hB_ne : (G.neighborFinset x ∩ G.neighborFinset y).Nonempty
    · -- Case B: x and y are non-adjacent with a common neighbor
      obtain ⟨b, hb⟩ := hB_ne
      have hb_adj := Finset.mem_inter.mp hb
      refine ⟨shiftEdges G x y U, inferInstance,
        shiftEdges_connected_of_common_neighbor hG hxy hU_prop
          ((G.mem_neighborFinset x b).mp hb_adj.1) ((G.mem_neighborFinset y b).mp hb_adj.2),
        card_edgeFinset_shiftEdges G hxy hU_prop, ?_⟩
      have hdiff := sigmaIrregularity_shiftEdges_sub G hxy hU_prop
      dsimp only at hdiff
      rw [hC_empty_U, Finset.sum_empty, add_zero] at hdiff
      simp only [hxy_adj, ↓reduceIte, add_zero] at hdiff
      set A := (G.neighborFinset x \ G.neighborFinset y).erase y
      set B := G.neighborFinset x ∩ G.neighborFinset y
      set p : ℝ := (#U : ℝ)
      have hp_ge1 : (1 : ℝ) ≤ p := by dsimp only [p]; exact_mod_cast Finset.card_pos.mpr hU_ne
      have hAsum : 0 ≤ ∑ a ∈ A,
          ((dx + p - (G.degree a : ℝ)) ^ 2 - (dx - (G.degree a : ℝ)) ^ 2) := by
        refine Finset.sum_nonneg fun a _ => ?_
        have hda : (G.degree a : ℝ) ≤ dx := by dsimp only [dx]; exact_mod_cast hdeg_le_x a
        nlinarith
      have hUsum : 0 ≤ ∑ u ∈ U,
          ((dx + p - (G.degree u : ℝ)) ^ 2 - (dy - (G.degree u : ℝ)) ^ 2) := by
        refine Finset.sum_nonneg fun u hu => ?_
        have hdu : (G.degree u : ℝ) ≤ dy := by dsimp only [dy]; exact_mod_cast hU_deg_le u hu
        nlinarith
      have hBcard : (1 : ℝ) ≤ (#B : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨b, hb⟩
      have hBsum : 0 < ∑ _b ∈ B, 2 * p * (dx - dy + p) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hterm : 0 < 2 * p * (dx - dy + p) := by nlinarith
        nlinarith
      linarith
    · -- Case C: x and y are non-adjacent with no common neighbors
      have hB_empty : G.neighborFinset x ∩ G.neighborFinset y = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hB_ne
      have hNy_sub_W : G.neighborFinset y ⊆ W := by
        intro u hu
        rw [mem_neighborFinset] at hu
        have hux : u ≠ x := fun h => hxy_adj (h ▸ hu.symm)
        have hnxu : ¬G.Adj x u := fun h => by
          have hmem : u ∈ G.neighborFinset x ∩ G.neighborFinset y :=
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x u).mpr h,
              (G.mem_neighborFinset y u).mpr hu⟩
          rw [hB_empty] at hmem
          exact Finset.notMem_empty u hmem
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hux, hnxu⟩
      obtain ⟨u₀, hyu₀, q, hyq⟩ := exists_neighbor_with_avoiding_walk hG hxy
      let M : Finset V := (G.neighborFinset y).erase u₀
      have hu₀_notM : u₀ ∉ M := Finset.notMem_erase u₀ _
      have hM_prop : ∀ u ∈ M, G.Adj y u ∧ u ≠ x ∧ ¬G.Adj x u := by
        intro u hu
        have huy : u ∈ G.neighborFinset y := (Finset.mem_erase.mp hu).2
        have huW : u ∈ W := hNy_sub_W huy
        have h := (Finset.mem_filter.mp huW).2
        exact ⟨(G.mem_neighborFinset y u).mp huy, h.1, h.2⟩
      refine ⟨shiftEdges G x y M, inferInstance,
        shiftEdges_connected_of_avoiding_walk hG hxy hM_prop hyu₀ hu₀_notM q hyq,
        card_edgeFinset_shiftEdges G hxy hM_prop, ?_⟩
      have hdiff := sigmaIrregularity_shiftEdges_sub G hxy hM_prop
      dsimp only at hdiff
      have hA_eq : (G.neighborFinset x \ G.neighborFinset y).erase y = G.neighborFinset x := by
        ext a
        simp only [Finset.mem_erase, Finset.mem_sdiff, mem_neighborFinset]
        constructor
        · exact fun h => h.2.1
        · intro hxa
          refine ⟨fun hay => hxy_adj (hay ▸ hxa), hxa, fun hya => ?_⟩
          have hmem : a ∈ G.neighborFinset x ∩ G.neighborFinset y :=
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x a).mpr hxa,
              (G.mem_neighborFinset y a).mpr hya⟩
          rw [hB_empty] at hmem
          exact Finset.notMem_empty a hmem
      have hC_eq : ((G.neighborFinset y \ G.neighborFinset x).erase x) \ M = {u₀} := by
        ext c
        simp only [Finset.mem_sdiff, Finset.mem_erase, mem_neighborFinset, M, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨_, hcy, _⟩, hnot⟩
          by_contra hcu₀
          exact hnot ⟨hcu₀, hcy⟩
        · intro hcu₀
          rw [hcu₀]
          have hu₀W : u₀ ∈ W := hNy_sub_W ((G.mem_neighborFinset y u₀).mpr hyu₀)
          have h := (Finset.mem_filter.mp hu₀W).2
          exact ⟨⟨h.1, hyu₀, h.2⟩, fun h' => h'.1 rfl⟩
      rw [hA_eq, hB_empty, hC_eq, Finset.sum_empty, Finset.sum_singleton, add_zero] at hdiff
      simp only [hxy_adj, ↓reduceIte, add_zero] at hdiff
      set p : ℝ := (#M : ℝ)
      have hM_card : #M = G.degree y - 1 := by
        rw [Finset.card_erase_of_mem ((G.mem_neighborFinset y u₀).mpr hyu₀),
          card_neighborFinset_eq_degree]
      have hp_eq : p = dy - 1 := by
        dsimp only [p, dy]
        rw [hM_card, Nat.cast_sub (by omega : 1 ≤ G.degree y), Nat.cast_one]
      have hp_ge1 : (1 : ℝ) ≤ p := by linarith
      have hNy_deg_le : ∀ u ∈ G.neighborFinset y, G.degree u ≤ G.degree y := by
        intro u hu
        have huW : u ∈ W := hNy_sub_W hu
        have hu_prop := (Finset.mem_filter.mp huW).2
        have huS : u ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_univ u, hu_prop.1, y, hyW, ((G.mem_neighborFinset y u).mp hu).symm⟩
        exact hy_max u huS
      have hAsum : 2 * p ^ 2 ≤
          ∑ a ∈ G.neighborFinset x,
            ((dx + p - (G.degree a : ℝ)) ^ 2 - (dx - (G.degree a : ℝ)) ^ 2) := by
        calc 2 * p ^ 2
            ≤ dx * p ^ 2 := by nlinarith
          _ = (#(G.neighborFinset x) : ℝ) * p ^ 2 := by rw [card_neighborFinset_eq_degree]
          _ = ∑ _a ∈ G.neighborFinset x, p ^ 2 := by simp
          _ ≤ ∑ a ∈ G.neighborFinset x,
                ((dx + p - (G.degree a : ℝ)) ^ 2 - (dx - (G.degree a : ℝ)) ^ 2) := by
              refine Finset.sum_le_sum fun a _ => ?_
              have hda : (G.degree a : ℝ) ≤ dx := by dsimp only [dx]; exact_mod_cast hdeg_le_x a
              nlinarith
      have hMsum : 0 ≤ ∑ u ∈ M,
          ((dx + p - (G.degree u : ℝ)) ^ 2 - (dy - (G.degree u : ℝ)) ^ 2) := by
        refine Finset.sum_nonneg fun u hu => ?_
        have hdu : (G.degree u : ℝ) ≤ dy := by
          dsimp only [dy]
          exact_mod_cast hNy_deg_le u (Finset.mem_erase.mp hu).2
        nlinarith
      have hdu₀_ge1 : (1 : ℝ) ≤ (G.degree u₀ : ℝ) := by
        have h1 : 1 ≤ G.degree u₀ := by
          rw [← card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨y, (G.mem_neighborFinset u₀ y).mpr hyu₀.symm⟩
        exact_mod_cast h1
      have hdu₀_le_dy : (G.degree u₀ : ℝ) ≤ dy := by
        dsimp only [dy]
        exact_mod_cast hNy_deg_le u₀ ((G.mem_neighborFinset y u₀).mpr hyu₀)
      have hC_lb : -p ^ 2 ≤
          (dy - p - (G.degree u₀ : ℝ)) ^ 2 - (dy - (G.degree u₀ : ℝ)) ^ 2 := by
        nlinarith
      nlinarith

/-- **Lemma 2**: every connected $k$-cyclic graph maximizing the
$\sigma$-irregularity over all connected $k$-cyclic graphs of the same order `n` has maximum
degree `n - 1`. -/
theorem lemma_maxDegree_eq_card_sub_one_of_isMax {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hG : IsConnectedKCyclic G k)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      IsConnectedKCyclic H k → H.sigmaIrregularity ≤ G.sigmaIrregularity) :
    G.maxDegree = Fintype.card V - 1 := by
  have hle : G.maxDegree ≤ Fintype.card V - 1 := maxDegree_le_card_sub_one G hG.connected
  by_contra hne
  have hlt : G.maxDegree < Fintype.card V - 1 := lt_of_le_of_ne hle hne
  obtain ⟨G', _, hconn', hcard', hσ⟩ :=
    exists_connected_same_size_sigmaIrregularity_gt G hG.connected hlt
  have hG'_k : IsConnectedKCyclic G' k := by
    rw [isConnectedKCyclic_iff] at hG ⊢
    exact ⟨hconn', by omega⟩
  have hle' := hmax G' hG'_k
  linarith

/-- Any connected $k$-cyclic graph whose maximum degree is strictly less than `|V| - 1` is
strictly dominated in $\sigma$-irregularity by a connected $k$-cyclic graph on the same vertex
set having maximum degree `|V| - 1`. -/
theorem exists_maxDegree_eq_card_sub_one_sigmaIrregularity_gt {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hG : IsConnectedKCyclic G k) (hΔ : G.maxDegree < Fintype.card V - 1) :
    ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
      IsConnectedKCyclic G' k ∧ G'.maxDegree = Fintype.card V - 1 ∧
      G.sigmaIrregularity < G'.sigmaIrregularity := by
  classical
  let F : Finset (SimpleGraph V) :=
    Finset.univ.filter (fun H => @IsConnectedKCyclic V _ H (Classical.decRel H.Adj) k)
  have hG_mem : G ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ G,
      (isConnectedKCyclic_congr_decidable G _ (Classical.decRel G.Adj) k).mp hG⟩
  obtain ⟨GStar, hGStar_mem, hGStar_max⟩ :=
    Finset.exists_max_image F
      (fun H => @SimpleGraph.sigmaIrregularity V _ H (Classical.decRel H.Adj))
      ⟨G, hG_mem⟩
  have hGStar_k : @IsConnectedKCyclic V _ GStar (Classical.decRel GStar.Adj) k :=
    (Finset.mem_filter.mp hGStar_mem).2
  have hGStar_isMax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      IsConnectedKCyclic H k →
        H.sigmaIrregularity ≤
          @SimpleGraph.sigmaIrregularity V _ GStar (Classical.decRel GStar.Adj) := by
    intro H instH hH
    have hH_mem : H ∈ F :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ H,
        (isConnectedKCyclic_congr_decidable H instH (Classical.decRel H.Adj) k).mp hH⟩
    rw [SimpleGraph.sigmaIrregularity_congr_decidable H instH (Classical.decRel H.Adj)]
    exact hGStar_max H hH_mem
  let _ : DecidableRel GStar.Adj := Classical.decRel GStar.Adj
  have hGStar_deg : GStar.maxDegree = Fintype.card V - 1 :=
    lemma_maxDegree_eq_card_sub_one_of_isMax GStar hGStar_k hGStar_isMax
  obtain ⟨G₁, inst₁, hconn₁, hcard₁, hσ₁⟩ :=
    exists_connected_same_size_sigmaIrregularity_gt G hG.connected hΔ
  have hG₁_k : @IsConnectedKCyclic V _ G₁ inst₁ k := by
    rw [isConnectedKCyclic_iff] at hG ⊢
    exact ⟨hconn₁, by omega⟩
  have hG₁_le : @SimpleGraph.sigmaIrregularity V _ G₁ inst₁ ≤ GStar.sigmaIrregularity :=
    @hGStar_isMax G₁ inst₁ hG₁_k
  exact ⟨GStar, Classical.decRel GStar.Adj, hGStar_k, hGStar_deg, lt_of_lt_of_le hσ₁ hG₁_le⟩

end MainTheorem

end Papers.arxiv_2207_04101

end
