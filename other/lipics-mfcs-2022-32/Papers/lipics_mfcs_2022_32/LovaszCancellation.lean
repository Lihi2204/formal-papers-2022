module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yijia Chen, Jörg Flum, Mingjun Liu, and
   Zhiyang Xun, "On Algorithms Based on Finitely Many Homomorphism Counts", lipics-mfcs-2022-32,
   DOI: https://doi.org/10.4230/LIPIcs.MFCS.2022.32. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2022_32.Defs
public import Papers.lipics_mfcs_2022_32.MorphismEquiv
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import PaperLib.Combinatorics.SimpleGraph.OddGirth

/-!
# Bipartite Graphs and the Lovász Cancellation Law (Section 7, Lemma 7.8 & Theorem 7.9)

Formalization of Lemma 7.8 and Theorem 7.9 (Lovász Cancellation Law) from Section 7 of
Chen, Flum, Liu, and Xun (MFCS 2022):
- **Lemma 7.8 (a)–(e)**: characterizations of bipartite graphs via `hom(·, P₂)`, homomorphism
  positivity into graphs with an edge, absence of odd cycles, and vanishing of `hom(F, G)` for
  non-bipartite `F` and bipartite `G`.
- **Lemma 7.8 (f)** and two explicit counterexamples documenting the exact hypotheses needed for
  bipartite determination (`C₆` vs. `2 K₃` when the comparison graph is not bipartite, and `E₂`
  vs. `K₂` when `F ≤ G` is the edge-count preorder rather than `|V(F)| ≤ |V(G)|`).
- **Theorem 7.9 (Lovász Cancellation Law)**: a finite nonempty graph `H` is non-bipartite if and
  only if tensor product with `H` is cancellative up to isomorphism (`F × H ≅ G × H → F ≅ G`).
  Proved unconditionally under standard Lean axioms via `C₆ × H ≅ (2 K₃) × H` (bipartite case)
  and odd-cycle subdivided multigraphs, weighted Lovász isomorphism, and real-symmetric spectral
  odd-root uniqueness (non-bipartite case).
-/

public section

namespace Papers.lipics_mfcs_2022_32

open SimpleGraph Matrix

section Lemma78Bipartite

variable {V W : Type*}

private lemma homCount_ne_zero_iff [Finite V] [Finite W] {F : SimpleGraph V} {G : SimpleGraph W} :
    homCount F G ≠ 0 ↔ Nonempty (F →g G) :=
  Nat.pos_iff_ne_zero.symm.trans homCount_pos_iff

private lemma fin2_iff_of_ne {a b c d : Fin 2} (hab : a ≠ b) (hcd : c ≠ d) :
    a = c ↔ b = d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all

private lemma fin2_eq_flip_of_ne {a b : Fin 2} (h : a ≠ b) :
    (if b = 0 then (1 : Fin 2) else 0) = a := by
  fin_cases a <;> fin_cases b <;> simp_all

private lemma fin2_not_three_pairwise_ne {a b c : Fin 2}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

/-- Isomorphism between the 2-vertex path `P₂` (`pathGraph 2`) and the 2-vertex clique `K₂`
(`completeGraph (Fin 2)`). -/
def pathGraphTwoIsoCompleteTwo : SimpleGraph.pathGraph 2 ≃g completeGraph (Fin 2) where
  toEquiv := Equiv.refl (Fin 2)
  map_rel_iff' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide

/-- **Lemma 7.8 (a)** (`K₂` form): a finite graph `G` is bipartite iff `hom(G, K₂) ≠ 0`. -/
theorem lemma_7_8_a_complete [Finite V] (G : SimpleGraph V) :
    G.IsBipartite ↔ homCount G (completeGraph (Fin 2)) ≠ 0 := by
  rw [SimpleGraph.IsBipartite, homCount_ne_zero_iff]
  constructor
  · rintro ⟨c⟩
    exact ⟨{ toFun := c, map_rel' := fun h ↦ c.valid h }⟩
  · rintro ⟨f⟩
    exact ⟨{ toFun := f, map_rel' := fun h ↦ f.map_rel h }⟩

/-- **Lemma 7.8 (a)**: a finite graph `G` is bipartite iff `hom(G, P₂) ≠ 0`. -/
theorem lemma_7_8_a [Finite V] (G : SimpleGraph V) :
    G.IsBipartite ↔ homCount G (SimpleGraph.pathGraph 2) ≠ 0 := by
  rw [homCount_congr Iso.refl pathGraphTwoIsoCompleteTwo]
  exact lemma_7_8_a_complete G

/-- **Lemma 7.8 (b)**: if `G` is connected and bipartite, then `hom(G, P₂) = 2`. -/
theorem lemma_7_8_b {G : SimpleGraph V}
    (hconn : G.Connected) (hbip : G.IsBipartite) :
    homCount G (SimpleGraph.pathGraph 2) = 2 := by
  rw [homCount_congr Iso.refl pathGraphTwoIsoCompleteTwo]
  obtain ⟨v₀⟩ := hconn.nonempty
  obtain ⟨c₀⟩ := hbip
  have hwalk_xor : ∀ (f : G →g completeGraph (Fin 2)) {u v : V} (p : G.Walk u v),
      (f u = c₀ u ↔ f v = c₀ v) := by
    intro f u v p
    induction p with
    | nil => exact Iff.rfl
    | @cons a b c hab _ ih =>
      exact (fin2_iff_of_ne (f.map_rel hab) (c₀.valid hab)).trans ih
  let flip : Fin 2 → Fin 2 := fun x ↦ if x = 0 then 1 else 0
  have hflip_ne : ∀ x y : Fin 2, x ≠ y → flip x ≠ flip y := by
    intro x y; fin_cases x <;> fin_cases y <;> decide
  have e : (G →g completeGraph (Fin 2)) ≃ Fin 2 :=
    { toFun := fun f ↦ f v₀
      invFun := fun b ↦
        if b = c₀ v₀ then { toFun := c₀, map_rel' := fun h ↦ c₀.valid h }
        else { toFun := fun v ↦ flip (c₀ v), map_rel' := fun h ↦ hflip_ne _ _ (c₀.valid h) }
      left_inv := fun f ↦ by
        ext v
        obtain ⟨p⟩ := hconn v₀ v
        have heq := hwalk_xor f p
        dsimp only
        split_ifs with h0
        · exact congrArg Fin.val (heq.mp h0).symm
        · have hvne : f v ≠ c₀ v := fun h ↦ h0 (heq.mpr h)
          exact congrArg Fin.val (fin2_eq_flip_of_ne hvne)
      right_inv := fun b ↦ by
        dsimp only
        split_ifs with h0
        · exact h0.symm
        · exact fin2_eq_flip_of_ne h0 }
  rw [homCount_eq_card_hom, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **Lemma 7.8 (c)**: a finite graph `G` is bipartite iff `hom(G, H) ≠ 0` for every finite graph
`H` with at least one edge. -/
theorem lemma_7_8_c [Finite V] (G : SimpleGraph V) :
    G.IsBipartite ↔ ∀ (H : FinGraph), 0 < H.edgeCount → homCount G H.graph ≠ 0 := by
  constructor
  · intro hbip H hE
    rw [FinGraph.edgeCount_eq_card_edgeSet] at hE
    obtain ⟨⟨e, he⟩⟩ := (Nat.card_pos_iff.mp hE).1
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨f⟩ := (homCount_ne_zero_iff.mp ((lemma_7_8_a_complete G).mp hbip))
      rw [homCount_ne_zero_iff]
      let g : completeGraph (Fin 2) →g H.graph :=
        { toFun := fun i ↦ if i = 0 then u else v
          map_rel' := by
            intro a b hab
            fin_cases a <;> fin_cases b
            · exact (hab rfl).elim
            · exact he
            · exact he.symm
            · exact (hab rfl).elim }
      exact ⟨g.comp f⟩
  · intro hall
    rw [lemma_7_8_a_complete]
    refine hall (FinGraph.complete 2 (by omega)) ?_
    rw [FinGraph.complete_edgeCount]
    refine Nat.card_pos_iff.mpr ⟨⟨⟨s((0 : Fin 2), (1 : Fin 2)), by decide⟩⟩, inferInstance⟩

/-- **Lemma 7.8 (c)** (universal target form): if `G` is bipartite and `H` has at least one edge,
then `hom(G, H) ≠ 0`. -/
theorem homCount_ne_zero_of_isBipartite_of_exists_adj [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.IsBipartite) (hE : ∃ u v : W, H.Adj u v) :
    homCount G H ≠ 0 := by
  obtain ⟨u, v, huv⟩ := hE
  obtain ⟨f⟩ := homCount_ne_zero_iff.mp ((lemma_7_8_a_complete G).mp hG)
  rw [homCount_ne_zero_iff]
  let g : completeGraph (Fin 2) →g H :=
    { toFun := fun i ↦ if i = 0 then u else v
      map_rel' := by
        intro a b hab
        fin_cases a <;> fin_cases b
        · exact (hab rfl).elim
        · exact huv
        · exact huv.symm
        · exact (hab rfl).elim }
  exact ⟨g.comp f⟩

/-- **Lemma 7.8 (d)**: a graph `G` is bipartite iff it contains no cycle of odd length. -/
theorem lemma_7_8_d (G : SimpleGraph V) :
    G.IsBipartite ↔ ¬ ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ Odd c.length :=
  SimpleGraph.isBipartite_iff_not_exists_odd_isCycle

/-- **Lemma 7.8 (e)**: if `G` is bipartite and `F` is not bipartite, then `hom(F, G) = 0`. -/
theorem lemma_7_8_e [Finite V] [Finite W] {F : SimpleGraph V} {G : SimpleGraph W}
    (hG : G.IsBipartite) (hF : ¬ F.IsBipartite) :
    homCount F G = 0 := by
  rw [homCount_eq_zero_iff]
  refine ⟨fun f ↦ hF ?_⟩
  obtain ⟨c⟩ := hG
  exact ⟨c.comp f⟩

/-- **Lemma 7.8 (f)** (sharp repaired form): if `G` and `H` are both bipartite and agree on
`hom(F, ·)` for all bipartite `F` with `|V(F)| ≤ min |V(G)| |V(H)|`, then `G ≃g H`. -/
theorem lemma_7_8_f {G H : FinGraph}
    (hG : G.graph.IsBipartite) (hH : H.graph.IsBipartite)
    (heq : ∀ F : FinGraph, F.graph.IsBipartite → F.n ≤ min G.n H.n →
      homCount F.graph G.graph = homCount F.graph H.graph) :
    G.Iso H := by
  have : Nonempty (Fin G.n) := G.nonempty
  have : Nonempty (Fin H.n) := H.nonempty
  rw [FinGraph.iso_iff]
  refine lovasz_isomorphism_theorem (G := G.graph) (H := H.graph) fun F hFn ↦ ?_
  rw [Fintype.card_fin, Fintype.card_fin] at hFn
  by_cases hFbip : F.graph.IsBipartite
  · exact heq F hFbip hFn
  · rw [lemma_7_8_e hG hFbip, lemma_7_8_e hH hFbip]

/-- Explicit isomorphism `K₂ × H ≃g H ⊕g H` for every bipartite graph `H`. -/
noncomputable def tensorProdCompleteTwoIsoSum {H : SimpleGraph W} (hH : H.IsBipartite) :
    tensorProd (completeGraph (Fin 2)) H ≃g H ⊕g H := by
  let c : H.Coloring (Fin 2) := Classical.choice hH
  have hflip_ne_self : ∀ x : Fin 2, (if x = 0 then (1 : Fin 2) else 0) ≠ x := by
    intro x; fin_cases x <;> decide
  let e : Fin 2 × W ≃ W ⊕ W :=
    { toFun := fun ⟨b, w⟩ ↦ if b = c w then Sum.inl w else Sum.inr w
      invFun := Sum.elim (fun w ↦ (c w, w)) (fun w ↦ (if c w = 0 then 1 else 0, w))
      left_inv := fun ⟨b, w⟩ ↦ by
        dsimp only
        split_ifs with h1
        · subst h1; rfl
        · exact Prod.ext (fin2_eq_flip_of_ne h1) rfl
      right_inv := fun x ↦ by
        cases x with
        | inl w => simp
        | inr w => simp [hflip_ne_self (c w)] }
  refine { toEquiv := e, map_rel_iff' := ?_ }
  intro ⟨b₁, w₁⟩ ⟨b₂, w₂⟩
  change ((H ⊕g H).Adj (if b₁ = c w₁ then Sum.inl w₁ else Sum.inr w₁)
      (if b₂ = c w₂ then Sum.inl w₂ else Sum.inr w₂)) ↔ (b₁ ≠ b₂ ∧ H.Adj w₁ w₂)
  split_ifs with h1 h2 h2
  · change H.Adj w₁ w₂ ↔ b₁ ≠ b₂ ∧ H.Adj w₁ w₂
    constructor
    · intro hadj
      have hne : c w₁ ≠ c w₂ := c.valid hadj
      exact ⟨by rwa [h1, h2], hadj⟩
    · exact And.right
  · have hna : ¬ (H ⊕g H).Adj (Sum.inl w₁) (Sum.inr w₂) := by simp
    simp only [hna, false_iff, not_and]
    intro hne hadj
    exact h2 ((fin2_iff_of_ne hne (c.valid hadj)).mp h1)
  · have hna : ¬ (H ⊕g H).Adj (Sum.inr w₁) (Sum.inl w₂) := by simp
    simp only [hna, false_iff, not_and]
    intro hne hadj
    exact h1 ((fin2_iff_of_ne hne (c.valid hadj)).mpr h2)
  · change H.Adj w₁ w₂ ↔ b₁ ≠ b₂ ∧ H.Adj w₁ w₂
    constructor
    · intro hadj
      have hcne : c w₁ ≠ c w₂ := c.valid hadj
      refine ⟨?_, hadj⟩
      intro heq
      rw [heq] at h1
      exact fin2_not_three_pairwise_ne hcne (Ne.symm h1) (Ne.symm h2)
    · exact And.right

/-- Explicit isomorphism `C₆ ≃g K₃ × K₂`. -/
def cycleSixIsoTensorProdK3K2 :
    SimpleGraph.cycleGraph 6 ≃g tensorProd (completeGraph (Fin 3)) (completeGraph (Fin 2)) where
  toEquiv :=
    { toFun := fun i ↦ (⟨i.val % 3, Nat.mod_lt _ (by omega)⟩,
        ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩)
      invFun := fun ⟨a, b⟩ ↦
        ⟨(4 * a.val + 3 * b.val) % 6, Nat.mod_lt _ (by omega)⟩
      left_inv := fun i ↦ by fin_cases i <;> decide
      right_inv := fun ⟨a, b⟩ ↦ by fin_cases a <;> fin_cases b <;> decide }
  map_rel_iff' := by
    intro i j
    simp only [tensorProd_adj, completeGraph_eq_top, top_adj]
    fin_cases i <;> fin_cases j <;> decide

/-- Explicit isomorphism `C₆ × H ≃g (K₃ ⊕g K₃) × H` for every bipartite graph `H`. -/
noncomputable def cycleSixTensorProdIsoOfBipartite {H : SimpleGraph W} (hH : H.IsBipartite) :
    tensorProd (SimpleGraph.cycleGraph 6) H ≃g
      tensorProd (completeGraph (Fin 3) ⊕g completeGraph (Fin 3)) H := by
  let e1 : tensorProd (SimpleGraph.cycleGraph 6) H ≃g
      tensorProd (tensorProd (completeGraph (Fin 3)) (completeGraph (Fin 2))) H :=
    { toEquiv := Equiv.prodCongr cycleSixIsoTensorProdK3K2.toEquiv (Equiv.refl W)
      map_rel_iff' := by
        intro ⟨i₁, w₁⟩ ⟨i₂, w₂⟩
        change ((tensorProd (completeGraph (Fin 3)) (completeGraph (Fin 2))).Adj
              (cycleSixIsoTensorProdK3K2 i₁) (cycleSixIsoTensorProdK3K2 i₂) ∧ H.Adj w₁ w₂) ↔
          ((SimpleGraph.cycleGraph 6).Adj i₁ i₂ ∧ H.Adj w₁ w₂)
        rw [cycleSixIsoTensorProdK3K2.map_rel_iff] }
  let e2 : tensorProd (tensorProd (completeGraph (Fin 3)) (completeGraph (Fin 2))) H ≃g
      tensorProd (completeGraph (Fin 3)) (tensorProd (completeGraph (Fin 2)) H) :=
    { toEquiv := Equiv.prodAssoc (Fin 3) (Fin 2) W
      map_rel_iff' := by
        intro ⟨⟨a₁, b₁⟩, w₁⟩ ⟨⟨a₂, b₂⟩, w₂⟩
        simp [tensorProd_adj, and_assoc] }
  let e3 : tensorProd (completeGraph (Fin 3)) (tensorProd (completeGraph (Fin 2)) H) ≃g
      tensorProd (completeGraph (Fin 3)) (H ⊕g H) :=
    { toEquiv := Equiv.prodCongr (Equiv.refl (Fin 3)) (tensorProdCompleteTwoIsoSum hH).toEquiv
      map_rel_iff' := by
        intro ⟨a₁, x₁⟩ ⟨a₂, x₂⟩
        change ((completeGraph (Fin 3)).Adj a₁ a₂ ∧
            (H ⊕g H).Adj (tensorProdCompleteTwoIsoSum hH x₁)
              (tensorProdCompleteTwoIsoSum hH x₂)) ↔
          ((completeGraph (Fin 3)).Adj a₁ a₂ ∧
            (tensorProd (completeGraph (Fin 2)) H).Adj x₁ x₂)
        rw [(tensorProdCompleteTwoIsoSum hH).map_rel_iff] }
  let e4 : tensorProd (completeGraph (Fin 3)) (H ⊕g H) ≃g
      tensorProd (completeGraph (Fin 3) ⊕g completeGraph (Fin 3)) H :=
    { toEquiv :=
        (Equiv.prodSumDistrib (Fin 3) W W).trans (Equiv.sumProdDistrib (Fin 3) (Fin 3) W).symm
      map_rel_iff' := by
        intro ⟨a₁, x₁⟩ ⟨a₂, x₂⟩
        cases x₁ <;> cases x₂ <;> simp [tensorProd_adj] }
  exact ((e1.trans e2).trans e3).trans e4

/-- `C₆` is bipartite. -/
theorem isBipartite_cycleSix : (SimpleGraph.cycleGraph 6).IsBipartite := by
  refine ⟨{ toFun := fun i ↦ ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩, map_rel' := ?_ }⟩
  intro i j; fin_cases i <;> fin_cases j <;> decide

/-- `K₃ ⊕g K₃` is not bipartite (it contains a triangle). -/
theorem not_isBipartite_twoK3 :
    ¬ (completeGraph (Fin 3) ⊕g completeGraph (Fin 3)).IsBipartite := by
  rintro ⟨c⟩
  have h01 : c (Sum.inl 0) ≠ c (Sum.inl 1) := c.valid (by decide : (completeGraph (Fin 3)).Adj 0 1)
  have h02 : c (Sum.inl 0) ≠ c (Sum.inl 2) := c.valid (by decide : (completeGraph (Fin 3)).Adj 0 2)
  have h12 : c (Sum.inl 1) ≠ c (Sum.inl 2) := c.valid (by decide : (completeGraph (Fin 3)).Adj 1 2)
  exact fin2_not_three_pairwise_ne h01 h02 h12

/-- `C₆` and `2 K₃` are not isomorphic. -/
theorem not_iso_cycleSix_twoK3 :
    IsEmpty (SimpleGraph.cycleGraph 6 ≃g (completeGraph (Fin 3) ⊕g completeGraph (Fin 3))) :=
  ⟨fun e ↦ not_isBipartite_twoK3 ⟨isBipartite_cycleSix.some.comp e.symm.toHom⟩⟩

/-- **Formalization Note witness 1 (Lemma 7.8 (f))**: `G = C₆` (bipartite) and `H = 2 K₃`
(non-bipartite) satisfy `hom(F, C₆) = hom(F, 2 K₃)` for *every* bipartite graph `F`, yet
`C₆ ≇ 2 K₃`. Thus Lemma 7.8 (f) requires the comparison graph `H` to be bipartite as well. -/
theorem lemma_7_8_f_counterexample_nonbipartite :
    let G := FinGraph.cycle 6 (by omega)
    let H := (FinGraph.complete 3 (by omega)).disjUnion (FinGraph.complete 3 (by omega))
    G.graph.IsBipartite ∧ ¬ H.graph.IsBipartite ∧ ¬ G.Iso H ∧
      ∀ F : FinGraph, F.graph.IsBipartite → homCount F.graph G.graph = homCount F.graph H.graph :=
  by
  intro G H
  have hK2bip : (completeGraph (Fin 2)).IsBipartite :=
    ⟨{ toFun := id, map_rel' := fun h ↦ h }⟩
  have hHiso : H.graph ≃g completeGraph (Fin 3) ⊕g completeGraph (Fin 3) :=
    FinGraph.isoDisjUnion _ _
  refine ⟨isBipartite_cycleSix, fun hHb ↦ not_isBipartite_twoK3 ⟨hHb.some.comp hHiso.symm.toHom⟩,
    fun hIso ↦ let ⟨e⟩ := FinGraph.iso_iff.mp hIso; not_iso_cycleSix_twoK3.false (e.trans hHiso),
    fun F hFbip ↦ ?_⟩
  have hpos : 0 < homCount F.graph (completeGraph (Fin 2)) :=
    Nat.pos_of_ne_zero ((lemma_7_8_a_complete F.graph).mp hFbip)
  have hprod : homCount F.graph (tensorProd G.graph (completeGraph (Fin 2))) =
      homCount F.graph (tensorProd H.graph (completeGraph (Fin 2))) := by
    have eProd : tensorProd G.graph (completeGraph (Fin 2)) ≃g
        tensorProd H.graph (completeGraph (Fin 2)) :=
      (cycleSixTensorProdIsoOfBipartite hK2bip).trans
        { toEquiv := Equiv.prodCongr hHiso.symm.toEquiv (Equiv.refl (Fin 2))
          map_rel_iff' := by
            intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
            change (tensorProd H.graph _).Adj (hHiso.symm a₁, b₁) (hHiso.symm a₂, b₂) ↔
              (tensorProd _ _).Adj (a₁, b₁) (a₂, b₂)
            rw [tensorProd_adj, tensorProd_adj, hHiso.symm.map_rel_iff] }
    exact homCount_congr Iso.refl eProd
  rw [homCount_tensorProd_right, homCount_tensorProd_right] at hprod
  exact Nat.eq_of_mul_eq_mul_right hpos hprod

/-- **Formalization Note witness 2 (Lemma 7.8 (f))**: even when *both* `G` and `H` are bipartite,
restricting to `F ≤ G` (in the paper's edge-count preorder `FinGraph.le`) fails: `G = E₂` and
`H = K₂` are both bipartite and agree on `hom(F, ·)` for all bipartite `F ≤ E₂`, yet `E₂ ≇ K₂`. -/
theorem lemma_7_8_f_counterexample_edgeOrder :
    let G := FinGraph.edgeless 2 (by omega)
    let H := FinGraph.complete 2 (by omega)
    G.graph.IsBipartite ∧ H.graph.IsBipartite ∧ ¬ G.Iso H ∧
      ∀ F : FinGraph, F.graph.IsBipartite → F.le G →
        homCount F.graph G.graph = homCount F.graph H.graph := by
  intro G H
  have hGbip : G.graph.IsBipartite :=
    ⟨{ toFun := fun _ ↦ 0, map_rel' := fun h ↦ False.elim h }⟩
  have hHbip : H.graph.IsBipartite :=
    ⟨{ toFun := id, map_rel' := fun h ↦ h }⟩
  have hnotIso : ¬ G.Iso H := by
    intro hIso
    obtain ⟨e⟩ := FinGraph.iso_iff.mp hIso
    have hadj : H.graph.Adj (0 : Fin 2) (1 : Fin 2) := (by decide : (completeGraph (Fin 2)).Adj 0 1)
    exact (e.symm.map_rel_iff.mpr hadj : G.graph.Adj (e.symm (0 : Fin 2)) (e.symm (1 : Fin 2)))
  refine ⟨hGbip, hHbip, hnotIso, fun F _ hFle ↦ ?_⟩
  have hGedge : G.edgeCount = 0 := by
    rw [FinGraph.edgeCount_eq_card_edgeSet]
    have hemp : IsEmpty G.graph.edgeSet := ⟨fun ⟨e, he⟩ ↦ by
      induction e using Sym2.ind with
      | _ u v => exact he⟩
    exact Nat.card_eq_zero.mpr (Or.inl hemp)
  have hFbot : F.graph = ⊥ := by
    rcases FinGraph.le_iff.mp hFle with hlt | ⟨_, hed⟩
    · have hFn1 : F.n = 1 := by
        have := F.hn; rw [show G.n = 2 from FinGraph.edgeless_n 2 (by omega)] at hlt; omega
      ext u v
      simp only [bot_adj, iff_false]
      intro huv
      exact huv.ne (Fin.ext (by have := u.isLt; have := v.isLt; omega))
    · rw [hGedge, Nat.le_zero, FinGraph.edgeCount_eq_card_edgeSet] at hed
      have hemp : IsEmpty F.graph.edgeSet := by
        rcases Nat.card_eq_zero.mp hed with h | h
        · exact h
        · exact False.elim (not_finite F.graph.edgeSet)
      ext u v
      simp only [bot_adj, iff_false]
      intro huv
      exact hemp.false ⟨s(u, v), huv⟩
  rw [hFbot]
  have hcard : ∀ (W : Type) [Fintype W] (K : SimpleGraph W),
      homCount (⊥ : SimpleGraph (Fin F.n)) K = (Fintype.card W) ^ F.n := by
    intro W _ K
    have e : ((⊥ : SimpleGraph (Fin F.n)) →g K) ≃ (Fin F.n → W) :=
      { toFun := fun f ↦ f
        invFun := fun f ↦ { toFun := f, map_rel' := fun h ↦ False.elim h }
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [homCount_eq_card_hom, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun,
      Fintype.card_fin]
  rw [homCount_congr Iso.refl (FinGraph.isoEdgeless 2 (by omega)),
    homCount_congr Iso.refl (FinGraph.isoComplete 2 (by omega))]
  rw [hcard (Fin 2) ⊥, hcard (Fin 2) (completeGraph (Fin 2))]

end Lemma78Bipartite

section Theorem79LovaszCancellation

/-! ### Step 1: Odd-power uniqueness for real symmetric matrices -/

private lemma mulVec_pow_eigenvectorBasis {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (L : ℕ) (i : n) :
    (A ^ L) *ᵥ ⇑(hA.eigenvectorBasis i) =
      (hA.eigenvalues i ^ L) • ⇑(hA.eigenvectorBasis i) := by
  induction L with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hA.mulVec_eigenvectorBasis,
      smul_smul, ← pow_succ]

private lemma isHermitian_pow {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (L : ℕ) :
    (A ^ L)ᵀ = A ^ L := by
  have hAt : Aᵀ = A := by
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hA
  induction L with
  | zero => simp
  | succ k ih =>
    conv_lhs => rw [pow_succ]
    rw [Matrix.transpose_mul, ih, hAt, ← pow_succ']

/-- For real symmetric matrices `X` and `Y` and odd `L`, `X ^ L = Y ^ L` implies `X = Y`. -/
private theorem eq_of_odd_pow_eq_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℝ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    {L : ℕ} (hL : Odd L) (hpow : X ^ L = Y ^ L) :
    X = Y := by
  have hYt : Yᵀ = Y := by
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hY
  have hYLt : (Y ^ L)ᵀ = Y ^ L := isHermitian_pow hY L
  let U : Matrix n n ℝ := hX.eigenvectorUnitary
  let V : Matrix n n ℝ := hY.eigenvectorUnitary
  have hdot : ∀ i j : n,
      dotProduct (⇑(hY.eigenvectorBasis j)) (X *ᵥ ⇑(hX.eigenvectorBasis i)) =
      dotProduct (⇑(hY.eigenvectorBasis j)) (Y *ᵥ ⇑(hX.eigenvectorBasis i)) := by
    intro i j
    have hL_eq :
        dotProduct (⇑(hY.eigenvectorBasis j)) ((X ^ L) *ᵥ ⇑(hX.eigenvectorBasis i)) =
        dotProduct (⇑(hY.eigenvectorBasis j)) ((Y ^ L) *ᵥ ⇑(hX.eigenvectorBasis i)) := by
      rw [hpow]
    have hlhs :
        dotProduct (⇑(hY.eigenvectorBasis j)) ((X ^ L) *ᵥ ⇑(hX.eigenvectorBasis i)) =
        (hX.eigenvalues i ^ L) *
          dotProduct (⇑(hY.eigenvectorBasis j)) (⇑(hX.eigenvectorBasis i)) := by
      rw [mulVec_pow_eigenvectorBasis hX L i, dotProduct_smul, smul_eq_mul]
    have hrhs :
        dotProduct (⇑(hY.eigenvectorBasis j)) ((Y ^ L) *ᵥ ⇑(hX.eigenvectorBasis i)) =
        (hY.eigenvalues j ^ L) *
          dotProduct (⇑(hY.eigenvectorBasis j)) (⇑(hX.eigenvectorBasis i)) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hYLt, mulVec_pow_eigenvectorBasis hY L j,
        smul_dotProduct, smul_eq_mul]
    rw [hlhs, hrhs] at hL_eq
    have hcoeff :
        (hX.eigenvalues i) * dotProduct (⇑(hY.eigenvectorBasis j)) (⇑(hX.eigenvectorBasis i)) =
        (hY.eigenvalues j) * dotProduct (⇑(hY.eigenvectorBasis j)) (⇑(hX.eigenvectorBasis i)) := by
      by_cases h0 : dotProduct (⇑(hY.eigenvectorBasis j)) (⇑(hX.eigenvectorBasis i)) = 0
      · simp [h0]
      · have hev : hX.eigenvalues i ^ L = hY.eigenvalues j ^ L := mul_right_cancel₀ h0 hL_eq
        rw [hL.pow_inj.mp hev]
    rw [hX.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hcoeff,
      dotProduct_mulVec, ← mulVec_transpose, hYt, hY.mulVec_eigenvectorBasis j,
      smul_dotProduct, smul_eq_mul]
  have hmat : Vᵀ * X * U = Vᵀ * Y * U := by
    ext j i
    have h1 : (Vᵀ * X * U) j i =
        dotProduct (⇑(hY.eigenvectorBasis j)) (X *ᵥ ⇑(hX.eigenvectorBasis i)) := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      have hcol : ∀ k, (X * U) k i = (X *ᵥ ⇑(hX.eigenvectorBasis i)) k := fun k ↦ by
        rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp [U]
      simp_rw [hcol]
      rw [dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [V]
    have h2 : (Vᵀ * Y * U) j i =
        dotProduct (⇑(hY.eigenvectorBasis j)) (Y *ᵥ ⇑(hX.eigenvectorBasis i)) := by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      have hcol : ∀ k, (Y * U) k i = (Y *ᵥ ⇑(hX.eigenvectorBasis i)) k := fun k ↦ by
        rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp [U]
      simp_rw [hcol]
      rw [dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [V]
    rw [h1, h2, hdot i j]
  have hVVt : V * Vᵀ = 1 := by
    have := Unitary.coe_mul_star_self hY.eigenvectorUnitary
    simpa [V, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hUUt : U * Uᵀ = 1 := by
    have := Unitary.coe_mul_star_self hX.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  calc X = (V * Vᵀ) * X * (U * Uᵀ) := by rw [hVVt, hUUt, Matrix.one_mul, Matrix.mul_one]
    _ = V * (Vᵀ * X * U) * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = V * (Vᵀ * Y * U) * Uᵀ := by rw [hmat]
    _ = (V * Vᵀ) * Y * (U * Uᵀ) := by simp only [Matrix.mul_assoc]
    _ = Y := by rw [hVVt, hUUt, Matrix.one_mul, Matrix.mul_one]

/-! ### Step 2: Weighted Lovász isomorphism for symmetric real matrices -/

/-- Upper-triangular pair index set `{p : Fin k × Fin k // p.1 ≤ p.2}`. -/
private abbrev UpperPair (k : ℕ) := { p : Fin k × Fin k // p.1 ≤ p.2 }

/-- Weighted homomorphism sum of a symmetric matrix `M` with multigraph multiplicities `D`. -/
private def matHomSum {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (D : UpperPair k → ℕ) : ℝ :=
  ∑ f : Fin k → Fin n, ∏ p : UpperPair k, (M (f p.1.1) (f p.1.2)) ^ D p

/-- Injective weighted homomorphism sum of a symmetric matrix `M` with multiplicities `D`. -/
private def matInjSum {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (D : UpperPair k → ℕ) : ℝ :=
  ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin n ↦ Function.Injective f),
    ∏ p : UpperPair k, (M (f p.1.1) (f p.1.2)) ^ D p

private theorem finite_setoid_fin (k : ℕ) : Finite (Setoid (Fin k)) :=
  Finite.of_injective (fun s : Setoid (Fin k) ↦ s.r) fun _ _ h ↦ by
    ext a b; exact iff_of_eq (congrFun (congrFun h a) b)

private noncomputable def setoidFinset (k : ℕ) : Finset (Setoid (Fin k)) := by
  have := finite_setoid_fin k
  exact (Set.finite_univ (α := Setoid (Fin k))).toFinset

private lemma mem_setoidFinset {k : ℕ} (s : Setoid (Fin k)) : s ∈ setoidFinset k := by
  simp [setoidFinset]

private noncomputable def quotFinEquiv {k : ℕ} (s : Setoid (Fin k)) :
    Quotient s ≃ Fin (Nat.card (Quotient s)) := by
  have : Finite (Quotient s) := Finite.of_surjective (Quotient.mk s) Quotient.mk_surjective
  exact Finite.equivFin (Quotient s)

private noncomputable def quotNormPair {k : ℕ} (s : Setoid (Fin k)) :
    UpperPair k → UpperPair (Nat.card (Quotient s)) := fun p ↦
  let q : Fin k → Fin (Nat.card (Quotient s)) := fun i ↦ quotFinEquiv s (Quotient.mk s i)
  if h : q p.1.1 ≤ q p.1.2 then ⟨(q p.1.1, q p.1.2), h⟩
  else ⟨(q p.1.2, q p.1.1), le_of_not_ge h⟩

private noncomputable def quotMult {k : ℕ} (s : Setoid (Fin k)) (D : UpperPair k → ℕ) :
    UpperPair (Nat.card (Quotient s)) → ℕ := fun p' ↦ by
  classical
  exact ∑ p ∈ Finset.univ.filter (fun p : UpperPair k ↦ quotNormPair s p = p'), D p

private lemma card_quotient_lt_of_ne_bot_fin {k : ℕ} (s : Setoid (Fin k)) (hne : s ≠ ⊥) :
    Nat.card (Quotient s) < k := by
  classical
  have : Fintype (Quotient s) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  have hle : Fintype.card (Quotient s) ≤ k := by
    simpa [Fintype.card_fin] using
      Fintype.card_le_of_surjective (Quotient.mk s) Quotient.mk_surjective
  refine lt_of_le_of_ne hle fun heq ↦ hne ?_
  have hinj : Function.Injective (Quotient.mk s) :=
    ((Fintype.bijective_iff_surjective_and_card (Quotient.mk s)).mpr
      ⟨Quotient.mk_surjective, by simpa [Fintype.card_fin] using heq.symm⟩).1
  ext u v
  exact ⟨fun h ↦ hinj (Quotient.sound h), fun h ↦ h ▸ s.refl u⟩

private lemma matHomSum_eq_sum_quotient {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hMsym : ∀ a b, M a b = M b a) (D : UpperPair k → ℕ) :
    matHomSum M D =
      ∑ s ∈ setoidFinset k, matInjSum M (quotMult s D) := by
  classical
  unfold matHomSum
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun f : Fin k → Fin n ↦ Setoid.ker f)
    (t := setoidFinset k) (fun _ _ ↦ mem_setoidFinset _)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  let r := Nat.card (Quotient s)
  let e : Quotient s ≃ Fin r := quotFinEquiv s
  let q : Fin k → Fin r := fun i ↦ e (Quotient.mk s i)
  have hq_surj : Function.Surjective q := e.surjective.comp Quotient.mk_surjective
  have hq_eq : ∀ i j : Fin k, q i = q j ↔ s.r i j := fun i j ↦ by
    simp only [q, e.injective.eq_iff, Quotient.eq]
  unfold matInjSum
  refine Finset.sum_bij (fun (f : Fin k → Fin n)
      (hf : f ∈ Finset.univ.filter (fun f ↦ Setoid.ker f = s)) ↦
      fun j : Fin r ↦ Quotient.lift f (fun a b hab ↦
        have hker : Setoid.ker f = s := (Finset.mem_filter.mp hf).2
        have h1 : (Setoid.ker f).r a b := hker.symm ▸ hab
        h1) (e.symm j)) ?_ ?_ ?_ ?_
  · intro f hf
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun j₁ j₂ h12 ↦ ?_⟩
    obtain ⟨i₁, hi₁⟩ := hq_surj j₁
    obtain ⟨i₂, hi₂⟩ := hq_surj j₂
    have h1 : e.symm j₁ = Quotient.mk s i₁ := by rw [← hi₁]; exact e.symm_apply_apply _
    have h2 : e.symm j₂ = Quotient.mk s i₂ := by rw [← hi₂]; exact e.symm_apply_apply _
    dsimp only at h12
    rw [h1, h2] at h12
    change f i₁ = f i₂ at h12
    have hsr : s.r i₁ i₂ := (Finset.mem_filter.mp hf).2 ▸ h12
    rw [← hi₁, ← hi₂, (hq_eq i₁ i₂).mpr hsr]
  · intro f₁ hf₁ f₂ hf₂ heq
    funext i
    have h1 := congrFun heq (q i)
    have hmk : e.symm (q i) = Quotient.mk s i := e.symm_apply_apply _
    rw [hmk] at h1
    exact h1
  · intro g hg
    have hginj : Function.Injective g := (Finset.mem_filter.mp hg).2
    refine ⟨g ∘ q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · ext i j
      change g (q i) = g (q j) ↔ s.r i j
      rw [hginj.eq_iff, hq_eq]
    · funext j
      obtain ⟨i, rfl⟩ := hq_surj j
      have hmk : e.symm (q i) = Quotient.mk s i := e.symm_apply_apply _
      rw [hmk]; rfl
  · intro f hf
    let g : Fin r → Fin n := fun j ↦
      Quotient.lift f (fun a b hab ↦
        have hker : Setoid.ker f = s := (Finset.mem_filter.mp hf).2
        have h1 : (Setoid.ker f).r a b := hker.symm ▸ hab
        h1) (e.symm j)
    have hfg : ∀ i : Fin k, f i = g (q i) := fun i ↦ by
      dsimp only [g]
      have hmk : e.symm (q i) = Quotient.mk s i := e.symm_apply_apply _
      rw [hmk]; rfl
    have hprod_eq : ∏ p : UpperPair k, (M (f p.1.1) (f p.1.2)) ^ D p =
        ∏ p : UpperPair k, (M (g (quotNormPair s p).1.1) (g (quotNormPair s p).1.2)) ^ D p := by
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [hfg p.1.1, hfg p.1.2]
      dsimp only [quotNormPair, q, e, r]
      split_ifs
      · rfl
      · rw [hMsym]
    rw [hprod_eq, ← Finset.prod_fiberwise_of_maps_to (g := quotNormPair s)
      (t := (Finset.univ : Finset (UpperPair r))) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun p' _ ↦ ?_
    have hpow : ∏ p ∈ Finset.univ.filter (fun p : UpperPair k ↦ quotNormPair s p = p'),
        (M (g (quotNormPair s p).1.1) (g (quotNormPair s p).1.2)) ^ D p =
        ∏ p ∈ Finset.univ.filter (fun p : UpperPair k ↦ quotNormPair s p = p'),
          (M (g p'.1.1) (g p'.1.2)) ^ D p := by
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      rw [(Finset.mem_filter.mp hp).2]
    rw [hpow, Finset.prod_pow_eq_pow_sum]
    congr 1

/-- If two symmetric `n × n` real matrices have equal weighted homomorphism sums for all `k ≤ n`
and all multiplicity vectors `D`, then they are permutation-similar
(`∃ τ, ∀ i j, M i j = N (τ i) (τ j)`). -/
private theorem exists_perm_eq_of_forall_matHomSum_eq {n : ℕ}
    {M N : Matrix (Fin n) (Fin n) ℝ}
    (hMsym : ∀ a b, M a b = M b a) (hNsym : ∀ a b, N a b = N b a)
    (heq : ∀ (k : ℕ), 1 ≤ k → k ≤ n → ∀ D : UpperPair k → ℕ, matHomSum M D = matHomSum N D) :
    ∃ τ : Equiv.Perm (Fin n), ∀ i j : Fin n, M i j = N (τ i) (τ j) := by
  classical
  cases n with
  | zero => exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | succ m =>
    let n := m + 1
    have hinj_eq : ∀ k ≤ n, 1 ≤ k → ∀ D : UpperPair k → ℕ, matInjSum M D = matInjSum N D := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hkn hk1 D
        have hM := matHomSum_eq_sum_quotient M hMsym D
        have hN := matHomSum_eq_sum_quotient N hNsym D
        have hsum := heq k hk1 hkn D
        rw [hM, hN] at hsum
        have hsplitM := Finset.add_sum_erase (setoidFinset k)
          (fun s ↦ matInjSum M (quotMult s D)) (mem_setoidFinset (⊥ : Setoid (Fin k)))
        have hsplitN := Finset.add_sum_erase (setoidFinset k)
          (fun s ↦ matInjSum N (quotMult s D)) (mem_setoidFinset (⊥ : Setoid (Fin k)))
        have hrest :
            ∑ s ∈ (setoidFinset k).erase ⊥, matInjSum M (quotMult s D) =
            ∑ s ∈ (setoidFinset k).erase ⊥, matInjSum N (quotMult s D) := by
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hsne : s ≠ ⊥ := (Finset.mem_erase.mp hs).1
          have hlt : Nat.card (Quotient s) < k := card_quotient_lt_of_ne_bot_fin s hsne
          have hpos : 1 ≤ Nat.card (Quotient s) := by
            have : Nonempty (Quotient s) := ⟨Quotient.mk s ⟨0, by omega⟩⟩
            have : Finite (Quotient s) := Finite.of_surjective _ Quotient.mk_surjective
            exact Nat.card_pos
          exact ih _ hlt (le_trans (le_of_lt hlt) hkn) hpos _
        rw [← hsplitM, ← hsplitN, hrest] at hsum
        have hbotEq := add_right_cancel hsum
        have hbot_term : ∀ (A : Matrix (Fin n) (Fin n) ℝ), (∀ a b, A a b = A b a) →
            matInjSum A (quotMult (⊥ : Setoid (Fin k)) D) = matInjSum A D := by
          intro A hAsym
          let r := Nat.card (Quotient (⊥ : Setoid (Fin k)))
          let e : Quotient (⊥ : Setoid (Fin k)) ≃ Fin r := quotFinEquiv ⊥
          let q : Fin k → Fin r := fun i ↦ e (Quotient.mk ⊥ i)
          have hqbij : Function.Bijective q := by
            refine ⟨fun i j h ↦ ?_, e.surjective.comp Quotient.mk_surjective⟩
            exact Quotient.exact (e.injective h)
          let qEqv : Fin k ≃ Fin r := Equiv.ofBijective q hqbij
          unfold matInjSum
          refine Finset.sum_bij (fun (g : Fin r → Fin n) _ ↦ g ∘ qEqv) ?_ ?_ ?_ ?_
          · intro g hg
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp hg).2.comp qEqv.injective⟩
          · intro g₁ _ g₂ _ h12
            funext j; have := congrFun h12 (qEqv.symm j); simpa using this
          · intro f hf
            refine ⟨f ∘ qEqv.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp hf).2.comp qEqv.symm.injective⟩, ?_⟩
            funext i; simp
          · intro g _
            symm
            dsimp only [Function.comp_apply]
            have h1 : ∏ p : UpperPair k, (A (g (qEqv p.1.1)) (g (qEqv p.1.2))) ^ D p =
                ∏ p : UpperPair k,
                  (A (g (quotNormPair (⊥ : Setoid (Fin k)) p).1.1)
                    (g (quotNormPair (⊥ : Setoid (Fin k)) p).1.2)) ^ D p := by
              refine Finset.prod_congr rfl fun p _ ↦ ?_
              dsimp only [quotNormPair, qEqv, Equiv.ofBijective_apply, q, e, r]
              split_ifs
              · rfl
              · rw [hAsym]
            rw [h1, ← Finset.prod_fiberwise_of_maps_to (g := quotNormPair (⊥ : Setoid (Fin k)))
              (t := (Finset.univ : Finset (UpperPair r))) (fun _ _ ↦ Finset.mem_univ _)]
            refine Finset.prod_congr rfl fun p' _ ↦ ?_
            have h2 : ∏ p ∈ Finset.univ.filter
                  (fun p : UpperPair k ↦ quotNormPair (⊥ : Setoid (Fin k)) p = p'),
                (A (g (quotNormPair (⊥ : Setoid (Fin k)) p).1.1)
                  (g (quotNormPair (⊥ : Setoid (Fin k)) p).1.2)) ^ D p =
                ∏ p ∈ Finset.univ.filter
                  (fun p : UpperPair k ↦ quotNormPair (⊥ : Setoid (Fin k)) p = p'),
                  (A (g p'.1.1) (g p'.1.2)) ^ D p := by
              refine Finset.prod_congr rfl fun p hp ↦ ?_
              rw [(Finset.mem_filter.mp hp).2]
            rw [h2, Finset.prod_pow_eq_pow_sum]
            congr 1
        rw [hbot_term M hMsym, hbot_term N hNsym] at hbotEq
        exact hbotEq
    let vM : Equiv.Perm (Fin n) → UpperPair n → ℝ := fun σ p ↦ M (σ p.1.1) (σ p.1.2)
    let vN : Equiv.Perm (Fin n) → UpperPair n → ℝ := fun σ p ↦ N (σ p.1.1) (σ p.1.2)
    have hperm_monom : ∀ D : UpperPair n → ℕ,
        ∑ σ : Equiv.Perm (Fin n), ∏ p : UpperPair n, (vM σ p) ^ D p =
        ∑ σ : Equiv.Perm (Fin n), ∏ p : UpperPair n, (vN σ p) ^ D p := by
      intro D
      have hmn := hinj_eq n (le_refl n) (Nat.succ_pos m) D
      have hbijPerm : ∀ (A : Matrix (Fin n) (Fin n) ℝ),
          matInjSum A D =
            ∑ σ : Equiv.Perm (Fin n), ∏ p : UpperPair n, (A (σ p.1.1) (σ p.1.2)) ^ D p :=
        fun A ↦ by
          unfold matInjSum
          refine Finset.sum_bij (fun (f : Fin n → Fin n) hf ↦
            Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
              ⟨(Finset.mem_filter.mp hf).2, rfl⟩)) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro f₁ _ f₂ _ h12
            exact congrArg (fun σ : Equiv.Perm (Fin n) ↦ (σ : Fin n → Fin n)) h12
          · intro σ _
            exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.injective⟩,
              Equiv.ext fun _ ↦ rfl⟩
          · intro f _; rfl
      rw [hbijPerm M, hbijPerm N] at hmn
      exact hmn
    have hpoly : ∀ P : MvPolynomial (UpperPair n) ℝ,
        ∑ σ : Equiv.Perm (Fin n), MvPolynomial.eval (vM σ) P =
        ∑ σ : Equiv.Perm (Fin n), MvPolynomial.eval (vN σ) P := by
      intro P
      induction P using MvPolynomial.induction_on' with
      | monomial d a =>
        simp only [MvPolynomial.eval_monomial, ← Finset.mul_sum]
        congr 1
        have hf : ∀ (v : Equiv.Perm (Fin n) → UpperPair n → ℝ),
            (∑ σ : Equiv.Perm (Fin n), d.prod fun p e ↦ v σ p ^ e) =
              ∑ σ : Equiv.Perm (Fin n), ∏ p : UpperPair n, (v σ p) ^ d p := fun v ↦ by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
        rw [hf vM, hf vN]
        exact hperm_monom d
      | add p q ihp ihq =>
        simp only [map_add, Finset.sum_add_distrib, ihp, ihq]
    let P : MvPolynomial (UpperPair n) ℝ :=
      ∏ τ : Equiv.Perm (Fin n),
        ∑ p : UpperPair n, (MvPolynomial.X p - MvPolynomial.C (vN τ p)) ^ 2
    have hP_eval : ∀ w : UpperPair n → ℝ,
        MvPolynomial.eval w P =
          ∏ τ : Equiv.Perm (Fin n), ∑ p : UpperPair n, (w p - vN τ p) ^ 2 := fun w ↦ by
      simp [P, map_prod, map_sum]
    have hRHS_zero : ∑ σ : Equiv.Perm (Fin n), MvPolynomial.eval (vN σ) P = 0 := by
      refine Finset.sum_eq_zero fun σ _ ↦ ?_
      rw [hP_eval (vN σ)]
      refine Finset.prod_eq_zero (Finset.mem_univ σ) ?_
      simp
    have hLHS_zero : ∑ σ : Equiv.Perm (Fin n), MvPolynomial.eval (vM σ) P = 0 :=
      (hpoly P).trans hRHS_zero
    have hnonneg : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
        0 ≤ MvPolynomial.eval (vM σ) P := fun σ _ ↦ by
      rw [hP_eval]
      exact Finset.prod_nonneg fun τ _ ↦ Finset.sum_nonneg fun p _ ↦ sq_nonneg _
    have hId_zero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hLHS_zero
      (Equiv.refl (Fin n)) (Finset.mem_univ _)
    rw [hP_eval, Finset.prod_eq_zero_iff] at hId_zero
    obtain ⟨τ, _, hτzero⟩ := hId_zero
    have hsq_zero : ∀ p ∈ (Finset.univ : Finset (UpperPair n)),
        (vM (Equiv.refl _) p - vN τ p) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ sq_nonneg _).mp hτzero
    refine ⟨τ, fun i j ↦ ?_⟩
    by_cases hij : i ≤ j
    · have h := sq_eq_zero_iff.mp (hsq_zero ⟨(i, j), hij⟩ (Finset.mem_univ _))
      exact sub_eq_zero.mp h
    · have hji : j ≤ i := le_of_not_ge hij
      have h := sq_eq_zero_iff.mp (hsq_zero ⟨(j, i), hji⟩ (Finset.mem_univ _))
      rw [hMsym i j, hNsym (τ i) (τ j)]
      exact sub_eq_zero.mp h

/-! ### Step 3: Subdivided multigraph gadget and odd-cycle homomorphism positivity -/

/-- Vertex type of the `L`-subdivided multigraph on `k` base vertices with upper-triangular
edge multiplicities `D`. -/
private abbrev SubdivMultiVert (k L : ℕ) (D : UpperPair k → ℕ) :=
  Fin k ⊕ Σ p : UpperPair k, Fin (D p) × Fin (L - 1)

/-- Simple graph obtained from a multigraph on `Fin k` (with multiplicities `D`) by subdividing
each edge copy (including self-loops) into a path of length `L` (`3 ≤ L`). -/
private def subdivMultigraph (k L : ℕ) (_hL : 3 ≤ L) (D : UpperPair k → ℕ) :
    SimpleGraph (SubdivMultiVert k L D) where
  Adj a b :=
    match a, b with
    | Sum.inl u, Sum.inr ⟨p, _, r⟩ =>
        (p.1.1 = u ∧ r.val = 0) ∨ (p.1.2 = u ∧ r.val = L - 2)
    | Sum.inr ⟨p, _, r⟩, Sum.inl u =>
        (p.1.1 = u ∧ r.val = 0) ∨ (p.1.2 = u ∧ r.val = L - 2)
    | Sum.inr ⟨p₁, i₁, r₁⟩, Sum.inr ⟨p₂, i₂, r₂⟩ =>
        p₁ = p₂ ∧ HEq i₁ i₂ ∧ (r₁.val + 1 = r₂.val ∨ r₂.val + 1 = r₁.val)
    | Sum.inl _, Sum.inl _ => False
  symm := ⟨fun a b h ↦ by
    cases a with
    | inl u => cases b with
      | inl v => exact h
      | inr x => exact h
    | inr x => cases b with
      | inl v => exact h
      | inr y => exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩
  loopless := ⟨fun a ↦ by
    cases a with
    | inl u => exact id
    | inr x => rintro ⟨_, _, h | h⟩ <;> omega⟩

/-- If `H` has a closed walk `c` of length `L ≥ 3`, then `hom(subdivMultigraph k L D, H) > 0`. -/
private lemma homCount_subdivMultigraph_pos {W : Type*} [Finite W] {H : SimpleGraph W}
    {u₀ : W} (c : H.Walk u₀ u₀) (hL : 3 ≤ c.length) (k : ℕ) (D : UpperPair k → ℕ) :
    0 < homCount (subdivMultigraph k c.length hL D) H := by
  rw [homCount_pos_iff]
  let f : SubdivMultiVert k c.length D → W := fun x ↦
    match x with
    | Sum.inl _ => u₀
    | Sum.inr ⟨_, _, r⟩ => c.getVert (r.val + 1)
  refine ⟨{ toFun := f, map_rel' := ?_ }⟩
  intro a b hab
  cases a with
  | inl u =>
    cases b with
    | inl v => exact False.elim hab
    | inr x =>
      rcases x with ⟨p, i, r⟩
      rcases hab with ⟨_, hr0⟩ | ⟨_, hrlast⟩
      · have h1 := c.adj_getVert_succ (i := 0) (by omega)
        simpa [f, hr0] using h1
      · have h1 := c.adj_getVert_succ (i := c.length - 1) (by omega)
        have h2 : c.length - 1 + 1 = c.length := by omega
        have h3 : r.val + 1 = c.length - 1 := by omega
        rw [h2, Walk.getVert_length] at h1
        change H.Adj u₀ (c.getVert (r.val + 1))
        rw [h3]
        exact h1.symm
  | inr x =>
    rcases x with ⟨p, i, r⟩
    cases b with
    | inl v =>
      rcases hab with ⟨_, hr0⟩ | ⟨_, hrlast⟩
      · have h1 := c.adj_getVert_succ (i := 0) (by omega)
        simpa [f, hr0] using h1.symm
      · have h1 := c.adj_getVert_succ (i := c.length - 1) (by omega)
        have h2 : c.length - 1 + 1 = c.length := by omega
        have h3 : r.val + 1 = c.length - 1 := by omega
        rw [h2, Walk.getVert_length] at h1
        change H.Adj (c.getVert (r.val + 1)) u₀
        rw [h3]
        exact h1
    | inr y =>
      rcases y with ⟨p₂, i₂, r₂⟩
      rcases hab with ⟨_, _, h1 | h2⟩
      · have hstep := c.adj_getVert_succ (i := r.val + 1) (by have := r₂.isLt; omega)
        have heq : r.val + 1 + 1 = r₂.val + 1 := by omega
        rwa [heq] at hstep
      · have hstep := c.adj_getVert_succ (i := r₂.val + 1) (by have := r.isLt; omega)
        have heq : r₂.val + 1 + 1 = r.val + 1 := by omega
        rw [heq] at hstep
        exact hstep.symm

private def buildWalkFromInternal {V : Type*} (F : SimpleGraph V) (b : V) :
    ∀ (m : ℕ) (u : V) (g : Fin (m + 1) → V),
      F.Adj u (g ⟨0, Nat.succ_pos m⟩) →
      F.Adj (g ⟨m, Nat.lt_succ_self m⟩) b →
      (∀ (r : ℕ) (hr : r + 1 < m + 1), F.Adj (g ⟨r, by omega⟩) (g ⟨r + 1, hr⟩)) →
      { w : F.Walk u b // w.length = m + 2 ∧
        ∀ (r : Fin (m + 1)), w.getVert (r.val + 1) = g r }
  | 0, u, g, h0, h1, _ =>
      ⟨Walk.cons h0 (Walk.cons h1 Walk.nil), rfl, fun r ↦ by fin_cases r; rfl⟩
  | k + 1, u, g, h0, h1, hstep =>
      let g' : Fin (k + 1) → V := fun r ↦ g ⟨r.val + 1, by omega⟩
      let res := buildWalkFromInternal F b k (g ⟨0, by omega⟩) g'
        (hstep 0 (by omega)) h1 (fun r hr ↦ hstep (r + 1) (by omega))
      ⟨Walk.cons h0 res.1, by rw [Walk.length_cons, res.2.1], fun r ↦ by
        cases hr : r.val with
        | zero =>
          have hr0 : r = ⟨0, by omega⟩ := Fin.ext hr
          rw [hr0]
          change res.1.getVert 0 = g ⟨0, by omega⟩
          exact Walk.getVert_zero res.1
        | succ j =>
          have hj : j < k + 1 := by have := r.isLt; omega
          change res.1.getVert (j + 1) = g r
          rw [res.2.2 ⟨j, hj⟩]
          exact congrArg g (Fin.ext hr.symm)⟩

private lemma walk_ext_of_getVert {V : Type*} {F : SimpleGraph V} {b : V} :
    ∀ {u : V} (w₁ w₂ : F.Walk u b),
      w₁.length = w₂.length → (∀ i ≤ w₁.length, w₁.getVert i = w₂.getVert i) → w₁ = w₂
  | _, Walk.nil, Walk.nil, _, _ => rfl
  | _, Walk.nil, Walk.cons _ _, hlen, _ => by simp at hlen
  | _, Walk.cons _ _, Walk.nil, hlen, _ => by simp at hlen
  | _, Walk.cons (v := y) hxy p₁, Walk.cons (v := y') hxy' p₂, hlen, hget => by
      have hy : y = y' := by simpa using hget 1 (by simp)
      subst hy
      have hplen : p₁.length = p₂.length := by simpa using hlen
      have hp : p₁ = p₂ := walk_ext_of_getVert p₁ p₂ hplen fun i hi ↦ by
        simpa using hget (i + 1) (by simp; omega)
      rw [hp]

/-- Bijection between `L`-step walks in `F` from `a` to `b` and `(L - 1)`-tuples of internal
vertices forming consecutive edges (`3 ≤ L`). -/
private def walkEquivInternal {V : Type*} (F : SimpleGraph V) (L : ℕ) (hL : 3 ≤ L) (a b : V) :
    { w : F.Walk a b // w.length = L } ≃
      { g : Fin (L - 1) → V //
          F.Adj a (g ⟨0, by omega⟩) ∧
          F.Adj (g ⟨L - 2, by omega⟩) b ∧
          ∀ (r : ℕ) (hr : r + 1 < L - 1),
            F.Adj (g ⟨r, by omega⟩) (g ⟨r + 1, hr⟩) } := by
  have hm1 : L - 2 + 1 = L - 1 := by omega
  have hm2 : L - 2 + 2 = L := by omega
  let invF : { g : Fin (L - 1) → V //
      F.Adj a (g ⟨0, by omega⟩) ∧
      F.Adj (g ⟨L - 2, by omega⟩) b ∧
      ∀ (r : ℕ) (hr : r + 1 < L - 1),
        F.Adj (g ⟨r, by omega⟩) (g ⟨r + 1, hr⟩) } → { w : F.Walk a b // w.length = L } :=
    fun ⟨g, h0, h1, hstep⟩ ↦
      let g' : Fin (L - 2 + 1) → V := fun r ↦ g (Fin.cast hm1 r)
      have h0' : F.Adj a (g' ⟨0, Nat.succ_pos _⟩) := h0
      have h1' : F.Adj (g' ⟨L - 2, Nat.lt_succ_self _⟩) b := h1
      have hstep' : ∀ (r : ℕ) (hr : r + 1 < L - 2 + 1),
          F.Adj (g' ⟨r, by omega⟩) (g' ⟨r + 1, hr⟩) := fun r hr ↦ hstep r (by omega)
      let res := buildWalkFromInternal F b (L - 2) a g' h0' h1' hstep'
      ⟨res.1, res.2.1.trans hm2⟩
  have hinv_get : ∀ x (r : Fin (L - 1)),
      (invF x).1.getVert (r.val + 1) = x.1 r := by
    intro ⟨g, h0, h1, hstep⟩ r
    dsimp only [invF]
    have hlt : r.val < L - 2 + 1 := by have := r.isLt; omega
    have hget := (buildWalkFromInternal F b (L - 2) a
      (fun s ↦ g (Fin.cast hm1 s)) h0 h1 (fun s hs ↦ hstep s (by omega))).2.2 ⟨r.val, hlt⟩
    simpa [Fin.cast] using hget
  refine
    { toFun := fun ⟨w, hw⟩ ↦
        ⟨fun r ↦ w.getVert (r.val + 1),
          by simpa using w.adj_getVert_succ (i := 0) (by omega),
          by
            have h1 := w.adj_getVert_succ (i := L - 1) (by omega)
            have h2 : L - 1 + 1 = w.length := by omega
            have h3 : L - 2 + 1 = L - 1 := by omega
            rw [h2, Walk.getVert_length] at h1
            dsimp only
            rwa [h3],
          fun r hr ↦ by
            have h1 := w.adj_getVert_succ (i := r + 1) (by omega)
            simpa using h1⟩
      invFun := invF
      left_inv := fun ⟨w, hw⟩ ↦ by
        apply Subtype.ext
        let gx : { g : Fin (L - 1) → V //
            F.Adj a (g ⟨0, by omega⟩) ∧
            F.Adj (g ⟨L - 2, by omega⟩) b ∧
            ∀ (r : ℕ) (hr : r + 1 < L - 1),
              F.Adj (g ⟨r, by omega⟩) (g ⟨r + 1, hr⟩) } :=
          ⟨fun r ↦ w.getVert (r.val + 1),
            by simpa using w.adj_getVert_succ (i := 0) (by omega),
            by
              have h1 := w.adj_getVert_succ (i := L - 1) (by omega)
              have h2 : L - 1 + 1 = w.length := by omega
              have h3 : L - 2 + 1 = L - 1 := by omega
              rw [h2, Walk.getVert_length] at h1
              dsimp only
              rwa [h3],
            fun r hr ↦ by simpa using w.adj_getVert_succ (i := r + 1) (by omega)⟩
        change (invF gx).1 = w
        refine walk_ext_of_getVert (invF gx).1 w ((invF gx).2.trans hw.symm) fun i hi ↦ ?_
        rw [(invF gx).2] at hi
        by_cases hi0 : i = 0
        · subst hi0; simp
        · by_cases hiL : i = L
          · have h1 : (invF gx).1.getVert i = b := by
              rw [hiL]
              exact (congrArg (invF gx).1.getVert (invF gx).2.symm).trans (Walk.getVert_length _)
            have h2 : w.getVert i = b := by
              rw [hiL]
              exact (congrArg w.getVert hw.symm).trans (Walk.getVert_length _)
            rw [h1, h2]
          · have hi1 : i - 1 < L - 1 := by omega
            have hget := hinv_get gx ⟨i - 1, hi1⟩
            have heq : i - 1 + 1 = i := by omega
            rw [heq] at hget
            simpa [gx, heq] using hget
      right_inv := fun x ↦ by
        apply Subtype.ext; funext r
        exact hinv_get x r }

/-- Evaluating `homCount (subdivMultigraph k L D) F` yields `matHomSum ((F.adjMatrix ℝ) ^ L) D`. -/
private lemma homCount_subdivMultigraph_eq_matHomSum {n k L : ℕ} (hL : 3 ≤ L)
    (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] (D : UpperPair k → ℕ) :
    (homCount (subdivMultigraph k L hL D) F : ℝ) =
      matHomSum ((F.adjMatrix ℝ) ^ L) D := by
  classical
  let W_int (f : Fin k → Fin n) (p : UpperPair k) :=
    { g : Fin (L - 1) → Fin n //
        F.Adj (f p.1.1) (g ⟨0, by omega⟩) ∧
        F.Adj (g ⟨L - 2, by omega⟩) (f p.1.2) ∧
        ∀ (r : ℕ) (hr : r + 1 < L - 1),
          F.Adj (g ⟨r, by omega⟩) (g ⟨r + 1, hr⟩) }
  have e : (subdivMultigraph k L hL D →g F) ≃
      Σ f : Fin k → Fin n, ∀ p : UpperPair k, Fin (D p) → W_int f p :=
    { toFun := fun φ ↦
        ⟨fun u ↦ φ (Sum.inl u), fun p i ↦
          ⟨fun r ↦ φ (Sum.inr ⟨p, i, r⟩),
            φ.map_rel (Or.inl ⟨rfl, rfl⟩),
            φ.map_rel (Or.inr ⟨rfl, rfl⟩),
            fun r hr ↦ φ.map_rel ⟨rfl, HEq.rfl, Or.inl rfl⟩⟩⟩
      invFun := fun ⟨f, gs⟩ ↦
        { toFun := fun x ↦
            match x with
            | Sum.inl u => f u
            | Sum.inr ⟨p, i, r⟩ => (gs p i).1 r
          map_rel' := by
            intro a b hab
            cases a with
            | inl u =>
              cases b with
              | inl v => exact False.elim hab
              | inr x =>
                rcases x with ⟨p, i, r⟩
                rcases hab with ⟨rfl, hr0⟩ | ⟨rfl, hrl⟩
                · have : r = ⟨0, by omega⟩ := Fin.ext hr0
                  rw [this]; exact (gs p i).2.1
                · have : r = ⟨L - 2, by omega⟩ := Fin.ext hrl
                  rw [this]; exact (gs p i).2.2.1.symm
            | inr x =>
              rcases x with ⟨p, i, r⟩
              cases b with
              | inl v =>
                rcases hab with ⟨rfl, hr0⟩ | ⟨rfl, hrl⟩
                · have : r = ⟨0, by omega⟩ := Fin.ext hr0
                  rw [this]; exact (gs p i).2.1.symm
                · have : r = ⟨L - 2, by omega⟩ := Fin.ext hrl
                  rw [this]; exact (gs p i).2.2.1
              | inr y =>
                rcases y with ⟨p₂, i₂, r₂⟩
                rcases hab with ⟨rfl, hi, h1 | h2⟩
                · obtain rfl : i = i₂ := eq_of_heq hi
                  have hlt : r.val + 1 < L - 1 := by have := r₂.isLt; omega
                  have hstep := (gs p i).2.2.2 r.val hlt
                  have hr₂ : r₂ = ⟨r.val + 1, hlt⟩ := Fin.ext h1.symm
                  rw [hr₂]; exact hstep
                · obtain rfl : i = i₂ := eq_of_heq hi
                  have hlt : r₂.val + 1 < L - 1 := by have := r.isLt; omega
                  have hstep := (gs p i).2.2.2 r₂.val hlt
                  have hr₁ : r = ⟨r₂.val + 1, hlt⟩ := Fin.ext h2.symm
                  rw [hr₁]; exact hstep.symm }
      left_inv := fun φ ↦ by
        ext x; cases x with
        | inl u => rfl
        | inr y => rcases y with ⟨p, i, r⟩; rfl
      right_inv := fun ⟨f, gs⟩ ↦ by
        refine Sigma.ext rfl (heq_of_eq ?_)
        funext p i; apply Subtype.ext; funext r; rfl }
  have hcardN : homCount (subdivMultigraph k L hL D) F =
      ∑ f : Fin k → Fin n, ∏ p : UpperPair k, (Fintype.card (W_int f p)) ^ D p := by
    rw [homCount_eq_card_hom, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Fintype.card_pi]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [Fintype.card_fun, Fintype.card_fin]
  have hWcard : ∀ (a b : Fin n),
      ((Fintype.card
        { g : Fin (L - 1) → Fin n //
            F.Adj a (g ⟨0, by omega⟩) ∧
            F.Adj (g ⟨L - 2, by omega⟩) b ∧
            ∀ (r : ℕ) (hr : r + 1 < L - 1),
              F.Adj (g ⟨r, by omega⟩) (g ⟨r + 1, hr⟩) } : ℕ) : ℝ) =
      ((F.adjMatrix ℝ) ^ L) a b := by
    intro a b
    have h1 := F.adjMatrix_pow_apply_eq_card_walk (α := ℝ) L a b
    rw [h1]
    congr 1
    exact (Fintype.card_congr (walkEquivInternal F L hL a b)).symm
  rw [hcardN]
  unfold matHomSum
  push_cast
  refine Finset.sum_congr rfl fun f _ ↦ Finset.prod_congr rfl fun p _ ↦ ?_
  rw [hWcard (f p.1.1) (f p.1.2)]

/-- Right cancellation for tensor products with any finite nonempty non-bipartite graph `H`. -/
theorem lovasz_cancellation_right {V₁ V₂ W : Type*} [Finite V₁] [Finite V₂] [Finite W]
    [Nonempty W] {F : SimpleGraph V₁} {G : SimpleGraph V₂} {H : SimpleGraph W}
    (hH : ¬ H.IsBipartite) (e : tensorProd F H ≃g tensorProd G H) :
    Nonempty (F ≃g G) := by
  classical
  have := Fintype.ofFinite V₁
  have := Fintype.ofFinite V₂
  have := Fintype.ofFinite W
  have hcard : Fintype.card V₁ = Fintype.card V₂ := by
    have h1 := Fintype.card_congr e.toEquiv
    simp only [Fintype.card_prod] at h1
    exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos h1
  let n := Fintype.card V₁
  let e₁ : V₁ ≃ Fin n := Fintype.equivFin V₁
  let e₂ : V₂ ≃ Fin n := Fintype.equivFinOfCardEq hcard.symm
  let F' : SimpleGraph (Fin n) := F.map e₁.toEmbedding
  let G' : SimpleGraph (Fin n) := G.map e₂.toEmbedding
  have isoF : F ≃g F' := Iso.map e₁ F
  have isoG : G ≃g G' := Iso.map e₂ G
  have e' : tensorProd F' H ≃g tensorProd G' H :=
    { toEquiv := (Equiv.prodCongr isoF.symm.toEquiv (Equiv.refl W)).trans
        (e.toEquiv.trans (Equiv.prodCongr isoG.toEquiv (Equiv.refl W)))
      map_rel_iff' := by
        intro ⟨a₁, w₁⟩ ⟨a₂, w₂⟩
        change (tensorProd G' H).Adj
            (isoG (e (isoF.symm a₁, w₁)).1, (e (isoF.symm a₁, w₁)).2)
            (isoG (e (isoF.symm a₂, w₂)).1, (e (isoF.symm a₂, w₂)).2) ↔
          (tensorProd F' H).Adj (a₁, w₁) (a₂, w₂)
        rw [tensorProd_adj, tensorProd_adj, isoG.map_rel_iff, ← tensorProd_adj,
          e.map_rel_iff, tensorProd_adj, isoF.symm.map_rel_iff] }
  obtain ⟨u₀, c, hcCycle, hcOdd⟩ := by
    have hnot := (lemma_7_8_d H).not.mp hH
    push Not at hnot
    exact hnot
  let L := c.length
  have hL3 : 3 ≤ L := hcCycle.three_le_length
  have hmatEq : ∀ (k : ℕ), 1 ≤ k → k ≤ n → ∀ D : UpperPair k → ℕ,
      matHomSum ((F'.adjMatrix ℝ) ^ L) D = matHomSum ((G'.adjMatrix ℝ) ^ L) D := by
    intro k _ _ D
    rw [← homCount_subdivMultigraph_eq_matHomSum hL3 F' D,
      ← homCount_subdivMultigraph_eq_matHomSum hL3 G' D]
    congr 1
    have hprod : homCount (subdivMultigraph k L hL3 D) (tensorProd F' H) =
        homCount (subdivMultigraph k L hL3 D) (tensorProd G' H) :=
      homCount_congr Iso.refl e'
    rw [homCount_tensorProd_right, homCount_tensorProd_right] at hprod
    exact Nat.eq_of_mul_eq_mul_right (homCount_subdivMultigraph_pos c hL3 k D) hprod
  have hFsym : ∀ a b : Fin n, ((F'.adjMatrix ℝ) ^ L) a b = ((F'.adjMatrix ℝ) ^ L) b a := by
    have ht : ((F'.adjMatrix ℝ) ^ L)ᵀ = (F'.adjMatrix ℝ) ^ L :=
      isHermitian_pow (by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        exact F'.transpose_adjMatrix) L
    intro a b
    have := congrFun (congrFun ht b) a
    simpa [Matrix.transpose_apply] using this
  have hGsym : ∀ a b : Fin n, ((G'.adjMatrix ℝ) ^ L) a b = ((G'.adjMatrix ℝ) ^ L) b a := by
    have ht : ((G'.adjMatrix ℝ) ^ L)ᵀ = (G'.adjMatrix ℝ) ^ L :=
      isHermitian_pow (by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        exact G'.transpose_adjMatrix) L
    intro a b
    have := congrFun (congrFun ht b) a
    simpa [Matrix.transpose_apply] using this
  obtain ⟨τ, hτ⟩ := exists_perm_eq_of_forall_matHomSum_eq hFsym hGsym hmatEq
  let G'' : SimpleGraph (Fin n) := G'.comap τ
  have isoG'' : G'' ≃g G' :=
    { toEquiv := τ
      map_rel_iff' := Iff.rfl }
  have hpowEq : (F'.adjMatrix ℝ) ^ L = (G''.adjMatrix ℝ) ^ L := by
    ext i j
    rw [hτ i j]
    have hconj : ∀ m : ℕ, ∀ a b : Fin n,
        ((G''.adjMatrix ℝ) ^ m) a b = ((G'.adjMatrix ℝ) ^ m) (τ a) (τ b) := by
      intro m
      induction m with
      | zero =>
        intro a b
        simp [Matrix.one_apply, τ.injective.eq_iff]
      | succ t ih =>
        intro a b
        rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
        refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans
          (Equiv.sum_comp τ (fun x ↦ ((G'.adjMatrix ℝ) ^ t) (τ a) x * (G'.adjMatrix ℝ) x (τ b)))
        rw [ih a k]
        congr 1
    exact (hconj L i j).symm
  have hFherm : (F'.adjMatrix ℝ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact F'.transpose_adjMatrix
  have hGherm : (G''.adjMatrix ℝ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact G''.transpose_adjMatrix
  have hadjMatEq : F'.adjMatrix ℝ = G''.adjMatrix ℝ :=
    eq_of_odd_pow_eq_of_isHermitian hFherm hGherm hcOdd hpowEq
  have hgraphEq : F' = G'' := by
    ext i j
    have h := congrFun (congrFun hadjMatEq i) j
    simp only [SimpleGraph.adjMatrix_apply] at h
    split_ifs at h with h1 h2 h2
    · exact iff_of_true h1 h2
    · norm_num at h
    · norm_num at h
    · exact iff_of_false h1 h2
  have isoFG' : F' ≃g G' := (by rw [hgraphEq] : F' ≃g G'').trans isoG''
  exact ⟨(isoF.trans isoFG').trans isoG.symm⟩

/-- **Theorem 7.9 (Lovász Cancellation Law [17])**: a finite nonempty graph `H` is non-bipartite
if and only if tensor product with `H` is cancellative up to isomorphism (`F × H ≅ G × H → F ≅ G`
for all finite nonempty graphs `F` and `G`). -/
theorem lovasz_cancellation_law (H : FinGraph) :
    ¬ H.graph.IsBipartite ↔
      ∀ F G : FinGraph, (F.tensorProd H).Iso (G.tensorProd H) → F.Iso G := by
  constructor
  · intro hH F G hIso
    obtain ⟨e⟩ := FinGraph.iso_iff.mp hIso
    have e' : tensorProd F.graph H.graph ≃g tensorProd G.graph H.graph :=
      ((FinGraph.isoTensorProd F H).symm.trans e).trans (FinGraph.isoTensorProd G H)
    have : Nonempty (Fin H.n) := H.nonempty
    exact FinGraph.iso_iff.mpr (lovasz_cancellation_right hH e')
  · intro hcancel hHbip
    let F := FinGraph.cycle 6 (by omega)
    let G := (FinGraph.complete 3 (by omega)).disjUnion (FinGraph.complete 3 (by omega))
    have hGiso : G.graph ≃g completeGraph (Fin 3) ⊕g completeGraph (Fin 3) :=
      FinGraph.isoDisjUnion _ _
    have hprodIso : (F.tensorProd H).Iso (G.tensorProd H) := by
      rw [FinGraph.iso_iff]
      refine ⟨((FinGraph.isoTensorProd F H).trans (cycleSixTensorProdIsoOfBipartite hHbip)).trans
        (?_ : tensorProd (completeGraph (Fin 3) ⊕g completeGraph (Fin 3)) H.graph ≃g
          (G.tensorProd H).graph)⟩
      exact
        ({ toEquiv := Equiv.prodCongr hGiso.symm.toEquiv (Equiv.refl (Fin H.n))
           map_rel_iff' := by
             intro ⟨a₁, w₁⟩ ⟨a₂, w₂⟩
             change (tensorProd G.graph H.graph).Adj (hGiso.symm a₁, w₁) (hGiso.symm a₂, w₂) ↔
               (tensorProd _ H.graph).Adj (a₁, w₁) (a₂, w₂)
             rw [tensorProd_adj, tensorProd_adj, hGiso.symm.map_rel_iff] } :
          tensorProd (completeGraph (Fin 3) ⊕g completeGraph (Fin 3)) H.graph ≃g
            tensorProd G.graph H.graph).trans (FinGraph.isoTensorProd G H).symm
    obtain ⟨eFG⟩ := FinGraph.iso_iff.mp (hcancel F G hprodIso)
    exact not_iso_cycleSix_twoK3.false (eFG.trans hGiso)

end Theorem79LovaszCancellation

end Papers.lipics_mfcs_2022_32
