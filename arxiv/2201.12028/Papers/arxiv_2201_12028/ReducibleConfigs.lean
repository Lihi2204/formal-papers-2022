module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Zhou, Xuding Zhu, "Multiple
   DP-coloring of planar graphs without 3-cycles and normally adjacent 4-cycles",
   arXiv:2201.12028, https://arxiv.org/abs/2201.12028, DOI:
   https://doi.org/10.1007/s00373-022-02575-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_12028.PathsAndCycles
public import Papers.arxiv_2201_12028.StarsAndFourCycle
public import PaperLib.Combinatorics.RibbonGraph.RotationMap.Planar

/-!
# Minimal Counterexample, Reducible Configurations, and Face/Vertex Taxonomy

Formalization of the minimal counterexample setup, Lemma 4.2,
Corollary 4.3 (, configurations `(a)–(g)`), Lemma 4.4, and the planar `4`-face / `4`-vertex taxonomy
(light `4`-faces, strong/normal/weak/very weak `4`-vertices, and special `5`-faces) of Zhou–Zhu,
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2201_12028.IsMinimalCounterexample`,
  `Papers.arxiv_2201_12028.exists_minimal_counterexample`,
  `Papers.arxiv_2201_12028.IsMinimalCounterexample.proper_induce_colorable`,
  `Papers.arxiv_2201_12028.IsMinimalCounterexample.connected`,
  `Papers.arxiv_2201_12028.IsMinimalCounterexample.three_le_degree`,
  `Papers.arxiv_2201_12028.IsMinimalCounterexample.not_isReducible`: minimal counterexample
  properties and Lemma 4.2.
* `Papers.arxiv_2201_12028.reducibleG5Graph`,
  `Papers.arxiv_2201_12028.isMultiDpColorable_reducibleG5`, and
  `IsMinimalCounterexample.{no_333_path,no_33433_path,card_three_neighbors_le_two_of_deg_four,
  no_4343_cycle,no_43343_cycle,no_3343433_path,no_reducibleG5}`: Corollary 4.3 (`(a)–(g)`).
* `Papers.arxiv_2201_12028.FaceIncident`, `Papers.arxiv_2201_12028.faceThreeVertexCount`,
  `Papers.arxiv_2201_12028.IsFourFaceDeg`, `Papers.arxiv_2201_12028.IsLightFourFace`,
  `Papers.arxiv_2201_12028.IsStrongFourVertex`, `Papers.arxiv_2201_12028.IsNormalFourVertex`,
  `Papers.arxiv_2201_12028.IsWeakFourVertex`, `Papers.arxiv_2201_12028.IsVeryWeakFourVertex`,
  `Papers.arxiv_2201_12028.IsSpecialFiveFace`: `4`-face and `4`-vertex taxonomy.
* `Papers.arxiv_2201_12028.IsMinimalCounterexample.two_fourFaces_inter_fourVertex`,
  `Papers.arxiv_2201_12028.IsMinimalCounterexample.card_lightFourFaces_at_fourVertex_le_one`,
  `Papers.arxiv_2201_12028.IsMinimalCounterexample.fourVertex_taxonomy_disjoint`,
  `Papers.arxiv_2201_12028.IsMinimalCounterexample.fourVertex_taxonomy_exhaustive`: Lemma 4.4
  and `4`-vertex classification.

## Source correspondence

Corresponds to `2021-10-16.tex`:
* Minimal counterexample and Lemma 4.2: lines 659–681.
* Corollary 4.3 (, `(a)–(g)`): lines 687–701 and `reducible.png`.
* Lemma 4.4 and taxonomy: lines 705–725.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_12028

open SimpleGraph Equiv

/-! ### Minimal Counterexample and Lemma 4.2 (`reducibility`) -/

section MinimalCounterexample

/-- A vertex-minimal counterexample to `(a, b)`-DP-colorability (`7 * b ≤ 2 * a`, `0 < b`) among
triangle-free planar graphs without normally adjacent `4`-cycles. -/
def IsMinimalCounterexample {V : Type*} [Fintype V] (G : SimpleGraph V) (a b : ℕ) : Prop :=
  G.IsWagnerPlanar ∧ G.CliqueFree 3 ∧ G.HasNoNormAdjFourCycle ∧
    7 * b ≤ 2 * a ∧ 0 < b ∧
    ¬ G.IsMultiDpColorable (fun _ ↦ a) (fun _ ↦ b) ∧
    ∀ {W : Type} [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → H.IsWagnerPlanar → H.CliqueFree 3 →
        H.HasNoNormAdjFourCycle → H.IsMultiDpColorable (fun _ ↦ a) (fun _ ↦ b)

theorem isMinimalCounterexample_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {a b : ℕ} :
    IsMinimalCounterexample G a b ↔
      G.IsWagnerPlanar ∧ G.CliqueFree 3 ∧ G.HasNoNormAdjFourCycle ∧
        7 * b ≤ 2 * a ∧ 0 < b ∧
        ¬ G.IsMultiDpColorable (fun _ ↦ a) (fun _ ↦ b) ∧
        ∀ {W : Type} [Fintype W] (H : SimpleGraph W),
          Fintype.card W < Fintype.card V → H.IsWagnerPlanar → H.CliqueFree 3 →
            H.HasNoNormAdjFourCycle → H.IsMultiDpColorable (fun _ ↦ a) (fun _ ↦ b) :=
  Iff.rfl

theorem isMinimalCounterexample_def {V : Type*} [Fintype V] (G : SimpleGraph V) (a b : ℕ) :
    IsMinimalCounterexample G a b =
      (G.IsWagnerPlanar ∧ G.CliqueFree 3 ∧ G.HasNoNormAdjFourCycle ∧
        7 * b ≤ 2 * a ∧ 0 < b ∧
        ¬ G.IsMultiDpColorable (fun _ ↦ a) (fun _ ↦ b) ∧
        ∀ {W : Type} [Fintype W] (H : SimpleGraph W),
          Fintype.card W < Fintype.card V → H.IsWagnerPlanar → H.CliqueFree 3 →
            H.HasNoNormAdjFourCycle → H.IsMultiDpColorable (fun _ ↦ a) (fun _ ↦ b)) :=
  propext isMinimalCounterexample_iff

private lemma cliqueFree_comap {U W : Type*} {G : SimpleGraph W} {f : U ↪ W}
    (hcf : G.CliqueFree 3) : (G.comap f).CliqueFree 3 := by
  intro s hs
  refine hcf (s.map f) ⟨fun x hx y hy hne ↦ ?_, by simpa using hs.2⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
  exact hs.1 ha hb (fun h ↦ hne (congrArg f h))

/-- Any counterexample yields a vertex-minimal counterexample over `Type`. -/
theorem exists_minimal_counterexample {V : Type*} [Finite V] {G : SimpleGraph V}
    {a b : ℕ} (hW : G.IsWagnerPlanar) (hcf : G.CliqueFree 3)
    (h4 : G.HasNoNormAdjFourCycle) (hab : 7 * b ≤ 2 * a) (hb : 0 < b)
    (hncol : ¬ G.IsMultiDpColorable (fun _ ↦ a) (fun _ ↦ b)) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W), IsMinimalCounterexample H a b := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let P : ℕ → Prop := fun n ↦
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
      Fintype.card W = n ∧ H.IsWagnerPlanar ∧ H.CliqueFree 3 ∧ H.HasNoNormAdjFourCycle ∧
        ¬ H.IsMultiDpColorable (fun _ ↦ a) (fun _ ↦ b)
  have hex : ∃ n, P n := by
    let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    let H₀ : SimpleGraph (Fin (Fintype.card V)) := G.comap e
    let iso : H₀ ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
    refine ⟨Fintype.card V, Fin (Fintype.card V), inferInstance, H₀, Fintype.card_fin _,
      iso.isWagnerPlanar_iff.mpr hW, cliqueFree_comap (f := e.toEmbedding) hcf,
      iso.hasNoNormAdjFourCycle_iff.mp h4, fun hcol ↦ hncol ((iso.isMultiDpColorable_iff).mp hcol)⟩
  obtain ⟨W, inst, H, hcard, hWH, hcfH, h4H, hncolH⟩ := Nat.find_spec hex
  refine ⟨W, inst, H, hWH, hcfH, h4H, hab, hb, hncolH, fun {W'} _ H' hlt hW' hcf' h4' ↦ ?_⟩
  by_contra hnc
  exact Nat.find_min hex (hcard ▸ hlt) ⟨W', ‹_›, H', rfl, hW', hcf', h4', hnc⟩

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {a b : ℕ}

theorem IsMinimalCounterexample.isWagnerPlanar (h : IsMinimalCounterexample G a b) :
    G.IsWagnerPlanar := h.1
theorem IsMinimalCounterexample.cliqueFree (h : IsMinimalCounterexample G a b) :
    G.CliqueFree 3 := h.2.1
theorem IsMinimalCounterexample.hasNoNormAdjFourCycle (h : IsMinimalCounterexample G a b) :
    G.HasNoNormAdjFourCycle := h.2.2.1
theorem IsMinimalCounterexample.seven_mul_le (h : IsMinimalCounterexample G a b) :
    7 * b ≤ 2 * a := h.2.2.2.1
theorem IsMinimalCounterexample.b_pos (h : IsMinimalCounterexample G a b) : 0 < b := h.2.2.2.2.1
theorem IsMinimalCounterexample.not_colorable (h : IsMinimalCounterexample G a b) :
    ¬ G.IsMultiDpColorable (fun _ ↦ a) (fun _ ↦ b) := h.2.2.2.2.2.1
theorem IsMinimalCounterexample.lt_card_colorable (h : IsMinimalCounterexample G a b)
    {W : Type} [Fintype W] (H : SimpleGraph W) (hlt : Fintype.card W < Fintype.card V)
    (hW : H.IsWagnerPlanar) (hcf : H.CliqueFree 3) (h4 : H.HasNoNormAdjFourCycle) :
    H.IsMultiDpColorable (fun _ ↦ a) (fun _ ↦ b) := h.2.2.2.2.2.2 H hlt hW hcf h4

/-- Every proper induced subgraph of a minimal counterexample is `(a, b)`-DP-colorable. -/
theorem IsMinimalCounterexample.proper_induce_colorable (h : IsMinimalCounterexample G a b)
    {S : Set V} (hS : S ≠ Set.univ) :
    (G.induce S).IsMultiDpColorable (fun _ ↦ a) (fun _ ↦ b) := by
  classical
  obtain ⟨v, hv⟩ : ∃ v : V, v ∉ S := by
    by_contra hall; push Not at hall; exact hS (Set.eq_univ_iff_forall.mpr hall)
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let H : SimpleGraph (Fin (Fintype.card S)) := (G.induce S).comap e
  let iso : H ≃g G.induce S := { toEquiv := e, map_rel_iff' := Iff.rfl }
  have hlt : Fintype.card (Fin (Fintype.card S)) < Fintype.card V := by
    rw [Fintype.card_fin]; exact Fintype.card_subtype_lt hv
  have hW : (G.induce S).IsWagnerPlanar :=
    h.isWagnerPlanar.of_isMinor (IsMinor.of_injective_of_adj Subtype.val_injective fun _ _ x ↦ x)
  have hcf : (G.induce S).CliqueFree 3 :=
    cliqueFree_comap (f := ⟨Subtype.val, Subtype.val_injective⟩) h.cliqueFree
  have hcol : H.IsMultiDpColorable (fun _ ↦ a) (fun _ ↦ b) :=
    h.lt_card_colorable H hlt (iso.isWagnerPlanar_iff.mpr hW)
      (cliqueFree_comap (f := e.toEmbedding) hcf)
      (iso.hasNoNormAdjFourCycle_iff.mp (h.hasNoNormAdjFourCycle.induce S))
  intro C ℋ hcov
  exact (iso.isMultiDpColorable_iff (f := fun _ ↦ a) (g := fun _ ↦ b)).mp hcol ℋ hcov

theorem IsMinimalCounterexample.nonempty (h : IsMinimalCounterexample G a b) : Nonempty V := by
  by_contra hne
  have : IsEmpty V := not_nonempty_iff.mp hne
  exact h.not_colorable (IsMultiDpColorable.of_isEmpty G _ _)

/-- A minimal counterexample is connected. -/
theorem IsMinimalCounterexample.connected (h : IsMinimalCounterexample G a b) : G.Connected := by
  classical
  have : Nonempty V := h.nonempty
  refine ⟨fun u v ↦ ?_⟩
  by_contra hnr
  let S : Set V := {w : V | G.Reachable u w}
  have hS : S ≠ Set.univ := fun heq ↦ hnr (by have : v ∈ S := heq ▸ Set.mem_univ v; exact this)
  have hSc : Sᶜ ≠ Set.univ := fun heq ↦ by
    have : u ∈ Sᶜ := heq ▸ Set.mem_univ u
    exact this (Reachable.refl u)
  have hcol₁ : (G.induce S).IsMultiDpColorable (fun _ ↦ a) (fun _ ↦ b) :=
    h.proper_induce_colorable hS
  have hcol₂ : (G.induce Sᶜ).IsMultiDpColorable (fun _ ↦ a) (fun _ ↦ b) :=
    h.proper_induce_colorable hSc
  have hsep : IsCutSeparation G ∅ S Sᶜ := by
    refine IsCutSeparation.of_not_adj_sdiff (Set.union_compl_self S) (Set.inter_compl_self S)
      fun x y hx hy hxy ↦ ?_
    exact hy.1 (hx.1.trans hxy.reachable)
  refine h.not_colorable (fun {C} ℋ hf ↦ ?_)
  obtain ⟨ψ₁, hψ₁⟩ := DpCover.isColorable_iff_exists_isVertexColoring.mp
    (hcol₁ (ℋ.induce S) (hf.induce S))
  obtain ⟨ψ₂, hψ₂⟩ := DpCover.isColorable_iff_exists_isVertexColoring.mp
    (hcol₂ (ℋ.induce Sᶜ) (hf.induce Sᶜ))
  exact (hsep.isVertexColoring_of_partial (IsPartialColoring.of_induce_isVertexColoring hψ₁)
    (IsPartialColoring.of_induce_isVertexColoring hψ₂) (fun _ hx ↦ hx.elim)).toIsColorable

/-- A minimal counterexample has minimum degree at least `3`. -/
theorem IsMinimalCounterexample.three_le_degree [DecidableRel G.Adj]
    (h : IsMinimalCounterexample G a b) (v : V) : 3 ≤ G.degree v := by
  by_contra hlt
  have hle : G.degree v ≤ 2 := by omega
  have hS : ({v}ᶜ : Set V) ≠ Set.univ := fun heq ↦ by
    have : v ∈ ({v}ᶜ : Set V) := heq ▸ Set.mem_univ v
    exact this rfl
  have hsafe : ∑ _u ∈ G.neighborFinset v, b + b ≤ a := by
    rw [Finset.sum_const, smul_eq_mul, G.card_neighborFinset_eq_degree]
    have := h.seven_mul_le; nlinarith
  exact h.not_colorable
    (IsMultiDpColorable.cons_vertex_of_safe (v₀ := v) (h.proper_induce_colorable hS) hsafe)

theorem IsMinimalCounterexample.nonempty_dart (h : IsMinimalCounterexample G a b) :
    Nonempty G.Dart := by
  classical
  obtain ⟨v⟩ := h.nonempty
  have hpos : 0 < (G.neighborFinset v).card := by
    rw [G.card_neighborFinset_eq_degree]; have := h.three_le_degree v; omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  exact ⟨⟨(v, w), (G.mem_neighborFinset v w).mp hw⟩⟩

/-- Lemma 4.2: a minimal counterexample contains no nonempty reducible
configuration. -/
theorem IsMinimalCounterexample.not_isReducible [DecidableRel G.Adj]
    (h : IsMinimalCounterexample G a b) {S : Set V} (hS : S.Nonempty) :
    ¬ IsReducible G a b S := by
  intro hred
  obtain ⟨v, hv⟩ := hS
  have hT : {w : V | w ∉ S} ≠ Set.univ := fun heq ↦ by
    have : v ∈ {w : V | w ∉ S} := heq ▸ Set.mem_univ v
    exact this hv
  exact h.not_colorable (isMultiDpColorable_of_isReducible hred (h.proper_induce_colorable hT))

end MinimalCounterexample

/-! ### Figure 5 `(g)` Gadget and Corollary 4.3 (`(a)–(g)`) -/

section Corollary43

/-- The 5-vertex graph of Figure 5 `(g)`, with vertex correspondence
`0 ↔ v₁`, `1 ↔ v₂`, `2 ↔ v₃`, `3 ↔ v₄`, `4 ↔ v₅` and edges `0–3, 1–3, 1–4, 2–3, 2–4`. -/
def reducibleG5Graph : SimpleGraph (Fin 5) where
  Adj u v :=
    s(u, v) = s(0, 3) ∨ s(u, v) = s(1, 3) ∨ s(u, v) = s(1, 4) ∨
      s(u, v) = s(2, 3) ∨ s(u, v) = s(2, 4)
  symm := ⟨fun u v h ↦ by rw [Sym2.eq_swap (a := v) (b := u)]; exact h⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

@[simp] theorem reducibleG5Graph_adj (u v : Fin 5) :
    reducibleG5Graph.Adj u v ↔
      s(u, v) = s(0, 3) ∨ s(u, v) = s(1, 3) ∨ s(u, v) = s(1, 4) ∨
        s(u, v) = s(2, 3) ∨ s(u, v) = s(2, 4) := Iff.rfl

instance instDecidableRelReducibleG5GraphAdj : DecidableRel reducibleG5Graph.Adj :=
  fun u v ↦ decidable_of_iff _ (reducibleG5Graph_adj u v).symm

/-- Reducibility of configuration `(g)` in Corollary 4.3: for `7 * b ≤ 2 * a`,
`reducibleG5Graph` is `(![a - 2 * b, a - 2 * b, a - b, a - b, a - b], fun _ ↦ b)`-DP-colorable. -/
theorem isMultiDpColorable_reducibleG5 {a b : ℕ} (hab : 7 * b ≤ 2 * a) :
    reducibleG5Graph.IsMultiDpColorable
      ![a - 2 * b, a - 2 * b, a - b, a - b, a - b] (fun _ ↦ b) := by
  classical
  let f : Fin 5 → ℕ := ![a - 2 * b, a - 2 * b, a - b, a - b, a - b]
  let f' : Fin 5 → ℕ := ![a - 2 * b, a - 2 * b, a - 2 * b, a - b, a - 2 * b]
  let g' : Fin 5 → ℕ := ![b, b, b, b, 0]
  intro C ℋ hcov
  refine (isMultiDpColorable_of_choose_avoid_nbr (G := reducibleG5Graph) (u := 4) (w := 1)
    (by decide) (s := b) (f := f) (g := fun _ ↦ b) (f' := f') (g' := g')
    le_rfl (by simp [f]; omega)
    (fun v ↦ by fin_cases v <;> simp [f, f', reducibleG5Graph_adj] <;> omega)
    (fun v ↦ by fin_cases v <;> simp [g']) ?_) ℋ hcov
  intro C₁ ℋ₁ hcov₁
  refine (isMultiDpColorable_of_target_zero (u := 4) (f := f') (g := g') (by simp [g']) ?_)
    ℋ₁ hcov₁
  let e : starGraph (3 : Fin 4) ≃g reducibleG5Graph.induce ({4}ᶜ : Set (Fin 5)) :=
    { toFun := fun i ↦ ⟨i.castSucc, by simp [Fin.ext_iff]; omega⟩
      invFun := fun u ↦ ⟨u.1.1, by
        have h4 : u.1.1 ≠ 4 := fun h ↦ u.2 (Fin.ext h)
        have := u.1.isLt; omega⟩
      left_inv := fun _ ↦ Fin.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
      map_rel_iff' := fun {x y} ↦ by
        change reducibleG5Graph.Adj x.castSucc y.castSucc ↔ (starGraph (3 : Fin 4)).Adj x y
        revert x y; decide }
  have hstar : (starGraph (3 : Fin 4)).IsMultiDpColorable
      (fun i : Fin 4 ↦ f' (e i).1) (fun i : Fin 4 ↦ g' (e i).1) := by
    have hf : (fun i : Fin 4 ↦ f' (e i).1) = ![a - 2 * b, a - 2 * b, a - 2 * b, a - b] := by
      funext i; fin_cases i <;> rfl
    have hg : (fun i : Fin 4 ↦ g' (e i).1) = fun _ ↦ b := by funext i; fin_cases i <;> rfl
    rw [hf, hg]
    exact fun C₂ ℋ₂ hcov₂ ↦ isMultiDpColorable_starThree_fin hab ℋ₂ hcov₂
  exact fun C₂ ℋ₂ hcov₂ ↦
    ((SimpleGraph.Iso.isMultiDpColorable_iff e
      (f := fun u ↦ f' u.1) (g := fun u ↦ g' u.1)).mp hstar) ℋ₂ hcov₂

private lemma iso_degree_eq {V W : Type*} [Fintype V] [Fintype W] {H : SimpleGraph W}
    {G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj] (e : H ≃g G) (w : W) :
    G.degree (e w) = H.degree w := by
  simp only [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun v _ ↦ e.symm v) (fun v hv ↦ ?_)
    (fun _ _ _ _ h ↦ e.symm.injective h) (fun x hx ↦ ?_)
  · rw [SimpleGraph.mem_neighborFinset] at hv ⊢
    exact (e.map_adj_iff).mp (by simpa using hv)
  · rw [SimpleGraph.mem_neighborFinset] at hx
    exact ⟨e x, (SimpleGraph.mem_neighborFinset G (e w) (e x)).mpr (e.map_adj_iff.mpr hx),
      e.symm_apply_apply x⟩

private lemma not_adj_of_cliqueFree {V : Type*} {G : SimpleGraph V} (hcf : G.CliqueFree 3)
    {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) : ¬ G.Adj u w := by
  classical
  intro huw
  refine hcf {u, v, w} ⟨?_, ?_⟩
  · intro x hx y hy hne
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact huv
    · exact huw
    · exact huv.symm
    · exact absurd rfl hne
    · exact hvw
    · exact huw.symm
    · exact hvw.symm
    · exact absurd rfl hne
  · rw [Finset.card_insert_of_notMem (by simp [huv.ne, huw.ne]),
      Finset.card_insert_of_notMem (by simp [hvw.ne]), Finset.card_singleton]

private lemma not_symm {V : Type*} {G : SimpleGraph V} {u v : V} (h : ¬ G.Adj u v) :
    ¬ G.Adj v u :=
  fun x ↦ h x.symm

private noncomputable def buildFinIso {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {H : SimpleGraph (Fin k)} (f : Fin k → V) (hinj : Function.Injective f)
    (hadj : ∀ i j, G.Adj (f i) (f j) ↔ H.Adj i j) : H ≃g G.induce (Set.range f) where
  toEquiv := Equiv.ofBijective (fun i ↦ ⟨f i, i, rfl⟩)
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun ⟨_, i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩⟩
  map_rel_iff' {i j} := hadj i j

private lemma buildFinIso_val {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {H : SimpleGraph (Fin k)} (f : Fin k → V) (hinj : Function.Injective f)
    (hadj : ∀ i j, G.Adj (f i) (f j) ↔ H.Adj i j) (i : Fin k) :
    (buildFinIso f hinj hadj i).1 = f i := rfl

private lemma reducedListSize_buildFinIso {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {H : SimpleGraph (Fin k)} [DecidableRel H.Adj]
    {a b : ℕ} (f : Fin k → V) (hinj : Function.Injective f)
    (hadj : ∀ i j, G.Adj (f i) (f j) ↔ H.Adj i j) (i : Fin k) :
    reducedListSize G a b (Set.range f) (buildFinIso f hinj hadj i) =
      a - b * (G.degree (f i) - H.degree i) := by
  classical
  rw [reducedListSize_def]
  convert congrArg (fun d ↦ a - b * (G.degree (f i) - d))
    (iso_degree_eq (buildFinIso f hinj hadj) i)
  exact (buildFinIso_val f hinj hadj i).symm

private lemma fin_inj_of_nodup {V : Type*} {k : ℕ} {l : List V} (hnd : l.Nodup)
    (hlen : l.length = k) : Function.Injective (fun i : Fin k ↦ l[i.1]'(hlen ▸ i.2)) := by
  intro i j hij
  have heq : (⟨i.1, hlen ▸ i.2⟩ : Fin l.length) = ⟨j.1, hlen ▸ j.2⟩ :=
    (List.nodup_iff_injective_getElem.mp hnd) hij
  exact Fin.ext (Fin.mk.inj heq)

private lemma nodup_get_ne {V : Type*} {l : List V} (hnd : l.Nodup) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (hne : i ≠ j) : l[i] ≠ l[j] := fun heq ↦
  hne (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩)
    heq))

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : ℕ}

/-- Corollary 4.3 `(a)`: a minimal counterexample contains no `(3, 3, 3)`-path. -/
theorem IsMinimalCounterexample.no_333_path (h : IsMinimalCounterexample G a b)
    {u₁ u₂ u₃ : V} (h13 : u₁ ≠ u₃) (h12 : G.Adj u₁ u₂) (h23 : G.Adj u₂ u₃)
    (d1 : G.degree u₁ = 3) (d2 : G.degree u₂ = 3) (d3 : G.degree u₃ = 3) : False := by
  let l : List V := [u₁, u₂, u₃]
  let f : Fin 3 → V := fun i ↦ l[i.1]
  have hnd : l.Nodup := by simp [l, h12.ne, h13, h23.ne]
  have hinj : Function.Injective f := fin_inj_of_nodup hnd rfl
  have hadj : ∀ i j, G.Adj (f i) (f j) ↔ (pathGraph 3).Adj i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [f, l, pathGraph_adj, h12, h12.symm, h23, h23.symm,
        not_adj_of_cliqueFree h.cliqueFree h12 h23,
        not_adj_of_cliqueFree h.cliqueFree h23.symm h12.symm]
  let e := buildFinIso f hinj hadj
  have hf' : ∀ i : Fin 3, ![a - 2 * b, a - b, a - 2 * b] i ≤
      reducedListSize G a b (Set.range f) (e i) := fun i ↦ by
    rw [show e = buildFinIso f hinj hadj from rfl, reducedListSize_buildFinIso f hinj hadj i]
    have hdeg : ∀ j : Fin 3, (pathGraph 3).degree j = ![1, 2, 1] j := by decide
    rw [hdeg i]; fin_cases i <;> simp [f, l, d1, d2, d3] <;> omega
  refine h.not_isReducible (S := Set.range f) ⟨u₁, 0, rfl⟩
    (isReducible_of_iso_colorable e hf'
      (isMultiDpColorable_path_3_4 (k := 3) (by omega) h.seven_mul_le ![a - 2 * b, a - b, a - 2 * b]
        (fun i ↦ by fin_cases i <;> simp)
        (fun i hi ↦ by fin_cases i <;> simp at hi ⊢ <;> omega)))

/-- Corollary 4.3 `(d)`: a `4`-vertex in a minimal counterexample has at most two `3`-neighbors. -/
theorem IsMinimalCounterexample.card_three_neighbors_le_two_of_deg_four
    (h : IsMinimalCounterexample G a b) {v : V} (hv : G.degree v = 4) :
    ((G.neighborFinset v).filter fun u ↦ G.degree u = 3).card ≤ 2 := by
  classical
  by_contra hgt
  have h3 : 3 ≤ ((G.neighborFinset v).filter fun u ↦ G.degree u = 3).card := by omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h3
  obtain ⟨u₁, u₂, u₃, h12, h13, h23, hTeq⟩ := Finset.card_eq_three.mp hTcard
  have hu₁ := Finset.mem_filter.mp (hTsub (hTeq ▸ Finset.mem_insert_self u₁ {u₂, u₃}))
  have hu₂ := Finset.mem_filter.mp (hTsub (hTeq ▸
    Finset.mem_insert_of_mem (Finset.mem_insert_self u₂ {u₃})))
  have hu₃ := Finset.mem_filter.mp (hTsub (hTeq ▸
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self u₃))))
  have ha₁ : G.Adj u₁ v := ((G.mem_neighborFinset v u₁).mp hu₁.1).symm
  have ha₂ : G.Adj u₂ v := ((G.mem_neighborFinset v u₂).mp hu₂.1).symm
  have ha₃ : G.Adj u₃ v := ((G.mem_neighborFinset v u₃).mp hu₃.1).symm
  let l : List V := [u₁, u₂, u₃, v]
  let f : Fin 4 → V := fun i ↦ l[i.1]
  have hnd : l.Nodup := by simp [l, h12, h13, ha₁.ne, h23, ha₂.ne, ha₃.ne]
  have hinj : Function.Injective f := fin_inj_of_nodup hnd rfl
  have hadj : ∀ i j, G.Adj (f i) (f j) ↔ (starGraph (3 : Fin 4)).Adj i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [f, l, starGraph_adj, ha₁, ha₁.symm, ha₂, ha₂.symm, ha₃, ha₃.symm,
        not_adj_of_cliqueFree h.cliqueFree ha₁ ha₂.symm,
        not_adj_of_cliqueFree h.cliqueFree ha₂ ha₁.symm,
        not_adj_of_cliqueFree h.cliqueFree ha₁ ha₃.symm,
        not_adj_of_cliqueFree h.cliqueFree ha₃ ha₁.symm,
        not_adj_of_cliqueFree h.cliqueFree ha₂ ha₃.symm,
        not_adj_of_cliqueFree h.cliqueFree ha₃ ha₂.symm]
  let e := buildFinIso f hinj hadj
  have hf' : ∀ i : Fin 4, ![a - 2 * b, a - 2 * b, a - 2 * b, a - b] i ≤
      reducedListSize G a b (Set.range f) (e i) := fun i ↦ by
    rw [show e = buildFinIso f hinj hadj from rfl, reducedListSize_buildFinIso f hinj hadj i]
    have hdeg : ∀ j : Fin 4, (starGraph (3 : Fin 4)).degree j = ![1, 1, 1, 3] j := by decide
    rw [hdeg i]; fin_cases i <;> simp [f, l, hu₁.2, hu₂.2, hu₃.2, hv] <;> omega
  exact h.not_isReducible (S := Set.range f) ⟨v, 3, rfl⟩
    (isReducible_of_iso_colorable e hf' (isMultiDpColorable_starThree_fin h.seven_mul_le))

/-- Corollary 4.3 `(b)`: a minimal counterexample contains no `(3, 3, 4, 3, 3)`-path. -/
theorem IsMinimalCounterexample.no_33433_path (h : IsMinimalCounterexample G a b)
    {u₁ u₂ u₃ u₄ u₅ : V} (hnd : [u₁, u₂, u₃, u₄, u₅].Nodup)
    (h12 : G.Adj u₁ u₂) (h23 : G.Adj u₂ u₃) (h34 : G.Adj u₃ u₄) (h45 : G.Adj u₄ u₅)
    (d1 : G.degree u₁ = 3) (d2 : G.degree u₂ = 3) (d3 : G.degree u₃ = 4)
    (d4 : G.degree u₄ = 3) (d5 : G.degree u₅ = 3) : False := by
  let l : List V := [u₁, u₂, u₃, u₄, u₅]
  let f : Fin 5 → V := fun i ↦ l[i.1]
  have hinj : Function.Injective f := fin_inj_of_nodup hnd rfl
  have hne : ∀ {i j : Fin 5}, i ≠ j → f i ≠ f j := fun hij ↦ hinj.ne hij
  have hadj : ∀ i j, G.Adj (f i) (f j) ↔ (pathGraph 5).Adj i j := fun i j ↦ by
    have hn13 : ¬ G.Adj u₁ u₃ := not_adj_of_cliqueFree h.cliqueFree h12 h23
    have hn24 : ¬ G.Adj u₂ u₄ := not_adj_of_cliqueFree h.cliqueFree h23 h34
    have hn35 : ¬ G.Adj u₃ u₅ := not_adj_of_cliqueFree h.cliqueFree h34 h45
    have hn14 : ¬ G.Adj u₁ u₄ := fun h14 ↦
      h.no_333_path (hne (i := 0) (j := 4) (by decide)) h14 h45 d1 d4 d5
    have hn25 : ¬ G.Adj u₂ u₅ := fun h25 ↦
      h.no_333_path (hne (i := 0) (j := 4) (by decide)) h12 h25 d1 d2 d5
    have hn15 : ¬ G.Adj u₁ u₅ := fun h15 ↦
      h.no_333_path (hne (i := 0) (j := 3) (by decide)) h15 h45.symm d1 d5 d4
    fin_cases i <;> fin_cases j <;>
      simp [f, l, pathGraph_adj, h12, h12.symm, h23, h23.symm, h34, h34.symm, h45, h45.symm,
        hn13, not_symm hn13, hn24, not_symm hn24, hn35, not_symm hn35,
        hn14, not_symm hn14, hn25, not_symm hn25, hn15, not_symm hn15]
  let e := buildFinIso f hinj hadj
  have hf' : ∀ i : Fin 5, ![a - 2 * b, a - b, a - 2 * b, a - b, a - 2 * b] i ≤
      reducedListSize G a b (Set.range f) (e i) := fun i ↦ by
    rw [show e = buildFinIso f hinj hadj from rfl, reducedListSize_buildFinIso f hinj hadj i]
    have hdeg : ∀ j : Fin 5, (pathGraph 5).degree j = ![1, 2, 2, 2, 1] j := by decide
    rw [hdeg i]; fin_cases i <;> simp [f, l, d1, d2, d3, d4, d5] <;> omega
  exact h.not_isReducible (S := Set.range f) ⟨u₁, 0, rfl⟩
    (isReducible_of_iso_colorable e hf'
      (isMultiDpColorable_path_3_4 (k := 5) (by omega) h.seven_mul_le
        ![a - 2 * b, a - b, a - 2 * b, a - b, a - 2 * b]
        (fun i ↦ by fin_cases i <;> simp)
        (fun i hi ↦ by fin_cases i <;> simp at hi ⊢ <;> omega)))

/-- Corollary 4.3 `(e)`: a minimal counterexample contains no `(4, 3, 4, 3)`-`4`-cycle. -/
theorem IsMinimalCounterexample.no_4343_cycle (h : IsMinimalCounterexample G a b)
    {u₀ u₁ u₂ u₃ : V} (h02 : u₀ ≠ u₂) (h13 : u₁ ≠ u₃)
    (h01 : G.Adj u₀ u₁) (h12 : G.Adj u₁ u₂) (h23 : G.Adj u₂ u₃) (h30 : G.Adj u₃ u₀)
    (d0 : G.degree u₀ = 4) (d1 : G.degree u₁ = 3)
    (d2 : G.degree u₂ = 4) (d3 : G.degree u₃ = 3) : False := by
  let l : List V := [u₀, u₁, u₂, u₃]
  let f : Fin 4 → V := fun i ↦ l[i.1]
  have hnd : l.Nodup := by simp [l, h01.ne, h02, h30.symm.ne, h12.ne, h13, h23.ne]
  have hinj : Function.Injective f := fin_inj_of_nodup hnd rfl
  have hn02 : ¬ G.Adj u₀ u₂ := not_adj_of_cliqueFree h.cliqueFree h01 h12
  have hn13 : ¬ G.Adj u₁ u₃ := not_adj_of_cliqueFree h.cliqueFree h12 h23
  have hcyc : ∀ i j : Fin 4, (cycleGraph 4).Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3) := by
    decide
  have hadj : ∀ i j, G.Adj (f i) (f j) ↔ (cycleGraph 4).Adj i j := fun i j ↦ by
    rw [hcyc]
    fin_cases i <;> fin_cases j <;>
      simp [f, l, h01, h01.symm, h12, h12.symm, h23, h23.symm, h30, h30.symm,
        hn02, not_symm hn02, hn13, not_symm hn13]
  let e := buildFinIso f hinj hadj
  have hf' : ∀ i : Fin 4, ![a - 2 * b, a - b, a - 2 * b, a - b] i ≤
      reducedListSize G a b (Set.range f) (e i) := fun i ↦ by
    rw [show e = buildFinIso f hinj hadj from rfl, reducedListSize_buildFinIso f hinj hadj i]
    have hdeg : ∀ j : Fin 4, (cycleGraph 4).degree j = 2 := by decide
    rw [hdeg i]; fin_cases i <;> simp [f, l, d0, d1, d2, d3] <;> omega
  exact h.not_isReducible (S := Set.range f) ⟨u₀, 0, rfl⟩
    (isReducible_of_iso_colorable e hf'
      (isMultiDpColorable_cycle_3_4 (k := 4) (by omega) h.seven_mul_le
        ![a - 2 * b, a - b, a - 2 * b, a - b]
        (fun i ↦ by fin_cases i <;> simp)
        (fun i ↦ by fin_cases i <;> simp <;> omega)))

/-- Corollary 4.3 `(f)`: a minimal counterexample contains no `(4, 3, 3, 4, 3)`-`5`-cycle. -/
theorem IsMinimalCounterexample.no_43343_cycle (h : IsMinimalCounterexample G a b)
    {u₀ u₁ u₂ u₃ u₄ : V} (hnd : [u₀, u₁, u₂, u₃, u₄].Nodup)
    (h01 : G.Adj u₀ u₁) (h12 : G.Adj u₁ u₂) (h23 : G.Adj u₂ u₃)
    (h34 : G.Adj u₃ u₄) (h40 : G.Adj u₄ u₀)
    (d0 : G.degree u₀ = 4) (d1 : G.degree u₁ = 3) (d2 : G.degree u₂ = 3)
    (d3 : G.degree u₃ = 4) (d4 : G.degree u₄ = 3) : False := by
  let l : List V := [u₀, u₁, u₂, u₃, u₄]
  let f : Fin 5 → V := fun i ↦ l[i.1]
  have hinj : Function.Injective f := fin_inj_of_nodup hnd rfl
  have hn02 := not_adj_of_cliqueFree h.cliqueFree h01 h12
  have hn13 := not_adj_of_cliqueFree h.cliqueFree h12 h23
  have hn24 := not_adj_of_cliqueFree h.cliqueFree h23 h34
  have hn30 := not_adj_of_cliqueFree h.cliqueFree h34 h40
  have hn41 := not_adj_of_cliqueFree h.cliqueFree h40 h01
  have hcyc : ∀ i j : Fin 5, (cycleGraph 5).Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨
      (i = 4 ∧ j = 0) ∨ (i = 0 ∧ j = 4) := by
    decide
  have hadj : ∀ i j, G.Adj (f i) (f j) ↔ (cycleGraph 5).Adj i j := fun i j ↦ by
    rw [hcyc]
    fin_cases i <;> fin_cases j <;>
      simp [f, l, h01, h01.symm, h12, h12.symm, h23, h23.symm, h34, h34.symm, h40, h40.symm,
        hn02, not_symm hn02, hn13, not_symm hn13, hn24, not_symm hn24,
        hn30, not_symm hn30, hn41, not_symm hn41]
  let e := buildFinIso f hinj hadj
  have hf' : ∀ i : Fin 5, ![a - 2 * b, a - b, a - b, a - 2 * b, a - b] i ≤
      reducedListSize G a b (Set.range f) (e i) := fun i ↦ by
    rw [show e = buildFinIso f hinj hadj from rfl, reducedListSize_buildFinIso f hinj hadj i]
    have hdeg : ∀ j : Fin 5, (cycleGraph 5).degree j = 2 := by decide
    rw [hdeg i]; fin_cases i <;> simp [f, l, d0, d1, d2, d3, d4] <;> omega
  exact h.not_isReducible (S := Set.range f) ⟨u₀, 0, rfl⟩
    (isReducible_of_iso_colorable e hf'
      (isMultiDpColorable_cycle_3_4 (k := 5) (by omega) h.seven_mul_le
        ![a - 2 * b, a - b, a - b, a - 2 * b, a - b]
        (fun i ↦ by fin_cases i <;> simp)
        (fun i ↦ by fin_cases i <;> simp <;> omega)))

private lemma not_adj_third_three_nbr (h : IsMinimalCounterexample G a b) {v w₁ w₂ w₃ : V}
    (hv : G.degree v = 4) (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃)
    (ha₁ : G.Adj v w₁) (ha₂ : G.Adj v w₂)
    (d1 : G.degree w₁ = 3) (d2 : G.degree w₂ = 3) (d3 : G.degree w₃ = 3) : ¬ G.Adj v w₃ := by
  classical
  intro ha₃
  have hsub : ({w₁, w₂, w₃} : Finset V) ⊆ (G.neighborFinset v).filter fun u ↦ G.degree u = 3 := by
    intro x hx
    rcases by simpa using hx with rfl | rfl | rfl <;>
      exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v _).mpr (by assumption), by assumption⟩
  have hcard : ({w₁, w₂, w₃} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  have hle := (Finset.card_le_card hsub).trans (h.card_three_neighbors_le_two_of_deg_four hv)
  omega

/-- Corollary 4.3 `(c)`: a minimal counterexample contains no `(3, 3, 4, 3, 4, 3, 3)`-path. -/
theorem IsMinimalCounterexample.no_3343433_path (h : IsMinimalCounterexample G a b)
    {u₁ u₂ u₃ u₄ u₅ u₆ u₇ : V} (hnd : [u₁, u₂, u₃, u₄, u₅, u₆, u₇].Nodup)
    (h12 : G.Adj u₁ u₂) (h23 : G.Adj u₂ u₃) (h34 : G.Adj u₃ u₄)
    (h45 : G.Adj u₄ u₅) (h56 : G.Adj u₅ u₆) (h67 : G.Adj u₆ u₇)
    (d1 : G.degree u₁ = 3) (d2 : G.degree u₂ = 3) (d3 : G.degree u₃ = 4) (d4 : G.degree u₄ = 3)
    (d5 : G.degree u₅ = 4) (d6 : G.degree u₆ = 3) (d7 : G.degree u₇ = 3) : False := by
  let l : List V := [u₁, u₂, u₃, u₄, u₅, u₆, u₇]
  let f : Fin 7 → V := fun i ↦ l[i.1]
  have hinj : Function.Injective f := fin_inj_of_nodup hnd rfl
  have hne : ∀ {i j : Fin 7}, i ≠ j → f i ≠ f j := fun hij ↦ hinj.ne hij
  have hn13 := not_adj_of_cliqueFree h.cliqueFree h12 h23
  have hn24 := not_adj_of_cliqueFree h.cliqueFree h23 h34
  have hn35 := not_adj_of_cliqueFree h.cliqueFree h34 h45
  have hn46 := not_adj_of_cliqueFree h.cliqueFree h45 h56
  have hn57 := not_adj_of_cliqueFree h.cliqueFree h56 h67
  have hn14 : ¬ G.Adj u₁ u₄ := fun x ↦
    h.no_333_path (hne (i := 1) (j := 3) (by decide)) h12.symm x d2 d1 d4
  have hn16 : ¬ G.Adj u₁ u₆ := fun x ↦
    h.no_333_path (hne (i := 1) (j := 5) (by decide)) h12.symm x d2 d1 d6
  have hn17 : ¬ G.Adj u₁ u₇ := fun x ↦
    h.no_333_path (hne (i := 1) (j := 6) (by decide)) h12.symm x d2 d1 d7
  have hn26 : ¬ G.Adj u₂ u₆ := fun x ↦
    h.no_333_path (hne (i := 0) (j := 5) (by decide)) h12 x d1 d2 d6
  have hn27 : ¬ G.Adj u₂ u₇ := fun x ↦
    h.no_333_path (hne (i := 0) (j := 6) (by decide)) h12 x d1 d2 d7
  have hn47 : ¬ G.Adj u₄ u₇ := fun x ↦
    h.no_333_path (hne (i := 3) (j := 5) (by decide)) x h67.symm d4 d7 d6
  have hn51 : ¬ G.Adj u₅ u₁ := not_adj_third_three_nbr h d5
    (hne (i := 3) (j := 5) (by decide)) (hne (i := 3) (j := 0) (by decide))
    (hne (i := 5) (j := 0) (by decide)) h45.symm h56 d4 d6 d1
  have hn52 : ¬ G.Adj u₅ u₂ := not_adj_third_three_nbr h d5
    (hne (i := 3) (j := 5) (by decide)) (hne (i := 3) (j := 1) (by decide))
    (hne (i := 5) (j := 1) (by decide)) h45.symm h56 d4 d6 d2
  have hn36 : ¬ G.Adj u₃ u₆ := not_adj_third_three_nbr h d3
    (hne (i := 1) (j := 3) (by decide)) (hne (i := 1) (j := 5) (by decide))
    (hne (i := 3) (j := 5) (by decide)) h23.symm h34 d2 d4 d6
  have hn37 : ¬ G.Adj u₃ u₇ := not_adj_third_three_nbr h d3
    (hne (i := 1) (j := 3) (by decide)) (hne (i := 1) (j := 6) (by decide))
    (hne (i := 3) (j := 6) (by decide)) h23.symm h34 d2 d4 d7
  have hadj : ∀ i j, G.Adj (f i) (f j) ↔ (pathGraph 7).Adj i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [f, l, pathGraph_adj, h12, h12.symm, h23, h23.symm, h34, h34.symm,
        h45, h45.symm, h56, h56.symm, h67, h67.symm,
        hn13, not_symm hn13, hn24, not_symm hn24, hn35, not_symm hn35,
        hn46, not_symm hn46, hn57, not_symm hn57, hn14, not_symm hn14,
        hn16, not_symm hn16, hn17, not_symm hn17, hn26, not_symm hn26,
        hn27, not_symm hn27, hn47, not_symm hn47, hn51, not_symm hn51,
        hn52, not_symm hn52, hn36, not_symm hn36, hn37, not_symm hn37]
  let e := buildFinIso f hinj hadj
  have hf' : ∀ i : Fin 7,
      ![a - 2 * b, a - b, a - 2 * b, a - b, a - 2 * b, a - b, a - 2 * b] i ≤
        reducedListSize G a b (Set.range f) (e i) := fun i ↦ by
    rw [show e = buildFinIso f hinj hadj from rfl, reducedListSize_buildFinIso f hinj hadj i]
    have hdeg : ∀ j : Fin 7, (pathGraph 7).degree j = ![1, 2, 2, 2, 2, 2, 1] j := by decide
    rw [hdeg i]; fin_cases i <;> simp [f, l, d1, d2, d3, d4, d5, d6, d7] <;> omega
  exact h.not_isReducible (S := Set.range f) ⟨u₁, 0, rfl⟩
    (isReducible_of_iso_colorable e hf'
      (isMultiDpColorable_path_3_4 (k := 7) (by omega) h.seven_mul_le
        ![a - 2 * b, a - b, a - 2 * b, a - b, a - 2 * b, a - b, a - 2 * b]
        (fun i ↦ by fin_cases i <;> simp)
        (fun i hi ↦ by fin_cases i <;> simp at hi ⊢ <;> omega)))

/-- Corollary 4.3 `(g)`: a minimal counterexample contains no configuration `(g)`
(`u₁–u₄`, `u₄–u₃–u₅–u₂–u₄`, degrees `(3, 4, 3, 4, 3)`). -/
theorem IsMinimalCounterexample.no_reducibleG5 (h : IsMinimalCounterexample G a b)
    {u₁ u₂ u₃ u₄ u₅ : V} (hnd : [u₁, u₂, u₃, u₄, u₅].Nodup)
    (h14 : G.Adj u₁ u₄) (h24 : G.Adj u₂ u₄) (h25 : G.Adj u₂ u₅)
    (h34 : G.Adj u₃ u₄) (h35 : G.Adj u₃ u₅)
    (d1 : G.degree u₁ = 3) (d2 : G.degree u₂ = 4) (d3 : G.degree u₃ = 3)
    (d4 : G.degree u₄ = 4) (d5 : G.degree u₅ = 3) : False := by
  let l : List V := [u₁, u₂, u₃, u₄, u₅]
  let f : Fin 5 → V := fun i ↦ l[i.1]
  have hinj : Function.Injective f := fin_inj_of_nodup hnd rfl
  have hne : ∀ {i j : Fin 5}, i ≠ j → f i ≠ f j := fun hij ↦ hinj.ne hij
  have hn12 := not_adj_of_cliqueFree h.cliqueFree h14 h24.symm
  have hn13 := not_adj_of_cliqueFree h.cliqueFree h14 h34.symm
  have hn23 := not_adj_of_cliqueFree h.cliqueFree h24 h34.symm
  have hn45 := not_adj_of_cliqueFree h.cliqueFree h24.symm h25
  have hn15 : ¬ G.Adj u₁ u₅ := fun x ↦
    h.no_333_path (hne (i := 0) (j := 2) (by decide)) x h35.symm d1 d5 d3
  have hadj : ∀ i j, G.Adj (f i) (f j) ↔ reducibleG5Graph.Adj i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [f, l, reducibleG5Graph_adj, h14, h14.symm, h24, h24.symm, h25, h25.symm,
        h34, h34.symm, h35, h35.symm,
        hn12, not_symm hn12, hn13, not_symm hn13, hn23, not_symm hn23,
        hn45, not_symm hn45, hn15, not_symm hn15]
  let e := buildFinIso f hinj hadj
  have hf' : ∀ i : Fin 5, ![a - 2 * b, a - 2 * b, a - b, a - b, a - b] i ≤
      reducedListSize G a b (Set.range f) (e i) := fun i ↦ by
    rw [show e = buildFinIso f hinj hadj from rfl, reducedListSize_buildFinIso f hinj hadj i]
    have hdeg : ∀ j : Fin 5, reducibleG5Graph.degree j = ![1, 2, 2, 3, 2] j := by decide
    rw [hdeg i]; fin_cases i <;> simp [f, l, d1, d2, d3, d4, d5] <;> omega
  exact h.not_isReducible (S := Set.range f) ⟨u₁, 0, rfl⟩
    (isReducible_of_iso_colorable e hf' (isMultiDpColorable_reducibleG5 h.seven_mul_le))

end Corollary43

/-! ### Planar Face & `4`-Vertex Taxonomy and Lemma 4.4 -/

section FaceTaxonomyAndLemma44

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertex `v` is incident to face `f` of rotation `ρ` if some dart of `f` starts at `v`. -/
def FaceIncident (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : Perm G.Dart)
    (v : V) (f : RotationFace G ρ) : Prop :=
  ∃ d ∈ rotationFaceDarts G ρ f, d.fst = v

@[simp] theorem faceIncident_iff {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart}
    {v : V} {f : RotationFace G ρ} :
    FaceIncident G ρ v f ↔ ∃ d ∈ rotationFaceDarts G ρ f, d.fst = v := Iff.rfl

theorem faceIncident_def (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : Perm G.Dart)
    (v : V) (f : RotationFace G ρ) :
    FaceIncident G ρ v f = ∃ d ∈ rotationFaceDarts G ρ f, d.fst = v := propext faceIncident_iff

/-- Number of darts in `f` whose initial vertex is a `3`-vertex (equals the number of `3`-vertices
on `f` whenever `d ↦ d.fst` is injective on `f`, e.g. on any `4`- or `5`-face with `δ(G) ≥ 2`). -/
@[expose] def faceThreeVertexCount (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : Perm G.Dart)
    (f : RotationFace G ρ) : ℕ :=
  ((rotationFaceDarts G ρ f).filter fun d ↦ G.degree d.fst = 3).card

theorem faceThreeVertexCount_def (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : Perm G.Dart)
    (f : RotationFace G ρ) :
    faceThreeVertexCount G ρ f =
      ((rotationFaceDarts G ρ f).filter fun d ↦ G.degree d.fst = 3).card := rfl

/-- `f` is a `(k₁, k₂, k₃, k₄)`-`4`-face of rotation `ρ` if `f` has degree `4` and its boundary
vertices read cyclically in either orientation have degrees `(k₁, k₂, k₃, k₄)`. -/
def IsFourFaceDeg (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : Perm G.Dart)
    (f : RotationFace G ρ) (k₁ k₂ k₃ k₄ : ℕ) : Prop :=
  rotationFaceDegree G ρ f = 4 ∧
    ∃ d₀ ∈ rotationFaceDarts G ρ f,
      let d₁ := rotationFacePerm G ρ d₀
      let d₂ := rotationFacePerm G ρ d₁
      let d₃ := rotationFacePerm G ρ d₂
      (G.degree d₀.fst = k₁ ∧ G.degree d₁.fst = k₂ ∧
          G.degree d₂.fst = k₃ ∧ G.degree d₃.fst = k₄) ∨
        (G.degree d₀.fst = k₁ ∧ G.degree d₃.fst = k₂ ∧
          G.degree d₂.fst = k₃ ∧ G.degree d₁.fst = k₄)

@[simp] theorem isFourFaceDeg_iff {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart}
    {f : RotationFace G ρ} {k₁ k₂ k₃ k₄ : ℕ} :
    IsFourFaceDeg G ρ f k₁ k₂ k₃ k₄ ↔
      rotationFaceDegree G ρ f = 4 ∧
        ∃ d₀ ∈ rotationFaceDarts G ρ f,
          let d₁ := rotationFacePerm G ρ d₀
          let d₂ := rotationFacePerm G ρ d₁
          let d₃ := rotationFacePerm G ρ d₂
          (G.degree d₀.fst = k₁ ∧ G.degree d₁.fst = k₂ ∧
              G.degree d₂.fst = k₃ ∧ G.degree d₃.fst = k₄) ∨
            (G.degree d₀.fst = k₁ ∧ G.degree d₃.fst = k₂ ∧
              G.degree d₂.fst = k₃ ∧ G.degree d₁.fst = k₄) := Iff.rfl

theorem isFourFaceDeg_def (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : Perm G.Dart)
    (f : RotationFace G ρ) (k₁ k₂ k₃ k₄ : ℕ) :
    IsFourFaceDeg G ρ f k₁ k₂ k₃ k₄ =
      (rotationFaceDegree G ρ f = 4 ∧
        ∃ d₀ ∈ rotationFaceDarts G ρ f,
          let d₁ := rotationFacePerm G ρ d₀
          let d₂ := rotationFacePerm G ρ d₁
          let d₃ := rotationFacePerm G ρ d₂
          (G.degree d₀.fst = k₁ ∧ G.degree d₁.fst = k₂ ∧
              G.degree d₂.fst = k₃ ∧ G.degree d₃.fst = k₄) ∨
            (G.degree d₀.fst = k₁ ∧ G.degree d₃.fst = k₂ ∧
              G.degree d₂.fst = k₃ ∧ G.degree d₁.fst = k₄)) := propext isFourFaceDeg_iff

/-- A `(4, 4, 3, 3)`-face. -/
def IsFourFourThreeThreeFace (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : Perm G.Dart)
    (f : RotationFace G ρ) : Prop := IsFourFaceDeg G ρ f 4 4 3 3

/-- A `(4, 5, 3, 3)`-face. -/
def IsFourFiveThreeThreeFace (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : Perm G.Dart)
    (f : RotationFace G ρ) : Prop := IsFourFaceDeg G ρ f 4 5 3 3

/-- A `(4, 3, 5, 3)`-face. -/
def IsFourThreeFiveThreeFace (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : Perm G.Dart)
    (f : RotationFace G ρ) : Prop := IsFourFaceDeg G ρ f 4 3 5 3

/-- A `(4, 4, 4, 3)`-face. -/
def IsFourFourFourThreeFace (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : Perm G.Dart)
    (f : RotationFace G ρ) : Prop := IsFourFaceDeg G ρ f 4 4 4 3

/-- A `(4, 4, 4, 4)`-face. -/
def IsFourFourFourFourFace (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : Perm G.Dart)
    (f : RotationFace G ρ) : Prop := IsFourFaceDeg G ρ f 4 4 4 4

/-- A light `4`-face: a `(4, 4, 3, 3)`-face, `(4, 5, 3, 3)`-face, or `(4, 3, 5, 3)`-face. -/
def IsLightFourFace (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : Perm G.Dart)
    (f : RotationFace G ρ) : Prop :=
  IsFourFourThreeThreeFace G ρ f ∨ IsFourFiveThreeThreeFace G ρ f ∨ IsFourThreeFiveThreeFace G ρ f

@[simp] theorem isFourFourThreeThreeFace_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {ρ : Perm G.Dart} {f : RotationFace G ρ} :
    IsFourFourThreeThreeFace G ρ f ↔ IsFourFaceDeg G ρ f 4 4 3 3 := Iff.rfl
@[simp] theorem isFourFiveThreeThreeFace_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {ρ : Perm G.Dart} {f : RotationFace G ρ} :
    IsFourFiveThreeThreeFace G ρ f ↔ IsFourFaceDeg G ρ f 4 5 3 3 := Iff.rfl
@[simp] theorem isFourThreeFiveThreeFace_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {ρ : Perm G.Dart} {f : RotationFace G ρ} :
    IsFourThreeFiveThreeFace G ρ f ↔ IsFourFaceDeg G ρ f 4 3 5 3 := Iff.rfl
@[simp] theorem isFourFourFourThreeFace_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {ρ : Perm G.Dart} {f : RotationFace G ρ} :
    IsFourFourFourThreeFace G ρ f ↔ IsFourFaceDeg G ρ f 4 4 4 3 := Iff.rfl
@[simp] theorem isFourFourFourFourFace_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {ρ : Perm G.Dart} {f : RotationFace G ρ} :
    IsFourFourFourFourFace G ρ f ↔ IsFourFaceDeg G ρ f 4 4 4 4 := Iff.rfl
@[simp] theorem isLightFourFace_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {ρ : Perm G.Dart} {f : RotationFace G ρ} :
    IsLightFourFace G ρ f ↔
      IsFourFourThreeThreeFace G ρ f ∨ IsFourFiveThreeThreeFace G ρ f ∨
        IsFourThreeFiveThreeFace G ρ f := Iff.rfl

instance instDecidableFaceIncident {G : SimpleGraph V} [DecidableRel G.Adj]
    {ρ : Perm G.Dart} {v : V} {f : RotationFace G ρ} :
    Decidable (FaceIncident G ρ v f) :=
  decidable_of_iff' _ faceIncident_iff

instance instDecidableIsFourFaceDeg {G : SimpleGraph V} [DecidableRel G.Adj]
    {ρ : Perm G.Dart} {f : RotationFace G ρ} {k₁ k₂ k₃ k₄ : ℕ} :
    Decidable (IsFourFaceDeg G ρ f k₁ k₂ k₃ k₄) :=
  decidable_of_iff' _ isFourFaceDeg_iff

instance instDecidableIsFourFourThreeThreeFace {G : SimpleGraph V} [DecidableRel G.Adj]
    {ρ : Perm G.Dart} {f : RotationFace G ρ} :
    Decidable (IsFourFourThreeThreeFace G ρ f) :=
  decidable_of_iff' _ isFourFourThreeThreeFace_iff

instance instDecidableIsFourFiveThreeThreeFace {G : SimpleGraph V} [DecidableRel G.Adj]
    {ρ : Perm G.Dart} {f : RotationFace G ρ} :
    Decidable (IsFourFiveThreeThreeFace G ρ f) :=
  decidable_of_iff' _ isFourFiveThreeThreeFace_iff

instance instDecidableIsFourThreeFiveThreeFace {G : SimpleGraph V} [DecidableRel G.Adj]
    {ρ : Perm G.Dart} {f : RotationFace G ρ} :
    Decidable (IsFourThreeFiveThreeFace G ρ f) :=
  decidable_of_iff' _ isFourThreeFiveThreeFace_iff

instance instDecidableIsLightFourFace {G : SimpleGraph V} [DecidableRel G.Adj]
    {ρ : Perm G.Dart} {f : RotationFace G ρ} :
    Decidable (IsLightFourFace G ρ f) :=
  decidable_of_iff' _ isLightFourFace_iff

/-- A strong `4`-vertex: `G.degree v = 4` and not incident to any light `4`-face. -/
def IsStrongFourVertex (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : Perm G.Dart) (v : V) :
    Prop :=
  G.degree v = 4 ∧ ∀ f : RotationFace G ρ, FaceIncident G ρ v f → ¬ IsLightFourFace G ρ f

/-- A normal `4`-vertex: `G.degree v = 4`, incident to a light `4`-face, and with three outgoing
darts bounding `5^+`-faces. -/
def IsNormalFourVertex (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : Perm G.Dart) (v : V) :
    Prop :=
  G.degree v = 4 ∧
    (∃ f₁ : RotationFace G ρ, FaceIncident G ρ v f₁ ∧ IsLightFourFace G ρ f₁) ∧
    (Finset.univ.filter fun d : G.Dart ↦
      d.fst = v ∧ 5 ≤ rotationFaceDegree G ρ (rotationFaceOf G ρ d)).card = 3

/-- A weak `4`-vertex: `G.degree v = 4`, incident to a light `4`-face and a distinct `4`-face
containing no `3`-vertex. -/
def IsWeakFourVertex (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : Perm G.Dart) (v : V) : Prop :=
  G.degree v = 4 ∧
    ∃ f₁ f₂ : RotationFace G ρ, f₁ ≠ f₂ ∧ FaceIncident G ρ v f₁ ∧ FaceIncident G ρ v f₂ ∧
      IsLightFourFace G ρ f₁ ∧ rotationFaceDegree G ρ f₂ = 4 ∧ faceThreeVertexCount G ρ f₂ = 0

/-- A very weak `4`-vertex: `G.degree v = 4`, incident to a light `4`-face and a distinct `4`-face
containing one `3`-vertex. -/
def IsVeryWeakFourVertex (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : Perm G.Dart) (v : V) :
    Prop :=
  G.degree v = 4 ∧
    ∃ f₁ f₂ : RotationFace G ρ, f₁ ≠ f₂ ∧ FaceIncident G ρ v f₁ ∧ FaceIncident G ρ v f₂ ∧
      IsLightFourFace G ρ f₁ ∧ rotationFaceDegree G ρ f₂ = 4 ∧ faceThreeVertexCount G ρ f₂ = 1

/-- A special `5`-face `f` of a weak or very weak `4`-vertex `v`: `f` has degree `5` and shares
an edge `v u` (with `G.degree u = 3`) with a light `4`-face. -/
def IsSpecialFiveFace (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : Perm G.Dart) (v : V)
    (f : RotationFace G ρ) : Prop :=
  (IsWeakFourVertex G ρ v ∨ IsVeryWeakFourVertex G ρ v) ∧
    rotationFaceDegree G ρ f = 5 ∧
    ∃ d ∈ rotationFaceDarts G ρ f,
      (d.fst = v ∧ G.degree d.snd = 3 ∨ d.snd = v ∧ G.degree d.fst = 3) ∧
      IsLightFourFace G ρ (rotationFaceOf G ρ d.symm)

@[simp] theorem isStrongFourVertex_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {ρ : Perm G.Dart} {v : V} :
    IsStrongFourVertex G ρ v ↔
      G.degree v = 4 ∧ ∀ f, FaceIncident G ρ v f → ¬ IsLightFourFace G ρ f := Iff.rfl
@[simp] theorem isNormalFourVertex_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {ρ : Perm G.Dart} {v : V} :
    IsNormalFourVertex G ρ v ↔
      G.degree v = 4 ∧ (∃ f₁, FaceIncident G ρ v f₁ ∧ IsLightFourFace G ρ f₁) ∧
      (Finset.univ.filter fun d : G.Dart ↦
        d.fst = v ∧ 5 ≤ rotationFaceDegree G ρ (rotationFaceOf G ρ d)).card = 3 := Iff.rfl
@[simp] theorem isWeakFourVertex_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {ρ : Perm G.Dart} {v : V} :
    IsWeakFourVertex G ρ v ↔
      G.degree v = 4 ∧
        ∃ f₁ f₂, f₁ ≠ f₂ ∧ FaceIncident G ρ v f₁ ∧ FaceIncident G ρ v f₂ ∧
          IsLightFourFace G ρ f₁ ∧ rotationFaceDegree G ρ f₂ = 4 ∧
          faceThreeVertexCount G ρ f₂ = 0 := Iff.rfl
@[simp] theorem isVeryWeakFourVertex_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {ρ : Perm G.Dart} {v : V} :
    IsVeryWeakFourVertex G ρ v ↔
      G.degree v = 4 ∧
        ∃ f₁ f₂, f₁ ≠ f₂ ∧ FaceIncident G ρ v f₁ ∧ FaceIncident G ρ v f₂ ∧
          IsLightFourFace G ρ f₁ ∧ rotationFaceDegree G ρ f₂ = 4 ∧
          faceThreeVertexCount G ρ f₂ = 1 := Iff.rfl
@[simp] theorem isSpecialFiveFace_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {ρ : Perm G.Dart} {v : V} {f : RotationFace G ρ} :
    IsSpecialFiveFace G ρ v f ↔
      (IsWeakFourVertex G ρ v ∨ IsVeryWeakFourVertex G ρ v) ∧
        rotationFaceDegree G ρ f = 5 ∧
        ∃ d ∈ rotationFaceDarts G ρ f,
          (d.fst = v ∧ G.degree d.snd = 3 ∨ d.snd = v ∧ G.degree d.fst = 3) ∧
          IsLightFourFace G ρ (rotationFaceOf G ρ d.symm) := Iff.rfl

private lemma fourFace_dart_fst_inj {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) (hmin2 : ∀ v : V, 2 ≤ G.degree v)
    {f : RotationFace G ρ} (hf : rotationFaceDegree G ρ f = 4)
    {d₁ d₂ : G.Dart} (h1 : d₁ ∈ rotationFaceDarts G ρ f) (h2 : d₂ ∈ rotationFaceDarts G ρ f)
    (heq : d₁.fst = d₂.fst) : d₁ = d₂ := by
  obtain rfl : rotationFaceOf G ρ d₁ = f := (mem_rotationFaceDarts_iff G ρ).mp h1
  obtain ⟨_, _, _, _, _, n01, n02, n03, _, _, _, hdarts⟩ := fourFace_spec hρ hmin2 hf
  rw [hdarts] at h2
  rcases by simpa using h2 with rfl | rfl | rfl | rfl
  · rfl
  · exact absurd heq n01
  · exact absurd heq n02
  · exact absurd heq n03

private lemma card_four_distinct_filter {α : Type*} [DecidableEq α] (P : α → Prop)
    [DecidablePred P] {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (({a, b, c, d} : Finset α).filter P).card =
      (if P a then 1 else 0) + (if P b then 1 else 0) +
        (if P c then 1 else 0) + (if P d then 1 else 0) := by
  rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
  split_ifs <;> simp [hab, hac, had, hbc, hbd, hcd, Finset.card_insert_of_notMem]

private lemma faceThreeVertexCount_fourFace_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ) (hmin2 : ∀ v : V, 2 ≤ G.degree v)
    {f : RotationFace G ρ} (hf : rotationFaceDegree G ρ f = 4)
    {d₀ : G.Dart} (hd₀ : d₀ ∈ rotationFaceDarts G ρ f) :
    let d₁ := rotationFacePerm G ρ d₀
    let d₂ := rotationFacePerm G ρ d₁
    let d₃ := rotationFacePerm G ρ d₂
    faceThreeVertexCount G ρ f =
      (if G.degree d₀.fst = 3 then 1 else 0) + (if G.degree d₁.fst = 3 then 1 else 0) +
        (if G.degree d₂.fst = 3 then 1 else 0) + (if G.degree d₃.fst = 3 then 1 else 0) := by
  obtain rfl : rotationFaceOf G ρ d₀ = f := (mem_rotationFaceDarts_iff G ρ).mp hd₀
  obtain ⟨_, _, _, _, _, n01, n02, n03, n12, n13, n23, hdarts⟩ := fourFace_spec hρ hmin2 hf
  intro d₁ d₂ d₃
  rw [faceThreeVertexCount_def, hdarts]
  exact card_four_distinct_filter (fun d : G.Dart ↦ G.degree d.fst = 3)
    (fun h ↦ n01 (congrArg (fun d : G.Dart ↦ d.fst) h))
    (fun h ↦ n02 (congrArg (fun d : G.Dart ↦ d.fst) h))
    (fun h ↦ n03 (congrArg (fun d : G.Dart ↦ d.fst) h))
    (fun h ↦ n12 (congrArg (fun d : G.Dart ↦ d.fst) h))
    (fun h ↦ n13 (congrArg (fun d : G.Dart ↦ d.fst) h))
    (fun h ↦ n23 (congrArg (fun d : G.Dart ↦ d.fst) h))

/-- Every light `4`-face has degree `4` and exactly two `3`-vertices. -/
theorem faceThreeVertexCount_eq_two_of_isLightFourFace {G : SimpleGraph V} [DecidableRel G.Adj]
    {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ) (hmin2 : ∀ v : V, 2 ≤ G.degree v)
    {f : RotationFace G ρ} (hl : IsLightFourFace G ρ f) :
    rotationFaceDegree G ρ f = 4 ∧ faceThreeVertexCount G ρ f = 2 := by
  rcases hl with ⟨hf, d₀, hd₀, hdeg⟩ | ⟨hf, d₀, hd₀, hdeg⟩ | ⟨hf, d₀, hd₀, hdeg⟩ <;>
    refine ⟨hf, ?_⟩ <;>
    rw [faceThreeVertexCount_fourFace_eq hρ hmin2 hf hd₀] <;>
    rcases hdeg with ⟨h0, h1, h2, h3⟩ | ⟨h0, h3, h2, h1⟩ <;>
    (rw [h0, h1, h2, h3]; decide)

/-- In a minimal counterexample, every vertex `v` is incident to at most `G.degree v / 2`
`4`-faces. -/
theorem IsMinimalCounterexample.card_fourFaces_at_vertex_le {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) (v : V) :
    ((Finset.univ : Finset (RotationFace G ρ)).filter fun f ↦
      FaceIncident G ρ v f ∧ rotationFaceDegree G ρ f = 4).card ≤ G.degree v / 2 := by
  classical
  have hmin := h.three_le_degree
  have hmin2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by have := hmin u; omega
  have hle : ((Finset.univ : Finset (RotationFace G ρ)).filter fun f ↦
      FaceIncident G ρ v f ∧ rotationFaceDegree G ρ f = 4).card ≤
      (Finset.univ.filter fun d : G.Dart ↦
        d.fst = v ∧ rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4).card := by
    refine Finset.card_le_card_of_injOn
      (fun f ↦ if hf : FaceIncident G ρ v f then hf.choose else
        Classical.choice h.nonempty_dart)
      (fun f hf ↦ ?_) (fun f₁ hf₁ f₂ hf₂ heq ↦ ?_)
    · obtain ⟨hinc, hdeg⟩ := (Finset.mem_filter.mp hf).2
      simp only [hinc, ↓reduceDIte]
      have hd := hinc.choose_spec
      have hof : rotationFaceOf G ρ hinc.choose = f := (mem_rotationFaceDarts_iff G ρ).mp hd.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd.2, by rw [hof]; exact hdeg⟩
    · obtain ⟨hinc₁, _⟩ := (Finset.mem_filter.mp hf₁).2
      obtain ⟨hinc₂, _⟩ := (Finset.mem_filter.mp hf₂).2
      simp only [hinc₁, hinc₂, ↓reduceDIte] at heq
      have h1 := (mem_rotationFaceDarts_iff G ρ).mp hinc₁.choose_spec.1
      have h2 := (mem_rotationFaceDarts_iff G ρ).mp hinc₂.choose_spec.1
      rw [← h1, ← h2, heq]
  exact hle.trans (card_fourFace_darts_at_vertex_le hρ hmin h.cliqueFree h.hasNoNormAdjFourCycle v)

/-- A `4`-vertex in a minimal counterexample is incident to at most two `4`-faces. -/
theorem IsMinimalCounterexample.card_fourFaces_at_fourVertex_le_two {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) {v : V} (hv : G.degree v = 4) :
    ((Finset.univ : Finset (RotationFace G ρ)).filter fun f ↦
      FaceIncident G ρ v f ∧ rotationFaceDegree G ρ f = 4).card ≤ 2 := by
  simpa [hv] using h.card_fourFaces_at_vertex_le hρ v

/-- Every `4`-face in a minimal counterexample has at most two `3`-vertices. -/
theorem IsMinimalCounterexample.faceThreeVertexCount_le_two_of_fourFace {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) {f : RotationFace G ρ} (hf : rotationFaceDegree G ρ f = 4) :
    faceThreeVertexCount G ρ f ≤ 2 := by
  obtain ⟨d₀, rfl⟩ := rotationFaceOf_surjective G ρ f
  have hmin2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by have := h.three_le_degree u; omega
  obtain ⟨_, h01, h12, h23, h30, n01, n02, n03, n12, n13, n23, _⟩ := fourFace_spec hρ hmin2 hf
  let d₁ := rotationFacePerm G ρ d₀; let d₂ := rotationFacePerm G ρ d₁
  let d₃ := rotationFacePerm G ρ d₂
  rw [faceThreeVertexCount_fourFace_eq hρ hmin2 hf ((mem_rotationFaceDarts_iff G ρ).mpr rfl)]
  by_contra hgt
  by_cases k0 : G.degree d₀.fst = 3 <;>
    by_cases k1 : G.degree (rotationFacePerm G ρ d₀).fst = 3 <;>
    by_cases k2 : G.degree (rotationFacePerm G ρ (rotationFacePerm G ρ d₀)).fst = 3 <;>
    by_cases k3 : G.degree (rotationFacePerm G ρ (rotationFacePerm G ρ
      (rotationFacePerm G ρ d₀))).fst = 3
  all_goals simp only [k0, k1, k2, k3, ↓reduceIte] at hgt
  all_goals first
    | omega
    | exact h.no_333_path n02 (h01 ▸ d₀.adj) (h12 ▸ d₁.adj) k0 k1 k2
    | exact h.no_333_path n13 (h12 ▸ d₁.adj) (h23 ▸ d₂.adj) k1 k2 k3
    | exact h.no_333_path n02.symm (h23 ▸ d₂.adj) (h30 ▸ d₃.adj) k2 k3 k0
    | exact h.no_333_path n13.symm (h30 ▸ d₃.adj) (h01 ▸ d₀.adj) k3 k0 k1

/-- A minimal counterexample has no `(4, 3, 4, 3)`-face. -/
theorem IsMinimalCounterexample.no_4343_face {G : SimpleGraph V} [DecidableRel G.Adj] {a b : ℕ}
    (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    {f : RotationFace G ρ} : ¬ IsFourFaceDeg G ρ f 4 3 4 3 := by
  rintro ⟨hf, d₀, hd₀, hdeg⟩
  obtain rfl : rotationFaceOf G ρ d₀ = f := (mem_rotationFaceDarts_iff G ρ).mp hd₀
  have hmin2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by have := h.three_le_degree u; omega
  obtain ⟨_, h01, h12, h23, h30, _, n02, _, _, n13, _, _⟩ := fourFace_spec hρ hmin2 hf
  rcases hdeg with ⟨k0, k1, k2, k3⟩ | ⟨k0, k3, k2, k1⟩ <;>
    exact h.no_4343_cycle n02 n13 (h01 ▸ d₀.adj) (h12 ▸ (rotationFacePerm G ρ d₀).adj)
      (h23 ▸ (rotationFacePerm G ρ (rotationFacePerm G ρ d₀)).adj)
      (h30 ▸ (rotationFacePerm G ρ (rotationFacePerm G ρ (rotationFacePerm G ρ d₀))).adj)
      k0 k1 k2 k3

/-- Classification of `4`-faces with two `3`-vertices in a minimal counterexample: every such face
is either light, contains a `6^+`-vertex, or contains two `5`-vertices. -/
theorem IsMinimalCounterexample.fourFace_two_threeVertices_classify {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) {f : RotationFace G ρ} (hf : rotationFaceDegree G ρ f = 4)
    (h3 : faceThreeVertexCount G ρ f = 2) :
    IsLightFourFace G ρ f ∨
      (∃ d ∈ rotationFaceDarts G ρ f, 6 ≤ G.degree d.fst) ∨
      ((rotationFaceDarts G ρ f).filter fun d ↦ G.degree d.fst = 5).card = 2 := by
  obtain ⟨d₀, rfl⟩ := rotationFaceOf_surjective G ρ f
  have hmin2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by have := h.three_le_degree u; omega
  obtain ⟨hclose, h01, h12, h23, h30, n01, n02, n03, n12, n13, n23, hdarts⟩ :=
    fourFace_spec hρ hmin2 hf
  let d₁ := rotationFacePerm G ρ d₀; let d₂ := rotationFacePerm G ρ d₁
  let d₃ := rotationFacePerm G ρ d₂
  have hstep1 : rotationFacePerm G ρ d₃ = d₀ := hclose
  have hstep2 : rotationFacePerm G ρ (rotationFacePerm G ρ d₃) = d₁ := by rw [hstep1]
  have hstep3 : rotationFacePerm G ρ (rotationFacePerm G ρ (rotationFacePerm G ρ d₃)) = d₂ := by
    rw [hstep1]
  have hd0 : d₀ ∈ rotationFaceDarts G ρ (rotationFaceOf G ρ d₀) := by
    rw [hdarts]; exact Finset.mem_insert_self _ _
  have hd1 : d₁ ∈ rotationFaceDarts G ρ (rotationFaceOf G ρ d₀) := by
    rw [hdarts]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hd2 : d₂ ∈ rotationFaceDarts G ρ (rotationFaceOf G ρ d₀) := by
    rw [hdarts]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hd3 : d₃ ∈ rotationFaceDarts G ρ (rotationFaceOf G ρ d₀) := by
    rw [hdarts]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_singleton_self _)))
  by_cases h6 : ∃ d ∈ rotationFaceDarts G ρ (rotationFaceOf G ρ d₀), 6 ≤ G.degree d.fst
  · exact Or.inr (Or.inl h6)
  push Not at h6
  have hlt6 : ∀ d ∈ rotationFaceDarts G ρ (rotationFaceOf G ρ d₀), G.degree d.fst ≤ 5 :=
    fun d hd ↦ by have := h6 d hd; omega
  have h3eq := faceThreeVertexCount_fourFace_eq hρ hmin2 hf hd0
  rw [h3] at h3eq
  have h5eq : ((rotationFaceDarts G ρ (rotationFaceOf G ρ d₀)).filter
      fun d ↦ G.degree d.fst = 5).card =
      (if G.degree d₀.fst = 5 then 1 else 0) + (if G.degree d₁.fst = 5 then 1 else 0) +
        (if G.degree d₂.fst = 5 then 1 else 0) + (if G.degree d₃.fst = 5 then 1 else 0) := by
    rw [hdarts]
    exact card_four_distinct_filter (fun d : G.Dart ↦ G.degree d.fst = 5)
      (fun x ↦ n01 (congrArg (fun d : G.Dart ↦ d.fst) x))
      (fun x ↦ n02 (congrArg (fun d : G.Dart ↦ d.fst) x))
      (fun x ↦ n03 (congrArg (fun d : G.Dart ↦ d.fst) x))
      (fun x ↦ n12 (congrArg (fun d : G.Dart ↦ d.fst) x))
      (fun x ↦ n13 (congrArg (fun d : G.Dart ↦ d.fst) x))
      (fun x ↦ n23 (congrArg (fun d : G.Dart ↦ d.fst) x))
  have g0 := h.three_le_degree d₀.fst; have l0 := hlt6 d₀ hd0
  have g1 := h.three_le_degree d₁.fst; have l1 := hlt6 d₁ hd1
  have g2 := h.three_le_degree d₂.fst; have l2 := hlt6 d₂ hd2
  have g3 := h.three_le_degree d₃.fst; have l3 := hlt6 d₃ hd3
  have hc0 : G.degree d₀.fst = 3 ∨ G.degree d₀.fst = 4 ∨ G.degree d₀.fst = 5 := by omega
  have hc1 : G.degree d₁.fst = 3 ∨ G.degree d₁.fst = 4 ∨ G.degree d₁.fst = 5 := by omega
  have hc2 : G.degree d₂.fst = 3 ∨ G.degree d₂.fst = 4 ∨ G.degree d₂.fst = 5 := by omega
  have hc3 : G.degree d₃.fst = 3 ∨ G.degree d₃.fst = 4 ∨ G.degree d₃.fst = 5 := by omega
  dsimp only [d₁, d₂, d₃] at h5eq hc1 hc2 hc3
  rcases hc0 with k0 | k0 | k0 <;> rcases hc1 with k1 | k1 | k1 <;>
    rcases hc2 with k2 | k2 | k2 <;> rcases hc3 with k3 | k3 | k3
  all_goals simp only [k0, k1, k2, k3, eq_self, ↓reduceIte, Nat.reduceEqDiff] at h3eq h5eq
  all_goals first
    | omega
    | exact (h.no_4343_cycle n02 n13 (h01 ▸ d₀.adj) (h12 ▸ d₁.adj) (h23 ▸ d₂.adj) (h30 ▸ d₃.adj)
        k0 k1 k2 k3).elim
    | exact (h.no_4343_cycle n13 n02.symm (h12 ▸ d₁.adj) (h23 ▸ d₂.adj) (h30 ▸ d₃.adj)
        (h01 ▸ d₀.adj) k1 k2 k3 k0).elim
    | exact Or.inl (Or.inl ⟨hf, d₀, hd0, Or.inl ⟨k0, k1, k2, k3⟩⟩)
    | exact Or.inl (Or.inl ⟨hf, d₁, hd1, Or.inl ⟨k1, k2, k3, hstep1.symm ▸ k0⟩⟩)
    | exact Or.inl (Or.inl ⟨hf, d₂, hd2, Or.inl ⟨k2, k3, hstep1.symm ▸ k0, hstep2.symm ▸ k1⟩⟩)
    | exact Or.inl (Or.inl ⟨hf, d₃, hd3, Or.inl
        ⟨k3, hstep1.symm ▸ k0, hstep2.symm ▸ k1, hstep3.symm ▸ k2⟩⟩)
    | exact Or.inl (Or.inr (Or.inl ⟨hf, d₀, hd0, Or.inl ⟨k0, k1, k2, k3⟩⟩))
    | exact Or.inl (Or.inr (Or.inl ⟨hf, d₀, hd0, Or.inr ⟨k0, k3, k2, k1⟩⟩))
    | exact Or.inl (Or.inr (Or.inl ⟨hf, d₁, hd1, Or.inl ⟨k1, k2, k3, hstep1.symm ▸ k0⟩⟩))
    | exact Or.inl (Or.inr (Or.inl ⟨hf, d₁, hd1, Or.inr ⟨k1, hstep1.symm ▸ k0, k3, k2⟩⟩))
    | exact Or.inl (Or.inr (Or.inl ⟨hf, d₂, hd2, Or.inl
        ⟨k2, k3, hstep1.symm ▸ k0, hstep2.symm ▸ k1⟩⟩))
    | exact Or.inl (Or.inr (Or.inl ⟨hf, d₂, hd2, Or.inr
        ⟨k2, hstep2.symm ▸ k1, hstep1.symm ▸ k0, k3⟩⟩))
    | exact Or.inl (Or.inr (Or.inl ⟨hf, d₃, hd3, Or.inl
        ⟨k3, hstep1.symm ▸ k0, hstep2.symm ▸ k1, hstep3.symm ▸ k2⟩⟩))
    | exact Or.inl (Or.inr (Or.inl ⟨hf, d₃, hd3, Or.inr
        ⟨k3, hstep3.symm ▸ k2, hstep2.symm ▸ k1, hstep1.symm ▸ k0⟩⟩))
    | exact Or.inl (Or.inr (Or.inr ⟨hf, d₀, hd0, Or.inl ⟨k0, k1, k2, k3⟩⟩))
    | exact Or.inl (Or.inr (Or.inr ⟨hf, d₁, hd1, Or.inl ⟨k1, k2, k3, hstep1.symm ▸ k0⟩⟩))
    | exact Or.inl (Or.inr (Or.inr ⟨hf, d₂, hd2, Or.inl
        ⟨k2, k3, hstep1.symm ▸ k0, hstep2.symm ▸ k1⟩⟩))
    | exact Or.inl (Or.inr (Or.inr ⟨hf, d₃, hd3, Or.inl
        ⟨k3, hstep1.symm ▸ k0, hstep2.symm ▸ k1, hstep3.symm ▸ k2⟩⟩))

/-- A `4`-face with one `3`-vertex is either a `(4, 4, 4, 3)`-face or contains a `5^+`-vertex. -/
theorem IsMinimalCounterexample.fourFace_one_threeVertex_classify {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) {f : RotationFace G ρ} (hf : rotationFaceDegree G ρ f = 4)
    (h3 : faceThreeVertexCount G ρ f = 1) :
    IsFourFourFourThreeFace G ρ f ∨ ∃ d ∈ rotationFaceDarts G ρ f, 5 ≤ G.degree d.fst := by
  by_cases h5 : ∃ d ∈ rotationFaceDarts G ρ f, 5 ≤ G.degree d.fst
  · exact Or.inr h5
  push Not at h5
  left
  obtain ⟨d₀, rfl⟩ := rotationFaceOf_surjective G ρ f
  have hmin2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by have := h.three_le_degree u; omega
  obtain ⟨hclose, _, _, _, _, _, _, _, _, _, _, hdarts⟩ := fourFace_spec hρ hmin2 hf
  let d₁ := rotationFacePerm G ρ d₀; let d₂ := rotationFacePerm G ρ d₁
  let d₃ := rotationFacePerm G ρ d₂
  have hstep1 : rotationFacePerm G ρ d₃ = d₀ := hclose
  have hstep2 : rotationFacePerm G ρ (rotationFacePerm G ρ d₃) = d₁ := by rw [hstep1]
  have hstep3 : rotationFacePerm G ρ (rotationFacePerm G ρ (rotationFacePerm G ρ d₃)) = d₂ := by
    rw [hstep1]
  have hd0 : d₀ ∈ rotationFaceDarts G ρ (rotationFaceOf G ρ d₀) := by
    rw [hdarts]; exact Finset.mem_insert_self _ _
  have hd1 : d₁ ∈ rotationFaceDarts G ρ (rotationFaceOf G ρ d₀) := by
    rw [hdarts]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hd2 : d₂ ∈ rotationFaceDarts G ρ (rotationFaceOf G ρ d₀) := by
    rw [hdarts]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hd3 : d₃ ∈ rotationFaceDarts G ρ (rotationFaceOf G ρ d₀) := by
    rw [hdarts]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_singleton_self _)))
  have h3eq := faceThreeVertexCount_fourFace_eq hρ hmin2 hf hd0
  rw [h3] at h3eq
  have hc0 : G.degree d₀.fst = 3 ∨ G.degree d₀.fst = 4 := by
    have := h.three_le_degree d₀.fst; have := h5 d₀ hd0; omega
  have hc1 : G.degree d₁.fst = 3 ∨ G.degree d₁.fst = 4 := by
    have := h.three_le_degree d₁.fst; have := h5 d₁ hd1; omega
  have hc2 : G.degree d₂.fst = 3 ∨ G.degree d₂.fst = 4 := by
    have := h.three_le_degree d₂.fst; have := h5 d₂ hd2; omega
  have hc3 : G.degree d₃.fst = 3 ∨ G.degree d₃.fst = 4 := by
    have := h.three_le_degree d₃.fst; have := h5 d₃ hd3; omega
  dsimp only [d₁, d₂, d₃] at hc1 hc2 hc3
  rcases hc0 with k0 | k0 <;> rcases hc1 with k1 | k1 <;>
    rcases hc2 with k2 | k2 <;> rcases hc3 with k3 | k3
  all_goals simp only [k0, k1, k2, k3, ↓reduceIte, Nat.reduceEqDiff] at h3eq
  all_goals first
    | omega
    | exact ⟨hf, d₀, hd0, Or.inl ⟨k0, k1, k2, k3⟩⟩
    | exact ⟨hf, d₁, hd1, Or.inl ⟨k1, k2, k3, hstep1.symm ▸ k0⟩⟩
    | exact ⟨hf, d₂, hd2, Or.inl ⟨k2, k3, hstep1.symm ▸ k0, hstep2.symm ▸ k1⟩⟩
    | exact ⟨hf, d₃, hd3, Or.inl ⟨k3, hstep1.symm ▸ k0, hstep2.symm ▸ k1, hstep3.symm ▸ k2⟩⟩

/-- A `4`-face with no `3`-vertex is either a `(4, 4, 4, 4)`-face or contains a `5^+`-vertex. -/
theorem IsMinimalCounterexample.fourFace_zero_threeVertices_classify {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) {f : RotationFace G ρ} (hf : rotationFaceDegree G ρ f = 4)
    (h3 : faceThreeVertexCount G ρ f = 0) :
    IsFourFourFourFourFace G ρ f ∨ ∃ d ∈ rotationFaceDarts G ρ f, 5 ≤ G.degree d.fst := by
  by_cases h5 : ∃ d ∈ rotationFaceDarts G ρ f, 5 ≤ G.degree d.fst
  · exact Or.inr h5
  push Not at h5
  left
  obtain ⟨d₀, rfl⟩ := rotationFaceOf_surjective G ρ f
  have hmin2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by have := h.three_le_degree u; omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hdarts⟩ := fourFace_spec hρ hmin2 hf
  have h4 : ∀ d ∈ rotationFaceDarts G ρ (rotationFaceOf G ρ d₀), G.degree d.fst = 4 := fun d hd ↦ by
    have hne3 : G.degree d.fst ≠ 3 := fun heq ↦ by
      have hmem : d ∈ (rotationFaceDarts G ρ (rotationFaceOf G ρ d₀)).filter
          fun x ↦ G.degree x.fst = 3 := Finset.mem_filter.mpr ⟨hd, heq⟩
      have hpos := Finset.card_pos.mpr ⟨d, hmem⟩
      rw [faceThreeVertexCount_def] at h3; omega
    have := h.three_le_degree d.fst; have := h5 d hd; omega
  refine ⟨hf, d₀, by simp [hdarts], Or.inl ⟨h4 _ (by simp [hdarts]), h4 _ (by simp [hdarts]),
    h4 _ (by simp [hdarts]), h4 _ (by simp [hdarts])⟩⟩

/-- Lemma 4.4: if two distinct `4`-faces intersect at a
`4`-vertex, then one of them contains at most one `3`-vertex. -/
theorem IsMinimalCounterexample.two_fourFaces_inter_fourVertex {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) {v : V} (hv : G.degree v = 4)
    {f₁ f₂ : RotationFace G ρ} (hne : f₁ ≠ f₂)
    (hf₁ : rotationFaceDegree G ρ f₁ = 4) (hf₂ : rotationFaceDegree G ρ f₂ = 4)
    (hv₁ : FaceIncident G ρ v f₁) (hv₂ : FaceIncident G ρ v f₂) :
    faceThreeVertexCount G ρ f₁ ≤ 1 ∨ faceThreeVertexCount G ρ f₂ ≤ 1 := by
  by_contra hboth
  push Not at hboth
  obtain ⟨h2₁, h2₂⟩ := hboth
  have hmin := h.three_le_degree
  have hmin2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by have := hmin u; omega
  obtain ⟨a₀, ha₀_mem, ha₀_fst⟩ := hv₁
  obtain ⟨b₀, hb₀_mem, hb₀_fst⟩ := hv₂
  obtain rfl : rotationFaceOf G ρ a₀ = f₁ := (mem_rotationFaceDarts_iff G ρ).mp ha₀_mem
  obtain rfl : rotationFaceOf G ρ b₀ = f₂ := (mem_rotationFaceDarts_iff G ρ).mp hb₀_mem
  obtain ⟨_, ha01, ha12, ha23, ha30, na01, na02, na03, na12, na13, na23, haD⟩ :=
    fourFace_spec hρ hmin2 hf₁
  obtain ⟨_, hb01, hb12, hb23, hb30, nb01, nb02, nb03, nb12, nb13, nb23, hbD⟩ :=
    fourFace_spec hρ hmin2 hf₂
  let a₁ := rotationFacePerm G ρ a₀; let a₂ := rotationFacePerm G ρ a₁
  let a₃ := rotationFacePerm G ρ a₂
  let b₁ := rotationFacePerm G ρ b₀; let b₂ := rotationFacePerm G ρ b₁
  let b₃ := rotationFacePerm G ρ b₂
  let x₁ := a₁.fst; let x₂ := a₂.fst; let x₃ := a₃.fst
  let y₁ := b₁.fst; let y₂ := b₂.fst; let y₃ := b₃.fst
  have hadj_vx1 : G.Adj v x₁ := by
    dsimp only [x₁, a₁]; rw [← ha₀_fst, ← ha01]; exact a₀.adj
  have hadj_x12 : G.Adj x₁ x₂ := by
    dsimp only [x₁, x₂, a₁, a₂]; rw [← ha12]; exact a₁.adj
  have hadj_x23 : G.Adj x₂ x₃ := by
    dsimp only [x₂, x₃, a₂, a₃]; rw [← ha23]; exact a₂.adj
  have hadj_vx3 : G.Adj v x₃ := by
    dsimp only [x₃, a₃, a₂, a₁]; rw [← ha₀_fst, ← ha30]; exact a₃.adj.symm
  have hadj_vy1 : G.Adj v y₁ := by
    dsimp only [y₁, b₁]; rw [← hb₀_fst, ← hb01]; exact b₀.adj
  have hadj_y12 : G.Adj y₁ y₂ := by
    dsimp only [y₁, y₂, b₁, b₂]; rw [← hb12]; exact b₁.adj
  have hadj_y23 : G.Adj y₂ y₃ := by
    dsimp only [y₂, y₃, b₂, b₃]; rw [← hb23]; exact b₂.adj
  have hadj_vy3 : G.Adj v y₃ := by
    dsimp only [y₃, b₃, b₂, b₁]; rw [← hb₀_fst, ← hb30]; exact b₃.adj.symm
  have hdisj : ∀ {d₁ d₂},
      d₁ ∈ rotationFaceDarts G ρ (rotationFaceOf G ρ a₀) →
      d₂ ∈ rotationFaceDarts G ρ (rotationFaceOf G ρ b₀) →
      s(d₁.fst, d₁.snd) ≠ s(d₂.fst, d₂.snd) := fun {d₁ d₂} ↦
    disjoint_faceEdges_of_fourFace hρ hmin h.cliqueFree h.hasNoNormAdjFourCycle hne hf₁ hf₂
  have hne_xy : x₁ ≠ y₁ ∧ x₁ ≠ y₃ ∧ x₃ ≠ y₁ ∧ x₃ ≠ y₃ := by
    have ha0 : a₀ ∈ rotationFaceDarts G ρ (rotationFaceOf G ρ a₀) := by simp [haD]
    have ha3 : a₃ ∈ rotationFaceDarts G ρ (rotationFaceOf G ρ a₀) := by simp [haD, a₁, a₂, a₃]
    have hb0 : b₀ ∈ rotationFaceDarts G ρ (rotationFaceOf G ρ b₀) := by simp [hbD]
    have hb3 : b₃ ∈ rotationFaceDarts G ρ (rotationFaceOf G ρ b₀) := by simp [hbD, b₁, b₂, b₃]
    refine ⟨fun heq ↦ hdisj (d₁ := a₀) (d₂ := b₀) ha0 hb0 ?_,
      fun heq ↦ hdisj (d₁ := a₀) (d₂ := b₃) ha0 hb3 ?_,
      fun heq ↦ hdisj (d₁ := a₃) (d₂ := b₀) ha3 hb0 ?_,
      fun heq ↦ hdisj (d₁ := a₃) (d₂ := b₃) ha3 hb3 ?_⟩
    · rw [ha₀_fst, hb₀_fst, ha01, hb01]; exact congrArg (s(v, ·)) heq
    · rw [ha₀_fst, ha01, hb30, hb₀_fst, Sym2.eq_swap (a := y₃)]; exact congrArg (s(v, ·)) heq
    · rw [ha30, ha₀_fst, hb₀_fst, hb01, Sym2.eq_swap (a := x₃)]; exact congrArg (s(v, ·)) heq
    · rw [ha30, ha₀_fst, hb30, hb₀_fst]; exact congrArg (s(·, v)) heq
  have hc1 := faceThreeVertexCount_fourFace_eq hρ hmin2 hf₁ ha₀_mem
  have hc2 := faceThreeVertexCount_fourFace_eq hρ hmin2 hf₂ hb₀_mem
  rw [ha₀_fst, hv] at hc1; rw [hb₀_fst, hv] at hc2
  rw [hc1] at h2₁; rw [hc2] at h2₂
  change 1 < (if 4 = 3 then 1 else 0) + (if G.degree x₁ = 3 then 1 else 0) +
    (if G.degree x₂ = 3 then 1 else 0) + (if G.degree x₃ = 3 then 1 else 0) at h2₁
  change 1 < (if 4 = 3 then 1 else 0) + (if G.degree y₁ = 3 then 1 else 0) +
    (if G.degree y₂ = 3 then 1 else 0) + (if G.degree y₃ = 3 then 1 else 0) at h2₂
  have hthree_ex : ∃ (x' y' : V), (x' = x₁ ∨ x' = x₃) ∧ (y' = y₁ ∨ y' = y₃) ∧
      G.degree x' = 3 ∧ G.degree x₂ = 3 ∧ G.degree y' = 3 ∧ G.degree y₂ = 3 := by
    by_cases kx1 : G.degree x₁ = 3 <;> by_cases kx3 : G.degree x₃ = 3 <;>
      by_cases ky1 : G.degree y₁ = 3 <;> by_cases ky3 : G.degree y₃ = 3
    all_goals try
      exact False.elim (not_adj_third_three_nbr h hv na13 hne_xy.1 hne_xy.2.2.1
        hadj_vx1 hadj_vx3 kx1 kx3 ky1 hadj_vy1)
    all_goals try
      exact False.elim (not_adj_third_three_nbr h hv na13 hne_xy.2.1 hne_xy.2.2.2
        hadj_vx1 hadj_vx3 kx1 kx3 ky3 hadj_vy3)
    all_goals try
      exact False.elim (not_adj_third_three_nbr h hv nb13 hne_xy.1.symm hne_xy.2.1.symm
        hadj_vy1 hadj_vy3 ky1 ky3 kx1 hadj_vx1)
    all_goals try
      exact False.elim (not_adj_third_three_nbr h hv nb13 hne_xy.2.2.1.symm
        hne_xy.2.2.2.symm hadj_vy1 hadj_vy3 ky1 ky3 kx3 hadj_vx3)
    all_goals simp only [kx1, kx3, ky1, ky3, ↓reduceIte, Nat.reduceEqDiff] at h2₁ h2₂
    all_goals first
      | (exfalso; split_ifs at h2₁ h2₂ <;> omega)
      | (refine ⟨x₁, y₁, Or.inl rfl, Or.inl rfl, kx1, ?_, ky1, ?_⟩ <;>
          (by_contra hne3; simp [hne3] at h2₁ h2₂))
      | (refine ⟨x₁, y₃, Or.inl rfl, Or.inr rfl, kx1, ?_, ky3, ?_⟩ <;>
          (by_contra hne3; simp [hne3] at h2₁ h2₂))
      | (refine ⟨x₃, y₁, Or.inr rfl, Or.inl rfl, kx3, ?_, ky1, ?_⟩ <;>
          (by_contra hne3; simp [hne3] at h2₁ h2₂))
      | (refine ⟨x₃, y₃, Or.inr rfl, Or.inr rfl, kx3, ?_, ky3, ?_⟩ <;>
          (by_contra hne3; simp [hne3] at h2₁ h2₂))
  obtain ⟨x', y', hx', hy', dx', dx2, dy', dy2⟩ := hthree_ex
  have hx13 : x₁ ≠ x₃ := na13
  have hy13 : y₁ ≠ y₃ := nb13
  have hxy2 : x₂ ≠ y₂ := fun heq ↦ by
    have hsub : ({x₁, x₃, y₁, y₃} : Finset V) ⊆ G.neighborFinset x₂ := by
      intro z hz
      rcases by simpa using hz with rfl | rfl | rfl | rfl
      · exact (G.mem_neighborFinset x₂ x₁).mpr hadj_x12.symm
      · exact (G.mem_neighborFinset x₂ x₃).mpr hadj_x23
      · exact (G.mem_neighborFinset x₂ y₁).mpr (heq ▸ hadj_y12.symm)
      · exact (G.mem_neighborFinset x₂ y₃).mpr (heq ▸ hadj_y23)
    have hcard : ({x₁, x₃, y₁, y₃} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hx13, hne_xy.1, hne_xy.2.1]),
        Finset.card_insert_of_notMem (by simp [hne_xy.2.2.1, hne_xy.2.2.2]),
        Finset.card_pair hy13]
    have hle := (Finset.card_le_card hsub).trans_eq (G.card_neighborFinset_eq_degree x₂)
    omega
  have hadj_x2x' : G.Adj x₂ x' := by rcases hx' with rfl | rfl; exacts [hadj_x12.symm, hadj_x23]
  have hadj_x'v : G.Adj x' v := by rcases hx' with rfl | rfl; exacts [hadj_vx1.symm, hadj_vx3.symm]
  have hadj_vy' : G.Adj v y' := by rcases hy' with rfl | rfl; exacts [hadj_vy1, hadj_vy3]
  have hadj_y'y2 : G.Adj y' y₂ := by rcases hy' with rfl | rfl; exacts [hadj_y12, hadj_y23.symm]
  have hx2_y' : x₂ ≠ y' := fun heq ↦
    not_adj_of_cliqueFree h.cliqueFree hadj_vx1 hadj_x12 (heq ▸ hadj_vy')
  have hy2_x' : y₂ ≠ x' := fun heq ↦
    not_adj_of_cliqueFree h.cliqueFree hadj_vy1 hadj_y12 (heq ▸ hadj_x'v.symm)
  have hx'y' : x' ≠ y' := by
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
    exacts [hne_xy.1, hne_xy.2.1, hne_xy.2.2.1, hne_xy.2.2.2]
  have hx2v : x₂ ≠ v := (ha₀_fst ▸ na02).symm
  have hvy2 : v ≠ y₂ := hb₀_fst ▸ nb02
  have hnd : [x₂, x', v, y', y₂].Nodup := by
    simp [hadj_x2x'.ne, hx2v, hx2_y', hxy2, hadj_x'v.ne, hx'y', hy2_x'.symm,
      hadj_vy'.ne, hvy2, hadj_y'y2.ne]
  exact h.no_33433_path hnd hadj_x2x' hadj_x'v hadj_vy' hadj_y'y2 dx2 dx' hv dy' dy2

/-- At most one light `4`-face is incident to any `4`-vertex in a minimal counterexample. -/
theorem IsMinimalCounterexample.eq_of_isLightFourFace_at_fourVertex {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) {v : V} (hv : G.degree v = 4)
    {f₁ f₂ : RotationFace G ρ} (hv₁ : FaceIncident G ρ v f₁) (hv₂ : FaceIncident G ρ v f₂)
    (hl₁ : IsLightFourFace G ρ f₁) (hl₂ : IsLightFourFace G ρ f₂) : f₁ = f₂ := by
  by_contra hne
  have hmin2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by have := h.three_le_degree u; omega
  obtain ⟨hf₁, hc₁⟩ := faceThreeVertexCount_eq_two_of_isLightFourFace hρ hmin2 hl₁
  obtain ⟨hf₂, hc₂⟩ := faceThreeVertexCount_eq_two_of_isLightFourFace hρ hmin2 hl₂
  rcases h.two_fourFaces_inter_fourVertex hρ hv hne hf₁ hf₂ hv₁ hv₂ with hle | hle <;> omega

/-- Cardinality form: a `4`-vertex is incident to at most one light `4`-face. -/
theorem IsMinimalCounterexample.card_lightFourFaces_at_fourVertex_le_one {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) {v : V} (hv : G.degree v = 4) :
    ((Finset.univ : Finset (RotationFace G ρ)).filter fun f ↦
      FaceIncident G ρ v f ∧ IsLightFourFace G ρ f).card ≤ 1 := by
  classical
  refine Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ ↦ ?_
  obtain ⟨hi₁, hl₁⟩ := (Finset.mem_filter.mp hf₁).2
  obtain ⟨hi₂, hl₂⟩ := (Finset.mem_filter.mp hf₂).2
  exact h.eq_of_isLightFourFace_at_fourVertex hρ hv hi₁ hi₂ hl₁ hl₂

/-- Any `4`-vertex incident to a non-light `4`-face containing two `3`-vertices is strong. -/
theorem IsMinimalCounterexample.isStrongFourVertex_of_nonlight_two_threeVertices
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : ℕ} (h : IsMinimalCounterexample G a b)
    {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ) {v : V} (hv : G.degree v = 4)
    {f : RotationFace G ρ} (hf : rotationFaceDegree G ρ f = 4)
    (h3 : faceThreeVertexCount G ρ f = 2) (hnl : ¬ IsLightFourFace G ρ f)
    (hinc : FaceIncident G ρ v f) : IsStrongFourVertex G ρ v := by
  have hmin2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by have := h.three_le_degree u; omega
  refine ⟨hv, fun f' hf' hl' ↦ ?_⟩
  have hne : f ≠ f' := fun heq ↦ hnl (heq ▸ hl')
  obtain ⟨hf'4, hc'⟩ := faceThreeVertexCount_eq_two_of_isLightFourFace hρ hmin2 hl'
  rcases h.two_fourFaces_inter_fourVertex hρ hv hne hf hf'4 hinc hf' with hle | hle <;> omega

private lemma card_out_darts_eq_degree {G : SimpleGraph V} [DecidableRel G.Adj] (v : V) :
    (Finset.univ.filter fun d : G.Dart ↦ d.fst = v).card = G.degree v := by
  rw [← G.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun d _ ↦ d.snd)
    (fun d hd ↦ (G.mem_neighborFinset v d.snd).mpr ((Finset.mem_filter.mp hd).2 ▸ d.adj))
    (fun d₁ hd₁ d₂ hd₂ heq ↦ Dart.ext _ _ (Prod.ext
      ((Finset.mem_filter.mp hd₁).2.trans (Finset.mem_filter.mp hd₂).2.symm) heq))
    (fun w hw ↦ ⟨⟨(v, w), (G.mem_neighborFinset v w).mp hw⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)

/-- Pairwise disjointness of the four `4`-vertex classes (strong, normal, weak, very weak) in a
minimal counterexample. -/
theorem IsMinimalCounterexample.fourVertex_taxonomy_disjoint {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) (v : V) :
    (IsStrongFourVertex G ρ v → ¬ IsNormalFourVertex G ρ v) ∧
    (IsStrongFourVertex G ρ v → ¬ IsWeakFourVertex G ρ v) ∧
    (IsStrongFourVertex G ρ v → ¬ IsVeryWeakFourVertex G ρ v) ∧
    (IsNormalFourVertex G ρ v → ¬ IsWeakFourVertex G ρ v) ∧
    (IsNormalFourVertex G ρ v → ¬ IsVeryWeakFourVertex G ρ v) ∧
    (IsWeakFourVertex G ρ v → ¬ IsVeryWeakFourVertex G ρ v) := by
  have hmin2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by have := h.three_le_degree u; omega
  have hnorm_two : ∀ (hv : G.degree v = 4),
      (Finset.univ.filter fun d : G.Dart ↦
        d.fst = v ∧ 5 ≤ rotationFaceDegree G ρ (rotationFaceOf G ρ d)).card = 3 →
      ∀ f₁ f₂, f₁ ≠ f₂ → FaceIncident G ρ v f₁ → FaceIncident G ρ v f₂ →
        rotationFaceDegree G ρ f₁ = 4 → rotationFaceDegree G ρ f₂ = 4 → False := by
    intro hv h3 f₁ f₂ hne ⟨d₁, hd₁, h1v⟩ ⟨d₂, hd₂, h2v⟩ hf₁ hf₂
    have hof₁ : rotationFaceOf G ρ d₁ = f₁ := (mem_rotationFaceDarts_iff G ρ).mp hd₁
    have hof₂ : rotationFaceOf G ρ d₂ = f₂ := (mem_rotationFaceDarts_iff G ρ).mp hd₂
    have hdne : d₁ ≠ d₂ := fun heq ↦ hne (hof₁.symm.trans ((congrArg _ heq).trans hof₂))
    let A := Finset.univ.filter fun d : G.Dart ↦
      d.fst = v ∧ 5 ≤ rotationFaceDegree G ρ (rotationFaceOf G ρ d)
    have hdisj : Disjoint A ({d₁, d₂} : Finset G.Dart) := by
      refine Finset.disjoint_right.mpr fun d hd hdA ↦ ?_
      have h5 := (Finset.mem_filter.mp hdA).2.2
      rcases by simpa using hd with rfl | rfl <;> simp [hof₁, hof₂, hf₁, hf₂] at h5
    have hsub : A ∪ ({d₁, d₂} : Finset G.Dart) ⊆ Finset.univ.filter fun d : G.Dart ↦ d.fst = v := by
      intro d hd
      rcases Finset.mem_union.mp hd with hA | hP
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hA).2.1⟩
      · rcases by simpa using hP with rfl | rfl <;>
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
    have hcard := Finset.card_le_card hsub
    have hA : A.card = 3 := h3
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hdne, card_out_darts_eq_degree,
      hv] at hcard
    omega
  refine ⟨fun hs hn ↦ ?_, fun hs hw ↦ ?_, fun hs hvw ↦ ?_, fun hn hw ↦ ?_, fun hn hvw ↦ ?_,
    fun hw hvw ↦ ?_⟩
  · obtain ⟨f₁, hf₁, hl₁⟩ := hn.2.1; exact hs.2 f₁ hf₁ hl₁
  · obtain ⟨f₁, _, _, hf₁, _, hl₁, _, _⟩ := hw.2; exact hs.2 f₁ hf₁ hl₁
  · obtain ⟨f₁, _, _, hf₁, _, hl₁, _, _⟩ := hvw.2; exact hs.2 f₁ hf₁ hl₁
  · obtain ⟨f₁, f₂, hne, hi₁, hi₂, hl₁, hf₂, _⟩ := hw.2
    exact hnorm_two hn.1 hn.2.2 f₁ f₂ hne hi₁ hi₂
      (faceThreeVertexCount_eq_two_of_isLightFourFace hρ hmin2 hl₁).1 hf₂
  · obtain ⟨f₁, f₂, hne, hi₁, hi₂, hl₁, hf₂, _⟩ := hvw.2
    exact hnorm_two hn.1 hn.2.2 f₁ f₂ hne hi₁ hi₂
      (faceThreeVertexCount_eq_two_of_isLightFourFace hρ hmin2 hl₁).1 hf₂
  · obtain ⟨hv, f₁, f₂, hne, hi₁, hi₂, hl₁, hf₂, hc₂⟩ := hw
    obtain ⟨_, g₁, g₂, hneg, hig₁, hig₂, hlg₁, hfg₂, hcg₂⟩ := hvw
    have hf₁_eq : f₁ = g₁ := h.eq_of_isLightFourFace_at_fourVertex hρ hv hi₁ hig₁ hl₁ hlg₁
    subst hf₁_eq
    have hne_g2_f2 : g₂ ≠ f₂ := fun heq ↦ by rw [heq, hc₂] at hcg₂; omega
    have hsub : ({f₁, f₂, g₂} : Finset (RotationFace G ρ)) ⊆
        (Finset.univ : Finset (RotationFace G ρ)).filter fun f ↦
          FaceIncident G ρ v f ∧ rotationFaceDegree G ρ f = 4 := by
      intro f hf
      rcases by simpa using hf with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁,
          (faceThreeVertexCount_eq_two_of_isLightFourFace hρ hmin2 hl₁).1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₂, hf₂⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hig₂, hfg₂⟩
    have h3 : ({f₁, f₂, g₂} : Finset (RotationFace G ρ)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne, hneg]), Finset.card_pair hne_g2_f2.symm]
    have hle := (Finset.card_le_card hsub).trans (h.card_fourFaces_at_fourVertex_le_two hρ hv)
    omega

/-- Exhaustiveness of the four `4`-vertex classes in a minimal counterexample. -/
theorem IsMinimalCounterexample.fourVertex_taxonomy_exhaustive {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) {v : V} (hv : G.degree v = 4) :
    IsStrongFourVertex G ρ v ∨ IsNormalFourVertex G ρ v ∨
      IsWeakFourVertex G ρ v ∨ IsVeryWeakFourVertex G ρ v := by
  classical
  have hmin := h.three_le_degree
  have hmin2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by have := hmin u; omega
  by_cases hl : ∃ f₁ : RotationFace G ρ, FaceIncident G ρ v f₁ ∧ IsLightFourFace G ρ f₁
  · obtain ⟨f₁, hi₁, hlf₁⟩ := hl
    obtain ⟨hf₁4, hc₁⟩ := faceThreeVertexCount_eq_two_of_isLightFourFace hρ hmin2 hlf₁
    by_cases hex2 : ∃ f₂ : RotationFace G ρ, f₁ ≠ f₂ ∧ FaceIncident G ρ v f₂ ∧
        rotationFaceDegree G ρ f₂ = 4
    · obtain ⟨f₂, hne, hi₂, hf₂4⟩ := hex2
      rcases h.two_fourFaces_inter_fourVertex hρ hv hne hf₁4 hf₂4 hi₁ hi₂ with hle₁ | hle₂
      · omega
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle₂ with hc0 | hc1
        · exact Or.inr (Or.inr (Or.inl ⟨hv, f₁, f₂, hne, hi₁, hi₂, hlf₁, hf₂4, hc0⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hv, f₁, f₂, hne, hi₁, hi₂, hlf₁, hf₂4, hc1⟩))
    · push Not at hex2
      refine Or.inr (Or.inl ⟨hv, ⟨f₁, hi₁, hlf₁⟩, ?_⟩)
      obtain ⟨d₁, hd₁_mem, hd₁_fst⟩ := hi₁
      let outD := Finset.univ.filter fun d : G.Dart ↦ d.fst = v
      have hout : outD.card = 4 := by rw [card_out_darts_eq_degree, hv]
      have hpart : (Finset.univ.filter fun d : G.Dart ↦
          d.fst = v ∧ 5 ≤ rotationFaceDegree G ρ (rotationFaceOf G ρ d)) = outD.erase d₁ := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, outD]
        constructor
        · rintro ⟨hdv, h5⟩
          refine ⟨fun heq ↦ ?_, hdv⟩
          have hof : rotationFaceOf G ρ d₁ = f₁ := (mem_rotationFaceDarts_iff G ρ).mp hd₁_mem
          rw [heq, hof, hf₁4] at h5; omega
        · rintro ⟨hne_d, hdv⟩
          refine ⟨hdv, ?_⟩
          have hge4 := four_le_rotationFaceDegree_of_cliqueFree hρ hmin2 h.cliqueFree
            (rotationFaceOf G ρ d)
          have hne4 : rotationFaceDegree G ρ (rotationFaceOf G ρ d) ≠ 4 := fun h4 ↦ by
            have heq_f : f₁ = rotationFaceOf G ρ d := by
              by_contra hnef
              exact hex2 (rotationFaceOf G ρ d) hnef
                ⟨d, (mem_rotationFaceDarts_iff G ρ).mpr rfl, hdv⟩ h4
            exact hne_d (fourFace_dart_fst_inj hρ hmin2 hf₁4
              ((mem_rotationFaceDarts_iff G ρ).mpr heq_f.symm) hd₁_mem (hdv.trans hd₁_fst.symm))
          omega
      have hd₁_out : d₁ ∈ outD := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd₁_fst⟩
      rw [hpart, Finset.card_erase_of_mem hd₁_out, hout]
  · push Not at hl; exact Or.inl ⟨hv, hl⟩

end FaceTaxonomyAndLemma44

end Papers.arxiv_2201_12028
