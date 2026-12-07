module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Zhou, Xuding Zhu, "Multiple
   DP-coloring of planar graphs without 3-cycles and normally adjacent 4-cycles",
   arXiv:2201.12028v1, https://arxiv.org/abs/2201.12028, DOI:
   https://doi.org/10.1007/s00373-022-02575-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_12028.ReducibleConfigs

/-!
# Face-Intersection Lemmas and Reusable Face-Cycle Helpers (Lemmas 4.5–4.7)

Formalization of Lemmas 4.5, 4.6, and 4.7 of Zhou–Zhu, together with reusable
`HasNoNormAdjFourCycle` and
`4`- and `5`-face boundary extraction helpers, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2201_12028.normAdjFourCycle_disjoint_opp_contra`: `4`-cycle exclusion when two
  `4`-cycles share an edge and have disjoint opposite vertex pairs.
* `Papers.arxiv_2201_12028.face4443vs4433Graph`,
  `Papers.arxiv_2201_12028.isMultiDpColorable_face4443vs4433`: Figure `4443-face1.png` left
  configuration reduction via Corollary 3.5.
* `Papers.arxiv_2201_12028.IsMinimalCounterexample.no_4443_4433_inter`: Lemma 4.5.
* `Papers.arxiv_2201_12028.IsMinimalCounterexample.no_4443_4353_inter`: Lemma 4.6.
* `Papers.arxiv_2201_12028.IsMinimalCounterexample.two_veryWeakFourVertex_not_on_4443_face`:
  Lemma 4.7.

## Source correspondence

Corresponds to `2021-10-16.tex`:
* Lemma 4.5: lines 731–748 and `4443-face1.png`.
* Lemma 4.6: lines 752–764 and `4443-face2.png`.
* Lemma 4.7: lines 768–785 and `4443-face0.png`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_12028

open SimpleGraph Equiv

/-! ### Reusable Graph, Cycle, and Face Extraction Helpers -/

section FaceHelpers

lemma not_adj_of_cliqueFree_fi {V : Type*} {G : SimpleGraph V} (hcf : G.CliqueFree 3)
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

lemma not_symm_fi {V : Type*} {G : SimpleGraph V} {u v : V} (h : ¬ G.Adj u v) : ¬ G.Adj v u :=
  fun x ↦ h x.symm

lemma iso_degree_eq_fi {V W : Type*} [Fintype V] [Fintype W] {H : SimpleGraph W}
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

/-- Construct a graph isomorphism between `H : SimpleGraph (Fin k)` and the subgraph of `G` induced
by the range of an injective adjacency-preserving map `f : Fin k → V`. -/
@[expose] noncomputable def buildFinIsoFi {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {H : SimpleGraph (Fin k)} (f : Fin k → V) (hinj : Function.Injective f)
    (hadj : ∀ i j, G.Adj (f i) (f j) ↔ H.Adj i j) : H ≃g G.induce (Set.range f) where
  toEquiv := Equiv.ofBijective (fun i ↦ ⟨f i, i, rfl⟩)
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun ⟨_, i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩⟩
  map_rel_iff' {i j} := hadj i j

lemma buildFinIsoFi_val {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {H : SimpleGraph (Fin k)} (f : Fin k → V) (hinj : Function.Injective f)
    (hadj : ∀ i j, G.Adj (f i) (f j) ↔ H.Adj i j) (i : Fin k) :
    (buildFinIsoFi f hinj hadj i).1 = f i := rfl

lemma reducedListSize_buildFinIsoFi {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {H : SimpleGraph (Fin k)} [DecidableRel H.Adj]
    {a b : ℕ} (f : Fin k → V) (hinj : Function.Injective f)
    (hadj : ∀ i j, G.Adj (f i) (f j) ↔ H.Adj i j) (i : Fin k) :
    reducedListSize G a b (Set.range f) (buildFinIsoFi f hinj hadj i) =
      a - b * (G.degree (f i) - H.degree i) := by
  classical
  rw [reducedListSize_def]
  convert congrArg (fun d ↦ a - b * (G.degree (f i) - d))
    (iso_degree_eq_fi (buildFinIsoFi f hinj hadj) i)
  exact (buildFinIsoFi_val f hinj hadj i).symm

lemma fin_inj_of_nodup_fi {V : Type*} {k : ℕ} {l : List V} (hnd : l.Nodup)
    (hlen : l.length = k) : Function.Injective (fun i : Fin k ↦ l[i.1]'(hlen ▸ i.2)) := by
  intro i j hij
  have heq : (⟨i.1, hlen ▸ i.2⟩ : Fin l.length) = ⟨j.1, hlen ▸ j.2⟩ :=
    (List.nodup_iff_injective_getElem.mp hnd) hij
  exact Fin.ext (Fin.mk.inj heq)

lemma not_adj_third_three_nbr_fi {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : ℕ} (h : IsMinimalCounterexample G a b) {v w₁ w₂ w₃ : V}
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

/-- If two `4`-cycles `(a, b, x, y)` and `(a, b, c, d)` share edge `s(a, b)` and have disjoint
opposite vertex pairs `{x, y} ∩ {c, d} = ∅`, then `G.HasNoNormAdjFourCycle` yields a
contradiction. -/
theorem normAdjFourCycle_disjoint_opp_contra {V : Type*} {G : SimpleGraph V}
    (h4 : G.HasNoNormAdjFourCycle) {a b x y c d : V}
    (hab : a ≠ b) (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y) (hxy : x ≠ y)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hxc : x ≠ c) (hxd : x ≠ d) (hyc : y ≠ c) (hyd : y ≠ d)
    (e_ab : G.Adj a b) (e_bx : G.Adj b x) (e_xy : G.Adj x y) (e_ya : G.Adj y a)
    (e_bc : G.Adj b c) (e_cd : G.Adj c d) (e_da : G.Adj d a) : False := by
  have hncard := h4 a b x y a b c d hab hax hay hbx hby hxy e_ab e_bx e_xy e_ya
    hab hac had hbc hbd hcd e_ab e_bc e_cd e_da
  have hinter : ({s(a, b), s(b, x), s(x, y), s(y, a)} : Set (Sym2 V)) ∩
      {s(a, b), s(b, c), s(c, d), s(d, a)} = {s(a, b)} := by
    ext e
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨he1, he2⟩
      rcases he1 with rfl | rfl | rfl | rfl
      · rfl
      · exfalso
        rcases he2 with h | h | h | h <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          first
            | exact hab.symm h1 | exact hax h2.symm | exact hbx h2.symm | exact hxc h2
            | exact hxd h2
      · exfalso
        rcases he2 with h | h | h | h <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          first
            | exact hax h1.symm | exact hay h2.symm | exact hbx h1.symm | exact hby h2.symm
            | exact hxc h1 | exact hxd h1
      · exfalso
        rcases he2 with h | h | h | h <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          first
            | exact hay h1.symm | exact hby h1.symm | exact hab h2 | exact hyc h1
            | exact hyd h1
    · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
  rw [hinter, Set.ncard_singleton] at hncard
  exact hncard rfl

lemma card_four_distinct_filter_fi {α : Type*} [DecidableEq α] (P : α → Prop)
    [DecidablePred P] {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (({a, b, c, d} : Finset α).filter P).card =
      (if P a then 1 else 0) + (if P b then 1 else 0) +
        (if P c then 1 else 0) + (if P d then 1 else 0) := by
  rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
  split_ifs <;> simp [hab, hac, had, hbc, hbd, hcd, Finset.card_insert_of_notMem]

lemma faceThreeVertexCount_fourFace_eq_fi {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (hmin2 : ∀ v : V, 2 ≤ G.degree v) {f : RotationFace G ρ}
    (hf : rotationFaceDegree G ρ f = 4) {d₀ : G.Dart} (hd₀ : d₀ ∈ rotationFaceDarts G ρ f) :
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
  exact card_four_distinct_filter_fi (fun d : G.Dart ↦ G.degree d.fst = 3)
    (fun h ↦ n01 (congrArg (fun d : G.Dart ↦ d.fst) h))
    (fun h ↦ n02 (congrArg (fun d : G.Dart ↦ d.fst) h))
    (fun h ↦ n03 (congrArg (fun d : G.Dart ↦ d.fst) h))
    (fun h ↦ n12 (congrArg (fun d : G.Dart ↦ d.fst) h))
    (fun h ↦ n13 (congrArg (fun d : G.Dart ↦ d.fst) h))
    (fun h ↦ n23 (congrArg (fun d : G.Dart ↦ d.fst) h))

private lemma nodup_four_rev {α : Type*} {v x₁ x₂ x₃ : α} (h : [v, x₁, x₂, x₃].Nodup) :
    [v, x₃, x₂, x₁].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at h ⊢
  exact ⟨⟨h.1.2.2, h.1.2.1, h.1.1⟩, ⟨Ne.symm h.2.2, Ne.symm h.2.1.2⟩, Ne.symm h.2.1.1⟩

lemma fiveFace_dart_fst_inj {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (hmin2 : ∀ v : V, 2 ≤ G.degree v) {f : RotationFace G ρ}
    (hf : rotationFaceDegree G ρ f = 5) {d₁ d₂ : G.Dart}
    (h1 : d₁ ∈ rotationFaceDarts G ρ f) (h2 : d₂ ∈ rotationFaceDarts G ρ f)
    (heq : d₁.fst = d₂.fst) : d₁ = d₂ := by
  obtain rfl : rotationFaceOf G ρ d₁ = f := (mem_rotationFaceDarts_iff G ρ).mp h1
  obtain ⟨_, _, _, _, _, _, hnd, hdarts⟩ := fiveFace_spec hρ hmin2 hf
  rw [hdarts] at h2
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnd
  rcases by simpa using h2 with rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact absurd heq hnd.1.1
  · exact absurd heq hnd.1.2.1
  · exact absurd heq hnd.1.2.2.1
  · exact absurd heq hnd.1.2.2.2

/-- Extract a `4`-cycle `[v, x₁, x₂, x₃]` around a `4`-face `f` incident to `v`, together with
both `f`'s edge set and dart vertex degrees. -/
lemma fourFace_cycle_at {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (hmin2 : ∀ u : V, 2 ≤ G.degree u) {v : V} {f : RotationFace G ρ}
    (hf : rotationFaceDegree G ρ f = 4) (hinc : FaceIncident G ρ v f) :
    ∃ (d₀ : G.Dart) (x₁ x₂ x₃ : V),
      d₀ ∈ rotationFaceDarts G ρ f ∧ d₀.fst = v ∧
      [v, x₁, x₂, x₃].Nodup ∧
      G.Adj v x₁ ∧ G.Adj x₁ x₂ ∧ G.Adj x₂ x₃ ∧ G.Adj x₃ v ∧
      x₁ = (rotationFacePerm G ρ d₀).fst ∧
      x₂ = (rotationFacePerm G ρ (rotationFacePerm G ρ d₀)).fst ∧
      x₃ = (rotationFacePerm G ρ (rotationFacePerm G ρ (rotationFacePerm G ρ d₀))).fst ∧
      s(v, x₁) ∈ rotationFaceEdges G ρ f ∧ s(x₃, v) ∈ rotationFaceEdges G ρ f ∧
      (∀ w, G.Adj v w → s(v, w) ∈ rotationFaceEdges G ρ f → w = x₁ ∨ w = x₃) := by
  obtain ⟨d₀, hd₀, rfl⟩ := faceIncident_iff.mp hinc
  obtain rfl : rotationFaceOf G ρ d₀ = f := (mem_rotationFaceDarts_iff G ρ).mp hd₀
  obtain ⟨hcl, h01, h12, h23, h30, n01, n02, n03, n12, n13, n23, hdarts⟩ :=
    fourFace_spec hρ hmin2 hf
  let d₁ := rotationFacePerm G ρ d₀
  let d₂ := rotationFacePerm G ρ d₁
  let d₃ := rotationFacePerm G ρ d₂
  refine ⟨d₀, d₁.fst, d₂.fst, d₃.fst, hd₀, rfl, ?_, h01 ▸ d₀.adj, h12 ▸ d₁.adj, h23 ▸ d₂.adj,
    h30 ▸ d₃.adj, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · dsimp only [d₁, d₂, d₃]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨n01, n02, n03⟩, ⟨n12, n13⟩, n23⟩
  · refine (mem_rotationFaceEdges_iff G ρ).mpr ⟨d₀, hd₀, by rw [← h01]⟩
  · refine (mem_rotationFaceEdges_iff G ρ).mpr
      ⟨d₃, by rw [hdarts]; simp [d₁, d₂, d₃], by rw [← h30, Sym2.eq_swap]⟩
  · intro w _ hed
    obtain ⟨d, hd, hsym⟩ := (mem_rotationFaceEdges_iff G ρ).mp hed
    rw [hdarts] at hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · rcases Sym2.eq_iff.mp hsym with ⟨_, h2⟩ | ⟨_, h2⟩
      · left; exact h2.symm.trans h01
      · exact absurd (h2.symm.trans h01) n01
    · rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd h1.symm n01
      · exact absurd (h2.symm.trans h12) n02
    · rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd h1.symm n02
      · exact absurd (h2.symm.trans h23) n03
    · rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd h1 n03.symm
      · right; exact h1.symm

/-- Unpack degree tuple on a `4`-face incident to `v` from `IsFourFaceDeg`. -/
lemma fourFace_deg_at {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (hmin2 : ∀ u : V, 2 ≤ G.degree u) {d₀ : G.Dart}
    (hf : rotationFaceDegree G ρ (rotationFaceOf G ρ d₀) = 4)
    {k₁ k₂ k₃ k₄ : ℕ} (hdeg : IsFourFaceDeg G ρ (rotationFaceOf G ρ d₀) k₁ k₂ k₃ k₄) :
    let v₀ := d₀.fst
    let v₁ := (rotationFacePerm G ρ d₀).fst
    let v₂ := (rotationFacePerm G ρ (rotationFacePerm G ρ d₀)).fst
    let v₃ := (rotationFacePerm G ρ (rotationFacePerm G ρ (rotationFacePerm G ρ d₀))).fst
    (G.degree v₀ = k₁ ∧ G.degree v₁ = k₂ ∧ G.degree v₂ = k₃ ∧ G.degree v₃ = k₄) ∨
    (G.degree v₀ = k₁ ∧ G.degree v₃ = k₂ ∧ G.degree v₂ = k₃ ∧ G.degree v₁ = k₄) ∨
    (G.degree v₁ = k₁ ∧ G.degree v₂ = k₂ ∧ G.degree v₃ = k₃ ∧ G.degree v₀ = k₄) ∨
    (G.degree v₁ = k₁ ∧ G.degree v₀ = k₂ ∧ G.degree v₃ = k₃ ∧ G.degree v₂ = k₄) ∨
    (G.degree v₂ = k₁ ∧ G.degree v₃ = k₂ ∧ G.degree v₀ = k₃ ∧ G.degree v₁ = k₄) ∨
    (G.degree v₂ = k₁ ∧ G.degree v₁ = k₂ ∧ G.degree v₀ = k₃ ∧ G.degree v₃ = k₄) ∨
    (G.degree v₃ = k₁ ∧ G.degree v₀ = k₂ ∧ G.degree v₁ = k₃ ∧ G.degree v₂ = k₄) ∨
    (G.degree v₃ = k₁ ∧ G.degree v₂ = k₂ ∧ G.degree v₁ = k₃ ∧ G.degree v₀ = k₄) := by
  obtain ⟨hclose, _, _, _, _, _, _, _, _, _, _, hdarts⟩ := fourFace_spec hρ hmin2 hf
  obtain ⟨_, a₀, ha₀, h⟩ := isFourFaceDeg_iff.mp hdeg
  rw [hdarts] at ha₀
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha₀
  rcases ha₀ with rfl | rfl | rfl | rfl
  · rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · dsimp only at h
    rcases h with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
    · exact Or.inr (Or.inr (Or.inl ⟨a, b, c, by rw [hclose] at d; exact d⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, by rw [hclose] at b; exact b, c, d⟩)))
  · dsimp only at h
    rcases h with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, by rw [hclose] at c; exact c,
        by rw [hclose] at d; exact d⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, by rw [hclose] at b; exact b,
        by rw [hclose] at c; exact c, d⟩)))))
  · dsimp only at h
    rcases h with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨a, by rw [hclose] at b; exact b, by rw [hclose] at c; exact c,
          by rw [hclose] at d; exact d⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨a, by rw [hclose] at b; exact b, by rw [hclose] at c; exact c,
          by rw [hclose] at d; exact d⟩))))))

private lemma fourFace_cycle_deg_at {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (hmin2 : ∀ u : V, 2 ≤ G.degree u) {v : V} {f : RotationFace G ρ}
    (hinc : FaceIncident G ρ v f) {k₁ k₂ k₃ k₄ : ℕ}
    (hdeg : IsFourFaceDeg G ρ f k₁ k₂ k₃ k₄) :
    ∃ (d₀ : G.Dart) (x₁ x₂ x₃ : V),
      d₀.fst = v ∧ [v, x₁, x₂, x₃].Nodup ∧
      G.Adj v x₁ ∧ G.Adj x₁ x₂ ∧ G.Adj x₂ x₃ ∧ G.Adj x₃ v ∧
      s(v, x₁) ∈ rotationFaceEdges G ρ f ∧ s(v, x₃) ∈ rotationFaceEdges G ρ f ∧
      ((G.degree v = k₁ ∧ G.degree x₁ = k₂ ∧ G.degree x₂ = k₃ ∧ G.degree x₃ = k₄) ∨
       (G.degree v = k₁ ∧ G.degree x₃ = k₂ ∧ G.degree x₂ = k₃ ∧ G.degree x₁ = k₄) ∨
       (G.degree x₁ = k₁ ∧ G.degree x₂ = k₂ ∧ G.degree x₃ = k₃ ∧ G.degree v = k₄) ∨
       (G.degree x₁ = k₁ ∧ G.degree v = k₂ ∧ G.degree x₃ = k₃ ∧ G.degree x₂ = k₄) ∨
       (G.degree x₂ = k₁ ∧ G.degree x₃ = k₂ ∧ G.degree v = k₃ ∧ G.degree x₁ = k₄) ∨
       (G.degree x₂ = k₁ ∧ G.degree x₁ = k₂ ∧ G.degree v = k₃ ∧ G.degree x₃ = k₄) ∨
       (G.degree x₃ = k₁ ∧ G.degree v = k₂ ∧ G.degree x₁ = k₃ ∧ G.degree x₂ = k₄) ∨
       (G.degree x₃ = k₁ ∧ G.degree x₂ = k₂ ∧ G.degree x₁ = k₃ ∧ G.degree v = k₄)) := by
  have hdeg' := isFourFaceDeg_iff.mp hdeg
  obtain ⟨d₀, x₁, x₂, x₃, hd₀, rfl, hnd, e01, e12, e23, e30, hx1, hx2, hx3, es01, es30, _⟩ :=
    fourFace_cycle_at hρ hmin2 hdeg'.1 hinc
  obtain rfl : rotationFaceOf G ρ d₀ = f := (mem_rotationFaceDarts_iff G ρ).mp hd₀
  have hd := fourFace_deg_at hρ hmin2 hdeg'.1 hdeg
  rw [← hx1, ← hx2, ← hx3] at hd
  exact ⟨d₀, x₁, x₂, x₃, rfl, hnd, e01, e12, e23, e30, es01,
    by rw [Sym2.eq_swap]; exact es30, hd⟩

/-- Orient a `(4, 4, 3, 3)`-face at a `4`-vertex `v` so the cyclic order `[v, y₁, y₂, y₃]` has
degrees `(4, 4, 3, 3)`. -/
lemma fourFace_at_fourFourThreeThree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (hmin2 : ∀ u : V, 2 ≤ G.degree u) {v : V} (hv : G.degree v = 4) {f : RotationFace G ρ}
    (hf : IsFourFourThreeThreeFace G ρ f) (hinc : FaceIncident G ρ v f) :
    ∃ y₁ y₂ y₃ : V,
      [v, y₁, y₂, y₃].Nodup ∧
      G.Adj v y₁ ∧ G.Adj y₁ y₂ ∧ G.Adj y₂ y₃ ∧ G.Adj y₃ v ∧
      G.degree y₁ = 4 ∧ G.degree y₂ = 3 ∧ G.degree y₃ = 3 ∧
      s(v, y₁) ∈ rotationFaceEdges G ρ f ∧ s(v, y₃) ∈ rotationFaceEdges G ρ f := by
  obtain ⟨_, x₁, x₂, x₃, rfl, hnd, e01, e12, e23, e30, es01, es30, hd⟩ :=
    fourFace_cycle_deg_at hρ hmin2 hinc (isFourFourThreeThreeFace_iff.mp hf)
  rcases hd with ⟨h0, h1, h2, h3⟩ | ⟨h0, h3, h2, h1⟩ | ⟨h1, h2, h3, h0⟩ | ⟨h1, h0, h3, h2⟩ |
      ⟨h2, h3, h0, h1⟩ | ⟨h2, h1, h0, h3⟩ | ⟨h3, h0, h1, h2⟩ | ⟨h3, h2, h1, h0⟩ <;>
    first
      | exact ⟨x₁, x₂, x₃, hnd, e01, e12, e23, e30, h1, h2, h3, es01, es30⟩
      | exact ⟨x₃, x₂, x₁, nodup_four_rev hnd, e30.symm, e23.symm, e12.symm, e01.symm,
          h3, h2, h1, es30, es01⟩
      | exact absurd hv (by omega)

/-- Orient a `(4, 5, 3, 3)`-face at a `4`-vertex `v` so the cyclic order `[v, y₁, y₂, y₃]` has
degrees `(4, 5, 3, 3)`. -/
lemma fourFace_at_fourFiveThreeThree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (hmin2 : ∀ u : V, 2 ≤ G.degree u) {v : V} (hv : G.degree v = 4) {f : RotationFace G ρ}
    (hf : IsFourFiveThreeThreeFace G ρ f) (hinc : FaceIncident G ρ v f) :
    ∃ y₁ y₂ y₃ : V,
      [v, y₁, y₂, y₃].Nodup ∧
      G.Adj v y₁ ∧ G.Adj y₁ y₂ ∧ G.Adj y₂ y₃ ∧ G.Adj y₃ v ∧
      G.degree y₁ = 5 ∧ G.degree y₂ = 3 ∧ G.degree y₃ = 3 ∧
      s(v, y₁) ∈ rotationFaceEdges G ρ f ∧ s(v, y₃) ∈ rotationFaceEdges G ρ f := by
  obtain ⟨_, x₁, x₂, x₃, rfl, hnd, e01, e12, e23, e30, es01, es30, hd⟩ :=
    fourFace_cycle_deg_at hρ hmin2 hinc (isFourFiveThreeThreeFace_iff.mp hf)
  rcases hd with ⟨h0, h1, h2, h3⟩ | ⟨h0, h3, h2, h1⟩ | ⟨h1, h2, h3, h0⟩ | ⟨h1, h0, h3, h2⟩ |
      ⟨h2, h3, h0, h1⟩ | ⟨h2, h1, h0, h3⟩ | ⟨h3, h0, h1, h2⟩ | ⟨h3, h2, h1, h0⟩ <;>
    first
      | exact ⟨x₁, x₂, x₃, hnd, e01, e12, e23, e30, h1, h2, h3, es01, es30⟩
      | exact ⟨x₃, x₂, x₁, nodup_four_rev hnd, e30.symm, e23.symm, e12.symm, e01.symm,
          h3, h2, h1, es30, es01⟩
      | exact absurd hv (by omega)

/-- Orient a `(4, 3, 5, 3)`-face at a `4`-vertex `v` so `[v, y₁, y₂, y₃]` has degrees
`(4, 3, 5, 3)`. -/
lemma fourFace_at_fourThreeFiveThree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (hmin2 : ∀ u : V, 2 ≤ G.degree u) {v : V} (hv : G.degree v = 4) {f : RotationFace G ρ}
    (hf : IsFourThreeFiveThreeFace G ρ f) (hinc : FaceIncident G ρ v f) :
    ∃ y₁ y₂ y₃ : V,
      [v, y₁, y₂, y₃].Nodup ∧
      G.Adj v y₁ ∧ G.Adj y₁ y₂ ∧ G.Adj y₂ y₃ ∧ G.Adj y₃ v ∧
      G.degree y₁ = 3 ∧ G.degree y₂ = 5 ∧ G.degree y₃ = 3 ∧
      s(v, y₁) ∈ rotationFaceEdges G ρ f ∧ s(v, y₃) ∈ rotationFaceEdges G ρ f := by
  obtain ⟨_, x₁, x₂, x₃, rfl, hnd, e01, e12, e23, e30, es01, es30, hd⟩ :=
    fourFace_cycle_deg_at hρ hmin2 hinc (isFourThreeFiveThreeFace_iff.mp hf)
  rcases hd with ⟨h0, h1, h2, h3⟩ | ⟨h0, h3, h2, h1⟩ | ⟨h1, h2, h3, h0⟩ | ⟨h1, h0, h3, h2⟩ |
      ⟨h2, h3, h0, h1⟩ | ⟨h2, h1, h0, h3⟩ | ⟨h3, h0, h1, h2⟩ | ⟨h3, h2, h1, h0⟩ <;>
    first
      | exact ⟨x₁, x₂, x₃, hnd, e01, e12, e23, e30, h1, h2, h3, es01, es30⟩
      | exact absurd hv (by omega)

/-- Orient a `(4, 4, 4, 3)`-face at a `4`-vertex `v` so either `(x₁, x₂, x₃)` has degrees
`(4, 4, 3)` or `(4, 3, 4)`. -/
lemma fourFace_at_fourFourFourThree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (hmin2 : ∀ u : V, 2 ≤ G.degree u) {v : V} (hv : G.degree v = 4) {f : RotationFace G ρ}
    (hf : IsFourFourFourThreeFace G ρ f) (hinc : FaceIncident G ρ v f) :
    ∃ x₁ x₂ x₃ : V,
      [v, x₁, x₂, x₃].Nodup ∧
      G.Adj v x₁ ∧ G.Adj x₁ x₂ ∧ G.Adj x₂ x₃ ∧ G.Adj x₃ v ∧
      s(v, x₁) ∈ rotationFaceEdges G ρ f ∧ s(v, x₃) ∈ rotationFaceEdges G ρ f ∧
      ((G.degree x₁ = 4 ∧ G.degree x₂ = 4 ∧ G.degree x₃ = 3) ∨
       (G.degree x₁ = 4 ∧ G.degree x₂ = 3 ∧ G.degree x₃ = 4)) := by
  obtain ⟨d₀, x₁, x₂, x₃, rfl, hnd, e01, e12, e23, e30, es01, es30, hd⟩ :=
    fourFace_cycle_deg_at hρ hmin2 hinc (isFourFourFourThreeFace_iff.mp hf)
  rcases hd with ⟨h0, h1, h2, h3⟩ | ⟨h0, h3, h2, h1⟩ | ⟨h1, h2, h3, h0⟩ | ⟨h1, h0, h3, h2⟩ |
      ⟨h2, h3, h0, h1⟩ | ⟨h2, h1, h0, h3⟩ | ⟨h3, h0, h1, h2⟩ | ⟨h3, h2, h1, h0⟩ <;>
    first
      | exact ⟨x₁, x₂, x₃, hnd, e01, e12, e23, e30, es01, es30, Or.inl ⟨h1, h2, h3⟩⟩
      | exact ⟨x₃, x₂, x₁, nodup_four_rev hnd, e30.symm, e23.symm, e12.symm, e01.symm, es30, es01,
          Or.inl ⟨h3, h2, h1⟩⟩
      | exact ⟨x₁, x₂, x₃, hnd, e01, e12, e23, e30, es01, es30, Or.inr ⟨h1, h2, h3⟩⟩
      | exact absurd hv (by omega)

end FaceHelpers

/-! ### Lemma 4.5: `(4, 4, 4, 3)`-Face vs `(4, 4, 3, 3)`-Face (`(4,4,3,3)-face`) -/

section Lemma45

/-- Seven-vertex left configuration of Figure `4443-face1.png` (`0..6 ↔ x₁, x₃, y₁, y₃, v, x₂,
y₂`), with edges `0–4, 0–5, 1–4, 1–5, 2–4, 2–6, 3–4, 3–6`. -/
def face4443vs4433Graph : SimpleGraph (Fin 7) where
  Adj u v :=
    s(u, v) = s(0, 4) ∨ s(u, v) = s(0, 5) ∨ s(u, v) = s(1, 4) ∨ s(u, v) = s(1, 5) ∨
      s(u, v) = s(2, 4) ∨ s(u, v) = s(2, 6) ∨ s(u, v) = s(3, 4) ∨ s(u, v) = s(3, 6)
  symm := ⟨fun _ _ h ↦ by rw [Sym2.eq_swap]; exact h⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

@[simp] theorem face4443vs4433Graph_adj (u v : Fin 7) :
    face4443vs4433Graph.Adj u v ↔
      s(u, v) = s(0, 4) ∨ s(u, v) = s(0, 5) ∨ s(u, v) = s(1, 4) ∨ s(u, v) = s(1, 5) ∨
        s(u, v) = s(2, 4) ∨ s(u, v) = s(2, 6) ∨ s(u, v) = s(3, 4) ∨ s(u, v) = s(3, 6) :=
  Iff.rfl

instance instDecidableRelFace4443vs4433GraphAdj : DecidableRel face4443vs4433Graph.Adj :=
  fun u v ↦ decidable_of_iff _ (face4443vs4433Graph_adj u v).symm

/-- Reducibility of `face4443vs4433Graph` under `7 * b ≤ 2 * a` by pre-coloring `6` avoiding `2`
and reducing `{0..5}` to Corollary 3.5 (`cor4c2Graph`). -/
theorem isMultiDpColorable_face4443vs4433 {a b : ℕ} (hab : 7 * b ≤ 2 * a) :
    face4443vs4433Graph.IsMultiDpColorable
      ![a - 2 * b, a - 2 * b, a - 2 * b, a - b, a, a - b, a - b] (fun _ ↦ b) := by
  classical
  let f : Fin 7 → ℕ := ![a - 2 * b, a - 2 * b, a - 2 * b, a - b, a, a - b, a - b]
  let f' : Fin 7 → ℕ := ![a - 2 * b, a - 2 * b, a - 2 * b, a - 2 * b, a, a - b, 0]
  let g' : Fin 7 → ℕ := ![b, b, b, b, b, b, 0]
  intro C ℋ hcov
  refine (isMultiDpColorable_of_choose_avoid_nbr (G := face4443vs4433Graph) (u := 6) (w := 2)
    (by decide) (s := b) (f := f) (g := fun _ ↦ b) (f' := f') (g' := g')
    le_rfl (by simp [f]; omega)
    (fun v ↦ by fin_cases v <;> simp [f, f', face4443vs4433Graph_adj]; omega)
    (fun v ↦ by fin_cases v <;> simp [g']) ?_) ℋ hcov
  intro C₁ ℋ₁ hcov₁
  refine (isMultiDpColorable_of_target_zero (u := 6) (f := f') (g := g') (by simp [g']) ?_)
    ℋ₁ hcov₁
  let e : cor4c2Graph ≃g face4443vs4433Graph.induce ({6}ᶜ : Set (Fin 7)) :=
    { toFun := fun i ↦ ⟨i.castSucc, by simp [Fin.ext_iff]; omega⟩
      invFun := fun u ↦ ⟨u.1.1, by
        have h6 : u.1.1 ≠ 6 := fun h ↦ u.2 (Fin.ext h)
        have := u.1.isLt; omega⟩
      left_inv := fun _ ↦ Fin.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
      map_rel_iff' {x y} := by
        change face4443vs4433Graph.Adj x.castSucc y.castSucc ↔ cor4c2Graph.Adj x y
        revert x y; decide }
  have hf_eq : (fun i : Fin 6 ↦ f' (e i).1) =
      ![a - 2 * b, a - 2 * b, a - 2 * b, a - 2 * b, a, a - b] := by
    funext i; fin_cases i <;> rfl
  have hg_eq : (fun i : Fin 6 ↦ g' (e i).1) = fun _ ↦ b := by
    funext i; fin_cases i <;> rfl
  intro C₂ ℋ₂ hcov₂
  refine ((SimpleGraph.Iso.isMultiDpColorable_iff e
    (f := fun u ↦ f' u.1) (g := fun u ↦ g' u.1)).mp ?_) ℋ₂ hcov₂
  change cor4c2Graph.IsMultiDpColorable (fun i ↦ f' (e i).1) (fun i ↦ g' (e i).1)
  rw [hf_eq, hg_eq]
  exact isMultiDpColorable_cor4c2 hab

private lemma card_fourFace_three_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (hmin2 : ∀ u : V, 2 ≤ G.degree u) {f : RotationFace G ρ}
    (hf : IsFourFourFourThreeFace G ρ f) : faceThreeVertexCount G ρ f = 1 := by
  obtain ⟨hf4, d₀, hd₀, hdeg⟩ := isFourFaceDeg_iff.mp (isFourFourFourThreeFace_iff.mp hf)
  rw [faceThreeVertexCount_fourFace_eq_fi hρ hmin2 hf4 hd₀]
  rcases hdeg with ⟨h0, h1, h2, h3⟩ | ⟨h0, h3, h2, h1⟩ <;> (rw [h0, h1, h2, h3]; decide)

/-- Lemma 4.5: a `(4, 4, 4, 3)`-face cannot intersect a
`(4, 4, 3, 3)`-face at a `4`-vertex in a minimal counterexample. -/
theorem IsMinimalCounterexample.no_4443_4433_inter {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : ℕ} (h : IsMinimalCounterexample G a b)
    {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ) {v : V} (hv : G.degree v = 4)
    {f₁ f₂ : RotationFace G ρ} (hf₁ : IsFourFourFourThreeFace G ρ f₁)
    (hf₂ : IsFourFourThreeThreeFace G ρ f₂)
    (hv₁ : FaceIncident G ρ v f₁) (hv₂ : FaceIncident G ρ v f₂) : False := by
  have hmin := h.three_le_degree
  have hmin2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by have := hmin u; omega
  have hf₁' := isFourFaceDeg_iff.mp (isFourFourFourThreeFace_iff.mp hf₁)
  have hf₂' := isFourFaceDeg_iff.mp (isFourFourThreeThreeFace_iff.mp hf₂)
  have hc₁ : faceThreeVertexCount G ρ f₁ = 1 := card_fourFace_three_eq_one hρ hmin2 hf₁
  have hc₂ : faceThreeVertexCount G ρ f₂ = 2 :=
    (faceThreeVertexCount_eq_two_of_isLightFourFace hρ hmin2
      (isLightFourFace_iff.mpr (Or.inl hf₂))).2
  have hne : f₁ ≠ f₂ := fun heq ↦ by rw [heq, hc₂] at hc₁; cases hc₁
  obtain ⟨x₁, x₂, x₃, hndx, ex01, ex12, ex23, ex30, esx01, esx30, hxdeg⟩ :=
    fourFace_at_fourFourFourThree hρ hmin2 hv hf₁ hv₁
  obtain ⟨y₁, y₂, y₃, hndy, ey01, ey12, ey23, ey30, dy1, dy2, dy3, esy01, esy30⟩ :=
    fourFace_at_fourFourThreeThree hρ hmin2 hv hf₂ hv₂
  have hdisj : ∀ {e}, e ∈ rotationFaceEdges G ρ f₁ → e ∈ rotationFaceEdges G ρ f₂ → False := by
    intro e he1 he2
    obtain ⟨d₁, hd₁, rfl⟩ := (mem_rotationFaceEdges_iff G ρ).mp he1
    obtain ⟨d₂', hd₂', hsym⟩ := (mem_rotationFaceEdges_iff G ρ).mp he2
    exact disjoint_faceEdges_of_fourFace hρ hmin h.cliqueFree h.hasNoNormAdjFourCycle hne
      hf₁'.1 hf₂'.1 hd₁ hd₂' hsym.symm
  have hx1_y1 : x₁ ≠ y₁ := fun heq ↦ hdisj esx01 (heq ▸ esy01)
  have hx1_y3 : x₁ ≠ y₃ := fun heq ↦ hdisj esx01 (heq ▸ esy30)
  have hx3_y1 : x₃ ≠ y₁ := fun heq ↦ hdisj esx30 (heq ▸ esy01)
  have hx3_y3 : x₃ ≠ y₃ := fun heq ↦ hdisj esx30 (heq ▸ esy30)
  have hndx_pts : v ≠ x₁ ∧ v ≠ x₂ ∧ v ≠ x₃ ∧ x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hndx
    tauto
  have hndy_pts : v ≠ y₁ ∧ v ≠ y₂ ∧ v ≠ y₃ ∧ y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃ := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hndy
    tauto
  have hx1_y2 : x₁ ≠ y₂ := fun heq ↦ by
    have : G.degree x₁ = 4 := by rcases hxdeg with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> exact h1
    subst heq; omega
  have hx3_y2 : x₃ ≠ y₂ := fun heq ↦
    not_adj_of_cliqueFree_fi h.cliqueFree ey01 ey12 (heq ▸ ex30.symm)
  rcases hxdeg with ⟨dx1, dx2, dx3⟩ | ⟨dx1, dx2, dx3⟩
  · have hnd5 : [x₃, y₁, y₃, v, y₂].Nodup := by
      simp [hx3_y1, hx3_y3, hndx_pts.2.2.1.symm, hx3_y2, hndy_pts.2.2.2.2.1, hndy_pts.1.symm,
        hndy_pts.2.2.2.1, hndy_pts.2.2.1.symm, hndy_pts.2.2.2.2.2.symm, hndy_pts.2.1]
    exact h.no_reducibleG5 hnd5 ex30 ey01.symm ey12 ey30 ey23.symm dx3 dy1 dy3 hv dy2
  · have hx2_y1 : x₂ ≠ y₁ := fun heq ↦
      not_adj_of_cliqueFree_fi h.cliqueFree ex01 (heq ▸ ex12) ey01
    have hx2_y2 : x₂ ≠ y₂ := fun heq ↦ by
      have hsub : ({x₁, x₃, y₁, y₃} : Finset V) ⊆ G.neighborFinset x₂ := by
        intro z hz
        rcases by simpa using hz with hz1 | hz3 | hy1 | hy3
        · rw [hz1]; exact (G.mem_neighborFinset x₂ x₁).mpr ex12.symm
        · rw [hz3]; exact (G.mem_neighborFinset x₂ x₃).mpr ex23
        · rw [hy1]; exact (G.mem_neighborFinset x₂ y₁).mpr (heq ▸ ey12.symm)
        · rw [hy3]; exact (G.mem_neighborFinset x₂ y₃).mpr (heq ▸ ey23)
      have hcard : ({x₁, x₃, y₁, y₃} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hndx_pts.2.2.2.2.1, hx1_y1, hx1_y3]),
          Finset.card_insert_of_notMem (by simp [hx3_y1, hx3_y3]),
          Finset.card_pair hndy_pts.2.2.2.2.1]
      have hle := (Finset.card_le_card hsub).trans_eq (G.card_neighborFinset_eq_degree x₂)
      omega
    have hx2_y3 : x₂ ≠ y₃ := fun heq ↦
      not_adj_of_cliqueFree_fi h.cliqueFree ex01 (heq ▸ ex12) ey30.symm
    let l : List V := [x₁, x₃, y₁, y₃, v, x₂, y₂]
    let f : Fin 7 → V := fun i ↦ l[i.1]
    have hnd7 : l.Nodup := by
      simp [l, hndx_pts.2.2.2.2.1, hx1_y1, hx1_y3, hndx_pts.1.symm, hndx_pts.2.2.2.1, hx1_y2,
        hx3_y1, hx3_y3, hndx_pts.2.2.1.symm, hndx_pts.2.2.2.2.2.symm, hx3_y2,
        hndy_pts.2.2.2.2.1, hndy_pts.1.symm, hx2_y1.symm, hndy_pts.2.2.2.1,
        hndy_pts.2.2.1.symm, hx2_y3.symm, hndy_pts.2.2.2.2.2.symm,
        hndx_pts.2.1, hndy_pts.2.1, hx2_y2]
    have hinj : Function.Injective f := fin_inj_of_nodup_fi hnd7 rfl
    have hn_x1_x3 := not_adj_of_cliqueFree_fi h.cliqueFree ex01.symm ex30.symm
    have hn_x1_y1 := not_adj_of_cliqueFree_fi h.cliqueFree ex01.symm ey01
    have hn_x1_y3 := not_adj_of_cliqueFree_fi h.cliqueFree ex01.symm ey30.symm
    have hn_x3_y1 := not_adj_of_cliqueFree_fi h.cliqueFree ex30 ey01
    have hn_x3_y3 := not_adj_of_cliqueFree_fi h.cliqueFree ex30 ey30.symm
    have hn_y1_y3 := not_adj_of_cliqueFree_fi h.cliqueFree ey01.symm ey30.symm
    have hn_v_x2 := not_adj_of_cliqueFree_fi h.cliqueFree ex01 ex12
    have hn_v_y2 := not_adj_of_cliqueFree_fi h.cliqueFree ey01 ey12
    have hn_x1_y2 : ¬ G.Adj x₁ y₂ := fun hadj ↦
      normAdjFourCycle_disjoint_opp_contra h.hasNoNormAdjFourCycle hndx_pts.1
        hndx_pts.2.1 hndx_pts.2.2.1 hndx_pts.2.2.2.1 hndx_pts.2.2.2.2.1
        hndx_pts.2.2.2.2.2 hndy_pts.2.1 hndy_pts.1 hx1_y2 hx1_y1 hndy_pts.2.2.2.1.symm
        hx2_y2 hx2_y1 hx3_y2 hx3_y1
        ex01 ex12 ex23 ex30 hadj ey12.symm ey01.symm
    have hn_x3_y2 : ¬ G.Adj x₃ y₂ := fun hadj ↦
      normAdjFourCycle_disjoint_opp_contra h.hasNoNormAdjFourCycle hndx_pts.2.2.1
        hndx_pts.2.1 hndx_pts.1 hndx_pts.2.2.2.2.2.symm hndx_pts.2.2.2.2.1.symm
        hndx_pts.2.2.2.1.symm hndy_pts.2.1 hndy_pts.1 hx3_y2 hx3_y1 hndy_pts.2.2.2.1.symm
        hx2_y2 hx2_y1 hx1_y2 hx1_y1
        ex30.symm ex23.symm ex12.symm ex01.symm hadj ey12.symm ey01.symm
    have hn_y1_x2 : ¬ G.Adj y₁ x₂ := fun hadj ↦
      normAdjFourCycle_disjoint_opp_contra h.hasNoNormAdjFourCycle hndy_pts.1
        hndy_pts.2.1 hndy_pts.2.2.1 hndy_pts.2.2.2.1 hndy_pts.2.2.2.2.1
        hndy_pts.2.2.2.2.2 hndx_pts.2.1 hndx_pts.1 hx2_y1.symm hx1_y1.symm
        hndx_pts.2.2.2.1.symm hx2_y2.symm hx1_y2.symm hx2_y3.symm hx1_y3.symm
        ey01 ey12 ey23 ey30 hadj ex12.symm ex01.symm
    have hn_y3_x2 : ¬ G.Adj y₃ x₂ := fun hadj ↦
      normAdjFourCycle_disjoint_opp_contra h.hasNoNormAdjFourCycle hndy_pts.2.2.1
        hndy_pts.2.1 hndy_pts.1 hndy_pts.2.2.2.2.2.symm hndy_pts.2.2.2.2.1.symm
        hndy_pts.2.2.2.1.symm hndx_pts.2.1 hndx_pts.1 hx2_y3.symm hx1_y3.symm
        hndx_pts.2.2.2.1.symm hx2_y2.symm hx1_y2.symm hx2_y1.symm hx1_y1.symm
        ey30.symm ey23.symm ey12.symm ey01.symm hadj ex12.symm ex01.symm
    have hn_x2_y2 : ¬ G.Adj x₂ y₂ := fun hadj ↦
      h.no_333_path hx2_y3 hadj ey23 dx2 dy2 dy3
    have hadj : ∀ i j, G.Adj (f i) (f j) ↔ face4443vs4433Graph.Adj i j := fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [f, l, face4443vs4433Graph_adj, ex01, ex01.symm, ex12, ex12.symm, ex23, ex23.symm,
          ex30, ex30.symm, ey01, ey01.symm, ey12, ey12.symm, ey23, ey23.symm, ey30, ey30.symm,
          hn_x1_x3, not_symm_fi hn_x1_x3, hn_x1_y1, not_symm_fi hn_x1_y1,
          hn_x1_y3, not_symm_fi hn_x1_y3, hn_x3_y1, not_symm_fi hn_x3_y1,
          hn_x3_y3, not_symm_fi hn_x3_y3, hn_y1_y3, not_symm_fi hn_y1_y3,
          hn_v_x2, not_symm_fi hn_v_x2, hn_v_y2, not_symm_fi hn_v_y2,
          hn_x1_y2, not_symm_fi hn_x1_y2, hn_x3_y2, not_symm_fi hn_x3_y2,
          hn_y1_x2, not_symm_fi hn_y1_x2, hn_y3_x2, not_symm_fi hn_y3_x2,
          hn_x2_y2, not_symm_fi hn_x2_y2]
    let e := buildFinIsoFi f hinj hadj
    have hf' : ∀ i : Fin 7, ![a - 2 * b, a - 2 * b, a - 2 * b, a - b, a, a - b, a - b] i ≤
        reducedListSize G a b (Set.range f) (e i) := fun i ↦ by
      rw [show e = buildFinIsoFi f hinj hadj from rfl, reducedListSize_buildFinIsoFi f hinj hadj i]
      have hdeg : ∀ j : Fin 7, face4443vs4433Graph.degree j = ![2, 2, 2, 2, 4, 2, 2] j := by
        decide
      rw [hdeg i]
      fin_cases i <;> simp [f, l, dx1, dx3, dy1, dy3, hv, dx2, dy2] <;> omega
    exact h.not_isReducible (S := Set.range f) ⟨v, 4, rfl⟩
      (isReducible_of_iso_colorable e hf' (isMultiDpColorable_face4443vs4433 h.seven_mul_le))

end Lemma45

/-! ### Lemma 4.6: `(4, 4, 4, 3)`-Face vs `(4, 3, 5, 3)`-Face (`(4,3,5,3)-face`) -/

section Lemma46

/-- Lemma 4.6: a `(4, 4, 4, 3)`-face cannot intersect a
`(4, 3, 5, 3)`-face at a `4`-vertex in a minimal counterexample. -/
theorem IsMinimalCounterexample.no_4443_4353_inter {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : ℕ} (h : IsMinimalCounterexample G a b)
    {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ) {v : V} (hv : G.degree v = 4)
    {f₁ f₂ : RotationFace G ρ} (hf₁ : IsFourFourFourThreeFace G ρ f₁)
    (hf₂ : IsFourThreeFiveThreeFace G ρ f₂)
    (hv₁ : FaceIncident G ρ v f₁) (hv₂ : FaceIncident G ρ v f₂) : False := by
  have hmin := h.three_le_degree
  have hmin2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by have := hmin u; omega
  have hf₁' := isFourFaceDeg_iff.mp (isFourFourFourThreeFace_iff.mp hf₁)
  have hf₂' := isFourFaceDeg_iff.mp (isFourThreeFiveThreeFace_iff.mp hf₂)
  have hc₁ : faceThreeVertexCount G ρ f₁ = 1 := card_fourFace_three_eq_one hρ hmin2 hf₁
  have hc₂ : faceThreeVertexCount G ρ f₂ = 2 :=
    (faceThreeVertexCount_eq_two_of_isLightFourFace hρ hmin2
      (isLightFourFace_iff.mpr (Or.inr (Or.inr hf₂)))).2
  have hne : f₁ ≠ f₂ := fun heq ↦ by rw [heq, hc₂] at hc₁; cases hc₁
  obtain ⟨x₁, x₂, x₃, hndx, ex01, ex12, ex23, ex30, esx01, esx30, hxdeg⟩ :=
    fourFace_at_fourFourFourThree hρ hmin2 hv hf₁ hv₁
  obtain ⟨y₁, y₂, y₃, hndy, ey01, ey12, ey23, ey30, dy1, dy2, dy3, esy01, esy30⟩ :=
    fourFace_at_fourThreeFiveThree hρ hmin2 hv hf₂ hv₂
  have hdisj : ∀ {e}, e ∈ rotationFaceEdges G ρ f₁ → e ∈ rotationFaceEdges G ρ f₂ → False := by
    intro e he1 he2
    obtain ⟨d₁, hd₁, rfl⟩ := (mem_rotationFaceEdges_iff G ρ).mp he1
    obtain ⟨d₂', hd₂', hsym⟩ := (mem_rotationFaceEdges_iff G ρ).mp he2
    exact disjoint_faceEdges_of_fourFace hρ hmin h.cliqueFree h.hasNoNormAdjFourCycle hne
      hf₁'.1 hf₂'.1 hd₁ hd₂' hsym.symm
  have hx1_y1 : x₁ ≠ y₁ := fun heq ↦ hdisj esx01 (heq ▸ esy01)
  have hx1_y3 : x₁ ≠ y₃ := fun heq ↦ hdisj esx01 (heq ▸ esy30)
  have hx3_y1 : x₃ ≠ y₁ := fun heq ↦ hdisj esx30 (heq ▸ esy01)
  have hx3_y3 : x₃ ≠ y₃ := fun heq ↦ hdisj esx30 (heq ▸ esy30)
  have hndx_pts : v ≠ x₁ ∧ v ≠ x₂ ∧ v ≠ x₃ ∧ x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hndx
    tauto
  have hndy_pts : v ≠ y₁ ∧ v ≠ y₂ ∧ v ≠ y₃ ∧ y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃ := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hndy
    tauto
  have hx1_4 : G.degree x₁ = 4 := by rcases hxdeg with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> exact h1
  have hx3_4 : G.degree x₃ = 4 := by
    rcases hxdeg with ⟨_, _, hx3_3⟩ | ⟨_, _, hx3_4'⟩
    · exact absurd ex30.symm (not_adj_third_three_nbr_fi h hv hndy_pts.2.2.2.2.1 hx3_y1.symm
        hx3_y3.symm ey01 ey30.symm dy1 dy3 hx3_3)
    · exact hx3_4'
  have dx2 : G.degree x₂ = 3 := by
    rcases hxdeg with ⟨_, _, hx3_3⟩ | ⟨_, dx2', _⟩
    · omega
    · exact dx2'
  have hx2_y1 : x₂ ≠ y₁ := fun heq ↦
    not_adj_of_cliqueFree_fi h.cliqueFree ex01 (heq ▸ ex12) ey01
  have hx2_y3 : x₂ ≠ y₃ := fun heq ↦
    not_adj_of_cliqueFree_fi h.cliqueFree ex01 (heq ▸ ex12) ey30.symm
  have hx1_y2 : x₁ ≠ y₂ := fun heq ↦ by subst heq; omega
  have hx3_y2 : x₃ ≠ y₂ := fun heq ↦ by subst heq; omega
  have hx2_y2 : x₂ ≠ y₂ := fun heq ↦ by subst heq; omega
  let l : List V := [x₁, x₃, y₁, y₃, v, x₂]
  let f : Fin 6 → V := fun i ↦ l[i.1]
  have hnd6 : l.Nodup := by
    simp [l, hndx_pts.2.2.2.2.1, hx1_y1, hx1_y3, hndx_pts.1.symm, hndx_pts.2.2.2.1,
      hx3_y1, hx3_y3, hndx_pts.2.2.1.symm, hndx_pts.2.2.2.2.2.symm,
      hndy_pts.2.2.2.2.1, hndy_pts.1.symm, hx2_y1.symm, hndy_pts.2.2.1.symm, hx2_y3.symm,
      hndx_pts.2.1]
  have hinj : Function.Injective f := fin_inj_of_nodup_fi hnd6 rfl
  have hn_x1_x3 := not_adj_of_cliqueFree_fi h.cliqueFree ex01.symm ex30.symm
  have hn_x1_y1 := not_adj_of_cliqueFree_fi h.cliqueFree ex01.symm ey01
  have hn_x1_y3 := not_adj_of_cliqueFree_fi h.cliqueFree ex01.symm ey30.symm
  have hn_x3_y1 := not_adj_of_cliqueFree_fi h.cliqueFree ex30 ey01
  have hn_x3_y3 := not_adj_of_cliqueFree_fi h.cliqueFree ex30 ey30.symm
  have hn_y1_y3 := not_adj_of_cliqueFree_fi h.cliqueFree ey01.symm ey30.symm
  have hn_v_x2 := not_adj_of_cliqueFree_fi h.cliqueFree ex01 ex12
  have hn_y1_x2 : ¬ G.Adj y₁ x₂ := fun hadj ↦
    normAdjFourCycle_disjoint_opp_contra h.hasNoNormAdjFourCycle hndy_pts.1
      hndy_pts.2.1 hndy_pts.2.2.1 hndy_pts.2.2.2.1 hndy_pts.2.2.2.2.1
      hndy_pts.2.2.2.2.2 hndx_pts.2.1 hndx_pts.1 hx2_y1.symm hx1_y1.symm
      hndx_pts.2.2.2.1.symm hx2_y2.symm hx1_y2.symm hx2_y3.symm hx1_y3.symm
      ey01 ey12 ey23 ey30 hadj ex12.symm ex01.symm
  have hn_y3_x2 : ¬ G.Adj y₃ x₂ := fun hadj ↦
    normAdjFourCycle_disjoint_opp_contra h.hasNoNormAdjFourCycle hndy_pts.2.2.1
      hndy_pts.2.1 hndy_pts.1 hndy_pts.2.2.2.2.2.symm hndy_pts.2.2.2.2.1.symm
      hndy_pts.2.2.2.1.symm hndx_pts.2.1 hndx_pts.1 hx2_y3.symm hx1_y3.symm
      hndx_pts.2.2.2.1.symm hx2_y2.symm hx1_y2.symm hx2_y1.symm hx1_y1.symm
      ey30.symm ey23.symm ey12.symm ey01.symm hadj ex12.symm ex01.symm
  have hadj : ∀ i j, G.Adj (f i) (f j) ↔ cor4c2Graph.Adj i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [f, l, cor4c2Graph_adj, ex01, ex01.symm, ex12, ex12.symm, ex23, ex23.symm,
        ex30, ex30.symm, ey01, ey01.symm, ey30, ey30.symm,
        hn_x1_x3, not_symm_fi hn_x1_x3, hn_x1_y1, not_symm_fi hn_x1_y1,
        hn_x1_y3, not_symm_fi hn_x1_y3, hn_x3_y1, not_symm_fi hn_x3_y1,
        hn_x3_y3, not_symm_fi hn_x3_y3, hn_y1_y3, not_symm_fi hn_y1_y3,
        hn_v_x2, not_symm_fi hn_v_x2, hn_y1_x2, not_symm_fi hn_y1_x2,
        hn_y3_x2, not_symm_fi hn_y3_x2]
  let e := buildFinIsoFi f hinj hadj
  have hf' : ∀ i : Fin 6, ![a - 2 * b, a - 2 * b, a - 2 * b, a - 2 * b, a, a - b] i ≤
      reducedListSize G a b (Set.range f) (e i) := fun i ↦ by
    rw [show e = buildFinIsoFi f hinj hadj from rfl, reducedListSize_buildFinIsoFi f hinj hadj i]
    have hdeg : ∀ j : Fin 6, cor4c2Graph.degree j = ![2, 2, 1, 1, 4, 2] j := by decide
    rw [hdeg i]
    fin_cases i <;> simp [f, l, hx1_4, hx3_4, dy1, dy3, hv, dx2] <;> omega
  exact h.not_isReducible (S := Set.range f) ⟨v, 4, rfl⟩
    (isReducible_of_iso_colorable e hf' (isMultiDpColorable_cor4c2 h.seven_mul_le))

end Lemma46

/-! ### Lemma 4.7: `(4⁺, 4⁺, 4⁺, 3)`-Face with Very Weak `4`-Vertices (`(4,4,4,3)-face`) -/

section Lemma47

/-- For a very weak `4`-vertex `v` on a `4`-face `f` with one `3`-vertex, the light `4`-face `l`
incident to `v` is distinct from `f`. -/
lemma IsVeryWeakFourVertex.lightFace_of_fourFace_one_three {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) (hmin2 : ∀ u : V, 2 ≤ G.degree u) {v : V}
    (hvw : IsVeryWeakFourVertex G ρ v) {f : RotationFace G ρ}
    (h3 : faceThreeVertexCount G ρ f = 1) :
    ∃ l : RotationFace G ρ, l ≠ f ∧ FaceIncident G ρ v l ∧ IsLightFourFace G ρ l := by
  obtain ⟨_, l, _, _, hl_inc, _, hl, _, _⟩ := isVeryWeakFourVertex_iff.mp hvw
  refine ⟨l, fun heq ↦ ?_, hl_inc, hl⟩
  have h2 := (faceThreeVertexCount_eq_two_of_isLightFourFace hρ hmin2 hl).2
  rw [heq, h3] at h2; cases h2

/-- A light `4`-face incident to a `4`-vertex `v` that already has a `3`-neighbor `w` outside
the light face yields a `4`-cycle `[v, u, p, q]` with `4 ≤ deg u` and `deg p = deg q = 3`. -/
lemma IsMinimalCounterexample.lightFourFace_non4353_of_ext_three_nbr {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : ℕ}
    (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    {v w : V} (hv : G.degree v = 4) (hw_adj : G.Adj v w) (hw_deg : G.degree w = 3)
    {l : RotationFace G ρ} (hl : IsLightFourFace G ρ l) (hl_inc : FaceIncident G ρ v l)
    (hw_out : s(v, w) ∉ rotationFaceEdges G ρ l) :
    ∃ u p q : V,
      [v, u, p, q].Nodup ∧
      G.Adj v u ∧ G.Adj u p ∧ G.Adj p q ∧ G.Adj q v ∧
      4 ≤ G.degree u ∧ G.degree p = 3 ∧ G.degree q = 3 ∧
      s(v, u) ∈ rotationFaceEdges G ρ l ∧ s(v, q) ∈ rotationFaceEdges G ρ l := by
  have hmin := h.three_le_degree
  have hmin2 : ∀ z : V, 2 ≤ G.degree z := fun z ↦ by have := hmin z; omega
  rcases isLightFourFace_iff.mp hl with hl4433 | hl4533 | hl4353
  · obtain ⟨y₁, y₂, y₃, hnd, e01, e12, e23, e30, dy1, dy2, dy3, es01, es30⟩ :=
      fourFace_at_fourFourThreeThree hρ hmin2 hv hl4433 hl_inc
    exact ⟨y₁, y₂, y₃, hnd, e01, e12, e23, e30, by omega, dy2, dy3, es01, es30⟩
  · obtain ⟨y₁, y₂, y₃, hnd, e01, e12, e23, e30, dy1, dy2, dy3, es01, es30⟩ :=
      fourFace_at_fourFiveThreeThree hρ hmin2 hv hl4533 hl_inc
    exact ⟨y₁, y₂, y₃, hnd, e01, e12, e23, e30, by omega, dy2, dy3, es01, es30⟩
  · exfalso
    obtain ⟨y₁, y₂, y₃, hnd, ey01, _, _, ey30, dy1, _, dy3, esy01, esy30⟩ :=
      fourFace_at_fourThreeFiveThree hρ hmin2 hv hl4353 hl_inc
    have hne1 : y₁ ≠ w := fun heq ↦ hw_out (heq ▸ esy01)
    have hne3 : y₃ ≠ w := fun heq ↦ hw_out (heq ▸ esy30)
    have h13 : y₁ ≠ y₃ := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true] at hnd
      tauto
    exact not_adj_third_three_nbr_fi h hv h13 hne1 hne3 ey01 ey30.symm dy1 dy3 hw_deg hw_adj

private lemma normAdjFourCycle_nodup6_contra {V : Type*} {G : SimpleGraph V}
    (h4 : G.HasNoNormAdjFourCycle) {a b x y c d : V} (hnd : [a, b, x, y, c, d].Nodup)
    (e_ab : G.Adj a b) (e_bx : G.Adj b x) (e_xy : G.Adj x y) (e_ya : G.Adj y a)
    (e_bc : G.Adj b c) (e_cd : G.Adj c d) (e_da : G.Adj d a) : False := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnd
  rcases hnd with ⟨⟨hab, hax, hay, hac, had⟩, ⟨hbx, hby, hbc, hbd⟩,
    ⟨hxy, hxc, hxd⟩, ⟨hyc, hyd⟩, hcd⟩
  exact normAdjFourCycle_disjoint_opp_contra h4 hab hax hay hbx hby hxy hac had hbc hbd hcd
    hxc hxd hyc hyd e_ab e_bx e_xy e_ya e_bc e_cd e_da

private lemma fourFace_edges_disjoint_ne {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : ℕ} (h : IsMinimalCounterexample G a b)
    {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ) {f₁ f₂ : RotationFace G ρ} (hne : f₁ ≠ f₂)
    (hf₁ : rotationFaceDegree G ρ f₁ = 4) (hf₂ : rotationFaceDegree G ρ f₂ = 4) {e : Sym2 V}
    (he1 : e ∈ rotationFaceEdges G ρ f₁) (he2 : e ∈ rotationFaceEdges G ρ f₂) : False := by
  obtain ⟨d₁, hd₁, rfl⟩ := (mem_rotationFaceEdges_iff G ρ).mp he1
  obtain ⟨d₂, hd₂, hsym⟩ := (mem_rotationFaceEdges_iff G ρ).mp he2
  exact disjoint_faceEdges_of_fourFace hρ h.three_le_degree h.cliqueFree h.hasNoNormAdjFourCycle
    hne hf₁ hf₂ hd₁ hd₂ hsym.symm

private lemma lemma47_adj_sub_left {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) {f l₁ l₂ : RotationFace G ρ}
    (hf : rotationFaceDegree G ρ f = 4) (hl1_ne : l₁ ≠ f) (hl2_ne : l₂ ≠ f)
    (hl1_deg : rotationFaceDegree G ρ l₁ = 4) (hl2_deg : rotationFaceDegree G ρ l₂ = 4)
    {v₁ v₂ x v₄ u₁ v₅ v₆ u₂ v₇ v₈ : V}
    (hndf : [v₁, v₂, x, v₄].Nodup) (hnd1 : [v₁, u₁, v₅, v₆].Nodup)
    (hnd2 : [v₂, u₂, v₇, v₈].Nodup)
    (e12 : G.Adj v₁ v₂) (e2x : G.Adj v₂ x) (ex4 : G.Adj x v₄) (e41 : G.Adj v₄ v₁)
    (e1u : G.Adj v₁ u₁) (eu5 : G.Adj u₁ v₅) (e56 : G.Adj v₅ v₆) (e61 : G.Adj v₆ v₁)
    (e2u : G.Adj v₂ u₂) (eu7 : G.Adj u₂ v₇) (e78 : G.Adj v₇ v₈) (e82 : G.Adj v₈ v₂)
    (es12 : s(v₁, v₂) ∈ rotationFaceEdges G ρ f) (es2x : s(v₂, x) ∈ rotationFaceEdges G ρ f)
    (es14 : s(v₁, v₄) ∈ rotationFaceEdges G ρ f)
    (es1u : s(v₁, u₁) ∈ rotationFaceEdges G ρ l₁) (es16 : s(v₁, v₆) ∈ rotationFaceEdges G ρ l₁)
    (es2u : s(v₂, u₂) ∈ rotationFaceEdges G ρ l₂) (es28 : s(v₂, v₈) ∈ rotationFaceEdges G ρ l₂)
    (dv1 : G.degree v₁ = 4) (dv2 : G.degree v₂ = 4) (dv4 : G.degree v₄ = 3)
    (dv5 : G.degree v₅ = 3) (dv6 : G.degree v₆ = 3) (dv7 : G.degree v₇ = 3)
    (dv8 : G.degree v₈ = 3) : False := by
  have hndf_pts : v₁ ≠ v₂ ∧ v₁ ≠ x ∧ v₁ ≠ v₄ ∧ v₂ ≠ x ∧ v₂ ≠ v₄ ∧ x ≠ v₄ := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hndf
    tauto
  have hnd1_pts : v₁ ≠ u₁ ∧ v₁ ≠ v₅ ∧ v₁ ≠ v₆ ∧ u₁ ≠ v₅ ∧ u₁ ≠ v₆ ∧ v₅ ≠ v₆ := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hnd1
    tauto
  have hnd2_pts : v₂ ≠ u₂ ∧ v₂ ≠ v₇ ∧ v₂ ≠ v₈ ∧ u₂ ≠ v₇ ∧ u₂ ≠ v₈ ∧ v₇ ≠ v₈ := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hnd2
    tauto
  have hdisj1 : ∀ {e}, e ∈ rotationFaceEdges G ρ f → e ∈ rotationFaceEdges G ρ l₁ → False :=
    fun he1 he2 ↦ fourFace_edges_disjoint_ne h hρ hl1_ne.symm hf hl1_deg he1 he2
  have hdisj2 : ∀ {e}, e ∈ rotationFaceEdges G ρ f → e ∈ rotationFaceEdges G ρ l₂ → False :=
    fun he1 he2 ↦ fourFace_edges_disjoint_ne h hρ hl2_ne.symm hf hl2_deg he1 he2
  have hv6_ne2 : v₆ ≠ v₂ := fun heq ↦ hdisj1 es12 (heq ▸ es16)
  have hv6_ne4 : v₆ ≠ v₄ := fun heq ↦ hdisj1 es14 (heq ▸ es16)
  have hv6_ne_x : v₆ ≠ x := fun heq ↦
    not_adj_of_cliqueFree_fi h.cliqueFree e12 e2x (heq ▸ e61.symm)
  have hu1_ne2 : u₁ ≠ v₂ := fun heq ↦ hdisj1 es12 (heq ▸ es1u)
  have hu1_ne4 : u₁ ≠ v₄ := fun heq ↦ hdisj1 es14 (heq ▸ es1u)
  have hu1_ne_x : u₁ ≠ x := fun heq ↦
    not_adj_of_cliqueFree_fi h.cliqueFree e12 e2x (heq ▸ e1u)
  have hv5_ne2 : v₅ ≠ v₂ := fun heq ↦ by subst heq; omega
  have hv5_ne4 : v₅ ≠ v₄ := fun heq ↦ by
    have hsub : ({v₁, x, u₁, v₆} : Finset V) ⊆ G.neighborFinset v₄ := by
      intro z hz
      rcases by simpa using hz with hz1 | hzx | hzu | hz6
      · rw [hz1]; exact (G.mem_neighborFinset v₄ v₁).mpr e41
      · rw [hzx]; exact (G.mem_neighborFinset v₄ x).mpr ex4.symm
      · rw [hzu]; exact (G.mem_neighborFinset v₄ u₁).mpr (heq ▸ eu5.symm)
      · rw [hz6]; exact (G.mem_neighborFinset v₄ v₆).mpr (heq ▸ e56)
    have hcard : ({v₁, x, u₁, v₆} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hndf_pts.2.1, hnd1_pts.1, hnd1_pts.2.2.1]),
          Finset.card_insert_of_notMem (by simp [hu1_ne_x.symm, hv6_ne_x.symm]),
          Finset.card_pair hnd1_pts.2.2.2.2.1]
    have hle := (Finset.card_le_card hsub).trans_eq (G.card_neighborFinset_eq_degree v₄)
    omega
  have hv5_ne_x : v₅ ≠ x := fun heq ↦
    h.no_333_path hv6_ne4.symm ex4.symm (heq ▸ e56) dv4 (heq ▸ dv5) dv6
  have hv8_ne1 : v₈ ≠ v₁ := fun heq ↦ hdisj2 (by rw [Sym2.eq_swap]; exact es12) (heq ▸ es28)
  have hv8_ne_x : v₈ ≠ x := fun heq ↦ hdisj2 es2x (heq ▸ es28)
  have hu2_ne1 : u₂ ≠ v₁ := fun heq ↦ hdisj2 (by rw [Sym2.eq_swap]; exact es12) (heq ▸ es2u)
  have hu2_ne_x : u₂ ≠ x := fun heq ↦ hdisj2 es2x (heq ▸ es2u)
  have hv8_ne4 : v₈ ≠ v₄ := fun heq ↦
    not_adj_of_cliqueFree_fi h.cliqueFree e12 e82.symm (heq ▸ e41.symm)
  have hv8_ne6 : v₈ ≠ v₆ := fun heq ↦
    not_adj_of_cliqueFree_fi h.cliqueFree e12 e82.symm (heq ▸ e61.symm)
  have hv5_ne8 : v₅ ≠ v₈ := fun heq ↦
    normAdjFourCycle_nodup6_contra h.hasNoNormAdjFourCycle (by
      simp [hndf_pts.1, hndf_pts.2.1, hndf_pts.2.2.1, hv8_ne1.symm, hnd1_pts.2.2.1,
        hndf_pts.2.2.2.1, hndf_pts.2.2.2.2.1, hnd2_pts.2.2.1, hv6_ne2.symm,
        hndf_pts.2.2.2.2.2, hv8_ne_x.symm, hv6_ne_x.symm, hv8_ne4.symm, hv6_ne4.symm, hv8_ne6])
      e12 e2x ex4 e41 e82.symm (heq ▸ e56) e61
  have hv7_ne1 : v₇ ≠ v₁ := fun heq ↦ by subst heq; omega
  have hv7_ne4 : v₇ ≠ v₄ := fun heq ↦ by
    have hsub : ({v₁, x, u₂, v₈} : Finset V) ⊆ G.neighborFinset v₄ := by
      intro z hz
      rcases by simpa using hz with hz1 | hzx | hzu | hz8
      · rw [hz1]; exact (G.mem_neighborFinset v₄ v₁).mpr e41
      · rw [hzx]; exact (G.mem_neighborFinset v₄ x).mpr ex4.symm
      · rw [hzu]; exact (G.mem_neighborFinset v₄ u₂).mpr (heq ▸ eu7.symm)
      · rw [hz8]; exact (G.mem_neighborFinset v₄ v₈).mpr (heq ▸ e78)
    have hcard : ({v₁, x, u₂, v₈} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hndf_pts.2.1, hu2_ne1.symm, hv8_ne1.symm]),
          Finset.card_insert_of_notMem (by simp [hu2_ne_x.symm, hv8_ne_x.symm]),
          Finset.card_pair hnd2_pts.2.2.2.2.1]
    have hle := (Finset.card_le_card hsub).trans_eq (G.card_neighborFinset_eq_degree v₄)
    omega
  have hv7_ne_x : v₇ ≠ x := fun heq ↦
    h.no_333_path hv8_ne4.symm ex4.symm (heq ▸ e78) dv4 (heq ▸ dv7) dv8
  have hv7_ne6 : v₇ ≠ v₆ := fun heq ↦
    normAdjFourCycle_nodup6_contra h.hasNoNormAdjFourCycle (by
      simp [hndf_pts.1, hndf_pts.2.1, hndf_pts.2.2.1, hv8_ne1.symm, hnd1_pts.2.2.1,
        hndf_pts.2.2.2.1, hndf_pts.2.2.2.2.1, hnd2_pts.2.2.1, hv6_ne2.symm,
        hndf_pts.2.2.2.2.2, hv8_ne_x.symm, hv6_ne_x.symm, hv8_ne4.symm, hv6_ne4.symm, hv8_ne6])
      e12 e2x ex4 e41 e82.symm (heq ▸ e78.symm) e61
  have hv5_ne7 : v₅ ≠ v₇ := fun heq ↦
    h.no_333_path hv8_ne6.symm e56.symm (heq ▸ e78) dv6 dv5 dv8
  let l : List V := [v₅, v₆, v₁, v₄, v₂, v₈, v₇]
  let φ : Fin 7 → V := fun i ↦ l[i.1]
  have hnd7 : l.Nodup := by
    simp [l, hnd1_pts.2.2.2.2.2, hnd1_pts.2.1.symm, hv5_ne4, hv5_ne2, hv5_ne8, hv5_ne7,
      hnd1_pts.2.2.1.symm, hv6_ne4, hv6_ne2, hv8_ne6.symm, hv7_ne6.symm,
      hndf_pts.2.2.1, hndf_pts.1, hv8_ne1.symm, hv7_ne1.symm,
      hndf_pts.2.2.2.2.1.symm, hv8_ne4.symm, hv7_ne4.symm,
      hnd2_pts.2.2.1, hnd2_pts.2.1, hnd2_pts.2.2.2.2.2.symm]
  have hinj : Function.Injective φ := fin_inj_of_nodup_fi hnd7 rfl
  have hn_v5_v1 := not_adj_of_cliqueFree_fi h.cliqueFree e56 e61
  have hn_v5_v4 : ¬ G.Adj v₅ v₄ := fun hadj ↦
    normAdjFourCycle_nodup6_contra h.hasNoNormAdjFourCycle (by
      simp [hndf_pts.2.2.1, hndf_pts.2.1, hndf_pts.1, hnd1_pts.2.1, hnd1_pts.2.2.1,
        hndf_pts.2.2.2.2.2.symm, hndf_pts.2.2.2.2.1.symm, hv5_ne4.symm, hv6_ne4.symm,
        hndf_pts.2.2.2.1.symm, hv5_ne_x.symm, hv6_ne_x.symm, hv5_ne2.symm, hv6_ne2.symm,
        hnd1_pts.2.2.2.2.2])
      e41.symm ex4.symm e2x.symm e12.symm hadj.symm e56 e61
  have hn_v5_v2 : ¬ G.Adj v₅ v₂ := fun hadj ↦
    normAdjFourCycle_nodup6_contra h.hasNoNormAdjFourCycle (by
      simp [hndf_pts.1, hndf_pts.2.1, hndf_pts.2.2.1, hnd1_pts.2.1, hnd1_pts.2.2.1,
        hndf_pts.2.2.2.1, hndf_pts.2.2.2.2.1, hv5_ne2.symm, hv6_ne2.symm,
        hndf_pts.2.2.2.2.2, hv5_ne_x.symm, hv6_ne_x.symm, hv5_ne4.symm, hv6_ne4.symm,
        hnd1_pts.2.2.2.2.2])
      e12 e2x ex4 e41 hadj.symm e56 e61
  have hn_v5_v8 : ¬ G.Adj v₅ v₈ := fun hadj ↦
    h.no_333_path hv8_ne6.symm e56.symm hadj dv6 dv5 dv8
  have hn_v5_v7 : ¬ G.Adj v₅ v₇ := fun hadj ↦
    h.no_333_path hv7_ne6.symm e56.symm hadj dv6 dv5 dv7
  have hn_v6_v4 := not_adj_of_cliqueFree_fi h.cliqueFree e61 e41.symm
  have hn_v6_v2 := not_adj_of_cliqueFree_fi h.cliqueFree e61 e12
  have hn_v6_v8 : ¬ G.Adj v₆ v₈ := fun hadj ↦
    normAdjFourCycle_nodup6_contra h.hasNoNormAdjFourCycle (by
      simp [hndf_pts.1, hndf_pts.2.1, hndf_pts.2.2.1, hv8_ne1.symm, hnd1_pts.2.2.1,
        hndf_pts.2.2.2.1, hndf_pts.2.2.2.2.1, hnd2_pts.2.2.1, hv6_ne2.symm,
        hndf_pts.2.2.2.2.2, hv8_ne_x.symm, hv6_ne_x.symm, hv8_ne4.symm, hv6_ne4.symm, hv8_ne6])
      e12 e2x ex4 e41 e82.symm hadj.symm e61
  have hn_v6_v7 : ¬ G.Adj v₆ v₇ := fun hadj ↦
    h.no_333_path hv8_ne6.symm hadj e78 dv6 dv7 dv8
  have hn_v1_v8 := not_adj_of_cliqueFree_fi h.cliqueFree e12 e82.symm
  have hn_v1_v7 : ¬ G.Adj v₁ v₇ := fun hadj ↦
    normAdjFourCycle_nodup6_contra h.hasNoNormAdjFourCycle (by
      simp [hndf_pts.1, hndf_pts.2.1, hndf_pts.2.2.1, hv8_ne1.symm, hv7_ne1.symm,
        hndf_pts.2.2.2.1, hndf_pts.2.2.2.2.1, hnd2_pts.2.2.1, hnd2_pts.2.1,
        hndf_pts.2.2.2.2.2, hv8_ne_x.symm, hv7_ne_x.symm, hv8_ne4.symm, hv7_ne4.symm,
        hnd2_pts.2.2.2.2.2.symm])
      e12 e2x ex4 e41 e82.symm e78.symm hadj.symm
  have hn_v4_v2 := not_adj_of_cliqueFree_fi h.cliqueFree e41 e12
  have hn_v4_v8 : ¬ G.Adj v₄ v₈ := fun hadj ↦
    h.no_333_path hv7_ne4.symm hadj e78.symm dv4 dv8 dv7
  have hn_v4_v7 : ¬ G.Adj v₄ v₇ := fun hadj ↦
    h.no_333_path hv8_ne4.symm hadj e78 dv4 dv7 dv8
  have hn_v2_v7 := not_adj_of_cliqueFree_fi h.cliqueFree e82.symm e78.symm
  have hadj : ∀ i j, G.Adj (φ i) (φ j) ↔ cor4p3pLeftGraph.Adj i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [φ, l, cor4p3pLeftGraph_adj, e56, e56.symm, e61, e61.symm, e41, e41.symm,
        e12, e12.symm, e82, e82.symm, e78, e78.symm,
        hn_v5_v1, not_symm_fi hn_v5_v1, hn_v5_v4, not_symm_fi hn_v5_v4,
        hn_v5_v2, not_symm_fi hn_v5_v2, hn_v5_v8, not_symm_fi hn_v5_v8,
        hn_v5_v7, not_symm_fi hn_v5_v7, hn_v6_v4, not_symm_fi hn_v6_v4,
        hn_v6_v2, not_symm_fi hn_v6_v2, hn_v6_v8, not_symm_fi hn_v6_v8,
        hn_v6_v7, not_symm_fi hn_v6_v7, hn_v1_v8, not_symm_fi hn_v1_v8,
        hn_v1_v7, not_symm_fi hn_v1_v7, hn_v4_v2, not_symm_fi hn_v4_v2,
        hn_v4_v8, not_symm_fi hn_v4_v8, hn_v4_v7, not_symm_fi hn_v4_v7,
        hn_v2_v7, not_symm_fi hn_v2_v7]
  let e := buildFinIsoFi φ hinj hadj
  have hf' : ∀ i : Fin 7, ![a - 2 * b, a - b, a - b, a - 2 * b, a - 2 * b, a - b, a - 2 * b] i ≤
      reducedListSize G a b (Set.range φ) (e i) := fun i ↦ by
    rw [show e = buildFinIsoFi φ hinj hadj from rfl, reducedListSize_buildFinIsoFi φ hinj hadj i]
    have hdeg : ∀ j : Fin 7, cor4p3pLeftGraph.degree j = ![1, 2, 3, 1, 2, 2, 1] j := by decide
    rw [hdeg i]
    fin_cases i <;> simp [φ, l, dv5, dv6, dv1, dv4, dv2, dv8, dv7] <;> omega
  exact h.not_isReducible (S := Set.range φ) ⟨v₁, 2, rfl⟩
    (isReducible_of_iso_colorable e hf' (isMultiDpColorable_cor4p3pLeft h.seven_mul_le))

private lemma lemma47_adj_sub_right {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) {f l₁ l₂ : RotationFace G ρ}
    (hf : rotationFaceDegree G ρ f = 4) (hl1_ne : l₁ ≠ f) (hl2_ne : l₂ ≠ f)
    (hl1_deg : rotationFaceDegree G ρ l₁ = 4) (hl2_deg : rotationFaceDegree G ρ l₂ = 4)
    {v₁ v₂ x v₄ u₁ v₅ v₆ v₇ u₅ v₈ : V}
    (hndf : [v₁, v₂, x, v₄].Nodup) (hnd1 : [v₁, u₁, v₅, v₆].Nodup)
    (hnd2 : [v₂, v₇, u₅, v₈].Nodup)
    (e12 : G.Adj v₁ v₂) (e2x : G.Adj v₂ x) (ex4 : G.Adj x v₄) (e41 : G.Adj v₄ v₁)
    (e1u : G.Adj v₁ u₁) (eu5 : G.Adj u₁ v₅) (e56 : G.Adj v₅ v₆) (e61 : G.Adj v₆ v₁)
    (e27 : G.Adj v₂ v₇) (e7u5 : G.Adj v₇ u₅) (eu58 : G.Adj u₅ v₈) (e82 : G.Adj v₈ v₂)
    (es12 : s(v₁, v₂) ∈ rotationFaceEdges G ρ f) (es2x : s(v₂, x) ∈ rotationFaceEdges G ρ f)
    (es14 : s(v₁, v₄) ∈ rotationFaceEdges G ρ f)
    (es1u : s(v₁, u₁) ∈ rotationFaceEdges G ρ l₁) (es16 : s(v₁, v₆) ∈ rotationFaceEdges G ρ l₁)
    (es27 : s(v₂, v₇) ∈ rotationFaceEdges G ρ l₂) (es28 : s(v₂, v₈) ∈ rotationFaceEdges G ρ l₂)
    (dv1 : G.degree v₁ = 4) (dv2 : G.degree v₂ = 4) (dv4 : G.degree v₄ = 3)
    (dv5 : G.degree v₅ = 3) (dv6 : G.degree v₆ = 3) (dv7 : G.degree v₇ = 3)
    (du5 : G.degree u₅ = 5) (dv8 : G.degree v₈ = 3) : False := by
  have hndf_pts : v₁ ≠ v₂ ∧ v₁ ≠ x ∧ v₁ ≠ v₄ ∧ v₂ ≠ x ∧ v₂ ≠ v₄ ∧ x ≠ v₄ := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hndf
    tauto
  have hnd1_pts : v₁ ≠ u₁ ∧ v₁ ≠ v₅ ∧ v₁ ≠ v₆ ∧ u₁ ≠ v₅ ∧ u₁ ≠ v₆ ∧ v₅ ≠ v₆ := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hnd1
    tauto
  have hnd2_pts : v₂ ≠ v₇ ∧ v₂ ≠ u₅ ∧ v₂ ≠ v₈ ∧ v₇ ≠ u₅ ∧ v₇ ≠ v₈ ∧ u₅ ≠ v₈ := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hnd2
    tauto
  have hdisj1 : ∀ {e}, e ∈ rotationFaceEdges G ρ f → e ∈ rotationFaceEdges G ρ l₁ → False :=
    fun he1 he2 ↦ fourFace_edges_disjoint_ne h hρ hl1_ne.symm hf hl1_deg he1 he2
  have hdisj2 : ∀ {e}, e ∈ rotationFaceEdges G ρ f → e ∈ rotationFaceEdges G ρ l₂ → False :=
    fun he1 he2 ↦ fourFace_edges_disjoint_ne h hρ hl2_ne.symm hf hl2_deg he1 he2
  have hv6_ne2 : v₆ ≠ v₂ := fun heq ↦ hdisj1 es12 (heq ▸ es16)
  have hv6_ne4 : v₆ ≠ v₄ := fun heq ↦ hdisj1 es14 (heq ▸ es16)
  have hv6_ne_x : v₆ ≠ x := fun heq ↦
    not_adj_of_cliqueFree_fi h.cliqueFree e12 e2x (heq ▸ e61.symm)
  have hu1_ne2 : u₁ ≠ v₂ := fun heq ↦ hdisj1 es12 (heq ▸ es1u)
  have hu1_ne4 : u₁ ≠ v₄ := fun heq ↦ hdisj1 es14 (heq ▸ es1u)
  have hu1_ne_x : u₁ ≠ x := fun heq ↦
    not_adj_of_cliqueFree_fi h.cliqueFree e12 e2x (heq ▸ e1u)
  have hv5_ne2 : v₅ ≠ v₂ := fun heq ↦ by subst heq; omega
  have hv5_ne4 : v₅ ≠ v₄ := fun heq ↦ by
    have hsub : ({v₁, x, u₁, v₆} : Finset V) ⊆ G.neighborFinset v₄ := by
      intro z hz
      rcases by simpa using hz with hz1 | hzx | hzu | hz6
      · rw [hz1]; exact (G.mem_neighborFinset v₄ v₁).mpr e41
      · rw [hzx]; exact (G.mem_neighborFinset v₄ x).mpr ex4.symm
      · rw [hzu]; exact (G.mem_neighborFinset v₄ u₁).mpr (heq ▸ eu5.symm)
      · rw [hz6]; exact (G.mem_neighborFinset v₄ v₆).mpr (heq ▸ e56)
    have hcard : ({v₁, x, u₁, v₆} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hndf_pts.2.1, hnd1_pts.1, hnd1_pts.2.2.1]),
          Finset.card_insert_of_notMem (by simp [hu1_ne_x.symm, hv6_ne_x.symm]),
          Finset.card_pair hnd1_pts.2.2.2.2.1]
    have hle := (Finset.card_le_card hsub).trans_eq (G.card_neighborFinset_eq_degree v₄)
    omega
  have hv5_ne_x : v₅ ≠ x := fun heq ↦
    h.no_333_path hv6_ne4.symm ex4.symm (heq ▸ e56) dv4 (heq ▸ dv5) dv6
  have hv7_ne1 : v₇ ≠ v₁ := fun heq ↦ hdisj2 (by rw [Sym2.eq_swap]; exact es12) (heq ▸ es27)
  have hv7_ne_x : v₇ ≠ x := fun heq ↦ hdisj2 es2x (heq ▸ es27)
  have hv8_ne1 : v₈ ≠ v₁ := fun heq ↦ hdisj2 (by rw [Sym2.eq_swap]; exact es12) (heq ▸ es28)
  have hv8_ne_x : v₈ ≠ x := fun heq ↦ hdisj2 es2x (heq ▸ es28)
  have hv7_ne4 : v₇ ≠ v₄ := fun heq ↦
    not_adj_of_cliqueFree_fi h.cliqueFree e12 e27 (heq ▸ e41.symm)
  have hv8_ne4 : v₈ ≠ v₄ := fun heq ↦
    not_adj_of_cliqueFree_fi h.cliqueFree e12 e82.symm (heq ▸ e41.symm)
  have hv7_ne6 : v₇ ≠ v₆ := fun heq ↦
    not_adj_of_cliqueFree_fi h.cliqueFree e12 e27 (heq ▸ e61.symm)
  have hv8_ne6 : v₈ ≠ v₆ := fun heq ↦
    not_adj_of_cliqueFree_fi h.cliqueFree e12 e82.symm (heq ▸ e61.symm)
  have hv5_ne7 : v₅ ≠ v₇ := fun heq ↦
    normAdjFourCycle_nodup6_contra h.hasNoNormAdjFourCycle (by
      simp [hndf_pts.1, hndf_pts.2.1, hndf_pts.2.2.1, hv7_ne1.symm, hnd1_pts.2.2.1,
        hndf_pts.2.2.2.1, hndf_pts.2.2.2.2.1, hnd2_pts.1, hv6_ne2.symm,
        hndf_pts.2.2.2.2.2, hv7_ne_x.symm, hv6_ne_x.symm, hv7_ne4.symm, hv6_ne4.symm, hv7_ne6])
      e12 e2x ex4 e41 e27 (heq ▸ e56) e61
  have hv5_ne8 : v₅ ≠ v₈ := fun heq ↦
    normAdjFourCycle_nodup6_contra h.hasNoNormAdjFourCycle (by
      simp [hndf_pts.1, hndf_pts.2.1, hndf_pts.2.2.1, hv8_ne1.symm, hnd1_pts.2.2.1,
        hndf_pts.2.2.2.1, hndf_pts.2.2.2.2.1, hnd2_pts.2.2.1, hv6_ne2.symm,
        hndf_pts.2.2.2.2.2, hv8_ne_x.symm, hv6_ne_x.symm, hv8_ne4.symm, hv6_ne4.symm, hv8_ne6])
      e12 e2x ex4 e41 e82.symm (heq ▸ e56) e61
  have hu5_ne1 : u₅ ≠ v₁ := fun heq ↦ by subst heq; omega
  have hu5_ne4 : u₅ ≠ v₄ := fun heq ↦ by subst heq; omega
  let l : List V := [v₅, v₆, v₁, v₄, v₂, v₇, v₈]
  let φ : Fin 7 → V := fun i ↦ l[i.1]
  have hnd7 : l.Nodup := by
    simp [l, hnd1_pts.2.2.2.2.2, hnd1_pts.2.1.symm, hv5_ne4, hv5_ne2, hv5_ne7, hv5_ne8,
      hnd1_pts.2.2.1.symm, hv6_ne4, hv6_ne2, hv7_ne6.symm, hv8_ne6.symm,
      hndf_pts.2.2.1, hndf_pts.1, hv7_ne1.symm, hv8_ne1.symm,
      hndf_pts.2.2.2.2.1.symm, hv7_ne4.symm, hv8_ne4.symm,
      hnd2_pts.1, hnd2_pts.2.2.1, hnd2_pts.2.2.2.2.1]
  have hinj : Function.Injective φ := fin_inj_of_nodup_fi hnd7 rfl
  have hn_v5_v1 := not_adj_of_cliqueFree_fi h.cliqueFree e56 e61
  have hn_v5_v4 : ¬ G.Adj v₅ v₄ := fun hadj ↦
    normAdjFourCycle_nodup6_contra h.hasNoNormAdjFourCycle (by
      simp [hndf_pts.2.2.1, hndf_pts.2.1, hndf_pts.1, hnd1_pts.2.1, hnd1_pts.2.2.1,
        hndf_pts.2.2.2.2.2.symm, hndf_pts.2.2.2.2.1.symm, hv5_ne4.symm, hv6_ne4.symm,
        hndf_pts.2.2.2.1.symm, hv5_ne_x.symm, hv6_ne_x.symm, hv5_ne2.symm, hv6_ne2.symm,
        hnd1_pts.2.2.2.2.2])
      e41.symm ex4.symm e2x.symm e12.symm hadj.symm e56 e61
  have hn_v5_v2 : ¬ G.Adj v₅ v₂ := fun hadj ↦
    normAdjFourCycle_nodup6_contra h.hasNoNormAdjFourCycle (by
      simp [hndf_pts.1, hndf_pts.2.1, hndf_pts.2.2.1, hnd1_pts.2.1, hnd1_pts.2.2.1,
        hndf_pts.2.2.2.1, hndf_pts.2.2.2.2.1, hv5_ne2.symm, hv6_ne2.symm,
        hndf_pts.2.2.2.2.2, hv5_ne_x.symm, hv6_ne_x.symm, hv5_ne4.symm, hv6_ne4.symm,
        hnd1_pts.2.2.2.2.2])
      e12 e2x ex4 e41 hadj.symm e56 e61
  have hn_v5_v7 : ¬ G.Adj v₅ v₇ := fun hadj ↦
    h.no_333_path hv7_ne6.symm e56.symm hadj dv6 dv5 dv7
  have hn_v5_v8 : ¬ G.Adj v₅ v₈ := fun hadj ↦
    h.no_333_path hv8_ne6.symm e56.symm hadj dv6 dv5 dv8
  have hn_v6_v4 := not_adj_of_cliqueFree_fi h.cliqueFree e61 e41.symm
  have hn_v6_v2 := not_adj_of_cliqueFree_fi h.cliqueFree e61 e12
  have hn_v6_v7 : ¬ G.Adj v₆ v₇ := fun hadj ↦
    normAdjFourCycle_nodup6_contra h.hasNoNormAdjFourCycle (by
      simp [hndf_pts.1, hndf_pts.2.1, hndf_pts.2.2.1, hv7_ne1.symm, hnd1_pts.2.2.1,
        hndf_pts.2.2.2.1, hndf_pts.2.2.2.2.1, hnd2_pts.1, hv6_ne2.symm,
        hndf_pts.2.2.2.2.2, hv7_ne_x.symm, hv6_ne_x.symm, hv7_ne4.symm, hv6_ne4.symm, hv7_ne6])
      e12 e2x ex4 e41 e27 hadj.symm e61
  have hn_v6_v8 : ¬ G.Adj v₆ v₈ := fun hadj ↦
    normAdjFourCycle_nodup6_contra h.hasNoNormAdjFourCycle (by
      simp [hndf_pts.1, hndf_pts.2.1, hndf_pts.2.2.1, hv8_ne1.symm, hnd1_pts.2.2.1,
        hndf_pts.2.2.2.1, hndf_pts.2.2.2.2.1, hnd2_pts.2.2.1, hv6_ne2.symm,
        hndf_pts.2.2.2.2.2, hv8_ne_x.symm, hv6_ne_x.symm, hv8_ne4.symm, hv6_ne4.symm, hv8_ne6])
      e12 e2x ex4 e41 e82.symm hadj.symm e61
  have hn_v1_v7 := not_adj_of_cliqueFree_fi h.cliqueFree e12 e27
  have hn_v1_v8 := not_adj_of_cliqueFree_fi h.cliqueFree e12 e82.symm
  have hn_v4_v2 := not_adj_of_cliqueFree_fi h.cliqueFree e41 e12
  have hn_v4_v7 : ¬ G.Adj v₄ v₇ := fun hadj ↦
    normAdjFourCycle_nodup6_contra h.hasNoNormAdjFourCycle (by
      simp [hnd2_pts.1, hnd2_pts.2.1, hnd2_pts.2.2.1, hndf_pts.2.2.2.2.1, hndf_pts.1.symm,
        hnd2_pts.2.2.2.1, hnd2_pts.2.2.2.2.1, hv7_ne4, hv7_ne1,
        hnd2_pts.2.2.2.2.2, hu5_ne4, hu5_ne1, hv8_ne4, hv8_ne1, hndf_pts.2.2.1.symm])
      e27 e7u5 eu58 e82 hadj.symm e41 e12
  have hn_v4_v8 : ¬ G.Adj v₄ v₈ := fun hadj ↦
    normAdjFourCycle_nodup6_contra h.hasNoNormAdjFourCycle (by
      simp [hnd2_pts.2.2.1, hnd2_pts.2.1, hnd2_pts.1, hndf_pts.2.2.2.2.1, hndf_pts.1.symm,
        hnd2_pts.2.2.2.2.2.symm, hnd2_pts.2.2.2.2.1.symm, hv8_ne4, hv8_ne1,
        hnd2_pts.2.2.2.1.symm, hu5_ne4, hu5_ne1, hv7_ne4, hv7_ne1, hndf_pts.2.2.1.symm])
      e82.symm eu58.symm e7u5.symm e27.symm hadj.symm e41 e12
  have hn_v7_v8 := not_adj_of_cliqueFree_fi h.cliqueFree e27.symm e82.symm
  have hadj : ∀ i j, G.Adj (φ i) (φ j) ↔ cor4p3pRightGraph.Adj i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [φ, l, cor4p3pRightGraph_adj, e56, e56.symm, e61, e61.symm, e41, e41.symm,
        e12, e12.symm, e27, e27.symm, e82, e82.symm,
        hn_v5_v1, not_symm_fi hn_v5_v1, hn_v5_v4, not_symm_fi hn_v5_v4,
        hn_v5_v2, not_symm_fi hn_v5_v2, hn_v5_v7, not_symm_fi hn_v5_v7,
        hn_v5_v8, not_symm_fi hn_v5_v8, hn_v6_v4, not_symm_fi hn_v6_v4,
        hn_v6_v2, not_symm_fi hn_v6_v2, hn_v6_v7, not_symm_fi hn_v6_v7,
        hn_v6_v8, not_symm_fi hn_v6_v8, hn_v1_v7, not_symm_fi hn_v1_v7,
        hn_v1_v8, not_symm_fi hn_v1_v8, hn_v4_v2, not_symm_fi hn_v4_v2,
        hn_v4_v7, not_symm_fi hn_v4_v7, hn_v4_v8, not_symm_fi hn_v4_v8,
        hn_v7_v8, not_symm_fi hn_v7_v8]
  let e := buildFinIsoFi φ hinj hadj
  have hf' : ∀ i : Fin 7, ![a - 2 * b, a - b, a - b, a - 2 * b, a - b, a - 2 * b, a - 2 * b] i ≤
      reducedListSize G a b (Set.range φ) (e i) := fun i ↦ by
    rw [show e = buildFinIsoFi φ hinj hadj from rfl, reducedListSize_buildFinIsoFi φ hinj hadj i]
    have hdeg : ∀ j : Fin 7, cor4p3pRightGraph.degree j = ![1, 2, 3, 1, 3, 1, 1] j := by decide
    rw [hdeg i]
    fin_cases i <;> simp [φ, l, dv5, dv6, dv1, dv4, dv2, dv7, dv8] <;> omega
  exact h.not_isReducible (S := Set.range φ) ⟨v₁, 2, rfl⟩
    (isReducible_of_iso_colorable e hf' (isMultiDpColorable_cor4p3pRight h.seven_mul_le))

private lemma lemma47_adj_case {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) {f : RotationFace G ρ} (hf : rotationFaceDegree G ρ f = 4)
    {v₁ v₂ x v₄ : V} (hndf : [v₁, v₂, x, v₄].Nodup)
    (e12 : G.Adj v₁ v₂) (e2x : G.Adj v₂ x) (ex4 : G.Adj x v₄) (e41 : G.Adj v₄ v₁)
    (es12 : s(v₁, v₂) ∈ rotationFaceEdges G ρ f) (es2x : s(v₂, x) ∈ rotationFaceEdges G ρ f)
    (es14 : s(v₁, v₄) ∈ rotationFaceEdges G ρ f)
    (dv4 : G.degree v₄ = 3) (hvw₁ : IsVeryWeakFourVertex G ρ v₁)
    (hvw₂ : IsVeryWeakFourVertex G ρ v₂) {l₁ l₂ : RotationFace G ρ}
    (hl1_ne : l₁ ≠ f) (hl2_ne : l₂ ≠ f)
    (hl1_inc : FaceIncident G ρ v₁ l₁) (hl2_inc : FaceIncident G ρ v₂ l₂)
    (hl1 : IsLightFourFace G ρ l₁) (hl2 : IsLightFourFace G ρ l₂) : False := by
  have hmin := h.three_le_degree
  have hmin2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by have := hmin u; omega
  have hdisj1 : ∀ {e}, e ∈ rotationFaceEdges G ρ f → e ∈ rotationFaceEdges G ρ l₁ → False :=
    fun he1 he2 ↦ fourFace_edges_disjoint_ne h hρ hl1_ne.symm hf
      (faceThreeVertexCount_eq_two_of_isLightFourFace hρ hmin2 hl1).1 he1 he2
  have hv1_deg := (isVeryWeakFourVertex_iff.mp hvw₁).1
  have hv2_deg := (isVeryWeakFourVertex_iff.mp hvw₂).1
  obtain ⟨u₁, v₅, v₆, hnd1, e1u, eu5, e56, e61, _, dv5, dv6, es1u, es16⟩ :=
    h.lightFourFace_non4353_of_ext_three_nbr hρ hv1_deg e41.symm dv4 hl1 hl1_inc
      (fun hm ↦ hdisj1 es14 hm)
  have hl1_deg := (faceThreeVertexCount_eq_two_of_isLightFourFace hρ hmin2 hl1).1
  have hl2_deg := (faceThreeVertexCount_eq_two_of_isLightFourFace hρ hmin2 hl2).1
  rcases isLightFourFace_iff.mp hl2 with hl4433 | hl4533 | hl4353
  · obtain ⟨y₁, y₂, y₃, hnd2, f01, f12, f23, f30, _, dy2, dy3, fs01, fs30⟩ :=
      fourFace_at_fourFourThreeThree hρ hmin2 hv2_deg hl4433 hl2_inc
    exact lemma47_adj_sub_left h hρ hf hl1_ne hl2_ne hl1_deg hl2_deg hndf hnd1 hnd2
      e12 e2x ex4 e41 e1u eu5 e56 e61 f01 f12 f23 f30 es12 es2x es14 es1u es16 fs01 fs30
      hv1_deg hv2_deg dv4 dv5 dv6 dy2 dy3
  · obtain ⟨y₁, y₂, y₃, hnd2, f01, f12, f23, f30, _, dy2, dy3, fs01, fs30⟩ :=
      fourFace_at_fourFiveThreeThree hρ hmin2 hv2_deg hl4533 hl2_inc
    exact lemma47_adj_sub_left h hρ hf hl1_ne hl2_ne hl1_deg hl2_deg hndf hnd1 hnd2
      e12 e2x ex4 e41 e1u eu5 e56 e61 f01 f12 f23 f30 es12 es2x es14 es1u es16 fs01 fs30
      hv1_deg hv2_deg dv4 dv5 dv6 dy2 dy3
  · obtain ⟨y₁, y₂, y₃, hnd2, f01, f12, f23, f30, dy1, dy2, dy3, fs01, fs30⟩ :=
      fourFace_at_fourThreeFiveThree hρ hmin2 hv2_deg hl4353 hl2_inc
    exact lemma47_adj_sub_right h hρ hf hl1_ne hl2_ne hl1_deg hl2_deg hndf hnd1 hnd2
      e12 e2x ex4 e41 e1u eu5 e56 e61 f01 f12 f23 f30 es12 es2x es14 es1u es16 fs01 fs30
      hv1_deg hv2_deg dv4 dv5 dv6 dy1 dy2 dy3

private lemma fourFace_edge12_mem {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (hmin2 : ∀ u : V, 2 ≤ G.degree u) {d₀ : G.Dart}
    (hf : rotationFaceDegree G ρ (rotationFaceOf G ρ d₀) = 4) :
    let d₁ := rotationFacePerm G ρ d₀
    let d₂ := rotationFacePerm G ρ d₁
    let d₃ := rotationFacePerm G ρ d₂
    s(d₁.fst, d₂.fst) ∈ rotationFaceEdges G ρ (rotationFaceOf G ρ d₀) ∧
      s(d₂.fst, d₃.fst) ∈ rotationFaceEdges G ρ (rotationFaceOf G ρ d₀) := by
  obtain ⟨_, _, h12, h23, _, _, _, _, _, _, _, hdarts⟩ := fourFace_spec hρ hmin2 hf
  refine ⟨(mem_rotationFaceEdges_iff G ρ).mpr ⟨rotationFacePerm G ρ d₀, ?_, by rw [← h12]⟩,
    (mem_rotationFaceEdges_iff G ρ).mpr ⟨rotationFacePerm G ρ (rotationFacePerm G ρ d₀), ?_,
      by rw [← h23]⟩⟩ <;>
    (rw [hdarts]; simp)

/-- Lemma 4.7: any `4`-face with one `3`-vertex (i.e. any
`(4⁺, 4⁺, 4⁺, 3)`-face) contains at most one very weak `4`-vertex in a minimal counterexample. -/
theorem IsMinimalCounterexample.two_veryWeakFourVertex_not_on_4443_face {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : ℕ}
    (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    {f : RotationFace G ρ} (hf : rotationFaceDegree G ρ f = 4)
    (h3 : faceThreeVertexCount G ρ f = 1)
    {v₁ v₂ : V} (hne : v₁ ≠ v₂)
    (hinc₁ : FaceIncident G ρ v₁ f) (hinc₂ : FaceIncident G ρ v₂ f)
    (hvw₁ : IsVeryWeakFourVertex G ρ v₁) (hvw₂ : IsVeryWeakFourVertex G ρ v₂) : False := by
  have hmin := h.three_le_degree
  have hmin2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by have := hmin u; omega
  have hv1_deg := (isVeryWeakFourVertex_iff.mp hvw₁).1
  have hv2_deg := (isVeryWeakFourVertex_iff.mp hvw₂).1
  obtain ⟨l₁, hl1_ne, hl1_inc, hl1⟩ :=
    hvw₁.lightFace_of_fourFace_one_three hρ hmin2 h3
  obtain ⟨l₂, hl2_ne, hl2_inc, hl2⟩ :=
    hvw₂.lightFace_of_fourFace_one_three hρ hmin2 h3
  obtain ⟨d₀, u₁, u₂, u₃, hd₀, rfl, hnd, e01, e12, e23, e30, hu1, hu2, hu3, es01, es30, _⟩ :=
    fourFace_cycle_at hρ hmin2 hf hinc₁
  obtain rfl : rotationFaceOf G ρ d₀ = f := (mem_rotationFaceDarts_iff G ρ).mp hd₀
  obtain ⟨es12, es23⟩ := fourFace_edge12_mem hρ hmin2 hf
  rw [← hu1, ← hu2] at es12
  rw [← hu2, ← hu3] at es23
  have h3cnt := faceThreeVertexCount_fourFace_eq_fi hρ hmin2 hf hd₀
  dsimp only at h3cnt
  rw [← hu1, ← hu2, ← hu3, h3] at h3cnt
  have hnd_pts : d₀.fst ≠ u₁ ∧ d₀.fst ≠ u₂ ∧ d₀.fst ≠ u₃ ∧
      u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hnd
    tauto
  obtain ⟨d₂, hd₂, hd2_fst⟩ := faceIncident_iff.mp hinc₂
  have hd₂' : d₂ ∈ ({d₀, rotationFacePerm G ρ d₀, rotationFacePerm G ρ (rotationFacePerm G ρ d₀),
      rotationFacePerm G ρ (rotationFacePerm G ρ (rotationFacePerm G ρ d₀))} : Finset G.Dart) := by
    have := (fourFace_spec hρ hmin2 hf).2.2.2.2.2.2.2.2.2.2.2
    rwa [← this]
  have hv2_mem : v₂ = u₁ ∨ v₂ = u₂ ∨ v₂ = u₃ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd₂'
    rcases hd₂' with rfl | rfl | rfl | rfl
    · exact absurd hd2_fst hne
    · exact Or.inl (hd2_fst.symm.trans hu1.symm)
    · exact Or.inr (Or.inl (hd2_fst.symm.trans hu2.symm))
    · exact Or.inr (Or.inr (hd2_fst.symm.trans hu3.symm))
  have hl1_deg := (faceThreeVertexCount_eq_two_of_isLightFourFace hρ hmin2 hl1).1
  have hl2_deg := (faceThreeVertexCount_eq_two_of_isLightFourFace hρ hmin2 hl2).1
  clear hd2_fst hd₂ hd₂' d₂
  rcases hv2_mem with hv2_eq | hv2_eq | hv2_eq
  · rw [hv2_eq] at hne hv2_deg hvw₂ hl2_inc
    have hu23 : G.degree u₂ = 3 ∨ G.degree u₃ = 3 := by
      have d0 : G.degree d₀.fst ≠ 3 := by omega
      have du1 : G.degree u₁ ≠ 3 := by omega
      by_contra hnone; push Not at hnone
      simp [d0, du1, hnone.1, hnone.2] at h3cnt
    rcases hu23 with du2 | du3
    · have hnd_r : [u₁, d₀.fst, u₃, u₂].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨hnd_pts.1.symm, hnd_pts.2.2.2.2.1, hnd_pts.2.2.2.1⟩,
          ⟨hnd_pts.2.2.1, hnd_pts.2.1⟩, hnd_pts.2.2.2.2.2.symm⟩
      exact lemma47_adj_case h hρ hf hnd_r e01.symm e30.symm e23.symm e12.symm
        (by rw [Sym2.eq_swap]; exact es01) (by rw [Sym2.eq_swap]; exact es30) es12
        du2 hvw₂ hvw₁ hl2_ne hl1_ne hl2_inc hl1_inc hl2 hl1
    · exact lemma47_adj_case h hρ hf hnd e01 e12 e23 e30 es01 es12
        (by rw [Sym2.eq_swap]; exact es30) du3 hvw₁ hvw₂ hl1_ne hl2_ne
        hl1_inc hl2_inc hl1 hl2
  · rw [hv2_eq] at hne hv2_deg hvw₂ hl2_inc
    have hu13 : G.degree u₁ = 3 ∨ G.degree u₃ = 3 := by
      have d0 : G.degree d₀.fst ≠ 3 := by omega
      have du2 : G.degree u₂ ≠ 3 := by omega
      by_contra hnone; push Not at hnone
      simp [d0, hnone.1, du2, hnone.2] at h3cnt
    have h4_ex : ∃ v₄ : V, G.degree v₄ = 3 ∧ G.Adj d₀.fst v₄ ∧ G.Adj u₂ v₄ ∧
        s(d₀.fst, v₄) ∈ rotationFaceEdges G ρ (rotationFaceOf G ρ d₀) ∧
        s(u₂, v₄) ∈ rotationFaceEdges G ρ (rotationFaceOf G ρ d₀) := by
      rcases hu13 with du1 | du3
      · exact ⟨u₁, du1, e01, e12.symm, es01, by rw [Sym2.eq_swap]; exact es12⟩
      · exact ⟨u₃, du3, e30.symm, e23, by rw [Sym2.eq_swap]; exact es30, es23⟩
    obtain ⟨v₄, dv4, e04, e24, es04, es24⟩ := h4_ex
    have hdisj1 : ∀ {e}, e ∈ rotationFaceEdges G ρ (rotationFaceOf G ρ d₀) →
        e ∈ rotationFaceEdges G ρ l₁ → False :=
      fun he1 he2 ↦ fourFace_edges_disjoint_ne h hρ hl1_ne.symm hf hl1_deg he1 he2
    have hdisj2 : ∀ {e}, e ∈ rotationFaceEdges G ρ (rotationFaceOf G ρ d₀) →
        e ∈ rotationFaceEdges G ρ l₂ → False :=
      fun he1 he2 ↦ fourFace_edges_disjoint_ne h hρ hl2_ne.symm hf hl2_deg he1 he2
    obtain ⟨u₁', a₂, a₁, hnd1, e0u1, eu1a2, ea21, ea10, _, da2, da1, _, es1_a1⟩ :=
      h.lightFourFace_non4353_of_ext_three_nbr hρ hv1_deg e04 dv4 hl1 hl1_inc
        (fun hm ↦ hdisj1 es04 hm)
    obtain ⟨u₂', b₂, b₁, hnd2, e2u2, eu2b2, eb21, eb12, _, db2, db1, _, es2_b1⟩ :=
      h.lightFourFace_non4353_of_ext_three_nbr hρ hv2_deg e24 dv4 hl2 hl2_inc
        (fun hm ↦ hdisj2 es24 hm)
    have hv4_0 : d₀.fst ≠ v₄ := e04.ne
    have hv4_2 : u₂ ≠ v₄ := e24.ne
    have ha1_0 : a₁ ≠ d₀.fst := ea10.ne
    have ha1_2 : a₁ ≠ u₂ := fun heq ↦ by subst heq; omega
    have ha1_4 : a₁ ≠ v₄ := fun heq ↦ hdisj1 es04 (heq ▸ es1_a1)
    have hb1_2 : b₁ ≠ u₂ := eb12.ne
    have hb1_0 : b₁ ≠ d₀.fst := fun heq ↦ by subst heq; omega
    have hb1_4 : b₁ ≠ v₄ := fun heq ↦ hdisj2 es24 (heq ▸ es2_b1)
    have ha1_b1 : a₁ ≠ b₁ := fun heq ↦
      h.no_4343_cycle hne ha1_4.symm e04 e24.symm (heq ▸ eb12.symm) ea10
        hv1_deg dv4 hv2_deg da1
    have ha2_1 : a₂ ≠ a₁ := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd1
      exact hnd1.2.2.1
    have ha2_0 : a₂ ≠ d₀.fst := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd1
      exact Ne.symm hnd1.1.2.1
    have ha2_4 : a₂ ≠ v₄ := fun heq ↦
      not_adj_of_cliqueFree_fi h.cliqueFree ea10.symm ea21.symm (heq ▸ e04)
    have ha2_2 : a₂ ≠ u₂ := fun heq ↦ by subst heq; omega
    have ha2_b1 : a₂ ≠ b₁ := fun heq ↦
      h.no_43343_cycle (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨ha1_0.symm, hb1_0.symm, hne, hv4_0⟩, ⟨ha1_b1, ha1_2, ha1_4⟩,
          ⟨hb1_2, hb1_4⟩, hv4_2⟩)
        ea10.symm (heq ▸ ea21.symm) eb12 e24 e04.symm hv1_deg da1 db1 hv2_deg dv4
    have hb2_1 : b₂ ≠ b₁ := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd2
      exact hnd2.2.2.1
    have hb2_2 : b₂ ≠ u₂ := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd2
      exact Ne.symm hnd2.1.2.1
    have hb2_4 : b₂ ≠ v₄ := fun heq ↦
      not_adj_of_cliqueFree_fi h.cliqueFree eb12.symm eb21.symm (heq ▸ e24)
    have hb2_0 : b₂ ≠ d₀.fst := fun heq ↦ by subst heq; omega
    have hb2_a1 : b₂ ≠ a₁ := fun heq ↦
      h.no_43343_cycle (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨hb1_2.symm, ha1_2.symm, hne.symm, hv4_2⟩, ⟨ha1_b1.symm, hb1_0, hb1_4⟩,
          ⟨ha1_0, ha1_4⟩, hv4_0⟩)
        eb12.symm (heq ▸ eb21.symm) ea10 e04 e24.symm hv2_deg db1 da1 hv1_deg dv4
    have ha2_b2 : a₂ ≠ b₂ := fun heq ↦
      h.no_333_path ha1_b1 ea21.symm (heq ▸ eb21) da1 da2 db1
    have hnd7 : [a₂, a₁, d₀.fst, v₄, u₂, b₁, b₂].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨ha2_1, ha2_0, ha2_4, ha2_2, ha2_b1, ha2_b2⟩,
        ⟨ha1_0, ha1_4, ha1_2, ha1_b1, hb2_a1.symm⟩,
        ⟨hv4_0, hne, hb1_0.symm, hb2_0.symm⟩,
        ⟨hv4_2.symm, hb1_4.symm, hb2_4.symm⟩, ⟨hb1_2.symm, hb2_2.symm⟩, hb2_1.symm⟩
    exact h.no_3343433_path hnd7 ea21 ea10 e04 e24.symm eb12.symm eb21.symm
      da2 da1 hv1_deg dv4 hv2_deg db1 db2
  · rw [hv2_eq] at hne hv2_deg hvw₂ hl2_inc
    have hu12 : G.degree u₁ = 3 ∨ G.degree u₂ = 3 := by
      have d0 : G.degree d₀.fst ≠ 3 := by omega
      have du3 : G.degree u₃ ≠ 3 := by omega
      by_contra hnone; push Not at hnone
      simp [d0, hnone.1, hnone.2, du3] at h3cnt
    rcases hu12 with du1 | du2
    · have hnd_l : [d₀.fst, u₃, u₂, u₁].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨hnd_pts.2.2.1, hnd_pts.2.1, hnd_pts.1⟩,
          ⟨hnd_pts.2.2.2.2.2.symm, hnd_pts.2.2.2.2.1.symm⟩, hnd_pts.2.2.2.1.symm⟩
      exact lemma47_adj_case h hρ hf hnd_l e30.symm e23.symm e12.symm e01.symm
        (by rw [Sym2.eq_swap]; exact es30) (by rw [Sym2.eq_swap]; exact es23) es01
        du1 hvw₁ hvw₂ hl1_ne hl2_ne hl1_inc hl2_inc hl1 hl2
    · have hnd_r : [u₃, d₀.fst, u₁, u₂].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨hnd_pts.2.2.1.symm, hnd_pts.2.2.2.2.1.symm, hnd_pts.2.2.2.2.2.symm⟩,
          ⟨hnd_pts.1, hnd_pts.2.1⟩, hnd_pts.2.2.2.1⟩
      exact lemma47_adj_case h hρ hf hnd_r e30 e01 e12 e23
        es30 es01 (by rw [Sym2.eq_swap]; exact es23) du2 hvw₂ hvw₁ hl2_ne hl1_ne
        hl2_inc hl1_inc hl2 hl1

end Lemma47

end Papers.arxiv_2201_12028

