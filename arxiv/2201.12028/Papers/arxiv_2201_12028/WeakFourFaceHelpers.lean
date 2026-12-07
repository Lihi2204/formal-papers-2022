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

public import Papers.arxiv_2201_12028.FaceIntersections
public import Papers.arxiv_2201_12028.Fig9GadgetsB

/-!
# `(4, 4, 4, 4)`-Face Helpers for Lemma 4.8

Shared facial-cycle, `3`-vertex uniqueness, light-face extraction, and graph-inclusion helpers used
across the configuration cases of Lemma 4.8 of Zhou–Zhu under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2201_12028.IsMinimalCounterexample.three_vertex_unique_fourFace`: a `3`-vertex
  cannot be incident to two distinct `4`-faces in a minimal counterexample.
* `Papers.arxiv_2201_12028.typeT_cycle_at`, `Papers.arxiv_2201_12028.typeF_cycle_at`,
  `Papers.arxiv_2201_12028.light_faces_ne_on_4444`,
  `Papers.arxiv_2201_12028.typeF_y_not_on_4444`,
  `Papers.arxiv_2201_12028.weak_light_face_info`: light `4`-face extraction helpers.
* `Papers.arxiv_2201_12028.fig9aBaseGraph_le_of`,
  `Papers.arxiv_2201_12028.fig9bBaseGraph_le_of`: fast base-graph inclusion lemmas.

## Source correspondence

Supports Lemma 4.8 in `2021-10-16.tex`:
* Lines 789–825 and Figures `1.png`–`3.png`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_12028

open SimpleGraph Equiv

section Helpers

lemma nodup4_pts {α : Type*} {a b c d : α} (h : [a, b, c, d].Nodup) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at h
  tauto

lemma ne_of_deg_ne_wf {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} (h : G.degree u ≠ G.degree v) : u ≠ v :=
  fun heq ↦ h (congrArg (fun x ↦ G.degree x) heq)

lemma symm_adj_imp_wf {k : ℕ} {H : SimpleGraph (Fin k)} {P : Fin k → Fin k → Prop}
    (hsymm : ∀ u v, P u v → P v u)
    (hlt : ∀ u v : Fin k, u < v → H.Adj u v → P u v)
    (u v : Fin k) (huv : H.Adj u v) : P u v := by
  rcases lt_trichotomy u v with hlt' | rfl | hgt
  · exact hlt u v hlt' huv
  · exact False.elim (H.loopless.irrefl _ huv)
  · exact hsymm v u (hlt v u hgt huv.symm)

lemma adj_iff_of_lt_wf {V : Type*} {G : SimpleGraph V} {k : ℕ} {φ : Fin k → V}
    {H : SimpleGraph (Fin k)}
    (hlt : ∀ i j : Fin k, i < j → (G.Adj (φ i) (φ j) ↔ H.Adj i j))
    (i j : Fin k) : G.Adj (φ i) (φ j) ↔ H.Adj i j := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact hlt i j hij
  · simp
  · simpa only [adj_comm] using hlt j i hij

lemma fourFace_edges_disjoint_wf {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) {f₁ f₂ : RotationFace G ρ} (hne : f₁ ≠ f₂)
    (hf₁ : rotationFaceDegree G ρ f₁ = 4) (hf₂ : rotationFaceDegree G ρ f₂ = 4) {e : Sym2 V}
    (he1 : e ∈ rotationFaceEdges G ρ f₁) (he2 : e ∈ rotationFaceEdges G ρ f₂) : False := by
  obtain ⟨d₁, hd₁, rfl⟩ := (mem_rotationFaceEdges_iff G ρ).mp he1
  obtain ⟨d₂, hd₂, hsym⟩ := (mem_rotationFaceEdges_iff G ρ).mp he2
  exact disjoint_faceEdges_of_fourFace hρ h.three_le_degree h.cliqueFree h.hasNoNormAdjFourCycle
    hne hf₁ hf₂ hd₁ hd₂ hsym.symm

/-- In a minimal counterexample, a `3`-vertex cannot be incident to two distinct `4`-faces. -/
theorem IsMinimalCounterexample.three_vertex_unique_fourFace {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : ℕ} (h : IsMinimalCounterexample G a b)
    {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ) {v : V} (hv : G.degree v = 3)
    {f₁ f₂ : RotationFace G ρ} (hf₁ : rotationFaceDegree G ρ f₁ = 4)
    (hf₂ : rotationFaceDegree G ρ f₂ = 4) (hi₁ : FaceIncident G ρ v f₁)
    (hi₂ : FaceIncident G ρ v f₂) : f₁ = f₂ := by
  classical
  by_contra hne
  have hmin2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by have := h.three_le_degree u; omega
  obtain ⟨_, a₁, _, a₃, _, _, hnd₁, e0a1, _, _, e3a0, _, _, _, esa1, esa3, _⟩ :=
    fourFace_cycle_at hρ hmin2 hf₁ hi₁
  obtain ⟨_, b₁, _, b₃, _, _, hnd₂, e0b1, _, _, e3b0, _, _, _, esb1, esb3, _⟩ :=
    fourFace_cycle_at hρ hmin2 hf₂ hi₂
  have ha13 := (nodup4_pts hnd₁).2.2.2.2.1
  have hb13 := (nodup4_pts hnd₂).2.2.2.2.1
  have h11 : a₁ ≠ b₁ := fun heq ↦
    fourFace_edges_disjoint_wf h hρ hne hf₁ hf₂ esa1 (heq ▸ esb1)
  have h13 : a₁ ≠ b₃ := fun heq ↦
    fourFace_edges_disjoint_wf h hρ hne hf₁ hf₂ esa1 (heq ▸ by rw [Sym2.eq_swap]; exact esb3)
  have h31 : a₃ ≠ b₁ := fun heq ↦
    fourFace_edges_disjoint_wf h hρ hne hf₁ hf₂ (by rw [Sym2.eq_swap]; exact esa3) (heq ▸ esb1)
  have h33 : a₃ ≠ b₃ := fun heq ↦
    fourFace_edges_disjoint_wf h hρ hne hf₁ hf₂ esa3 (heq ▸ esb3)
  have hsub : ({a₁, a₃, b₁, b₃} : Finset V) ⊆ G.neighborFinset v := by
    intro w hw
    rcases by simpa using hw with rfl | rfl | rfl | rfl
    · exact (G.mem_neighborFinset v _).mpr e0a1
    · exact (G.mem_neighborFinset v _).mpr e3a0.symm
    · exact (G.mem_neighborFinset v _).mpr e0b1
    · exact (G.mem_neighborFinset v _).mpr e3b0.symm
  have hcard : ({a₁, a₃, b₁, b₃} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [ha13, h11, h13]),
      Finset.card_insert_of_notMem (by simp [h31, h33]), Finset.card_pair hb13]
  have hle := (Finset.card_le_card hsub).trans_eq (G.card_neighborFinset_eq_degree v)
  omega

lemma three_ne_of_diff_fourFace {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) {f₁ f₂ : RotationFace G ρ} (hne : f₁ ≠ f₂)
    (hf₁ : rotationFaceDegree G ρ f₁ = 4) (hf₂ : rotationFaceDegree G ρ f₂ = 4) {u v : V}
    (du : G.degree u = 3) (hiu : FaceIncident G ρ u f₁) (hiv : FaceIncident G ρ v f₂) :
    u ≠ v :=
  fun heq ↦ hne (h.three_vertex_unique_fourFace hρ du hf₁ hf₂ hiu (heq ▸ hiv))

lemma mem_degree_four_neighbors {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v w₁ w₂ w₃ w₄ : V} (hv : G.degree v = 4)
    (hnd : [w₁, w₂, w₃, w₄].Nodup) (ha₁ : G.Adj v w₁) (ha₂ : G.Adj v w₂)
    (ha₃ : G.Adj v w₃) (ha₄ : G.Adj v w₄) {z : V} (hz : G.Adj v z) :
    z = w₁ ∨ z = w₂ ∨ z = w₃ ∨ z = w₄ := by
  classical
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := nodup4_pts hnd
  have hsub : ({w₁, w₂, w₃, w₄} : Finset V) ⊆ G.neighborFinset v := by
    intro u hu
    rcases by simpa using hu with rfl | rfl | rfl | rfl <;>
      exact (G.mem_neighborFinset v _).mpr (by assumption)
  have hcard : ({w₁, w₂, w₃, w₄} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]
  have heq : ({w₁, w₂, w₃, w₄} : Finset V) = G.neighborFinset v :=
    Finset.eq_of_subset_of_card_le hsub
      (by rw [G.card_neighborFinset_eq_degree, hv, hcard])
  have hzmem : z ∈ ({w₁, w₂, w₃, w₄} : Finset V) :=
    heq ▸ (G.mem_neighborFinset v z).mpr hz
  simpa using hzmem

lemma not_adj_of_four_nbrs {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v w₁ w₂ w₃ w₄ z : V} (hv : G.degree v = 4)
    (hnd : [w₁, w₂, w₃, w₄].Nodup) (ha₁ : G.Adj v w₁) (ha₂ : G.Adj v w₂)
    (ha₃ : G.Adj v w₃) (ha₄ : G.Adj v w₄) (h1 : z ≠ w₁) (h2 : z ≠ w₂)
    (h3 : z ≠ w₃) (h4 : z ≠ w₄) : ¬ G.Adj v z := fun hz ↦ by
  rcases mem_degree_four_neighbors hv hnd ha₁ ha₂ ha₃ ha₄ hz with rfl | rfl | rfl | rfl
  exacts [h1 rfl, h2 rfl, h3 rfl, h4 rfl]

lemma one_le_deg_of_adj_wf {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {v u : V} (hu : H.Adj v u) : 1 ≤ H.degree v := by
  rw [← H.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨u, (H.mem_neighborFinset v u).mpr hu⟩

lemma two_le_deg_of_adj_wf {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {v u₁ u₂ : V} (hne : u₁ ≠ u₂)
    (h1 : H.Adj v u₁) (h2 : H.Adj v u₂) : 2 ≤ H.degree v := by
  classical
  rw [← H.card_neighborFinset_eq_degree, ← Finset.card_pair hne]
  exact Finset.card_le_card fun w hw ↦ by
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact (H.mem_neighborFinset v _).mpr h1
    · rw [Finset.mem_singleton.mp hw']; exact (H.mem_neighborFinset v _).mpr h2

lemma three_le_deg_of_adj_wf {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {v u₁ u₂ u₃ : V} (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (h1 : H.Adj v u₁) (h2 : H.Adj v u₂) (h3 : H.Adj v u₃) : 3 ≤ H.degree v := by
  classical
  rw [← H.card_neighborFinset_eq_degree]
  have hsub : ({u₁, u₂, u₃} : Finset V) ⊆ H.neighborFinset v := fun w hw ↦ by
    rcases by simpa using hw with rfl | rfl | rfl <;>
      exact (H.mem_neighborFinset v _).mpr (by assumption)
  have hcard : ({u₁, u₂, u₃} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  exact hcard ▸ Finset.card_le_card hsub

lemma four_le_deg_of_adj_wf {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {v u₁ u₂ u₃ u₄ : V}
    (hnd : [u₁, u₂, u₃, u₄].Nodup) (h1 : H.Adj v u₁) (h2 : H.Adj v u₂)
    (h3 : H.Adj v u₃) (h4 : H.Adj v u₄) : 4 ≤ H.degree v := by
  classical
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := nodup4_pts hnd
  rw [← H.card_neighborFinset_eq_degree]
  have hsub : ({u₁, u₂, u₃, u₄} : Finset V) ⊆ H.neighborFinset v := fun w hw ↦ by
    rcases by simpa using hw with rfl | rfl | rfl | rfl <;>
      exact (H.mem_neighborFinset v _).mpr (by assumption)
  have hcard : ({u₁, u₂, u₃, u₄} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]
  exact hcard ▸ Finset.card_le_card hsub

lemma card_filter_le_one_of_two_ext_nbrs {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {φ : Fin k → V} (hinj : Function.Injective φ)
    {H : SimpleGraph (Fin k)} [DecidableRel H.Adj]
    (hadj : ∀ i j, G.Adj (φ i) (φ j) ↔ H.Adj i j)
    (T : Finset (Fin k)) {i : Fin k} (di : G.degree (φ i) = 3)
    {u₁ u₂ : V} (hne : u₁ ≠ u₂) (e1 : G.Adj (φ i) u₁) (e2 : G.Adj (φ i) u₂)
    (hout1 : ∀ t ∈ T, φ t ≠ u₁) (hout2 : ∀ t ∈ T, φ t ≠ u₂) :
    (Finset.univ.filter fun t : Fin k ↦ t ∈ T ∧ H.Adj t i).card ≤ 1 := by
  classical
  by_contra hgt
  let S := Finset.univ.filter fun t : Fin k ↦ t ∈ T ∧ H.Adj t i
  have h2 : 2 ≤ S.card := Nat.lt_of_not_ge hgt
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq h2
  obtain ⟨t₁, t₂, ht12, hAeq⟩ := Finset.card_eq_two.mp hAcard
  have hmem1 := Finset.mem_filter.mp (hAsub (hAeq ▸ Finset.mem_insert_self t₁ {t₂}))
  have hmem2 := Finset.mem_filter.mp (hAsub (hAeq ▸ Finset.mem_insert_of_mem
    (Finset.mem_singleton_self t₂)))
  have hsub : ({u₁, u₂, φ t₁, φ t₂} : Finset V) ⊆ G.neighborFinset (φ i) := by
    intro w hw
    rcases by simpa using hw with rfl | rfl | rfl | rfl
    · exact (G.mem_neighborFinset _ _).mpr e1
    · exact (G.mem_neighborFinset _ _).mpr e2
    · exact (G.mem_neighborFinset _ _).mpr ((hadj t₁ i).mpr hmem1.2.2).symm
    · exact (G.mem_neighborFinset _ _).mpr ((hadj t₂ i).mpr hmem2.2.2).symm
  have hcard : ({u₁, u₂, φ t₁, φ t₂} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hne, (hout1 t₁ hmem1.2.1).symm,
        (hout1 t₂ hmem2.2.1).symm]),
      Finset.card_insert_of_notMem (by simp [(hout2 t₁ hmem1.2.1).symm,
        (hout2 t₂ hmem2.2.1).symm]),
      Finset.card_pair (hinj.ne ht12)]
  have hle := (Finset.card_le_card hsub).trans_eq (G.card_neighborFinset_eq_degree (φ i))
  omega

lemma normAdjFourCycle_nodup6_contra_wf {V : Type*} {G : SimpleGraph V}
    (h4 : G.HasNoNormAdjFourCycle) {a b x y c d : V} (hnd : [a, b, x, y, c, d].Nodup)
    (e_ab : G.Adj a b) (e_bx : G.Adj b x) (e_xy : G.Adj x y) (e_ya : G.Adj y a)
    (e_bc : G.Adj b c) (e_cd : G.Adj c d) (e_da : G.Adj d a) : False := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnd
  rcases hnd with ⟨⟨hab, hax, hay, hac, had⟩, ⟨hbx, hby, hbc, hbd⟩,
    ⟨hxy, hxc, hxd⟩, ⟨hyc, hyd⟩, hcd⟩
  exact normAdjFourCycle_disjoint_opp_contra h4 hab hax hay hbx hby hxy hac had hbc hbd hcd
    hxc hxd hyc hyd e_ab e_bx e_xy e_ya e_bc e_cd e_da

/-- Fast inclusion criterion for `fig9aBaseGraph`. -/
lemma fig9aBaseGraph_le_of {H : SimpleGraph (Fin 9)}
    (h01 : H.Adj 0 1) (h21 : H.Adj 2 1) (h18 : H.Adj 1 8) (h34 : H.Adj 3 4)
    (h54 : H.Adj 5 4) (h48 : H.Adj 4 8) (h68 : H.Adj 6 8) (h78 : H.Adj 7 8) :
    fig9aBaseGraph ≤ H := fun u v huv ↦ by
  rw [fig9aBaseGraph_adj] at huv
  rcases huv with h | h | h | h | h | h | h | h <;>
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [h01, h01.symm, h21, h21.symm, h18, h18.symm, h34, h34.symm,
    h54, h54.symm, h48, h48.symm, h68, h68.symm, h78, h78.symm]

/-- Fast inclusion criterion for `fig9bBaseGraph`. -/
lemma fig9bBaseGraph_le_of {H : SimpleGraph (Fin 10)}
    (h03 : H.Adj 0 3) (h05 : H.Adj 0 5) (h37 : H.Adj 3 7) (h57 : H.Adj 5 7)
    (h31 : H.Adj 3 1) (h32 : H.Adj 3 2) (h54 : H.Adj 5 4) (h56 : H.Adj 5 6)
    (h78 : H.Adj 7 8) (h89 : H.Adj 8 9) :
    fig9bBaseGraph ≤ H := fun u v huv ↦ by
  rw [fig9bBaseGraph_adj] at huv
  rcases huv with h | h | h | h | h | h | h | h | h | h <;>
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [h03, h03.symm, h05, h05.symm, h37, h37.symm, h57, h57.symm, h31, h31.symm,
    h32, h32.symm, h54, h54.symm, h56, h56.symm, h78, h78.symm, h89, h89.symm]

/-- Extract the cyclic vertices `(a, c, b)` of a `(4, 3, 5, 3)`-face at a `4`-vertex `v`. -/
theorem typeT_cycle_at {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (hmin2 : ∀ u : V, 2 ≤ G.degree u) {v : V} (hv : G.degree v = 4) {l : RotationFace G ρ}
    (hl : IsFourThreeFiveThreeFace G ρ l) (hinc : FaceIncident G ρ v l) :
    ∃ a c b : V,
      [v, a, c, b].Nodup ∧
      G.Adj v a ∧ G.Adj a c ∧ G.Adj c b ∧ G.Adj b v ∧
      G.degree a = 3 ∧ G.degree c = 5 ∧ G.degree b = 3 ∧
      FaceIncident G ρ a l ∧ FaceIncident G ρ b l ∧
      s(v, a) ∈ rotationFaceEdges G ρ l ∧ s(v, b) ∈ rotationFaceEdges G ρ l := by
  have hl' := isFourFaceDeg_iff.mp (isFourThreeFiveThreeFace_iff.mp hl)
  obtain ⟨d₀, x₁, x₂, x₃, hd₀, rfl, hnd, e01, e12, e23, e30, hx1, hx2, hx3, es01, es30, _⟩ :=
    fourFace_cycle_at hρ hmin2 hl'.1 hinc
  obtain rfl : rotationFaceOf G ρ d₀ = l := (mem_rotationFaceDarts_iff G ρ).mp hd₀
  have hdarts := (fourFace_spec hρ hmin2 hl'.1).2.2.2.2.2.2.2.2.2.2.2
  have hx1_inc : FaceIncident G ρ x₁ (rotationFaceOf G ρ d₀) :=
    faceIncident_iff.mpr ⟨rotationFacePerm G ρ d₀, by rw [hdarts]; simp, hx1.symm⟩
  have hx3_inc : FaceIncident G ρ x₃ (rotationFaceOf G ρ d₀) :=
    faceIncident_iff.mpr
      ⟨rotationFacePerm G ρ (rotationFacePerm G ρ (rotationFacePerm G ρ d₀)),
        by rw [hdarts]; simp, hx3.symm⟩
  have hd := fourFace_deg_at hρ hmin2 hl'.1 (isFourThreeFiveThreeFace_iff.mp hl)
  rw [← hx1, ← hx2, ← hx3] at hd
  rcases hd with ⟨_, h1, h2, h3⟩ | ⟨_, h3, h2, h1⟩ | ⟨_, _, _, h0⟩ | ⟨_, h0, _, _⟩ |
      ⟨_, _, h0, _⟩ | ⟨_, _, h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, _, _, h0⟩
  · exact ⟨x₁, x₂, x₃, hnd, e01, e12, e23, e30, h1, h2, h3, hx1_inc, hx3_inc,
      es01, by rw [Sym2.eq_swap]; exact es30⟩
  · exact ⟨x₁, x₂, x₃, hnd, e01, e12, e23, e30, h1, h2, h3, hx1_inc, hx3_inc,
      es01, by rw [Sym2.eq_swap]; exact es30⟩
  all_goals exact absurd (hv.symm.trans h0) (by decide)

/-- Extract the cyclic vertices `(y₁, y₂, y₃)` of a light `4`-face that is not `(4, 3, 5, 3)`
at a `4`-vertex `v`. -/
theorem typeF_cycle_at {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (hmin2 : ∀ u : V, 2 ≤ G.degree u) {v : V} (hv : G.degree v = 4) {l : RotationFace G ρ}
    (hl : IsLightFourFace G ρ l) (hnT : ¬ IsFourThreeFiveThreeFace G ρ l)
    (hinc : FaceIncident G ρ v l) :
    ∃ y₁ y₂ y₃ : V,
      [v, y₁, y₂, y₃].Nodup ∧
      G.Adj v y₁ ∧ G.Adj y₁ y₂ ∧ G.Adj y₂ y₃ ∧ G.Adj y₃ v ∧
      4 ≤ G.degree y₁ ∧ G.degree y₂ = 3 ∧ G.degree y₃ = 3 ∧
      FaceIncident G ρ y₁ l ∧ FaceIncident G ρ y₂ l ∧ FaceIncident G ρ y₃ l ∧
      s(v, y₁) ∈ rotationFaceEdges G ρ l ∧ s(v, y₃) ∈ rotationFaceEdges G ρ l := by
  have hl_deg : rotationFaceDegree G ρ l = 4 :=
    (faceThreeVertexCount_eq_two_of_isLightFourFace hρ hmin2 hl).1
  obtain ⟨d₀, x₁, x₂, x₃, hd₀, rfl, hnd, e01, e12, e23, e30, hx1, hx2, hx3, es01, es30, _⟩ :=
    fourFace_cycle_at hρ hmin2 hl_deg hinc
  obtain rfl : rotationFaceOf G ρ d₀ = l := (mem_rotationFaceDarts_iff G ρ).mp hd₀
  have hdarts := (fourFace_spec hρ hmin2 hl_deg).2.2.2.2.2.2.2.2.2.2.2
  have hx1_inc : FaceIncident G ρ x₁ (rotationFaceOf G ρ d₀) :=
    faceIncident_iff.mpr ⟨rotationFacePerm G ρ d₀, by rw [hdarts]; simp, hx1.symm⟩
  have hx2_inc : FaceIncident G ρ x₂ (rotationFaceOf G ρ d₀) :=
    faceIncident_iff.mpr ⟨rotationFacePerm G ρ (rotationFacePerm G ρ d₀),
      by rw [hdarts]; simp, hx2.symm⟩
  have hx3_inc : FaceIncident G ρ x₃ (rotationFaceOf G ρ d₀) :=
    faceIncident_iff.mpr
      ⟨rotationFacePerm G ρ (rotationFacePerm G ρ (rotationFacePerm G ρ d₀)),
        by rw [hdarts]; simp, hx3.symm⟩
  have hnd_rev : [d₀.fst, x₃, x₂, x₁].Nodup := by
    obtain ⟨n01, n02, n03, n12, n13, n23⟩ := nodup4_pts hnd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨n03, n02, n01⟩, ⟨n23.symm, n13.symm⟩, n12.symm⟩
  rcases isLightFourFace_iff.mp hl with hl4433 | hl4533 | hl4353
  · have hd := fourFace_deg_at hρ hmin2 hl_deg (isFourFourThreeThreeFace_iff.mp hl4433)
    rw [← hx1, ← hx2, ← hx3] at hd
    rcases hd with ⟨h0, h1, h2, h3⟩ | ⟨h0, h3, h2, h1⟩ | ⟨h1, h2, h3, h0⟩ | ⟨h1, h0, h3, h2⟩ |
        ⟨h2, h3, h0, h1⟩ | ⟨h2, h1, h0, h3⟩ | ⟨h3, h0, h1, h2⟩ | ⟨h3, h2, h1, h0⟩
    · exact ⟨x₁, x₂, x₃, hnd, e01, e12, e23, e30, by omega, h2, h3, hx1_inc, hx2_inc, hx3_inc,
        es01, by rw [Sym2.eq_swap]; exact es30⟩
    · exact ⟨x₃, x₂, x₁, hnd_rev, e30.symm, e23.symm, e12.symm, e01.symm, by omega, h2, h1,
        hx3_inc, hx2_inc, hx1_inc, by rw [Sym2.eq_swap]; exact es30, es01⟩
    · exact absurd (hv.symm.trans h0) (by decide)
    · exact ⟨x₁, x₂, x₃, hnd, e01, e12, e23, e30, by omega, h2, h3, hx1_inc, hx2_inc, hx3_inc,
        es01, by rw [Sym2.eq_swap]; exact es30⟩
    · exact absurd (hv.symm.trans h0) (by decide)
    · exact absurd (hv.symm.trans h0) (by decide)
    · exact ⟨x₃, x₂, x₁, hnd_rev, e30.symm, e23.symm, e12.symm, e01.symm, by omega, h2, h1,
        hx3_inc, hx2_inc, hx1_inc, by rw [Sym2.eq_swap]; exact es30, es01⟩
    · exact absurd (hv.symm.trans h0) (by decide)
  · have hd := fourFace_deg_at hρ hmin2 hl_deg (isFourFiveThreeThreeFace_iff.mp hl4533)
    rw [← hx1, ← hx2, ← hx3] at hd
    rcases hd with ⟨_, h1, h2, h3⟩ | ⟨_, h3, h2, h1⟩ | ⟨_, _, _, h0⟩ | ⟨_, h0, _, _⟩ |
        ⟨_, _, h0, _⟩ | ⟨_, _, h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, _, _, h0⟩
    · exact ⟨x₁, x₂, x₃, hnd, e01, e12, e23, e30, by omega, h2, h3, hx1_inc, hx2_inc, hx3_inc,
        es01, by rw [Sym2.eq_swap]; exact es30⟩
    · exact ⟨x₃, x₂, x₁, hnd_rev, e30.symm, e23.symm, e12.symm, e01.symm, by omega, h2, h1,
        hx3_inc, hx2_inc, hx1_inc, by rw [Sym2.eq_swap]; exact es30, es01⟩
    all_goals exact absurd (hv.symm.trans h0) (by decide)
  · exact absurd hl4353 hnT

private lemma lightFourFace_two_fourVertices_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (hmin2 : ∀ u : V, 2 ≤ G.degree u) {l : RotationFace G ρ} (hl : IsLightFourFace G ρ l)
    {u w : V} (huw : u ≠ w) (du : G.degree u = 4) (dw : G.degree w = 4)
    (hiu : FaceIncident G ρ u l) (hiw : FaceIncident G ρ w l) :
    G.Adj u w ∧ s(u, w) ∈ rotationFaceEdges G ρ l := by
  obtain ⟨d₀, hd₀, rfl⟩ := faceIncident_iff.mp hiu
  obtain rfl : rotationFaceOf G ρ d₀ = l := (mem_rotationFaceDarts_iff G ρ).mp hd₀
  obtain ⟨dw', hdw', hdw_fst⟩ := faceIncident_iff.mp hiw
  have hl_deg := (faceThreeVertexCount_eq_two_of_isLightFourFace hρ hmin2 hl).1
  obtain ⟨_, h01, _, _, h30, _, _, _, _, _, _, hdarts⟩ := fourFace_spec hρ hmin2 hl_deg
  rw [hdarts] at hdw'
  rcases isLightFourFace_iff.mp hl with hl4433 | hl4533 | hl4353
  · have hd := fourFace_deg_at hρ hmin2 hl_deg (isFourFourThreeThreeFace_iff.mp hl4433)
    rcases by simpa only [Finset.mem_insert, Finset.mem_singleton] using hdw' with
      rfl | rfl | rfl | rfl
    · exact absurd hdw_fst huw
    · have dw' : G.degree (rotationFacePerm G ρ d₀).fst = 4 :=
        hdw_fst ▸ dw
      rcases hd with ⟨_, _, _, _⟩ | ⟨_, _, _, h1⟩ | ⟨_, _, _, h0⟩ | ⟨_, _, _, _⟩ |
          ⟨_, _, h0, _⟩ | ⟨_, _, h0, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, _, h0⟩
      · rw [← hdw_fst, ← h01]
        exact ⟨d₀.adj, (mem_rotationFaceEdges_iff G ρ).mpr ⟨d₀, hd₀, rfl⟩⟩
      · exact absurd (dw'.symm.trans h1) (by decide)
      · exact absurd (du.symm.trans h0) (by decide)
      · rw [← hdw_fst, ← h01]
        exact ⟨d₀.adj, (mem_rotationFaceEdges_iff G ρ).mpr ⟨d₀, hd₀, rfl⟩⟩
      · exact absurd (du.symm.trans h0) (by decide)
      · exact absurd (du.symm.trans h0) (by decide)
      · exact absurd (dw'.symm.trans h1) (by decide)
      · exact absurd (du.symm.trans h0) (by decide)
    · have dw' : G.degree (rotationFacePerm G ρ (rotationFacePerm G ρ d₀)).fst = 4 :=
        hdw_fst ▸ dw
      rcases hd with ⟨_, _, h2, _⟩ | ⟨_, _, h2, _⟩ | ⟨_, _, _, h0⟩ | ⟨_, _, _, h2⟩ |
          ⟨_, _, h0, _⟩ | ⟨_, _, h0, _⟩ | ⟨_, _, _, h2⟩ | ⟨_, _, _, h0⟩
      · exact absurd (dw'.symm.trans h2) (by decide)
      · exact absurd (dw'.symm.trans h2) (by decide)
      · exact absurd (du.symm.trans h0) (by decide)
      · exact absurd (dw'.symm.trans h2) (by decide)
      · exact absurd (du.symm.trans h0) (by decide)
      · exact absurd (du.symm.trans h0) (by decide)
      · exact absurd (dw'.symm.trans h2) (by decide)
      · exact absurd (du.symm.trans h0) (by decide)
    · have dw' : G.degree (rotationFacePerm G ρ (rotationFacePerm G ρ
          (rotationFacePerm G ρ d₀))).fst = 4 := hdw_fst ▸ dw
      rcases hd with ⟨_, _, _, h3⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, h0⟩ | ⟨_, _, h3, _⟩ |
          ⟨_, _, h0, _⟩ | ⟨_, _, h0, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, h0⟩
      · exact absurd (dw'.symm.trans h3) (by decide)
      · rw [← hdw_fst, ← h30]
        exact ⟨(rotationFacePerm G ρ (rotationFacePerm G ρ
          (rotationFacePerm G ρ d₀))).adj.symm,
          (mem_rotationFaceEdges_iff G ρ).mpr ⟨_, by rw [hdarts]; simp, Sym2.eq_swap⟩⟩
      · exact absurd (du.symm.trans h0) (by decide)
      · exact absurd (dw'.symm.trans h3) (by decide)
      · exact absurd (du.symm.trans h0) (by decide)
      · exact absurd (du.symm.trans h0) (by decide)
      · rw [← hdw_fst, ← h30]
        exact ⟨(rotationFacePerm G ρ (rotationFacePerm G ρ
          (rotationFacePerm G ρ d₀))).adj.symm,
          (mem_rotationFaceEdges_iff G ρ).mpr ⟨_, by rw [hdarts]; simp, Sym2.eq_swap⟩⟩
      · exact absurd (du.symm.trans h0) (by decide)
  · have hd := fourFace_deg_at hρ hmin2 hl_deg (isFourFiveThreeThreeFace_iff.mp hl4533)
    rcases by simpa only [Finset.mem_insert, Finset.mem_singleton] using hdw' with
      rfl | rfl | rfl | rfl
    · exact absurd hdw_fst huw
    · have dw' : G.degree (rotationFacePerm G ρ d₀).fst = 4 :=
        hdw_fst ▸ dw
      rcases hd with ⟨_, h1, _, _⟩ | ⟨_, _, _, h1⟩ | ⟨_, _, _, h0⟩ | ⟨_, h0, _, _⟩ |
          ⟨_, _, h0, _⟩ | ⟨_, _, h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, _, _, h0⟩
      · exact absurd (dw'.symm.trans h1) (by decide)
      · exact absurd (dw'.symm.trans h1) (by decide)
      all_goals exact absurd (du.symm.trans h0) (by decide)
    · have dw' : G.degree (rotationFacePerm G ρ (rotationFacePerm G ρ d₀)).fst = 4 :=
        hdw_fst ▸ dw
      rcases hd with ⟨_, _, h2, _⟩ | ⟨_, _, h2, _⟩ | ⟨_, _, _, h0⟩ | ⟨_, h0, _, _⟩ |
          ⟨_, _, h0, _⟩ | ⟨_, _, h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, _, _, h0⟩
      · exact absurd (dw'.symm.trans h2) (by decide)
      · exact absurd (dw'.symm.trans h2) (by decide)
      all_goals exact absurd (du.symm.trans h0) (by decide)
    · have dw' : G.degree (rotationFacePerm G ρ (rotationFacePerm G ρ
          (rotationFacePerm G ρ d₀))).fst = 4 := hdw_fst ▸ dw
      rcases hd with ⟨_, _, _, h3⟩ | ⟨_, h3, _, _⟩ | ⟨_, _, _, h0⟩ | ⟨_, h0, _, _⟩ |
          ⟨_, _, h0, _⟩ | ⟨_, _, h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, _, _, h0⟩
      · exact absurd (dw'.symm.trans h3) (by decide)
      · exact absurd (dw'.symm.trans h3) (by decide)
      all_goals exact absurd (du.symm.trans h0) (by decide)
  · have hd := fourFace_deg_at hρ hmin2 hl_deg (isFourThreeFiveThreeFace_iff.mp hl4353)
    rcases by simpa only [Finset.mem_insert, Finset.mem_singleton] using hdw' with
      rfl | rfl | rfl | rfl
    · exact absurd hdw_fst huw
    · have dw' : G.degree (rotationFacePerm G ρ d₀).fst = 4 :=
        hdw_fst ▸ dw
      rcases hd with ⟨_, h1, _, _⟩ | ⟨_, _, _, h1⟩ | ⟨_, _, _, h0⟩ | ⟨_, h0, _, _⟩ |
          ⟨_, _, h0, _⟩ | ⟨_, _, h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, _, _, h0⟩
      · exact absurd (dw'.symm.trans h1) (by decide)
      · exact absurd (dw'.symm.trans h1) (by decide)
      all_goals exact absurd (du.symm.trans h0) (by decide)
    · have dw' : G.degree (rotationFacePerm G ρ (rotationFacePerm G ρ d₀)).fst = 4 :=
        hdw_fst ▸ dw
      rcases hd with ⟨_, _, h2, _⟩ | ⟨_, _, h2, _⟩ | ⟨_, _, _, h0⟩ | ⟨_, h0, _, _⟩ |
          ⟨_, _, h0, _⟩ | ⟨_, _, h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, _, _, h0⟩
      · exact absurd (dw'.symm.trans h2) (by decide)
      · exact absurd (dw'.symm.trans h2) (by decide)
      all_goals exact absurd (du.symm.trans h0) (by decide)
    · have dw' : G.degree (rotationFacePerm G ρ (rotationFacePerm G ρ
          (rotationFacePerm G ρ d₀))).fst = 4 := hdw_fst ▸ dw
      rcases hd with ⟨_, _, _, h3⟩ | ⟨_, h3, _, _⟩ | ⟨_, _, _, h0⟩ | ⟨_, h0, _, _⟩ |
          ⟨_, _, h0, _⟩ | ⟨_, _, h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, _, _, h0⟩
      · exact absurd (dw'.symm.trans h3) (by decide)
      · exact absurd (dw'.symm.trans h3) (by decide)
      all_goals exact absurd (du.symm.trans h0) (by decide)

/-- Light `4`-faces incident to three consecutive `4`-vertices on a `(4, 4, 4, 4)`-face are
pairwise distinct. -/
theorem light_faces_ne_on_4444 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) {f : RotationFace G ρ} (hf : rotationFaceDegree G ρ f = 4)
    {p q r s : V} (hnd : [p, q, r, s].Nodup) (epq : G.Adj p q) (eqr : G.Adj q r)
    (espq : s(p, q) ∈ rotationFaceEdges G ρ f) (esqr : s(q, r) ∈ rotationFaceEdges G ρ f)
    (dp : G.degree p = 4) (dq : G.degree q = 4) (dr : G.degree r = 4)
    {lp lq lr : RotationFace G ρ} (hlp_ne : lp ≠ f) (hlq_ne : lq ≠ f)
    (hlp_inc : FaceIncident G ρ p lp) (hlq_inc : FaceIncident G ρ q lq)
    (hlr_inc : FaceIncident G ρ r lr) (hlp : IsLightFourFace G ρ lp)
    (hlq : IsLightFourFace G ρ lq) :
    lp ≠ lq ∧ lq ≠ lr ∧ lp ≠ lr := by
  have hmin2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by have := h.three_le_degree u; omega
  obtain ⟨hpq, hpr, _, hqr, _, _⟩ := nodup4_pts hnd
  have hlp_deg := (faceThreeVertexCount_eq_two_of_isLightFourFace hρ hmin2 hlp).1
  have hlq_deg := (faceThreeVertexCount_eq_two_of_isLightFourFace hρ hmin2 hlq).1
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hed := (lightFourFace_two_fourVertices_adj hρ hmin2 hlp hpq dp dq hlp_inc
      (heq ▸ hlq_inc)).2
    exact fourFace_edges_disjoint_wf h hρ hlp_ne.symm hf hlp_deg espq hed
  · have hed := (lightFourFace_two_fourVertices_adj hρ hmin2 hlq hqr dq dr hlq_inc
      (heq ▸ hlr_inc)).2
    exact fourFace_edges_disjoint_wf h hρ hlq_ne.symm hf hlq_deg esqr hed
  · have hadj := (lightFourFace_two_fourVertices_adj hρ hmin2 hlp hpr dp dr hlp_inc
      (heq ▸ hlr_inc)).1
    exact not_adj_of_cliqueFree_fi h.cliqueFree epq eqr hadj

/-- The `4⁺`-neighbor `y` of `u` on a non-`(4, 3, 5, 3)` light `4`-face `l` cannot lie on the
`(4, 4, 4, 4)`-face `f`. -/
theorem typeF_y_not_on_4444 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) {f l : RotationFace G ρ} (hf : rotationFaceDegree G ρ f = 4)
    (hl : rotationFaceDegree G ρ l = 4) (hne : l ≠ f)
    {u n₁ opp n₂ y : V} (huy : u ≠ y) (e1 : G.Adj u n₁) (e2 : G.Adj n₁ opp)
    (es1 : s(u, n₁) ∈ rotationFaceEdges G ρ f) (es3 : s(u, n₂) ∈ rotationFaceEdges G ρ f)
    (huy_adj : G.Adj u y) (huy_edge : s(u, y) ∈ rotationFaceEdges G ρ l) :
    y ≠ u ∧ y ≠ n₁ ∧ y ≠ opp ∧ y ≠ n₂ := by
  refine ⟨huy.symm, fun heq ↦ ?_, fun heq ↦ ?_, fun heq ↦ ?_⟩
  · exact fourFace_edges_disjoint_wf h hρ hne.symm hf hl es1 (heq ▸ huy_edge)
  · exact not_adj_of_cliqueFree_fi h.cliqueFree e1 e2 (heq ▸ huy_adj)
  · exact fourFace_edges_disjoint_wf h hρ hne.symm hf hl es3 (heq ▸ huy_edge)

/-- Extract the light `4`-face incident to a weak `4`-vertex on a `0`-`3`-vertex `4`-face. -/
theorem weak_light_face_info {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) {f : RotationFace G ρ} (h3 : faceThreeVertexCount G ρ f = 0)
    {v : V} (hw : IsWeakFourVertex G ρ v) :
    ∃ l : RotationFace G ρ, l ≠ f ∧ rotationFaceDegree G ρ l = 4 ∧
      FaceIncident G ρ v l ∧ IsLightFourFace G ρ l := by
  have hmin2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by have := h.three_le_degree u; omega
  obtain ⟨_, l, _, _, hl_inc, _, hl, _, _⟩ := isWeakFourVertex_iff.mp hw
  obtain ⟨hl_deg, hl_3⟩ := faceThreeVertexCount_eq_two_of_isLightFourFace hρ hmin2 hl
  exact ⟨l, fun heq ↦ by rw [heq, h3] at hl_3; omega, hl_deg, hl_inc, hl⟩

end Helpers

end Papers.arxiv_2201_12028
