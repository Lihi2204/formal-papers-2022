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

public import Papers.arxiv_2201_12028.DischargingRules

/-!
# Final Charges of `4`-Faces in Discharging (Section 4)

Proves local face-incidence helpers around `4`-vertices and nonnegativity of the final charge
`0 ≤ finalFaceCharge G ρ f` for every `4`-face `f` (Cases 1–3 of Section 4) in a minimal
counterexample to `arXiv:2201.12028v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2201_12028.strong_or_veryWeak_on_one_three_fourFace`: every `4`-vertex on a
  `4`-face with one `3`-vertex is strong or very weak.
* `Papers.arxiv_2201_12028.not_weak_or_veryWeak_of_two_adj_fivePlus`: a `4`-vertex with two
  adjacent `5⁺`-faces is neither weak nor very weak.
* `Papers.arxiv_2201_12028.IsMinimalCounterexample.finalFaceCharge_nonneg_of_fourFace`:
  every `4`-face has nonnegative final charge `0 ≤ finalFaceCharge G ρ f`.

## Source correspondence

Corresponds to `2021-10-16.tex`, lines 919–958 (`4`-face final
charge check, Cases 1–3).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_12028

open SimpleGraph Equiv

section FaceChargeHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma faceIncident_of_mem_darts {G : SimpleGraph V} [DecidableRel G.Adj]
    {ρ : Perm G.Dart} {f : RotationFace G ρ} {d : G.Dart} (hd : d ∈ rotationFaceDarts G ρ f) :
    FaceIncident G ρ d.fst f :=
  faceIncident_iff.mpr ⟨d, hd, rfl⟩

lemma faceIncident_snd_of_mem_darts {G : SimpleGraph V} [DecidableRel G.Adj]
    {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ) {f : RotationFace G ρ} {d : G.Dart}
    (hd : d ∈ rotationFaceDarts G ρ f) : FaceIncident G ρ d.snd f :=
  faceIncident_iff.mpr ⟨rotationFacePerm G ρ d,
    (mem_rotationFaceDarts_iff G ρ).mpr
      ((rotationFaceOf_facePerm G ρ d).trans ((mem_rotationFaceDarts_iff G ρ).mp hd)),
    rotationFacePerm_fst hρ d⟩

lemma faceIncident_symm_fst {G : SimpleGraph V} [DecidableRel G.Adj]
    {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ) (d : G.Dart) :
    FaceIncident G ρ d.fst (rotationFaceOf G ρ d.symm) :=
  faceIncident_iff.mpr ⟨rotationFacePerm G ρ d.symm,
    (mem_rotationFaceDarts_iff G ρ).mpr (rotationFaceOf_facePerm G ρ d.symm),
    by rw [rotationFacePerm_fst hρ d.symm]; rfl⟩

lemma faceIncident_symm_snd {G : SimpleGraph V} [DecidableRel G.Adj]
    {ρ : Perm G.Dart} (d : G.Dart) :
    FaceIncident G ρ d.snd (rotationFaceOf G ρ d.symm) :=
  faceIncident_iff.mpr ⟨d.symm, (mem_rotationFaceDarts_iff G ρ).mpr rfl, rfl⟩

private lemma isLightFourFace_of_normalFour_fourFace {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    {v : V} (hn : IsNormalFourVertex G ρ v) {f : RotationFace G ρ}
    (hf : rotationFaceDegree G ρ f = 4) (hinc : FaceIncident G ρ v f) :
    IsLightFourFace G ρ f := by
  have hmin2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by have := h.three_le_degree u; omega
  obtain ⟨hv4, ⟨l, hil, hl⟩, h3_5⟩ := isNormalFourVertex_iff.mp hn
  obtain ⟨hl4, _⟩ := faceThreeVertexCount_eq_two_of_isLightFourFace hρ hmin2 hl
  suffices hfeq : f = l by rw [hfeq]; exact hl
  by_contra hne
  obtain ⟨df, hdf_mem, hdf_fst⟩ := faceIncident_iff.mp hinc
  obtain ⟨dl, hdl_mem, hdl_fst⟩ := faceIncident_iff.mp hil
  have hof : rotationFaceOf G ρ df = f := (mem_rotationFaceDarts_iff G ρ).mp hdf_mem
  have hol : rotationFaceOf G ρ dl = l := (mem_rotationFaceDarts_iff G ρ).mp hdl_mem
  have hne_d : df ≠ dl := fun heq ↦ hne (hof.symm.trans (by rw [heq, hol]))
  let outD := Finset.univ.filter fun x : G.Dart ↦ x.fst = v
  let out5 := Finset.univ.filter fun x : G.Dart ↦
    x.fst = v ∧ 5 ≤ rotationFaceDegree G ρ (rotationFaceOf G ρ x)
  have hdisj : Disjoint out5 ({df, dl} : Finset G.Dart) := by
    refine Finset.disjoint_right.mpr fun x hx hA ↦ ?_
    have hx5 := (Finset.mem_filter.mp hA).2.2
    rcases by simpa using hx with rfl | rfl
    · rw [hof, hf] at hx5; omega
    · rw [hol, hl4] at hx5; omega
  have hsub : out5 ∪ {df, dl} ⊆ outD := by
    intro x hx
    rcases Finset.mem_union.mp hx with hA | hP
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hA).2.1⟩
    · rcases by simpa using hP with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdf_fst⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdl_fst⟩
  have hout : outD.card = G.degree v := by
    rw [← G.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun d _ ↦ d.snd)
      (fun d hd ↦ (G.mem_neighborFinset v d.snd).mpr ((Finset.mem_filter.mp hd).2 ▸ d.adj))
      (fun d₁ hd₁ d₂ hd₂ heq ↦ Dart.ext _ _ (Prod.ext
        ((Finset.mem_filter.mp hd₁).2.trans (Finset.mem_filter.mp hd₂).2.symm) heq))
      (fun w hw ↦ ⟨⟨(v, w), (G.mem_neighborFinset v w).mp hw⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hne_d, hout, hv4, h3_5] at hc
  omega

private lemma mem_two_fourFaces_at_fourVertex {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    {v : V} (hv : G.degree v = 4) {f₁ f₂ f : RotationFace G ρ} (hne : f₁ ≠ f₂)
    (hf₁ : rotationFaceDegree G ρ f₁ = 4) (hf₂ : rotationFaceDegree G ρ f₂ = 4)
    (hf : rotationFaceDegree G ρ f = 4)
    (hi₁ : FaceIncident G ρ v f₁) (hi₂ : FaceIncident G ρ v f₂) (hi : FaceIncident G ρ v f) :
    f = f₁ ∨ f = f₂ := by
  by_contra hnot
  push Not at hnot
  have hle := h.card_fourFaces_at_fourVertex_le_two hρ hv
  have hsub : ({f, f₁, f₂} : Finset (RotationFace G ρ)) ⊆
      (Finset.univ : Finset (RotationFace G ρ)).filter fun g ↦
        FaceIncident G ρ v g ∧ rotationFaceDegree G ρ g = 4 := by
    intro g hg
    rcases by simpa using hg with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hf⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁, hf₁⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₂, hf₂⟩
  have hc3 : ({f, f₁, f₂} : Finset (RotationFace G ρ)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hnot.1, hnot.2]), Finset.card_pair hne]
  have := Finset.card_le_card hsub
  omega

/-- Every `4`-vertex incident to a `4`-face with one `3`-vertex is strong or very weak. -/
lemma strong_or_veryWeak_on_one_three_fourFace {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    {v : V} (hv : G.degree v = 4) {f : RotationFace G ρ}
    (hf : rotationFaceDegree G ρ f = 4) (h3 : faceThreeVertexCount G ρ f = 1)
    (hinc : FaceIncident G ρ v f) :
    IsStrongFourVertex G ρ v ∨ IsVeryWeakFourVertex G ρ v := by
  have hmin2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by have := h.three_le_degree u; omega
  rcases h.fourVertex_taxonomy_exhaustive hρ hv with hs | hn | hw | hvw
  · exact Or.inl hs
  · exfalso
    have hl := isLightFourFace_of_normalFour_fourFace h hρ hn hf hinc
    have := (faceThreeVertexCount_eq_two_of_isLightFourFace hρ hmin2 hl).2; omega
  · exfalso
    obtain ⟨_, l, f₂, hne, hil, hi₂, hl, hf₂, hc₂⟩ := isWeakFourVertex_iff.mp hw
    obtain ⟨hl4, hc_l⟩ := faceThreeVertexCount_eq_two_of_isLightFourFace hρ hmin2 hl
    rcases mem_two_fourFaces_at_fourVertex h hρ hv hne hl4 hf₂ hf hil hi₂ hinc with rfl | rfl <;>
      omega
  · exact Or.inr hvw

private lemma strong_or_weak_on_zero_three_fourFace {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    {v : V} (hv : G.degree v = 4) {f : RotationFace G ρ}
    (hf : rotationFaceDegree G ρ f = 4) (h3 : faceThreeVertexCount G ρ f = 0)
    (hinc : FaceIncident G ρ v f) :
    IsStrongFourVertex G ρ v ∨ IsWeakFourVertex G ρ v := by
  have hmin2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by have := h.three_le_degree u; omega
  rcases h.fourVertex_taxonomy_exhaustive hρ hv with hs | hn | hw | hvw
  · exact Or.inl hs
  · exfalso
    have hl := isLightFourFace_of_normalFour_fourFace h hρ hn hf hinc
    have := (faceThreeVertexCount_eq_two_of_isLightFourFace hρ hmin2 hl).2; omega
  · exact Or.inr hw
  · exfalso
    obtain ⟨_, l, f₂, hne, hil, hi₂, hl, hf₂, hc₂⟩ := isVeryWeakFourVertex_iff.mp hvw
    obtain ⟨hl4, hc_l⟩ := faceThreeVertexCount_eq_two_of_isLightFourFace hρ hmin2 hl
    rcases mem_two_fourFaces_at_fourVertex h hρ hv hne hl4 hf₂ hf hil hi₂ hinc with rfl | rfl <;>
      omega

private lemma no_4443_at_veryWeak_on_non4443_one_three {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    {v : V} (hvw : IsVeryWeakFourVertex G ρ v) {f : RotationFace G ρ}
    (hf : rotationFaceDegree G ρ f = 4) (h3 : faceThreeVertexCount G ρ f = 1)
    (hn4443 : ¬ IsFourFourFourThreeFace G ρ f) (hinc : FaceIncident G ρ v f) :
    ¬ ∃ f' : RotationFace G ρ, FaceIncident G ρ v f' ∧ IsFourFourFourThreeFace G ρ f' := by
  rintro ⟨f', hif', hf'⟩
  have hmin2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by have := h.three_le_degree u; omega
  obtain ⟨hv, l, _, _, hil, _, hl, _, _⟩ := isVeryWeakFourVertex_iff.mp hvw
  obtain ⟨hl4, hcl⟩ := faceThreeVertexCount_eq_two_of_isLightFourFace hρ hmin2 hl
  have hf'4 : rotationFaceDegree G ρ f' = 4 :=
    (isFourFaceDeg_iff.mp (isFourFourFourThreeFace_iff.mp hf')).1
  have hne_lf : l ≠ f := fun heq ↦ by rw [heq, h3] at hcl; omega
  rcases mem_two_fourFaces_at_fourVertex h hρ hv hne_lf hl4 hf hf'4 hil hinc hif' with rfl | rfl
  · obtain ⟨_, d₀, hd₀, hdeg⟩ := isFourFaceDeg_iff.mp (isFourFourFourThreeFace_iff.mp hf')
    rw [faceThreeVertexCount_fourFace_eq_fi hρ hmin2 hl4 hd₀] at hcl
    rcases hdeg with ⟨k0, k1, k2, k3⟩ | ⟨k0, k3, k2, k1⟩ <;>
      (rw [k0, k1, k2, k3] at hcl; simp at hcl)
  · exact hn4443 hf'

/-- If a `4`-vertex `v` is not incident to any `(4, 3, 5, 3)`-face, then `v` has at most one
special `5`-face. -/
private lemma card_specialFiveFace_le_one_of_not_4353 {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    {v : V} (hv : G.degree v = 4)
    (hno : ∀ l : RotationFace G ρ, FaceIncident G ρ v l → ¬ IsFourThreeFiveThreeFace G ρ l) :
    (specialFiveFaceFinset G ρ v).card ≤ 1 := by
  have hmin2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by have := h.three_le_degree u; omega
  refine Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ ↦ ?_
  obtain ⟨_, hsp1⟩ := mem_specialFiveFaceFinset.mp hf₁
  obtain ⟨_, hsp2⟩ := mem_specialFiveFaceFinset.mp hf₂
  obtain ⟨_, hf1_5, d₁, hd1_mem, hd1_v, hl1⟩ := isSpecialFiveFace_iff.mp hsp1
  obtain ⟨_, _, d₂, hd2_mem, hd2_v, hl2⟩ := isSpecialFiveFace_iff.mp hsp2
  let l := rotationFaceOf G ρ d₁.symm
  have hil : FaceIncident G ρ v l := by
    rcases hd1_v with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact faceIncident_symm_fst hρ d₁
    · exact faceIncident_symm_snd d₁
  have hil2 : FaceIncident G ρ v (rotationFaceOf G ρ d₂.symm) := by
    rcases hd2_v with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact faceIncident_symm_fst hρ d₂
    · exact faceIncident_symm_snd d₂
  have hl_eq : rotationFaceOf G ρ d₂.symm = l :=
    h.eq_of_isLightFourFace_at_fourVertex hρ hv hil2 hil hl2 hl1
  obtain ⟨hl4, _⟩ := faceThreeVertexCount_eq_two_of_isLightFourFace hρ hmin2 hl1
  have h3_unique : ∃ y₃ : V, ∀ w : V, s(v, w) ∈ rotationFaceEdges G ρ l → G.degree w = 3 →
      w = y₃ := by
    have extract : ∀ {y₁ y₃ : V}, y₁ ≠ y₃ → G.degree y₁ ≠ 3 →
        s(v, y₁) ∈ rotationFaceEdges G ρ l → s(v, y₃) ∈ rotationFaceEdges G ρ l →
        ∃ z : V, ∀ w : V, s(v, w) ∈ rotationFaceEdges G ρ l → G.degree w = 3 → w = z := by
      intro y₁ y₃ hne hy1 e1 e3
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hor⟩ :=
        fourFace_cycle_at hρ hmin2 hl4 hil
      refine ⟨y₃, fun w hw dw ↦ ?_⟩
      have hadj : ∀ {u}, s(v, u) ∈ rotationFaceEdges G ρ l → G.Adj v u := fun hu ↦ by
        obtain ⟨d, _, hd⟩ := (mem_rotationFaceEdges_iff G ρ).mp hu
        rcases Sym2.eq_iff.mp hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact d.adj
        · exact d.adj.symm
      have h13 := hor w (hadj hw) hw
      rcases hor y₁ (hadj e1) e1 with rfl | rfl <;>
        rcases hor y₃ (hadj e3) e3 with rfl | rfl
      · exact absurd rfl hne
      · rcases h13 with rfl | rfl
        · exact absurd dw hy1
        · rfl
      · rcases h13 with rfl | rfl
        · rfl
        · exact absurd dw hy1
      · exact absurd rfl hne
    rcases isLightFourFace_iff.mp hl1 with h4433 | h4533 | h4353
    · obtain ⟨y₁, _, y₃, hnd, _, _, _, _, dy1, _, _, e1, e3⟩ :=
        fourFace_at_fourFourThreeThree hρ hmin2 hv h4433 hil
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      exact extract hnd.2.1.2 (by omega) e1 e3
    · obtain ⟨y₁, _, y₃, hnd, _, _, _, _, dy1, _, _, e1, e3⟩ :=
        fourFace_at_fourFiveThreeThree hρ hmin2 hv h4533 hil
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      exact extract hnd.2.1.2 (by omega) e1 e3
    · exact absurd h4353 (hno l hil)
  obtain ⟨y₃, hy₃⟩ := h3_unique
  have hedge_eq : ∀ {d : G.Dart}, rotationFaceOf G ρ d.symm = l →
      ((d.fst = v ∧ G.degree d.snd = 3) ∨ (d.snd = v ∧ G.degree d.fst = 3)) →
      s(d.fst, d.snd) = s(v, y₃) := fun {d} hsym hdv ↦ by
    have he : s(d.fst, d.snd) ∈ rotationFaceEdges G ρ l :=
      (mem_rotationFaceEdges_iff G ρ).mpr
        ⟨d.symm, (mem_rotationFaceDarts_iff G ρ).mpr hsym, by simp [Sym2.eq_swap]⟩
    rcases hdv with ⟨rfl, hd3⟩ | ⟨rfl, hd3⟩
    · rw [hy₃ d.snd he hd3]
    · rw [Sym2.eq_swap] at he ⊢; rw [hy₃ d.fst he hd3]
  have hsym_eq : s(d₁.fst, d₁.snd) = s(d₂.fst, d₂.snd) :=
    (hedge_eq rfl hd1_v).trans (hedge_eq hl_eq hd2_v).symm
  have hof1 : rotationFaceOf G ρ d₁ = f₁ := (mem_rotationFaceDarts_iff G ρ).mp hd1_mem
  have hof2 : rotationFaceOf G ρ d₂ = f₂ := (mem_rotationFaceDarts_iff G ρ).mp hd2_mem
  rcases Sym2.eq_iff.mp hsym_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have : d₁ = d₂ := Dart.ext _ _ (Prod.ext h1 h2)
    rw [← hof1, ← hof2, this]
  · have : d₁ = d₂.symm := Dart.ext _ _ (Prod.ext h1 h2)
    have hf1_l : f₁ = l := by rw [← hof1, this, hl_eq]
    rw [hf1_l, hl4] at hf1_5; cases hf1_5

/-- Around a `4`-vertex `v`, if an edge incident to `v` separates two `5⁺`-faces, then `v` is
neither weak nor very weak. -/
lemma not_weak_or_veryWeak_of_two_adj_fivePlus {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    {v : V} (hv : G.degree v = 4) {d : G.Dart} (hdv : d.fst = v ∨ d.snd = v)
    (h5a : 5 ≤ rotationFaceDegree G ρ (rotationFaceOf G ρ d))
    (h5b : 5 ≤ rotationFaceDegree G ρ (rotationFaceOf G ρ d.symm)) :
    ¬ IsWeakFourVertex G ρ v ∧ ¬ IsVeryWeakFourVertex G ρ v := by
  have hmin2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by have := h.three_le_degree u; omega
  have hno_two : ∀ f₁ f₂ : RotationFace G ρ, f₁ ≠ f₂ →
      rotationFaceDegree G ρ f₁ = 4 → rotationFaceDegree G ρ f₂ = 4 →
      FaceIncident G ρ v f₁ → FaceIncident G ρ v f₂ → False := by
    intro f₁ f₂ hne hf₁ hf₂ hi₁ hi₂
    obtain ⟨f_seq, hfst, _, hsurj, _, hsymm, hedges⟩ := fourVertex_fan_around hρ hv
    have edge_disj : ∀ e, e ∈ rotationFaceEdges G ρ f₁ → e ∈ rotationFaceEdges G ρ f₂ → False := by
      intro e he1 he2
      obtain ⟨x₁, hx₁, rfl⟩ := (mem_rotationFaceEdges_iff G ρ).mp he1
      obtain ⟨x₂, hx₂, hsym⟩ := (mem_rotationFaceEdges_iff G ρ).mp he2
      exact disjoint_faceEdges_of_fourFace hρ h.three_le_degree h.cliqueFree h.hasNoNormAdjFourCycle
        hne hf₁ hf₂ hx₁ hx₂ hsym.symm
    obtain ⟨a₁, ha₁, hfa₁⟩ := faceIncident_iff.mp hi₁
    obtain ⟨i₁, hi₁_eq⟩ := hsurj a₁ hfa₁
    have hF₁ : rotationFaceOf G ρ (f_seq i₁) = f₁ := by
      rw [hi₁_eq]; exact (mem_rotationFaceDarts_iff G ρ).mp ha₁
    obtain ⟨a₂, ha₂, hfa₂⟩ := faceIncident_iff.mp hi₂
    obtain ⟨i₂, hi₂_eq⟩ := hsurj a₂ hfa₂
    have hF₂ : rotationFaceOf G ρ (f_seq i₂) = f₂ := by
      rw [hi₂_eq]; exact (mem_rotationFaceDarts_iff G ρ).mp ha₂
    have hi_opp : i₂ = i₁ + 2 := by
      have hn0 : i₂ ≠ i₁ := fun heq ↦ hne (hF₁.symm.trans (by rw [← heq, hF₂]))
      have hn1 : i₂ ≠ i₁ + 1 := fun heq ↦ by
        have h1 := (hedges i₁).2; rw [hF₁] at h1
        have h2 := (hedges (i₁ + 1)).1
        rw [show rotationFaceOf G ρ (f_seq (i₁ + 1)) = f₂ by rw [← heq, hF₂]] at h2
        exact edge_disj _ h1 h2
      have hn3 : i₂ ≠ i₁ + 3 := fun heq ↦ by
        have h31 : i₂ + 1 = i₁ := by subst heq; fin_cases i₁ <;> decide
        have h1 := (hedges i₁).1; rw [hF₁] at h1
        have h2 := (hedges i₂).2; rw [hF₂, h31] at h2
        exact edge_disj _ h1 h2
      revert hn0 hn1 hn3; fin_cases i₁ <;> fin_cases i₂ <;> decide
    have check_out : ∀ x : G.Dart, x.fst = v →
        5 ≤ rotationFaceDegree G ρ (rotationFaceOf G ρ x) →
        5 ≤ rotationFaceDegree G ρ (rotationFaceOf G ρ x.symm) → False := by
      intro x hxf hx5 hx5s
      obtain ⟨j, hj⟩ := hsurj x hxf
      have hsym_prev : rotationFaceOf G ρ (f_seq j).symm = rotationFaceOf G ρ (f_seq (j + 3)) := by
        have h3 : (j + 3) + 1 = j := by fin_cases j <;> decide
        simpa [h3] using hsymm (j + 3)
      rw [← hj] at hx5 hx5s
      rw [hsym_prev] at hx5s
      have hj_ne1 : j ≠ i₁ := fun heq ↦ by rw [heq, hF₁, hf₁] at hx5; omega
      have hj_ne2 : j ≠ i₁ + 2 := fun heq ↦ by rw [heq, ← hi_opp, hF₂, hf₂] at hx5; omega
      have hj3_ne1 : j + 3 ≠ i₁ := fun heq ↦ by rw [heq, hF₁, hf₁] at hx5s; omega
      have hj3_ne2 : j + 3 ≠ i₁ + 2 := fun heq ↦ by rw [heq, ← hi_opp, hF₂, hf₂] at hx5s; omega
      revert hj_ne1 hj_ne2 hj3_ne1 hj3_ne2
      fin_cases i₁ <;> fin_cases j <;> decide
    rcases hdv with hxf | hxs
    · exact check_out d hxf h5a h5b
    · exact check_out d.symm hxs h5b (by simpa using h5a)
  refine ⟨fun hw ↦ ?_, fun hvw ↦ ?_⟩
  · obtain ⟨_, l, f₂, hne, hil, hi₂, hl, hf₂, _⟩ := isWeakFourVertex_iff.mp hw
    exact hno_two l f₂ hne (faceThreeVertexCount_eq_two_of_isLightFourFace hρ hmin2 hl).1
      hf₂ hil hi₂
  · obtain ⟨_, l, f₂, hne, hil, hi₂, hl, hf₂, _⟩ := isVeryWeakFourVertex_iff.mp hvw
    exact hno_two l f₂ hne (faceThreeVertexCount_eq_two_of_isLightFourFace hρ hmin2 hl).1
      hf₂ hil hi₂

end FaceChargeHelpers

/-! ### Nonnegativity of `4`-Face Final Charges -/

section FourFaceCharges

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma degree_le_five_of_isLightFourFace
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (hmin2 : ∀ u : V, 2 ≤ G.degree u) {f : RotationFace G ρ}
    (hl : IsLightFourFace G ρ f) {d : G.Dart} (hd : d ∈ rotationFaceDarts G ρ f) :
    G.degree d.fst ≤ 5 := by
  simp only [isLightFourFace_iff, isFourFourThreeThreeFace_iff, isFourFiveThreeThreeFace_iff,
    isFourThreeFiveThreeFace_iff] at hl
  rcases hl with h1 | h1 | h1
  all_goals
    obtain ⟨hf4, d₀, hd₀, hdeg⟩ := isFourFaceDeg_iff.mp h1
    obtain rfl : rotationFaceOf G ρ d₀ = f := (mem_rotationFaceDarts_iff G ρ).mp hd₀
    rw [(fourFace_spec hρ hmin2 hf4).2.2.2.2.2.2.2.2.2.2.2] at hd
    rcases by simpa only [Finset.mem_insert, Finset.mem_singleton] using hd with
      rfl | rfl | rfl | rfl <;>
      (rcases hdeg with ⟨k0, k1, k2, k3⟩ | ⟨k0, k3, k2, k1⟩ <;> omega)

/-- Every `4`-face in a minimal counterexample has nonnegative final charge `0 ≤ ch*(f)`. -/
theorem IsMinimalCounterexample.finalFaceCharge_nonneg_of_fourFace {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) {f : RotationFace G ρ} (hf : rotationFaceDegree G ρ f = 4) :
    0 ≤ finalFaceCharge G ρ f := by
  classical
  have hmin := h.three_le_degree
  have hmin2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by have := hmin u; omega
  have h3le := h.faceThreeVertexCount_le_two_of_fourFace hρ hf
  rw [finalFaceCharge_def, hf]
  suffices 2 ≤ ∑ d ∈ rotationFaceDarts G ρ f, dischargeWeight G ρ d.fst f by
    norm_num only; linarith
  have hcard_f : (rotationFaceDarts G ρ f).card = 4 := by
    rw [← rotationFaceDegree_def]; exact hf
  have hnonneg : ∀ d ∈ rotationFaceDarts G ρ f, 0 ≤ dischargeWeight G ρ d.fst f := fun d _ ↦
    dischargeWeight_nonneg d.fst f
  have h3_cases : faceThreeVertexCount G ρ f = 2 ∨ faceThreeVertexCount G ρ f = 1 ∨
      faceThreeVertexCount G ρ f = 0 := by omega
  rcases h3_cases with h3_2 | h3_1 | h3_0
  · -- Case 1: `f` contains two `3`-vertices (and two `4⁺`-vertices).
    let s4 := (rotationFaceDarts G ρ f).filter fun d ↦ 4 ≤ G.degree d.fst
    have hs4_card : s4.card = 2 := by
      have hpart := Finset.card_filter_add_card_filter_not
        (s := rotationFaceDarts G ρ f) (fun d ↦ G.degree d.fst = 3)
      have hsub : s4 = (rotationFaceDarts G ρ f).filter fun d ↦ ¬ G.degree d.fst = 3 := by
        ext d; simp only [s4, Finset.mem_filter]; constructor
        · rintro ⟨hd, h4⟩; exact ⟨hd, by omega⟩
        · rintro ⟨hd, hne⟩; have := hmin d.fst; exact ⟨hd, by omega⟩
      rw [faceThreeVertexCount_def] at h3_2
      rw [← hsub, hcard_f, h3_2] at hpart; omega
    obtain ⟨d₁, d₂, hne12, hs4_pair⟩ := Finset.card_eq_two.mp hs4_card
    have hd1_in : d₁ ∈ s4 := hs4_pair ▸ Finset.mem_insert_self _ _
    have hd2_in : d₂ ∈ s4 := hs4_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hd1_f : d₁ ∈ rotationFaceDarts G ρ f := (Finset.mem_filter.mp hd1_in).1
    have hd2_f : d₂ ∈ rotationFaceDarts G ρ f := (Finset.mem_filter.mp hd2_in).1
    have hd1_4 : 4 ≤ G.degree d₁.fst := (Finset.mem_filter.mp hd1_in).2
    have hd2_4 : 4 ≤ G.degree d₂.fst := (Finset.mem_filter.mp hd2_in).2
    have hsum_ge : dischargeWeight G ρ d₁.fst f + dischargeWeight G ρ d₂.fst f ≤
        ∑ d ∈ rotationFaceDarts G ρ f, dischargeWeight G ρ d.fst f := by
      calc dischargeWeight G ρ d₁.fst f + dischargeWeight G ρ d₂.fst f
          = ∑ d ∈ s4, dischargeWeight G ρ d.fst f := by rw [hs4_pair, Finset.sum_pair hne12]
        _ ≤ ∑ d ∈ rotationFaceDarts G ρ f, dischargeWeight G ρ d.fst f :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun d hd _ ↦
              hnonneg d hd
    rcases h.fourFace_two_threeVertices_classify hρ hf h3_2 with hlight | ⟨d6, hd6_f, hd6_deg⟩ | h5c
    · have hlight_w : ∀ d ∈ rotationFaceDarts G ρ f, 4 ≤ G.degree d.fst →
          dischargeWeight G ρ d.fst f = 1 := by
        intro d hd h4
        have hi := faceIncident_of_mem_darts hd
        rcases Nat.eq_or_lt_of_le h4 with h4eq | h5le
        · rcases h.fourVertex_taxonomy_exhaustive hρ h4eq.symm with hs | hn | hw | hvw
          · exact absurd hlight ((isStrongFourVertex_iff.mp hs).2 f hi)
          · exact dischargeWeight_normalFour_light h hρ hn hi hlight
          · exact dischargeWeight_weakFour_light h hρ hw hi hlight
          · exact dischargeWeight_veryWeakFour_light h hρ hvw hi hlight
        · have h5eq : G.degree d.fst = 5 := by
            have := degree_le_five_of_isLightFourFace hρ hmin2 hlight hd
            omega
          exact dischargeWeight_five_four h5eq hi hf
      linarith [hlight_w d₁ hd1_f hd1_4, hlight_w d₂ hd2_f hd2_4]
    · have hnl : ¬ IsLightFourFace G ρ f := fun hl ↦ by
        have := degree_le_five_of_isLightFourFace hρ hmin2 hl hd6_f
        omega
      have hge_23 : ∀ d ∈ rotationFaceDarts G ρ f, 4 ≤ G.degree d.fst →
          (2 / 3 : ℚ) ≤ dischargeWeight G ρ d.fst f := by
        intro d hd h4
        have hi := faceIncident_of_mem_darts hd
        rcases (show G.degree d.fst = 4 ∨ G.degree d.fst = 5 ∨ 6 ≤ G.degree d.fst by omega) with
          h4eq | h5eq | h6le
        · have hs := h.isStrongFourVertex_of_nonlight_two_threeVertices hρ h4eq hf h3_2 hnl hi
          rw [dischargeWeight_strongFour_four hs hi hf]
        · rw [dischargeWeight_five_four h5eq hi hf]; norm_num
        · rw [dischargeWeight_six_four h6le hi hf]; norm_num
      have hd6_in : d6 ∈ s4 := Finset.mem_filter.mpr ⟨hd6_f, by omega⟩
      rw [hs4_pair] at hd6_in
      rcases by simpa using hd6_in with rfl | rfl
      · have w1 := dischargeWeight_six_four hd6_deg (faceIncident_of_mem_darts hd1_f) hf
        have w2 := hge_23 d₂ hd2_f hd2_4
        linarith
      · have w2 := dischargeWeight_six_four hd6_deg (faceIncident_of_mem_darts hd2_f) hf
        have w1 := hge_23 d₁ hd1_f hd1_4
        linarith
    · have hsub5 : (rotationFaceDarts G ρ f).filter (fun d ↦ G.degree d.fst = 5) ⊆ s4 := fun d hd ↦
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).1, by
          have := (Finset.mem_filter.mp hd).2; omega⟩
      have heq5 := Finset.eq_of_subset_of_card_le hsub5 (by rw [h5c, hs4_card])
      have hd1_f5 : d₁ ∈ (rotationFaceDarts G ρ f).filter (fun d ↦ G.degree d.fst = 5) := by
        rw [heq5]; exact hd1_in
      have hd2_f5 : d₂ ∈ (rotationFaceDarts G ρ f).filter (fun d ↦ G.degree d.fst = 5) := by
        rw [heq5]; exact hd2_in
      have hd1_5 : G.degree d₁.fst = 5 := (Finset.mem_filter.mp hd1_f5).2
      have hd2_5 : G.degree d₂.fst = 5 := (Finset.mem_filter.mp hd2_f5).2
      rw [dischargeWeight_five_four hd1_5 (faceIncident_of_mem_darts hd1_f) hf,
        dischargeWeight_five_four hd2_5 (faceIncident_of_mem_darts hd2_f) hf] at hsum_ge
      linarith
  · -- Case 2: `f` contains one `3`-vertex (and three `4⁺`-vertices).
    let s4 := (rotationFaceDarts G ρ f).filter fun d ↦ 4 ≤ G.degree d.fst
    have hs4_card : s4.card = 3 := by
      have hpart := Finset.card_filter_add_card_filter_not
        (s := rotationFaceDarts G ρ f) (fun d ↦ G.degree d.fst = 3)
      have hsub : s4 = (rotationFaceDarts G ρ f).filter fun d ↦ ¬ G.degree d.fst = 3 := by
        ext d; simp only [s4, Finset.mem_filter]; constructor
        · rintro ⟨hd, h4⟩; exact ⟨hd, by omega⟩
        · rintro ⟨hd, hne⟩; have := hmin d.fst; exact ⟨hd, by omega⟩
      rw [faceThreeVertexCount_def] at h3_1
      rw [← hsub, hcard_f, h3_1] at hpart; omega
    have hsum_s4 : ∑ d ∈ s4, dischargeWeight G ρ d.fst f ≤
        ∑ d ∈ rotationFaceDarts G ρ f, dischargeWeight G ρ d.fst f :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun d hd _ ↦ hnonneg d hd
    have hge_nonvw : ∀ d ∈ s4, ¬ IsVeryWeakFourVertex G ρ d.fst →
        (2 / 3 : ℚ) ≤ dischargeWeight G ρ d.fst f := by
      intro d hd hnvw
      have hdf := (Finset.mem_filter.mp hd).1
      have hd4 := (Finset.mem_filter.mp hd).2
      have hi := faceIncident_of_mem_darts hdf
      rcases (show G.degree d.fst = 4 ∨ G.degree d.fst = 5 ∨ 6 ≤ G.degree d.fst by omega) with
        h4eq | h5eq | h6le
      · rcases strong_or_veryWeak_on_one_three_fourFace h hρ h4eq hf h3_1 hi with hs | hvw
        · rw [dischargeWeight_strongFour_four hs hi hf]
        · exact absurd hvw hnvw
      · rw [dischargeWeight_five_four h5eq hi hf]; norm_num
      · rw [dischargeWeight_six_four h6le hi hf]; norm_num
    by_cases h4443 : IsFourFourFourThreeFace G ρ f
    · have hle : ∑ d ∈ s4, (2 / 3 : ℚ) ≤ ∑ d ∈ s4, dischargeWeight G ρ d.fst f := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        by_cases hvw : IsVeryWeakFourVertex G ρ d.fst
        · rw [dischargeWeight_veryWeakFour_4443 h hρ hvw
            (faceIncident_of_mem_darts (Finset.mem_filter.mp hd).1) h4443]
        · exact hge_nonvw d hd hvw
      rw [Finset.sum_const, hs4_card, nsmul_eq_mul] at hle
      linarith
    · rcases h.fourFace_one_threeVertex_classify hρ hf h3_1 with h4443' | ⟨d5, hd5_f, hd5_deg⟩
      · exact absurd h4443' h4443
      · by_cases hex_vw : ∃ dv ∈ s4, IsVeryWeakFourVertex G ρ dv.fst
        · obtain ⟨dv, hdv_s4, hdv_vw⟩ := hex_vw
          have hdv_f := (Finset.mem_filter.mp hdv_s4).1
          have hdv_deg : G.degree dv.fst = 4 := (isVeryWeakFourVertex_iff.mp hdv_vw).1
          have hd5_s4 : d5 ∈ s4 := Finset.mem_filter.mpr ⟨hd5_f, by omega⟩
          have hne_v5 : dv ≠ d5 := fun heq ↦ by rw [heq] at hdv_deg; omega
          have hrest_card : ((s4.erase dv).erase d5).card = 1 := by
            have hmem : d5 ∈ s4.erase dv := Finset.mem_erase.mpr ⟨hne_v5.symm, hd5_s4⟩
            rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem hdv_s4, hs4_card]
          obtain ⟨du, hdu_eq⟩ := Finset.card_eq_one.mp hrest_card
          have hdu_in : du ∈ (s4.erase dv).erase d5 := hdu_eq ▸ Finset.mem_singleton_self _
          have hdu_er1 := Finset.mem_erase.mp hdu_in
          have hdu_er2 := Finset.mem_erase.mp hdu_er1.2
          have hdu_s4 := hdu_er2.2
          have hdu_f := (Finset.mem_filter.mp hdu_s4).1
          have hne_fst : dv.fst ≠ du.fst := fun heq ↦ by
            obtain rfl : rotationFaceOf G ρ dv = f := (mem_rotationFaceDarts_iff G ρ).mp hdv_f
            obtain ⟨_, _, _, _, _, n01, n02, n03, _, _, _, hdarts⟩ := fourFace_spec hρ hmin2 hf
            rw [hdarts] at hdu_f
            rcases by simpa using hdu_f with rfl | rfl | rfl | rfl
            · exact hdu_er2.1 rfl
            · exact n01 heq
            · exact n02 heq
            · exact n03 heq
          have hdu_nvw : ¬ IsVeryWeakFourVertex G ρ du.fst := fun hvwu ↦
            h.two_veryWeakFourVertex_not_on_4443_face hρ hf h3_1 hne_fst
              (faceIncident_of_mem_darts hdv_f) (faceIncident_of_mem_darts hdu_f) hdv_vw hvwu
          have hw_dv : dischargeWeight G ρ dv.fst f = 1 / 3 := by
            have hnl : ¬ IsLightFourFace G ρ f := fun hl ↦ by
              have := (faceThreeVertexCount_eq_two_of_isLightFourFace hρ hmin2 hl).2; omega
            have hno := no_4443_at_veryWeak_on_non4443_one_three h hρ hdv_vw hf h3_1 h4443
              (faceIncident_of_mem_darts hdv_f)
            exact dischargeWeight_veryWeakFour_four_nonlight_of_no_4443 h hρ hdv_vw
              (faceIncident_of_mem_darts hdv_f) hf hnl hno
          have hw_d5 : 1 ≤ dischargeWeight G ρ d5.fst f := by
            rcases Nat.eq_or_lt_of_le hd5_deg with h5eq | h6le
            · rw [dischargeWeight_five_four h5eq.symm (faceIncident_of_mem_darts hd5_f) hf]
            · rw [dischargeWeight_six_four h6le (faceIncident_of_mem_darts hd5_f) hf]; norm_num
          have hw_du := hge_nonvw du hdu_s4 hdu_nvw
          have hsum_eq : ∑ d ∈ s4, dischargeWeight G ρ d.fst f =
              dischargeWeight G ρ dv.fst f + dischargeWeight G ρ d5.fst f +
              dischargeWeight G ρ du.fst f := by
            rw [← Finset.add_sum_erase s4 _ hdv_s4,
              ← Finset.add_sum_erase (s4.erase dv) _ (Finset.mem_erase.mpr ⟨hne_v5.symm, hd5_s4⟩),
              hdu_eq, Finset.sum_singleton]
            ring
          linarith
        · push Not at hex_vw
          have hle : ∑ d ∈ s4, (2 / 3 : ℚ) ≤ ∑ d ∈ s4, dischargeWeight G ρ d.fst f :=
            Finset.sum_le_sum fun d hd ↦ hge_nonvw d hd (hex_vw d hd)
          rw [Finset.sum_const, hs4_card, nsmul_eq_mul] at hle
          linarith
  · -- Case 3: `f` contains no `3`-vertex (four `4⁺`-vertices).
    have h4_all : ∀ d ∈ rotationFaceDarts G ρ f, 4 ≤ G.degree d.fst := fun d hd ↦ by
      have hne3 : G.degree d.fst ≠ 3 := fun heq ↦ by
        have hmem : d ∈ (rotationFaceDarts G ρ f).filter (fun d ↦ G.degree d.fst = 3) :=
          Finset.mem_filter.mpr ⟨hd, heq⟩
        have hpos := Finset.card_pos.mpr ⟨d, hmem⟩
        rw [faceThreeVertexCount_def] at h3_0; omega
      have := hmin d.fst; omega
    have hnl : ¬ IsLightFourFace G ρ f := fun hl ↦ by
      have := (faceThreeVertexCount_eq_two_of_isLightFourFace hρ hmin2 hl).2; omega
    have hge_13 : ∀ d ∈ rotationFaceDarts G ρ f, (1 / 3 : ℚ) ≤ dischargeWeight G ρ d.fst f := by
      intro d hd
      have hi := faceIncident_of_mem_darts hd
      have h4 := h4_all d hd
      rcases (show G.degree d.fst = 4 ∨ G.degree d.fst = 5 ∨ 6 ≤ G.degree d.fst by omega) with
        h4eq | h5eq | h6le
      · rcases strong_or_weak_on_zero_three_fourFace h hρ h4eq hf h3_0 hi with hs | hw
        · rw [dischargeWeight_strongFour_four hs hi hf]; norm_num
        · rw [dischargeWeight_weakFour_nonlight_le h hρ hw hi hf hnl]
          split_ifs <;> norm_num
      · rw [dischargeWeight_five_four h5eq hi hf]; norm_num
      · rw [dischargeWeight_six_four h6le hi hf]; norm_num
    rcases h.fourFace_zero_threeVertices_classify hρ hf h3_0 with h4444 | ⟨d5, hd5_f, hd5_deg⟩
    · by_cases hex4353 : ∃ d ∈ rotationFaceDarts G ρ f, ∃ l : RotationFace G ρ,
          FaceIncident G ρ d.fst l ∧ IsFourThreeFiveThreeFace G ρ l
      · obtain ⟨dw, hdw_f, l₀, hl0_inc, hl0_4353⟩ := hex4353
        have hdw_deg : G.degree dw.fst = 4 := by
          obtain ⟨_, d₀, hd₀, hdeg⟩ := isFourFaceDeg_iff.mp (isFourFourFourFourFace_iff.mp h4444)
          obtain rfl : rotationFaceOf G ρ d₀ = f := (mem_rotationFaceDarts_iff G ρ).mp hd₀
          rw [(fourFace_spec hρ hmin2 hf).2.2.2.2.2.2.2.2.2.2.2] at hdw_f
          rcases by simpa only [Finset.mem_insert, Finset.mem_singleton] using hdw_f with
            rfl | rfl | rfl | rfl <;>
            (rcases hdeg with ⟨k0, k1, k2, k3⟩ | ⟨k0, k3, k2, k1⟩ <;> assumption)
        have hdw_wk : IsWeakFourVertex G ρ dw.fst := by
          have hl0_light : IsLightFourFace G ρ l₀ :=
            isLightFourFace_iff.mpr (Or.inr (Or.inr hl0_4353))
          have hne_lf : l₀ ≠ f := fun heq ↦ hnl (heq ▸ hl0_light)
          exact isWeakFourVertex_iff.mpr
            ⟨hdw_deg, l₀, f, hne_lf, hl0_inc, faceIncident_of_mem_darts hdw_f, hl0_light, hf, h3_0⟩
        have hwk_le2 := h.at_most_two_weakFourVertex_on_4444_face hρ h4444
          (faceIncident_of_mem_darts hdw_f) hdw_wk hl0_inc hl0_4353
        let sw := (rotationFaceDarts G ρ f).filter fun d ↦ IsWeakFourVertex G ρ d.fst
        let snw := (rotationFaceDarts G ρ f).filter fun d ↦ ¬ IsWeakFourVertex G ρ d.fst
        have hsplit := (Finset.sum_filter_add_sum_filter_not (rotationFaceDarts G ρ f)
          (fun d ↦ IsWeakFourVertex G ρ d.fst) (fun d ↦ dischargeWeight G ρ d.fst f)).symm
        have hpart := Finset.card_filter_add_card_filter_not
          (s := rotationFaceDarts G ρ f) (fun d ↦ IsWeakFourVertex G ρ d.fst)
        rw [hcard_f] at hpart
        have hsw_ge : (sw.card : ℚ) * (1 / 3) ≤ ∑ d ∈ sw, dischargeWeight G ρ d.fst f := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum fun d hd ↦ hge_13 d (Finset.mem_filter.mp hd).1
        have hsnw_ge : (snw.card : ℚ) * (2 / 3) ≤ ∑ d ∈ snw, dischargeWeight G ρ d.fst f := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_le_sum fun d hd ↦ ?_
          have hdf := (Finset.mem_filter.mp hd).1
          have hnw := (Finset.mem_filter.mp hd).2
          have hi := faceIncident_of_mem_darts hdf
          have hd_deg : G.degree d.fst = 4 := by
            obtain ⟨_, d₀, hd₀, hdeg⟩ := isFourFaceDeg_iff.mp (isFourFourFourFourFace_iff.mp h4444)
            obtain rfl : rotationFaceOf G ρ d₀ = f := (mem_rotationFaceDarts_iff G ρ).mp hd₀
            rw [(fourFace_spec hρ hmin2 hf).2.2.2.2.2.2.2.2.2.2.2] at hdf
            rcases by simpa only [Finset.mem_insert, Finset.mem_singleton] using hdf with
              rfl | rfl | rfl | rfl <;>
              (rcases hdeg with ⟨k0, k1, k2, k3⟩ | ⟨k0, k3, k2, k1⟩ <;> assumption)
          rcases strong_or_weak_on_zero_three_fourFace h hρ hd_deg hf h3_0 hi with hs | hw
          · rw [dischargeWeight_strongFour_four hs hi hf]
          · exact absurd hw hnw
        have hwk_q : (sw.card : ℚ) ≤ 2 := by exact_mod_cast hwk_le2
        have htot_q : (sw.card : ℚ) + (snw.card : ℚ) = 4 := by exact_mod_cast hpart
        rw [hsplit]; linarith
      · push Not at hex4353
        have hge_half : ∀ d ∈ rotationFaceDarts G ρ f,
            (1 / 2 : ℚ) ≤ dischargeWeight G ρ d.fst f := by
          intro d hd
          have hi := faceIncident_of_mem_darts hd
          have hd_deg : G.degree d.fst = 4 := by
            obtain ⟨_, d₀, hd₀, hdeg⟩ := isFourFaceDeg_iff.mp (isFourFourFourFourFace_iff.mp h4444)
            obtain rfl : rotationFaceOf G ρ d₀ = f := (mem_rotationFaceDarts_iff G ρ).mp hd₀
            rw [(fourFace_spec hρ hmin2 hf).2.2.2.2.2.2.2.2.2.2.2] at hd
            rcases by simpa only [Finset.mem_insert, Finset.mem_singleton] using hd with
              rfl | rfl | rfl | rfl <;>
              (rcases hdeg with ⟨k0, k1, k2, k3⟩ | ⟨k0, k3, k2, k1⟩ <;> assumption)
          rcases strong_or_weak_on_zero_three_fourFace h hρ hd_deg hf h3_0 hi with hs | hw
          · rw [dischargeWeight_strongFour_four hs hi hf]; norm_num
          · have hsp := card_specialFiveFace_le_one_of_not_4353 h hρ hd_deg (hex4353 d hd)
            rw [dischargeWeight_weakFour_nonlight_le h hρ hw hi hf hnl]
            simp [hsp]
        have hle : ∑ _ ∈ rotationFaceDarts G ρ f, (1 / 2 : ℚ) ≤
            ∑ d ∈ rotationFaceDarts G ρ f, dischargeWeight G ρ d.fst f :=
          Finset.sum_le_sum hge_half
        rw [Finset.sum_const, hcard_f, nsmul_eq_mul] at hle
        linarith
    · have hw5 : 1 ≤ dischargeWeight G ρ d5.fst f := by
        rcases Nat.eq_or_lt_of_le hd5_deg with h5eq | h6le
        · rw [dischargeWeight_five_four h5eq.symm (faceIncident_of_mem_darts hd5_f) hf]
        · rw [dischargeWeight_six_four h6le (faceIncident_of_mem_darts hd5_f) hf]; norm_num
      have hrest : ∑ _ ∈ (rotationFaceDarts G ρ f).erase d5, (1 / 3 : ℚ) ≤
          ∑ d ∈ (rotationFaceDarts G ρ f).erase d5, dischargeWeight G ρ d.fst f :=
        Finset.sum_le_sum fun d hd ↦ hge_13 d (Finset.mem_erase.mp hd).2
      rw [Finset.sum_const, Finset.card_erase_of_mem hd5_f, hcard_f, nsmul_eq_mul] at hrest
      rw [← Finset.add_sum_erase _ _ hd5_f]
      linarith

end FourFaceCharges

end Papers.arxiv_2201_12028
