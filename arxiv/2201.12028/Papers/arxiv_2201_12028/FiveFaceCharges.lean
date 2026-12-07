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

public import Papers.arxiv_2201_12028.FourFaceCharges

/-!
# Final Charges of `5`-Faces and General Faces in Discharging (Section 4)

Proves nonnegativity of the final charge `0 ≤ finalFaceCharge G ρ f` for every `5`-face and every
face `f` of a genus-`0` planar rotation system of a minimal counterexample to `arXiv:2201.12028v1`,
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2201_12028.IsMinimalCounterexample.finalFaceCharge_nonneg_of_fiveFace`:
  every `5`-face has nonnegative final charge (preliminary count, Cases 1–2).
* `Papers.arxiv_2201_12028.IsMinimalCounterexample.finalFaceCharge_nonneg`:
  every face `f` has nonnegative final charge `0 ≤ finalFaceCharge G ρ f`.

## Source correspondence

Corresponds to `2021-10-16.tex`:
* `6⁺`-faces: line 916.
* `5`-faces (preliminary count and Cases 1–2): lines 962–1013.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_12028

open SimpleGraph Equiv

section FiveFaceCharges

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Oriented `5`-face traversal `(u 0, …, u 4)` with boundary darts `x i` connecting `u i` to
`u (i + 1)` (forward or reverse orientation starting at `d₀`). -/
private lemma fiveFace_oriented_at {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) (hmin2 : ∀ u : V, 2 ≤ G.degree u) {f : RotationFace G ρ}
    (hf : rotationFaceDegree G ρ f = 5) {d₀ : G.Dart} (hd₀ : d₀ ∈ rotationFaceDarts G ρ f)
    (rev : Bool) :
    ∃ (u : Fin 5 → V) (x : Fin 5 → G.Dart),
      u 0 = d₀.fst ∧
      [u 0, u 1, u 2, u 3, u 4].Nodup ∧
      (∀ i : Fin 5, G.Adj (u i) (u (i + 1))) ∧
      (∀ i : Fin 5, FaceIncident G ρ (u i) f) ∧
      (∀ i : Fin 5, x i ∈ rotationFaceDarts G ρ f ∧
        ((x i).fst = u i ∧ (x i).snd = u (i + 1) ∨
         (x i).fst = u (i + 1) ∧ (x i).snd = u i)) ∧
      (∑ d ∈ rotationFaceDarts G ρ f, dischargeWeight G ρ d.fst f =
        ∑ i : Fin 5, dischargeWeight G ρ (u i) f) ∧
      (∀ w : V, FaceIncident G ρ w f → ∃ i : Fin 5, u i = w) ∧
      (if rev then
          rotationFaceOf G ρ (x 4).symm = rotationFaceOf G ρ d₀.symm ∧
          rotationFaceOf G ρ (x 0).symm =
            rotationFaceOf G ρ (rotationFacePerm G ρ (rotationFacePerm G ρ
              (rotationFacePerm G ρ (rotationFacePerm G ρ d₀)))).symm
        else
          rotationFaceOf G ρ (x 0).symm = rotationFaceOf G ρ d₀.symm ∧
          rotationFaceOf G ρ (x 4).symm =
            rotationFaceOf G ρ (rotationFacePerm G ρ (rotationFacePerm G ρ
              (rotationFacePerm G ρ (rotationFacePerm G ρ d₀)))).symm) := by
  obtain rfl : rotationFaceOf G ρ d₀ = f := (mem_rotationFaceDarts_iff G ρ).mp hd₀
  obtain ⟨_, h01, h12, h23, h34, h40, hnd, hdarts⟩ := fiveFace_spec hρ hmin2 hf
  let d₁ := rotationFacePerm G ρ d₀
  let d₂ := rotationFacePerm G ρ d₁
  let d₃ := rotationFacePerm G ρ d₂
  let d₄ := rotationFacePerm G ρ d₃
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnd'
  rcases hnd' with ⟨⟨n01, n02, n03, n04⟩, ⟨n12, n13, n14⟩, ⟨n23, n24⟩, n34⟩
  have ne_d : ∀ {a b : G.Dart}, a.fst ≠ b.fst → a ≠ b :=
    fun h heq ↦ h (congrArg (fun d : G.Dart ↦ d.fst) heq)
  have hsum5 : ∑ d ∈ rotationFaceDarts G ρ (rotationFaceOf G ρ d₀),
      dischargeWeight G ρ d.fst (rotationFaceOf G ρ d₀) =
      dischargeWeight G ρ d₀.fst (rotationFaceOf G ρ d₀) +
      dischargeWeight G ρ d₁.fst (rotationFaceOf G ρ d₀) +
      dischargeWeight G ρ d₂.fst (rotationFaceOf G ρ d₀) +
      dischargeWeight G ρ d₃.fst (rotationFaceOf G ρ d₀) +
      dischargeWeight G ρ d₄.fst (rotationFaceOf G ρ d₀) := by
    have hn0 : d₀ ∉ ({d₁, d₂, d₃, d₄} : Finset G.Dart) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨ne_d n01, ne_d n02, ne_d n03, ne_d n04⟩
    have hn1 : d₁ ∉ ({d₂, d₃, d₄} : Finset G.Dart) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨ne_d n12, ne_d n13, ne_d n14⟩
    have hn2 : d₂ ∉ ({d₃, d₄} : Finset G.Dart) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨ne_d n23, ne_d n24⟩
    dsimp only [d₁, d₂, d₃, d₄] at hn0 hn1 hn2 ⊢
    rw [hdarts, Finset.sum_insert hn0, Finset.sum_insert hn1, Finset.sum_insert hn2,
      Finset.sum_pair (ne_d n34)]
    ring
  have hd_mem : d₀ ∈ rotationFaceDarts G ρ (rotationFaceOf G ρ d₀) ∧
      d₁ ∈ rotationFaceDarts G ρ (rotationFaceOf G ρ d₀) ∧
      d₂ ∈ rotationFaceDarts G ρ (rotationFaceOf G ρ d₀) ∧
      d₃ ∈ rotationFaceDarts G ρ (rotationFaceOf G ρ d₀) ∧
      d₄ ∈ rotationFaceDarts G ρ (rotationFaceOf G ρ d₀) := by
    rw [hdarts]; simp [d₁, d₂, d₃, d₄]
  cases rev
  · refine ⟨![d₀.fst, d₁.fst, d₂.fst, d₃.fst, d₄.fst], ![d₀, d₁, d₂, d₃, d₄], rfl, hnd, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i
      · exact h01 ▸ d₀.adj
      · exact h12 ▸ d₁.adj
      · exact h23 ▸ d₂.adj
      · exact h34 ▸ d₃.adj
      · exact h40 ▸ d₄.adj
    · intro i; fin_cases i
      · exact faceIncident_of_mem_darts hd_mem.1
      · exact faceIncident_of_mem_darts hd_mem.2.1
      · exact faceIncident_of_mem_darts hd_mem.2.2.1
      · exact faceIncident_of_mem_darts hd_mem.2.2.2.1
      · exact faceIncident_of_mem_darts hd_mem.2.2.2.2
    · intro i; fin_cases i
      · exact ⟨hd_mem.1, Or.inl ⟨rfl, h01⟩⟩
      · exact ⟨hd_mem.2.1, Or.inl ⟨rfl, h12⟩⟩
      · exact ⟨hd_mem.2.2.1, Or.inl ⟨rfl, h23⟩⟩
      · exact ⟨hd_mem.2.2.2.1, Or.inl ⟨rfl, h34⟩⟩
      · exact ⟨hd_mem.2.2.2.2, Or.inl ⟨rfl, h40⟩⟩
    · rw [hsum5, Fin.sum_univ_five]; simp [Matrix.cons_val_zero, Matrix.cons_val_one]
    · intro w hw
      obtain ⟨d, hd, rfl⟩ := faceIncident_iff.mp hw
      rw [hdarts] at hd
      rcases by simpa using hd with rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
    · exact ⟨rfl, rfl⟩
  · have hnd_rev : [d₀.fst, d₄.fst, d₃.fst, d₂.fst, d₁.fst].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨n04, n03, n02, n01⟩, ⟨Ne.symm n34, Ne.symm n24, Ne.symm n14⟩,
        ⟨Ne.symm n23, Ne.symm n13⟩, Ne.symm n12⟩
    refine ⟨![d₀.fst, d₄.fst, d₃.fst, d₂.fst, d₁.fst], ![d₄, d₃, d₂, d₁, d₀], rfl, hnd_rev, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i
      · exact (h40 ▸ d₄.adj).symm
      · exact (h34 ▸ d₃.adj).symm
      · exact (h23 ▸ d₂.adj).symm
      · exact (h12 ▸ d₁.adj).symm
      · exact (h01 ▸ d₀.adj).symm
    · intro i; fin_cases i
      · exact faceIncident_of_mem_darts hd_mem.1
      · exact faceIncident_of_mem_darts hd_mem.2.2.2.2
      · exact faceIncident_of_mem_darts hd_mem.2.2.2.1
      · exact faceIncident_of_mem_darts hd_mem.2.2.1
      · exact faceIncident_of_mem_darts hd_mem.2.1
    · intro i; fin_cases i
      · exact ⟨hd_mem.2.2.2.2, Or.inr ⟨rfl, h40⟩⟩
      · exact ⟨hd_mem.2.2.2.1, Or.inr ⟨rfl, h34⟩⟩
      · exact ⟨hd_mem.2.2.1, Or.inr ⟨rfl, h23⟩⟩
      · exact ⟨hd_mem.2.1, Or.inr ⟨rfl, h12⟩⟩
      · exact ⟨hd_mem.1, Or.inr ⟨rfl, h01⟩⟩
    · rw [hsum5, Fin.sum_univ_five]; simp [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · intro w hw
      obtain ⟨d, hd, rfl⟩ := faceIncident_iff.mp hw
      rw [hdarts] at hd
      rcases by simpa using hd with rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
    · exact ⟨rfl, rfl⟩

/-- Align a `5`-face traversal at a `4`-vertex `u 0 = v` incident to two distinct `4`-faces
`l ≠ f₁` so that `rotationFaceOf G ρ (x 4).symm = l` and `rotationFaceOf G ρ (x 0).symm = f₁`. -/
private lemma fiveFace_oriented_flanked {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    {f l f₁ : RotationFace G ρ} (hf : rotationFaceDegree G ρ f = 5)
    (hne : l ≠ f₁) (hl4 : rotationFaceDegree G ρ l = 4) (hf1_4 : rotationFaceDegree G ρ f₁ = 4)
    {v : V} (hv : G.degree v = 4) (hif : FaceIncident G ρ v f)
    (hil : FaceIncident G ρ v l) (hi1 : FaceIncident G ρ v f₁) :
    ∃ (u : Fin 5 → V) (x : Fin 5 → G.Dart),
      u 0 = v ∧
      [u 0, u 1, u 2, u 3, u 4].Nodup ∧
      (∀ i : Fin 5, G.Adj (u i) (u (i + 1))) ∧
      (∀ i : Fin 5, FaceIncident G ρ (u i) f) ∧
      (∀ i : Fin 5, x i ∈ rotationFaceDarts G ρ f ∧
        ((x i).fst = u i ∧ (x i).snd = u (i + 1) ∨
         (x i).fst = u (i + 1) ∧ (x i).snd = u i)) ∧
      (∑ d ∈ rotationFaceDarts G ρ f, dischargeWeight G ρ d.fst f =
        ∑ i : Fin 5, dischargeWeight G ρ (u i) f) ∧
      (∀ w : V, FaceIncident G ρ w f → ∃ i : Fin 5, u i = w) ∧
      rotationFaceOf G ρ (x 4).symm = l ∧
      rotationFaceOf G ρ (x 0).symm = f₁ := by
  have hmin2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by have := h.three_le_degree u; omega
  obtain ⟨d₀, hd₀, rfl⟩ := faceIncident_iff.mp hif
  obtain ⟨_, hflank⟩ :=
    fourVertex_fiveFace_flanked_by_two_fourFaces h hρ hv hne hl4 hf1_4 hil hi1 hif hf
  obtain rfl : rotationFaceOf G ρ d₀ = f := (mem_rotationFaceDarts_iff G ρ).mp hd₀
  obtain ⟨_, h01, _, _, _, h40, hnd, hdarts⟩ := fiveFace_spec hρ hmin2 hf
  let d₄ := rotationFacePerm G ρ (rotationFacePerm G ρ
    (rotationFacePerm G ρ (rotationFacePerm G ρ d₀)))
  have hd4_mem : d₄ ∈ rotationFaceDarts G ρ (rotationFaceOf G ρ d₀) := by
    rw [hdarts]; simp [d₄]
  have hd4_snd : d₄.snd = d₀.fst := h40
  have hfl0 := hflank d₀ hd₀ (Or.inl rfl)
  have hfl4 := hflank d₄ hd4_mem (Or.inr hd4_snd)
  have hne_04 : rotationFaceOf G ρ d₀.symm ≠ rotationFaceOf G ρ d₄.symm := fun heq ↦ by
    have h4deg : rotationFaceDegree G ρ (rotationFaceOf G ρ d₀.symm) = 4 := by
      rcases hfl0 with h0 | h0 <;> rw [h0] <;> assumption
    have hcard := card_shared_edges_fourFace_fiveFace_le_one hρ h.three_le_degree h.cliqueFree
      h4deg hf
    have he1 : s(d₀.fst, d₀.snd) ∈
        rotationFaceEdges G ρ (rotationFaceOf G ρ d₀.symm) ∩
        rotationFaceEdges G ρ (rotationFaceOf G ρ d₀) :=
      Finset.mem_inter.mpr
        ⟨(mem_rotationFaceEdges_iff G ρ).mpr
            ⟨d₀.symm, (mem_rotationFaceDarts_iff G ρ).mpr rfl, by simp [Sym2.eq_swap]⟩,
         (mem_rotationFaceEdges_iff G ρ).mpr ⟨d₀, hd₀, rfl⟩⟩
    have he2 : s(d₄.fst, d₄.snd) ∈
        rotationFaceEdges G ρ (rotationFaceOf G ρ d₀.symm) ∩
        rotationFaceEdges G ρ (rotationFaceOf G ρ d₀) :=
      Finset.mem_inter.mpr
        ⟨(mem_rotationFaceEdges_iff G ρ).mpr
            ⟨d₄.symm, (mem_rotationFaceDarts_iff G ρ).mpr heq.symm, by simp [Sym2.eq_swap]⟩,
         (mem_rotationFaceEdges_iff G ρ).mpr ⟨d₄, hd4_mem, rfl⟩⟩
    have hne_e : s(d₀.fst, d₀.snd) ≠ s(d₄.fst, d₄.snd) := fun he ↦ by
      rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact d₄.fst_ne_snd (h1.symm.trans hd4_snd.symm)
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
        exact hnd.2.1.2.2 (h01.symm.trans h2)
    have hsub2 : ({s(d₀.fst, d₀.snd), s(d₄.fst, d₄.snd)} : Finset (Sym2 V)) ⊆
        rotationFaceEdges G ρ (rotationFaceOf G ρ d₀.symm) ∩
        rotationFaceEdges G ρ (rotationFaceOf G ρ d₀) := by
      intro e he; rcases by simpa using he with rfl | rfl <;> assumption
    have := (Finset.card_le_card hsub2).trans hcard
    rw [Finset.card_pair hne_e] at this; omega
  rcases hfl0 with h0l | h01' <;> rcases hfl4 with h4l | h41
  · exact absurd (h0l.trans h4l.symm) hne_04
  · obtain ⟨u, x, hu0, hnd', hadj, hinc, hx, hsum, hcov, hrev⟩ :=
      fiveFace_oriented_at hρ hmin2 hf hd₀ true
    exact ⟨u, x, hu0, hnd', hadj, hinc, hx, hsum, hcov, hrev.1.trans h0l, hrev.2.trans h41⟩
  · obtain ⟨u, x, hu0, hnd', hadj, hinc, hx, hsum, hcov, hfwd⟩ :=
      fiveFace_oriented_at hρ hmin2 hf hd₀ false
    exact ⟨u, x, hu0, hnd', hadj, hinc, hx, hsum, hcov, hfwd.2.trans h4l, hfwd.1.trans h01'⟩
  · exact absurd (h01'.trans h41.symm) hne_04

/-- Helper: in a minimal counterexample, a `5`-face `f` containing a very weak `4`-vertex `v` with
`dischargeWeight G ρ v f = 0` satisfies `1 ≤ ∑ d ∈ f, ω(d.fst → f)`. -/
private lemma fiveFace_sum_ge_one_of_veryWeak_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    {f : RotationFace G ρ} (hf : rotationFaceDegree G ρ f = 5)
    {v : V} (hif : FaceIncident G ρ v f) (hvw : IsVeryWeakFourVertex G ρ v)
    (hz : dischargeWeight G ρ v f = 0) :
    1 ≤ ∑ d ∈ rotationFaceDarts G ρ f, dischargeWeight G ρ d.fst f := by
  have hmin := h.three_le_degree
  have hmin2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by have := hmin u; omega
  obtain ⟨hv, l, _, _, hil, _, hl, _, _⟩ := isVeryWeakFourVertex_iff.mp hvw
  obtain ⟨hl4, hc_l⟩ := faceThreeVertexCount_eq_two_of_isLightFourFace hρ hmin2 hl
  have hex4443 :
      ∃ f₁ : RotationFace G ρ, FaceIncident G ρ v f₁ ∧ IsFourFourFourThreeFace G ρ f₁ := by
    by_contra hno
    rw [dischargeWeight_veryWeakFour_five_of_no_4443 h hρ hvw hif hf hno] at hz; norm_num at hz
  obtain ⟨f₁, hi1, hf1⟩ := hex4443
  have hnsp : ¬ IsSpecialFiveFace G ρ v f := fun hsp ↦ by
    rw [dischargeWeight_veryWeakFour_five_special h hρ hvw hif hf hsp] at hz; norm_num at hz
  have hf1_4 : rotationFaceDegree G ρ f₁ = 4 :=
    (isFourFaceDeg_iff.mp (isFourFourFourThreeFace_iff.mp hf1)).1
  have hf1_c : faceThreeVertexCount G ρ f₁ = 1 := by
    obtain ⟨_, d₀, hd₀, hdeg⟩ := isFourFaceDeg_iff.mp (isFourFourFourThreeFace_iff.mp hf1)
    rw [faceThreeVertexCount_fourFace_eq_fi hρ hmin2 hf1_4 hd₀]
    rcases hdeg with ⟨k0, k1, k2, k3⟩ | ⟨k0, k3, k2, k1⟩ <;> (rw [k0, k1, k2, k3]; decide)
  have hne_lf1 : l ≠ f₁ := fun heq ↦ by rw [← heq, hc_l] at hf1_c; omega
  have hl_4533 : IsFourFiveThreeThreeFace G ρ l := by
    rcases isLightFourFace_iff.mp hl with h1 | h2 | h3
    · exact absurd (h.no_4443_4433_inter hρ hv hf1 h1 hi1 hil) False.elim
    · exact h2
    · exact absurd (h.no_4443_4353_inter hρ hv hf1 h3 hi1 hil) False.elim
  obtain ⟨u, x, hu0, hnd, hadj, hinc, hx, hsum, _, hx4l, hx0f1⟩ :=
    fiveFace_oriented_flanked h hρ hf hne_lf1 hl4 hf1_4 hv hif hil hi1
  rw [← hu0] at hv hil hi1 hvw hnsp hif hz
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnd'
  rcases hnd' with ⟨⟨n01, n02, n03, n04⟩, ⟨n12, n13, n14⟩, ⟨n23, n24⟩, n34⟩
  have hsum_ge : ∀ i j : Fin 5, i ≠ j →
      dischargeWeight G ρ (u i) f + dischargeWeight G ρ (u j) f ≤
      ∑ d ∈ rotationFaceDarts G ρ f, dischargeWeight G ρ d.fst f := fun i j hij ↦ by
    rw [hsum]
    have hnn : ∀ k : Fin 5, 0 ≤ dischargeWeight G ρ (u k) f := fun k ↦
      dischargeWeight_nonneg (u k) f
    have hpair : dischargeWeight G ρ (u i) f + dischargeWeight G ρ (u j) f =
        ∑ k ∈ ({i, j} : Finset (Fin 5)), dischargeWeight G ρ (u k) f := by
      rw [Finset.sum_pair hij]
    rw [hpair]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦ hnn k
  obtain ⟨y₁, y₂, y₃, hndy, e0y1, ey1y2, ey2y3, ey30, dy1, dy2, dy3, esvy1, esvy3⟩ :=
    fourFace_at_fourFiveThreeThree hρ hmin2 hv hl_4533 hil
  have hy_edges : ∀ w : V, s(u 0, w) ∈ rotationFaceEdges G ρ l → w = y₁ ∨ w = y₃ := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hor⟩ :=
      fourFace_cycle_at hρ hmin2 hl4 hil
    have hy1_ne_y3 : y₁ ≠ y₃ := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndy
      exact hndy.2.1.2
    intro w hw
    have hadj_w : G.Adj (u 0) w := by
      obtain ⟨d, _, hd⟩ := (mem_rotationFaceEdges_iff G ρ).mp hw
      rcases Sym2.eq_iff.mp hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; exact d.adj
      · rw [← h1, ← h2]; exact d.adj.symm
    rcases hor y₁ e0y1 esvy1 with rfl | rfl <;> rcases hor y₃ ey30.symm esvy3 with rfl | rfl
    · exact absurd rfl hy1_ne_y3
    · exact hor w hadj_w hw
    · exact (hor w hadj_w hw).symm
    · exact absurd rfl hy1_ne_y3
  have he4l : s(u 0, u 4) ∈ rotationFaceEdges G ρ l := by
    refine (mem_rotationFaceEdges_iff G ρ).mpr ⟨(x 4).symm,
      (mem_rotationFaceDarts_iff G ρ).mpr hx4l, ?_⟩
    rcases (hx 4).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, Sym2.eq_swap]
  have hu4_eq : u 4 = y₁ := by
    rcases hy_edges (u 4) he4l with heq | heq
    · exact heq
    · exfalso; apply hnsp
      refine isSpecialFiveFace_iff.mpr ⟨Or.inr hvw, hf, x 4, (hx 4).1, ?_, by rw [hx4l]; exact hl⟩
      rcases (hx 4).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2, by rw [h1, heq, dy3]⟩
      · exact Or.inl ⟨h1, by rw [h2, heq, dy3]⟩
  have du4 : G.degree (u 4) = 5 := hu4_eq ▸ dy1
  have hw4 : dischargeWeight G ρ (u 4) f = 2 / 3 :=
    dischargeWeight_fivePlus_five (by omega) (hinc 4) hf
  have hi_u1_f1 : FaceIncident G ρ (u 1) f₁ := by
    rcases (hx 0).2 with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2 ▸ hx0f1 ▸ faceIncident_symm_snd (x 0)
    · exact h1 ▸ hx0f1 ▸ faceIncident_symm_fst hρ (x 0)
  have du1_le4 : G.degree (u 1) ≤ 4 := by
    obtain ⟨_, d₀, hd₀, hdeg⟩ := isFourFaceDeg_iff.mp (isFourFourFourThreeFace_iff.mp hf1)
    obtain rfl : rotationFaceOf G ρ d₀ = f₁ := (mem_rotationFaceDarts_iff G ρ).mp hd₀
    obtain ⟨d, hd, hfst⟩ := faceIncident_iff.mp hi_u1_f1
    rw [(fourFace_spec hρ hmin2 hf1_4).2.2.2.2.2.2.2.2.2.2.2] at hd
    rcases by simpa only [Finset.mem_insert, Finset.mem_singleton] using hd with
      rfl | rfl | rfl | rfl <;>
      (rw [← hfst]; rcases hdeg with ⟨k0, k1, k2, k3⟩ | ⟨k0, k3, k2, k1⟩ <;> omega)
  have du1_cases : G.degree (u 1) = 4 ∨ G.degree (u 1) = 3 := by have := hmin (u 1); omega
  rcases du1_cases with du1_4 | du1_3
  · rcases strong_or_veryWeak_on_one_three_fourFace h hρ du1_4 hf1_4 hf1_c hi_u1_f1 with hs | hvw1
    · have hw1 : dischargeWeight G ρ (u 1) f = 1 / 3 :=
        dischargeWeight_strongFour_five hs (hinc 1) hf
      linarith [hsum_ge 4 1 (by decide)]
    · exact absurd (h.two_veryWeakFourVertex_not_on_4443_face hρ hf1_4 hf1_c n01 hi1 hi_u1_f1
        hvw hvw1) False.elim
  · have du2_ne3 : G.degree (u 2) ≠ 3 := fun du2_3 ↦ by
      have hnd_p : [y₂, y₃, u 0, u 1, u 2].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true] at hndy ⊢
        have ny3_u1 : y₃ ≠ u 1 := fun heq ↦ by
          have he1 : s(u 0, u 1) ∈ rotationFaceEdges G ρ f₁ := by
            refine (mem_rotationFaceEdges_iff G ρ).mpr ⟨(x 0).symm,
              (mem_rotationFaceDarts_iff G ρ).mpr hx0f1, ?_⟩
            rcases (hx 0).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, Sym2.eq_swap]
          obtain ⟨d₁', hd1', hs1⟩ := (mem_rotationFaceEdges_iff G ρ).mp (heq ▸ esvy3)
          obtain ⟨d₂', hd2', hs2⟩ := (mem_rotationFaceEdges_iff G ρ).mp he1
          exact disjoint_faceEdges_of_fourFace hρ hmin h.cliqueFree h.hasNoNormAdjFourCycle
            hne_lf1 hl4 hf1_4 hd1' hd2' (hs1.trans hs2.symm)
        have ny3_u2 : y₃ ≠ u 2 := fun heq ↦
          not_adj_of_cliqueFree_fi h.cliqueFree (hadj 0) (hadj 1) (heq ▸ ey30.symm)
        have ny2_u1 : y₂ ≠ u 1 := fun heq ↦
          not_adj_of_cliqueFree_fi h.cliqueFree (hadj 0) (heq ▸ ey2y3) ey30.symm
        have ny2_u2 : y₂ ≠ u 2 := fun heq ↦ by
          have e42 : G.Adj (u 4) (u 2) := hu4_eq ▸ heq ▸ ey1y2
          exact not_adj_of_cliqueFree_fi h.cliqueFree (hadj 2) (hadj 3) e42.symm
        exact ⟨⟨hndy.2.2, Ne.symm hndy.1.2.1, ny2_u1, ny2_u2⟩,
          ⟨Ne.symm hndy.1.2.2, ny3_u1, ny3_u2⟩, ⟨n01, n02⟩, n12⟩
      exact h.no_33433_path hnd_p ey2y3 ey30 (hadj 0) (hadj 1) dy2 dy3 hv du1_3 du2_3
    have du2_4ge : 4 ≤ G.degree (u 2) := by have := hmin (u 2); omega
    rcases Nat.eq_or_lt_of_le du2_4ge with du2_4 | du2_5
    · let g₁ := rotationFaceOf G ρ (x 1).symm
      have hi_u1_g1 : FaceIncident G ρ (u 1) g₁ := by
        rcases (hx 1).2 with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1 ▸ faceIncident_symm_fst hρ (x 1)
        · exact h2 ▸ faceIncident_symm_snd (x 1)
      have hne_g1_f1 : g₁ ≠ f₁ := fun heq ↦ by
        have hcard := card_shared_edges_fourFace_fiveFace_le_one hρ hmin h.cliqueFree hf1_4 hf
        have hmem_e : ∀ i : Fin 5, rotationFaceOf G ρ (x i).symm = f₁ →
            s(u i, u (i + 1)) ∈ rotationFaceEdges G ρ f₁ ∩ rotationFaceEdges G ρ f := fun i hi ↦
          Finset.mem_inter.mpr
            ⟨(mem_rotationFaceEdges_iff G ρ).mpr
                ⟨(x i).symm, (mem_rotationFaceDarts_iff G ρ).mpr hi, by
                  rcases (hx i).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, Sym2.eq_swap]⟩,
             (mem_rotationFaceEdges_iff G ρ).mpr
                ⟨x i, (hx i).1, by
                  rcases (hx i).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, Sym2.eq_swap]⟩⟩
        have hne_e : s(u 0, u 1) ≠ s(u 1, u 2) := fun h' ↦ by
          rcases Sym2.eq_iff.mp h' with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact n01 h1
          · exact n02 h1
        have hsub2 : ({s(u 0, u 1), s(u 1, u 2)} : Finset (Sym2 V)) ⊆
            rotationFaceEdges G ρ f₁ ∩ rotationFaceEdges G ρ f := by
          intro e he; rcases by simpa using he with rfl | rfl
          · exact hmem_e 0 hx0f1
          · exact hmem_e 1 heq
        have := (Finset.card_le_card hsub2).trans hcard
        rw [Finset.card_pair hne_e] at this; omega
      have hg1_ge5 : 5 ≤ rotationFaceDegree G ρ g₁ := by
        have h4ge := four_le_rotationFaceDegree_of_cliqueFree hρ hmin2 h.cliqueFree g₁
        have hne4 : rotationFaceDegree G ρ g₁ ≠ 4 := fun h4 ↦
          hne_g1_f1 (h.three_vertex_unique_fourFace hρ du1_3 h4 hf1_4 hi_u1_g1 hi_u1_f1)
        omega
      have hx1_f : rotationFaceOf G ρ (x 1) = f := (mem_rotationFaceDarts_iff G ρ).mp (hx 1).1
      have hx1_u2 : (x 1).fst = u 2 ∨ (x 1).snd = u 2 := by
        rcases (hx 1).2 with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Or.inr h2
        · exact Or.inl h1
      have ⟨hnw2, hnvw2⟩ := not_weak_or_veryWeak_of_two_adj_fivePlus h hρ du2_4.symm hx1_u2
        (by rw [hx1_f, hf]) hg1_ge5
      have hw2 : dischargeWeight G ρ (u 2) f = 1 / 3 := by
        rcases h.fourVertex_taxonomy_exhaustive hρ du2_4.symm with hs | hn | hw | hvw
        · exact dischargeWeight_strongFour_five hs (hinc 2) hf
        · exact dischargeWeight_normalFour_five h hρ hn (hinc 2) hf
        · exact absurd hw hnw2
        · exact absurd hvw hnvw2
      linarith [hsum_ge 4 2 (by decide)]
    · have hw2 : dischargeWeight G ρ (u 2) f = 2 / 3 :=
        dischargeWeight_fivePlus_five du2_5 (hinc 2) hf
      linarith [hsum_ge 4 2 (by decide)]

/-- Helper: on a `(4, 4, 4, 4, 4)`-face where every vertex sends at least `1/6`, the sum of
transferred charges is at least `1` (otherwise all five vertices would be weak `4`-vertices,
forcing the five adjacent faces to alternate light and non-light around an odd `5`-cycle). -/
private lemma fiveFace_sum_ge_one_of_all_four {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    {f : RotationFace G ρ} (hf : rotationFaceDegree G ρ f = 5)
    {u : Fin 5 → V} {x : Fin 5 → G.Dart}
    (hnd : [u 0, u 1, u 2, u 3, u 4].Nodup)
    (hinc : ∀ i : Fin 5, FaceIncident G ρ (u i) f)
    (hx : ∀ i : Fin 5, x i ∈ rotationFaceDarts G ρ f ∧
      ((x i).fst = u i ∧ (x i).snd = u (i + 1) ∨ (x i).fst = u (i + 1) ∧ (x i).snd = u i))
    (hdeg4 : ∀ i : Fin 5, G.degree (u i) = 4)
    (hno0 : ∀ i : Fin 5, (1 / 6 : ℚ) ≤ dischargeWeight G ρ (u i) f) :
    1 ≤ ∑ i : Fin 5, dischargeWeight G ρ (u i) f := by
  have hmin := h.three_le_degree
  have hmin2 : ∀ w : V, 2 ≤ G.degree w := fun w ↦ by have := hmin w; omega
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnd'
  rcases hnd' with ⟨⟨n01, n02, n03, n04⟩, ⟨n12, n13, n14⟩, ⟨n23, n24⟩, n34⟩
  by_contra hlt
  have hsum5 : ∑ i : Fin 5, dischargeWeight G ρ (u i) f =
      dischargeWeight G ρ (u 0) f + dischargeWeight G ρ (u 1) f +
      dischargeWeight G ρ (u 2) f + dischargeWeight G ρ (u 3) f +
      dischargeWeight G ρ (u 4) f := by rw [Fin.sum_univ_five]
  have hall_lt : ∀ i : Fin 5, dischargeWeight G ρ (u i) f < 1 / 3 := fun i ↦ by
    by_contra hge
    push Not at hge
    have h0 := hno0 0; have h1 := hno0 1; have h2 := hno0 2
    have h3 := hno0 3; have h4 := hno0 4
    rw [hsum5] at hlt
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by fin_cases i <;> simp) with
      rfl | rfl | rfl | rfl | rfl <;> linarith
  have hall_wk : ∀ i : Fin 5, IsWeakFourVertex G ρ (u i) := fun i ↦ by
    rcases h.fourVertex_taxonomy_exhaustive hρ (hdeg4 i) with hs | hn | hwk | hvwk
    · linarith [hall_lt i, dischargeWeight_strongFour_five hs (hinc i) hf]
    · linarith [hall_lt i, dischargeWeight_normalFour_five h hρ hn (hinc i) hf]
    · exact hwk
    · exfalso
      have hne0 : dischargeWeight G ρ (u i) f ≠ 0 := by linarith [hno0 i]
      by_cases hex4443 : ∃ f' : RotationFace G ρ,
          FaceIncident G ρ (u i) f' ∧ IsFourFourFourThreeFace G ρ f'
      · by_cases hsp : IsSpecialFiveFace G ρ (u i) f
        · linarith [hall_lt i,
            dischargeWeight_veryWeakFour_five_special h hρ hvwk (hinc i) hf hsp]
        · exact hne0 (dischargeWeight_veryWeakFour_five_nonSpecial_of_4443 h hρ hvwk
            (hinc i) hf hsp hex4443)
      · linarith [hall_lt i,
          dischargeWeight_veryWeakFour_five_of_no_4443 h hρ hvwk (hinc i) hf hex4443]
  let P : Fin 5 → Prop := fun i ↦ IsLightFourFace G ρ (rotationFaceOf G ρ (x i).symm)
  have halt : ∀ i : Fin 5, P i ↔ ¬ P (i + 1) := fun i ↦ by
    have hwk := hall_wk (i + 1)
    obtain ⟨di4, li, gi, hne_i, hili, higi, hli, hgi4, hgic⟩ := isWeakFourVertex_iff.mp hwk
    obtain ⟨hli4, _⟩ := faceThreeVertexCount_eq_two_of_isLightFourFace hρ hmin2 hli
    obtain ⟨_, hfl⟩ := fourVertex_fiveFace_flanked_by_two_fourFaces h hρ di4 hne_i hli4 hgi4
      hili higi (hinc (i + 1)) hf
    have hxi_v : (x i).fst = u (i + 1) ∨ (x i).snd = u (i + 1) := by
      rcases (hx i).2 with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact Or.inr h2; exact Or.inl h1]
    have hxi1_v : (x (i + 1)).fst = u (i + 1) ∨ (x (i + 1)).snd = u (i + 1) := by
      rcases (hx (i + 1)).2 with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact Or.inl h1; exact Or.inr h2]
    have hne_sym : rotationFaceOf G ρ (x i).symm ≠ rotationFaceOf G ρ (x (i + 1)).symm := by
      intro heq
      have h4d : rotationFaceDegree G ρ (rotationFaceOf G ρ (x i).symm) = 4 := by
        rcases hfl (x i) (hx i).1 hxi_v with h_l | h_g
        · rw [h_l]; exact hli4
        · rw [h_g]; exact hgi4
      have hcard := card_shared_edges_fourFace_fiveFace_le_one hρ hmin h.cliqueFree h4d hf
      have he_a : s(u i, u (i + 1)) ∈
          rotationFaceEdges G ρ (rotationFaceOf G ρ (x i).symm) ∩ rotationFaceEdges G ρ f :=
        Finset.mem_inter.mpr
          ⟨(mem_rotationFaceEdges_iff G ρ).mpr
              ⟨(x i).symm, (mem_rotationFaceDarts_iff G ρ).mpr rfl, by
                rcases (hx i).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, Sym2.eq_swap]⟩,
           (mem_rotationFaceEdges_iff G ρ).mpr ⟨x i, (hx i).1, by
              rcases (hx i).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, Sym2.eq_swap]⟩⟩
      have hadd : i + 1 + 1 = i + 2 := add_assoc i 1 1
      have he_b : s(u (i + 1), u (i + 2)) ∈
          rotationFaceEdges G ρ (rotationFaceOf G ρ (x i).symm) ∩ rotationFaceEdges G ρ f :=
        Finset.mem_inter.mpr
          ⟨(mem_rotationFaceEdges_iff G ρ).mpr
              ⟨(x (i + 1)).symm, (mem_rotationFaceDarts_iff G ρ).mpr heq.symm, by
                rcases (hx (i + 1)).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                  simp [h1, h2, hadd, Sym2.eq_swap]⟩,
           (mem_rotationFaceEdges_iff G ρ).mpr ⟨x (i + 1), (hx (i + 1)).1, by
              rcases (hx (i + 1)).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                simp [h1, h2, hadd, Sym2.eq_swap]⟩⟩
      have hne_e : s(u i, u (i + 1)) ≠ s(u (i + 1), u (i + 2)) := fun h' ↦ by
        have hne_02 : u i ≠ u (i + 2) := by
          fin_cases i <;> first | exact n02 | exact n13 | exact n24 | exact Ne.symm n03 |
            exact Ne.symm n14
        have hne_01 : u i ≠ u (i + 1) := by
          fin_cases i <;> first | exact n01 | exact n12 | exact n23 | exact n34 | exact Ne.symm n04
        rcases Sym2.eq_iff.mp h' with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hne_01 h1
        · exact hne_02 h1
      have hsub2 : ({s(u i, u (i + 1)), s(u (i + 1), u (i + 2))} : Finset (Sym2 V)) ⊆
          rotationFaceEdges G ρ (rotationFaceOf G ρ (x i).symm) ∩ rotationFaceEdges G ρ f := by
        intro e he; rcases by simpa using he with rfl | rfl <;> assumption
      have := (Finset.card_le_card hsub2).trans hcard
      rw [Finset.card_pair hne_e] at this; omega
    have hgi_nl : ¬ IsLightFourFace G ρ gi := fun hgl ↦ by
      have := (faceThreeVertexCount_eq_two_of_isLightFourFace hρ hmin2 hgl).2; omega
    rcases hfl (x i) (hx i).1 hxi_v with h1l | h1g <;>
      rcases hfl (x (i + 1)) (hx (i + 1)).1 hxi1_v with h2l | h2g
    · exact absurd (h1l.trans h2l.symm) hne_sym
    · dsimp only [P]; rw [h1l, h2g]; exact ⟨fun _ ↦ hgi_nl, fun _ ↦ hli⟩
    · dsimp only [P]; rw [h1g, h2l]; exact ⟨fun h' ↦ absurd h' hgi_nl, fun h' ↦ absurd hli h'⟩
    · exact absurd (h1g.trans h2g.symm) hne_sym
  have h0 := halt 0; have h1 := halt 1; have h2 := halt 2
  have h3 := halt 3; have h4 := halt 4
  change P 4 ↔ ¬ P 0 at h4
  tauto

/-- Helper: in a minimal counterexample, a `5`-face `f` in which every `4⁺`-vertex sends at least
`1/6` and some weak `4`-vertex sends `1/6` satisfies `1 ≤ ∑ d ∈ f, ω(d.fst → f)`. -/
private lemma fiveFace_sum_ge_one_of_weak_sixth {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    {f : RotationFace G ρ} (hf : rotationFaceDegree G ρ f = 5)
    (hno0 : ∀ w : V, FaceIncident G ρ w f → 4 ≤ G.degree w →
      (1 / 6 : ℚ) ≤ dischargeWeight G ρ w f)
    {v : V} (hif : FaceIncident G ρ v f) (hw : IsWeakFourVertex G ρ v)
    (hnsp : ¬ IsSpecialFiveFace G ρ v f) :
    1 ≤ ∑ d ∈ rotationFaceDarts G ρ f, dischargeWeight G ρ d.fst f := by
  have hmin := h.three_le_degree
  have hmin2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by have := hmin u; omega
  obtain ⟨hv, l, f₁, hne_lf1, hil, hi1, hl, hf1_4, hf1_c⟩ := isWeakFourVertex_iff.mp hw
  obtain ⟨hl4, hc_l⟩ := faceThreeVertexCount_eq_two_of_isLightFourFace hρ hmin2 hl
  obtain ⟨u, x, hu0, hnd, hadj, hinc, hx, hsum, _, hx4l, hx0f1⟩ :=
    fiveFace_oriented_flanked h hρ hf hne_lf1 hl4 hf1_4 hv hif hil hi1
  rw [← hu0] at hv hil hi1 hw hnsp hif
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnd'
  rcases hnd' with ⟨⟨n01, n02, n03, n04⟩, ⟨n12, n13, n14⟩, ⟨n23, n24⟩, n34⟩
  have hnn : ∀ k : Fin 5, 0 ≤ dischargeWeight G ρ (u k) f := fun k ↦
    dischargeWeight_nonneg (u k) f
  have hsum_all : ∑ d ∈ rotationFaceDarts G ρ f, dischargeWeight G ρ d.fst f =
      dischargeWeight G ρ (u 0) f + dischargeWeight G ρ (u 1) f +
      dischargeWeight G ρ (u 2) f + dischargeWeight G ρ (u 3) f +
      dischargeWeight G ρ (u 4) f := by
    rw [hsum, Fin.sum_univ_five]
  have hi_u1_f1 : FaceIncident G ρ (u 1) f₁ := by
    rcases (hx 0).2 with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2 ▸ hx0f1 ▸ faceIncident_symm_snd (x 0)
    · exact h1 ▸ hx0f1 ▸ faceIncident_symm_fst hρ (x 0)
  have du1_4ge : 4 ≤ G.degree (u 1) := by
    have hne3 : G.degree (u 1) ≠ 3 := fun heq ↦ by
      obtain ⟨d, hd, hfst⟩ := faceIncident_iff.mp hi_u1_f1
      rw [faceThreeVertexCount_def] at hf1_c
      have hpos : 0 < ((rotationFaceDarts G ρ f₁).filter fun d ↦ G.degree d.fst = 3).card :=
        Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨hd, by rw [hfst, heq]⟩⟩
      omega
    have := hmin (u 1); omega
  have hw0 : dischargeWeight G ρ (u 0) f = 1 / 6 :=
    dischargeWeight_weakFour_nonSpecialFive h hρ hw (hinc 0) hf hnsp
  have hw1 : (1 / 6 : ℚ) ≤ dischargeWeight G ρ (u 1) f := hno0 (u 1) (hinc 1) du1_4ge
  have he4l : s(u 0, u 4) ∈ rotationFaceEdges G ρ l := by
    refine (mem_rotationFaceEdges_iff G ρ).mpr ⟨(x 4).symm,
      (mem_rotationFaceDarts_iff G ρ).mpr hx4l, ?_⟩
    rcases (hx 4).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, Sym2.eq_swap]
  have hu4_ne3 : G.degree (u 4) ≠ 3 := fun du4_3 ↦ hnsp (isSpecialFiveFace_iff.mpr
    ⟨Or.inl hw, hf, x 4, (hx 4).1, by
      rcases (hx 4).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2, by rw [h1, du4_3]⟩
      · exact Or.inl ⟨h1, by rw [h2, du4_3]⟩, by rw [hx4l]; exact hl⟩)
  have extract_l : ∀ {y₁ y₃ : V}, y₁ ≠ y₃ → G.Adj (u 0) y₁ → G.Adj (u 0) y₃ →
      s(u 0, y₁) ∈ rotationFaceEdges G ρ l → s(u 0, y₃) ∈ rotationFaceEdges G ρ l →
      G.degree y₃ = 3 → u 4 = y₁ := by
    intro y₁ y₃ hne e1 e3 es1 es3 dy3
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hor⟩ :=
      fourFace_cycle_at hρ hmin2 hl4 hil
    rcases hor y₁ e1 es1 with rfl | rfl <;> rcases hor y₃ e3 es3 with rfl | rfl
    · exact absurd rfl hne
    · rcases hor (u 4) (hadj 4).symm he4l with heq | heq
      · exact heq
      · exact absurd (heq ▸ dy3) hu4_ne3
    · rcases hor (u 4) (hadj 4).symm he4l with heq | heq
      · exact absurd (heq ▸ dy3) hu4_ne3
      · exact heq
    · exact absurd rfl hne
  rcases isLightFourFace_iff.mp hl with h4433 | h4533 | h4353
  · -- Subcase 1b: `l` is a `(4, 4, 3, 3)`-face.
    have h4433_ext : ∃ y₁ y₂ y₃ : V,
        [u 0, y₁, y₂, y₃].Nodup ∧
        G.Adj (u 0) y₁ ∧ G.Adj y₁ y₂ ∧ G.Adj y₂ y₃ ∧ G.Adj y₃ (u 0) ∧
        G.degree y₁ = 4 ∧ G.degree y₂ = 3 ∧ G.degree y₃ = 3 ∧
        s(u 0, y₁) ∈ rotationFaceEdges G ρ l ∧ s(y₁, y₂) ∈ rotationFaceEdges G ρ l ∧
        s(u 0, y₃) ∈ rotationFaceEdges G ρ l := by
      obtain ⟨d₀', x₁, x₂, x₃, hd₀', hfst0, hnd_c, e01, e12, e23, e30, hx1, hx2, hx3, es01, es30,
        _⟩ := fourFace_cycle_at hρ hmin2 hl4 hil
      obtain rfl : rotationFaceOf G ρ d₀' = l := (mem_rotationFaceDarts_iff G ρ).mp hd₀'
      have hd := fourFace_deg_at hρ hmin2 hl4 (isFourFourThreeThreeFace_iff.mp h4433)
      rw [← hx1, ← hx2, ← hx3] at hd
      obtain ⟨_, _, h12', h23', _, _, _, _, _, _, _, hdarts'⟩ := fourFace_spec hρ hmin2 hl4
      have es12 : s(x₁, x₂) ∈ rotationFaceEdges G ρ (rotationFaceOf G ρ d₀') := by
        refine (mem_rotationFaceEdges_iff G ρ).mpr
          ⟨rotationFacePerm G ρ d₀', by rw [hdarts']; simp, ?_⟩
        rw [← hx1, h12', ← hx2]
      have es23 : s(x₂, x₃) ∈ rotationFaceEdges G ρ (rotationFaceOf G ρ d₀') := by
        refine (mem_rotationFaceEdges_iff G ρ).mpr
          ⟨rotationFacePerm G ρ (rotationFacePerm G ρ d₀'), by rw [hdarts']; simp, ?_⟩
        rw [← hx2, h23', ← hx3]
      have es30' : s(u 0, x₃) ∈ rotationFaceEdges G ρ (rotationFaceOf G ρ d₀') := by
        rw [Sym2.eq_swap]; exact es30
      have hnd_rev : [u 0, x₃, x₂, x₁].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true] at hnd_c ⊢
        exact ⟨⟨hnd_c.1.2.2, hnd_c.1.2.1, hnd_c.1.1⟩, ⟨Ne.symm hnd_c.2.2, Ne.symm hnd_c.2.1.2⟩,
          Ne.symm hnd_c.2.1.1⟩
      rw [hfst0] at hd
      rcases hd with ⟨h0, h1, h2, h3⟩ | ⟨h0, h3, h2, h1⟩ | ⟨h1, h2, h3, h0⟩ | ⟨h1, h0, h3, h2⟩ |
          ⟨h2, h3, h0, h1⟩ | ⟨h2, h1, h0, h3⟩ | ⟨h3, h0, h1, h2⟩ | ⟨h3, h2, h1, h0⟩ <;>
        first
          | exact ⟨x₁, x₂, x₃, hnd_c, e01, e12, e23, e30, h1, h2, h3, es01, es12, es30'⟩
          | exact ⟨x₃, x₂, x₁, hnd_rev, e30.symm, e23.symm, e12.symm, e01.symm,
              h3, h2, h1, es30', by rw [Sym2.eq_swap]; exact es23, es01⟩
          | exact absurd hv (by omega)
    obtain ⟨y₁, y₂, y₃, hndy, e0y1, ey1y2, ey2y3, ey30, dy1, dy2, dy3, esvy1, esy1y2, esvy3⟩ :=
      h4433_ext
    have hndy' := hndy
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hndy'
    have hu4_eq : u 4 = y₁ := extract_l hndy'.2.1.2 e0y1 ey30.symm esvy1 esvy3 dy3
    have du4 : G.degree (u 4) = 4 := hu4_eq ▸ dy1
    have hw4 : (1 / 6 : ℚ) ≤ dischargeWeight G ρ (u 4) f := hno0 (u 4) (hinc 4) (by omega)
    by_cases h5ex : ∃ i : Fin 5, 5 ≤ G.degree (u i)
    · obtain ⟨i, hi5⟩ := h5ex
      have hi_ne0 : i ≠ 0 := fun h0 ↦ by rw [h0, hv] at hi5; omega
      have hi_ne4 : i ≠ 4 := fun h4 ↦ by rw [h4, du4] at hi5; omega
      have hwi : dischargeWeight G ρ (u i) f = 2 / 3 :=
        dischargeWeight_fivePlus_five hi5 (hinc i) hf
      rcases (show i = 1 ∨ i = 2 ∨ i = 3 by
          fin_cases i <;> first | exact absurd rfl hi_ne0 | exact absurd rfl hi_ne4 | simp) with
        rfl | rfl | rfl
      · linarith [hnn 2, hnn 3]
      · linarith [hnn 1, hnn 3]
      · linarith [hnn 1, hnn 2]
    · push Not at h5ex
      have du1 : G.degree (u 1) = 4 := by have := h5ex 1; omega
      have hle4 : ∀ i : Fin 5, G.degree (u i) = 3 ∨ G.degree (u i) = 4 := fun i ↦ by
        have := hmin (u i); have := h5ex i; omega
      have h_ge_13_of_adj_three : ∀ (k : Fin 5) (e_idx : Fin 5),
          G.degree (u k) = 4 →
          ((u e_idx = u k ∧ G.degree (u (e_idx + 1)) = 3) ∨
           (u (e_idx + 1) = u k ∧ G.degree (u e_idx) = 3)) →
          (1 / 3 : ℚ) ≤ dischargeWeight G ρ (u k) f := by
        intro k e_idx dk hed
        rcases h.fourVertex_taxonomy_exhaustive hρ dk with hs | hn | hwk | hvwk
        · rw [dischargeWeight_strongFour_five hs (hinc k) hf]
        · rw [dischargeWeight_normalFour_five h hρ hn (hinc k) hf]
        · obtain ⟨_, lk, gk, hne_k, hilk, higk, hlk, hgk4, hgkc⟩ := isWeakFourVertex_iff.mp hwk
          obtain ⟨hlk4, _⟩ := faceThreeVertexCount_eq_two_of_isLightFourFace hρ hmin2 hlk
          obtain ⟨_, hflk⟩ := fourVertex_fiveFace_flanked_by_two_fourFaces h hρ dk hne_k hlk4 hgk4
            hilk higk (hinc k) hf
          have hxe_v : (x e_idx).fst = u k ∨ (x e_idx).snd = u k := by
            rcases (hx e_idx).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hed with ⟨ha, _⟩ | ⟨ha, _⟩
            · exact Or.inl (h1.trans ha)
            · exact Or.inr (h2.trans ha)
            · exact Or.inr (h2.trans ha)
            · exact Or.inl (h1.trans ha)
          have hsym_l : rotationFaceOf G ρ (x e_idx).symm = lk := by
            rcases hflk (x e_idx) (hx e_idx).1 hxe_v with h_is_l | h_is_g
            · exact h_is_l
            · exfalso
              have hi3 : ∃ w : V, G.degree w = 3 ∧ FaceIncident G ρ w gk := by
                rcases (hx e_idx).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hed with ⟨_, d3⟩ | ⟨_, d3⟩
                · exact ⟨u (e_idx + 1), d3, h2 ▸ h_is_g ▸ faceIncident_symm_snd (x e_idx)⟩
                · exact ⟨u e_idx, d3, h1 ▸ h_is_g ▸ faceIncident_symm_fst hρ (x e_idx)⟩
                · exact ⟨u (e_idx + 1), d3, h1 ▸ h_is_g ▸ faceIncident_symm_fst hρ (x e_idx)⟩
                · exact ⟨u e_idx, d3, h2 ▸ h_is_g ▸ faceIncident_symm_snd (x e_idx)⟩
              obtain ⟨w, dw3, hiw⟩ := hi3
              obtain ⟨d, hd, hfst⟩ := faceIncident_iff.mp hiw
              rw [faceThreeVertexCount_def] at hgkc
              have hpos :
                  0 < ((rotationFaceDarts G ρ gk).filter fun d ↦ G.degree d.fst = 3).card :=
                Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨hd, by rw [hfst, dw3]⟩⟩
              omega
          have hsp_k : IsSpecialFiveFace G ρ (u k) f := by
            refine isSpecialFiveFace_iff.mpr ⟨Or.inl hwk, hf, x e_idx, (hx e_idx).1, ?_,
              by rw [hsym_l]; exact hlk⟩
            rcases (hx e_idx).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hed with ⟨ha, d3⟩ | ⟨ha, d3⟩
            · exact Or.inl ⟨h1.trans ha, by rw [h2, d3]⟩
            · exact Or.inr ⟨h2.trans ha, by rw [h1, d3]⟩
            · exact Or.inr ⟨h2.trans ha, by rw [h1, d3]⟩
            · exact Or.inl ⟨h1.trans ha, by rw [h2, d3]⟩
          rw [dischargeWeight_weakFour_specialFive h hρ hwk (hinc k) hf hsp_k]
        · have hne0 : dischargeWeight G ρ (u k) f ≠ 0 := by
            have := hno0 (u k) (hinc k) (by omega); linarith
          by_cases hex4443 : ∃ f' : RotationFace G ρ,
              FaceIncident G ρ (u k) f' ∧ IsFourFourFourThreeFace G ρ f'
          · by_cases hsp : IsSpecialFiveFace G ρ (u k) f
            · rw [dischargeWeight_veryWeakFour_five_special h hρ hvwk (hinc k) hf hsp]
            · exact absurd (dischargeWeight_veryWeakFour_five_nonSpecial_of_4443 h hρ hvwk
                (hinc k) hf hsp hex4443) hne0
          · rw [dischargeWeight_veryWeakFour_five_of_no_4443 h hρ hvwk (hinc k) hf hex4443]
      rcases hle4 3 with du3_3 | du3_4 <;> rcases hle4 2 with du2_3 | du2_4
      · -- Both `u 3` and `u 2` are `3`-vertices: `(3,3,4,3,3)`-path `y₃ - y₂ - u 4 - u 3 - u 2`.
        exfalso
        have hnd_p : [y₃, y₂, u 4, u 3, u 2].Nodup := by
          have ny2_u3 : y₂ ≠ u 3 := fun heq ↦ by
            have hcard := card_shared_edges_fourFace_fiveFace_le_one hρ hmin h.cliqueFree hl4 hf
            have he2 : s(u 4, u 3) ∈ rotationFaceEdges G ρ l ∩ rotationFaceEdges G ρ f :=
              Finset.mem_inter.mpr ⟨by rw [hu4_eq, ← heq]; exact esy1y2,
                (mem_rotationFaceEdges_iff G ρ).mpr ⟨x 3, (hx 3).1, by
                  rcases (hx 3).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, Sym2.eq_swap]⟩⟩
            have hne_e : s(u 0, u 4) ≠ s(u 4, u 3) := fun h' ↦ by
              rcases Sym2.eq_iff.mp h' with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact n04 h1
              · exact n03 h1
            have he1 : s(u 0, u 4) ∈ rotationFaceEdges G ρ l ∩ rotationFaceEdges G ρ f :=
              Finset.mem_inter.mpr ⟨he4l, (mem_rotationFaceEdges_iff G ρ).mpr ⟨x 4, (hx 4).1, by
                rcases (hx 4).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, Sym2.eq_swap]⟩⟩
            have hsub2 : ({s(u 0, u 4), s(u 4, u 3)} : Finset (Sym2 V)) ⊆
                rotationFaceEdges G ρ l ∩ rotationFaceEdges G ρ f := by
              intro e he; rcases by simpa using he with rfl | rfl <;> assumption
            have := (Finset.card_le_card hsub2).trans hcard
            rw [Finset.card_pair hne_e] at this; omega
          have ny3_u3 : y₃ ≠ u 3 := fun heq ↦
            not_adj_of_cliqueFree_fi h.cliqueFree (hadj 3) (hadj 4) (heq ▸ ey30)
          have ny2_u2 : y₂ ≠ u 2 := fun heq ↦
            not_adj_of_cliqueFree_fi h.cliqueFree (hadj 2) (hadj 3) (hu4_eq ▸ heq ▸ ey1y2).symm
          have ny3_u2 : y₃ ≠ u 2 := fun heq ↦
            not_adj_of_cliqueFree_fi h.cliqueFree (hadj 0) (hadj 1) (heq ▸ ey30.symm)
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            not_false_eq_true, List.nodup_nil, and_true]
          exact ⟨⟨Ne.symm hndy'.2.2, hu4_eq ▸ Ne.symm hndy'.2.1.2, ny3_u3, ny3_u2⟩,
            ⟨hu4_eq ▸ Ne.symm hndy'.2.1.1, ny2_u3, ny2_u2⟩, ⟨Ne.symm n34, Ne.symm n24⟩, Ne.symm n23⟩
        exact h.no_33433_path hnd_p ey2y3.symm (hu4_eq ▸ ey1y2.symm) (hadj 3).symm (hadj 2).symm
          dy3 dy2 du4 du3_3 du2_3
      · -- `u 3` is a `3`-vertex, `u 2` is a `4`-vertex (`(4, 4, 4, 3, 4)`-face).
        have hw2 : (1 / 3 : ℚ) ≤ dischargeWeight G ρ (u 2) f :=
          h_ge_13_of_adj_three 2 2 du2_4 (Or.inl ⟨rfl, du3_3⟩)
        let g₃ := rotationFaceOf G ρ (x 3).symm
        by_cases hg3_4 : rotationFaceDegree G ρ g₃ = 4
        · have hi_u4_g3 : FaceIncident G ρ (u 4) g₃ := by
            rcases (hx 3).2 with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact h2 ▸ faceIncident_symm_snd (x 3)
            · exact h1 ▸ faceIncident_symm_fst hρ (x 3)
          have hi_u4_l : FaceIncident G ρ (u 4) l := by
            rcases (hx 4).2 with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact h1 ▸ hx4l ▸ faceIncident_symm_fst hρ (x 4)
            · exact h2 ▸ hx4l ▸ faceIncident_symm_snd (x 4)
          have hi_u3_g3 : FaceIncident G ρ (u 3) g₃ := by
            rcases (hx 3).2 with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact h1 ▸ faceIncident_symm_fst hρ (x 3)
            · exact h2 ▸ faceIncident_symm_snd (x 3)
          have hne_g3_l : g₃ ≠ l := fun heq ↦ by
            have hcard := card_shared_edges_fourFace_fiveFace_le_one hρ hmin h.cliqueFree hl4 hf
            have he3 : s(u 3, u 4) ∈ rotationFaceEdges G ρ l ∩ rotationFaceEdges G ρ f :=
              Finset.mem_inter.mpr
                ⟨(mem_rotationFaceEdges_iff G ρ).mpr
                    ⟨(x 3).symm, (mem_rotationFaceDarts_iff G ρ).mpr heq, by
                      rcases (hx 3).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, Sym2.eq_swap]⟩,
                 (mem_rotationFaceEdges_iff G ρ).mpr ⟨x 3, (hx 3).1, by
                    rcases (hx 3).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, Sym2.eq_swap]⟩⟩
            have he4 : s(u 0, u 4) ∈ rotationFaceEdges G ρ l ∩ rotationFaceEdges G ρ f :=
              Finset.mem_inter.mpr ⟨he4l, (mem_rotationFaceEdges_iff G ρ).mpr ⟨x 4, (hx 4).1, by
                rcases (hx 4).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, Sym2.eq_swap]⟩⟩
            have hne_e : s(u 0, u 4) ≠ s(u 3, u 4) := fun h' ↦ by
              rcases Sym2.eq_iff.mp h' with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact n03 h1
              · exact n04 h1
            have hsub2 : ({s(u 0, u 4), s(u 3, u 4)} : Finset (Sym2 V)) ⊆
                rotationFaceEdges G ρ l ∩ rotationFaceEdges G ρ f := by
              intro e he; rcases by simpa using he with rfl | rfl <;> assumption
            have := (Finset.card_le_card hsub2).trans hcard
            rw [Finset.card_pair hne_e] at this; omega
          have hg3_c1 : faceThreeVertexCount G ρ g₃ = 1 := by
            have hle1 : faceThreeVertexCount G ρ g₃ ≤ 1 := by
              rcases h.two_fourFaces_inter_fourVertex hρ du4 hne_g3_l hg3_4 hl4 hi_u4_g3 hi_u4_l
                with hle | hle
              · exact hle
              · omega
            obtain ⟨d, hd, hfst⟩ := faceIncident_iff.mp hi_u3_g3
            rw [faceThreeVertexCount_def] at hle1 ⊢
            have hpos :
                0 < ((rotationFaceDarts G ρ g₃).filter fun d ↦ G.degree d.fst = 3).card :=
              Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨hd, by rw [hfst, du3_3]⟩⟩
            omega
          have hu4_vw : IsVeryWeakFourVertex G ρ (u 4) :=
            isVeryWeakFourVertex_iff.mpr ⟨du4, l, g₃, hne_g3_l.symm, hi_u4_l, hi_u4_g3, hl, hg3_4,
              hg3_c1⟩
          have hno4443 : ¬ ∃ f' : RotationFace G ρ,
              FaceIncident G ρ (u 4) f' ∧ IsFourFourFourThreeFace G ρ f' := by
            rintro ⟨f', hif', hf'⟩
            exact h.no_4443_4433_inter hρ du4 hf' h4433 hif' hi_u4_l
          have hw4_13 : dischargeWeight G ρ (u 4) f = 1 / 3 :=
            dischargeWeight_veryWeakFour_five_of_no_4443 h hρ hu4_vw (hinc 4) hf hno4443
          linarith [hnn 3]
        · have hg3_ge5 : 5 ≤ rotationFaceDegree G ρ g₃ := by
            have := four_le_rotationFaceDegree_of_cliqueFree hρ hmin2 h.cliqueFree g₃; omega
          have hx3_f : rotationFaceOf G ρ (x 3) = f := (mem_rotationFaceDarts_iff G ρ).mp (hx 3).1
          have hx3_u4 : (x 3).fst = u 4 ∨ (x 3).snd = u 4 := by
            rcases (hx 3).2 with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact Or.inr h2
            · exact Or.inl h1
          have ⟨hnw4, hnvw4⟩ := not_weak_or_veryWeak_of_two_adj_fivePlus h hρ du4 hx3_u4
            (by rw [hx3_f, hf]) hg3_ge5
          have hw4_13 : dischargeWeight G ρ (u 4) f = 1 / 3 := by
            rcases h.fourVertex_taxonomy_exhaustive hρ du4 with hs | hn | hwk | hvwk
            · exact dischargeWeight_strongFour_five hs (hinc 4) hf
            · exact dischargeWeight_normalFour_five h hρ hn (hinc 4) hf
            · exact absurd hwk hnw4
            · exact absurd hvwk hnvw4
          linarith [hnn 3]
      · -- `u 3` is a `4`-vertex, `u 2` is a `3`-vertex (`(4, 4, 3, 4, 4)`-face).
        have hw1_13 : (1 / 3 : ℚ) ≤ dischargeWeight G ρ (u 1) f :=
          h_ge_13_of_adj_three 1 1 du1 (Or.inl ⟨rfl, du2_3⟩)
        have hw3_13 : (1 / 3 : ℚ) ≤ dischargeWeight G ρ (u 3) f :=
          h_ge_13_of_adj_three 3 2 du3_4 (Or.inr ⟨rfl, du2_3⟩)
        linarith [hnn 2]
      · -- `(4, 4, 4, 4, 4)`-face.
        rw [hsum]
        exact fiveFace_sum_ge_one_of_all_four h hρ hf hnd hinc hx
          (fun i ↦ by fin_cases i <;> assumption)
          (fun i ↦ hno0 (u i) (hinc i) (by
            rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by fin_cases i <;> simp) with
              rfl | rfl | rfl | rfl | rfl <;> omega))
  · -- Subcase 1a: `l` is a `(4, 5, 3, 3)`-face ⇒ `u 4` is a `5`-vertex.
    obtain ⟨y₁, _, y₃, hndy, e0y1, _, _, ey30, dy1, _, dy3, esvy1, esvy3⟩ :=
      fourFace_at_fourFiveThreeThree hρ hmin2 hv h4533 hil
    have hndy' := hndy
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndy'
    have hu4_eq : u 4 = y₁ := extract_l hndy'.2.1.2 e0y1 ey30.symm esvy1 esvy3 dy3
    have du4 : G.degree (u 4) = 5 := hu4_eq ▸ dy1
    have hw4 : dischargeWeight G ρ (u 4) f = 2 / 3 :=
      dischargeWeight_fivePlus_five (by omega) (hinc 4) hf
    linarith [hnn 2, hnn 3]
  · -- `l` is a `(4, 3, 5, 3)`-face: both neighbors of `u 0` on `l` are `3`-vertices.
    obtain ⟨y₁, _, y₃, hndy, e0y1, _, _, ey30, dy1, _, dy3, esvy1, esvy3⟩ :=
      fourFace_at_fourThreeFiveThree hρ hmin2 hv h4353 hil
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hor⟩ :=
      fourFace_cycle_at hρ hmin2 hl4 hil
    have hndy' := hndy
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndy'
    exfalso
    rcases hor y₁ e0y1 esvy1 with rfl | rfl <;> rcases hor y₃ ey30.symm esvy3 with rfl | rfl
    · exact hndy'.2.1.2 rfl
    · rcases hor (u 4) (hadj 4).symm he4l with heq | heq
      · exact hu4_ne3 (heq ▸ dy1)
      · exact hu4_ne3 (heq ▸ dy3)
    · rcases hor (u 4) (hadj 4).symm he4l with heq | heq
      · exact hu4_ne3 (heq ▸ dy3)
      · exact hu4_ne3 (heq ▸ dy1)
    · exact hndy'.2.1.2 rfl

/-- Every `5`-face in a minimal counterexample has nonnegative final charge `0 ≤ ch*(f)`. -/
theorem IsMinimalCounterexample.finalFaceCharge_nonneg_of_fiveFace {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) {f : RotationFace G ρ} (hf : rotationFaceDegree G ρ f = 5) :
    0 ≤ finalFaceCharge G ρ f := by
  classical
  have hmin := h.three_le_degree
  have hmin2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by have := hmin u; omega
  rw [finalFaceCharge_def, hf]
  suffices hsum : 1 ≤ ∑ d ∈ rotationFaceDarts G ρ f, dischargeWeight G ρ d.fst f by
    norm_num only; linarith
  by_cases hvw0 : ∃ v : V, FaceIncident G ρ v f ∧ IsVeryWeakFourVertex G ρ v ∧
      dischargeWeight G ρ v f = 0
  · obtain ⟨v, hif, hvw, hz⟩ := hvw0
    exact fiveFace_sum_ge_one_of_veryWeak_zero h hρ hf hif hvw hz
  push Not at hvw0
  have hno0 : ∀ w : V, FaceIncident G ρ w f → 4 ≤ G.degree w →
      (1 / 6 : ℚ) ≤ dischargeWeight G ρ w f := by
    intro w hiw hw4
    rcases Nat.eq_or_lt_of_le hw4 with hw4eq | hw5le
    · rcases h.fourVertex_taxonomy_exhaustive hρ hw4eq.symm with hs | hn | hwk | hvwk
      · rw [dischargeWeight_strongFour_five hs hiw hf]; norm_num
      · rw [dischargeWeight_normalFour_five h hρ hn hiw hf]; norm_num
      · by_cases hsp : IsSpecialFiveFace G ρ w f
        · rw [dischargeWeight_weakFour_specialFive h hρ hwk hiw hf hsp]; norm_num
        · rw [dischargeWeight_weakFour_nonSpecialFive h hρ hwk hiw hf hsp]
      · have hne0 := hvw0 w hiw hvwk
        by_cases hex4443 : ∃ f' : RotationFace G ρ,
            FaceIncident G ρ w f' ∧ IsFourFourFourThreeFace G ρ f'
        · by_cases hsp : IsSpecialFiveFace G ρ w f
          · rw [dischargeWeight_veryWeakFour_five_special h hρ hvwk hiw hf hsp]; norm_num
          · exact absurd (dischargeWeight_veryWeakFour_five_nonSpecial_of_4443 h hρ hvwk hiw hf
              hsp hex4443) hne0
        · rw [dischargeWeight_veryWeakFour_five_of_no_4443 h hρ hvwk hiw hf hex4443]; norm_num
    · rw [dischargeWeight_fivePlus_five hw5le hiw hf]; norm_num
  by_cases hwk6 : ∃ v : V, FaceIncident G ρ v f ∧ IsWeakFourVertex G ρ v ∧
      ¬ IsSpecialFiveFace G ρ v f
  · obtain ⟨v, hif, hwk, hnsp⟩ := hwk6
    exact fiveFace_sum_ge_one_of_weak_sixth h hρ hf hno0 hif hwk hnsp
  push Not at hwk6
  have hge_13 : ∀ w : V, FaceIncident G ρ w f → 4 ≤ G.degree w →
      (1 / 3 : ℚ) ≤ dischargeWeight G ρ w f := by
    intro w hiw hw4
    rcases Nat.eq_or_lt_of_le hw4 with hw4eq | hw5le
    · rcases h.fourVertex_taxonomy_exhaustive hρ hw4eq.symm with hs | hn | hwk | hvwk
      · rw [dischargeWeight_strongFour_five hs hiw hf]
      · rw [dischargeWeight_normalFour_five h hρ hn hiw hf]
      · rw [dischargeWeight_weakFour_specialFive h hρ hwk hiw hf (hwk6 w hiw hwk)]
      · have hne0 := hvw0 w hiw hvwk
        by_cases hex4443 : ∃ f' : RotationFace G ρ,
            FaceIncident G ρ w f' ∧ IsFourFourFourThreeFace G ρ f'
        · by_cases hsp : IsSpecialFiveFace G ρ w f
          · rw [dischargeWeight_veryWeakFour_five_special h hρ hvwk hiw hf hsp]
          · exact absurd (dischargeWeight_veryWeakFour_five_nonSpecial_of_4443 h hρ hvwk hiw hf
              hsp hex4443) hne0
        · rw [dischargeWeight_veryWeakFour_five_of_no_4443 h hρ hvwk hiw hf hex4443]
    · rw [dischargeWeight_fivePlus_five hw5le hiw hf]; norm_num
  obtain ⟨d₀, rfl⟩ := rotationFaceOf_surjective G ρ f
  obtain ⟨u, _, _, hnd, hadj, hinc, _, hsum_eq, _, _⟩ :=
    fiveFace_oriented_at hρ hmin2 hf ((mem_rotationFaceDarts_iff G ρ).mpr rfl) false
  rw [hsum_eq, Fin.sum_univ_five]
  have hnn : ∀ i : Fin 5, 0 ≤ dischargeWeight G ρ (u i) (rotationFaceOf G ρ d₀) := fun i ↦
    dischargeWeight_nonneg (u i) _
  have hcls : ∀ i : Fin 5, G.degree (u i) = 3 ∨ G.degree (u i) = 4 ∨ 5 ≤ G.degree (u i) :=
    fun i ↦ by have := hmin (u i); omega
  have hno333 : ∀ i : Fin 5,
      G.degree (u i) = 3 → G.degree (u (i + 1)) = 3 → G.degree (u (i + 2)) = 3 → False := by
    intro i d0 d1 d2
    have hne02 : u i ≠ u (i + 2) := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true] at hnd
      rcases hnd with ⟨⟨n01, n02, n03, n04⟩, ⟨n12, n13, n14⟩, ⟨n23, n24⟩, n34⟩
      fin_cases i
      · exact n02
      · exact n13
      · exact n24
      · exact Ne.symm n03
      · exact Ne.symm n14
    exact h.no_333_path hne02 (hadj i) ((add_assoc i 1 1) ▸ hadj (i + 1)) d0 d1 d2
  have hno43343 : ∀ i : Fin 5, G.degree (u i) = 4 → G.degree (u (i + 1)) = 3 →
      G.degree (u (i + 2)) = 3 → G.degree (u (i + 3)) = 4 → G.degree (u (i + 4)) = 3 → False := by
    intro i d0 d1 d2 d3 d4
    have hnd5 : [u i, u (i + 1), u (i + 2), u (i + 3), u (i + 4)].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true] at hnd ⊢
      rcases hnd with ⟨⟨n01, n02, n03, n04⟩, ⟨n12, n13, n14⟩, ⟨n23, n24⟩, n34⟩
      fin_cases i
      · exact ⟨⟨n01, n02, n03, n04⟩, ⟨n12, n13, n14⟩, ⟨n23, n24⟩, n34⟩
      · exact ⟨⟨n12, n13, n14, Ne.symm n01⟩, ⟨n23, n24, Ne.symm n02⟩, ⟨n34, Ne.symm n03⟩,
          Ne.symm n04⟩
      · exact ⟨⟨n23, n24, Ne.symm n02, Ne.symm n12⟩, ⟨n34, Ne.symm n03, Ne.symm n13⟩,
          ⟨Ne.symm n04, Ne.symm n14⟩, n01⟩
      · exact ⟨⟨n34, Ne.symm n03, Ne.symm n13, Ne.symm n23⟩,
          ⟨Ne.symm n04, Ne.symm n14, Ne.symm n24⟩, ⟨n01, n02⟩, n12⟩
      · exact ⟨⟨Ne.symm n04, Ne.symm n14, Ne.symm n24, Ne.symm n34⟩,
          ⟨n01, n02, n03⟩, ⟨n12, n13⟩, n23⟩
    exact h.no_43343_cycle hnd5 (hadj i) ((add_assoc i 1 1) ▸ hadj (i + 1))
      ((by rw [add_assoc]; rfl : i + 2 + 1 = i + 3) ▸ hadj (i + 2))
      ((by rw [add_assoc]; rfl : i + 3 + 1 = i + 4) ▸ hadj (i + 3))
      (by simpa [add_assoc, show (4 + 1 : Fin 5) = 0 by decide] using hadj (i + 4))
      d0 d1 d2 d3 d4
  by_cases hex5 : ∃ i : Fin 5, 5 ≤ G.degree (u i)
  · obtain ⟨i, hi5⟩ := hex5
    have hwi : (2 / 3 : ℚ) ≤ dischargeWeight G ρ (u i) (rotationFaceOf G ρ d₀) :=
      (dischargeWeight_fivePlus_five hi5 (hinc i) hf).ge
    have hex4 : ∃ j : Fin 5, j ≠ i ∧ 4 ≤ G.degree (u j) := by
      by_contra hnone
      push Not at hnone
      have d1 : G.degree (u (i + 1)) = 3 := by
        have := hmin (u (i + 1))
        have := hnone (i + 1) (by intro h'; have := congrArg (· - i) h'; simp at this)
        omega
      have d2 : G.degree (u (i + 2)) = 3 := by
        have := hmin (u (i + 2))
        have := hnone (i + 2) (by intro h'; have := congrArg (· - i) h'; simp at this)
        omega
      have d3 : G.degree (u (i + 3)) = 3 := by
        have := hmin (u (i + 3))
        have := hnone (i + 3) (by intro h'; have := congrArg (· - i) h'; simp at this)
        omega
      exact hno333 (i + 1) d1 ((by rw [add_assoc]; rfl : i + 1 + 1 = i + 2) ▸ d2)
        ((by rw [add_assoc]; rfl : i + 1 + 2 = i + 3) ▸ d3)
    obtain ⟨j, hji, hj4⟩ := hex4
    have hwj : (1 / 3 : ℚ) ≤ dischargeWeight G ρ (u j) (rotationFaceOf G ρ d₀) :=
      hge_13 (u j) (hinc j) hj4
    have hpair : dischargeWeight G ρ (u i) (rotationFaceOf G ρ d₀) +
        dischargeWeight G ρ (u j) (rotationFaceOf G ρ d₀) =
        ∑ k ∈ ({i, j} : Finset (Fin 5)),
          dischargeWeight G ρ (u k) (rotationFaceOf G ρ d₀) := by
      rw [Finset.sum_pair hji.symm]
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i, j} : Finset (Fin 5)))
      fun k _ _ ↦ hnn k
    rw [Fin.sum_univ_five] at hle
    linarith
  · push Not at hex5
    let is3 : Fin 5 → Bool := fun i ↦ decide (G.degree (u i) = 3)
    have hno333_b : ∀ i : Fin 5, ¬ (is3 i = true ∧ is3 (i + 1) = true ∧ is3 (i + 2) = true) :=
      fun i ⟨h0, h1, h2⟩ ↦ hno333 i (of_decide_eq_true h0) (of_decide_eq_true h1)
        (of_decide_eq_true h2)
    have hno43343_b : ∀ i : Fin 5,
        ¬ (is3 i = false ∧ is3 (i + 1) = true ∧ is3 (i + 2) = true ∧
           is3 (i + 3) = false ∧ is3 (i + 4) = true) := fun i ⟨h0, h1, h2, h3, h4⟩ ↦ by
      have d0 : G.degree (u i) = 4 := by
        have := hmin (u i); have := hex5 i; have := of_decide_eq_false h0; omega
      have d3 : G.degree (u (i + 3)) = 4 := by
        have := hmin (u (i + 3)); have := hex5 (i + 3); have := of_decide_eq_false h3; omega
      exact hno43343 i d0 (of_decide_eq_true h1) (of_decide_eq_true h2) d3 (of_decide_eq_true h4)
    have hpat : ∀ (b0 b1 b2 b3 b4 : Bool),
        (∀ i : Fin 5, ¬ (![b0, b1, b2, b3, b4] i = true ∧
          ![b0, b1, b2, b3, b4] (i + 1) = true ∧ ![b0, b1, b2, b3, b4] (i + 2) = true)) →
        (∀ i : Fin 5, ¬ (![b0, b1, b2, b3, b4] i = false ∧
          ![b0, b1, b2, b3, b4] (i + 1) = true ∧ ![b0, b1, b2, b3, b4] (i + 2) = true ∧
          ![b0, b1, b2, b3, b4] (i + 3) = false ∧ ![b0, b1, b2, b3, b4] (i + 4) = true)) →
        3 ≤ (Finset.univ.filter (fun i : Fin 5 ↦ ![b0, b1, b2, b3, b4] i = false)).card := by
      decide
    have heq_b : is3 = ![is3 0, is3 1, is3 2, is3 3, is3 4] := by
      ext i; fin_cases i <;> rfl
    have hcard3 :
        3 ≤ (Finset.univ.filter (fun i : Fin 5 ↦ is3 i = false)).card := by
      rw [heq_b]
      exact hpat (is3 0) (is3 1) (is3 2) (is3 3) (is3 4)
        (fun i ↦ by rw [← heq_b]; exact hno333_b i)
        (fun i ↦ by rw [← heq_b]; exact hno43343_b i)
    let S₄ := Finset.univ.filter (fun i : Fin 5 ↦ is3 i = false)
    have hsum_s4 : (1 : ℚ) ≤ ∑ i ∈ S₄, dischargeWeight G ρ (u i) (rotationFaceOf G ρ d₀) := by
      have h3q : (1 : ℚ) ≤ (S₄.card : ℚ) * (1 / 3 : ℚ) := by
        have h3c : (3 : ℚ) ≤ (S₄.card : ℚ) := by exact_mod_cast hcard3
        linarith
      have hge_s4 : ∑ _i ∈ S₄, (1 / 3 : ℚ) ≤
          ∑ i ∈ S₄, dischargeWeight G ρ (u i) (rotationFaceOf G ρ d₀) := by
        refine Finset.sum_le_sum fun i hi ↦ hge_13 (u i) (hinc i) ?_
        have := hmin (u i)
        have hne3 : G.degree (u i) ≠ 3 := of_decide_eq_false (Finset.mem_filter.mp hi).2
        omega
      rw [Finset.sum_const, nsmul_eq_mul] at hge_s4
      exact h3q.trans hge_s4
    have hle_tot := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S₄)
      fun k _ _ ↦ hnn k
    rw [Fin.sum_univ_five] at hle_tot
    linarith

/-- In a minimal counterexample, every face has nonnegative final charge `0 ≤ ch*(f)`. -/
theorem IsMinimalCounterexample.finalFaceCharge_nonneg {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (f : RotationFace G ρ) : 0 ≤ finalFaceCharge G ρ f := by
  have hmin2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by have := h.three_le_degree u; omega
  have h4ge := four_le_rotationFaceDegree_of_cliqueFree hρ hmin2 h.cliqueFree f
  rcases (show rotationFaceDegree G ρ f = 4 ∨ rotationFaceDegree G ρ f = 5 ∨
      6 ≤ rotationFaceDegree G ρ f by omega) with h4 | h5 | h6
  · exact h.finalFaceCharge_nonneg_of_fourFace hρ h4
  · exact h.finalFaceCharge_nonneg_of_fiveFace hρ h5
  · rw [finalFaceCharge_def]
    have hsum0 : 0 ≤ ∑ d ∈ rotationFaceDarts G ρ f, dischargeWeight G ρ d.fst f :=
      Finset.sum_nonneg fun d _ ↦ dischargeWeight_nonneg d.fst f
    have h6q : (6 : ℚ) ≤ (rotationFaceDegree G ρ f : ℚ) := by exact_mod_cast h6
    linarith

end FiveFaceCharges

end Papers.arxiv_2201_12028
