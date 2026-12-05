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

public import Papers.arxiv_2201_12028.WeakFourFace

/-!
# Discharging Rules, Observation 4.9, and Vertex Final Charges (Section 5)

Formalization of the discharging rules R1–R6, Euler charge conservation (`∑ ch*(x) = -12`),
cyclic `4`-vertex fan structure, Observation 4.9, and nonnegativity of every
vertex final charge in a minimal counterexample (`Section 5`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2201_12028.dischargeWeight`,
  `Papers.arxiv_2201_12028.finalVertexCharge`,
  `Papers.arxiv_2201_12028.finalFaceCharge`: discharging rules R1–R6 and final charges.
* `Papers.arxiv_2201_12028.sum_finalVertexCharge_add_finalFaceCharge_eq`: Euler double-charge
  conservation (`∑ v, ch*(v) + ∑ f, ch*(f) = -12`).
* `Papers.arxiv_2201_12028.IsMinimalCounterexample.veryWeak_with_4443_special_fiveFaces`,
  `Papers.arxiv_2201_12028.IsMinimalCounterexample.five_neighbor_of_veryWeak_zero`:
  Observation 4.9.
* `Papers.arxiv_2201_12028.IsMinimalCounterexample.finalVertexCharge_nonneg`: nonnegativity of
  final vertex charges for all vertices `v`.

## Source correspondence

Corresponds to `2021-10-16.tex`:
* Initial and final charges and discharging rules R1–R6: lines 831–875.
* Observation 4.9: lines 877–885.
* Vertex final-charge checks: lines 891–914.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_12028

open SimpleGraph Equiv

/-! ### Discharging Rules R1–R6 and Charge Conservation -/

section DischargingSetup

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finset of special `5`-faces incident to vertex `v`. -/
noncomputable def specialFiveFaceFinset (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : Perm G.Dart)
    (v : V) : Finset (RotationFace G ρ) := by
  classical
  exact Finset.univ.filter fun f ↦ FaceIncident G ρ v f ∧ IsSpecialFiveFace G ρ v f

@[simp] theorem mem_specialFiveFaceFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    {ρ : Perm G.Dart} {v : V} {f : RotationFace G ρ} :
    f ∈ specialFiveFaceFinset G ρ v ↔ FaceIncident G ρ v f ∧ IsSpecialFiveFace G ρ v f := by
  classical
  simp [specialFiveFaceFinset]

theorem specialFiveFaceFinset_def (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : Perm G.Dart)
    (v : V) [DecidablePred (fun f ↦ FaceIncident G ρ v f ∧ IsSpecialFiveFace G ρ v f)] :
    specialFiveFaceFinset G ρ v =
      Finset.univ.filter fun f ↦ FaceIncident G ρ v f ∧ IsSpecialFiveFace G ρ v f := by
  ext f; simp

/-- Charge `ω(v → f)` transferred from vertex `v` to incident face `f` under rules R1–R6. -/
noncomputable def dischargeWeight (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : Perm G.Dart)
    (v : V) (f : RotationFace G ρ) : ℚ := by
  classical
  exact
    if ¬ FaceIncident G ρ v f then 0
    else if rotationFaceDegree G ρ f = 4 then
      if G.degree v = 4 then
        if IsStrongFourVertex G ρ v then 2 / 3
        else if IsNormalFourVertex G ρ v then
          if IsLightFourFace G ρ f then 1 else 0
        else if IsWeakFourVertex G ρ v then
          if IsLightFourFace G ρ f then 1
          else if (specialFiveFaceFinset G ρ v).card ≤ 1 then 1 / 2
          else 1 / 3
        else if IsVeryWeakFourVertex G ρ v then
          if ∃ f' : RotationFace G ρ,
              FaceIncident G ρ v f' ∧ IsFourFourFourThreeFace G ρ f' then
            if IsLightFourFace G ρ f then 1
            else if IsFourFourFourThreeFace G ρ f then 2 / 3
            else 0
          else
            if IsLightFourFace G ρ f then 1 else 1 / 3
        else 0
      else if G.degree v = 5 then 1
      else if 6 ≤ G.degree v then 4 / 3
      else 0
    else if rotationFaceDegree G ρ f = 5 then
      if G.degree v = 4 then
        if IsStrongFourVertex G ρ v then 1 / 3
        else if IsNormalFourVertex G ρ v then 1 / 3
        else if IsWeakFourVertex G ρ v then
          if IsSpecialFiveFace G ρ v f then 1 / 3 else 1 / 6
        else if IsVeryWeakFourVertex G ρ v then
          if ∃ f' : RotationFace G ρ,
              FaceIncident G ρ v f' ∧ IsFourFourFourThreeFace G ρ f' then
            if IsSpecialFiveFace G ρ v f then 1 / 3 else 0
          else 1 / 3
        else 0
      else if 5 ≤ G.degree v then 2 / 3
      else 0
    else 0

/-- Final vertex charge `ch*(v) = (2 * d(v) - 6) - ∑_{d.fst = v} ω(v → faceOf d)`. -/
noncomputable def finalVertexCharge (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : Perm G.Dart)
    (v : V) : ℚ :=
  (2 * (G.degree v : ℚ) - 6) -
    ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v),
      dischargeWeight G ρ v (rotationFaceOf G ρ d)

/-- Final face charge `ch*(f) = (d(f) - 6) + ∑_{d ∈ f} ω(d.fst → f)`. -/
noncomputable def finalFaceCharge (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : Perm G.Dart)
    (f : RotationFace G ρ) : ℚ :=
  ((rotationFaceDegree G ρ f : ℚ) - 6) +
    ∑ d ∈ rotationFaceDarts G ρ f, dischargeWeight G ρ d.fst f

theorem finalVertexCharge_def (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : Perm G.Dart) (v : V) :
    finalVertexCharge G ρ v =
      (2 * (G.degree v : ℚ) - 6) -
        ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v),
          dischargeWeight G ρ v (rotationFaceOf G ρ d) := by rfl

theorem finalFaceCharge_def (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : Perm G.Dart)
    (f : RotationFace G ρ) :
    finalFaceCharge G ρ f =
      ((rotationFaceDegree G ρ f : ℚ) - 6) +
        ∑ d ∈ rotationFaceDarts G ρ f, dischargeWeight G ρ d.fst f := by rfl

/-- Conservation of total charge under discharging: `∑ v, ch*(v) + ∑ f, ch*(f) = -12`. -/
theorem sum_finalVertexCharge_add_finalFaceCharge_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {ρ : Perm G.Dart} (hconn : G.Connected) (hd : Nonempty G.Dart) (hρ : IsGraphRotation G ρ)
    (hg : rotationGenus G ρ = 0) :
    (∑ v : V, finalVertexCharge G ρ v) +
      (∑ f : RotationFace G ρ, finalFaceCharge G ρ f) = -12 := by
  have h1 : (∑ v : V, ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v),
      dischargeWeight G ρ v (rotationFaceOf G ρ d)) =
      ∑ d : G.Dart, dischargeWeight G ρ d.fst (rotationFaceOf G ρ d) := by
    have hcongr : ∀ v : V, (∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v),
        dischargeWeight G ρ v (rotationFaceOf G ρ d)) =
        ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v),
          dischargeWeight G ρ d.fst (rotationFaceOf G ρ d) := fun v ↦
      Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]
    simp_rw [hcongr]
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  have h2 : (∑ f : RotationFace G ρ, ∑ d ∈ rotationFaceDarts G ρ f,
      dischargeWeight G ρ d.fst f) =
      ∑ d : G.Dart, dischargeWeight G ρ d.fst (rotationFaceOf G ρ d) := by
    have hcongr : ∀ f : RotationFace G ρ, (∑ d ∈ rotationFaceDarts G ρ f,
        dischargeWeight G ρ d.fst f) =
        ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ rotationFaceOf G ρ d = f),
          dischargeWeight G ρ d.fst (rotationFaceOf G ρ d) := fun f ↦ by
      rw [rotationFaceDarts_def]
      exact Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]
    simp_rw [hcongr]
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  simp_rw [finalVertexCharge, finalFaceCharge]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2]
  linarith [sum_doubleVertexCharge_add_faceCharge_eq hconn hd hρ hg]

theorem dischargeWeight_nonneg {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart}
    (v : V) (f : RotationFace G ρ) : 0 ≤ dischargeWeight G ρ v f := by
  classical
  dsimp only [dischargeWeight]
  by_cases hinc : FaceIncident G ρ v f
  · simp only [hinc, not_true_eq_false, ↓reduceIte]
    by_cases h4 : rotationFaceDegree G ρ f = 4
    · simp only [h4, ↓reduceIte]
      by_cases hv4 : G.degree v = 4
      · simp only [hv4, ↓reduceIte]
        split_ifs <;> norm_num
      · simp only [hv4, ↓reduceIte]
        by_cases hv5 : G.degree v = 5 <;> simp only [hv5, ↓reduceIte]
        · norm_num
        · by_cases hv6 : 6 ≤ G.degree v <;> simp only [hv6, ↓reduceIte] <;> norm_num
    · simp only [h4, ↓reduceIte]
      by_cases h5 : rotationFaceDegree G ρ f = 5
      · simp only [h5, ↓reduceIte]
        by_cases hv4 : G.degree v = 4
        · simp only [hv4, ↓reduceIte]
          split_ifs <;> norm_num
        · simp only [hv4, ↓reduceIte]
          by_cases hv5 : 5 ≤ G.degree v <;> simp only [hv5, ↓reduceIte] <;> norm_num
      · simp only [h5, ↓reduceIte]; norm_num
  · simp only [hinc, not_false_eq_true, ↓reduceIte]; norm_num

theorem dischargeWeight_of_deg_three {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart}
    {v : V} (hv : G.degree v = 3) (f : RotationFace G ρ) : dischargeWeight G ρ v f = 0 := by
  have h4 : G.degree v ≠ 4 := by omega
  have h5 : G.degree v ≠ 5 := by omega
  have h6 : ¬ 6 ≤ G.degree v := by omega
  have h5le : ¬ 5 ≤ G.degree v := by omega
  dsimp only [dischargeWeight]
  simp only [h4, h5, h6, h5le, ↓reduceIte, ite_self]

theorem dischargeWeight_of_six_le_face {G : SimpleGraph V} [DecidableRel G.Adj]
    {ρ : Perm G.Dart} (v : V) {f : RotationFace G ρ} (hf : 6 ≤ rotationFaceDegree G ρ f) :
    dischargeWeight G ρ v f = 0 := by
  have h4 : rotationFaceDegree G ρ f ≠ 4 := by omega
  have h5 : rotationFaceDegree G ρ f ≠ 5 := by omega
  dsimp only [dischargeWeight]
  simp only [h4, h5, ↓reduceIte, ite_self]

theorem dischargeWeight_strongFour_four {G : SimpleGraph V} [DecidableRel G.Adj]
    {ρ : Perm G.Dart} {v : V} (hs : IsStrongFourVertex G ρ v) {f : RotationFace G ρ}
    (hinc : FaceIncident G ρ v f) (hf : rotationFaceDegree G ρ f = 4) :
    dischargeWeight G ρ v f = 2 / 3 := by
  have hv4 : G.degree v = 4 := (isStrongFourVertex_iff.mp hs).1
  dsimp only [dischargeWeight]
  simp only [hinc, not_true_eq_false, ↓reduceIte, hf, hv4, hs]

theorem dischargeWeight_strongFour_five {G : SimpleGraph V} [DecidableRel G.Adj]
    {ρ : Perm G.Dart} {v : V} (hs : IsStrongFourVertex G ρ v) {f : RotationFace G ρ}
    (hinc : FaceIncident G ρ v f) (hf : rotationFaceDegree G ρ f = 5) :
    dischargeWeight G ρ v f = 1 / 3 := by
  have hv4 : G.degree v = 4 := (isStrongFourVertex_iff.mp hs).1
  have hne4 : rotationFaceDegree G ρ f ≠ 4 := by omega
  dsimp only [dischargeWeight]
  simp only [hinc, not_true_eq_false, ↓reduceIte, hne4]
  simp only [hf, hv4, hs, ↓reduceIte]

theorem dischargeWeight_normalFour_light {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    {v : V} (hn : IsNormalFourVertex G ρ v) {f : RotationFace G ρ}
    (hinc : FaceIncident G ρ v f) (hl : IsLightFourFace G ρ f) :
    dischargeWeight G ρ v f = 1 := by
  have hmin2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by have := h.three_le_degree u; omega
  have hf := (faceThreeVertexCount_eq_two_of_isLightFourFace hρ hmin2 hl).1
  have hv4 : G.degree v = 4 := (isNormalFourVertex_iff.mp hn).1
  have hns : ¬ IsStrongFourVertex G ρ v := fun hs ↦
    (h.fourVertex_taxonomy_disjoint hρ v).1 hs hn
  dsimp only [dischargeWeight]
  simp only [hinc, not_true_eq_false, ↓reduceIte, hf, hv4, hns, hn, hl]

theorem dischargeWeight_normalFour_five {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    {v : V} (hn : IsNormalFourVertex G ρ v) {f : RotationFace G ρ}
    (hinc : FaceIncident G ρ v f) (hf : rotationFaceDegree G ρ f = 5) :
    dischargeWeight G ρ v f = 1 / 3 := by
  have hv4 : G.degree v = 4 := (isNormalFourVertex_iff.mp hn).1
  have hne4 : rotationFaceDegree G ρ f ≠ 4 := by omega
  have hns : ¬ IsStrongFourVertex G ρ v := fun hs ↦
    (h.fourVertex_taxonomy_disjoint hρ v).1 hs hn
  dsimp only [dischargeWeight]
  simp only [hinc, not_true_eq_false, ↓reduceIte, hne4]
  simp only [hf, hv4, hns, hn, ↓reduceIte]

theorem dischargeWeight_weakFour_light {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    {v : V} (hw : IsWeakFourVertex G ρ v) {f : RotationFace G ρ}
    (hinc : FaceIncident G ρ v f) (hl : IsLightFourFace G ρ f) :
    dischargeWeight G ρ v f = 1 := by
  have hmin2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by have := h.three_le_degree u; omega
  have hf := (faceThreeVertexCount_eq_two_of_isLightFourFace hρ hmin2 hl).1
  have hv4 : G.degree v = 4 := (isWeakFourVertex_iff.mp hw).1
  have hd := h.fourVertex_taxonomy_disjoint hρ v
  have hns : ¬ IsStrongFourVertex G ρ v := fun hs ↦ hd.2.1 hs hw
  have hnn : ¬ IsNormalFourVertex G ρ v := fun hn ↦ hd.2.2.2.1 hn hw
  dsimp only [dischargeWeight]
  simp only [hinc, not_true_eq_false, ↓reduceIte, hf, hv4, hns, hnn, hw, hl]

theorem dischargeWeight_weakFour_nonlight_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    {v : V} (hw : IsWeakFourVertex G ρ v) {f : RotationFace G ρ}
    (hinc : FaceIncident G ρ v f) (hf : rotationFaceDegree G ρ f = 4)
    (hnl : ¬ IsLightFourFace G ρ f) :
    dischargeWeight G ρ v f =
      if (specialFiveFaceFinset G ρ v).card ≤ 1 then (1 / 2 : ℚ) else 1 / 3 := by
  have hv4 : G.degree v = 4 := (isWeakFourVertex_iff.mp hw).1
  have hd := h.fourVertex_taxonomy_disjoint hρ v
  have hns : ¬ IsStrongFourVertex G ρ v := fun hs ↦ hd.2.1 hs hw
  have hnn : ¬ IsNormalFourVertex G ρ v := fun hn ↦ hd.2.2.2.1 hn hw
  dsimp only [dischargeWeight]
  simp only [hinc, not_true_eq_false, ↓reduceIte, hf, hv4, hns, hnn, hw, hnl]

theorem dischargeWeight_weakFour_specialFive {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    {v : V} (hw : IsWeakFourVertex G ρ v) {f : RotationFace G ρ}
    (hinc : FaceIncident G ρ v f) (hf : rotationFaceDegree G ρ f = 5)
    (hsp : IsSpecialFiveFace G ρ v f) : dischargeWeight G ρ v f = 1 / 3 := by
  have hv4 : G.degree v = 4 := (isWeakFourVertex_iff.mp hw).1
  have hne4 : rotationFaceDegree G ρ f ≠ 4 := by omega
  have hd := h.fourVertex_taxonomy_disjoint hρ v
  have hns : ¬ IsStrongFourVertex G ρ v := fun hs ↦ hd.2.1 hs hw
  have hnn : ¬ IsNormalFourVertex G ρ v := fun hn ↦ hd.2.2.2.1 hn hw
  dsimp only [dischargeWeight]
  simp only [hinc, not_true_eq_false, ↓reduceIte, hne4]
  simp only [hf, hv4, hns, hnn, hw, hsp, ↓reduceIte]

theorem dischargeWeight_weakFour_nonSpecialFive {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    {v : V} (hw : IsWeakFourVertex G ρ v) {f : RotationFace G ρ}
    (hinc : FaceIncident G ρ v f) (hf : rotationFaceDegree G ρ f = 5)
    (hnsp : ¬ IsSpecialFiveFace G ρ v f) : dischargeWeight G ρ v f = 1 / 6 := by
  have hv4 : G.degree v = 4 := (isWeakFourVertex_iff.mp hw).1
  have hne4 : rotationFaceDegree G ρ f ≠ 4 := by omega
  have hd := h.fourVertex_taxonomy_disjoint hρ v
  have hns : ¬ IsStrongFourVertex G ρ v := fun hs ↦ hd.2.1 hs hw
  have hnn : ¬ IsNormalFourVertex G ρ v := fun hn ↦ hd.2.2.2.1 hn hw
  dsimp only [dischargeWeight]
  simp only [hinc, not_true_eq_false, ↓reduceIte, hne4]
  simp only [hf, hv4, hns, hnn, hw, hnsp, ↓reduceIte]

private lemma veryWeakFour_props {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    {v : V} (hvw : IsVeryWeakFourVertex G ρ v) :
    G.degree v = 4 ∧ ¬ IsStrongFourVertex G ρ v ∧ ¬ IsNormalFourVertex G ρ v ∧
      ¬ IsWeakFourVertex G ρ v := by
  have hd := h.fourVertex_taxonomy_disjoint hρ v
  exact ⟨(isVeryWeakFourVertex_iff.mp hvw).1, fun hs ↦ hd.2.2.1 hs hvw,
    fun hn ↦ hd.2.2.2.2.1 hn hvw, fun hw ↦ hd.2.2.2.2.2 hw hvw⟩

theorem dischargeWeight_veryWeakFour_light {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    {v : V} (hvw : IsVeryWeakFourVertex G ρ v) {f : RotationFace G ρ}
    (hinc : FaceIncident G ρ v f) (hl : IsLightFourFace G ρ f) :
    dischargeWeight G ρ v f = 1 := by
  have hmin2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by have := h.three_le_degree u; omega
  have hf := (faceThreeVertexCount_eq_two_of_isLightFourFace hρ hmin2 hl).1
  obtain ⟨hv4, hns, hnn, hnw⟩ := veryWeakFour_props h hρ hvw
  dsimp only [dischargeWeight]
  simp only [hinc, not_true_eq_false, ↓reduceIte, hf, hv4, hns, hnn, hnw, hvw, hl, ite_self]

theorem dischargeWeight_veryWeakFour_4443 {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    {v : V} (hvw : IsVeryWeakFourVertex G ρ v) {f : RotationFace G ρ}
    (hinc : FaceIncident G ρ v f) (hf : IsFourFourFourThreeFace G ρ f) :
    dischargeWeight G ρ v f = 2 / 3 := by
  have hmin2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by have := h.three_le_degree u; omega
  obtain ⟨hf4, d₀, hd₀, hdeg⟩ := isFourFaceDeg_iff.mp (isFourFourFourThreeFace_iff.mp hf)
  have hcnt : faceThreeVertexCount G ρ f = 1 := by
    rw [faceThreeVertexCount_fourFace_eq_fi hρ hmin2 hf4 hd₀]
    rcases hdeg with ⟨k0, k1, k2, k3⟩ | ⟨k0, k3, k2, k1⟩ <;> (rw [k0, k1, k2, k3]; decide)
  have hnl : ¬ IsLightFourFace G ρ f := fun hl ↦ by
    have := (faceThreeVertexCount_eq_two_of_isLightFourFace hρ hmin2 hl).2; omega
  have hex : ∃ f' : RotationFace G ρ, FaceIncident G ρ v f' ∧ IsFourFourFourThreeFace G ρ f' :=
    ⟨f, hinc, hf⟩
  obtain ⟨hv4, hns, hnn, hnw⟩ := veryWeakFour_props h hρ hvw
  dsimp only [dischargeWeight]
  simp only [hinc, not_true_eq_false, ↓reduceIte, hf4, hv4, hns, hnn, hnw, hvw, hex, hnl, hf]

theorem dischargeWeight_veryWeakFour_four_other_of_4443 {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    {v : V} (hvw : IsVeryWeakFourVertex G ρ v) {f : RotationFace G ρ}
    (hinc : FaceIncident G ρ v f) (hf : rotationFaceDegree G ρ f = 4)
    (hnl : ¬ IsLightFourFace G ρ f) (hn4443 : ¬ IsFourFourFourThreeFace G ρ f)
    (hex : ∃ f' : RotationFace G ρ, FaceIncident G ρ v f' ∧ IsFourFourFourThreeFace G ρ f') :
    dischargeWeight G ρ v f = 0 := by
  obtain ⟨hv4, hns, hnn, hnw⟩ := veryWeakFour_props h hρ hvw
  dsimp only [dischargeWeight]
  simp only [hinc, not_true_eq_false, ↓reduceIte, hf, hv4, hns, hnn, hnw, hvw, hex, hnl, hn4443]

theorem dischargeWeight_veryWeakFour_four_nonlight_of_no_4443 {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) {v : V} (hvw : IsVeryWeakFourVertex G ρ v) {f : RotationFace G ρ}
    (hinc : FaceIncident G ρ v f) (hf : rotationFaceDegree G ρ f = 4)
    (hnl : ¬ IsLightFourFace G ρ f)
    (hnex : ¬ ∃ f' : RotationFace G ρ, FaceIncident G ρ v f' ∧ IsFourFourFourThreeFace G ρ f') :
    dischargeWeight G ρ v f = 1 / 3 := by
  obtain ⟨hv4, hns, hnn, hnw⟩ := veryWeakFour_props h hρ hvw
  dsimp only [dischargeWeight]
  simp only [hinc, not_true_eq_false, ↓reduceIte, hf, hv4, hns, hnn, hnw, hvw, hnex, hnl]

theorem dischargeWeight_veryWeakFour_five_special {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    {v : V} (hvw : IsVeryWeakFourVertex G ρ v) {f : RotationFace G ρ}
    (hinc : FaceIncident G ρ v f) (hf : rotationFaceDegree G ρ f = 5)
    (hsp : IsSpecialFiveFace G ρ v f) : dischargeWeight G ρ v f = 1 / 3 := by
  have hne4 : rotationFaceDegree G ρ f ≠ 4 := by omega
  obtain ⟨hv4, hns, hnn, hnw⟩ := veryWeakFour_props h hρ hvw
  dsimp only [dischargeWeight]
  simp only [hinc, not_true_eq_false, ↓reduceIte, hne4]
  simp only [hf, hv4, hns, hnn, hnw, hvw, hsp, ↓reduceIte, ite_self]

theorem dischargeWeight_veryWeakFour_five_nonSpecial_of_4443 {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) {v : V} (hvw : IsVeryWeakFourVertex G ρ v) {f : RotationFace G ρ}
    (hinc : FaceIncident G ρ v f) (hf : rotationFaceDegree G ρ f = 5)
    (hnsp : ¬ IsSpecialFiveFace G ρ v f)
    (hex : ∃ f' : RotationFace G ρ, FaceIncident G ρ v f' ∧ IsFourFourFourThreeFace G ρ f') :
    dischargeWeight G ρ v f = 0 := by
  have hne4 : rotationFaceDegree G ρ f ≠ 4 := by omega
  obtain ⟨hv4, hns, hnn, hnw⟩ := veryWeakFour_props h hρ hvw
  dsimp only [dischargeWeight]
  simp only [hinc, not_true_eq_false, ↓reduceIte, hne4]
  simp only [hf, hv4, hns, hnn, hnw, hvw, hex, hnsp, ↓reduceIte]

theorem dischargeWeight_veryWeakFour_five_of_no_4443 {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    {v : V} (hvw : IsVeryWeakFourVertex G ρ v) {f : RotationFace G ρ}
    (hinc : FaceIncident G ρ v f) (hf : rotationFaceDegree G ρ f = 5)
    (hnex : ¬ ∃ f' : RotationFace G ρ, FaceIncident G ρ v f' ∧ IsFourFourFourThreeFace G ρ f') :
    dischargeWeight G ρ v f = 1 / 3 := by
  have hne4 : rotationFaceDegree G ρ f ≠ 4 := by omega
  obtain ⟨hv4, hns, hnn, hnw⟩ := veryWeakFour_props h hρ hvw
  dsimp only [dischargeWeight]
  simp only [hinc, not_true_eq_false, ↓reduceIte, hne4]
  simp only [hf, hv4, hns, hnn, hnw, hvw, hnex, ↓reduceIte]

theorem dischargeWeight_five_four {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart}
    {v : V} (hv : G.degree v = 5) {f : RotationFace G ρ} (hinc : FaceIncident G ρ v f)
    (hf : rotationFaceDegree G ρ f = 4) : dischargeWeight G ρ v f = 1 := by
  have hne4 : G.degree v ≠ 4 := by omega
  dsimp only [dischargeWeight]
  simp only [hinc, not_true_eq_false, ↓reduceIte, hf, hne4]
  simp only [hv, ↓reduceIte]

theorem dischargeWeight_six_four {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart}
    {v : V} (hv : 6 ≤ G.degree v) {f : RotationFace G ρ} (hinc : FaceIncident G ρ v f)
    (hf : rotationFaceDegree G ρ f = 4) : dischargeWeight G ρ v f = 4 / 3 := by
  have h4 : G.degree v ≠ 4 := by omega
  have h5 : G.degree v ≠ 5 := by omega
  dsimp only [dischargeWeight]
  simp only [hinc, not_true_eq_false, ↓reduceIte, hf, h4, h5, hv]

theorem dischargeWeight_fivePlus_five {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart}
    {v : V} (hv : 5 ≤ G.degree v) {f : RotationFace G ρ} (hinc : FaceIncident G ρ v f)
    (hf : rotationFaceDegree G ρ f = 5) : dischargeWeight G ρ v f = 2 / 3 := by
  have hne4 : rotationFaceDegree G ρ f ≠ 4 := by omega
  have h4 : G.degree v ≠ 4 := by omega
  dsimp only [dischargeWeight]
  simp only [hinc, not_true_eq_false, ↓reduceIte, hne4]
  simp only [hf, h4, hv, ↓reduceIte]

end DischargingSetup

/-! ### `4`-Vertex Fan Geometry and Observation 4.9 (`ob1`) -/

section FanAndOb1

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma card_out_darts_deg {G : SimpleGraph V} [DecidableRel G.Adj] (v : V) :
    (Finset.univ.filter fun d : G.Dart ↦ d.fst = v).card = G.degree v := by
  rw [← G.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun d _ ↦ d.snd)
    (fun d hd ↦ (G.mem_neighborFinset v d.snd).mpr ((Finset.mem_filter.mp hd).2 ▸ d.adj))
    (fun d₁ hd₁ d₂ hd₂ heq ↦ Dart.ext _ _ (Prod.ext
      ((Finset.mem_filter.mp hd₁).2.trans (Finset.mem_filter.mp hd₂).2.symm) heq))
    (fun w hw ↦ ⟨⟨(v, w), (G.mem_neighborFinset v w).mp hw⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)

/-- Cyclic fan of the `4` outgoing darts around a `4`-vertex `v` (`d (i + 1) = ρ (d i)`). -/
lemma fourVertex_fan_around {G : SimpleGraph V} [DecidableRel G.Adj]
    {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ) {v : V} (hv : G.degree v = 4) :
    ∃ d : Fin 4 → G.Dart,
      (∀ i : Fin 4, (d i).fst = v) ∧
      Function.Injective d ∧
      (∀ x : G.Dart, x.fst = v → ∃ i : Fin 4, d i = x) ∧
      (∀ i : Fin 4, d (i + 1) = ρ (d i)) ∧
      (∀ i : Fin 4, rotationFaceOf G ρ (d (i + 1)).symm = rotationFaceOf G ρ (d i)) ∧
      (∀ i : Fin 4, s(v, (d i).snd) ∈ rotationFaceEdges G ρ (rotationFaceOf G ρ (d i)) ∧
        s(v, (d (i + 1)).snd) ∈ rotationFaceEdges G ρ (rotationFaceOf G ρ (d i))) := by
  have hnbpos : 0 < (G.neighborFinset v).card := by
    rw [G.card_neighborFinset_eq_degree, hv]; omega
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hnbpos
  let d₀ : G.Dart := ⟨(v, w₀), (G.mem_neighborFinset v w₀).mp hw₀⟩
  let _ : NeZero (G.degree v) := ⟨by omega⟩
  let eqv := vertexCycleEquiv hρ d₀ rfl
  let cast4 : Fin 4 ≃ Fin (G.degree v) := Fin.castOrderIso hv.symm |>.toEquiv
  let d : Fin 4 → G.Dart := fun i ↦ (eqv (cast4 i)).1
  have hfst : ∀ i : Fin 4, (d i).fst = v := fun i ↦ (eqv (cast4 i)).2
  have hinj : Function.Injective d := fun i j heq ↦
    cast4.injective (eqv.injective (Subtype.ext heq))
  have hsurj : ∀ x : G.Dart, x.fst = v → ∃ i : Fin 4, d i = x := fun x hx ↦
    ⟨cast4.symm (eqv.symm ⟨x, hx⟩), by simp [d]⟩
  have hstep : ∀ i : Fin 4, d (i + 1) = ρ (d i) := fun i ↦ by
    have hcast : cast4 (i + 1) = cast4 i + 1 := by
      apply Fin.ext
      simp [cast4, Fin.val_add, hv]
    change (eqv (cast4 (i + 1))).1 = ρ (eqv (cast4 i)).1
    rw [hcast]
    exact vertexCycleEquiv_add_one hρ d₀ rfl (cast4 i)
  have hsymm : ∀ i : Fin 4,
      rotationFaceOf G ρ (d (i + 1)).symm = rotationFaceOf G ρ (d i) := fun i ↦ by
    rw [hstep i, rotationFaceOf_rot_symm]
  have hedges : ∀ i : Fin 4,
      s(v, (d i).snd) ∈ rotationFaceEdges G ρ (rotationFaceOf G ρ (d i)) ∧
      s(v, (d (i + 1)).snd) ∈ rotationFaceEdges G ρ (rotationFaceOf G ρ (d i)) := fun i ↦ by
    refine ⟨(mem_rotationFaceEdges_iff G ρ).mpr
        ⟨d i, (mem_rotationFaceDarts_iff G ρ).mpr rfl, by rw [hfst i]⟩,
      (mem_rotationFaceEdges_iff G ρ).mpr
        ⟨(d (i + 1)).symm, (mem_rotationFaceDarts_iff G ρ).mpr (hsymm i), by
          rw [show (d (i + 1)).symm.fst = (d (i + 1)).snd from rfl,
            show (d (i + 1)).symm.snd = (d (i + 1)).fst from rfl, hfst (i + 1), Sym2.eq_swap]⟩⟩
  exact ⟨d, hfst, hinj, hsurj, hstep, hsymm, hedges⟩

/-- Around a `4`-vertex `v` incident to two distinct `4`-faces `f₁ ≠ f₂` and a `5`-face `f`,
every dart `x ∈ rotationFaceDarts G ρ f` touching `v` has its opposite face `x.symm` equal to
`f₁` or `f₂` (`rotationFaceOf G ρ x.symm ∈ {f₁, f₂}`), and `l := f₁` appears as `x.symm`'s face
for one such dart of `f`. -/
lemma fourVertex_fiveFace_flanked_by_two_fourFaces {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    {v : V} (hv : G.degree v = 4) {f₁ f₂ f : RotationFace G ρ} (hne : f₁ ≠ f₂)
    (hf₁ : rotationFaceDegree G ρ f₁ = 4) (hf₂ : rotationFaceDegree G ρ f₂ = 4)
    (hi₁ : FaceIncident G ρ v f₁) (hi₂ : FaceIncident G ρ v f₂)
    (hif : FaceIncident G ρ v f) (hf5 : rotationFaceDegree G ρ f = 5) :
    (∃ x : G.Dart, x ∈ rotationFaceDarts G ρ f ∧ (x.fst = v ∨ x.snd = v) ∧
      rotationFaceOf G ρ x.symm = f₁) ∧
    (∀ x ∈ rotationFaceDarts G ρ f, (x.fst = v ∨ x.snd = v) →
      rotationFaceOf G ρ x.symm = f₁ ∨ rotationFaceOf G ρ x.symm = f₂) := by
  obtain ⟨d, hfst, _, hsurj, hstep, hsymm, hedges⟩ := fourVertex_fan_around hρ hv
  have hmin := h.three_le_degree
  have hmin2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by have := hmin u; omega
  obtain ⟨a₁, ha₁, hfa₁⟩ := faceIncident_iff.mp hi₁
  obtain ⟨i₁, hi₁_eq⟩ := hsurj a₁ hfa₁
  have hF₁ : rotationFaceOf G ρ (d i₁) = f₁ := by
    rw [hi₁_eq]; exact (mem_rotationFaceDarts_iff G ρ).mp ha₁
  obtain ⟨a₂, ha₂, hfa₂⟩ := faceIncident_iff.mp hi₂
  obtain ⟨i₂, hi₂_eq⟩ := hsurj a₂ hfa₂
  have hF₂ : rotationFaceOf G ρ (d i₂) = f₂ := by
    rw [hi₂_eq]; exact (mem_rotationFaceDarts_iff G ρ).mp ha₂
  obtain ⟨af, haf, hfaf⟩ := faceIncident_iff.mp hif
  obtain ⟨jf, hjf_eq⟩ := hsurj af hfaf
  have hFf : rotationFaceOf G ρ (d jf) = f := by
    rw [hjf_eq]; exact (mem_rotationFaceDarts_iff G ρ).mp haf
  have edge_disj : ∀ e, e ∈ rotationFaceEdges G ρ f₁ → e ∈ rotationFaceEdges G ρ f₂ → False := by
    intro e he1 he2
    obtain ⟨x₁, hx₁, rfl⟩ := (mem_rotationFaceEdges_iff G ρ).mp he1
    obtain ⟨x₂, hx₂, hsym⟩ := (mem_rotationFaceEdges_iff G ρ).mp he2
    exact disjoint_faceEdges_of_fourFace hρ hmin h.cliqueFree h.hasNoNormAdjFourCycle
      hne hf₁ hf₂ hx₁ hx₂ hsym.symm
  have hi_opp : i₂ = i₁ + 2 := by
    have hn0 : i₂ ≠ i₁ := fun heq ↦ hne (hF₁.symm.trans (by rw [← heq, hF₂]))
    have hn1 : i₂ ≠ i₁ + 1 := fun heq ↦ by
      have h1 := (hedges i₁).2; rw [hF₁] at h1
      have h2 := (hedges (i₁ + 1)).1
      rw [show rotationFaceOf G ρ (d (i₁ + 1)) = f₂ by rw [← heq, hF₂]] at h2
      exact edge_disj s(v, (d (i₁ + 1)).snd) h1 h2
    have hn3 : i₂ ≠ i₁ + 3 := fun heq ↦ by
      have h31 : i₂ + 1 = i₁ := by subst heq; fin_cases i₁ <;> decide
      have h1 := (hedges i₁).1; rw [hF₁] at h1
      have h2 := (hedges i₂).2
      rw [hF₂, h31] at h2
      exact edge_disj s(v, (d i₁).snd) h1 h2
    revert hn0 hn1 hn3
    fin_cases i₁ <;> fin_cases i₂ <;> decide
  have hj_ne1 : jf ≠ i₁ := fun heq ↦ by
    have h45 := hFf; rw [heq, hF₁] at h45; rw [h45, hf5] at hf₁; cases hf₁
  have hj_ne2 : jf ≠ i₁ + 2 := fun heq ↦ by
    have h45 := hFf; rw [heq, ← hi_opp, hF₂] at h45; rw [h45, hf5] at hf₂; cases hf₂
  have hpair_faces :
      (rotationFaceOf G ρ (d jf).symm = f₁ ∧ rotationFaceOf G ρ (d (jf + 1)) = f₂) ∨
      (rotationFaceOf G ρ (d jf).symm = f₂ ∧ rotationFaceOf G ρ (d (jf + 1)) = f₁) := by
    have hsym_prev : rotationFaceOf G ρ (d jf).symm = rotationFaceOf G ρ (d (jf + 3)) := by
      have h3 : (jf + 3) + 1 = jf := by fin_cases jf <;> decide
      simpa [h3] using hsymm (jf + 3)
    rw [hsym_prev]
    rcases (show jf = i₁ + 1 ∨ jf = i₁ + 3 by
      revert hj_ne1 hj_ne2; fin_cases i₁ <;> fin_cases jf <;> decide) with rfl | rfl
    · refine Or.inl ⟨?_, ?_⟩
      · rw [show i₁ + 1 + 3 = i₁ by fin_cases i₁ <;> decide, hF₁]
      · rw [show i₁ + 1 + 1 = i₁ + 2 by fin_cases i₁ <;> decide, ← hi_opp, hF₂]
    · refine Or.inr ⟨?_, ?_⟩
      · rw [show i₁ + 3 + 3 = i₁ + 2 by fin_cases i₁ <;> decide, ← hi_opp, hF₂]
      · rw [show i₁ + 3 + 1 = i₁ by fin_cases i₁ <;> decide, hF₁]
  let x₁ := d jf
  let x₂ := (d (jf + 1)).symm
  have hx₁_mem : x₁ ∈ rotationFaceDarts G ρ f := (mem_rotationFaceDarts_iff G ρ).mpr hFf
  have hx₂_mem : x₂ ∈ rotationFaceDarts G ρ f := by
    rw [mem_rotationFaceDarts_iff]; exact (hsymm jf).trans hFf
  have hx₂_symm : rotationFaceOf G ρ x₂.symm = rotationFaceOf G ρ (d (jf + 1)) := by simp [x₂]
  have hall_x : ∀ x ∈ rotationFaceDarts G ρ f, (x.fst = v ∨ x.snd = v) →
      x = x₁ ∨ x = x₂ := fun x hx hvs ↦ by
    rcases hvs with hxf | hxs
    · exact Or.inl (fiveFace_dart_fst_inj hρ hmin2 hf5 hx hx₁_mem (hxf.trans (hfst jf).symm))
    · right
      have hrp : rotationFacePerm G ρ x = x₁ :=
        fiveFace_dart_fst_inj hρ hmin2 hf5
          ((mem_rotationFaceDarts_iff G ρ).mpr
            ((rotationFaceOf_facePerm G ρ x).trans ((mem_rotationFaceDarts_iff G ρ).mp hx)))
          hx₁_mem ((rotationFacePerm_fst hρ x).trans (hxs.trans (hfst jf).symm))
      have hinv := congrArg (fun z : G.Dart ↦ (ρ z).symm) hrp
      have hlhs : (ρ (rotationFacePerm G ρ x)).symm = x := by
        simp [rotationFacePerm_apply]
      exact hlhs.symm.trans (hinv.trans (by simp [x₁, x₂, hstep jf]))
  refine ⟨?_, fun x hx hvs ↦ ?_⟩
  · rcases hpair_faces with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact ⟨x₁, hx₁_mem, Or.inl (hfst jf), h1⟩
    · exact ⟨x₂, hx₂_mem, Or.inr (by simp [x₂, hfst]), hx₂_symm.trans h2⟩
  · rcases hall_x x hx hvs with rfl | rfl
    · rcases hpair_faces with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr h1
    · rcases hpair_faces with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact Or.inr (hx₂_symm.trans h2)
      · exact Or.inl (hx₂_symm.trans h2)

/-- Around a `4`-vertex `v` with `(4, 4, 4, 3)`-face `f₁` and very weak `4`-vertex status,
at most one incident `5`-face is a special `5`-face of `v`, and Observation 4.9:
every non-special `5`-face incident to `v` contains a `5`-neighbor of `v`. -/
theorem IsMinimalCounterexample.veryWeak_with_4443_special_fiveFaces {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) {v : V} (hvw : IsVeryWeakFourVertex G ρ v)
    {f₁ : RotationFace G ρ} (hi₁ : FaceIncident G ρ v f₁) (hf₁ : IsFourFourFourThreeFace G ρ f₁) :
    (specialFiveFaceFinset G ρ v).card ≤ 1 ∧
    ∀ {f : RotationFace G ρ}, FaceIncident G ρ v f → rotationFaceDegree G ρ f = 5 →
      ¬ IsSpecialFiveFace G ρ v f →
      ∃ u : V, G.Adj v u ∧ G.degree u = 5 ∧ FaceIncident G ρ u f := by
  obtain ⟨hv, l, f₂, hne_lf, hil, hif₂, hl, hf₂, hc₂⟩ := isVeryWeakFourVertex_iff.mp hvw
  have hmin := h.three_le_degree
  have hmin2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by have := hmin u; omega
  obtain ⟨hl4, hc_l⟩ := faceThreeVertexCount_eq_two_of_isLightFourFace hρ hmin2 hl
  have hf₁_deg : rotationFaceDegree G ρ f₁ = 4 :=
    (isFourFaceDeg_iff.mp (isFourFourFourThreeFace_iff.mp hf₁)).1
  have h4443_cnt : faceThreeVertexCount G ρ f₁ = 1 := by
    obtain ⟨_, d₀, hd₀, hdeg⟩ := isFourFaceDeg_iff.mp (isFourFourFourThreeFace_iff.mp hf₁)
    rw [faceThreeVertexCount_fourFace_eq_fi hρ hmin2 hf₁_deg hd₀]
    rcases hdeg with ⟨k0, k1, k2, k3⟩ | ⟨k0, k3, k2, k1⟩ <;> (rw [k0, k1, k2, k3]; decide)
  have hne_lf1 : l ≠ f₁ := fun heq ↦ by rw [← heq, hc_l] at h4443_cnt; omega
  have hl_4533 : IsFourFiveThreeThreeFace G ρ l := by
    rcases isLightFourFace_iff.mp hl with hl1 | hl2 | hl3
    · exact absurd (h.no_4443_4433_inter hρ hv hf₁ hl1 hi₁ hil) False.elim
    · exact hl2
    · exact absurd (h.no_4443_4353_inter hρ hv hf₁ hl3 hi₁ hil) False.elim
  obtain ⟨y₁, y₂, y₃, hndy, _, _, _, _, dy1, _, dy3, esvy1, esvy3⟩ :=
    fourFace_at_fourFiveThreeThree hρ hmin2 hv hl_4533 hil
  obtain ⟨_, x₁, _, x₃, _, _, _, _, _, _, _, _, _, _, _, _, hor_l⟩ :=
    fourFace_cycle_at hρ hmin2 hl4 hil
  have hy1_ne_y3 : y₁ ≠ y₃ := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndy
    exact hndy.2.1.2
  have hedges_l : ∀ w : V, s(v, w) ∈ rotationFaceEdges G ρ l → w = y₁ ∨ w = y₃ := fun w hw ↦ by
    have hadj : G.Adj v w := by
      obtain ⟨d, _, hd⟩ := (mem_rotationFaceEdges_iff G ρ).mp hw
      rcases Sym2.eq_iff.mp hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact d.adj
      · exact d.adj.symm
    have h13 := hor_l w hadj hw
    rcases hor_l y₁ (by
        obtain ⟨d, _, hd⟩ := (mem_rotationFaceEdges_iff G ρ).mp esvy1
        rcases Sym2.eq_iff.mp hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact d.adj; exact d.adj.symm])
      esvy1 with rfl | rfl <;>
    rcases hor_l y₃ (by
        obtain ⟨d, _, hd⟩ := (mem_rotationFaceEdges_iff G ρ).mp esvy3
        rcases Sym2.eq_iff.mp hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact d.adj; exact d.adj.symm])
      esvy3 with rfl | rfl
    · exact absurd rfl hy1_ne_y3
    · exact h13
    · exact h13.symm
    · exact absurd rfl hy1_ne_y3
  have hsp_dart : ∀ {g : RotationFace G ρ}, IsSpecialFiveFace G ρ v g →
      ∃ d ∈ rotationFaceDarts G ρ g,
        ((d.fst = v ∧ d.snd = y₃) ∨ (d.snd = v ∧ d.fst = y₃)) ∧
        d.symm ∈ rotationFaceDarts G ρ l := by
    intro g hg
    obtain ⟨_, _, d, hd, hdv, hl_sym⟩ := isSpecialFiveFace_iff.mp hg
    have hsym_inc : FaceIncident G ρ v (rotationFaceOf G ρ d.symm) := by
      rcases hdv with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact faceIncident_iff.mpr ⟨rotationFacePerm G ρ d.symm,
          (mem_rotationFaceDarts_iff G ρ).mpr (rotationFaceOf_facePerm G ρ d.symm),
          by rw [rotationFacePerm_fst hρ d.symm]; rfl⟩
      · exact faceIncident_iff.mpr ⟨d.symm, (mem_rotationFaceDarts_iff G ρ).mpr rfl, rfl⟩
    have hsym_l : rotationFaceOf G ρ d.symm = l :=
      h.eq_of_isLightFourFace_at_fourVertex hρ hv hsym_inc hil hl_sym hl
    have hd_sym_l : d.symm ∈ rotationFaceDarts G ρ l := (mem_rotationFaceDarts_iff G ρ).mpr hsym_l
    have hedge_l : s(d.fst, d.snd) ∈ rotationFaceEdges G ρ l :=
      (mem_rotationFaceEdges_iff G ρ).mpr ⟨d.symm, hd_sym_l, by simp [Sym2.eq_swap]⟩
    refine ⟨d, hd, ?_, hd_sym_l⟩
    rcases hdv with ⟨rfl, hd3⟩ | ⟨rfl, hd3⟩
    · rcases hedges_l d.snd hedge_l with rfl | rfl
      · omega
      · exact Or.inl ⟨rfl, rfl⟩
    · rcases hedges_l d.fst (by rw [Sym2.eq_swap]; exact hedge_l) with rfl | rfl
      · omega
      · exact Or.inr ⟨rfl, rfl⟩
  refine ⟨Finset.card_le_one.mpr fun f₁' hf₁' f₂' hf₂' ↦ ?_, fun {f} hif hf5 hnsp ↦ ?_⟩
  · obtain ⟨_, hsp1⟩ := mem_specialFiveFaceFinset.mp hf₁'
    obtain ⟨_, hsp2⟩ := mem_specialFiveFaceFinset.mp hf₂'
    obtain ⟨d₁, hd1_f, h1_eq, hd1_l⟩ := hsp_dart hsp1
    obtain ⟨d₂, hd2_f, h2_eq, hd2_l⟩ := hsp_dart hsp2
    have hsym_eq : s(d₁.fst, d₁.snd) = s(d₂.fst, d₂.snd) := by
      rcases h1_eq with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
        rcases h2_eq with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;>
        simp [h1a, h1b, h2a, h2b, Sym2.eq_swap]
    have hf1_eq : rotationFaceOf G ρ d₁ = f₁' := (mem_rotationFaceDarts_iff G ρ).mp hd1_f
    have hf2_eq : rotationFaceOf G ρ d₂ = f₂' := (mem_rotationFaceDarts_iff G ρ).mp hd2_f
    rcases Sym2.eq_iff.mp hsym_eq with ⟨hfs, hsn⟩ | ⟨hfs, hsn⟩
    · have heq : d₁ = d₂ := Dart.ext _ _ (Prod.ext hfs hsn)
      rw [← hf1_eq, ← hf2_eq, heq]
    · have heq : d₁ = d₂.symm := Dart.ext _ _ (Prod.ext hfs hsn)
      have hfl : f₁' = l := by
        rw [← hf1_eq, heq]; exact (mem_rotationFaceDarts_iff G ρ).mp hd2_l
      have hf1_deg5 : rotationFaceDegree G ρ f₁' = 5 := (isSpecialFiveFace_iff.mp hsp1).2.1
      rw [hfl, hl4] at hf1_deg5; cases hf1_deg5
  · obtain ⟨⟨x, hx_f, hx_v, hx_sym⟩, _⟩ :=
      fourVertex_fiveFace_flanked_by_two_fourFaces h hρ hv hne_lf1 hl4 hf₁_deg hil hi₁ hif hf5
    have hx_sym_l : x.symm ∈ rotationFaceDarts G ρ l := (mem_rotationFaceDarts_iff G ρ).mpr hx_sym
    have hedge_l : s(x.fst, x.snd) ∈ rotationFaceEdges G ρ l :=
      (mem_rotationFaceEdges_iff G ρ).mpr ⟨x.symm, hx_sym_l, by simp [Sym2.eq_swap]⟩
    have hy1_eq : (if x.fst = v then x.snd else x.fst) = y₁ := by
      rcases hx_v with rfl | hxs
      · rcases hedges_l x.snd hedge_l with heq | heq
        · simp [heq]
        · exfalso; apply hnsp
          refine isSpecialFiveFace_iff.mpr ⟨Or.inr hvw,
            hf5, x, hx_f, Or.inl ⟨rfl, by rw [heq, dy3]⟩, by rw [hx_sym]; exact hl⟩
      · have hne_xv : x.fst ≠ v := hxs ▸ x.fst_ne_snd
        rcases hedges_l x.fst (by rw [hxs, Sym2.eq_swap] at hedge_l; exact hedge_l) with
          heq | heq
        · simp only [hne_xv, ↓reduceIte]; exact heq
        · exfalso; apply hnsp
          refine isSpecialFiveFace_iff.mpr ⟨Or.inr hvw,
            hf5, x, hx_f, Or.inr ⟨hxs, by rw [heq, dy3]⟩, by rw [hx_sym]; exact hl⟩
    refine ⟨y₁, ?_, dy1, ?_⟩
    · rcases hx_v with rfl | hxs
      · simp only [↓reduceIte] at hy1_eq; exact hy1_eq ▸ x.adj
      · have hne_xv : x.fst ≠ v := hxs ▸ x.fst_ne_snd
        simp only [hne_xv, ↓reduceIte] at hy1_eq; exact hy1_eq ▸ hxs ▸ x.adj.symm
    · rcases hx_v with rfl | hxs
      · simp only [↓reduceIte] at hy1_eq
        refine faceIncident_iff.mpr ⟨rotationFacePerm G ρ x,
          (mem_rotationFaceDarts_iff G ρ).mpr
            ((rotationFaceOf_facePerm G ρ x).trans ((mem_rotationFaceDarts_iff G ρ).mp hx_f)),
          by rw [rotationFacePerm_fst hρ x, hy1_eq]⟩
      · have hne_xv : x.fst ≠ v := hxs ▸ x.fst_ne_snd
        simp only [hne_xv, ↓reduceIte] at hy1_eq
        exact faceIncident_iff.mpr ⟨x, hx_f, hy1_eq⟩

/-- **Observation 4.9**: if `v` is a very weak `4`-vertex incident to a `5`-face
`f` with `dischargeWeight G ρ v f = 0`, then `v` has a `5`-neighbor in `f`. -/
theorem IsMinimalCounterexample.five_neighbor_of_veryWeak_zero {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) {v : V} (hvw : IsVeryWeakFourVertex G ρ v)
    {f : RotationFace G ρ} (hif : FaceIncident G ρ v f) (hf5 : rotationFaceDegree G ρ f = 5)
    (hz : dischargeWeight G ρ v f = 0) :
    ∃ u : V, G.Adj v u ∧ G.degree u = 5 ∧ FaceIncident G ρ u f := by
  by_cases hex : ∃ f₁ : RotationFace G ρ, FaceIncident G ρ v f₁ ∧ IsFourFourFourThreeFace G ρ f₁
  · obtain ⟨f₁, hi₁, hf₁⟩ := hex
    by_cases hsp : IsSpecialFiveFace G ρ v f
    · rw [dischargeWeight_veryWeakFour_five_special h hρ hvw hif hf5 hsp] at hz; norm_num at hz
    · exact (h.veryWeak_with_4443_special_fiveFaces hρ hvw hi₁ hf₁).2 hif hf5 hsp
  · rw [dischargeWeight_veryWeakFour_five_of_no_4443 h hρ hvw hif hf5 hex] at hz; norm_num at hz

end FanAndOb1

/-! ### Nonnegativity of Vertex Final Charges -/

section VertexCharges

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_out_filter_split {G : SimpleGraph V} [DecidableRel G.Adj]
    (v : V) (P : G.Dart → Prop) [DecidablePred P] (g : G.Dart → ℚ) :
    ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v), g d =
      ∑ d ∈ (Finset.univ.filter (fun d : G.Dart ↦ d.fst = v)).filter P, g d +
      ∑ d ∈ (Finset.univ.filter (fun d : G.Dart ↦ d.fst = v)).filter (fun d ↦ ¬ P d), g d :=
  (Finset.sum_filter_add_sum_filter_not _ P g).symm

private lemma five_face_darts_inj_at_v {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    {v : V} {d₁ d₂ : G.Dart} (h1 : d₁.fst = v) (h2 : d₂.fst = v)
    (hf5 : rotationFaceDegree G ρ (rotationFaceOf G ρ d₁) = 5)
    (heq : rotationFaceOf G ρ d₁ = rotationFaceOf G ρ d₂) : d₁ = d₂ := by
  have hmin2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by have := h.three_le_degree u; omega
  exact fiveFace_dart_fst_inj hρ hmin2 hf5 ((mem_rotationFaceDarts_iff G ρ).mpr rfl)
    ((mem_rotationFaceDarts_iff G ρ).mpr heq.symm) (h1.trans h2.symm)

private lemma four_face_darts_inj_at_v {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    {v : V} {d₁ d₂ : G.Dart} (h1 : d₁.fst = v) (h2 : d₂.fst = v)
    (hf4 : rotationFaceDegree G ρ (rotationFaceOf G ρ d₁) = 4)
    (heq : rotationFaceOf G ρ d₁ = rotationFaceOf G ρ d₂) : d₁ = d₂ := by
  have hmin2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by have := h.three_le_degree u; omega
  obtain ⟨_, _, _, _, _, n01, n02, n03, _, _, _, hdarts⟩ := fourFace_spec hρ hmin2 hf4
  have hd2 : d₂ ∈ rotationFaceDarts G ρ (rotationFaceOf G ρ d₁) :=
    (mem_rotationFaceDarts_iff G ρ).mpr heq.symm
  rw [hdarts] at hd2
  rcases by simpa using hd2 with rfl | rfl | rfl | rfl
  · rfl
  · exact absurd (h1.trans h2.symm) n01
  · exact absurd (h1.trans h2.symm) n02
  · exact absurd (h1.trans h2.symm) n03

/-- In a minimal counterexample, every vertex has nonnegative final charge `0 ≤ ch*(v)`. -/
theorem IsMinimalCounterexample.finalVertexCharge_nonneg {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : ℕ} (h : IsMinimalCounterexample G a b) {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (v : V) : 0 ≤ finalVertexCharge G ρ v := by
  classical
  have hmin := h.three_le_degree
  have hmin2 : ∀ u : V, 2 ≤ G.degree u := fun u ↦ by have := hmin u; omega
  let outD := Finset.univ.filter fun d : G.Dart ↦ d.fst = v
  have hout_card : outD.card = G.degree v := card_out_darts_deg v
  have hfour_bound : (outD.filter fun d : G.Dart ↦
      rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4).card ≤ G.degree v / 2 :=
    by
      have hsub : outD.filter (fun d ↦ rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4) =
          Finset.univ.filter fun d : G.Dart ↦
            d.fst = v ∧ rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4 := by
        ext d; simp [outD]
      rw [hsub]
      exact card_fourFace_darts_at_vertex_le hρ hmin h.cliqueFree h.hasNoNormAdjFourCycle v
  have hge4 : ∀ d ∈ outD, 4 ≤ rotationFaceDegree G ρ (rotationFaceOf G ρ d) := fun d _ ↦
    four_le_rotationFaceDegree_of_cliqueFree hρ hmin2 h.cliqueFree _
  have hinc_d : ∀ d ∈ outD, FaceIncident G ρ v (rotationFaceOf G ρ d) := fun d hd ↦
    faceIncident_iff.mpr ⟨d, (mem_rotationFaceDarts_iff G ρ).mpr rfl, (Finset.mem_filter.mp hd).2⟩
  dsimp only [finalVertexCharge]
  change 0 ≤ (2 * (G.degree v : ℚ) - 6) -
    ∑ d ∈ outD, dischargeWeight G ρ v (rotationFaceOf G ρ d)
  have hdv := hmin v
  rcases Nat.lt_trichotomy (G.degree v) 4 with hlt4 | hv4 | hgt4
  · have hv3 : G.degree v = 3 := by omega
    have hsum0 : ∑ d ∈ outD, dischargeWeight G ρ v (rotationFaceOf G ρ d) = 0 :=
      Finset.sum_eq_zero fun d _ ↦ dischargeWeight_of_deg_three hv3 _
    rw [hv3, hsum0]; norm_num
  · have hv4_q : (G.degree v : ℚ) = 4 := by exact_mod_cast hv4
    rcases h.fourVertex_taxonomy_exhaustive hρ hv4 with hs | hn | hw | hvw
    · have hle : ∀ d ∈ outD, dischargeWeight G ρ v (rotationFaceOf G ρ d) ≤
          if rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4 then (2 / 3 : ℚ) else 1 / 3 := by
        intro d hd
        have hf4 := hge4 d hd
        by_cases h4 : rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4
        · simp only [h4, ↓reduceIte]
          rw [dischargeWeight_strongFour_four hs (hinc_d d hd) h4]
        · simp only [h4, ↓reduceIte]
          have h5ge : 5 ≤ rotationFaceDegree G ρ (rotationFaceOf G ρ d) := by omega
          rcases Nat.eq_or_lt_of_le h5ge with h5 | h6
          · rw [dischargeWeight_strongFour_five hs (hinc_d d hd) h5.symm]
          · rw [dischargeWeight_of_six_le_face v h6]; norm_num
      have hsplit := sum_out_filter_split v
        (fun d : G.Dart ↦ rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4)
        (fun d : G.Dart ↦
          if rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4 then (2 / 3 : ℚ) else 1 / 3)
      have hsum_le : ∑ d ∈ outD, dischargeWeight G ρ v (rotationFaceOf G ρ d) ≤
          ∑ d ∈ outD, if rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4
            then (2 / 3 : ℚ) else 1 / 3 := Finset.sum_le_sum hle
      rw [hsplit] at hsum_le
      have hc1 : ∑ d ∈ outD.filter (fun d ↦ rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4),
          (if rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4 then (2 / 3 : ℚ) else 1 / 3) =
          ((outD.filter (fun d ↦ rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4)).card : ℚ) *
            (2 / 3) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun d hd ↦ by simp [(Finset.mem_filter.mp hd).2]
      have hc2 : ∑ d ∈ outD.filter (fun d ↦ rotationFaceDegree G ρ (rotationFaceOf G ρ d) ≠ 4),
          (if rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4 then (2 / 3 : ℚ) else 1 / 3) =
          ((outD.filter (fun d ↦ rotationFaceDegree G ρ (rotationFaceOf G ρ d) ≠ 4)).card : ℚ) *
            (1 / 3) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun d hd ↦ by simp [(Finset.mem_filter.mp hd).2]
      have hpart := Finset.card_filter_add_card_filter_not
        (s := outD) (fun d ↦ rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4)
      rw [hout_card, hv4] at hpart
      rw [hv4] at hfour_bound
      rw [hc1, hc2] at hsum_le
      have hc4_q : ((outD.filter (fun d ↦
          rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4)).card : ℚ) ≤ 2 := by
        exact_mod_cast (by omega : _ ≤ 2)
      have htot_q : ((outD.filter (fun d ↦
          rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4)).card : ℚ) +
          ((outD.filter (fun d ↦
            rotationFaceDegree G ρ (rotationFaceOf G ρ d) ≠ 4)).card : ℚ) = 4 := by
        exact_mod_cast hpart
      linarith
    · obtain ⟨_, ⟨f₁, hi₁, hl₁⟩, h3_5⟩ := isNormalFourVertex_iff.mp hn
      have hle : ∀ d ∈ outD, dischargeWeight G ρ v (rotationFaceOf G ρ d) ≤
          if 5 ≤ rotationFaceDegree G ρ (rotationFaceOf G ρ d) then (1 / 3 : ℚ) else 1 := by
        intro d hd
        by_cases h5 : 5 ≤ rotationFaceDegree G ρ (rotationFaceOf G ρ d)
        · simp only [h5, ↓reduceIte]
          rcases Nat.eq_or_lt_of_le h5 with h5eq | h6
          · rw [dischargeWeight_normalFour_five h hρ hn (hinc_d d hd) h5eq.symm]
          · rw [dischargeWeight_of_six_le_face v h6]; norm_num
        · simp only [h5, ↓reduceIte]
          have h4 : rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4 := by
            have := hge4 d hd; omega
          have heq_f : rotationFaceOf G ρ d = f₁ := by
            by_contra hnef
            obtain ⟨hf₁4, _⟩ := faceThreeVertexCount_eq_two_of_isLightFourFace hρ hmin2 hl₁
            obtain ⟨d₁, hd₁_mem, hd₁_fst⟩ := faceIncident_iff.mp hi₁
            have hof : rotationFaceOf G ρ d₁ = f₁ := (mem_rotationFaceDarts_iff G ρ).mp hd₁_mem
            have hne_ch : d ≠ d₁ := fun heq ↦ hnef (by rw [heq, hof])
            have hdisj : Disjoint (Finset.univ.filter fun x : G.Dart ↦
                x.fst = v ∧ 5 ≤ rotationFaceDegree G ρ (rotationFaceOf G ρ x))
                ({d, d₁} : Finset G.Dart) := by
              refine Finset.disjoint_right.mpr fun x hx hA ↦ ?_
              have hx5 := (Finset.mem_filter.mp hA).2.2
              rcases by simpa using hx with rfl | rfl
              · omega
              · rw [hof, hf₁4] at hx5; omega
            have hsub_out : (Finset.univ.filter fun x : G.Dart ↦
                x.fst = v ∧ 5 ≤ rotationFaceDegree G ρ (rotationFaceOf G ρ x)) ∪
                {d, d₁} ⊆ outD := by
              intro x hx
              rcases Finset.mem_union.mp hx with hA | hP
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hA).2.1⟩
              · rcases by simpa using hP with rfl | rfl
                · exact hd
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd₁_fst⟩
            have hc := Finset.card_le_card hsub_out
            rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hne_ch,
              hout_card, hv4, h3_5] at hc
            omega
          rw [heq_f, dischargeWeight_normalFour_light h hρ hn hi₁ hl₁]
      have hsum_le := Finset.sum_le_sum hle
      have hsplit := sum_out_filter_split v
        (fun d : G.Dart ↦ 5 ≤ rotationFaceDegree G ρ (rotationFaceOf G ρ d))
        (fun d : G.Dart ↦
          if 5 ≤ rotationFaceDegree G ρ (rotationFaceOf G ρ d) then (1 / 3 : ℚ) else 1)
      rw [hsplit] at hsum_le
      have hcard5 : (outD.filter (fun d ↦
          5 ≤ rotationFaceDegree G ρ (rotationFaceOf G ρ d))).card = 3 := by
        have hsub : outD.filter (fun d ↦
            5 ≤ rotationFaceDegree G ρ (rotationFaceOf G ρ d)) =
            Finset.univ.filter fun d : G.Dart ↦
              d.fst = v ∧ 5 ≤ rotationFaceDegree G ρ (rotationFaceOf G ρ d) := by
          ext d; simp [outD]
        rw [hsub, h3_5]
      have hpart := Finset.card_filter_add_card_filter_not
        (s := outD) (fun d ↦ 5 ≤ rotationFaceDegree G ρ (rotationFaceOf G ρ d))
      rw [hout_card, hv4, hcard5] at hpart
      have hcard_not : (outD.filter (fun d ↦
          ¬ 5 ≤ rotationFaceDegree G ρ (rotationFaceOf G ρ d))).card = 1 := by omega
      have hc1 : ∑ d ∈ outD.filter (fun d ↦ 5 ≤ rotationFaceDegree G ρ (rotationFaceOf G ρ d)),
          (if 5 ≤ rotationFaceDegree G ρ (rotationFaceOf G ρ d) then (1 / 3 : ℚ) else 1) =
          3 * (1 / 3 : ℚ) := by
        calc _ = ∑ _ ∈ outD.filter (fun d ↦
              5 ≤ rotationFaceDegree G ρ (rotationFaceOf G ρ d)), (1 / 3 : ℚ) :=
            Finset.sum_congr rfl fun d hd ↦ by simp [(Finset.mem_filter.mp hd).2]
          _ = _ := by rw [Finset.sum_const, hcard5, nsmul_eq_mul]; norm_num
      have hc2 : ∑ d ∈ outD.filter (fun d ↦
          ¬ 5 ≤ rotationFaceDegree G ρ (rotationFaceOf G ρ d)),
          (if 5 ≤ rotationFaceDegree G ρ (rotationFaceOf G ρ d) then (1 / 3 : ℚ) else 1) = 1 := by
        calc _ = ∑ _ ∈ outD.filter (fun d ↦
              ¬ 5 ≤ rotationFaceDegree G ρ (rotationFaceOf G ρ d)), (1 : ℚ) :=
            Finset.sum_congr rfl fun d hd ↦ by simp [(Finset.mem_filter.mp hd).2]
          _ = _ := by rw [Finset.sum_const, hcard_not, nsmul_eq_mul]; norm_num
      rw [hc1, hc2] at hsum_le
      linarith
    · obtain ⟨_, l, f₂, hne_lf, hil, hif₂, hl, hf₂, hc₂⟩ := isWeakFourVertex_iff.mp hw
      obtain ⟨hl4, hc_l⟩ := faceThreeVertexCount_eq_two_of_isLightFourFace hρ hmin2 hl
      obtain ⟨dl, hdl_mem, hdl_fst⟩ := faceIncident_iff.mp hil
      obtain ⟨df2, hdf2_mem, hdf2_fst⟩ := faceIncident_iff.mp hif₂
      have hdl_out : dl ∈ outD := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdl_fst⟩
      have hdf2_out : df2 ∈ outD := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdf2_fst⟩
      have hdl_f : rotationFaceOf G ρ dl = l := (mem_rotationFaceDarts_iff G ρ).mp hdl_mem
      have hdf2_f : rotationFaceOf G ρ df2 = f₂ := (mem_rotationFaceDarts_iff G ρ).mp hdf2_mem
      have hne_d : dl ≠ df2 := fun heq ↦ hne_lf (by rw [← hdl_f, ← hdf2_f, heq])
      let rest := (outD.erase dl).erase df2
      have hrest_card : rest.card = 2 := by
        have h1 : df2 ∈ outD.erase dl := Finset.mem_erase.mpr ⟨hne_d.symm, hdf2_out⟩
        rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem hdl_out, hout_card, hv4]
      have hsum_split : ∑ d ∈ outD, dischargeWeight G ρ v (rotationFaceOf G ρ d) =
          dischargeWeight G ρ v l + dischargeWeight G ρ v f₂ +
          ∑ d ∈ rest, dischargeWeight G ρ v (rotationFaceOf G ρ d) := by
        rw [← hdl_f, ← hdf2_f, ← Finset.add_sum_erase outD _ hdl_out,
          ← Finset.add_sum_erase (outD.erase dl) _ (Finset.mem_erase.mpr ⟨hne_d.symm, hdf2_out⟩)]
        ring
      have hrest_ge5 : ∀ d ∈ rest, 5 ≤ rotationFaceDegree G ρ (rotationFaceOf G ρ d) :=
        fun d hd ↦ by
          have hd_er := Finset.mem_erase.mp hd
          have hd_out := Finset.mem_erase.mp hd_er.2
          have h4ge := hge4 d hd_out.2
          by_contra hlt5
          have hd4 : rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4 := by omega
          have hdisj3 : ({d, dl, df2} : Finset G.Dart) ⊆
              outD.filter (fun x ↦ rotationFaceDegree G ρ (rotationFaceOf G ρ x) = 4) := by
            intro x hx
            rcases by simpa using hx with rfl | rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hd_out.2, hd4⟩
            · exact Finset.mem_filter.mpr ⟨hdl_out, hdl_f ▸ hl4⟩
            · exact Finset.mem_filter.mpr ⟨hdf2_out, hdf2_f ▸ hf₂⟩
          have h3c : ({d, dl, df2} : Finset G.Dart).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hd_er.1, hd_out.1]),
              Finset.card_pair hne_d]
          have := (Finset.card_le_card hdisj3).trans hfour_bound
          omega
      have hnl2 : ¬ IsLightFourFace G ρ f₂ := fun hl2 ↦ by
        have := (faceThreeVertexCount_eq_two_of_isLightFourFace hρ hmin2 hl2).2
        omega
      have hw_l : dischargeWeight G ρ v l = 1 := dischargeWeight_weakFour_light h hρ hw hil hl
      have hw_f2 := dischargeWeight_weakFour_nonlight_le h hρ hw hif₂ hf₂ hnl2
      by_cases hsp1 : (specialFiveFaceFinset G ρ v).card ≤ 1
      · have hw_f2_val : dischargeWeight G ρ v f₂ = 1 / 2 := by
          rw [hw_f2]; simp [hsp1]
        have hrest_sum : ∑ d ∈ rest, dischargeWeight G ρ v (rotationFaceOf G ρ d) ≤ 1 / 2 := by
          obtain ⟨da, db, hne_ab, hpair⟩ := Finset.card_eq_two.mp hrest_card
          rw [hpair, Finset.sum_pair hne_ab]
          have ha_in : da ∈ rest := hpair ▸ Finset.mem_insert_self _ _
          have hb_in : db ∈ rest := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          have ha_out : da ∈ outD := (Finset.mem_erase.mp (Finset.mem_erase.mp ha_in).2).2
          have hb_out : db ∈ outD := (Finset.mem_erase.mp (Finset.mem_erase.mp hb_in).2).2
          have ha5 := hrest_ge5 da ha_in
          have hb5 := hrest_ge5 db hb_in
          have hbd_each : ∀ d ∈ rest, dischargeWeight G ρ v (rotationFaceOf G ρ d) ≤ 1 / 3 := by
            intro d hd
            have hd_out := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2
            rcases Nat.eq_or_lt_of_le (hrest_ge5 d hd) with h5 | h6
            · by_cases hsp : IsSpecialFiveFace G ρ v (rotationFaceOf G ρ d)
              · rw [dischargeWeight_weakFour_specialFive h hρ hw (hinc_d d hd_out) h5.symm hsp]
              · rw [dischargeWeight_weakFour_nonSpecialFive h hρ hw (hinc_d d hd_out) h5.symm hsp]
                norm_num
            · rw [dischargeWeight_of_six_le_face v h6]; norm_num
          by_cases ha_sp : rotationFaceDegree G ρ (rotationFaceOf G ρ da) = 5 ∧
              IsSpecialFiveFace G ρ v (rotationFaceOf G ρ da)
          · have hb_le : dischargeWeight G ρ v (rotationFaceOf G ρ db) ≤ 1 / 6 := by
              rcases Nat.eq_or_lt_of_le hb5 with hb5_eq | hb6
              · have hnb_sp : ¬ IsSpecialFiveFace G ρ v (rotationFaceOf G ρ db) := by
                  intro hsp_b
                  have hne_f : rotationFaceOf G ρ da ≠ rotationFaceOf G ρ db := fun heq ↦
                    hne_ab (five_face_darts_inj_at_v h hρ (Finset.mem_filter.mp ha_out).2
                      (Finset.mem_filter.mp hb_out).2 ha_sp.1 heq)
                  have hsub2 : ({rotationFaceOf G ρ da, rotationFaceOf G ρ db} :
                      Finset (RotationFace G ρ)) ⊆ specialFiveFaceFinset G ρ v := by
                    intro f hf
                    rcases by simpa using hf with rfl | rfl
                    · exact mem_specialFiveFaceFinset.mpr ⟨hinc_d da ha_out, ha_sp.2⟩
                    · exact mem_specialFiveFaceFinset.mpr ⟨hinc_d db hb_out, hsp_b⟩
                  have h2c : ({rotationFaceOf G ρ da, rotationFaceOf G ρ db} :
                      Finset (RotationFace G ρ)).card = 2 := Finset.card_pair hne_f
                  have := Finset.card_le_card hsub2
                  omega
                rw [dischargeWeight_weakFour_nonSpecialFive h hρ hw (hinc_d db hb_out)
                  hb5_eq.symm hnb_sp]
              · rw [dischargeWeight_of_six_le_face v hb6]; norm_num
            linarith [hbd_each da ha_in]
          · have ha_le : dischargeWeight G ρ v (rotationFaceOf G ρ da) ≤ 1 / 6 := by
              rcases Nat.eq_or_lt_of_le ha5 with ha5_eq | ha6
              · rw [dischargeWeight_weakFour_nonSpecialFive h hρ hw (hinc_d da ha_out)
                  ha5_eq.symm (fun hsp ↦ ha_sp ⟨ha5_eq.symm, hsp⟩)]
              · rw [dischargeWeight_of_six_le_face v ha6]; norm_num
            linarith [hbd_each db hb_in]
        rw [hsum_split, hw_l, hw_f2_val]; linarith
      · have hw_f2_val : dischargeWeight G ρ v f₂ = 1 / 3 := by
          rw [hw_f2]; simp [hsp1]
        have hrest_sum : ∑ d ∈ rest, dischargeWeight G ρ v (rotationFaceOf G ρ d) ≤ 2 / 3 := by
          calc _ ≤ ∑ _ ∈ rest, (1 / 3 : ℚ) := Finset.sum_le_sum fun d hd ↦ by
                have hd_out := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2
                rcases Nat.eq_or_lt_of_le (hrest_ge5 d hd) with h5 | h6
                · by_cases hsp : IsSpecialFiveFace G ρ v (rotationFaceOf G ρ d)
                  · rw [dischargeWeight_weakFour_specialFive h hρ hw (hinc_d d hd_out) h5.symm hsp]
                  · rw [dischargeWeight_weakFour_nonSpecialFive h hρ hw (hinc_d d hd_out)
                      h5.symm hsp]
                    norm_num
                · rw [dischargeWeight_of_six_le_face v h6]; norm_num
            _ = _ := by rw [Finset.sum_const, hrest_card, nsmul_eq_mul]; norm_num
        rw [hsum_split, hw_l, hw_f2_val]; linarith
    · obtain ⟨_, l, f₂, hne_lf, hil, hif₂, hl, hf₂, hc₂⟩ := isVeryWeakFourVertex_iff.mp hvw
      obtain ⟨hl4, hc_l⟩ := faceThreeVertexCount_eq_two_of_isLightFourFace hρ hmin2 hl
      obtain ⟨dl, hdl_mem, hdl_fst⟩ := faceIncident_iff.mp hil
      have hdl_out : dl ∈ outD := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdl_fst⟩
      have hdl_f : rotationFaceOf G ρ dl = l := (mem_rotationFaceDarts_iff G ρ).mp hdl_mem
      have hw_l : dischargeWeight G ρ v l = 1 :=
        dischargeWeight_veryWeakFour_light h hρ hvw hil hl
      by_cases hex : ∃ f₁ : RotationFace G ρ, FaceIncident G ρ v f₁ ∧ IsFourFourFourThreeFace G ρ f₁
      · obtain ⟨f₁, hi₁, hf₁⟩ := hex
        have hf₁_deg := (isFourFaceDeg_iff.mp (isFourFourFourThreeFace_iff.mp hf₁)).1
        have hf₁_cnt : faceThreeVertexCount G ρ f₁ = 1 := by
          obtain ⟨_, d₀, hd₀, hdeg⟩ := isFourFaceDeg_iff.mp (isFourFourFourThreeFace_iff.mp hf₁)
          rw [faceThreeVertexCount_fourFace_eq_fi hρ hmin2 hf₁_deg hd₀]
          rcases hdeg with ⟨k0, k1, k2, k3⟩ | ⟨k0, k3, k2, k1⟩ <;> (rw [k0, k1, k2, k3]; decide)
        have hne_lf1 : l ≠ f₁ := fun heq ↦ by rw [← heq, hc_l] at hf₁_cnt; omega
        obtain ⟨df1, hdf1_mem, hdf1_fst⟩ := faceIncident_iff.mp hi₁
        have hdf1_out : df1 ∈ outD := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdf1_fst⟩
        have hdf1_f : rotationFaceOf G ρ df1 = f₁ := (mem_rotationFaceDarts_iff G ρ).mp hdf1_mem
        have hne_d : dl ≠ df1 := fun heq ↦ hne_lf1 (by rw [← hdl_f, ← hdf1_f, heq])
        let rest := (outD.erase dl).erase df1
        have hrest_card : rest.card = 2 := by
          have h1 : df1 ∈ outD.erase dl := Finset.mem_erase.mpr ⟨hne_d.symm, hdf1_out⟩
          rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem hdl_out, hout_card, hv4]
        have hw_f1 : dischargeWeight G ρ v f₁ = 2 / 3 :=
          dischargeWeight_veryWeakFour_4443 h hρ hvw hi₁ hf₁
        have hrest_ge5 : ∀ d ∈ rest, 5 ≤ rotationFaceDegree G ρ (rotationFaceOf G ρ d) :=
          fun d hd ↦ by
            have hd_er := Finset.mem_erase.mp hd
            have hd_out := Finset.mem_erase.mp hd_er.2
            have h4ge := hge4 d hd_out.2
            by_contra hlt5
            have hd4 : rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4 := by omega
            have hdisj3 : ({d, dl, df1} : Finset G.Dart) ⊆
                outD.filter (fun x ↦ rotationFaceDegree G ρ (rotationFaceOf G ρ x) = 4) := by
              intro x hx
              rcases by simpa using hx with rfl | rfl | rfl
              · exact Finset.mem_filter.mpr ⟨hd_out.2, hd4⟩
              · exact Finset.mem_filter.mpr ⟨hdl_out, hdl_f ▸ hl4⟩
              · exact Finset.mem_filter.mpr ⟨hdf1_out, hdf1_f ▸ hf₁_deg⟩
            have h3c : ({d, dl, df1} : Finset G.Dart).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hd_er.1, hd_out.1]),
                Finset.card_pair hne_d]
            have := (Finset.card_le_card hdisj3).trans hfour_bound
            omega
        have hsp_le1 := (h.veryWeak_with_4443_special_fiveFaces hρ hvw hi₁ hf₁).1
        have hrest_sum : ∑ d ∈ rest, dischargeWeight G ρ v (rotationFaceOf G ρ d) ≤ 1 / 3 := by
          obtain ⟨da, db, hne_ab, hpair⟩ := Finset.card_eq_two.mp hrest_card
          rw [hpair, Finset.sum_pair hne_ab]
          have ha_in : da ∈ rest := hpair ▸ Finset.mem_insert_self _ _
          have hb_in : db ∈ rest := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          have ha_out : da ∈ outD := (Finset.mem_erase.mp (Finset.mem_erase.mp ha_in).2).2
          have hb_out : db ∈ outD := (Finset.mem_erase.mp (Finset.mem_erase.mp hb_in).2).2
          have hbd_each : ∀ d ∈ rest, dischargeWeight G ρ v (rotationFaceOf G ρ d) ≤ 1 / 3 := by
            intro d hd
            have hd_out := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2
            rcases Nat.eq_or_lt_of_le (hrest_ge5 d hd) with h5 | h6
            · by_cases hsp : IsSpecialFiveFace G ρ v (rotationFaceOf G ρ d)
              · rw [dischargeWeight_veryWeakFour_five_special h hρ hvw
                  (hinc_d d hd_out) h5.symm hsp]
              · rw [dischargeWeight_veryWeakFour_five_nonSpecial_of_4443 h hρ hvw
                  (hinc_d d hd_out) h5.symm hsp ⟨f₁, hi₁, hf₁⟩]; norm_num
            · rw [dischargeWeight_of_six_le_face v h6]; norm_num
          by_cases ha_sp : rotationFaceDegree G ρ (rotationFaceOf G ρ da) = 5 ∧
              IsSpecialFiveFace G ρ v (rotationFaceOf G ρ da)
          · have hb_le : dischargeWeight G ρ v (rotationFaceOf G ρ db) ≤ 0 := by
              rcases Nat.eq_or_lt_of_le (hrest_ge5 db hb_in) with hb5 | hb6
              · have hnb_sp : ¬ IsSpecialFiveFace G ρ v (rotationFaceOf G ρ db) := fun hsp_b ↦ by
                  have hne_f : rotationFaceOf G ρ da ≠ rotationFaceOf G ρ db := fun heq ↦
                    hne_ab (five_face_darts_inj_at_v h hρ (Finset.mem_filter.mp ha_out).2
                      (Finset.mem_filter.mp hb_out).2 ha_sp.1 heq)
                  have hsub2 : ({rotationFaceOf G ρ da, rotationFaceOf G ρ db} :
                      Finset (RotationFace G ρ)) ⊆ specialFiveFaceFinset G ρ v := by
                    intro f hf
                    rcases by simpa using hf with rfl | rfl
                    · exact mem_specialFiveFaceFinset.mpr ⟨hinc_d da ha_out, ha_sp.2⟩
                    · exact mem_specialFiveFaceFinset.mpr ⟨hinc_d db hb_out, hsp_b⟩
                  have h2c : ({rotationFaceOf G ρ da, rotationFaceOf G ρ db} :
                      Finset (RotationFace G ρ)).card = 2 := Finset.card_pair hne_f
                  have := Finset.card_le_card hsub2
                  omega
                rw [dischargeWeight_veryWeakFour_five_nonSpecial_of_4443 h hρ hvw
                  (hinc_d db hb_out) hb5.symm hnb_sp ⟨f₁, hi₁, hf₁⟩]
              · rw [dischargeWeight_of_six_le_face v hb6]
            linarith [hbd_each da ha_in]
          · have ha_le : dischargeWeight G ρ v (rotationFaceOf G ρ da) ≤ 0 := by
              rcases Nat.eq_or_lt_of_le (hrest_ge5 da ha_in) with ha5 | ha6
              · rw [dischargeWeight_veryWeakFour_five_nonSpecial_of_4443 h hρ hvw
                  (hinc_d da ha_out) ha5.symm (fun hsp ↦ ha_sp ⟨ha5.symm, hsp⟩) ⟨f₁, hi₁, hf₁⟩]
              · rw [dischargeWeight_of_six_le_face v ha6]
            linarith [hbd_each db hb_in]
        have hsum_split : ∑ d ∈ outD, dischargeWeight G ρ v (rotationFaceOf G ρ d) =
            dischargeWeight G ρ v l + dischargeWeight G ρ v f₁ +
            ∑ d ∈ rest, dischargeWeight G ρ v (rotationFaceOf G ρ d) := by
          rw [← hdl_f, ← hdf1_f, ← Finset.add_sum_erase outD _ hdl_out,
            ← Finset.add_sum_erase (outD.erase dl) _ (Finset.mem_erase.mpr ⟨hne_d.symm, hdf1_out⟩)]
          ring
        rw [hsum_split, hw_l, hw_f1]; linarith
      · have hrest_le : ∀ d ∈ outD.erase dl,
            dischargeWeight G ρ v (rotationFaceOf G ρ d) ≤ 1 / 3 := fun d hd ↦ by
          have hd_er := Finset.mem_erase.mp hd
          have hd_out := hd_er.2
          have hne_fl : rotationFaceOf G ρ d ≠ l := fun heq ↦
            hd_er.1 (four_face_darts_inj_at_v h hρ (Finset.mem_filter.mp hd_out).2
              (Finset.mem_filter.mp hdl_out).2 (by rw [heq, hl4]) (heq.trans hdl_f.symm))
          have hnl : ¬ IsLightFourFace G ρ (rotationFaceOf G ρ d) := fun hl_d ↦
            hne_fl (h.eq_of_isLightFourFace_at_fourVertex hρ hv4 (hinc_d d hd_out) hil hl_d hl)
          have hge := hge4 d hd_out
          rcases (show rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4 ∨
              rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 5 ∨
              6 ≤ rotationFaceDegree G ρ (rotationFaceOf G ρ d) by omega) with h4 | h5 | h6
          · rw [dischargeWeight_veryWeakFour_four_nonlight_of_no_4443 h hρ hvw
              (hinc_d d hd_out) h4 hnl hex]
          · rw [dischargeWeight_veryWeakFour_five_of_no_4443 h hρ hvw (hinc_d d hd_out) h5 hex]
          · rw [dischargeWeight_of_six_le_face v h6]; norm_num
        have hsum_split : ∑ d ∈ outD, dischargeWeight G ρ v (rotationFaceOf G ρ d) =
            dischargeWeight G ρ v l +
            ∑ d ∈ outD.erase dl, dischargeWeight G ρ v (rotationFaceOf G ρ d) := by
          rw [← hdl_f, ← Finset.add_sum_erase outD _ hdl_out]
        have hrest_sum : ∑ d ∈ outD.erase dl,
            dischargeWeight G ρ v (rotationFaceOf G ρ d) ≤ 1 := by
          calc _ ≤ ∑ _ ∈ outD.erase dl, (1 / 3 : ℚ) := Finset.sum_le_sum hrest_le
            _ = _ := by
              rw [Finset.sum_const, Finset.card_erase_of_mem hdl_out, hout_card, hv4, nsmul_eq_mul]
              norm_num
        rw [hsum_split, hw_l]; linarith
  · have hk5 : G.degree v = 5 ∨ 6 ≤ G.degree v := by omega
    have hsplit := sum_out_filter_split v
      (fun d : G.Dart ↦ rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4)
      (fun d : G.Dart ↦ dischargeWeight G ρ v (rotationFaceOf G ρ d))
    have hpart := Finset.card_filter_add_card_filter_not
      (s := outD) (fun d ↦ rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4)
    rw [hout_card] at hpart
    rcases hk5 with hv5 | hv6
    · have hv5_q : (G.degree v : ℚ) = 5 := by exact_mod_cast hv5
      have h4_le : ∑ d ∈ outD.filter (fun d ↦ rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4),
          dischargeWeight G ρ v (rotationFaceOf G ρ d) ≤
          ((outD.filter (fun d ↦
            rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4)).card : ℚ) * 1 := by
        calc _ ≤ ∑ _ ∈ outD.filter (fun d ↦
              rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4), (1 : ℚ) :=
            Finset.sum_le_sum fun d hd ↦ by
              rw [dischargeWeight_five_four hv5 (hinc_d d (Finset.mem_filter.mp hd).1)
                (Finset.mem_filter.mp hd).2]
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      have h5_le : ∑ d ∈ outD.filter (fun d ↦ rotationFaceDegree G ρ (rotationFaceOf G ρ d) ≠ 4),
          dischargeWeight G ρ v (rotationFaceOf G ρ d) ≤
          ((outD.filter (fun d ↦
            rotationFaceDegree G ρ (rotationFaceOf G ρ d) ≠ 4)).card : ℚ) * (2 / 3) := by
        calc _ ≤ ∑ _ ∈ outD.filter (fun d ↦
              rotationFaceDegree G ρ (rotationFaceOf G ρ d) ≠ 4), (2 / 3 : ℚ) :=
            Finset.sum_le_sum fun d hd ↦ by
              have h4ge := hge4 d (Finset.mem_filter.mp hd).1
              have hne4 := (Finset.mem_filter.mp hd).2
              rcases Nat.eq_or_lt_of_le (show 5 ≤ rotationFaceDegree G ρ (rotationFaceOf G ρ d)
                  by omega) with h5 | h6
              · rw [dischargeWeight_fivePlus_five (by omega) (hinc_d d (Finset.mem_filter.mp hd).1)
                  h5.symm]
              · rw [dischargeWeight_of_six_le_face v h6]; norm_num
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [hv5] at hfour_bound hpart
      have hc4_q : ((outD.filter (fun d ↦
          rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4)).card : ℚ) ≤ 2 := by
        exact_mod_cast (by omega : _ ≤ 2)
      have htot_q : ((outD.filter (fun d ↦
          rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4)).card : ℚ) +
          ((outD.filter (fun d ↦
            rotationFaceDegree G ρ (rotationFaceOf G ρ d) ≠ 4)).card : ℚ) = 5 := by
        exact_mod_cast hpart
      rw [hsplit]; linarith
    · have h4_le : ∑ d ∈ outD.filter (fun d ↦ rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4),
          dischargeWeight G ρ v (rotationFaceOf G ρ d) ≤
          ((outD.filter (fun d ↦
            rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4)).card : ℚ) * (4 / 3) := by
        calc _ ≤ ∑ _ ∈ outD.filter (fun d ↦
              rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4), (4 / 3 : ℚ) :=
            Finset.sum_le_sum fun d hd ↦ by
              rw [dischargeWeight_six_four hv6 (hinc_d d (Finset.mem_filter.mp hd).1)
                (Finset.mem_filter.mp hd).2]
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      have h5_le : ∑ d ∈ outD.filter (fun d ↦ rotationFaceDegree G ρ (rotationFaceOf G ρ d) ≠ 4),
          dischargeWeight G ρ v (rotationFaceOf G ρ d) ≤
          ((outD.filter (fun d ↦
            rotationFaceDegree G ρ (rotationFaceOf G ρ d) ≠ 4)).card : ℚ) * (2 / 3) := by
        calc _ ≤ ∑ _ ∈ outD.filter (fun d ↦
              rotationFaceDegree G ρ (rotationFaceOf G ρ d) ≠ 4), (2 / 3 : ℚ) :=
            Finset.sum_le_sum fun d hd ↦ by
              have h4ge := hge4 d (Finset.mem_filter.mp hd).1
              have hne4 := (Finset.mem_filter.mp hd).2
              rcases Nat.eq_or_lt_of_le (show 5 ≤ rotationFaceDegree G ρ (rotationFaceOf G ρ d)
                  by omega) with h5 | h6
              · rw [dischargeWeight_fivePlus_five (by omega) (hinc_d d (Finset.mem_filter.mp hd).1)
                  h5.symm]
              · rw [dischargeWeight_of_six_le_face v h6]; norm_num
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      have h2c : 2 * (outD.filter (fun d ↦
          rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4)).card ≤ G.degree v := by omega
      have h2c_q : 2 * ((outD.filter (fun d ↦
          rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4)).card : ℚ) ≤ G.degree v := by
        exact_mod_cast h2c
      have htot_q : ((outD.filter (fun d ↦
          rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4)).card : ℚ) +
          ((outD.filter (fun d ↦
            rotationFaceDegree G ρ (rotationFaceOf G ρ d) ≠ 4)).card : ℚ) = G.degree v := by
        exact_mod_cast hpart
      have hv6_q : (6 : ℚ) ≤ G.degree v := by exact_mod_cast hv6
      rw [hsplit]; linarith

end VertexCharges

end Papers.arxiv_2201_12028
