module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orgest Zaka, James F. Peters, "Invariant
   and Preserving Transforms for Cross Ratio of 4-Points in a line on Desargues Affine Plane",
   arXiv:2211.16055 (v2), https://arxiv.org/abs/2211.16055. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16055.LineSkewField
public import Papers.arxiv_2211_16055.InvariantTransforms

/-!
# Cross-Ratio Preserving Geometric Transforms in Desarguesian Affine Planes

Formalization of Section 3 of Zaka and Peters (`arXiv:2211.16055v2`), establishing that
collineations, translations, parallel projections, and dilatations preserve the geometric
cross-ratio of four collinear points on lines of a Desarguesian affine plane `(P, L)`, under
standard Lean axioms:

- **Ring-Isomorphism Preservation (`ringEquiv_crossRatio`)**: Every division-ring isomorphism
  `φ : K₁ ≃+* K₂` commutes with `ratioTwo`, `ratioThree`, and `crossRatio`.
- **Translations Preserve Cross-Ratio (Theorem 5)**:
  `translation_preserves_crossRatio` (image-frame form `τ(c_r(A, B; C, D)) =
  c_r(τ(A), τ(B); τ(C), τ(D))`) and `crossRatio_translation_same_frame` (when `τ` maps `F.line`
  onto itself).
- **Parallel Projections Preserve Cross-Ratio (Theorem 6)**:
  `parallelProj_preserves_crossRatio` (`P_P(c_r(A, B; C, D)) =
  c_r(P_P(A), P_P(B); P_P(C), P_P(D))`, covering both parallel and intersecting lines).
- **Dilatations Preserve Cross-Ratio (Theorem 7)**:
  `dilatation_preserves_crossRatio` (image-frame form `δ(c_r(A, B; C, D)) =
  c_r(δ(A), δ(B); δ(C), δ(D))`) and `crossRatio_dilatation_same_frame` (when `δ` maps `F.line`
  onto itself and fixes `F.origin`).
- **Geometric Non-Vacuity (`quaternion_plane_preserving_witness`)**: Instantiation of all three
  preservation theorems on the non-commutative Desarguesian plane over `Quaternion ℝ`.
-/

@[expose] public section

namespace Papers.arxiv_2211_16055

open Configuration

section RingEquivPreservation

variable {K₁ K₂ : Type*} [DivisionRing K₁] [DivisionRing K₂]

/-- Every division-ring isomorphism `φ : K₁ ≃+* K₂` preserves 2-point ratios. -/
theorem ringEquiv_ratioTwo (φ : K₁ ≃+* K₂) (a b : K₁) :
    φ (ratioTwo a b) = ratioTwo (φ a) (φ b) := by
  rw [ratioTwo_def, ratioTwo_def, map_mul, map_inv₀]

/-- Every division-ring isomorphism `φ : K₁ ≃+* K₂` preserves 3-point ratios. -/
theorem ringEquiv_ratioThree (φ : K₁ ≃+* K₂) (a b c : K₁) :
    φ (ratioThree a b c) = ratioThree (φ a) (φ b) (φ c) := by
  rw [ratioThree_def, ratioThree_def, map_mul, map_inv₀, map_sub, map_sub]

/-- Every division-ring isomorphism `φ : K₁ ≃+* K₂` preserves the 4-point cross-ratio:
`φ(c_r(a, b; c, d)) = c_r(φ(a), φ(b); φ(c), φ(d))`. -/
theorem ringEquiv_crossRatio (φ : K₁ ≃+* K₂) (a b c d : K₁) :
    φ (crossRatio a b c d) = crossRatio (φ a) (φ b) (φ c) (φ d) := by
  rw [crossRatio_def, crossRatio_def, map_mul, map_mul, map_mul, map_inv₀, map_inv₀,
    map_sub, map_sub, map_sub, map_sub]

end RingEquivPreservation

section GeometricPreservation

variable {P L : Type*} [Membership P L] [AffinePlane P L] [IsDesarguesian P L]

/-- Every collineation `e : Collineation P L` preserves the geometric cross-ratio between a line
frame `F` and its image frame `F.map e.toIso`. -/
theorem collineation_preserves_crossRatio (e : Collineation P L) (F : LineFrame P L)
    (A B C D : LineCoord F) :
    collineationRingEquiv e F (crossRatio A B C D) =
      crossRatio (collineationRingEquiv e F A) (collineationRingEquiv e F B)
        (collineationRingEquiv e F C) (collineationRingEquiv e F D) :=
  ringEquiv_crossRatio (collineationRingEquiv e F) A B C D

/-- **Theorem 5 (Image-Frame Form)**: Every translation `τ : translationSubgroup P L` preserves
the geometric cross-ratio between `F` and `F.map τ.1.toIso`:
`τ(c_r(A, B; C, D)) = c_r(τ(A), τ(B); τ(C), τ(D))` (Section 3, Theorem 5). -/
theorem translation_preserves_crossRatio (τ : translationSubgroup P L) (F : LineFrame P L)
    (A B C D : LineCoord F) :
    translationRingEquiv τ F (crossRatio A B C D) =
      crossRatio (translationRingEquiv τ F A) (translationRingEquiv τ F B)
        (translationRingEquiv τ F C) (translationRingEquiv τ F D) :=
  ringEquiv_crossRatio (translationRingEquiv τ F) A B C D

/-- **Theorem 5 (Same-Line Form)**: When a translation `τ : translationSubgroup P L` maps
`F.line` onto itself (`hL : τ.1.lineEquiv F.line = F.line`), the induced self-map
`selfLineCoord τ.1 F hL` leaves the cross-ratio invariant in `LineCoord F`
(Section 3, Theorem 5). -/
theorem crossRatio_translation_same_frame (τ : translationSubgroup P L) (F : LineFrame P L)
    (hL : τ.1.lineEquiv F.line = F.line) (A B C D : LineCoord F) :
    crossRatio (selfLineCoord τ.1 F hL A) (selfLineCoord τ.1 F hL B)
      (selfLineCoord τ.1 F hL C) (selfLineCoord τ.1 F hL D) = crossRatio A B C D := by
  have hact : ∀ X : LineCoord F,
      selfLineCoord τ.1 F hL X = naturalTranslation (selfLineCoord τ.1 F hL 0) X := fun X ↦ by
    rw [translation_selfLineCoord_eq_add τ.2 F hL X, naturalTranslation_apply, add_comm]
  rw [hact A, hact B, hact C, hact D]
  exact crossRatio_naturalTranslation (selfLineCoord τ.1 F hL 0) A B C D

/-- **Theorem 6 (Parallel Projection Preserves Cross-Ratio)**: Parallel projection between two
lines `F.line` and `l₂` along any transversal direction `d` preserves the geometric cross-ratio
of four points on `F.line` (Section 3, Theorem 6):
`P_P(c_r(A, B; C, D)) = c_r(P_P(A), P_P(B); P_P(C), P_P(D))`. -/
theorem parallelProj_preserves_crossRatio (F : LineFrame P L) (l₂ : L) (d : Direction P L)
    (hd₁ : d ≠ directionOf P F.line) (hd₂ : d ≠ directionOf P l₂)
    (A B C D : LineCoord F) :
    parallelProjRingEquiv F l₂ d hd₁ hd₂ (crossRatio A B C D) =
      crossRatio (parallelProjRingEquiv F l₂ d hd₁ hd₂ A)
        (parallelProjRingEquiv F l₂ d hd₁ hd₂ B)
        (parallelProjRingEquiv F l₂ d hd₁ hd₂ C)
        (parallelProjRingEquiv F l₂ d hd₁ hd₂ D) :=
  ringEquiv_crossRatio (parallelProjRingEquiv F l₂ d hd₁ hd₂) A B C D

/-- **Theorem 7 (Image-Frame Form)**: Every dilatation `δ : dilatationSubgroup P L` preserves
the geometric cross-ratio between `F` and `F.map δ.1.toIso`:
`δ(c_r(A, B; C, D)) = c_r(δ(A), δ(B); δ(C), δ(D))` (Section 3, Theorem 7). -/
theorem dilatation_preserves_crossRatio (δ : dilatationSubgroup P L) (F : LineFrame P L)
    (A B C D : LineCoord F) :
    dilatationRingEquiv δ F (crossRatio A B C D) =
      crossRatio (dilatationRingEquiv δ F A) (dilatationRingEquiv δ F B)
        (dilatationRingEquiv δ F C) (dilatationRingEquiv δ F D) :=
  ringEquiv_crossRatio (dilatationRingEquiv δ F) A B C D

/-- **Theorem 7 (Same-Line Form)**: When a dilatation `δ : dilatationSubgroup P L` maps `F.line`
onto itself (`hL : δ.1.lineEquiv F.line = F.line`) and fixes `F.origin` (`hO`), the induced
self-map `selfLineCoord δ.1 F hL` leaves the cross-ratio invariant in `LineCoord F`
(Section 3, Theorem 7). -/
theorem crossRatio_dilatation_same_frame (δ : dilatationSubgroup P L) (F : LineFrame P L)
    (hL : δ.1.lineEquiv F.line = F.line) (hO : δ.1.pointEquiv F.origin = F.origin)
    (A B C D : LineCoord F) :
    crossRatio (selfLineCoord δ.1 F hL A) (selfLineCoord δ.1 F hL B)
      (selfLineCoord δ.1 F hL C) (selfLineCoord δ.1 F hL D) = crossRatio A B C D := by
  have h1_ne : selfLineCoord δ.1 F hL 1 ≠ 0 := by
    intro h0
    have hp1 : δ.1.pointEquiv F.unit = F.origin := congrArg LineCoord.point h0
    exact F.origin_ne_unit (δ.1.pointEquiv.injective (hO.trans hp1.symm))
  have hact : ∀ X : LineCoord F,
      selfLineCoord δ.1 F hL X = inversionMap (selfLineCoord δ.1 F hL 1) X := fun X ↦ by
    rw [dilatation_selfLineCoord_eq_mul δ.2 F hL hO X, inversionMap_apply]
  rw [hact A, hact B, hact C, hact D]
  exact crossRatio_inversionMap h1_ne A B C D

end GeometricPreservation

section QuaternionGeometricWitness

/-- Ambient point type `Quaternion ℝ × Quaternion ℝ` for the geometric non-vacuity witness. -/
abbrev QuatPlane := Quaternion ℝ × Quaternion ℝ

/-- Ambient line type `LeftAffineLine (Quaternion ℝ)` for the geometric non-vacuity witness. -/
abbrev QuatLine := LeftAffineLine (Quaternion ℝ)

private noncomputable def quatHorizLine (b : Quaternion ℝ) : QuatLine :=
  LeftAffineLine.mkLine (0, b) (1, 0) (fun h ↦ one_ne_zero (congrArg Prod.fst h))

private noncomputable def quatVertLine (a : Quaternion ℝ) : QuatLine :=
  LeftAffineLine.mkLine (a, 0) (0, 1) (fun h ↦ one_ne_zero (congrArg Prod.snd h))

@[simp] private lemma leftVecSmul_apply_local {K : Type*} [Mul K] (c : K) (v : K × K) :
    leftVecSmul c v = (c * v.1, c * v.2) := rfl

private noncomputable def quatHorizFrame : LineFrame QuatPlane QuatLine where
  line := quatHorizLine 0
  origin := (0, 0)
  unit := (1, 0)
  origin_mem := ⟨0, by simp⟩
  unit_mem := ⟨1, by simp⟩
  origin_ne_unit := fun h ↦ zero_ne_one (congrArg Prod.fst h)

private lemma parallel_of_same_dir {K : Type*} [DivisionRing K] {l₁ l₂ : LeftAffineLine K}
    {p₁ p₂ v : K × K}
    (hl₁ : l₁.carrier = {p | ∃ c : K, p = p₁ + leftVecSmul c v})
    (hl₂ : l₂.carrier = {p | ∃ c : K, p = p₂ + leftVecSmul c v}) :
    Parallel (K × K) l₁ l₂ := by
  by_cases h : l₁ = l₂
  · exact Or.inl h
  · refine Or.inr fun p ⟨hp₁, hp₂⟩ ↦ h ?_
    obtain ⟨c₁, hc₁⟩ := (hl₁ ▸ hp₁ : p ∈ {q | ∃ c : K, q = p₁ + leftVecSmul c v})
    obtain ⟨c₂, hc₂⟩ := (hl₂ ▸ hp₂ : p ∈ {q | ∃ c : K, q = p₂ + leftVecSmul c v})
    ext q
    rw [hl₁, hl₂]
    refine ⟨fun ⟨c, hq⟩ ↦ ⟨c + (c₂ - c₁), ?_⟩, fun ⟨c, hq⟩ ↦ ⟨c + (c₁ - c₂), ?_⟩⟩
    · refine Prod.ext ?_ ?_
      · have hq1 := congrArg Prod.fst hq
        have hc11 := congrArg Prod.fst hc₁
        have hc21 := congrArg Prod.fst hc₂
        dsimp only [leftVecSmul_apply_local, Prod.fst_add, Prod.snd_add] at hq1 hc11 hc21 ⊢
        have hp1_eq : p₁.1 = p₂.1 + c₂ * v.1 - c₁ * v.1 :=
          eq_sub_of_add_eq (hc11.symm.trans hc21)
        rw [hq1, hp1_eq, add_mul, sub_mul, sub_eq_add_neg, sub_eq_add_neg]
        abel
      · have hq2 := congrArg Prod.snd hq
        have hc12 := congrArg Prod.snd hc₁
        have hc22 := congrArg Prod.snd hc₂
        dsimp only [leftVecSmul_apply_local, Prod.fst_add, Prod.snd_add] at hq2 hc12 hc22 ⊢
        have hp1_eq : p₁.2 = p₂.2 + c₂ * v.2 - c₁ * v.2 :=
          eq_sub_of_add_eq (hc12.symm.trans hc22)
        rw [hq2, hp1_eq, add_mul, sub_mul, sub_eq_add_neg, sub_eq_add_neg]
        abel
    · refine Prod.ext ?_ ?_
      · have hq1 := congrArg Prod.fst hq
        have hc11 := congrArg Prod.fst hc₁
        have hc21 := congrArg Prod.fst hc₂
        dsimp only [leftVecSmul_apply_local, Prod.fst_add, Prod.snd_add] at hq1 hc11 hc21 ⊢
        have hp1_eq : p₁.1 = p₂.1 + c₂ * v.1 - c₁ * v.1 :=
          eq_sub_of_add_eq (hc11.symm.trans hc21)
        rw [hq1, hp1_eq, add_mul, sub_mul, sub_eq_add_neg, sub_eq_add_neg]
        abel
      · have hq2 := congrArg Prod.snd hq
        have hc12 := congrArg Prod.snd hc₁
        have hc22 := congrArg Prod.snd hc₂
        dsimp only [leftVecSmul_apply_local, Prod.fst_add, Prod.snd_add] at hq2 hc12 hc22 ⊢
        have hp1_eq : p₁.2 = p₂.2 + c₂ * v.2 - c₁ * v.2 :=
          eq_sub_of_add_eq (hc12.symm.trans hc22)
        rw [hq2, hp1_eq, add_mul, sub_mul, sub_eq_add_neg, sub_eq_add_neg]
        abel

private noncomputable def shiftLineMap (s : Quaternion ℝ × Quaternion ℝ) (l : QuatLine) :
    QuatLine where
  carrier := {p | (p.1 - s.1, p.2 - s.2) ∈ l.carrier}
  exists_param := by
    obtain ⟨p₀, v, hv, hcar⟩ := l.exists_param
    refine ⟨(p₀.1 + s.1, p₀.2 + s.2), v, hv, Set.ext fun p ↦ ?_⟩
    change (p.1 - s.1, p.2 - s.2) ∈ l.carrier ↔ ∃ c, p = (p₀.1 + s.1, p₀.2 + s.2) + leftVecSmul c v
    rw [hcar]
    refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩⟩
    · refine Prod.ext ?_ ?_
      · have h1 := congrArg Prod.fst hc
        dsimp only [leftVecSmul_apply_local, Prod.fst_add, Prod.snd_add] at h1 ⊢
        rw [add_right_comm p₀.1 s.1 (c * v.1)]
        exact sub_eq_iff_eq_add.mp h1
      · have h2 := congrArg Prod.snd hc
        dsimp only [leftVecSmul_apply_local, Prod.fst_add, Prod.snd_add] at h2 ⊢
        rw [add_right_comm p₀.2 s.2 (c * v.2)]
        exact sub_eq_iff_eq_add.mp h2
    · refine Prod.ext ?_ ?_
      · have h1 := congrArg Prod.fst hc
        dsimp only [leftVecSmul_apply_local, Prod.fst_add, Prod.snd_add] at h1 ⊢
        rw [add_right_comm p₀.1 s.1 (c * v.1)] at h1
        exact sub_eq_iff_eq_add.mpr h1
      · have h2 := congrArg Prod.snd hc
        dsimp only [leftVecSmul_apply_local, Prod.fst_add, Prod.snd_add] at h2 ⊢
        rw [add_right_comm p₀.2 s.2 (c * v.2)] at h2
        exact sub_eq_iff_eq_add.mpr h2

private noncomputable def quatShiftCollineation : Collineation QuatPlane QuatLine where
  pointEquiv :=
    { toFun := fun p ↦ (p.1 + 1, p.2)
      invFun := fun p ↦ (p.1 - 1, p.2)
      left_inv := fun p ↦ Prod.ext (add_sub_cancel_right p.1 1) rfl
      right_inv := fun p ↦ Prod.ext (sub_add_cancel p.1 1) rfl }
  lineEquiv :=
    { toFun := shiftLineMap (1, 0)
      invFun := shiftLineMap (-1, 0)
      left_inv := fun l ↦ by
        ext p
        change (p.1 - (-1) - 1, p.2 - 0 - 0) ∈ l.carrier ↔ p ∈ l.carrier
        have hp : (p.1 - (-1) - 1, p.2 - 0 - 0) = p := by
          refine Prod.ext ?_ (by simp)
          rw [sub_neg_eq_add, add_sub_cancel_right]
        rw [hp]
      right_inv := fun l ↦ by
        ext p
        change (p.1 - 1 - (-1), p.2 - 0 - 0) ∈ l.carrier ↔ p ∈ l.carrier
        have hp : (p.1 - 1 - (-1), p.2 - 0 - 0) = p := by
          refine Prod.ext ?_ (by simp)
          rw [sub_neg_eq_add, sub_add_cancel]
        rw [hp] }
  mem_iff' := by
    intro p l
    change (p.1 + 1 - 1, p.2 - 0) ∈ l.carrier ↔ p ∈ l.carrier
    have hp : (p.1 + 1 - 1, p.2 - 0) = p := Prod.ext (add_sub_cancel_right p.1 1) (sub_zero p.2)
    rw [hp]

private lemma quatShift_isTranslation :
    IsTranslation (P := QuatPlane) (L := QuatLine) quatShiftCollineation := by
  refine ⟨fun l ↦ ?_, Or.inr fun p hp ↦ ?_⟩
  · obtain ⟨p₀, v, hv, hcar⟩ := l.exists_param
    refine parallel_of_same_dir (p₁ := (p₀.1 + 1, p₀.2 + 0)) ?_ hcar
    ext p
    change (p.1 - 1, p.2 - 0) ∈ l.carrier ↔ ∃ c, p = (p₀.1 + 1, p₀.2 + 0) + leftVecSmul c v
    rw [hcar]
    refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩⟩
    · refine Prod.ext ?_ ?_
      · have h1 := congrArg Prod.fst hc
        dsimp only [leftVecSmul_apply_local, Prod.fst_add, Prod.snd_add] at h1 ⊢
        rw [add_right_comm p₀.1 (1 : Quaternion ℝ) (c * v.1)]
        exact sub_eq_iff_eq_add.mp h1
      · have h2 := congrArg Prod.snd hc
        dsimp only [leftVecSmul_apply_local, Prod.fst_add, Prod.snd_add] at h2 ⊢
        rw [add_right_comm p₀.2 (0 : Quaternion ℝ) (c * v.2)]
        exact sub_eq_iff_eq_add.mp h2
    · refine Prod.ext ?_ ?_
      · have h1 := congrArg Prod.fst hc
        dsimp only [leftVecSmul_apply_local, Prod.fst_add, Prod.snd_add] at h1 ⊢
        rw [add_right_comm p₀.1 (1 : Quaternion ℝ) (c * v.1)] at h1
        exact sub_eq_iff_eq_add.mpr h1
      · have h2 := congrArg Prod.snd hc
        dsimp only [leftVecSmul_apply_local, Prod.fst_add, Prod.snd_add] at h2 ⊢
        rw [add_right_comm p₀.2 (0 : Quaternion ℝ) (c * v.2)] at h2
        exact sub_eq_iff_eq_add.mpr h2
  · have h1 : p.1 + 1 = p.1 := congrArg Prod.fst hp
    simp at h1

private def quatUnitI : Quaternion ℝ := ⟨0, 1, 0, 0⟩

private lemma quatUnitI_mul_self : quatUnitI * quatUnitI = -1 := by
  ext <;> simp [quatUnitI]

private lemma quatUnitI_ne_zero : quatUnitI ≠ 0 := by
  intro h
  have h1 : quatUnitI.imI = (0 : Quaternion ℝ).imI := congrArg QuaternionAlgebra.imI h
  simp [quatUnitI] at h1

private noncomputable def quatScaleLine (l : QuatLine) : QuatLine where
  carrier := {p | (-quatUnitI * p.1, -quatUnitI * p.2) ∈ l.carrier}
  exists_param := by
    obtain ⟨p₀, v, hv, hcar⟩ := l.exists_param
    refine ⟨(quatUnitI * p₀.1, quatUnitI * p₀.2), v, hv, Set.ext fun p ↦ ?_⟩
    have hneg_i_i : (-quatUnitI) * quatUnitI = 1 := by
      rw [neg_mul, quatUnitI_mul_self, neg_neg]
    have hi_neg_i : quatUnitI * (-quatUnitI) = 1 := by
      rw [mul_neg, quatUnitI_mul_self, neg_neg]
    change (-quatUnitI * p.1, -quatUnitI * p.2) ∈ l.carrier ↔
      ∃ c, p = (quatUnitI * p₀.1, quatUnitI * p₀.2) + leftVecSmul c v
    rw [hcar]
    refine ⟨fun ⟨c, hc⟩ ↦ ⟨quatUnitI * c, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨-quatUnitI * c, ?_⟩⟩
    · have h1 := congrArg (fun q ↦ quatUnitI * q) (congrArg Prod.fst hc)
      have h2 := congrArg (fun q ↦ quatUnitI * q) (congrArg Prod.snd hc)
      dsimp only [leftVecSmul_apply_local, Prod.fst_add, Prod.snd_add] at h1 h2 ⊢
      rw [← mul_assoc, hi_neg_i, one_mul, mul_add, ← mul_assoc] at h1 h2
      exact Prod.ext h1 h2
    · have h1 := congrArg (fun q ↦ (-quatUnitI) * q) (congrArg Prod.fst hc)
      have h2 := congrArg (fun q ↦ (-quatUnitI) * q) (congrArg Prod.snd hc)
      dsimp only [leftVecSmul_apply_local, Prod.fst_add, Prod.snd_add] at h1 h2 ⊢
      rw [mul_add, ← mul_assoc, hneg_i_i, one_mul, ← mul_assoc] at h1 h2
      exact Prod.ext h1 h2

private noncomputable def quatScaleCollineation : Collineation QuatPlane QuatLine where
  pointEquiv :=
    { toFun := fun p ↦ (quatUnitI * p.1, quatUnitI * p.2)
      invFun := fun p ↦ (-quatUnitI * p.1, -quatUnitI * p.2)
      left_inv := fun p ↦ by
        have hneg_i_i : (-quatUnitI) * quatUnitI = 1 := by
          rw [neg_mul, quatUnitI_mul_self, neg_neg]
        refine Prod.ext ?_ ?_
        · dsimp only
          rw [← mul_assoc, hneg_i_i, one_mul]
        · dsimp only
          rw [← mul_assoc, hneg_i_i, one_mul]
      right_inv := fun p ↦ by
        have hi_neg_i : quatUnitI * (-quatUnitI) = 1 := by
          rw [mul_neg, quatUnitI_mul_self, neg_neg]
        refine Prod.ext ?_ ?_
        · dsimp only
          rw [← mul_assoc, hi_neg_i, one_mul]
        · dsimp only
          rw [← mul_assoc, hi_neg_i, one_mul] }
  lineEquiv :=
    { toFun := quatScaleLine
      invFun := fun l ↦
        { carrier := {p | (quatUnitI * p.1, quatUnitI * p.2) ∈ l.carrier}
          exists_param := by
            obtain ⟨p₀, v, hv, hcar⟩ := l.exists_param
            refine ⟨(-quatUnitI * p₀.1, -quatUnitI * p₀.2), v, hv, Set.ext fun p ↦ ?_⟩
            have hneg_i_i : (-quatUnitI) * quatUnitI = 1 := by
              rw [neg_mul, quatUnitI_mul_self, neg_neg]
            have hi_neg_i : quatUnitI * (-quatUnitI) = 1 := by
              rw [mul_neg, quatUnitI_mul_self, neg_neg]
            change (quatUnitI * p.1, quatUnitI * p.2) ∈ l.carrier ↔
              ∃ c, p = (-quatUnitI * p₀.1, -quatUnitI * p₀.2) + leftVecSmul c v
            rw [hcar]
            refine ⟨fun ⟨c, hc⟩ ↦ ⟨-quatUnitI * c, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨quatUnitI * c, ?_⟩⟩
            · have h1 := congrArg (fun q ↦ (-quatUnitI) * q) (congrArg Prod.fst hc)
              have h2 := congrArg (fun q ↦ (-quatUnitI) * q) (congrArg Prod.snd hc)
              dsimp only [leftVecSmul_apply_local, Prod.fst_add, Prod.snd_add] at h1 h2 ⊢
              rw [← mul_assoc, hneg_i_i, one_mul, mul_add, ← mul_assoc] at h1 h2
              exact Prod.ext h1 h2
            · have h1 := congrArg (fun q ↦ quatUnitI * q) (congrArg Prod.fst hc)
              have h2 := congrArg (fun q ↦ quatUnitI * q) (congrArg Prod.snd hc)
              dsimp only [leftVecSmul_apply_local, Prod.fst_add, Prod.snd_add] at h1 h2 ⊢
              rw [mul_add, ← mul_assoc, hi_neg_i, one_mul, ← mul_assoc] at h1 h2
              exact Prod.ext h1 h2 }
      left_inv := fun l ↦ by
        ext p
        change (-quatUnitI * (quatUnitI * p.1), -quatUnitI * (quatUnitI * p.2)) ∈ l.carrier ↔
          p ∈ l.carrier
        have hneg_i_i : (-quatUnitI) * quatUnitI = 1 := by
          rw [neg_mul, quatUnitI_mul_self, neg_neg]
        rw [← mul_assoc, hneg_i_i, one_mul, ← mul_assoc, hneg_i_i, one_mul]
      right_inv := fun l ↦ by
        have hi_neg_i : quatUnitI * (-quatUnitI) = 1 := by
          rw [mul_neg, quatUnitI_mul_self, neg_neg]
        ext p
        change (quatUnitI * (-quatUnitI * p.1), quatUnitI * (-quatUnitI * p.2)) ∈ l.carrier ↔
          p ∈ l.carrier
        rw [← mul_assoc, hi_neg_i, one_mul, ← mul_assoc, hi_neg_i, one_mul] }
  mem_iff' := by
    intro p l
    have hneg_i_i : (-quatUnitI) * quatUnitI = 1 := by
      rw [neg_mul, quatUnitI_mul_self, neg_neg]
    change (-quatUnitI * (quatUnitI * p.1), -quatUnitI * (quatUnitI * p.2)) ∈ l.carrier ↔
      p ∈ l.carrier
    rw [← mul_assoc, hneg_i_i, one_mul, ← mul_assoc, hneg_i_i, one_mul]

private lemma quatScale_isDilatation :
    IsDilatation (P := QuatPlane) (L := QuatLine) quatScaleCollineation := by
  intro l
  obtain ⟨p₀, v, hv, hcar⟩ := l.exists_param
  refine parallel_of_same_dir (p₁ := (quatUnitI * p₀.1, quatUnitI * p₀.2)) ?_ hcar
  ext p
  change (-quatUnitI * p.1, -quatUnitI * p.2) ∈ l.carrier ↔
    ∃ c, p = (quatUnitI * p₀.1, quatUnitI * p₀.2) + leftVecSmul c v
  have hneg_i_i : (-quatUnitI) * quatUnitI = 1 := by
    rw [neg_mul, quatUnitI_mul_self, neg_neg]
  have hi_neg_i : quatUnitI * (-quatUnitI) = 1 := by
    rw [mul_neg, quatUnitI_mul_self, neg_neg]
  rw [hcar]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨quatUnitI * c, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨-quatUnitI * c, ?_⟩⟩
  · have h1 := congrArg (fun q ↦ quatUnitI * q) (congrArg Prod.fst hc)
    have h2 := congrArg (fun q ↦ quatUnitI * q) (congrArg Prod.snd hc)
    dsimp only [leftVecSmul_apply_local, Prod.fst_add, Prod.snd_add] at h1 h2 ⊢
    rw [← mul_assoc, hi_neg_i, one_mul, mul_add, ← mul_assoc] at h1 h2
    exact Prod.ext h1 h2
  · have h1 := congrArg (fun q ↦ (-quatUnitI) * q) (congrArg Prod.fst hc)
    have h2 := congrArg (fun q ↦ (-quatUnitI) * q) (congrArg Prod.snd hc)
    dsimp only [leftVecSmul_apply_local, Prod.fst_add, Prod.snd_add] at h1 h2 ⊢
    rw [mul_add, ← mul_assoc, hneg_i_i, one_mul, ← mul_assoc] at h1 h2
    exact Prod.ext h1 h2

/-- Geometric non-vacuity witness on the non-commutative Desarguesian affine plane
`(Quaternion ℝ × Quaternion ℝ, LeftAffineLine (Quaternion ℝ))`: on the frame `quatHorizFrame`
along `y = 0`, there exist four distinct points `A, B, C, D`, a nontrivial translation `τ`, a
nontrivial dilatation `δ`, and a parallel line `l₂ = y = 1` projected along the vertical direction
for which Theorems 5, 6, and 7 hold simultaneously. -/
theorem quaternion_plane_preserving_witness :
    ∃ (F : LineFrame QuatPlane QuatLine) (A B C D : LineCoord F)
      (τ : translationSubgroup QuatPlane QuatLine) (δ : dilatationSubgroup QuatPlane QuatLine)
      (l₂ : QuatLine) (d : Direction QuatPlane QuatLine)
      (hd₁ : d ≠ directionOf QuatPlane F.line) (hd₂ : d ≠ directionOf QuatPlane l₂),
      A ≠ B ∧ A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D ∧ C ≠ D ∧
      τ ≠ 1 ∧ δ ≠ 1 ∧
      translationRingEquiv τ F (crossRatio A B C D) =
        crossRatio (translationRingEquiv τ F A) (translationRingEquiv τ F B)
          (translationRingEquiv τ F C) (translationRingEquiv τ F D) ∧
      parallelProjRingEquiv F l₂ d hd₁ hd₂ (crossRatio A B C D) =
        crossRatio (parallelProjRingEquiv F l₂ d hd₁ hd₂ A)
          (parallelProjRingEquiv F l₂ d hd₁ hd₂ B)
          (parallelProjRingEquiv F l₂ d hd₁ hd₂ C)
          (parallelProjRingEquiv F l₂ d hd₁ hd₂ D) ∧
      dilatationRingEquiv δ F (crossRatio A B C D) =
        crossRatio (dilatationRingEquiv δ F A) (dilatationRingEquiv δ F B)
          (dilatationRingEquiv δ F C) (dilatationRingEquiv δ F D) := by
  let F := quatHorizFrame
  let A : LineCoord F := ⟨(0, 0), ⟨0, by simp⟩⟩
  let B : LineCoord F := ⟨(1, 0), ⟨1, by simp⟩⟩
  let C : LineCoord F := ⟨(quatUnitI, 0), ⟨quatUnitI, by simp⟩⟩
  let D : LineCoord F := ⟨(⟨0, 0, 1, 0⟩, 0), ⟨⟨0, 0, 1, 0⟩, by simp⟩⟩
  let τ : translationSubgroup QuatPlane QuatLine :=
    ⟨quatShiftCollineation, quatShift_isTranslation⟩
  let δ : dilatationSubgroup QuatPlane QuatLine :=
    ⟨quatScaleCollineation, quatScale_isDilatation⟩
  let l₂ : QuatLine := quatHorizLine 1
  let d : Direction QuatPlane QuatLine := directionOf QuatPlane (quatVertLine 0)
  have hnot_par : ¬ Parallel QuatPlane (quatVertLine 0) F.line := by
    intro hpar
    have h00_v : (0, 0) ∈ quatVertLine 0 := ⟨0, by simp⟩
    have h00_f : (0, 0) ∈ F.line := ⟨0, by simp⟩
    have heq := hpar.eq_of_mem h00_v h00_f
    have h10 : (1, 0) ∈ quatVertLine 0 := heq ▸ ⟨1, by simp⟩
    obtain ⟨c, hc⟩ := h10
    have h1 : (1 : Quaternion ℝ) = 0 := by
      have hf := congrArg Prod.fst hc
      simp at hf
    exact one_ne_zero h1
  have hd₁ : d ≠ directionOf QuatPlane F.line := fun h ↦ hnot_par (directionOf_eq_iff.mp h)
  have hnot_par₂ : ¬ Parallel QuatPlane (quatVertLine 0) l₂ := by
    intro hpar
    have h01_v : (0, 1) ∈ quatVertLine 0 := ⟨1, by simp⟩
    have h01_l : (0, 1) ∈ l₂ := ⟨0, by simp⟩
    have heq := hpar.eq_of_mem h01_v h01_l
    have h11 : (1, 1) ∈ quatVertLine 0 := heq ▸ ⟨1, by simp⟩
    obtain ⟨c, hc⟩ := h11
    have h1 : (1 : Quaternion ℝ) = 0 := by
      have hf := congrArg Prod.fst hc
      simp at hf
    exact one_ne_zero h1
  have hd₂ : d ≠ directionOf QuatPlane l₂ := fun h ↦ hnot_par₂ (directionOf_eq_iff.mp h)
  have hAB : A ≠ B := fun h ↦ zero_ne_one (congrArg (fun x ↦ x.point.1) h)
  have hAC : A ≠ C := fun h ↦ quatUnitI_ne_zero (congrArg (fun x ↦ x.point.1) h).symm
  have hAD : A ≠ D := fun h ↦ by
    have h1 : (0 : Quaternion ℝ).imJ = (⟨0, 0, 1, 0⟩ : Quaternion ℝ).imJ :=
      congrArg (fun x ↦ x.point.1.imJ) h
    simp at h1
  have hBC : B ≠ C := fun h ↦ by
    have h1 : (1 : Quaternion ℝ).re = quatUnitI.re :=
      congrArg (fun x ↦ x.point.1.re) h
    simp [quatUnitI] at h1
  have hBD : B ≠ D := fun h ↦ by
    have h1 : (1 : Quaternion ℝ).re = (⟨0, 0, 1, 0⟩ : Quaternion ℝ).re :=
      congrArg (fun x ↦ x.point.1.re) h
    simp at h1
  have hCD : C ≠ D := fun h ↦ by
    have h1 : quatUnitI.imI = (⟨0, 0, 1, 0⟩ : Quaternion ℝ).imI :=
      congrArg (fun x ↦ x.point.1.imI) h
    simp [quatUnitI] at h1
  have hτ_ne : τ ≠ 1 := fun h ↦ by
    have hp := congrArg (fun g : translationSubgroup QuatPlane QuatLine ↦
      (g.1.pointEquiv (0, 0)).1) h
    change (quatShiftCollineation.pointEquiv (0, 0)).1 = (0, 0).1 at hp
    simp [quatShiftCollineation] at hp
  have hδ_ne : δ ≠ 1 := fun h ↦ by
    have hp := congrArg (fun g : dilatationSubgroup QuatPlane QuatLine ↦
      (g.1.pointEquiv (1, 0)).1.imI) h
    change (quatScaleCollineation.pointEquiv (1, 0)).1.imI = ((1, 0) : QuatPlane).1.imI at hp
    simp [quatScaleCollineation, quatUnitI] at hp
  exact ⟨F, A, B, C, D, τ, δ, l₂, d, hd₁, hd₂,
    hAB, hAC, hAD, hBC, hBD, hCD, hτ_ne, hδ_ne,
    translation_preserves_crossRatio τ F A B C D,
    parallelProj_preserves_crossRatio F l₂ d hd₁ hd₂ A B C D,
    dilatation_preserves_crossRatio δ F A B C D⟩

end QuaternionGeometricWitness

end Papers.arxiv_2211_16055

end
