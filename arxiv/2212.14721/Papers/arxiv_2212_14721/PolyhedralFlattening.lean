module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph O'Rourke, "Every Combinatorial
   Polyhedron Can Unfold with Overlap", arXiv:2212.14721 (v1), https://arxiv.org/abs/2212.14721.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_14721.PolyhedralScaling

/-!
# Base Lifting, Horizontal/Vertical Scaling, and Small-Curvature Flattening

Formalizes Steps (1)–(7) of Algorithm 1 and Section 3.1 (Non-Triangulated Polyhedra) from
Joseph O'Rourke, *Every Combinatorial Polyhedron Can Unfold with Overlap* (`arXiv:2212.14721v1`),
under standard Lean axioms:

1. **Dual Realizations and Primal-Origin Recentering** (`PolyhedralRealization.dualRealization`,
   `PolyhedralRealization.recenter`): swaps primal vertices and outward face normals via
   `M.dualFaceEquiv`, and translates primal vertices by `-o` (`∀ y, ⟪o, R.f y⟫ < 1`) while
   projectively rescaling face normals to `(1 - ⟪o, R.f y⟫)⁻¹ • R.f y`.
2. **Base-Face Lifting** (`exists_realization_nonBase_f_z_pos`): starts from any Steinitz
   realization `R₀`, recenters near the base centroid `cB` shifted slightly inward along `-R₀.f B`,
   aligns `-R₁.f B` with `+e₃`, and shifts the dual origin to `(1 / 2) • R₂.f B` so every non-base
   face normal satisfies `0 < (R₃.f y).ofLp 2`.
3. **Non-Base 2D Projected Fan Angle Sum** (`sum_proj2D_cornerAngle_eq_two_pi`): proves that when
   every face incident to `x` has strictly positive third normal coordinate, the horizontally
   projected corner edges around `x` form a non-degenerate separated cyclic 2D fan summing to
   $2\pi$.
4. **Horizontal Scaling (Step 6 & Section 3.1)** (`PolyhedralRealization.scaleHorizontal`,
   `det2D_proj2D_zCorner_ne_zero`, `exists_realization_nonBase_f_z_pos_and_zCorner_scaled`): lifts
   an arbitrary invertible 2D linear change of basis to `EuclideanSpace ℝ (Fin 3)` preserving the
   $z$-coordinate of both primal vertices and dual face normals, sending the $\texttt{Z}$-corner
   edges at `d₀` to `(1, 0)` and `(2, 1/4)`.
5. **Vertical Scaling and Small-Curvature Convergence (Step 7)** (`PolyhedralRealization.scaleZ`,
   `exists_overlapping_realization_of_zDart_disjoint_from_base`): compresses the $z$-coordinate by
   `δ > 0` and takes `δ → 0⁺` via continuity of `InnerProductGeometry.angle` so that `cornerAngle
   (zCornerDart M d₀) ≤ π / 3`, `‖v(a₁) - v(a₂)‖ ≤ ‖v(a₃) - v(a₂)‖`, and vertex curvatures at
   `a₁` and `a₂` lie in `(0, π / 9)`.

## Main declarations

* `Papers.arxiv_2212_14721.PolyhedralRealization.dualRealization`,
  `Papers.arxiv_2212_14721.PolyhedralRealization.recenter`
* `Papers.arxiv_2212_14721.exists_realization_nonBase_f_z_pos`
* `Papers.arxiv_2212_14721.sum_proj2D_cornerAngle_eq_two_pi`
* `Papers.arxiv_2212_14721.PolyhedralRealization.scaleHorizontal`,
  `Papers.arxiv_2212_14721.det2D_proj2D_zCorner_ne_zero`,
  `Papers.arxiv_2212_14721.exists_realization_nonBase_f_z_pos_and_zCorner_scaled`
* `Papers.arxiv_2212_14721.PolyhedralRealization.scaleZ`,
  `Papers.arxiv_2212_14721.exists_overlapping_realization_of_zDart_disjoint_from_base`

## Source correspondence

Corresponds to `AlwaysOverlap.tex`, Section 2 Algorithm 1
Steps (1)–(7) (lines 167–272) and Section 3 / Section 3.1 (lines 298–399).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_14721

open scoped RealInnerProductSpace
open SimpleGraph Equiv Equiv.Perm

section PolyhedralFlattening

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Dual Realizations and Primal-Origin Recentering -/

namespace PolyhedralRealization

variable {D : Type} [Fintype D] {M : PolyhedralMap D} (R : PolyhedralRealization M)

/-- **Dual Polyhedral Realization**: swaps primal vertex coordinates and outward face normals via
`M.dualFaceEquiv` to turn a `PolyhedralRealization M` into a `PolyhedralRealization M.dual`. -/
def dualRealization : PolyhedralRealization M.dual where
  v := R.f
  f x := R.v (M.dualFaceEquiv x)
  incident_inner y x hyx := by
    rw [real_inner_comm]
    exact R.incident_inner (M.dualFaceEquiv x) y ((M.dual_incident_iff y x).mp hyx)
  not_incident_inner y x hyx := by
    rw [real_inner_comm]
    exact R.not_incident_inner (M.dualFaceEquiv x) y
      (fun hI ↦ hyx ((M.dual_incident_iff y x).mpr hI))
  polytope_eq := by
    change convexHull ℝ (Set.range (R.f : M.Face → E3)) = _
    rw [R.dual_polytope_eq]
    ext q
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun hq x ↦ by rw [real_inner_comm]; exact hq (M.dualFaceEquiv x),
      fun hq x ↦ by
        have h := hq (M.dualFaceEquiv.symm x)
        rwa [Equiv.apply_symm_apply, real_inner_comm] at h⟩
  dual_polytope_eq := by
    have hrange : Set.range (fun x : M.dual.Face ↦ R.v (M.dualFaceEquiv x)) = Set.range R.v :=
      M.dualFaceEquiv.surjective.range_comp R.v
    rw [hrange, R.polytope_eq]
    ext p
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun hp y ↦ by rw [real_inner_comm]; exact hp y,
      fun hp y ↦ by rw [real_inner_comm]; exact hp y⟩

@[simp]
theorem dualRealization_v (y : M.dual.Vert) : R.dualRealization.v y = R.f y := rfl

@[simp]
theorem dualRealization_f (x : M.dual.Face) :
    R.dualRealization.f x = R.v (M.dualFaceEquiv x) := rfl

/-- **Primal-Origin Recentering (`recenter`)**: given `o : E3` strictly inside `R.polytope`
(`∀ y : M.Face, ⟪o, R.f y⟫ < 1`), translates primal vertices to `R.v x - o` and projectively
rescales outward face normals to `(1 - ⟪o, R.f y⟫)⁻¹ • R.f y`, derived by conjugating
`translateDual` with `dualRealization`. -/
noncomputable def recenter (o : E3) (ho : ∀ y : M.Face, ⟪o, R.f y⟫ < 1) :
    PolyhedralRealization M :=
  let ho' : ∀ y : M.dual.Vert, ⟪R.dualRealization.v y, o⟫ < 1 := fun y ↦ by
    rw [dualRealization_v, real_inner_comm]; exact ho y
  let R3 : PolyhedralRealization M.dual.dual :=
    ((R.dualRealization).translateDual o ho').dualRealization
  { v := fun x ↦ R.v x - o
    f := fun y ↦ (1 - ⟪o, R.f y⟫)⁻¹ • R.f y
    incident_inner := fun x y hxy ↦ by
      have hpos : 1 - ⟪o, R.f y⟫ ≠ 0 := (sub_pos.mpr (ho y)).ne'
      rw [real_inner_smul_right, inner_sub_left, R.incident_inner x y hxy, inv_mul_cancel₀ hpos]
    not_incident_inner := fun x y hxy ↦ by
      have hpos : 0 < 1 - ⟪o, R.f y⟫ := sub_pos.mpr (ho y)
      rw [real_inner_smul_right, inner_sub_left, inv_mul_lt_iff₀ hpos, mul_one]
      linarith [R.not_incident_inner x y hxy]
    polytope_eq := by
      have hR3_v : Set.range R3.v = Set.range (fun x : M.Vert ↦ R.v x - o) := by
        have hv : R3.v = fun z : M.dual.dual.Vert ↦ R.v (M.dualFaceEquiv z) - o := by
          funext z; rfl
        rw [hv]
        exact M.dualFaceEquiv.surjective.range_comp (fun x ↦ R.v x - o)
      have hR3_f : ∀ w : M.dual.dual.Face,
          R3.f w =
            (1 - ⟪o, R.f (M.dual.dualFaceEquiv w)⟫)⁻¹ • R.f (M.dual.dualFaceEquiv w) := by
        intro w
        change (1 - ⟪R.f (M.dual.dualFaceEquiv w), o⟫)⁻¹ • R.f (M.dual.dualFaceEquiv w) = _
        rw [real_inner_comm]
      rw [← hR3_v, R3.polytope_eq]
      ext p
      simp only [Set.mem_ofPred_eq, hR3_f]
      set eF := M.dual.dualFaceEquiv
      exact ⟨fun hp y ↦ by
          have h := hp (eF.symm y)
          rwa [eF.apply_symm_apply y] at h,
        fun hp w ↦ hp (eF w)⟩
    dual_polytope_eq := by
      have hR3_f : Set.range R3.f =
          Set.range (fun y : M.Face ↦ (1 - ⟪o, R.f y⟫)⁻¹ • R.f y) := by
        have hf : R3.f = fun w : M.dual.dual.Face ↦
            (1 - ⟪o, R.f (M.dual.dualFaceEquiv w)⟫)⁻¹ • R.f (M.dual.dualFaceEquiv w) := by
          funext w
          change (1 - ⟪R.f (M.dual.dualFaceEquiv w), o⟫)⁻¹ • R.f (M.dual.dualFaceEquiv w) = _
          rw [real_inner_comm]
        rw [hf]
        exact M.dual.dualFaceEquiv.surjective.range_comp
          (fun y : M.Face ↦ (1 - ⟪o, R.f y⟫)⁻¹ • R.f y)
      have hR3_v : ∀ z : M.dual.dual.Vert, R3.v z = R.v (M.dualFaceEquiv z) - o := fun _ ↦ rfl
      rw [← hR3_f, R3.dual_polytope_eq]
      ext q
      simp only [Set.mem_ofPred_eq, hR3_v]
      exact ⟨fun hq x ↦ by
          have h := hq (M.dualFaceEquiv.symm x)
          rwa [M.dualFaceEquiv.apply_symm_apply] at h,
        fun hq z ↦ hq (M.dualFaceEquiv z)⟩ }

@[simp]
theorem recenter_v (o : E3) (ho : ∀ y : M.Face, ⟪o, R.f y⟫ < 1) (x : M.Vert) :
    (R.recenter o ho).v x = R.v x - o := rfl

@[simp]
theorem recenter_f (o : E3) (ho : ∀ y : M.Face, ⟪o, R.f y⟫ < 1) (y : M.Face) :
    (R.recenter o ho).f y = (1 - ⟪o, R.f y⟫)⁻¹ • R.f y := rfl

end PolyhedralRealization

/-! ### 2. Base-Face Lifting (`exists_realization_nonBase_f_z_pos`) -/

private theorem norm_householderToE3 (u p : E3) : ‖householderToE3 u p‖ = ‖p‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (householderToE3 u p)), ← Real.sqrt_sq (norm_nonneg p),
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_householderToE3]

private theorem abs_ofLp_two_le_norm (p : E3) : |p.ofLp 2| ≤ ‖p‖ := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg p), norm_sq_eq_norm_sq_proj2D_add]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

/-- **Base-Face Lifting Lemma**: for every polyhedral map `M` and every choice of base face
`B : M.Face`, there exists a metric realization `R : PolyhedralRealization M` whose non-base face
normals all have strictly positive third coordinate (`0 < (R.f y).ofLp 2` for all `y ≠ B`). -/
theorem exists_realization_nonBase_f_z_pos {D : Type} [Fintype D] (M : PolyhedralMap D)
    (B : M.Face) :
    ∃ R : PolyhedralRealization M, ∀ y : M.Face, y ≠ B → 0 < (R.f y).ofLp 2 := by
  classical
  let : Fintype M.Vert := @Fintype.ofFinite _ (Quotient.finite _)
  let : Fintype M.Face := @Fintype.ofFinite _ (Quotient.finite _)
  let R₀ : PolyhedralRealization M := PolyhedralRealization.default M
  let FB : Finset M.Vert := Finset.univ.filter fun x : M.Vert ↦ M.Incident x B
  have hFB_three : 3 ≤ FB.card := by
    let Bdarts : Finset D := Finset.univ.filter fun d : D ↦ M.faceOf d = B
    have hB_card : Bdarts.card = M.faceSize B := by
      rw [M.faceSize_def, ← Set.ncard_coe_finset]; congr 1; ext d; simp [Bdarts]
    have hinj : Set.InjOn M.vertOf (Bdarts : Set D) := fun d₁ hd₁ d₂ hd₂ hEq ↦ by
      simp only [Bdarts, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hd₁ hd₂
      exact M.same_vert_same_face_eq hEq (hd₁.trans hd₂.symm)
    have hsub : Bdarts.image M.vertOf ⊆ FB := fun x hx ↦ by
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ⟨d, rfl, (Finset.mem_filter.mp hd).2⟩⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, hB_card] at hle
    exact (M.three_le_faceSize B).trans hle
  have hFB_pos : (0 : ℝ) < (FB.card : ℝ) := by positivity
  let cB : E3 := (FB.card : ℝ)⁻¹ • ∑ x ∈ FB, R₀.v x
  have hcB_B : ⟪cB, R₀.f B⟫ = 1 := by
    dsimp only [cB]
    rw [real_inner_smul_left, sum_inner,
      Finset.sum_congr rfl fun x hx ↦ R₀.incident_inner x B (Finset.mem_filter.mp hx).2]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hFB_pos.ne'
  have hcB_lt : ∀ y : M.Face, y ≠ B → ⟪cB, R₀.f y⟫ < 1 := fun y hy ↦ by
    obtain ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, h12, h13, h23⟩ :=
      Finset.two_lt_card.mp (by omega : 2 < FB.card)
    have hex_not : ∃ x₀ ∈ FB, ¬ M.Incident x₀ y := by
      by_contra hno
      push Not at hno
      rcases M.common_verts_subsingleton_or_pair hy.symm
        (Finset.mem_filter.mp hx₁).2 (hno x₁ hx₁)
        (Finset.mem_filter.mp hx₂).2 (hno x₂ hx₂)
        (Finset.mem_filter.mp hx₃).2 (hno x₃ hx₃) with h | h | h
      · exact h12 h
      · exact h13 h
      · exact h23 h
    obtain ⟨x₀, hx₀_mem, hx₀_not⟩ := hex_not
    have hsum_lt : ∑ x ∈ FB, ⟪R₀.v x, R₀.f y⟫ < ∑ _x ∈ FB, (1 : ℝ) :=
      Finset.sum_lt_sum (fun x _ ↦ R₀.inner_v_f_le_one x y)
        ⟨x₀, hx₀_mem, R₀.not_incident_inner x₀ y hx₀_not⟩
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum_lt
    dsimp only [cB]
    rw [real_inner_smul_left, sum_inner, inv_mul_lt_iff₀ hFB_pos, mul_one]
    exact hsum_lt
  let Fy : Finset M.Face := Finset.univ.filter fun y : M.Face ↦ y ≠ B
  let term : M.Face → ℝ := fun y ↦ (1 + 4 * ‖R₀.f B‖ * ‖R₀.f y‖) / (1 - ⟪cB, R₀.f y⟫)
  have hterm_nonneg : ∀ y ∈ Fy, 0 ≤ term y := fun y hy ↦ by
    have h1 : 0 < 1 - ⟪cB, R₀.f y⟫ := sub_pos.mpr (hcB_lt y (Finset.mem_filter.mp hy).2)
    have h2 : 0 ≤ 1 + 4 * ‖R₀.f B‖ * ‖R₀.f y‖ := by positivity
    exact div_nonneg h2 h1.le
  let den : ℝ := ∑ y ∈ Fy, term y + 1
  have hden_pos : 0 < den := by
    have hsum : 0 ≤ ∑ y ∈ Fy, term y := Finset.sum_nonneg hterm_nonneg
    dsimp only [den]; linarith
  let ε : ℝ := den⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr hden_pos
  have hterm_lt_den : ∀ y : M.Face, y ≠ B → term y < den := fun y hy ↦ by
    have hy_mem : y ∈ Fy := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
    have hle := Finset.single_le_sum hterm_nonneg hy_mem
    dsimp only [den]; linarith
  have hbound_y : ∀ y : M.Face, y ≠ B →
      ε * (1 + 4 * ‖R₀.f B‖ * ‖R₀.f y‖) < 1 - ⟪cB, R₀.f y⟫ := fun y hy ↦ by
    have hcy : 0 < 1 - ⟪cB, R₀.f y⟫ := sub_pos.mpr (hcB_lt y hy)
    have hlt := hterm_lt_den y hy
    dsimp only [term] at hlt
    rw [div_lt_iff₀ hcy] at hlt
    calc ε * (1 + 4 * ‖R₀.f B‖ * ‖R₀.f y‖)
        < ε * (den * (1 - ⟪cB, R₀.f y⟫)) := mul_lt_mul_of_pos_left hlt hε_pos
      _ = (ε * den) * (1 - ⟪cB, R₀.f y⟫) := by ring
      _ = 1 - ⟪cB, R₀.f y⟫ := by dsimp only [ε]; rw [inv_mul_cancel₀ hden_pos.ne', one_mul]
  let o : E3 := cB - ε • R₀.f B
  have ho_B : 1 - ⟪o, R₀.f B⟫ = ε * ‖R₀.f B‖ ^ 2 := by
    have heq : ⟪o, R₀.f B⟫ = ⟪cB, R₀.f B⟫ - ε * ⟪R₀.f B, R₀.f B⟫ := by
      rw [inner_sub_left cB (ε • R₀.f B) (R₀.f B), real_inner_smul_left (R₀.f B) (R₀.f B) ε]
    rw [heq, hcB_B, real_inner_self_eq_norm_sq]
    ring
  have ho_y_gt : ∀ y : M.Face, y ≠ B → 2 * ε * ‖R₀.f B‖ * ‖R₀.f y‖ < 1 - ⟪o, R₀.f y⟫ :=
    fun y hy ↦ by
      have hcs : -⟪R₀.f B, R₀.f y⟫ ≤ ‖R₀.f B‖ * ‖R₀.f y‖ := by
        linarith [neg_le_abs ⟪R₀.f B, R₀.f y⟫, abs_real_inner_le_norm (R₀.f B) (R₀.f y)]
      have heq : ⟪o, R₀.f y⟫ = ⟪cB, R₀.f y⟫ - ε * ⟪R₀.f B, R₀.f y⟫ := by
        rw [inner_sub_left cB (ε • R₀.f B) (R₀.f y), real_inner_smul_left (R₀.f B) (R₀.f y) ε]
      have hb := hbound_y y hy
      have hmul : -(ε * ⟪R₀.f B, R₀.f y⟫) ≤ ε * (‖R₀.f B‖ * ‖R₀.f y‖) := by
        have hm := mul_le_mul_of_nonneg_left hcs hε_pos.le
        linarith
      have hprod_nn : 0 ≤ ε * (‖R₀.f B‖ * ‖R₀.f y‖) := by positivity
      linarith
  have ho : ∀ y : M.Face, ⟪o, R₀.f y⟫ < 1 := fun y ↦ by
    by_cases hy : y = B
    · rw [hy]
      have hfB : 0 < ‖R₀.f B‖ := norm_pos_iff.mpr (R₀.f_ne_zero B)
      have hpos : 0 < 1 - ⟪o, R₀.f B⟫ := by rw [ho_B]; positivity
      linarith
    · have h2 : 0 ≤ 2 * ε * ‖R₀.f B‖ * ‖R₀.f y‖ := by positivity
      linarith [ho_y_gt y hy]
  let R₁ : PolyhedralRealization M := R₀.recenter o ho
  have hR₁_B_norm : ‖R₁.f B‖ = (ε * ‖R₀.f B‖)⁻¹ := by
    have hfB : 0 < ‖R₀.f B‖ := norm_pos_iff.mpr (R₀.f_ne_zero B)
    have hpos : 0 < 1 - ⟪o, R₀.f B⟫ := by rw [ho_B]; positivity
    dsimp only [R₁]
    rw [PolyhedralRealization.recenter_f, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      ho_B]
    have hBne : ‖R₀.f B‖ ≠ 0 := hfB.ne'
    have hεne : ε ≠ 0 := hε_pos.ne'
    field_simp [hBne, hεne]
  have hR₁_y_lt : ∀ y : M.Face, y ≠ B → ‖R₁.f y‖ < (1 / 2) * ‖R₁.f B‖ := fun y hy ↦ by
    have hfy : 0 < ‖R₀.f y‖ := norm_pos_iff.mpr (R₀.f_ne_zero y)
    have hfB : 0 < ‖R₀.f B‖ := norm_pos_iff.mpr (R₀.f_ne_zero B)
    have hden_y : 0 < 1 - ⟪o, R₀.f y⟫ := sub_pos.mpr (ho y)
    have hgt := ho_y_gt y hy
    dsimp only [R₁]
    rw [PolyhedralRealization.recenter_f, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hden_y.le), hR₁_B_norm]
    have h1 : (1 - ⟪o, R₀.f y⟫)⁻¹ * ‖R₀.f y‖ < (2 * ε * ‖R₀.f B‖ * ‖R₀.f y‖)⁻¹ * ‖R₀.f y‖ := by
      refine mul_lt_mul_of_pos_right (inv_strictAnti₀ (by positivity) hgt) hfy
    have h2 : (2 * ε * ‖R₀.f B‖ * ‖R₀.f y‖)⁻¹ * ‖R₀.f y‖ = 1 / 2 * (ε * ‖R₀.f B‖)⁻¹ := by
      have hyn : ‖R₀.f y‖ ≠ 0 := hfy.ne'
      have hBn : ‖R₀.f B‖ ≠ 0 := hfB.ne'
      have hεn : ε ≠ 0 := hε_pos.ne'
      field_simp [hyn, hBn, hεn]
    linarith
  let R₂ : PolyhedralRealization M := R₁.alignToE3 (-R₁.f B)
  have hR₂_f : ∀ y : M.Face, R₂.f y = householderToE3 (-R₁.f B) (R₁.f y) := fun _ ↦ rfl
  have hR₂_B : R₂.f B = -(‖R₁.f B‖ • mkE3 0 0 1) := by
    calc R₂.f B = householderToE3 (-R₁.f B) (-(-R₁.f B)) := by
          rw [hR₂_f B, neg_neg]
      _ = -(‖R₁.f B‖ • mkE3 0 0 1) := by
          rw [map_neg, householderToE3_self, norm_neg]
  have hR₂_norm : ∀ y : M.Face, ‖R₂.f y‖ = ‖R₁.f y‖ := fun y ↦ by
    rw [hR₂_f y, norm_householderToE3]
  have hq₀ : ∀ x : M.Vert, ⟪R₂.v x, (1 / 2 : ℝ) • R₂.f B⟫ < 1 := fun x ↦ by
    rw [real_inner_smul_right]
    linarith [R₂.inner_v_f_le_one x B]
  let R₃ : PolyhedralRealization M := R₂.translateDual ((1 / 2 : ℝ) • R₂.f B) hq₀
  refine ⟨R₃, fun y hy ↦ ?_⟩
  have hR₃_y : R₃.f y = R₂.f y + ((1 / 2 : ℝ) * ‖R₁.f B‖) • mkE3 0 0 1 := by
    dsimp only [R₃]
    rw [PolyhedralRealization.translateDual_f, hR₂_B, smul_neg, sub_neg_eq_add, smul_smul]
  have htwo : (R₃.f y).ofLp 2 = (R₂.f y).ofLp 2 + (1 / 2 : ℝ) * ‖R₁.f B‖ := by
    rw [hR₃_y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkE3_two, mul_one]
  have hlt : ‖R₂.f y‖ < (1 / 2 : ℝ) * ‖R₁.f B‖ := by
    rw [hR₂_norm y]; exact hR₁_y_lt y hy
  have habs := abs_ofLp_two_le_norm (R₂.f y)
  linarith [neg_le_abs ((R₂.f y).ofLp 2)]

/-! ### 3. Non-Base 2D Projected Fan Angle Sum (`sum_proj2D_cornerAngle_eq_two_pi`) -/

private theorem rot_pow_degree_eq {D : Type} [Fintype D] (M : PolyhedralMap D) (d : D) :
    (M.rot ^ M.degree (M.vertOf d)) d = d := by
  have hlen : (permCycleList M.rot d).length = M.degree (M.vertOf d) := by
    rw [permCycleList_length, M.degree_def]
    congr 1; ext e; simp only [Set.mem_ofPred_eq, M.vertOf_eq_iff]
    exact ⟨Perm.SameCycle.symm, Perm.SameCycle.symm⟩
  rw [← hlen, permCycleList_pow_length]

/-- **Non-Base 2D Projected Fan Angle Sum**: for any polyhedral realization `R`, vertex
`x : M.Vert`, and starting dart `d₀` with `M.vertOf d₀ = x`, if every face `y` incident to `x`
satisfies `0 < (R.f y).ofLp 2`, then the 2D horizontal projections of the corner edge rays around
`x` sum in angle to `2 * Real.pi`. -/
theorem sum_proj2D_cornerAngle_eq_two_pi {D : Type} [Fintype D] {M : PolyhedralMap D}
    (R : PolyhedralRealization M) {x : M.Vert} {d₀ : D} (hd₀ : M.vertOf d₀ = x)
    (hfz : ∀ y : M.Face, M.Incident x y → 0 < (R.f y).ofLp 2) :
    ∑ k ∈ Finset.range (M.degree x),
      InnerProductGeometry.angle
        (proj2D (R.prevCornerVec ((M.rot ^ k) d₀)))
        (proj2D (R.nextCornerVec ((M.rot ^ k) d₀))) = 2 * Real.pi := by
  set m := M.degree x
  have hm3 : 3 ≤ m := M.three_le_degree x
  have hpow_m : (M.rot ^ m) d₀ = d₀ := by
    dsimp only [m]; rw [← hd₀, rot_pow_degree_eq M d₀]
  let d : ℕ → D := fun k ↦ (M.rot ^ k) d₀
  have hd_per : ∀ k, d (k + m) = d k := fun k ↦ by
    dsimp only [d]; rw [pow_add, Perm.mul_apply, hpow_m]
  have hd_vert : ∀ k, M.vertOf (d k) = x := fun k ↦ by
    rw [← hd₀]; exact M.vertOf_eq_iff.mpr (Perm.SameCycle.symm ⟨k, by simp [d]⟩)
  let y : ℕ → M.Face := fun k ↦ M.faceOf (d k)
  have hy_z_pos : ∀ k, 0 < (R.f (y k)).ofLp 2 := fun k ↦
    hfz (y k) ⟨d k, hd_vert k, rfl⟩
  let w : ℕ → E3 := fun k ↦ R.prevCornerVec (d k)
  have hw_next : ∀ k, R.nextCornerVec (d k) = w (k + 1) := fun k ↦ by
    dsimp only [w, d]; rw [pow_succ', Perm.mul_apply, R.prevCornerVec_rot]
  have hw_per : ∀ k, w (k + m) = w k := fun k ↦ by dsimp only [w]; rw [hd_per]
  let u : ℕ → E2 := fun k ↦ proj2D (w k)
  have hu_per : u m = u 0 := by
    dsimp only [u]; rw [← zero_add m, hw_per]
  let fLift : ℕ → E3 := fun k ↦ ((R.f (y k)).ofLp 2)⁻¹ • R.f (y k)
  have hfLift_two : ∀ k, (fLift k).ofLp 2 = 1 := fun k ↦ by
    dsimp only [fLift]; rw [PiLp.smul_apply, smul_eq_mul, inv_mul_cancel₀ (hy_z_pos k).ne']
  let qProj : ℕ → E2 := fun k ↦ proj2D (fLift k)
  have hwf : ∀ j k, ⟪w j, fLift k⟫ =
      ((R.f (y k)).ofLp 2)⁻¹ * (⟪R.v (prevCornerVert M (d j)), R.f (y k)⟫ - 1) := fun j k ↦ by
    dsimp only [w, fLift]
    rw [real_inner_smul_right, R.prevCornerVec_def, inner_sub_left, hd_vert j,
      R.incident_inner x (y k) ⟨d k, hd_vert k, rfl⟩]
  have hwf_self : ∀ k, ⟪w k, fLift k⟫ = 0 := fun k ↦ by
    rw [hwf, R.incident_inner _ _ (incident_prevCornerVert_faceOf M (d k)), sub_self, mul_zero]
  have hwf_succ : ∀ k, ⟪w (k + 1), fLift k⟫ = 0 := fun k ↦ by
    have hprev : prevCornerVert M (d (k + 1)) = nextCornerVert M (d k) := by
      dsimp only [d]; rw [pow_succ', Perm.mul_apply, prevCornerVert_rot]
    rw [hwf, hprev, R.incident_inner _ _ (incident_nextCornerVert_faceOf M (d k)), sub_self,
      mul_zero]
  have hwf_le : ∀ j k, ⟪w j, fLift k⟫ ≤ 0 := fun j k ↦ by
    rw [hwf]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (hy_z_pos k).le)
      (sub_nonpos.mpr (R.inner_v_f_le_one _ _))
  have hwf_neg : ∀ j k, ¬ M.Incident (prevCornerVert M (d j)) (y k) → ⟪w j, fLift k⟫ < 0 :=
    fun j k hnot ↦ by
      rw [hwf]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr (hy_z_pos k))
        (sub_neg.mpr (R.not_incident_inner _ _ hnot))
  have hu_qProj_sub : ∀ j k₁ k₂, ⟪u j, qProj k₁ - qProj k₂⟫ = ⟪w j, fLift k₁⟫ - ⟪w j, fLift k₂⟫ :=
    fun j k₁ k₂ ↦ by
      rw [inner_sub_right]
      have h1 := inner_eq_inner_proj2D_add (w j) (fLift k₁)
      have h2 := inner_eq_inner_proj2D_add (w j) (fLift k₂)
      rw [hfLift_two k₁, mul_one] at h1
      rw [hfLift_two k₂, mul_one] at h2
      change ⟪w j, fLift k₁⟫ = ⟪u j, qProj k₁⟫ + (w j).ofLp 2 at h1
      change ⟪w j, fLift k₂⟫ = ⟪u j, qProj k₂⟫ + (w j).ofLp 2 at h2
      linarith
  have hu_ne : ∀ j, u j ≠ 0 := fun j h0 ↦ by
    have h1 := inner_eq_inner_proj2D_add (w j) (fLift j)
    rw [hfLift_two j, mul_one] at h1
    change ⟪w j, fLift j⟫ = ⟪u j, qProj j⟫ + (w j).ofLp 2 at h1
    rw [hwf_self j, h0, inner_zero_left, zero_add] at h1
    have hw0 : w j = 0 := by
      have h0' : proj2D (w j) = 0 := h0
      rw [eq_mkE3 (w j), ← proj2D_ofLp_zero (w j), ← proj2D_ofLp_one (w j), h0', ← h1]
      simp
    exact R.prevCornerVec_ne_zero (d j) hw0
  have hdet_ne : ∀ k, det2D (u k) (u (k + 1)) ≠ 0 := fun k h0 ↦ by
    let g := qProj (k + 1) - qProj k
    let v_perp : E2 := mkE2 (-(u (k + 1)).ofLp 1) ((u (k + 1)).ofLp 0)
    have hid := det2D_mul_inner_add_det2D_mul_inner (u k) (u (k + 1)) v_perp g
    have hg_mid : ⟪u (k + 1), g⟫ = 0 := by
      dsimp only [g]; rw [hu_qProj_sub, hwf_self (k + 1), hwf_succ k, sub_self]
    have hg_left : ⟪u k, g⟫ < 0 := by
      dsimp only [g]
      rw [hu_qProj_sub, hwf_self k, sub_zero]
      refine hwf_neg k (k + 1) ?_
      have hrot : y (k + 1) = M.faceOf (M.rot (d k)) := by
        dsimp only [y, d]; rw [pow_succ', Perm.mul_apply]
      rw [hrot]; exact PolyhedralRealization.not_incident_prevCornerVert_faceOf_rot (d k)
    have hself : det2D (u (k + 1)) v_perp = ‖u (k + 1)‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, det2D_def]
      dsimp only [v_perp]
      rw [mkE2_zero, mkE2_one]
      ring
    rw [h0, zero_mul, zero_add, hg_mid, mul_zero, hself] at hid
    have hnorm_ne : ‖u (k + 1)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hu_ne (k + 1)))
    exact (mul_eq_zero.mp hid).elim hnorm_ne hg_left.ne
  have hdet_step : ∀ k, 0 < det2D (u k) (u (k + 1)) * det2D (u (k + 1)) (u (k + 2)) :=
    fun k ↦ by
      let g := qProj (k + 1) - qProj k
      have hg_mid : ⟪u (k + 1), g⟫ = 0 := by
        dsimp only [g]; rw [hu_qProj_sub, hwf_self (k + 1), hwf_succ k, sub_self]
      have hg_left_neg : 0 < -⟪u k, g⟫ := by
        dsimp only [g]
        rw [hu_qProj_sub, hwf_self k, sub_zero, neg_pos]
        refine hwf_neg k (k + 1) ?_
        have hrot : y (k + 1) = M.faceOf (M.rot (d k)) := by
          dsimp only [y, d]; rw [pow_succ', Perm.mul_apply]
        rw [hrot]; exact PolyhedralRealization.not_incident_prevCornerVert_faceOf_rot (d k)
      have hg_right_pos : 0 < ⟪u (k + 2), g⟫ := by
        dsimp only [g]
        rw [hu_qProj_sub, hwf_succ (k + 1), zero_sub, neg_pos]
        refine hwf_neg (k + 2) k ?_
        have hd2 : prevCornerVert M (d (k + 2)) = nextCornerVert M (M.rot (d k)) := by
          dsimp only [d]
          rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, prevCornerVert_rot]
        rw [hd2]; exact PolyhedralRealization.not_incident_nextCornerVert_rot_faceOf (d k)
      have hid := det2D_mul_inner_add_det2D_mul_inner (u k) (u (k + 1)) (u (k + 2)) g
      rw [hg_mid, mul_zero] at hid
      have hrel : det2D (u k) (u (k + 1)) * ⟪u (k + 2), g⟫ =
          det2D (u (k + 1)) (u (k + 2)) * (-⟪u k, g⟫) := by linarith
      have hmul := congrArg (det2D (u k) (u (k + 1)) * ·) hrel
      have hsq_pos : 0 < det2D (u k) (u (k + 1)) ^ 2 * ⟪u (k + 2), g⟫ :=
        mul_pos (sq_pos_of_ne_zero (hdet_ne k)) hg_right_pos
      have hprod_pos :
          0 < (det2D (u k) (u (k + 1)) * det2D (u (k + 1)) (u (k + 2))) * (-⟪u k, g⟫) := by
        linarith
      exact pos_of_mul_pos_left hprod_pos hg_left_neg.le
  have hdet_same : ∀ k < m, 0 < det2D (u 0) (u 1) * det2D (u k) (u (k + 1)) := by
    intro k hk
    induction k with
    | zero => exact mul_self_pos.mpr (hdet_ne 0)
    | succ k ih =>
      have ih' := ih (Nat.lt_of_succ_lt hk)
      have hstep := hdet_step k
      have hsq : 0 < det2D (u k) (u (k + 1)) ^ 2 := sq_pos_of_ne_zero (hdet_ne k)
      nlinarith
  have hsum_u :
      ∑ k ∈ Finset.range m, InnerProductGeometry.angle (u k) (u (k + 1)) = 2 * Real.pi := by
    refine sum_angle_eq_two_pi_of_det2D_same_sign_and_separated hm3 u hu_per (hdet_ne 0)
      hdet_same fun k hk1 hk2 ↦ ?_
    refine ⟨qProj 0 - qProj k, ?_, ?_, ?_⟩
    · rw [hu_qProj_sub, hwf_self 0, zero_sub, neg_pos]
      exact hwf_neg 0 k
        (PolyhedralRealization.not_incident_prevCornerVert_rot_pow_of_lt (M := M) (d₀ := d₀)
          hk1 (by rw [hd₀]; exact hk2))
    · rw [hu_qProj_sub, hwf_self k, sub_zero]; exact hwf_le k 0
    · rw [hu_qProj_sub, hwf_succ k, sub_zero]; exact hwf_le (k + 1) 0
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hsum_u
  dsimp only [u, w]
  rw [← R.prevCornerVec_rot (d k)]
  dsimp only [d]
  rw [← Perm.mul_apply, ← pow_succ']

/-! ### 4. Horizontal Scaling (`scaleHorizontal`, Section 2 Step 6 & Section 3.1) -/

namespace PolyhedralRealization

variable {D : Type} [Fintype D] {M : PolyhedralMap D} (R : PolyhedralRealization M)

/-- **Horizontal Basis Scaling (`scaleHorizontal`)**: given an invertible 2D linear transformation
mapping a basis `(u₁, u₃)` (`det2D u₁ u₃ ≠ 0`) to `(v₁, v₃)` (`det2D v₁ v₃ ≠ 0`), lifts it to
`EuclideanSpace ℝ (Fin 3)` fixing the third coordinate of both primal vertices and dual face
normals. -/
noncomputable def scaleHorizontal (u₁ u₃ v₁ v₃ : E2)
    (hu : det2D u₁ u₃ ≠ 0) (hv : det2D v₁ v₃ ≠ 0) :
    PolyhedralRealization M :=
  let lin2D (a₁ a₃ b₁ b₃ : E2) : E2 →ₗ[ℝ] E2 :=
    { toFun := fun u ↦ (det2D u a₃ / det2D a₁ a₃) • b₁ + (det2D a₁ u / det2D a₁ a₃) • b₃
      map_add' := fun a b ↦ by
        rw [det2D_add_left, det2D_add_right, add_div, add_div, add_smul, add_smul]; abel
      map_smul' := fun c a ↦ by
        rw [det2D_smul_left, det2D_smul_right, mul_div_assoc, mul_div_assoc, smul_add,
          smul_smul, smul_smul]
        rfl }
  let adj2D (T : E2 →ₗ[ℝ] E2) : E2 →ₗ[ℝ] E2 :=
    { toFun := fun v ↦ mkE2 ⟪T (mkE2 1 0), v⟫ ⟪T (mkE2 0 1), v⟫
      map_add' := fun x y ↦ by simp only [inner_add_right, mkE2_add]
      map_smul' := fun c x ↦ by simp only [real_inner_smul_right, RingHom.id_apply, mkE2_smul] }
  let lift (T : E2 →ₗ[ℝ] E2) : E3 →ₗ[ℝ] E3 :=
    { toFun := fun p ↦ mkE3 ((T (proj2D p)).ofLp 0) ((T (proj2D p)).ofLp 1) (p.ofLp 2)
      map_add' := fun p q ↦ by simp only [map_add, PiLp.add_apply, mkE3_add]
      map_smul' := fun c p ↦ by
        simp only [map_smul, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mkE3_smul] }
  let A := lin2D u₁ u₃ v₁ v₃
  let A_inv := lin2D v₁ v₃ u₁ u₃
  have hlin_left : ∀ (a₁ a₃ b₁ b₃ : E2), det2D a₁ a₃ ≠ 0 → lin2D a₁ a₃ b₁ b₃ a₁ = b₁ :=
    fun a₁ a₃ b₁ b₃ ha ↦ by
      change (det2D a₁ a₃ / det2D a₁ a₃) • b₁ + (det2D a₁ a₁ / det2D a₁ a₃) • b₃ = b₁
      rw [div_self ha, one_smul, det2D_self, zero_div, zero_smul, add_zero]
  have hlin_right : ∀ (a₁ a₃ b₁ b₃ : E2), det2D a₁ a₃ ≠ 0 → lin2D a₁ a₃ b₁ b₃ a₃ = b₃ :=
    fun a₁ a₃ b₁ b₃ ha ↦ by
      change (det2D a₃ a₃ / det2D a₁ a₃) • b₁ + (det2D a₁ a₃ / det2D a₁ a₃) • b₃ = b₃
      rw [det2D_self, zero_div, zero_smul, zero_add, div_self ha, one_smul]
  have hcomp : ∀ (a₁ a₃ b₁ b₃ : E2), det2D a₁ a₃ ≠ 0 → det2D b₁ b₃ ≠ 0 →
      ∀ u : E2, lin2D b₁ b₃ a₁ a₃ (lin2D a₁ a₃ b₁ b₃ u) = u := fun a₁ a₃ b₁ b₃ ha hb u ↦ by
    change lin2D b₁ b₃ a₁ a₃
        ((det2D u a₃ / det2D a₁ a₃) • b₁ + (det2D a₁ u / det2D a₁ a₃) • b₃) = u
    rw [map_add, map_smul, map_smul, hlin_left b₁ b₃ a₁ a₃ hb, hlin_right b₁ b₃ a₁ a₃ hb]
    have hcr := congrArg ((det2D a₁ a₃)⁻¹ • ·) (det2D_cramer a₁ u a₃)
    rw [smul_smul, inv_mul_cancel₀ ha, one_smul, smul_add, smul_smul, smul_smul,
      ← div_eq_inv_mul, ← div_eq_inv_mul] at hcr
    exact hcr.symm
  have hadj : ∀ (T : E2 →ₗ[ℝ] E2) (u v : E2), ⟪T u, v⟫ = ⟪u, adj2D T v⟫ := fun T u v ↦ by
    have hu_eq : u = u.ofLp 0 • mkE2 1 0 + u.ofLp 1 • mkE2 0 1 := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [hu_eq, map_add, map_smul, map_smul, inner_add_left, real_inner_smul_left,
      real_inner_smul_left]
    rw [eq_mkE2 u,
      show adj2D T v = mkE2 ⟪T (mkE2 1 0), v⟫ ⟪T (mkE2 0 1), v⟫ from rfl,
      inner_mkE2, mkE2_zero, mkE2_one]
  have hproj_lift : ∀ (T : E2 →ₗ[ℝ] E2) (p : E3), proj2D (lift T p) = T (proj2D p) :=
    fun T p ↦ by
      change proj2D (mkE3 ((T (proj2D p)).ofLp 0) ((T (proj2D p)).ofLp 1) (p.ofLp 2)) = _
      rw [proj2D_apply, mkE3_zero, mkE3_one, ← eq_mkE2]
  have htwo_lift : ∀ (T : E2 →ₗ[ℝ] E2) (p : E3), (lift T p).ofLp 2 = p.ofLp 2 := fun _ _ ↦ rfl
  have hlift_comp : ∀ (T S : E2 →ₗ[ℝ] E2), (∀ u, T (S u) = u) →
      ∀ p : E3, lift T (lift S p) = p := fun T S hTS p ↦ by
    rw [eq_mkE3 (lift T (lift S p)), ← proj2D_ofLp_zero, ← proj2D_ofLp_one,
      hproj_lift, hproj_lift, hTS, htwo_lift, htwo_lift, proj2D_ofLp_zero, proj2D_ofLp_one,
      ← eq_mkE3]
  have hadj_comp : ∀ v, adj2D A_inv (adj2D A v) = v := fun v ↦ by
    set w := adj2D A_inv (adj2D A v) - v
    refine sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp ?_)
    rw [inner_sub_right, ← hadj A_inv w (adj2D A v), ← hadj A (A_inv w) v,
      hcomp v₁ v₃ u₁ u₃ hv hu w, sub_self]
  R.mapLinear (lift A) (lift A_inv) (lift (adj2D A_inv)) (lift (adj2D A))
    (hlift_comp A A_inv (hcomp v₁ v₃ u₁ u₃ hv hu))
    (hlift_comp (adj2D A_inv) (adj2D A) hadj_comp)
    (fun p q ↦ by
      rw [inner_eq_inner_proj2D_add, hproj_lift, hproj_lift, htwo_lift, htwo_lift,
        ← hadj A_inv, hcomp u₁ u₃ v₁ v₃ hu hv, ← inner_eq_inner_proj2D_add])

@[simp]
theorem scaleHorizontal_v_ofLp_two (u₁ u₃ v₁ v₃ : E2) (hu : det2D u₁ u₃ ≠ 0)
    (hv : det2D v₁ v₃ ≠ 0) (x : M.Vert) :
    ((R.scaleHorizontal u₁ u₃ v₁ v₃ hu hv).v x).ofLp 2 = (R.v x).ofLp 2 := rfl

@[simp]
theorem scaleHorizontal_f_ofLp_two (u₁ u₃ v₁ v₃ : E2) (hu : det2D u₁ u₃ ≠ 0)
    (hv : det2D v₁ v₃ ≠ 0) (y : M.Face) :
    ((R.scaleHorizontal u₁ u₃ v₁ v₃ hu hv).f y).ofLp 2 = (R.f y).ofLp 2 := rfl

theorem scaleHorizontal_proj2D_v (u₁ u₃ v₁ v₃ : E2) (hu : det2D u₁ u₃ ≠ 0)
    (hv : det2D v₁ v₃ ≠ 0) (x : M.Vert) :
    proj2D ((R.scaleHorizontal u₁ u₃ v₁ v₃ hu hv).v x) =
      (det2D (proj2D (R.v x)) u₃ / det2D u₁ u₃) • v₁ +
        (det2D u₁ (proj2D (R.v x)) / det2D u₁ u₃) • v₃ := by
  ext i; fin_cases i <;> rfl

theorem scaleHorizontal_proj2D_v_sub (u₁ u₃ v₁ v₃ : E2) (hu : det2D u₁ u₃ ≠ 0)
    (hv : det2D v₁ v₃ ≠ 0) (x₁ x₂ : M.Vert) :
    proj2D ((R.scaleHorizontal u₁ u₃ v₁ v₃ hu hv).v x₁ -
        (R.scaleHorizontal u₁ u₃ v₁ v₃ hu hv).v x₂) =
      (det2D (proj2D (R.v x₁ - R.v x₂)) u₃ / det2D u₁ u₃) • v₁ +
        (det2D u₁ (proj2D (R.v x₁ - R.v x₂)) / det2D u₁ u₃) • v₃ := by
  rw [map_sub, scaleHorizontal_proj2D_v, scaleHorizontal_proj2D_v]
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, proj2D_ofLp_zero, proj2D_ofLp_one, det2D_def] <;>
    ring

end PolyhedralRealization

private theorem eq_zero_of_proj2D_eq_zero_of_inner_eq_zero {w q : E3}
    (hq : q.ofLp 2 ≠ 0) (hproj : proj2D w = 0) (hinner : ⟪w, q⟫ = 0) : w = 0 := by
  have h1 := inner_eq_inner_proj2D_add w q
  rw [hinner, hproj, inner_zero_left, zero_add] at h1
  have hw2 : w.ofLp 2 = 0 := (mul_eq_zero.mp h1.symm).resolve_right hq
  rw [eq_mkE3 w, ← proj2D_ofLp_zero w, ← proj2D_ofLp_one w, hproj, hw2]
  simp

/-- **Non-Degeneracy of Projected $\texttt{Z}$-Corner Edges**: whenever the face normal `R.f
(M.faceOf d₀)` has nonzero third coordinate, the 2D horizontal projections of the incoming and
outgoing edges `R.v (zVert1 M d₀) - R.v (zVert2 M d₀)` and
`R.v (zVert3 M d₀) - R.v (zVert2 M d₀)` at `a₂ = zVert2 M d₀` are linearly independent
(`det2D ≠ 0`). -/
theorem det2D_proj2D_zCorner_ne_zero {D : Type} [Fintype D] {M : PolyhedralMap D}
    (R : PolyhedralRealization M) (d₀ : D) (hfz : (R.f (M.faceOf d₀)).ofLp 2 ≠ 0) :
    det2D (proj2D (R.v (zVert1 M d₀) - R.v (zVert2 M d₀)))
      (proj2D (R.v (zVert3 M d₀) - R.v (zVert2 M d₀))) ≠ 0 := by
  set F := M.faceOf d₀
  set e₀ := zCornerDart M d₀
  set a₁ := zVert1 M d₀
  set a₂ := zVert2 M d₀
  set a₃ := zVert3 M d₀
  set w₁ := R.v a₁ - R.v a₂
  set w₃ := R.v a₃ - R.v a₂
  set u₁ := proj2D w₁
  set u₃ := proj2D w₃
  have hw₁_F : ⟪w₁, R.f F⟫ = 0 := by
    rw [inner_sub_left, R.incident_inner a₁ F (incident_zVert1_faceOf M d₀),
      R.incident_inner a₂ F (incident_zVert2_faceOf M d₀), sub_self]
  have hw₃_F : ⟪w₃, R.f F⟫ = 0 := by
    rw [inner_sub_left, R.incident_inner a₃ F (incident_zVert3_faceOf M d₀),
      R.incident_inner a₂ F (incident_zVert2_faceOf M d₀), sub_self]
  have hw₁_ne : w₁ ≠ 0 := sub_ne_zero.mpr fun h ↦
    zVert1_ne_zVert2 M d₀ (R.v_injective h)
  have hu₁_ne : u₁ ≠ 0 := fun h ↦
    hw₁_ne (eq_zero_of_proj2D_eq_zero_of_inner_eq_zero hfz h hw₁_F)
  intro hdet
  have hcol : ∃ c : ℝ, u₃ = c • u₁ := by
    rw [det2D_def] at hdet
    by_cases h0 : u₁.ofLp 0 ≠ 0
    · refine ⟨u₃.ofLp 0 / u₁.ofLp 0, ?_⟩
      ext i; fin_cases i
      · simp [div_mul_cancel₀ _ h0]
      · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul]
        apply mul_left_cancel₀ h0
        calc u₁.ofLp 0 * u₃.ofLp 1 = u₃.ofLp 0 * u₁.ofLp 1 := by linarith
          _ = u₁.ofLp 0 * (u₃.ofLp 0 / u₁.ofLp 0 * u₁.ofLp 1) := by field_simp [h0]
    · have h1 : u₁.ofLp 1 ≠ 0 := fun h1 ↦ hu₁_ne (by
        rw [eq_mkE2 u₁, not_not.mp h0, h1]; simp)
      refine ⟨u₃.ofLp 1 / u₁.ofLp 1, ?_⟩
      ext i; fin_cases i
      · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul]
        apply mul_left_cancel₀ h1
        calc u₁.ofLp 1 * u₃.ofLp 0 = u₃.ofLp 1 * u₁.ofLp 0 := by linarith
          _ = u₁.ofLp 1 * (u₃.ofLp 1 / u₁.ofLp 1 * u₁.ofLp 0) := by field_simp [h1]
      · simp [div_mul_cancel₀ _ h1]
  obtain ⟨c, hc⟩ := hcol
  have hw_eq : w₃ - c • w₁ = 0 := by
    refine eq_zero_of_proj2D_eq_zero_of_inner_eq_zero hfz ?_ ?_
    · rw [map_sub, map_smul]; change u₃ - c • u₁ = 0; rw [hc, sub_self]
    · rw [inner_sub_left, real_inner_smul_left, hw₃_F, hw₁_F, mul_zero, sub_self]
  have hw₃_eq : w₃ = c • w₁ := sub_eq_zero.mp hw_eq
  set Fd := M.faceOf (M.inv d₀)
  have ha₁_Fd : M.Incident a₁ Fd := M.incident_vertOf_faceOf_inv d₀
  have ha₂_Fd : M.Incident a₂ Fd := M.incident_vertOf_faceOf (M.inv d₀)
  have ha₃_not_Fd : ¬ M.Incident a₃ Fd := by
    have hrot : M.rot e₀ = M.inv d₀ := by simp [e₀, zCornerDart_def]
    have hFd : Fd = M.faceOf (M.rot e₀) := by rw [hrot]
    have ha₃ : a₃ = prevCornerVert M e₀ := (prevCornerVert_zCornerDart M d₀).symm
    rw [ha₃, hFd]
    exact PolyhedralRealization.not_incident_prevCornerVert_faceOf_rot e₀
  have hw₁_Fd : ⟪w₁, R.f Fd⟫ = 0 := by
    rw [inner_sub_left, R.incident_inner a₁ Fd ha₁_Fd, R.incident_inner a₂ Fd ha₂_Fd, sub_self]
  have hw₃_Fd : ⟪w₃, R.f Fd⟫ = 0 := by
    rw [hw₃_eq, real_inner_smul_left, hw₁_Fd, mul_zero]
  have ha₃_eq : ⟪R.v a₃, R.f Fd⟫ = 1 := by
    have h1 : ⟪R.v a₃ - R.v a₂, R.f Fd⟫ = 0 := hw₃_Fd
    rw [inner_sub_left, R.incident_inner a₂ Fd ha₂_Fd] at h1
    linarith
  exact (R.not_incident_inner a₃ Fd ha₃_not_Fd).ne ha₃_eq

/-- **Base-Lifted and Horizontally Scaled Realization**: given any `M : PolyhedralMap D`,
base face `B : M.Face`, and dart `d₀` on a non-base face `M.faceOf d₀ ≠ B`, produces a realization
`R₄ : PolyhedralRealization M` with `0 < (R₄.f y).ofLp 2` for all `y ≠ B`,
`proj2D (R₄.v a₁ - R₄.v a₂) = mkE2 1 0`, and `proj2D (R₄.v a₃ - R₄.v a₂) = mkE2 2 (1 / 4)`. -/
theorem exists_realization_nonBase_f_z_pos_and_zCorner_scaled {D : Type} [Fintype D]
    (M : PolyhedralMap D) (B : M.Face) (d₀ : D) (hF : M.faceOf d₀ ≠ B) :
    ∃ R : PolyhedralRealization M,
      (∀ y : M.Face, y ≠ B → 0 < (R.f y).ofLp 2) ∧
      proj2D (R.v (zVert1 M d₀) - R.v (zVert2 M d₀)) = mkE2 1 0 ∧
      proj2D (R.v (zVert3 M d₀) - R.v (zVert2 M d₀)) = mkE2 2 (1 / 4) := by
  obtain ⟨R₃, hR₃⟩ := exists_realization_nonBase_f_z_pos M B
  set u₁ := proj2D (R₃.v (zVert1 M d₀) - R₃.v (zVert2 M d₀))
  set u₃ := proj2D (R₃.v (zVert3 M d₀) - R₃.v (zVert2 M d₀))
  have hu : det2D u₁ u₃ ≠ 0 := det2D_proj2D_zCorner_ne_zero R₃ d₀ (hR₃ _ hF).ne'
  let v₁ : E2 := mkE2 1 0
  let v₃ : E2 := mkE2 2 (1 / 4)
  have hv : det2D v₁ v₃ ≠ 0 := by
    dsimp only [v₁, v₃]; rw [det2D_mkE2]; norm_num
  let R₄ := R₃.scaleHorizontal u₁ u₃ v₁ v₃ hu hv
  refine ⟨R₄, fun y hy ↦ ?_, ?_, ?_⟩
  · dsimp only [R₄]; rw [R₃.scaleHorizontal_f_ofLp_two]; exact hR₃ y hy
  · dsimp only [R₄]
    rw [R₃.scaleHorizontal_proj2D_v_sub]
    change (det2D u₁ u₃ / det2D u₁ u₃) • v₁ + (det2D u₁ u₁ / det2D u₁ u₃) • v₃ = v₁
    rw [div_self hu, one_smul, det2D_self, zero_div, zero_smul, add_zero]
  · dsimp only [R₄]
    rw [R₃.scaleHorizontal_proj2D_v_sub]
    change (det2D u₃ u₃ / det2D u₁ u₃) • v₁ + (det2D u₁ u₃ / det2D u₁ u₃) • v₃ = v₃
    rw [det2D_self, zero_div, zero_smul, zero_add, div_self hu, one_smul]

/-! ### 5. Vertical Scaling (`scaleZ`) and Small-Curvature Convergence (Section 2 Step 7) -/

namespace PolyhedralRealization

variable {D : Type} [Fintype D] {M : PolyhedralMap D} (R : PolyhedralRealization M)

/-- **Vertical Scaling (`scaleZ`)**: scales the third coordinate of primal vertices by `δ > 0`
while rescaling the third coordinate of dual face normals by `δ⁻¹`. -/
noncomputable def scaleZ (δ : ℝ) (hδ : 0 < δ) : PolyhedralRealization M :=
  let L : ℝ → E3 →ₗ[ℝ] E3 := fun s ↦
    { toFun := fun p ↦ mkE3 (p.ofLp 0) (p.ofLp 1) (s * p.ofLp 2)
      map_add' := fun p q ↦ by simp only [PiLp.add_apply, mul_add, mkE3_add]
      map_smul' := fun c p ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mkE3_smul]
        congr 1; ring }
  R.mapLinear (L δ) (L δ⁻¹) (L δ⁻¹) (L δ)
    (fun p ↦ by
      ext i; fin_cases i
      · rfl
      · rfl
      · change δ * (δ⁻¹ * p.ofLp 2) = p.ofLp 2
        rw [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul])
    (fun q ↦ by
      ext i; fin_cases i
      · rfl
      · rfl
      · change δ⁻¹ * (δ * q.ofLp 2) = q.ofLp 2
        rw [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul])
    (fun p q ↦ by
      rw [inner_eq_three, inner_eq_three]
      change p.ofLp 0 * q.ofLp 0 + p.ofLp 1 * q.ofLp 1 + (δ * p.ofLp 2) * (δ⁻¹ * q.ofLp 2) =
        p.ofLp 0 * q.ofLp 0 + p.ofLp 1 * q.ofLp 1 + p.ofLp 2 * q.ofLp 2
      have h3 : (δ * p.ofLp 2) * (δ⁻¹ * q.ofLp 2) = p.ofLp 2 * q.ofLp 2 := by
        calc (δ * p.ofLp 2) * (δ⁻¹ * q.ofLp 2) = (δ * δ⁻¹) * (p.ofLp 2 * q.ofLp 2) := by ring
          _ = p.ofLp 2 * q.ofLp 2 := by rw [mul_inv_cancel₀ hδ.ne', one_mul]
      rw [h3])

@[simp]
theorem scaleZ_v (δ : ℝ) (hδ : 0 < δ) (x : M.Vert) :
    (R.scaleZ δ hδ).v x = mkE3 ((R.v x).ofLp 0) ((R.v x).ofLp 1) (δ * (R.v x).ofLp 2) := rfl

@[simp]
theorem scaleZ_f (δ : ℝ) (hδ : 0 < δ) (y : M.Face) :
    (R.scaleZ δ hδ).f y = mkE3 ((R.f y).ofLp 0) ((R.f y).ofLp 1) (δ⁻¹ * (R.f y).ofLp 2) := rfl

@[simp]
theorem scaleZ_prevCornerVec (δ : ℝ) (hδ : 0 < δ) (d : D) :
    (R.scaleZ δ hδ).prevCornerVec d =
      mkE3 ((R.prevCornerVec d).ofLp 0) ((R.prevCornerVec d).ofLp 1)
        (δ * (R.prevCornerVec d).ofLp 2) := by
  rw [prevCornerVec_def, prevCornerVec_def, scaleZ_v, scaleZ_v, mkE3_sub]
  simp only [PiLp.sub_apply, mul_sub]

@[simp]
theorem scaleZ_nextCornerVec (δ : ℝ) (hδ : 0 < δ) (d : D) :
    (R.scaleZ δ hδ).nextCornerVec d =
      mkE3 ((R.nextCornerVec d).ofLp 0) ((R.nextCornerVec d).ofLp 1)
        (δ * (R.nextCornerVec d).ofLp 2) := by
  rw [nextCornerVec_def, nextCornerVec_def, scaleZ_v, scaleZ_v, mkE3_sub]
  simp only [PiLp.sub_apply, mul_sub]

end PolyhedralRealization

private theorem continuous_zFlatten (p : E3) :
    Continuous (fun δ : ℝ ↦ mkE3 (p.ofLp 0) (p.ofLp 1) (δ * p.ofLp 2)) := by
  have heq : (fun δ : ℝ ↦ mkE3 (p.ofLp 0) (p.ofLp 1) (δ * p.ofLp 2)) =
      fun δ : ℝ ↦ mkE3 (p.ofLp 0) (p.ofLp 1) 0 + δ • mkE3 0 0 (p.ofLp 2) := by
    ext δ i; fin_cases i <;> simp
  rw [heq]
  exact continuous_const.add (continuous_id.smul continuous_const)

private theorem tendsto_angle_zFlatten {a b : E3} (ha : proj2D a ≠ 0) (hb : proj2D b ≠ 0) :
    Filter.Tendsto
      (fun δ : ℝ ↦ InnerProductGeometry.angle
        (mkE3 (a.ofLp 0) (a.ofLp 1) (δ * a.ofLp 2))
        (mkE3 (b.ofLp 0) (b.ofLp 1) (δ * b.ofLp 2)))
      (nhds 0) (nhds (InnerProductGeometry.angle (proj2D a) (proj2D b))) := by
  let fa : ℝ → E3 := fun δ ↦ mkE3 (a.ofLp 0) (a.ofLp 1) (δ * a.ofLp 2)
  let fb : ℝ → E3 := fun δ ↦ mkE3 (b.ofLp 0) (b.ofLp 1) (δ * b.ofLp 2)
  have hca : Continuous fa := continuous_zFlatten a
  have hcb : Continuous fb := continuous_zFlatten b
  have hfa0_norm : ‖fa 0‖ = ‖proj2D a‖ := by
    dsimp only [fa]
    rw [zero_mul, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (proj2D a)),
      norm_sq_mkE3, proj2D_apply, norm_sq_mkE2, zero_pow two_ne_zero, add_zero]
  have hfb0_norm : ‖fb 0‖ = ‖proj2D b‖ := by
    dsimp only [fb]
    rw [zero_mul, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (proj2D b)),
      norm_sq_mkE3, proj2D_apply, norm_sq_mkE2, zero_pow two_ne_zero, add_zero]
  have hden : ‖fa 0‖ * ‖fb 0‖ ≠ 0 := by
    rw [hfa0_norm, hfb0_norm]
    exact mul_ne_zero (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb)
  have hcont : ContinuousAt (fun δ ↦ InnerProductGeometry.angle (fa δ) (fb δ)) 0 := by
    simp only [InnerProductGeometry.angle]
    exact Real.continuous_arccos.continuousAt.comp
      (((hca.inner hcb).continuousAt).div (((hca.norm).mul (hcb.norm)).continuousAt) hden)
  have hval : InnerProductGeometry.angle (fa 0) (fb 0) =
      InnerProductGeometry.angle (proj2D a) (proj2D b) := by
    simp only [InnerProductGeometry.angle, hfa0_norm, hfb0_norm]
    congr 2
    dsimp only [fa, fb]
    rw [zero_mul, zero_mul, inner_mkE3, proj2D_apply, proj2D_apply, inner_mkE2]
    ring
  rw [← hval]
  exact hcont.tendsto

private theorem tendsto_finset_sum_nhds {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (l : ι → ℝ) {x₀ : ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) (nhds x₀) (nhds (l i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) (nhds x₀) (nhds (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem angle_target_lt_pi_div_three :
    InnerProductGeometry.angle (mkE2 2 (1 / 4)) (mkE2 1 0) < Real.pi / 3 := by
  rw [InnerProductGeometry.angle, inner_mkE2, norm_mkE2, norm_mkE2]
  have hnorm1 : √((1 : ℝ) ^ 2 + 0 ^ 2) = 1 := by
    rw [one_pow, zero_pow two_ne_zero, add_zero, Real.sqrt_one]
  have hnum : (2 : ℝ) * 1 + 1 / 4 * 0 = 2 := by ring
  rw [hnorm1, hnum, mul_one,
    ← Real.arccos_cos (by positivity : 0 ≤ Real.pi / 3) (by linarith [Real.pi_pos]),
    Real.cos_pi_div_three]
  have hsqrt_gt : 2 ≤ √((2 : ℝ) ^ 2 + (1 / 4) ^ 2) := by
    calc (2 : ℝ) = √(2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ √((2 : ℝ) ^ 2 + (1 / 4) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
  have hsqrt_lt : √((2 : ℝ) ^ 2 + (1 / 4) ^ 2) < 4 := by
    calc √((2 : ℝ) ^ 2 + (1 / 4) ^ 2) < √(4 ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity) (by norm_num)
      _ = 4 := Real.sqrt_sq (by norm_num)
  have hsqrt_pos : 0 < √((2 : ℝ) ^ 2 + (1 / 4) ^ 2) := by linarith
  refine Real.arccos_lt_arccos (by norm_num) ?_ ?_
  · rw [lt_div_iff₀ hsqrt_pos]; linarith
  · rw [div_le_one hsqrt_pos]; exact hsqrt_gt

private theorem eventually_curv_lt_threshold {D : Type} [Fintype D] {M : PolyhedralMap D}
    (R : PolyhedralRealization M) {x : M.Vert} {d₀ : D} (hd₀ : M.vertOf d₀ = x)
    (hfz : ∀ y : M.Face, M.Incident x y → 0 < (R.f y).ofLp 2) :
    ∀ᶠ δ : ℝ in nhds 0,
      ∀ hδ : 0 < δ, (R.scaleZ δ hδ).vertexCurvature x < curvatureThreshold := by
  let angFn : ℕ → ℝ → ℝ := fun k δ ↦
    InnerProductGeometry.angle
      (mkE3 ((R.prevCornerVec ((M.rot ^ k) d₀)).ofLp 0)
        ((R.prevCornerVec ((M.rot ^ k) d₀)).ofLp 1)
        (δ * (R.prevCornerVec ((M.rot ^ k) d₀)).ofLp 2))
      (mkE3 ((R.nextCornerVec ((M.rot ^ k) d₀)).ofLp 0)
        ((R.nextCornerVec ((M.rot ^ k) d₀)).ofLp 1)
        (δ * (R.nextCornerVec ((M.rot ^ k) d₀)).ofLp 2))
  have hproj_ne : ∀ k : ℕ,
      proj2D (R.prevCornerVec ((M.rot ^ k) d₀)) ≠ 0 ∧
      proj2D (R.nextCornerVec ((M.rot ^ k) d₀)) ≠ 0 := fun k ↦ by
    set dk := (M.rot ^ k) d₀
    have hdk_v : M.vertOf dk = x :=
      (M.vertOf_eq_iff.mpr (Perm.SameCycle.symm ⟨k, by simp [dk]⟩)).trans hd₀
    have hdk_fz : (R.f (M.faceOf dk)).ofLp 2 ≠ 0 :=
      (hfz (M.faceOf dk) ⟨dk, hdk_v, rfl⟩).ne'
    have hprev_inner : ⟪R.prevCornerVec dk, R.f (M.faceOf dk)⟫ = 0 := by
      rw [R.prevCornerVec_def, inner_sub_left,
        R.incident_inner _ _ (incident_prevCornerVert_faceOf M dk),
        R.incident_inner _ _ (M.incident_vertOf_faceOf dk), sub_self]
    have hnext_inner : ⟪R.nextCornerVec dk, R.f (M.faceOf dk)⟫ = 0 := by
      rw [R.nextCornerVec_def, inner_sub_left,
        R.incident_inner _ _ (incident_nextCornerVert_faceOf M dk),
        R.incident_inner _ _ (M.incident_vertOf_faceOf dk), sub_self]
    exact ⟨fun h0 ↦ R.prevCornerVec_ne_zero dk
        (eq_zero_of_proj2D_eq_zero_of_inner_eq_zero hdk_fz h0 hprev_inner),
      fun h0 ↦ R.nextCornerVec_ne_zero dk
        (eq_zero_of_proj2D_eq_zero_of_inner_eq_zero hdk_fz h0 hnext_inner)⟩
  have htend_sum : Filter.Tendsto
      (fun δ ↦ 2 * Real.pi - ∑ k ∈ Finset.range (M.degree x), angFn k δ)
      (nhds 0) (nhds 0) := by
    have htend := tendsto_finset_sum_nhds (Finset.range (M.degree x)) angFn
      (fun k ↦ InnerProductGeometry.angle
        (proj2D (R.prevCornerVec ((M.rot ^ k) d₀)))
        (proj2D (R.nextCornerVec ((M.rot ^ k) d₀))))
      fun k _ ↦ tendsto_angle_zFlatten (hproj_ne k).1 (hproj_ne k).2
    rw [sum_proj2D_cornerAngle_eq_two_pi R hd₀ hfz] at htend
    simpa only [sub_self] using (tendsto_const_nhds (x := 2 * Real.pi)).sub htend
  refine (htend_sum.eventually_lt_const curvatureThreshold_pos).mono fun δ hδ_lt hδ ↦ ?_
  rw [(R.scaleZ δ hδ).vertexCurvature_eq_sub_sum_range hd₀]
  simpa only [PolyhedralRealization.cornerAngle_def, PolyhedralRealization.scaleZ_prevCornerVec,
    PolyhedralRealization.scaleZ_nextCornerVec, angFn] using hδ_lt

/-- **Main Flattening Theorem (Algorithm 1 Steps 1–7 & Section 3.1)**:
for every combinatorial polyhedral map `M : PolyhedralMap D`, base face `B : M.Face`, and dart
`d₀ : D` on a non-base face `M.faceOf d₀ ≠ B` whose two start vertices `a₁ = zVert1 M d₀` and
`a₂ = zVert2 M d₀` are not incident to `B`, there exists a metric convex polyhedral realization
`R : PolyhedralRealization M` satisfying all geometric conditions of Section 3 for two-hinge
overlapping unfolding at `d₀`:
1. `R.cornerAngle (zCornerDart M d₀) ≤ Real.pi / 3`;
2. `‖R.v (zVert1 M d₀) - R.v (zVert2 M d₀)‖ ≤ ‖R.v (zVert3 M d₀) - R.v (zVert2 M d₀)‖`;
3. `0 < R.vertexCurvature (zVert1 M d₀) < curvatureThreshold`;
4. `0 < R.vertexCurvature (zVert2 M d₀) < curvatureThreshold`. -/
theorem exists_overlapping_realization_of_zDart_disjoint_from_base
    {D : Type} [Fintype D] (M : PolyhedralMap D) (B : M.Face) (d₀ : D)
    (hF : M.faceOf d₀ ≠ B)
    (h1 : ¬ M.Incident (zVert1 M d₀) B)
    (h2 : ¬ M.Incident (zVert2 M d₀) B) :
    ∃ R : PolyhedralRealization M,
      R.cornerAngle (zCornerDart M d₀) ≤ Real.pi / 3 ∧
      ‖R.v (zVert1 M d₀) - R.v (zVert2 M d₀)‖ ≤
        ‖R.v (zVert3 M d₀) - R.v (zVert2 M d₀)‖ ∧
      0 < R.vertexCurvature (zVert1 M d₀) ∧
      R.vertexCurvature (zVert1 M d₀) < curvatureThreshold ∧
      0 < R.vertexCurvature (zVert2 M d₀) ∧
      R.vertexCurvature (zVert2 M d₀) < curvatureThreshold := by
  obtain ⟨R₄, hR₄_fz, hR₄_v₁, hR₄_v₃⟩ :=
    exists_realization_nonBase_f_z_pos_and_zCorner_scaled M B d₀ hF
  have hfz_a₁ : ∀ y : M.Face, M.Incident (zVert1 M d₀) y → 0 < (R₄.f y).ofLp 2 := fun y hy ↦
    hR₄_fz y (fun hEq ↦ h1 (hEq ▸ hy))
  have hfz_a₂ : ∀ y : M.Face, M.Incident (zVert2 M d₀) y → 0 < (R₄.f y).ofLp 2 := fun y hy ↦
    hR₄_fz y (fun hEq ↦ h2 (hEq ▸ hy))
  have hcurv₁ := eventually_curv_lt_threshold R₄ (zVert1_def M d₀).symm hfz_a₁
  have hcurv₂ := eventually_curv_lt_threshold R₄ (vertOf_zCornerDart M d₀) hfz_a₂
  set e₀ := zCornerDart M d₀
  have hprev_e₀ : proj2D (R₄.prevCornerVec e₀) = mkE2 2 (1 / 4) := by
    rw [R₄.prevCornerVec_def, prevCornerVert_zCornerDart, vertOf_zCornerDart, hR₄_v₃]
  have hnext_e₀ : proj2D (R₄.nextCornerVec e₀) = mkE2 1 0 := by
    rw [R₄.nextCornerVec_def, nextCornerVert_zCornerDart, vertOf_zCornerDart, hR₄_v₁]
  have hprev_ne : proj2D (R₄.prevCornerVec e₀) ≠ 0 := by
    rw [hprev_e₀]; intro h0
    have h := congrArg (fun u : E2 ↦ u.ofLp 0) h0
    simp at h
  have hnext_ne : proj2D (R₄.nextCornerVec e₀) ≠ 0 := by
    rw [hnext_e₀]; intro h0
    have h := congrArg (fun u : E2 ↦ u.ofLp 0) h0
    simp at h
  have hang_tend := tendsto_angle_zFlatten hprev_ne hnext_ne
  rw [hprev_e₀, hnext_e₀] at hang_tend
  have hang_ev : ∀ᶠ δ : ℝ in nhds 0,
      InnerProductGeometry.angle
        (mkE3 ((R₄.prevCornerVec e₀).ofLp 0) ((R₄.prevCornerVec e₀).ofLp 1)
          (δ * (R₄.prevCornerVec e₀).ofLp 2))
        (mkE3 ((R₄.nextCornerVec e₀).ofLp 0) ((R₄.nextCornerVec e₀).ofLp 1)
          (δ * (R₄.nextCornerVec e₀).ofLp 2)) < Real.pi / 3 :=
    hang_tend.eventually_lt_const angle_target_lt_pi_div_three
  let w₁₂ := R₄.v (zVert1 M d₀) - R₄.v (zVert2 M d₀)
  let w₃₂ := R₄.v (zVert3 M d₀) - R₄.v (zVert2 M d₀)
  have hlen_cont : Continuous (fun δ : ℝ ↦
      ‖mkE3 (w₁₂.ofLp 0) (w₁₂.ofLp 1) (δ * w₁₂.ofLp 2)‖) :=
    (continuous_zFlatten w₁₂).norm
  have hlen_tend : Filter.Tendsto (fun δ : ℝ ↦
      ‖mkE3 (w₁₂.ofLp 0) (w₁₂.ofLp 1) (δ * w₁₂.ofLp 2)‖) (nhds 0) (nhds 1) := by
    have h0 : ‖mkE3 (w₁₂.ofLp 0) (w₁₂.ofLp 1) (0 * w₁₂.ofLp 2)‖ = 1 := by
      rw [zero_mul, ← Real.sqrt_sq (norm_nonneg _), norm_sq_mkE3]
      have hsq : w₁₂.ofLp 0 ^ 2 + w₁₂.ofLp 1 ^ 2 = 1 := by
        have hp := congrArg (fun u : E2 ↦ ‖u‖ ^ 2) hR₄_v₁
        rw [proj2D_apply, norm_sq_mkE2, norm_sq_mkE2] at hp
        norm_num at hp
        exact hp
      rw [hsq, zero_pow two_ne_zero, add_zero, Real.sqrt_one]
    rw [← h0]; exact hlen_cont.continuousAt.tendsto
  have hlen_ev : ∀ᶠ δ : ℝ in nhds 0,
      ‖mkE3 (w₁₂.ofLp 0) (w₁₂.ofLp 1) (δ * w₁₂.ofLp 2)‖ < 2 :=
    hlen_tend.eventually_lt_const (by norm_num)
  have hall := hcurv₁.and (hcurv₂.and (hang_ev.and hlen_ev))
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp hall
  let δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  have hδ_mem : δ ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hδ_pos.le]
    dsimp only [δ]; linarith
  obtain ⟨hω₁_ev, hω₂_ev, hang_lt, hlen_lt⟩ := hr_ball hδ_mem
  let R := R₄.scaleZ δ hδ_pos
  have hR_ang : R.cornerAngle e₀ ≤ Real.pi / 3 := by
    dsimp only [R]
    rw [(R₄.scaleZ δ hδ_pos).cornerAngle_def, R₄.scaleZ_prevCornerVec, R₄.scaleZ_nextCornerVec]
    exact hang_lt.le
  have hR_len : ‖R.v (zVert1 M d₀) - R.v (zVert2 M d₀)‖ ≤
      ‖R.v (zVert3 M d₀) - R.v (zVert2 M d₀)‖ := by
    have hv₁₂_eq : R.v (zVert1 M d₀) - R.v (zVert2 M d₀) =
        mkE3 (w₁₂.ofLp 0) (w₁₂.ofLp 1) (δ * w₁₂.ofLp 2) := by
      dsimp only [R, w₁₂]; rw [R₄.scaleZ_v, R₄.scaleZ_v, mkE3_sub]
      simp only [PiLp.sub_apply, mul_sub]
    have hv₃₂_ge : 2 ≤ ‖R.v (zVert3 M d₀) - R.v (zVert2 M d₀)‖ := by
      have hv₃₂_eq : R.v (zVert3 M d₀) - R.v (zVert2 M d₀) =
          mkE3 (w₃₂.ofLp 0) (w₃₂.ofLp 1) (δ * w₃₂.ofLp 2) := by
        dsimp only [R, w₃₂]; rw [R₄.scaleZ_v, R₄.scaleZ_v, mkE3_sub]
        simp only [PiLp.sub_apply, mul_sub]
      rw [hv₃₂_eq, norm_mkE3]
      have hsq : w₃₂.ofLp 0 ^ 2 + w₃₂.ofLp 1 ^ 2 = 65 / 16 := by
        have hp := congrArg (fun u : E2 ↦ ‖u‖ ^ 2) hR₄_v₃
        rw [proj2D_apply, norm_sq_mkE2, norm_sq_mkE2] at hp
        linarith
      calc (2 : ℝ) = √(2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ √(w₃₂.ofLp 0 ^ 2 + w₃₂.ofLp 1 ^ 2 + (δ * w₃₂.ofLp 2) ^ 2) := by
          apply Real.sqrt_le_sqrt
          rw [hsq]
          nlinarith [sq_nonneg (δ * w₃₂.ofLp 2)]
    rw [hv₁₂_eq]
    linarith
  exact ⟨R, hR_ang, hR_len, R.vertexCurvature_pos _, hω₁_ev hδ_pos, R.vertexCurvature_pos _,
    hω₂_ev hδ_pos⟩

end PolyhedralFlattening

end Papers.arxiv_2212_14721
