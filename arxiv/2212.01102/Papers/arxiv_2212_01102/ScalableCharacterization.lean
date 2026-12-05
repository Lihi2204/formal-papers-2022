module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura De Carli, Pierluigi Vellucci,
   "Applications of Lax-Milgram theorem to problems in frame theory", arXiv:2212.01102,
   https://arxiv.org/abs/2212.01102. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01102.FramePreliminaries
public import Papers.arxiv_2212_01102.LaxMilgramStampacchia

/-!
# Lax–Milgram Theorem for Frames and Scalable Frame Characterizations

This module formalizes Section 2.4 and Section 3 of Laura De Carli and Pierluigi Vellucci,
*Applications of Lax-Milgram theorem to problems in frame theory* (`arXiv:2212.01102v1`), in Lean
with standard axioms.

It specializes the Lax–Milgram and Stampacchia variational framework to the frame bilinear form
`s(u, v) = ⟪S u, v⟫_ℝ` and quadratic frame energy functional
`J(u) = (1 / 2) * ⟪S u, u⟫_ℝ - ⟪f, u⟫_ℝ = (1 / 2) * ‖T^* u‖ ^ 2 - ⟪f, u⟫_ℝ` on arbitrary real
Hilbert spaces, establishes two-sided frame-bound estimates for the global minimum of `J` and the
variational characterization of Parseval frames, derives the energy-minimization and two-sided
sandwich-inequality characterizations of scalable and piecewise scalable frames without pre-assuming
frame bounds on the rescaled family, and instantiates the results on the real Mercedes-Benz frame
in `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `Papers.arxiv_2212_01102.frameBilin`, `Papers.arxiv_2212_01102.frameBilin_symm`,
  `Papers.arxiv_2212_01102.isSelfAdjoint_frameCLM`,
  `Papers.arxiv_2212_01102.isCoerciveOperator_frameCLM`,
  `Papers.arxiv_2212_01102.isCoercive_frameBilin`: symmetry, self-adjointness, and coercivity
  of the frame operator and its bilinear form.
* `Papers.arxiv_2212_01102.frameEnergy`,
  `Papers.arxiv_2212_01102.frameEnergy_eq_half_norm_analysisCLM_sq_sub`,
  `Papers.arxiv_2212_01102.laxMilgram_frame_existsUnique`,
  `Papers.arxiv_2212_01102.laxMilgram_frame_min_iff`,
  `Papers.arxiv_2212_01102.laxMilgram_frame_isLeast`,
  `Papers.arxiv_2212_01102.compressedFrameEquiv`,
  `Papers.arxiv_2212_01102.compressedFrameEquiv_symm_eq_subspace_sol`,
  `Papers.arxiv_2212_01102.compressedFrameEquiv_symm_min_iff`: Theorem 2.5
  and Remark 2 on global and compressed-subspace frame energy minimization.
* `Papers.arxiv_2212_01102.frameEnergy_min_bounds`,
  `Papers.arxiv_2212_01102.frameEnergy_sInf_bounds`,
  `Papers.arxiv_2212_01102.isParsevalFrame_iff_forall_min_frameEnergy`,
  `isParsevalFrame_iff_forall_isLeast_frameEnergy`: Theorem 3.1 bounding the minimum frame
  energy in terms of frame constants and characterizing
  Parseval frames.
* `Papers.arxiv_2212_01102.isScalableFrame_iff_forall_isLeast_scaledEnergy`,
  `isPiecewiseScalableWith_iff_forall_isLeast_energy`: Corollary 3.2 characterizing scalable and
  piecewise scalable frames via minimum energy.
* `Papers.arxiv_2212_01102.isScalableFrame_iff_forall_sandwich_ineq`,
  `isPiecewiseScalableWith_iff_forall_sandwich_ineq`: Corollary 3.3 characterizing scalable and
  piecewise scalable frames via two-sided
  energy inequalities.
* `Papers.arxiv_2212_01102.frameEnergy_min_bounds_realMercedesBenzFrame`,
  `Papers.arxiv_2212_01102.realMercedesBenzFrame_scalable_energy_witness`,
  `Papers.arxiv_2212_01102.realMercedesBenzFrame_piecewiseScalable_energy_witness`: concrete
  non-vacuity witnesses on `realMercedesBenzFrame`.

## Source correspondence

* `main.tex`, Section 2.4 (lines 529–564):
  * Frame bilinear form, `\eqref{j1}`, `\eqref{j2}`, Remark 2: `frameBilin`, `frameBilin_symm`,
    `isSelfAdjoint_frameCLM`, `isCoerciveOperator_frameCLM`, `isCoercive_frameBilin`,
    `frameEnergy`, `frameEnergy_eq_half_norm_analysisCLM_sq_sub`.
  * Theorem 2.5: `laxMilgram_frame_existsUnique`,
    `laxMilgram_frame_min_iff`, `laxMilgram_frame_isLeast`, `compressedFrameEquiv`,
    `compressedFrameEquiv_symm_eq_subspace_sol`, `compressedFrameEquiv_symm_min_iff`,
    `compressedFrameEquiv_symm_isLeast`.
* `main.tex`, Section 3 (lines 570–730):
  * Theorem 3.1: `frameEnergy_min_bounds`, `frameEnergy_sInf_range_eq`,
    `frameEnergy_sInf_pos_sphereInf_eq`, `frameEnergy_sInf_bounds`,
    `isParsevalFrame_iff_forall_min_frameEnergy`,
    `isParsevalFrame_iff_forall_isLeast_frameEnergy`.
  * Corollary 3.2 (`\label{L-D}`, `\eqref{a3}`, `\eqref{a2}`, `\eqref{a1}`):
    `isScalableFrame_iff_forall_isLeast_scaledEnergy`,
    `isPiecewiseScalableWith_iff_forall_isLeast_energy`.
  * Corollary 3.3 (`\label{New-scal}`, `\eqref{newi}`, `\eqref{newii}`):
    `isScalableFrame_iff_forall_sandwich_ineq`,
    `isPiecewiseScalableWith_iff_forall_sandwich_ineq`.

## Formalization Notes

* **Corollary 3.3(a) (`\label{New-scal}`, line 691 of `arXiv:2212.01102v1`)**: The prose
  quantifies over `"every u, w, f ∈ H"`, though `w` does not appear in `\eqref{newi}`; the
  formalized statement omits the unused dummy variable `w`.
-/

public noncomputable section

namespace Papers.arxiv_2212_01102

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal lp

/-! ### Section 2.4: Lax–Milgram Theorem for Frames -/

section LaxMilgramForFrames

/-- The continuous bilinear form `s(u, w) = ⟪S u, w⟫_ℝ` associated with the frame operator `S` of a
Bessel family `v`. -/
@[expose] def frameBilin {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {v : J → H} {B : ℝ} (hv : IsBesselFamily ℝ v B) :
    H →L[ℝ] H →L[ℝ] ℝ :=
  innerBilin hv.frameCLM

/-- Definitional unfolding of `frameBilin`. -/
theorem frameBilin_def {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {v : J → H} {B : ℝ} (hv : IsBesselFamily ℝ v B) :
    frameBilin hv = innerBilin hv.frameCLM :=
  rfl

/-- Pointwise evaluation `frameBilin hv u w = ⟪hv.frameCLM u, w⟫_ℝ`. -/
@[simp, grind =]
theorem frameBilin_apply {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {v : J → H} {B : ℝ} (hv : IsBesselFamily ℝ v B) (u w : H) :
    frameBilin hv u w = ⟪hv.frameCLM u, w⟫_ℝ :=
  rfl

/-- Symmetry of the frame bilinear form `frameBilin hv u w = frameBilin hv w u`. -/
theorem frameBilin_symm {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {v : J → H} {B : ℝ} (hv : IsBesselFamily ℝ v B) (u w : H) :
    frameBilin hv u w = frameBilin hv w u := by
  simp only [frameBilin_apply]
  rw [hv.inner_frameCLM_left, hv.inner_frameCLM_left, real_inner_comm]

/-- Self-adjointness of the frame operator `hv.frameCLM`. -/
theorem isSelfAdjoint_frameCLM {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {v : J → H} {B : ℝ} (hv : IsBesselFamily ℝ v B) :
    IsSelfAdjoint hv.frameCLM :=
  hv.isSelfAdjoint_frameCLM

/-- Coercivity of the frame operator `hf.isBesselFamily.frameCLM` with coercivity constant `A`. -/
theorem isCoerciveOperator_frameCLM {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {v : J → H} {A B : ℝ}
    (hf : IsHilbertFrame ℝ v A B) :
    IsCoerciveOperator hf.isBesselFamily.frameCLM :=
  ⟨A, (isHilbertFrame_iff.mp hf).1, fun u ↦ (frame_inner_eq_tsum_and_bounds hf u).1⟩

/-- Coercivity of the frame bilinear form `frameBilin hf.isBesselFamily`. -/
theorem isCoercive_frameBilin {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {v : J → H} {A B : ℝ}
    (hf : IsHilbertFrame ℝ v A B) :
    IsCoercive (frameBilin hf.isBesselFamily) :=
  (isCoerciveOperator_frameCLM hf).isCoercive_innerBilin

/-- The quadratic frame energy functional `J(u) = (1 / 2) * ⟪S u, u⟫_ℝ - ⟪f, u⟫_ℝ`. -/
@[expose] def frameEnergy {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {v : J → H} {B : ℝ} (hv : IsBesselFamily ℝ v B) (f u : H) : ℝ :=
  operatorEnergy hv.frameCLM f u

/-- Definitional unfolding of `frameEnergy`. -/
theorem frameEnergy_def {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {v : J → H} {B : ℝ} (hv : IsBesselFamily ℝ v B) (f u : H) :
    frameEnergy hv f u = operatorEnergy hv.frameCLM f u :=
  rfl

/-- Pointwise evaluation `frameEnergy hv f u = (1 / 2) * ⟪hv.frameCLM u, u⟫_ℝ - ⟪f, u⟫_ℝ`. -/
@[simp, grind =]
theorem frameEnergy_apply {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {v : J → H} {B : ℝ} (hv : IsBesselFamily ℝ v B) (f u : H) :
    frameEnergy hv f u = (1 / 2 : ℝ) * ⟪hv.frameCLM u, u⟫_ℝ - ⟪f, u⟫_ℝ :=
  rfl

/-- Analysis-operator energy identity `J(u) = (1 / 2) * ‖T^* u‖ ^ 2 - ⟪f, u⟫_ℝ` (Remark 2,
`\eqref{j2}`). -/
theorem frameEnergy_eq_half_norm_analysisCLM_sq_sub {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {v : J → H} {B : ℝ}
    (hv : IsBesselFamily ℝ v B) (f u : H) :
    frameEnergy hv f u = (1 / 2 : ℝ) * ‖hv.analysisCLM u‖ ^ 2 - ⟪f, u⟫_ℝ := by
  rw [frameEnergy_apply, hv.inner_frameCLM_left, real_inner_self_eq_norm_sq]

/-- Connection between `frameEnergy` and `ContinuousLinearMap.dirichletEnergy` of `frameBilin`. -/
theorem frameEnergy_eq_dirichletEnergy {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {v : J → H} {B : ℝ}
    (hv : IsBesselFamily ℝ v B) (f u : H) :
    frameEnergy hv f u =
      (frameBilin hv).dirichletEnergy (InnerProductSpace.toDual ℝ H f) u :=
  operatorEnergy_eq_dirichletEnergy hv.frameCLM f u

/-- Continuity of `u ↦ frameEnergy hv f u` on `H`. -/
theorem continuous_frameEnergy {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {v : J → H} {B : ℝ} (hv : IsBesselFamily ℝ v B) (f : H) :
    Continuous (frameEnergy hv f) := by
  have heq : frameEnergy hv f =
      fun u : H ↦ (1 / 2 : ℝ) * ⟪hv.frameCLM u, u⟫_ℝ - ⟪f, u⟫_ℝ :=
    funext (frameEnergy_apply hv f)
  rw [heq]
  exact (continuous_const.mul (Continuous.inner hv.frameCLM.continuous continuous_id)).sub
    (Continuous.inner continuous_const continuous_id)

/-- Theorem 2.5(a), existence and uniqueness: for a Hilbert frame `v` with frame operator `S`
and any `f : H`, `w = S⁻¹ f` is the unique vector satisfying `⟪S w, u⟫_ℝ = ⟪f, u⟫_ℝ` for all
`u : H`. -/
theorem laxMilgram_frame_existsUnique {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {v : J → H} {A B : ℝ}
    (hf : IsHilbertFrame ℝ v A B) (f : H) :
    ∃! w : H, ∀ u : H, ⟪hf.isBesselFamily.frameCLM w, u⟫_ℝ = ⟪f, u⟫_ℝ := by
  refine ⟨hf.frameEquiv.symm f, fun u ↦ ?_, fun w hw ↦ ?_⟩
  · rw [hf.frameCLM_frameEquiv_symm]
  · have hclm : hf.isBesselFamily.frameCLM w = f := ext_inner_right ℝ hw
    rw [← hclm, hf.frameEquiv_symm_frameCLM]

/-- Theorem 2.5(a), global minimizer characterization: `w` minimizes `frameEnergy hv f` on `H`
if and only if `w = hf.frameEquiv.symm f`. -/
theorem laxMilgram_frame_min_iff {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {v : J → H} {A B : ℝ}
    (hf : IsHilbertFrame ℝ v A B) (f w : H) :
    (∀ u : H, frameEnergy hf.isBesselFamily f w ≤ frameEnergy hf.isBesselFamily f u) ↔
      w = hf.frameEquiv.symm f := by
  let a := frameBilin hf.isBesselFamily
  have ha : IsCoercive a := isCoercive_frameBilin hf
  have hSymm : ∀ x y : H, a x y = a y x := frameBilin_symm hf.isBesselFamily
  let L := InnerProductSpace.toDual ℝ H f
  have hsol : ha.solutionOfFunctional L = hf.frameEquiv.symm f := by
    refine (laxMilgram_frame_existsUnique hf f).unique (fun u ↦ ?_) (fun u ↦ ?_)
    · have h1 := ha.apply_solutionOfFunctional_eq L u
      simpa only [a, L, frameBilin_apply, InnerProductSpace.toDual_apply_apply] using h1
    · rw [hf.frameCLM_frameEquiv_symm]
  have h_iff := laxMilgram_eq_iff_forall_dirichletEnergy_le ha hSymm L w
  simp_rw [frameEnergy_eq_dirichletEnergy]
  rwa [hsol] at h_iff

/-- Theorem 2.5(a), least-element formulation: `frameEnergy hv f (hf.frameEquiv.symm f)` is the
least value of `frameEnergy hv f` on `H`. -/
theorem laxMilgram_frame_isLeast {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {v : J → H} {A B : ℝ}
    (hf : IsHilbertFrame ℝ v A B) (f : H) :
    IsLeast (Set.range (frameEnergy hf.isBesselFamily f))
      (frameEnergy hf.isBesselFamily f (hf.frameEquiv.symm f)) := by
  refine ⟨⟨hf.frameEquiv.symm f, rfl⟩, ?_⟩
  rintro _ ⟨u, rfl⟩
  exact ((laxMilgram_frame_min_iff hf f (hf.frameEquiv.symm f)).mpr rfl) u

/-- Theorem 2.5(b), compressed frame operator equivalence: for an orthogonal projection `P` and a
Hilbert frame `v`, the compressed frame operator `x ↦ P (S x)` is a continuous linear equivalence
`LinearMap.range P.toLinearMap ≃L[ℝ] LinearMap.range P.toLinearMap`. -/
@[expose] def compressedFrameEquiv {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P : H →L[ℝ] H} {v : J → H} {A B : ℝ}
    (hP : IsStarProjection P) (hf : IsHilbertFrame ℝ v A B) :
    LinearMap.range P.toLinearMap ≃L[ℝ] LinearMap.range P.toLinearMap :=
  compressedOperatorEquiv hP (isCoerciveOperator_frameCLM hf)

/-- Definitional unfolding of `compressedFrameEquiv`. -/
theorem compressedFrameEquiv_def {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P : H →L[ℝ] H} {v : J → H} {A B : ℝ}
    (hP : IsStarProjection P) (hf : IsHilbertFrame ℝ v A B) :
    compressedFrameEquiv hP hf = compressedOperatorEquiv hP (isCoerciveOperator_frameCLM hf) :=
  rfl

/-- Pointwise evaluation `(compressedFrameEquiv hP hf x : H) = P (hf.isBesselFamily.frameCLM x.1)`.
-/
@[simp, grind =]
theorem coe_compressedFrameEquiv_apply {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P : H →L[ℝ] H} {v : J → H} {A B : ℝ}
    (hP : IsStarProjection P) (hf : IsHilbertFrame ℝ v A B)
    (x : LinearMap.range P.toLinearMap) :
    (compressedFrameEquiv hP hf x : H) = P (hf.isBesselFamily.frameCLM x.1) :=
  rfl

/-- Theorem 2.5(b), subspace variational characterization of `(compressedFrameEquiv hP hf).symm`
applied to `P f`. -/
theorem compressedFrameEquiv_symm_eq_subspace_sol {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P : H →L[ℝ] H} {v : J → H} {A B : ℝ}
    (hP : IsStarProjection P) (hf : IsHilbertFrame ℝ v A B) (f : H) :
    let w : H :=
      ((compressedFrameEquiv hP hf).symm
        ⟨P f, LinearMap.mem_range_self P.toLinearMap f⟩ : H)
    (w ∈ LinearMap.range P.toLinearMap ∧
      ∀ u ∈ LinearMap.range P.toLinearMap, ⟪hf.isBesselFamily.frameCLM w, u⟫_ℝ = ⟪f, u⟫_ℝ) ∧
      ∀ z : H,
        (z ∈ LinearMap.range P.toLinearMap ∧
          ∀ u ∈ LinearMap.range P.toLinearMap,
            ⟪hf.isBesselFamily.frameCLM z, u⟫_ℝ = ⟪f, u⟫_ℝ) ↔ z = w :=
  compressedOperatorEquiv_symm_eq_subspace_sol hP (isCoerciveOperator_frameCLM hf) f

/-- Theorem 2.5(b), compressed-subspace minimizer characterization: `w ∈ LinearMap.range P`
minimizes `frameEnergy hv f` on `LinearMap.range P` if and only if
`w = (compressedFrameEquiv hP hf).symm ⟨P f, _⟩`. -/
theorem compressedFrameEquiv_symm_min_iff {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P : H →L[ℝ] H} {v : J → H} {A B : ℝ}
    (hP : IsStarProjection P) (hf : IsHilbertFrame ℝ v A B) (f w : H) :
    (w ∈ LinearMap.range P.toLinearMap ∧
      ∀ u ∈ LinearMap.range P.toLinearMap,
        frameEnergy hf.isBesselFamily f w ≤ frameEnergy hf.isBesselFamily f u) ↔
      w = ((compressedFrameEquiv hP hf).symm
        ⟨P f, LinearMap.mem_range_self P.toLinearMap f⟩ : H) :=
  compressedOperatorEquiv_symm_min_iff hP (isCoerciveOperator_frameCLM hf)
    (isSelfAdjoint_frameCLM hf.isBesselFamily) f w

/-- Theorem 2.5(b), least-element formulation on `LinearMap.range P.toLinearMap`. -/
theorem compressedFrameEquiv_symm_isLeast {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P : H →L[ℝ] H} {v : J → H} {A B : ℝ}
    (hP : IsStarProjection P) (hf : IsHilbertFrame ℝ v A B) (f : H) :
    let w : H :=
      ((compressedFrameEquiv hP hf).symm
        ⟨P f, LinearMap.mem_range_self P.toLinearMap f⟩ : H)
    IsLeast (frameEnergy hf.isBesselFamily f '' (LinearMap.range P.toLinearMap : Set H))
      (frameEnergy hf.isBesselFamily f w) := by
  let w : H :=
    ((compressedFrameEquiv hP hf).symm
      ⟨P f, LinearMap.mem_range_self P.toLinearMap f⟩ : H)
  have hw := (compressedFrameEquiv_symm_min_iff hP hf f w).mpr rfl
  refine ⟨⟨w, hw.1, rfl⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact hw.2 u hu

end LaxMilgramForFrames

/-! ### Section 3: Minimum Frame Energy Bounds and Scalable Frame Characterizations -/

section FrameEnergyBoundsAndParseval

private lemma frameCLM_eq_of_isBesselFamily_local {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {v : J → H} {B₁ B₂ : ℝ}
    (hv₁ : IsBesselFamily ℝ v B₁) (hv₂ : IsBesselFamily ℝ v B₂) :
    hv₁.frameCLM = hv₂.frameCLM := by
  have ha : hv₁.analysisCLM = hv₂.analysisCLM := by
    ext x j
    simp [IsBesselFamily.analysisCLM_apply]
  simp only [IsBesselFamily.frameCLM_def, IsBesselFamily.synthesisCLM_def, ha]

private lemma frameEnergy_eq_of_isBesselFamily_local {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {v : J → H} {B₁ B₂ : ℝ}
    (hv₁ : IsBesselFamily ℝ v B₁) (hv₂ : IsBesselFamily ℝ v B₂) (f : H) :
    frameEnergy hv₁ f = frameEnergy hv₂ f := by
  ext u
  simp only [frameEnergy_apply, frameCLM_eq_of_isBesselFamily_local hv₁ hv₂]

private lemma isParsevalFrame_of_forall_isLeast_frameEnergy {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {v : J → H} {B : ℝ}
    (hv : IsBesselFamily ℝ v B)
    (hleast : ∀ f : H, IsLeast (Set.range (frameEnergy hv f)) (-(1 / 2 : ℝ) * ‖f‖ ^ 2)) :
    IsParsevalFrame ℝ v := by
  have hge : ∀ x : H, ‖x‖ ^ 2 ≤ ⟪hv.frameCLM x, x⟫_ℝ := by
    intro x
    have hle : -(1 / 2 : ℝ) * ‖x‖ ^ 2 ≤ frameEnergy hv x x := (hleast x).2 ⟨x, rfl⟩
    rw [frameEnergy_apply, real_inner_self_eq_norm_sq] at hle
    linarith
  refine (isParsevalFrame_iff_forall_norm_analysisCLM_sq hv).mpr fun f ↦ ?_
  obtain ⟨u, hu⟩ := (hleast f).1
  rw [frameEnergy_apply] at hu
  have hS : ⟪hv.frameCLM u, u⟫_ℝ + ‖f‖ ^ 2 = 2 * ⟪f, u⟫_ℝ := by linarith
  have hu_le : ‖u‖ ^ 2 ≤ ⟪hv.frameCLM u, u⟫_ℝ := hge u
  have hdiff_sq : ‖u - f‖ ^ 2 ≤ 0 := by
    have hexp : ‖u - f‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪f, u⟫_ℝ + ‖f‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm u f]
    linarith
  have huf : u = f := by
    have h0 : ‖u - f‖ ^ 2 = 0 := le_antisymm hdiff_sq (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  subst huf
  rw [real_inner_self_eq_norm_sq] at hS
  have hinner_eq : ⟪hv.frameCLM u, u⟫_ℝ = ‖u‖ ^ 2 := by linarith
  rw [← real_inner_self_eq_norm_sq, ← hv.inner_frameCLM_left, hinner_eq]

private lemma isParsevalFrame_iff_forall_sandwich_frameEnergy {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {v : J → H} {B : ℝ}
    (hv : IsBesselFamily ℝ v B) :
    IsParsevalFrame ℝ v ↔ ∀ u f : H,
      -(1 / 2 : ℝ) * ‖f‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖hv.analysisCLM u‖ ^ 2 - ⟪f, u⟫_ℝ ∧
        (1 / 2 : ℝ) * ‖hv.analysisCLM u‖ ^ 2 - ⟪f, u⟫_ℝ ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 - ⟪f, u⟫_ℝ := by
  rw [isParsevalFrame_iff_forall_norm_analysisCLM_sq hv]
  refine ⟨fun hnorm u f ↦ ?_, fun hsand f ↦ ?_⟩
  · rw [hnorm u]
    refine ⟨?_, le_rfl⟩
    have hsq : 0 ≤ (1 / 2 : ℝ) * ‖u - f‖ ^ 2 := by positivity
    have hexp : ‖u - f‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪f, u⟫_ℝ + ‖f‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm u f]
    linarith
  · obtain ⟨h1, h2⟩ := hsand f f
    rw [real_inner_self_eq_norm_sq] at h1 h2
    linarith

/-- Theorem 3.1(a): for an `(A, B)`-Hilbert frame `v` and any `f : H`, the minimum frame energy
satisfies `-(‖f‖ ^ 2 / (2 * A)) ≤ J(S⁻¹ f) ≤ -(‖f‖ ^ 2 / (2 * B))`. -/
theorem frameEnergy_min_bounds {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {v : J → H} {A B : ℝ}
    (hf : IsHilbertFrame ℝ v A B) (f : H) :
    -(‖f‖ ^ 2 / (2 * A)) ≤ frameEnergy hf.isBesselFamily f (hf.frameEquiv.symm f) ∧
      frameEnergy hf.isBesselFamily f (hf.frameEquiv.symm f) ≤ -(‖f‖ ^ 2 / (2 * B)) := by
  obtain ⟨hA, hAB, _⟩ := isHilbertFrame_iff.mp hf
  have hB : 0 < B := lt_of_lt_of_le hA hAB
  refine ⟨?_, ?_⟩
  · set w : H := hf.frameEquiv.symm f
    have hlow : A * ‖w‖ ^ 2 ≤ ⟪hf.isBesselFamily.frameCLM w, w⟫_ℝ :=
      (frame_inner_eq_tsum_and_bounds hf w).1
    have hcs : ⟪f, w⟫_ℝ ≤ ‖f‖ * ‖w‖ := real_inner_le_norm f w
    have hquad : (1 / 2 : ℝ) * (A * ‖w‖ ^ 2) - ‖f‖ * ‖w‖ =
        (A / 2) * (‖w‖ - ‖f‖ / A) ^ 2 - ‖f‖ ^ 2 / (2 * A) := by
      have hAne : A ≠ 0 := hA.ne'
      field_simp
      ring
    have hsq : 0 ≤ (A / 2) * (‖w‖ - ‖f‖ / A) ^ 2 :=
      mul_nonneg (half_pos hA).le (sq_nonneg _)
    rw [frameEnergy_apply]
    linarith
  · let u₀ : H := (1 / B) • f
    have hmin : frameEnergy hf.isBesselFamily f (hf.frameEquiv.symm f) ≤
        frameEnergy hf.isBesselFamily f u₀ :=
      ((laxMilgram_frame_min_iff hf f (hf.frameEquiv.symm f)).mpr rfl) u₀
    have hupp : ⟪hf.isBesselFamily.frameCLM u₀, u₀⟫_ℝ ≤ B * ‖u₀‖ ^ 2 := by
      have hb := frame_inner_eq_tsum_and_bounds hf u₀
      linarith [hb.2.1, hb.2.2.1, hb.2.2.2]
    have hu₀_norm : ‖u₀‖ ^ 2 = (1 / B) ^ 2 * ‖f‖ ^ 2 := by
      dsimp only [u₀]
      rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hB.le), mul_pow]
    have hu₀_inner : ⟪f, u₀⟫_ℝ = (1 / B) * ‖f‖ ^ 2 := by
      dsimp only [u₀]
      rw [inner_smul_right, real_inner_self_eq_norm_sq]
    rw [hu₀_norm] at hupp
    have hval : (1 / 2 : ℝ) * (B * ((1 / B) ^ 2 * ‖f‖ ^ 2)) - (1 / B) * ‖f‖ ^ 2 =
        -(‖f‖ ^ 2 / (2 * B)) := by
      have hBne : B ≠ 0 := hB.ne'
      field_simp
      ring
    rw [frameEnergy_apply, frameEnergy_apply, hu₀_inner] at hmin
    exact hmin.trans (by linarith)

/-- Global infimum `sInf (Set.range (frameEnergy hf.isBesselFamily f))` equals the minimum value
at `hf.frameEquiv.symm f`. -/
theorem frameEnergy_sInf_range_eq {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {v : J → H} {A B : ℝ}
    (hf : IsHilbertFrame ℝ v A B) (f : H) :
    sInf (Set.range (frameEnergy hf.isBesselFamily f)) =
      frameEnergy hf.isBesselFamily f (hf.frameEquiv.symm f) :=
  (laxMilgram_frame_isLeast hf f).csInf_eq

/-- Radial-sphere infimum decomposition (via Lemma 2.4) for `frameEnergy hf.isBesselFamily f` on a
nontrivial real Hilbert space. -/
theorem frameEnergy_sInf_pos_sphereInf_eq {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] {v : J → H} {A B : ℝ}
    (hf : IsHilbertFrame ℝ v A B) (f : H) :
    frameEnergy hf.isBesselFamily f (hf.frameEquiv.symm f) =
      sInf (sphereInf (frameEnergy hf.isBesselFamily f) '' Set.Ioi 0) :=
  min_eq_sInf_pos_sphereInf_of_continuous (continuous_frameEnergy hf.isBesselFamily f)
    ((laxMilgram_frame_min_iff hf f (hf.frameEquiv.symm f)).mpr rfl)

/-- Theorem 3.1(a) in global-infimum and radial-sphere-infimum forms. -/
theorem frameEnergy_sInf_bounds {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {v : J → H} {A B : ℝ}
    (hf : IsHilbertFrame ℝ v A B) (f : H) :
    (-(‖f‖ ^ 2 / (2 * A)) ≤ sInf (Set.range (frameEnergy hf.isBesselFamily f)) ∧
      sInf (Set.range (frameEnergy hf.isBesselFamily f)) ≤ -(‖f‖ ^ 2 / (2 * B))) ∧
    (∀ [Nontrivial H],
      -(‖f‖ ^ 2 / (2 * A)) ≤ sInf (sphereInf (frameEnergy hf.isBesselFamily f) '' Set.Ioi 0) ∧
      sInf (sphereInf (frameEnergy hf.isBesselFamily f) '' Set.Ioi 0) ≤ -(‖f‖ ^ 2 / (2 * B))) := by
  refine ⟨?_, ?_⟩
  · rw [frameEnergy_sInf_range_eq hf f]
    exact frameEnergy_min_bounds hf f
  · intro _
    rw [← frameEnergy_sInf_pos_sphereInf_eq hf f]
    exact frameEnergy_min_bounds hf f

/-- Theorem 3.1(b), least-element characterization: a Hilbert frame `v` is a Parseval frame if and
only if `-(1 / 2) * ‖f‖ ^ 2` is the least value of `frameEnergy hf.isBesselFamily f` for every
`f : H`. -/
theorem isParsevalFrame_iff_forall_isLeast_frameEnergy {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {v : J → H} {A B : ℝ}
    (hf : IsHilbertFrame ℝ v A B) :
    IsParsevalFrame ℝ v ↔ ∀ f : H,
      IsLeast (Set.range (frameEnergy hf.isBesselFamily f)) (-(1 / 2 : ℝ) * ‖f‖ ^ 2) := by
  refine ⟨fun hp f ↦ ?_, isParsevalFrame_of_forall_isLeast_frameEnergy hf.isBesselFamily⟩
  have hp1 : IsHilbertFrame ℝ v 1 1 := isParsevalFrame_iff.mp hp
  have hfun : frameEnergy hf.isBesselFamily f = frameEnergy hp1.isBesselFamily f :=
    frameEnergy_eq_of_isBesselFamily_local hf.isBesselFamily hp1.isBesselFamily f
  have hbounds := frameEnergy_min_bounds hp1 f
  have hval : frameEnergy hp1.isBesselFamily f (hp1.frameEquiv.symm f) =
      -(1 / 2 : ℝ) * ‖f‖ ^ 2 := by
    linarith [hbounds.1, hbounds.2]
  rw [hfun, ← hval]
  exact laxMilgram_frame_isLeast hp1 f

/-- Theorem 3.1(b), minimum-value characterization: a Hilbert frame `v` is a Parseval frame if and
only if `frameEnergy hf.isBesselFamily f (hf.frameEquiv.symm f) = -(1 / 2) * ‖f‖ ^ 2` for every
`f : H`. -/
theorem isParsevalFrame_iff_forall_min_frameEnergy {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {v : J → H} {A B : ℝ}
    (hf : IsHilbertFrame ℝ v A B) :
    IsParsevalFrame ℝ v ↔ ∀ f : H,
      frameEnergy hf.isBesselFamily f (hf.frameEquiv.symm f) = -(1 / 2 : ℝ) * ‖f‖ ^ 2 := by
  rw [isParsevalFrame_iff_forall_isLeast_frameEnergy hf]
  refine ⟨fun h f ↦ ((h f).unique (laxMilgram_frame_isLeast hf f)).symm, fun h f ↦ ?_⟩
  rw [← h f]
  exact laxMilgram_frame_isLeast hf f

end FrameEnergyBoundsAndParseval

/-! ### Corollaries 3.2 and 3.3: Scalable and Piecewise Scalable Frame Characterizations -/

section ScalableEnergyCharacterizations

private lemma scaledEnergy_eq_frameEnergy {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {v : J → H} {B : ℝ}
    (hv : IsBesselFamily ℝ v B) (c : lp (fun _ : J ↦ ℝ) ⊤) (f u : H) :
    (1 / 2 : ℝ) * ‖diagL2 c (hv.analysisCLM u)‖ ^ 2 - ⟪f, u⟫_ℝ =
      frameEnergy (isBesselFamily_scaledFamily hv c) f u := by
  rw [frameEnergy_eq_half_norm_analysisCLM_sq_sub, analysisCLM_scaledFamily]
  rfl

private lemma piecewiseEnergy_eq_frameEnergy_of_ortho {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P : H →L[ℝ] H} {v : J → H} {B : ℝ}
    (hP : IsStarProjection P) (hv : IsBesselFamily ℝ v B) (a b : lp (fun _ : J ↦ ℝ) ⊤)
    (horth : ∀ u w : H, ⟪diagL2 a (hv.analysisCLM (P u)),
      diagL2 b (hv.analysisCLM ((ContinuousLinearMap.id ℝ H - P) w))⟫_ℝ = 0)
    (f u : H) :
    (1 / 2 : ℝ) * (‖diagL2 a (hv.analysisCLM (P u))‖ ^ 2 +
      ‖diagL2 b (hv.analysisCLM ((ContinuousLinearMap.id ℝ H - P) u))‖ ^ 2) - ⟪f, u⟫_ℝ =
      frameEnergy (isBesselFamily_piecewiseScaledFamily hP hv a b) f u := by
  rw [frameEnergy_eq_half_norm_analysisCLM_sq_sub]
  have hana : (isBesselFamily_piecewiseScaledFamily hP hv a b).analysisCLM u =
      diagL2 a (hv.analysisCLM (P u)) +
        diagL2 b (hv.analysisCLM ((ContinuousLinearMap.id ℝ H - P) u)) :=
    DFunLike.congr_fun (analysisCLM_piecewiseScaledFamily hP hv a b) u
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (horth u u)
  simp only [← sq] at hpyth
  rw [hana, hpyth]

/-- Corollary 3.2(a) (`\eqref{a3}`): a Hilbert frame `v` is scalable if and only if there exists
`c : ℓ^∞(J, ℝ)` such that `-(1 / 2) * ‖f‖ ^ 2` is the least value of
`u ↦ (1 / 2) * ‖D_c T^* u‖ ^ 2 - ⟪f, u⟫_ℝ` for every `f : H`. -/
theorem isScalableFrame_iff_forall_isLeast_scaledEnergy {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {v : J → H} {A B : ℝ}
    (hf : IsHilbertFrame ℝ v A B) :
    IsScalableFrame v ↔ ∃ c : lp (fun _ : J ↦ ℝ) ⊤, ∀ f : H,
      IsLeast (Set.range (fun u ↦
        (1 / 2 : ℝ) * ‖diagL2 c (hf.isBesselFamily.analysisCLM u)‖ ^ 2 - ⟪f, u⟫_ℝ))
        (-(1 / 2 : ℝ) * ‖f‖ ^ 2) := by
  rw [isScalableFrame_iff]
  refine ⟨fun ⟨_, c, hp⟩ ↦ ⟨c, fun f ↦ ?_⟩, fun ⟨c, hc⟩ ↦ ⟨⟨A, B, hf⟩, c, ?_⟩⟩
  · have hp1 := isParsevalFrame_iff.mp hp
    have hfn : (fun u ↦
        (1 / 2 : ℝ) * ‖diagL2 c (hf.isBesselFamily.analysisCLM u)‖ ^ 2 - ⟪f, u⟫_ℝ) =
        frameEnergy hp1.isBesselFamily f :=
      (funext (scaledEnergy_eq_frameEnergy hf.isBesselFamily c f)).trans
        (frameEnergy_eq_of_isBesselFamily_local _ hp1.isBesselFamily f)
    rw [hfn]
    exact (isParsevalFrame_iff_forall_isLeast_frameEnergy hp1).mp hp f
  · refine isParsevalFrame_of_forall_isLeast_frameEnergy
      (isBesselFamily_scaledFamily hf.isBesselFamily c) fun f ↦ ?_
    have hfn : frameEnergy (isBesselFamily_scaledFamily hf.isBesselFamily c) f =
        fun u ↦ (1 / 2 : ℝ) * ‖diagL2 c (hf.isBesselFamily.analysisCLM u)‖ ^ 2 - ⟪f, u⟫_ℝ :=
      funext fun u ↦ (scaledEnergy_eq_frameEnergy hf.isBesselFamily c f u).symm
    rw [hfn]
    exact hc f

/-- Corollary 3.2(b) (`\eqref{a2}`, `\eqref{a1}`): for an orthogonal projection `P` and a Hilbert
frame `v`, `v` is piecewise scalable with projection `P` if and only if there exist
`a, b : ℓ^∞(J, ℝ)` satisfying the cross-orthogonality condition `\eqref{a2}` and the energy
minimization condition `\eqref{a1}` for every `f : H`. -/
theorem isPiecewiseScalableWith_iff_forall_isLeast_energy {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P : H →L[ℝ] H} {v : J → H} {A B : ℝ}
    (hP : IsStarProjection P) (hf : IsHilbertFrame ℝ v A B) :
    IsPiecewiseScalableWith P v ↔ ∃ a b : lp (fun _ : J ↦ ℝ) ⊤,
      (∀ u w : H, ⟪diagL2 a (hf.isBesselFamily.analysisCLM (P u)),
        diagL2 b (hf.isBesselFamily.analysisCLM ((ContinuousLinearMap.id ℝ H - P) w))⟫_ℝ = 0) ∧
      ∀ f : H, IsLeast (Set.range (fun u ↦
        (1 / 2 : ℝ) * (‖diagL2 a (hf.isBesselFamily.analysisCLM (P u))‖ ^ 2 +
          ‖diagL2 b (hf.isBesselFamily.analysisCLM ((ContinuousLinearMap.id ℝ H - P) u))‖ ^ 2) -
          ⟪f, u⟫_ℝ)) (-(1 / 2 : ℝ) * ‖f‖ ^ 2) := by
  rw [isPiecewiseScalableWith_iff]
  refine ⟨fun ⟨_, _, a, b, hp⟩ ↦ ?_, fun ⟨a, b, horth, hleast⟩ ↦ ⟨hP, ⟨A, B, hf⟩, a, b, ?_⟩⟩
  · have horth := (isParsevalFrame_piecewiseScaledFamily_iff hP hf.isBesselFamily a b).mp hp |>.1
    have hp1 := isParsevalFrame_iff.mp hp
    refine ⟨a, b, horth, fun f ↦ ?_⟩
    have hfn : (fun u ↦
        (1 / 2 : ℝ) * (‖diagL2 a (hf.isBesselFamily.analysisCLM (P u))‖ ^ 2 +
          ‖diagL2 b (hf.isBesselFamily.analysisCLM ((ContinuousLinearMap.id ℝ H - P) u))‖ ^ 2) -
          ⟪f, u⟫_ℝ) =
        frameEnergy hp1.isBesselFamily f :=
      (funext (piecewiseEnergy_eq_frameEnergy_of_ortho hP hf.isBesselFamily a b horth f)).trans
        (frameEnergy_eq_of_isBesselFamily_local _ hp1.isBesselFamily f)
    rw [hfn]
    exact (isParsevalFrame_iff_forall_isLeast_frameEnergy hp1).mp hp f
  · refine isParsevalFrame_of_forall_isLeast_frameEnergy
      (isBesselFamily_piecewiseScaledFamily hP hf.isBesselFamily a b) fun f ↦ ?_
    have hfn : frameEnergy (isBesselFamily_piecewiseScaledFamily hP hf.isBesselFamily a b) f =
        fun u ↦ (1 / 2 : ℝ) * (‖diagL2 a (hf.isBesselFamily.analysisCLM (P u))‖ ^ 2 +
          ‖diagL2 b (hf.isBesselFamily.analysisCLM ((ContinuousLinearMap.id ℝ H - P) u))‖ ^ 2) -
          ⟪f, u⟫_ℝ :=
      funext fun u ↦
        (piecewiseEnergy_eq_frameEnergy_of_ortho hP hf.isBesselFamily a b horth f u).symm
    rw [hfn]
    exact hleast f

/-- Corollary 3.3(a) (`\eqref{newi}`): a Hilbert frame `v` is scalable if and only if there exists
`c : ℓ^∞(J, ℝ)` such that `-(1 / 2) * ‖f‖ ^ 2 ≤ (1 / 2) * ‖D_c T^* u‖ ^ 2 - ⟪f, u⟫_ℝ ≤
(1 / 2) * ‖u‖ ^ 2 - ⟪f, u⟫_ℝ` for all `u, f : H`. -/
theorem isScalableFrame_iff_forall_sandwich_ineq {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {v : J → H} {A B : ℝ}
    (hf : IsHilbertFrame ℝ v A B) :
    IsScalableFrame v ↔ ∃ c : lp (fun _ : J ↦ ℝ) ⊤, ∀ u f : H,
      -(1 / 2 : ℝ) * ‖f‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖diagL2 c (hf.isBesselFamily.analysisCLM u)‖ ^ 2 - ⟪f, u⟫_ℝ ∧
      (1 / 2 : ℝ) * ‖diagL2 c (hf.isBesselFamily.analysisCLM u)‖ ^ 2 - ⟪f, u⟫_ℝ ≤
        (1 / 2 : ℝ) * ‖u‖ ^ 2 - ⟪f, u⟫_ℝ := by
  rw [isScalableFrame_iff]
  refine ⟨fun ⟨_, c, hp⟩ ↦ ⟨c, fun u f ↦ ?_⟩, fun ⟨c, hc⟩ ↦ ⟨⟨A, B, hf⟩, c, ?_⟩⟩
  · have h0 := (isParsevalFrame_iff_forall_sandwich_frameEnergy
      (isBesselFamily_scaledFamily hf.isBesselFamily c)).mp hp u f
    have hana : (isBesselFamily_scaledFamily hf.isBesselFamily c).analysisCLM u =
        diagL2 c (hf.isBesselFamily.analysisCLM u) :=
      DFunLike.congr_fun (analysisCLM_scaledFamily hf.isBesselFamily c) u
    rwa [hana] at h0
  · refine (isParsevalFrame_iff_forall_sandwich_frameEnergy
      (isBesselFamily_scaledFamily hf.isBesselFamily c)).mpr fun u f ↦ ?_
    have hana : (isBesselFamily_scaledFamily hf.isBesselFamily c).analysisCLM u =
        diagL2 c (hf.isBesselFamily.analysisCLM u) :=
      DFunLike.congr_fun (analysisCLM_scaledFamily hf.isBesselFamily c) u
    rw [hana]
    exact hc u f

/-- Corollary 3.3(b) (`\eqref{newii}`): for an orthogonal projection `P` and a Hilbert frame `v`,
`v` is piecewise scalable with projection `P` if and only if there exist `a, b : ℓ^∞(J, ℝ)`
satisfying the cross-orthogonality condition `\eqref{a2}` and the two-sided inequality
`\eqref{newii}` for all `u, f : H`. -/
theorem isPiecewiseScalableWith_iff_forall_sandwich_ineq {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P : H →L[ℝ] H} {v : J → H} {A B : ℝ}
    (hP : IsStarProjection P) (hf : IsHilbertFrame ℝ v A B) :
    IsPiecewiseScalableWith P v ↔ ∃ a b : lp (fun _ : J ↦ ℝ) ⊤,
      (∀ u w : H, ⟪diagL2 a (hf.isBesselFamily.analysisCLM (P u)),
        diagL2 b (hf.isBesselFamily.analysisCLM ((ContinuousLinearMap.id ℝ H - P) w))⟫_ℝ = 0) ∧
      ∀ u f : H,
        -(1 / 2 : ℝ) * ‖f‖ ^ 2 ≤
          (1 / 2 : ℝ) * (‖diagL2 a (hf.isBesselFamily.analysisCLM (P u))‖ ^ 2 +
            ‖diagL2 b (hf.isBesselFamily.analysisCLM ((ContinuousLinearMap.id ℝ H - P) u))‖ ^ 2) -
            ⟪f, u⟫_ℝ ∧
        (1 / 2 : ℝ) * (‖diagL2 a (hf.isBesselFamily.analysisCLM (P u))‖ ^ 2 +
          ‖diagL2 b (hf.isBesselFamily.analysisCLM ((ContinuousLinearMap.id ℝ H - P) u))‖ ^ 2) -
          ⟪f, u⟫_ℝ ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 - ⟪f, u⟫_ℝ := by
  rw [isPiecewiseScalableWith_iff]
  refine ⟨fun ⟨_, _, a, b, hp⟩ ↦ ?_, fun ⟨a, b, horth, hsand⟩ ↦ ⟨hP, ⟨A, B, hf⟩, a, b, ?_⟩⟩
  · have horth := (isParsevalFrame_piecewiseScaledFamily_iff hP hf.isBesselFamily a b).mp hp |>.1
    refine ⟨a, b, horth, fun u f ↦ ?_⟩
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (horth u u)
    simp only [← sq] at hpyth
    have hana : (isBesselFamily_piecewiseScaledFamily hP hf.isBesselFamily a b).analysisCLM u =
        diagL2 a (hf.isBesselFamily.analysisCLM (P u)) +
          diagL2 b (hf.isBesselFamily.analysisCLM ((ContinuousLinearMap.id ℝ H - P) u)) :=
      DFunLike.congr_fun (analysisCLM_piecewiseScaledFamily hP hf.isBesselFamily a b) u
    have h0 := (isParsevalFrame_iff_forall_sandwich_frameEnergy
      (isBesselFamily_piecewiseScaledFamily hP hf.isBesselFamily a b)).mp hp u f
    rw [hana, hpyth] at h0
    exact h0
  · refine (isParsevalFrame_iff_forall_sandwich_frameEnergy
      (isBesselFamily_piecewiseScaledFamily hP hf.isBesselFamily a b)).mpr fun u f ↦ ?_
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (horth u u)
    simp only [← sq] at hpyth
    have hana : (isBesselFamily_piecewiseScaledFamily hP hf.isBesselFamily a b).analysisCLM u =
        diagL2 a (hf.isBesselFamily.analysisCLM (P u)) +
          diagL2 b (hf.isBesselFamily.analysisCLM ((ContinuousLinearMap.id ℝ H - P) u)) :=
      DFunLike.congr_fun (analysisCLM_piecewiseScaledFamily hP hf.isBesselFamily a b) u
    rw [hana, hpyth]
    exact hsand u f

end ScalableEnergyCharacterizations

/-! ### Concrete Non-Vacuity Witness on `realMercedesBenzFrame` -/

section MercedesBenzWitness

private lemma isStarProjection_id_euclideanFinTwo :
    IsStarProjection (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) :=
  ⟨IsIdempotentElem.one, ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun _ _ ↦ rfl⟩

/-- Instantiation of Theorem 3.1(a) (`frameEnergy_min_bounds`) on `realMercedesBenzFrame` with
`A = B = 3 / 2`, showing the minimum frame energy equals `-(‖f‖ ^ 2 / 3)` for every
`f : EuclideanSpace ℝ (Fin 2)`. -/
theorem frameEnergy_min_bounds_realMercedesBenzFrame (f : EuclideanSpace ℝ (Fin 2)) :
    let hf := isTightFrame_iff.mp isTightFrame_realMercedesBenzFrame;
    -(‖f‖ ^ 2 / (2 * (3 / 2))) ≤ frameEnergy hf.isBesselFamily f (hf.frameEquiv.symm f) ∧
      frameEnergy hf.isBesselFamily f (hf.frameEquiv.symm f) ≤ -(‖f‖ ^ 2 / (2 * (3 / 2))) ∧
      frameEnergy hf.isBesselFamily f (hf.frameEquiv.symm f) = -(‖f‖ ^ 2 / 3) := by
  intro hf
  have hb := frameEnergy_min_bounds hf f
  set E : ℝ := frameEnergy hf.isBesselFamily f (hf.frameEquiv.symm f)
  have h1 : -(‖f‖ ^ 2 / (2 * (3 / 2))) ≤ E := hb.1
  have h2 : E ≤ -(‖f‖ ^ 2 / (2 * (3 / 2))) := hb.2
  exact ⟨h1, h2, by linarith⟩

/-- Instantiation of Corollaries 3.2(a) and 3.3(a) on `realMercedesBenzFrame`: there exists
`c : ℓ^∞(Fin 3, ℝ)` witnessing both the least-element energy characterization and the two-sided
sandwich inequality. -/
theorem realMercedesBenzFrame_scalable_energy_witness :
    let hf := isTightFrame_iff.mp isTightFrame_realMercedesBenzFrame;
    ∃ c : lp (fun _ : Fin 3 ↦ ℝ) ⊤,
      (∀ f : EuclideanSpace ℝ (Fin 2),
        IsLeast (Set.range (fun u ↦
          (1 / 2 : ℝ) * ‖diagL2 c (hf.isBesselFamily.analysisCLM u)‖ ^ 2 - ⟪f, u⟫_ℝ))
          (-(1 / 2 : ℝ) * ‖f‖ ^ 2)) ∧
      (∀ u f : EuclideanSpace ℝ (Fin 2),
        -(1 / 2 : ℝ) * ‖f‖ ^ 2 ≤
          (1 / 2 : ℝ) * ‖diagL2 c (hf.isBesselFamily.analysisCLM u)‖ ^ 2 - ⟪f, u⟫_ℝ ∧
        (1 / 2 : ℝ) * ‖diagL2 c (hf.isBesselFamily.analysisCLM u)‖ ^ 2 - ⟪f, u⟫_ℝ ≤
          (1 / 2 : ℝ) * ‖u‖ ^ 2 - ⟪f, u⟫_ℝ) := by
  intro hf
  have hs := isScalableFrame_realMercedesBenzFrame
  rw [isScalableFrame_iff] at hs
  obtain ⟨_, c, hp⟩ := hs
  have hp1 := isParsevalFrame_iff.mp hp
  refine ⟨c, fun f ↦ ?_, fun u f ↦ ?_⟩
  · have hfn : (fun u ↦
        (1 / 2 : ℝ) * ‖diagL2 c (hf.isBesselFamily.analysisCLM u)‖ ^ 2 - ⟪f, u⟫_ℝ) =
        frameEnergy hp1.isBesselFamily f :=
      (funext (scaledEnergy_eq_frameEnergy hf.isBesselFamily c f)).trans
        (frameEnergy_eq_of_isBesselFamily_local _ hp1.isBesselFamily f)
    rw [hfn]
    exact (isParsevalFrame_iff_forall_isLeast_frameEnergy hp1).mp hp f
  · have h0 := (isParsevalFrame_iff_forall_sandwich_frameEnergy
      (isBesselFamily_scaledFamily hf.isBesselFamily c)).mp hp u f
    have hana : (isBesselFamily_scaledFamily hf.isBesselFamily c).analysisCLM u =
        diagL2 c (hf.isBesselFamily.analysisCLM u) :=
      DFunLike.congr_fun (analysisCLM_scaledFamily hf.isBesselFamily c) u
    rwa [hana] at h0

/-- Instantiation of Corollaries 3.2(b) and 3.3(b) on `realMercedesBenzFrame` with respect to the
identity orthogonal projection `P = id`. -/
theorem realMercedesBenzFrame_piecewiseScalable_energy_witness :
    let hf := isTightFrame_iff.mp isTightFrame_realMercedesBenzFrame;
    let P := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2));
    ∃ a b : lp (fun _ : Fin 3 ↦ ℝ) ⊤,
      (∀ u w : EuclideanSpace ℝ (Fin 2),
        ⟪diagL2 a (hf.isBesselFamily.analysisCLM (P u)),
          diagL2 b (hf.isBesselFamily.analysisCLM
            ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) - P) w))⟫_ℝ = 0) ∧
      (∀ f : EuclideanSpace ℝ (Fin 2),
        IsLeast (Set.range (fun u ↦
          (1 / 2 : ℝ) * (‖diagL2 a (hf.isBesselFamily.analysisCLM (P u))‖ ^ 2 +
            ‖diagL2 b (hf.isBesselFamily.analysisCLM
              ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) - P) u))‖ ^ 2) -
            ⟪f, u⟫_ℝ)) (-(1 / 2 : ℝ) * ‖f‖ ^ 2)) ∧
      (∀ u f : EuclideanSpace ℝ (Fin 2),
        -(1 / 2 : ℝ) * ‖f‖ ^ 2 ≤
          (1 / 2 : ℝ) * (‖diagL2 a (hf.isBesselFamily.analysisCLM (P u))‖ ^ 2 +
            ‖diagL2 b (hf.isBesselFamily.analysisCLM
              ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) - P) u))‖ ^ 2) -
            ⟪f, u⟫_ℝ ∧
        (1 / 2 : ℝ) * (‖diagL2 a (hf.isBesselFamily.analysisCLM (P u))‖ ^ 2 +
          ‖diagL2 b (hf.isBesselFamily.analysisCLM
            ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) - P) u))‖ ^ 2) -
          ⟪f, u⟫_ℝ ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 - ⟪f, u⟫_ℝ) := by
  intro hf P
  have hs := isScalableFrame_realMercedesBenzFrame
  rw [isScalableFrame_iff] at hs
  obtain ⟨_, c, hp⟩ := hs
  have hp_ab : IsParsevalFrame ℝ
      (piecewiseScaledFamily P c (0 : lp (fun _ : Fin 3 ↦ ℝ) ⊤) realMercedesBenzFrame) := by
    have heq : piecewiseScaledFamily P c (0 : lp (fun _ : Fin 3 ↦ ℝ) ⊤) realMercedesBenzFrame =
        scaledFamily c realMercedesBenzFrame := by
      ext j
      rw [piecewiseScaledFamily_apply, scaledFamily_apply]
      simp [P]
    rwa [heq]
  have horth := (isParsevalFrame_piecewiseScaledFamily_iff isStarProjection_id_euclideanFinTwo
    hf.isBesselFamily c 0).mp hp_ab |>.1
  have hp1 := isParsevalFrame_iff.mp hp_ab
  refine ⟨c, 0, horth, fun f ↦ ?_, fun u f ↦ ?_⟩
  · have hfn : (fun u ↦
        (1 / 2 : ℝ) * (‖diagL2 c (hf.isBesselFamily.analysisCLM (P u))‖ ^ 2 +
          ‖diagL2 (0 : lp (fun _ : Fin 3 ↦ ℝ) ⊤) (hf.isBesselFamily.analysisCLM
            ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) - P) u))‖ ^ 2) -
          ⟪f, u⟫_ℝ) =
        frameEnergy hp1.isBesselFamily f :=
      (funext (piecewiseEnergy_eq_frameEnergy_of_ortho isStarProjection_id_euclideanFinTwo
        hf.isBesselFamily c 0 horth f)).trans
        (frameEnergy_eq_of_isBesselFamily_local _ hp1.isBesselFamily f)
    rw [hfn]
    exact (isParsevalFrame_iff_forall_isLeast_frameEnergy hp1).mp hp_ab f
  · have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (horth u u)
    simp only [← sq] at hpyth
    have hana : (isBesselFamily_piecewiseScaledFamily isStarProjection_id_euclideanFinTwo
        hf.isBesselFamily c 0).analysisCLM u =
        diagL2 c (hf.isBesselFamily.analysisCLM (P u)) +
          diagL2 (0 : lp (fun _ : Fin 3 ↦ ℝ) ⊤) (hf.isBesselFamily.analysisCLM
            ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) - P) u)) :=
      DFunLike.congr_fun (analysisCLM_piecewiseScaledFamily isStarProjection_id_euclideanFinTwo
        hf.isBesselFamily c 0) u
    have h0 := (isParsevalFrame_iff_forall_sandwich_frameEnergy
      (isBesselFamily_piecewiseScaledFamily isStarProjection_id_euclideanFinTwo
        hf.isBesselFamily c 0)).mp hp_ab u f
    rw [hana, hpyth] at h0
    exact h0

end MercedesBenzWitness

end Papers.arxiv_2212_01102
