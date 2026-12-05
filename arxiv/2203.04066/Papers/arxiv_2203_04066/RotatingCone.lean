module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Petitjean, "Chirality in Affine
   Spaces and in Spacetime", arXiv:2203.04066 (v1), https://arxiv.org/abs/2203.04066. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2203_04066.DirectIsometry
public import Papers.arxiv_2203_04066.GalileanSpacetime
public import TauCeti.Analysis.InnerProductSpace.Reflection

/-!
# Rotating Homogeneous Solid Circular Cone in Newton-Cartan Spacetime

Formalization of Section 9 of Michel Petitjean, *Chirality in Affine
Spaces and in Spacetime* (`arXiv:2203.04066v1`), proved under standard Lean axioms.

## Main declarations

- `coneDomain`, `coneDensity`, `reflection_orthogonal_mem_coneDomain_iff`: the solid circular
  cone centered at its center of mass `x_c = 0`, its homogeneous volumetric mass density `ρ`,
  and invariance under spatial reflection across every plane containing the symmetry axis `u`.
- `diagAxisVec`, `coneSampleAxis`, `planeReflection`, `halfTurnAbout`: the `(1, 1, 1)` normal,
  a unit orthogonal symmetry axis `coneSampleAxis`, hyperplane reflection `σ_Π`, and `π`-rotation
  `R_π ∈ galR`.
- `ConeProbe`, `instMulActionFullGalileanGroupConeProbe`, `rotatingConeObject`: probe carrier
  for scalar density, polar linear velocity (`ν = 0`), and axial angular momentum (`η = ω • u`).
- `halfTurn_mul_parityTime_mem_symmetryGroup`, `isIndirect_halfTurn_mul_parityTime`,
  `rotatingCone_isAchiral`, `rotatingCone_isAchiral_diagAxis`, `rotatingCone_isAchiral_sample`,
  `rotatingCone_nontrivial`, `rotatingCone_isSymmetric`: achirality and symmetry of the
  rotating cone in Newton-Cartan spacetime.

## Source correspondence & Case-1 errata repair

- `main.tex`:  (`main.tex:494-520`).
- Case-1 erratum in  (`main.tex:514-516`): bare `PT` acts by `(t, x) ↦ (-t, -x)`
  and `η ↦ -η`, which swaps the cone apex and base and reverses `η = ω • u` when `ω u ≠ 0`.
  Replacing bare `PT` by `R_π * P * T = σ_Π * T` (`halfTurnAbout n hn * parityTimeInv`), where
  `σ_Π = (ℝ ∙ n)ᗮ.reflection` reflects across a symmetry plane containing `u` (`⟪n, u⟫_ℝ = 0`)
  and `R_π = (-I) * σ_Π ∈ SO(3)`, gives an indirect isometry of `GAL(1,3)` preserving `(ρ, ν, η)`.
  (Also `main.tex:508` prints `η` for the linear velocity `ν` described at `main.tex:510`.)
-/

public section

noncomputable section

namespace Papers.arxiv_2203_04066

open InnerProductSpace

section ConeDomainAndDensity

/-- Solid circular cone of radius `r`, height `h`, and symmetry axis `u`, centered at its center
of mass `0` with base at `-(h / 4) • u` and apex at `(3 * h / 4) • u`. -/
def coneDomain (u : EuclideanSpace ℝ (Fin 3)) (r h : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | let z := ⟪x, u⟫_ℝ;
    -(h / 4) ≤ z ∧ z ≤ 3 * h / 4 ∧ ‖x - z • u‖ ≤ (r / h) * (3 * h / 4 - z)}

/-- Definitional characterization of `coneDomain`. -/
theorem coneDomain_def (u : EuclideanSpace ℝ (Fin 3)) (r h : ℝ) :
    coneDomain u r h = {x | let z := ⟪x, u⟫_ℝ;
      -(h / 4) ≤ z ∧ z ≤ 3 * h / 4 ∧ ‖x - z • u‖ ≤ (r / h) * (3 * h / 4 - z)} := by
  rfl

/-- Membership characterization for `coneDomain`. -/
@[simp] theorem mem_coneDomain_iff {u x : EuclideanSpace ℝ (Fin 3)} {r h : ℝ} :
    x ∈ coneDomain u r h ↔
      -(h / 4) ≤ ⟪x, u⟫_ℝ ∧ ⟪x, u⟫_ℝ ≤ 3 * h / 4 ∧
        ‖x - ⟪x, u⟫_ℝ • u‖ ≤ (r / h) * (3 * h / 4 - ⟪x, u⟫_ℝ) := by
  exact Iff.rfl

/-- Homogeneous volumetric mass density `ρ` supported on `coneDomain u r h`. -/
def coneDensity (ρ₀ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (r h : ℝ) :
    NewtonCartanSpacetime → ℝ :=
  fun p ↦ @ite ℝ (p.2 ∈ coneDomain u r h) (Classical.propDecidable _) ρ₀ 0

/-- Definitional characterization of `coneDensity`. -/
theorem coneDensity_def (ρ₀ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (r h : ℝ) :
    coneDensity ρ₀ u r h =
      fun p ↦ @ite ℝ (p.2 ∈ coneDomain u r h) (Classical.propDecidable _) ρ₀ 0 := by
  rfl

/-- Evaluation of `coneDensity` at a spacetime point. -/
@[simp] theorem coneDensity_apply (ρ₀ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (r h : ℝ)
    (p : NewtonCartanSpacetime) :
    coneDensity ρ₀ u r h p =
      @ite ℝ (p.2 ∈ coneDomain u r h) (Classical.propDecidable _) ρ₀ 0 := by
  rfl

/-- Value of `coneDensity` inside `coneDomain u r h`. -/
theorem coneDensity_of_mem {ρ₀ : ℝ} {u : EuclideanSpace ℝ (Fin 3)} {r h : ℝ}
    {p : NewtonCartanSpacetime} (hp : p.2 ∈ coneDomain u r h) :
    coneDensity ρ₀ u r h p = ρ₀ := by
  classical
  rw [coneDensity_apply, ite_eq_left_iff]
  intro hnot
  exact absurd hp hnot

/-- Value of `coneDensity` outside `coneDomain u r h`. -/
theorem coneDensity_of_notMem {ρ₀ : ℝ} {u : EuclideanSpace ℝ (Fin 3)} {r h : ℝ}
    {p : NewtonCartanSpacetime} (hp : p.2 ∉ coneDomain u r h) :
    coneDensity ρ₀ u r h p = 0 := by
  classical
  rw [coneDensity_apply, ite_eq_right_iff]
  intro hmem
  exact absurd hmem hp

/-- Reflection across any plane containing the symmetry axis `u` (`⟪n, u⟫_ℝ = 0`) preserves
`coneDomain u r h`. -/
theorem reflection_orthogonal_mem_coneDomain_iff {u n : EuclideanSpace ℝ (Fin 3)}
    (hnu : ⟪n, u⟫_ℝ = 0) (r h : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (ℝ ∙ n)ᗮ.reflection x ∈ coneDomain u r h ↔ x ∈ coneDomain u r h := by
  set R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) := (ℝ ∙ n)ᗮ.reflection
  have hRu : R u = u := TauCeti.reflection_orthogonal_singleton_eq_self_of_inner_eq_zero hnu
  have hinner : ⟪R x, u⟫_ℝ = ⟪x, u⟫_ℝ := by
    conv_lhs => rw [← hRu]
    exact R.inner_map_map x u
  have hnorm : ‖R x - ⟪R x, u⟫_ℝ • u‖ = ‖x - ⟪x, u⟫_ℝ • u‖ := by
    calc
      ‖R x - ⟪R x, u⟫_ℝ • u‖ = ‖R x - ⟪x, u⟫_ℝ • R u‖ := by rw [hinner, hRu]
      _ = ‖R (x - ⟪x, u⟫_ℝ • u)‖ := by rw [← map_smul R, ← map_sub R]
      _ = ‖x - ⟪x, u⟫_ℝ • u‖ := R.norm_map _
  rw [mem_coneDomain_iff, mem_coneDomain_iff, hnorm, hinner]

/-- Every plane containing the symmetry axis `u` leaves `coneDomain u r h` invariant under
hyperplane reflection. -/
theorem coneDomain_reflection_invariant (u : EuclideanSpace ℝ (Fin 3)) (r h : ℝ) :
    ∀ n : EuclideanSpace ℝ (Fin 3), ⟪n, u⟫_ℝ = 0 →
      ∀ x, (ℝ ∙ n)ᗮ.reflection x ∈ coneDomain u r h ↔ x ∈ coneDomain u r h :=
  fun _ hnu x ↦ reflection_orthogonal_mem_coneDomain_iff hnu r h x

/-- The homogeneous cone density `ρ` is insensitive to spatial reflection across any plane
containing the symmetry axis `u`. -/
theorem coneDensity_reflection_invariant (ρ₀ : ℝ) {u n : EuclideanSpace ℝ (Fin 3)}
    (hnu : ⟪n, u⟫_ℝ = 0) (r h t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    coneDensity ρ₀ u r h (t, (ℝ ∙ n)ᗮ.reflection x) = coneDensity ρ₀ u r h (t, x) := by
  simp only [coneDensity_apply]
  split_ifs with h₁ h₂ h₃
  · rfl
  · exact absurd ((reflection_orthogonal_mem_coneDomain_iff hnu r h x).mp h₁) h₂
  · exact absurd ((reflection_orthogonal_mem_coneDomain_iff hnu r h x).mpr h₃) h₁
  · rfl

end ConeDomainAndDensity

section SymmetryPlaneAndHalfTurn

/-- Spatial normal vector `(1, 1, 1)` defining a distinguished symmetry plane. -/
def diagAxisVec : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun _ ↦ 1)

/-- Definitional characterization of `diagAxisVec`. -/
theorem diagAxisVec_def :
    diagAxisVec = (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun _ ↦ 1) := by
  rfl

/-- Coordinate values of `diagAxisVec`. -/
@[simp] theorem diagAxisVec_apply (i : Fin 3) : diagAxisVec i = 1 := by
  rfl

/-- Squared Euclidean norm of `diagAxisVec`. -/
theorem norm_sq_diagAxisVec : ‖diagAxisVec‖ ^ 2 = 3 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [diagAxisVec_apply, norm_one, one_pow]
  norm_num

/-- The spatial vector `(1, 1, 1)` is nonzero. -/
theorem diagAxisVec_ne_zero : diagAxisVec ≠ 0 := by
  intro h
  have hsq := norm_sq_diagAxisVec
  rw [h, norm_zero] at hsq
  norm_num at hsq

/-- Concrete unit symmetry axis `(1 / √2, -1 / √2, 0)` orthogonal to `(1, 1, 1)`. -/
def coneSampleAxis : EuclideanSpace ℝ (Fin 3) :=
  (1 / Real.sqrt 2) • (EuclideanSpace.single 0 (1 : ℝ) - EuclideanSpace.single 1 (1 : ℝ))

/-- Definitional characterization of `coneSampleAxis`. -/
theorem coneSampleAxis_def :
    coneSampleAxis = (1 / Real.sqrt 2) •
      (EuclideanSpace.single 0 (1 : ℝ) - EuclideanSpace.single 1 (1 : ℝ)) := by
  rfl

/-- `coneSampleAxis` has unit Euclidean norm. -/
theorem norm_coneSampleAxis : ‖coneSampleAxis‖ = 1 := by
  have hsq : ‖coneSampleAxis‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [coneSampleAxis_def, PiLp.smul_apply, PiLp.sub_apply, EuclideanSpace.single,
      Fin.isValue, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    norm_num
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg coneSampleAxis])

/-- `coneSampleAxis` is nonzero. -/
theorem coneSampleAxis_ne_zero : coneSampleAxis ≠ 0 := by
  intro h
  have hn := norm_coneSampleAxis
  rw [h, norm_zero] at hn
  norm_num at hn

/-- `coneSampleAxis` is orthogonal to `diagAxisVec`. -/
theorem inner_diagAxisVec_coneSampleAxis : ⟪diagAxisVec, coneSampleAxis⟫_ℝ = 0 := by
  rw [coneSampleAxis_def, inner_smul_right, inner_sub_right,
    EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
  simp [diagAxisVec_apply]

/-- Hyperplane reflection `σ_Π` across the plane through the origin orthogonal to `n`. -/
def planeReflection (n : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (ℝ ∙ n)ᗮ.reflection

/-- Definitional characterization of `planeReflection`. -/
theorem planeReflection_def (n : EuclideanSpace ℝ (Fin 3)) :
    planeReflection n = (ℝ ∙ n)ᗮ.reflection := by
  rfl

/-- Application of `planeReflection`. -/
@[simp] theorem planeReflection_apply (n x : EuclideanSpace ℝ (Fin 3)) :
    planeReflection n x = (ℝ ∙ n)ᗮ.reflection x := by
  rfl

private lemma det_neg_euclid3 :
    LinearMap.det (LinearIsometryEquiv.neg ℝ :
      EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)).toLinearMap = -1 := by
  rw [show (LinearIsometryEquiv.neg ℝ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] _).toLinearMap =
      (-1 : ℝ) • LinearMap.id by ext; simp,
    LinearMap.det_smul, finrank_euclideanSpace_fin, LinearMap.det_id]
  norm_num

private lemma det_mul_euclid3
    (A B : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    LinearMap.det (A * B).toLinearMap =
      LinearMap.det A.toLinearMap * LinearMap.det B.toLinearMap := by
  rw [show (A * B).toLinearMap = A.toLinearMap.comp B.toLinearMap by ext; simp]
  exact LinearMap.det_comp _ _

/-- Determinant of `(-I) * σ_Π` is `1` whenever `n ≠ 0`. -/
theorem det_neg_mul_reflection_orthogonal {n : EuclideanSpace ℝ (Fin 3)} (hn : n ≠ 0) :
    LinearMap.det (LinearIsometryEquiv.neg ℝ * (ℝ ∙ n)ᗮ.reflection).toLinearMap = 1 := by
  rw [det_mul_euclid3, det_neg_euclid3, ← LinearEquiv.coe_det]
  rw [TauCeti.linearEquiv_det_reflection_orthogonal_singleton hn]
  norm_num

/-- Spatial `π`-rotation `R_π ∈ SO(3)` about axis `n ≠ 0` such that `R_π * P = σ_Π`. -/
def halfTurnAbout (n : EuclideanSpace ℝ (Fin 3)) (hn : n ≠ 0) : FullGalileanGroup :=
  rotOf (LinearIsometryEquiv.neg ℝ * (ℝ ∙ n)ᗮ.reflection) (det_neg_mul_reflection_orthogonal hn)

/-- Definitional characterization of `halfTurnAbout`. -/
theorem halfTurnAbout_def (n : EuclideanSpace ℝ (Fin 3)) (hn : n ≠ 0) :
    halfTurnAbout n hn =
      rotOf (LinearIsometryEquiv.neg ℝ * (ℝ ∙ n)ᗮ.reflection)
        (det_neg_mul_reflection_orthogonal hn) := by
  rfl

/-- Every `halfTurnAbout n hn` belongs to the spatial rotation subgroup `galR`. -/
theorem halfTurnAbout_mem_galR (n : EuclideanSpace ℝ (Fin 3)) (hn : n ≠ 0) :
    halfTurnAbout n hn ∈ galR :=
  rotOf_mem_galR _ _

section HalfTurnAPI

variable (n : EuclideanSpace ℝ (Fin 3)) (hn : n ≠ 0)

@[simp] theorem temporalSignVal_halfTurnAbout :
    temporalSignVal (halfTurnAbout n hn) = 1 := by
  simp [halfTurnAbout_def]

@[simp] theorem spatialLinear_halfTurnAbout :
    spatialLinear (halfTurnAbout n hn) = LinearIsometryEquiv.neg ℝ * (ℝ ∙ n)ᗮ.reflection := by
  simp [halfTurnAbout_def]

@[simp] theorem boostVel_halfTurnAbout : boostVel (halfTurnAbout n hn) = 0 := by
  simp [halfTurnAbout_def]

@[simp] theorem transTime_halfTurnAbout : transTime (halfTurnAbout n hn) = 0 := by
  simp [halfTurnAbout_def]

@[simp] theorem transSpace_halfTurnAbout : transSpace (halfTurnAbout n hn) = 0 := by
  simp [halfTurnAbout_def]

@[simp] theorem spatialDetHom_halfTurnAbout : spatialDetHom (halfTurnAbout n hn) = 1 := by
  apply Units.ext
  rw [coe_spatialDetHom, spatialLinear_halfTurnAbout, det_neg_mul_reflection_orthogonal hn]
  rfl

@[simp] theorem coe_halfTurnAbout_apply (p : NewtonCartanSpacetime) :
    (halfTurnAbout n hn : NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime) p =
      (p.1, -((ℝ ∙ n)ᗮ.reflection p.2)) := by
  simp [halfTurnAbout_def]

end HalfTurnAPI

/-- Spatial linear action of `R_π * P` equals hyperplane reflection `σ_Π`. -/
theorem spatialLinear_halfTurnAbout_mul_parityInv (n : EuclideanSpace ℝ (Fin 3)) (hn : n ≠ 0) :
    spatialLinear (halfTurnAbout n hn * parityInv) = (ℝ ∙ n)ᗮ.reflection := by
  apply LinearIsometryEquiv.ext
  intro x
  simp only [spatialLinear_mul, spatialLinear_halfTurnAbout, spatialLinear_parityInv]
  change -((ℝ ∙ n)ᗮ.reflection (-x)) = (ℝ ∙ n)ᗮ.reflection x
  simp

/-- `R_π * P` equals the pure spatial reflection `(t, x) ↦ (t, σ_Π x)` in `FullGalileanGroup`. -/
theorem halfTurnAbout_mul_parityInv_eq_galMk (n : EuclideanSpace ℝ (Fin 3)) (hn : n ≠ 0) :
    halfTurnAbout n hn * parityInv = galMk 1 (by norm_num) (ℝ ∙ n)ᗮ.reflection 0 0 0 := by
  apply fullGalileanGroup_ext_components
  · simp
  · exact (spatialLinear_halfTurnAbout_mul_parityInv n hn).trans (by simp)
  · simp
  · simp
  · simp

/-- `R_π * P * T` equals `(R_π * P) * T` in `FullGalileanGroup`. -/
theorem halfTurnAbout_mul_parityInv_mul_timeRev (n : EuclideanSpace ℝ (Fin 3)) (hn : n ≠ 0) :
    (halfTurnAbout n hn * parityInv) * timeRev = halfTurnAbout n hn * parityTimeInv := by
  rw [mul_assoc, parityInv_mul_timeRev]

/-- Temporal sign of `R_π * P * T` is `-1`. -/
theorem temporalSignVal_halfTurnAbout_mul_parityTimeInv
    (n : EuclideanSpace ℝ (Fin 3)) (hn : n ≠ 0) :
    temporalSignVal (halfTurnAbout n hn * parityTimeInv) = -1 := by
  simp

/-- Spatial linear action of `R_π * P * T` is hyperplane reflection `(ℝ ∙ n)ᗮ.reflection`. -/
theorem spatialLinear_halfTurnAbout_mul_parityTimeInv
    (n : EuclideanSpace ℝ (Fin 3)) (hn : n ≠ 0) :
    spatialLinear (halfTurnAbout n hn * parityTimeInv) = (ℝ ∙ n)ᗮ.reflection := by
  apply LinearIsometryEquiv.ext
  intro x
  simp only [spatialLinear_mul, spatialLinear_halfTurnAbout, spatialLinear_parityTimeInv]
  change -((ℝ ∙ n)ᗮ.reflection (-x)) = (ℝ ∙ n)ᗮ.reflection x
  simp

/-- Spatial determinant of `R_π * P * T` is `-1`. -/
theorem spatialDetHom_halfTurnAbout_mul_parityTimeInv
    (n : EuclideanSpace ℝ (Fin 3)) (hn : n ≠ 0) :
    spatialDetHom (halfTurnAbout n hn * parityTimeInv) = -1 := by
  apply Units.ext
  rw [coe_spatialDetHom, spatialLinear_halfTurnAbout_mul_parityTimeInv,
    ← LinearEquiv.coe_det, TauCeti.linearEquiv_det_reflection_orthogonal_singleton hn]
  rfl

/-- Spacetime action of `R_π * P * T` is `(t, x) ↦ (-t, (ℝ ∙ n)ᗮ.reflection x)`. -/
theorem coe_halfTurnAbout_mul_parityTimeInv_apply
    (n : EuclideanSpace ℝ (Fin 3)) (hn : n ≠ 0) (p : NewtonCartanSpacetime) :
    ((halfTurnAbout n hn * parityTimeInv : FullGalileanGroup) :
        NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime) p =
      (-p.1, (ℝ ∙ n)ᗮ.reflection p.2) := by
  rw [coe_fullGalileanGroup_apply, temporalSignVal_halfTurnAbout_mul_parityTimeInv,
    spatialLinear_halfTurnAbout_mul_parityTimeInv]
  simp

/-- `R_π * P * T` equals `σ_Π * T = galMk (-1) _ (ℝ ∙ n)ᗮ.reflection 0 0 0`. -/
theorem halfTurnAbout_mul_parityTimeInv_eq_galMk (n : EuclideanSpace ℝ (Fin 3)) (hn : n ≠ 0) :
    halfTurnAbout n hn * parityTimeInv =
      galMk (-1) (by norm_num) (ℝ ∙ n)ᗮ.reflection 0 0 0 := by
  apply fullGalileanGroup_ext_components
  · simp
  · exact (spatialLinear_halfTurnAbout_mul_parityTimeInv n hn).trans (by simp)
  · simp
  · simp
  · simp

/-- Spatial determinant of `parityInv` is `-1`. -/
theorem spatialDetHom_parityInv : spatialDetHom parityInv = -1 := by
  apply Units.ext
  rw [coe_spatialDetHom, spatialLinear_parityInv, det_neg_euclid3]
  rfl

/-- Spatial determinant of `timeRev` is `1`. -/
theorem spatialDetHom_timeRev : spatialDetHom timeRev = 1 := by
  apply Units.ext
  rw [coe_spatialDetHom, spatialLinear_timeRev]
  exact LinearMap.det_id

/-- Spatial determinant of `parityTimeInv` is `-1`. -/
theorem spatialDetHom_parityTimeInv : spatialDetHom parityTimeInv = -1 := by
  apply Units.ext
  rw [coe_spatialDetHom, spatialLinear_parityTimeInv, det_neg_euclid3]
  rfl

end SymmetryPlaneAndHalfTurn

section RotatingConeObject

/-- Probe space for rigid-body spacetime fields `(ρ, ν, η)`: a spacetime point together with a
polar spatial test vector and an axial spatial test vector. -/
@[ext] structure ConeProbe : Type where
  /-- Spacetime evaluation point `(t, x)`. -/
  point : NewtonCartanSpacetime
  /-- Polar spatial test vector paired with linear velocity `ν`. -/
  polarVec : EuclideanSpace ℝ (Fin 3)
  /-- Axial spatial test vector paired with angular momentum `η`. -/
  axialVec : EuclideanSpace ℝ (Fin 3)

/-- Genuine action of `FullGalileanGroup` on `ConeProbe`: spatial points transform affinely,
polar velocity probes pick up `temporalSignVal g`, and axial angular-momentum probes pick up
`temporalSignVal g * spatialDetHom g`. -/
instance instMulActionFullGalileanGroupConeProbe : MulAction FullGalileanGroup ConeProbe where
  smul g c :=
    { point := (g : NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime) c.point
      polarVec := temporalSignVal g • spatialLinear g c.polarVec
      axialVec := (temporalSignVal g * (spatialDetHom g : ℝ)) • spatialLinear g c.axialVec }
  one_smul c := by
    apply ConeProbe.ext
    · change ((1 : FullGalileanGroup) :
        NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime) c.point = c.point
      simp only [OneMemClass.coe_one, AffineEquiv.coe_one, id_eq]
    · change temporalSignVal 1 • spatialLinear 1 c.polarVec = c.polarVec
      rw [temporalSignVal_one, spatialLinear_one, one_smul]
      rfl
    · change (temporalSignVal 1 * (spatialDetHom 1 : ℝ)) • spatialLinear 1 c.axialVec = c.axialVec
      rw [temporalSignVal_one, map_one, Units.val_one, mul_one, spatialLinear_one, one_smul]
      rfl
  mul_smul g h c := by
    apply ConeProbe.ext
    · rfl
    · change temporalSignVal (g * h) • spatialLinear (g * h) c.polarVec =
        temporalSignVal g • spatialLinear g (temporalSignVal h • spatialLinear h c.polarVec)
      rw [temporalSignVal_mul, spatialLinear_mul, map_smul, smul_smul]
      rfl
    · change (temporalSignVal (g * h) * (spatialDetHom (g * h) : ℝ)) •
          spatialLinear (g * h) c.axialVec =
        (temporalSignVal g * (spatialDetHom g : ℝ)) •
          spatialLinear g ((temporalSignVal h * (spatialDetHom h : ℝ)) •
            spatialLinear h c.axialVec)
      rw [temporalSignVal_mul, map_mul, Units.val_mul, spatialLinear_mul, map_smul, smul_smul]
      have hscalar : temporalSignVal g * temporalSignVal h *
          ((spatialDetHom g : ℝ) * (spatialDetHom h : ℝ)) =
          temporalSignVal g * (spatialDetHom g : ℝ) *
            (temporalSignVal h * (spatialDetHom h : ℝ)) := by ring
      rw [hscalar]
      rfl

namespace ConeProbe

/-- Spacetime point component of `g • c`. -/
@[simp] theorem smul_point (g : FullGalileanGroup) (c : ConeProbe) :
    (g • c).point = (g : NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime) c.point := by
  rfl

/-- Polar vector component of `g • c`. -/
@[simp] theorem smul_polarVec (g : FullGalileanGroup) (c : ConeProbe) :
    (g • c).polarVec = temporalSignVal g • spatialLinear g c.polarVec := by
  rfl

/-- Axial vector component of `g • c`. -/
@[simp] theorem smul_axialVec (g : FullGalileanGroup) (c : ConeProbe) :
    (g • c).axialVec =
      (temporalSignVal g * (spatialDetHom g : ℝ)) • spatialLinear g c.axialVec := by
  rfl

end ConeProbe

/-- Rotating homogeneous cone object `(ρ, ν, η)` with mass density `ρ = coneDensity ρ₀ u r h`,
vanishing center-of-mass velocity `ν = 0`, and constant axial angular momentum `η = ω • u`. -/
def rotatingConeObject (ρ₀ ω r h : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    ConeProbe → ℝ × ℝ × ℝ :=
  fun c ↦
    (coneDensity ρ₀ u r h c.point,
      ⟪(0 : EuclideanSpace ℝ (Fin 3)), c.polarVec⟫_ℝ,
      ⟪ω • u, c.axialVec⟫_ℝ)

/-- Definitional characterization of `rotatingConeObject`. -/
theorem rotatingConeObject_def (ρ₀ ω r h : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    rotatingConeObject ρ₀ ω r h u = fun c ↦
      (coneDensity ρ₀ u r h c.point,
        ⟪(0 : EuclideanSpace ℝ (Fin 3)), c.polarVec⟫_ℝ,
        ⟪ω • u, c.axialVec⟫_ℝ) := by
  rfl

/-- Evaluation of `rotatingConeObject` on a `ConeProbe`. -/
@[simp] theorem rotatingConeObject_apply (ρ₀ ω r h : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    (c : ConeProbe) :
    rotatingConeObject ρ₀ ω r h u c =
      (coneDensity ρ₀ u r h c.point,
        ⟪(0 : EuclideanSpace ℝ (Fin 3)), c.polarVec⟫_ℝ,
        ⟪ω • u, c.axialVec⟫_ℝ) := by
  rfl

/-- Repaired symmetry of the rotating cone: whenever `n ≠ 0` is orthogonal
to the symmetry axis `u`, the isometry `R_π * P * T = σ_Π * T` leaves `rotatingConeObject`
invariant. -/
theorem halfTurn_mul_parityTime_mem_symmetryGroup (ρ₀ ω r h : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) {n : EuclideanSpace ℝ (Fin 3)}
    (hn : n ≠ 0) (hnu : ⟪n, u⟫_ℝ = 0) :
    halfTurnAbout n hn * parityTimeInv ∈
      symmetryGroup FullGalileanGroup (rotatingConeObject ρ₀ ω r h u) := by
  rw [mem_symmetryGroup_iff]
  intro c
  let g := halfTurnAbout n hn * parityTimeInv
  have hpoint : coneDensity ρ₀ u r h (g • c).point = coneDensity ρ₀ u r h c.point := by
    simp only [g, ConeProbe.smul_point, coe_halfTurnAbout_mul_parityTimeInv_apply,
      coneDensity_apply]
    split_ifs with h₁ h₂ h₃
    · rfl
    · exact absurd ((reflection_orthogonal_mem_coneDomain_iff hnu r h c.point.2).mp h₁) h₂
    · exact absurd ((reflection_orthogonal_mem_coneDomain_iff hnu r h c.point.2).mpr h₃) h₁
    · rfl
  have hpolar : ⟪(0 : EuclideanSpace ℝ (Fin 3)), (g • c).polarVec⟫_ℝ =
      ⟪(0 : EuclideanSpace ℝ (Fin 3)), c.polarVec⟫_ℝ := by
    simp
  have hRu : (ℝ ∙ n)ᗮ.reflection u = u :=
    TauCeti.reflection_orthogonal_singleton_eq_self_of_inner_eq_zero hnu
  have haxial : ⟪ω • u, (g • c).axialVec⟫_ℝ = ⟪ω • u, c.axialVec⟫_ℝ := by
    simp only [g, ConeProbe.smul_axialVec, temporalSignVal_halfTurnAbout_mul_parityTimeInv,
      spatialDetHom_halfTurnAbout_mul_parityTimeInv,
      spatialLinear_halfTurnAbout_mul_parityTimeInv]
    norm_num
    conv_lhs => rw [← hRu, ← map_smul (ℝ ∙ n)ᗮ.reflection]
    exact (ℝ ∙ n)ᗮ.reflection.inner_map_map (ω • u) c.axialVec
  simp only [rotatingConeObject_apply]
  exact Prod.ext hpoint (Prod.ext hpolar haxial)

/-- Every `halfTurnAbout n hn` is direct in `FullGalileanGroup`. -/
theorem isDirect_halfTurnAbout (n : EuclideanSpace ℝ (Fin 3)) (hn : n ≠ 0) :
    IsDirect FullGalileanGroup (halfTurnAbout n hn) := by
  let r : galR := ⟨halfTurnAbout n hn, halfTurnAbout_mem_galR n hn⟩
  exact isDirect_fullGalileanGroup_of_galL
    (isDirect_galL_of_galQ (isDirect_galQ_of_galR (isDirect_galR r)))

/-- `R_π * P * T = σ_Π * T` is an indirect isometry of `FullGalileanGroup`. -/
theorem isIndirect_halfTurn_mul_parityTime (n : EuclideanSpace ℝ (Fin 3)) (hn : n ≠ 0) :
    IsIndirect FullGalileanGroup (halfTurnAbout n hn * parityTimeInv) :=
  rule_R2 (isDirect_halfTurnAbout n hn) isIndirect_fullGalileanGroup_parityTimeInv

/-- Rotating cone achirality: given any nonzero normal `n` to a plane
containing the symmetry axis `u` (`⟪n, u⟫_ℝ = 0`), the rotating cone is achiral in
Newton-Cartan spacetime. -/
theorem rotatingCone_isAchiral (ρ₀ ω r h : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    {n : EuclideanSpace ℝ (Fin 3)} (hnu : ⟪n, u⟫_ℝ = 0) (hn : n ≠ 0) :
    IsAchiral FullGalileanGroup (rotatingConeObject ρ₀ ω r h u) :=
  ⟨halfTurnAbout n hn * parityTimeInv,
    halfTurn_mul_parityTime_mem_symmetryGroup ρ₀ ω r h u hn hnu,
    isIndirect_halfTurn_mul_parityTime n hn⟩

/-- `(1, 1, 1)` symmetry plane specialization: when the symmetry axis `u`
lies in the plane orthogonal to `diagAxisVec = (1, 1, 1)`, the rotating cone is achiral. -/
theorem rotatingCone_isAchiral_diagAxis (ρ₀ ω r h : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    (hdu : ⟪diagAxisVec, u⟫_ℝ = 0) :
    IsAchiral FullGalileanGroup (rotatingConeObject ρ₀ ω r h u) :=
  rotatingCone_isAchiral ρ₀ ω r h u hdu diagAxisVec_ne_zero

/-- Concrete sample axis: for `u = coneSampleAxis`, the rotating cone is
achiral in Newton-Cartan spacetime. -/
theorem rotatingCone_isAchiral_sample (ρ₀ ω r h : ℝ) :
    IsAchiral FullGalileanGroup (rotatingConeObject ρ₀ ω r h coneSampleAxis) :=
  rotatingCone_isAchiral_diagAxis ρ₀ ω r h coneSampleAxis inner_diagAxisVec_coneSampleAxis

/-- Non-degeneracy of `rotatingConeObject`: whenever the solid cone has positive dimensions and
nonzero density, or nonzero angular velocity along a nonzero axis, the object takes distinct
values on `ConeProbe`. -/
theorem rotatingCone_nontrivial (ρ₀ ω r h : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    (hcond : (0 < r ∧ 0 < h ∧ ‖u‖ = 1 ∧ ρ₀ ≠ 0) ∨ (ω ≠ 0 ∧ u ≠ 0)) :
    ∃ c₁ c₂ : ConeProbe,
      rotatingConeObject ρ₀ ω r h u c₁ ≠ rotatingConeObject ρ₀ ω r h u c₂ := by
  rcases hcond with ⟨hr, hh, hu, hρ⟩ | ⟨hω, hu⟩
  · refine ⟨⟨(0, 0), 0, 0⟩, ⟨(0, h • u), 0, 0⟩, ?_⟩
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ coneDomain u r h := by
      rw [mem_coneDomain_iff, inner_zero_left, zero_smul, sub_zero, norm_zero, sub_zero]
      refine ⟨by linarith, by linarith, ?_⟩
      exact mul_nonneg (div_nonneg hr.le hh.le) (by linarith)
    have hhu_not_mem : h • u ∉ coneDomain u r h := by
      rw [mem_coneDomain_iff]
      intro ⟨_, hle, _⟩
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at hle
      linarith
    intro heq
    have hfst := congrArg Prod.fst heq
    simp only [rotatingConeObject_apply, coneDensity_apply] at hfst
    split_ifs at hfst
    exact hρ hfst
  · refine ⟨⟨(0, 0), 0, 0⟩, ⟨(0, 0), 0, u⟩, ?_⟩
    intro heq
    have hsnd := congrArg (fun x ↦ x.2.2) heq
    simp only [rotatingConeObject_apply, inner_zero_right, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at hsnd
    have hnorm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    have hmul : ω * ‖u‖ ^ 2 ≠ 0 := mul_ne_zero hω (pow_ne_zero 2 hnorm)
    exact hmul hsnd.symm

/-- Rotating cone symmetry: any non-degenerate rotating cone is symmetric
in `FullGalileanGroup`, deduced from achirality via `isSymmetric_of_isAchiral`. -/
theorem rotatingCone_isSymmetric (ρ₀ ω r h : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    (hcond : (0 < r ∧ 0 < h ∧ ‖u‖ = 1 ∧ ρ₀ ≠ 0) ∨ (ω ≠ 0 ∧ u ≠ 0)) :
    IsSymmetric FullGalileanGroup (rotatingConeObject ρ₀ ω r h u) := by
  have hu : u ≠ 0 := by
    rcases hcond with ⟨_, _, hu1, _⟩ | ⟨_, hu0⟩
    · intro h0
      rw [h0, norm_zero] at hu1
      norm_num at hu1
    · exact hu0
  obtain ⟨n, hn_mem, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := (ℝ ∙ u)ᗮ) fun hbot ↦ by
    have hdim := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
    rw [hbot, finrank_bot, finrank_span_singleton hu, finrank_euclideanSpace_fin] at hdim
    omega
  have hnu : ⟪n, u⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hn_mem
  exact isSymmetric_of_isAchiral (rotatingCone_isAchiral ρ₀ ω r h u hnu hn0)

/-- Joint non-vacuity witness: the unit cone with
`ρ₀ = ω = r = h = 1` and axis `u = coneSampleAxis` is nontrivial, achiral, and symmetric. -/
theorem rotatingCone_sample_witness :
    ‖coneSampleAxis‖ = 1 ∧ ⟪diagAxisVec, coneSampleAxis⟫_ℝ = 0 ∧
      (∃ c₁ c₂ : ConeProbe,
        rotatingConeObject 1 1 1 1 coneSampleAxis c₁ ≠
          rotatingConeObject 1 1 1 1 coneSampleAxis c₂) ∧
      IsAchiral FullGalileanGroup (rotatingConeObject 1 1 1 1 coneSampleAxis) ∧
      IsSymmetric FullGalileanGroup (rotatingConeObject 1 1 1 1 coneSampleAxis) :=
  ⟨norm_coneSampleAxis, inner_diagAxisVec_coneSampleAxis,
    rotatingCone_nontrivial 1 1 1 1 coneSampleAxis
      (Or.inl ⟨one_pos, one_pos, norm_coneSampleAxis, one_ne_zero⟩),
    rotatingCone_isAchiral_sample 1 1 1 1,
    rotatingCone_isSymmetric 1 1 1 1 coneSampleAxis
      (Or.inl ⟨one_pos, one_pos, norm_coneSampleAxis, one_ne_zero⟩)⟩

end RotatingConeObject

end Papers.arxiv_2203_04066
