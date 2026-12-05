module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eddie Nijholt, Lee DeVille, "Dynamical
   systems defined on simplicial complexes: symmetries, conjugacies, and invariant subspaces",
   arXiv:2204.08350, https://arxiv.org/abs/2204.08350, DOI: https://doi.org/10.1063/5.0093842.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08350.Equivalences

/-!
# Linear Range Equivalences, Laplacian Conjugacies, and Restricted Laplacians

Formalization of linear conjugacies between simplicial coupling vector fields (and their ODE
trajectories) on boundary and coboundary subspaces and pre- and post-multiplied Laplacian systems,
together with canonical-representative reductions and self-adjointness, strict positive
definiteness, eigenvalue positivity, and invertibility of the restricted Hodge Laplacians
`L^↑_D`, `L^↑_{d+1}`, and `L^↓_d`.
-/

public section
noncomputable section

namespace Papers.arxiv_2204_08350

open AbstractSimplicialComplex
open scoped InnerProductSpace

universe u

/-! ### 1. Linear range equivalences and Laplacian conjugacies -/

section RangeEquivalences

private lemma ker_inf_range_adjoint_eq_bot {D E : Type*} [NormedAddCommGroup D]
    [InnerProductSpace ℝ D] [CompleteSpace D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (T : E →L[ℝ] D) :
    LinearMap.ker T.toLinearMap ⊓ LinearMap.range (ContinuousLinearMap.adjoint T).toLinearMap =
      ⊥ := by
  have h : LinearMap.range (ContinuousLinearMap.adjoint T).toLinearMap ⟂
      LinearMap.ker T.toLinearMap := by
    rw [Submodule.isOrtho_iff_le, ContinuousLinearMap.orthogonal_ker,
      (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq]
  rw [inf_comm]; exact h.disjoint.eq_bot

private lemma ker_adjoint_inf_range_eq_bot {D E : Type*} [NormedAddCommGroup D]
    [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (T : E →L[ℝ] D) :
    LinearMap.ker (ContinuousLinearMap.adjoint T).toLinearMap ⊓ LinearMap.range T.toLinearMap =
      ⊥ := by
  have h : LinearMap.range T.toLinearMap ⟂
      LinearMap.ker (ContinuousLinearMap.adjoint T).toLinearMap := by
    rw [Submodule.isOrtho_iff_le, ← ContinuousLinearMap.orthogonal_range]
    exact Submodule.le_orthogonal_orthogonal _
  rw [inf_comm]; exact h.disjoint.eq_bot

/-- Restriction of `T : E →L[ℝ] D` (`FiniteDimensional ℝ E`) to `\mathrm{im}\,T^* ≃ₗ[ℝ]
\mathrm{im}\,T`. -/
def rangeAdjointEquivRange {D E : Type*} [NormedAddCommGroup D]
    [InnerProductSpace ℝ D] [CompleteSpace D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (T : E →L[ℝ] D) :
    LinearMap.range (ContinuousLinearMap.adjoint T).toLinearMap ≃ₗ[ℝ]
      LinearMap.range T.toLinearMap :=
  LinearEquiv.ofBijective
    { toFun := fun x ↦ ⟨T x.1, LinearMap.mem_range_self T.toLinearMap x.1⟩
      map_add' := fun x y ↦ Subtype.ext (map_add T x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul T c x.1) }
    ⟨fun x y hxy ↦ by
      have hker : x.1 - y.1 ∈ LinearMap.ker T.toLinearMap := by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub]
        exact sub_eq_zero.mpr (congrArg Subtype.val hxy)
      have h0 : x.1 - y.1 ∈ (⊥ : Submodule ℝ E) :=
        ker_inf_range_adjoint_eq_bot T ▸ ⟨hker, Submodule.sub_mem _ x.2 y.2⟩
      exact Subtype.ext (sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp h0)),
     fun y ↦ by
      obtain ⟨u, hu⟩ := LinearMap.mem_range.mp y.2
      refine ⟨⟨(LinearMap.range (ContinuousLinearMap.adjoint T).toLinearMap).starProjection u,
        Submodule.starProjection_apply_mem _ u⟩, Subtype.ext ?_⟩
      change T ((LinearMap.range (ContinuousLinearMap.adjoint T).toLinearMap).starProjection u) =
        y.1
      rw [← ContinuousLinearMap.comp_apply, comp_starProjection_range_adjoint, ← hu]; rfl⟩

/-- Underlying value of `rangeAdjointEquivRange`. -/
@[simp, grind =] theorem rangeAdjointEquivRange_apply {D E : Type*} [NormedAddCommGroup D]
    [InnerProductSpace ℝ D] [CompleteSpace D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (T : E →L[ℝ] D)
    (x : LinearMap.range (ContinuousLinearMap.adjoint T).toLinearMap) :
    (rangeAdjointEquivRange T x : D) = T x.1 := by rfl

/-- Restriction of `T^*` (`FiniteDimensional ℝ D`) to `\mathrm{im}\,T ≃ₗ[ℝ] \mathrm{im}\,T^*`. -/
def rangeEquivRangeAdjoint {D E : Type*} [NormedAddCommGroup D]
    [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (T : E →L[ℝ] D) :
    LinearMap.range T.toLinearMap ≃ₗ[ℝ]
      LinearMap.range (ContinuousLinearMap.adjoint T).toLinearMap :=
  LinearEquiv.ofBijective
    { toFun := fun x ↦ ⟨ContinuousLinearMap.adjoint T x.1,
        LinearMap.mem_range_self (ContinuousLinearMap.adjoint T).toLinearMap x.1⟩
      map_add' := fun x y ↦ Subtype.ext (map_add (ContinuousLinearMap.adjoint T) x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul (ContinuousLinearMap.adjoint T) c x.1) }
    ⟨fun x y hxy ↦ by
      have hker : x.1 - y.1 ∈ LinearMap.ker (ContinuousLinearMap.adjoint T).toLinearMap := by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub]
        exact sub_eq_zero.mpr (congrArg Subtype.val hxy)
      have h0 : x.1 - y.1 ∈ (⊥ : Submodule ℝ D) :=
        ker_adjoint_inf_range_eq_bot T ▸ ⟨hker, Submodule.sub_mem _ x.2 y.2⟩
      exact Subtype.ext (sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp h0)),
     fun y ↦ by
      obtain ⟨u, hu⟩ := LinearMap.mem_range.mp y.2
      refine ⟨⟨(LinearMap.range T.toLinearMap).starProjection u,
        Submodule.starProjection_apply_mem _ u⟩, Subtype.ext ?_⟩
      change ContinuousLinearMap.adjoint T ((LinearMap.range T.toLinearMap).starProjection u) = y.1
      have hsub : u - (LinearMap.range T.toLinearMap).starProjection u ∈
          LinearMap.ker (ContinuousLinearMap.adjoint T).toLinearMap := by
        rw [← ContinuousLinearMap.orthogonal_range]
        exact Submodule.sub_starProjection_mem_orthogonal u
      have hzero : ContinuousLinearMap.adjoint T u -
          ContinuousLinearMap.adjoint T ((LinearMap.range T.toLinearMap).starProjection u) = 0 := by
        rw [← map_sub]; exact LinearMap.mem_ker.mp hsub
      exact (sub_eq_zero.mp hzero).symm.trans hu⟩

/-- Underlying value of `rangeEquivRangeAdjoint`. -/
@[simp, grind =] theorem rangeEquivRangeAdjoint_apply {D E : Type*} [NormedAddCommGroup D]
    [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (T : E →L[ℝ] D)
    (x : LinearMap.range T.toLinearMap) :
    (rangeEquivRangeAdjoint T x : E) = ContinuousLinearMap.adjoint T x.1 := by rfl

variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
  [Finite (TauCeti.SetLike.Face K)]

/-- Restriction of `B_{d + 1}^*` to `\mathrm{im}\,B_{d + 1} ≃ₗ[ℝ] \mathrm{im}\,B_{d + 1}^*`. -/
def adjointBoundaryUpRangeEquiv (d : ℕ) :
    LinearMap.range (boundaryUp K d).toLinearMap ≃ₗ[ℝ]
      LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap :=
  rangeEquivRangeAdjoint (boundaryUp K d)

/-- Underlying value of `adjointBoundaryUpRangeEquiv`. -/
@[simp, grind =] theorem adjointBoundaryUpRangeEquiv_apply (d : ℕ)
    (θ : LinearMap.range (boundaryUp K d).toLinearMap) :
    (adjointBoundaryUpRangeEquiv K d θ : K.HilbertChain (d + 1)) =
      ContinuousLinearMap.adjoint (boundaryUp K d) θ.1 := by rfl

/-- Restriction of `B_{d + 1}` to `\mathrm{im}\,B_{d + 1}^* ≃ₗ[ℝ] \mathrm{im}\,B_{d + 1}`. -/
def boundaryUpRangeEquiv (d : ℕ) :
    LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap ≃ₗ[ℝ]
      LinearMap.range (boundaryUp K d).toLinearMap :=
  rangeAdjointEquivRange (boundaryUp K d)

/-- Underlying value of `boundaryUpRangeEquiv`. -/
@[simp, grind =] theorem boundaryUpRangeEquiv_apply (d : ℕ)
    (x : LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap) :
    (boundaryUpRangeEquiv K d x : K.HilbertChain d) = boundaryUp K d x.1 := by rfl

/-- Restriction of `B_d` to `\mathrm{im}\,B_d^* ≃ₗ[ℝ] \mathrm{im}\,B_d`. -/
def boundaryDownRangeEquiv (d : ℕ) :
    LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap ≃ₗ[ℝ]
      LinearMap.range (boundaryDown K d).toLinearMap :=
  rangeAdjointEquivRange (boundaryDown K d)

/-- Underlying value of `boundaryDownRangeEquiv`. -/
@[simp, grind =] theorem boundaryDownRangeEquiv_apply (d : ℕ)
    (θ : LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap) :
    (boundaryDownRangeEquiv K d θ : K.PrevHilbertChain d) = boundaryDown K d θ.1 := by rfl

/-- Restriction of `B_d^*` to `\mathrm{im}\,B_d ≃ₗ[ℝ] \mathrm{im}\,B_d^*`. -/
def adjointBoundaryDownRangeEquiv (d : ℕ) :
    LinearMap.range (boundaryDown K d).toLinearMap ≃ₗ[ℝ]
      LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap :=
  rangeEquivRangeAdjoint (boundaryDown K d)

/-- Underlying value of `adjointBoundaryDownRangeEquiv`. -/
@[simp, grind =] theorem adjointBoundaryDownRangeEquiv_apply (d : ℕ)
    (x : LinearMap.range (boundaryDown K d).toLinearMap) :
    (adjointBoundaryDownRangeEquiv K d x : K.HilbertChain d) =
      ContinuousLinearMap.adjoint (boundaryDown K d) x.1 := by rfl

/-- Every output of `upCoupling K d fUp` lies in `\mathrm{im}\,B_{d + 1}`. -/
theorem upCoupling_mem_range (d : ℕ) (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1))
    (x : K.HilbertChain d) :
    upCoupling K d fUp x ∈ LinearMap.range (boundaryUp K d).toLinearMap := by
  rw [upCoupling_apply]; exact LinearMap.mem_range_self (boundaryUp K d).toLinearMap _

/-- Restriction of the upper-coupling vector field `G_d^↑` to `\mathrm{im}\,B_{d + 1}`. -/
def upCouplingOnRange (d : ℕ) (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1))
    (θ : LinearMap.range (boundaryUp K d).toLinearMap) :
    LinearMap.range (boundaryUp K d).toLinearMap :=
  ⟨upCoupling K d fUp θ.1, upCoupling_mem_range K d fUp θ.1⟩

/-- Definitional unfolding of `upCouplingOnRange`. -/
theorem upCouplingOnRange_def (d : ℕ) (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)) :
    upCouplingOnRange K d fUp =
      fun θ ↦ ⟨upCoupling K d fUp θ.1, upCoupling_mem_range K d fUp θ.1⟩ := by rfl

/-- Underlying value of `upCouplingOnRange`. -/
@[simp, grind =] theorem upCouplingOnRange_apply (d : ℕ)
    (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1))
    (θ : LinearMap.range (boundaryUp K d).toLinearMap) :
    (upCouplingOnRange K d fUp θ : K.HilbertChain d) = upCoupling K d fUp θ.1 := by rfl

/-- Pre-Laplacian upper system `x ↦ (B_{d + 1}^* B_{d + 1}) F_d^↑(x)` on
`\mathrm{im}\,B_{d + 1}^*`. -/
def upLaplacianPreSystem (d : ℕ) (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1))
    (x : LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap) :
    LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap :=
  ⟨ContinuousLinearMap.adjoint (boundaryUp K d) (boundaryUp K d (fUp x.1)),
    LinearMap.mem_range_self (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap
      (boundaryUp K d (fUp x.1))⟩

/-- Underlying value of `upLaplacianPreSystem`. -/
@[simp, grind =] theorem upLaplacianPreSystem_apply (d : ℕ)
    (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1))
    (x : LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap) :
    (upLaplacianPreSystem K d fUp x : K.HilbertChain (d + 1)) =
      ContinuousLinearMap.adjoint (boundaryUp K d) (boundaryUp K d (fUp x.1)) := by rfl

/-- Post-Laplacian upper system `y ↦ P_{d + 1} F_d^↑(B_{d + 1}^* B_{d + 1} y)` on
`\mathrm{im}\,B_{d + 1}^*`. -/
def upLaplacianPostSystem (d : ℕ) (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1))
    (y : LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap) :
    LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap :=
  ⟨projDown K (d + 1) (fUp (ContinuousLinearMap.adjoint (boundaryUp K d) (boundaryUp K d y.1))),
    projDown_succ_mem_range K d _⟩

/-- Underlying value of `upLaplacianPostSystem`. -/
@[simp, grind =] theorem upLaplacianPostSystem_apply (d : ℕ)
    (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1))
    (y : LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap) :
    (upLaplacianPostSystem K d fUp y : K.HilbertChain (d + 1)) =
      projDown K (d + 1)
        (fUp (ContinuousLinearMap.adjoint (boundaryUp K d) (boundaryUp K d y.1))) := by rfl

/-- Every output of `downCoupling K d fDown` lies in `\mathrm{im}\,B_d^*`. -/
theorem downCoupling_mem_range (d : ℕ) (fDown : K.PrevHilbertChain d → K.PrevHilbertChain d)
    (x : K.HilbertChain d) :
    downCoupling K d fDown x ∈
      LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap := by
  rw [downCoupling_apply]
  exact LinearMap.mem_range_self (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap _

/-- Restriction of the lower-coupling vector field `G_d^↓` to `\mathrm{im}\,B_d^*`. -/
def downCouplingOnRange (d : ℕ) (fDown : K.PrevHilbertChain d → K.PrevHilbertChain d)
    (θ : LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap) :
    LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap :=
  ⟨downCoupling K d fDown θ.1, downCoupling_mem_range K d fDown θ.1⟩

/-- Definitional unfolding of `downCouplingOnRange`. -/
theorem downCouplingOnRange_def (d : ℕ) (fDown : K.PrevHilbertChain d → K.PrevHilbertChain d) :
    downCouplingOnRange K d fDown =
      fun θ ↦ ⟨downCoupling K d fDown θ.1, downCoupling_mem_range K d fDown θ.1⟩ := by rfl

/-- Underlying value of `downCouplingOnRange`. -/
@[simp, grind =] theorem downCouplingOnRange_apply (d : ℕ)
    (fDown : K.PrevHilbertChain d → K.PrevHilbertChain d)
    (θ : LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap) :
    (downCouplingOnRange K d fDown θ : K.HilbertChain d) = downCoupling K d fDown θ.1 := by rfl

/-- Pre-Laplacian lower system `x ↦ (B_d B_d^*) F_d^↓(x)` on `\mathrm{im}\,B_d`. -/
def downLaplacianPreSystem (d : ℕ) (fDown : K.PrevHilbertChain d → K.PrevHilbertChain d)
    (x : LinearMap.range (boundaryDown K d).toLinearMap) :
    LinearMap.range (boundaryDown K d).toLinearMap :=
  ⟨boundaryDown K d (ContinuousLinearMap.adjoint (boundaryDown K d) (fDown x.1)),
    LinearMap.mem_range_self (boundaryDown K d).toLinearMap
      (ContinuousLinearMap.adjoint (boundaryDown K d) (fDown x.1))⟩

/-- Underlying value of `downLaplacianPreSystem`. -/
@[simp, grind =] theorem downLaplacianPreSystem_apply (d : ℕ)
    (fDown : K.PrevHilbertChain d → K.PrevHilbertChain d)
    (x : LinearMap.range (boundaryDown K d).toLinearMap) :
    (downLaplacianPreSystem K d fDown x : K.PrevHilbertChain d) =
      boundaryDown K d (ContinuousLinearMap.adjoint (boundaryDown K d) (fDown x.1)) := by rfl

/-- Post-Laplacian lower system `y ↦ Q_{d - 1} F_d^↓(B_d B_d^* y)` on `\mathrm{im}\,B_d`. -/
def downLaplacianPostSystem (d : ℕ) (fDown : K.PrevHilbertChain d → K.PrevHilbertChain d)
    (y : LinearMap.range (boundaryDown K d).toLinearMap) :
    LinearMap.range (boundaryDown K d).toLinearMap :=
  ⟨projUpPrev K d (fDown (boundaryDown K d (ContinuousLinearMap.adjoint (boundaryDown K d) y.1))),
    projUpPrev_mem_range K d _⟩

/-- Underlying value of `downLaplacianPostSystem`. -/
@[simp, grind =] theorem downLaplacianPostSystem_apply (d : ℕ)
    (fDown : K.PrevHilbertChain d → K.PrevHilbertChain d)
    (y : LinearMap.range (boundaryDown K d).toLinearMap) :
    (downLaplacianPostSystem K d fDown y : K.PrevHilbertChain d) =
      projUpPrev K d
        (fDown (boundaryDown K d (ContinuousLinearMap.adjoint (boundaryDown K d) y.1))) := by rfl

/-- Linear conjugacy intertwining `G_d^↑|_{\mathrm{im}\,B_{d + 1}}` with
`(B_{d + 1}^* B_{d + 1}) F_d^↑` via `B_{d + 1}^*`. -/
theorem adjointBoundaryUpRangeEquiv_upCouplingOnRange (d : ℕ)
    (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1))
    (θ : LinearMap.range (boundaryUp K d).toLinearMap) :
    adjointBoundaryUpRangeEquiv K d (upCouplingOnRange K d fUp θ) =
      upLaplacianPreSystem K d fUp (adjointBoundaryUpRangeEquiv K d θ) := by
  refine Subtype.ext ?_; simp [upCoupling_apply]

/-- Linear conjugacy intertwining `P_{d + 1} F_d^↑(B_{d + 1}^* B_{d + 1} ·)` with
`G_d^↑|_{\mathrm{im}\,B_{d + 1}}` via `B_{d + 1}`. -/
theorem boundaryUpRangeEquiv_upLaplacianPostSystem (d : ℕ)
    (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1))
    (y : LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap) :
    boundaryUpRangeEquiv K d (upLaplacianPostSystem K d fUp y) =
      upCouplingOnRange K d fUp (boundaryUpRangeEquiv K d y) := by
  refine Subtype.ext ?_
  have h := DFunLike.congr_fun (boundaryUp_comp_projDown_succ K d)
    (fUp (ContinuousLinearMap.adjoint (boundaryUp K d) (boundaryUp K d y.1)))
  simpa only [boundaryUpRangeEquiv_apply, upLaplacianPostSystem_apply, upCouplingOnRange_apply,
    upCoupling_apply, ContinuousLinearMap.comp_apply] using h

/-- Linear conjugacy intertwining `G_d^↓|_{\mathrm{im}\,B_d^*}` with `(B_d B_d^*) F_d^↓` via
`B_d`. -/
theorem boundaryDownRangeEquiv_downCouplingOnRange (d : ℕ)
    (fDown : K.PrevHilbertChain d → K.PrevHilbertChain d)
    (θ : LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap) :
    boundaryDownRangeEquiv K d (downCouplingOnRange K d fDown θ) =
      downLaplacianPreSystem K d fDown (boundaryDownRangeEquiv K d θ) := by
  refine Subtype.ext ?_; simp [downCoupling_apply]

/-- Linear conjugacy intertwining `Q_{d - 1} F_d^↓(B_d B_d^* ·)` with
`G_d^↓|_{\mathrm{im}\,B_d^*}` via `B_d^*`. -/
theorem adjointBoundaryDownRangeEquiv_downLaplacianPostSystem (d : ℕ)
    (fDown : K.PrevHilbertChain d → K.PrevHilbertChain d)
    (y : LinearMap.range (boundaryDown K d).toLinearMap) :
    adjointBoundaryDownRangeEquiv K d (downLaplacianPostSystem K d fDown y) =
      downCouplingOnRange K d fDown (adjointBoundaryDownRangeEquiv K d y) := by
  refine Subtype.ext ?_
  have h := DFunLike.congr_fun (adjoint_boundaryDown_comp_projUpPrev K d)
    (fDown (boundaryDown K d (ContinuousLinearMap.adjoint (boundaryDown K d) y.1)))
  simpa only [adjointBoundaryDownRangeEquiv_apply, downLaplacianPostSystem_apply,
    downCouplingOnRange_apply, downCoupling_apply, ContinuousLinearMap.comp_apply] using h

/-- Linear intertwining lifts to an equivalence of ODE solutions. -/
theorem hasDerivAt_comp_iff_of_intertwining {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗ[ℝ] F) {X : E → E} {Y : F → F}
    (hconj : ∀ x, e (X x) = Y (e x)) (γ : ℝ → E) :
    (∀ t, HasDerivAt γ (X (γ t)) t) ↔ (∀ t, HasDerivAt (fun s ↦ e (γ s)) (Y (e (γ t))) t) := by
  let eCLM : E ≃L[ℝ] F := e.toContinuousLinearEquiv
  refine ⟨fun h t ↦ ?_, fun h t ↦ ?_⟩
  · have hd : HasDerivAt (fun s ↦ e (γ s)) (e (X (γ t))) t :=
      eCLM.hasFDerivAt.comp_hasDerivAt t (h t)
    rwa [hconj] at hd
  · have hd : HasDerivAt (fun s ↦ e.symm (e (γ s))) (e.symm (Y (e (γ t)))) t :=
      eCLM.symm.hasFDerivAt.comp_hasDerivAt t (h t)
    have hcomp : (fun s ↦ e.symm (e (γ s))) = γ := funext fun s ↦ e.symm_apply_apply (γ s)
    have hrhs : e.symm (Y (e (γ t))) = X (γ t) := by rw [← hconj]; exact e.symm_apply_apply _
    rwa [hcomp, hrhs] at hd

/-- ODE conjugacy between `θ' = G_d^↑(θ)` on `\mathrm{im}\,B_{d + 1}` and
`x' = (B_{d + 1}^* B_{d + 1}) F_d^↑(x)` on `\mathrm{im}\,B_{d + 1}^*`. -/
theorem hasDerivAt_upCouplingOnRange_iff_upLaplacianPreSystem (d : ℕ)
    (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1))
    (θ : ℝ → LinearMap.range (boundaryUp K d).toLinearMap) :
    (∀ t, HasDerivAt θ (upCouplingOnRange K d fUp (θ t)) t) ↔
      (∀ t, HasDerivAt (fun s ↦ adjointBoundaryUpRangeEquiv K d (θ s))
        (upLaplacianPreSystem K d fUp (adjointBoundaryUpRangeEquiv K d (θ t))) t) :=
  hasDerivAt_comp_iff_of_intertwining (adjointBoundaryUpRangeEquiv K d)
    (X := upCouplingOnRange K d fUp) (Y := upLaplacianPreSystem K d fUp)
    (adjointBoundaryUpRangeEquiv_upCouplingOnRange K d fUp) θ

/-- ODE conjugacy between `y' = P_{d + 1} F_d^↑(B_{d + 1}^* B_{d + 1} y)` on
`\mathrm{im}\,B_{d + 1}^*` and `θ' = G_d^↑(θ)` on `\mathrm{im}\,B_{d + 1}`. -/
theorem hasDerivAt_upLaplacianPostSystem_iff_upCouplingOnRange (d : ℕ)
    (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1))
    (y : ℝ → LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap) :
    (∀ t, HasDerivAt y (upLaplacianPostSystem K d fUp (y t)) t) ↔
      (∀ t, HasDerivAt (fun s ↦ boundaryUpRangeEquiv K d (y s))
        (upCouplingOnRange K d fUp (boundaryUpRangeEquiv K d (y t))) t) :=
  hasDerivAt_comp_iff_of_intertwining (boundaryUpRangeEquiv K d)
    (X := upLaplacianPostSystem K d fUp) (Y := upCouplingOnRange K d fUp)
    (boundaryUpRangeEquiv_upLaplacianPostSystem K d fUp) y

/-- ODE conjugacy between `θ' = G_d^↓(θ)` on `\mathrm{im}\,B_d^*` and
`x' = (B_d B_d^*) F_d^↓(x)` on `\mathrm{im}\,B_d`. -/
theorem hasDerivAt_downCouplingOnRange_iff_downLaplacianPreSystem (d : ℕ)
    (fDown : K.PrevHilbertChain d → K.PrevHilbertChain d)
    (θ : ℝ → LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap) :
    (∀ t, HasDerivAt θ (downCouplingOnRange K d fDown (θ t)) t) ↔
      (∀ t, HasDerivAt (fun s ↦ boundaryDownRangeEquiv K d (θ s))
        (downLaplacianPreSystem K d fDown (boundaryDownRangeEquiv K d (θ t))) t) :=
  hasDerivAt_comp_iff_of_intertwining (boundaryDownRangeEquiv K d)
    (X := downCouplingOnRange K d fDown) (Y := downLaplacianPreSystem K d fDown)
    (boundaryDownRangeEquiv_downCouplingOnRange K d fDown) θ

/-- ODE conjugacy between `y' = Q_{d - 1} F_d^↓(B_d B_d^* y)` on `\mathrm{im}\,B_d` and
`θ' = G_d^↓(θ)` on `\mathrm{im}\,B_d^*`. -/
theorem hasDerivAt_downLaplacianPostSystem_iff_downCouplingOnRange (d : ℕ)
    (fDown : K.PrevHilbertChain d → K.PrevHilbertChain d)
    (y : ℝ → LinearMap.range (boundaryDown K d).toLinearMap) :
    (∀ t, HasDerivAt y (downLaplacianPostSystem K d fDown (y t)) t) ↔
      (∀ t, HasDerivAt (fun s ↦ adjointBoundaryDownRangeEquiv K d (y s))
        (downCouplingOnRange K d fDown (adjointBoundaryDownRangeEquiv K d (y t))) t) :=
  hasDerivAt_comp_iff_of_intertwining (adjointBoundaryDownRangeEquiv K d)
    (X := downLaplacianPostSystem K d fDown) (Y := downCouplingOnRange K d fDown)
    (adjointBoundaryDownRangeEquiv_downLaplacianPostSystem K d fDown) y

end RangeEquivalences

/-! ### 2. Restricted Laplacians `L^↑_D` and `L^↓_d` -/

section RestrictedLaplacians

/-- Any strictly positive-definite operator on a real inner product space is injective. -/
theorem injective_of_forall_inner_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : E →L[ℝ] E} (hpos : ∀ x : E, x ≠ 0 → 0 < ⟪L x, x⟫_ℝ) : Function.Injective L := by
  rw [injective_iff_map_eq_zero]
  intro x hx; by_contra hne
  have hlt := hpos x hne; rw [hx, inner_zero_left] at hlt; exact lt_irrefl 0 hlt

/-- Any strictly positive-definite operator on a finite-dimensional real inner product space is a
continuous linear equivalence. -/
def continuousLinearEquivOfPosDef {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : E →L[ℝ] E) (hpos : ∀ x : E, x ≠ 0 → 0 < ⟪L x, x⟫_ℝ) :
    E ≃L[ℝ] E :=
  (LinearEquiv.ofBijective L.toLinearMap
    ⟨injective_of_forall_inner_pos hpos,
      LinearMap.injective_iff_surjective.mp
        (injective_of_forall_inner_pos hpos)⟩).toContinuousLinearEquiv

/-- Evaluation of `continuousLinearEquivOfPosDef`. -/
@[simp, grind =] theorem continuousLinearEquivOfPosDef_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : E →L[ℝ] E)
    (hpos : ∀ x : E, x ≠ 0 → 0 < ⟪L x, x⟫_ℝ) (x : E) :
    continuousLinearEquivOfPosDef L hpos x = L x := by rfl

variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
  [Finite (TauCeti.SetLike.Face K)]

/-- Restricted upper Laplacian `L_D^↑ = (B_D^* B_D)|_{\mathrm{im}\,B_D^*}`. -/
def upRestrictedLaplacian (D : ℕ) :
    LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K D)).toLinearMap →L[ℝ]
      LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K D)).toLinearMap :=
  ((ContinuousLinearMap.adjoint (boundaryDown K D)).comp
    ((boundaryDown K D).comp (Submodule.subtypeL _))).codRestrict _ fun v ↦
      LinearMap.mem_range_self (ContinuousLinearMap.adjoint (boundaryDown K D)).toLinearMap
        (boundaryDown K D v.1)

/-- Definitional unfolding of `upRestrictedLaplacian`. -/
theorem upRestrictedLaplacian_def (D : ℕ) :
    upRestrictedLaplacian K D =
      ((ContinuousLinearMap.adjoint (boundaryDown K D)).comp
        ((boundaryDown K D).comp (Submodule.subtypeL _))).codRestrict _ fun v ↦
          LinearMap.mem_range_self (ContinuousLinearMap.adjoint (boundaryDown K D)).toLinearMap
            (boundaryDown K D v.1) := by rfl

/-- Underlying value of `upRestrictedLaplacian`. -/
@[simp, grind =] theorem upRestrictedLaplacian_apply (D : ℕ)
    (v : LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K D)).toLinearMap) :
    (upRestrictedLaplacian K D v : K.HilbertChain D) =
      ContinuousLinearMap.adjoint (boundaryDown K D) (boundaryDown K D v.1) := by rfl

/-- Restricted coboundary Laplacian `L_{d+1}^↑` on `\mathrm{im}\,B_{d+1}^*`. -/
def upCoboundaryLaplacian (d : ℕ) :
    LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap →L[ℝ]
      LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap :=
  ((ContinuousLinearMap.adjoint (boundaryUp K d)).comp
    ((boundaryUp K d).comp (Submodule.subtypeL _))).codRestrict _ fun v ↦
      LinearMap.mem_range_self (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap
        (boundaryUp K d v.1)

/-- Definitional unfolding of `upCoboundaryLaplacian`. -/
theorem upCoboundaryLaplacian_def (d : ℕ) :
    upCoboundaryLaplacian K d =
      ((ContinuousLinearMap.adjoint (boundaryUp K d)).comp
        ((boundaryUp K d).comp (Submodule.subtypeL _))).codRestrict _ fun v ↦
          LinearMap.mem_range_self (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap
            (boundaryUp K d v.1) := by rfl

/-- Underlying value of `upCoboundaryLaplacian`. -/
@[simp, grind =] theorem upCoboundaryLaplacian_apply (d : ℕ)
    (v : LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap) :
    (upCoboundaryLaplacian K d v : K.HilbertChain (d + 1)) =
      ContinuousLinearMap.adjoint (boundaryUp K d) (boundaryUp K d v.1) := by rfl

/-- Restricted lower Laplacian `L_d^↓ = (B_d B_d^*)|_{\mathrm{im}\,B_d}`. -/
def downRestrictedLaplacian (d : ℕ) :
    LinearMap.range (boundaryDown K d).toLinearMap →L[ℝ]
      LinearMap.range (boundaryDown K d).toLinearMap :=
  ((boundaryDown K d).comp
    ((ContinuousLinearMap.adjoint (boundaryDown K d)).comp
      (Submodule.subtypeL _))).codRestrict _ fun v ↦
        LinearMap.mem_range_self (boundaryDown K d).toLinearMap
          (ContinuousLinearMap.adjoint (boundaryDown K d) v.1)

/-- Definitional unfolding of `downRestrictedLaplacian`. -/
theorem downRestrictedLaplacian_def (d : ℕ) :
    downRestrictedLaplacian K d =
      ((boundaryDown K d).comp
        ((ContinuousLinearMap.adjoint (boundaryDown K d)).comp
          (Submodule.subtypeL _))).codRestrict _ fun v ↦
            LinearMap.mem_range_self (boundaryDown K d).toLinearMap
              (ContinuousLinearMap.adjoint (boundaryDown K d) v.1) := by rfl

/-- Underlying value of `downRestrictedLaplacian`. -/
@[simp, grind =] theorem downRestrictedLaplacian_apply (d : ℕ)
    (v : LinearMap.range (boundaryDown K d).toLinearMap) :
    (downRestrictedLaplacian K d v : K.PrevHilbertChain d) =
      boundaryDown K d (ContinuousLinearMap.adjoint (boundaryDown K d) v.1) := by rfl

/-- Self-adjointness of `upRestrictedLaplacian`. -/
theorem isSelfAdjoint_upRestrictedLaplacian (D : ℕ) :
    IsSelfAdjoint (upRestrictedLaplacian K D) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro u v
  change ⟪ContinuousLinearMap.adjoint (boundaryDown K D) (boundaryDown K D u.1), v.1⟫_ℝ =
    ⟪u.1, ContinuousLinearMap.adjoint (boundaryDown K D) (boundaryDown K D v.1)⟫_ℝ
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]

/-- Norm-square quadratic form identity for `upRestrictedLaplacian`. -/
theorem inner_upRestrictedLaplacian_self (D : ℕ)
    (v : LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K D)).toLinearMap) :
    ⟪upRestrictedLaplacian K D v, v⟫_ℝ = ‖boundaryDown K D v.1‖ ^ 2 := by
  change ⟪ContinuousLinearMap.adjoint (boundaryDown K D) (boundaryDown K D v.1), v.1⟫_ℝ =
    ‖boundaryDown K D v.1‖ ^ 2
  rw [ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]

/-- Strict positive definiteness of `upRestrictedLaplacian`. -/
theorem inner_upRestrictedLaplacian_pos (D : ℕ)
    {v : LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K D)).toLinearMap}
    (hv : v ≠ 0) : 0 < ⟪upRestrictedLaplacian K D v, v⟫_ℝ := by
  rw [inner_upRestrictedLaplacian_self]
  refine sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun hzero ↦ hv ?_)
  have h0 : v.1 ∈ (⊥ : Submodule ℝ (K.HilbertChain D)) :=
    ker_inf_range_adjoint_eq_bot (boundaryDown K D) ▸ ⟨hzero, v.2⟩
  exact Subtype.ext ((Submodule.mem_bot ℝ).mp h0)

/-- Every real eigenvalue of `upRestrictedLaplacian` is strictly positive. -/
theorem eigenvalue_pos_of_upRestrictedLaplacian (D : ℕ) {lam : ℝ}
    {v : LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K D)).toLinearMap}
    (hv : v ≠ 0) (heig : upRestrictedLaplacian K D v = lam • v) : 0 < lam := by
  have hpos := inner_upRestrictedLaplacian_pos K D hv
  rw [heig, real_inner_smul_left, real_inner_self_eq_norm_sq] at hpos
  exact pos_of_mul_pos_left hpos (sq_nonneg _)

/-- Invertibility of `upRestrictedLaplacian` as a continuous linear equivalence. -/
def upRestrictedLaplacianEquiv (D : ℕ) :
    LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K D)).toLinearMap ≃L[ℝ]
      LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K D)).toLinearMap :=
  continuousLinearEquivOfPosDef (upRestrictedLaplacian K D)
    (fun _ hv ↦ inner_upRestrictedLaplacian_pos K D hv)

/-- Evaluation of `upRestrictedLaplacianEquiv`. -/
@[simp, grind =] theorem upRestrictedLaplacianEquiv_apply (D : ℕ)
    (v : LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K D)).toLinearMap) :
    upRestrictedLaplacianEquiv K D v = upRestrictedLaplacian K D v := by rfl

/-- Self-adjointness of `upCoboundaryLaplacian`. -/
theorem isSelfAdjoint_upCoboundaryLaplacian (d : ℕ) :
    IsSelfAdjoint (upCoboundaryLaplacian K d) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro u v
  change ⟪ContinuousLinearMap.adjoint (boundaryUp K d) (boundaryUp K d u.1), v.1⟫_ℝ =
    ⟪u.1, ContinuousLinearMap.adjoint (boundaryUp K d) (boundaryUp K d v.1)⟫_ℝ
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]

/-- Norm-square quadratic form identity for `upCoboundaryLaplacian`. -/
theorem inner_upCoboundaryLaplacian_self (d : ℕ)
    (v : LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap) :
    ⟪upCoboundaryLaplacian K d v, v⟫_ℝ = ‖boundaryUp K d v.1‖ ^ 2 := by
  change ⟪ContinuousLinearMap.adjoint (boundaryUp K d) (boundaryUp K d v.1), v.1⟫_ℝ =
    ‖boundaryUp K d v.1‖ ^ 2
  rw [ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]

/-- Strict positive definiteness of `upCoboundaryLaplacian`. -/
theorem inner_upCoboundaryLaplacian_pos (d : ℕ)
    {v : LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap}
    (hv : v ≠ 0) : 0 < ⟪upCoboundaryLaplacian K d v, v⟫_ℝ := by
  rw [inner_upCoboundaryLaplacian_self]
  refine sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun hzero ↦ hv ?_)
  have h0 : v.1 ∈ (⊥ : Submodule ℝ (K.HilbertChain (d + 1))) :=
    ker_inf_range_adjoint_eq_bot (boundaryUp K d) ▸ ⟨hzero, v.2⟩
  exact Subtype.ext ((Submodule.mem_bot ℝ).mp h0)

/-- Every real eigenvalue of `upCoboundaryLaplacian` is strictly positive. -/
theorem eigenvalue_pos_of_upCoboundaryLaplacian (d : ℕ) {lam : ℝ}
    {v : LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap}
    (hv : v ≠ 0) (heig : upCoboundaryLaplacian K d v = lam • v) : 0 < lam := by
  have hpos := inner_upCoboundaryLaplacian_pos K d hv
  rw [heig, real_inner_smul_left, real_inner_self_eq_norm_sq] at hpos
  exact pos_of_mul_pos_left hpos (sq_nonneg _)

/-- Invertibility of `upCoboundaryLaplacian` as a continuous linear equivalence. -/
def upCoboundaryLaplacianEquiv (d : ℕ) :
    LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap ≃L[ℝ]
      LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap :=
  continuousLinearEquivOfPosDef (upCoboundaryLaplacian K d)
    (fun _ hv ↦ inner_upCoboundaryLaplacian_pos K d hv)

/-- Evaluation of `upCoboundaryLaplacianEquiv`. -/
@[simp, grind =] theorem upCoboundaryLaplacianEquiv_apply (d : ℕ)
    (v : LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap) :
    upCoboundaryLaplacianEquiv K d v = upCoboundaryLaplacian K d v := by rfl

/-- Self-adjointness of `downRestrictedLaplacian`. -/
theorem isSelfAdjoint_downRestrictedLaplacian (d : ℕ) :
    IsSelfAdjoint (downRestrictedLaplacian K d) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro u v
  calc ⟪boundaryDown K d (ContinuousLinearMap.adjoint (boundaryDown K d) u.1), v.1⟫_ℝ
      = ⟪ContinuousLinearMap.adjoint (boundaryDown K d) u.1,
          ContinuousLinearMap.adjoint (boundaryDown K d) v.1⟫_ℝ := by
        rw [← ContinuousLinearMap.adjoint_inner_right]
    _ = ⟪u.1, boundaryDown K d (ContinuousLinearMap.adjoint (boundaryDown K d) v.1)⟫_ℝ := by
        rw [ContinuousLinearMap.adjoint_inner_left]

/-- Norm-square quadratic form identity for `downRestrictedLaplacian`. -/
theorem inner_downRestrictedLaplacian_self (d : ℕ)
    (v : LinearMap.range (boundaryDown K d).toLinearMap) :
    ⟪downRestrictedLaplacian K d v, v⟫_ℝ =
      ‖ContinuousLinearMap.adjoint (boundaryDown K d) v.1‖ ^ 2 := by
  change ⟪boundaryDown K d (ContinuousLinearMap.adjoint (boundaryDown K d) v.1), v.1⟫_ℝ =
    ‖ContinuousLinearMap.adjoint (boundaryDown K d) v.1‖ ^ 2
  rw [← ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]

/-- Strict positive definiteness of `downRestrictedLaplacian`. -/
theorem inner_downRestrictedLaplacian_pos (d : ℕ)
    {v : LinearMap.range (boundaryDown K d).toLinearMap} (hv : v ≠ 0) :
    0 < ⟪downRestrictedLaplacian K d v, v⟫_ℝ := by
  rw [inner_downRestrictedLaplacian_self]
  refine sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun hzero ↦ hv ?_)
  have h0 : v.1 ∈ (⊥ : Submodule ℝ (K.PrevHilbertChain d)) :=
    ker_adjoint_inf_range_eq_bot (boundaryDown K d) ▸ ⟨hzero, v.2⟩
  exact Subtype.ext ((Submodule.mem_bot ℝ).mp h0)

/-- Every real eigenvalue of `downRestrictedLaplacian` is strictly positive. -/
theorem eigenvalue_pos_of_downRestrictedLaplacian (d : ℕ) {lam : ℝ}
    {v : LinearMap.range (boundaryDown K d).toLinearMap}
    (hv : v ≠ 0) (heig : downRestrictedLaplacian K d v = lam • v) : 0 < lam := by
  have hpos := inner_downRestrictedLaplacian_pos K d hv
  rw [heig, real_inner_smul_left, real_inner_self_eq_norm_sq] at hpos
  exact pos_of_mul_pos_left hpos (sq_nonneg _)

/-- Invertibility of `downRestrictedLaplacian` as a continuous linear equivalence. -/
def downRestrictedLaplacianEquiv (d : ℕ) :
    LinearMap.range (boundaryDown K d).toLinearMap ≃L[ℝ]
      LinearMap.range (boundaryDown K d).toLinearMap :=
  continuousLinearEquivOfPosDef (downRestrictedLaplacian K d)
    (fun _ hv ↦ inner_downRestrictedLaplacian_pos K d hv)

/-- Evaluation of `downRestrictedLaplacianEquiv`. -/
@[simp, grind =] theorem downRestrictedLaplacianEquiv_apply (d : ℕ)
    (v : LinearMap.range (boundaryDown K d).toLinearMap) :
    downRestrictedLaplacianEquiv K d v = downRestrictedLaplacian K d v := by rfl

/-- Canonical-subspace pre-conjugacy `B_{d + 1}^* ∘ G_d^↑ = (L_{d + 1}^↑ ∘ f) ∘ B_{d + 1}^*`. -/
theorem adjointBoundaryUpRangeEquiv_upCoupling_canonical (d : ℕ)
    (f : LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap →
      LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap)
    {fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)}
    (hUp : UpEquiv K (d + 1) fUp (upSubspaceMapEquivCanonicalRep K d f).1)
    (θ : LinearMap.range (boundaryUp K d).toLinearMap) :
    adjointBoundaryUpRangeEquiv K d (upCouplingOnRange K d fUp θ) =
      upCoboundaryLaplacian K d (f (adjointBoundaryUpRangeEquiv K d θ)) := by
  have heq := congrFun ((upCoupling_eq_iff K d _ _).mpr hUp) θ.1
  have hmem : ContinuousLinearMap.adjoint (boundaryUp K d) θ.1 ∈
      LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap :=
    LinearMap.mem_range_self (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap θ.1
  have harg : (⟨projDown K (d + 1) (ContinuousLinearMap.adjoint (boundaryUp K d) θ.1),
      projDown_succ_mem_range K d _⟩ :
      LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap) =
      adjointBoundaryUpRangeEquiv K d θ := Subtype.ext (projDown_succ_eq_self_of_mem K hmem)
  refine Subtype.ext ?_
  rw [adjointBoundaryUpRangeEquiv_apply, upCouplingOnRange_apply, heq, upCoupling_apply,
    upSubspaceMapEquivCanonicalRep_apply, upCoboundaryLaplacian_apply, harg]

/-- Canonical-subspace post-conjugacy `B_{d + 1} ∘ (f ∘ L_{d + 1}^↑) = G_d^↑ ∘ B_{d + 1}`. -/
theorem boundaryUpRangeEquiv_comp_upCoboundaryLaplacian (d : ℕ)
    (f : LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap →
      LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap)
    {fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)}
    (hUp : UpEquiv K (d + 1) fUp (upSubspaceMapEquivCanonicalRep K d f).1)
    (y : LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap) :
    boundaryUpRangeEquiv K d (f (upCoboundaryLaplacian K d y)) =
      upCouplingOnRange K d fUp (boundaryUpRangeEquiv K d y) := by
  have heq := congrFun ((upCoupling_eq_iff K d _ _).mpr hUp) (boundaryUp K d y.1)
  have hmem : ContinuousLinearMap.adjoint (boundaryUp K d) (boundaryUp K d y.1) ∈
      LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap :=
    LinearMap.mem_range_self (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap _
  have harg : (⟨projDown K (d + 1)
      (ContinuousLinearMap.adjoint (boundaryUp K d) (boundaryUp K d y.1)),
      projDown_succ_mem_range K d _⟩ :
      LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap) =
      upCoboundaryLaplacian K d y := Subtype.ext (projDown_succ_eq_self_of_mem K hmem)
  refine Subtype.ext ?_
  rw [boundaryUpRangeEquiv_apply, upCouplingOnRange_apply, boundaryUpRangeEquiv_apply, heq,
    upCoupling_apply, upSubspaceMapEquivCanonicalRep_apply, harg]

/-- Canonical-subspace pre-conjugacy `B_d ∘ G_d^↓ = (L_d^↓ ∘ g) ∘ B_d`. -/
theorem boundaryDownRangeEquiv_downCoupling_canonical (d : ℕ)
    (g : LinearMap.range (boundaryDown K d).toLinearMap →
      LinearMap.range (boundaryDown K d).toLinearMap)
    {fDown : K.PrevHilbertChain d → K.PrevHilbertChain d}
    (hDown : DownEquivPrev K d fDown (downSubspaceMapEquivCanonicalPrevRep K d g).1)
    (θ : LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap) :
    boundaryDownRangeEquiv K d (downCouplingOnRange K d fDown θ) =
      downRestrictedLaplacian K d (g (boundaryDownRangeEquiv K d θ)) := by
  have heq := congrFun ((downCoupling_eq_iff K d _ _).mpr hDown) θ.1
  have hmem : boundaryDown K d θ.1 ∈ LinearMap.range (boundaryDown K d).toLinearMap :=
    LinearMap.mem_range_self (boundaryDown K d).toLinearMap θ.1
  have harg : (⟨projUpPrev K d (boundaryDown K d θ.1), projUpPrev_mem_range K d _⟩ :
      LinearMap.range (boundaryDown K d).toLinearMap) = boundaryDownRangeEquiv K d θ :=
    Subtype.ext (projUpPrev_eq_self_of_mem K hmem)
  refine Subtype.ext ?_
  rw [boundaryDownRangeEquiv_apply, downCouplingOnRange_apply, heq, downCoupling_apply,
    downSubspaceMapEquivCanonicalPrevRep_apply, downRestrictedLaplacian_apply, harg]

/-- Canonical-subspace post-conjugacy `B_d^* ∘ (g ∘ L_d^↓) = G_d^↓ ∘ B_d^*`. -/
theorem adjointBoundaryDownRangeEquiv_comp_downRestrictedLaplacian (d : ℕ)
    (g : LinearMap.range (boundaryDown K d).toLinearMap →
      LinearMap.range (boundaryDown K d).toLinearMap)
    {fDown : K.PrevHilbertChain d → K.PrevHilbertChain d}
    (hDown : DownEquivPrev K d fDown (downSubspaceMapEquivCanonicalPrevRep K d g).1)
    (y : LinearMap.range (boundaryDown K d).toLinearMap) :
    adjointBoundaryDownRangeEquiv K d (g (downRestrictedLaplacian K d y)) =
      downCouplingOnRange K d fDown (adjointBoundaryDownRangeEquiv K d y) := by
  have heq := congrFun ((downCoupling_eq_iff K d _ _).mpr hDown)
    (ContinuousLinearMap.adjoint (boundaryDown K d) y.1)
  have hmem : boundaryDown K d (ContinuousLinearMap.adjoint (boundaryDown K d) y.1) ∈
      LinearMap.range (boundaryDown K d).toLinearMap :=
    LinearMap.mem_range_self (boundaryDown K d).toLinearMap _
  have harg : (⟨projUpPrev K d
      (boundaryDown K d (ContinuousLinearMap.adjoint (boundaryDown K d) y.1)),
      projUpPrev_mem_range K d _⟩ : LinearMap.range (boundaryDown K d).toLinearMap) =
      downRestrictedLaplacian K d y := Subtype.ext (projUpPrev_eq_self_of_mem K hmem)
  refine Subtype.ext ?_
  rw [adjointBoundaryDownRangeEquiv_apply, downCouplingOnRange_apply,
    adjointBoundaryDownRangeEquiv_apply, heq, downCoupling_apply,
    downSubspaceMapEquivCanonicalPrevRep_apply, harg]

/-- ODE conjugacy between `θ' = G_d^↑(θ)` and `x' = L_{d + 1}^↑(f(x))`. -/
theorem hasDerivAt_upCoupling_canonical_iff_pre (d : ℕ)
    (f : LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap →
      LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap)
    {fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)}
    (hUp : UpEquiv K (d + 1) fUp (upSubspaceMapEquivCanonicalRep K d f).1)
    (θ : ℝ → LinearMap.range (boundaryUp K d).toLinearMap) :
    (∀ t, HasDerivAt θ (upCouplingOnRange K d fUp (θ t)) t) ↔
      (∀ t, HasDerivAt (fun s ↦ adjointBoundaryUpRangeEquiv K d (θ s))
        (upCoboundaryLaplacian K d (f (adjointBoundaryUpRangeEquiv K d (θ t)))) t) :=
  hasDerivAt_comp_iff_of_intertwining (adjointBoundaryUpRangeEquiv K d)
    (X := upCouplingOnRange K d fUp) (Y := fun x ↦ upCoboundaryLaplacian K d (f x))
    (adjointBoundaryUpRangeEquiv_upCoupling_canonical K d f hUp) θ

/-- ODE conjugacy between `y' = f(L_{d + 1}^↑(y))` and `θ' = G_d^↑(θ)`. -/
theorem hasDerivAt_upCoupling_canonical_iff_post (d : ℕ)
    (f : LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap →
      LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap)
    {fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)}
    (hUp : UpEquiv K (d + 1) fUp (upSubspaceMapEquivCanonicalRep K d f).1)
    (y : ℝ → LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap) :
    (∀ t, HasDerivAt y (f (upCoboundaryLaplacian K d (y t))) t) ↔
      (∀ t, HasDerivAt (fun s ↦ boundaryUpRangeEquiv K d (y s))
        (upCouplingOnRange K d fUp (boundaryUpRangeEquiv K d (y t))) t) :=
  hasDerivAt_comp_iff_of_intertwining (boundaryUpRangeEquiv K d)
    (X := fun u ↦ f (upCoboundaryLaplacian K d u)) (Y := upCouplingOnRange K d fUp)
    (boundaryUpRangeEquiv_comp_upCoboundaryLaplacian K d f hUp) y

/-- ODE conjugacy between `θ' = G_d^↓(θ)` and `x' = L_d^↓(g(x))`. -/
theorem hasDerivAt_downCoupling_canonical_iff_pre (d : ℕ)
    (g : LinearMap.range (boundaryDown K d).toLinearMap →
      LinearMap.range (boundaryDown K d).toLinearMap)
    {fDown : K.PrevHilbertChain d → K.PrevHilbertChain d}
    (hDown : DownEquivPrev K d fDown (downSubspaceMapEquivCanonicalPrevRep K d g).1)
    (θ : ℝ → LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap) :
    (∀ t, HasDerivAt θ (downCouplingOnRange K d fDown (θ t)) t) ↔
      (∀ t, HasDerivAt (fun s ↦ boundaryDownRangeEquiv K d (θ s))
        (downRestrictedLaplacian K d (g (boundaryDownRangeEquiv K d (θ t)))) t) :=
  hasDerivAt_comp_iff_of_intertwining (boundaryDownRangeEquiv K d)
    (X := downCouplingOnRange K d fDown) (Y := fun x ↦ downRestrictedLaplacian K d (g x))
    (boundaryDownRangeEquiv_downCoupling_canonical K d g hDown) θ

/-- ODE conjugacy between `y' = g(L_d^↓(y))` and `θ' = G_d^↓(θ)`. -/
theorem hasDerivAt_downCoupling_canonical_iff_post (d : ℕ)
    (g : LinearMap.range (boundaryDown K d).toLinearMap →
      LinearMap.range (boundaryDown K d).toLinearMap)
    {fDown : K.PrevHilbertChain d → K.PrevHilbertChain d}
    (hDown : DownEquivPrev K d fDown (downSubspaceMapEquivCanonicalPrevRep K d g).1)
    (y : ℝ → LinearMap.range (boundaryDown K d).toLinearMap) :
    (∀ t, HasDerivAt y (g (downRestrictedLaplacian K d (y t))) t) ↔
      (∀ t, HasDerivAt (fun s ↦ adjointBoundaryDownRangeEquiv K d (y s))
        (downCouplingOnRange K d fDown (adjointBoundaryDownRangeEquiv K d (y t))) t) :=
  hasDerivAt_comp_iff_of_intertwining (adjointBoundaryDownRangeEquiv K d)
    (X := fun u ↦ g (downRestrictedLaplacian K d u)) (Y := downCouplingOnRange K d fDown)
    (adjointBoundaryDownRangeEquiv_comp_downRestrictedLaplacian K d g hDown) y

end RestrictedLaplacians

end Papers.arxiv_2204_08350
