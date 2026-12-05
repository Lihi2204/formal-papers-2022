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

public import Papers.arxiv_2204_08350.Model

/-!
# Coupling Equivalence Classes, Canonical Representatives, and Concrete Complexes

Formalization of coupling equivalence relations (`UpEquiv`, `DownEquiv`, `DownEquivPrev`),
canonical representatives (`upCanonicalRep`, `downCanonicalRep`, `downCanonicalPrevRep`),
bijective correspondence between equivalence classes and realized coupling operators, subspace
reductions, the diamond simplicial complex, and a counterexample on the `3`-cycle `C₃` refuting
the literal double-adjoint formula `B_d^T F_d^↓ B_d^T` in place of `B_d^T F_d^↓ B_d`.
-/

public section
noncomputable section

namespace Papers.arxiv_2204_08350

open AbstractSimplicialComplex
open scoped InnerProductSpace

universe u

/-! ### 1. Coupling equivalence classes, canonical representatives, and reductions -/

section CouplingEquivAndReduction
variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
  [Finite (TauCeti.SetLike.Face K)]

/-- Canonical representative `P_d ∘ A ∘ P_d` under upper coupling equivalence. -/
def upCanonicalRep (d : ℕ) (A : K.HilbertChain d → K.HilbertChain d) :
    K.HilbertChain d → K.HilbertChain d := fun x ↦ projDown K d (A (projDown K d x))

/-- Definitional unfolding of `upCanonicalRep`. -/
theorem upCanonicalRep_def (d : ℕ) (A : K.HilbertChain d → K.HilbertChain d) :
    upCanonicalRep K d A = fun x ↦ projDown K d (A (projDown K d x)) := by rfl

/-- Evaluation of `upCanonicalRep` on a `d`-chain `x`. -/
@[simp, grind =] theorem upCanonicalRep_apply (d : ℕ) (A : K.HilbertChain d → K.HilbertChain d)
    (x : K.HilbertChain d) : upCanonicalRep K d A x = projDown K d (A (projDown K d x)) := by rfl

/-- Canonical representative `Q_d ∘ A ∘ Q_d` under lower coupling equivalence. -/
def downCanonicalRep (d : ℕ) (A : K.HilbertChain d → K.HilbertChain d) :
    K.HilbertChain d → K.HilbertChain d := fun x ↦ projUp K d (A (projUp K d x))

/-- Definitional unfolding of `downCanonicalRep`. -/
theorem downCanonicalRep_def (d : ℕ) (A : K.HilbertChain d → K.HilbertChain d) :
    downCanonicalRep K d A = fun x ↦ projUp K d (A (projUp K d x)) := by rfl

/-- Evaluation of `downCanonicalRep` on a `d`-chain `x`. -/
@[simp, grind =] theorem downCanonicalRep_apply (d : ℕ) (A : K.HilbertChain d → K.HilbertChain d)
    (x : K.HilbertChain d) : downCanonicalRep K d A x = projUp K d (A (projUp K d x)) := by rfl

/-- Canonical representative `Q_{d - 1} ∘ A ∘ Q_{d - 1}` on `K.PrevHilbertChain d`. -/
def downCanonicalPrevRep (d : ℕ) (A : K.PrevHilbertChain d → K.PrevHilbertChain d) :
    K.PrevHilbertChain d → K.PrevHilbertChain d := fun x ↦ projUpPrev K d (A (projUpPrev K d x))

/-- Definitional unfolding of `downCanonicalPrevRep`. -/
theorem downCanonicalPrevRep_def (d : ℕ) (A : K.PrevHilbertChain d → K.PrevHilbertChain d) :
    downCanonicalPrevRep K d A = fun x ↦ projUpPrev K d (A (projUpPrev K d x)) := by rfl

/-- Evaluation of `downCanonicalPrevRep` on a previous-degree chain `x`. -/
@[simp, grind =] theorem downCanonicalPrevRep_apply (d : ℕ)
    (A : K.PrevHilbertChain d → K.PrevHilbertChain d) (x : K.PrevHilbertChain d) :
    downCanonicalPrevRep K d A x = projUpPrev K d (A (projUpPrev K d x)) := by rfl

/-- Reduction of `downCanonicalPrevRep` in positive degree `d + 1` to `downCanonicalRep`. -/
@[simp, grind =] theorem downCanonicalPrevRep_succ (d : ℕ)
    (A : K.HilbertChain d → K.HilbertChain d) :
    downCanonicalPrevRep K (d + 1) A = downCanonicalRep K d A := by
  let A' : K.PrevHilbertChain (d + 1) → K.PrevHilbertChain (d + 1) := A
  change downCanonicalPrevRep K (d + 1) A' = downCanonicalRep K d A
  rw [downCanonicalPrevRep_def, downCanonicalRep_def]
  funext x
  rw [projUpPrev_succ]; rfl

/-- Upper coupling equivalence: `A` and `B` have the same projection `P_d ∘ · ∘ P_d`. -/
def UpEquiv (d : ℕ) (A B : K.HilbertChain d → K.HilbertChain d) : Prop :=
  upCanonicalRep K d A = upCanonicalRep K d B

/-- Definitional unfolding of `UpEquiv`. -/
theorem upEquiv_def (d : ℕ) (A B : K.HilbertChain d → K.HilbertChain d) :
    UpEquiv K d A B ↔ upCanonicalRep K d A = upCanonicalRep K d B := Iff.rfl

/-- Characterization of `UpEquiv`. -/
@[simp, grind =] theorem upEquiv_iff {d : ℕ} {A B : K.HilbertChain d → K.HilbertChain d} :
    UpEquiv K d A B ↔ (fun x ↦ projDown K d (A (projDown K d x))) =
      (fun x ↦ projDown K d (B (projDown K d x))) := by
  simp [upEquiv_def, upCanonicalRep_def]

/-- `Setoid` structure induced by `UpEquiv K d`. -/
def upEquivSetoid (d : ℕ) : Setoid (K.HilbertChain d → K.HilbertChain d) where
  r := UpEquiv K d
  iseqv :=
    ⟨fun _ ↦ (upEquiv_def K d _ _).mpr rfl,
     fun h ↦ (upEquiv_def K d _ _).mpr ((upEquiv_def K d _ _).mp h).symm,
     fun h₁ h₂ ↦ (upEquiv_def K d _ _).mpr
       (((upEquiv_def K d _ _).mp h₁).trans ((upEquiv_def K d _ _).mp h₂))⟩

/-- Definitional unfolding of `upEquivSetoid`. -/
theorem upEquivSetoid_def (d : ℕ) :
    upEquivSetoid K d =
      ⟨UpEquiv K d,
        ⟨fun _ ↦ (upEquiv_def K d _ _).mpr rfl,
         fun h ↦ (upEquiv_def K d _ _).mpr ((upEquiv_def K d _ _).mp h).symm,
         fun h₁ h₂ ↦ (upEquiv_def K d _ _).mpr
           (((upEquiv_def K d _ _).mp h₁).trans ((upEquiv_def K d _ _).mp h₂))⟩⟩ := by rfl

/-- Relation characterization of `upEquivSetoid`. -/
@[simp, grind =] theorem upEquivSetoid_r (d : ℕ) (A B : K.HilbertChain d → K.HilbertChain d) :
    (upEquivSetoid K d).r A B ↔ UpEquiv K d A B := by
  rw [upEquivSetoid_def]; exact Iff.rfl

/-- Lower coupling equivalence: `A` and `B` have the same projection `Q_d ∘ · ∘ Q_d`. -/
def DownEquiv (d : ℕ) (A B : K.HilbertChain d → K.HilbertChain d) : Prop :=
  downCanonicalRep K d A = downCanonicalRep K d B

/-- Definitional unfolding of `DownEquiv`. -/
theorem downEquiv_def (d : ℕ) (A B : K.HilbertChain d → K.HilbertChain d) :
    DownEquiv K d A B ↔ downCanonicalRep K d A = downCanonicalRep K d B := Iff.rfl

/-- Characterization of `DownEquiv`. -/
@[simp, grind =] theorem downEquiv_iff {d : ℕ} {A B : K.HilbertChain d → K.HilbertChain d} :
    DownEquiv K d A B ↔ (fun x ↦ projUp K d (A (projUp K d x))) =
      (fun x ↦ projUp K d (B (projUp K d x))) := by
  simp [downEquiv_def, downCanonicalRep_def]

/-- `Setoid` structure induced by `DownEquiv K d`. -/
def downEquivSetoid (d : ℕ) : Setoid (K.HilbertChain d → K.HilbertChain d) where
  r := DownEquiv K d
  iseqv :=
    ⟨fun _ ↦ (downEquiv_def K d _ _).mpr rfl,
     fun h ↦ (downEquiv_def K d _ _).mpr ((downEquiv_def K d _ _).mp h).symm,
     fun h₁ h₂ ↦ (downEquiv_def K d _ _).mpr
       (((downEquiv_def K d _ _).mp h₁).trans ((downEquiv_def K d _ _).mp h₂))⟩

/-- Definitional unfolding of `downEquivSetoid`. -/
theorem downEquivSetoid_def (d : ℕ) :
    downEquivSetoid K d =
      ⟨DownEquiv K d,
        ⟨fun _ ↦ (downEquiv_def K d _ _).mpr rfl,
         fun h ↦ (downEquiv_def K d _ _).mpr ((downEquiv_def K d _ _).mp h).symm,
         fun h₁ h₂ ↦ (downEquiv_def K d _ _).mpr
           (((downEquiv_def K d _ _).mp h₁).trans ((downEquiv_def K d _ _).mp h₂))⟩⟩ := by rfl

/-- Relation characterization of `downEquivSetoid`. -/
@[simp, grind =] theorem downEquivSetoid_r (d : ℕ) (A B : K.HilbertChain d → K.HilbertChain d) :
    (downEquivSetoid K d).r A B ↔ DownEquiv K d A B := by
  rw [downEquivSetoid_def]; exact Iff.rfl

/-- Lower coupling equivalence on `K.PrevHilbertChain d → K.PrevHilbertChain d`. -/
def DownEquivPrev (d : ℕ) (A B : K.PrevHilbertChain d → K.PrevHilbertChain d) : Prop :=
  downCanonicalPrevRep K d A = downCanonicalPrevRep K d B

/-- Definitional unfolding of `DownEquivPrev`. -/
theorem downEquivPrev_def (d : ℕ) (A B : K.PrevHilbertChain d → K.PrevHilbertChain d) :
    DownEquivPrev K d A B ↔ downCanonicalPrevRep K d A = downCanonicalPrevRep K d B := Iff.rfl

/-- Characterization of `DownEquivPrev`. -/
@[simp, grind =] theorem downEquivPrev_iff {d : ℕ}
    {A B : K.PrevHilbertChain d → K.PrevHilbertChain d} : DownEquivPrev K d A B ↔
      (fun x ↦ projUpPrev K d (A (projUpPrev K d x))) =
        (fun x ↦ projUpPrev K d (B (projUpPrev K d x))) := by
  simp [downEquivPrev_def, downCanonicalPrevRep_def]

/-- `Setoid` structure induced by `DownEquivPrev K d`. -/
def downEquivPrevSetoid (d : ℕ) : Setoid (K.PrevHilbertChain d → K.PrevHilbertChain d) where
  r := DownEquivPrev K d
  iseqv :=
    ⟨fun _ ↦ (downEquivPrev_def K d _ _).mpr rfl,
     fun h ↦ (downEquivPrev_def K d _ _).mpr ((downEquivPrev_def K d _ _).mp h).symm,
     fun h₁ h₂ ↦ (downEquivPrev_def K d _ _).mpr
       (((downEquivPrev_def K d _ _).mp h₁).trans ((downEquivPrev_def K d _ _).mp h₂))⟩

/-- Definitional unfolding of `downEquivPrevSetoid`. -/
theorem downEquivPrevSetoid_def (d : ℕ) :
    downEquivPrevSetoid K d =
      ⟨DownEquivPrev K d,
        ⟨fun _ ↦ (downEquivPrev_def K d _ _).mpr rfl,
         fun h ↦ (downEquivPrev_def K d _ _).mpr ((downEquivPrev_def K d _ _).mp h).symm,
         fun h₁ h₂ ↦ (downEquivPrev_def K d _ _).mpr
           (((downEquivPrev_def K d _ _).mp h₁).trans ((downEquivPrev_def K d _ _).mp h₂))⟩⟩ := by
  rfl

/-- Relation characterization of `downEquivPrevSetoid`. -/
@[simp, grind =] theorem downEquivPrevSetoid_r (d : ℕ)
    (A B : K.PrevHilbertChain d → K.PrevHilbertChain d) :
    (downEquivPrevSetoid K d).r A B ↔ DownEquivPrev K d A B := by
  rw [downEquivPrevSetoid_def]; exact Iff.rfl

/-- Reduction of `DownEquivPrev` in positive degree `d + 1` to `DownEquiv`. -/
@[simp, grind =] theorem downEquivPrev_succ (d : ℕ) (A B : K.HilbertChain d → K.HilbertChain d) :
    DownEquivPrev K (d + 1) A B ↔ DownEquiv K d A B := by
  let A' : K.PrevHilbertChain (d + 1) → K.PrevHilbertChain (d + 1) := A
  let B' : K.PrevHilbertChain (d + 1) → K.PrevHilbertChain (d + 1) := B
  change DownEquivPrev K (d + 1) A' B' ↔ DownEquiv K d A B
  rw [downEquivPrev_def, downEquiv_def, downCanonicalPrevRep_succ, downCanonicalPrevRep_succ]
  exact Iff.rfl

/-- Idempotence of `upCanonicalRep`. -/
@[simp, grind =] theorem upCanonicalRep_idempotent (d : ℕ)
    (A : K.HilbertChain d → K.HilbertChain d) :
    upCanonicalRep K d (upCanonicalRep K d A) = upCanonicalRep K d A :=
  funext fun x ↦ by simp only [upCanonicalRep_apply, projDown_apply_projDown]

/-- Idempotence of `downCanonicalRep`. -/
@[simp, grind =] theorem downCanonicalRep_idempotent (d : ℕ)
    (A : K.HilbertChain d → K.HilbertChain d) :
    downCanonicalRep K d (downCanonicalRep K d A) = downCanonicalRep K d A :=
  funext fun x ↦ by simp only [downCanonicalRep_apply, projUp_apply_projUp]

/-- Idempotence of `downCanonicalPrevRep`. -/
@[simp, grind =] theorem downCanonicalPrevRep_idempotent (d : ℕ)
    (A : K.PrevHilbertChain d → K.PrevHilbertChain d) :
    downCanonicalPrevRep K d (downCanonicalPrevRep K d A) = downCanonicalPrevRep K d A :=
  funext fun x ↦ by simp only [downCanonicalPrevRep_apply, projUpPrev_apply_projUpPrev]

/-- Smoothness preservation for `upCanonicalRep`. -/
theorem contDiff_upCanonicalRep {n : WithTop ℕ∞} (d : ℕ)
    {A : K.HilbertChain d → K.HilbertChain d} (hA : ContDiff ℝ n A) :
    ContDiff ℝ n (upCanonicalRep K d A) :=
  (projDown K d).contDiff.comp (hA.comp (projDown K d).contDiff)

/-- Smoothness preservation for `downCanonicalRep`. -/
theorem contDiff_downCanonicalRep {n : WithTop ℕ∞} (d : ℕ)
    {A : K.HilbertChain d → K.HilbertChain d} (hA : ContDiff ℝ n A) :
    ContDiff ℝ n (downCanonicalRep K d A) :=
  (projUp K d).contDiff.comp (hA.comp (projUp K d).contDiff)

/-- Smoothness preservation for `downCanonicalPrevRep`. -/
theorem contDiff_downCanonicalPrevRep {n : WithTop ℕ∞} (d : ℕ)
    {A : K.PrevHilbertChain d → K.PrevHilbertChain d} (hA : ContDiff ℝ n A) :
    ContDiff ℝ n (downCanonicalPrevRep K d A) :=
  (projUpPrev K d).contDiff.comp (hA.comp (projUpPrev K d).contDiff)

/-- Membership of `projDown K (d + 1) x` in `range B_{d + 1}^*`. -/
theorem projDown_succ_mem_range (d : ℕ) (x : K.HilbertChain (d + 1)) :
    projDown K (d + 1) x ∈
      LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap := by
  rw [projDown_succ_eq_starProjection]; exact Submodule.starProjection_apply_mem _ x

/-- Fixed-point property of `projDown K (d + 1)` on `range B_{d + 1}^*`. -/
theorem projDown_succ_eq_self_of_mem {d : ℕ} {x : K.HilbertChain (d + 1)}
    (hx : x ∈ LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap) :
    projDown K (d + 1) x = x := by
  rw [projDown_succ_eq_starProjection]; exact Submodule.starProjection_eq_self_iff.mpr hx

/-- Membership of `projUpPrev K d x` in `range B_d`. -/
theorem projUpPrev_mem_range (d : ℕ) (x : K.PrevHilbertChain d) :
    projUpPrev K d x ∈ LinearMap.range (boundaryDown K d).toLinearMap := by
  rw [projUpPrev_eq_starProjection]; exact Submodule.starProjection_apply_mem _ x

/-- Fixed-point property of `projUpPrev K d` on `range B_d`. -/
theorem projUpPrev_eq_self_of_mem {d : ℕ} {x : K.PrevHilbertChain d}
    (hx : x ∈ LinearMap.range (boundaryDown K d).toLinearMap) :
    projUpPrev K d x = x := by
  rw [projUpPrev_eq_starProjection]; exact Submodule.starProjection_eq_self_iff.mpr hx

/-- Two upper-coupling functions induce the same operator iff they are `UpEquiv`-related. -/
theorem upCoupling_eq_iff (d : ℕ) (A B : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)) :
    upCoupling K d A = upCoupling K d B ↔ UpEquiv K (d + 1) A B := by
  rw [upCoupling_def, upCoupling_def, upEquiv_iff, projDown_succ_eq_starProjection]
  exact comp_adjoint_eq_iff_starProjection (boundaryUp K d) A B

/-- Two down-coupling functions induce the same operator iff they are `DownEquivPrev`-related. -/
theorem downCoupling_eq_iff (d : ℕ) (A B : K.PrevHilbertChain d → K.PrevHilbertChain d) :
    downCoupling K d A = downCoupling K d B ↔ DownEquivPrev K d A B := by
  refine ⟨fun h ↦ funext fun y ↦ ?_, fun h ↦ by
    rw [downCoupling_eq_projUpPrev K d A, downCoupling_eq_projUpPrev K d B]
    have hy : (fun z ↦ projUpPrev K d (A (projUpPrev K d z))) =
        (fun z ↦ projUpPrev K d (B (projUpPrev K d z))) := h
    rw [hy]⟩
  obtain ⟨x, hx⟩ := LinearMap.mem_range.mp (projUpPrev_mem_range K d y)
  have hadj : ∀ z, ContinuousLinearMap.adjoint (boundaryDown K d) (projUpPrev K d z) =
      ContinuousLinearMap.adjoint (boundaryDown K d) z := fun z ↦
    DFunLike.congr_fun (adjoint_boundaryDown_comp_projUpPrev K d) z
  have hker : downCanonicalPrevRep K d A y - downCanonicalPrevRep K d B y ∈
      LinearMap.ker (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, downCanonicalPrevRep_apply,
      downCanonicalPrevRep_apply, hadj, hadj, ← hx]
    change ContinuousLinearMap.adjoint (boundaryDown K d) (A (boundaryDown K d x)) -
      ContinuousLinearMap.adjoint (boundaryDown K d) (B (boundaryDown K d x)) = 0
    rw [← downCoupling_apply K d A x, ← downCoupling_apply K d B x, h, sub_self]
  have hrng : downCanonicalPrevRep K d A y - downCanonicalPrevRep K d B y ∈
      LinearMap.range (boundaryDown K d).toLinearMap :=
    Submodule.sub_mem _ (projUpPrev_mem_range K d _) (projUpPrev_mem_range K d _)
  have hortho : LinearMap.range (boundaryDown K d).toLinearMap ⟂
      LinearMap.ker (ContinuousLinearMap.adjoint (boundaryDown K d)).toLinearMap := by
    rw [Submodule.isOrtho_iff_le, ← ContinuousLinearMap.orthogonal_range]
    exact Submodule.le_orthogonal_orthogonal _
  exact sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp (hortho.disjoint.le_bot ⟨hrng, hker⟩))

/-- Positive-degree specialization of `downCoupling_eq_iff`. -/
theorem downCoupling_succ_eq_iff (d : ℕ) (A B : K.HilbertChain d → K.HilbertChain d) :
    downCoupling K (d + 1) A = downCoupling K (d + 1) B ↔ DownEquiv K d A B := by
  rw [downCoupling_eq_iff K (d + 1) A B, downEquivPrev_succ]

/-- Bijection between `UpEquiv`-equivalence classes and realized up-coupling operators. -/
def upCouplingEquiv (d : ℕ) :
    Quotient (upEquivSetoid K (d + 1)) ≃ Set.range (upCoupling K d) where
  toFun := Quotient.lift (fun A ↦ ⟨upCoupling K d A, A, rfl⟩)
    (fun A B h ↦ Subtype.ext ((upCoupling_eq_iff K d A B).mpr h))
  invFun g := ⟦g.2.choose⟧
  left_inv q := Quotient.inductionOn q fun A ↦ Quotient.sound ((upCoupling_eq_iff K d _ A).mp
    (⟨upCoupling K d A, A, rfl⟩ : Set.range (upCoupling K d)).2.choose_spec)
  right_inv g := Subtype.ext g.2.choose_spec

/-- Action of `upCouplingEquiv` on a quotient class `⟦A⟧`. -/
@[simp, grind =] theorem upCouplingEquiv_mk (d : ℕ)
    (A : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)) :
    (upCouplingEquiv K d ⟦A⟧ : K.HilbertChain d → K.HilbertChain d) = upCoupling K d A := by rfl

/-- Bijection between `DownEquivPrev`-equivalence classes and realized down-coupling operators. -/
def downCouplingEquiv (d : ℕ) :
    Quotient (downEquivPrevSetoid K d) ≃ Set.range (downCoupling K d) where
  toFun := Quotient.lift (fun A ↦ ⟨downCoupling K d A, A, rfl⟩)
    (fun A B h ↦ Subtype.ext ((downCoupling_eq_iff K d A B).mpr h))
  invFun g := ⟦g.2.choose⟧
  left_inv q := Quotient.inductionOn q fun A ↦ Quotient.sound ((downCoupling_eq_iff K d _ A).mp
    (⟨downCoupling K d A, A, rfl⟩ : Set.range (downCoupling K d)).2.choose_spec)
  right_inv g := Subtype.ext g.2.choose_spec

/-- Action of `downCouplingEquiv` on a quotient class `⟦A⟧`. -/
@[simp, grind =] theorem downCouplingEquiv_mk (d : ℕ)
    (A : K.PrevHilbertChain d → K.PrevHilbertChain d) :
    (downCouplingEquiv K d ⟦A⟧ : K.HilbertChain d → K.HilbertChain d) = downCoupling K d A := by rfl

/-- Restriction of `upEquivSetoid K d` to smooth (`ContDiff ℝ ⊤`) self-maps. -/
def smoothUpEquivSetoid (d : ℕ) :
    Setoid {A : K.HilbertChain d → K.HilbertChain d // ContDiff ℝ ⊤ A} :=
  Setoid.comap Subtype.val (upEquivSetoid K d)

/-- Definitional unfolding of `smoothUpEquivSetoid`. -/
theorem smoothUpEquivSetoid_def (d : ℕ) :
    smoothUpEquivSetoid K d = Setoid.comap Subtype.val (upEquivSetoid K d) := by rfl

/-- Relation characterization of `smoothUpEquivSetoid`. -/
@[simp, grind =] theorem smoothUpEquivSetoid_r (d : ℕ)
    (A B : {A : K.HilbertChain d → K.HilbertChain d // ContDiff ℝ ⊤ A}) :
    (smoothUpEquivSetoid K d).r A B ↔ UpEquiv K d A.1 B.1 := by
  rw [smoothUpEquivSetoid_def]; exact upEquivSetoid_r K d A.1 B.1

/-- Restriction of `downEquivSetoid K d` to smooth (`ContDiff ℝ ⊤`) self-maps. -/
def smoothDownEquivSetoid (d : ℕ) :
    Setoid {A : K.HilbertChain d → K.HilbertChain d // ContDiff ℝ ⊤ A} :=
  Setoid.comap Subtype.val (downEquivSetoid K d)

/-- Definitional unfolding of `smoothDownEquivSetoid`. -/
theorem smoothDownEquivSetoid_def (d : ℕ) :
    smoothDownEquivSetoid K d = Setoid.comap Subtype.val (downEquivSetoid K d) := by rfl

/-- Relation characterization of `smoothDownEquivSetoid`. -/
@[simp, grind =] theorem smoothDownEquivSetoid_r (d : ℕ)
    (A B : {A : K.HilbertChain d → K.HilbertChain d // ContDiff ℝ ⊤ A}) :
    (smoothDownEquivSetoid K d).r A B ↔ DownEquiv K d A.1 B.1 := by
  rw [smoothDownEquivSetoid_def]; exact downEquivSetoid_r K d A.1 B.1

/-- Restriction of `downEquivPrevSetoid K d` to smooth (`ContDiff ℝ ⊤`) self-maps. -/
def smoothDownEquivPrevSetoid (d : ℕ) :
    Setoid {A : K.PrevHilbertChain d → K.PrevHilbertChain d // ContDiff ℝ ⊤ A} :=
  Setoid.comap Subtype.val (downEquivPrevSetoid K d)

/-- Definitional unfolding of `smoothDownEquivPrevSetoid`. -/
theorem smoothDownEquivPrevSetoid_def (d : ℕ) :
    smoothDownEquivPrevSetoid K d = Setoid.comap Subtype.val (downEquivPrevSetoid K d) := by rfl

/-- Relation characterization of `smoothDownEquivPrevSetoid`. -/
@[simp, grind =] theorem smoothDownEquivPrevSetoid_r (d : ℕ)
    (A B : {A : K.PrevHilbertChain d → K.PrevHilbertChain d // ContDiff ℝ ⊤ A}) :
    (smoothDownEquivPrevSetoid K d).r A B ↔ DownEquivPrev K d A.1 B.1 := by
  rw [smoothDownEquivPrevSetoid_def]; exact downEquivPrevSetoid_r K d A.1 B.1

/-- Smooth (`ContDiff ℝ ⊤`) bijection between `UpEquiv`-classes and up-coupling operators. -/
def smoothUpCouplingEquiv (d : ℕ) :
    Quotient (smoothUpEquivSetoid K (d + 1)) ≃
      Set.range (fun A : {A : K.HilbertChain (d + 1) → K.HilbertChain (d + 1) //
        ContDiff ℝ ⊤ A} ↦ upCoupling K d A.1) where
  toFun := Quotient.lift (fun A ↦ ⟨upCoupling K d A.1, A, rfl⟩)
    (fun A B h ↦ Subtype.ext ((upCoupling_eq_iff K d A.1 B.1).mpr h))
  invFun g := ⟦g.2.choose⟧
  left_inv q := Quotient.inductionOn q fun A ↦ Quotient.sound
    ((upCoupling_eq_iff K d _ A.1).mp (⟨upCoupling K d A.1, A, rfl⟩ :
      Set.range (fun B : {B : K.HilbertChain (d + 1) → K.HilbertChain (d + 1) //
        ContDiff ℝ ⊤ B} ↦ upCoupling K d B.1)).2.choose_spec)
  right_inv g := Subtype.ext g.2.choose_spec

/-- Action of `smoothUpCouplingEquiv` on a quotient class `⟦A⟧`. -/
@[simp, grind =] theorem smoothUpCouplingEquiv_mk (d : ℕ)
    (A : {A : K.HilbertChain (d + 1) → K.HilbertChain (d + 1) // ContDiff ℝ ⊤ A}) :
    (smoothUpCouplingEquiv K d ⟦A⟧ : K.HilbertChain d → K.HilbertChain d) =
      upCoupling K d A.1 := by rfl

/-- Smooth (`ContDiff ℝ ⊤`) bijection between `DownEquivPrev`-classes and down-coupling
operators. -/
def smoothDownCouplingEquiv (d : ℕ) :
    Quotient (smoothDownEquivPrevSetoid K d) ≃
      Set.range (fun A : {A : K.PrevHilbertChain d → K.PrevHilbertChain d //
        ContDiff ℝ ⊤ A} ↦ downCoupling K d A.1) where
  toFun := Quotient.lift (fun A ↦ ⟨downCoupling K d A.1, A, rfl⟩)
    (fun A B h ↦ Subtype.ext ((downCoupling_eq_iff K d A.1 B.1).mpr h))
  invFun g := ⟦g.2.choose⟧
  left_inv q := Quotient.inductionOn q fun A ↦ Quotient.sound
    ((downCoupling_eq_iff K d _ A.1).mp (⟨downCoupling K d A.1, A, rfl⟩ :
      Set.range (fun B : {B : K.PrevHilbertChain d → K.PrevHilbertChain d //
        ContDiff ℝ ⊤ B} ↦ downCoupling K d B.1)).2.choose_spec)
  right_inv g := Subtype.ext g.2.choose_spec

/-- Action of `smoothDownCouplingEquiv` on a quotient class `⟦A⟧`. -/
@[simp, grind =] theorem smoothDownCouplingEquiv_mk (d : ℕ)
    (A : {A : K.PrevHilbertChain d → K.PrevHilbertChain d // ContDiff ℝ ⊤ A}) :
    (smoothDownCouplingEquiv K d ⟦A⟧ : K.HilbertChain d → K.HilbertChain d) =
      downCoupling K d A.1 := by rfl

/-- Subspace reduction for upper coupling: self-maps of `\mathrm{im}\,B_{d + 1}^*` correspond
bijectively to canonical representatives `Set.range (upCanonicalRep K (d + 1))`. -/
def upSubspaceMapEquivCanonicalRep (d : ℕ) :
    (LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap →
      LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap) ≃
      Set.range (upCanonicalRep K (d + 1)) where
  toFun f :=
    ⟨fun x ↦ (f ⟨projDown K (d + 1) x, projDown_succ_mem_range K d x⟩ : K.HilbertChain (d + 1)),
    ⟨fun x ↦ (f ⟨projDown K (d + 1) x, projDown_succ_mem_range K d x⟩ : K.HilbertChain (d + 1)),
      funext fun x ↦ by
        simp only [upCanonicalRep_apply, projDown_apply_projDown,
          projDown_succ_eq_self_of_mem K (f _).2]⟩⟩
  invFun A u :=
    ⟨A.1 u.1, by obtain ⟨B, hB⟩ := A.2; rw [← hB]; exact projDown_succ_mem_range K d _⟩
  left_inv f := funext fun u ↦ Subtype.ext (by simp [projDown_succ_eq_self_of_mem K u.2])
  right_inv A := by
    obtain ⟨B, hB⟩ := A.2; refine Subtype.ext (funext fun x ↦ ?_)
    dsimp only; rw [← hB]; simp only [upCanonicalRep_apply, projDown_apply_projDown]

/-- Forward action of `upSubspaceMapEquivCanonicalRep`. -/
@[simp, grind =] theorem upSubspaceMapEquivCanonicalRep_apply (d : ℕ)
    (f : LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap →
      LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap)
    (x : K.HilbertChain (d + 1)) :
    (upSubspaceMapEquivCanonicalRep K d f : K.HilbertChain (d + 1) → K.HilbertChain (d + 1)) x =
      (f ⟨projDown K (d + 1) x, projDown_succ_mem_range K d x⟩ : K.HilbertChain (d + 1)) := by
  rfl

/-- Inverse action of `upSubspaceMapEquivCanonicalRep`. -/
@[simp, grind =] theorem upSubspaceMapEquivCanonicalRep_symm_apply (d : ℕ)
    (A : Set.range (upCanonicalRep K (d + 1)))
    (u : LinearMap.range (ContinuousLinearMap.adjoint (boundaryUp K d)).toLinearMap) :
    ((upSubspaceMapEquivCanonicalRep K d).symm A u : K.HilbertChain (d + 1)) = A.1 u.1 := by rfl

/-- Bijection between `Set.range (upCanonicalRep K d)` and `Quotient (upEquivSetoid K d)`. -/
def upCanonicalRepEquivQuotient (d : ℕ) :
    Set.range (upCanonicalRep K d) ≃ Quotient (upEquivSetoid K d) where
  toFun A := ⟦A.1⟧
  invFun := Quotient.lift (fun A ↦ ⟨upCanonicalRep K d A, A, rfl⟩) (fun _ _ h ↦ Subtype.ext h)
  left_inv A := by
    obtain ⟨B, hB⟩ := A.2; refine Subtype.ext ?_
    change upCanonicalRep K d A.1 = A.1; rw [← hB, upCanonicalRep_idempotent]
  right_inv q := Quotient.inductionOn q fun A ↦ Quotient.sound (upCanonicalRep_idempotent K d A)

/-- Forward action of `upCanonicalRepEquivQuotient`. -/
@[simp, grind =] theorem upCanonicalRepEquivQuotient_apply (d : ℕ)
    (A : Set.range (upCanonicalRep K d)) :
    upCanonicalRepEquivQuotient K d A = ⟦A.1⟧ := by rfl

/-- Inverse action of `upCanonicalRepEquivQuotient` on a quotient class `⟦A⟧`. -/
@[simp, grind =] theorem upCanonicalRepEquivQuotient_symm_mk (d : ℕ)
    (A : K.HilbertChain d → K.HilbertChain d) :
    ((upCanonicalRepEquivQuotient K d).symm ⟦A⟧ : K.HilbertChain d → K.HilbertChain d) =
      upCanonicalRep K d A := by rfl

/-- Subspace reduction for lower coupling: self-maps of `\mathrm{im}\,B_d` correspond
bijectively to canonical representatives `Set.range (downCanonicalPrevRep K d)`. -/
def downSubspaceMapEquivCanonicalPrevRep (d : ℕ) :
    (LinearMap.range (boundaryDown K d).toLinearMap →
      LinearMap.range (boundaryDown K d).toLinearMap) ≃
      Set.range (downCanonicalPrevRep K d) where
  toFun g :=
    ⟨fun x ↦ (g ⟨projUpPrev K d x, projUpPrev_mem_range K d x⟩ : K.PrevHilbertChain d),
    ⟨fun x ↦ (g ⟨projUpPrev K d x, projUpPrev_mem_range K d x⟩ : K.PrevHilbertChain d),
      funext fun x ↦ by
        simp only [downCanonicalPrevRep_apply, projUpPrev_apply_projUpPrev,
          projUpPrev_eq_self_of_mem K (g _).2]⟩⟩
  invFun A u :=
    ⟨A.1 u.1, by obtain ⟨B, hB⟩ := A.2; rw [← hB]; exact projUpPrev_mem_range K d _⟩
  left_inv g := funext fun u ↦ Subtype.ext (by simp [projUpPrev_eq_self_of_mem K u.2])
  right_inv A := by
    obtain ⟨B, hB⟩ := A.2; refine Subtype.ext (funext fun x ↦ ?_)
    dsimp only; rw [← hB]; simp only [downCanonicalPrevRep_apply, projUpPrev_apply_projUpPrev]

/-- Forward action of `downSubspaceMapEquivCanonicalPrevRep`. -/
@[simp, grind =] theorem downSubspaceMapEquivCanonicalPrevRep_apply (d : ℕ)
    (g : LinearMap.range (boundaryDown K d).toLinearMap →
      LinearMap.range (boundaryDown K d).toLinearMap) (x : K.PrevHilbertChain d) :
    (downSubspaceMapEquivCanonicalPrevRep K d g :
      K.PrevHilbertChain d → K.PrevHilbertChain d) x =
      (g ⟨projUpPrev K d x, projUpPrev_mem_range K d x⟩ : K.PrevHilbertChain d) := by rfl

/-- Inverse action of `downSubspaceMapEquivCanonicalPrevRep`. -/
@[simp, grind =] theorem downSubspaceMapEquivCanonicalPrevRep_symm_apply (d : ℕ)
    (A : Set.range (downCanonicalPrevRep K d))
    (u : LinearMap.range (boundaryDown K d).toLinearMap) :
    ((downSubspaceMapEquivCanonicalPrevRep K d).symm A u : K.PrevHilbertChain d) = A.1 u.1 := by
  rfl

/-- Positive-degree specialization of `downSubspaceMapEquivCanonicalPrevRep`. -/
def downSubspaceMapEquivCanonicalRep (d : ℕ) :
    (LinearMap.range (boundaryUp K d).toLinearMap →
      LinearMap.range (boundaryUp K d).toLinearMap) ≃ Set.range (downCanonicalRep K d) :=
  (Equiv.cast (by rw [boundaryDown_succ K d]; rfl)).trans
    ((downSubspaceMapEquivCanonicalPrevRep K (d + 1)).trans
      (Equiv.cast (congrArg (fun f ↦ (Set.range f : Type u))
        (funext fun A ↦ downCanonicalPrevRep_succ K d A))))

/-- Definitional unfolding of `downSubspaceMapEquivCanonicalRep`. -/
theorem downSubspaceMapEquivCanonicalRep_def (d : ℕ) :
    downSubspaceMapEquivCanonicalRep K d =
      (Equiv.cast (by rw [boundaryDown_succ K d]; rfl)).trans
        ((downSubspaceMapEquivCanonicalPrevRep K (d + 1)).trans
          (Equiv.cast (congrArg (fun f ↦ (Set.range f : Type u))
            (funext fun A ↦ downCanonicalPrevRep_succ K d A)))) := by rfl

/-- Bijection between `Set.range (downCanonicalPrevRep K d)` and
`Quotient (downEquivPrevSetoid K d)`. -/
def downCanonicalPrevRepEquivQuotient (d : ℕ) :
    Set.range (downCanonicalPrevRep K d) ≃ Quotient (downEquivPrevSetoid K d) where
  toFun A := ⟦A.1⟧
  invFun := Quotient.lift (fun A ↦ ⟨downCanonicalPrevRep K d A, A, rfl⟩) (fun _ _ h ↦ Subtype.ext h)
  left_inv A := by
    obtain ⟨B, hB⟩ := A.2; refine Subtype.ext ?_
    change downCanonicalPrevRep K d A.1 = A.1; rw [← hB, downCanonicalPrevRep_idempotent]
  right_inv q := Quotient.inductionOn q fun A ↦
    Quotient.sound (downCanonicalPrevRep_idempotent K d A)

/-- Forward action of `downCanonicalPrevRepEquivQuotient`. -/
@[simp, grind =] theorem downCanonicalPrevRepEquivQuotient_apply (d : ℕ)
    (A : Set.range (downCanonicalPrevRep K d)) :
    downCanonicalPrevRepEquivQuotient K d A = ⟦A.1⟧ := by rfl

/-- Inverse action of `downCanonicalPrevRepEquivQuotient` on a quotient class `⟦A⟧`. -/
@[simp, grind =] theorem downCanonicalPrevRepEquivQuotient_symm_mk (d : ℕ)
    (A : K.PrevHilbertChain d → K.PrevHilbertChain d) :
    ((downCanonicalPrevRepEquivQuotient K d).symm ⟦A⟧ :
      K.PrevHilbertChain d → K.PrevHilbertChain d) = downCanonicalPrevRep K d A := by rfl

end CouplingEquivAndReduction

/-! ### 2. Diamond complex and counterexample to literal adjoint-transpose formula -/

section ConcreteComplexesAndErratum

/-- Identification of the two `0`-faces of an ordered `1`-cell `{a, b}` with `a < b`. -/
theorem face_pair_eq {κ : Type*} [LinearOrder κ]
    {L : AbstractSimplicialComplex κ} (c : L.RealizationCell 1) {a b : κ} (hab : a < b)
    (hc : c.1.1 = {a, b}) :
    c.face 0 = RealizationCell.vertex L b ∧ c.face 1 = RealizationCell.vertex L a := by
  have h0 : c.vertexEmbedding 0 ∈ ({a, b} : Finset κ) := hc ▸ c.vertexEmbedding_mem 0
  have h1 : c.vertexEmbedding 1 ∈ ({a, b} : Finset κ) := hc ▸ c.vertexEmbedding_mem 1
  have hlt : c.vertexEmbedding 0 < c.vertexEmbedding 1 :=
    c.strictMono_vertexEmbedding (by decide : (0 : Fin 2) < 1)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1
  have hp : c.vertexEmbedding 0 = a ∧ c.vertexEmbedding 1 = b := by
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact False.elim (hlt.ne (h0.trans h1.symm))
    · exact ⟨h0, h1⟩
    · exact False.elim (hab.not_gt (h0 ▸ h1 ▸ hlt))
    · exact False.elim (hlt.ne (h0.trans h1.symm))
  refine ⟨RealizationCell.ext ?_, RealizationCell.ext ?_⟩
  · rw [RealizationCell.face_val, hc, hp.1,
      Finset.erase_insert (Finset.notMem_singleton.mpr hab.ne), RealizationCell.vertex_val]
  · rw [RealizationCell.face_val, hc, hp.2, Finset.pair_comm,
      Finset.erase_insert (Finset.notMem_singleton.mpr hab.ne'), RealizationCell.vertex_val]

/-- Identification of the three `1`-faces of an ordered `2`-cell `{a, b, d}` on `Fin 4`
with `a < b < d`. -/
theorem face_triple_fin4 {L : AbstractSimplicialComplex (Fin 4)}
    (c : L.RealizationCell 2) {a b d : Fin 4} (hab : a < b) (hbd : b < d)
    (hc : c.1.1 = {a, b, d}) :
    (c.face 0).1.1 = {b, d} ∧ (c.face 1).1.1 = {a, d} ∧ (c.face 2).1.1 = {a, b} := by
  have h01 : c.vertexEmbedding 0 < c.vertexEmbedding 1 :=
    c.strictMono_vertexEmbedding (by decide : (0 : Fin 3) < 1)
  have h12 : c.vertexEmbedding 1 < c.vertexEmbedding 2 :=
    c.strictMono_vertexEmbedding (by decide : (1 : Fin 3) < 2)
  have hm := fun i ↦ show c.vertexEmbedding i ∈ ({a, b, d} : Finset (Fin 4)) from
    hc ▸ c.vertexEmbedding_mem i
  have h0m := hm 0; have h1m := hm 1; have h2m := hm 2
  simp only [Finset.mem_insert, Finset.mem_singleton] at h0m h1m h2m
  have h0 : c.vertexEmbedding 0 = a := by
    rcases h0m with h | h | h <;> rcases h1m with h1 | h1 | h1 <;>
      rcases h2m with h2 | h2 | h2 <;> first | exact h | omega
  have h1 : c.vertexEmbedding 1 = b := by
    rcases h1m with h | h | h <;> rcases h2m with h2 | h2 | h2 <;> first | exact h | omega
  have h2 : c.vertexEmbedding 2 = d := by rcases h2m with h | h | h <;> first | exact h | omega
  have had : a ≠ d := (hab.trans hbd).ne
  refine ⟨?_, ?_, ?_⟩
  · rw [RealizationCell.face_val, hc, h0, Finset.erase_insert (by simp [hab.ne, had])]
  · rw [RealizationCell.face_val, hc, h1, Finset.erase_insert_of_ne hab.ne,
      Finset.erase_insert (Finset.notMem_singleton.mpr hbd.ne)]
  · rw [RealizationCell.face_val, hc, h2, Finset.erase_insert_of_ne had,
      Finset.erase_insert_of_ne hbd.ne, Finset.erase_singleton]; rfl

/-- The diamond simplicial complex on `Fin 4` generated by `{0, 1, 2}` and `{0, 2, 3}`. -/
def diamondComplex : AbstractSimplicialComplex (Fin 4) where
  faces := {σ : Finset (Fin 4) | σ.Nonempty ∧ (σ ⊆ {0, 1, 2} ∨ σ ⊆ {0, 2, 3})}
  isRelLowerSet_faces := by
    rintro σ ⟨hσ, hsub⟩
    exact ⟨hσ, fun τ hτσ hτ ↦ ⟨hτ, hsub.elim (fun h ↦ Or.inl (hτσ.trans h))
      (fun h ↦ Or.inr (hτσ.trans h))⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, by fin_cases v <;> decide⟩

/-- Membership characterization for `diamondComplex`. -/
@[simp, grind =] theorem mem_diamondComplex_iff {σ : Finset (Fin 4)} :
    σ ∈ diamondComplex ↔ σ.Nonempty ∧ (σ ⊆ {0, 1, 2} ∨ σ ⊆ {0, 2, 3}) := by rfl

/-- `diamondComplex` has finitely many faces. -/
instance instFiniteFaceDiamondComplex : Finite (TauCeti.SetLike.Face diamondComplex) :=
  Finite.of_injective Subtype.val Subtype.coe_injective

/-- Vertex `0`-cell `{i}` of `diamondComplex`. -/
def diamondVertex (i : Fin 4) : diamondComplex.RealizationCell 0 :=
  RealizationCell.vertex diamondComplex i

/-- Definitional unfolding of `diamondVertex`. -/
theorem diamondVertex_def (i : Fin 4) :
    diamondVertex i = RealizationCell.vertex diamondComplex i := by rfl

/-- Underlying vertex singleton of `diamondVertex i`. -/
@[simp, grind =] theorem diamondVertex_val (i : Fin 4) :
    (diamondVertex i).1.1 = {i} := by
  rw [diamondVertex_def]; exact RealizationCell.vertex_val diamondComplex i

/-- Edge `e₁ = {0, 1}` of `diamondComplex`. -/
def diamondE1 : diamondComplex.RealizationCell 1 :=
  ⟨⟨{0, 1}, Finset.insert_nonempty _ _, Or.inl (by decide)⟩, by decide⟩

/-- Underlying vertex set of `diamondE1`. -/
@[simp, grind =] theorem diamondE1_val : diamondE1.1.1 = {0, 1} := by rfl

/-- Edge `e₂ = {1, 2}` of `diamondComplex`. -/
def diamondE2 : diamondComplex.RealizationCell 1 :=
  ⟨⟨{1, 2}, Finset.insert_nonempty _ _, Or.inl (by decide)⟩, by decide⟩

/-- Underlying vertex set of `diamondE2`. -/
@[simp, grind =] theorem diamondE2_val : diamondE2.1.1 = {1, 2} := by rfl

/-- Edge `e₃ = {0, 2}` of `diamondComplex`. -/
def diamondE3 : diamondComplex.RealizationCell 1 :=
  ⟨⟨{0, 2}, Finset.insert_nonempty _ _, Or.inl (by decide)⟩, by decide⟩

/-- Underlying vertex set of `diamondE3`. -/
@[simp, grind =] theorem diamondE3_val : diamondE3.1.1 = {0, 2} := by rfl

/-- Edge `e₄ = {0, 3}` of `diamondComplex`. -/
def diamondE4 : diamondComplex.RealizationCell 1 :=
  ⟨⟨{0, 3}, Finset.insert_nonempty _ _, Or.inr (by decide)⟩, by decide⟩

/-- Underlying vertex set of `diamondE4`. -/
@[simp, grind =] theorem diamondE4_val : diamondE4.1.1 = {0, 3} := by rfl

/-- Edge `e₅ = {2, 3}` of `diamondComplex`. -/
def diamondE5 : diamondComplex.RealizationCell 1 :=
  ⟨⟨{2, 3}, Finset.insert_nonempty _ _, Or.inr (by decide)⟩, by decide⟩

/-- Underlying vertex set of `diamondE5`. -/
@[simp, grind =] theorem diamondE5_val : diamondE5.1.1 = {2, 3} := by rfl

/-- Triangle `t₁ = {0, 1, 2}` of `diamondComplex`. -/
def diamondT1 : diamondComplex.RealizationCell 2 :=
  ⟨⟨{0, 1, 2}, Finset.insert_nonempty _ _, Or.inl (by decide)⟩, by decide⟩

/-- Underlying vertex set of `diamondT1`. -/
@[simp, grind =] theorem diamondT1_val : diamondT1.1.1 = {0, 1, 2} := by rfl

/-- Triangle `t₂ = {0, 2, 3}` of `diamondComplex`. -/
def diamondT2 : diamondComplex.RealizationCell 2 :=
  ⟨⟨{0, 2, 3}, Finset.insert_nonempty _ _, Or.inr (by decide)⟩, by decide⟩

/-- Underlying vertex set of `diamondT2`. -/
@[simp, grind =] theorem diamondT2_val : diamondT2.1.1 = {0, 2, 3} := by rfl

/-- Equivalence `diamondComplex.RealizationCell 0 ≃ Fin 4`. -/
def diamondCellZeroEquiv : diamondComplex.RealizationCell 0 ≃ Fin 4 where
  toFun c := c.vertexEmbedding 0
  invFun i := diamondVertex i
  left_inv c := (RealizationCell.eq_vertex c).symm
  right_inv i := RealizationCell.vertexEmbedding_vertex i 0

/-- Inverse evaluation of `diamondCellZeroEquiv`. -/
@[simp, grind =] theorem diamondCellZeroEquiv_symm_apply (i : Fin 4) :
    diamondCellZeroEquiv.symm i = diamondVertex i := by rfl

/-- Equivalence `diamondComplex.RealizationCell 1 ≃ Fin 5`. -/
def diamondCellOneEquiv : diamondComplex.RealizationCell 1 ≃ Fin 5 where
  toFun c :=
    if c.1.1 = {0, 1} then 0 else if c.1.1 = {1, 2} then 1
    else if c.1.1 = {0, 2} then 2 else if c.1.1 = {0, 3} then 3 else 4
  invFun | 0 => diamondE1 | 1 => diamondE2 | 2 => diamondE3 | 3 => diamondE4 | 4 => diamondE5
  left_inv c := by
    rcases c with ⟨⟨σ, _, hsub⟩, hcard⟩
    have hpow1 : ({0, 1, 2} : Finset (Fin 4)).powersetCard 2 = {{0, 1}, {1, 2}, {0, 2}} := by decide
    have hpow2 : ({0, 2, 3} : Finset (Fin 4)).powersetCard 2 = {{0, 2}, {0, 3}, {2, 3}} := by decide
    have hcases : σ = {0, 1} ∨ σ = {1, 2} ∨ σ = {0, 2} ∨ σ = {0, 3} ∨ σ = {2, 3} := by
      rcases hsub with h1 | h2
      · have hm := Finset.mem_powersetCard.mpr ⟨h1, hcard⟩
        rw [hpow1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; tauto
      · have hm := Finset.mem_powersetCard.mpr ⟨h2, hcard⟩
        rw [hpow2] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; tauto
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> apply RealizationCell.ext <;> dsimp only
    · rw [show (if ({0, 1} : Finset (Fin 4)) = {0, 1} then (0 : Fin 5) else if ({0, 1} :
        Finset (Fin 4)) = {1, 2} then 1 else if ({0, 1} : Finset (Fin 4)) = {0, 2} then 2
        else if ({0, 1} : Finset (Fin 4)) = {0, 3} then 3 else 4) = 0 from by decide]; rfl
    · rw [show (if ({1, 2} : Finset (Fin 4)) = {0, 1} then (0 : Fin 5) else if ({1, 2} :
        Finset (Fin 4)) = {1, 2} then 1 else if ({1, 2} : Finset (Fin 4)) = {0, 2} then 2
        else if ({1, 2} : Finset (Fin 4)) = {0, 3} then 3 else 4) = 1 from by decide]; rfl
    · rw [show (if ({0, 2} : Finset (Fin 4)) = {0, 1} then (0 : Fin 5) else if ({0, 2} :
        Finset (Fin 4)) = {1, 2} then 1 else if ({0, 2} : Finset (Fin 4)) = {0, 2} then 2
        else if ({0, 2} : Finset (Fin 4)) = {0, 3} then 3 else 4) = 2 from by decide]; rfl
    · rw [show (if ({0, 3} : Finset (Fin 4)) = {0, 1} then (0 : Fin 5) else if ({0, 3} :
        Finset (Fin 4)) = {1, 2} then 1 else if ({0, 3} : Finset (Fin 4)) = {0, 2} then 2
        else if ({0, 3} : Finset (Fin 4)) = {0, 3} then 3 else 4) = 3 from by decide]; rfl
    · rw [show (if ({2, 3} : Finset (Fin 4)) = {0, 1} then (0 : Fin 5) else if ({2, 3} :
        Finset (Fin 4)) = {1, 2} then 1 else if ({2, 3} : Finset (Fin 4)) = {0, 2} then 2
        else if ({2, 3} : Finset (Fin 4)) = {0, 3} then 3 else 4) = 4 from by decide]; rfl
  right_inv i := by
    fin_cases i <;> dsimp only [diamondE1, diamondE2, diamondE3, diamondE4, diamondE5] <;> decide

/-- Equivalence `diamondComplex.RealizationCell 2 ≃ Fin 2`. -/
def diamondCellTwoEquiv : diamondComplex.RealizationCell 2 ≃ Fin 2 where
  toFun c := if c.1.1 = {0, 1, 2} then 0 else 1
  invFun | 0 => diamondT1 | 1 => diamondT2
  left_inv c := by
    rcases c with ⟨⟨σ, _, hsub⟩, hcard⟩
    have hpow1 : ({0, 1, 2} : Finset (Fin 4)).powersetCard 3 = {{0, 1, 2}} := by decide
    have hpow2 : ({0, 2, 3} : Finset (Fin 4)).powersetCard 3 = {{0, 2, 3}} := by decide
    have hcases : σ = {0, 1, 2} ∨ σ = {0, 2, 3} := by
      rcases hsub with h1 | h2
      · have hm := Finset.mem_powersetCard.mpr ⟨h1, hcard⟩
        rw [hpow1] at hm; simp only [Finset.mem_singleton] at hm; exact Or.inl hm
      · have hm := Finset.mem_powersetCard.mpr ⟨h2, hcard⟩
        rw [hpow2] at hm; simp only [Finset.mem_singleton] at hm; exact Or.inr hm
    rcases hcases with rfl | rfl <;> apply RealizationCell.ext <;> dsimp only
    · rw [show (if ({0, 1, 2} : Finset (Fin 4)) = {0, 1, 2} then (0 : Fin 2) else 1) = 0 from
        by decide]; rfl
    · rw [show (if ({0, 2, 3} : Finset (Fin 4)) = {0, 1, 2} then (0 : Fin 2) else 1) = 1 from
        by decide]; rfl
  right_inv i := by fin_cases i <;> dsimp only [diamondT1, diamondT2] <;> decide

/-- Number of `0`-cells in `diamondComplex`. -/
@[simp, grind =] theorem card_diamondCell_zero :
    Nat.card (diamondComplex.RealizationCell 0) = 4 := by
  rw [Nat.card_congr diamondCellZeroEquiv, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Number of `1`-cells in `diamondComplex`. -/
@[simp, grind =] theorem card_diamondCell_one :
    Nat.card (diamondComplex.RealizationCell 1) = 5 := by
  rw [Nat.card_congr diamondCellOneEquiv, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Number of `2`-cells in `diamondComplex`. -/
@[simp, grind =] theorem card_diamondCell_two :
    Nat.card (diamondComplex.RealizationCell 2) = 2 := by
  rw [Nat.card_congr diamondCellTwoEquiv, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Dimension of `diamondComplex.HilbertChain 0`. -/
@[simp, grind =] theorem finrank_diamondHilbertChain_zero :
    Module.finrank ℝ (diamondComplex.HilbertChain 0) = 4 := by
  rw [finrank_hilbertChain diamondComplex 0, ← diamondComplex.natCard_realizationCell_eq_faceCount,
    card_diamondCell_zero]

/-- Dimension of `diamondComplex.HilbertChain 1`. -/
@[simp, grind =] theorem finrank_diamondHilbertChain_one :
    Module.finrank ℝ (diamondComplex.HilbertChain 1) = 5 := by
  rw [finrank_hilbertChain diamondComplex 1, ← diamondComplex.natCard_realizationCell_eq_faceCount,
    card_diamondCell_one]

/-- Dimension of `diamondComplex.HilbertChain 2`. -/
@[simp, grind =] theorem finrank_diamondHilbertChain_two :
    Module.finrank ℝ (diamondComplex.HilbertChain 2) = 2 := by
  rw [finrank_hilbertChain diamondComplex 2, ← diamondComplex.natCard_realizationCell_eq_faceCount,
    card_diamondCell_two]

/-- Boundary of edge `e₁ = {0, 1}` in `diamondComplex`. -/
theorem boundaryUp_diamondE1 :
    boundaryUp diamondComplex 0 (diamondComplex.hilbertBasis 1 diamondE1) =
      diamondComplex.hilbertBasis 0 (diamondVertex 1) -
        diamondComplex.hilbertBasis 0 (diamondVertex 0) := by
  have hf := face_pair_eq diamondE1 (by decide : (0 : Fin 4) < 1) rfl
  rw [boundaryUp_hilbertBasis, Fin.sum_univ_two, hf.1, hf.2]
  simp [diamondVertex_def, sub_eq_add_neg]

/-- Boundary of edge `e₂ = {1, 2}` in `diamondComplex`. -/
theorem boundaryUp_diamondE2 :
    boundaryUp diamondComplex 0 (diamondComplex.hilbertBasis 1 diamondE2) =
      diamondComplex.hilbertBasis 0 (diamondVertex 2) -
        diamondComplex.hilbertBasis 0 (diamondVertex 1) := by
  have hf := face_pair_eq diamondE2 (by decide : (1 : Fin 4) < 2) rfl
  rw [boundaryUp_hilbertBasis, Fin.sum_univ_two, hf.1, hf.2]
  simp [diamondVertex_def, sub_eq_add_neg]

/-- Boundary of edge `e₃ = {0, 2}` in `diamondComplex`. -/
theorem boundaryUp_diamondE3 :
    boundaryUp diamondComplex 0 (diamondComplex.hilbertBasis 1 diamondE3) =
      diamondComplex.hilbertBasis 0 (diamondVertex 2) -
        diamondComplex.hilbertBasis 0 (diamondVertex 0) := by
  have hf := face_pair_eq diamondE3 (by decide : (0 : Fin 4) < 2) rfl
  rw [boundaryUp_hilbertBasis, Fin.sum_univ_two, hf.1, hf.2]
  simp [diamondVertex_def, sub_eq_add_neg]

/-- Boundary of edge `e₄ = {0, 3}` in `diamondComplex`. -/
theorem boundaryUp_diamondE4 :
    boundaryUp diamondComplex 0 (diamondComplex.hilbertBasis 1 diamondE4) =
      diamondComplex.hilbertBasis 0 (diamondVertex 3) -
        diamondComplex.hilbertBasis 0 (diamondVertex 0) := by
  have hf := face_pair_eq diamondE4 (by decide : (0 : Fin 4) < 3) rfl
  rw [boundaryUp_hilbertBasis, Fin.sum_univ_two, hf.1, hf.2]
  simp [diamondVertex_def, sub_eq_add_neg]

/-- Boundary of edge `e₅ = {2, 3}` in `diamondComplex`. -/
theorem boundaryUp_diamondE5 :
    boundaryUp diamondComplex 0 (diamondComplex.hilbertBasis 1 diamondE5) =
      diamondComplex.hilbertBasis 0 (diamondVertex 3) -
        diamondComplex.hilbertBasis 0 (diamondVertex 2) := by
  have hf := face_pair_eq diamondE5 (by decide : (2 : Fin 4) < 3) rfl
  rw [boundaryUp_hilbertBasis, Fin.sum_univ_two, hf.1, hf.2]
  simp [diamondVertex_def, sub_eq_add_neg]

/-- Boundary of triangle `t₁ = {0, 1, 2}` in `diamondComplex`. -/
theorem boundaryUp_diamondT1 :
    boundaryUp diamondComplex 1 (diamondComplex.hilbertBasis 2 diamondT1) =
      diamondComplex.hilbertBasis 1 diamondE1 + diamondComplex.hilbertBasis 1 diamondE2 -
        diamondComplex.hilbertBasis 1 diamondE3 := by
  have hf := face_triple_fin4 diamondT1 (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 2)
    rfl
  have hf0 : diamondT1.face 0 = diamondE2 := RealizationCell.ext hf.1
  have hf1 : diamondT1.face 1 = diamondE3 := RealizationCell.ext hf.2.1
  have hf2 : diamondT1.face 2 = diamondE1 := RealizationCell.ext hf.2.2
  rw [boundaryUp_hilbertBasis, Fin.sum_univ_three, hf0, hf1, hf2]; simp [sub_eq_add_neg]; abel

/-- Boundary of triangle `t₂ = {0, 2, 3}` in `diamondComplex`. -/
theorem boundaryUp_diamondT2 :
    boundaryUp diamondComplex 1 (diamondComplex.hilbertBasis 2 diamondT2) =
      diamondComplex.hilbertBasis 1 diamondE3 - diamondComplex.hilbertBasis 1 diamondE4 +
        diamondComplex.hilbertBasis 1 diamondE5 := by
  have hf := face_triple_fin4 diamondT2 (by decide : (0 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3)
    rfl
  have hf0 : diamondT2.face 0 = diamondE5 := RealizationCell.ext hf.1
  have hf1 : diamondT2.face 1 = diamondE4 := RealizationCell.ext hf.2.1
  have hf2 : diamondT2.face 2 = diamondE3 := RealizationCell.ext hf.2.2
  rw [boundaryUp_hilbertBasis, Fin.sum_univ_three, hf0, hf1, hf2]; simp [sub_eq_add_neg]; abel

private def cycleThreeEdge0 : (standardSuccSimplexBoundary 1).RealizationCell 1 :=
  ⟨⟨{1, 2}, mem_standardSuccSimplexBoundary_iff.mpr ⟨Finset.insert_nonempty _ _,
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, by decide⟩⟩⟩, by decide⟩

private def cycleThreeEdge1 : (standardSuccSimplexBoundary 1).RealizationCell 1 :=
  ⟨⟨{0, 2}, mem_standardSuccSimplexBoundary_iff.mpr ⟨Finset.insert_nonempty _ _,
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, by decide⟩⟩⟩, by decide⟩

private def cycleThreeEdge2 : (standardSuccSimplexBoundary 1).RealizationCell 1 :=
  ⟨⟨{0, 1}, mem_standardSuccSimplexBoundary_iff.mpr ⟨Finset.insert_nonempty _ _,
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, by decide⟩⟩⟩, by decide⟩

private def cycleThreeEdgeEquiv : (standardSuccSimplexBoundary 1).RealizationCell 1 ≃ Fin 3 where
  toFun e := if e.1.1 = {1, 2} then 0 else if e.1.1 = {0, 2} then 1 else 2
  invFun | 0 => cycleThreeEdge0 | 1 => cycleThreeEdge1 | 2 => cycleThreeEdge2
  left_inv e := by
    rcases e with ⟨⟨σ, _⟩, hcard⟩
    have hpow : (Finset.univ : Finset (Fin 3)).powersetCard 2 =
        {{1, 2}, {0, 2}, {0, 1}} := by decide
    have hcases : σ = {1, 2} ∨ σ = {0, 2} ∨ σ = {0, 1} := by
      have hm := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩
      rw [hpow] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; exact hm
    rcases hcases with rfl | rfl | rfl <;> apply RealizationCell.ext <;> dsimp only
    · rw [show (if ({1, 2} : Finset (Fin 3)) = {1, 2} then (0 : Fin 3) else
        if ({1, 2} : Finset (Fin 3)) = {0, 2} then 1 else 2) = 0 from by decide]; rfl
    · rw [show (if ({0, 2} : Finset (Fin 3)) = {1, 2} then (0 : Fin 3) else
        if ({0, 2} : Finset (Fin 3)) = {0, 2} then 1 else 2) = 1 from by decide]; rfl
    · rw [show (if ({0, 1} : Finset (Fin 3)) = {1, 2} then (0 : Fin 3) else
        if ({0, 1} : Finset (Fin 3)) = {0, 2} then 1 else 2) = 2 from by decide]; rfl
  right_inv i := by
    fin_cases i <;> dsimp only [cycleThreeEdge0, cycleThreeEdge1, cycleThreeEdge2] <;> decide

private def cycleThreeVertEquiv : (standardSuccSimplexBoundary 1).RealizationCell 0 ≃ Fin 3 where
  toFun c := c.vertexEmbedding 0
  invFun i := RealizationCell.vertex (standardSuccSimplexBoundary 1) i
  left_inv c := (RealizationCell.eq_vertex c).symm
  right_inv i := RealizationCell.vertexEmbedding_vertex i 0

/-- Canonical bijection between `1`-cells and `0`-cells of `C₃ = standardSuccSimplexBoundary 1`. -/
def cycleThreeCellEquiv :
    (standardSuccSimplexBoundary 1).RealizationCell 1 ≃
      (standardSuccSimplexBoundary 1).RealizationCell 0 :=
  cycleThreeEdgeEquiv.trans cycleThreeVertEquiv.symm

private theorem cycleThreeCellEquiv_symm_vertex (i : Fin 3) :
    cycleThreeCellEquiv.symm (RealizationCell.vertex (standardSuccSimplexBoundary 1) i) =
      cycleThreeEdgeEquiv.symm i := by
  change cycleThreeEdgeEquiv.symm
    (cycleThreeVertEquiv (RealizationCell.vertex (standardSuccSimplexBoundary 1) i)) = _
  rw [show cycleThreeVertEquiv (RealizationCell.vertex (standardSuccSimplexBoundary 1) i) = i from
    RealizationCell.vertexEmbedding_vertex i 0]

/-- Canonical isometric equivalence `ℋ₁(C₃) ≃ₗᵢ[ℝ] ℋ₀(C₃)` on `standardSuccSimplexBoundary 1`. -/
def cycleThreeChainEquiv :
    (standardSuccSimplexBoundary 1).HilbertChain 1 ≃ₗᵢ[ℝ]
      (standardSuccSimplexBoundary 1).HilbertChain 0 where
  toFun x := ⟨fun v ↦ x (cycleThreeCellEquiv.symm v), Memℓp.all _⟩
  invFun y := ⟨fun e ↦ y (cycleThreeCellEquiv e), Memℓp.all _⟩
  left_inv x := by ext e; simp
  right_inv y := by ext v; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    let := Fintype.ofFinite ((standardSuccSimplexBoundary 1).RealizationCell 0)
    let := Fintype.ofFinite ((standardSuccSimplexBoundary 1).RealizationCell 1)
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      lp.inner_eq_tsum, lp.inner_eq_tsum, tsum_fintype, tsum_fintype]
    exact Fintype.sum_equiv cycleThreeCellEquiv.symm _ _ fun _ ↦ rfl

/-- Evaluation of `cycleThreeChainEquiv` at a `0`-cell `v`. -/
@[simp, grind =] theorem cycleThreeChainEquiv_apply
    (x : (standardSuccSimplexBoundary 1).HilbertChain 1)
    (v : (standardSuccSimplexBoundary 1).RealizationCell 0) :
    cycleThreeChainEquiv x v = x (cycleThreeCellEquiv.symm v) := by rfl

/-- Evaluation of `cycleThreeChainEquiv.symm` at a `1`-cell `e`. -/
@[simp, grind =] theorem cycleThreeChainEquiv_symm_apply
    (y : (standardSuccSimplexBoundary 1).HilbertChain 0)
    (e : (standardSuccSimplexBoundary 1).RealizationCell 1) :
    cycleThreeChainEquiv.symm y e = y (cycleThreeCellEquiv e) := by rfl

private theorem cycleThree_downEquiv_smulRight_sum :
    let C₃ := standardSuccSimplexBoundary 1
    let v₀ : C₃.RealizationCell 0 := RealizationCell.vertex C₃ 0
    let s : C₃.HilbertChain 0 := C₃.hilbertBasis 0 v₀ +
      C₃.hilbertBasis 0 (RealizationCell.vertex C₃ 1) +
        C₃.hilbertBasis 0 (RealizationCell.vertex C₃ 2)
    DownEquiv C₃ 0 0 (ContinuousLinearMap.smulRight (innerSL ℝ s) (C₃.hilbertBasis 0 v₀)) := by
  let C₃ := standardSuccSimplexBoundary 1
  let v₀ := RealizationCell.vertex C₃ 0; let v₁ := RealizationCell.vertex C₃ 1
  let v₂ := RealizationCell.vertex C₃ 2
  let s : C₃.HilbertChain 0 := C₃.hilbertBasis 0 v₀ + C₃.hilbertBasis 0 v₁ + C₃.hilbertBasis 0 v₂
  have hv01 : v₀ ≠ v₁ := fun h ↦ by have := congrArg (fun d ↦ d.1.1) h; simp [v₀, v₁] at this
  have hv02 : v₀ ≠ v₂ := fun h ↦ by have := congrArg (fun d ↦ d.1.1) h; simp [v₀, v₂] at this
  have hv12 : v₁ ≠ v₂ := fun h ↦ by have := congrArg (fun d ↦ d.1.1) h; simp [v₁, v₂] at this
  have hs_ker : s ∈ LinearMap.ker (ContinuousLinearMap.adjoint (boundaryUp C₃ 0)).toLinearMap := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]; ext c
    rw [← C₃.inner_hilbertBasis_left 1 c, ContinuousLinearMap.adjoint_inner_right,
      boundaryUp_hilbertBasis, Fin.sum_univ_two, inner_add_left]
    have hsum : ∀ c₀ : C₃.RealizationCell 0, ⟪C₃.hilbertBasis 0 c₀, s⟫_ℝ = 1 := fun c₀ ↦ by
      have hc₀ : c₀ = v₀ ∨ c₀ = v₁ ∨ c₀ = v₂ := by
        have hvc := c₀.eq_vertex; generalize hidx : c₀.vertexEmbedding 0 = k; fin_cases k
        · exact Or.inl (hvc.trans (congrArg (RealizationCell.vertex C₃) hidx))
        · exact Or.inr (Or.inl (hvc.trans (congrArg (RealizationCell.vertex C₃) hidx)))
        · exact Or.inr (Or.inr (hvc.trans (congrArg (RealizationCell.vertex C₃) hidx)))
      rcases hc₀ with rfl | rfl | rfl <;>
        simp only [s, inner_add_right, hilbertBasis_def, lp.inner_single_left, lp.single_apply]
      · simp [hv01, hv02]
      · simp [hv01.symm, hv12]
      · simp [hv02.symm, hv12.symm]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, inner_neg_left,
      hsum (c.face 0), hsum (c.face 1), add_neg_cancel, lp.coeFn_zero, Pi.zero_apply]
  have hs_ortho : s ∈ (LinearMap.range (boundaryUp C₃ 0).toLinearMap)ᗮ := by
    rwa [ContinuousLinearMap.orthogonal_range]
  rw [downEquiv_iff]; refine funext fun x ↦ ?_
  have hmem : projUp C₃ 0 x ∈ LinearMap.range (boundaryUp C₃ 0).toLinearMap := by
    rw [projUp_def]; exact Submodule.starProjection_apply_mem _ x
  have hinner : ⟪s, projUp C₃ 0 x⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ s).mp hs_ortho _ hmem
  have hB0 : ContinuousLinearMap.smulRight (innerSL ℝ s) (C₃.hilbertBasis 0 v₀)
      (projUp C₃ 0 x) = 0 := by
    rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hinner, zero_smul]
  rw [Pi.zero_apply, hB0]

/-- Counterexample on `C₃ = standardSuccSimplexBoundary 1` showing that replacing the rightmost
`B_d` by `B_d^*` in `B_d^* ∘ F_d^↓ ∘ B_d` fails to be invariant under `DownEquiv`. -/
theorem lem_one_to_one_typo_counterexample :
    ∃ A B : (standardSuccSimplexBoundary 1).HilbertChain 0 →
      (standardSuccSimplexBoundary 1).HilbertChain 0,
      ContDiff ℝ ⊤ A ∧ ContDiff ℝ ⊤ B ∧
      DownEquiv (standardSuccSimplexBoundary 1) 0 A B ∧
      downCoupling (standardSuccSimplexBoundary 1) 1 A =
        downCoupling (standardSuccSimplexBoundary 1) 1 B ∧
      (fun x ↦ ContinuousLinearMap.adjoint (boundaryDown (standardSuccSimplexBoundary 1) 1)
          (A (cycleThreeChainEquiv
            (ContinuousLinearMap.adjoint (boundaryDown (standardSuccSimplexBoundary 1) 1) x)))) ≠
        (fun x ↦ ContinuousLinearMap.adjoint (boundaryDown (standardSuccSimplexBoundary 1) 1)
          (B (cycleThreeChainEquiv
            (ContinuousLinearMap.adjoint
              (boundaryDown (standardSuccSimplexBoundary 1) 1) x)))) := by
  let C₃ := standardSuccSimplexBoundary 1
  let v₀ := RealizationCell.vertex C₃ 0; let v₁ := RealizationCell.vertex C₃ 1
  let v₂ := RealizationCell.vertex C₃ 2
  let e₀₁ := cycleThreeEdge2; let e₀₂ := cycleThreeEdge1; let e₁₂ := cycleThreeEdge0
  let s : C₃.HilbertChain 0 := C₃.hilbertBasis 0 v₀ + C₃.hilbertBasis 0 v₁ + C₃.hilbertBasis 0 v₂
  let B₀ : C₃.HilbertChain 0 →L[ℝ] C₃.HilbertChain 0 :=
    ContinuousLinearMap.smulRight (innerSL ℝ s) (C₃.hilbertBasis 0 v₀)
  have hDown : DownEquiv C₃ 0 0 B₀ := cycleThree_downEquiv_smulRight_sum
  refine ⟨0, B₀, contDiff_const, B₀.contDiff, hDown,
    (downCoupling_succ_eq_iff C₃ 0 0 B₀).mpr hDown, fun hfun ↦ ?_⟩
  have hadj : ∀ z : C₃.HilbertChain 0, ContinuousLinearMap.adjoint (boundaryDown C₃ 1) z =
      ContinuousLinearMap.adjoint (boundaryUp C₃ 0) z := fun z ↦ by
    rw [boundaryDown_succ]; rfl
  have hx := congrArg (fun g ↦ g (C₃.hilbertBasis 0 v₀) e₀₁) hfun
  dsimp only at hx
  rw [Pi.zero_apply, hadj 0, map_zero, lp.coeFn_zero, Pi.zero_apply, hadj, hadj] at hx
  let y₀ := ContinuousLinearMap.adjoint (boundaryUp C₃ 0) (C₃.hilbertBasis 0 v₀)
  have hv01 : v₀ ≠ v₁ := fun h ↦ by have := congrArg (fun d ↦ d.1.1) h; simp [v₀, v₁] at this
  have hv02 : v₀ ≠ v₂ := fun h ↦ by have := congrArg (fun d ↦ d.1.1) h; simp [v₀, v₂] at this
  have hp01 := face_pair_eq e₀₁ (by decide : (0 : Fin 3) < 1) rfl
  have hp02 := face_pair_eq e₀₂ (by decide : (0 : Fin 3) < 2) rfl
  have hp12 := face_pair_eq e₁₂ (by decide : (1 : Fin 3) < 2) rfl
  have hy0_01 : y₀ e₀₁ = -1 := by
    dsimp only [y₀]; rw [← C₃.inner_hilbertBasis_left 1 e₀₁,
      ContinuousLinearMap.adjoint_inner_right, boundaryUp_hilbertBasis, Fin.sum_univ_two,
      hp01.1, hp01.2]
    simp [inner_add_left, hilbertBasis_def, lp.inner_single_left, lp.single_apply, C₃, v₀, v₁,
      hv01.symm]
  have hy0_02 : y₀ e₀₂ = -1 := by
    dsimp only [y₀]; rw [← C₃.inner_hilbertBasis_left 1 e₀₂,
      ContinuousLinearMap.adjoint_inner_right, boundaryUp_hilbertBasis, Fin.sum_univ_two,
      hp02.1, hp02.2]
    simp [inner_add_left, hilbertBasis_def, lp.inner_single_left, lp.single_apply, C₃, v₀, v₂,
      hv02.symm]
  have hy0_12 : y₀ e₁₂ = 0 := by
    dsimp only [y₀]; rw [← C₃.inner_hilbertBasis_left 1 e₁₂,
      ContinuousLinearMap.adjoint_inner_right, boundaryUp_hilbertBasis, Fin.sum_univ_two,
      hp12.1, hp12.2]
    simp [inner_add_left, hilbertBasis_def, lp.inner_single_left, lp.single_apply, C₃, v₀, v₁, v₂,
      hv01.symm, hv02.symm]
  have hs_inner : ⟪s, cycleThreeChainEquiv y₀⟫_ℝ = -2 := by
    simp only [s, inner_add_left, inner_hilbertBasis_left]
    change y₀ (cycleThreeCellEquiv.symm v₀) + y₀ (cycleThreeCellEquiv.symm v₁) +
      y₀ (cycleThreeCellEquiv.symm v₂) = -2
    rw [cycleThreeCellEquiv_symm_vertex 0, cycleThreeCellEquiv_symm_vertex 1,
      cycleThreeCellEquiv_symm_vertex 2]
    change y₀ e₁₂ + y₀ e₀₂ + y₀ e₀₁ = -2; rw [hy0_12, hy0_02, hy0_01]; norm_num
  have hB0_eval : B₀ (cycleThreeChainEquiv y₀) = (-2 : ℝ) • C₃.hilbertBasis 0 v₀ := by
    simp [B₀, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hs_inner]
  change (0 : ℝ) = (ContinuousLinearMap.adjoint (boundaryUp C₃ 0)
      (B₀ (cycleThreeChainEquiv y₀))) e₀₁ at hx
  rw [hB0_eval, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hy0_01] at hx; norm_num at hx

end ConcreteComplexesAndErratum

end Papers.arxiv_2204_08350
