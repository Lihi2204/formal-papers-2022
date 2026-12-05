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

public import PaperLib.LinearAlgebra.CliffordAlgebra.InnerProduct
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.KleinFour
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Papers.arxiv_2203_04066.DirectIsometry
public import TauCeti.Analysis.InnerProductSpace.SpecialOrthogonal
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
import Papers.arxiv_2203_04066.QuadraticOrthogonal
import TauCeti.GroupTheory.SpecificGroups.KleinFour

/-!
# Newton-Cartan Spacetime and the Galilean Groups `Gal(1,3)` and `GAL(1,3)`

Formalization of Sections 7 and 8 ( and ) of Michel Petitjean,
*Chirality in Affine Spaces and in Spacetime* (`arXiv:2203.04066v1`), under standard Lean axioms.

## Main declarations

- `NewtonCartanSpacetime`, `temporalDist`, `spatialDist`, `FullGalileanGroup`, `galMk`,
  `temporalSignVal`, `spatialLinear`, `boostVel`, `transTime`, `transSpace`: Newton-Cartan
  spacetime, $GAL(1,3)$, and 5-parameter decomposition.
- `galK`, `galKMulEquivZMod2Prod`, `instIsKleinFourGalK`: $\mathcal{K} = \{I, P, T, PT\}
  \cong C_2 \times C_2$.
- `galR`, `galREquivSpecialOrthogonal`, `isDirect_galR`: spatial rotations $\mathcal{R} \cong
  SO(3)$ and directness of all rotations.
- `galQ`, `galQMulEquiv`, `galB`, `galL`, `galLMulEquiv`, `galT`, `fullGalileanGroupMulEquiv`:
  repaired chain $\mathcal{Q} = \mathcal{K} \vee \mathcal{R} \cong \mathcal{K} \times
  \mathcal{R}$, $\mathcal{L} = \mathcal{B} \vee \mathcal{Q} \cong
  \mathcal{B} \rtimes \mathcal{Q}$, and $GAL(1,3) \cong \mathcal{T}
  \rtimes \mathcal{L}$.
- `HGal13`, `Gal13`, `isDirect_Gal13`, `isDirect_fullGalileanGroup_iff`: $HGal(1,3)$, $Gal(1,3)$,
  directness of $Gal(1,3)$, and full classification in $GAL(1,3)$.

## Source correspondence & Case-1 errata repairs

- `main.tex`: ,
  .
- Repaired set unions $\mathcal{K} \cup \mathcal{R}$ and
  $\mathcal{B} \cup \mathcal{Q}$ to subgroup joins `galK ⊔ galR` and
  `galB ⊔ galQ`; repaired boost conjugation $q b_v q^{-1} = b_{\varepsilon \Omega v}$ (missing
  $\varepsilon$ and typo $t \Omega v$ in ); repaired translation conjugation
  $q \tau_{(s,z)} q^{-1} = \tau_{(\varepsilon s, \Omega z)}$ and normal subgroup $\mathcal{T}$
  in ; read "square of two rotations" as "square of a rotation" in
  .
-/

public section

noncomputable section

namespace Papers.arxiv_2203_04066

section NewtonCartan

/-- Newton-Cartan spacetime $\mathbb{R} \times \mathbb{R}^3$. -/
abbrev NewtonCartanSpacetime : Type := ℝ × EuclideanSpace ℝ (Fin 3)

/-- Temporal distance $|p_1 - q_1|$ on Newton-Cartan spacetime. -/
def temporalDist (p q : NewtonCartanSpacetime) : ℝ := |p.1 - q.1|
theorem temporalDist_def : temporalDist = fun p q ↦ |p.1 - q.1| := by rfl
@[simp] theorem temporalDist_apply (p q : NewtonCartanSpacetime) :
    temporalDist p q = |p.1 - q.1| := by rfl
theorem temporalDist_eq_zero_iff (p q : NewtonCartanSpacetime) :
    temporalDist p q = 0 ↔ p.1 = q.1 := by simp [temporalDist_apply, abs_eq_zero, sub_eq_zero]

/-- Spatial distance $\|p_2 - q_2\|$ on simultaneous slices. -/
def spatialDist (p q : NewtonCartanSpacetime) : ℝ := ‖p.2 - q.2‖
theorem spatialDist_def : spatialDist = fun p q ↦ ‖p.2 - q.2‖ := by rfl
@[simp] theorem spatialDist_apply (p q : NewtonCartanSpacetime) :
    spatialDist p q = ‖p.2 - q.2‖ := by rfl

/-- Full isometry group $GAL(1,3)$ of Newton-Cartan spacetime. -/
def FullGalileanGroup : Subgroup (NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime) where
  carrier := {f | (∀ p q, temporalDist (f p) (f q) = temporalDist p q) ∧
    (∀ p q, p.1 = q.1 → spatialDist (f p) (f q) = spatialDist p q)}
  one_mem' := ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  mul_mem' := by
    rintro f g ⟨hf₁, hf₂⟩ ⟨hg₁, hg₂⟩
    refine ⟨fun p q ↦ (hf₁ (g p) (g q)).trans (hg₁ p q), fun p q hpq ↦ ?_⟩
    have hgpq : (g p).1 = (g q).1 := by
      rw [← temporalDist_eq_zero_iff, hg₁ p q, temporalDist_eq_zero_iff]; exact hpq
    exact (hf₂ (g p) (g q) hgpq).trans (hg₂ p q hpq)
  inv_mem' := by
    rintro f ⟨hf₁, hf₂⟩; refine ⟨fun p q ↦ ?_, fun p q hpq ↦ ?_⟩
    · simpa [AffineEquiv.inv_def] using (hf₁ (f⁻¹ p) (f⁻¹ q)).symm
    · have h1 : (f⁻¹ p).1 = (f⁻¹ q).1 := by
        rw [← temporalDist_eq_zero_iff]
        simpa [AffineEquiv.inv_def, temporalDist_apply, hpq] using (hf₁ (f⁻¹ p) (f⁻¹ q)).symm
      simpa [AffineEquiv.inv_def] using (hf₂ (f⁻¹ p) (f⁻¹ q) h1).symm

@[simp] theorem mem_fullGalileanGroup_iff
    {f : NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime} :
    f ∈ FullGalileanGroup ↔ (∀ p q, temporalDist (f p) (f q) = temporalDist p q) ∧
      (∀ p q, p.1 = q.1 → spatialDist (f p) (f q) = spatialDist p q) := by exact Iff.rfl
theorem temporalDist_map_of_mem_fullGalileanGroup (f : FullGalileanGroup)
    (p q : NewtonCartanSpacetime) :
    temporalDist ((f : NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime) p)
      ((f : NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime) q) = temporalDist p q :=
  (mem_fullGalileanGroup_iff.mp f.2).1 p q
theorem spatialDist_map_of_mem_fullGalileanGroup (f : FullGalileanGroup)
    {p q : NewtonCartanSpacetime} (hpq : p.1 = q.1) :
    spatialDist ((f : NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime) p)
      ((f : NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime) q) = spatialDist p q :=
  (mem_fullGalileanGroup_iff.mp f.2).2 p q hpq
theorem fullGalileanGroup_ext {f g : FullGalileanGroup}
    (h : ∀ p, (f : NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime) p =
      (g : NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime) p) : f = g :=
  Subtype.ext (AffineEquiv.ext h)

end NewtonCartan

section GalileanCoordinates

private def galLinearEquiv (ε : ℝ) (hε : ε ^ 2 = 1)
    (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3)) : NewtonCartanSpacetime ≃ₗ[ℝ] NewtonCartanSpacetime where
  toFun p := (ε * p.1, A p.2 + p.1 • v)
  invFun p := (ε * p.1, A.symm (p.2 - (ε * p.1) • v))
  left_inv p := Prod.ext (by dsimp; linear_combination p.1 * hε)
    (by dsimp; rw [show ε * (ε * p.1) = p.1 by linear_combination p.1 * hε,
      add_sub_cancel_right, A.symm_apply_apply])
  right_inv p := Prod.ext (by dsimp; linear_combination p.1 * hε)
    (by dsimp; rw [A.apply_symm_apply, sub_add_cancel])
  map_add' p q := Prod.ext (by dsimp; ring) (by dsimp; rw [map_add, add_smul]; module)
  map_smul' r p := Prod.ext (by dsimp; ring) (by dsimp; rw [map_smul, mul_smul, smul_add])

/-- Constructor for `(t, x) ↦ (ε * t + s, A x + t • v + z)` in `FullGalileanGroup`. -/
def galMk (ε : ℝ) (hε : ε ^ 2 = 1)
    (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3)) (s : ℝ) (z : EuclideanSpace ℝ (Fin 3)) : FullGalileanGroup :=
  ⟨{ toFun := fun p ↦ (ε * p.1 + s, A p.2 + p.1 • v + z)
     invFun := fun p ↦ (ε * (p.1 - s), A.symm (p.2 - z - (ε * (p.1 - s)) • v))
     left_inv := fun p ↦ Prod.ext (by dsimp; linear_combination p.1 * hε)
       (by dsimp; rw [show ε * (ε * p.1 + s - s) = p.1 by linear_combination p.1 * hε,
         add_sub_cancel_right, add_sub_cancel_right, A.symm_apply_apply])
     right_inv := fun p ↦ Prod.ext (by dsimp; linear_combination (p.1 - s) * hε)
       (by dsimp; rw [A.apply_symm_apply, sub_add_cancel, sub_add_cancel])
     linear := galLinearEquiv ε hε A v
     map_vadd' := fun p w ↦ Prod.ext (by dsimp [galLinearEquiv]; ring)
       (by dsimp [galLinearEquiv]; rw [map_add, add_smul]; module) },
   mem_fullGalileanGroup_iff.mpr ⟨fun p q ↦ by
      have hε_abs : |ε| = 1 :=
        (sq_eq_one_iff.mp (by rw [sq_abs]; exact hε)).resolve_right (by linarith [abs_nonneg ε])
      simp [temporalDist_apply, show ε * p.1 + s - (ε * q.1 + s) = ε * (p.1 - q.1) by ring,
        abs_mul, hε_abs],
    fun p q hpq ↦ by
      simp only [spatialDist_apply, AffineEquiv.coe_mk, Equiv.coe_fn_mk, hpq]
      rw [show (A p.2 + q.1 • v + z) - (A q.2 + q.1 • v + z) = A (p.2 - q.2) by
        rw [map_sub]; module, A.norm_map]⟩⟩

section GalMkCoe
variable (ε : ℝ) (hε : ε ^ 2 = 1)
  (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
  (v : EuclideanSpace ℝ (Fin 3)) (s : ℝ) (z : EuclideanSpace ℝ (Fin 3))
@[simp] theorem coe_galMk_apply (p : NewtonCartanSpacetime) :
    ((galMk ε hε A v s z : NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime) p) =
      (ε * p.1 + s, A p.2 + p.1 • v + z) := by rfl
@[simp] theorem coe_galMk_linear_apply (w : NewtonCartanSpacetime) :
    (galMk ε hε A v s z : NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime).linear w =
      (ε * w.1, A w.2 + w.1 • v) := by rfl
end GalMkCoe

private lemma fullGalileanGroup_linear_zero_fst (f : FullGalileanGroup)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ((f : NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime).linear (0, x)).1 = 0 := by
  have htd := temporalDist_map_of_mem_fullGalileanGroup f ((0 : ℝ), x) ((0 : ℝ), 0)
  conv_lhs at htd =>
    rw [show ((0 : ℝ), x) = ((0 : ℝ), x) +ᵥ ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) by simp,
      AffineEquiv.map_vadd, vadd_eq_add]
  simpa [temporalDist_apply, sub_eq_zero, abs_eq_zero] using htd

private lemma fullGalileanGroup_linear_fst (f : FullGalileanGroup) (w : NewtonCartanSpacetime) :
    ((f : NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime).linear w).1 =
      w.1 * ((f : NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime).linear (1, 0)).1 := by
  conv_lhs =>
    rw [show w = w.1 • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) + (0, w.2) by ext <;> simp,
      map_add, map_smul]
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul,
    fullGalileanGroup_linear_zero_fst, add_zero]

/-- Temporal sign $\varepsilon \in \{ \pm 1 \}$ of a transformation in `FullGalileanGroup`. -/
def temporalSignVal (f : FullGalileanGroup) : ℝ :=
  ((f : NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime).linear (1, 0)).1
theorem temporalSignVal_def : temporalSignVal = fun f : FullGalileanGroup ↦
    ((f : NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime).linear (1, 0)).1 := by rfl
theorem temporalSignVal_sq (f : FullGalileanGroup) : temporalSignVal f ^ 2 = 1 := by
  have htd := temporalDist_map_of_mem_fullGalileanGroup f ((1 : ℝ), 0) ((0 : ℝ), 0)
  conv_lhs at htd =>
    rw [show ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) =
        ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) +ᵥ ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin 3)))
      by simp, AffineEquiv.map_vadd, vadd_eq_add]
  simp only [temporalDist_apply, Prod.fst_add, add_sub_cancel_right, sub_zero, abs_one] at htd
  rw [temporalSignVal_def, ← sq_abs]; dsimp; rw [htd, one_pow]
theorem temporalSignVal_eq_one_or_neg_one (f : FullGalileanGroup) :
    temporalSignVal f = 1 ∨ temporalSignVal f = -1 := sq_eq_one_iff.mp (temporalSignVal_sq f)
@[simp] theorem temporalSignVal_one : temporalSignVal 1 = 1 := by
  simp [temporalSignVal_def, AffineEquiv.one_def]
@[simp] theorem temporalSignVal_mul (f g : FullGalileanGroup) :
    temporalSignVal (f * g) = temporalSignVal f * temporalSignVal g := by
  simp only [temporalSignVal_def, Subgroup.coe_mul, AffineEquiv.mul_def]
  exact (fullGalileanGroup_linear_fst f _).trans (mul_comm _ _)
@[simp] theorem temporalSignVal_inv (f : FullGalileanGroup) :
    temporalSignVal f⁻¹ = temporalSignVal f := by
  have h : temporalSignVal f * temporalSignVal f⁻¹ = 1 := by
    simpa using (temporalSignVal_mul f f⁻¹).symm
  linear_combination -temporalSignVal f⁻¹ * temporalSignVal_sq f + temporalSignVal f * h

/-- Multiplicative temporal sign homomorphism `FullGalileanGroup →* ℝˣ`. -/
def temporalSign : FullGalileanGroup →* ℝˣ where
  toFun f := ⟨temporalSignVal f, temporalSignVal f,
    by rw [← _root_.sq, temporalSignVal_sq], by rw [← _root_.sq, temporalSignVal_sq]⟩
  map_one' := Units.ext temporalSignVal_one
  map_mul' f g := Units.ext (temporalSignVal_mul f g)
@[simp] theorem coe_temporalSign (f : FullGalileanGroup) :
    (temporalSign f : ℝ) = temporalSignVal f := by rfl

private def spatialLinearFun (f : FullGalileanGroup) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := ((f : NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime).linear ((0 : ℝ), x)).2
  map_add' x y := by rw [show ((0 : ℝ), x + y) = (0, x) + (0, y) by ext <;> simp, map_add]; rfl
  map_smul' r x := by rw [show ((0 : ℝ), r • x) = r • ((0 : ℝ), x) by ext <;> simp, map_smul]; rfl
private lemma spatialLinearFun_comp_apply (f g : FullGalileanGroup)
    (x : EuclideanSpace ℝ (Fin 3)) :
    spatialLinearFun f (spatialLinearFun g x) = spatialLinearFun (f * g) x := by
  have h0 : ((0 : ℝ), spatialLinearFun g x) =
      (g : NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime).linear ((0 : ℝ), x) :=
    Prod.ext (fullGalileanGroup_linear_zero_fst g x).symm rfl
  change ((f : NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime).linear
    ((0 : ℝ), spatialLinearFun g x)).2 = _
  rw [h0]; rfl

/-- Spatial orthogonal transformation $A \in O(3)$ of an element of `FullGalileanGroup`. -/
def spatialLinear :
    FullGalileanGroup →* (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) where
  toFun f :=
    { spatialLinearFun f with
      invFun := spatialLinearFun f⁻¹
      left_inv := fun x ↦ by
        change spatialLinearFun f⁻¹ (spatialLinearFun f x) = x
        rw [spatialLinearFun_comp_apply, inv_mul_cancel]
        simp [spatialLinearFun, AffineEquiv.one_def]
      right_inv := fun x ↦ by
        change spatialLinearFun f (spatialLinearFun f⁻¹ x) = x
        rw [spatialLinearFun_comp_apply, mul_inv_cancel]
        simp [spatialLinearFun, AffineEquiv.one_def]
      norm_map' := fun x ↦ by
        have hsd := spatialDist_map_of_mem_fullGalileanGroup
          f (p := ((0 : ℝ), x)) (q := (0, 0)) rfl
        conv_lhs at hsd =>
          rw [show ((0 : ℝ), x) = ((0 : ℝ), x) +ᵥ ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin 3)))
            by simp, AffineEquiv.map_vadd, vadd_eq_add]
        simpa [spatialDist_apply, spatialLinearFun] using hsd }
  map_one' := LinearIsometryEquiv.ext fun x ↦ by simp [spatialLinearFun, AffineEquiv.one_def]
  map_mul' f g := LinearIsometryEquiv.ext fun x ↦ (spatialLinearFun_comp_apply f g x).symm

theorem spatialLinear_def (f : FullGalileanGroup) (x : EuclideanSpace ℝ (Fin 3)) :
    spatialLinear f x =
      ((f : NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime).linear (0, x)).2 := by rfl
@[simp] theorem spatialLinear_apply (f : FullGalileanGroup) (x : EuclideanSpace ℝ (Fin 3)) :
    ((f : NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime).linear (0, x)).2 =
      spatialLinear f x := by rfl
@[simp] theorem spatialLinear_one : spatialLinear 1 = 1 := map_one spatialLinear
@[simp] theorem spatialLinear_mul (f g : FullGalileanGroup) :
    spatialLinear (f * g) = spatialLinear f * spatialLinear g := map_mul spatialLinear f g
@[simp] theorem spatialLinear_inv (f : FullGalileanGroup) :
    spatialLinear f⁻¹ = (spatialLinear f)⁻¹ := map_inv spatialLinear f

private def spatialLinearEquivHom :
    (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) →*
      (EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) where
  toFun A := A.toLinearEquiv; map_one' := rfl; map_mul' _ _ := rfl

/-- Spatial determinant homomorphism `FullGalileanGroup →* ℝˣ`. -/
def spatialDetHom : FullGalileanGroup →* ℝˣ :=
  LinearEquiv.det.comp (spatialLinearEquivHom.comp spatialLinear)
theorem spatialDetHom_def (f : FullGalileanGroup) :
    spatialDetHom f = LinearEquiv.det (spatialLinear f).toLinearEquiv := by rfl
@[simp] theorem coe_spatialDetHom (f : FullGalileanGroup) :
    (spatialDetHom f : ℝ) = LinearMap.det (spatialLinear f).toLinearMap := by
  rw [spatialDetHom_def]; simp
theorem linearIsometryEquiv_det_eq_one_or_neg_one
    (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    LinearMap.det A.toLinearMap = 1 ∨ LinearMap.det A.toLinearMap = -1 := by
  have h := Unitary.det_eq_one_or_eq_neg_one (Unitary.linearIsometryEquiv.symm A)
  have heq : ((Unitary.linearIsometryEquiv.symm A :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = A.toLinearMap := rfl
  rw [ContinuousLinearMap.det, heq] at h; exact h
theorem spatialDet_eq_one_or_neg_one (f : FullGalileanGroup) :
    spatialDetHom f = 1 ∨ spatialDetHom f = -1 := by
  rcases linearIsometryEquiv_det_eq_one_or_neg_one (spatialLinear f) with h | h <;>
    [left; right] <;> exact Units.ext (by simpa using h)
theorem spatialDet_sq (f : FullGalileanGroup) : spatialDetHom f ^ 2 = 1 := by
  rcases spatialDet_eq_one_or_neg_one f with h | h <;> rw [h] <;> simp

/-- Boost velocity vector $v \in \mathbb{R}^3$ of an element of `FullGalileanGroup`. -/
def boostVel (f : FullGalileanGroup) : EuclideanSpace ℝ (Fin 3) :=
  ((f : NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime).linear (1, 0)).2
theorem boostVel_def : boostVel = fun f : FullGalileanGroup ↦
    ((f : NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime).linear (1, 0)).2 := by rfl
@[simp] theorem boostVel_one : boostVel 1 = 0 := by simp [boostVel_def, AffineEquiv.one_def]

/-- Time translation component $s \in \mathbb{R}$ of an element of `FullGalileanGroup`. -/
def transTime (f : FullGalileanGroup) : ℝ :=
  ((f : NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime) (0, 0)).1
theorem transTime_def : transTime = fun f : FullGalileanGroup ↦
    ((f : NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime) (0, 0)).1 := by rfl
@[simp] theorem transTime_one : transTime 1 = 0 := by simp [transTime_def, AffineEquiv.one_def]

/-- Space translation component $z \in \mathbb{R}^3$ of an element of `FullGalileanGroup`. -/
def transSpace (f : FullGalileanGroup) : EuclideanSpace ℝ (Fin 3) :=
  ((f : NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime) (0, 0)).2
theorem transSpace_def : transSpace = fun f : FullGalileanGroup ↦
    ((f : NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime) (0, 0)).2 := by rfl
@[simp] theorem transSpace_one : transSpace 1 = 0 := by simp [transSpace_def, AffineEquiv.one_def]

theorem coe_fullGalileanGroup_linear_apply (f : FullGalileanGroup) (w : NewtonCartanSpacetime) :
    (f : NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime).linear w =
      (temporalSignVal f * w.1, spatialLinear f w.2 + w.1 • boostVel f) := by
  have hw : w = w.1 • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) + (0, w.2) := by ext <;> simp
  apply Prod.ext
  · rw [fullGalileanGroup_linear_fst, mul_comm, temporalSignVal_def]
  · conv_lhs => rw [hw, map_add, map_smul]
    simp only [Prod.snd_add, Prod.smul_snd, spatialLinear_apply]
    change w.1 • boostVel f + spatialLinear f w.2 = _; rw [add_comm]

theorem coe_fullGalileanGroup_apply (f : FullGalileanGroup) (p : NewtonCartanSpacetime) :
    (f : NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime) p =
      (temporalSignVal f * p.1 + transTime f,
        spatialLinear f p.2 + p.1 • boostVel f + transSpace f) := by
  conv_lhs => rw [show p = p +ᵥ ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) by simp,
    AffineEquiv.map_vadd, vadd_eq_add, coe_fullGalileanGroup_linear_apply]
  exact Prod.ext (by rw [transTime_def]; rfl) (by rw [transSpace_def]; rfl)

section GalMkComponents
variable (ε : ℝ) (hε : ε ^ 2 = 1)
  (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
  (v : EuclideanSpace ℝ (Fin 3)) (s : ℝ) (z : EuclideanSpace ℝ (Fin 3))
@[simp] theorem temporalSignVal_galMk : temporalSignVal (galMk ε hε A v s z) = ε := by
  simp [temporalSignVal_def]
@[simp] theorem spatialLinear_galMk : spatialLinear (galMk ε hε A v s z) = A := by
  apply LinearIsometryEquiv.ext; intro x; rw [spatialLinear_def, coe_galMk_linear_apply]; simp
@[simp] theorem boostVel_galMk : boostVel (galMk ε hε A v s z) = v := by simp [boostVel_def]
@[simp] theorem transTime_galMk : transTime (galMk ε hε A v s z) = s := by simp [transTime_def]
@[simp] theorem transSpace_galMk : transSpace (galMk ε hε A v s z) = z := by simp [transSpace_def]
end GalMkComponents

theorem eq_galMk (f : FullGalileanGroup) :
    f = galMk (temporalSignVal f) (temporalSignVal_sq f) (spatialLinear f)
      (boostVel f) (transTime f) (transSpace f) :=
  fullGalileanGroup_ext fun p ↦ by rw [coe_fullGalileanGroup_apply, coe_galMk_apply]
theorem fullGalileanGroup_ext_components {f g : FullGalileanGroup}
    (hε : temporalSignVal f = temporalSignVal g) (hA : spatialLinear f = spatialLinear g)
    (hv : boostVel f = boostVel g) (hs : transTime f = transTime g)
    (hz : transSpace f = transSpace g) : f = g :=
  fullGalileanGroup_ext fun p ↦ by
    rw [coe_fullGalileanGroup_apply, coe_fullGalileanGroup_apply, hε, hA, hv, hs, hz]

@[simp] theorem boostVel_mul (f g : FullGalileanGroup) :
    boostVel (f * g) = spatialLinear f (boostVel g) + temporalSignVal g • boostVel f := by
  conv_lhs => simp only [boostVel_def, Subgroup.coe_mul, AffineEquiv.mul_def]
  change ((f : NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime).linear
    ((g : NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime).linear (1, 0))).2 = _
  rw [coe_fullGalileanGroup_linear_apply g (1, 0), coe_fullGalileanGroup_linear_apply f]; simp
@[simp] theorem transTime_mul (f g : FullGalileanGroup) :
    transTime (f * g) = temporalSignVal f * transTime g + transTime f := by
  change ((f : NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime)
    ((g : NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime) (0, 0))).1 = _
  rw [coe_fullGalileanGroup_apply g (0, 0), coe_fullGalileanGroup_apply f]; simp
@[simp] theorem transSpace_mul (f g : FullGalileanGroup) :
    transSpace (f * g) =
      spatialLinear f (transSpace g) + transTime g • boostVel f + transSpace f := by
  change ((f : NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime)
    ((g : NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime) (0, 0))).2 = _
  rw [coe_fullGalileanGroup_apply g (0, 0), coe_fullGalileanGroup_apply f]; simp

@[simp] theorem boostVel_inv (f : FullGalileanGroup) :
    boostVel f⁻¹ = -(temporalSignVal f • (spatialLinear f)⁻¹ (boostVel f)) := by
  have h : boostVel (f * f⁻¹) = 0 := by simp
  rw [boostVel_mul, temporalSignVal_inv] at h
  simpa using congrArg (fun x ↦ (spatialLinear f)⁻¹ x) (eq_neg_of_add_eq_zero_left h)
@[simp] theorem transTime_inv (f : FullGalileanGroup) :
    transTime f⁻¹ = -(temporalSignVal f * transTime f) := by
  have h : temporalSignVal f * transTime f⁻¹ + transTime f = 0 := by
    simpa using (transTime_mul f f⁻¹).symm
  linear_combination -transTime f⁻¹ * temporalSignVal_sq f + temporalSignVal f * h
@[simp] theorem transSpace_inv (f : FullGalileanGroup) :
    transSpace f⁻¹ =
      (spatialLinear f)⁻¹ ((temporalSignVal f * transTime f) • boostVel f - transSpace f) := by
  have h : transSpace (f * f⁻¹) = 0 := by simp
  rw [transSpace_mul, transTime_inv] at h
  have h1 : (spatialLinear f) (transSpace f⁻¹) =
      (temporalSignVal f * transTime f) • boostVel f - transSpace f := by
    rw [← sub_eq_zero, ← h]; module
  simpa using congrArg (fun x ↦ (spatialLinear f)⁻¹ x) h1

theorem galMk_mul_galMk (ε₁ : ℝ) (hε₁ : ε₁ ^ 2 = 1)
    (A₁ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (v₁ : EuclideanSpace ℝ (Fin 3)) (s₁ : ℝ) (z₁ : EuclideanSpace ℝ (Fin 3))
    (ε₂ : ℝ) (hε₂ : ε₂ ^ 2 = 1)
    (A₂ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (v₂ : EuclideanSpace ℝ (Fin 3)) (s₂ : ℝ) (z₂ : EuclideanSpace ℝ (Fin 3)) :
    galMk ε₁ hε₁ A₁ v₁ s₁ z₁ * galMk ε₂ hε₂ A₂ v₂ s₂ z₂ =
      galMk (ε₁ * ε₂) (by rw [mul_pow, hε₁, hε₂, one_mul]) (A₁ * A₂)
        (A₁ v₂ + ε₂ • v₁) (ε₁ * s₂ + s₁) (A₁ z₂ + s₂ • v₁ + z₁) := by
  apply fullGalileanGroup_ext_components <;> simp
theorem galMk_inv (ε : ℝ) (hε : ε ^ 2 = 1)
    (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3)) (s : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    (galMk ε hε A v s z)⁻¹ =
      galMk ε hε A⁻¹ (-(ε • A⁻¹ v)) (-(ε * s)) (A⁻¹ ((ε * s) • v - z)) := by
  apply fullGalileanGroup_ext_components <;> simp

end GalileanCoordinates

section BuildingBlocksAndK

private lemma neg_mul_neg_euclid :
    (LinearIsometryEquiv.neg ℝ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) *
      LinearIsometryEquiv.neg ℝ = 1 := LinearIsometryEquiv.ext fun _ ↦ by simp

/-- Parity inversion $P : (t, x) \mapsto (t, -x)$. -/
def parityInv : FullGalileanGroup := galMk 1 (by norm_num) (LinearIsometryEquiv.neg ℝ) 0 0 0
theorem parityInv_def :
    parityInv = galMk 1 (by norm_num) (LinearIsometryEquiv.neg ℝ) 0 0 0 := by rfl
@[simp] theorem coe_parityInv_apply (p : NewtonCartanSpacetime) :
    (parityInv : NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime) p = (p.1, -p.2) := by
  simp [parityInv_def]
@[simp] theorem temporalSignVal_parityInv : temporalSignVal parityInv = 1 := by
  simp [parityInv_def]
@[simp] theorem spatialLinear_parityInv :
    spatialLinear parityInv = LinearIsometryEquiv.neg ℝ := by simp [parityInv_def]
@[simp] theorem boostVel_parityInv : boostVel parityInv = 0 := by simp [parityInv_def]
@[simp] theorem transTime_parityInv : transTime parityInv = 0 := by simp [parityInv_def]
@[simp] theorem transSpace_parityInv : transSpace parityInv = 0 := by simp [parityInv_def]

/-- Time reversal $T : (t, x) \mapsto (-t, x)$. -/
def timeRev : FullGalileanGroup := galMk (-1) (by norm_num) 1 0 0 0
theorem timeRev_def : timeRev = galMk (-1) (by norm_num) 1 0 0 0 := by rfl
@[simp] theorem coe_timeRev_apply (p : NewtonCartanSpacetime) :
    (timeRev : NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime) p = (-p.1, p.2) := by
  simp [timeRev_def]
@[simp] theorem temporalSignVal_timeRev : temporalSignVal timeRev = -1 := by simp [timeRev_def]
@[simp] theorem spatialLinear_timeRev : spatialLinear timeRev = 1 := by simp [timeRev_def]
@[simp] theorem boostVel_timeRev : boostVel timeRev = 0 := by simp [timeRev_def]
@[simp] theorem transTime_timeRev : transTime timeRev = 0 := by simp [timeRev_def]
@[simp] theorem transSpace_timeRev : transSpace timeRev = 0 := by simp [timeRev_def]

/-- Combined parity-time inversion $PT : (t, x) \mapsto (-t, -x)$. -/
def parityTimeInv : FullGalileanGroup := parityInv * timeRev
theorem parityTimeInv_def : parityTimeInv = parityInv * timeRev := by rfl
@[simp] theorem coe_parityTimeInv_apply (p : NewtonCartanSpacetime) :
    (parityTimeInv : NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime) p = (-p.1, -p.2) := by
  simp [parityTimeInv_def]
@[simp] theorem temporalSignVal_parityTimeInv : temporalSignVal parityTimeInv = -1 := by
  simp [parityTimeInv_def]
@[simp] theorem spatialLinear_parityTimeInv :
    spatialLinear parityTimeInv = LinearIsometryEquiv.neg ℝ := by simp [parityTimeInv_def]
@[simp] theorem boostVel_parityTimeInv : boostVel parityTimeInv = 0 := by simp [parityTimeInv_def]
@[simp] theorem transTime_parityTimeInv : transTime parityTimeInv = 0 := by
  simp [parityTimeInv_def]
@[simp] theorem transSpace_parityTimeInv : transSpace parityTimeInv = 0 := by
  simp [parityTimeInv_def]

theorem parityInv_mul_timeRev : parityInv * timeRev = parityTimeInv := by rfl
theorem timeRev_mul_parityInv : timeRev * parityInv = parityTimeInv := by
  apply fullGalileanGroup_ext_components <;> simp
theorem parityInv_comm_timeRev : parityInv * timeRev = timeRev * parityInv :=
  parityInv_mul_timeRev.trans timeRev_mul_parityInv.symm
@[simp] theorem parityInv_mul_self : parityInv * parityInv = 1 := by
  apply fullGalileanGroup_ext_components <;> simp [neg_mul_neg_euclid]
@[simp] theorem parityInv_sq : parityInv ^ 2 = 1 := by rw [_root_.sq, parityInv_mul_self]
@[simp] theorem parityInv_inv : parityInv⁻¹ = parityInv :=
  inv_eq_of_mul_eq_one_left parityInv_mul_self
@[simp] theorem timeRev_mul_self : timeRev * timeRev = 1 := by
  apply fullGalileanGroup_ext_components <;> simp
@[simp] theorem timeRev_sq : timeRev ^ 2 = 1 := by rw [_root_.sq, timeRev_mul_self]
@[simp] theorem timeRev_inv : timeRev⁻¹ = timeRev := inv_eq_of_mul_eq_one_left timeRev_mul_self
@[simp] theorem parityTimeInv_mul_self : parityTimeInv * parityTimeInv = 1 := by
  apply fullGalileanGroup_ext_components <;> simp [neg_mul_neg_euclid]
@[simp] theorem parityTimeInv_sq : parityTimeInv ^ 2 = 1 := by
  rw [_root_.sq, parityTimeInv_mul_self]
@[simp] theorem parityTimeInv_inv : parityTimeInv⁻¹ = parityTimeInv :=
  inv_eq_of_mul_eq_one_left parityTimeInv_mul_self

private lemma parityInv_mul_parityTimeInv : parityInv * parityTimeInv = timeRev := by
  rw [← parityInv_mul_timeRev, ← mul_assoc, parityInv_mul_self, one_mul]
private lemma timeRev_mul_parityTimeInv : timeRev * parityTimeInv = parityInv := by
  rw [← timeRev_mul_parityInv, ← mul_assoc, timeRev_mul_self, one_mul]
private lemma parityTimeInv_mul_parityInv : parityTimeInv * parityInv = timeRev := by
  rw [← timeRev_mul_parityInv, mul_assoc, parityInv_mul_self, mul_one]
private lemma parityTimeInv_mul_timeRev : parityTimeInv * timeRev = parityInv := by
  rw [← parityInv_mul_timeRev, mul_assoc, timeRev_mul_self, mul_one]
private lemma neg_euclid_ne_one :
    (LinearIsometryEquiv.neg ℝ :
      EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) ≠ 1 := fun h ↦ by
  have h0 := congrArg (fun A ↦ (A (EuclideanSpace.single 0 (1 : ℝ))) 0) h; simp at h0; linarith

theorem parityInv_ne_one : parityInv ≠ 1 := fun h ↦
  neg_euclid_ne_one (by simpa using congrArg spatialLinear h)
theorem timeRev_ne_one : timeRev ≠ 1 := fun h ↦ by
  have h0 := congrArg temporalSignVal h; simp at h0; norm_num at h0
theorem parityTimeInv_ne_one : parityTimeInv ≠ 1 := fun h ↦ by
  have h0 := congrArg temporalSignVal h; simp at h0; norm_num at h0
theorem parityInv_ne_timeRev : parityInv ≠ timeRev := fun h ↦ by
  have h0 := congrArg temporalSignVal h; simp at h0; norm_num at h0
theorem parityInv_ne_parityTimeInv : parityInv ≠ parityTimeInv := fun h ↦ by
  have h0 := congrArg temporalSignVal h; simp at h0; norm_num at h0
theorem timeRev_ne_parityTimeInv : timeRev ≠ parityTimeInv := fun h ↦
  neg_euclid_ne_one (by simpa using (congrArg spatialLinear h).symm)

/-- Discrete reflection subgroup $\mathcal{K} = \{I, P, T, PT\}$. -/
def galK : Subgroup FullGalileanGroup := Subgroup.closure {parityInv, timeRev}
theorem galK_def : galK = Subgroup.closure {parityInv, timeRev} := by rfl
theorem one_mem_galK : (1 : FullGalileanGroup) ∈ galK := galK.one_mem
@[simp] theorem parityInv_mem_galK : parityInv ∈ galK := by
  rw [galK_def]; exact Subgroup.subset_closure (by simp)
@[simp] theorem timeRev_mem_galK : timeRev ∈ galK := by
  rw [galK_def]; exact Subgroup.subset_closure (by simp)
@[simp] theorem parityTimeInv_mem_galK : parityTimeInv ∈ galK :=
  galK.mul_mem parityInv_mem_galK timeRev_mem_galK

theorem mem_galK_iff {g : FullGalileanGroup} :
    g ∈ galK ↔ g = 1 ∨ g = parityInv ∨ g = timeRev ∨ g = parityTimeInv := by
  constructor
  · intro hg; rw [galK_def] at hg
    refine Subgroup.closure_induction ?_ (Or.inl rfl) ?_ ?_ hg
    · rintro x (rfl | rfl) <;> [exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl))]
    · rintro a b _ _ (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
        simp [parityInv_mul_timeRev, timeRev_mul_parityInv, parityInv_mul_parityTimeInv,
          timeRev_mul_parityTimeInv, parityTimeInv_mul_parityInv, parityTimeInv_mul_timeRev]
    · rintro a _ (rfl | rfl | rfl | rfl) <;> simp
  · rintro (rfl | rfl | rfl | rfl) <;> simp

theorem mem_galK_iff_components {g : FullGalileanGroup} :
    g ∈ galK ↔ (spatialLinear g = 1 ∨ spatialLinear g = LinearIsometryEquiv.neg ℝ) ∧
      boostVel g = 0 ∧ transTime g = 0 ∧ transSpace g = 0 := by
  constructor
  · intro hg; rcases mem_galK_iff.mp hg with rfl | rfl | rfl | rfl <;> simp
  · rintro ⟨hA, hv, hs, hz⟩; rw [mem_galK_iff]
    rcases temporalSignVal_eq_one_or_neg_one g with hε | hε <;> rcases hA with hA | hA <;>
      [left; (right; left); (right; right; left); (right; right; right)] <;>
      exact fullGalileanGroup_ext_components (by simpa using hε) (by simpa using hA)
        (by simpa using hv) (by simpa using hs) (by simpa using hz)

theorem galK_sq_eq_one (k : galK) : k ^ 2 = 1 := by
  apply Subtype.ext; rw [Subgroup.coe_pow, Subgroup.coe_one]
  rcases mem_galK_iff.mp k.2 with h | h | h | h <;> rw [h] <;> simp

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
private def galKOfZMod2Pair : ZMod 2 × ZMod 2 → galK
  | (0, 0) => ⟨1, one_mem_galK⟩
  | (1, 0) => ⟨parityInv, parityInv_mem_galK⟩
  | (0, 1) => ⟨timeRev, timeRev_mem_galK⟩
  | (1, 1) => ⟨parityTimeInv, parityTimeInv_mem_galK⟩
private def prodToGalKMulEquiv : Multiplicative (ZMod 2 × ZMod 2) ≃* galK where
  toFun x := galKOfZMod2Pair (Multiplicative.toAdd x)
  invFun k := by
    classical
    exact Multiplicative.ofAdd
      (if spatialLinear k.1 = 1 then 0 else 1, if temporalSignVal k.1 = 1 then 0 else 1)
  left_inv x := by
    classical
    apply Multiplicative.toAdd.injective
    obtain ⟨a, b, h⟩ : ∃ a b, Multiplicative.toAdd x = (a, b) := ⟨_, _, rfl⟩
    have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
      simp [galKOfZMod2Pair, h, neg_euclid_ne_one, hne1]
  right_inv k := by
    classical
    have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
    rcases mem_galK_iff.mp k.2 with h | h | h | h <;>
      (apply Subtype.ext; simp [h, galKOfZMod2Pair, neg_euclid_ne_one, hne1])
  map_mul' x₁ x₂ := by
    rw [show galKOfZMod2Pair (Multiplicative.toAdd (x₁ * x₂)) =
      galKOfZMod2Pair (Multiplicative.toAdd x₁ + Multiplicative.toAdd x₂) by simp [toAdd_mul]]
    rcases Multiplicative.toAdd x₁ with ⟨a₁, b₁⟩
    rcases Multiplicative.toAdd x₂ with ⟨a₂, b₂⟩
    rcases zmod2_cases a₁ with rfl | rfl <;> rcases zmod2_cases b₁ with rfl | rfl <;>
      rcases zmod2_cases a₂ with rfl | rfl <;> rcases zmod2_cases b₂ with rfl | rfl <;>
      apply Subtype.ext <;>
      simp [galKOfZMod2Pair, (by decide : (1 : ZMod 2) + 1 = 0),
        parityInv_mul_timeRev, timeRev_mul_parityInv, parityInv_mul_parityTimeInv,
        timeRev_mul_parityTimeInv, parityTimeInv_mul_parityInv, parityTimeInv_mul_timeRev]

/-- **Theorem**: Group isomorphism
`galK ≃* Multiplicative (ZMod 2 × ZMod 2)`. -/
def galKMulEquivZMod2Prod : galK ≃* Multiplicative (ZMod 2 × ZMod 2) := prodToGalKMulEquiv.symm
/-- **Theorem**: `galK` is a Klein four-group. -/
instance instIsKleinFourGalK : IsKleinFour galK := MulEquiv.isKleinFour prodToGalKMulEquiv

theorem isDirect_galK_iff {k : galK} : IsDirect galK k ↔ k = 1 := by
  constructor
  · intro hdir; rw [isDirect_iff_exists_list_sq] at hdir; obtain ⟨l, rfl⟩ := hdir
    induction l with
    | nil => simp
    | cons a as ih => rw [List.map_cons, List.prod_cons, galK_sq_eq_one, one_mul]; exact ih
  · rintro rfl; exact isDirect_one
theorem isDirect_galK_one : IsDirect galK 1 := isDirect_one
/-- **Theorem**: Every non-identity element of `galK` is indirect
in `galK`. -/
theorem isIndirect_galK_of_ne_one {k : galK} (hk : k ≠ 1) : IsIndirect galK k := by
  rw [isIndirect_iff_not_isDirect, isDirect_galK_iff]; exact hk
theorem isIndirect_galK_parityInv : IsIndirect galK ⟨parityInv, parityInv_mem_galK⟩ :=
  isIndirect_galK_of_ne_one (fun h ↦ parityInv_ne_one (congrArg Subtype.val h))
theorem isIndirect_galK_timeRev : IsIndirect galK ⟨timeRev, timeRev_mem_galK⟩ :=
  isIndirect_galK_of_ne_one (fun h ↦ timeRev_ne_one (congrArg Subtype.val h))
theorem isIndirect_galK_parityTimeInv :
    IsIndirect galK ⟨parityTimeInv, parityTimeInv_mem_galK⟩ :=
  isIndirect_galK_of_ne_one (fun h ↦ parityTimeInv_ne_one (congrArg Subtype.val h))

end BuildingBlocksAndK

section RotationsGalR

private lemma det_one_euclid : LinearMap.det (1 :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)).toLinearMap = 1 := LinearMap.det_id
private lemma det_mul_euclid (A B : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    LinearMap.det (A * B).toLinearMap =
      LinearMap.det A.toLinearMap * LinearMap.det B.toLinearMap := by
  rw [show (A * B).toLinearMap = A.toLinearMap.comp B.toLinearMap by ext; simp]
  exact LinearMap.det_comp _ _
private lemma det_neg_one_euclid :
    LinearMap.det (LinearIsometryEquiv.neg ℝ :
      EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)).toLinearMap = -1 := by
  rw [show (LinearIsometryEquiv.neg ℝ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] _).toLinearMap =
      (-1 : ℝ) • LinearMap.id by ext; simp,
    LinearMap.det_smul, finrank_euclideanSpace_fin, LinearMap.det_id]; norm_num
private lemma det_comp_spatialLinear (f g : FullGalileanGroup) :
    LinearMap.det (spatialLinear (f * g)).toLinearMap =
      LinearMap.det (spatialLinear f).toLinearMap *
        LinearMap.det (spatialLinear g).toLinearMap := by rw [spatialLinear_mul, det_mul_euclid]
private lemma det_inv_spatialLinear (f : FullGalileanGroup)
    (hf : LinearMap.det (spatialLinear f).toLinearMap = 1) :
    LinearMap.det (spatialLinear f⁻¹).toLinearMap = 1 := by
  have h1 := det_comp_spatialLinear f⁻¹ f
  rw [inv_mul_cancel, spatialLinear_one, det_one_euclid, hf, mul_one] at h1; exact h1.symm

/-- Spatial rotation $(t, x) \mapsto (t, A x)$ for $A \in SO(3)$. -/
def rotOf (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (_hA : LinearMap.det A.toLinearMap = 1) : FullGalileanGroup := galMk 1 (by norm_num) A 0 0 0

section RotOfAPI
variable (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
  (hA : LinearMap.det A.toLinearMap = 1)
theorem rotOf_def : rotOf A hA = galMk 1 (by norm_num) A 0 0 0 := by rfl
@[simp] theorem coe_rotOf_apply (p : NewtonCartanSpacetime) :
    (rotOf A hA : NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime) p = (p.1, A p.2) := by
  simp [rotOf_def]
@[simp] theorem temporalSignVal_rotOf : temporalSignVal (rotOf A hA) = 1 := by simp [rotOf_def]
@[simp] theorem spatialLinear_rotOf : spatialLinear (rotOf A hA) = A := by simp [rotOf_def]
@[simp] theorem boostVel_rotOf : boostVel (rotOf A hA) = 0 := by simp [rotOf_def]
@[simp] theorem transTime_rotOf : transTime (rotOf A hA) = 0 := by simp [rotOf_def]
@[simp] theorem transSpace_rotOf : transSpace (rotOf A hA) = 0 := by simp [rotOf_def]
end RotOfAPI

theorem rotOf_one (h1 : LinearMap.det (1 :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)).toLinearMap = 1 :=
    LinearMap.det_id) : rotOf 1 h1 = 1 := by apply fullGalileanGroup_ext_components <;> simp
theorem rotOf_mul (A B : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hA : LinearMap.det A.toLinearMap = 1) (hB : LinearMap.det B.toLinearMap = 1)
    (hAB : LinearMap.det (A * B).toLinearMap = 1) :
    rotOf (A * B) hAB = rotOf A hA * rotOf B hB := by
  apply fullGalileanGroup_ext_components <;> simp
theorem rotOf_inv (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hA : LinearMap.det A.toLinearMap = 1) (hAinv : LinearMap.det A⁻¹.toLinearMap = 1) :
    rotOf A⁻¹ hAinv = (rotOf A hA)⁻¹ := by apply fullGalileanGroup_ext_components <;> simp

/-- Subgroup $\mathcal{R}$ of spatial rotations with $A \in SO(3)$. -/
def galR : Subgroup FullGalileanGroup where
  carrier := {f | temporalSignVal f = 1 ∧ LinearMap.det (spatialLinear f).toLinearMap = 1 ∧
    boostVel f = 0 ∧ transTime f = 0 ∧ transSpace f = 0}
  one_mem' := ⟨by simp, by rw [spatialLinear_one, det_one_euclid], by simp, by simp, by simp⟩
  mul_mem' := by
    rintro f g ⟨hf1, hf2, hf3, hf4, hf5⟩ ⟨hg1, hg2, hg3, hg4, hg5⟩
    exact ⟨by simp [hf1, hg1], by rw [det_comp_spatialLinear, hf2, hg2, mul_one],
      by simp [hf3, hg3], by simp [hf4, hg4], by simp [hg4, hf5, hg5]⟩
  inv_mem' := by
    rintro f ⟨hf1, hf2, hf3, hf4, hf5⟩
    exact ⟨by simp [hf1], det_inv_spatialLinear f hf2, by simp [hf3], by simp [hf4],
      by simp [hf3, hf5]⟩

theorem galR_def : galR.carrier = {f | temporalSignVal f = 1 ∧
    LinearMap.det (spatialLinear f).toLinearMap = 1 ∧
    boostVel f = 0 ∧ transTime f = 0 ∧ transSpace f = 0} := by rfl
@[simp] theorem mem_galR_iff {f : FullGalileanGroup} :
    f ∈ galR ↔ temporalSignVal f = 1 ∧ LinearMap.det (spatialLinear f).toLinearMap = 1 ∧
      boostVel f = 0 ∧ transTime f = 0 ∧ transSpace f = 0 := by exact Iff.rfl
theorem rotOf_mem_galR (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hA : LinearMap.det A.toLinearMap = 1) : rotOf A hA ∈ galR :=
  mem_galR_iff.mpr ⟨by simp, by simp [hA], by simp, by simp, by simp⟩
theorem eq_rotOf_of_mem_galR {f : FullGalileanGroup} (hf : f ∈ galR) :
    f = rotOf (spatialLinear f) (mem_galR_iff.mp hf).2.1 := by
  rcases mem_galR_iff.mp hf with ⟨h1, _, h3, h4, h5⟩
  exact fullGalileanGroup_ext_components (by simpa using h1) (by simp) (by simpa using h3)
    (by simpa using h4) (by simpa using h5)

private lemma mem_specialOrthogonal_ofRealInner_iff
    {L : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3)} :
    L ∈ TauCeti.QuadraticMap.specialOrthogonalGroup
        (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 3))) ↔
      (∀ x, ‖L x‖ = ‖x‖) ∧ LinearMap.det L.toLinearMap = 1 := by
  rw [TauCeti.QuadraticMap.mem_specialOrthogonalGroup_iff,
    TauCeti.QuadraticMap.mem_orthogonalGroup_iff]
  constructor
  · rintro ⟨hQ, hdet⟩; refine ⟨fun x ↦ ?_, by simpa using congrArg Units.val hdet⟩
    have hx := hQ x
    rw [QuadraticForm.ofRealInner_eq_norm_sq, QuadraticForm.ofRealInner_eq_norm_sq] at hx
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hx
  · rintro ⟨hnorm, hdet⟩; refine ⟨fun x ↦ ?_, Units.ext (by simpa using hdet)⟩
    rw [QuadraticForm.ofRealInner_eq_norm_sq, QuadraticForm.ofRealInner_eq_norm_sq, hnorm x]

/-- Isomorphism `galR ≃* specialOrthogonalGroup (QuadraticForm.ofRealInner _)`. -/
def galREquivSpecialOrthogonal :
    galR ≃* TauCeti.QuadraticMap.specialOrthogonalGroup
      (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 3))) where
  toFun r := ⟨(spatialLinear r.1).toLinearEquiv, mem_specialOrthogonal_ofRealInner_iff.mpr
    ⟨fun x ↦ (spatialLinear r.1).norm_map x, (mem_galR_iff.mp r.2).2.1⟩⟩
  invFun g :=
    let hmem := mem_specialOrthogonal_ofRealInner_iff.mp g.2
    let A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      { (g : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) with norm_map' := hmem.1 }
    ⟨rotOf A hmem.2, rotOf_mem_galR A hmem.2⟩
  left_inv r := by
    rcases mem_galR_iff.mp r.2 with ⟨h1, _, h3, h4, h5⟩
    apply Subtype.ext; apply fullGalileanGroup_ext_components <;> simp [h1, h3, h4, h5]
  right_inv _ := Subtype.ext <| LinearEquiv.ext fun _ ↦ by simp
  map_mul' _ _ := Subtype.ext <| LinearEquiv.ext fun _ ↦ by simp

@[simp] theorem coe_galREquivSpecialOrthogonal_apply (r : galR) :
    ((galREquivSpecialOrthogonal r :
      TauCeti.QuadraticMap.specialOrthogonalGroup
        (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 3)))) :
      EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      (spatialLinear r.1).toLinearEquiv := by rfl
@[simp] theorem coe_galREquivSpecialOrthogonal_symm_apply
    (g : TauCeti.QuadraticMap.specialOrthogonalGroup
      (QuadraticForm.ofRealInner (EuclideanSpace ℝ (Fin 3))))
    (p : NewtonCartanSpacetime) :
    ((galREquivSpecialOrthogonal.symm g : FullGalileanGroup) :
        NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime) p =
      (p.1, (g : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) p.2) := by
  have hr := mem_galR_iff.mp (galREquivSpecialOrthogonal.symm g).2
  have hA := congrArg Subtype.val (galREquivSpecialOrthogonal.apply_symm_apply g)
  rw [coe_galREquivSpecialOrthogonal_apply] at hA
  rw [coe_fullGalileanGroup_apply, hr.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2]
  exact Prod.ext (by simp) (by simpa using LinearEquiv.congr_fun hA p.2)

/-- Isomorphism `galR ≃* TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin 3))`. -/
def galREquivUnitarySpecialOrthogonal :
    galR ≃* TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin 3)) where
  toFun r := ⟨Unitary.linearIsometryEquiv.symm (spatialLinear r.1), by
    rw [TauCeti.mem_specialOrthogonalGroup_iff, Unitary.coe_symm_linearIsometryEquiv_apply,
      ContinuousLinearMap.det]
    exact (mem_galR_iff.mp r.2).2.1⟩
  invFun u :=
    let A := Unitary.linearIsometryEquiv u.1
    have hA : LinearMap.det A.toLinearMap = 1 := by
      change LinearMap.det ((u.1 :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 1
      simpa [ContinuousLinearMap.det] using (TauCeti.mem_specialOrthogonalGroup_iff).mp u.2
    ⟨rotOf A hA, rotOf_mem_galR A hA⟩
  left_inv r := by
    rcases mem_galR_iff.mp r.2 with ⟨h1, _, h3, h4, h5⟩
    apply Subtype.ext; apply fullGalileanGroup_ext_components <;> simp [h1, h3, h4, h5]
  right_inv _ := Subtype.ext <| Subtype.ext <| ContinuousLinearMap.ext fun _ ↦ by simp
  map_mul' _ _ := Subtype.ext (by simp only [Subgroup.coe_mul, map_mul])

@[simp] theorem coe_galREquivUnitarySpecialOrthogonal_apply (r : galR) :
    ((galREquivUnitarySpecialOrthogonal r :
      TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin 3))) :
      unitary (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))) =
      Unitary.linearIsometryEquiv.symm (spatialLinear r.1) := by rfl

/-- Every spatial rotation in `galR` is direct in `galR`. -/
theorem isDirect_galR (r : galR) : IsDirect galR r :=
  (isDirect_iff_of_mulEquiv galREquivSpecialOrthogonal r).mpr
    (isDirect_specialOrthogonalGroup_of_posDef
      (QuadraticForm.posDef_ofRealInner (V := EuclideanSpace ℝ (Fin 3)))
      (galREquivSpecialOrthogonal r))

end RotationsGalR

section SharedHelpers

private lemma eq_of_mul_eq_of_inf_eq_bot {N H : Subgroup FullGalileanGroup}
    (hinf : N ⊓ H = ⊥) {n₁ n₂ : N} {h₁ h₂ : H} (heq : n₁.1 * h₁.1 = n₂.1 * h₂.1) :
    n₁ = n₂ ∧ h₁ = h₂ := by
  have hmem : n₂.1⁻¹ * n₁.1 ∈ N ⊓ H := ⟨N.mul_mem (N.inv_mem n₂.2) n₁.2, by
    have h : n₂.1⁻¹ * n₁.1 = h₂.1 * h₁.1⁻¹ := by
      rw [← mul_inv_cancel_right (n₂.1⁻¹ * n₁.1) h₁.1, mul_assoc n₂.1⁻¹, heq]; simp
    rw [h]; exact H.mul_mem h₂.2 (H.inv_mem h₁.2)⟩
  rw [hinf] at hmem; have hn12 : n₂ = n₁ := Subtype.ext (inv_mul_eq_one.mp hmem)
  subst hn12; exact ⟨rfl, Subtype.ext (mul_left_cancel heq)⟩

private def subgroupConjAct (N H : Subgroup FullGalileanGroup)
    (hconj : ∀ h : H, ∀ n : N, h.1 * n.1 * h.1⁻¹ ∈ N) : H →* MulAut N where
  toFun h :=
    { toFun := fun n ↦ ⟨h.1 * n.1 * h.1⁻¹, hconj h n⟩
      invFun := fun n ↦ ⟨h.1⁻¹ * n.1 * h.1, by simpa using hconj h⁻¹ n⟩
      left_inv := fun n ↦ Subtype.ext (by simp [mul_assoc])
      right_inv := fun n ↦ Subtype.ext (by simp [mul_assoc])
      map_mul' := fun n₁ n₂ ↦ Subtype.ext (by simp [mul_assoc]) }
  map_one' := MulEquiv.ext fun _ ↦ Subtype.ext (by simp)
  map_mul' _ _ := MulEquiv.ext fun _ ↦ Subtype.ext (by simp [mul_assoc])

private def semidirectMulEquivOfSplit {N H S : Subgroup FullGalileanGroup}
    (hN : N ≤ S) (hH : H ≤ S) (hinf : N ⊓ H = ⊥) (φ : H →* MulAut N)
    (hφ : ∀ (h : H) (n : N), ((φ h n : N) : FullGalileanGroup) = h.1 * n.1 * h.1⁻¹)
    (split : S → N × H) (hsplit : ∀ s : S, (split s).1.1 * (split s).2.1 = s.1) :
    S ≃* N ⋊[φ] H :=
  let toHom : N ⋊[φ] H →* S :=
    SemidirectProduct.lift (Subgroup.inclusion hN) (Subgroup.inclusion hH)
      (fun h ↦ MonoidHom.ext fun n ↦ Subtype.ext (by simp [MulAut.conj_apply, hφ h n]))
  MulEquiv.symm
    { toFun := toHom, invFun := fun s ↦ ⟨(split s).1, (split s).2⟩
      left_inv := fun ⟨n, h⟩ ↦ by
        obtain ⟨hn, hh⟩ := eq_of_mul_eq_of_inf_eq_bot hinf
          (hsplit ⟨n.1 * h.1, S.mul_mem (hN n.2) (hH h.2)⟩)
        exact SemidirectProduct.ext hn hh
      right_inv := fun s ↦ Subtype.ext (hsplit s), map_mul' := toHom.map_mul }

private lemma hom_eq_one_of_isDirect {φ : FullGalileanGroup →* ℝˣ} (hsq : ∀ f, φ f ^ 2 = 1)
    {f : FullGalileanGroup} (hf : IsDirect FullGalileanGroup f) : φ f = 1 := by
  rw [isDirect_iff_exists_list_sq] at hf; obtain ⟨l, rfl⟩ := hf
  induction l with | nil => simp | cons a as ih => simp [ih, hsq]

end SharedHelpers

section SubgroupGalQ

/-- Subgroup $\mathcal{Q} = \mathcal{K} \vee \mathcal{R}$ (, repaired from
set union $\mathcal{K} \cup \mathcal{R}$). -/
def galQ : Subgroup FullGalileanGroup := galK ⊔ galR
theorem galQ_def : galQ = galK ⊔ galR := by rfl
theorem galK_le_galQ : galK ≤ galQ := le_sup_left
theorem galR_le_galQ : galR ≤ galQ := le_sup_right

@[simp] theorem mem_galQ_iff {f : FullGalileanGroup} :
    f ∈ galQ ↔ boostVel f = 0 ∧ transTime f = 0 ∧ transSpace f = 0 := by
  constructor
  · exact fun hf ↦ (sup_le (fun _ hg ↦ (mem_galK_iff_components.mp hg).2)
      (fun _ hg ↦ (mem_galR_iff.mp hg).2.2) : galQ ≤
        { carrier := {g | boostVel g = 0 ∧ transTime g = 0 ∧ transSpace g = 0}
          one_mem' := by simp
          mul_mem' := by rintro x y ⟨h1, h2, h3⟩ ⟨g1, g2, g3⟩; simp [h1, h2, h3, g1, g2, g3]
          inv_mem' := by rintro x ⟨h1, h2, h3⟩; simp [h1, h2, h3] }) hf
  · rintro ⟨hv, hs, hz⟩
    have hstep (k : FullGalileanGroup) (hk : k ∈ galK) (h1 : temporalSignVal (k * f) = 1)
        (h2 : LinearMap.det (spatialLinear (k * f)).toLinearMap = 1) : f ∈ galQ := by
      rcases mem_galK_iff_components.mp hk with ⟨_, hk3, hk4, hk5⟩
      have hr : k * f ∈ galR := mem_galR_iff.mpr
        ⟨h1, h2, by simp [hv, hk3], by simp [hs, hk4], by simp [hz, hk3, hk5]⟩
      simpa [← mul_assoc] using galQ.mul_mem (galK_le_galQ (galK.inv_mem hk)) (galR_le_galQ hr)
    rcases temporalSignVal_eq_one_or_neg_one f with hε | hε <;>
      rcases linearIsometryEquiv_det_eq_one_or_neg_one (spatialLinear f) with hdet | hdet
    · exact hstep 1 one_mem_galK (by simp [hε]) (by simp [hdet])
    · exact hstep parityInv parityInv_mem_galK (by simp [hε])
        (by simp [det_mul_euclid, det_neg_one_euclid, hdet])
    · exact hstep timeRev timeRev_mem_galK (by simp [hε]) (by simp [hdet])
    · exact hstep parityTimeInv parityTimeInv_mem_galK (by simp [hε])
        (by simp [det_mul_euclid, det_neg_one_euclid, hdet])

/-- **Theorem ((a))**: Elements of `galK` commute with elements of `galR`. -/
theorem galK_comm_galR {k r : FullGalileanGroup} (hk : k ∈ galK) (hr : r ∈ galR) :
    k * r = r * k := by
  rcases mem_galR_iff.mp hr with ⟨hr1, _, hr3, hr4, hr5⟩
  rcases mem_galK_iff_components.mp hk with ⟨hA, hk3, hk4, hk5⟩
  refine fullGalileanGroup_ext_components (by simp [mul_comm]) ?_
    (by simp [hr3, hk3]) (by simp [hr4, hk4]) (by simp [hr4, hr5, hk4, hk5])
  simp only [spatialLinear_mul]
  rcases hA with hA | hA <;> rw [hA] <;> [simp; exact LinearIsometryEquiv.ext fun _ ↦ by simp]

/-- **Theorem ((a))**: `galK ⊓ galR = ⊥`. -/
theorem galK_inf_galR : galK ⊓ galR = ⊥ := by
  rw [eq_bot_iff]; rintro g ⟨hgK, hgR⟩; rcases mem_galR_iff.mp hgR with ⟨h1, h2, _⟩
  rcases mem_galK_iff.mp hgK with rfl | rfl | rfl | rfl <;>
    [rfl; (simp [det_neg_one_euclid] at h2; norm_num at h2);
      (simp at h1; norm_num at h1); (simp at h1; norm_num at h1)]

/-- Normal subgroup instance for `galK` in `galQ` ((a)). -/
instance galK_normal_in_galQ : ((galK).subgroupOf galQ).Normal where
  conj_mem := by
    rintro ⟨k, _⟩ hk ⟨g, hg⟩; change k ∈ galK at hk
    rcases mem_galK_iff_components.mp hk with ⟨hA, hk3, hk4, hk5⟩
    rcases mem_galQ_iff.mp hg with ⟨hg3, hg4, hg5⟩
    change g * k * g⁻¹ ∈ galK; rw [mem_galK_iff_components]
    refine ⟨?_, by simp [hk3, hg3], by simp [hk4, hg4], by simp [hk3, hk4, hk5, hg3, hg4, hg5]⟩
    rcases hA with hA | hA <;> [left; right] <;>
      exact LinearIsometryEquiv.ext fun _ ↦ by simp [hA]

/-- Normal subgroup instance for `galR` in `galQ` ((a)). -/
instance galR_normal_in_galQ : ((galR).subgroupOf galQ).Normal where
  conj_mem := by
    rintro ⟨r, _⟩ hr ⟨g, hg⟩; change r ∈ galR at hr
    rcases mem_galR_iff.mp hr with ⟨hr1, hr2, hr3, hr4, hr5⟩
    rcases mem_galQ_iff.mp hg with ⟨hg3, hg4, hg5⟩
    change g * r * g⁻¹ ∈ galR; rw [mem_galR_iff]
    refine ⟨by simp [hr1, ← _root_.sq, temporalSignVal_sq], ?_, by simp [hr3, hg3],
      by simp [hr4, hg4], by simp [hr3, hr4, hr5, hg3, hg4, hg5]⟩
    rw [det_comp_spatialLinear, det_comp_spatialLinear, hr2, mul_one, ← det_comp_spatialLinear,
      mul_inv_cancel, spatialLinear_one, det_one_euclid]

private def galQSplitK (q : galQ) : galK := by
  classical exact if temporalSignVal q.1 = 1 then
    if LinearMap.det (spatialLinear q.1).toLinearMap = 1 then ⟨1, one_mem_galK⟩
    else ⟨parityInv, parityInv_mem_galK⟩
  else
    if LinearMap.det (spatialLinear q.1).toLinearMap = 1 then ⟨timeRev, timeRev_mem_galK⟩
    else ⟨parityTimeInv, parityTimeInv_mem_galK⟩
private lemma galQSplitK_inv_mul_mem_galR (q : galQ) : (galQSplitK q).1⁻¹ * q.1 ∈ galR := by
  classical
  rcases mem_galQ_iff.mp q.2 with ⟨hq3, hq4, hq5⟩
  rw [mem_galR_iff]; dsimp only [galQSplitK]; have hne : (-1 : ℝ) ≠ 1 := by norm_num
  rcases temporalSignVal_eq_one_or_neg_one q.1 with hε | hε <;>
    rcases linearIsometryEquiv_det_eq_one_or_neg_one (spatialLinear q.1) with hdet | hdet <;>
    simp [hε, hdet, hne, det_mul_euclid, det_neg_one_euclid, hq3, hq4, hq5]
private def prodToGalQEquiv : galK × galR ≃* galQ where
  toFun kr := ⟨kr.1.1 * kr.2.1, galQ.mul_mem (galK_le_galQ kr.1.2) (galR_le_galQ kr.2.2)⟩
  invFun q := (galQSplitK q, ⟨(galQSplitK q).1⁻¹ * q.1, galQSplitK_inv_mul_mem_galR q⟩)
  left_inv := fun ⟨k, r⟩ ↦ by
    let q : galQ := ⟨k.1 * r.1, galQ.mul_mem (galK_le_galQ k.2) (galR_le_galQ r.2)⟩
    let r' : galR := ⟨(galQSplitK q).1⁻¹ * q.1, galQSplitK_inv_mul_mem_galR q⟩
    obtain ⟨hk, hr⟩ := eq_of_mul_eq_of_inf_eq_bot galK_inf_galR
      (show (galQSplitK q).1 * r'.1 = k.1 * r.1 by simp [q, r', ← mul_assoc])
    exact Prod.ext hk hr
  right_inv q := Subtype.ext (by simp [← mul_assoc])
  map_mul' kr₁ kr₂ := Subtype.ext <| by dsimp; rw [mul_assoc kr₁.1.1,
    ← mul_assoc kr₂.1.1, galK_comm_galR kr₂.1.2 kr₁.2.2]; simp only [mul_assoc]

/-- **Theorem ((a))**: Direct-product isomorphism `galQ ≃* galK × galR`. -/
def galQMulEquiv : galQ ≃* galK × galR := prodToGalQEquiv.symm
@[simp] theorem coe_galQMulEquiv_symm_apply (x : galK × galR) :
    (galQMulEquiv.symm x : FullGalileanGroup) = x.1.1 * x.2.1 := by rfl
theorem galQMulEquiv_inl (k : galK) : galQMulEquiv ⟨k.1, galK_le_galQ k.2⟩ = (k, 1) := by
  rw [← MulEquiv.eq_symm_apply]; apply Subtype.ext; simp
theorem galQMulEquiv_inr (r : galR) : galQMulEquiv ⟨r.1, galR_le_galQ r.2⟩ = (1, r) := by
  rw [← MulEquiv.eq_symm_apply]; apply Subtype.ext; simp
/-- **Theorem ((b))**: Direct symmetries of `galR` are direct in `galQ`. -/
theorem isDirect_galQ_of_galR {r : galR} (hr : IsDirect galR r) :
    IsDirect galQ ⟨r.1, galR_le_galQ r.2⟩ :=
  (isDirect_iff_of_mulEquiv galQMulEquiv _).mpr
    (galQMulEquiv_inr r ▸ prod_isDirect_inr (N := galK) hr)
/-- **Theorem ((c))**: Indirect symmetries of `galK` are indirect in `galQ`. -/
theorem isIndirect_galQ_of_galK {k : galK} (hk : IsIndirect galK k) :
    IsIndirect galQ ⟨k.1, galK_le_galQ k.2⟩ :=
  (isIndirect_iff_of_mulEquiv galQMulEquiv _).mpr
    (galQMulEquiv_inl k ▸ prod_isIndirect_inl (H := galR) hk)
theorem isIndirect_galQ_parityInv :
    IsIndirect galQ ⟨parityInv, galK_le_galQ parityInv_mem_galK⟩ :=
  isIndirect_galQ_of_galK isIndirect_galK_parityInv
theorem isIndirect_galQ_timeRev : IsIndirect galQ ⟨timeRev, galK_le_galQ timeRev_mem_galK⟩ :=
  isIndirect_galQ_of_galK isIndirect_galK_timeRev
theorem isIndirect_galQ_parityTimeInv :
    IsIndirect galQ ⟨parityTimeInv, galK_le_galQ parityTimeInv_mem_galK⟩ :=
  isIndirect_galQ_of_galK isIndirect_galK_parityTimeInv

end SubgroupGalQ

section BoostsAndGalL

/-- Galilean boost $(t, x) \mapsto (t, x + t \cdot v)$. -/
def boostOf (v : EuclideanSpace ℝ (Fin 3)) : FullGalileanGroup := galMk 1 (by norm_num) 1 v 0 0

section BoostOfAPI
variable (v : EuclideanSpace ℝ (Fin 3))
theorem boostOf_def : boostOf = fun v ↦ galMk 1 (by norm_num) 1 v 0 0 := by rfl
@[simp] theorem coe_boostOf_apply (p : NewtonCartanSpacetime) :
    (boostOf v : NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime) p = (p.1, p.2 + p.1 • v) := by
  simp [boostOf_def]
@[simp] theorem temporalSignVal_boostOf : temporalSignVal (boostOf v) = 1 := by simp [boostOf_def]
@[simp] theorem spatialLinear_boostOf : spatialLinear (boostOf v) = 1 := by simp [boostOf_def]
@[simp] theorem boostVel_boostOf : boostVel (boostOf v) = v := by simp [boostOf_def]
@[simp] theorem transTime_boostOf : transTime (boostOf v) = 0 := by simp [boostOf_def]
@[simp] theorem transSpace_boostOf : transSpace (boostOf v) = 0 := by simp [boostOf_def]
end BoostOfAPI

@[simp] theorem boostOf_zero : boostOf 0 = 1 := by apply fullGalileanGroup_ext_components <;> simp
theorem boostOf_add (v w : EuclideanSpace ℝ (Fin 3)) :
    boostOf (v + w) = boostOf v * boostOf w := by
  apply fullGalileanGroup_ext_components <;> simp [add_comm]
theorem boostOf_neg (v : EuclideanSpace ℝ (Fin 3)) : boostOf (-v) = (boostOf v)⁻¹ := by
  apply fullGalileanGroup_ext_components <;> simp
theorem boostOf_smul_two_inv_sq (v : EuclideanSpace ℝ (Fin 3)) :
    boostOf ((2 : ℝ)⁻¹ • v) ^ 2 = boostOf v := by
  rw [_root_.pow_two, ← boostOf_add, ← two_smul ℝ ((2 : ℝ)⁻¹ • v), smul_smul]; norm_num
theorem boostOf_injective : Function.Injective boostOf := fun _ _ h ↦ by
  simpa using congrArg boostVel h

/-- Abelian subgroup $\mathcal{B}$ of Galilean boosts. -/
def galB : Subgroup FullGalileanGroup where
  carrier := {f | temporalSignVal f = 1 ∧ spatialLinear f = 1 ∧
    transTime f = 0 ∧ transSpace f = 0}
  one_mem' := by simp
  mul_mem' := by rintro f g ⟨hf1, hf2, hf3, hf4⟩ ⟨hg1, hg2, hg3, hg4⟩; simp [*]
  inv_mem' := by rintro f ⟨hf1, hf2, hf3, hf4⟩; simp [*]
theorem galB_def : galB.carrier = {f | temporalSignVal f = 1 ∧
    spatialLinear f = 1 ∧ transTime f = 0 ∧ transSpace f = 0} := by rfl
@[simp] theorem mem_galB_iff {f : FullGalileanGroup} :
    f ∈ galB ↔ temporalSignVal f = 1 ∧ spatialLinear f = 1 ∧
      transTime f = 0 ∧ transSpace f = 0 := by exact Iff.rfl
theorem boostOf_mem_galB (v : EuclideanSpace ℝ (Fin 3)) : boostOf v ∈ galB := by simp
theorem mem_galB_iff_exists {f : FullGalileanGroup} : f ∈ galB ↔ ∃ v, f = boostOf v := by
  refine ⟨fun hf ↦ ?_, fun ⟨_, h⟩ ↦ h ▸ boostOf_mem_galB _⟩
  rcases mem_galB_iff.mp hf with ⟨h1, h2, h3, h4⟩
  exact ⟨boostVel f, fullGalileanGroup_ext_components
    (by simpa using h1) (by simpa using h2) (by simp) (by simpa using h3) (by simpa using h4)⟩

/-- Group isomorphism `galB ≃* Multiplicative (EuclideanSpace ℝ (Fin 3))`. -/
def galBMulEquiv : galB ≃* Multiplicative (EuclideanSpace ℝ (Fin 3)) where
  toFun b := Multiplicative.ofAdd (boostVel b.1)
  invFun v := ⟨boostOf v.toAdd, boostOf_mem_galB v.toAdd⟩
  left_inv b := Subtype.ext <| by
    rcases mem_galB_iff.mp b.2 with ⟨h1, h2, h3, h4⟩
    apply fullGalileanGroup_ext_components <;> simp [h1, h2, h3, h4]
  right_inv _ := by simp
  map_mul' b₁ b₂ := by
    rcases mem_galB_iff.mp b₁.2 with ⟨_, hb₁2, _⟩; rcases mem_galB_iff.mp b₂.2 with ⟨hb₂1, _⟩
    exact Multiplicative.toAdd.injective (by simp [hb₁2, hb₂1, add_comm])
@[simp] theorem galBMulEquiv_apply (b : galB) :
    galBMulEquiv b = Multiplicative.ofAdd (boostVel b.1) := by rfl
@[simp] theorem galBMulEquiv_symm_apply (v : Multiplicative (EuclideanSpace ℝ (Fin 3))) :
    (galBMulEquiv.symm v : FullGalileanGroup) = boostOf v.toAdd := by rfl
/-- Commutativity instance for `galB`. -/
instance instIsMulCommutativeGalB : IsMulCommutative galB where
  is_comm.comm a b := by apply galBMulEquiv.injective; simp only [map_mul]; exact mul_comm _ _

/-- Every Galilean boost is direct in `galB`. -/
theorem isDirect_galB (b : galB) : IsDirect galB b := by
  obtain ⟨v, hv⟩ := mem_galB_iff_exists.mp b.2
  have hb : (⟨boostOf ((2 : ℝ)⁻¹ • v), boostOf_mem_galB _⟩ : galB) ^ 2 = b :=
    Subtype.ext (by simp [boostOf_smul_two_inv_sq, hv])
  exact hb ▸ isDirect_sq _

/-- Subgroup $\mathcal{L} = \mathcal{B} \vee \mathcal{Q}$ (, repaired from
set union $\mathcal{B} \cup \mathcal{Q}$). -/
def galL : Subgroup FullGalileanGroup := galB ⊔ galQ
theorem galL_def : galL = galB ⊔ galQ := by rfl
theorem galB_le_galL : galB ≤ galL := le_sup_left
theorem galQ_le_galL : galQ ≤ galL := le_sup_right

@[simp] theorem mem_galL_iff {f : FullGalileanGroup} :
    f ∈ galL ↔ transTime f = 0 ∧ transSpace f = 0 := by
  constructor
  · intro hf
    exact (sup_le (fun g hg ↦ (mem_galB_iff.mp hg).2.2)
      (fun g hg ↦ (mem_galQ_iff.mp hg).2) : galL ≤
        { carrier := {g | transTime g = 0 ∧ transSpace g = 0}, one_mem' := by simp
          mul_mem' := by rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩; simp [hx1, hx2, hy1, hy2]
          inv_mem' := by rintro x ⟨hx1, hx2⟩; simp [hx1, hx2] }) hf
  · rintro ⟨hs, hz⟩
    let b := boostOf (temporalSignVal f • boostVel f)
    let q := galMk (temporalSignVal f) (temporalSignVal_sq f) (spatialLinear f) 0 0 0
    rw [show f = b * q by apply fullGalileanGroup_ext_components <;>
      simp [b, q, hs, hz, smul_smul, ← _root_.sq, temporalSignVal_sq]]
    exact galL.mul_mem (galB_le_galL (boostOf_mem_galB _)) (galQ_le_galL (by simp [q]))

/-- Exact conjugation (repairing ):
$q b_v q^{-1} = b_{\varepsilon(q) \cdot \Omega(q) v}$. -/
theorem galQ_conj_boostOf {q : FullGalileanGroup} (hq : q ∈ galQ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    q * boostOf v * q⁻¹ = boostOf (temporalSignVal q • spatialLinear q v) := by
  rcases mem_galQ_iff.mp hq with ⟨hq3, hq4, hq5⟩
  apply fullGalileanGroup_ext_components <;> simp [hq3, hq4, hq5, ← _root_.sq, temporalSignVal_sq]
theorem galL_conj_boostOf {l : FullGalileanGroup} (hl : l ∈ galL)
    (v : EuclideanSpace ℝ (Fin 3)) :
    l * boostOf v * l⁻¹ = boostOf (temporalSignVal l • spatialLinear l v) := by
  rcases mem_galL_iff.mp hl with ⟨hl4, hl5⟩
  apply fullGalileanGroup_ext_components <;> simp [hl4, hl5, ← _root_.sq, temporalSignVal_sq]

/-- **Theorem ((a))**: `galB` is normal in `galL`. -/
instance galB_normal_in_galL : ((galB).subgroupOf galL).Normal where
  conj_mem := by
    rintro ⟨b, _⟩ hb ⟨l, hl⟩; change b ∈ galB at hb; obtain ⟨v, hv⟩ := mem_galB_iff_exists.mp hb
    change l * b * l⁻¹ ∈ galB; rw [hv, galL_conj_boostOf hl v]; exact boostOf_mem_galB _
/-- **Theorem ((a))**: `galB ⊓ galQ = ⊥`. -/
theorem galB_inf_galQ : galB ⊓ galQ = ⊥ := by
  rw [eq_bot_iff]; rintro g ⟨hgB, hgQ⟩
  rcases mem_galB_iff.mp hgB with ⟨h1, h2, h4, h5⟩; rcases mem_galQ_iff.mp hgQ with ⟨h3, _⟩
  exact fullGalileanGroup_ext_components (by simpa using h1) (by simpa using h2)
    (by simpa using h3) (by simpa using h4) (by simpa using h5)

/-- Conjugation action of `galQ` on `galB` used in `galL ≃* galB ⋊[galQActGalB] galQ`. -/
def galQActGalB : galQ →* MulAut galB :=
  subgroupConjAct galB galQ (fun q b ↦ by
    obtain ⟨v, hv⟩ := mem_galB_iff_exists.mp b.2
    rw [hv, galQ_conj_boostOf q.2 v]; exact boostOf_mem_galB _)
@[simp] theorem coe_galQActGalB_apply (q : galQ) (b : galB) :
    ((galQActGalB q b : galB) : FullGalileanGroup) = q.1 * b.1 * q.1⁻¹ := by rfl
theorem galQActGalB_boostOf (q : galQ) (v : EuclideanSpace ℝ (Fin 3)) :
    ((galQActGalB q ⟨boostOf v, boostOf_mem_galB v⟩ : galB) : FullGalileanGroup) =
      boostOf (temporalSignVal q.1 • spatialLinear q.1 v) := by
  rw [coe_galQActGalB_apply]; exact galQ_conj_boostOf q.2 v

/-- **Theorem ((a))**: `galL ≃* galB ⋊[galQActGalB] galQ`. -/
def galLMulEquiv : galL ≃* galB ⋊[galQActGalB] galQ :=
  semidirectMulEquivOfSplit galB_le_galL galQ_le_galL galB_inf_galQ galQActGalB
    coe_galQActGalB_apply
    (fun l ↦ (⟨boostOf (temporalSignVal l.1 • boostVel l.1), boostOf_mem_galB _⟩,
      ⟨galMk (temporalSignVal l.1) (temporalSignVal_sq l.1) (spatialLinear l.1) 0 0 0, by simp⟩))
    (fun l ↦ by
      rcases mem_galL_iff.mp l.2 with ⟨hl4, hl5⟩
      apply fullGalileanGroup_ext_components <;>
        simp [hl4, hl5, smul_smul, ← _root_.sq, temporalSignVal_sq])
@[simp] theorem coe_galLMulEquiv_symm_apply (x : galB ⋊[galQActGalB] galQ) :
    (galLMulEquiv.symm x : FullGalileanGroup) = x.left.1 * x.right.1 := by rfl
theorem galLMulEquiv_inl (b : galB) :
    galLMulEquiv ⟨b.1, galB_le_galL b.2⟩ = SemidirectProduct.inl b := by
  rw [← MulEquiv.eq_symm_apply]; apply Subtype.ext; simp
theorem galLMulEquiv_inr (q : galQ) :
    galLMulEquiv ⟨q.1, galQ_le_galL q.2⟩ = SemidirectProduct.inr q := by
  rw [← MulEquiv.eq_symm_apply]; apply Subtype.ext; simp

/-- **Theorem ((b))**: Direct symmetries of `galQ` are direct in `galL`. -/
theorem isDirect_galL_of_galQ {q : galQ} (hq : IsDirect galQ q) :
    IsDirect galL ⟨q.1, galQ_le_galL q.2⟩ :=
  (isDirect_iff_of_mulEquiv galLMulEquiv _).mpr
    (galLMulEquiv_inr q ▸ semidirectProduct_isDirect_inr (N := galB) (φ := galQActGalB) hq)
theorem isDirect_galL_of_galB {b : galB} (hb : IsDirect galB b) :
    IsDirect galL ⟨b.1, galB_le_galL b.2⟩ :=
  (isDirect_iff_of_mulEquiv galLMulEquiv _).mpr
    (galLMulEquiv_inl b ▸ semidirectProduct_isDirect_inl (H := galQ) (φ := galQActGalB) hb)
/-- **Theorem ((c))**: Indirect symmetries of `galQ` are indirect in `galL`. -/
theorem isIndirect_galL_of_galQ {q : galQ} (hq : IsIndirect galQ q) :
    IsIndirect galL ⟨q.1, galQ_le_galL q.2⟩ :=
  (isIndirect_iff_of_mulEquiv galLMulEquiv _).mpr
    (galLMulEquiv_inr q ▸ semidirectProduct_isIndirect_inr (N := galB) (φ := galQActGalB) hq)
theorem isIndirect_galL_parityInv :
    IsIndirect galL ⟨parityInv, galQ_le_galL (galK_le_galQ parityInv_mem_galK)⟩ :=
  isIndirect_galL_of_galQ isIndirect_galQ_parityInv
theorem isIndirect_galL_timeRev :
    IsIndirect galL ⟨timeRev, galQ_le_galL (galK_le_galQ timeRev_mem_galK)⟩ :=
  isIndirect_galL_of_galQ isIndirect_galQ_timeRev
theorem isIndirect_galL_parityTimeInv :
    IsIndirect galL ⟨parityTimeInv, galQ_le_galL (galK_le_galQ parityTimeInv_mem_galK)⟩ :=
  isIndirect_galL_of_galQ isIndirect_galQ_parityTimeInv

end BoostsAndGalL

section TranslationsAndFullGal

/-- Spacetime translation $(t, x) \mapsto (t + s, x + z)$. -/
def transOf (s : ℝ) (z : EuclideanSpace ℝ (Fin 3)) : FullGalileanGroup :=
  galMk 1 (by norm_num) 1 0 s z

section TransOfAPI
variable (s : ℝ) (z : EuclideanSpace ℝ (Fin 3))
theorem transOf_def : transOf = fun s z ↦ galMk 1 (by norm_num) 1 0 s z := by rfl
@[simp] theorem coe_transOf_apply (p : NewtonCartanSpacetime) :
    (transOf s z : NewtonCartanSpacetime ≃ᵃ[ℝ] NewtonCartanSpacetime) p = (p.1 + s, p.2 + z) := by
  simp [transOf_def]
@[simp] theorem temporalSignVal_transOf : temporalSignVal (transOf s z) = 1 := by
  simp [transOf_def]
@[simp] theorem spatialLinear_transOf : spatialLinear (transOf s z) = 1 := by simp [transOf_def]
@[simp] theorem boostVel_transOf : boostVel (transOf s z) = 0 := by simp [transOf_def]
@[simp] theorem transTime_transOf : transTime (transOf s z) = s := by simp [transOf_def]
@[simp] theorem transSpace_transOf : transSpace (transOf s z) = z := by simp [transOf_def]
end TransOfAPI

@[simp] theorem transOf_zero : transOf 0 0 = 1 := by
  apply fullGalileanGroup_ext_components <;> simp
theorem transOf_add (s₁ s₂ : ℝ) (z₁ z₂ : EuclideanSpace ℝ (Fin 3)) :
    transOf (s₁ + s₂) (z₁ + z₂) = transOf s₁ z₁ * transOf s₂ z₂ := by
  apply fullGalileanGroup_ext_components <;> simp [add_comm]
theorem transOf_neg (s : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    transOf (-s) (-z) = (transOf s z)⁻¹ := by apply fullGalileanGroup_ext_components <;> simp
theorem transOf_half_sq (s : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    transOf ((2 : ℝ)⁻¹ * s) ((2 : ℝ)⁻¹ • z) ^ 2 = transOf s z := by
  rw [_root_.pow_two, ← transOf_add, ← two_mul, ← two_smul ℝ ((2 : ℝ)⁻¹ • z), smul_smul,
    show (2 : ℝ) * ((2 : ℝ)⁻¹ * s) = s by ring]; norm_num
theorem transOf_injective (s₁ s₂ : ℝ) (z₁ z₂ : EuclideanSpace ℝ (Fin 3))
    (h : transOf s₁ z₁ = transOf s₂ z₂) : s₁ = s₂ ∧ z₁ = z₂ :=
  ⟨by simpa using congrArg transTime h, by simpa using congrArg transSpace h⟩

/-- Abelian subgroup $\mathcal{T}$ of spacetime translations. -/
def galT : Subgroup FullGalileanGroup where
  carrier := {f | temporalSignVal f = 1 ∧ spatialLinear f = 1 ∧ boostVel f = 0}
  one_mem' := by simp
  mul_mem' := by rintro f g ⟨hf1, hf2, hf3⟩ ⟨hg1, hg2, hg3⟩; simp [*]
  inv_mem' := by rintro f ⟨hf1, hf2, hf3⟩; simp [*]
theorem galT_def : galT.carrier =
    {f | temporalSignVal f = 1 ∧ spatialLinear f = 1 ∧ boostVel f = 0} := by rfl
@[simp] theorem mem_galT_iff {f : FullGalileanGroup} :
    f ∈ galT ↔ temporalSignVal f = 1 ∧ spatialLinear f = 1 ∧ boostVel f = 0 := by exact Iff.rfl
theorem transOf_mem_galT (s : ℝ) (z : EuclideanSpace ℝ (Fin 3)) : transOf s z ∈ galT := by simp
theorem mem_galT_iff_exists {f : FullGalileanGroup} : f ∈ galT ↔ ∃ s z, f = transOf s z := by
  refine ⟨fun hf ↦ ?_, fun ⟨_, _, h⟩ ↦ h ▸ transOf_mem_galT _ _⟩
  rcases mem_galT_iff.mp hf with ⟨h1, h2, h3⟩
  exact ⟨transTime f, transSpace f, fullGalileanGroup_ext_components
    (by simpa using h1) (by simpa using h2) (by simpa using h3) (by simp) (by simp)⟩

/-- Group isomorphism `galT ≃* Multiplicative (ℝ × EuclideanSpace ℝ (Fin 3))`. -/
def galTMulEquiv : galT ≃* Multiplicative (ℝ × EuclideanSpace ℝ (Fin 3)) where
  toFun τ := Multiplicative.ofAdd (transTime τ.1, transSpace τ.1)
  invFun p := ⟨transOf p.toAdd.1 p.toAdd.2, transOf_mem_galT _ _⟩
  left_inv τ := Subtype.ext <| by
    rcases mem_galT_iff.mp τ.2 with ⟨h1, h2, h3⟩
    apply fullGalileanGroup_ext_components <;> simp [h1, h2, h3]
  right_inv _ := by simp
  map_mul' τ₁ τ₂ := by
    rcases mem_galT_iff.mp τ₁.2 with ⟨h1, h2, h3⟩
    exact Multiplicative.toAdd.injective (by simp [h1, h2, h3, add_comm])
@[simp] theorem galTMulEquiv_apply (τ : galT) :
    galTMulEquiv τ = Multiplicative.ofAdd (transTime τ.1, transSpace τ.1) := by rfl
@[simp] theorem galTMulEquiv_symm_apply (p : Multiplicative (ℝ × EuclideanSpace ℝ (Fin 3))) :
    (galTMulEquiv.symm p : FullGalileanGroup) = transOf p.toAdd.1 p.toAdd.2 := by rfl
/-- Commutativity instance for `galT`. -/
instance instIsMulCommutativeGalT : IsMulCommutative galT where
  is_comm.comm a b := by apply galTMulEquiv.injective; simp only [map_mul]; exact mul_comm _ _

/-- **Theorem**: Every spacetime translation in `galT` is direct in
`galT`. -/
theorem isDirect_galT (τ : galT) : IsDirect galT τ := by
  obtain ⟨s, z, hτ⟩ := mem_galT_iff_exists.mp τ.2
  have hsq : (⟨transOf ((2 : ℝ)⁻¹ * s) ((2 : ℝ)⁻¹ • z), transOf_mem_galT _ _⟩ : galT) ^ 2 =
      τ := Subtype.ext (by simp [transOf_half_sq, hτ])
  exact hsq ▸ isDirect_sq _

/-- Conjugation by a boost:
$b_v \tau_{(s,z)} b_v^{-1} = \tau_{(s, z + sv)}$. -/
theorem boostOf_conj_transOf (v : EuclideanSpace ℝ (Fin 3)) (s : ℝ)
    (z : EuclideanSpace ℝ (Fin 3)) :
    boostOf v * transOf s z * (boostOf v)⁻¹ = transOf s (z + s • v) := by
  apply fullGalileanGroup_ext_components <;> simp [add_comm]

/-- Conjugation by $q \in \mathcal{Q}$ (repairing ):
$q \tau_{(s,z)} q^{-1} = \tau_{(\varepsilon(q) s, \Omega(q) z)}$. -/
theorem galQ_conj_transOf {q : FullGalileanGroup} (hq : q ∈ galQ) (s : ℝ)
    (z : EuclideanSpace ℝ (Fin 3)) :
    q * transOf s z * q⁻¹ = transOf (temporalSignVal q * s) (spatialLinear q z) := by
  rcases mem_galQ_iff.mp hq with ⟨hq3, hq4, hq5⟩
  apply fullGalileanGroup_ext_components <;> simp [hq3, hq4, hq5, ← _root_.sq, temporalSignVal_sq]

/-- Conjugation of a translation by any $g \in GAL(1,3)$. -/
theorem fullGalileanGroup_conj_transOf (g : FullGalileanGroup) (s : ℝ)
    (z : EuclideanSpace ℝ (Fin 3)) :
    g * transOf s z * g⁻¹ =
      transOf (temporalSignVal g * s) (spatialLinear g z + s • boostVel g) := by
  have hAA : ∀ x, spatialLinear g ((spatialLinear g)⁻¹ x) = x :=
    (spatialLinear g).apply_symm_apply
  apply fullGalileanGroup_ext_components
  · simp [← _root_.sq, temporalSignVal_sq]
  · simp
  · simp [map_neg, map_smul]
  · simp only [transTime_mul, temporalSignVal_mul, temporalSignVal_transOf, mul_one,
      transTime_inv, transTime_transOf, mul_neg]
    rw [← mul_assoc, ← _root_.sq, temporalSignVal_sq, one_mul]; ring
  · simp only [transSpace_mul, spatialLinear_mul, transSpace_inv, transTime_inv,
      transSpace_transOf, transTime_transOf, spatialLinear_transOf, mul_one, boostVel_mul,
      boostVel_transOf, temporalSignVal_transOf, one_smul, map_zero, zero_add, hAA]
    module

/-- **Theorem ((a))**: `galT` is normal in `FullGalileanGroup`. -/
instance instGalTNormal : galT.Normal where
  conj_mem := by
    intro τ hτ g; obtain ⟨s, z, rfl⟩ := mem_galT_iff_exists.mp hτ
    rw [fullGalileanGroup_conj_transOf]; exact transOf_mem_galT _ _
/-- **Theorem ((a))**: `galT ⊓ galL = ⊥`. -/
theorem galT_inf_galL : galT ⊓ galL = ⊥ := by
  rw [eq_bot_iff]; rintro g ⟨hgT, hgL⟩
  rcases mem_galT_iff.mp hgT with ⟨h1, h2, h3⟩; rcases mem_galL_iff.mp hgL with ⟨h4, h5⟩
  exact fullGalileanGroup_ext_components (by simpa using h1) (by simpa using h2)
    (by simpa using h3) (by simpa using h4) (by simpa using h5)
/-- **Theorem ((a))**: `galT ⊔ galL = ⊤`. -/
theorem galT_sup_galL : galT ⊔ galL = ⊤ := eq_top_iff.mpr fun g _ ↦ by
  let τ := transOf (transTime g) (transSpace g)
  let l := galMk (temporalSignVal g) (temporalSignVal_sq g) (spatialLinear g) (boostVel g) 0 0
  rw [show g = τ * l by apply fullGalileanGroup_ext_components <;> simp [τ, l]]
  exact Subgroup.mul_mem _ ((le_sup_left : galT ≤ _) (transOf_mem_galT _ _))
    ((le_sup_right : galL ≤ _) (by simp [l]))

/-- Conjugation action of `galL` on `galT`. -/
def galLActGalT : galL →* MulAut galT :=
  subgroupConjAct galT galL (fun l τ ↦ instGalTNormal.conj_mem τ.1 τ.2 l.1)
@[simp] theorem coe_galLActGalT_apply (l : galL) (τ : galT) :
    ((galLActGalT l τ : galT) : FullGalileanGroup) = l.1 * τ.1 * l.1⁻¹ := by rfl

/-- **Theorem ((a))**: `FullGalileanGroup ≃* galT ⋊[galLActGalT] galL`. -/
def fullGalileanGroupMulEquiv : FullGalileanGroup ≃* galT ⋊[galLActGalT] galL :=
  let e := semidirectMulEquivOfSplit (S := ⊤) (by simp) (by simp) galT_inf_galL galLActGalT
    coe_galLActGalT_apply
    (fun g ↦ (⟨transOf (transTime g.1) (transSpace g.1), transOf_mem_galT _ _⟩,
      ⟨galMk (temporalSignVal g.1) (temporalSignVal_sq g.1) (spatialLinear g.1)
        (boostVel g.1) 0 0, by simp⟩))
    (fun g ↦ by apply fullGalileanGroup_ext_components <;> simp)
  (Subgroup.topEquiv).symm.trans e
@[simp] theorem coe_fullGalileanGroupMulEquiv_symm_apply (x : galT ⋊[galLActGalT] galL) :
    fullGalileanGroupMulEquiv.symm x = x.left.1 * x.right.1 := by rfl
theorem fullGalileanGroupMulEquiv_inl (τ : galT) :
    fullGalileanGroupMulEquiv τ.1 = SemidirectProduct.inl τ := by
  rw [← MulEquiv.eq_symm_apply]; simp
theorem fullGalileanGroupMulEquiv_inr (l : galL) :
    fullGalileanGroupMulEquiv l.1 = SemidirectProduct.inr l := by
  rw [← MulEquiv.eq_symm_apply]; simp

/-- **Theorem ((b))**: Direct symmetries of `galL` are direct in
`FullGalileanGroup`. -/
theorem isDirect_fullGalileanGroup_of_galL {l : galL} (hl : IsDirect galL l) :
    IsDirect FullGalileanGroup l.1 :=
  (isDirect_iff_of_mulEquiv fullGalileanGroupMulEquiv l.1).mpr
    (fullGalileanGroupMulEquiv_inr l ▸
      semidirectProduct_isDirect_inr (N := galT) (φ := galLActGalT) hl)
theorem isDirect_fullGalileanGroup_of_galT {τ : galT} (hτ : IsDirect galT τ) :
    IsDirect FullGalileanGroup τ.1 :=
  (isDirect_iff_of_mulEquiv fullGalileanGroupMulEquiv τ.1).mpr
    (fullGalileanGroupMulEquiv_inl τ ▸
      semidirectProduct_isDirect_inl (H := galL) (φ := galLActGalT) hτ)
/-- **Theorem ((c))**: Indirect symmetries of `galL` are indirect in
`FullGalileanGroup`. -/
theorem isIndirect_fullGalileanGroup_of_galL {l : galL} (hl : IsIndirect galL l) :
    IsIndirect FullGalileanGroup l.1 :=
  (isIndirect_iff_of_mulEquiv fullGalileanGroupMulEquiv l.1).mpr
    (fullGalileanGroupMulEquiv_inr l ▸
      semidirectProduct_isIndirect_inr (N := galT) (φ := galLActGalT) hl)
theorem isIndirect_fullGalileanGroup_parityInv : IsIndirect FullGalileanGroup parityInv :=
  isIndirect_fullGalileanGroup_of_galL isIndirect_galL_parityInv
theorem isIndirect_fullGalileanGroup_timeRev : IsIndirect FullGalileanGroup timeRev :=
  isIndirect_fullGalileanGroup_of_galL isIndirect_galL_timeRev
theorem isIndirect_fullGalileanGroup_parityTimeInv :
    IsIndirect FullGalileanGroup parityTimeInv :=
  isIndirect_fullGalileanGroup_of_galL isIndirect_galL_parityTimeInv

end TranslationsAndFullGal

section InhomogeneousGalileanGroupAndClassification

private def directGalSubgroup : Subgroup FullGalileanGroup where
  carrier := {g | temporalSignVal g = 1 ∧ LinearMap.det (spatialLinear g).toLinearMap = 1}
  one_mem' := ⟨by simp, by rw [spatialLinear_one, det_one_euclid]⟩
  mul_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    exact ⟨by simp [hx1, hy1], by rw [det_comp_spatialLinear, hx2, hy2, mul_one]⟩
  inv_mem' := by rintro x ⟨hx1, hx2⟩; exact ⟨by simp [hx1], det_inv_spatialLinear x hx2⟩

/-- Homogeneous Galilean group $HGal(1,3) = \mathcal{B} \vee \mathcal{R}$. -/
def HGal13 : Subgroup FullGalileanGroup := galB ⊔ galR
theorem HGal13_def : HGal13 = galB ⊔ galR := by rfl
theorem galB_le_HGal13 : galB ≤ HGal13 := le_sup_left
theorem galR_le_HGal13 : galR ≤ HGal13 := le_sup_right
private lemma HGal13_le_galL : HGal13 ≤ galL :=
  sup_le galB_le_galL (galR_le_galQ.trans galQ_le_galL)

@[simp] theorem mem_HGal13_iff {f : FullGalileanGroup} :
    f ∈ HGal13 ↔ temporalSignVal f = 1 ∧ LinearMap.det (spatialLinear f).toLinearMap = 1 ∧
      transTime f = 0 ∧ transSpace f = 0 := by
  refine ⟨fun hf ↦ ?_, fun ⟨h1, h2, h4, h5⟩ ↦ ?_⟩
  · have hdir : HGal13 ≤ directGalSubgroup := sup_le
      (fun g hg ↦ let ⟨h1, h2, _⟩ := mem_galB_iff.mp hg; ⟨h1, by simp [h2, det_one_euclid]⟩)
      (fun g hg ↦ let ⟨h1, h2, _⟩ := mem_galR_iff.mp hg; ⟨h1, h2⟩)
    exact ⟨(hdir hf).1, (hdir hf).2, mem_galL_iff.mp (HGal13_le_galL hf)⟩
  · rw [show f = boostOf (boostVel f) * rotOf (spatialLinear f) h2 by
      apply fullGalileanGroup_ext_components <;> simp [h1, h4, h5]]
    exact HGal13.mul_mem (galB_le_HGal13 (boostOf_mem_galB _))
      (galR_le_HGal13 (rotOf_mem_galR _ h2))

/-- Normal subgroup instance for `galB` in `HGal13`. -/
instance galB_normal_in_HGal13 : ((galB).subgroupOf HGal13).Normal where
  conj_mem := fun b hb ⟨h, hh⟩ ↦
    galB_normal_in_galL.conj_mem ⟨b.1, HGal13_le_galL b.2⟩ hb ⟨h, HGal13_le_galL hh⟩
theorem galB_inf_galR : galB ⊓ galR = ⊥ :=
  eq_bot_iff.mpr fun _ ⟨hb, hr⟩ ↦ (eq_bot_iff.mp galB_inf_galQ) ⟨hb, galR_le_galQ hr⟩

/-- Conjugation action of `galR` on `galB`. -/
def galRActGalB : galR →* MulAut galB :=
  subgroupConjAct galB galR (fun r b ↦ by
    obtain ⟨v, hv⟩ := mem_galB_iff_exists.mp b.2
    rw [hv, galQ_conj_boostOf (galR_le_galQ r.2) v]; exact boostOf_mem_galB _)
@[simp] theorem coe_galRActGalB_apply (r : galR) (b : galB) :
    ((galRActGalB r b : galB) : FullGalileanGroup) = r.1 * b.1 * r.1⁻¹ := by rfl

/-- Semidirect product decomposition `HGal13 ≃* galB ⋊[galRActGalB] galR`. -/
def HGal13MulEquiv : HGal13 ≃* galB ⋊[galRActGalB] galR :=
  semidirectMulEquivOfSplit galB_le_HGal13 galR_le_HGal13 galB_inf_galR galRActGalB
    coe_galRActGalB_apply
    (fun h ↦ (⟨boostOf (boostVel h.1), boostOf_mem_galB _⟩,
      ⟨rotOf (spatialLinear h.1) (mem_HGal13_iff.mp h.2).2.1, rotOf_mem_galR _ _⟩))
    (fun h ↦ by
      rcases mem_HGal13_iff.mp h.2 with ⟨h1, _, h4, h5⟩
      apply fullGalileanGroup_ext_components <;> simp [h1, h4, h5])
@[simp] theorem coe_HGal13MulEquiv_symm_apply (x : galB ⋊[galRActGalB] galR) :
    (HGal13MulEquiv.symm x : FullGalileanGroup) = x.left.1 * x.right.1 := by rfl

/-- Every element of `HGal13` is direct in `HGal13`. -/
theorem isDirect_HGal13 (h : HGal13) : IsDirect HGal13 h := by
  refine (isDirect_iff_of_mulEquiv HGal13MulEquiv h).mpr ?_
  rw [← SemidirectProduct.inl_left_mul_inr_right (HGal13MulEquiv h)]
  exact rule_R1 (semidirectProduct_isDirect_inl (H := galR) (φ := galRActGalB) (isDirect_galB _))
    (semidirectProduct_isDirect_inr (N := galB) (φ := galRActGalB) (isDirect_galR _))

/-- Inhomogeneous Galilean group $Gal(1,3) = \mathcal{T} \vee HGal(1,3)$. -/
def Gal13 : Subgroup FullGalileanGroup := galT ⊔ HGal13
theorem Gal13_def : Gal13 = galT ⊔ HGal13 := by rfl
theorem galT_le_Gal13 : galT ≤ Gal13 := le_sup_left
theorem HGal13_le_Gal13 : HGal13 ≤ Gal13 := le_sup_right

@[simp] theorem mem_Gal13_iff {f : FullGalileanGroup} :
    f ∈ Gal13 ↔ temporalSignVal f = 1 ∧ LinearMap.det (spatialLinear f).toLinearMap = 1 := by
  refine ⟨fun hf ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · exact (sup_le
      (fun g hg ↦ let ⟨h1, h2, _⟩ := mem_galT_iff.mp hg; ⟨h1, by simp [h2, det_one_euclid]⟩)
      (fun g hg ↦ let ⟨h1, h2, _⟩ := mem_HGal13_iff.mp hg; ⟨h1, h2⟩) :
      Gal13 ≤ directGalSubgroup) hf
  · let τ := transOf (transTime f) (transSpace f)
    let h := galMk 1 (by norm_num) (spatialLinear f) (boostVel f) 0 0
    rw [show f = τ * h by apply fullGalileanGroup_ext_components <;> simp [τ, h, h1]]
    exact Gal13.mul_mem (galT_le_Gal13 (transOf_mem_galT _ _)) (HGal13_le_Gal13
      (mem_HGal13_iff.mpr ⟨by simp [h], by simp [h, h2], by simp [h], by simp [h]⟩))

/-- Normal subgroup instance for `galT` in `Gal13`. -/
instance galT_normal_in_Gal13 : ((galT).subgroupOf Gal13).Normal where
  conj_mem := fun τ hτ ⟨g, _⟩ ↦ instGalTNormal.conj_mem τ.1 hτ g
theorem galT_inf_HGal13 : galT ⊓ HGal13 = ⊥ :=
  eq_bot_iff.mpr fun _ ⟨hgT, hgH⟩ ↦ (eq_bot_iff.mp galT_inf_galL) ⟨hgT, HGal13_le_galL hgH⟩

/-- Conjugation action of `HGal13` on `galT`. -/
def hGal13ActGalT : HGal13 →* MulAut galT :=
  subgroupConjAct galT HGal13 (fun h τ ↦ instGalTNormal.conj_mem τ.1 τ.2 h.1)
@[simp] theorem coe_hGal13ActGalT_apply (h : HGal13) (τ : galT) :
    ((hGal13ActGalT h τ : galT) : FullGalileanGroup) = h.1 * τ.1 * h.1⁻¹ := by rfl

/-- Semidirect product decomposition `Gal13 ≃* galT ⋊[hGal13ActGalT] HGal13`. -/
def Gal13MulEquiv : Gal13 ≃* galT ⋊[hGal13ActGalT] HGal13 :=
  semidirectMulEquivOfSplit galT_le_Gal13 HGal13_le_Gal13 galT_inf_HGal13 hGal13ActGalT
    coe_hGal13ActGalT_apply
    (fun g ↦ (⟨transOf (transTime g.1) (transSpace g.1), transOf_mem_galT _ _⟩,
      ⟨galMk 1 (by norm_num) (spatialLinear g.1) (boostVel g.1) 0 0,
        mem_HGal13_iff.mpr ⟨by simp, by simp [(mem_Gal13_iff.mp g.2).2], by simp, by simp⟩⟩))
    (fun g ↦ by
      rcases mem_Gal13_iff.mp g.2 with ⟨h1, _⟩
      apply fullGalileanGroup_ext_components <;> simp [h1])
@[simp] theorem coe_Gal13MulEquiv_symm_apply (x : galT ⋊[hGal13ActGalT] HGal13) :
    (Gal13MulEquiv.symm x : FullGalileanGroup) = x.left.1 * x.right.1 := by rfl

/-- **Theorem**: Every isometry of $Gal(1,3)$ is direct. -/
theorem isDirect_Gal13 (g : Gal13) : IsDirect Gal13 g := by
  refine (isDirect_iff_of_mulEquiv Gal13MulEquiv g).mpr ?_
  rw [← SemidirectProduct.inl_left_mul_inr_right (Gal13MulEquiv g)]
  exact rule_R1 (semidirectProduct_isDirect_inl (H := HGal13) (φ := hGal13ActGalT)
    (isDirect_galT _)) (semidirectProduct_isDirect_inr (N := galT) (φ := hGal13ActGalT)
    (isDirect_HGal13 _))

theorem isDirect_fullGalileanGroup_of_mem_Gal13 {f : FullGalileanGroup} (hf : f ∈ Gal13) :
    IsDirect FullGalileanGroup f := isDirect_map Gal13.subtype (isDirect_Gal13 ⟨f, hf⟩)
theorem temporalSign_eq_one_of_isDirect {f : FullGalileanGroup}
    (hf : IsDirect FullGalileanGroup f) : temporalSign f = 1 :=
  hom_eq_one_of_isDirect (fun g ↦ Units.ext (by simp [temporalSignVal_sq])) hf
theorem spatialDetHom_eq_one_of_isDirect {f : FullGalileanGroup}
    (hf : IsDirect FullGalileanGroup f) : spatialDetHom f = 1 :=
  hom_eq_one_of_isDirect spatialDet_sq hf

/-- Full classification of direct and indirect isometries in `FullGalileanGroup`:
$f \in GAL(1,3)$ is direct if and only if $f \in Gal(1,3)$. -/
theorem isDirect_fullGalileanGroup_iff (f : FullGalileanGroup) :
    IsDirect FullGalileanGroup f ↔ f ∈ Gal13 := by
  constructor
  · intro hf; rw [mem_Gal13_iff]
    exact ⟨by simpa using congrArg Units.val (temporalSign_eq_one_of_isDirect hf),
      by simpa using congrArg Units.val (spatialDetHom_eq_one_of_isDirect hf)⟩
  · exact isDirect_fullGalileanGroup_of_mem_Gal13
theorem isDirect_fullGalileanGroup_iff_components (f : FullGalileanGroup) :
    IsDirect FullGalileanGroup f ↔
      temporalSignVal f = 1 ∧ LinearMap.det (spatialLinear f).toLinearMap = 1 :=
  (isDirect_fullGalileanGroup_iff f).trans mem_Gal13_iff
theorem isIndirect_fullGalileanGroup_iff (f : FullGalileanGroup) :
    IsIndirect FullGalileanGroup f ↔ f ∉ Gal13 := not_congr (isDirect_fullGalileanGroup_iff f)
theorem directSubgroup_fullGalileanGroup_eq_Gal13 :
    directSubgroup FullGalileanGroup = Gal13 := SetLike.ext isDirect_fullGalileanGroup_iff

end InhomogeneousGalileanGroupAndClassification

end Papers.arxiv_2203_04066
