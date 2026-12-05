module

public import Papers.arxiv_2203_02422.NormalFactorization
public import Papers.arxiv_2203_02422.UnitDescent

/-!
# Complements in Semidirect Products of Monoids

This module formalizes the classification of complements of the normal factor $A$ in a semidirect
product of monoids $A \varphi B$ from Section 3 of Zsolt Adam Balogh and Tamar Mesablishvili,
*Some Results on Factorization of Monoids* (`arXiv:2203.02422v1`).

Given a monoid action $\varphi : B \to \mathrm{End}(A)$, we prove the Bovdi–Mesablishvili pointed
bijection $\mathcal{Z}^1(B, A^{\mathrm{op}}) \simeq \mathcal{D}_l(A \varphi B, A)$, restrict it to
unit-valued 1-cocycles, compose with inversion on $U(A)$ and the kernel bijection
$\mathcal{D}_l^{u,B}(A \varphi B, A) \simeq \mathrm{FAC}(A / A \varphi B)$ to obtain the pointed
isomorphism $\mathcal{Z}^1(B, U(A)) \simeq \mathrm{FAC}(A / A \varphi B)$, upgrade it to an
isomorphism of action groupoids
$\mathcal{Z}^1(B, U(A)) /\!/ U(A) \cong \mathrm{FAC}(A / A \varphi B) /\!/ U(A)$ in `Grpd`, and
deduce the pointed bijections $\mathbf{H}^1(B, U(A)) \simeq \pi_0(\mathrm{FAC}(A / A \varphi B)
/\!/ U(A))$ (for both isomorphism classes and connected components). We also include a concrete
non-commutative, non-group semidirect product witness with non-group factors and nontrivial first
non-abelian cohomology.

## Main declarations

- `Papers.arxiv_2203_02422.oneCocycleOpToLeftDescent`,
  `Papers.arxiv_2203_02422.leftDescentToOneCocycleOp`,
  `Papers.arxiv_2203_02422.oneCocycleOpEquivLeftDescent`,
  `Papers.arxiv_2203_02422.oneCocycleOpPointedIsoLeftDescent`: Bovdi–Mesablishvili pointed
  bijection $\mathcal{Z}^1(B, A^{\mathrm{op}}) \simeq \mathcal{D}_l(A \varphi B, A)$.
- `Papers.arxiv_2203_02422.oneCocycleOpEquivLeftDescent_mem_unitDescentCocycleSet_iff`,
  `Papers.arxiv_2203_02422.oneCocycleUnitsOpEquivUnitDescent`,
  `Papers.arxiv_2203_02422.oneCocycleUnitsEquivUnitDescent`,
  `Papers.arxiv_2203_02422.oneCocycleUnitsPointedIsoUnitDescent`: unit restriction and inversion.
- `Papers.arxiv_2203_02422.oneCocycleUnitsComplement`,
  `Papers.arxiv_2203_02422.isFactorization_oneCocycleUnitsComplement`,
  `Papers.arxiv_2203_02422.oneCocycleUnitsEquivFacOver`,
  `Papers.arxiv_2203_02422.oneCocycleUnitsPointedIsoFacOver`: pointed bijection
  $\mathcal{Z}^1(B, U(A)) \simeq \mathrm{FAC}(A / A \varphi B)$.
- `Papers.arxiv_2203_02422.inlUnitsEquiv`,
  `Papers.arxiv_2203_02422.oneCocycleUnitsComplement_smul`,
  `Papers.arxiv_2203_02422.oneCocycleUnitsGroupoidIsoUnitDescent`,
  `Papers.arxiv_2203_02422.oneCocycleUnitsGroupoidIso`,
  `Papers.arxiv_2203_02422.facOverIsomorphismClassesPointed`,
  `Papers.arxiv_2203_02422.nonAbelianH1UnitsEquivIsomorphismClasses`,
  `Papers.arxiv_2203_02422.nonAbelianH1UnitsEquivConnectedComponents`,
  `Papers.arxiv_2203_02422.nonAbelianH1UnitsPointedIsoIsomorphismClasses`,
  `Papers.arxiv_2203_02422.nonAbelianH1UnitsPointedIsoConnectedComponents`: $U(A)$-equivariance,
  action groupoid isomorphism in `Grpd`, and induced pointed bijections on $\mathbf{H}^1$ / $\pi_0$.
- `Papers.arxiv_2203_02422.range_descentMap_eq_inlRange`,
  `Papers.arxiv_2203_02422.image_descentMap_not_mem_facOver`: image-versus-kernel analysis for
  $ab \mapsto a\chi(b)^{-1}$.
- `Papers.arxiv_2203_02422.signActOnProd`, `Papers.arxiv_2203_02422.signUnitCocycle`,
  `Papers.arxiv_2203_02422.cohomologous_signUnitCocycle_iff`,
  `Papers.arxiv_2203_02422.nontrivial_nonAbelianH1_signActOnProd`,
  `Papers.arxiv_2203_02422.nontrivial_connectedComponents_facOver_signActOnProd`: non-degenerate
  witness on $(\mathbb{Z} \times \mathbb{N}_0) \rtimes \mathbb{N}_0$.

## Source correspondence

- Section 3 (3.8–3.9):
  - Equation (3.1): `oneCocycleOpToLeftDescent`, `oneCocycleOpEquivLeftDescent`,
    `oneCocycleOpPointedIsoLeftDescent`.
  - Unit restriction diagram: `oneCocycleUnitsOpEquivUnitDescent`,
    `oneCocycleUnitsEquivUnitDescent`, `oneCocycleUnitsPointedIsoUnitDescent`.
  - Theorem 3.8: `oneCocycleUnitsComplement`, `oneCocycleUnitsComplement_eq_kerSubmonoid`,
    `isFactorization_oneCocycleUnitsComplement`, `oneCocycleUnitsEquivFacOver`,
    `oneCocycleUnitsEquivFacOver_eq_trans`, `oneCocycleUnitsPointedIsoFacOver`.
  - Theorem 3.9: `oneCocycleUnitsGroupoidIso`, `nonAbelianH1UnitsEquivIsomorphismClasses`,
    `nonAbelianH1UnitsEquivConnectedComponents`, `nonAbelianH1UnitsPointedIsoIsomorphismClasses`,
    `nonAbelianH1UnitsPointedIsoConnectedComponents`.
-/

@[expose] public section

open CategoryTheory

namespace Papers.arxiv_2203_02422

open MonoidSemidirect (inl inr inlRange inrRange inlEquivRange inrEquivRange)

/-! ### Bovdi–Mesablishvili bijection `Z¹(B, Aᵐᵒᵖ) ≃ D_l(A φ B, A)` -/

section OppositeCocycleDescent

variable {A B : Type*} [Monoid A] [Monoid B]

/-- The left descent `1`-cocycle on `MonoidSemidirect φ` induced by an opposite `1`-cocycle
`χ : OneCocycle (endOpHom φ)`, sending `⟨a, b⟩` to `inlEquivRange φ (a * (χ b).unop)`. -/
def oneCocycleOpToLeftDescent (φ : B →* Monoid.End A) (χ : OneCocycle (endOpHom φ)) :
    LeftDescentCocycle (inlRange φ) where
  toFun x := inlEquivRange φ (x.left * (χ x.right).unop)
  map_self' a := by
    have ha : a.1.right = 1 := (MonoidSemidirect.mem_inlRange_iff a.1).mp a.2
    rw [ha, OneCocycle.map_one, MulOpposite.unop_one, mul_one]
    exact (inlEquivRange φ).apply_symm_apply a
  map_mul_left' a x := by
    have ha : a.1.right = 1 := (MonoidSemidirect.mem_inlRange_iff a.1).mp a.2
    simp only [MonoidSemidirect.mul_left, MonoidSemidirect.mul_right, ha, map_one,
      Monoid.End.coe_one, id_eq, one_mul, mul_assoc, map_mul]
    exact congrArg (· * _) ((inlEquivRange φ).apply_symm_apply a)
  map_mul_right' x₁ x₂ := congrArg (inlEquivRange φ) <| by
    rw [MonoidSemidirect.coe_inlEquivRange_apply]
    simp only [MonoidSemidirect.mul_left, MonoidSemidirect.mul_right, MonoidSemidirect.inl_left,
      MonoidSemidirect.inl_right, OneCocycle.map_mul, MulOpposite.unop_mul, endOpHom_apply,
      MulOpposite.unop_op, map_mul, map_one, Monoid.End.coe_one, id_eq, mul_one, mul_assoc]

@[simp]
theorem oneCocycleOpToLeftDescent_apply (φ : B →* Monoid.End A) (χ : OneCocycle (endOpHom φ))
    (x : MonoidSemidirect φ) :
    oneCocycleOpToLeftDescent φ χ x = inlEquivRange φ (x.left * (χ x.right).unop) := rfl

/-- The opposite `1`-cocycle in `OneCocycle (endOpHom φ)` induced by a left descent `1`-cocycle
`q : LeftDescentCocycle (inlRange φ)`. -/
def leftDescentToOneCocycleOp (φ : B →* Monoid.End A) (q : LeftDescentCocycle (inlRange φ)) :
    OneCocycle (endOpHom φ) where
  toFun b := MulOpposite.op ((inlEquivRange φ).symm (q (inr b)))
  map_one' := by simp
  map_mul' b₁ b₂ := by
    apply MulOpposite.unop_injective
    simp only [MulOpposite.unop_op, MulOpposite.unop_mul, endOpHom_apply,
      MonoidSemidirect.inlEquivRange_symm_apply]
    have hq2 : (q (inr b₂) : MonoidSemidirect φ) = inl (q (inr b₂)).1.left :=
      MonoidSemidirect.ext rfl ((MonoidSemidirect.mem_inlRange_iff _).mp (q (inr b₂)).2)
    have hstep : q (inr (b₁ * b₂)) =
        inlEquivRange φ (φ b₁ (q (inr b₂)).1.left) * q (inr b₁) := by
      rw [map_mul, q.map_mul_right, hq2, MonoidSemidirect.inr_mul_inl]
      exact q.map_mul_left (inlEquivRange φ _) (inr b₁)
    rw [hstep]; simp

@[simp]
theorem leftDescentToOneCocycleOp_apply (φ : B →* Monoid.End A)
    (q : LeftDescentCocycle (inlRange φ)) (b : B) :
    leftDescentToOneCocycleOp φ q b = MulOpposite.op (q (inr b)).1.left := rfl

/-- The Bovdi–Mesablishvili bijection between opposite `1`-cocycles `OneCocycle (endOpHom φ)` and
left descent `1`-cocycles `LeftDescentCocycle (inlRange φ)`. -/
def oneCocycleOpEquivLeftDescent (φ : B →* Monoid.End A) :
    OneCocycle (endOpHom φ) ≃ LeftDescentCocycle (inlRange φ) where
  toFun := oneCocycleOpToLeftDescent φ
  invFun := leftDescentToOneCocycleOp φ
  left_inv χ := OneCocycle.ext fun b ↦ by simp
  right_inv q := LeftDescentCocycle.ext fun x ↦ by
    change inlEquivRange φ (x.left * (inlEquivRange φ).symm (q (inr x.right))) = q x
    rw [map_mul, (inlEquivRange φ).apply_symm_apply,
      ← q.map_mul_left (inlEquivRange φ x.left) (inr x.right),
      MonoidSemidirect.coe_inlEquivRange_apply, MonoidSemidirect.inl_left_mul_inr_right]

@[simp]
theorem oneCocycleOpEquivLeftDescent_apply (φ : B →* Monoid.End A) (χ : OneCocycle (endOpHom φ))
    (x : MonoidSemidirect φ) :
    oneCocycleOpEquivLeftDescent φ χ x = inlEquivRange φ (x.left * (χ x.right).unop) := rfl

@[simp]
theorem oneCocycleOpEquivLeftDescent_symm_apply (φ : B →* Monoid.End A)
    (q : LeftDescentCocycle (inlRange φ)) (b : B) :
    (oneCocycleOpEquivLeftDescent φ).symm q b = MulOpposite.op (q (inr b)).1.left := rfl

@[simp]
theorem oneCocycleOpEquivLeftDescent_trivial (φ : B →* Monoid.End A) :
    oneCocycleOpEquivLeftDescent φ (OneCocycle.trivial (endOpHom φ)) =
      leftDescentCocycle (isFactorization_inlRange_inrRange φ) :=
  LeftDescentCocycle.ext fun _ ↦ by simp

/-- Pointed isomorphism between `oneCocyclePointed (endOpHom φ)` and
`LeftDescentCocycle (inlRange φ)` pointed at the canonical descent cocycle. -/
noncomputable def oneCocycleOpPointedIsoLeftDescent (φ : B →* Monoid.End A) :
    oneCocyclePointed (endOpHom φ) ≅
      Pointed.of (leftDescentCocycle (isFactorization_inlRange_inrRange φ)) :=
  Pointed.Iso.mk (oneCocycleOpEquivLeftDescent φ) (oneCocycleOpEquivLeftDescent_trivial φ)

end OppositeCocycleDescent

/-! ### Restriction to unit-valued 1-cocycles and composition with inversion -/

section UnitCocycleDescent

variable {A B : Type*} [Monoid A] [Monoid B]

/-- An opposite `1`-cocycle `χ` maps into `unitDescentCocycleSet (inlRange φ) (inrRange φ)` iff
`χ b` is a unit in `Aᵐᵒᵖ` for every `b : B`. -/
theorem oneCocycleOpEquivLeftDescent_mem_unitDescentCocycleSet_iff (φ : B →* Monoid.End A)
    (χ : OneCocycle (endOpHom φ)) :
    oneCocycleOpEquivLeftDescent φ χ ∈ unitDescentCocycleSet (inlRange φ) (inrRange φ) ↔
      ∀ b : B, IsUnit (χ b) := by
  rw [mem_unitDescentCocycleSet_iff]
  refine ⟨fun h b ↦ by simpa using h (inrEquivRange φ b), fun h y ↦ ?_⟩
  rw [← (inrEquivRange φ).apply_symm_apply y]
  simpa using h ((inrEquivRange φ).symm y)

/-- Restriction of the Bovdi–Mesablishvili bijection to unit-valued opposite `1`-cocycles. -/
noncomputable def oneCocycleUnitsOpEquivUnitDescent (φ : B →* Monoid.End A) :
    OneCocycle (endUnitsHom (endOpHom φ)) ≃ unitDescentCocycleSet (inlRange φ) (inrRange φ) :=
  (oneCocycleUnitsEquiv (endOpHom φ)).trans
    (Equiv.subtypeEquiv (oneCocycleOpEquivLeftDescent φ) fun χ ↦
      (oneCocycleOpEquivLeftDescent_mem_unitDescentCocycleSet_iff φ χ).symm)

@[simp]
theorem coe_oneCocycleUnitsOpEquivUnitDescent_apply (φ : B →* Monoid.End A)
    (χ : OneCocycle (endUnitsHom (endOpHom φ))) (x : MonoidSemidirect φ) :
    (oneCocycleUnitsOpEquivUnitDescent φ χ).1 x =
      inlEquivRange φ (x.left * (χ x.right : Aᵐᵒᵖ).unop) := rfl

/-- Commutativity of the restriction square between unit-valued opposite `1`-cocycles and
unit-valued left descent `1`-cocycles. -/
theorem coe_oneCocycleUnitsOpEquivUnitDescent_eq (φ : B →* Monoid.End A)
    (χ : OneCocycle (endUnitsHom (endOpHom φ))) :
    (oneCocycleUnitsOpEquivUnitDescent φ χ).1 =
      oneCocycleOpEquivLeftDescent φ (oneCocycleUnitsEquiv (endOpHom φ) χ).1 := rfl

@[simp]
theorem coe_oneCocycleUnitsOpEquivUnitDescent_symm_apply (φ : B →* Monoid.End A)
    (q : unitDescentCocycleSet (inlRange φ) (inrRange φ)) (b : B) :
    ((oneCocycleUnitsOpEquivUnitDescent φ).symm q b : Aᵐᵒᵖ) =
      MulOpposite.op (q.1 (inr b)).1.left :=
  coe_oneCocycleUnitsEquiv_symm_apply (endOpHom φ) _ b

@[simp]
theorem oneCocycleUnitsOpEquivUnitDescent_trivial (φ : B →* Monoid.End A) :
    oneCocycleUnitsOpEquivUnitDescent φ (OneCocycle.trivial (endUnitsHom (endOpHom φ))) =
      ⟨leftDescentCocycle (isFactorization_inlRange_inrRange φ),
        leftDescentCocycle_mem_unitDescentCocycleSet (isFactorization_inlRange_inrRange φ)⟩ :=
  Subtype.ext <| LeftDescentCocycle.ext fun x ↦ by simp

/-- The bijection `OneCocycle (endUnitsHom φ) ≃ unitDescentCocycleSet (inlRange φ) (inrRange φ)`
sending `χ` to `⟨a, b⟩ ↦ inlEquivRange φ (a * (χ b)⁻¹)`. -/
noncomputable def oneCocycleUnitsEquivUnitDescent (φ : B →* Monoid.End A) :
    OneCocycle (endUnitsHom φ) ≃ unitDescentCocycleSet (inlRange φ) (inrRange φ) :=
  (oneCocycleUnitsOpEquiv φ).trans (oneCocycleUnitsOpEquivUnitDescent φ)

@[simp]
theorem coe_oneCocycleUnitsEquivUnitDescent_apply (φ : B →* Monoid.End A)
    (χ : OneCocycle (endUnitsHom φ)) (x : MonoidSemidirect φ) :
    (oneCocycleUnitsEquivUnitDescent φ χ).1 x =
      inlEquivRange φ (x.left * (((χ x.right)⁻¹ : Aˣ) : A)) := rfl

@[simp]
theorem coe_inv_oneCocycleUnitsEquivUnitDescent_symm_apply (φ : B →* Monoid.End A)
    (q : unitDescentCocycleSet (inlRange φ) (inrRange φ)) (b : B) :
    ((((oneCocycleUnitsEquivUnitDescent φ).symm q b)⁻¹ : Aˣ) : A) = (q.1 (inr b)).1.left := by
  change ((((oneCocycleUnitsOpEquiv φ).symm
      ((oneCocycleUnitsOpEquivUnitDescent φ).symm q) b)⁻¹ : Aˣ) : A) = _
  rw [oneCocycleUnitsOpEquiv_symm_apply, inv_inv, Units.coe_unop_opEquiv,
    coe_oneCocycleUnitsOpEquivUnitDescent_symm_apply, MulOpposite.unop_op]

@[simp]
theorem oneCocycleUnitsEquivUnitDescent_trivial (φ : B →* Monoid.End A) :
    oneCocycleUnitsEquivUnitDescent φ (OneCocycle.trivial (endUnitsHom φ)) =
      ⟨leftDescentCocycle (isFactorization_inlRange_inrRange φ),
        leftDescentCocycle_mem_unitDescentCocycleSet (isFactorization_inlRange_inrRange φ)⟩ :=
  Subtype.ext <| LeftDescentCocycle.ext fun x ↦ by simp

/-- Pointed isomorphism `oneCocyclePointed (endUnitsHom φ) ≅
unitDescentCocyclePointed (isFactorization_inlRange_inrRange φ)`. -/
noncomputable def oneCocycleUnitsPointedIsoUnitDescent (φ : B →* Monoid.End A) :
    oneCocyclePointed (endUnitsHom φ) ≅
      unitDescentCocyclePointed (isFactorization_inlRange_inrRange φ) :=
  Pointed.Iso.mk (oneCocycleUnitsEquivUnitDescent φ) (oneCocycleUnitsEquivUnitDescent_trivial φ)

end UnitCocycleDescent

/-! ### Complements of `A` in `A φ B` (`Z¹(B, U(A)) ≃ FAC(A / A φ B)`) -/

section Complements

variable {A B : Type*} [Monoid A] [Monoid B]

/-- The complement submonoid `{ ⟨(χ b : A), b⟩ | b : B }` of `inlRange φ` in `MonoidSemidirect φ`
associated to a unit-valued `1`-cocycle `χ : OneCocycle (endUnitsHom φ)`. -/
def oneCocycleUnitsComplement (φ : B →* Monoid.End A) (χ : OneCocycle (endUnitsHom φ)) :
    Submonoid (MonoidSemidirect φ) where
  carrier := { x | ∃ b : B, x = ⟨(χ b : A), b⟩ }
  one_mem' := ⟨1, by ext <;> simp⟩
  mul_mem' := by rintro _ _ ⟨b₁, rfl⟩ ⟨b₂, rfl⟩; exact ⟨b₁ * b₂, by ext <;> simp⟩

@[simp]
theorem mem_oneCocycleUnitsComplement_iff (φ : B →* Monoid.End A)
    (χ : OneCocycle (endUnitsHom φ)) {x : MonoidSemidirect φ} :
    x ∈ oneCocycleUnitsComplement φ χ ↔ ∃ b : B, x = ⟨(χ b : A), b⟩ := Iff.rfl

/-- An element `x` lies in `oneCocycleUnitsComplement φ χ` iff `x.left = (χ x.right : A)`. -/
theorem mem_oneCocycleUnitsComplement_iff_left_eq (φ : B →* Monoid.End A)
    (χ : OneCocycle (endUnitsHom φ)) {x : MonoidSemidirect φ} :
    x ∈ oneCocycleUnitsComplement φ χ ↔ x.left = (χ x.right : A) :=
  ⟨fun ⟨_, h⟩ ↦ h ▸ rfl, fun hx ↦ ⟨x.right, MonoidSemidirect.ext hx rfl⟩⟩

/-- The underlying set of `oneCocycleUnitsComplement φ χ` is `Set.range (fun b ↦ ⟨(χ b : A), b⟩)`.
-/
theorem coe_oneCocycleUnitsComplement (φ : B →* Monoid.End A) (χ : OneCocycle (endUnitsHom φ)) :
    (oneCocycleUnitsComplement φ χ : Set (MonoidSemidirect φ)) =
      Set.range (fun b : B ↦ (⟨(χ b : A), b⟩ : MonoidSemidirect φ)) := by
  ext x
  simp only [SetLike.mem_coe, mem_oneCocycleUnitsComplement_iff, Set.mem_range]
  exact exists_congr fun _ ↦ eq_comm

/-- `oneCocycleUnitsComplement φ χ` is the kernel submonoid of the left descent `1`-cocycle
`⟨a, b⟩ ↦ inlEquivRange φ (a * (χ b)⁻¹)`. -/
theorem oneCocycleUnitsComplement_eq_kerSubmonoid (φ : B →* Monoid.End A)
    (χ : OneCocycle (endUnitsHom φ)) :
    oneCocycleUnitsComplement φ χ = (oneCocycleUnitsEquivUnitDescent φ χ).1.kerSubmonoid := by
  ext x
  rw [mem_oneCocycleUnitsComplement_iff_left_eq, LeftDescentCocycle.mem_kerSubmonoid_iff,
    coe_oneCocycleUnitsEquivUnitDescent_apply, ← map_one (inlEquivRange φ),
    EmbeddingLike.apply_eq_iff_eq]
  exact ⟨fun h ↦ by rw [h, Units.mul_inv], fun h ↦ by
    simpa [mul_assoc] using congrArg (· * (χ x.right : A)) h⟩

/-- `oneCocycleUnitsComplement φ χ` is the image of the right section `b ↦ ⟨(χ b : A), b⟩` of
`MonoidSemidirect.projRight φ`. -/
theorem oneCocycleUnitsComplement_eq_mrange_rightSection (φ : B →* Monoid.End A)
    (χ : OneCocycle (endUnitsHom φ)) :
    oneCocycleUnitsComplement φ χ =
      MonoidHom.mrange (oneCocycleEquivRightSection φ (oneCocycleUnitsEquiv φ χ).1).1 := by
  ext x
  simp only [mem_oneCocycleUnitsComplement_iff, MonoidHom.mem_mrange,
    oneCocycleEquivRightSection_apply, oneCocycleUnitsEquiv_apply_val]
  exact exists_congr fun _ ↦ eq_comm

@[simp]
theorem oneCocycleUnitsComplement_trivial (φ : B →* Monoid.End A) :
    oneCocycleUnitsComplement φ (OneCocycle.trivial (endUnitsHom φ)) = inrRange φ := by
  ext x
  rw [mem_oneCocycleUnitsComplement_iff_left_eq, MonoidSemidirect.mem_inrRange_iff]
  simp

/-- For every `χ : OneCocycle (endUnitsHom φ)`, `(inlRange φ, oneCocycleUnitsComplement φ χ)` is a
monoid factorization of `MonoidSemidirect φ`. -/
theorem isFactorization_oneCocycleUnitsComplement (φ : B →* Monoid.End A)
    (χ : OneCocycle (endUnitsHom φ)) :
    IsFactorization (inlRange φ) (oneCocycleUnitsComplement φ χ) := by
  rw [oneCocycleUnitsComplement_eq_kerSubmonoid]
  exact isFactorization_kerSubmonoid_of_mem_unitDescentCocycleSet
    (isFactorization_inlRange_inrRange φ) (oneCocycleUnitsEquivUnitDescent φ χ).2

/-- Bijection `OneCocycle (endUnitsHom φ) ≃ facOver (inlRange φ)` sending `χ` to
`oneCocycleUnitsComplement φ χ`. -/
noncomputable def oneCocycleUnitsEquivFacOver (φ : B →* Monoid.End A) :
    OneCocycle (endUnitsHom φ) ≃ facOver (inlRange φ) where
  toFun χ := ⟨oneCocycleUnitsComplement φ χ, isFactorization_oneCocycleUnitsComplement φ χ⟩
  invFun C := (oneCocycleUnitsEquivUnitDescent φ).symm
    ((unitDescentCocycleEquivFacOver (isFactorization_inlRange_inrRange φ)).symm C)
  left_inv χ := by
    have h : (⟨oneCocycleUnitsComplement φ χ,
          mem_facOver_iff.mpr (isFactorization_oneCocycleUnitsComplement φ χ)⟩ :
          facOver (inlRange φ)) =
        unitDescentCocycleEquivFacOver (isFactorization_inlRange_inrRange φ)
          (oneCocycleUnitsEquivUnitDescent φ χ) :=
      Subtype.ext (oneCocycleUnitsComplement_eq_kerSubmonoid φ χ)
    exact (congrArg (fun C ↦ (oneCocycleUnitsEquivUnitDescent φ).symm
        ((unitDescentCocycleEquivFacOver (isFactorization_inlRange_inrRange φ)).symm C)) h).trans
      (by simp)
  right_inv C := by
    apply Subtype.ext
    change oneCocycleUnitsComplement φ ((oneCocycleUnitsEquivUnitDescent φ).symm
      ((unitDescentCocycleEquivFacOver (isFactorization_inlRange_inrRange φ)).symm C)) = C.1
    rw [oneCocycleUnitsComplement_eq_kerSubmonoid, Equiv.apply_symm_apply]
    exact congrArg Subtype.val
      ((unitDescentCocycleEquivFacOver (isFactorization_inlRange_inrRange φ)).apply_symm_apply C)

@[simp]
theorem coe_oneCocycleUnitsEquivFacOver_apply (φ : B →* Monoid.End A)
    (χ : OneCocycle (endUnitsHom φ)) :
    (oneCocycleUnitsEquivFacOver φ χ : Submonoid (MonoidSemidirect φ)) =
      oneCocycleUnitsComplement φ χ := rfl

/-- The bijection `oneCocycleUnitsEquivFacOver φ` equals the composite of
`oneCocycleUnitsEquivUnitDescent φ` and `unitDescentCocycleEquivFacOver`. -/
theorem oneCocycleUnitsEquivFacOver_eq_trans (φ : B →* Monoid.End A) :
    oneCocycleUnitsEquivFacOver φ =
      (oneCocycleUnitsEquivUnitDescent φ).trans
        (unitDescentCocycleEquivFacOver (isFactorization_inlRange_inrRange φ)) :=
  Equiv.ext fun χ ↦ Subtype.ext (oneCocycleUnitsComplement_eq_kerSubmonoid φ χ)

@[simp]
theorem oneCocycleUnitsEquivFacOver_trivial (φ : B →* Monoid.End A) :
    oneCocycleUnitsEquivFacOver φ (OneCocycle.trivial (endUnitsHom φ)) =
      ⟨inrRange φ, isFactorization_inlRange_inrRange φ⟩ :=
  Subtype.ext (oneCocycleUnitsComplement_trivial φ)

/-- Pointed isomorphism `oneCocyclePointed (endUnitsHom φ) ≅
facOverPointed (isFactorization_inlRange_inrRange φ)`. -/
noncomputable def oneCocycleUnitsPointedIsoFacOver (φ : B →* Monoid.End A) :
    oneCocyclePointed (endUnitsHom φ) ≅ facOverPointed (isFactorization_inlRange_inrRange φ) :=
  Pointed.Iso.mk (oneCocycleUnitsEquivFacOver φ) (oneCocycleUnitsEquivFacOver_trivial φ)

/-- Factorization of `oneCocycleUnitsPointedIsoFacOver φ` through `unitDescentCocyclePointed`. -/
theorem oneCocycleUnitsPointedIsoFacOver_eq_trans (φ : B →* Monoid.End A) :
    oneCocycleUnitsPointedIsoFacOver φ =
      oneCocycleUnitsPointedIsoUnitDescent φ ≪≫
        unitDescentCocyclePointedIsoFacOver (isFactorization_inlRange_inrRange φ) :=
  Iso.ext <| by ext χ; exact Subtype.ext (oneCocycleUnitsComplement_eq_kerSubmonoid φ χ)

end Complements

/-! ### Action groupoid isomorphism and pointed `H¹` / `π₀` bijections -/

section Equivariance

variable {A B : Type*} [Monoid A] [Monoid B]

/-- The canonical group isomorphism `Aˣ ≃* (inlRange φ)ˣ` induced by `inlEquivRange φ`. -/
def inlUnitsEquiv (φ : B →* Monoid.End A) : Aˣ ≃* (inlRange φ)ˣ :=
  Units.mapEquiv (inlEquivRange φ)

@[simp]
theorem coe_inlUnitsEquiv_apply (φ : B →* Monoid.End A) (u : Aˣ) :
    ((inlUnitsEquiv φ u : inlRange φ) : MonoidSemidirect φ) = inl (u : A) := rfl

@[simp]
theorem coe_inlUnitsEquiv_inv_apply (φ : B →* Monoid.End A) (u : Aˣ) :
    ((((inlUnitsEquiv φ u)⁻¹ : (inlRange φ)ˣ) : inlRange φ) : MonoidSemidirect φ) =
      inl ((u⁻¹ : Aˣ) : A) := rfl

@[simp]
theorem coe_inlUnitsEquiv_symm_apply (φ : B →* Monoid.End A) (v : (inlRange φ)ˣ) :
    ((inlUnitsEquiv φ).symm v : A) = ((v : inlRange φ) : MonoidSemidirect φ).left := rfl

/-- `oneCocycleUnitsEquivUnitDescent φ` is equivariant along `inlUnitsEquiv φ`. -/
theorem oneCocycleUnitsEquivUnitDescent_smul (φ : B →* Monoid.End A) (u : Aˣ)
    (χ : OneCocycle (endUnitsHom φ)) :
    (oneCocycleUnitsEquivUnitDescent φ (u • χ)).1 =
      inlUnitsEquiv φ u • (oneCocycleUnitsEquivUnitDescent φ χ).1 := by
  refine LeftDescentCocycle.ext fun x ↦ Subtype.ext ?_
  ext
  · simp only [coe_oneCocycleUnitsEquivUnitDescent_apply, leftDescentCocycle_smul_apply,
      oneCocycleUnits_smul_apply, Submonoid.coe_mul, MonoidSemidirect.coe_inlEquivRange_apply,
      coe_inlUnitsEquiv_apply, coe_inlUnitsEquiv_inv_apply, MonoidSemidirect.mul_left,
      MonoidSemidirect.mul_right, MonoidSemidirect.inl_left, MonoidSemidirect.inl_right,
      map_one, Monoid.End.coe_one, id_eq, mul_one, mul_inv_rev, inv_inv, Units.val_mul,
      coe_endUnitsHom_apply, mul_assoc]
  · simp

/-- `oneCocycleUnitsComplement φ (u • χ)` is the `inl u`-conjugate of
`oneCocycleUnitsComplement φ χ`. -/
theorem oneCocycleUnitsComplement_smul (φ : B →* Monoid.End A) (u : Aˣ)
    (χ : OneCocycle (endUnitsHom φ)) :
    oneCocycleUnitsComplement φ (u • χ) =
      conjugateSubmonoid (inlUnitsEquiv φ u) (oneCocycleUnitsComplement φ χ) := by
  rw [oneCocycleUnitsComplement_eq_kerSubmonoid, oneCocycleUnitsEquivUnitDescent_smul,
    kerSubmonoid_smul, oneCocycleUnitsComplement_eq_kerSubmonoid]

/-- `oneCocycleUnitsEquivFacOver φ` is equivariant along `inlUnitsEquiv φ`. -/
theorem oneCocycleUnitsEquivFacOver_smul (φ : B →* Monoid.End A) (u : Aˣ)
    (χ : OneCocycle (endUnitsHom φ)) :
    oneCocycleUnitsEquivFacOver φ (u • χ) =
      inlUnitsEquiv φ u • oneCocycleUnitsEquivFacOver φ χ :=
  Subtype.ext (oneCocycleUnitsComplement_smul φ u χ)

/-- Equivariant forward map `OneCocycle (endUnitsHom φ) →ₑ[(inlUnitsEquiv φ).toMonoidHom]
unitDescentSubMulAction (isFactorization_inlRange_inrRange φ)`. -/
noncomputable def oneCocycleUnitsToUnitDescentHom (φ : B →* Monoid.End A) :
    OneCocycle (endUnitsHom φ) →ₑ[(inlUnitsEquiv φ).toMonoidHom]
      unitDescentSubMulAction (isFactorization_inlRange_inrRange φ) where
  toFun χ := ⟨(oneCocycleUnitsEquivUnitDescent φ χ).1,
    (mem_unitDescentSubMulAction_iff _).mpr (oneCocycleUnitsEquivUnitDescent φ χ).2⟩
  map_smul' u χ := Subtype.ext (oneCocycleUnitsEquivUnitDescent_smul φ u χ)

/-- Equivariant inverse map `unitDescentSubMulAction (isFactorization_inlRange_inrRange φ)
→ₑ[(inlUnitsEquiv φ).symm.toMonoidHom] OneCocycle (endUnitsHom φ)`. -/
noncomputable def unitDescentToOneCocycleUnitsHom (φ : B →* Monoid.End A) :
    unitDescentSubMulAction (isFactorization_inlRange_inrRange φ)
      →ₑ[(inlUnitsEquiv φ).symm.toMonoidHom] OneCocycle (endUnitsHom φ) where
  toFun q := (oneCocycleUnitsEquivUnitDescent φ).symm
    ⟨q.1, (mem_unitDescentSubMulAction_iff _).mp q.2⟩
  map_smul' v q := by
    apply (oneCocycleUnitsEquivUnitDescent φ).injective
    apply Subtype.ext
    have h1 := congrArg Subtype.val ((oneCocycleUnitsEquivUnitDescent φ).apply_symm_apply
      ⟨(v • q).1, (mem_unitDescentSubMulAction_iff _).mp (v • q).2⟩)
    have h2 := congrArg Subtype.val ((oneCocycleUnitsEquivUnitDescent φ).apply_symm_apply
      ⟨q.1, (mem_unitDescentSubMulAction_iff _).mp q.2⟩)
    calc ((oneCocycleUnitsEquivUnitDescent φ) ((oneCocycleUnitsEquivUnitDescent φ).symm
            ⟨(v • q).1, (mem_unitDescentSubMulAction_iff _).mp (v • q).2⟩)).1
        = v • q.1 := h1
      _ = (inlUnitsEquiv φ ((inlUnitsEquiv φ).symm v)) •
            ((oneCocycleUnitsEquivUnitDescent φ) ((oneCocycleUnitsEquivUnitDescent φ).symm
              ⟨q.1, (mem_unitDescentSubMulAction_iff _).mp q.2⟩)).1 := by
          rw [MulEquiv.apply_symm_apply, h2]
      _ = (oneCocycleUnitsEquivUnitDescent φ ((inlUnitsEquiv φ).symm v •
            (oneCocycleUnitsEquivUnitDescent φ).symm
              ⟨q.1, (mem_unitDescentSubMulAction_iff _).mp q.2⟩)).1 :=
          (oneCocycleUnitsEquivUnitDescent_smul φ _ _).symm

/-- Equivariant forward map `OneCocycle (endUnitsHom φ) →ₑ[(inlUnitsEquiv φ).toMonoidHom]
facOver (inlRange φ)`. -/
noncomputable def oneCocycleUnitsToFacOverHom (φ : B →* Monoid.End A) :
    OneCocycle (endUnitsHom φ) →ₑ[(inlUnitsEquiv φ).toMonoidHom] facOver (inlRange φ) where
  toFun := oneCocycleUnitsEquivFacOver φ
  map_smul' := oneCocycleUnitsEquivFacOver_smul φ

@[simp]
theorem oneCocycleUnitsToFacOverHom_apply (φ : B →* Monoid.End A)
    (χ : OneCocycle (endUnitsHom φ)) :
    oneCocycleUnitsToFacOverHom φ χ = oneCocycleUnitsEquivFacOver φ χ := rfl

/-- Equivariant inverse map `facOver (inlRange φ) →ₑ[(inlUnitsEquiv φ).symm.toMonoidHom]
OneCocycle (endUnitsHom φ)`. -/
noncomputable def facOverToOneCocycleUnitsHom (φ : B →* Monoid.End A) :
    facOver (inlRange φ) →ₑ[(inlUnitsEquiv φ).symm.toMonoidHom] OneCocycle (endUnitsHom φ) where
  toFun := (oneCocycleUnitsEquivFacOver φ).symm
  map_smul' v C := (oneCocycleUnitsEquivFacOver φ).injective <| by
    change oneCocycleUnitsEquivFacOver φ ((oneCocycleUnitsEquivFacOver φ).symm (v • C)) =
      oneCocycleUnitsEquivFacOver φ ((inlUnitsEquiv φ).symm v •
        (oneCocycleUnitsEquivFacOver φ).symm C)
    rw [oneCocycleUnitsEquivFacOver_smul, MulEquiv.apply_symm_apply, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]

@[simp]
theorem facOverToOneCocycleUnitsHom_apply (φ : B →* Monoid.End A) (C : facOver (inlRange φ)) :
    facOverToOneCocycleUnitsHom φ C = (oneCocycleUnitsEquivFacOver φ).symm C := rfl

/-- Two unit-valued `1`-cocycles are cohomologous iff their complements are `inlRange φ`-conjugate.
-/
theorem cohomologous_iff_isAConjugate_oneCocycleUnitsComplement (φ : B →* Monoid.End A)
    (χ₁ χ₂ : OneCocycle (endUnitsHom φ)) :
    Cohomologous χ₁ χ₂ ↔
      IsAConjugate (inlRange φ) (oneCocycleUnitsComplement φ χ₁ : Set (MonoidSemidirect φ))
        (oneCocycleUnitsComplement φ χ₂ : Set (MonoidSemidirect φ)) := by
  rw [cohomologous_endUnitsHom_iff_exists_smul, isAConjugate_coe_iff_exists_conjugateSubmonoid]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨inlUnitsEquiv φ u, hu ▸ oneCocycleUnitsComplement_smul φ u χ₂⟩,
    fun ⟨v, hv⟩ ↦ ⟨(inlUnitsEquiv φ).symm v, (oneCocycleUnitsEquivFacOver φ).injective ?_⟩⟩
  apply Subtype.ext
  rw [coe_oneCocycleUnitsEquivFacOver_apply, coe_oneCocycleUnitsEquivFacOver_apply,
    oneCocycleUnitsComplement_smul, MulEquiv.apply_symm_apply]
  exact hv.symm

/-- Given a factorization `(A, B)` of `M`, the isomorphism classes of `ActionCategory Aˣ (facOver
A)` pointed at the class of `B`. -/
noncomputable def facOverIsomorphismClassesPointed {M : Type*} [Monoid M] {A B : Submonoid M}
    (hAB : IsFactorization A B) : Pointed :=
  Pointed.of (Quotient.mk (isIsomorphicSetoid (ActionCategory Aˣ (facOver A)))
    (ActionCategory.objEquiv Aˣ (facOver A) ⟨B, hAB⟩))

@[simp]
theorem facOverIsomorphismClassesPointed_point {M : Type*} [Monoid M] {A B : Submonoid M}
    (hAB : IsFactorization A B) :
    (facOverIsomorphismClassesPointed hAB).point =
      Quotient.mk (isIsomorphicSetoid (ActionCategory Aˣ (facOver A)))
        (ActionCategory.objEquiv Aˣ (facOver A) ⟨B, hAB⟩) := rfl

/-- Induced bijection between `NonAbelianH1 (endUnitsHom φ)` and the isomorphism classes of
`ActionCategory (inlRange φ)ˣ (facOver (inlRange φ))`. -/
noncomputable def nonAbelianH1UnitsEquivIsomorphismClasses (φ : B →* Monoid.End A) :
    NonAbelianH1 (endUnitsHom φ) ≃
      Quotient (isIsomorphicSetoid (ActionCategory (inlRange φ)ˣ (facOver (inlRange φ)))) :=
  Quotient.congr
    ((oneCocycleUnitsEquivFacOver φ).trans
      (ActionCategory.objEquiv (inlRange φ)ˣ (facOver (inlRange φ))))
    fun χ₁ χ₂ ↦ by
      change Cohomologous χ₁ χ₂ ↔
        IsIsomorphic (ActionCategory.objEquiv _ _ (oneCocycleUnitsEquivFacOver φ χ₁))
          (ActionCategory.objEquiv _ _ (oneCocycleUnitsEquivFacOver φ χ₂))
      rw [ActionCategory.isIsomorphic_iff_orbitRel,
        cohomologous_iff_isAConjugate_oneCocycleUnitsComplement,
        isAConjugate_coe_iff_exists_conjugateSubmonoid]
      change (∃ v : (inlRange φ)ˣ,
          oneCocycleUnitsComplement φ χ₁ = conjugateSubmonoid v (oneCocycleUnitsComplement φ χ₂)) ↔
        oneCocycleUnitsEquivFacOver φ χ₁ ∈
          MulAction.orbit (inlRange φ)ˣ (oneCocycleUnitsEquivFacOver φ χ₂)
      simp only [MulAction.mem_orbit_iff, Subtype.ext_iff, coe_smul_facOver,
        coe_oneCocycleUnitsEquivFacOver_apply, eq_comm]

@[simp]
theorem nonAbelianH1UnitsEquivIsomorphismClasses_mk (φ : B →* Monoid.End A)
    (χ : OneCocycle (endUnitsHom φ)) :
    nonAbelianH1UnitsEquivIsomorphismClasses φ (Quotient.mk (oneCocycleSetoid _) χ) =
      Quotient.mk (isIsomorphicSetoid _)
        (ActionCategory.objEquiv (inlRange φ)ˣ (facOver (inlRange φ))
          (oneCocycleUnitsEquivFacOver φ χ)) := rfl

/-- Induced bijection between `NonAbelianH1 (endUnitsHom φ)` and
`ConnectedComponents (ActionCategory (inlRange φ)ˣ (facOver (inlRange φ)))`. -/
noncomputable def nonAbelianH1UnitsEquivConnectedComponents (φ : B →* Monoid.End A) :
    NonAbelianH1 (endUnitsHom φ) ≃
      ConnectedComponents (ActionCategory (inlRange φ)ˣ (facOver (inlRange φ))) :=
  (nonAbelianH1UnitsEquivIsomorphismClasses φ).trans
    (Quotient.congr (Equiv.refl _) fun X Y ↦ by
      change IsIsomorphic X Y ↔ Zigzag X Y
      refine ⟨fun ⟨e⟩ ↦ Zigzag.of_hom e.hom, fun h ↦ ?_⟩
      induction h with
      | refl => exact ⟨Iso.refl _⟩
      | tail _ hzag ih =>
        rcases ih with ⟨e₁⟩
        rcases hzag with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
        · exact ⟨e₁.trans ((Groupoid.isoEquivHom _ _).symm f)⟩
        · exact ⟨e₁.trans ((Groupoid.isoEquivHom _ _).symm (Groupoid.inv f))⟩)

@[simp]
theorem nonAbelianH1UnitsEquivConnectedComponents_mk (φ : B →* Monoid.End A)
    (χ : OneCocycle (endUnitsHom φ)) :
    nonAbelianH1UnitsEquivConnectedComponents φ (Quotient.mk (oneCocycleSetoid _) χ) =
      ConnectedComponents.mk
        (ActionCategory.objEquiv (inlRange φ)ˣ (facOver (inlRange φ))
          (oneCocycleUnitsEquivFacOver φ χ)) := rfl

/-- Pointed isomorphism between `nonAbelianH1Pointed (endUnitsHom φ)` and
`facOverIsomorphismClassesPointed (isFactorization_inlRange_inrRange φ)`. -/
noncomputable def nonAbelianH1UnitsPointedIsoIsomorphismClasses (φ : B →* Monoid.End A) :
    nonAbelianH1Pointed (endUnitsHom φ) ≅
      facOverIsomorphismClassesPointed (isFactorization_inlRange_inrRange φ) :=
  Pointed.Iso.mk (nonAbelianH1UnitsEquivIsomorphismClasses φ) (by
    change Quotient.mk (isIsomorphicSetoid _)
      (ActionCategory.objEquiv _ _
        (oneCocycleUnitsEquivFacOver φ (OneCocycle.trivial (endUnitsHom φ)))) = _
    rw [oneCocycleUnitsEquivFacOver_trivial]; rfl)

/-- Pointed isomorphism between `nonAbelianH1Pointed (endUnitsHom φ)` and
`facOverConnectedComponentsPointed (isFactorization_inlRange_inrRange φ)`. -/
noncomputable def nonAbelianH1UnitsPointedIsoConnectedComponents (φ : B →* Monoid.End A) :
    nonAbelianH1Pointed (endUnitsHom φ) ≅
      facOverConnectedComponentsPointed (isFactorization_inlRange_inrRange φ) :=
  Pointed.Iso.mk (nonAbelianH1UnitsEquivConnectedComponents φ) (by
    change ConnectedComponents.mk
      (ActionCategory.objEquiv _ _
        (oneCocycleUnitsEquivFacOver φ (OneCocycle.trivial (endUnitsHom φ)))) = _
    rw [oneCocycleUnitsEquivFacOver_trivial]; rfl)

end Equivariance

section GroupoidIsomorphism

universe u

private lemma actionCategory_map_comp_inv {G H X Y : Type u} [Group G] [Group H] [MulAction G X]
    [MulAction H Y] (g : G ≃* H) (f : X →ₑ[g.toMonoidHom] Y) (f' : Y →ₑ[g.symm.toMonoidHom] X)
    (hl : ∀ x, f' (f x) = x) :
    ActionCategory.map g.toMonoidHom f ⋙ ActionCategory.map g.symm.toMonoidHom f' = 𝟭 _ := by
  have : MonoidHom.CompTriple g.toMonoidHom g.symm.toMonoidHom (MonoidHom.id G) :=
    ⟨MonoidHom.ext fun u ↦ g.symm_apply_apply u⟩
  rw [ActionCategory.map_comp (φ := g.toMonoidHom) (χ := MonoidHom.id G),
    show f'.comp f = MulActionHom.id G from MulActionHom.ext hl, ActionCategory.map_id]

variable {A B : Type u} [Monoid A] [Monoid B]

/-- Action groupoid isomorphism in `Grpd` between `ActionCategory Aˣ (OneCocycle (endUnitsHom φ))`
and `ActionCategory (inlRange φ)ˣ (unitDescentSubMulAction (isFactorization_inlRange_inrRange
φ))`. -/
noncomputable def oneCocycleUnitsGroupoidIsoUnitDescent (φ : B →* Monoid.End A) :
    Grpd.of (ActionCategory Aˣ (OneCocycle (endUnitsHom φ))) ≅
      Grpd.of (ActionCategory (inlRange φ)ˣ
        (unitDescentSubMulAction (isFactorization_inlRange_inrRange φ))) where
  hom := ActionCategory.map (inlUnitsEquiv φ).toMonoidHom (oneCocycleUnitsToUnitDescentHom φ)
  inv := ActionCategory.map (inlUnitsEquiv φ).symm.toMonoidHom (unitDescentToOneCocycleUnitsHom φ)
  hom_inv_id := by
    exact actionCategory_map_comp_inv (inlUnitsEquiv φ) (oneCocycleUnitsToUnitDescentHom φ)
      (unitDescentToOneCocycleUnitsHom φ) fun χ ↦
      (oneCocycleUnitsEquivUnitDescent φ).symm_apply_apply χ
  inv_hom_id := by
    exact actionCategory_map_comp_inv (inlUnitsEquiv φ).symm (unitDescentToOneCocycleUnitsHom φ)
      (oneCocycleUnitsToUnitDescentHom φ) fun q ↦ Subtype.ext <|
      congrArg Subtype.val ((oneCocycleUnitsEquivUnitDescent φ).apply_symm_apply
        ⟨q.1, (mem_unitDescentSubMulAction_iff _).mp q.2⟩)

/-- Action groupoid isomorphism in `Grpd` between `ActionCategory Aˣ (OneCocycle (endUnitsHom φ))`
and `ActionCategory (inlRange φ)ˣ (facOver (inlRange φ))`. -/
noncomputable def oneCocycleUnitsGroupoidIso (φ : B →* Monoid.End A) :
    Grpd.of (ActionCategory Aˣ (OneCocycle (endUnitsHom φ))) ≅
      Grpd.of (ActionCategory (inlRange φ)ˣ (facOver (inlRange φ))) where
  hom := ActionCategory.map (inlUnitsEquiv φ).toMonoidHom (oneCocycleUnitsToFacOverHom φ)
  inv := ActionCategory.map (inlUnitsEquiv φ).symm.toMonoidHom (facOverToOneCocycleUnitsHom φ)
  hom_inv_id := by
    exact actionCategory_map_comp_inv (inlUnitsEquiv φ) (oneCocycleUnitsToFacOverHom φ)
      (facOverToOneCocycleUnitsHom φ) fun χ ↦
      (oneCocycleUnitsEquivFacOver φ).symm_apply_apply χ
  inv_hom_id := by
    exact actionCategory_map_comp_inv (inlUnitsEquiv φ).symm (facOverToOneCocycleUnitsHom φ)
      (oneCocycleUnitsToFacOverHom φ) fun C ↦
      (oneCocycleUnitsEquivFacOver φ).apply_symm_apply C

@[simp]
theorem oneCocycleUnitsGroupoidIso_hom_obj (φ : B →* Monoid.End A)
    (χ : OneCocycle (endUnitsHom φ)) :
    (oneCocycleUnitsGroupoidIso φ).hom.obj
        (ActionCategory.objEquiv Aˣ (OneCocycle (endUnitsHom φ)) χ) =
      ActionCategory.objEquiv (inlRange φ)ˣ (facOver (inlRange φ))
        (oneCocycleUnitsEquivFacOver φ χ) :=
  ActionCategory.map_obj _ _ _

@[simp]
theorem oneCocycleUnitsGroupoidIso_inv_obj (φ : B →* Monoid.End A) (C : facOver (inlRange φ)) :
    (oneCocycleUnitsGroupoidIso φ).inv.obj
        (ActionCategory.objEquiv (inlRange φ)ˣ (facOver (inlRange φ)) C) =
      ActionCategory.objEquiv Aˣ (OneCocycle (endUnitsHom φ))
        ((oneCocycleUnitsEquivFacOver φ).symm C) :=
  ActionCategory.map_obj _ _ _

@[simp]
theorem oneCocycleUnitsGroupoidIso_hom_map_hom (φ : B →* Monoid.End A)
    {x y : ActionCategory Aˣ (OneCocycle (endUnitsHom φ))} (f : x ⟶ y) :
    ((oneCocycleUnitsGroupoidIso φ).hom.map f).hom = inlUnitsEquiv φ f.hom :=
  ActionCategory.map_map_hom _ _ f

@[simp]
theorem oneCocycleUnitsGroupoidIso_inv_map_hom (φ : B →* Monoid.End A)
    {x y : ActionCategory (inlRange φ)ˣ (facOver (inlRange φ))} (f : x ⟶ y) :
    ((oneCocycleUnitsGroupoidIso φ).inv.map f).hom = (inlUnitsEquiv φ).symm f.hom :=
  ActionCategory.map_map_hom _ _ f

/-- Factorization of `oneCocycleUnitsGroupoidIso φ` through
`unitDescentGroupoidIso (isFactorization_inlRange_inrRange φ)`. -/
theorem oneCocycleUnitsGroupoidIso_eq_trans (φ : B →* Monoid.End A) :
    oneCocycleUnitsGroupoidIso φ =
      oneCocycleUnitsGroupoidIsoUnitDescent φ ≪≫
        unitDescentGroupoidIso (isFactorization_inlRange_inrRange φ) := by
  apply Iso.ext
  have : MonoidHom.CompTriple (inlUnitsEquiv φ).toMonoidHom
      (MonoidHom.id (inlRange φ)ˣ) (inlUnitsEquiv φ).toMonoidHom :=
    ⟨MonoidHom.ext fun _ ↦ rfl⟩
  change ActionCategory.map (inlUnitsEquiv φ).toMonoidHom (oneCocycleUnitsToFacOverHom φ) =
    ActionCategory.map (inlUnitsEquiv φ).toMonoidHom (oneCocycleUnitsToUnitDescentHom φ) ⋙
      ActionCategory.map (MonoidHom.id _)
        (unitDescentToFacOverHom (isFactorization_inlRange_inrRange φ))
  rw [ActionCategory.map_comp (φ := (inlUnitsEquiv φ).toMonoidHom)
    (χ := (inlUnitsEquiv φ).toMonoidHom)]
  congr 1
  exact MulActionHom.ext fun χ ↦ Subtype.ext (oneCocycleUnitsComplement_eq_kerSubmonoid φ χ)

/-- `nonAbelianH1UnitsEquivConnectedComponents φ` agrees on classes with the map on
`ConnectedComponents` induced by `(oneCocycleUnitsGroupoidIso φ).hom`. -/
theorem nonAbelianH1UnitsEquivConnectedComponents_eq_mapConnectedComponents
    (φ : B →* Monoid.End A) (χ : OneCocycle (endUnitsHom φ)) :
    nonAbelianH1UnitsEquivConnectedComponents φ (Quotient.mk (oneCocycleSetoid _) χ) =
      Functor.mapConnectedComponents
        ((oneCocycleUnitsGroupoidIso φ).hom :
          ActionCategory Aˣ (OneCocycle (endUnitsHom φ)) ⥤
            ActionCategory (inlRange φ)ˣ (facOver (inlRange φ)))
        (ConnectedComponents.mk (ActionCategory.objEquiv Aˣ (OneCocycle (endUnitsHom φ)) χ)) :=
  (congrArg ConnectedComponents.mk (oneCocycleUnitsGroupoidIso_hom_obj φ χ)).symm

end GroupoidIsomorphism

/-! ### Image versus kernel of the descent cocycle `⟨a, b⟩ ↦ a * (χ b)⁻¹` -/

section DescentImageVsKernel

variable {A B : Type*} [Monoid A] [Monoid B]

/-- The map `MonoidSemidirect φ → A`, `⟨a, b⟩ ↦ a * (χ b)⁻¹`, is surjective onto `A`. -/
theorem range_descentMapA_eq_univ (φ : B →* Monoid.End A) (χ : OneCocycle (endUnitsHom φ)) :
    Set.range (fun x : MonoidSemidirect φ ↦ x.left * (((χ x.right)⁻¹ : Aˣ) : A)) = Set.univ :=
  Set.eq_univ_of_forall fun a ↦ ⟨inl a, by simp⟩

/-- Viewed as a map into `MonoidSemidirect φ`, the descent `1`-cocycle
`(oneCocycleUnitsEquivUnitDescent φ χ).1` has image equal to `inlRange φ`. -/
theorem range_descentMap_eq_inlRange (φ : B →* Monoid.End A) (χ : OneCocycle (endUnitsHom φ)) :
    Set.range (fun x : MonoidSemidirect φ ↦
        ((oneCocycleUnitsEquivUnitDescent φ χ).1 x : MonoidSemidirect φ)) =
      (inlRange φ : Set (MonoidSemidirect φ)) := by
  ext x
  simp only [Set.mem_range, SetLike.mem_coe]
  refine ⟨fun ⟨_, hy⟩ ↦ hy ▸ ((oneCocycleUnitsEquivUnitDescent φ χ).1 _).2, fun hx ↦ ⟨x, ?_⟩⟩
  rw [coe_oneCocycleUnitsEquivUnitDescent_apply, (MonoidSemidirect.mem_inlRange_iff x).mp hx,
    OneCocycle.map_one, inv_one, Units.val_one, mul_one, MonoidSemidirect.coe_inlEquivRange_apply]
  exact MonoidSemidirect.ext rfl ((MonoidSemidirect.mem_inlRange_iff x).mp hx).symm

/-- Whenever `B` is nontrivial, `(inlRange φ, inlRange φ)` is not a factorization of
`MonoidSemidirect φ`. -/
theorem not_isFactorization_inlRange_self_of_nontrivial_right [Nontrivial B]
    (φ : B →* Monoid.End A) : ¬ IsFactorization (inlRange φ) (inlRange φ) := by
  intro h
  obtain ⟨b, hb⟩ := exists_ne (1 : B)
  obtain ⟨⟨a₁, a₂⟩, ha⟩ := h.2 (inr b)
  have hright := congrArg MonoidSemidirect.right ha
  rw [MonoidSemidirect.mul_right, (MonoidSemidirect.mem_inlRange_iff a₁.1).mp a₁.2,
    (MonoidSemidirect.mem_inlRange_iff a₂.1).mp a₂.2, mul_one, MonoidSemidirect.inr_right] at hright
  exact hb hright.symm

/-- Whenever `B` is nontrivial, no submonoid of `MonoidSemidirect φ` whose carrier is the image of
`⟨a, b⟩ ↦ inl (a * (χ b)⁻¹)` lies in `facOver (inlRange φ)`. -/
theorem image_descentMap_not_mem_facOver [Nontrivial B] (φ : B →* Monoid.End A)
    (χ : OneCocycle (endUnitsHom φ)) (S : Submonoid (MonoidSemidirect φ))
    (hS : (S : Set (MonoidSemidirect φ)) =
      Set.range (fun x : MonoidSemidirect φ ↦
        ((oneCocycleUnitsEquivUnitDescent φ χ).1 x : MonoidSemidirect φ))) :
    S ∉ facOver (inlRange φ) := by
  rw [range_descentMap_eq_inlRange] at hS
  rw [SetLike.coe_injective hS, mem_facOver_iff]
  exact not_isFactorization_inlRange_self_of_nontrivial_right φ

end DescentImageVsKernel

/-! ### Non-degenerate witness: `(ℤ × ℕ) ⋊ ℕ` via sign action -/

section ConcreteWitness

/-- Sign action of `Multiplicative ℕ` on `Multiplicative ℤ × Multiplicative ℕ`, negating the
`ℤ`-component on odd elements and fixing `ℕ`. -/
def signActOnProd :
    Multiplicative ℕ →* Monoid.End (Multiplicative ℤ × Multiplicative ℕ) where
  toFun b :=
    { toFun := fun p ↦
        (Multiplicative.ofAdd (if Even (Multiplicative.toAdd b) then Multiplicative.toAdd p.1
          else -Multiplicative.toAdd p.1), p.2)
      map_one' := Prod.ext (by simp) rfl
      map_mul' := fun p q ↦ Prod.ext (by split_ifs <;> simp [add_comm]) rfl }
  map_one' := MonoidHom.ext fun p ↦ by
    change (Multiplicative.ofAdd _, p.2) = p
    exact Prod.ext (by simp) rfl
  map_mul' b₁ b₂ := MonoidHom.ext fun p ↦ Prod.ext (by
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd _
    by_cases h₁ : Even (Multiplicative.toAdd b₁) <;>
      by_cases h₂ : Even (Multiplicative.toAdd b₂) <;>
      simp [Nat.even_add, h₁, h₂]) rfl

@[simp]
theorem signActOnProd_apply (b : Multiplicative ℕ) (p : Multiplicative ℤ × Multiplicative ℕ) :
    signActOnProd b p =
      (Multiplicative.ofAdd (if Even (Multiplicative.toAdd b) then Multiplicative.toAdd p.1
        else -Multiplicative.toAdd p.1), p.2) := rfl

/-- `MonoidSemidirect signActOnProd` is non-commutative. -/
theorem not_comm_monoidSemidirect_signActOnProd :
    ∃ x y : MonoidSemidirect signActOnProd, x * y ≠ y * x := by
  refine ⟨inr (Multiplicative.ofAdd 1), inl (Multiplicative.ofAdd 1, 1), fun h ↦ ?_⟩
  have h1 := congrArg (fun z : MonoidSemidirect signActOnProd ↦ Multiplicative.toAdd z.left.1) h
  simp at h1

/-- Neither `inr (ofAdd 1)` nor `inl (1, ofAdd 1)` is a unit in `MonoidSemidirect signActOnProd`,
so neither factor nor the semidirect product is a group. -/
theorem not_isUnit_factors_signActOnProd :
    ¬ IsUnit (inr (φ := signActOnProd) (Multiplicative.ofAdd 1)) ∧
    ¬ IsUnit (inl (φ := signActOnProd) (1, Multiplicative.ofAdd 1)) := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · have hmul : (inr (φ := signActOnProd) (Multiplicative.ofAdd 1) *
        ((u⁻¹ : (MonoidSemidirect signActOnProd)ˣ) : MonoidSemidirect signActOnProd)).right = 1 :=
      by rw [← hu, Units.mul_inv, MonoidSemidirect.one_right]
    have hnat := congrArg Multiplicative.toAdd hmul; simp at hnat
  · have hmul : (inl (φ := signActOnProd) (1, Multiplicative.ofAdd 1) *
        ((u⁻¹ : (MonoidSemidirect signActOnProd)ˣ) : MonoidSemidirect signActOnProd)).left.2 = 1 :=
      by rw [← hu, Units.mul_inv, MonoidSemidirect.one_left]; rfl
    have hnat := congrArg Multiplicative.toAdd hmul; simp at hnat

/-- `(inlRange signActOnProd, inrRange signActOnProd)` is a proper factorization of
`MonoidSemidirect signActOnProd`. -/
theorem isProperFactorization_inlRange_inrRange_signActOnProd :
    IsProperFactorization (inlRange signActOnProd) (inrRange signActOnProd) := by
  refine ⟨isFactorization_inlRange_inrRange signActOnProd, fun htop ↦ ?_, fun htop ↦ ?_⟩
  · have h1 := congrArg Multiplicative.toAdd ((MonoidSemidirect.mem_inlRange_iff _).mp
      (htop ▸ (trivial : inr (φ := signActOnProd) (Multiplicative.ofAdd 1) ∈ ⊤)))
    simp at h1
  · have h1 := congrArg (fun p : Multiplicative ℤ × Multiplicative ℕ ↦ Multiplicative.toAdd p.1)
      ((MonoidSemidirect.mem_inrRange_iff _).mp
        (htop ▸ (trivial : inl (φ := signActOnProd) (Multiplicative.ofAdd 1, 1) ∈ ⊤)))
    simp at h1

/-- A non-unit-valued `1`-cocycle in `OneCocycle signActOnProd`. -/
def signNonUnitCocycle : OneCocycle signActOnProd where
  toFun b := (1, b)
  map_one' := rfl
  map_mul' b₁ b₂ := by ext <;> simp

@[simp]
theorem signNonUnitCocycle_apply (b : Multiplicative ℕ) : signNonUnitCocycle b = (1, b) := rfl

/-- `signNonUnitCocycle` takes a non-unit value at `ofAdd 1`. -/
theorem not_isUnit_signNonUnitCocycle_one :
    ¬ IsUnit (signNonUnitCocycle (Multiplicative.ofAdd 1)) := by
  intro hu
  have h1 := congrArg Multiplicative.toAdd
    (isConical_multiplicative_nat.eq_one_of_isUnit (hu.map (MonoidHom.snd _ _)))
  simp at h1

/-- The unit `(ofAdd c, 1)` of `Multiplicative ℤ × Multiplicative ℕ`. -/
def signUnit (c : ℤ) : (Multiplicative ℤ × Multiplicative ℕ)ˣ where
  val := (Multiplicative.ofAdd c, 1)
  inv := (Multiplicative.ofAdd (-c), 1)
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp

@[simp]
theorem coe_signUnit (c : ℤ) :
    (signUnit c : Multiplicative ℤ × Multiplicative ℕ) = (Multiplicative.ofAdd c, 1) := rfl

@[simp]
theorem coe_signUnit_inv (c : ℤ) :
    (((signUnit c)⁻¹ : (Multiplicative ℤ × Multiplicative ℕ)ˣ) :
      Multiplicative ℤ × Multiplicative ℕ) = (Multiplicative.ofAdd (-c), 1) := rfl

/-- Family of unit-valued `1`-cocycles in `OneCocycle (endUnitsHom signActOnProd)` indexed by
`c : ℤ`. -/
def signUnitCocycle (c : ℤ) : OneCocycle (endUnitsHom signActOnProd) where
  toFun b := if Even (Multiplicative.toAdd b) then 1 else signUnit c
  map_one' := by simp
  map_mul' b₁ b₂ := Units.ext <| Prod.ext
    (by by_cases h₁ : Even (Multiplicative.toAdd b₁) <;>
        by_cases h₂ : Even (Multiplicative.toAdd b₂) <;> simp [Nat.even_add, h₁, h₂])
    (by by_cases h₁ : Even (Multiplicative.toAdd b₁) <;>
        by_cases h₂ : Even (Multiplicative.toAdd b₂) <;> simp [Nat.even_add, h₁, h₂])

@[simp]
theorem signUnitCocycle_apply (c : ℤ) (b : Multiplicative ℕ) :
    signUnitCocycle c b = if Even (Multiplicative.toAdd b) then 1 else signUnit c := rfl

/-- At `c = 0`, `signUnitCocycle 0` is the trivial `1`-cocycle. -/
theorem signUnitCocycle_zero_eq_trivial :
    signUnitCocycle 0 = OneCocycle.trivial (endUnitsHom signActOnProd) :=
  OneCocycle.ext fun b ↦ Units.ext <| by by_cases h : Even (Multiplicative.toAdd b) <;> simp [h]

/-- Distinct integers yield distinct complements in `facOver (inlRange signActOnProd)`. -/
theorem oneCocycleUnitsComplement_signUnitCocycle_ne {c₁ c₂ : ℤ} (h : c₁ ≠ c₂) :
    oneCocycleUnitsComplement signActOnProd (signUnitCocycle c₁) ≠
      oneCocycleUnitsComplement signActOnProd (signUnitCocycle c₂) := by
  intro heq
  have h1 : (⟨(signUnitCocycle c₁ (Multiplicative.ofAdd 1) : _), Multiplicative.ofAdd 1⟩ :
      MonoidSemidirect signActOnProd) ∈
      oneCocycleUnitsComplement signActOnProd (signUnitCocycle c₂) :=
    heq ▸ ⟨Multiplicative.ofAdd 1, rfl⟩
  rw [mem_oneCocycleUnitsComplement_iff_left_eq] at h1
  have h2 := congrArg (fun p : Multiplicative ℤ × Multiplicative ℕ ↦ Multiplicative.toAdd p.1) h1
  simp only [signUnitCocycle_apply, toAdd_ofAdd, Nat.not_even_one, ↓reduceIte, coe_signUnit] at h2
  exact h h2

/-- `signUnitCocycle c₁` and `signUnitCocycle c₂` are cohomologous iff `c₁` and `c₂` have the same
parity (`∃ a : ℤ, c₁ = c₂ + 2 * a`). -/
theorem cohomologous_signUnitCocycle_iff (c₁ c₂ : ℤ) :
    Cohomologous (signUnitCocycle c₁) (signUnitCocycle c₂) ↔ ∃ a : ℤ, c₁ = c₂ + 2 * a := by
  rw [cohomologous_endUnitsHom_iff_exists_smul]
  constructor
  · rintro ⟨u, hu⟩
    have h1 := congrArg (fun χ : OneCocycle (endUnitsHom signActOnProd) ↦
      Multiplicative.toAdd ((χ (Multiplicative.ofAdd 1) : Multiplicative ℤ × Multiplicative ℕ).1))
      hu
    have hinv : Multiplicative.toAdd (((u⁻¹ : (Multiplicative ℤ × Multiplicative ℕ)ˣ) :
        Multiplicative ℤ × Multiplicative ℕ).1) =
        -Multiplicative.toAdd ((u : Multiplicative ℤ × Multiplicative ℕ).1) := by
      have hm : Multiplicative.toAdd ((u : Multiplicative ℤ × Multiplicative ℕ).1) +
          Multiplicative.toAdd (((u⁻¹ : (Multiplicative ℤ × Multiplicative ℕ)ˣ) :
            Multiplicative ℤ × Multiplicative ℕ).1) = 0 := by
        rw [← toAdd_mul, ← Prod.fst_mul, Units.mul_inv]; rfl
      omega
    simp only [oneCocycleUnits_smul_apply, signUnitCocycle_apply, toAdd_ofAdd, Nat.not_even_one,
      ↓reduceIte, Units.val_mul, Prod.fst_mul, coe_signUnit, coe_endUnitsHom_inv_apply,
      signActOnProd_apply, toAdd_mul, hinv, neg_neg] at h1
    exact ⟨Multiplicative.toAdd ((u : Multiplicative ℤ × Multiplicative ℕ).1), by omega⟩
  · rintro ⟨a, rfl⟩
    refine ⟨signUnit a, OneCocycle.ext fun b ↦ Units.ext (Prod.ext ?_ ?_)⟩
    · by_cases hb : Even (Multiplicative.toAdd b)
      · simp [hb]
      · simp only [oneCocycleUnits_smul_apply, signUnitCocycle_apply, hb, ↓reduceIte,
          Units.val_mul, Prod.fst_mul, coe_signUnit, coe_endUnitsHom_inv_apply,
          coe_signUnit_inv, signActOnProd_apply, toAdd_ofAdd, neg_neg, ← ofAdd_add]
        congr 1; omega
    · by_cases hb : Even (Multiplicative.toAdd b) <;> simp [hb]

/-- `signUnitCocycle 0` and `signUnitCocycle 2` yield distinct yet `inlRange`-conjugate complements.
-/
theorem isAConjugate_signUnitCocycle_zero_two :
    oneCocycleUnitsComplement signActOnProd (signUnitCocycle 0) ≠
      oneCocycleUnitsComplement signActOnProd (signUnitCocycle 2) ∧
    IsAConjugate (inlRange signActOnProd)
      (oneCocycleUnitsComplement signActOnProd (signUnitCocycle 2) :
        Set (MonoidSemidirect signActOnProd))
      (oneCocycleUnitsComplement signActOnProd (signUnitCocycle 0) :
        Set (MonoidSemidirect signActOnProd)) :=
  ⟨oneCocycleUnitsComplement_signUnitCocycle_ne (by decide),
    (cohomologous_iff_isAConjugate_oneCocycleUnitsComplement signActOnProd _ _).mp
      ((cohomologous_signUnitCocycle_iff 2 0).mpr ⟨1, by omega⟩)⟩

/-- `NonAbelianH1 (endUnitsHom signActOnProd)` is nontrivial. -/
theorem nontrivial_nonAbelianH1_signActOnProd :
    Nontrivial (NonAbelianH1 (endUnitsHom signActOnProd)) :=
  ⟨Quotient.mk (oneCocycleSetoid (endUnitsHom signActOnProd)) (signUnitCocycle 0),
    Quotient.mk (oneCocycleSetoid (endUnitsHom signActOnProd)) (signUnitCocycle 1),
    fun h ↦ by
      have ⟨a, ha⟩ := (cohomologous_signUnitCocycle_iff 0 1).mp (Quotient.exact h)
      omega⟩

/-- `ConnectedComponents (ActionCategory (inlRange signActOnProd)ˣ
(facOver (inlRange signActOnProd)))` is nontrivial. -/
theorem nontrivial_connectedComponents_facOver_signActOnProd :
    Nontrivial (ConnectedComponents
      (ActionCategory (inlRange signActOnProd)ˣ (facOver (inlRange signActOnProd)))) := by
  have : Nontrivial (NonAbelianH1 (endUnitsHom signActOnProd)) :=
    nontrivial_nonAbelianH1_signActOnProd
  exact (nonAbelianH1UnitsEquivConnectedComponents signActOnProd).injective.nontrivial

end ConcreteWitness

end Papers.arxiv_2203_02422
