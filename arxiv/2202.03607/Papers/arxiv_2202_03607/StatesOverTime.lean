module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Fullwood, Arthur J. Parzygnat, "On
   quantum states over time", arXiv:2202.03607 (v3), https://arxiv.org/abs/2202.03607, DOI:
   https://doi.org/10.1098/rspa.2022.0104. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03607.FiniteDimCStar
public import Papers.arxiv_2202_03607.Positivity
public import Papers.arxiv_2202_03607.TensorCStar
public import Papers.arxiv_2202_03607.HSAdjoint
public import Papers.arxiv_2202_03607.ChannelState
public import Papers.arxiv_2202_03607.ClassicalModelDefs

/-!
# Quantum States Over Time

This module formalizes the axiomatic notion of a states over time function, its associativity
diagram, the Hermitian/anti-Hermitian decomposition and complex-bilinear extension from
$\dagger$-preserving maps, the Jordan-product states over time construction
$F \star \omega = \frac{1}{2}(\omega \circ \mathrm{bloom}_F +
\omega \circ \overline{\mathrm{bloom}}_F)$, the proof that it satisfies all five axioms of a
states over time function, and the Schrödinger-picture CPTP reformulation on matrix algebras from
Fullwood and Parzygnat, *On quantum states over time* (`arXiv:2202.03607v3`).

## Main declarations

* `Papers.arxiv_2202_03607.tensorAssocStarAlgEquiv`: canonical $^*$-algebra isomorphism
  $(\mathcal{A} \otimes \mathcal{B}) \otimes \mathcal{C} \simeq_{\star}
  \mathcal{A} \otimes (\mathcal{B} \otimes \mathcal{C})$ preserving the canonical trace.
* `Papers.arxiv_2202_03607.jordanProd`,
  `Papers.arxiv_2202_03607.jordanProd_assoc_of_commute`, and
  `Papers.arxiv_2202_03607.exists_not_jordanProd_assoc_matrix`: the symmetric Jordan product, its
  associativity under outer commutation, and a concrete $2 \times 2$ Hermitian non-associativity
  witness (Remark 2.19).
* `Papers.arxiv_2202_03607.StatesOverTimeFamily`,
  `Papers.arxiv_2202_03607.IsStatesOverTimeFn`,
  `Papers.arxiv_2202_03607.assocDiagramLeftPath`,
  `Papers.arxiv_2202_03607.assocDiagramRightPath`, and
  `Papers.arxiv_2202_03607.assocDiagram_comm_iff`: Definition 2.9 and Remark 2.12.
* `Papers.arxiv_2202_03607.starConjMap`, `Papers.arxiv_2202_03607.hermitianPart`,
  `Papers.arxiv_2202_03607.antiHermitianPart`, `Papers.arxiv_2202_03607.complexBilinearExtend`,
  and `Papers.arxiv_2202_03607.complexBilinearExtend_unique`: Hermitian/anti-Hermitian
  decomposition and unique complex-bilinear extension from $\mathrm{Hom}_{\mathrm{sa}}$
  (Remark 2.11).
* `Papers.arxiv_2202_03607.statesOverTimeStar`,
  `Papers.arxiv_2202_03607.functionalDensity_statesOverTimeStar`, and
  `Papers.arxiv_2202_03607.statesOverTimeStar_isStatesOverTimeFn`: the Jordan states over time
  function, Lemmas 3.6 and 3.7, and Theorem 2.13.
* `Papers.arxiv_2202_03607.schrodingerChoi`, `Papers.arxiv_2202_03607.schrodingerStar`,
  `Papers.arxiv_2202_03607.functionalDensity_statesOverTimeStar_matrix`, and
  `Papers.arxiv_2202_03607.schrodingerStar_assoc`: Schrödinger CPTP picture and 3-step
  associativity (Remark 2.14).

## Source correspondence

* Definition 2.9 (, lines 864–906): `StatesOverTimeFamily`,
  `IsStatesOverTimeFn`.
* Remark 2.11 (, lines 916–919): `starConjMap`, `hermitianPart`,
  `antiHermitianPart`, `eq_hermitianPart_add_antiHermitianPart`, `complexBilinearExtend`,
  `complexBilinearExtend_unique`, `statesOverTimeBilinear`.
* Remark 2.12 (, lines 921–945): `assocDiagramLeftPath`,
  `assocDiagramRightPath`, `assocDiagram_comm_iff`, `IsStatesOverTimeFn.assocDiagram_comm`.
* Theorem 2.13 (, lines 949–998, 1542–2493): `statesOverTimeStar`,
  `channelStateEquiv_symm_statesOverTimeStar_channelState`, `statesOverTimeStar_assoc`,
  `statesOverTimeStar_isStatesOverTimeFn`.
* Remark 2.14 (lines 1000–1025): `schrodingerChoi`, `schrodingerStar`,
  `schrodingerChoi_hsAdjoint`, `functionalDensity_statesOverTimeStar_matrix`,
  `schrodingerStar_assoc`, `tensorAssocStarAlgEquiv_functionalDensity_threeStep`.
* Remark 2.19 (, lines 1103–1112): `exists_not_jordanProd_assoc_matrix`.
* Lemma 3.6 (, lines 1426–1453): `comp_bloom_star`,
  `comp_swappedBloom_star`, `star_functionalDensity_comp_bloom`,
  `isSelfAdjointMap_statesOverTimeStar`, `isUnitalMap_statesOverTimeStar`,
  `functionalDensity_statesOverTimeStar`.
* Lemma 3.7 (, lines 1455–1540): `comp_bloom_comp_includeLeftMap`,
  `comp_swappedBloom_comp_includeLeftMap`, `comp_bloom_comp_includeRightMap`,
  `comp_swappedBloom_comp_includeRightMap`, `statesOverTimeStar_comp_includeLeftMap`,
  `statesOverTimeStar_comp_includeRightMap`.
-/

public section

noncomputable section

open scoped Matrix TensorProduct ComplexOrder

namespace Papers.arxiv_2202_03607

/-! ### Canonical tensor associator and symmetric Jordan product -/

section TensorAssoc

variable (A B C : Type*)
  [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  [Ring C] [StarRing C] [Algebra ℂ C] [StarModule ℂ C]

/-- Canonical $^*$-algebra associator
$(\mathcal{A} \otimes \mathcal{B}) \otimes \mathcal{C} \simeq_{\star}
\mathcal{A} \otimes (\mathcal{B} \otimes \mathcal{C})$ sending
$(a \otimes b) \otimes c \mapsto a \otimes (b \otimes c)$. -/
def tensorAssocStarAlgEquiv : (A ⊗[ℂ] B) ⊗[ℂ] C ≃⋆ₐ[ℂ] A ⊗[ℂ] (B ⊗[ℂ] C) :=
  StarAlgEquiv.ofAlgEquiv (Algebra.TensorProduct.assoc ℂ ℂ ℂ A B C) fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul ab c =>
      induction ab using TensorProduct.inductionOn with
      | tmul a b => rfl
      | add x₁ x₂ hx₁ hx₂ =>
        rw [TensorProduct.add_tmul, star_add, map_add, map_add, star_add, hx₁, hx₂]
    | add x₁ x₂ hx₁ hx₂ =>
      rw [star_add, map_add, map_add, star_add, hx₁, hx₂]

/-- The underlying linear map of `tensorAssocStarAlgEquiv A B C` coincides with
`TensorProduct.assoc ℂ A B C`. -/
theorem tensorAssocStarAlgEquiv_toLinearMap :
    (tensorAssocStarAlgEquiv A B C).toAlgEquiv.toLinearMap =
      (TensorProduct.assoc ℂ A B C).toLinearMap := by
  apply TensorProduct.ext'
  intro ab c
  induction ab using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add x₁ x₂ hx₁ hx₂ => rw [TensorProduct.add_tmul, map_add, map_add, hx₁, hx₂]

/-- The underlying linear map of `(tensorAssocStarAlgEquiv A B C).symm` coincides with
`(TensorProduct.assoc ℂ A B C).symm`. -/
theorem tensorAssocStarAlgEquiv_symm_toLinearMap :
    (tensorAssocStarAlgEquiv A B C).symm.toAlgEquiv.toLinearMap =
      (TensorProduct.assoc ℂ A B C).symm.toLinearMap := by
  apply TensorProduct.ext'
  intro a bc
  induction bc using TensorProduct.inductionOn with
  | tmul b c => rfl
  | add x₁ x₂ hx₁ hx₂ => rw [TensorProduct.tmul_add, map_add, map_add, hx₁, hx₂]

variable {A B C}

/-- Applying `tensorAssocStarAlgEquiv A B C` to $(a \otimes b) \otimes c$ yields
$a \otimes (b \otimes c)$. -/
@[simp, grind =]
theorem tensorAssocStarAlgEquiv_tmul (a : A) (b : B) (c : C) :
    tensorAssocStarAlgEquiv A B C ((a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] c) = a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] c) := by rfl

/-- Applying `(tensorAssocStarAlgEquiv A B C).symm` to $a \otimes (b \otimes c)$ yields
$(a \otimes b) \otimes c$. -/
@[simp, grind =]
theorem tensorAssocStarAlgEquiv_symm_tmul (a : A) (b : B) (c : C) :
    (tensorAssocStarAlgEquiv A B C).symm (a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] c)) = (a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] c := by rfl

/-- The canonical tensor associator preserves the canonical trace `algTrace`. -/
@[simp]
theorem algTrace_tensorAssocStarAlgEquiv
    [FiniteDimCStarAlg A] [FiniteDimCStarAlg B] [FiniteDimCStarAlg C]
    (x : (A ⊗[ℂ] B) ⊗[ℂ] C) :
    algTrace (tensorAssocStarAlgEquiv A B C x) = algTrace x := by
  induction x using TensorProduct.inductionOn with
  | tmul ab c =>
    induction ab using TensorProduct.inductionOn with
    | tmul a b =>
      rw [tensorAssocStarAlgEquiv_tmul, algTrace_tmul, algTrace_tmul, algTrace_tmul, algTrace_tmul,
        mul_assoc]
    | add x₁ x₂ hx₁ hx₂ => rw [TensorProduct.add_tmul, map_add, map_add, map_add, hx₁, hx₂]
  | add x₁ x₂ hx₁ hx₂ => rw [map_add, map_add, map_add, hx₁, hx₂]

/-- Pulling a functional back along `(TensorProduct.assoc ℂ A B C).symm` transports its functional
density along `tensorAssocStarAlgEquiv A B C`. -/
theorem functionalDensity_comp_assoc_symm
    [FiniteDimCStarAlg A] [FiniteDimCStarAlg B] [FiniteDimCStarAlg C]
    (Φ : (A ⊗[ℂ] B) ⊗[ℂ] C →ₗ[ℂ] ℂ) :
    functionalDensity (Φ ∘ₗ (TensorProduct.assoc ℂ A B C).symm.toLinearMap) =
      tensorAssocStarAlgEquiv A B C (functionalDensity Φ) := by
  symm
  rw [eq_functionalDensity_iff]
  intro y
  have hy : tensorAssocStarAlgEquiv A B C ((tensorAssocStarAlgEquiv A B C).symm y) = y :=
    (tensorAssocStarAlgEquiv A B C).apply_symm_apply y
  have hlin : (tensorAssocStarAlgEquiv A B C).symm y = (TensorProduct.assoc ℂ A B C).symm y := by
    simpa using congrArg (fun f : A ⊗[ℂ] (B ⊗[ℂ] C) →ₗ[ℂ] (A ⊗[ℂ] B) ⊗[ℂ] C ↦ f y)
      (tensorAssocStarAlgEquiv_symm_toLinearMap A B C)
  calc algTrace (tensorAssocStarAlgEquiv A B C (functionalDensity Φ) * y)
    _ = algTrace (tensorAssocStarAlgEquiv A B C
          (functionalDensity Φ * (tensorAssocStarAlgEquiv A B C).symm y)) := by
        rw [map_mul (tensorAssocStarAlgEquiv A B C), hy]
    _ = algTrace (functionalDensity Φ * (tensorAssocStarAlgEquiv A B C).symm y) :=
        algTrace_tensorAssocStarAlgEquiv _
    _ = Φ ((tensorAssocStarAlgEquiv A B C).symm y) := algTrace_functionalDensity_mul Φ _
    _ = (Φ ∘ₗ (TensorProduct.assoc ℂ A B C).symm.toLinearMap) y := by simp [hlin]

end TensorAssoc

section JordanProduct

/-- The symmetric Jordan product $x \circ y := \frac{1}{2}(xy + yx)$ in a complex algebra. -/
def jordanProd {A : Type*} [Ring A] [Algebra ℂ A] (x y : A) : A :=
  (2 : ℂ)⁻¹ • (x * y + y * x)

/-- Commutativity of the symmetric Jordan product. -/
theorem jordanProd_comm {A : Type*} [Ring A] [Algebra ℂ A] (x y : A) :
    jordanProd x y = jordanProd y x := by
  rw [jordanProd, jordanProd, add_comm]

/-- The symmetric Jordan product preserves self-adjointness. -/
theorem IsSelfAdjoint.jordanProd {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {x y : A} (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) :
    IsSelfAdjoint (jordanProd x y) := by
  rw [IsSelfAdjoint, Papers.arxiv_2202_03607.jordanProd, star_smul, star_add, star_mul,
    star_mul, hx, hy, add_comm]
  congr 1; simp

/-- Associativity of the symmetric Jordan product whenever the outer factors commute
($[x, z] = 0$): $x \circ (y \circ z) = (x \circ y) \circ z$. -/
theorem jordanProd_assoc_of_commute {A : Type*} [Ring A] [Algebra ℂ A] {x y z : A}
    (hxz : Commute x z) :
    jordanProd x (jordanProd y z) = jordanProd (jordanProd x y) z := by
  simp only [jordanProd, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_add, smul_smul,
    mul_add, add_mul, mul_assoc]
  congr 1
  have h1 : x * (z * y) = z * (x * y) := by rw [← mul_assoc, hxz.eq, mul_assoc]
  have h2 : y * (z * x) = y * (x * z) := by rw [hxz.eq]
  rw [h1, h2]; abel

/-- On $\mathbb{M}_2(\mathbb{C})$, the symmetric Jordan product is not associative as a general
binary operation on Hermitian matrices. -/
theorem exists_not_jordanProd_assoc_matrix :
    ∃ X Y Z : Matrix (Fin 2) (Fin 2) ℂ,
      IsSelfAdjoint X ∧ IsSelfAdjoint Y ∧ IsSelfAdjoint Z ∧
        jordanProd X (jordanProd Y Z) ≠ jordanProd (jordanProd X Y) Z := by
  let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
  let Y : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1 + Matrix.single 1 0 1
  refine ⟨X, Y, Y, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [X]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Y]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Y]
  · intro heq
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) heq
    simp [jordanProd, X, Y, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply] at h00

end JordanProduct

/-! ### States over time functions and associativity diagram -/

section StatesOverTimeDef

universe u

/-- Type of a family of candidate states over time functions assigning to every pair of
finite-dimensional $C^*$-algebras $(\mathcal{A}, \mathcal{B})$ in universe `u` a map
$\mathrm{Hom}(\mathcal{B}, \mathcal{A}) \times \mathrm{Hom}(\mathcal{A}, \mathbb{C}) \to
\mathrm{Hom}(\mathcal{A} \otimes \mathcal{B}, \mathbb{C})$. -/
abbrev StatesOverTimeFamily : Type (u + 1) :=
  ∀ {A B : Type u}
    [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A]
    [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] [FiniteDimCStarAlg B],
    (B →ₗ[ℂ] A) → (A →ₗ[ℂ] ℂ) → (A ⊗[ℂ] B →ₗ[ℂ] ℂ)

/-- A family `starOp` is a *states over time function* if it satisfies (a) Hermiticity and
unitality, (b) convex bilinearity in both arguments, (c) preservation of the classical limit,
(d) preservation of marginal states, and (e) compositionality/associativity up to the canonical
tensor associator. -/
structure IsStatesOverTimeFn (starOp : StatesOverTimeFamily.{u}) : Prop where
  /-- Axiom (a.1) — Hermiticity. -/
  map_selfAdjoint :
    ∀ {A B : Type u}
      [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A]
      [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] [FiniteDimCStarAlg B]
      {F : B →ₗ[ℂ] A} {ω : A →ₗ[ℂ] ℂ},
      IsSelfAdjointMap F → IsSelfAdjointMap ω → IsSelfAdjointMap (starOp F ω)
  /-- Axiom (a.2) — Unitality. -/
  map_unital :
    ∀ {A B : Type u}
      [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A]
      [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] [FiniteDimCStarAlg B]
      {F : B →ₗ[ℂ] A} {ω : A →ₗ[ℂ] ℂ},
      IsUnitalMap F → IsUnitalMap ω → IsUnitalMap (starOp F ω)
  /-- Axiom (b.1) — Convex linearity in the channel argument. -/
  convex_left :
    ∀ {A B : Type u}
      [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A]
      [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] [FiniteDimCStarAlg B]
      (lam : ℝ), 0 ≤ lam → lam ≤ 1 →
      ∀ (F G : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] ℂ),
        starOp ((lam : ℂ) • F + (1 - (lam : ℂ)) • G) ω =
          (lam : ℂ) • starOp F ω + (1 - (lam : ℂ)) • starOp G ω
  /-- Axiom (b.2) — Convex linearity in the functional argument. -/
  convex_right :
    ∀ {A B : Type u}
      [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A]
      [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] [FiniteDimCStarAlg B]
      (lam : ℝ), 0 ≤ lam → lam ≤ 1 →
      ∀ (F : B →ₗ[ℂ] A) (ω ξ : A →ₗ[ℂ] ℂ),
        starOp F ((lam : ℂ) • ω + (1 - (lam : ℂ)) • ξ) =
          (lam : ℂ) • starOp F ω + (1 - (lam : ℂ)) • starOp F ξ
  /-- Axiom (c) — Preservation of classical limit. -/
  classical_limit :
    ∀ {A B : Type u}
      [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A]
      [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] [FiniteDimCStarAlg B]
      {F : B →ₗ[ℂ] A} {ω : A →ₗ[ℂ] ℂ},
      IsEffectivelyClassical F ω → starOp F ω = ω ∘ₗ bloom F
  /-- Axiom (d.1) — Preservation of left marginal: $(F \star \omega) \circ i_{\mathcal{A}} =
  \omega$ for unital $F$. -/
  marginal_left :
    ∀ {A B : Type u}
      [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A]
      [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] [FiniteDimCStarAlg B]
      {F : B →ₗ[ℂ] A} (ω : A →ₗ[ℂ] ℂ),
      IsUnitalMap F → starOp F ω ∘ₗ includeLeftMap A B = ω
  /-- Axiom (d.2) — Preservation of right marginal: $(F \star \omega) \circ i_{\mathcal{B}} =
  \omega \circ F$ for unital $F$. -/
  marginal_right :
    ∀ {A B : Type u}
      [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A]
      [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] [FiniteDimCStarAlg B]
      {F : B →ₗ[ℂ] A} (ω : A →ₗ[ℂ] ℂ),
      IsUnitalMap F → starOp F ω ∘ₗ includeRightMap A B = ω ∘ₗ F
  /-- Axiom (e) — Compositionality/associativity for unital $G, F, \omega$, identifying
  $(\mathcal{A} \otimes \mathcal{B}) \otimes \mathcal{C}$ with
  $\mathcal{A} \otimes (\mathcal{B} \otimes \mathcal{C})$ via `TensorProduct.assoc ℂ A B C`. -/
  assoc :
    ∀ {A B C : Type u}
      [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A]
      [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] [FiniteDimCStarAlg B]
      [Ring C] [StarRing C] [Algebra ℂ C] [StarModule ℂ C] [FiniteDimCStarAlg C]
      {G : C →ₗ[ℂ] B} {F : B →ₗ[ℂ] A} {ω : A →ₗ[ℂ] ℂ},
      IsUnitalMap G → IsUnitalMap F → IsUnitalMap ω →
      starOp (shriekTensorMap A G) (starOp F ω) =
        starOp ((channelStateEquiv A (B ⊗[ℂ] C)).symm
          (starOp (shriekTensorMap A G) (channelStateEquiv A B F) ∘ₗ
            (TensorProduct.assoc ℂ A B C).symm.toLinearMap)) ω ∘ₗ
          (TensorProduct.assoc ℂ A B C).toLinearMap

variable {A B C : Type u}
  [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A]
  [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] [FiniteDimCStarAlg B]
  [Ring C] [StarRing C] [Algebra ℂ C] [StarModule ℂ C] [FiniteDimCStarAlg C]

/-- Left-hand composite path in the associativity diagram for `starOp`. -/
def assocDiagramLeftPath (starOp : StatesOverTimeFamily.{u}) :
    (C →ₗ[ℂ] B) × (B →ₗ[ℂ] A) × (A →ₗ[ℂ] ℂ) → ((A ⊗[ℂ] B) ⊗[ℂ] C →ₗ[ℂ] ℂ) :=
  (Function.uncurry fun G' Φ ↦ starOp G' Φ) ∘
    Prod.map (shriekTensorMap A) id ∘
    Prod.map id (Function.uncurry fun F ω ↦ starOp F ω)

/-- Right-hand composite path in the associativity diagram for `starOp`. -/
def assocDiagramRightPath (starOp : StatesOverTimeFamily.{u}) :
    (C →ₗ[ℂ] B) × (B →ₗ[ℂ] A) × (A →ₗ[ℂ] ℂ) → ((A ⊗[ℂ] B) ⊗[ℂ] C →ₗ[ℂ] ℂ) :=
  (fun Φ ↦ Φ ∘ₗ (TensorProduct.assoc ℂ A B C).toLinearMap) ∘
    (Function.uncurry fun H ω ↦ starOp H ω) ∘
    Prod.map
      (fun Ψ ↦ (channelStateEquiv A (B ⊗[ℂ] C)).symm
        (Ψ ∘ₗ (TensorProduct.assoc ℂ A B C).symm.toLinearMap)) id ∘
    Prod.map (Function.uncurry fun G' Φ ↦ starOp G' Φ) id ∘
    fun ⟨G, F, ω⟩ ↦ ((shriekTensorMap A G, channelStateEquiv A B F), ω)

/-- Commutativity of the associativity diagram at $(G, F, \omega)$ is equivalent to the
compositionality equation. -/
theorem assocDiagram_comm_iff (starOp : StatesOverTimeFamily.{u})
    (G : C →ₗ[ℂ] B) (F : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] ℂ) :
    assocDiagramLeftPath starOp (G, F, ω) = assocDiagramRightPath starOp (G, F, ω) ↔
      starOp (shriekTensorMap A G) (starOp F ω) =
        starOp ((channelStateEquiv A (B ⊗[ℂ] C)).symm
          (starOp (shriekTensorMap A G) (channelStateEquiv A B F) ∘ₗ
            (TensorProduct.assoc ℂ A B C).symm.toLinearMap)) ω ∘ₗ
          (TensorProduct.assoc ℂ A B C).toLinearMap := by exact Iff.rfl

/-- For any states over time function, the associativity diagram commutes on all triples of unital
maps $(G, F, \omega)$. -/
theorem IsStatesOverTimeFn.assocDiagram_comm {starOp : StatesOverTimeFamily.{u}}
    (h : IsStatesOverTimeFn starOp) {G : C →ₗ[ℂ] B} {F : B →ₗ[ℂ] A} {ω : A →ₗ[ℂ] ℂ}
    (hG : IsUnitalMap G) (hF : IsUnitalMap F) (hω : IsUnitalMap ω) :
    assocDiagramLeftPath starOp (G, F, ω) = assocDiagramRightPath starOp (G, F, ω) :=
  (assocDiagram_comm_iff starOp G F ω).mpr (h.assoc hG hF hω)

end StatesOverTimeDef

/-! ### Hermitian/anti-Hermitian splitting and complex-bilinear extension -/

/-- The subtype $\mathrm{Hom}_{\mathrm{sa}}(\mathcal{B}, \mathcal{A})$ of $\dagger$-preserving
$\mathbb{C}$-linear maps. -/
abbrev SelfAdjointHom (B A : Type*)
    [AddCommGroup B] [StarAddMonoid B] [Module ℂ B]
    [AddCommGroup A] [StarAddMonoid A] [Module ℂ A] :=
  { F : B →ₗ[ℂ] A // IsSelfAdjointMap F }

section HermitianExtend

variable {A B : Type*}
  [AddCommGroup A] [StarAddMonoid A] [Module ℂ A]
  [AddCommGroup B] [StarAddMonoid B] [Module ℂ B]

/-- The zero map is $\dagger$-preserving. -/
theorem isSelfAdjointMap_zero : IsSelfAdjointMap (0 : B →ₗ[ℂ] A) := fun _ ↦ by simp

/-- The sum of two $\dagger$-preserving linear maps is $\dagger$-preserving. -/
theorem IsSelfAdjointMap.add {F G : B →ₗ[ℂ] A} (hF : IsSelfAdjointMap F)
    (hG : IsSelfAdjointMap G) : IsSelfAdjointMap (F + G) := fun b ↦ by simp [hF b, hG b]

/-- Real scalar multiples of $\dagger$-preserving linear maps are $\dagger$-preserving. -/
theorem IsSelfAdjointMap.smul_real [StarModule ℂ A] {F : B →ₗ[ℂ] A} (hF : IsSelfAdjointMap F)
    (r : ℝ) : IsSelfAdjointMap ((r : ℂ) • F) := fun b ↦ by simp [hF b]

variable [StarModule ℂ A] [StarModule ℂ B]

/-- The star-conjugate $\dagger \circ F \circ \dagger : \mathcal{B} \to \mathcal{A}$ of a
$\mathbb{C}$-linear map $F$, defined by $b \mapsto F(b^\dagger)^\dagger$. -/
def starConjMap (F : B →ₗ[ℂ] A) : B →ₗ[ℂ] A where
  toFun b := star (F (star b))
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

/-- Evaluating `starConjMap F` at $b$ yields $F(b^\dagger)^\dagger$. -/
theorem starConjMap_apply (F : B →ₗ[ℂ] A) (b : B) : starConjMap F b = star (F (star b)) := by
  rfl

/-- `starConjMap` is involutive. -/
@[simp]
theorem starConjMap_starConjMap (F : B →ₗ[ℂ] A) : starConjMap (starConjMap F) = F := by
  ext b; simp [starConjMap_apply]

/-- `starConjMap` preserves addition. -/
@[simp]
theorem starConjMap_add (F G : B →ₗ[ℂ] A) : starConjMap (F + G) = starConjMap F + starConjMap G :=
  by ext b; simp [starConjMap_apply]

/-- `starConjMap` is conjugate-linear in complex scalars. -/
@[simp]
theorem starConjMap_smul (c : ℂ) (F : B →ₗ[ℂ] A) :
    starConjMap (c • F) = star c • starConjMap F := by ext b; simp [starConjMap_apply]

/-- A linear map $F$ is $\dagger$-preserving if and only if $\dagger \circ F \circ \dagger = F$. -/
theorem isSelfAdjointMap_iff_starConjMap_eq (F : B →ₗ[ℂ] A) :
    IsSelfAdjointMap F ↔ starConjMap F = F := by
  refine ⟨fun h ↦ by ext b; rw [starConjMap_apply, h b, star_star], fun h b ↦ ?_⟩
  simpa [starConjMap_apply] using congrArg star (congrArg (fun g : B →ₗ[ℂ] A ↦ g b) h)

/-- The Hermitian part $\frac{1}{2}(F + \dagger \circ F \circ \dagger)$ of a linear map $F$. -/
def hermitianPart (F : B →ₗ[ℂ] A) : B →ₗ[ℂ] A := (2 : ℂ)⁻¹ • (F + starConjMap F)

/-- The anti-Hermitian part $\frac{1}{2}(F - \dagger \circ F \circ \dagger)$ of a linear map $F$.
-/
def antiHermitianPart (F : B →ₗ[ℂ] A) : B →ₗ[ℂ] A := (2 : ℂ)⁻¹ • (F - starConjMap F)

/-- The imaginary Hermitian component $(-i) \cdot \frac{1}{2}(F - \dagger \circ F \circ \dagger)$ so
that $F = \mathrm{hermitianPart}(F) + i \cdot \mathrm{imagHermitianPart}(F)$ with both components
$\dagger$-preserving. -/
def imagHermitianPart (F : B →ₗ[ℂ] A) : B →ₗ[ℂ] A := (-Complex.I) • antiHermitianPart F

/-- Every linear map splits into its Hermitian and anti-Hermitian parts:
$F = \frac{1}{2}(F + \dagger \circ F \circ \dagger) +
\frac{1}{2}(F - \dagger \circ F \circ \dagger)$. -/
theorem eq_hermitianPart_add_antiHermitianPart (F : B →ₗ[ℂ] A) :
    F = hermitianPart F + antiHermitianPart F := by
  ext b
  simp only [hermitianPart, antiHermitianPart, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, ← smul_add]
  have hsum : F b + starConjMap F b + (F b - starConjMap F b) = (2 : ℂ) • F b := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]; abel
  rw [hsum, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

/-- The Hermitian part of any linear map is $\dagger$-preserving. -/
theorem isSelfAdjointMap_hermitianPart (F : B →ₗ[ℂ] A) : IsSelfAdjointMap (hermitianPart F) := by
  rw [isSelfAdjointMap_iff_starConjMap_eq, hermitianPart, starConjMap_smul, starConjMap_add,
    starConjMap_starConjMap, add_comm]
  congr 1; simp

/-- The imaginary Hermitian component of any linear map is $\dagger$-preserving. -/
theorem isSelfAdjointMap_imagHermitianPart (F : B →ₗ[ℂ] A) :
    IsSelfAdjointMap (imagHermitianPart F) := by
  rw [isSelfAdjointMap_iff_starConjMap_eq, imagHermitianPart, antiHermitianPart, smul_smul,
    starConjMap_smul, sub_eq_add_neg, starConjMap_add,
    show starConjMap (-starConjMap F) = -F by ext b; simp [starConjMap_apply], add_comm]
  have hc : star (-Complex.I * (2 : ℂ)⁻¹) = -(-Complex.I * (2 : ℂ)⁻¹) := by
    rw [star_mul', star_inv₀, star_neg, Complex.star_def, Complex.conj_I, map_ofNat]; ring
  rw [hc, neg_smul, ← smul_neg]; congr 1; abel

/-- Every linear map decomposes as $F = F_1 + i F_2$ with $F_1 = \mathrm{hermitianPart}(F)$ and
$F_2 = \mathrm{imagHermitianPart}(F)$ both $\dagger$-preserving. -/
theorem eq_hermitianPart_add_I_smul_imagHermitianPart (F : B →ₗ[ℂ] A) :
    F = hermitianPart F + Complex.I • imagHermitianPart F := by
  rw [imagHermitianPart, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  exact eq_hermitianPart_add_antiHermitianPart F

/-- Additivity of `hermitianPart`. -/
@[simp]
theorem hermitianPart_add (F G : B →ₗ[ℂ] A) :
    hermitianPart (F + G) = hermitianPart F + hermitianPart G := by
  ext b
  simp only [hermitianPart, starConjMap_add, LinearMap.add_apply, LinearMap.smul_apply, ← smul_add]
  congr 1; abel

/-- Additivity of `imagHermitianPart`. -/
@[simp]
theorem imagHermitianPart_add (F G : B →ₗ[ℂ] A) :
    imagHermitianPart (F + G) = imagHermitianPart F + imagHermitianPart G := by
  ext b
  simp only [imagHermitianPart, antiHermitianPart, starConjMap_add, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, ← smul_add]
  congr 2; abel

/-- Uniqueness of the decomposition $F = F_1 + i F_2$ into $\dagger$-preserving linear maps. -/
theorem hermitianPart_eq_of_decomp {F F₁ F₂ : B →ₗ[ℂ] A} (h₁ : IsSelfAdjointMap F₁)
    (h₂ : IsSelfAdjointMap F₂) (hF : F = F₁ + Complex.I • F₂) :
    hermitianPart F = F₁ ∧ imagHermitianPart F = F₂ := by
  have hsF : starConjMap F = F₁ - Complex.I • F₂ := by
    rw [hF, starConjMap_add, starConjMap_smul, (isSelfAdjointMap_iff_starConjMap_eq F₁).mp h₁,
      (isSelfAdjointMap_iff_starConjMap_eq F₂).mp h₂, Complex.star_def, Complex.conj_I, neg_smul,
      sub_eq_add_neg]
  constructor
  · rw [hermitianPart, hsF, hF]
    ext b
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply]
    have hsum : F₁ b + Complex.I • F₂ b + (F₁ b - Complex.I • F₂ b) = (2 : ℂ) • F₁ b := by
      rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]; abel
    rw [hsum, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  · rw [imagHermitianPart, antiHermitianPart, hsF, hF]
    ext b
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply]
    have hdiff : F₁ b + Complex.I • F₂ b - (F₁ b - Complex.I • F₂ b) = (2 * Complex.I) • F₂ b := by
      rw [show (2 * Complex.I : ℂ) = Complex.I + Complex.I by ring, add_smul]; abel
    rw [hdiff, smul_smul, smul_smul,
      show -Complex.I * (2 : ℂ)⁻¹ * (2 * Complex.I) = 1 by
        ring_nf; rw [Complex.I_sq]; norm_num, one_smul]

/-- Complex scaling law for `hermitianPart` and `imagHermitianPart`. -/
theorem hermitianPart_smul (z : ℂ) (F : B →ₗ[ℂ] A) :
    hermitianPart (z • F) =
        (z.re : ℂ) • hermitianPart F + ((-z.im : ℝ) : ℂ) • imagHermitianPart F ∧
      imagHermitianPart (z • F) =
        (z.im : ℂ) • hermitianPart F + (z.re : ℂ) • imagHermitianPart F := by
  refine hermitianPart_eq_of_decomp
    (((isSelfAdjointMap_hermitianPart F).smul_real z.re).add
      ((isSelfAdjointMap_imagHermitianPart F).smul_real (-z.im)))
    (((isSelfAdjointMap_hermitianPart F).smul_real z.im).add
      ((isSelfAdjointMap_imagHermitianPart F).smul_real z.re)) ?_
  conv_lhs => rw [eq_hermitianPart_add_I_smul_imagHermitianPart F, ← Complex.re_add_im z]
  ext b
  simp only [LinearMap.smul_apply, LinearMap.add_apply, smul_add, smul_smul, add_smul,
    Complex.ofReal_neg]
  have h1 : (z.re + (z.im : ℂ) * Complex.I) * Complex.I =
      -(z.im : ℂ) + Complex.I * (z.re : ℂ) := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [h1, add_smul, mul_comm (z.im : ℂ) Complex.I]
  abel

section ComplexBilinearExtension

variable (Φ₀ : SelfAdjointHom B A → SelfAdjointHom A ℂ → SelfAdjointHom (A ⊗[ℂ] B) ℂ)
  (haddL : ∀ F₁ F₂ ω, (Φ₀ ⟨F₁.1 + F₂.1, F₁.2.add F₂.2⟩ ω).1 = (Φ₀ F₁ ω).1 + (Φ₀ F₂ ω).1)
  (hsmulL : ∀ (r : ℝ) F ω,
    (Φ₀ ⟨(r : ℂ) • F.1, F.2.smul_real r⟩ ω).1 = (r : ℂ) • (Φ₀ F ω).1)
  (haddR : ∀ F ω₁ ω₂, (Φ₀ F ⟨ω₁.1 + ω₂.1, ω₁.2.add ω₂.2⟩).1 = (Φ₀ F ω₁).1 + (Φ₀ F ω₂).1)
  (hsmulR : ∀ (r : ℝ) F ω,
    (Φ₀ F ⟨(r : ℂ) • ω.1, ω.2.smul_real r⟩).1 = (r : ℂ) • (Φ₀ F ω).1)

/-- Every $\mathbb{R}$-bilinear operation $\Phi_0 : \mathrm{Hom}_{\mathrm{sa}}(\mathcal{B},
\mathcal{A}) \times \mathrm{Hom}_{\mathrm{sa}}(\mathcal{A}, \mathbb{C}) \to
\mathrm{Hom}_{\mathrm{sa}}(\mathcal{A} \otimes \mathcal{B}, \mathbb{C})$ extends to a
$\mathbb{C}$-bilinear operation on all linear maps via the Hermitian/anti-Hermitian splitting. -/
def complexBilinearExtend : (B →ₗ[ℂ] A) →ₗ[ℂ] (A →ₗ[ℂ] ℂ) →ₗ[ℂ] (A ⊗[ℂ] B →ₗ[ℂ] ℂ) :=
  let hF₁ : (B →ₗ[ℂ] A) → SelfAdjointHom B A := fun F ↦
    ⟨hermitianPart F, isSelfAdjointMap_hermitianPart F⟩
  let hF₂ : (B →ₗ[ℂ] A) → SelfAdjointHom B A := fun F ↦
    ⟨imagHermitianPart F, isSelfAdjointMap_imagHermitianPart F⟩
  let hω₁ : (A →ₗ[ℂ] ℂ) → SelfAdjointHom A ℂ := fun ω ↦
    ⟨hermitianPart ω, isSelfAdjointMap_hermitianPart ω⟩
  let hω₂ : (A →ₗ[ℂ] ℂ) → SelfAdjointHom A ℂ := fun ω ↦
    ⟨imagHermitianPart ω, isSelfAdjointMap_imagHermitianPart ω⟩
  let eval (F : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] ℂ) : A ⊗[ℂ] B →ₗ[ℂ] ℂ :=
    (Φ₀ (hF₁ F) (hω₁ ω)).1 - (Φ₀ (hF₂ F) (hω₂ ω)).1 +
      Complex.I • ((Φ₀ (hF₁ F) (hω₂ ω)).1 + (Φ₀ (hF₂ F) (hω₁ ω)).1)
  have hcombL : ∀ (a b : ℝ) (u v : SelfAdjointHom B A) (ω : SelfAdjointHom A ℂ),
      (Φ₀ ⟨(a : ℂ) • u.1 + (b : ℂ) • v.1, (u.2.smul_real a).add (v.2.smul_real b)⟩ ω).1 =
        (a : ℂ) • (Φ₀ u ω).1 + (b : ℂ) • (Φ₀ v ω).1 := fun a b u v ω ↦ by
    rw [haddL ⟨_, u.2.smul_real a⟩ ⟨_, v.2.smul_real b⟩ ω, hsmulL, hsmulL]
  have hcombR : ∀ (a b : ℝ) (F : SelfAdjointHom B A) (u v : SelfAdjointHom A ℂ),
      (Φ₀ F ⟨(a : ℂ) • u.1 + (b : ℂ) • v.1, (u.2.smul_real a).add (v.2.smul_real b)⟩).1 =
        (a : ℂ) • (Φ₀ F u).1 + (b : ℂ) • (Φ₀ F v).1 := fun a b F u v ↦ by
    rw [haddR F ⟨_, u.2.smul_real a⟩ ⟨_, v.2.smul_real b⟩, hsmulR, hsmulR]
  { toFun := fun F ↦
      { toFun := eval F
        map_add' := fun ω ξ ↦ by
          have hw₁ : hω₁ (ω + ξ) = ⟨(hω₁ ω).1 + (hω₁ ξ).1, (hω₁ ω).2.add (hω₁ ξ).2⟩ :=
            Subtype.ext (hermitianPart_add ω ξ)
          have hw₂ : hω₂ (ω + ξ) = ⟨(hω₂ ω).1 + (hω₂ ξ).1, (hω₂ ω).2.add (hω₂ ξ).2⟩ :=
            Subtype.ext (imagHermitianPart_add ω ξ)
          apply LinearMap.ext; intro x
          simp only [eval, hw₁, hw₂, haddR, LinearMap.add_apply, LinearMap.sub_apply,
            LinearMap.smul_apply, smul_eq_mul]
          ring
        map_smul' := fun z ω ↦ by
          obtain ⟨hr₁, hr₂⟩ := hermitianPart_smul z ω
          have hw₁ : hω₁ (z • ω) =
              ⟨(z.re : ℂ) • (hω₁ ω).1 + ((-z.im : ℝ) : ℂ) • (hω₂ ω).1,
                ((hω₁ ω).2.smul_real z.re).add ((hω₂ ω).2.smul_real (-z.im))⟩ := Subtype.ext hr₁
          have hw₂ : hω₂ (z • ω) =
              ⟨(z.im : ℂ) • (hω₁ ω).1 + (z.re : ℂ) • (hω₂ ω).1,
                ((hω₁ ω).2.smul_real z.im).add ((hω₂ ω).2.smul_real z.re)⟩ := Subtype.ext hr₂
          apply LinearMap.ext; intro x
          simp only [eval, hw₁, hw₂, hcombR, LinearMap.add_apply, LinearMap.sub_apply,
            LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul]
          simp only [Complex.ofReal_neg]
          conv_rhs => rw [← Complex.re_add_im z]
          ring_nf; rw [Complex.I_sq]; ring }
    map_add' := fun F G ↦ by
      apply LinearMap.ext; intro ω; apply LinearMap.ext; intro x
      have hf₁ : hF₁ (F + G) = ⟨(hF₁ F).1 + (hF₁ G).1, (hF₁ F).2.add (hF₁ G).2⟩ :=
        Subtype.ext (hermitianPart_add F G)
      have hf₂ : hF₂ (F + G) = ⟨(hF₂ F).1 + (hF₂ G).1, (hF₂ F).2.add (hF₂ G).2⟩ :=
        Subtype.ext (imagHermitianPart_add F G)
      simp only [LinearMap.coe_mk, AddHom.coe_mk, eval, hf₁, hf₂, haddL, LinearMap.add_apply,
        LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
    map_smul' := fun z F ↦ by
      apply LinearMap.ext; intro ω; apply LinearMap.ext; intro x
      obtain ⟨hr₁, hr₂⟩ := hermitianPart_smul z F
      have hf₁ : hF₁ (z • F) =
          ⟨(z.re : ℂ) • (hF₁ F).1 + ((-z.im : ℝ) : ℂ) • (hF₂ F).1,
            ((hF₁ F).2.smul_real z.re).add ((hF₂ F).2.smul_real (-z.im))⟩ := Subtype.ext hr₁
      have hf₂ : hF₂ (z • F) =
          ⟨(z.im : ℂ) • (hF₁ F).1 + (z.re : ℂ) • (hF₂ F).1,
            ((hF₁ F).2.smul_real z.im).add ((hF₂ F).2.smul_real z.re)⟩ := Subtype.ext hr₂
      simp only [LinearMap.coe_mk, AddHom.coe_mk, eval, hf₁, hf₂, hcombL,
        LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, RingHom.id_apply,
        smul_eq_mul]
      simp only [Complex.ofReal_neg]
      conv_rhs => rw [← Complex.re_add_im z]
      ring_nf; rw [Complex.I_sq]; ring }

/-- The complex-bilinear extension agrees with $\Phi_0$ on $\dagger$-preserving maps. -/
theorem complexBilinearExtend_apply_of_isSelfAdjointMap
    (F : SelfAdjointHom B A) (ω : SelfAdjointHom A ℂ) :
    complexBilinearExtend Φ₀ haddL hsmulL haddR hsmulR F.1 ω.1 = (Φ₀ F ω).1 := by
  have hF := hermitianPart_eq_of_decomp (F := F.1) F.2 isSelfAdjointMap_zero (by simp)
  have hω := hermitianPart_eq_of_decomp (F := ω.1) ω.2 isSelfAdjointMap_zero (by simp)
  have hzeroL : ∀ ξ, (Φ₀ ⟨0, isSelfAdjointMap_zero⟩ ξ).1 = 0 := fun ξ ↦ by
    have h0 : (⟨0, isSelfAdjointMap_zero⟩ : SelfAdjointHom B A) =
        ⟨((0 : ℝ) : ℂ) • F.1, F.2.smul_real 0⟩ := Subtype.ext (by simp)
    rw [h0, hsmulL, Complex.ofReal_zero, zero_smul]
  have hzeroR : ∀ G, (Φ₀ G ⟨0, isSelfAdjointMap_zero⟩).1 = 0 := fun G ↦ by
    have h0 : (⟨0, isSelfAdjointMap_zero⟩ : SelfAdjointHom A ℂ) =
        ⟨((0 : ℝ) : ℂ) • ω.1, ω.2.smul_real 0⟩ := Subtype.ext (by simp)
    rw [h0, hsmulR, Complex.ofReal_zero, zero_smul]
  have hF1 : (⟨hermitianPart F.1, isSelfAdjointMap_hermitianPart F.1⟩ : SelfAdjointHom B A) = F :=
    Subtype.ext hF.1
  have hF2 : (⟨imagHermitianPart F.1, isSelfAdjointMap_imagHermitianPart F.1⟩ :
      SelfAdjointHom B A) = ⟨0, isSelfAdjointMap_zero⟩ := Subtype.ext hF.2
  have hω1 : (⟨hermitianPart ω.1, isSelfAdjointMap_hermitianPart ω.1⟩ : SelfAdjointHom A ℂ) = ω :=
    Subtype.ext hω.1
  have hω2 : (⟨imagHermitianPart ω.1, isSelfAdjointMap_imagHermitianPart ω.1⟩ :
      SelfAdjointHom A ℂ) = ⟨0, isSelfAdjointMap_zero⟩ := Subtype.ext hω.2
  change (Φ₀ ⟨hermitianPart F.1, _⟩ ⟨hermitianPart ω.1, _⟩).1 -
      (Φ₀ ⟨imagHermitianPart F.1, _⟩ ⟨imagHermitianPart ω.1, _⟩).1 +
    Complex.I • ((Φ₀ ⟨hermitianPart F.1, _⟩ ⟨imagHermitianPart ω.1, _⟩).1 +
      (Φ₀ ⟨imagHermitianPart F.1, _⟩ ⟨hermitianPart ω.1, _⟩).1) = (Φ₀ F ω).1
  rw [hF1, hF2, hω1, hω2, hzeroL, hzeroR, hzeroL]; simp

/-- Uniqueness of the complex-bilinear extension: any $\mathbb{C}$-bilinear map agreeing with
$\Phi_0$ on $\mathrm{Hom}_{\mathrm{sa}}(\mathcal{B}, \mathcal{A}) \times
\mathrm{Hom}_{\mathrm{sa}}(\mathcal{A}, \mathbb{C})$ equals `complexBilinearExtend`. -/
theorem complexBilinearExtend_unique
    (Ψ : (B →ₗ[ℂ] A) →ₗ[ℂ] (A →ₗ[ℂ] ℂ) →ₗ[ℂ] (A ⊗[ℂ] B →ₗ[ℂ] ℂ))
    (hΨ : ∀ (F : SelfAdjointHom B A) (ω : SelfAdjointHom A ℂ), Ψ F.1 ω.1 = (Φ₀ F ω).1) :
    Ψ = complexBilinearExtend Φ₀ haddL hsmulL haddR hsmulR := by
  apply LinearMap.ext; intro F; apply LinearMap.ext; intro ω; apply LinearMap.ext; intro x
  conv_lhs =>
    rw [eq_hermitianPart_add_I_smul_imagHermitianPart F,
      eq_hermitianPart_add_I_smul_imagHermitianPart ω]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  rw [hΨ ⟨hermitianPart F, isSelfAdjointMap_hermitianPart F⟩
      ⟨hermitianPart ω, isSelfAdjointMap_hermitianPart ω⟩,
    hΨ ⟨hermitianPart F, isSelfAdjointMap_hermitianPart F⟩
      ⟨imagHermitianPart ω, isSelfAdjointMap_imagHermitianPart ω⟩,
    hΨ ⟨imagHermitianPart F, isSelfAdjointMap_imagHermitianPart F⟩
      ⟨hermitianPart ω, isSelfAdjointMap_hermitianPart ω⟩,
    hΨ ⟨imagHermitianPart F, isSelfAdjointMap_imagHermitianPart F⟩
      ⟨imagHermitianPart ω, isSelfAdjointMap_imagHermitianPart ω⟩]
  change _ = ((Φ₀ ⟨hermitianPart F, _⟩ ⟨hermitianPart ω, _⟩).1 -
      (Φ₀ ⟨imagHermitianPart F, _⟩ ⟨imagHermitianPart ω, _⟩).1 +
    Complex.I • ((Φ₀ ⟨hermitianPart F, _⟩ ⟨imagHermitianPart ω, _⟩).1 +
      (Φ₀ ⟨imagHermitianPart F, _⟩ ⟨hermitianPart ω, _⟩).1)) x
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  ring_nf; rw [Complex.I_sq]; ring

end ComplexBilinearExtension

end HermitianExtend

/-! ### The Jordan states over time function -/

section JordanStatesOverTime

variable {A B C : Type*}
  [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] [Ring C] [Algebra ℂ C]

/-- The Jordan states over time construction:
$F \star \omega := \frac{1}{2}(\omega \circ \mathrm{bloom}_F +
\omega \circ \overline{\mathrm{bloom}}_F)$. -/
def statesOverTimeStar (F : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] ℂ) : A ⊗[ℂ] B →ₗ[ℂ] ℂ :=
  (2 : ℂ)⁻¹ • (ω ∘ₗ bloom F + ω ∘ₗ swappedBloom F)

/-- Evaluating `statesOverTimeStar F ω` on a pure tensor $a \otimes b$ yields
$\frac{1}{2}(\omega(a F(b)) + \omega(F(b) a))$. -/
@[simp, grind =]
theorem statesOverTimeStar_tmul (F : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] ℂ) (a : A) (b : B) :
    statesOverTimeStar F ω (a ⊗ₜ[ℂ] b) = (2 : ℂ)⁻¹ * (ω (a * F b) + ω (F b * a)) := by rfl

/-- Additivity of `statesOverTimeStar` in the channel argument. -/
@[simp]
theorem statesOverTimeStar_add_left (F G : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] ℂ) :
    statesOverTimeStar (F + G) ω = statesOverTimeStar F ω + statesOverTimeStar G ω := by
  apply TensorProduct.ext'; intro a b
  simp only [statesOverTimeStar_tmul, LinearMap.add_apply, mul_add, add_mul, map_add]; ring

/-- Complex scalar homogeneity of `statesOverTimeStar` in the channel argument. -/
@[simp]
theorem statesOverTimeStar_smul_left (c : ℂ) (F : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] ℂ) :
    statesOverTimeStar (c • F) ω = c • statesOverTimeStar F ω := by
  apply TensorProduct.ext'; intro a b
  simp only [statesOverTimeStar_tmul, LinearMap.smul_apply, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc, map_smul, smul_eq_mul]; ring

/-- Additivity of `statesOverTimeStar` in the state/functional argument. -/
@[simp]
theorem statesOverTimeStar_add_right (F : B →ₗ[ℂ] A) (ω ξ : A →ₗ[ℂ] ℂ) :
    statesOverTimeStar F (ω + ξ) = statesOverTimeStar F ω + statesOverTimeStar F ξ := by
  apply TensorProduct.ext'; intro a b
  simp only [statesOverTimeStar_tmul, LinearMap.add_apply]; ring

/-- Complex scalar homogeneity of `statesOverTimeStar` in the state/functional argument. -/
@[simp]
theorem statesOverTimeStar_smul_right (c : ℂ) (F : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] ℂ) :
    statesOverTimeStar F (c • ω) = c • statesOverTimeStar F ω := by
  apply TensorProduct.ext'; intro a b
  simp only [statesOverTimeStar_tmul, LinearMap.smul_apply, smul_eq_mul]; ring

section
variable (A B)

/-- Complex-bilinear bundling of `statesOverTimeStar`. -/
def statesOverTimeBilinear :
    (B →ₗ[ℂ] A) →ₗ[ℂ] (A →ₗ[ℂ] ℂ) →ₗ[ℂ] (A ⊗[ℂ] B →ₗ[ℂ] ℂ) where
  toFun F :=
    { toFun := statesOverTimeStar F
      map_add' := statesOverTimeStar_add_right F
      map_smul' := fun c ω ↦ statesOverTimeStar_smul_right c F ω }
  map_add' F G := LinearMap.ext fun ω ↦ statesOverTimeStar_add_left F G ω
  map_smul' c F := LinearMap.ext fun ω ↦ statesOverTimeStar_smul_left c F ω

end

/-- Evaluating `statesOverTimeBilinear` gives `statesOverTimeStar`. -/
theorem statesOverTimeBilinear_apply (F : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] ℂ) :
    statesOverTimeBilinear A B F ω = statesOverTimeStar F ω := by rfl

/-! #### Star-conjugation and density properties of `statesOverTimeStar` -/

/-- First star-conjugation identity: for $\dagger$-preserving $F$ and $\omega$,
$(\omega \circ \mathrm{bloom}_F)(x^\dagger) =
(\omega \circ \overline{\mathrm{bloom}}_F(x))^\dagger$. -/
theorem comp_bloom_star [StarRing A] [StarModule ℂ A] [StarRing B] [StarModule ℂ B]
    {F : B →ₗ[ℂ] A} {ω : A →ₗ[ℂ] ℂ} (hF : IsSelfAdjointMap F) (hω : IsSelfAdjointMap ω)
    (x : A ⊗[ℂ] B) :
    ω (bloom F (star x)) = star (ω (swappedBloom F x)) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    rw [TensorProduct.star_tmul, bloom_tmul, hF b, ← star_mul, hω (F b * a), swappedBloom_tmul]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [star_add, map_add, map_add, map_add, map_add, star_add, hx₁, hx₂]

/-- Second star-conjugation identity: for $\dagger$-preserving $F$ and $\omega$,
$(\omega \circ \overline{\mathrm{bloom}}_F)(x^\dagger) =
(\omega \circ \mathrm{bloom}_F(x))^\dagger$. -/
theorem comp_swappedBloom_star [StarRing A] [StarModule ℂ A] [StarRing B] [StarModule ℂ B]
    {F : B →ₗ[ℂ] A} {ω : A →ₗ[ℂ] ℂ} (hF : IsSelfAdjointMap F) (hω : IsSelfAdjointMap ω)
    (x : A ⊗[ℂ] B) :
    ω (swappedBloom F (star x)) = star (ω (bloom F x)) := by
  simpa only [star_star] using (congrArg star (comp_bloom_star hF hω (star x))).symm

/-- Density star-conjugation identity:
$\mathscr{D}[\omega \circ \mathrm{bloom}_F]^\dagger =
\mathscr{D}[\omega \circ \overline{\mathrm{bloom}}_F]$ for $\dagger$-preserving $F$ and
$\omega$. -/
theorem star_functionalDensity_comp_bloom [StarRing A] [StarModule ℂ A] [FiniteDimCStarAlg A]
    [StarRing B] [StarModule ℂ B] [FiniteDimCStarAlg B]
    {F : B →ₗ[ℂ] A} {ω : A →ₗ[ℂ] ℂ} (hF : IsSelfAdjointMap F) (hω : IsSelfAdjointMap ω) :
    star (functionalDensity (ω ∘ₗ bloom F)) = functionalDensity (ω ∘ₗ swappedBloom F) := by
  rw [functionalDensity_comp_bloom, functionalDensity_comp_swappedBloom, star_mul,
    TensorProduct.star_tmul, star_one,
    (isSelfAdjointMap_iff_isSelfAdjoint_functionalDensity ω).mp hω,
    isSelfAdjoint_channelDensity_of_isSelfAdjointMap hF]

/-- `statesOverTimeStar F ω` is $\dagger$-preserving whenever $F$ and $\omega$ are
$\dagger$-preserving. -/
theorem isSelfAdjointMap_statesOverTimeStar [StarRing A] [StarModule ℂ A]
    [StarRing B] [StarModule ℂ B]
    {F : B →ₗ[ℂ] A} {ω : A →ₗ[ℂ] ℂ} (hF : IsSelfAdjointMap F) (hω : IsSelfAdjointMap ω) :
    IsSelfAdjointMap (statesOverTimeStar F ω) := fun x ↦ by
  simp only [statesOverTimeStar, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.comp_apply, smul_eq_mul, comp_bloom_star hF hω x, comp_swappedBloom_star hF hω x,
    star_mul', star_add, add_comm]
  congr 1; simp

/-- `statesOverTimeStar F ω` is unital whenever $F$ and $\omega$ are unital. -/
theorem isUnitalMap_statesOverTimeStar {F : B →ₗ[ℂ] A} {ω : A →ₗ[ℂ] ℂ}
    (hF : IsUnitalMap F) (hω : IsUnitalMap ω) : IsUnitalMap (statesOverTimeStar F ω) := by
  rw [isUnitalMap_iff] at hF hω ⊢
  change statesOverTimeStar F ω (1 ⊗ₜ[ℂ] 1) = 1
  rw [statesOverTimeStar_tmul, hF, mul_one, hω]; norm_num

/-- Density formula for `statesOverTimeStar`: for arbitrary linear maps $F$ and $\omega$,
$\mathscr{D}[F \star \omega] =
\frac{1}{2}(\mathscr{D}[F](\mathscr{D}[\omega] \otimes 1_{\mathcal{B}}) +
(\mathscr{D}[\omega] \otimes 1_{\mathcal{B}})\mathscr{D}[F])$. -/
theorem functionalDensity_statesOverTimeStar [StarRing A] [StarModule ℂ A] [FiniteDimCStarAlg A]
    [StarRing B] [StarModule ℂ B] [FiniteDimCStarAlg B]
    (F : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] ℂ) :
    functionalDensity (statesOverTimeStar F ω) =
      (2 : ℂ)⁻¹ • (channelDensity F * (functionalDensity ω ⊗ₜ[ℂ] 1) +
        (functionalDensity ω ⊗ₜ[ℂ] 1) * channelDensity F) := by
  rw [statesOverTimeStar, functionalDensity_smul, functionalDensity_add,
    functionalDensity_comp_bloom, functionalDensity_comp_swappedBloom]

/-- Jordan-product reformulation of `functionalDensity_statesOverTimeStar`. -/
theorem functionalDensity_statesOverTimeStar_eq_jordanProd
    [StarRing A] [StarModule ℂ A] [FiniteDimCStarAlg A]
    [StarRing B] [StarModule ℂ B] [FiniteDimCStarAlg B]
    (F : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] ℂ) :
    functionalDensity (statesOverTimeStar F ω) =
      jordanProd (channelDensity F) (functionalDensity ω ⊗ₜ[ℂ] 1) := by
  exact functionalDensity_statesOverTimeStar F ω

/-! #### Marginals -/

/-- Left marginal of $\omega \circ \mathrm{bloom}_F$ for unital $F$. -/
theorem comp_bloom_comp_includeLeftMap {F : B →ₗ[ℂ] A} (hF : IsUnitalMap F) (ω : A →ₗ[ℂ] ℂ) :
    (ω ∘ₗ bloom F) ∘ₗ includeLeftMap A B = ω := by
  rw [LinearMap.comp_assoc, bloom_comp_includeLeftMap hF, LinearMap.comp_id]

/-- Left marginal of $\omega \circ \overline{\mathrm{bloom}}_F$ for unital $F$. -/
theorem comp_swappedBloom_comp_includeLeftMap {F : B →ₗ[ℂ] A} (hF : IsUnitalMap F)
    (ω : A →ₗ[ℂ] ℂ) : (ω ∘ₗ swappedBloom F) ∘ₗ includeLeftMap A B = ω := by
  rw [LinearMap.comp_assoc, swappedBloom_comp_includeLeftMap hF, LinearMap.comp_id]

/-- Right marginal of $\omega \circ \mathrm{bloom}_F$. -/
@[simp]
theorem comp_bloom_comp_includeRightMap (F : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] ℂ) :
    (ω ∘ₗ bloom F) ∘ₗ includeRightMap A B = ω ∘ₗ F := by
  rw [LinearMap.comp_assoc, bloom_comp_includeRightMap]

/-- Right marginal of $\omega \circ \overline{\mathrm{bloom}}_F$. -/
@[simp]
theorem comp_swappedBloom_comp_includeRightMap (F : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] ℂ) :
    (ω ∘ₗ swappedBloom F) ∘ₗ includeRightMap A B = ω ∘ₗ F := by
  rw [LinearMap.comp_assoc, swappedBloom_comp_includeRightMap]

/-- Left marginal preservation for `statesOverTimeStar`:
$(F \star \omega) \circ i_{\mathcal{A}} = \omega$ for unital $F$. -/
theorem statesOverTimeStar_comp_includeLeftMap {F : B →ₗ[ℂ] A} (hF : IsUnitalMap F)
    (ω : A →ₗ[ℂ] ℂ) : statesOverTimeStar F ω ∘ₗ includeLeftMap A B = ω := by
  ext a
  have h1 : F 1 = 1 := hF
  simp only [LinearMap.comp_apply, includeLeftMap_apply, statesOverTimeStar_tmul, h1, mul_one,
    one_mul]; ring

/-- Right marginal preservation for `statesOverTimeStar`:
$(F \star \omega) \circ i_{\mathcal{B}} = \omega \circ F$ (valid for all linear $F$). -/
@[simp]
theorem statesOverTimeStar_comp_includeRightMap (F : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] ℂ) :
    statesOverTimeStar F ω ∘ₗ includeRightMap A B = ω ∘ₗ F := by
  ext b
  simp only [LinearMap.comp_apply, includeRightMap_apply, statesOverTimeStar_tmul, one_mul,
    mul_one]; ring

/-! #### Classical limit, associativity, and main theorem -/

/-- Preservation of the classical limit for `statesOverTimeStar`. -/
theorem statesOverTimeStar_eq_comp_bloom_of_isEffectivelyClassical
    [StarRing A] [StarModule ℂ A] [FiniteDimCStarAlg A] [StarRing B] [StarModule ℂ B]
    {F : B →ₗ[ℂ] A} {ω : A →ₗ[ℂ] ℂ} (h : IsEffectivelyClassical F ω) :
    statesOverTimeStar F ω = ω ∘ₗ bloom F := by
  rw [statesOverTimeStar, comp_swappedBloom_eq_comp_bloom_of_isEffectivelyClassical h]
  apply LinearMap.ext; intro x
  simp only [LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]; ring

/-- Evaluating `bloom (shriekTensorMap A G)` on $((a \otimes b) \otimes c)$ yields
$a \otimes (b \cdot G(c))$. -/
theorem bloom_shriekTensorMap_tmul (G : C →ₗ[ℂ] B) (a : A) (b : B) (c : C) :
    bloom (shriekTensorMap A G) ((a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] c) = a ⊗ₜ[ℂ] (b * G c) := by
  rw [bloom_tmul, shriekTensorMap_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one]

/-- Evaluating `swappedBloom (shriekTensorMap A G)` on $((a \otimes b) \otimes c)$ yields
$a \otimes (G(c) \cdot b)$. -/
theorem swappedBloom_shriekTensorMap_tmul (G : C →ₗ[ℂ] B) (a : A) (b : B) (c : C) :
    swappedBloom (shriekTensorMap A G) ((a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] c) = a ⊗ₜ[ℂ] (G c * b) := by
  rw [swappedBloom_tmul, shriekTensorMap_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- Key intermediate step in the associativity proof for `statesOverTimeStar`:
$\mathscr{S}_{\mathcal{A}, \mathcal{B}\otimes\mathcal{C}}^{-1}[(\mathrm{!}_{\mathcal{A}}
\otimes G) \star \mathscr{S}_{\mathcal{A},\mathcal{B}}[F]] =
\frac{1}{2}(F \circ \mathrm{bloom}_G + F \circ \overline{\mathrm{bloom}}_G)$. -/
theorem channelStateEquiv_symm_statesOverTimeStar_channelState
    [StarRing A] [StarModule ℂ A] [FiniteDimCStarAlg A]
    (G : C →ₗ[ℂ] B) (F : B →ₗ[ℂ] A) :
    (channelStateEquiv A (B ⊗[ℂ] C)).symm
        (statesOverTimeStar (shriekTensorMap A G) (channelStateEquiv A B F) ∘ₗ
          (TensorProduct.assoc ℂ A B C).symm.toLinearMap) =
      (2 : ℂ)⁻¹ • (F ∘ₗ bloom G + F ∘ₗ swappedBloom G) := by
  apply (channelStateEquiv A (B ⊗[ℂ] C)).injective
  rw [LinearEquiv.apply_symm_apply]
  apply TensorProduct.ext'; intro a bc
  induction bc using TensorProduct.inductionOn with
  | tmul b c =>
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.assoc_symm_tmul,
      statesOverTimeStar, LinearMap.smul_apply, LinearMap.add_apply, channelStateEquiv_apply,
      channelState_tmul, bloom_tmul, swappedBloom_tmul, shriekTensorMap_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, smul_eq_mul, mul_add, map_smul,
      map_add]
  | add x₁ x₂ hx₁ hx₂ => rw [TensorProduct.tmul_add, map_add, map_add, hx₁, hx₂]

/-- Compositionality/associativity for `statesOverTimeStar`: holds for all linear maps
$G, F, \omega$ without needing unitality. -/
theorem statesOverTimeStar_assoc
    [StarRing A] [StarModule ℂ A] [FiniteDimCStarAlg A]
    (G : C →ₗ[ℂ] B) (F : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] ℂ) :
    statesOverTimeStar (shriekTensorMap A G) (statesOverTimeStar F ω) =
      statesOverTimeStar
        ((channelStateEquiv A (B ⊗[ℂ] C)).symm
          (statesOverTimeStar (shriekTensorMap A G) (channelStateEquiv A B F) ∘ₗ
            (TensorProduct.assoc ℂ A B C).symm.toLinearMap)) ω ∘ₗ
        (TensorProduct.assoc ℂ A B C).toLinearMap := by
  rw [channelStateEquiv_symm_statesOverTimeStar_channelState G F]
  apply TensorProduct.ext'; intro ab c
  induction ab using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [statesOverTimeStar, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      TensorProduct.assoc_tmul, LinearMap.smul_apply, LinearMap.add_apply, bloom_tmul,
      swappedBloom_tmul, shriekTensorMap_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul, smul_eq_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_add, add_mul,
      map_smul, map_add]
    ring
  | add x₁ x₂ hx₁ hx₂ => rw [TensorProduct.add_tmul, map_add, map_add, hx₁, hx₂]

end JordanStatesOverTime

/-- The Jordan states over time operation packaged as a `StatesOverTimeFamily.{u}`. -/
abbrev statesOverTimeStarFamily.{u} : StatesOverTimeFamily.{u} :=
  fun {A B} _ _ _ _ _ _ _ _ _ _ ↦ statesOverTimeStar (A := A) (B := B)

/-- The associativity diagram for `statesOverTimeStar` commutes for all linear maps
$(G, F, \omega)$. -/
theorem statesOverTimeStar_assocDiagram_comm.{u}
    {A B C : Type u}
    [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A]
    [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] [FiniteDimCStarAlg B]
    [Ring C] [StarRing C] [Algebra ℂ C] [StarModule ℂ C] [FiniteDimCStarAlg C]
    (G : C →ₗ[ℂ] B) (F : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] ℂ) :
    assocDiagramLeftPath statesOverTimeStarFamily (G, F, ω) =
      assocDiagramRightPath statesOverTimeStarFamily (G, F, ω) := by
  exact statesOverTimeStar_assoc G F ω

/-- The Jordan-product family `statesOverTimeStar` sending
$(F, \omega) \mapsto \frac{1}{2}(\omega \circ \mathrm{bloom}_F +
\omega \circ \overline{\mathrm{bloom}}_F)$ is a states over time function. -/
theorem statesOverTimeStar_isStatesOverTimeFn.{u} :
    IsStatesOverTimeFn.{u} statesOverTimeStarFamily where
  map_selfAdjoint hF hω := isSelfAdjointMap_statesOverTimeStar hF hω
  map_unital hF hω := isUnitalMap_statesOverTimeStar hF hω
  convex_left _ _ _ F G ω := by
    dsimp only [statesOverTimeStarFamily]
    rw [statesOverTimeStar_add_left, statesOverTimeStar_smul_left, statesOverTimeStar_smul_left]
  convex_right _ _ _ F ω ξ := by
    dsimp only [statesOverTimeStarFamily]
    rw [statesOverTimeStar_add_right, statesOverTimeStar_smul_right, statesOverTimeStar_smul_right]
  classical_limit h := statesOverTimeStar_eq_comp_bloom_of_isEffectivelyClassical h
  marginal_left ω hF := statesOverTimeStar_comp_includeLeftMap hF ω
  marginal_right ω _ := statesOverTimeStar_comp_includeRightMap _ ω
  assoc _ _ _ := statesOverTimeStar_assoc _ _ _

/-! ### Schrödinger CPTP picture on matrix algebras -/

section SchrodingerDefs

variable {m n : Type*} [Fintype m] [DecidableEq m]

/-- The Jamiołkowski/Choi matrix $\mathscr{C}[\varphi] := \sum_{i,j} E_{ij}^{(m)} \otimes
\varphi(E_{ji}^{(m)}) \in \mathbb{M}_m(\mathbb{C}) \otimes \mathbb{M}_n(\mathbb{C})$ associated
with a linear map $\varphi : \mathbb{M}_m(\mathbb{C}) \to \mathbb{M}_n(\mathbb{C})$. -/
def schrodingerChoi (φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    Matrix m m ℂ ⊗[ℂ] Matrix n n ℂ :=
  ∑ i : m, ∑ j : m, Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] φ (Matrix.single j i (1 : ℂ))

/-- The Schrödinger-picture Jordan states over time operation
$\varphi \star \rho := \frac{1}{2}(\mathscr{C}[\varphi](\rho \otimes \mathds{1}_n) +
(\rho \otimes \mathds{1}_n)\mathscr{C}[\varphi])$. -/
def schrodingerStar [Fintype n] [DecidableEq n]
    (φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (ρ : Matrix m m ℂ) :
    Matrix m m ℂ ⊗[ℂ] Matrix n n ℂ :=
  (2 : ℂ)⁻¹ • (schrodingerChoi φ * (ρ ⊗ₜ[ℂ] 1) + (ρ ⊗ₜ[ℂ] 1) * schrodingerChoi φ)

/-- `schrodingerStar φ ρ` is the symmetric Jordan product of `schrodingerChoi φ` and
$\rho \otimes \mathds{1}_n$. -/
theorem schrodingerStar_eq_jordanProd [Fintype n] [DecidableEq n]
    (φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (ρ : Matrix m m ℂ) :
    schrodingerStar φ ρ = jordanProd (schrodingerChoi φ) (ρ ⊗ₜ[ℂ] 1) := by rfl

/-- The Schrödinger Choi matrix $\mathscr{C}[\varphi]$ is self-adjoint if and only if $\varphi$ is
$\dagger$-preserving. -/
theorem isSelfAdjoint_schrodingerChoi_iff (φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsSelfAdjoint (schrodingerChoi φ) ↔ IsSelfAdjointMap φ := by
  have hstar : star (schrodingerChoi φ) =
      ∑ i : m, ∑ j : m,
        Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] star (φ (Matrix.single i j (1 : ℂ))) := by
    rw [schrodingerChoi, star_sum]
    simp_rw [star_sum, TensorProduct.star_tmul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change (Matrix.single j i (1 : ℂ))ᴴ ⊗ₜ[ℂ] star (φ (Matrix.single i j (1 : ℂ))) = _
    rw [Matrix.conjTranspose_single, star_one]
  constructor
  · intro h M
    let proj : m → m → Matrix m m ℂ ⊗[ℂ] Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ := fun i j ↦
      (TensorProduct.lid ℂ (Matrix n n ℂ)).toLinearMap ∘ₗ
        TensorProduct.map (algTrace ∘ₗ LinearMap.mulRight ℂ (Matrix.single j i (1 : ℂ)))
          LinearMap.id
    have hproj : ∀ (i j : m) (f : m → m → Matrix n n ℂ),
        proj i j (∑ r : m, ∑ s : m, Matrix.single r s (1 : ℂ) ⊗ₜ[ℂ] f r s) = f i j := by
      intro i j f
      simp only [proj, map_sum, LinearMap.comp_apply, TensorProduct.map_tmul,
        LinearMap.mulRight_apply, LinearMap.id_apply, algTrace_matrix_apply,
        LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · have hct : Matrix.single i j (1 : ℂ) = (Matrix.single j i (1 : ℂ))ᴴ := by
            rw [Matrix.conjTranspose_single, star_one]
          rw [hct, trace_conjTranspose_single_mul_single (j, i) (j, i)]; simp
        · intro s _ hsj
          have hct : Matrix.single i s (1 : ℂ) = (Matrix.single s i (1 : ℂ))ᴴ := by
            rw [Matrix.conjTranspose_single, star_one]
          have hne : (s, i) ≠ (j, i) := fun h' ↦ hsj (congrArg Prod.fst h')
          rw [hct, trace_conjTranspose_single_mul_single (s, i) (j, i),
            ite_eq_right_iff.mpr fun h' ↦ False.elim (hne h'), zero_smul]
        · intro hj; exact False.elim (hj (Finset.mem_univ j))
      · intro r _ hri
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hct : Matrix.single r s (1 : ℂ) = (Matrix.single s r (1 : ℂ))ᴴ := by
          rw [Matrix.conjTranspose_single, star_one]
        have hne : (s, r) ≠ (j, i) := fun h' ↦ hri (congrArg Prod.snd h')
        rw [hct, trace_conjTranspose_single_mul_single (s, r) (j, i),
          ite_eq_right_iff.mpr fun h' ↦ False.elim (hne h'), zero_smul]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    have hbasis : ∀ i j : m,
        φ (Matrix.single j i (1 : ℂ)) = star (φ (Matrix.single i j (1 : ℂ))) := fun i j ↦ by
      have heq := congrArg (proj i j) h
      rw [hstar, schrodingerChoi, hproj, hproj] at heq
      exact heq.symm
    conv_lhs => rw [Matrix.matrix_eq_sum_single M]
    conv_rhs => rw [Matrix.matrix_eq_sum_single M]
    rw [star_sum, map_sum, map_sum, star_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [star_sum, map_sum, map_sum, star_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsm : Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : ℂ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [hsm, star_smul, map_smul, map_smul, star_smul]
    congr 1
    change φ (Matrix.single i j (1 : ℂ))ᴴ = star (φ (Matrix.single i j (1 : ℂ)))
    rw [Matrix.conjTranspose_single, star_one, hbasis i j]
  · intro hφ
    rw [IsSelfAdjoint, hstar, schrodingerChoi]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [← hφ]
    change φ (Matrix.single i j (1 : ℂ))ᴴ = φ (Matrix.single j i (1 : ℂ))
    rw [Matrix.conjTranspose_single, star_one]

end SchrodingerDefs

section SchrodingerPicture

variable {m n p : Type*}
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]

/-- For a $\dagger$-preserving map $F : \mathbb{M}_n(\mathbb{C}) \to \mathbb{M}_m(\mathbb{C})$,
the Schrödinger Choi matrix $\mathscr{C}[F^*]$ coincides with the channel density
$\mathscr{D}[F]$. -/
theorem schrodingerChoi_hsAdjoint {F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ}
    (hF : IsSelfAdjointMap F) : schrodingerChoi (hsAdjoint F) = channelDensity F := by
  exact (channelDensity_matrix_of_isSelfAdjointMap hF).symm

/-- For a $\dagger$-preserving map $\varphi : \mathbb{M}_m(\mathbb{C}) \to
\mathbb{M}_n(\mathbb{C})$, $\mathscr{C}[\varphi] = \mathscr{D}[\varphi^*]$. -/
theorem schrodingerChoi_eq_channelDensity_hsAdjoint {φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hφ : IsSelfAdjointMap φ) : schrodingerChoi φ = channelDensity (hsAdjoint φ) := by
  have h1 := schrodingerChoi_hsAdjoint (F := hsAdjoint φ) hφ.hsAdjoint
  rwa [hsAdjoint_hsAdjoint] at h1

/-- On matrix algebras, the functional density of $F \star \omega$ coincides with the
Schrödinger-picture Jordan product $F^* \star \mathscr{D}[\omega]$ for $\dagger$-preserving $F$.
-/
theorem functionalDensity_statesOverTimeStar_matrix {F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ}
    (hF : IsSelfAdjointMap F) (ω : Matrix m m ℂ →ₗ[ℂ] ℂ) :
    functionalDensity (statesOverTimeStar F ω) =
      schrodingerStar (hsAdjoint F) (functionalDensity ω) := by
  rw [functionalDensity_statesOverTimeStar, ← schrodingerChoi_hsAdjoint hF, schrodingerStar]

/-- Hermiticity in the Schrödinger picture: `schrodingerStar φ ρ` is self-adjoint whenever $\varphi$
is $\dagger$-preserving and $\rho$ is self-adjoint. -/
theorem isSelfAdjoint_schrodingerStar {φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} {ρ : Matrix m m ℂ}
    (hφ : IsSelfAdjointMap φ) (hρ : IsSelfAdjoint ρ) :
    IsSelfAdjoint (schrodingerStar φ ρ) := by
  rw [schrodingerStar_eq_jordanProd]
  refine IsSelfAdjoint.jordanProd ((isSelfAdjoint_schrodingerChoi_iff φ).mpr hφ) ?_
  rw [IsSelfAdjoint, TensorProduct.star_tmul, star_one, hρ]

/-- Trace preservation in the Schrödinger picture: if $\varphi$ is trace-preserving, then
$\mathrm{tr}(\varphi \star \rho) = \mathrm{tr}(\rho)$. -/
theorem algTrace_schrodingerStar_of_isTracePreservingMap {φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hφ : IsTracePreservingMap φ) (ρ : Matrix m m ℂ) :
    algTrace (schrodingerStar φ ρ) = algTrace ρ := by
  have hhalf : algTrace (schrodingerChoi φ * (ρ ⊗ₜ[ℂ] 1)) = algTrace ρ := by
    rw [schrodingerChoi, Finset.sum_mul, map_sum, algTrace_matrix_apply, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul, map_sum, Finset.sum_eq_single i]
    · rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, algTrace_tmul, hφ, algTrace_matrix_apply,
        algTrace_matrix_apply]
      have hct : Matrix.single i i (1 : ℂ) = (Matrix.single i i (1 : ℂ))ᴴ := by
        rw [Matrix.conjTranspose_single, star_one]
      have htr1 : (Matrix.single i i (1 : ℂ)).trace = 1 := by
        rw [Matrix.trace, Matrix.diag_single_same]; simp
      rw [hct, trace_conjTranspose_single_mul, ← hct, htr1, mul_one, Matrix.diag_apply]
    · intro j _ hji
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, algTrace_tmul, hφ, algTrace_matrix_apply,
        algTrace_matrix_apply]
      have htr0 : (Matrix.single j i (1 : ℂ)).trace = 0 := by
        rw [Matrix.trace, Matrix.diag_single_of_ne j i 1 hji]; simp
      rw [htr0, mul_zero]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  rw [schrodingerStar, map_smul, map_add, algTrace_mul_comm (ρ ⊗ₜ[ℂ] 1), hhalf, smul_eq_mul]; ring

/-- Channel density of $\mathrm{!}_{\mathcal{A}} \otimes G$: it equals
$1_{\mathcal{A}} \otimes \mathscr{D}[G]$ transported across the tensor associator. -/
theorem channelDensity_shriekTensorMap {A B C : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A]
    [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] [FiniteDimCStarAlg B]
    [Ring C] [StarRing C] [Algebra ℂ C] [StarModule ℂ C] [FiniteDimCStarAlg C]
    (G : C →ₗ[ℂ] B) :
    channelDensity (shriekTensorMap A G) =
      (tensorAssocStarAlgEquiv A B C).symm ((1 : A) ⊗ₜ[ℂ] channelDensity G) := by
  symm
  rw [eq_channelDensity_iff]
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul ab c =>
    induction ab using TensorProduct.inductionOn with
    | tmul a b =>
      rw [← algTrace_tensorAssocStarAlgEquiv, map_mul,
        (tensorAssocStarAlgEquiv A B C).apply_symm_apply, tensorAssocStarAlgEquiv_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, algTrace_tmul,
        algTrace_channelDensity_mul, channelState_tmul, channelState_tmul, shriekTensorMap_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, algTrace_tmul]
    | add x₁ x₂ hx₁ hx₂ => rw [TensorProduct.add_tmul, mul_add, map_add, map_add, hx₁, hx₂]
  | add x₁ x₂ hx₁ hx₂ => rw [mul_add, map_add, map_add, hx₁, hx₂]

/-- Commutativity $[\widetilde{\mathscr{C}}[\psi], \widetilde{\rho}] = 0$:
$1_{\mathcal{A}} \otimes \mathscr{C}[\psi]$ commutes with
$\rho \otimes 1_{\mathcal{B}} \otimes 1_{\mathcal{C}}$. -/
theorem commute_one_tmul_schrodingerChoi_rho (ψ : Matrix n n ℂ →ₗ[ℂ] Matrix p p ℂ)
    (ρ : Matrix m m ℂ) :
    Commute ((1 : Matrix m m ℂ) ⊗ₜ[ℂ] schrodingerChoi ψ)
      (ρ ⊗ₜ[ℂ] ((1 : Matrix n n ℂ) ⊗ₜ[ℂ] (1 : Matrix p p ℂ))) := by
  rw [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    show ((1 : Matrix n n ℂ) ⊗ₜ[ℂ] (1 : Matrix p p ℂ)) = 1 from Algebra.TensorProduct.one_def.symm,
    mul_one, one_mul]

/-- Three-step associativity in the Schrödinger CPTP picture:
$\widetilde{\mathscr{C}}[\psi] \star (\widetilde{\mathscr{C}}[\varphi] \star \widetilde{\rho}) =
(\widetilde{\mathscr{C}}[\psi] \star \widetilde{\mathscr{C}}[\varphi]) \star \widetilde{\rho}$. -/
theorem schrodingerStar_assoc (φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (ψ : Matrix n n ℂ →ₗ[ℂ] Matrix p p ℂ) (ρ : Matrix m m ℂ) :
    let cPsi := (1 : Matrix m m ℂ) ⊗ₜ[ℂ] schrodingerChoi ψ
    let cPhi := tensorAssocStarAlgEquiv (Matrix m m ℂ) (Matrix n n ℂ) (Matrix p p ℂ)
      (schrodingerChoi φ ⊗ₜ[ℂ] (1 : Matrix p p ℂ))
    let rhoTilde := ρ ⊗ₜ[ℂ] ((1 : Matrix n n ℂ) ⊗ₜ[ℂ] (1 : Matrix p p ℂ))
    jordanProd cPsi (jordanProd cPhi rhoTilde) = jordanProd (jordanProd cPsi cPhi) rhoTilde :=
  jordanProd_assoc_of_commute (commute_one_tmul_schrodingerChoi_rho ψ ρ)

/-- Exact correspondence between the 3-step Heisenberg state over time and the Schrödinger-picture
nested Jordan products. -/
theorem tensorAssocStarAlgEquiv_functionalDensity_threeStep
    {F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} {G : Matrix p p ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hF : IsSelfAdjointMap F) (hG : IsSelfAdjointMap G) (ω : Matrix m m ℂ →ₗ[ℂ] ℂ) :
    let e := tensorAssocStarAlgEquiv (Matrix m m ℂ) (Matrix n n ℂ) (Matrix p p ℂ)
    let cPsi := (1 : Matrix m m ℂ) ⊗ₜ[ℂ] schrodingerChoi (hsAdjoint G)
    let cPhi := e (schrodingerChoi (hsAdjoint F) ⊗ₜ[ℂ] (1 : Matrix p p ℂ))
    let rhoTilde := functionalDensity ω ⊗ₜ[ℂ] ((1 : Matrix n n ℂ) ⊗ₜ[ℂ] (1 : Matrix p p ℂ))
    e (functionalDensity (statesOverTimeStar (shriekTensorMap (Matrix m m ℂ) G)
        (statesOverTimeStar F ω))) = jordanProd cPsi (jordanProd cPhi rhoTilde) ∧
      functionalDensity (statesOverTimeStar
        ((channelStateEquiv (Matrix m m ℂ) (Matrix n n ℂ ⊗[ℂ] Matrix p p ℂ)).symm
          (statesOverTimeStar (shriekTensorMap (Matrix m m ℂ) G)
            (channelStateEquiv (Matrix m m ℂ) (Matrix n n ℂ) F) ∘ₗ
            (TensorProduct.assoc ℂ (Matrix m m ℂ) (Matrix n n ℂ)
              (Matrix p p ℂ)).symm.toLinearMap)) ω) =
        jordanProd (jordanProd cPsi cPhi) rhoTilde := by
  intro e cPsi cPhi rhoTilde
  have he_jordan : ∀ x y, e (jordanProd x y) = jordanProd (e x) (e y) := fun x y ↦ by
    simp [jordanProd]
  have h1 : e (channelDensity (shriekTensorMap (Matrix m m ℂ) G)) = cPsi := by
    dsimp only [cPsi]
    rw [channelDensity_shriekTensorMap, e.apply_symm_apply, schrodingerChoi_hsAdjoint hG]
  have h2 : e ((functionalDensity ω ⊗ₜ[ℂ] (1 : Matrix n n ℂ)) ⊗ₜ[ℂ] (1 : Matrix p p ℂ)) =
      rhoTilde := rfl
  have h3 : e (channelDensity F ⊗ₜ[ℂ] (1 : Matrix p p ℂ)) = cPhi := by
    dsimp only [cPhi]
    rw [schrodingerChoi_hsAdjoint hF]
  constructor
  · rw [functionalDensity_statesOverTimeStar_eq_jordanProd, he_jordan, h1,
      functionalDensity_statesOverTimeStar_eq_jordanProd]
    have hmul : ∀ u v : Matrix m m ℂ ⊗[ℂ] Matrix n n ℂ,
        (u * v) ⊗ₜ[ℂ] (1 : Matrix p p ℂ) =
          (u ⊗ₜ[ℂ] (1 : Matrix p p ℂ)) * (v ⊗ₜ[ℂ] (1 : Matrix p p ℂ)) := fun u v ↦ by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    have htmul : e (jordanProd (channelDensity F) (functionalDensity ω ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ]
        (1 : Matrix p p ℂ)) = jordanProd cPhi rhoTilde := by
      rw [jordanProd, ← TensorProduct.smul_tmul', TensorProduct.add_tmul, map_smul, map_add,
        hmul, hmul, map_mul, map_mul, h3, h2, jordanProd]
    rw [htmul]
  · rw [functionalDensity_statesOverTimeStar_eq_jordanProd,
      channelDensity_eq_functionalDensity_channelState, channelState_channelStateEquiv_symm,
      functionalDensity_comp_assoc_symm, functionalDensity_statesOverTimeStar_eq_jordanProd,
      he_jordan, h1, channelStateEquiv_apply, ← channelDensity_eq_functionalDensity_channelState,
      h3, show (1 : Matrix n n ℂ ⊗[ℂ] Matrix p p ℂ) = 1 ⊗ₜ[ℂ] 1 from Algebra.TensorProduct.one_def]

end SchrodingerPicture

end Papers.arxiv_2202_03607
