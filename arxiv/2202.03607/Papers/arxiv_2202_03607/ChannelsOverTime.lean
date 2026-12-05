module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Fullwood, Arthur J. Parzygnat, "On
   quantum states over time", arXiv:2202.03607 (v1), https://arxiv.org/abs/2202.03607, DOI:
   https://doi.org/10.1098/rspa.2022.0104. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03607.ClassicalModelDefs

/-!
# Channels over Time

This module formalizes Section 4 (*Extension to channels*) of Fullwood and Parzygnat,
*On quantum states over time* (`arXiv:2202.03607v1`): the channels-over-time star operation
`channelsOverTimeStar` (Equation (4.1)), the axiomatic definition of a family of channels over time
function `IsChannelsOverTimeFn` (Notation 4.2, extending Definition 2.9 to general
finite-dimensional $C^*$-algebra codomains with Choi–Jamiołkowski-free associativity), and Theorem
4.7 establishing that Equation (4.1) constructs a family of channels over time function.

It also establishes the direct algebraic $\dagger$-symmetry identities
`comp_bloom_star_eq_star_comp_swappedBloom` and `comp_swappedBloom_star_eq_star_comp_bloom` for
general codomains $\mathcal{Z}$, the specialization of `channelsOverTimeStar` to states over time
when $\mathcal{Z} = \mathbb{C}$ (including the Jordan-product density formula and recovery of the
Choi–Jamiołkowski associativity identity), and a concrete $2 \times 2$ matrix-algebra witness
demonstrating that `channelsOverTimeStar` need not preserve positivity even on identity channels
(Notation 4.2).

## Main declarations

* `Papers.arxiv_2202_03607.channelsOverTimeStar`: the symmetrized bloom map
  $F \star \omega := \frac{1}{2}(\omega \circ \mathrm{bloom}_F +
  \omega \circ \overline{\mathrm{bloom}}_F)$ (Equation (4.1), ).
* `Papers.arxiv_2202_03607.comp_bloom_star_eq_star_comp_swappedBloom` and
  `Papers.arxiv_2202_03607.comp_swappedBloom_star_eq_star_comp_bloom`: direct algebraic
  $\dagger$-symmetry identities for $\omega \circ \mathrm{bloom}_F$ and
  $\omega \circ \overline{\mathrm{bloom}}_F$ with arbitrary $^*$-algebra codomain $\mathcal{Z}$.
* `Papers.arxiv_2202_03607.ChannelsOverTimeFamily` and
  `Papers.arxiv_2202_03607.IsChannelsOverTimeFn`: axiomatic specification of a family of channels
  over time function (Notation 4.2, extending Definition 2.9).
* `Papers.arxiv_2202_03607.channelsOverTimeStar_isChannelsOverTimeFn` and
  `Papers.arxiv_2202_03607.exists_isChannelsOverTimeFn`: Theorem 4.7.
* `Papers.arxiv_2202_03607.functionalDensity_channelsOverTimeStar`,
  `Papers.arxiv_2202_03607.channelsOverTimeStar_eq_channelStateEquiv_symm`, and
  `Papers.arxiv_2202_03607.channelsOverTimeStar_assoc_channelStateEquiv`: specialization to
  $\mathcal{Z} = \mathbb{C}$ and recovery of the Choi–Jamiołkowski associativity diagram.
* `Papers.arxiv_2202_03607.not_isPositiveMap_channelsOverTimeStar_id_matrix2`: failure of
  positivity of `channelsOverTimeStar` on $\mathbb{M}_2(\mathbb{C})$ (Notation 4.2).

## Source correspondence

* Equation (4.1) (, `mainv3.tex`, lines 2504–2576): `channelsOverTimeStar`.
* Notation 4.2 (`mainv3.tex`, lines 2581–2612): `ChannelsOverTimeFamily`, `IsChannelsOverTimeFn`,
  `not_isPositiveMap_channelsOverTimeStar_id_matrix2`.
* Theorem 4.7 (, `mainv3.tex`, lines 2699–2706):
  `channelsOverTimeStar_isChannelsOverTimeFn`, `exists_isChannelsOverTimeFn`.
-/

public section

noncomputable section

open scoped Matrix TensorProduct

namespace Papers.arxiv_2202_03607

/-! ### The channels-over-time star operation -/

section ChannelsOverTimeStarDef

variable {A B Z : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
  [AddCommGroup Z] [Module ℂ Z]

/-- The channels-over-time star operation: for linear maps $F : \mathcal{B} \to \mathcal{A}$ and
$\omega : \mathcal{A} \to \mathcal{Z}$,
$F \star \omega := \frac{1}{2}(\omega \circ \mathrm{bloom}_F +
\omega \circ \overline{\mathrm{bloom}}_F)$. -/
def channelsOverTimeStar (F : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] Z) : A ⊗[ℂ] B →ₗ[ℂ] Z :=
  ((2 : ℂ)⁻¹) • (ω ∘ₗ bloom F + ω ∘ₗ swappedBloom F)

/-- Pointwise evaluation of `channelsOverTimeStar F ω` on an arbitrary tensor $x$. -/
theorem channelsOverTimeStar_apply (F : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] Z) (x : A ⊗[ℂ] B) :
    channelsOverTimeStar F ω x = ((2 : ℂ)⁻¹) • (ω (bloom F x) + ω (swappedBloom F x)) := by rfl

/-- Evaluating `channelsOverTimeStar F ω` on a pure tensor $a \otimes b$ yields
$\frac{1}{2}(\omega(a F(b)) + \omega(F(b) a))$. -/
@[simp, grind =]
theorem channelsOverTimeStar_tmul (F : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] Z) (a : A) (b : B) :
    channelsOverTimeStar F ω (a ⊗ₜ[ℂ] b) = ((2 : ℂ)⁻¹) • (ω (a * F b) + ω (F b * a)) := by rfl

/-- Left additivity of `channelsOverTimeStar`. -/
@[simp]
theorem channelsOverTimeStar_add_left (F₁ F₂ : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] Z) :
    channelsOverTimeStar (F₁ + F₂) ω =
      channelsOverTimeStar F₁ ω + channelsOverTimeStar F₂ ω := by
  apply TensorProduct.ext'
  intro a b
  simp only [channelsOverTimeStar_tmul, LinearMap.add_apply, mul_add, add_mul, map_add, ← smul_add]
  congr 1
  abel

/-- Left subtraction law for `channelsOverTimeStar`. -/
@[simp]
theorem channelsOverTimeStar_sub_left (F₁ F₂ : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] Z) :
    channelsOverTimeStar (F₁ - F₂) ω =
      channelsOverTimeStar F₁ ω - channelsOverTimeStar F₂ ω := by
  apply TensorProduct.ext'
  intro a b
  simp only [channelsOverTimeStar_tmul, LinearMap.sub_apply, mul_sub, sub_mul, map_sub, ← smul_sub]
  congr 1
  abel

/-- Left scalar linearity of `channelsOverTimeStar`. -/
@[simp]
theorem channelsOverTimeStar_smul_left (c : ℂ) (F : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] Z) :
    channelsOverTimeStar (c • F) ω = c • channelsOverTimeStar F ω := by
  apply TensorProduct.ext'
  intro a b
  simp only [channelsOverTimeStar_tmul, LinearMap.smul_apply, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc, map_smul, ← smul_add, smul_comm c ((2 : ℂ)⁻¹)]

/-- Left zero law for `channelsOverTimeStar`. -/
@[simp]
theorem channelsOverTimeStar_zero_left (ω : A →ₗ[ℂ] Z) :
    channelsOverTimeStar (0 : B →ₗ[ℂ] A) ω = 0 := by
  apply TensorProduct.ext'
  intro a b
  simp

/-- Left negation law for `channelsOverTimeStar`. -/
@[simp]
theorem channelsOverTimeStar_neg_left (F : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] Z) :
    channelsOverTimeStar (-F) ω = -channelsOverTimeStar F ω := by
  apply TensorProduct.ext'
  intro a b
  simp only [channelsOverTimeStar_tmul, LinearMap.neg_apply, mul_neg, neg_mul, map_neg, ← smul_neg,
    neg_add]

/-- Right additivity of `channelsOverTimeStar`. -/
@[simp]
theorem channelsOverTimeStar_add_right (F : B →ₗ[ℂ] A) (ω₁ ω₂ : A →ₗ[ℂ] Z) :
    channelsOverTimeStar F (ω₁ + ω₂) =
      channelsOverTimeStar F ω₁ + channelsOverTimeStar F ω₂ := by
  apply TensorProduct.ext'
  intro a b
  simp only [channelsOverTimeStar_tmul, LinearMap.add_apply, ← smul_add]
  congr 1
  abel

/-- Right subtraction law for `channelsOverTimeStar`. -/
@[simp]
theorem channelsOverTimeStar_sub_right (F : B →ₗ[ℂ] A) (ω₁ ω₂ : A →ₗ[ℂ] Z) :
    channelsOverTimeStar F (ω₁ - ω₂) =
      channelsOverTimeStar F ω₁ - channelsOverTimeStar F ω₂ := by
  apply TensorProduct.ext'
  intro a b
  simp only [channelsOverTimeStar_tmul, LinearMap.sub_apply, ← smul_sub]
  congr 1
  abel

/-- Right scalar linearity of `channelsOverTimeStar`. -/
@[simp]
theorem channelsOverTimeStar_smul_right (c : ℂ) (F : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] Z) :
    channelsOverTimeStar F (c • ω) = c • channelsOverTimeStar F ω := by
  apply TensorProduct.ext'
  intro a b
  simp only [channelsOverTimeStar_tmul, LinearMap.smul_apply, ← smul_add, smul_comm c ((2 : ℂ)⁻¹)]

/-- Right zero law for `channelsOverTimeStar`. -/
@[simp]
theorem channelsOverTimeStar_zero_right (F : B →ₗ[ℂ] A) :
    channelsOverTimeStar F (0 : A →ₗ[ℂ] Z) = 0 := by
  apply TensorProduct.ext'
  intro a b
  simp

/-- Right negation law for `channelsOverTimeStar`. -/
@[simp]
theorem channelsOverTimeStar_neg_right (F : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] Z) :
    channelsOverTimeStar F (-ω) = -channelsOverTimeStar F ω := by
  apply TensorProduct.ext'
  intro a b
  simp only [channelsOverTimeStar_tmul, LinearMap.neg_apply, ← smul_neg, neg_add]

/-- Affine and convex linearity of `channelsOverTimeStar` in its first argument. -/
theorem channelsOverTimeStar_convex_left (c : ℂ) (F₁ F₂ : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] Z) :
    channelsOverTimeStar (c • F₁ + (1 - c) • F₂) ω =
      c • channelsOverTimeStar F₁ ω + (1 - c) • channelsOverTimeStar F₂ ω := by
  simp

/-- Affine and convex linearity of `channelsOverTimeStar` in its second argument. -/
theorem channelsOverTimeStar_convex_right (c : ℂ) (F : B →ₗ[ℂ] A) (ω₁ ω₂ : A →ₗ[ℂ] Z) :
    channelsOverTimeStar F (c • ω₁ + (1 - c) • ω₂) =
      c • channelsOverTimeStar F ω₁ + (1 - c) • channelsOverTimeStar F ω₂ := by
  simp

/-- On the pair of identity maps $(\mathrm{id}_{\mathcal{A}}, \mathrm{id}_{\mathcal{A}})$,
`channelsOverTimeStar` evaluates to the Jordan product $\frac{1}{2}(a b + b a)$. -/
theorem channelsOverTimeStar_id_id (a₁ a₂ : A) :
    channelsOverTimeStar (LinearMap.id : A →ₗ[ℂ] A) (LinearMap.id : A →ₗ[ℂ] A) (a₁ ⊗ₜ[ℂ] a₂) =
      ((2 : ℂ)⁻¹) • (a₁ * a₂ + a₂ * a₁) := by rfl

end ChannelsOverTimeStarDef

/-! ### Algebraic $\dagger$-symmetry, Hermiticity, unitality, classical limit, marginals, and
associativity -/

section ChannelsOverTimeProperties

/-- Direct algebraic $\dagger$-symmetry for $\omega \circ \mathrm{bloom}_F$ with arbitrary
$^*$-module codomain $\mathcal{Z}$: if $F$ and $\omega$ are $\dagger$-preserving, then
$(\omega \circ \mathrm{bloom}_F)(x^\dagger) =
(\omega \circ \overline{\mathrm{bloom}}_F(x))^\dagger$ for all
$x \in \mathcal{A} \otimes \mathcal{B}$. -/
theorem comp_bloom_star_eq_star_comp_swappedBloom {A B Z : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    [AddCommGroup Z] [StarAddMonoid Z] [Module ℂ Z]
    {F : B →ₗ[ℂ] A} {ω : A →ₗ[ℂ] Z}
    (hF : IsSelfAdjointMap F) (hω : IsSelfAdjointMap ω) (x : A ⊗[ℂ] B) :
    (ω ∘ₗ bloom F) (star x) = star ((ω ∘ₗ swappedBloom F) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [TensorProduct.star_tmul, LinearMap.comp_apply, bloom_tmul, swappedBloom_tmul,
      (isSelfAdjointMap_iff F).mp hF b, ← star_mul]
    exact (isSelfAdjointMap_iff ω).mp hω (F b * a)
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [star_add, map_add, hx₁, hx₂]

/-- Direct algebraic $\dagger$-symmetry for $\omega \circ \overline{\mathrm{bloom}}_F$ with
arbitrary $^*$-module codomain $\mathcal{Z}$: if $F$ and $\omega$ are $\dagger$-preserving, then
$(\omega \circ \overline{\mathrm{bloom}}_F)(x^\dagger) =
(\omega \circ \mathrm{bloom}_F(x))^\dagger$ for all
$x \in \mathcal{A} \otimes \mathcal{B}$. -/
theorem comp_swappedBloom_star_eq_star_comp_bloom {A B Z : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    [AddCommGroup Z] [StarAddMonoid Z] [Module ℂ Z]
    {F : B →ₗ[ℂ] A} {ω : A →ₗ[ℂ] Z}
    (hF : IsSelfAdjointMap F) (hω : IsSelfAdjointMap ω) (x : A ⊗[ℂ] B) :
    (ω ∘ₗ swappedBloom F) (star x) = star ((ω ∘ₗ bloom F) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [TensorProduct.star_tmul, LinearMap.comp_apply, swappedBloom_tmul, bloom_tmul,
      (isSelfAdjointMap_iff F).mp hF b, ← star_mul]
    exact (isSelfAdjointMap_iff ω).mp hω (a * F b)
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [star_add, map_add, hx₁, hx₂]

/-- Axiom (a) (Hermiticity) for `channelsOverTimeStar`: if $F$ and $\omega$ are
$\dagger$-preserving, then $F \star \omega$ is $\dagger$-preserving. -/
theorem channelsOverTimeStar_isSelfAdjointMap {A B Z : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    [AddCommGroup Z] [StarAddMonoid Z] [Module ℂ Z] [StarModule ℂ Z]
    {F : B →ₗ[ℂ] A} {ω : A →ₗ[ℂ] Z}
    (hF : IsSelfAdjointMap F) (hω : IsSelfAdjointMap ω) :
    IsSelfAdjointMap (channelsOverTimeStar F ω) := by
  rw [isSelfAdjointMap_iff]
  intro x
  rw [channelsOverTimeStar_apply, channelsOverTimeStar_apply]
  have h1 := comp_bloom_star_eq_star_comp_swappedBloom hF hω x
  have h2 := comp_swappedBloom_star_eq_star_comp_bloom hF hω x
  simp only [LinearMap.comp_apply] at h1 h2
  rw [h1, h2, star_smul, star_add, add_comm]
  congr 1
  simp

/-- Axiom (a) (Unitality) for `channelsOverTimeStar`: if $F$ and $\omega$ are unital, then
$F \star \omega$ is unital. -/
theorem channelsOverTimeStar_isUnitalMap {A B Z : Type*}
    [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] [Ring Z] [Module ℂ Z]
    {F : B →ₗ[ℂ] A} {ω : A →ₗ[ℂ] Z}
    (hF : IsUnitalMap F) (hω : IsUnitalMap ω) :
    IsUnitalMap (channelsOverTimeStar F ω) := by
  rw [isUnitalMap_iff] at hF hω ⊢
  change channelsOverTimeStar F ω (1 ⊗ₜ[ℂ] 1) = 1
  rw [channelsOverTimeStar_tmul, hF, mul_one, hω]
  have htwo : (1 : Z) + 1 = (2 : ℂ) • (1 : Z) := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
  rw [htwo, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

/-- `channelsOverTimeStar F ω` agrees with $\omega \circ \mathrm{bloom}_F$ if and only if
$\omega \circ \overline{\mathrm{bloom}}_F = \omega \circ \mathrm{bloom}_F$. -/
theorem channelsOverTimeStar_eq_comp_bloom_iff {A B Z : Type*}
    [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] [AddCommGroup Z] [Module ℂ Z]
    (F : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] Z) :
    channelsOverTimeStar F ω = ω ∘ₗ bloom F ↔ ω ∘ₗ swappedBloom F = ω ∘ₗ bloom F := by
  constructor
  · intro h
    have h2 : (2 : ℂ) • channelsOverTimeStar F ω = (2 : ℂ) • (ω ∘ₗ bloom F) :=
      congrArg ((2 : ℂ) • ·) h
    unfold channelsOverTimeStar at h2
    rw [smul_smul, mul_inv_cancel₀ (by norm_num), one_smul] at h2
    have htwo : (2 : ℂ) • (ω ∘ₗ bloom F) = ω ∘ₗ bloom F + ω ∘ₗ bloom F := by
      rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
    rw [htwo] at h2
    exact add_left_cancel h2
  · intro h
    unfold channelsOverTimeStar
    rw [h]
    have htwo : ω ∘ₗ bloom F + ω ∘ₗ bloom F = (2 : ℂ) • (ω ∘ₗ bloom F) := by
      rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
    rw [htwo, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

/-- `channelsOverTimeStar F ω` agrees with $\omega \circ \overline{\mathrm{bloom}}_F$ if and
only if $\omega \circ \overline{\mathrm{bloom}}_F = \omega \circ \mathrm{bloom}_F$. -/
theorem channelsOverTimeStar_eq_comp_swappedBloom_iff {A B Z : Type*}
    [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] [AddCommGroup Z] [Module ℂ Z]
    (F : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] Z) :
    channelsOverTimeStar F ω = ω ∘ₗ swappedBloom F ↔ ω ∘ₗ swappedBloom F = ω ∘ₗ bloom F := by
  constructor
  · intro h
    have h2 : (2 : ℂ) • channelsOverTimeStar F ω = (2 : ℂ) • (ω ∘ₗ swappedBloom F) :=
      congrArg ((2 : ℂ) • ·) h
    unfold channelsOverTimeStar at h2
    rw [smul_smul, mul_inv_cancel₀ (by norm_num), one_smul] at h2
    have htwo : (2 : ℂ) • (ω ∘ₗ swappedBloom F) = ω ∘ₗ swappedBloom F + ω ∘ₗ swappedBloom F := by
      rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
    rw [htwo] at h2
    exact (add_right_cancel h2).symm
  · intro h
    rw [h]
    exact (channelsOverTimeStar_eq_comp_bloom_iff F ω).mpr h

/-- Axiom (c) (Preservation of the classical limit) for `channelsOverTimeStar`: if $(F, \omega)$ is
effectively classical, then $F \star \omega = \omega \circ \mathrm{bloom}_F$. -/
theorem channelsOverTimeStar_classicalLimit {A B Z : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A]
    [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    [Ring Z] [Algebra ℂ Z]
    {F : B →ₗ[ℂ] A} {ω : A →ₗ[ℂ] Z} (h : IsEffectivelyClassical F ω) :
    channelsOverTimeStar F ω = ω ∘ₗ bloom F :=
  (channelsOverTimeStar_eq_comp_bloom_iff F ω).mpr
    (comp_swappedBloom_eq_comp_bloom_of_isEffectivelyClassical h)

/-- Left marginal recovery for `channelsOverTimeStar`: if $F$ is unital, then
$(F \star \omega) \circ i_{\mathcal{A}} = \omega$. -/
theorem channelsOverTimeStar_comp_includeLeftMap {A B Z : Type*}
    [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] [AddCommGroup Z] [Module ℂ Z]
    {F : B →ₗ[ℂ] A} (hF : IsUnitalMap F) (ω : A →ₗ[ℂ] Z) :
    channelsOverTimeStar F ω ∘ₗ includeLeftMap A B = ω := by
  ext a
  have h1 : F 1 = 1 := (isUnitalMap_iff F).mp hF
  simp only [LinearMap.comp_apply, includeLeftMap_apply, channelsOverTimeStar_tmul, h1, mul_one,
    one_mul]
  have htwo : ω a + ω a = (2 : ℂ) • ω a := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
  rw [htwo, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

/-- Right marginal recovery for `channelsOverTimeStar`:
$(F \star \omega) \circ i_{\mathcal{B}} = \omega \circ F$ (valid for all linear maps $F$). -/
@[simp]
theorem channelsOverTimeStar_comp_includeRightMap {A B Z : Type*}
    [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] [AddCommGroup Z] [Module ℂ Z]
    (F : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] Z) :
    channelsOverTimeStar F ω ∘ₗ includeRightMap A B = ω ∘ₗ F := by
  ext b
  simp only [LinearMap.comp_apply, includeRightMap_apply, channelsOverTimeStar_tmul, one_mul,
    mul_one]
  have htwo : ω (F b) + ω (F b) = (2 : ℂ) • ω (F b) := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
  rw [htwo, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

/-- Axiom (d) (Preservation of marginals) for `channelsOverTimeStar`: for unital $F$, both initial
and final marginals are recovered by precomposing with $i_{\mathcal{A}}$ and $i_{\mathcal{B}}$. -/
theorem channelsOverTimeStar_marginals {A B Z : Type*}
    [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] [AddCommGroup Z] [Module ℂ Z]
    {F : B →ₗ[ℂ] A} (hF : IsUnitalMap F) (ω : A →ₗ[ℂ] Z) :
    channelsOverTimeStar F ω ∘ₗ includeLeftMap A B = ω ∧
      channelsOverTimeStar F ω ∘ₗ includeRightMap A B = ω ∘ₗ F :=
  ⟨channelsOverTimeStar_comp_includeLeftMap hF ω, channelsOverTimeStar_comp_includeRightMap F ω⟩

/-- Pointwise evaluation of both sides of the associativity law on pure tensors
$(a \otimes b) \otimes c$: both $(G \star F) \star \omega$ and
$(\mathrm{!}_{\mathcal{A}} \otimes G) \star (F \star \omega)$ yield the same symmetric
four-term average. -/
theorem channelsOverTimeStar_assoc_tmul {A B C Z : Type*}
    [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] [Ring C] [Algebra ℂ C]
    [AddCommGroup Z] [Module ℂ Z]
    (G : C →ₗ[ℂ] B) (F : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] Z) (a : A) (b : B) (c : C) :
    channelsOverTimeStar (channelsOverTimeStar G F) ω (a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] c)) =
      channelsOverTimeStar (shriekTensorMap A G) (channelsOverTimeStar F ω)
        ((a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] c) := by
  simp only [channelsOverTimeStar_tmul, shriekTensorMap_apply,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc, mul_add, add_mul, map_smul, map_add, ← smul_add, smul_smul]
  congr 1
  abel

/-- Axiom (e) (Compositionality/associativity) for `channelsOverTimeStar`:
$((G \star F) \star \omega) \circ \alpha_{\mathcal{A},\mathcal{B},\mathcal{C}} =
(\mathrm{!}_{\mathcal{A}} \otimes G) \star (F \star \omega)$ for all linear maps
$G : \mathcal{C} \to \mathcal{B}$, $F : \mathcal{B} \to \mathcal{A}$, and
$\omega : \mathcal{A} \to \mathcal{Z}$. -/
theorem channelsOverTimeStar_assoc {A B C Z : Type*}
    [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] [Ring C] [Algebra ℂ C]
    [AddCommGroup Z] [Module ℂ Z]
    (G : C →ₗ[ℂ] B) (F : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] Z) :
    channelsOverTimeStar (channelsOverTimeStar G F) ω ∘ₗ
        (TensorProduct.assoc ℂ A B C).toLinearMap =
      channelsOverTimeStar (shriekTensorMap A G) (channelsOverTimeStar F ω) := by
  apply TensorProduct.ext'
  intro ab c
  induction ab using TensorProduct.inductionOn with
  | tmul a b =>
    simpa [LinearMap.comp_apply] using channelsOverTimeStar_assoc_tmul G F ω a b c
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [TensorProduct.add_tmul, map_add, hx₁, hx₂]

/-- Equivalent form of associativity on $\mathcal{A} \otimes (\mathcal{B} \otimes \mathcal{C})$:
$(G \star F) \star \omega = ((\mathrm{!}_{\mathcal{A}} \otimes G) \star (F \star \omega))
\circ \alpha_{\mathcal{A},\mathcal{B},\mathcal{C}}^{-1}$. -/
theorem channelsOverTimeStar_assoc_symm {A B C Z : Type*}
    [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] [Ring C] [Algebra ℂ C]
    [AddCommGroup Z] [Module ℂ Z]
    (G : C →ₗ[ℂ] B) (F : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] Z) :
    channelsOverTimeStar (channelsOverTimeStar G F) ω =
      channelsOverTimeStar (shriekTensorMap A G) (channelsOverTimeStar F ω) ∘ₗ
        (TensorProduct.assoc ℂ A B C).symm.toLinearMap := by
  rw [← channelsOverTimeStar_assoc G F ω, LinearMap.comp_assoc]
  ext x
  simp

end ChannelsOverTimeProperties

/-! ### Axiomatic family of channels over time function -/

section ChannelsOverTimeTheorem

/-- Type of a family of binary channel-composition assignments
$\star : \mathrm{Hom}(\mathcal{B}, \mathcal{A}) \times \mathrm{Hom}(\mathcal{A}, \mathcal{Z})
\to \mathrm{Hom}(\mathcal{A} \otimes \mathcal{B}, \mathcal{Z})$ over all triples of
finite-dimensional unital $C^*$-algebras in universe `u`. -/
abbrev ChannelsOverTimeFamily.{u} :=
  ∀ {A B Z : Type u}
    [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A]
    [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] [FiniteDimCStarAlg B]
    [Ring Z] [StarRing Z] [Algebra ℂ Z] [StarModule ℂ Z] [FiniteDimCStarAlg Z],
    (B →ₗ[ℂ] A) → (A →ₗ[ℂ] Z) → (A ⊗[ℂ] B →ₗ[ℂ] Z)

/-- Axiomatic characterization of a *family of channels over time function* for arbitrary
finite-dimensional $C^*$-algebra codomains $\mathcal{Z}$. -/
structure IsChannelsOverTimeFn.{u} (starOp : ChannelsOverTimeFamily.{u}) : Prop where
  /-- Axiom (a), Hermiticity: $\star$ sends pairs of $\dagger$-preserving maps to
  $\dagger$-preserving maps. -/
  isSelfAdjointMap :
    ∀ {A B Z : Type u}
      [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A]
      [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] [FiniteDimCStarAlg B]
      [Ring Z] [StarRing Z] [Algebra ℂ Z] [StarModule ℂ Z] [FiniteDimCStarAlg Z]
      {F : B →ₗ[ℂ] A} {ω : A →ₗ[ℂ] Z},
      IsSelfAdjointMap F → IsSelfAdjointMap ω → IsSelfAdjointMap (starOp F ω)
  /-- Axiom (a), Unitality: $\star$ sends pairs of unital maps to unital maps. -/
  isUnitalMap :
    ∀ {A B Z : Type u}
      [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A]
      [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] [FiniteDimCStarAlg B]
      [Ring Z] [StarRing Z] [Algebra ℂ Z] [StarModule ℂ Z] [FiniteDimCStarAlg Z]
      {F : B →ₗ[ℂ] A} {ω : A →ₗ[ℂ] Z},
      IsUnitalMap F → IsUnitalMap ω → IsUnitalMap (starOp F ω)
  /-- Axiom (b), Left convex linearity: preservation of probabilistic mixtures in the first
  argument. -/
  convex_left :
    ∀ {A B Z : Type u}
      [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A]
      [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] [FiniteDimCStarAlg B]
      [Ring Z] [StarRing Z] [Algebra ℂ Z] [StarModule ℂ Z] [FiniteDimCStarAlg Z]
      (t : ℝ), 0 ≤ t → t ≤ 1 → ∀ (F₁ F₂ : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] Z),
      starOp ((t : ℂ) • F₁ + (1 - (t : ℂ)) • F₂) ω =
        (t : ℂ) • starOp F₁ ω + (1 - (t : ℂ)) • starOp F₂ ω
  /-- Axiom (b), Right convex linearity: preservation of probabilistic mixtures in the second
  argument. -/
  convex_right :
    ∀ {A B Z : Type u}
      [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A]
      [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] [FiniteDimCStarAlg B]
      [Ring Z] [StarRing Z] [Algebra ℂ Z] [StarModule ℂ Z] [FiniteDimCStarAlg Z]
      (t : ℝ), 0 ≤ t → t ≤ 1 → ∀ (F : B →ₗ[ℂ] A) (ω₁ ω₂ : A →ₗ[ℂ] Z),
      starOp F ((t : ℂ) • ω₁ + (1 - (t : ℂ)) • ω₂) =
        (t : ℂ) • starOp F ω₁ + (1 - (t : ℂ)) • starOp F ω₂
  /-- Axiom (c), Preservation of classical limit: if $(F, \omega)$ admits a classical model, then
  $F \star \omega = \omega \circ \mathrm{bloom}_F$. -/
  classicalLimit :
    ∀ {A B Z : Type u}
      [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A]
      [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] [FiniteDimCStarAlg B]
      [Ring Z] [StarRing Z] [Algebra ℂ Z] [StarModule ℂ Z] [FiniteDimCStarAlg Z]
      {F : B →ₗ[ℂ] A} {ω : A →ₗ[ℂ] Z},
      IsEffectivelyClassical F ω → starOp F ω = ω ∘ₗ bloom F
  /-- Axiom (d), Left marginal: $(F \star \omega) \circ i_{\mathcal{A}} = \omega$ for unital $F$.
  -/
  marginal_left :
    ∀ {A B Z : Type u}
      [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A]
      [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] [FiniteDimCStarAlg B]
      [Ring Z] [StarRing Z] [Algebra ℂ Z] [StarModule ℂ Z] [FiniteDimCStarAlg Z]
      {F : B →ₗ[ℂ] A} (ω : A →ₗ[ℂ] Z),
      IsUnitalMap F → starOp F ω ∘ₗ includeLeftMap A B = ω
  /-- Axiom (d), Right marginal: $(F \star \omega) \circ i_{\mathcal{B}} = \omega \circ F$ for
  unital $F$. -/
  marginal_right :
    ∀ {A B Z : Type u}
      [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A]
      [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] [FiniteDimCStarAlg B]
      [Ring Z] [StarRing Z] [Algebra ℂ Z] [StarModule ℂ Z] [FiniteDimCStarAlg Z]
      {F : B →ₗ[ℂ] A} (ω : A →ₗ[ℂ] Z),
      IsUnitalMap F → starOp F ω ∘ₗ includeRightMap A B = ω ∘ₗ F
  /-- Axiom (e), Compositionality/associativity:
  $((G \star F) \star \omega) \circ \alpha_{\mathcal{A},\mathcal{B},\mathcal{C}} =
  (\mathrm{!}_{\mathcal{A}} \otimes G) \star (F \star \omega)$. -/
  assoc :
    ∀ {A B C Z : Type u}
      [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A]
      [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] [FiniteDimCStarAlg B]
      [Ring C] [StarRing C] [Algebra ℂ C] [StarModule ℂ C] [FiniteDimCStarAlg C]
      [Ring Z] [StarRing Z] [Algebra ℂ Z] [StarModule ℂ Z] [FiniteDimCStarAlg Z]
      (G : C →ₗ[ℂ] B) (F : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] Z),
      starOp (starOp G F) ω ∘ₗ (TensorProduct.assoc ℂ A B C).toLinearMap =
        starOp (shriekTensorMap A G) (starOp F ω)

/-- Constructive channels-over-time theorem: the explicit symmetrized bloom formula
`channelsOverTimeStar` is a family of channels over time function. -/
theorem channelsOverTimeStar_isChannelsOverTimeFn.{u} :
    IsChannelsOverTimeFn.{u} (fun F ω ↦ channelsOverTimeStar F ω) where
  isSelfAdjointMap hF hω := channelsOverTimeStar_isSelfAdjointMap hF hω
  isUnitalMap hF hω := channelsOverTimeStar_isUnitalMap hF hω
  convex_left t _ _ F₁ F₂ ω := channelsOverTimeStar_convex_left (t : ℂ) F₁ F₂ ω
  convex_right t _ _ F ω₁ ω₂ := channelsOverTimeStar_convex_right (t : ℂ) F ω₁ ω₂
  classicalLimit h := channelsOverTimeStar_classicalLimit h
  marginal_left ω hF := channelsOverTimeStar_comp_includeLeftMap hF ω
  marginal_right ω _ := channelsOverTimeStar_comp_includeRightMap _ ω
  assoc G F ω := channelsOverTimeStar_assoc G F ω

/-- Existence form: a family of channels over time function exists in every universe `u`. -/
theorem exists_isChannelsOverTimeFn.{u} :
    ∃ starOp : ChannelsOverTimeFamily.{u}, IsChannelsOverTimeFn.{u} starOp :=
  ⟨fun F ω ↦ channelsOverTimeStar F ω, channelsOverTimeStar_isChannelsOverTimeFn.{u}⟩

end ChannelsOverTimeTheorem

/-! ### Specialization to states over time ($\mathcal{Z} = \mathbb{C}$) and Choi–Jamiołkowski
associativity -/

section StateSpecialization

variable {A B C : Type*}
  [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A]
  [Ring B] [Algebra ℂ B] [Ring C] [Algebra ℂ C]

/-- Taking $\omega = \mathrm{tr}_{\mathcal{A}}$ in `channelsOverTimeStar` recovers the channel
state $\mathscr{S}[F]$. -/
theorem channelsOverTimeStar_algTrace (F : B →ₗ[ℂ] A) :
    channelsOverTimeStar F (algTrace : A →ₗ[ℂ] ℂ) = channelState F := by
  unfold channelsOverTimeStar
  have hbloom : (algTrace : A →ₗ[ℂ] ℂ) ∘ₗ bloom F = channelState F := by
    apply TensorProduct.ext'
    intro a b
    simp only [LinearMap.comp_apply, bloom_tmul, channelState_tmul]
  rw [hbloom, ← channelState_eq_algTrace_comp_swappedBloom]
  have htwo : channelState F + channelState F = (2 : ℂ) • channelState F := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
  rw [htwo, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

/-- When $\mathcal{Z} = \mathbb{C}$, the density of `channelsOverTimeStar F ω` is the Jordan
product of $\mathscr{D}[F]$ and $\mathscr{D}[\omega] \otimes 1_{\mathcal{B}}$, matching the states
over time construction. -/
theorem functionalDensity_channelsOverTimeStar
    [StarRing B] [StarModule ℂ B] [FiniteDimCStarAlg B]
    (F : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] ℂ) :
    functionalDensity (channelsOverTimeStar F ω) =
      ((2 : ℂ)⁻¹) • (channelDensity F * (functionalDensity ω ⊗ₜ[ℂ] 1) +
        (functionalDensity ω ⊗ₜ[ℂ] 1) * channelDensity F) := by
  unfold channelsOverTimeStar
  rw [functionalDensity_smul, functionalDensity_add, functionalDensity_comp_bloom,
    functionalDensity_comp_swappedBloom]

/-- Applying `channelState` to `channelsOverTimeStar G F` agrees with
$(\mathrm{!}_{\mathcal{A}} \otimes G) \star \mathscr{S}[F]$ under the tensor associator. -/
theorem channelState_channelsOverTimeStar (G : C →ₗ[ℂ] B) (F : B →ₗ[ℂ] A) :
    channelState (channelsOverTimeStar G F) ∘ₗ (TensorProduct.assoc ℂ A B C).toLinearMap =
      channelsOverTimeStar (shriekTensorMap A G) (channelState F) := by
  rw [← channelsOverTimeStar_algTrace (channelsOverTimeStar G F), ← channelsOverTimeStar_algTrace F]
  exact channelsOverTimeStar_assoc G F (algTrace : A →ₗ[ℂ] ℂ)

/-- Recovering `channelsOverTimeStar G F` via the inverse Choi–Jamiołkowski isomorphism:
$G \star F = \mathscr{S}_{\mathcal{A}, \mathcal{B} \otimes \mathcal{C}}^{-1}\big(
((\mathrm{!}_{\mathcal{A}} \otimes G) \star \mathscr{S}[F]) \circ
\alpha_{\mathcal{A},\mathcal{B},\mathcal{C}}^{-1}\big)$. -/
theorem channelsOverTimeStar_eq_channelStateEquiv_symm (G : C →ₗ[ℂ] B) (F : B →ₗ[ℂ] A) :
    channelsOverTimeStar G F =
      (channelStateEquiv A (B ⊗[ℂ] C)).symm
        (channelsOverTimeStar (shriekTensorMap A G) (channelState F) ∘ₗ
          (TensorProduct.assoc ℂ A B C).symm.toLinearMap) := by
  apply (channelStateEquiv A (B ⊗[ℂ] C)).injective
  rw [channelStateEquiv_apply, LinearEquiv.apply_symm_apply,
    ← channelState_channelsOverTimeStar G F, LinearMap.comp_assoc]
  ext x
  simp

/-- Recovery of the Choi–Jamiołkowski associativity identity from the channel-valued associativity
law when $\mathcal{Z} = \mathbb{C}$. -/
theorem channelsOverTimeStar_assoc_channelStateEquiv
    (G : C →ₗ[ℂ] B) (F : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] ℂ) :
    channelsOverTimeStar (shriekTensorMap A G) (channelsOverTimeStar F ω) =
      channelsOverTimeStar
        ((channelStateEquiv A (B ⊗[ℂ] C)).symm
          (channelsOverTimeStar (shriekTensorMap A G) (channelState F) ∘ₗ
            (TensorProduct.assoc ℂ A B C).symm.toLinearMap))
        ω ∘ₗ (TensorProduct.assoc ℂ A B C).toLinearMap := by
  rw [← channelsOverTimeStar_eq_channelStateEquiv_symm G F]
  exact (channelsOverTimeStar_assoc G F ω).symm

end StateSpecialization

/-! ### Non-positivity witness on $\mathbb{M}_2(\mathbb{C})$ -/

section NonPositivityWitness

/-- On $\mathcal{A} = \mathcal{B} = \mathcal{Z} = \mathbb{M}_2(\mathbb{C})$, the channel over time
$\mathrm{id} \star \mathrm{id}$ of two completely positive unital identity channels maps the
positive element $v^\dagger v$ (with $v = E_{00} \otimes E_{01} - E_{01} \otimes E_{00}$) to $-1$,
so `channelsOverTimeStar` does not preserve positivity in general. -/
theorem not_isPositiveMap_channelsOverTimeStar_id_matrix2 :
    ¬ IsPositiveMap
      (channelsOverTimeStar
        (LinearMap.id : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
        (LinearMap.id : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)) := by
  intro hpos
  let e00 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
  let e01 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
  let e10 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 0 1
  let e11 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 1 1
  let v : Matrix (Fin 2) (Fin 2) ℂ ⊗[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    e00 ⊗ₜ[ℂ] e01 - e01 ⊗ₜ[ℂ] e00
  have hmul : ∀ (i j k l : Fin 2),
      Matrix.single i j (1 : ℂ) * Matrix.single k l (1 : ℂ) =
        if j = k then Matrix.single i l (1 : ℂ) else 0 := fun i j k l ↦ by
    by_cases h : j = k
    · subst h; simp [Matrix.single_mul_single_same]
    · simp only [h, ↓reduceIte]
      ext r s
      fin_cases j <;> fin_cases k <;> simp_all [Matrix.mul_apply, Matrix.single_apply]
  have hstar_single : ∀ (i j : Fin 2),
      star (Matrix.single i j (1 : ℂ)) = Matrix.single j i (1 : ℂ) := fun i j ↦ by
    change (Matrix.single i j (1 : ℂ))ᴴ = Matrix.single j i 1
    rw [Matrix.conjTranspose_single, star_one]
  have hv_expand : star v * v =
      e00 ⊗ₜ[ℂ] e11 - e01 ⊗ₜ[ℂ] e10 - e10 ⊗ₜ[ℂ] e01 + e11 ⊗ₜ[ℂ] e00 := by
    have hsv : star v = e00 ⊗ₜ[ℂ] e10 - e10 ⊗ₜ[ℂ] e00 := by
      simp [v, e00, e01, e10, hstar_single]
    rw [hsv]
    simp only [v, sub_mul, mul_sub, Algebra.TensorProduct.tmul_mul_tmul, e00, e01, e10, e11, hmul,
      ↓reduceIte]
    abel
  have hJ : channelsOverTimeStar
      (LinearMap.id : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
      (LinearMap.id : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
      (star v * v) = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hv_expand, map_add, map_sub, map_sub]
    simp only [channelsOverTimeStar_tmul, LinearMap.id_apply, e00, e01, e10, e11, hmul,
      ↓reduceIte, zero_ne_one, one_ne_zero, add_zero, smul_zero, zero_sub]
    have hsum_id : Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) +
        Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    have hsum_id' : Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ) +
        Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) = 1 := by
      rw [add_comm, hsum_id]
    rw [hsum_id, hsum_id']
    rw [sub_eq_add_neg, ← neg_add, ← add_smul]
    norm_num
  have hneg1 : IsPositive (-(1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [← hJ]
    exact (isPositiveMap_iff _).mp hpos (star v * v) (isPositive_star_mul_self v)
  have h10 : (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := isPositive_one.antisymm hneg1
  exact one_ne_zero h10

end NonPositivityWitness

end Papers.arxiv_2202_03607
