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

public import Papers.arxiv_2202_03607.ClassicalModelDefs

/-!
# Classical Models: Simultaneous Diagonalization, Stochasticity, and Density Commutation

This module formalizes the channel-density bloom product identities (Lemma 4.6), the general
classical-model commutation characterization (Proposition 4.3 and Remark 4.4), the simultaneous
diagonalization characterization of classical models on complex matrix algebras (Proposition 2.8
and Footnote 4), and the stochastic-matrix / probability-distribution properties of classical
models for positive and unital maps (Remark 3.1) from Fullwood and Parzygnat, *On quantum states
over time* (`arXiv:2202.03607v3`).

## Main declarations

* `Papers.arxiv_2202_03607.channelDensity_comp_bloom` and
  `Papers.arxiv_2202_03607.channelDensity_comp_swappedBloom`: channel density of
  $\omega \circ \mathrm{bloom}_F$ and $\omega \circ \overline{\mathrm{bloom}}_F$ for arbitrary
  finite-dimensional $C^*$-algebras $\mathcal{A}, \mathcal{B}, \mathcal{Z}$ (Lemma 4.6).
* `Papers.arxiv_2202_03607.comp_bloom_eq_comp_swappedBloom_iff_commute_channelDensity`,
  `Papers.arxiv_2202_03607.bloom_eq_and_commute_channelDensity_of_isEffectivelyClassical`, and
  `Papers.arxiv_2202_03607.comp_bloom_eq_comp_swappedBloom_iff_commute_functionalDensity`:
  equivalence of $\omega \circ \mathrm{bloom}_F = \omega \circ \overline{\mathrm{bloom}}_F$ with
  density commutation
  $[1_{\mathcal{Z}} \otimes \mathscr{D}[F], \mathscr{D}[\omega] \otimes 1_{\mathcal{B}}] = 0$,
  implication from existence of a classical model, and the $\mathcal{Z} = \mathbb{C}$
  specialization (Proposition 4.3 and Remark 4.4).
* `Papers.arxiv_2202_03607.ketBra`, `Papers.arxiv_2202_03607.rankOneProj`,
  `Papers.arxiv_2202_03607.IsDiagonalInBasis`,
  `Papers.arxiv_2202_03607.IsTensorDiagonalInBases`, `Papers.arxiv_2202_03607.diagSubalgebra`,
  and `Papers.arxiv_2202_03607.pinchMap`: Dirac bra-ket rank-one operators, orthonormal-basis
  diagonalization predicates, maximal commutative diagonal subalgebras, and pinching conditional
  expectations.
* `Papers.arxiv_2202_03607.isEffectivelyClassical_iff_exists_diagonal`,
  `Papers.arxiv_2202_03607.isEffectivelyClassical_iff_exists_diagonal_rho_channelDensity`,
  `Papers.arxiv_2202_03607.functionalDensity_comp_eq_sum_of_diagonal`, and
  `Papers.arxiv_2202_03607.commutator_channelDensity_eq_zero_of_isEffectivelyClassical`:
  simultaneous diagonalization characterization of classical models on matrix algebras, automatic
  diagonalization of $\theta = F^*(\rho)$, and commutation $[\mathscr{D}[F], \rho \otimes 1] = 0$
  (Proposition 2.8 and Footnote 4).
* `Papers.arxiv_2202_03607.isStochastic_channelCoeff_of_isPositiveMap_isUnitalMap`,
  `Papers.arxiv_2202_03607.isProbDist_densityCoeff_of_isState`, and
  `Papers.arxiv_2202_03607.isProbDist_pullback_densityCoeff_of_isState`: stochastic-matrix and
  probability-distribution properties of diagonal classical models (Remark 3.1).

## Source correspondence

* Proposition 2.8 (, `mainv3.tex`, lines 853–862, 1123–1238) and
  Footnote 4 (line 859): `isEffectivelyClassical_iff_exists_diagonal`,
  `isEffectivelyClassical_iff_exists_diagonal_rho_channelDensity`,
  `functionalDensity_comp_eq_sum_of_diagonal`,
  `commutator_channelDensity_eq_zero_of_isEffectivelyClassical`.
* Remark 3.1 (`mainv3.tex`, lines 1241–1243): `sum_channelCoeff_eq_one_of_isUnitalMap`,
  `channelCoeff_nonneg_of_isPositiveMap`,
  `isStochastic_channelCoeff_of_isPositiveMap_isUnitalMap`,
  `sum_densityCoeff_eq_one_of_isUnitalMap`, `densityCoeff_nonneg_of_isPositiveMap`,
  `isProbDist_densityCoeff_of_isState`, `isProbDist_pullback_densityCoeff_of_isState`.
* Proposition 4.3 (, `mainv3.tex`, lines 2614–2628, 2694–2697)
  and Remark 4.4 (lines 2630–2632):
  `comp_bloom_eq_comp_swappedBloom_iff_commute_channelDensity`,
  `comp_bloom_eq_comp_swappedBloom_iff_commutator_eq_zero`,
  `bloom_eq_and_commute_channelDensity_of_isEffectivelyClassical`,
  `channelDensity_functional_eq`,
  `comp_bloom_eq_comp_swappedBloom_iff_commute_functionalDensity`,
  `commute_channelDensity_functionalDensity_of_isEffectivelyClassical`.
* Lemma 4.6 (, `mainv3.tex`, lines 2656–2692): `channelDensity_comp_bloom`,
  `channelDensity_comp_swappedBloom`.
-/

public section

noncomputable section

open scoped Matrix TensorProduct ComplexOrder

namespace Papers.arxiv_2202_03607

/-! ### Channel densities of blooms and general commutation -/

section ChannelDensityBloom

variable {A B Z : Type*}
  [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A]
  [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] [FiniteDimCStarAlg B]
  [Ring Z] [StarRing Z] [Algebra ℂ Z] [StarModule ℂ Z] [FiniteDimCStarAlg Z]

/-- Channel density of a bloom composite $\omega \circ \mathrm{bloom}_F$ for arbitrary
finite-dimensional $C^*$-algebras:
$\mathscr{D}[\omega \circ \mathrm{bloom}_F] =
(1_{\mathcal{Z}} \otimes \mathscr{D}[F])(\mathscr{D}[\omega] \otimes 1_{\mathcal{B}})$. -/
theorem channelDensity_comp_bloom (F : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] Z) :
    channelDensity (ω ∘ₗ bloom F) =
      ((1 : Z) ⊗ₜ[ℂ] channelDensity F) *
        Algebra.TensorProduct.assoc ℂ ℂ ℂ Z A B (channelDensity ω ⊗ₜ[ℂ] (1 : B)) := by
  symm
  rw [eq_channelDensity_iff]
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul z y =>
    induction y using TensorProduct.inductionOn with
    | tmul a b =>
      rw [channelDensity_eq_sum_basis ω, TensorProduct.sum_tmul, map_sum, Finset.mul_sum,
        Finset.sum_mul, map_sum, channelState_tmul, LinearMap.comp_apply, bloom_tmul]
      have hterm : ∀ γ : Idx Z,
          algTrace (((1 : Z) ⊗ₜ[ℂ] channelDensity F) *
              Algebra.TensorProduct.assoc ℂ ℂ ℂ Z A B
                ((basis γ ⊗ₜ[ℂ] star (hsAdjoint ω (basis γ))) ⊗ₜ[ℂ] (1 : B)) *
              (z ⊗ₜ[ℂ] (a ⊗ₜ[ℂ] b))) =
            algTrace (basis γ * z) * algTrace (star (basis γ) * ω (a * F b)) := fun γ ↦ by
        rw [Algebra.TensorProduct.assoc_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          Algebra.TensorProduct.tmul_mul_tmul, algTrace_tmul, mul_assoc,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, algTrace_channelDensity_mul,
          channelState_tmul, mul_assoc, algTrace_star_hsAdjoint_mul]
      simp_rw [hterm]
      have hsum :
          (∑ γ : Idx Z, algTrace (basis γ * z) * algTrace (star (basis γ) * ω (a * F b))) =
            algTrace ((∑ γ : Idx Z, algTrace (basis γ * z) • star (basis γ)) * ω (a * F b)) := by
        rw [Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [Algebra.smul_mul_assoc, map_smul, smul_eq_mul]
      rw [hsum, sum_algTrace_basis_smul_star_basis]
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [TensorProduct.tmul_add, mul_add, map_add, hy₁, hy₂]
  | add t₁ t₂ ht₁ ht₂ =>
    simp only [mul_add, map_add, ht₁, ht₂]

/-- Channel density of a swapped-bloom composite $\omega \circ \overline{\mathrm{bloom}}_F$ for
arbitrary finite-dimensional $C^*$-algebras:
$\mathscr{D}[\omega \circ \overline{\mathrm{bloom}}_F] =
(\mathscr{D}[\omega] \otimes 1_{\mathcal{B}})(1_{\mathcal{Z}} \otimes \mathscr{D}[F])$. -/
theorem channelDensity_comp_swappedBloom (F : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] Z) :
    channelDensity (ω ∘ₗ swappedBloom F) =
      Algebra.TensorProduct.assoc ℂ ℂ ℂ Z A B (channelDensity ω ⊗ₜ[ℂ] (1 : B)) *
        ((1 : Z) ⊗ₜ[ℂ] channelDensity F) := by
  symm
  rw [eq_channelDensity_iff]
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul z y =>
    induction y using TensorProduct.inductionOn with
    | tmul a b =>
      rw [channelDensity_eq_sum_basis ω, TensorProduct.sum_tmul, map_sum, Finset.sum_mul,
        Finset.sum_mul, map_sum, channelState_tmul, LinearMap.comp_apply, swappedBloom_tmul]
      have hterm : ∀ γ : Idx Z,
          algTrace (Algebra.TensorProduct.assoc ℂ ℂ ℂ Z A B
              ((basis γ ⊗ₜ[ℂ] star (hsAdjoint ω (basis γ))) ⊗ₜ[ℂ] (1 : B)) *
              ((1 : Z) ⊗ₜ[ℂ] channelDensity F) *
              (z ⊗ₜ[ℂ] (a ⊗ₜ[ℂ] b))) =
            algTrace (basis γ * z) * algTrace (star (basis γ) * ω (F b * a)) := fun γ ↦ by
        rw [Algebra.TensorProduct.assoc_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          Algebra.TensorProduct.tmul_mul_tmul, algTrace_tmul]
        congr 1
        rw [mul_assoc, algTrace_mul_comm (star (hsAdjoint ω (basis γ)) ⊗ₜ[ℂ] (1 : B)), mul_assoc,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, algTrace_channelDensity_mul,
          channelState_tmul, mul_assoc, algTrace_mul_comm a, mul_assoc,
          algTrace_star_hsAdjoint_mul]
      simp_rw [hterm]
      have hsum :
          (∑ γ : Idx Z, algTrace (basis γ * z) * algTrace (star (basis γ) * ω (F b * a))) =
            algTrace ((∑ γ : Idx Z, algTrace (basis γ * z) • star (basis γ)) * ω (F b * a)) := by
        rw [Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [Algebra.smul_mul_assoc, map_smul, smul_eq_mul]
      rw [hsum, sum_algTrace_basis_smul_star_basis]
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [TensorProduct.tmul_add, mul_add, map_add, hy₁, hy₂]
  | add t₁ t₂ ht₁ ht₂ =>
    simp only [mul_add, map_add, ht₁, ht₂]

/-- Equivalence between bloom symmetry $\omega \circ \mathrm{bloom}_F =
\omega \circ \overline{\mathrm{bloom}}_F$ and density commutation of
$1_{\mathcal{Z}} \otimes \mathscr{D}[F]$ with $\mathscr{D}[\omega] \otimes 1_{\mathcal{B}}$
for arbitrary linear maps $F$ and $\omega$. -/
theorem comp_bloom_eq_comp_swappedBloom_iff_commute_channelDensity
    (F : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] Z) :
    ω ∘ₗ bloom F = ω ∘ₗ swappedBloom F ↔
      Commute ((1 : Z) ⊗ₜ[ℂ] channelDensity F)
        (Algebra.TensorProduct.assoc ℂ ℂ ℂ Z A B (channelDensity ω ⊗ₜ[ℂ] (1 : B))) := by
  have hinj : Function.Injective (channelDensityEquiv Z (A ⊗[ℂ] B)) :=
    (channelDensityEquiv Z (A ⊗[ℂ] B)).injective
  constructor
  · intro h
    have hcd := congrArg (channelDensityEquiv Z (A ⊗[ℂ] B)) h
    rw [channelDensityEquiv_apply, channelDensityEquiv_apply,
      channelDensity_comp_bloom, channelDensity_comp_swappedBloom] at hcd
    exact hcd
  · intro h
    apply hinj
    rw [channelDensityEquiv_apply, channelDensityEquiv_apply,
      channelDensity_comp_bloom, channelDensity_comp_swappedBloom]
    exact h

/-- Commutator form of bloom symmetry: $\omega \circ \mathrm{bloom}_F =
\omega \circ \overline{\mathrm{bloom}}_F$ if and only if
$[1_{\mathcal{Z}} \otimes \mathscr{D}[F], \mathscr{D}[\omega] \otimes 1_{\mathcal{B}}] = 0$. -/
theorem comp_bloom_eq_comp_swappedBloom_iff_commutator_eq_zero
    (F : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] Z) :
    ω ∘ₗ bloom F = ω ∘ₗ swappedBloom F ↔
      ((1 : Z) ⊗ₜ[ℂ] channelDensity F) *
          Algebra.TensorProduct.assoc ℂ ℂ ℂ Z A B (channelDensity ω ⊗ₜ[ℂ] (1 : B)) -
        Algebra.TensorProduct.assoc ℂ ℂ ℂ Z A B (channelDensity ω ⊗ₜ[ℂ] (1 : B)) *
          ((1 : Z) ⊗ₜ[ℂ] channelDensity F) = 0 := by
  rw [comp_bloom_eq_comp_swappedBloom_iff_commute_channelDensity, Commute, SemiconjBy,
    sub_eq_zero]

/-- If $(F, \omega)$ admits a classical model, then both $\omega \circ \mathrm{bloom}_F =
\omega \circ \overline{\mathrm{bloom}}_F$ and
$[1_{\mathcal{Z}} \otimes \mathscr{D}[F], \mathscr{D}[\omega] \otimes 1_{\mathcal{B}}] = 0$
hold. -/
theorem bloom_eq_and_commute_channelDensity_of_isEffectivelyClassical
    {F : B →ₗ[ℂ] A} {ω : A →ₗ[ℂ] Z} (h : IsEffectivelyClassical F ω) :
    ω ∘ₗ bloom F = ω ∘ₗ swappedBloom F ∧
      Commute ((1 : Z) ⊗ₜ[ℂ] channelDensity F)
        (Algebra.TensorProduct.assoc ℂ ℂ ℂ Z A B (channelDensity ω ⊗ₜ[ℂ] (1 : B))) := by
  have heq : ω ∘ₗ bloom F = ω ∘ₗ swappedBloom F :=
    (comp_swappedBloom_eq_comp_bloom_of_isEffectivelyClassical h).symm
  exact ⟨heq, (comp_bloom_eq_comp_swappedBloom_iff_commute_channelDensity F ω).mp heq⟩

/-- For a linear functional $\omega : \mathcal{A} \to \mathbb{C}$, its channel density in
$\mathbb{C} \otimes \mathcal{A}$ is $1 \otimes \mathscr{D}[\omega]$. -/
theorem channelDensity_functional_eq (ω : A →ₗ[ℂ] ℂ) :
    channelDensity ω = (1 : ℂ) ⊗ₜ[ℂ] functionalDensity ω := by
  symm
  rw [eq_channelDensity_iff]
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul z a =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, algTrace_tmul, algTrace_complex_apply,
      algTrace_functionalDensity_mul, channelState_tmul, algTrace_complex_apply]
  | add t₁ t₂ ht₁ ht₂ => simp [mul_add, ht₁, ht₂]

/-- Specialization of bloom symmetry to $\mathcal{Z} = \mathbb{C}$:
$\omega \circ \mathrm{bloom}_F = \omega \circ \overline{\mathrm{bloom}}_F$ if and only if
$[\mathscr{D}[F], \mathscr{D}[\omega] \otimes 1_{\mathcal{B}}] = 0$. -/
theorem comp_bloom_eq_comp_swappedBloom_iff_commute_functionalDensity
    (F : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] ℂ) :
    ω ∘ₗ bloom F = ω ∘ₗ swappedBloom F ↔
      Commute (channelDensity F) (functionalDensity ω ⊗ₜ[ℂ] (1 : B)) := by
  have hinj : Function.Injective (functionalDensityEquiv (A ⊗[ℂ] B)) :=
    (functionalDensityEquiv (A ⊗[ℂ] B)).injective
  constructor
  · intro h
    have hfd := congrArg (functionalDensityEquiv (A ⊗[ℂ] B)) h
    rw [functionalDensityEquiv_apply, functionalDensityEquiv_apply,
      functionalDensity_comp_bloom, functionalDensity_comp_swappedBloom] at hfd
    exact hfd
  · intro h
    apply hinj
    rw [functionalDensityEquiv_apply, functionalDensityEquiv_apply,
      functionalDensity_comp_bloom, functionalDensity_comp_swappedBloom]
    exact h

/-- For arbitrary finite-dimensional $C^*$-algebras, if $(F, \omega)$ is effectively classical with
$\omega : \mathcal{A} \to \mathbb{C}$, then $\mathscr{D}[F]$ commutes with
$\mathscr{D}[\omega] \otimes 1_{\mathcal{B}}$. -/
theorem commute_channelDensity_functionalDensity_of_isEffectivelyClassical
    {F : B →ₗ[ℂ] A} {ω : A →ₗ[ℂ] ℂ} (h : IsEffectivelyClassical F ω) :
    Commute (channelDensity F) (functionalDensity ω ⊗ₜ[ℂ] (1 : B)) :=
  (comp_bloom_eq_comp_swappedBloom_iff_commute_functionalDensity F ω).mp
    (comp_swappedBloom_eq_comp_bloom_of_isEffectivelyClassical h).symm

/-- Commutator form of density commutation in the effectively classical case:
$[\mathscr{D}[F], \mathscr{D}[\omega] \otimes 1_{\mathcal{B}}] = 0$ whenever $(F, \omega)$ is
effectively classical. -/
theorem commutator_channelDensity_eq_zero_of_isEffectivelyClassical
    {F : B →ₗ[ℂ] A} {ω : A →ₗ[ℂ] ℂ} (h : IsEffectivelyClassical F ω) :
    channelDensity F * (functionalDensity ω ⊗ₜ[ℂ] (1 : B)) -
      (functionalDensity ω ⊗ₜ[ℂ] (1 : B)) * channelDensity F = 0 :=
  sub_eq_zero.mpr (commute_channelDensity_functionalDensity_of_isEffectivelyClassical h)

end ChannelDensityBloom

/-! ### Orthonormal bases, rank-one projections, and diagonal subalgebras -/

section RankOneProjections

variable {m n : Type*}

/-- The rank-one operator $|u\rangle\langle v| \in \mathbb{M}_m(\mathbb{C})$ associated with
vectors $u, v \in \mathbb{C}^m$, with matrix entries $(|u\rangle\langle v|)_{rs} =
u_r \overline{v_s}$. -/
def ketBra (u v : EuclideanSpace ℂ m) : Matrix m m ℂ :=
  Matrix.vecMulVec u (star ⇑v)

/-- Matrix entry of `ketBra u v`. -/
theorem ketBra_apply (u v : EuclideanSpace ℂ m) (r s : m) :
    ketBra u v r s = u r * star (v s) := by rfl

/-- Adjoint of a rank-one operator: $(|u\rangle\langle v|)^\dagger = |v\rangle\langle u|$. -/
@[simp]
theorem star_ketBra (u v : EuclideanSpace ℂ m) : star (ketBra u v) = ketBra v u := by
  ext r s
  change star (ketBra u v s r) = ketBra v u r s
  simp [ketBra_apply, mul_comm]

/-- The rank-one orthogonal projection $P_u = |u\rangle\langle u| \in \mathbb{M}_m(\mathbb{C})$. -/
def rankOneProj (u : EuclideanSpace ℂ m) : Matrix m m ℂ := ketBra u u

/-- Matrix entry of `rankOneProj u`. -/
theorem rankOneProj_apply (u : EuclideanSpace ℂ m) (r s : m) :
    rankOneProj u r s = u r * star (u s) := by rfl

/-- Every rank-one projection $|u\rangle\langle u|$ is self-adjoint. -/
@[simp]
theorem star_rankOneProj (u : EuclideanSpace ℂ m) : star (rankOneProj u) = rankOneProj u := by
  rw [rankOneProj, star_ketBra]

variable [Fintype m]

/-- Multiplication of rank-one operators:
$|u\rangle\langle v| \cdot |w\rangle\langle z| = \langle v, w \rangle |u\rangle\langle z|$. -/
theorem ketBra_mul_ketBra (u v w z : EuclideanSpace ℂ m) :
    ketBra u v * ketBra w z = inner ℂ v w • ketBra u z := by
  ext r t
  simp only [Matrix.mul_apply, ketBra_apply, Matrix.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- Action of a rank-one operator on a vector:
$(|u\rangle\langle v|) w = \langle v, w \rangle u$. -/
theorem ketBra_mulVec (u v w : EuclideanSpace ℂ m) :
    (ketBra u v).mulVec ⇑w = inner ℂ v w • ⇑u := by
  ext r
  simp only [Matrix.mulVec, dotProduct, ketBra_apply, Pi.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, Pi.star_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- Matrix trace of a rank-one operator:
$\mathrm{tr}(|u\rangle\langle v|) = \langle v, u \rangle$. -/
theorem trace_ketBra (u v : EuclideanSpace ℂ m) : (ketBra u v).trace = inner ℂ v u := by
  rw [Matrix.trace]
  simp [Matrix.diag_apply, ketBra_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]

/-- Idempotence of basis rank-one projections: $P_i^2 = P_i$. -/
@[simp]
theorem rankOneProj_mul_same (e : OrthonormalBasis m ℂ (EuclideanSpace ℂ m)) (i : m) :
    rankOneProj (e i) * rankOneProj (e i) = rankOneProj (e i) := by
  classical
  simp only [rankOneProj, ketBra_mul_ketBra, orthonormal_iff_ite.mp e.orthonormal i i,
    ↓reduceIte, one_smul]

/-- Mutual orthogonality of distinct basis rank-one projections: $P_i P_j = 0$ for $i \ne j$. -/
theorem rankOneProj_mul_of_ne (e : OrthonormalBasis m ℂ (EuclideanSpace ℂ m)) {i j : m}
    (hij : i ≠ j) : rankOneProj (e i) * rankOneProj (e j) = 0 := by
  classical
  simp only [rankOneProj, ketBra_mul_ketBra, orthonormal_iff_ite.mp e.orthonormal i j,
    hij, ↓reduceIte, zero_smul]

/-- Each basis rank-one projection has unit matrix trace: $\mathrm{tr}(P_i) = 1$. -/
@[simp]
theorem trace_rankOneProj (e : OrthonormalBasis m ℂ (EuclideanSpace ℂ m)) (i : m) :
    (rankOneProj (e i)).trace = 1 := by
  classical
  simp only [rankOneProj, trace_ketBra, orthonormal_iff_ite.mp e.orthonormal i i, ↓reduceIte]

/-- Multiplication of a basis projection with a diagonal combination extracts its coefficient. -/
theorem rankOneProj_mul_sum_smul (e : OrthonormalBasis m ℂ (EuclideanSpace ℂ m))
    (c : m → ℂ) (i : m) :
    rankOneProj (e i) * (∑ j : m, c j • rankOneProj (e j)) = c i • rankOneProj (e i) := by
  classical
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · rw [Matrix.mul_smul, rankOneProj_mul_same]
  · intro j _ hji
    rw [Matrix.mul_smul, rankOneProj_mul_of_ne e (Ne.symm hji), smul_zero]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- A matrix whose eigenvectors are an orthonormal basis `e` with eigenvalues `c` equals
$\sum_i c_i |e_i\rangle\langle e_i|$. -/
theorem matrix_eq_sum_rankOneProj_of_mulVec (e : OrthonormalBasis m ℂ (EuclideanSpace ℂ m))
    {M : Matrix m m ℂ} {c : m → ℂ} (hM : ∀ i : m, M.mulVec ⇑(e i) = c i • ⇑(e i)) :
    M = ∑ i : m, c i • rankOneProj (e i) := by
  classical
  apply Matrix.toEuclideanLin.injective
  apply e.toBasis.ext
  intro j
  apply PiLp.ext
  intro r
  simp only [OrthonormalBasis.coe_toBasis]
  have h1 : (Matrix.toEuclideanLin M (e j)) r = (M.mulVec ⇑(e j)) r := rfl
  have h2 : (Matrix.toEuclideanLin (∑ i : m, c i • rankOneProj (e i)) (e j)) r =
      ((∑ i : m, c i • rankOneProj (e i)).mulVec ⇑(e j)) r := rfl
  rw [h1, h2, hM j, Matrix.sum_mulVec, Finset.sum_apply, Finset.sum_eq_single j]
  · rw [Matrix.smul_mulVec, rankOneProj, ketBra_mulVec,
      orthonormal_iff_ite.mp e.orthonormal j j]
    simp
  · intro i _ hij
    rw [Matrix.smul_mulVec, rankOneProj, ketBra_mulVec,
      orthonormal_iff_ite.mp e.orthonormal i j]
    simp [hij]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- A matrix $M \in \mathbb{M}_m(\mathbb{C})$ is diagonal in an orthonormal basis `e` if it is a
linear combination of the rank-one projections $|e_i\rangle\langle e_i|$. -/
def IsDiagonalInBasis (e : OrthonormalBasis m ℂ (EuclideanSpace ℂ m))
    (M : Matrix m m ℂ) : Prop :=
  ∃ c : m → ℂ, M = ∑ i : m, c i • rankOneProj (e i)

/-- Characterization of `IsDiagonalInBasis`. -/
theorem isDiagonalInBasis_iff (e : OrthonormalBasis m ℂ (EuclideanSpace ℂ m))
    (M : Matrix m m ℂ) :
    IsDiagonalInBasis e M ↔ ∃ c : m → ℂ, M = ∑ i : m, c i • rankOneProj (e i) := by exact Iff.rfl

/-- An element $X \in \mathbb{M}_m(\mathbb{C}) \otimes \mathbb{M}_n(\mathbb{C})$ is diagonal in
the tensor-product orthonormal basis $\{e_i \otimes \epsilon_k\}$ if it is a linear combination of
the projections $|e_i\rangle\langle e_i| \otimes |\epsilon_k\rangle\langle \epsilon_k|$. -/
def IsTensorDiagonalInBases [Fintype n]
    (e : OrthonormalBasis m ℂ (EuclideanSpace ℂ m))
    (ε : OrthonormalBasis n ℂ (EuclideanSpace ℂ n))
    (X : Matrix m m ℂ ⊗[ℂ] Matrix n n ℂ) : Prop :=
  ∃ c : n → m → ℂ,
    X = ∑ i : m, ∑ k : n, c k i • (rankOneProj (e i) ⊗ₜ[ℂ] rankOneProj (ε k))

/-- Characterization of `IsTensorDiagonalInBases`. -/
theorem isTensorDiagonalInBases_iff [Fintype n]
    (e : OrthonormalBasis m ℂ (EuclideanSpace ℂ m))
    (ε : OrthonormalBasis n ℂ (EuclideanSpace ℂ n))
    (X : Matrix m m ℂ ⊗[ℂ] Matrix n n ℂ) :
    IsTensorDiagonalInBases e ε X ↔
      ∃ c : n → m → ℂ,
        X = ∑ i : m, ∑ k : n, c k i • (rankOneProj (e i) ⊗ₜ[ℂ] rankOneProj (ε k)) := by
  exact Iff.rfl

variable [DecidableEq m]

/-- Canonical trace of a rank-one operator:
$\mathrm{tr}(|u\rangle\langle v|) = \langle v, u \rangle$. -/
theorem algTrace_ketBra (u v : EuclideanSpace ℂ m) :
    algTrace (ketBra u v) = inner ℂ v u := by
  rw [algTrace_matrix_apply, trace_ketBra]

/-- Every rank-one projection $|u\rangle\langle u|$ is positive in $\mathbb{M}_m(\mathbb{C})$. -/
theorem isPositive_rankOneProj (u : EuclideanSpace ℂ m) : IsPositive (rankOneProj u) := by
  rw [isPositive_matrix_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨star_rankOneProj u, fun w ↦ ?_⟩
  set z : ℂ := ∑ s : m, star (u s) * w s
  have hval : star w ⬝ᵥ (rankOneProj u).mulVec w = star z * z := by
    simp only [dotProduct, Matrix.mulVec, rankOneProj_apply, Pi.star_apply, z, star_sum,
      star_mul', star_star]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  rw [hval]
  exact star_mul_self_nonneg z

/-- Each basis rank-one projection has unit canonical trace: $\mathrm{tr}(P_i) = 1$. -/
theorem algTrace_rankOneProj (e : OrthonormalBasis m ℂ (EuclideanSpace ℂ m)) (i : m) :
    algTrace (rankOneProj (e i)) = 1 := by
  rw [algTrace_matrix_apply, trace_rankOneProj]

/-- Completeness of basis rank-one projections: $\sum_i |e_i\rangle\langle e_i| = \mathds{1}_m$. -/
theorem sum_rankOneProj (e : OrthonormalBasis m ℂ (EuclideanSpace ℂ m)) :
    ∑ i : m, rankOneProj (e i) = 1 := by
  let U : Matrix m m ℂ := (EuclideanSpace.basisFun m ℂ).toBasis.toMatrix e.toBasis
  have hU : U * Uᴴ = 1 :=
    (EuclideanSpace.basisFun m ℂ).toMatrix_orthonormalBasis_self_mul_conjTranspose e
  rw [← hU]
  ext r s
  simp only [Matrix.sum_apply, rankOneProj_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, U]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hentry : ∀ t : m,
      (EuclideanSpace.basisFun m ℂ).toBasis.toMatrix e.toBasis t i = e i t := fun t ↦ by
    simp [Module.Basis.toMatrix_apply]
  rw [hentry r, hentry s]

/-- Trace pairing of a basis projection with a diagonal combination extracts its coefficient. -/
theorem algTrace_rankOneProj_mul_sum_smul (e : OrthonormalBasis m ℂ (EuclideanSpace ℂ m))
    (c : m → ℂ) (i : m) :
    algTrace (rankOneProj (e i) * (∑ j : m, c j • rankOneProj (e j))) = c i := by
  rw [rankOneProj_mul_sum_smul, map_smul, algTrace_rankOneProj, smul_eq_mul, mul_one]

/-- Compression by a rank-one projection: $P_i M P_i = \mathrm{tr}(P_i M) P_i$. -/
theorem rankOneProj_mul_self_eq_algTrace_smul (e : OrthonormalBasis m ℂ (EuclideanSpace ℂ m))
    (i : m) (M : Matrix m m ℂ) :
    rankOneProj (e i) * M * rankOneProj (e i) =
      algTrace (rankOneProj (e i) * M) • rankOneProj (e i) := by
  ext r s
  simp only [Matrix.mul_apply, rankOneProj_apply, Matrix.smul_apply, smul_eq_mul,
    algTrace_matrix_apply, Matrix.trace, Matrix.diag_apply]
  calc ∑ b : m, (∑ a : m, e i r * star (e i a) * M a b) * (e i b * star (e i s))
    _ = ∑ b : m, ∑ a : m, (e i b * star (e i a) * M a b) * (e i r * star (e i s)) := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        ring
    _ = (∑ b : m, ∑ a : m, e i b * star (e i a) * M a b) * (e i r * star (e i s)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ ↦ (Finset.sum_mul _ _ _).symm

/-- Diagonal embedding $\mathbb{C}^m \to_{\star\text{-alg}} \mathbb{M}_m(\mathbb{C})$ sending
$c \mapsto \sum_i c_i |e_i\rangle\langle e_i|$. -/
def diagMap (e : OrthonormalBasis m ℂ (EuclideanSpace ℂ m)) :
    (m → ℂ) →⋆ₐ[ℂ] Matrix m m ℂ where
  toFun c := ∑ i : m, c i • rankOneProj (e i)
  map_one' := by simpa using sum_rankOneProj e
  map_mul' c d := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.smul_mul_assoc, rankOneProj_mul_sum_smul, smul_smul, Pi.mul_apply]
  map_zero' := by simp
  map_add' c d := by simp [add_smul, Finset.sum_add_distrib]
  commutes' z := by
    change ∑ i : m, z • rankOneProj (e i) = algebraMap ℂ (Matrix m m ℂ) z
    rw [Algebra.algebraMap_eq_smul_one, ← sum_rankOneProj e, Finset.smul_sum]
  map_star' c := by
    rw [star_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [star_smul, star_rankOneProj, Pi.star_apply]

/-- Evaluation of `diagMap e`. -/
theorem diagMap_apply (e : OrthonormalBasis m ℂ (EuclideanSpace ℂ m)) (c : m → ℂ) :
    diagMap e c = ∑ i : m, c i • rankOneProj (e i) := by rfl

/-- The commutative $C^*$-subalgebra $\mathrm{span}_i \{|e_i\rangle\langle e_i|\} \subseteq
\mathbb{M}_m(\mathbb{C})$ of matrices diagonal in an orthonormal basis `e`. -/
def diagSubalgebra (e : OrthonormalBasis m ℂ (EuclideanSpace ℂ m)) :
    StarSubalgebra ℂ (Matrix m m ℂ) :=
  (diagMap e).range

/-- `diagSubalgebra e` is a commutative $^*$-subalgebra. -/
theorem isCommutativeStarSubalgebra_diagSubalgebra
    (e : OrthonormalBasis m ℂ (EuclideanSpace ℂ m)) :
    IsCommutativeStarSubalgebra (diagSubalgebra e) := by
  rw [isCommutativeStarSubalgebra_iff]
  rintro ⟨_, ⟨c, rfl⟩⟩ ⟨_, ⟨d, rfl⟩⟩
  apply Subtype.ext
  change diagMap e c * diagMap e d = diagMap e d * diagMap e c
  rw [← map_mul, ← map_mul, mul_comm]

/-- The pinching conditional expectation $E_e(M) = \sum_i P_i M P_i$ onto `diagSubalgebra e`. -/
def pinchMap (e : OrthonormalBasis m ℂ (EuclideanSpace ℂ m)) :
    Matrix m m ℂ →ₗ[ℂ] diagSubalgebra e where
  toFun M := ⟨diagMap e (fun i ↦ algTrace (rankOneProj (e i) * M)), ⟨_, rfl⟩⟩
  map_add' M₁ M₂ := by
    apply Subtype.ext
    change ∑ i, algTrace (rankOneProj (e i) * (M₁ + M₂)) • rankOneProj (e i) =
      ∑ i, algTrace (rankOneProj (e i) * M₁) • rankOneProj (e i) +
      ∑ i, algTrace (rankOneProj (e i) * M₂) • rankOneProj (e i)
    simp [mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' z M := by
    apply Subtype.ext
    change ∑ i, algTrace (rankOneProj (e i) * (z • M)) • rankOneProj (e i) =
      z • ∑ i, algTrace (rankOneProj (e i) * M) • rankOneProj (e i)
    simp [Algebra.mul_smul_comm, smul_smul, Finset.smul_sum]

/-- Explicit pinching formula: $E_e(M) = \sum_i P_i M P_i$. -/
theorem coe_pinchMap_apply (e : OrthonormalBasis m ℂ (EuclideanSpace ℂ m)) (M : Matrix m m ℂ) :
    (pinchMap e M : Matrix m m ℂ) = ∑ i : m, rankOneProj (e i) * M * rankOneProj (e i) := by
  change ∑ i : m, algTrace (rankOneProj (e i) * M) • rankOneProj (e i) = _
  refine Finset.sum_congr rfl fun i _ ↦ (rankOneProj_mul_self_eq_algTrace_smul e i M).symm

/-- The pinching map $E_e : \mathbb{M}_m(\mathbb{C}) \to \mathrm{diagSubalgebra}(e)$ is a
conditional expectation. -/
theorem isConditionalExpectation_pinchMap (e : OrthonormalBasis m ℂ (EuclideanSpace ℂ m)) :
    IsConditionalExpectation (diagSubalgebra e) (pinchMap e) := by
  rw [isConditionalExpectation_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [isPositiveMap_iff]
    intro M hM
    rw [← isPositive_coe_iff_of_isCommutativeStarSubalgebra
      (isCommutativeStarSubalgebra_diagSubalgebra e), coe_pinchMap_apply]
    refine Finset.sum_induction _ IsPositive (fun _ _ ha hb ↦ ha.add hb) isPositive_zero ?_
    intro i _
    have hpos := hM.conj_star_mul_mul (rankOneProj (e i))
    rwa [star_rankOneProj] at hpos
  · rw [isUnitalMap_iff]
    apply Subtype.ext
    change ∑ i : m, algTrace (rankOneProj (e i) * 1) • rankOneProj (e i) = 1
    simp [sum_rankOneProj]
  · rintro ⟨_, ⟨c, rfl⟩⟩
    apply Subtype.ext
    change ∑ i : m, algTrace (rankOneProj (e i) * diagMap e c) • rankOneProj (e i) = diagMap e c
    rw [diagMap_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [algTrace_rankOneProj_mul_sum_smul]

end RankOneProjections

/-! ### Simultaneous diagonalization of orthogonal projections and supported densities -/

section SimultaneousDiag

/-- Given mutually orthogonal Hermitian projections $\{P_i\}_{i \in \mathrm{Fin}\,k}$ summing to
$\mathds{1}_m$ and positive unit-trace matrices $\sigma_i \in P_i \mathbb{M}_m(\mathbb{C}) P_i$,
there exists a single orthonormal basis `e` of $\mathbb{C}^m$ simultaneously diagonalizing every
$P_i$ and every $\sigma_i$. -/
theorem exists_simultaneous_orthonormalBasis {m : Type*} [Fintype m] [DecidableEq m]
    {k : ℕ} (P σ : Fin k → Matrix m m ℂ)
    (hP_star : ∀ i, star (P i) = P i)
    (hP_idem : ∀ i, P i * P i = P i)
    (hP_orth : ∀ i j, i ≠ j → P i * P j = 0)
    (hP_sum : ∑ i : Fin k, P i = 1)
    (hσ_pos : ∀ i, IsPositive (σ i))
    (hσ_tr : ∀ i, algTrace (σ i) = 1)
    (hPσ : ∀ i, P i * σ i = σ i)
    (hσP : ∀ i, σ i * P i = σ i) :
    ∃ (e : OrthonormalBasis m ℂ (EuclideanSpace ℂ m)) (blk : m → Fin k) (s : m → ℝ),
      (∀ i : Fin k, P i = ∑ r : m, (if blk r = i then (1 : ℂ) else 0) • rankOneProj (e r)) ∧
      (∀ i : Fin k, σ i = ∑ r : m, (if blk r = i then (s r : ℂ) else 0) • rankOneProj (e r)) ∧
      (∀ r : m, 0 ≤ s r ∧ s r ≤ 1) := by
  let coeff : Fin k → ℝ := fun i ↦ (3 * (i.val + 1) : ℝ)
  let H : Matrix m m ℂ := ∑ i : Fin k, ((coeff i : ℂ) • P i + σ i)
  have hH_herm : H.IsHermitian := by
    change star H = H
    simp only [H, star_sum, star_add, star_smul, Complex.star_def, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hP_star i, (hσ_pos i).isSelfAdjoint.star_eq]
  have hPH : ∀ i : Fin k, P i * H = (coeff i : ℂ) • P i + σ i := fun i ↦ by
    simp only [H, Finset.mul_sum]
    rw [Finset.sum_eq_single i]
    · rw [mul_add, Algebra.mul_smul_comm, hP_idem i, hPσ i]
    · intro j _ hji
      rw [mul_add, Algebra.mul_smul_comm, hP_orth i j (Ne.symm hji), smul_zero, zero_add,
        ← hPσ j, ← mul_assoc, hP_orth i j (Ne.symm hji), zero_mul]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have hHP : ∀ i : Fin k, H * P i = (coeff i : ℂ) • P i + σ i := fun i ↦ by
    simp only [H, Finset.sum_mul]
    rw [Finset.sum_eq_single i]
    · rw [add_mul, Algebra.smul_mul_assoc, hP_idem i, hσP i]
    · intro j _ hji
      rw [add_mul, Algebra.smul_mul_assoc, hP_orth j i hji, smul_zero, zero_add,
        ← hσP j, mul_assoc, hP_orth j i hji, mul_zero]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  let e : OrthonormalBasis m ℂ (EuclideanSpace ℂ m) := hH_herm.eigenvectorBasis
  let ev : m → ℝ := hH_herm.eigenvalues
  have hev : ∀ r : m, H.mulVec ⇑(e r) = (ev r : ℂ) • ⇑(e r) := fun r ↦ by
    simpa [e, ev, Complex.real_smul] using hH_herm.mulVec_eigenvectorBasis r
  have hbound : ∀ (r : m) (i : Fin k), (P i).mulVec ⇑(e r) ≠ 0 →
      coeff i ≤ ev r ∧ ev r ≤ coeff i + 1 := by
    intro r i hne
    set w : m → ℂ := (P i).mulVec ⇑(e r)
    have hPw : (P i).mulVec w = w := by rw [Matrix.mulVec_mulVec, hP_idem i]
    have hHw₁ : H.mulVec w = (ev r : ℂ) • w := by
      calc H.mulVec w = (H * P i).mulVec ⇑(e r) := by rw [Matrix.mulVec_mulVec]
        _ = (P i * H).mulVec ⇑(e r) := by rw [hHP i, hPH i]
        _ = (P i).mulVec (H.mulVec ⇑(e r)) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = (P i).mulVec ((ev r : ℂ) • ⇑(e r)) := by rw [hev r]
        _ = (ev r : ℂ) • w := by rw [Matrix.mulVec_smul]
    have hHw₂ : H.mulVec w = (coeff i : ℂ) • w + (σ i).mulVec w := by
      calc H.mulVec w = (H * P i).mulVec w := by rw [← Matrix.mulVec_mulVec, hPw]
        _ = ((coeff i : ℂ) • P i + σ i).mulVec w := by rw [hHP i]
        _ = (coeff i : ℂ) • w + (σ i).mulVec w := by
            rw [Matrix.add_mulVec, Matrix.smul_mulVec, hPw]
    have hσw : (σ i).mulVec w = ((ev r - coeff i : ℝ) : ℂ) • w := by
      rw [Complex.ofReal_sub, sub_smul]
      exact eq_sub_of_add_eq' (hHw₂.symm.trans hHw₁)
    have hnorm : 0 < (star w ⬝ᵥ w).re ∧ (star w ⬝ᵥ w).im = 0 := by
      have hge : ∀ t ∈ Finset.univ, 0 ≤ (star (w t) * w t).re := fun t _ ↦
        (isPositive_complex_iff _).mp (isPositive_star_mul_self (w t)) |>.1
      have him : (star w ⬝ᵥ w).im = 0 := by
        simp only [dotProduct, Pi.star_apply, Complex.im_sum]
        exact Finset.sum_eq_zero fun t _ ↦
          (isPositive_complex_iff _).mp (isPositive_star_mul_self (w t)) |>.2
      refine ⟨lt_of_le_of_ne (by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        exact Finset.sum_nonneg hge) fun h0 ↦ hne ?_, him⟩
      funext t
      have ht : (star (w t) * w t).re = 0 := by
        have hsum0 : ∑ a : m, (star (w a) * w a).re = 0 := by
          simpa [dotProduct, Pi.star_apply, Complex.re_sum] using h0.symm
        exact (Finset.sum_eq_zero_iff_of_nonneg hge).mp hsum0 t (Finset.mem_univ t)
      have hsq : (w t).re ^ 2 + (w t).im ^ 2 = 0 := by
        simpa [Complex.star_def, Complex.mul_re, sq] using ht
      have hre0 : (w t).re = 0 :=
        sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (w t).im]) (sq_nonneg _))
      have him0 : (w t).im = 0 :=
        sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (w t).re]) (sq_nonneg _))
      exact Complex.ext hre0 him0
    have hpsd₁ : (σ i).PosSemidef := (isPositive_matrix_iff _).mp (hσ_pos i)
    have hq₁ := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd₁).2 w
    rw [hσw, dotProduct_smul, smul_eq_mul] at hq₁
    have hre₁ : 0 ≤ (ev r - coeff i) * (star w ⬝ᵥ w).re := by
      have h := (Complex.le_def.mp hq₁).1
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
      simpa using h
    have hsub_pos : IsPositive ((1 : Matrix m m ℂ) - σ i) := by
      have h := (hσ_pos i).sub_le_algTrace_smul_one
      rw [hσ_tr i] at h
      simpa using h
    have hpsd₂ : ((1 : Matrix m m ℂ) - σ i).PosSemidef := (isPositive_matrix_iff _).mp hsub_pos
    have hq₂ := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd₂).2 w
    have hsubw : ((1 : Matrix m m ℂ) - σ i).mulVec w = ((1 - (ev r - coeff i) : ℝ) : ℂ) • w := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hσw]
      rw [Complex.ofReal_sub (1 : ℝ), Complex.ofReal_one, sub_smul, one_smul]
    rw [hsubw, dotProduct_smul, smul_eq_mul] at hq₂
    have hre₂ : 0 ≤ (1 - (ev r - coeff i)) * (star w ⬝ᵥ w).re := by
      have h := (Complex.le_def.mp hq₂).1
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
      simpa using h
    have hle₁ : 0 ≤ ev r - coeff i := nonneg_of_mul_nonneg_left hre₁ hnorm.1
    have hle₂ : 0 ≤ 1 - (ev r - coeff i) := nonneg_of_mul_nonneg_left hre₂ hnorm.1
    exact ⟨by linarith, by linarith⟩
  have hex : ∀ r : m, ∃ i : Fin k, (P i).mulVec ⇑(e r) ≠ 0 := fun r ↦ by
    by_contra hall
    push Not at hall
    have hv0 : (⇑(e r) : m → ℂ) = 0 := by
      calc (⇑(e r) : m → ℂ) = (1 : Matrix m m ℂ).mulVec ⇑(e r) := (Matrix.one_mulVec _).symm
        _ = (∑ i : Fin k, P i).mulVec ⇑(e r) := by rw [hP_sum]
        _ = ∑ i : Fin k, (P i).mulVec ⇑(e r) := Matrix.sum_mulVec _ _ _
        _ = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
    have hne : e r ≠ 0 := e.orthonormal.ne_zero r
    exact hne (PiLp.ext fun t ↦ congrFun hv0 t)
  let blk : m → Fin k := fun r ↦ (hex r).choose
  let s : m → ℝ := fun r ↦ ev r - coeff (blk r)
  have huniq : ∀ (r : m) (j : Fin k), j ≠ blk r → (P j).mulVec ⇑(e r) = 0 := by
    intro r j hj
    by_contra hne
    have h1 := hbound r (blk r) (hex r).choose_spec
    have h2 := hbound r j hne
    have hval : (3 * (j.val + 1) : ℝ) ≤ (3 * ((blk r).val + 1) : ℝ) + 1 ∧
        (3 * ((blk r).val + 1) : ℝ) ≤ (3 * (j.val + 1) : ℝ) + 1 :=
      ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩
    have hnat1 : 3 * (j.val + 1) ≤ 3 * ((blk r).val + 1) + 1 := by exact_mod_cast hval.1
    have hnat2 : 3 * ((blk r).val + 1) ≤ 3 * (j.val + 1) + 1 := by exact_mod_cast hval.2
    exact hj (Fin.ext (by omega))
  have hP_act : ∀ (i : Fin k) (r : m),
      (P i).mulVec ⇑(e r) = (if blk r = i then (1 : ℂ) else 0) • ⇑(e r) := by
    intro i r
    by_cases hri : blk r = i
    · subst hri
      simp only [↓reduceIte, one_smul]
      calc (P (blk r)).mulVec ⇑(e r)
        _ = ∑ j : Fin k, (P j).mulVec ⇑(e r) := by
            symm
            rw [Finset.sum_eq_single (blk r)]
            · intro j _ hj; exact huniq r j hj
            · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
        _ = (∑ j : Fin k, P j).mulVec ⇑(e r) := (Matrix.sum_mulVec _ _ _).symm
        _ = (1 : Matrix m m ℂ).mulVec ⇑(e r) := by rw [hP_sum]
        _ = ⇑(e r) := Matrix.one_mulVec _
    · simp only [hri, ↓reduceIte, zero_smul]
      exact huniq r i (Ne.symm hri)
  have hσ_act : ∀ (i : Fin k) (r : m),
      (σ i).mulVec ⇑(e r) = (if blk r = i then (s r : ℂ) else 0) • ⇑(e r) := by
    intro i r
    by_cases hri : blk r = i
    · subst hri
      simp only [↓reduceIte, s]
      have hPr : (P (blk r)).mulVec ⇑(e r) = ⇑(e r) := by simpa using hP_act (blk r) r
      have hHw : H.mulVec ⇑(e r) = (coeff (blk r) : ℂ) • ⇑(e r) + (σ (blk r)).mulVec ⇑(e r) := by
        calc H.mulVec ⇑(e r)
          _ = H.mulVec ((P (blk r)).mulVec ⇑(e r)) := by rw [hPr]
          _ = (H * P (blk r)).mulVec ⇑(e r) := Matrix.mulVec_mulVec _ _ _
          _ = ((coeff (blk r) : ℂ) • P (blk r) + σ (blk r)).mulVec ⇑(e r) := by rw [hHP (blk r)]
          _ = (coeff (blk r) : ℂ) • ⇑(e r) + (σ (blk r)).mulVec ⇑(e r) := by
              rw [Matrix.add_mulVec, Matrix.smul_mulVec, hPr]
      rw [Complex.ofReal_sub, sub_smul]
      exact eq_sub_of_add_eq' (hHw.symm.trans (hev r))
    · simp only [hri, ↓reduceIte, zero_smul]
      rw [← hσP i, ← Matrix.mulVec_mulVec, huniq r i (Ne.symm hri), Matrix.mulVec_zero]
  refine ⟨e, blk, s, fun i ↦ matrix_eq_sum_rankOneProj_of_mulVec e (hP_act i),
    fun i ↦ matrix_eq_sum_rankOneProj_of_mulVec e (hσ_act i), fun r ↦ ?_⟩
  have hb := hbound r (blk r) (hex r).choose_spec
  exact ⟨by dsimp [s]; linarith [hb.1], by dsimp [s]; linarith [hb.2]⟩

end SimultaneousDiag

/-! ### Simultaneous diagonalization characterization on complex matrix algebras -/

section QuantumClassical

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Action of a channel $F : \mathbb{M}_n(\mathbb{C}) \to \mathbb{M}_m(\mathbb{C})$ whose channel
density is diagonal in $\{|e_i\rangle\langle e_i| \otimes |\epsilon_k\rangle\langle \epsilon_k|\}$:
$F(N) = \sum_{i, k} f_{ki} \mathrm{tr}(Q_k N) P_i$. -/
theorem apply_eq_of_channelDensity_eq_sum
    {F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ}
    {e : OrthonormalBasis m ℂ (EuclideanSpace ℂ m)}
    {ε : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)}
    {f : n → m → ℝ}
    (hF : channelDensity F =
      ∑ i : m, ∑ k : n, (f k i : ℂ) • (rankOneProj (e i) ⊗ₜ[ℂ] rankOneProj (ε k)))
    (N : Matrix n n ℂ) :
    F N = ∑ i : m,
      (∑ k : n, (f k i : ℂ) * algTrace (rankOneProj (ε k) * N)) • rankOneProj (e i) := by
  apply eq_of_forall_algTrace_mul_left_eq
  intro M
  calc algTrace (M * F N)
    _ = channelState F (M ⊗ₜ[ℂ] N) := rfl
    _ = algTrace (channelDensity F * (M ⊗ₜ[ℂ] N)) := (algTrace_channelDensity_mul F _).symm
    _ = ∑ i : m, ∑ k : n,
          (f k i : ℂ) * algTrace (rankOneProj (e i) * M) * algTrace (rankOneProj (ε k) * N) := by
        rw [hF, Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, map_smul, algTrace_tmul,
          smul_eq_mul, mul_assoc]
    _ = algTrace (M * ∑ i : m,
          (∑ k : n, (f k i : ℂ) * algTrace (rankOneProj (ε k) * N)) • rankOneProj (e i)) := by
        rw [Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Algebra.mul_smul_comm, map_smul, smul_eq_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [algTrace_mul_comm M (rankOneProj (e i))]
        ring

/-- Evaluation of a diagonal channel on basis matrix units $|\epsilon_k\rangle\langle \epsilon_l|$:
$F(|\epsilon_k\rangle\langle \epsilon_l|) = \delta_{kl} \sum_i f_{ki} P_i$. -/
theorem apply_ketBra_of_channelDensity_eq_sum
    {F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ}
    {e : OrthonormalBasis m ℂ (EuclideanSpace ℂ m)}
    {ε : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)}
    {f : n → m → ℝ}
    (hF : channelDensity F =
      ∑ i : m, ∑ k : n, (f k i : ℂ) • (rankOneProj (e i) ⊗ₜ[ℂ] rankOneProj (ε k)))
    (k l : n) :
    F (ketBra (ε k) (ε l)) =
      if k = l then ∑ i : m, (f k i : ℂ) • rankOneProj (e i) else 0 := by
  rw [apply_eq_of_channelDensity_eq_sum hF]
  have htr : ∀ r : n, algTrace (rankOneProj (ε r) * ketBra (ε k) (ε l)) =
      if r = k ∧ k = l then 1 else 0 := fun r ↦ by
    rw [rankOneProj, ketBra_mul_ketBra, map_smul, algTrace_ketBra, smul_eq_mul,
      orthonormal_iff_ite.mp ε.orthonormal r k, orthonormal_iff_ite.mp ε.orthonormal l r]
    by_cases hrk : r = k
    · subst hrk
      by_cases hkl : r = l
      · subst hkl; simp
      · simp [hkl, Ne.symm hkl]
    · simp [hrk]
  simp_rw [htr]
  by_cases hkl : k = l
  · subst hkl
    simp only [↓reduceIte, and_true]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [Finset.sum_eq_single k]
    · simp
    · intro r _ hrk; simp [hrk]
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  · simp [hkl]

/-- If $\rho = \mathscr{D}[\omega]$ and $\mathscr{D}[F]$ are diagonal in orthonormal bases
$\{e_i\}$ and $\{\epsilon_k\}$, then $\theta = \mathscr{D}[\omega \circ F] = F^*(\rho)$ is
automatically diagonal in $\{\epsilon_k\}$ with eigenvalues $q_k = \sum_i f_{ki} p_i$. -/
theorem functionalDensity_comp_eq_sum_of_diagonal
    {F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} {ω : Matrix m m ℂ →ₗ[ℂ] ℂ}
    {e : OrthonormalBasis m ℂ (EuclideanSpace ℂ m)}
    {ε : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)}
    {p : m → ℝ} {f : n → m → ℝ}
    (hω : functionalDensity ω = ∑ i : m, (p i : ℂ) • rankOneProj (e i))
    (hF : channelDensity F =
      ∑ i : m, ∑ k : n, (f k i : ℂ) • (rankOneProj (e i) ⊗ₜ[ℂ] rankOneProj (ε k))) :
    functionalDensity (ω ∘ₗ F) =
      ∑ k : n, ((∑ i : m, f k i * p i : ℝ) : ℂ) • rankOneProj (ε k) := by
  symm
  rw [eq_functionalDensity_iff]
  intro N
  rw [LinearMap.comp_apply, ← algTrace_functionalDensity_mul ω (F N),
    apply_eq_of_channelDensity_eq_sum hF N, Finset.mul_sum, map_sum]
  have hL :
      algTrace ((∑ k : n, ((∑ i : m, f k i * p i : ℝ) : ℂ) • rankOneProj (ε k)) * N) =
        ∑ k : n, ∑ i : m, (f k i : ℂ) * (p i : ℂ) * algTrace (rankOneProj (ε k) * N) := by
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Algebra.smul_mul_assoc, map_smul, smul_eq_mul, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.ofReal_mul]
  rw [hL, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.mul_smul_comm, map_smul, smul_eq_mul, algTrace_mul_comm (functionalDensity ω),
    hω, algTrace_rankOneProj_mul_sum_smul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- If $\rho = \mathscr{D}[\omega]$ and $\mathscr{D}[F]$ are simultaneously diagonal in
orthonormal bases $\{e_i\}$ and $\{\epsilon_k\}$, then $(F, \omega)$ admits a classical model. -/
theorem isEffectivelyClassical_of_diagonal
    {F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} {ω : Matrix m m ℂ →ₗ[ℂ] ℂ}
    {e : OrthonormalBasis m ℂ (EuclideanSpace ℂ m)}
    {ε : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)}
    {p : m → ℝ} {f : n → m → ℝ}
    (hω : functionalDensity ω = ∑ i : m, (p i : ℂ) • rankOneProj (e i))
    (hF : channelDensity F =
      ∑ i : m, ∑ k : n, (f k i : ℂ) • (rankOneProj (e i) ⊗ₜ[ℂ] rankOneProj (ε k))) :
    IsEffectivelyClassical F ω := by
  let F_cl : diagSubalgebra ε →ₗ[ℂ] diagSubalgebra e :=
    { toFun := fun s ↦
        ⟨diagMap e fun i ↦
            ∑ k : n, (f k i : ℂ) * algTrace (rankOneProj (ε k) * (s : Matrix n n ℂ)),
          ⟨_, rfl⟩⟩
      map_add' := fun s₁ s₂ ↦ by
        apply Subtype.ext
        change diagMap e (fun i ↦ ∑ k : n, (f k i : ℂ) *
            algTrace (rankOneProj (ε k) * ((s₁ : Matrix n n ℂ) + (s₂ : Matrix n n ℂ)))) =
          diagMap e _ + diagMap e _
        rw [← map_add]
        congr 1; funext i
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun z s ↦ by
        apply Subtype.ext
        change diagMap e (fun i ↦ ∑ k : n, (f k i : ℂ) *
            algTrace (rankOneProj (ε k) * (z • (s : Matrix n n ℂ)))) =
          z • diagMap e _
        rw [← map_smul]
        congr 1; funext i
        simp [Algebra.mul_smul_comm, Finset.mul_sum, mul_left_comm] }
  rw [isEffectivelyClassical_iff]
  refine ⟨ClassicalModel.ofFactor (diagSubalgebra e) (diagSubalgebra ε)
    (isCommutativeStarSubalgebra_diagSubalgebra e) (isCommutativeStarSubalgebra_diagSubalgebra ε)
    F_cl (pinchMap e) (pinchMap ε)
    (isConditionalExpectation_pinchMap e) (isConditionalExpectation_pinchMap ε) ?_ ?_⟩
  · apply LinearMap.ext
    intro M
    change ω (pinchMap e M : Matrix m m ℂ) = ω M
    rw [← algTrace_functionalDensity_mul ω, ← algTrace_functionalDensity_mul ω]
    change algTrace (functionalDensity ω *
      ∑ i : m, algTrace (rankOneProj (e i) * M) • rankOneProj (e i)) = _
    rw [Finset.mul_sum, map_sum]
    conv_rhs => rw [hω, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.mul_smul_comm, map_smul, smul_eq_mul, algTrace_mul_comm (functionalDensity ω),
      hω, algTrace_rankOneProj_mul_sum_smul, Algebra.smul_mul_assoc, map_smul, smul_eq_mul,
      mul_comm]
  · apply LinearMap.ext
    intro N
    change (F_cl (pinchMap ε N) : Matrix m m ℂ) = F N
    rw [apply_eq_of_channelDensity_eq_sum hF N]
    change ∑ i : m,
      (∑ k : n, (f k i : ℂ) * algTrace (rankOneProj (ε k) * (pinchMap ε N : Matrix n n ℂ))) •
        rankOneProj (e i) = _
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    change algTrace (rankOneProj (ε k) *
      ∑ l : n, algTrace (rankOneProj (ε l) * N) • rankOneProj (ε l)) = _
    exact algTrace_rankOneProj_mul_sum_smul ε _ k

/-- If $(F, \omega)$ is effectively classical with $\dagger$-preserving $\omega$ and $F$, then
there exist orthonormal bases $\{e_i\}$ and $\{\epsilon_k\}$ simultaneously diagonalizing
$\rho = \mathscr{D}[\omega]$, $\theta = \mathscr{D}[\omega \circ F]$, and $\mathscr{D}[F]$ with
real eigenvalues. -/
theorem exists_diagonal_of_isEffectivelyClassical
    {F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} {ω : Matrix m m ℂ →ₗ[ℂ] ℂ}
    (hF : IsSelfAdjointMap F) (hω : IsSelfAdjointMap ω)
    (hcl : IsEffectivelyClassical F ω) :
    ∃ (e : OrthonormalBasis m ℂ (EuclideanSpace ℂ m))
      (ε : OrthonormalBasis n ℂ (EuclideanSpace ℂ n))
      (p : m → ℝ) (q : n → ℝ) (f : n → m → ℝ),
      functionalDensity ω = ∑ i : m, (p i : ℂ) • rankOneProj (e i) ∧
      functionalDensity (ω ∘ₗ F) = ∑ k : n, (q k : ℂ) • rankOneProj (ε k) ∧
      channelDensity F =
        ∑ i : m, ∑ k : n, (f k i : ℂ) • (rankOneProj (e i) ⊗ₜ[ℂ] rankOneProj (ε k)) := by
  rw [isEffectivelyClassical_iff] at hcl
  rcases hcl with ⟨M⟩
  obtain ⟨kA, ⟨ψA⟩⟩ :=
    exists_starAlgEquiv_pi_complex_of_isCommutativeStarSubalgebra M.A_cl M.hA_comm
  obtain ⟨kB, ⟨ψB⟩⟩ :=
    exists_starAlgEquiv_pi_complex_of_isCommutativeStarSubalgebra M.B_cl M.hB_comm
  let P : Fin kA → Matrix m m ℂ := projOfEquiv ψA
  let Q : Fin kB → Matrix n n ℂ := projOfEquiv ψB
  let σ : Fin kA → Matrix m m ℂ := fun i ↦ functionalDensity (coordFuncOfEquiv ψA M.E_A i)
  let τ : Fin kB → Matrix n n ℂ := fun k ↦ functionalDensity (coordFuncOfEquiv ψB M.E_B k)
  have hσ_spec := fun i ↦ functionalDensity_coordFuncOfEquiv_spec ψA M.hEA i
  have hτ_spec := fun k ↦ functionalDensity_coordFuncOfEquiv_spec ψB M.hEB k
  obtain ⟨e, blkA, s, hP_diag, hσ_diag, _⟩ :=
    exists_simultaneous_orthonormalBasis P σ
      (star_projOfEquiv ψA) (projOfEquiv_mul_same ψA) (fun _ _ h ↦ projOfEquiv_mul_of_ne ψA h)
      (sum_projOfEquiv ψA) (fun i ↦ (hσ_spec i).1) (fun i ↦ (hσ_spec i).2.1)
      (fun i ↦ (hσ_spec i).2.2.1) (fun i ↦ (hσ_spec i).2.2.2.1)
  obtain ⟨ε, blkB, t, hQ_diag, hτ_diag, _⟩ :=
    exists_simultaneous_orthonormalBasis Q τ
      (star_projOfEquiv ψB) (projOfEquiv_mul_same ψB) (fun _ _ h ↦ projOfEquiv_mul_of_ne ψB h)
      (sum_projOfEquiv ψB) (fun k ↦ (hτ_spec k).1) (fun k ↦ (hτ_spec k).2.1)
      (fun k ↦ (hτ_spec k).2.2.1) (fun k ↦ (hτ_spec k).2.2.2.1)
  have hωP_real : ∀ i : Fin kA, ω (P i) = ((ω (P i)).re : ℂ) := fun i ↦ by
    have hst : star (ω (P i)) = ω (P i) := by
      rw [← (isSelfAdjointMap_iff ω).mp hω, star_projOfEquiv]
    exact Complex.ext rfl (by simpa [Complex.star_def, Complex.conj_eq_iff_im] using hst)
  have hρ_block : functionalDensity ω = ∑ i : Fin kA, ((ω (P i)).re : ℂ) • σ i := by
    symm
    rw [eq_functionalDensity_iff]
    intro X
    have hωX : ω X = ω (M.E_A X : Matrix m m ℂ) := by
      simpa using congrArg (fun g : Matrix m m ℂ →ₗ[ℂ] ℂ ↦ g X) M.omega_eq.symm
    rw [hωX, coe_apply_eq_sum_algTrace_density ψA M.E_A X, map_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.smul_mul_assoc, map_smul, smul_eq_mul, map_smul, smul_eq_mul, ← hωP_real i,
      mul_comm]
  let p : m → ℝ := fun r ↦ (ω (P (blkA r))).re * s r
  have hρ_diag : functionalDensity ω = ∑ r : m, (p r : ℂ) • rankOneProj (e r) := by
    rw [hρ_block]
    calc ∑ i : Fin kA, ((ω (P i)).re : ℂ) • σ i
      _ = ∑ i : Fin kA, ∑ r : m,
            ((ω (P i)).re : ℂ) • ((if blkA r = i then (s r : ℂ) else 0) • rankOneProj (e r)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hσ_diag i, Finset.smul_sum]
      _ = ∑ r : m, ∑ i : Fin kA,
            (if blkA r = i then ((ω (P i)).re : ℂ) * (s r : ℂ) else 0) • rankOneProj (e r) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs
          · rw [smul_smul]
          · simp
      _ = ∑ r : m, (p r : ℂ) • rankOneProj (e r) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_eq_single (blkA r)]
          · simp only [↓reduceIte, p, Complex.ofReal_mul]
          · intro i _ hi; simp [Ne.symm hi]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  let g : Fin kB → Fin kA → ℝ := fun k i ↦
    (ψA (M.F_cl ⟨Q k, projOfEquiv_mem ψB k⟩) i).re
  have hFcl_Q : ∀ k : Fin kB,
      (M.F_cl ⟨Q k, projOfEquiv_mem ψB k⟩ : Matrix m m ℂ) =
        ∑ i : Fin kA, (g k i : ℂ) • P i := fun k ↦ by
    have hFQ : (M.F_cl ⟨Q k, projOfEquiv_mem ψB k⟩ : Matrix m m ℂ) = F (Q k) := by
      have h1 := congrArg (fun h : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ ↦ h (Q k)) M.F_eq
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, StarAlgHom.coe_toAlgHom] at h1
      have hret := ((isConditionalExpectation_iff _ _).mp M.hEB).2.2 ⟨Q k, projOfEquiv_mem ψB k⟩
      change M.E_B (Q k) = ⟨Q k, projOfEquiv_mem ψB k⟩ at hret
      rwa [hret] at h1
    have hsa_cl : star (M.F_cl ⟨Q k, projOfEquiv_mem ψB k⟩) =
        M.F_cl ⟨Q k, projOfEquiv_mem ψB k⟩ := by
      apply Subtype.ext
      change star (M.F_cl ⟨Q k, projOfEquiv_mem ψB k⟩ : Matrix m m ℂ) = _
      rw [hFQ, ← (isSelfAdjointMap_iff F).mp hF, star_projOfEquiv]
    rw [coe_eq_sum_projOfEquiv ψA]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    have hst : star (ψA (M.F_cl ⟨Q k, projOfEquiv_mem ψB k⟩) i) =
        ψA (M.F_cl ⟨Q k, projOfEquiv_mem ψB k⟩) i := by
      have h := congrFun (map_star ψA (M.F_cl ⟨Q k, projOfEquiv_mem ψB k⟩)) i
      rw [hsa_cl] at h
      exact h.symm
    exact Complex.ext rfl (by simpa [g, Complex.star_def, Complex.conj_eq_iff_im] using hst)
  let f : n → m → ℝ := fun u r ↦ t u * g (blkB u) (blkA r)
  have hF_action : ∀ N : Matrix n n ℂ,
      F N = ∑ r : m,
        (∑ u : n, (f u r : ℂ) * algTrace (rankOneProj (ε u) * N)) • rankOneProj (e r) := by
    intro N
    have hFN : F N = M.A_cl.subtype (M.F_cl (M.E_B N)) := by
      simpa using congrArg (fun h : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ ↦ h N) M.F_eq.symm
    have hEB_N : M.E_B N =
        ∑ k : Fin kB, algTrace (τ k * N) • (⟨Q k, projOfEquiv_mem ψB k⟩ : M.B_cl) := by
      apply Subtype.ext
      simpa [Q, τ] using coe_apply_eq_sum_algTrace_density ψB M.E_B N
    rw [hFN, hEB_N, map_sum, map_sum]
    simp_rw [map_smul]
    change ∑ k : Fin kB, algTrace (τ k * N) •
      (M.F_cl ⟨Q k, projOfEquiv_mem ψB k⟩ : Matrix m m ℂ) = _
    have hstep1 : ∀ k : Fin kB,
        (M.F_cl ⟨Q k, projOfEquiv_mem ψB k⟩ : Matrix m m ℂ) =
          ∑ r : m, (g k (blkA r) : ℂ) • rankOneProj (e r) := fun k ↦ by
      rw [hFcl_Q k]
      calc ∑ i : Fin kA, (g k i : ℂ) • P i
        _ = ∑ i : Fin kA, ∑ r : m,
              (if blkA r = i then (g k i : ℂ) else 0) • rankOneProj (e r) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hP_diag i, Finset.smul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            split_ifs
            · rw [smul_smul, mul_one]
            · simp
        _ = ∑ r : m, ∑ i : Fin kA,
              (if blkA r = i then (g k i : ℂ) else 0) • rankOneProj (e r) := Finset.sum_comm
        _ = ∑ r : m, (g k (blkA r) : ℂ) • rankOneProj (e r) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_eq_single (blkA r)]
            · simp
            · intro i _ hi; simp [Ne.symm hi]
            · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    have hstep2 : ∀ k : Fin kB,
        algTrace (τ k * N) =
          ∑ u : n, (if blkB u = k then (t u : ℂ) * algTrace (rankOneProj (ε u) * N) else 0) := by
      intro k
      rw [hτ_diag k, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      split_ifs
      · rw [Algebra.smul_mul_assoc, map_smul, smul_eq_mul]
      · simp
    simp_rw [hstep1, hstep2, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_eq_single (blkB u)]
    · simp only [↓reduceIte, f, Complex.ofReal_mul]
      ring
    · intro k _ hk; simp [Ne.symm hk]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hCD : channelDensity F =
      ∑ r : m, ∑ u : n, (f u r : ℂ) • (rankOneProj (e r) ⊗ₜ[ℂ] rankOneProj (ε u)) := by
    symm
    rw [eq_channelDensity_iff]
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul A₁ B₁ =>
      rw [channelState_tmul, hF_action B₁, Finset.mul_sum, map_sum, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_mul, map_sum, Algebra.mul_smul_comm, map_smul, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, map_smul, algTrace_tmul,
        smul_eq_mul, algTrace_mul_comm A₁ (rankOneProj (e r))]
      ring
    | add x₁ x₂ hx₁ hx₂ => rw [mul_add, map_add, map_add, hx₁, hx₂]
  exact ⟨e, ε, p, fun u ↦ ∑ r : m, f u r * p r, f, hρ_diag,
    functionalDensity_comp_eq_sum_of_diagonal hρ_diag hCD, hCD⟩

/-- For $\dagger$-preserving linear maps $F : \mathbb{M}_n(\mathbb{C}) \to
\mathbb{M}_m(\mathbb{C})$ and $\omega : \mathbb{M}_m(\mathbb{C}) \to \mathbb{C}$ with
$\rho = \mathscr{D}[\omega]$ and $\theta = \mathscr{D}[\omega \circ F]$, the pair $(F, \omega)$
has a classical model if and only if there exist orthonormal bases $\{e_i\}$ of $\mathbb{C}^m$ and
$\{\epsilon_k\}$ of $\mathbb{C}^n$ simultaneously diagonalizing $\rho$, $\theta$, and
$\mathscr{D}[F]$ with real eigenvalues. -/
theorem isEffectivelyClassical_iff_exists_diagonal
    {F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} {ω : Matrix m m ℂ →ₗ[ℂ] ℂ}
    (hF : IsSelfAdjointMap F) (hω : IsSelfAdjointMap ω) :
    IsEffectivelyClassical F ω ↔
      ∃ (e : OrthonormalBasis m ℂ (EuclideanSpace ℂ m))
        (ε : OrthonormalBasis n ℂ (EuclideanSpace ℂ n))
        (p : m → ℝ) (q : n → ℝ) (f : n → m → ℝ),
        functionalDensity ω = ∑ i : m, (p i : ℂ) • rankOneProj (e i) ∧
        functionalDensity (ω ∘ₗ F) = ∑ k : n, (q k : ℂ) • rankOneProj (ε k) ∧
        channelDensity F =
          ∑ i : m, ∑ k : n, (f k i : ℂ) • (rankOneProj (e i) ⊗ₜ[ℂ] rankOneProj (ε k)) :=
  ⟨exists_diagonal_of_isEffectivelyClassical hF hω,
    fun ⟨_, _, _, _, _, hρ, _, hCD⟩ ↦ isEffectivelyClassical_of_diagonal hρ hCD⟩

/-- Reduced simultaneous-diagonalization criterion: $(F, \omega)$ is effectively classical if and
only if $\rho = \mathscr{D}[\omega]$ and $\mathscr{D}[F]$ are simultaneously diagonal in
orthonormal bases $\{e_i\}$ and $\{\epsilon_k\}$. -/
theorem isEffectivelyClassical_iff_exists_diagonal_rho_channelDensity
    {F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} {ω : Matrix m m ℂ →ₗ[ℂ] ℂ}
    (hF : IsSelfAdjointMap F) (hω : IsSelfAdjointMap ω) :
    IsEffectivelyClassical F ω ↔
      ∃ (e : OrthonormalBasis m ℂ (EuclideanSpace ℂ m))
        (ε : OrthonormalBasis n ℂ (EuclideanSpace ℂ n))
        (p : m → ℝ) (f : n → m → ℝ),
        functionalDensity ω = ∑ i : m, (p i : ℂ) • rankOneProj (e i) ∧
        channelDensity F =
          ∑ i : m, ∑ k : n, (f k i : ℂ) • (rankOneProj (e i) ⊗ₜ[ℂ] rankOneProj (ε k)) := by
  constructor
  · intro h
    obtain ⟨e, ε, p, _, f, hρ, _, hCD⟩ := exists_diagonal_of_isEffectivelyClassical hF hω h
    exact ⟨e, ε, p, f, hρ, hCD⟩
  · rintro ⟨_, _, _, _, hρ, hCD⟩
    exact isEffectivelyClassical_of_diagonal hρ hCD

/-- Predicate form of the simultaneous-diagonalization characterization: $(F, \omega)$ is
effectively classical if and only if there exist orthonormal bases `e` and `ε` in which
$\rho = \mathscr{D}[\omega]$, $\theta = \mathscr{D}[\omega \circ F]$, and $\mathscr{D}[F]$ are
simultaneously diagonal. -/
theorem isEffectivelyClassical_iff_exists_isDiagonalInBasis
    {F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} {ω : Matrix m m ℂ →ₗ[ℂ] ℂ}
    (hF : IsSelfAdjointMap F) (hω : IsSelfAdjointMap ω) :
    IsEffectivelyClassical F ω ↔
      ∃ (e : OrthonormalBasis m ℂ (EuclideanSpace ℂ m))
        (ε : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)),
        IsDiagonalInBasis e (functionalDensity ω) ∧
        IsDiagonalInBasis ε (functionalDensity (ω ∘ₗ F)) ∧
        IsTensorDiagonalInBases e ε (channelDensity F) := by
  constructor
  · intro h
    obtain ⟨e, ε, p, q, f, hρ, hθ, hCD⟩ := exists_diagonal_of_isEffectivelyClassical hF hω h
    exact ⟨e, ε, ⟨fun i ↦ (p i : ℂ), hρ⟩, ⟨fun k ↦ (q k : ℂ), hθ⟩,
      ⟨fun k i ↦ (f k i : ℂ), hCD⟩⟩
  · rintro ⟨e, ε, ⟨cρ, hρ⟩, _, ⟨cF, hCD⟩⟩
    have hcρ : ∀ i : m, cρ i = ((cρ i).re : ℂ) := fun i ↦ by
      have hsa : star (functionalDensity ω) = functionalDensity ω :=
        (isSelfAdjointMap_iff_isSelfAdjoint_functionalDensity ω).mp hω
      have hst : star (cρ i) = cρ i := by
        have h1 : algTrace (rankOneProj (e i) * star (functionalDensity ω)) = star (cρ i) := by
          rw [hρ, star_sum]
          have hsum : ∑ j : m, star (cρ j • rankOneProj (e j)) =
              ∑ j : m, star (cρ j) • rankOneProj (e j) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [star_smul, star_rankOneProj]
          rw [hsum, algTrace_rankOneProj_mul_sum_smul]
        rw [hsa, hρ, algTrace_rankOneProj_mul_sum_smul] at h1
        exact h1.symm
      exact Complex.ext rfl (by simpa [Complex.star_def, Complex.conj_eq_iff_im] using hst)
    have hcF : ∀ k : n, ∀ i : m, cF k i = ((cF k i).re : ℂ) := fun k i ↦ by
      have hsa : star (channelDensity F) = channelDensity F :=
        isSelfAdjoint_channelDensity_of_isSelfAdjointMap hF
      have hproj : ∀ g : n → m → ℂ,
          algTrace ((rankOneProj (e i) ⊗ₜ[ℂ] rankOneProj (ε k)) *
            ∑ i' : m, ∑ k' : n, g k' i' • (rankOneProj (e i') ⊗ₜ[ℂ] rankOneProj (ε k'))) =
            g k i := fun g ↦ by
        rw [Finset.mul_sum, map_sum, Finset.sum_eq_single i]
        · rw [Finset.mul_sum, map_sum, Finset.sum_eq_single k]
          · rw [mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, rankOneProj_mul_same,
              rankOneProj_mul_same, map_smul, algTrace_tmul, algTrace_rankOneProj,
              algTrace_rankOneProj, smul_eq_mul, mul_one, mul_one]
          · intro k' _ hk'
            rw [mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul,
              rankOneProj_mul_of_ne ε (Ne.symm hk'), TensorProduct.tmul_zero, smul_zero, map_zero]
          · intro hk; exact False.elim (hk (Finset.mem_univ k))
        · intro i' _ hi'
          rw [Finset.mul_sum, map_sum]
          refine Finset.sum_eq_zero fun k' _ ↦ ?_
          rw [mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul,
            rankOneProj_mul_of_ne e (Ne.symm hi'), TensorProduct.zero_tmul, smul_zero, map_zero]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      have hst : star (cF k i) = cF k i := by
        have h1 : algTrace ((rankOneProj (e i) ⊗ₜ[ℂ] rankOneProj (ε k)) *
            star (channelDensity F)) = star (cF k i) := by
          rw [hCD, star_sum]
          have hsum :
              ∑ i' : m,
                  star (∑ k' : n, cF k' i' • (rankOneProj (e i') ⊗ₜ[ℂ] rankOneProj (ε k'))) =
                ∑ i' : m, ∑ k' : n,
                  star (cF k' i') • (rankOneProj (e i') ⊗ₜ[ℂ] rankOneProj (ε k')) := by
            refine Finset.sum_congr rfl fun i' _ ↦ ?_
            rw [star_sum]
            refine Finset.sum_congr rfl fun k' _ ↦ ?_
            rw [star_smul, TensorProduct.star_tmul, star_rankOneProj, star_rankOneProj]
          rw [hsum, hproj]
        rw [hsa, hCD, hproj] at h1
        exact h1.symm
      exact Complex.ext rfl (by simpa [Complex.star_def, Complex.conj_eq_iff_im] using hst)
    refine isEffectivelyClassical_of_diagonal (e := e) (ε := ε)
      (p := fun i ↦ (cρ i).re) (f := fun k i ↦ (cF k i).re) ?_ ?_
    · rw [hρ]; exact Finset.sum_congr rfl fun i _ ↦ by rw [← hcρ i]
    · rw [hCD]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [← hcF k i]

/-- Direct simultaneous-diagonalization proof of commutation: if $\rho$ and $\mathscr{D}[F]$ are
diagonal in $\{e_i\}$ and $\{\epsilon_k\}$, then $\mathscr{D}[F]$ commutes with
$\rho \otimes \mathds{1}_n$. -/
theorem commute_channelDensity_functionalDensity_tmul_one_of_diagonal
    {F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} {ω : Matrix m m ℂ →ₗ[ℂ] ℂ}
    {e : OrthonormalBasis m ℂ (EuclideanSpace ℂ m)}
    {ε : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)}
    {p : m → ℝ} {f : n → m → ℝ}
    (hω : functionalDensity ω = ∑ i : m, (p i : ℂ) • rankOneProj (e i))
    (hF : channelDensity F =
      ∑ i : m, ∑ k : n, (f k i : ℂ) • (rankOneProj (e i) ⊗ₜ[ℂ] rankOneProj (ε k))) :
    Commute (channelDensity F) (functionalDensity ω ⊗ₜ[ℂ] (1 : Matrix n n ℂ)) :=
  commute_channelDensity_functionalDensity_of_isEffectivelyClassical
    (isEffectivelyClassical_of_diagonal hω hF)

/-! ### Stochasticity and probability distributions for diagonal classical models -/

/-- In a diagonal classical model for $F$, if $F$ is unital then each column sums to $1$:
$\sum_k f_{ki} = 1$ for all $i$. -/
theorem sum_channelCoeff_eq_one_of_isUnitalMap
    {F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ}
    {e : OrthonormalBasis m ℂ (EuclideanSpace ℂ m)}
    {ε : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)}
    {f : n → m → ℝ}
    (hF : channelDensity F =
      ∑ i : m, ∑ k : n, (f k i : ℂ) • (rankOneProj (e i) ⊗ₜ[ℂ] rankOneProj (ε k)))
    (hunital : IsUnitalMap F) (i : m) :
    ∑ k : n, f k i = 1 := by
  have h1 : F 1 = ∑ j : m, (∑ k : n, (f k j : ℂ)) • rankOneProj (e j) := by
    rw [apply_eq_of_channelDensity_eq_sum hF 1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_one, algTrace_rankOneProj, mul_one]
  have htr : algTrace (rankOneProj (e i) * F 1) = ∑ k : n, (f k i : ℂ) := by
    rw [h1, algTrace_rankOneProj_mul_sum_smul]
  rw [(isUnitalMap_iff F).mp hunital, mul_one, algTrace_rankOneProj] at htr
  have hre := congrArg Complex.re htr
  simpa [Complex.re_sum] using hre.symm

/-- In a diagonal classical model for $F$, if $F$ is positive then all transition coefficients are
nonnegative: $f_{ki} \ge 0$ for all $k, i$. -/
theorem channelCoeff_nonneg_of_isPositiveMap
    {F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ}
    {e : OrthonormalBasis m ℂ (EuclideanSpace ℂ m)}
    {ε : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)}
    {f : n → m → ℝ}
    (hF : channelDensity F =
      ∑ i : m, ∑ k : n, (f k i : ℂ) • (rankOneProj (e i) ⊗ₜ[ℂ] rankOneProj (ε k)))
    (hpos : IsPositiveMap F) (k : n) (i : m) :
    0 ≤ f k i := by
  have hFQ : F (rankOneProj (ε k)) = ∑ j : m, (f k j : ℂ) • rankOneProj (e j) := by
    simpa [rankOneProj] using apply_ketBra_of_channelDensity_eq_sum hF k k
  have hposFQ : IsPositive (F (rankOneProj (ε k))) :=
    (isPositiveMap_iff F).mp hpos _ (isPositive_rankOneProj (ε k))
  have htr := (isPositive_iff_forall_algTrace_nonneg _).mp hposFQ (rankOneProj (e i))
    (isPositive_rankOneProj (e i))
  rw [hFQ, algTrace_rankOneProj_mul_sum_smul] at htr
  simpa using htr.1

/-- If $F$ is positive and unital in a diagonal classical model, then $\{f_{ki}\}$ is a stochastic
matrix ($f_{ki} \ge 0$ and $\sum_k f_{ki} = 1$). -/
theorem isStochastic_channelCoeff_of_isPositiveMap_isUnitalMap
    {F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ}
    {e : OrthonormalBasis m ℂ (EuclideanSpace ℂ m)}
    {ε : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)}
    {f : n → m → ℝ}
    (hF : channelDensity F =
      ∑ i : m, ∑ k : n, (f k i : ℂ) • (rankOneProj (e i) ⊗ₜ[ℂ] rankOneProj (ε k)))
    (hpos : IsPositiveMap F) (hunital : IsUnitalMap F) :
    (∀ k : n, ∀ i : m, 0 ≤ f k i) ∧ (∀ i : m, ∑ k : n, f k i = 1) :=
  ⟨channelCoeff_nonneg_of_isPositiveMap hF hpos, sum_channelCoeff_eq_one_of_isUnitalMap hF hunital⟩

/-- If $\omega$ is unital and $\mathscr{D}[\omega] = \sum_i p_i P_i$, then $\sum_i p_i = 1$. -/
theorem sum_densityCoeff_eq_one_of_isUnitalMap
    {ω : Matrix m m ℂ →ₗ[ℂ] ℂ}
    {e : OrthonormalBasis m ℂ (EuclideanSpace ℂ m)}
    {p : m → ℝ}
    (hω : functionalDensity ω = ∑ i : m, (p i : ℂ) • rankOneProj (e i))
    (hunital : IsUnitalMap ω) :
    ∑ i : m, p i = 1 := by
  have htr : algTrace (functionalDensity ω) = 1 :=
    (isUnitalMap_iff_algTrace_functionalDensity_eq_one ω).mp hunital
  rw [hω, map_sum] at htr
  have hsum : ∑ i : m, (p i : ℂ) = 1 := by
    simp only [map_smul, algTrace_rankOneProj, smul_eq_mul, mul_one] at htr
    exact htr
  have hre := congrArg Complex.re hsum
  simpa [Complex.re_sum] using hre

/-- If $\omega$ is positive and $\mathscr{D}[\omega] = \sum_i p_i P_i$, then $p_i \ge 0$ for all
$i$. -/
theorem densityCoeff_nonneg_of_isPositiveMap
    {ω : Matrix m m ℂ →ₗ[ℂ] ℂ}
    {e : OrthonormalBasis m ℂ (EuclideanSpace ℂ m)}
    {p : m → ℝ}
    (hω : functionalDensity ω = ∑ i : m, (p i : ℂ) • rankOneProj (e i))
    (hpos : IsPositiveMap ω) (i : m) :
    0 ≤ p i := by
  have hρ : IsPositive (functionalDensity ω) :=
    (isPositiveMap_iff_isPositive_functionalDensity ω).mp hpos
  have htr := (isPositive_iff_forall_algTrace_nonneg _).mp hρ (rankOneProj (e i))
    (isPositive_rankOneProj (e i))
  rw [hω, algTrace_rankOneProj_mul_sum_smul] at htr
  simpa using htr.1

/-- If $\omega$ is a state with diagonal density $\mathscr{D}[\omega] = \sum_i p_i P_i$, then
$\{p_i\}$ is a probability distribution. -/
theorem isProbDist_densityCoeff_of_isState
    {ω : Matrix m m ℂ →ₗ[ℂ] ℂ}
    {e : OrthonormalBasis m ℂ (EuclideanSpace ℂ m)}
    {p : m → ℝ}
    (hω : functionalDensity ω = ∑ i : m, (p i : ℂ) • rankOneProj (e i))
    (hstate : IsState ω) :
    (∀ i : m, 0 ≤ p i) ∧ ∑ i : m, p i = 1 := by
  have hst := (isState_iff ω).mp hstate
  exact ⟨densityCoeff_nonneg_of_isPositiveMap hω hst.1,
    sum_densityCoeff_eq_one_of_isUnitalMap hω hst.2⟩

/-- For a state $\omega$ and a positive unital channel $F$, the diagonal eigenvalues $\{q_k\}$ of
$\theta = \mathscr{D}[\omega \circ F]$ form a probability distribution. -/
theorem isProbDist_pullback_densityCoeff_of_isState
    {F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} {ω : Matrix m m ℂ →ₗ[ℂ] ℂ}
    {ε : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)}
    {q : n → ℝ}
    (hθ : functionalDensity (ω ∘ₗ F) = ∑ k : n, (q k : ℂ) • rankOneProj (ε k))
    (hstate : IsState ω) (hFpos : IsPositiveMap F) (hFunital : IsUnitalMap F) :
    (∀ k : n, 0 ≤ q k) ∧ ∑ k : n, q k = 1 := by
  have hst := (isState_iff ω).mp hstate
  have hcomp : IsState (ω ∘ₗ F) := (isState_iff (ω ∘ₗ F)).mpr
    ⟨(isPositiveMap_iff (ω ∘ₗ F)).mpr fun b hb ↦
        (isPositiveMap_iff ω).mp hst.1 (F b) ((isPositiveMap_iff F).mp hFpos b hb), by
      rw [isUnitalMap_iff, LinearMap.comp_apply, (isUnitalMap_iff F).mp hFunital,
        (isUnitalMap_iff ω).mp hst.2]⟩
  exact isProbDist_densityCoeff_of_isState hθ hcomp

end QuantumClassical

end Papers.arxiv_2202_03607
