module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andriyan Bilyk, Javad Doliskani, Zhiyong
   Gong, "Cryptanalysis of Three Quantum Money Schemes", arXiv:2205.10488,
   https://arxiv.org/abs/2205.10488. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10488.Preliminaries
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import TauCeti.AlgebraicGeometry.TangentSpace.Affine

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Section 3 (Part 1): Hidden-Subspace Quantum Money and Zariski Tangent Spaces

This module formalizes the subspace-verification and algebraic-geometry foundations of Section 3
(`main.tex:244-340`) of Bilyk, Doliskani, and Gong (`arXiv:2205.10488`):

* **Verification projector (`main.tex:251-260`)**: `orthComp`, `subspaceState`, `subspaceOracle`,
  `subspaceProj`, `verificationOp`, `verificationOp_eq_pureState`
  (`V_A = H^{⊗ n} P_{A⊥} H^{⊗ n} P_A = |A⟩⟨A|`), `verificationOp_acceptProb`, and
  `measure_subspaceState`.
* **Algebraic geometry background (`main.tex:291-330`)**:
  - Fact 3.3: `cotangentPullback_surjective`, `fact_tang_incl`.
  - Fact 3.4: `fact_tang_int`.
  - Jacobian identification: `jacobianMatrix`,
    `affineTangentSpaceEquivKerJacobian`.
  - Fact 3.5: `fact_tang_lin`, `fact_tang_lin_homogeneous`.
* **Polynomial vanishing ideals (`main.tex:276, 338-348`)**: `linearForm`, `linearVarietyIdeal`,
  `idealDegreeLe`, `pointwiseVanishingDegreeLe`, and `multilinearVanishingDegreeLe`.

Lemma 3.1, Proposition 3.6, and the pointwise/multilinear counterexamples live in
`Papers.arxiv_2205_10488.HiddenSubspaceAttack`.
-/

public section

namespace Papers.arxiv_2205_10488

open Matrix Finset Cslib.Quantum MvPolynomial AlgebraicGeometry
open scoped BigOperators

/-! ### Orthogonal complement and subspace quantum money verification (`main.tex:251-260`) -/

section SubspaceVerification

variable {n : ℕ}

/-- The orthogonal complement `A⊥ = { y ∈ 𝔽₂ⁿ | ∀ x ∈ A, x · y = 0 }` of a linear subspace
`A ⊆ 𝔽₂ⁿ`. -/
def orthComp (A : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := { y | ∀ x ∈ A, f2Dot x y = 0 }
  zero_mem' x _ := f2Dot_zero_right x
  add_mem' {y₁ y₂} hy₁ hy₂ x hx := by
    rw [f2Dot_add_right, hy₁ x hx, hy₂ x hx, add_zero]
  smul_mem' c y hy x hx := by
    rw [f2Dot_smul_right, hy x hx, mul_zero]

@[simp]
theorem mem_orthComp {A : Submodule (ZMod 2) (Fin n → ZMod 2)} {y : Fin n → ZMod 2} :
    y ∈ orthComp A ↔ ∀ x ∈ A, f2Dot x y = 0 := Iff.rfl

private def f2DotLinearEquiv :
    (Fin n → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (Fin n → ZMod 2) where
  toFun y :=
    { toFun := fun x ↦ f2Dot x y
      map_add' := fun x₁ x₂ ↦ f2Dot_add_left x₁ x₂ y
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, f2Dot_smul_left] }
  map_add' y₁ y₂ := by
    apply LinearMap.ext; intro x
    exact f2Dot_add_right x y₁ y₂
  map_smul' c y := by
    apply LinearMap.ext; intro x
    exact f2Dot_smul_right c x y
  invFun φ i := φ (Pi.single i 1)
  left_inv y := by
    ext i
    exact f2Dot_single_left i y
  right_inv φ := by
    apply LinearMap.ext; intro x
    have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ZMod 2) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, smul_eq_mul, f2Dot_eq_sum]

/-- Dimension identity `dim A + dim A⊥ = n` over `𝔽₂`. -/
theorem finrank_add_finrank_orthComp (A : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Module.finrank (ZMod 2) A + Module.finrank (ZMod 2) (orthComp A) = n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmap : (orthComp A).map (f2DotLinearEquiv (n := n)).toLinearMap = A.dualAnnihilator := by
    ext φ
    simp only [Submodule.mem_map, Submodule.mem_dualAnnihilator]
    constructor
    · rintro ⟨y, hy, rfl⟩ x hx
      exact hy x hx
    · intro hφ
      refine ⟨f2DotLinearEquiv.symm φ, fun x hx ↦ ?_, f2DotLinearEquiv.apply_symm_apply φ⟩
      have h := hφ x hx
      have heq := LinearMap.congr_fun (f2DotLinearEquiv.apply_symm_apply φ) x
      exact heq.trans h
  have hfr : Module.finrank (ZMod 2) (orthComp A) = Module.finrank (ZMod 2) A.dualAnnihilator := by
    rw [← hmap]
    exact (LinearEquiv.finrank_map_eq f2DotLinearEquiv (orthComp A)).symm
  rw [hfr]
  have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq A
  simpa [Module.finrank_pi] using hsum

/-- Double orthogonal complement identity `(A⊥)⊥ = A` in `𝔽₂ⁿ`. -/
theorem orthComp_orthComp (A : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    orthComp (orthComp A) = A := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle : A ≤ orthComp (orthComp A) := fun x hx y hy ↦ by
    rw [f2Dot_comm]
    exact hy x hx
  have hfr : Module.finrank (ZMod 2) A = Module.finrank (ZMod 2) (orthComp (orthComp A)) := by
    have h1 := finrank_add_finrank_orthComp A
    have h2 := finrank_add_finrank_orthComp (orthComp A)
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hfr).symm

/-- Cardinality product `|A| · |A⊥| = 2^n`. -/
theorem card_mul_card_orthComp (A : Submodule (ZMod 2) (Fin n → ZMod 2))
    [Fintype A] [Fintype (orthComp A)] :
    Fintype.card A * Fintype.card (orthComp A) = 2 ^ n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hA : Fintype.card A = 2 ^ Module.finrank (ZMod 2) A := by
    simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := A)
  have hAp : Fintype.card (orthComp A) = 2 ^ Module.finrank (ZMod 2) (orthComp A) := by
    simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := orthComp A)
  rw [hA, hAp, ← pow_add, finrank_add_finrank_orthComp]

/-- The uniform superposition money state `|A⟩ = |A|^{-1/2} ∑_{x ∈ A} |x⟩` (`main.tex:252`). -/
noncomputable def subspaceState (A : Submodule (ZMod 2) (Fin n → ZMod 2))
    [DecidablePred (· ∈ A)] : EuclideanSpace ℂ (Fin n → ZMod 2) :=
  WithLp.toLp 2 fun x ↦
    if x ∈ A then (((Real.sqrt ((Finset.univ.filter (· ∈ A)).card : ℝ))⁻¹ : ℝ) : ℂ) else 0

theorem subspaceState_apply (A : Submodule (ZMod 2) (Fin n → ZMod 2))
    [DecidablePred (· ∈ A)] (x : Fin n → ZMod 2) :
    (subspaceState A).ofLp x =
      if x ∈ A then (((Real.sqrt ((Finset.univ.filter (· ∈ A)).card : ℝ))⁻¹ : ℝ) : ℂ) else 0 := by
  simp [subspaceState]

/-- The subspace money state `|A⟩` is a unit vector. -/
theorem norm_subspaceState (A : Submodule (ZMod 2) (Fin n → ZMod 2))
    [DecidablePred (· ∈ A)] : ‖subspaceState A‖ = 1 := by
  have hpos : (0 : ℝ) < ((Finset.univ.filter (· ∈ A)).card : ℝ) := by
    have h0 : (0 : Fin n → ZMod 2) ∈ Finset.univ.filter (· ∈ A) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.zero_mem⟩
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, h0⟩)
  have hsq : ‖subspaceState A‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ x : Fin n → ZMod 2,
        ‖(subspaceState A).ofLp x‖ ^ 2 =
          if x ∈ A then ((Finset.univ.filter (· ∈ A)).card : ℝ)⁻¹ else 0 := fun x ↦ by
      rw [subspaceState_apply]
      by_cases hx : x ∈ A
      · simp [hx, Complex.norm_real, inv_pow, Real.sq_sqrt hpos.le]
      · simp [hx]
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']
  nlinarith [norm_nonneg (subspaceState A)]

/-- Measuring `|A⟩` in the computational basis yields the uniform distribution on `A`
(`main.tex:336`). -/
theorem measure_subspaceState (A : Submodule (ZMod 2) (Fin n → ZMod 2))
    [DecidablePred (· ∈ A)] (x : Fin n → ZMod 2) :
    measure (subspaceState A) (norm_subspaceState A) x =
      if x ∈ A then ENNReal.ofReal ((Finset.univ.filter (· ∈ A)).card : ℝ)⁻¹ else 0 := by
  rw [measure_apply, subspaceState_apply]
  by_cases hx : x ∈ A
  · have hpos : (0 : ℝ) ≤ ((Finset.univ.filter (· ∈ A)).card : ℝ) := by positivity
    simp [hx, Complex.norm_real, inv_pow, Real.sq_sqrt hpos]
  · simp [hx]

/-- Phase membership oracle `U_A |x⟩ = -|x⟩` if `x ∈ A`, else `|x⟩` (`main.tex:254-259`). -/
def subspaceOracle (A : Submodule (ZMod 2) (Fin n → ZMod 2)) [DecidablePred (· ∈ A)] :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  Matrix.diagonal fun x ↦ if x ∈ A then -1 else 1

/-- Computational-basis projector `ℙ_A` onto `span{|x⟩ : x ∈ A}` (`main.tex:260`). -/
def subspaceProj (A : Submodule (ZMod 2) (Fin n → ZMod 2)) [DecidablePred (· ∈ A)] :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  Matrix.diagonal fun x ↦ if x ∈ A then 1 else 0

/-- Relation `ℙ_A = (I - U_A) / 2` expressing the projector in terms of the membership oracle. -/
theorem subspaceProj_eq_half_one_sub_oracle (A : Submodule (ZMod 2) (Fin n → ZMod 2))
    [DecidablePred (· ∈ A)] :
    subspaceProj A = ((2 : ℂ)⁻¹) • ((1 : Matrix _ _ ℂ) - subspaceOracle A) := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    by_cases hx : x ∈ A <;> simp [subspaceProj, subspaceOracle, hx]
    norm_num
  · simp [subspaceProj, subspaceOracle, hxy]

/-- The Aaronson–Christiano verification operator `V_A = H^{⊗ n} ℙ_{A⊥} H^{⊗ n} ℙ_A`
(`main.tex:260`). -/
noncomputable def verificationOp (A : Submodule (ZMod 2) (Fin n → ZMod 2))
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ orthComp A)] :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  hadamardMatrixN n * subspaceProj (orthComp A) * hadamardMatrixN n * subspaceProj A

/-- **Verification projector identity (`main.tex:260`)**:
`V_A = H^{⊗ n} ℙ_{A⊥} H^{⊗ n} ℙ_A = |A⟩⟨A|`. -/
theorem verificationOp_eq_pureState (A : Submodule (ZMod 2) (Fin n → ZMod 2))
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ orthComp A)] :
    verificationOp A = pureState (subspaceState A) := by
  have hcardA : (Finset.univ.filter (· ∈ A)).card = Fintype.card A := by
    rw [Fintype.card_subtype]
  have hcardAp : (Finset.univ.filter (· ∈ orthComp A)).card = Fintype.card (orthComp A) := by
    rw [Fintype.card_subtype]
  have hcard_mul : (Finset.univ.filter (· ∈ A)).card *
      (Finset.univ.filter (· ∈ orthComp A)).card = 2 ^ n := by
    rw [hcardA, hcardAp]
    exact card_mul_card_orthComp A
  have hApos : (0 : ℝ) < ((Finset.univ.filter (· ∈ A)).card : ℝ) := by
    have h0 : (0 : Fin n → ZMod 2) ∈ Finset.univ.filter (· ∈ A) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.zero_mem⟩
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, h0⟩)
  ext z x
  simp only [verificationOp, pureState_apply, subspaceState_apply, Matrix.mul_apply, subspaceProj,
    Matrix.diagonal_apply]
  have hright :
      ∑ y : Fin n → ZMod 2,
        (∑ w : Fin n → ZMod 2,
          (∑ u : Fin n → ZMod 2,
            hadamardMatrixN n z u * if u = w then (if u ∈ orthComp A then 1 else 0) else 0) *
          hadamardMatrixN n w y) *
        (if y = x then if y ∈ A then 1 else 0 else 0) =
      if x ∈ A then
        ∑ w : Fin n → ZMod 2,
          hadamardMatrixN n z w * (if w ∈ orthComp A then 1 else 0) * hadamardMatrixN n w x
      else 0 := by
    rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte]
      by_cases hx : x ∈ A
      · simp only [hx, ↓reduceIte, mul_one]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Finset.sum_eq_single w]
        · simp
        · intro u _ hu; simp [hu]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [hx]
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hright]
  by_cases hx : x ∈ A
  · simp only [hx, ↓reduceIte]
    have hsum :
        ∑ w : Fin n → ZMod 2,
          hadamardMatrixN n z w * (if w ∈ orthComp A then 1 else 0) * hadamardMatrixN n w x =
        (((2 : ℂ) ^ n)⁻¹) *
          ∑ w : Fin n → ZMod 2, if w ∈ orthComp A then f2Sign (f2Dot w z) else 0 := by
      have hsq :
          ((((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ)) = ((2 : ℂ) ^ n)⁻¹ := by
        have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hpos]
        push_cast
        rfl
      rw [← hsq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hw : w ∈ orthComp A
      · simp only [hw, ↓reduceIte, mul_one, hadamardMatrixN_apply]
        have hwx : f2Dot w x = 0 := by rw [f2Dot_comm]; exact hw x hx
        rw [hwx, f2Sign_zero, f2Dot_comm z w]
        ring
      · simp [hw]
    rw [hsum, sum_f2Sign_subspace (orthComp A) z]
    have hz_iff : (∀ w ∈ orthComp A, f2Dot w z = 0) ↔ z ∈ A := by
      have hmem : z ∈ orthComp (orthComp A) ↔ z ∈ A := by rw [orthComp_orthComp]
      rw [← hmem, mem_orthComp]
    by_cases hz : z ∈ A
    · have hz' : ∀ w ∈ orthComp A, f2Dot w z = 0 := hz_iff.mpr hz
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd hz' hc, ite_eq_left_iff.mpr fun hc ↦ absurd hz hc]
      simp only [Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hApos.le]
      have hmulC : ((Finset.univ.filter (· ∈ A)).card : ℂ) *
          ((Finset.univ.filter (· ∈ orthComp A)).card : ℂ) = (2 : ℂ) ^ n := by
        exact_mod_cast hcard_mul
      have hA_ne : ((Finset.univ.filter (· ∈ A)).card : ℂ) ≠ 0 := by exact_mod_cast hApos.ne'
      have h2_ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      push_cast
      field_simp [hA_ne, h2_ne]
      rw [mul_comm]
      exact hmulC
    · have hz' : ¬ ∀ w ∈ orthComp A, f2Dot w z = 0 := fun h ↦ hz (hz_iff.mp h)
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hz',
        ite_eq_right_iff.mpr fun hc ↦ absurd hc hz]
      simp
  · simp [hx]

/-- The verification operator `V_A` accepts a state `|ψ⟩` with probability `|⟨ψ, A⟩|²`
(`main.tex:260`). -/
theorem verificationOp_acceptProb (A : Submodule (ZMod 2) (Fin n → ZMod 2))
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ orthComp A)]
    (ψ : EuclideanSpace ℂ (Fin n → ZMod 2)) :
    inner ℂ ψ (WithLp.toLp 2 ((verificationOp A) *ᵥ ψ.ofLp)) =
      ((‖inner ℂ ψ (subspaceState A)‖ ^ 2 : ℝ) : ℂ) := by
  rw [verificationOp_eq_pureState, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hmul :
      ∑ i : Fin n → ZMod 2,
        ((pureState (subspaceState A)) *ᵥ ψ.ofLp) i * star (ψ.ofLp i) =
      (∑ i : Fin n → ZMod 2, (subspaceState A).ofLp i * star (ψ.ofLp i)) *
        (∑ j : Fin n → ZMod 2, ψ.ofLp j * star ((subspaceState A).ofLp j)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, pureState_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  change ∑ i, ((pureState (subspaceState A)) *ᵥ ψ.ofLp) i * star (ψ.ofLp i) = _
  rw [hmul]
  have h1 : (∑ i : Fin n → ZMod 2, (subspaceState A).ofLp i * star (ψ.ofLp i)) =
      inner ℂ ψ (subspaceState A) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rfl
  have h2 : (∑ j : Fin n → ZMod 2, ψ.ofLp j * star ((subspaceState A).ofLp j)) =
      star (inner ℂ ψ (subspaceState A)) := by
    change inner ℂ (subspaceState A) ψ = star (inner ℂ ψ (subspaceState A))
    rw [Complex.star_def, inner_conj_symm]
  rw [h1, h2, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

end SubspaceVerification

/-! ### Algebraic geometry background: Zariski tangent spaces (`main.tex:291-330`) -/

section ZariskiTangentSpaces

section SchemeFacts

variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A]

/-- The `k`-rational point on `Spec (A ⧸ I)` induced by a `k`-rational point `f : A →ₐ[k] k`
vanishing on `I`. -/
def quotientPoint (I : Ideal A) (f : A →ₐ[k] k) (hI : I ≤ RingHom.ker f.toRingHom) :
    (A ⧸ I) →ₐ[k] k :=
  Ideal.Quotient.liftₐ I f fun _ ha ↦ hI ha

@[simp]
theorem quotientPoint_mk (I : Ideal A) (f : A →ₐ[k] k) (hI : I ≤ RingHom.ker f.toRingHom)
    (a : A) : quotientPoint I f hI (Ideal.Quotient.mk I a) = f a := by
  unfold quotientPoint
  rfl

private theorem comap_ker_quotientPoint (I : Ideal A) (f : A →ₐ[k] k)
    (hI : I ≤ RingHom.ker f.toRingHom) :
    (RingHom.ker (quotientPoint I f hI : (A ⧸ I) →+* k)).comap (Ideal.Quotient.mk I) =
      RingHom.ker (Ideal.Quotient.mk I) ⊔ RingHom.ker (f : A →+* k) := by
  rw [Ideal.mk_ker]
  ext a
  simp only [Ideal.mem_comap, RingHom.mem_ker, Submodule.mem_sup]
  constructor
  · intro ha
    exact ⟨0, I.zero_mem, a, by simpa [quotientPoint_mk] using ha, zero_add a⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    change quotientPoint I f hI (Ideal.Quotient.mk I (x + y)) = 0
    rw [quotientPoint_mk, map_add]
    have hx0 : f x = 0 := hI hx
    change f y = 0 at hy
    rw [hx0, hy, zero_add]

/-- The cotangent pullback `𝔪_x / 𝔪_x² → 𝔪_y / 𝔪_y²` induced by a closed immersion
`Y = Spec (A ⧸ I) ↪ X = Spec A` at a `k`-rational point `y ∈ Y`, expressed on
`TauCeti.AlgebraicGeometry.ZariskiCotangentSpace`. -/
noncomputable def cotangentPullback (I : Ideal A) (f : A →ₐ[k] k)
    (hI : I ≤ RingHom.ker f.toRingHom) :
    TauCeti.AlgebraicGeometry.ZariskiCotangentSpace (Spec (CommRingCat.of A)) f.kernelPoint →ₗ[k]
      TauCeti.AlgebraicGeometry.ZariskiCotangentSpace (Spec (CommRingCat.of (A ⧸ I)))
        (quotientPoint I f hI).kernelPoint :=
  (AlgHom.kernelCotangentLinearEquivZariski (quotientPoint I f hI)).toLinearMap.comp
    (((Ideal.mapCotangent (RingHom.ker (f : A →+* k))
      (RingHom.ker (quotientPoint I f hI : (A ⧸ I) →+* k))
      (Ideal.Quotient.mkₐ k I)
      (fun a ha ↦ by
        change quotientPoint I f hI (Ideal.Quotient.mk I a) = 0
        rw [quotientPoint_mk]
        exact ha))).comp
      (AlgHom.kernelCotangentLinearEquivZariski f).symm.toLinearMap)

/-- The cotangent pullback of a closed immersion is surjective (`main.tex:296-298`). -/
theorem cotangentPullback_surjective (I : Ideal A) (f : A →ₐ[k] k)
    (hI : I ≤ RingHom.ker f.toRingHom) :
    Function.Surjective (cotangentPullback I f hI) := by
  have hmap_surj :
      Function.Surjective
        (Ideal.mapCotangent (RingHom.ker (f : A →+* k))
          (RingHom.ker (quotientPoint I f hI : (A ⧸ I) →+* k))
          (Ideal.Quotient.mkₐ k I)
          (fun a ha ↦ by
            change quotientPoint I f hI (Ideal.Quotient.mk I a) = 0
            rw [quotientPoint_mk]
            exact ha)) :=
    Ideal.mapCotangent_surjective_of_comap_eq (A := A) (B := A ⧸ I)
      Ideal.Quotient.mk_surjective (comap_ker_quotientPoint I f hI)
  exact (AlgHom.kernelCotangentLinearEquivZariski (quotientPoint I f hI)).surjective.comp
    (hmap_surj.comp (AlgHom.kernelCotangentLinearEquivZariski f).symm.surjective)

/-- The dual map on Zariski tangent spaces `T_y Y → T_y X` induced by a closed immersion
`Y = Spec (A ⧸ I) ↪ X = Spec A` (`main.tex:294-299`). -/
noncomputable def tangentInclusion (I : Ideal A) (f : A →ₐ[k] k)
    (hI : I ≤ RingHom.ker f.toRingHom) :
    Module.Dual k
      (TauCeti.AlgebraicGeometry.ZariskiCotangentSpace (Spec (CommRingCat.of (A ⧸ I)))
        (quotientPoint I f hI).kernelPoint) →ₗ[k]
    Module.Dual k
      (TauCeti.AlgebraicGeometry.ZariskiCotangentSpace (Spec (CommRingCat.of A))
        f.kernelPoint) :=
  (cotangentPullback I f hI).dualMap

/-- **Fact 3.3 (`\label{fct:tang-incl}`, `main.tex:294-299`)**: for a closed subscheme
`Y = Spec (A ⧸ I) ⊆ X = Spec A` and a `k`-valued point `y ∈ Y`, the induced map on Zariski tangent
spaces `T_y Y → T_y X` is injective. -/
theorem fact_tang_incl (I : Ideal A) (f : A →ₐ[k] k) (hI : I ≤ RingHom.ker f.toRingHom) :
    Function.Injective (tangentInclusion I f hI) :=
  LinearMap.dualMap_injective_iff.mpr (cotangentPullback_surjective I f hI)

private theorem range_dualMap_of_surjective {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {π : V →ₗ[k] W} (hπ : Function.Surjective π) :
    LinearMap.range π.dualMap = (LinearMap.ker π).dualAnnihilator := by
  ext φ
  simp only [LinearMap.mem_range, Submodule.mem_dualAnnihilator, LinearMap.mem_ker]
  constructor
  · rintro ⟨ψ, rfl⟩ v hv
    simp [LinearMap.dualMap_apply, hv]
  · intro hφ
    let g : (V ⧸ LinearMap.ker π) →ₗ[k] k :=
      (LinearMap.ker π).liftQ φ fun v hv ↦ hφ v hv
    let e : (V ⧸ LinearMap.ker π) ≃ₗ[k] W :=
      LinearEquiv.ofBijective ((LinearMap.ker π).liftQ π (le_refl _))
        ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ (le_refl _)),
          fun w ↦ by
            obtain ⟨v, rfl⟩ := hπ w
            exact ⟨Submodule.Quotient.mk v, rfl⟩⟩
    refine ⟨g.comp e.symm.toLinearMap, ?_⟩
    ext v
    have he : e (Submodule.Quotient.mk v) = π v := rfl
    simp only [LinearMap.dualMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← he, e.symm_apply_apply]
    rfl

private theorem ker_cotangentPullback (I : Ideal A) (f : A →ₐ[k] k)
    (hI : I ≤ RingHom.ker f.toRingHom) :
    LinearMap.ker (cotangentPullback I f hI) =
      (((Submodule.comap (RingHom.ker (f : A →+* k)).subtype I).map
        (RingHom.ker (f : A →+* k)).toCotangent).restrictScalars k).map
        (AlgHom.kernelCotangentLinearEquivZariski f).toLinearMap := by
  have hker_map := Ideal.mapCotangent_ker_of_surjective (A := A) (B := A ⧸ I)
    Ideal.Quotient.mk_surjective (comap_ker_quotientPoint I f hI)
  have hker_eq : RingHom.ker (algebraMap A (A ⧸ I)) ⊓ RingHom.ker (f : A →+* k) = I := by
    have hmk : RingHom.ker (algebraMap A (A ⧸ I)) = I := Ideal.mk_ker
    have hI' : I ≤ RingHom.ker (f : A →+* k) := hI
    rw [hmk, inf_eq_left.mpr hI']
  rw [hker_eq] at hker_map
  ext x
  simp only [LinearMap.mem_ker, cotangentPullback, LinearMap.comp_apply, LinearEquiv.coe_coe,
    EmbeddingLike.map_eq_zero_iff, Submodule.mem_map, Submodule.restrictScalars_mem]
  have hle_map : RingHom.ker (f : A →+* k) ≤
      Ideal.comap (Algebra.ofId A (A ⧸ I)) (RingHom.ker (quotientPoint I f hI : (A ⧸ I) →+* k)) :=
    fun a ha ↦ by
      change quotientPoint I f hI (Ideal.Quotient.mk I a) = 0
      rw [quotientPoint_mk]
      exact ha
  constructor
  · intro hx
    have hx' : (AlgHom.kernelCotangentLinearEquivZariski f).symm x ∈
        LinearMap.ker (Ideal.mapCotangent (RingHom.ker (f : A →+* k))
          (RingHom.ker (quotientPoint I f hI : (A ⧸ I) →+* k))
          (Algebra.ofId A (A ⧸ I)) hle_map) := hx
    rw [hker_map] at hx'
    exact ⟨_, hx', (AlgHom.kernelCotangentLinearEquivZariski f).apply_symm_apply x⟩
  · rintro ⟨y, hy, rfl⟩
    rw [LinearEquiv.symm_apply_apply]
    have hy' : y ∈ LinearMap.ker (Ideal.mapCotangent (RingHom.ker (f : A →+* k))
        (RingHom.ker (quotientPoint I f hI : (A ⧸ I) →+* k))
        (Algebra.ofId A (A ⧸ I)) hle_map) := by
      rw [hker_map]; exact hy
    exact hy'

/-- **Fact 3.4 (`\label{fct:tang-int}`, `main.tex:300-303`)**: for closed subschemes
`Y = Spec (A ⧸ I)` and `Z = Spec (A ⧸ J)` of `X = Spec A` containing a `k`-valued point `y`,
the Zariski tangent space of the scheme-theoretic intersection `Y ∩ Z = Spec (A ⧸ (I + J))`
equals the intersection `T_y Y ∩ T_y Z` inside `T_y X`. -/
theorem fact_tang_int (I J : Ideal A) (f : A →ₐ[k] k)
    (hI : I ≤ RingHom.ker f.toRingHom) (hJ : J ≤ RingHom.ker f.toRingHom) :
    LinearMap.range (tangentInclusion (I ⊔ J) f (sup_le hI hJ)) =
      LinearMap.range (tangentInclusion I f hI) ⊓ LinearMap.range (tangentInclusion J f hJ) := by
  rw [tangentInclusion, tangentInclusion, tangentInclusion,
    range_dualMap_of_surjective (cotangentPullback_surjective (I ⊔ J) f (sup_le hI hJ)),
    range_dualMap_of_surjective (cotangentPullback_surjective I f hI),
    range_dualMap_of_surjective (cotangentPullback_surjective J f hJ),
    ← Submodule.dualAnnihilator_sup_eq]
  congr 1
  rw [ker_cotangentPullback (I ⊔ J) f (sup_le hI hJ),
    ker_cotangentPullback I f hI, ker_cotangentPullback J f hJ, ← Submodule.map_sup]
  congr 1
  ext z
  simp only [Submodule.mem_sup, Submodule.restrictScalars_mem, Submodule.mem_map,
    Submodule.mem_comap, Submodule.subtype_apply]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    refine ⟨_, ⟨⟨x, hI hx⟩, hx, rfl⟩, _, ⟨⟨y, hJ hy⟩, hy, rfl⟩, ?_⟩
    rw [← map_add]
    rfl
  · rintro ⟨_, ⟨⟨x, hx'⟩, hx, rfl⟩, _, ⟨⟨y, hy'⟩, hy, rfl⟩, rfl⟩
    refine ⟨⟨x + y, (RingHom.ker (f : A →+* k)).add_mem hx' hy'⟩, ⟨x, hx, y, hy, rfl⟩, ?_⟩
    rw [← map_add]
    rfl

end SchemeFacts

section AffineJacobianCommRing

variable {k : Type*} [CommRing k] {n m : ℕ}

/-- The Jacobian matrix `J_{p₁, …, pₘ}(x)` with entries `(∂pᵢ/∂Tⱼ)(x)` (`main.tex:305-312`). -/
noncomputable def jacobianMatrix (p : Fin m → MvPolynomial (Fin n) k) (x : Fin n → k) :
    Matrix (Fin m) (Fin n) k :=
  Matrix.of fun i j ↦ MvPolynomial.eval x (MvPolynomial.pderiv j (p i))

@[simp]
theorem jacobianMatrix_apply (p : Fin m → MvPolynomial (Fin n) k) (x : Fin n → k)
    (i : Fin m) (j : Fin n) :
    jacobianMatrix p x i j = MvPolynomial.eval x (MvPolynomial.pderiv j (p i)) := by
  simp [jacobianMatrix]

/-- **Fact 3.5 (`\label{fct:tang-lin}`, `main.tex:327-330`)**: if `X` is a linear `k`-variety
defined by affine-linear polynomials `Hᵢ(T) = ∑ⱼ cᵢⱼ Tⱼ + bᵢ` and `x ∈ X` is a `k`-valued point,
then the affine Zariski tangent space `x + ker J_H(x)` coincides with `X`. -/
theorem fact_tang_lin (c : Matrix (Fin m) (Fin n) k) (b : Fin m → k) (x : Fin n → k)
    (hx : ∀ i : Fin m, eval x (∑ j : Fin n, C (c i j) * X j + C (b i)) = 0) :
    let H : Fin m → MvPolynomial (Fin n) k := fun i ↦ ∑ j : Fin n, C (c i j) * X j + C (b i)
    { v : Fin n → k | ∀ i, eval v (H i) = 0 } =
      { v : Fin n → k | v - x ∈ LinearMap.ker (jacobianMatrix H x).mulVecLin } := by
  intro H
  have hjac : jacobianMatrix H x = c := by
    ext i j
    simp only [jacobianMatrix_apply, H, map_add, map_sum, pderiv_C, add_zero, pderiv_C_mul,
      pderiv_X]
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl; simp [Pi.single_eq_of_ne hl]
    · intro h; exact absurd (Finset.mem_univ _) h
  ext v
  simp only [Set.mem_ofPred_eq, LinearMap.mem_ker, Matrix.mulVecLin_apply, hjac]
  constructor
  · intro hv
    ext i
    have hvi := hv i
    have hxi := hx i
    simp only [H, map_add, map_sum, map_mul, eval_C, eval_X] at hvi hxi
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.zero_apply, mul_sub,
      Finset.sum_sub_distrib]
    linear_combination hvi - hxi
  · intro hv i
    have hvi := congrFun hv i
    have hxi := hx i
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.zero_apply, mul_sub,
      Finset.sum_sub_distrib] at hvi
    simp only [H, map_add, map_sum, map_mul, eval_C, eval_X] at hxi ⊢
    linear_combination hvi + hxi

/-- Homogeneous form of Fact 3.5 (`main.tex:338-339`): for homogeneous linear polynomials
`Hᵢ(T) = ∑ⱼ cᵢⱼ Tⱼ`, the linear subspace `Y = { v | ∀ i, Hᵢ(v) = 0 }` equals `ker J_H(x)` at
every point `x`. -/
theorem fact_tang_lin_homogeneous (c : Matrix (Fin m) (Fin n) k) (x : Fin n → k) :
    let H : Fin m → MvPolynomial (Fin n) k := fun i ↦ ∑ j : Fin n, C (c i j) * X j
    { v : Fin n → k | ∀ i, eval v (H i) = 0 } =
      (LinearMap.ker (jacobianMatrix H x).mulVecLin : Set (Fin n → k)) := by
  intro H
  have hjac : jacobianMatrix H x = c := by
    ext i j
    simp only [jacobianMatrix_apply, H, map_sum, pderiv_C_mul, pderiv_X]
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl; simp [Pi.single_eq_of_ne hl]
    · intro h; exact absurd (Finset.mem_univ _) h
  ext v
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, hjac,
    H, map_sum, map_mul, eval_C, eval_X, funext_iff, Matrix.mulVec, dotProduct, Pi.zero_apply]

end AffineJacobianCommRing

section AffineJacobianField

variable {k : Type*} [Field k] {n m : ℕ}

private theorem aeval_eq_eval (x : Fin n → k) (h : MvPolynomial (Fin n) k) :
    aeval x h = eval x h := by
  rw [MvPolynomial.aeval_def, Algebra.algebraMap_self]
  rfl

/-- First-order Taylor expansion of a polynomial modulo `𝔪_x²`. -/
theorem taylor_sub_mem_ker_sq (x : Fin n → k) (g : MvPolynomial (Fin n) k) :
    g - C (eval x g) - ∑ j : Fin n, C (eval x (pderiv j g)) * (X j - C (x j)) ∈
      (RingHom.ker (aeval x : MvPolynomial (Fin n) k →ₐ[k] k).toRingHom) ^ 2 := by
  set 𝔪 : Ideal (MvPolynomial (Fin n) k) :=
    RingHom.ker (aeval x : MvPolynomial (Fin n) k →ₐ[k] k).toRingHom
  have hmem_m : ∀ h : MvPolynomial (Fin n) k, h - C (eval x h) ∈ 𝔪 := fun h ↦ by
    change aeval x (h - C (eval x h)) = 0
    rw [aeval_eq_eval, map_sub, eval_C, sub_self]
  induction g using MvPolynomial.induction_on with
  | C a =>
    simp
  | add f₁ f₂ ih₁ ih₂ =>
    have hrew :
        (f₁ + f₂) - C (eval x (f₁ + f₂)) -
          ∑ j : Fin n, C (eval x (pderiv j (f₁ + f₂))) * (X j - C (x j)) =
        (f₁ - C (eval x f₁) - ∑ j : Fin n, C (eval x (pderiv j f₁)) * (X j - C (x j))) +
        (f₂ - C (eval x f₂) - ∑ j : Fin n, C (eval x (pderiv j f₂)) * (X j - C (x j))) := by
      simp only [map_add, add_mul, Finset.sum_add_distrib]
      ring
    rw [hrew]
    exact (𝔪 ^ 2).add_mem ih₁ ih₂
  | mul_X f i ih =>
    have hprod : (f - C (eval x f)) * (X i - C (x i)) ∈ 𝔪 ^ 2 := by
      rw [sq]
      exact Ideal.mul_mem_mul (hmem_m f) (by
        have := hmem_m (X i)
        simpa [eval_X] using this)
    have hscaled : C (x i) *
        (f - C (eval x f) - ∑ j : Fin n, C (eval x (pderiv j f)) * (X j - C (x j))) ∈ 𝔪 ^ 2 :=
      Ideal.mul_mem_left (𝔪 ^ 2) (C (x i)) ih
    have hsum :
        ∑ j : Fin n, C (eval x (pderiv j (f * X i))) * (X j - C (x j)) =
          C (eval x f) * (X i - C (x i)) +
            C (x i) * ∑ j : Fin n, C (eval x (pderiv j f)) * (X j - C (x j)) := by
      have hterm : ∀ j : Fin n,
          C (eval x (pderiv j (f * X i))) * (X j - C (x j)) =
            (if j = i then C (eval x f) * (X i - C (x i)) else 0) +
              C (x i) * (C (eval x (pderiv j f)) * (X j - C (x j))) := by
        intro j
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, eval_X,
          pderiv_X]
        by_cases hji : j = i
        · subst hji
          simp only [Pi.single_eq_same, map_one, mul_one, ↓reduceIte, map_add, map_mul]
          ring
        · simp only [Pi.single_eq_of_ne (Ne.symm hji), map_zero, mul_zero, zero_add,
            hji, ↓reduceIte, map_mul]
          ring
      simp_rw [hterm]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.mul_sum]
    have hid :
        f * X i - C (eval x (f * X i)) -
          ∑ j : Fin n, C (eval x (pderiv j (f * X i))) * (X j - C (x j)) =
        (f - C (eval x f)) * (X i - C (x i)) +
          C (x i) * (f - C (eval x f) -
            ∑ j : Fin n, C (eval x (pderiv j f)) * (X j - C (x j))) := by
      rw [hsum, map_mul, eval_X, map_mul]
      ring
    rw [hid]
    exact (𝔪 ^ 2).add_mem hprod hscaled

/-- Evaluation homomorphism `aeval x : k[T₁, …, Tₙ] →ₐ[k] k` at `x ∈ kⁿ`. -/
noncomputable def evalPoint (x : Fin n → k) : MvPolynomial (Fin n) k →ₐ[k] k :=
  MvPolynomial.aeval x

private theorem evalPoint_apply (x : Fin n → k) (h : MvPolynomial (Fin n) k) :
    evalPoint x h = eval x h :=
  aeval_eq_eval x h

private noncomputable def affineSpaceCotangentEquiv (x : Fin n → k) :
    (RingHom.ker (evalPoint x : MvPolynomial (Fin n) k →+* k)).Cotangent ≃ₗ[k] (Fin n → k) := by
  let 𝔪 := RingHom.ker (evalPoint x : MvPolynomial (Fin n) k →+* k)
  let toCoord : 𝔪 →ₗ[k] (Fin n → k) :=
    { toFun := fun g j ↦ eval x (pderiv j g.1)
      map_add' := fun g₁ g₂ ↦ by ext j; simp
      map_smul' := fun c g ↦ by ext j; simp [MvPolynomial.smul_eq_C_mul] }
  have hkill : ∀ g₁ g₂ : 𝔪, toCoord (g₁ * g₂) = 0 := by
    intro g₁ g₂
    ext j
    have h1 : eval x g₁.1 = 0 := by
      have hg1 := RingHom.mem_ker.mp g₁.2
      rwa [AlgHom.coe_toRingHom, evalPoint_apply] at hg1
    have h2 : eval x g₂.1 = 0 := by
      have hg2 := RingHom.mem_ker.mp g₂.2
      rwa [AlgHom.coe_toRingHom, evalPoint_apply] at hg2
    change eval x (pderiv j (g₁.1 * g₂.1)) = 0
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, h1, h2]
    ring
  let fwd : 𝔪.Cotangent →ₗ[k] (Fin n → k) := Ideal.Cotangent.lift toCoord hkill
  have hlin_mem : ∀ j : Fin n, X j - C (x j) ∈ 𝔪 := fun j ↦
    RingHom.mem_ker.mpr (by rw [AlgHom.coe_toRingHom, evalPoint_apply, map_sub, eval_X, eval_C,
      sub_self])
  let bwd : (Fin n → k) →ₗ[k] 𝔪.Cotangent :=
    { toFun := fun v ↦
        ∑ j : Fin n, v j • 𝔪.toCotangent ⟨X j - C (x j), hlin_mem j⟩
      map_add' := fun v₁ v₂ ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · apply LinearMap.ext; intro v; ext j
    simp only [LinearMap.comp_apply, LinearMap.id_apply, bwd, LinearMap.coe_mk, AddHom.coe_mk,
      map_sum, map_smul, fwd, Ideal.Cotangent.lift_toCotangent, toCoord, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp [pderiv_X]
    · intro i _ hi
      simp [pderiv_X_of_ne hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  · apply LinearMap.ext fun z ↦ ?_
    obtain ⟨⟨g, hg⟩, rfl⟩ := 𝔪.toCotangent_surjective z
    simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, Ideal.Cotangent.lift_toCotangent,
      toCoord, bwd, LinearMap.coe_mk, AddHom.coe_mk]
    have hg0 : eval x g = 0 := by
      have hg' := RingHom.mem_ker.mp hg
      rwa [AlgHom.coe_toRingHom, evalPoint_apply] at hg'
    have htay := taylor_sub_mem_ker_sq x g
    rw [hg0, map_zero, sub_zero] at htay
    have hsmul : ∀ (c : k) (y : 𝔪), c • 𝔪.toCotangent y = 𝔪.toCotangent (c • y) := fun c y ↦
      ((𝔪.toCotangent.restrictScalars k).map_smul c y).symm
    have hsum_eq :
        ∑ j : Fin n, eval x (pderiv j g) • 𝔪.toCotangent ⟨X j - C (x j), hlin_mem j⟩ =
          𝔪.toCotangent ⟨∑ j : Fin n, C (eval x (pderiv j g)) * (X j - C (x j)),
            Submodule.sum_mem _ fun j _ ↦ Ideal.mul_mem_left 𝔪 _ (hlin_mem j)⟩ := by
      simp_rw [hsmul]
      rw [← map_sum]
      refine congrArg 𝔪.toCotangent ?_
      ext1
      simp only [Submodule.coe_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact MvPolynomial.smul_eq_C_mul _ _
    rw [hsum_eq, Ideal.toCotangent_eq]
    have hneg : (∑ j : Fin n, C (eval x (pderiv j g)) * (X j - C (x j))) - g =
        -(g - ∑ j : Fin n, C (eval x (pderiv j g)) * (X j - C (x j))) := by ring
    change (∑ j : Fin n, C (eval x (pderiv j g)) * (X j - C (x j))) - g ∈ 𝔪 ^ 2
    rw [hneg]
    exact (𝔪 ^ 2).neg_mem htay

private theorem affineSpaceCotangentEquiv_toCotangent (x : Fin n → k)
    (g : MvPolynomial (Fin n) k)
    (hg : g ∈ RingHom.ker (evalPoint x : MvPolynomial (Fin n) k →+* k)) :
    affineSpaceCotangentEquiv x
        ((RingHom.ker (evalPoint x : MvPolynomial (Fin n) k →+* k)).toCotangent ⟨g, hg⟩) =
      fun j ↦ eval x (pderiv j g) := by
  ext j
  simp [affineSpaceCotangentEquiv]

/-- **Equation `equ:tang-spc` (`main.tex:314-326`)**: for an affine scheme
`X = Spec (k[T₁, …, Tₙ] / (p₁, …, pₘ))` and a `k`-valued point `x ∈ X`, the Zariski tangent space
`T_x X` is canonically `k`-linearly isomorphic to the kernel of the Jacobian matrix
`J_{p₁, …, pₘ}(x)`. -/
noncomputable def affineTangentSpaceEquivKerJacobian
    (p : Fin m → MvPolynomial (Fin n) k) (x : Fin n → k)
    (hp : ∀ i : Fin m, eval x (p i) = 0) :
    Module.Dual k
      (TauCeti.AlgebraicGeometry.ZariskiCotangentSpace
        (Spec (CommRingCat.of (MvPolynomial (Fin n) k ⧸ Ideal.span (Set.range p))))
        (quotientPoint (Ideal.span (Set.range p)) (evalPoint x)
          (Ideal.span_le.mpr (by
            rintro _ ⟨i, rfl⟩
            change evalPoint x (p i) = 0
            rw [evalPoint_apply, hp i]))).kernelPoint)
      ≃ₗ[k]
    LinearMap.ker (jacobianMatrix p x).mulVecLin := by
  let I : Ideal (MvPolynomial (Fin n) k) := Ideal.span (Set.range p)
  have hI : I ≤ RingHom.ker (evalPoint x).toRingHom :=
    Ideal.span_le.mpr fun _ ⟨i, hi⟩ ↦ by
      rw [← hi]
      change evalPoint x (p i) = 0
      rw [evalPoint_apply, hp i]
  let f := evalPoint x
  let eCot : TauCeti.AlgebraicGeometry.ZariskiCotangentSpace
      (Spec (CommRingCat.of (MvPolynomial (Fin n) k))) f.kernelPoint ≃ₗ[k] (Fin n → k) :=
    (AlgHom.kernelCotangentLinearEquivZariski f).symm.trans (affineSpaceCotangentEquiv x)
  let eTan : Module.Dual k
      (TauCeti.AlgebraicGeometry.ZariskiCotangentSpace
        (Spec (CommRingCat.of (MvPolynomial (Fin n) k))) f.kernelPoint) ≃ₗ[k] (Fin n → k) :=
    { toFun := fun φ j ↦ φ (eCot.symm (Pi.single j 1))
      map_add' := fun φ₁ φ₂ ↦ by ext j; simp
      map_smul' := fun c φ ↦ by ext j; simp
      invFun := fun v ↦
        { toFun := fun z ↦ ∑ j : Fin n, eCot z j * v j
          map_add' := fun z₁ z₂ ↦ by simp [map_add, add_mul, Finset.sum_add_distrib]
          map_smul' := fun c z ↦ by
            simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring }
      left_inv := fun φ ↦ by
        apply LinearMap.ext; intro z
        have hz : z = ∑ j : Fin n, eCot z j • eCot.symm (Pi.single j (1 : k)) := by
          apply eCot.injective
          simp only [map_sum, map_smul, LinearEquiv.apply_symm_apply]
          ext i
          simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hz]
        simp [map_sum, map_smul, smul_eq_mul]
      right_inv := fun v ↦ by
        ext j
        simp [LinearEquiv.apply_symm_apply, Pi.single_apply] }
  have hrange :
      (LinearMap.range (tangentInclusion I f hI)).map eTan.toLinearMap =
        LinearMap.ker (jacobianMatrix p x).mulVecLin := by
    rw [tangentInclusion,
      range_dualMap_of_surjective (cotangentPullback_surjective I f hI),
      ker_cotangentPullback I f hI]
    ext v
    simp only [Submodule.mem_map, Submodule.mem_dualAnnihilator, LinearMap.mem_ker,
      Matrix.mulVecLin_apply, Submodule.restrictScalars_mem]
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      ext i
      simp only [Matrix.mulVec, dotProduct, jacobianMatrix_apply, Pi.zero_apply]
      have hmem : p i ∈ I := Ideal.subset_span ⟨i, rfl⟩
      have h0 := hφ ((AlgHom.kernelCotangentLinearEquivZariski f)
        ((RingHom.ker (f : MvPolynomial (Fin n) k →+* k)).toCotangent ⟨p i, hI hmem⟩))
        ⟨_, ⟨⟨p i, hI hmem⟩, hmem, rfl⟩, rfl⟩
      have hu : eCot ((AlgHom.kernelCotangentLinearEquivZariski f)
          ((RingHom.ker (f : MvPolynomial (Fin n) k →+* k)).toCotangent ⟨p i, hI hmem⟩)) =
          fun j ↦ eval x (pderiv j (p i)) := by
        simp only [eCot, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
        exact affineSpaceCotangentEquiv_toCotangent x (p i) (hI hmem)
      have hcalc :
          ∑ j : Fin n, eval x (pderiv j (p i)) * eTan φ j =
            φ ((AlgHom.kernelCotangentLinearEquivZariski f)
              ((RingHom.ker (f : MvPolynomial (Fin n) k →+* k)).toCotangent ⟨p i, hI hmem⟩)) := by
        have hstep := LinearMap.congr_fun (eTan.symm_apply_apply φ)
          ((AlgHom.kernelCotangentLinearEquivZariski f)
            ((RingHom.ker (f : MvPolynomial (Fin n) k →+* k)).toCotangent ⟨p i, hI hmem⟩))
        change ∑ j : Fin n, eCot ((AlgHom.kernelCotangentLinearEquivZariski f)
            ((RingHom.ker (f : MvPolynomial (Fin n) k →+* k)).toCotangent ⟨p i, hI hmem⟩)) j *
            eTan φ j = _ at hstep
        rwa [hu] at hstep
      change ∑ j : Fin n, eval x (pderiv j (p i)) * eTan φ j = 0
      rw [hcalc, h0]
    · intro hv
      refine ⟨eTan.symm v, ?_, eTan.apply_symm_apply v⟩
      rintro _ ⟨_, ⟨⟨g, hg⟩, hgI, rfl⟩, rfl⟩
      have hu : eCot ((AlgHom.kernelCotangentLinearEquivZariski f)
          ((RingHom.ker (f : MvPolynomial (Fin n) k →+* k)).toCotangent ⟨g, hg⟩)) =
          fun j ↦ eval x (pderiv j g) := by
        simp only [eCot, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
        exact affineSpaceCotangentEquiv_toCotangent x g hg
      change ∑ j : Fin n, eCot ((AlgHom.kernelCotangentLinearEquivZariski f)
          ((RingHom.ker (f : MvPolynomial (Fin n) k →+* k)).toCotangent ⟨g, hg⟩)) j * v j = 0
      rw [hu]
      have hgI' : g ∈ I := hgI
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hgI'
      · rintro _ ⟨i, rfl⟩
        have hvi := congrFun hv i
        simpa [Matrix.mulVec, dotProduct, jacobianMatrix_apply] using hvi
      · simp
      · intro a b _ _ ha hb
        simp only [map_add, add_mul, Finset.sum_add_distrib, ha, hb, add_zero]
      · intro r a haI ha
        have ha0 : eval x a = 0 := by
          simpa [RingHom.mem_ker, evalPoint_apply] using hI haI
        simp only [smul_eq_mul, Derivation.leibniz, map_add, map_mul, ha0, zero_mul, add_zero]
        have hfac : ∑ j : Fin n, eval x r * eval x (pderiv j a) * v j =
            eval x r * ∑ j : Fin n, eval x (pderiv j a) * v j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hfac, ha, mul_zero]
  let e1 := LinearEquiv.ofInjective (tangentInclusion I f hI) (fact_tang_incl I f hI)
  let e2 := eTan.submoduleMap (LinearMap.range (tangentInclusion I f hI))
  exact (e1.trans e2).trans (LinearEquiv.ofEq _ _ hrange)

end AffineJacobianField

end ZariskiTangentSpaces

/-! ### Polynomial vanishing ideals (`main.tex:276, 338-348`) -/

section PolynomialIdeals

variable {n : ℕ}

/-- Homogeneous linear polynomial `∑ⱼ wⱼ Tⱼ ∈ 𝔽₂[T₁, …, Tₙ]`. -/
noncomputable def linearForm (w : Fin n → ZMod 2) : MvPolynomial (Fin n) (ZMod 2) :=
  ∑ j : Fin n, C (w j) * X j

@[simp]
theorem eval_linearForm (w v : Fin n → ZMod 2) : eval v (linearForm w) = f2Dot w v := by
  simp [linearForm, f2Dot_eq_sum]

theorem totalDegree_linearForm_le (w : Fin n → ZMod 2) : (linearForm w).totalDegree ≤ 1 := by
  refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
  calc
    (C (w j) * X j).totalDegree ≤ (C (w j)).totalDegree + (X j).totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + 1 := add_le_add (by simp) (by simp)
    _ = 1 := by omega

theorem pderiv_linearForm (w : Fin n → ZMod 2) (j : Fin n) :
    pderiv j (linearForm w) = C (w j) := by
  simp only [linearForm, map_sum, pderiv_C_mul, pderiv_X]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [Pi.single_eq_of_ne hi]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The scheme-theoretic defining ideal `I(Y) = ⟨∑ wⱼ Tⱼ : w ∈ A⊥⟩ ⊂ 𝔽₂[T₁, …, Tₙ]` of the
linear variety `Y` associated with `A ⊆ 𝔽₂ⁿ` (`main.tex:338-343`). -/
noncomputable def linearVarietyIdeal (A : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Ideal (MvPolynomial (Fin n) (ZMod 2)) :=
  Ideal.span (linearForm '' (orthComp A : Set (Fin n → ZMod 2)))

theorem eval_eq_zero_of_mem_linearVarietyIdeal {A : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {f : MvPolynomial (Fin n) (ZMod 2)} (hf : f ∈ linearVarietyIdeal A) {a : Fin n → ZMod 2}
    (ha : a ∈ A) : eval a f = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨w, hw, rfl⟩
    rw [eval_linearForm, f2Dot_comm]
    exact hw a ha
  · simp
  · intro p q _ _ hp hq; simp [hp, hq]
  · intro r p _ hp; simp [hp]

/-- Scheme-theoretic space `I_{d, Y} = { f ∈ I(Y) | deg(f) ≤ d }` of polynomials of total degree
at most `d` in the defining ideal of the linear variety `Y` (`main.tex:338-369`, Section 3.4). -/
noncomputable def idealDegreeLe (A : Submodule (ZMod 2) (Fin n → ZMod 2)) (d : ℕ) :
    Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)) where
  carrier := { f | f ∈ linearVarietyIdeal A ∧ f.totalDegree ≤ d }
  zero_mem' := ⟨Ideal.zero_mem _, by simp⟩
  add_mem' {f g} hf hg :=
    ⟨Ideal.add_mem _ hf.1 hg.1, (MvPolynomial.totalDegree_add f g).trans (max_le hf.2 hg.2)⟩
  smul_mem' c f hf :=
    ⟨by
        rw [Algebra.smul_def]
        exact Ideal.mul_mem_left _ _ hf.1,
      (MvPolynomial.totalDegree_smul_le c f).trans hf.2⟩

/-- Pointwise-vanishing polynomial space
`I_{d, A}^{pt} = { f ∈ 𝔽₂[T₁, …, Tₙ] | deg(f) ≤ d ∧ ∀ a ∈ A, f(a) = 0 }`. -/
noncomputable def pointwiseVanishingDegreeLe (A : Submodule (ZMod 2) (Fin n → ZMod 2)) (d : ℕ) :
    Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)) where
  carrier := { f | f.totalDegree ≤ d ∧ ∀ a ∈ A, eval a f = 0 }
  zero_mem' := ⟨by simp, fun _ _ ↦ by simp⟩
  add_mem' {f g} hf hg :=
    ⟨(MvPolynomial.totalDegree_add f g).trans (max_le hf.1 hg.1),
      fun a ha ↦ by simp [hf.2 a ha, hg.2 a ha]⟩
  smul_mem' c f hf :=
    ⟨(MvPolynomial.totalDegree_smul_le c f).trans hf.1,
      fun a ha ↦ by simp [Algebra.smul_def, hf.2 a ha]⟩

/-- Multilinear (squarefree) pointwise-vanishing polynomial space
`I_{d, A}^{ml} = { f ∈ I_{d, A}^{pt} | ∀ m ∈ supp(f), ∀ j, m j ≤ 1 }`. -/
noncomputable def multilinearVanishingDegreeLe (A : Submodule (ZMod 2) (Fin n → ZMod 2)) (d : ℕ) :
    Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)) where
  carrier := { f | f.totalDegree ≤ d ∧ (∀ m ∈ f.support, ∀ j : Fin n, m j ≤ 1) ∧
    ∀ a ∈ A, eval a f = 0 }
  zero_mem' := ⟨by simp, fun _ hm ↦ by simp at hm, fun _ _ ↦ by simp⟩
  add_mem' {f g} hf hg :=
    ⟨(MvPolynomial.totalDegree_add f g).trans (max_le hf.1 hg.1),
      fun m hm j ↦ by
        rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hmf | hmg
        · exact hf.2.1 m hmf j
        · exact hg.2.1 m hmg j,
      fun a ha ↦ by simp [hf.2.2 a ha, hg.2.2 a ha]⟩
  smul_mem' c f hf :=
    ⟨(MvPolynomial.totalDegree_smul_le c f).trans hf.1,
      fun m hm j ↦ hf.2.1 m (MvPolynomial.support_smul hm) j,
      fun a ha ↦ by simp [Algebra.smul_def, hf.2.2 a ha]⟩

theorem idealDegreeLe_le_pointwiseVanishingDegreeLe
    (A : Submodule (ZMod 2) (Fin n → ZMod 2)) (d : ℕ) :
    idealDegreeLe A d ≤ pointwiseVanishingDegreeLe A d :=
  fun _ hf ↦ ⟨hf.2, fun _ ha ↦ eval_eq_zero_of_mem_linearVarietyIdeal hf.1 ha⟩

theorem linearForm_eq_sum (w : Fin n → ZMod 2) :
    linearForm w = ∑ j : Fin n, C (w j) * X j := by
  rw [linearForm]

theorem linearVarietyIdeal_eq_span (A : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    linearVarietyIdeal A = Ideal.span (linearForm '' (orthComp A : Set (Fin n → ZMod 2))) := by
  rw [linearVarietyIdeal]

theorem mem_idealDegreeLe {A : Submodule (ZMod 2) (Fin n → ZMod 2)} {d : ℕ}
    {f : MvPolynomial (Fin n) (ZMod 2)} :
    f ∈ idealDegreeLe A d ↔ f ∈ linearVarietyIdeal A ∧ f.totalDegree ≤ d := Iff.rfl

theorem mem_pointwiseVanishingDegreeLe {A : Submodule (ZMod 2) (Fin n → ZMod 2)} {d : ℕ}
    {f : MvPolynomial (Fin n) (ZMod 2)} :
    f ∈ pointwiseVanishingDegreeLe A d ↔ f.totalDegree ≤ d ∧ ∀ a ∈ A, eval a f = 0 := Iff.rfl

theorem mem_multilinearVanishingDegreeLe {A : Submodule (ZMod 2) (Fin n → ZMod 2)} {d : ℕ}
    {f : MvPolynomial (Fin n) (ZMod 2)} :
    f ∈ multilinearVanishingDegreeLe A d ↔
      f.totalDegree ≤ d ∧ (∀ m ∈ f.support, ∀ j : Fin n, m j ≤ 1) ∧
        ∀ a ∈ A, eval a f = 0 := Iff.rfl

end PolynomialIdeals

end Papers.arxiv_2205_10488
