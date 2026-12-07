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

/-!
# Trace Uniqueness, Hilbert–Schmidt Adjoints, and Functional Densities

This module formalizes the uniqueness of the canonical trace on multi-matrix algebras, self-duality
of the positive cone under the canonical trace, the Hilbert–Schmidt adjoint $F^*$, explicit formulas
for $\mu_{\mathcal{A}}^*$, and the functional density $\mathscr{D}[\omega]$ and linear isomorphism
`functionalDensityEquiv` from Fullwood and Parzygnat, *On quantum states over time*
(`arXiv:2202.03607v3`).

## Main declarations

* `Papers.arxiv_2202_03607.trace_unique_matrix` and
  `Papers.arxiv_2202_03607.multiMatrixTrace_unique`: uniqueness of the canonical tracial
  functional $\mathrm{tr}$ on matrix and multi-matrix algebras.
* `Papers.arxiv_2202_03607.isPositive_iff_forall_algTrace_nonneg`: self-duality of the
  positive cone under $\mathrm{tr}$.
* `Papers.arxiv_2202_03607.hsAdjoint` and `Papers.arxiv_2202_03607.hsAdjoint_mulMap_apply`:
  Hilbert–Schmidt adjoint $F^*$, duality with positivity and unitality, and explicit formulas
  for $\mu_{\mathcal{A}}^*$.
* `Papers.arxiv_2202_03607.functionalDensity` and
  `Papers.arxiv_2202_03607.functionalDensityEquiv`: functional density $\mathscr{D}[\omega]$ and
  its trace duality isomorphism.

## Source correspondence

* Notation 2.1 (`mainv3.tex`, lines 590–599): `trace_unique_matrix`, `multiMatrixTrace_unique`,
  `hsAdjoint`, `blockComponent_hsAdjoint`, `isUnitalMap_iff_isTracePreservingMap_hsAdjoint`,
  `isSelfAdjointMap_hsAdjoint_iff`, `functionalDensity`, `functionalDensityEquiv`.
* Lemma 4.5 (, lines 2635–2652): `hsAdjoint_mulMap_apply`,
  `hsAdjoint_mulMap_one`, `hsAdjoint_mulMap_matrix_apply`,
  `hsAdjoint_mulMap_multiMatrix_component`.
-/

public section

noncomputable section

open scoped Matrix TensorProduct ComplexOrder

namespace Papers.arxiv_2202_03607

/-! ### Uniqueness of the canonical trace on multi-matrix algebras -/

/-- On a complex matrix algebra $\mathbb{M}_m(\mathbb{C})$, the standard matrix trace is the unique
linear functional $\tau$ satisfying $\tau(AB) = \tau(BA)$ and $\tau(\mathds{1}_m) = m$. -/
theorem trace_unique_matrix {m : Type*} [Fintype m] [DecidableEq m]
    (τ : Matrix m m ℂ →ₗ[ℂ] ℂ)
    (hcomm : ∀ A B : Matrix m m ℂ, τ (A * B) = τ (B * A))
    (hone : τ 1 = (Fintype.card m : ℂ)) :
    τ = Matrix.traceLinearMap m ℂ ℂ := by
  have hoff : ∀ i j : m, i ≠ j → τ (Matrix.single i j (1 : ℂ)) = 0 := fun i j hij ↦ by
    have hmul : Matrix.single i j (1 : ℂ) * Matrix.single j j (1 : ℂ) =
        Matrix.single i j 1 := by simp
    have hmul' : Matrix.single j j (1 : ℂ) * Matrix.single i j (1 : ℂ) = 0 := by
      ext r s
      rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k = j
      · subst hk; simp [Matrix.single_apply, hij]
      · simp [Matrix.single_apply, Ne.symm hk]
    rw [← hmul, hcomm, hmul', map_zero]
  have hdiag : ∀ i j : m, τ (Matrix.single i i (1 : ℂ)) = τ (Matrix.single j j (1 : ℂ)) := by
    intro i j
    have h1 : Matrix.single i j (1 : ℂ) * Matrix.single j i (1 : ℂ) =
        Matrix.single i i 1 := by simp
    have h2 : Matrix.single j i (1 : ℂ) * Matrix.single i j (1 : ℂ) =
        Matrix.single j j 1 := by simp
    rw [← h1, hcomm, h2]
  have hdiag_one : ∀ i : m, τ (Matrix.single i i (1 : ℂ)) = 1 := fun i ↦ by
    have hcard_ne : (Fintype.card m : ℂ) ≠ 0 := by
      have : Nonempty m := ⟨i⟩
      exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have h1 : (1 : Matrix m m ℂ) = ∑ j : m, Matrix.single j j (1 : ℂ) := by
      ext r s
      rw [Matrix.sum_apply, Matrix.one_apply]
      by_cases hrs : r = s
      · subst hrs
        simp only [↓reduceIte]
        symm
        rw [Finset.sum_eq_single r]
        · simp
        · intro k _ hkr; simp [hkr]
        · intro hr; exact False.elim (hr (Finset.mem_univ r))
      · simp only [hrs, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hkr : k = r
        · subst hkr; simp [hrs]
        · simp [hkr]
    have hsum : (Fintype.card m : ℂ) * τ (Matrix.single i i (1 : ℂ)) = (Fintype.card m : ℂ) := by
      calc (Fintype.card m : ℂ) * τ (Matrix.single i i (1 : ℂ))
        _ = ∑ _j : m, τ (Matrix.single i i (1 : ℂ)) := by simp
        _ = ∑ j : m, τ (Matrix.single j j (1 : ℂ)) :=
            Finset.sum_congr rfl fun j _ ↦ hdiag i j
        _ = τ (∑ j : m, Matrix.single j j (1 : ℂ)) := (map_sum τ _ _).symm
        _ = τ 1 := by rw [← h1]
        _ = (Fintype.card m : ℂ) := hone
    exact mul_left_cancel₀ hcard_ne (by simpa using hsum)
  ext M
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  rw [map_sum]
  change ∑ i : m, τ (∑ j : m, Matrix.single i j (M i j)) = M.trace
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum, Finset.sum_eq_single i]
  · have hsmul : Matrix.single i i (M i i) = M i i • Matrix.single i i (1 : ℂ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [hsmul, map_smul, hdiag_one i, smul_eq_mul, mul_one]; rfl
  · intro j _ hji
    have hsmul : Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : ℂ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [hsmul, map_smul, hoff i j (Ne.symm hji), smul_zero]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- On a multi-matrix algebra $\mathcal{A} = \bigoplus_{x \in X} \mathbb{M}_{I(x)}(\mathbb{C})$,
`multiMatrixTrace` is the unique linear functional $\tau$ satisfying $\tau(AB) = \tau(BA)$ and
$\tau(\mathds{1}_{I(x)}) = |I(x)|$ for all $x \in X$. -/
theorem multiMatrixTrace_unique {X : Type*} {I : X → Type*}
    [Fintype X] [DecidableEq X] [∀ x, Fintype (I x)] [∀ x, DecidableEq (I x)]
    (τ : MultiMatrix I →ₗ[ℂ] ℂ)
    (hcomm : ∀ A B : MultiMatrix I, τ (A * B) = τ (B * A))
    (hone : ∀ x : X, τ (includeComponent x (1 : Matrix (I x) (I x) ℂ)) =
      (Fintype.card (I x) : ℂ)) :
    τ = multiMatrixTrace := by
  apply LinearMap.ext
  intro A
  have hdecomp : A = ∑ x : X, includeComponent x (A x) := (sum_includeComponent A).symm
  conv_lhs => rw [hdecomp]
  rw [map_sum, multiMatrixTrace_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hcomp : τ ∘ₗ includeComponent x = Matrix.traceLinearMap (I x) ℂ ℂ := by
    apply trace_unique_matrix
    · intro M N
      simp only [LinearMap.comp_apply, ← includeComponent_mul_same]
      exact hcomm _ _
    · exact hone x
  exact congrArg (fun f : Matrix (I x) (I x) ℂ →ₗ[ℂ] ℂ ↦ f (A x)) hcomp

/-! ### Self-duality of the positive cone under the canonical trace -/

/-- An element $a$ of a `FiniteDimCStarAlg` is positive if and only if $\mathrm{tr}(x a)$ is a
nonnegative real number for every positive element $x$. -/
theorem isPositive_iff_forall_algTrace_nonneg {A : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A] (a : A) :
    IsPositive a ↔ ∀ x : A, IsPositive x →
      0 ≤ (algTrace (x * a)).re ∧ (algTrace (x * a)).im = 0 := by
  constructor
  · rintro ⟨b, rfl⟩ x ⟨c, rfl⟩
    have hmul : algTrace (star c * c * (star b * b)) =
        algTrace (star (b * star c) * (b * star c)) := by
      rw [star_mul, star_star]
      calc algTrace (star c * c * (star b * b))
        _ = algTrace (c * (star b * b) * star c) := by
            rw [mul_assoc (star c), algTrace_mul_comm (star c), mul_assoc]
        _ = algTrace ((c * star b) * (b * star c)) := by
            simp only [mul_assoc]
    rw [hmul]
    exact (isPositive_star_mul_self (b * star c)).algTrace_nonneg
  · intro h
    rw [isPositive_iff_forall_posSemidef]
    intro k
    let n := Fin (FiniteDimCStarAlg.blockDim (A := A) k)
    let M : Matrix n n ℂ := FiniteDimCStarAlg.equivMultiMatrix a k
    have hquad : ∀ v : n → ℂ,
        0 ≤ (star v ⬝ᵥ M.mulVec v).re ∧ (star v ⬝ᵥ M.mulVec v).im = 0 := by
      intro v
      let P : Matrix n n ℂ := Matrix.vecMulVec v (star v)
      have hPpos : P.PosSemidef := by
        by_cases hne : Nonempty n
        · obtain ⟨i₀⟩ := hne
          let B : Matrix n n ℂ := Matrix.of fun r s ↦ if r = i₀ then star (v s) else 0
          have hP : P = Bᴴ * B := by
            ext r s
            simp only [B, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, P,
              Matrix.vecMulVec_apply]
            rw [Finset.sum_eq_single i₀]
            · simp
            · intro t _ hti; simp [hti]
            · intro hi; exact False.elim (hi (Finset.mem_univ i₀))
          rw [hP]
          exact Matrix.posSemidef_conjTranspose_mul_self B
        · have hP : P = 0 := by
            ext r
            exact False.elim (hne ⟨r⟩)
          rw [hP]
          exact Matrix.PosSemidef.zero
      let x : A := FiniteDimCStarAlg.equivMultiMatrix.symm
        (includeComponent (I := fun y ↦ Fin (FiniteDimCStarAlg.blockDim (A := A) y)) k P)
      have hxpos : IsPositive x := by
        rw [isPositive_iff_forall_posSemidef]
        intro y
        simp only [x, StarAlgEquiv.apply_symm_apply]
        by_cases hyk : y = k
        · subst hyk; rw [includeComponent_apply_same]; exact hPpos
        · rw [includeComponent_apply_of_ne hyk]; exact Matrix.PosSemidef.zero
      have htr : algTrace (x * a) = star v ⬝ᵥ M.mulVec v := by
        rw [algTrace_def, map_mul]
        simp only [x, StarAlgEquiv.apply_symm_apply]
        have hmul :
            includeComponent (I := fun y ↦ Fin (FiniteDimCStarAlg.blockDim (A := A) y)) k P *
              FiniteDimCStarAlg.equivMultiMatrix a =
            includeComponent (I := fun y ↦ Fin (FiniteDimCStarAlg.blockDim (A := A) y)) k
              (P * M) :=
          by
            ext y r s
            by_cases hyk : y = k
            · subst hyk; simp [M]
            · simp [hyk]
        rw [hmul, multiMatrixTrace_includeComponent, Matrix.trace]
        simp only [Matrix.diag_apply, Matrix.mul_apply, P, Matrix.vecMulVec_apply,
          dotProduct, Matrix.mulVec, Pi.star_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [← htr]
      exact h x hxpos
    have hHerm : M.IsHermitian := by
      rw [Matrix.IsHermitian]
      ext i j
      have hreal : ∀ v : n → ℂ, star (star v ⬝ᵥ M.mulVec v) = star v ⬝ᵥ M.mulVec v := fun v ↦ by
        rw [Complex.star_def]
        exact Complex.conj_eq_iff_im.mpr (hquad v).2
      have hform : ∀ v : n → ℂ, star v ⬝ᵥ M.mulVec v = ∑ r, ∑ s, star (v r) * M r s * v s :=
        fun v ↦ by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
          ring
      have h1 := hreal (Pi.single i (1 : ℂ) + Pi.single j (1 : ℂ))
      have h2 := hreal (Pi.single i (1 : ℂ) + Pi.single j Complex.I)
      have hi := hreal (Pi.single i (1 : ℂ))
      have hj := hreal (Pi.single j (1 : ℂ))
      have heval : ∀ (c : ℂ),
          star (Pi.single i (1 : ℂ) + Pi.single j c) ⬝ᵥ
            M.mulVec (Pi.single i (1 : ℂ) + Pi.single j c) =
            M i i + c * M i j + star c * M j i + (star c * c) * M j j := fun c ↦ by
        rw [hform]
        simp only [Pi.add_apply, star_add, Pi.single_apply, add_mul, mul_add]
        simp only [Finset.sum_add_distrib, ite_mul, zero_mul, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, apply_ite star, star_zero, star_one,
          one_mul, mul_one]
        ring
      have heval1 : star (Pi.single i (1 : ℂ)) ⬝ᵥ M.mulVec (Pi.single i (1 : ℂ)) = M i i := by
        rw [hform]
        simp [Pi.single_apply]
      have hevalj : star (Pi.single j (1 : ℂ)) ⬝ᵥ M.mulVec (Pi.single j (1 : ℂ)) = M j j := by
        rw [hform]
        simp [Pi.single_apply]
      rw [heval1] at hi
      rw [hevalj] at hj
      rw [heval 1] at h1
      rw [heval Complex.I] at h2
      simp only [star_one, one_mul, star_add, hi, hj, star_mul'] at h1 h2
      have hsum1 : star (M i j) + star (M j i) = M i j + M j i := by
        linear_combination h1
      have hsum2 : -Complex.I * star (M i j) + Complex.I * star (M j i) =
          Complex.I * M i j - Complex.I * M j i := by
        have hI : star Complex.I = -Complex.I := by
          rw [Complex.star_def, Complex.conj_I]
        have hI' : star (-Complex.I) = Complex.I := by
          rw [star_neg, hI, neg_neg]
        rw [hI, hI'] at h2
        linear_combination h2
      change star (M j i) = M i j
      have hmulI : Complex.I * (star (M j i) - M i j) = 0 := by
        linear_combination (hsum2 + Complex.I * hsum1) / 2
      have hdiff : star (M j i) - M i j = 0 :=
        (mul_eq_zero.mp hmulI).resolve_left Complex.I_ne_zero
      exact sub_eq_zero.mp hdiff
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hHerm, fun v ↦ ?_⟩
    exact Complex.le_def.mpr ⟨(hquad v).1, (hquad v).2.symm⟩

/-! ### Hilbert–Schmidt adjoint and functional density -/

section HSAdjoint

variable {A B C D : Type*}
  [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A]
  [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] [FiniteDimCStarAlg B]
  [Ring C] [StarRing C] [Algebra ℂ C] [StarModule ℂ C] [FiniteDimCStarAlg C]
  [Ring D] [StarRing D] [Algebra ℂ D] [StarModule ℂ D] [FiniteDimCStarAlg D]

/-- The Hilbert–Schmidt adjoint $F^* : \mathcal{A} \to \mathcal{B}$ of a linear map
$F : \mathcal{B} \to \mathcal{A}$ between finite-dimensional $C^*$-algebras, uniquely characterized
by $\mathrm{tr}(a^\dagger F(b)) = \mathrm{tr}(F^*(a)^\dagger b)$ for all $a \in \mathcal{A}$ and
$b \in \mathcal{B}$. -/
def hsAdjoint (F : B →ₗ[ℂ] A) : A →ₗ[ℂ] B where
  toFun a := ∑ β : Idx B, algTrace (star (F (basis β)) * a) • basis β
  map_add' a₁ a₂ := by simp only [mul_add, map_add, add_smul, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [Algebra.mul_smul_comm, map_smul, smul_eq_mul, RingHom.id_apply, mul_smul,
      Finset.smul_sum]

/-- Explicit basis expansion of `hsAdjoint F a`. -/
theorem hsAdjoint_def (F : B →ₗ[ℂ] A) (a : A) :
    hsAdjoint F a = ∑ β : Idx B, algTrace (star (F (basis β)) * a) • basis β := by rfl

/-- Expansion of `star (hsAdjoint F a)` in the conjugate basis $\{e_\beta^\dagger\}$. -/
theorem star_hsAdjoint_apply (F : B →ₗ[ℂ] A) (a : A) :
    star (hsAdjoint F a) = ∑ β : Idx B, algTrace (star a * F (basis β)) • star (basis β) := by
  rw [hsAdjoint_def, star_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [star_smul, ← algTrace_star, star_mul, star_star]

/-- Defining adjoint relation for the Hilbert–Schmidt adjoint:
$\mathrm{tr}(F^*(a)^\dagger b) = \mathrm{tr}(a^\dagger F(b))$. -/
theorem algTrace_star_hsAdjoint_mul (F : B →ₗ[ℂ] A) (a : A) (b : B) :
    algTrace (star (hsAdjoint F a) * b) = algTrace (star a * F b) := by
  rw [star_hsAdjoint_apply, Finset.sum_mul, map_sum]
  have h1 :
      ∑ β : Idx B, algTrace ((algTrace (star a * F (basis β)) • star (basis β)) * b) =
        algTrace (star a * F (∑ β : Idx B, algTrace (star (basis β) * b) • basis β)) := by
    rw [map_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Algebra.smul_mul_assoc, map_smul, map_smul, Algebra.mul_smul_comm, map_smul,
      smul_eq_mul, smul_eq_mul, mul_comm]
  rw [h1, sum_algTrace_star_basis_smul]

/-- Symmetric form of the Hilbert–Schmidt adjoint relation:
$\mathrm{tr}(a^\dagger F(b)) = \mathrm{tr}(F^*(a)^\dagger b)$. -/
theorem algTrace_star_mul_apply (F : B →ₗ[ℂ] A) (a : A) (b : B) :
    algTrace (star a * F b) = algTrace (star (hsAdjoint F a) * b) :=
  (algTrace_star_hsAdjoint_mul F a b).symm

/-- Uniqueness characterization of the Hilbert–Schmidt adjoint: $G = F^*$ if and only if
$\mathrm{tr}(a^\dagger F(b)) = \mathrm{tr}(G(a)^\dagger b)$ for all $a \in \mathcal{A}$ and
$b \in \mathcal{B}$. -/
theorem eq_hsAdjoint_iff (F : B →ₗ[ℂ] A) (G : A →ₗ[ℂ] B) :
    G = hsAdjoint F ↔ ∀ (a : A) (b : B), algTrace (star a * F b) = algTrace (star (G a) * b) := by
  refine ⟨by rintro rfl a b; exact algTrace_star_mul_apply F a b, fun h ↦ ?_⟩
  ext a
  apply star_injective
  apply eq_of_forall_algTrace_mul_right_eq
  intro b
  rw [← h a b, algTrace_star_mul_apply]

/-- The Hilbert–Schmidt adjoint is involutive: $(F^*)^* = F$. -/
@[simp]
theorem hsAdjoint_hsAdjoint (F : B →ₗ[ℂ] A) : hsAdjoint (hsAdjoint F) = F := by
  symm
  rw [eq_hsAdjoint_iff]
  intro b a
  apply star_injective
  rw [← algTrace_star, ← algTrace_star, star_mul, star_mul, star_star, star_star,
    algTrace_star_hsAdjoint_mul]

/-- The Hilbert–Schmidt adjoint of the identity map is the identity map. -/
@[simp]
theorem hsAdjoint_id : hsAdjoint (LinearMap.id : A →ₗ[ℂ] A) = LinearMap.id := by
  symm; rw [eq_hsAdjoint_iff]; intro a b; rfl

/-- Contravariance of the Hilbert–Schmidt adjoint under composition:
$(F \circ G)^* = G^* \circ F^*$. -/
theorem hsAdjoint_comp (F : B →ₗ[ℂ] A) (G : C →ₗ[ℂ] B) :
    hsAdjoint (F ∘ₗ G) = hsAdjoint G ∘ₗ hsAdjoint F := by
  symm
  rw [eq_hsAdjoint_iff]
  intro a c
  simp only [LinearMap.comp_apply]
  rw [algTrace_star_mul_apply F a (G c), algTrace_star_mul_apply G (hsAdjoint F a) c]

/-- Additivity of the Hilbert–Schmidt adjoint. -/
@[simp]
theorem hsAdjoint_add (F₁ F₂ : B →ₗ[ℂ] A) :
    hsAdjoint (F₁ + F₂) = hsAdjoint F₁ + hsAdjoint F₂ := by
  symm; rw [eq_hsAdjoint_iff]; intro a b; simp [mul_add, add_mul, algTrace_star_mul_apply]

/-- Subtraction law for the Hilbert–Schmidt adjoint. -/
@[simp]
theorem hsAdjoint_sub (F₁ F₂ : B →ₗ[ℂ] A) :
    hsAdjoint (F₁ - F₂) = hsAdjoint F₁ - hsAdjoint F₂ := by
  symm; rw [eq_hsAdjoint_iff]; intro a b; simp [mul_sub, sub_mul, algTrace_star_mul_apply]

/-- The Hilbert–Schmidt adjoint of the zero map is zero. -/
@[simp]
theorem hsAdjoint_zero : hsAdjoint (0 : B →ₗ[ℂ] A) = 0 := by
  symm; rw [eq_hsAdjoint_iff]; intro a b; simp

/-- Conjugate-linearity of the Hilbert–Schmidt adjoint with respect to complex scalars:
$(c F)^* = \bar{c} F^*$. -/
@[simp]
theorem hsAdjoint_smul (c : ℂ) (F : B →ₗ[ℂ] A) :
    hsAdjoint (c • F) = star c • hsAdjoint F := by
  symm
  rw [eq_hsAdjoint_iff]
  intro a b
  simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, algTrace_star_mul_apply]

/-- The Hilbert–Schmidt adjoint commutes with tensor products of linear maps:
$(F \otimes G)^* = F^* \otimes G^*$. -/
theorem hsAdjoint_tensorMap (F : B →ₗ[ℂ] A) (G : D →ₗ[ℂ] C) :
    hsAdjoint (TensorProduct.map F G) = TensorProduct.map (hsAdjoint F) (hsAdjoint G) := by
  symm
  rw [eq_hsAdjoint_iff]
  intro x y
  induction x using TensorProduct.inductionOn with
  | tmul a c =>
    induction y using TensorProduct.inductionOn with
    | tmul b d =>
      simp only [TensorProduct.star_tmul, TensorProduct.map_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, algTrace_tmul, algTrace_star_mul_apply]
    | add y₁ y₂ hy₁ hy₂ =>
      rw [map_add, mul_add, map_add, mul_add, map_add, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [map_add, star_add, add_mul, map_add, star_add, add_mul, map_add, hx₁, hx₂]

/-- The $(y, x)$ block component of $F^*$ equals the Hilbert–Schmidt adjoint of the $(x, y)$
block component $F_{xy}$: $(F^*)_{yx} = (F_{xy})^*$. -/
theorem blockComponent_hsAdjoint {X Y : Type*} {I : X → Type*} {J : Y → Type*}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [∀ x, Fintype (I x)] [∀ x, DecidableEq (I x)]
    [∀ y, Fintype (J y)] [∀ y, DecidableEq (J y)]
    (F : MultiMatrix J →ₗ[ℂ] MultiMatrix I) (x : X) (y : Y) :
    blockComponent (hsAdjoint F) y x = hsAdjoint (blockComponent F x y) := by
  rw [eq_hsAdjoint_iff]
  intro Mx My
  have hL :
      algTrace (star Mx * blockComponent F x y My) =
        algTrace (star (includeComponent x Mx) * F (includeComponent y My)) := by
    have hmul :
        star (includeComponent x Mx) * F (includeComponent y My) =
          includeComponent x (star Mx * F (includeComponent y My) x) := by
      ext z i j
      by_cases hzx : z = x
      · subst hzx; simp
      · simp [hzx]
    rw [algTrace_multiMatrix_apply, hmul, multiMatrixTrace_includeComponent, algTrace_matrix_apply]
    rfl
  have hR :
      algTrace (star (blockComponent (hsAdjoint F) y x Mx) * My) =
        algTrace (star (hsAdjoint F (includeComponent x Mx)) * includeComponent y My) := by
    have hmul :
        star (hsAdjoint F (includeComponent x Mx)) * includeComponent y My =
          includeComponent y (star (hsAdjoint F (includeComponent x Mx) y) * My) := by
      ext z i j
      by_cases hzy : z = y
      · subst hzy; simp
      · simp [hzy]
    rw [algTrace_multiMatrix_apply, hmul, multiMatrixTrace_includeComponent, algTrace_matrix_apply]
    rfl
  rw [hL, hR, algTrace_star_mul_apply]

/-- A linear map $F : \mathcal{B} \to \mathcal{A}$ is unital if and only if its Hilbert–Schmidt
adjoint $F^* : \mathcal{A} \to \mathcal{B}$ is trace-preserving. -/
theorem isUnitalMap_iff_isTracePreservingMap_hsAdjoint (F : B →ₗ[ℂ] A) :
    IsUnitalMap F ↔ IsTracePreservingMap (hsAdjoint F) := by
  rw [isUnitalMap_iff, isTracePreservingMap_iff]
  have htr : ∀ a : A, algTrace (hsAdjoint F a) = algTrace (star (F 1) * a) := fun a ↦ by
    apply star_injective
    have h1 : star (algTrace (hsAdjoint F a)) = algTrace (star (hsAdjoint F a) * 1) := by
      rw [← algTrace_star, mul_one]
    rw [h1, algTrace_star_hsAdjoint_mul, ← algTrace_star, star_mul, star_star]
  simp_rw [htr]
  refine ⟨fun hF a ↦ by rw [hF, star_one, one_mul], fun h ↦ ?_⟩
  apply star_injective
  apply eq_of_forall_algTrace_mul_right_eq
  intro a
  rw [h a, star_one, one_mul]

/-- A linear map $F : \mathcal{A} \to \mathcal{B}$ is trace-preserving if and only if its
Hilbert–Schmidt adjoint $F^* : \mathcal{B} \to \mathcal{A}$ is unital. -/
theorem isTracePreservingMap_iff_isUnitalMap_hsAdjoint (F : A →ₗ[ℂ] B) :
    IsTracePreservingMap F ↔ IsUnitalMap (hsAdjoint F) := by
  rw [isUnitalMap_iff_isTracePreservingMap_hsAdjoint, hsAdjoint_hsAdjoint]

/-- If $F : \mathcal{B} \to \mathcal{A}$ is $\dagger$-preserving, then its Hilbert–Schmidt adjoint
$F^*$ is $\dagger$-preserving. -/
theorem IsSelfAdjointMap.hsAdjoint {F : B →ₗ[ℂ] A} (hF : IsSelfAdjointMap F) :
    IsSelfAdjointMap (Papers.arxiv_2202_03607.hsAdjoint F) := by
  intro a
  apply star_injective
  apply eq_of_forall_algTrace_mul_right_eq
  intro b
  rw [algTrace_star_hsAdjoint_mul, star_star, star_star, algTrace_mul_comm]
  have h1 :
      algTrace (Papers.arxiv_2202_03607.hsAdjoint F a * b) =
        algTrace (F b * a) := by
    apply star_injective
    calc star (algTrace (Papers.arxiv_2202_03607.hsAdjoint F a * b))
      _ = algTrace (star b * star (Papers.arxiv_2202_03607.hsAdjoint F a)) := by
          rw [← algTrace_star, star_mul]
      _ = algTrace (star (Papers.arxiv_2202_03607.hsAdjoint F a) * star b) :=
          algTrace_mul_comm _ _
      _ = algTrace (star a * F (star b)) := algTrace_star_hsAdjoint_mul F a (star b)
      _ = algTrace (star a * star (F b)) := by rw [hF b]
      _ = star (algTrace (F b * a)) := by rw [← algTrace_star, star_mul]
  exact h1.symm

/-- A linear map $F$ is $\dagger$-preserving if and only if its Hilbert–Schmidt adjoint $F^*$ is
$\dagger$-preserving. -/
theorem isSelfAdjointMap_hsAdjoint_iff (F : B →ₗ[ℂ] A) :
    IsSelfAdjointMap (hsAdjoint F) ↔ IsSelfAdjointMap F :=
  ⟨fun h ↦ hsAdjoint_hsAdjoint F ▸ h.hsAdjoint, fun h ↦ h.hsAdjoint⟩

/-- If $F : \mathcal{B} \to \mathcal{A}$ is positive, then its Hilbert–Schmidt adjoint
$F^* : \mathcal{A} \to \mathcal{B}$ is positive. -/
theorem IsPositiveMap.hsAdjoint {F : B →ₗ[ℂ] A} (hF : IsPositiveMap F) :
    IsPositiveMap (Papers.arxiv_2202_03607.hsAdjoint F) := by
  intro a ha
  rw [isPositive_iff_forall_algTrace_nonneg]
  intro b hb
  have hba : algTrace (b * Papers.arxiv_2202_03607.hsAdjoint F a) = algTrace (F b * a) := by
    calc algTrace (b * Papers.arxiv_2202_03607.hsAdjoint F a)
      _ = algTrace (Papers.arxiv_2202_03607.hsAdjoint F a * b) := algTrace_mul_comm _ _
      _ = algTrace (Papers.arxiv_2202_03607.hsAdjoint F (star a) * b) := by
          rw [ha.isSelfAdjoint.star_eq]
      _ = algTrace (star (Papers.arxiv_2202_03607.hsAdjoint F a) * b) := by
          rw [hF.isSelfAdjointMap.hsAdjoint a]
      _ = algTrace (star a * F b) := algTrace_star_hsAdjoint_mul F a b
      _ = algTrace (a * F b) := by rw [ha.isSelfAdjoint.star_eq]
      _ = algTrace (F b * a) := algTrace_mul_comm _ _
  rw [hba]
  exact (isPositive_iff_forall_algTrace_nonneg a).mp ha (F b) (hF b hb)

/-- A linear map $F$ is positive if and only if its Hilbert–Schmidt adjoint $F^*$ is positive. -/
theorem isPositiveMap_hsAdjoint_iff (F : B →ₗ[ℂ] A) :
    IsPositiveMap (hsAdjoint F) ↔ IsPositiveMap F :=
  ⟨fun h ↦ hsAdjoint_hsAdjoint F ▸ h.hsAdjoint, fun h ↦ h.hsAdjoint⟩

/-- The canonical trace $\mathrm{tr} : \mathcal{A} \to \mathbb{C}$ is the Hilbert–Schmidt adjoint
of the unital map $\mathrm{!}_{\mathcal{A}} : \mathbb{C} \to \mathcal{A}$. -/
@[simp]
theorem hsAdjoint_shriekMap : hsAdjoint (shriekMap A) = (algTrace : A →ₗ[ℂ] ℂ) := by
  symm
  rw [eq_hsAdjoint_iff]
  intro a z
  simp [shriekMap_apply, Algebra.mul_smul_comm, algTrace_star, mul_comm]

/-- The unital map $\mathrm{!}_{\mathcal{A}} : \mathbb{C} \to \mathcal{A}$ is the
Hilbert–Schmidt adjoint of the canonical trace $\mathrm{tr} : \mathcal{A} \to \mathbb{C}$. -/
@[simp]
theorem hsAdjoint_algTrace : hsAdjoint (algTrace : A →ₗ[ℂ] ℂ) = shriekMap A := by
  rw [← hsAdjoint_shriekMap (A := A), hsAdjoint_hsAdjoint]

/-- Explicit basis expansion of the Hilbert–Schmidt adjoint of multiplication
$\mu_{\mathcal{A}}^* : \mathcal{A} \to \mathcal{A} \otimes \mathcal{A}$:
$\mu_{\mathcal{A}}^*(a) = \sum_\alpha e_\alpha \otimes (e_\alpha^\dagger a)$. -/
theorem hsAdjoint_mulMap_apply (a : A) :
    hsAdjoint (mulMap A) a = ∑ α : Idx A, basis α ⊗ₜ[ℂ] (star (basis α) * a) := by
  symm
  let G : A →ₗ[ℂ] A ⊗[ℂ] A :=
    { toFun := fun x ↦ ∑ α : Idx A, basis α ⊗ₜ[ℂ] (star (basis α) * x)
      map_add' := fun x₁ x₂ ↦ by simp [mul_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp [Algebra.mul_smul_comm, TensorProduct.tmul_smul, Finset.smul_sum] }
  change G a = hsAdjoint (mulMap A) a
  suffices hG : G = hsAdjoint (mulMap A) from congrArg (fun f : A →ₗ[ℂ] A ⊗[ℂ] A ↦ f a) hG
  rw [eq_hsAdjoint_iff]
  intro x t
  induction t using TensorProduct.inductionOn with
  | tmul y₁ y₂ =>
    simp only [G, LinearMap.coe_mk, AddHom.coe_mk, star_sum, TensorProduct.star_tmul,
      Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul, map_sum, algTrace_tmul, star_mul,
      star_star, mulMap_tmul]
    have hsum :
        (∑ α : Idx A, algTrace (star (basis α) * y₁) * algTrace (star x * basis α * y₂)) =
          algTrace (star x * (∑ α : Idx A, algTrace (star (basis α) * y₁) • basis α) * y₂) := by
      rw [Finset.mul_sum, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, map_smul, smul_eq_mul]
    rw [hsum, sum_algTrace_star_basis_smul, mul_assoc]
  | add t₁ t₂ ht₁ ht₂ =>
    rw [map_add, mul_add, map_add, mul_add, map_add, ht₁, ht₂]

/-- Explicit basis expansion of $\mu_{\mathcal{A}}^*(1_{\mathcal{A}}) =
\sum_\alpha e_\alpha \otimes e_\alpha^\dagger$. -/
theorem hsAdjoint_mulMap_one :
    hsAdjoint (mulMap A) (1 : A) = ∑ α : Idx A, basis α ⊗ₜ[ℂ] star (basis α) := by
  simp [hsAdjoint_mulMap_apply]

/-- Explicit formula for the Hilbert–Schmidt adjoint of multiplication on a matrix algebra
$\mathbb{M}_m(\mathbb{C})$:
$\mu_{\mathbb{M}_m(\mathbb{C})}^*(M) = \sum_{i,j,k} M_{ij} E_{ik} \otimes E_{kj}$. -/
theorem hsAdjoint_mulMap_matrix_apply {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℂ) :
    hsAdjoint (mulMap (Matrix m m ℂ)) M =
      ∑ i : m, ∑ j : m, ∑ k : m,
        M i j • (Matrix.single i k (1 : ℂ) ⊗ₜ[ℂ] Matrix.single k j (1 : ℂ)) := by
  symm
  let G : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ ⊗[ℂ] Matrix m m ℂ :=
    { toFun := fun N ↦ ∑ i : m, ∑ j : m, ∑ k : m,
        N i j • (Matrix.single i k (1 : ℂ) ⊗ₜ[ℂ] Matrix.single k j (1 : ℂ))
      map_add' := fun N₁ N₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c N ↦ by simp [mul_smul, Finset.smul_sum] }
  change G M = hsAdjoint (mulMap (Matrix m m ℂ)) M
  suffices hG : G = hsAdjoint (mulMap (Matrix m m ℂ)) from
    congrArg (fun f : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ ⊗[ℂ] Matrix m m ℂ ↦ f M) hG
  rw [eq_hsAdjoint_iff]
  intro N t
  induction t using TensorProduct.inductionOn with
  | tmul Y₁ Y₂ =>
    simp only [G, LinearMap.coe_mk, AddHom.coe_mk, star_sum, star_smul, TensorProduct.star_tmul,
      Finset.sum_mul, map_sum, mulMap_tmul, algTrace_matrix_apply]
    have hterm : ∀ i j k : m,
        algTrace ((star (N i j) •
            (star (Matrix.single i k (1 : ℂ)) ⊗ₜ[ℂ] star (Matrix.single k j (1 : ℂ)))) *
          (Y₁ ⊗ₜ[ℂ] Y₂)) =
          star (N i j) * (Y₁ i k * Y₂ k j) := fun i j k ↦ by
      rw [smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, map_smul, algTrace_tmul,
        algTrace_matrix_apply, algTrace_matrix_apply, smul_eq_mul]
      change star (N i j) *
        (((Matrix.single i k (1 : ℂ))ᴴ * Y₁).trace * ((Matrix.single k j (1 : ℂ))ᴴ * Y₂).trace) =
        star (N i j) * (Y₁ i k * Y₂ k j)
      rw [trace_conjTranspose_single_mul, trace_conjTranspose_single_mul]
    simp_rw [hterm]
    change (Nᴴ * (Y₁ * Y₂)).trace = ∑ i : m, ∑ j : m, ∑ k : m, star (N i j) * (Y₁ i k * Y₂ k j)
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
  | add t₁ t₂ ht₁ ht₂ =>
    rw [map_add, mul_add, map_add, mul_add, map_add, ht₁, ht₂]

/-- Diagonal component specialization ($x' = x'' = x$) of the Hilbert–Schmidt adjoint of
multi-matrix multiplication:
$(\mu_{\mathcal{A}}^*)_{(x,x)x}(M) = \sum_{i,j,k} M_{ij} E_{ik}^{(m_x)} \otimes E_{kj}^{(m_x)}$. -/
@[simp]
theorem hsAdjoint_mulMap_multiMatrix_component_same {X : Type*} {I : X → Type*}
    [Fintype X] [DecidableEq X] [∀ x, Fintype (I x)] [∀ x, DecidableEq (I x)]
    (x : X) (M : Matrix (I x) (I x) ℂ) :
    TensorProduct.map (projectComponent x).toLinearMap (projectComponent x).toLinearMap
        (hsAdjoint (mulMap (MultiMatrix I)) (includeComponent x M)) =
      ∑ i : I x, ∑ j : I x, ∑ k : I x,
        M i j • (Matrix.single i k (1 : ℂ) ⊗ₜ[ℂ] Matrix.single k j (1 : ℂ)) := by
  apply star_injective
  apply eq_of_forall_algTrace_mul_right_eq
  intro t
  have hproj_adj :
      hsAdjoint (projectComponent (I := I) x).toLinearMap = includeComponent x := by
    symm
    rw [eq_hsAdjoint_iff]
    intro N E
    have hmul : star (includeComponent x N) * E = includeComponent x (star N * E x) := by
      ext z i j
      by_cases hzx : z = x
      · subst hzx; simp
      · simp [hzx]
    rw [algTrace_multiMatrix_apply, hmul, multiMatrixTrace_includeComponent, algTrace_matrix_apply]
    rfl
  let pmap : MultiMatrix I ⊗[ℂ] MultiMatrix I →ₗ[ℂ]
      Matrix (I x) (I x) ℂ ⊗[ℂ] Matrix (I x) (I x) ℂ :=
    TensorProduct.map (projectComponent x).toLinearMap (projectComponent x).toLinearMap
  have hpmap_adj :
      hsAdjoint pmap = TensorProduct.map (includeComponent x) (includeComponent x) := by
    rw [hsAdjoint_tensorMap, hproj_adj]
  change algTrace (star (pmap (hsAdjoint (mulMap (MultiMatrix I)) (includeComponent x M))) * t) = _
  have hmove :
      algTrace (star (pmap (hsAdjoint (mulMap (MultiMatrix I)) (includeComponent x M))) * t) =
        algTrace (star (hsAdjoint (mulMap (MultiMatrix I)) (includeComponent x M)) *
          hsAdjoint pmap t) := by
    simpa [hsAdjoint_hsAdjoint] using
      algTrace_star_hsAdjoint_mul (hsAdjoint pmap)
        (hsAdjoint (mulMap (MultiMatrix I)) (includeComponent x M)) t
  rw [hmove, hpmap_adj, algTrace_star_hsAdjoint_mul]
  clear hmove
  induction t using TensorProduct.inductionOn with
  | tmul Y₁ Y₂ =>
    rw [TensorProduct.map_tmul, mulMap_tmul, includeComponent_mul_same, star_includeComponent,
      includeComponent_mul_same, algTrace_multiMatrix_apply, multiMatrixTrace_includeComponent]
    have hmat := hsAdjoint_mulMap_matrix_apply M
    have htr := algTrace_star_hsAdjoint_mul (mulMap (Matrix (I x) (I x) ℂ)) M (Y₁ ⊗ₜ[ℂ] Y₂)
    rw [hmat, mulMap_tmul, algTrace_matrix_apply] at htr
    exact htr.symm
  | add t₁ t₂ ht₁ ht₂ =>
    rw [map_add, map_add, mul_add, map_add, mul_add, map_add, ht₁, ht₂]

/-- Off-diagonal component specialization ($\neg(x = x' \wedge x = x'')$) of the Hilbert–Schmidt
adjoint of multi-matrix multiplication: $(\mu_{\mathcal{A}}^*)_{(x',x'')x}(M) = 0$. -/
@[simp]
theorem hsAdjoint_mulMap_multiMatrix_component_of_ne {X : Type*} {I : X → Type*}
    [Fintype X] [DecidableEq X] [∀ x, Fintype (I x)] [∀ x, DecidableEq (I x)]
    {x x' x'' : X} (h : ¬(x = x' ∧ x = x'')) (M : Matrix (I x) (I x) ℂ) :
    TensorProduct.map (projectComponent x').toLinearMap (projectComponent x'').toLinearMap
        (hsAdjoint (mulMap (MultiMatrix I)) (includeComponent x M)) = 0 := by
  apply star_injective
  apply eq_of_forall_algTrace_mul_right_eq
  intro t
  have hproj_adj : ∀ (y : X),
      hsAdjoint (projectComponent (I := I) y).toLinearMap = includeComponent y := fun y ↦ by
    symm
    rw [eq_hsAdjoint_iff]
    intro N E
    have hmul : star (includeComponent y N) * E = includeComponent y (star N * E y) := by
      ext z i j
      by_cases hzy : z = y
      · subst hzy; simp
      · simp [hzy]
    rw [algTrace_multiMatrix_apply, hmul, multiMatrixTrace_includeComponent, algTrace_matrix_apply]
    rfl
  let pmap : MultiMatrix I ⊗[ℂ] MultiMatrix I →ₗ[ℂ]
      Matrix (I x') (I x') ℂ ⊗[ℂ] Matrix (I x'') (I x'') ℂ :=
    TensorProduct.map (projectComponent x').toLinearMap (projectComponent x'').toLinearMap
  have hpmap_adj :
      hsAdjoint pmap = TensorProduct.map (includeComponent x') (includeComponent x'') := by
    rw [hsAdjoint_tensorMap, hproj_adj x', hproj_adj x'']
  change algTrace (star (pmap (hsAdjoint (mulMap (MultiMatrix I)) (includeComponent x M))) * t) = _
  have hmove :
      algTrace (star (pmap (hsAdjoint (mulMap (MultiMatrix I)) (includeComponent x M))) * t) =
        algTrace (star (hsAdjoint (mulMap (MultiMatrix I)) (includeComponent x M)) *
          hsAdjoint pmap t) := by
    simpa [hsAdjoint_hsAdjoint] using
      algTrace_star_hsAdjoint_mul (hsAdjoint pmap)
        (hsAdjoint (mulMap (MultiMatrix I)) (includeComponent x M)) t
  rw [hmove, hpmap_adj, algTrace_star_hsAdjoint_mul, star_zero, zero_mul, map_zero]
  clear hmove
  induction t using TensorProduct.inductionOn with
  | tmul Y₁ Y₂ =>
    rw [TensorProduct.map_tmul, mulMap_tmul]
    by_cases h1 : x' = x''
    · subst h1
      have hne : x ≠ x' := fun hxx ↦ h ⟨hxx, hxx⟩
      rw [includeComponent_mul_same, star_includeComponent, includeComponent_mul_of_ne hne,
        map_zero]
    · rw [includeComponent_mul_of_ne h1, mul_zero, map_zero]
  | add t₁ t₂ ht₁ ht₂ =>
    rw [map_add, map_add, mul_add, map_add, ht₁, ht₂, add_zero]

/-- Multi-matrix component formula for the Hilbert–Schmidt adjoint of multiplication:
$(\mu_{\mathcal{A}}^*)_{(x',x'')x}(M) = \delta_{x x'} \delta_{x x''}
\sum_{i,j,k} M_{ij} E_{ik}^{(m_x)} \otimes E_{kj}^{(m_x)}$. -/
theorem hsAdjoint_mulMap_multiMatrix_component {X : Type*} {I : X → Type*}
    [Fintype X] [DecidableEq X] [∀ x, Fintype (I x)] [∀ x, DecidableEq (I x)]
    (x x' x'' : X) (M : Matrix (I x) (I x) ℂ) :
    TensorProduct.map (projectComponent x').toLinearMap (projectComponent x'').toLinearMap
        (hsAdjoint (mulMap (MultiMatrix I)) (includeComponent x M)) =
      if h : x = x' ∧ x = x'' then
        TensorProduct.congr
          (Matrix.reindexLinearEquiv ℂ ℂ (Equiv.cast (congrArg I h.1))
            (Equiv.cast (congrArg I h.1)))
          (Matrix.reindexLinearEquiv ℂ ℂ (Equiv.cast (congrArg I h.2))
            (Equiv.cast (congrArg I h.2)))
          (∑ i : I x, ∑ j : I x, ∑ k : I x,
            M i j • (Matrix.single i k (1 : ℂ) ⊗ₜ[ℂ] Matrix.single k j (1 : ℂ)))
      else 0 := by
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    rw [hsAdjoint_mulMap_multiMatrix_component_same]
    simp [Matrix.reindexLinearEquiv]
  · exact hsAdjoint_mulMap_multiMatrix_component_of_ne h M

/-- The density $\rho = \mathscr{D}[\omega] := \omega^*(1)^\dagger \in \mathcal{A}$ associated
with a linear functional $\omega : \mathcal{A} \to \mathbb{C}$, uniquely determined by
$\omega(a) = \mathrm{tr}(\rho a)$ for all $a \in \mathcal{A}$. -/
def functionalDensity (ω : A →ₗ[ℂ] ℂ) : A := star (hsAdjoint ω 1)

/-- Unfolding lemma for `functionalDensity`. -/
theorem functionalDensity_def (ω : A →ₗ[ℂ] ℂ) :
    functionalDensity ω = star (hsAdjoint ω 1) := by rfl

/-- Basis expansion of the functional density:
$\mathscr{D}[\omega] = \sum_\alpha \omega(e_\alpha) e_\alpha^\dagger$. -/
theorem functionalDensity_eq_sum_basis (ω : A →ₗ[ℂ] ℂ) :
    functionalDensity ω = ∑ α : Idx A, ω (basis α) • star (basis α) := by
  rw [functionalDensity_def, star_hsAdjoint_apply]
  exact Finset.sum_congr rfl fun α _ ↦ by simp

/-- Fundamental trace duality property of the functional density:
$\mathrm{tr}(\mathscr{D}[\omega]\, a) = \omega(a)$. -/
@[simp, grind =]
theorem algTrace_functionalDensity_mul (ω : A →ₗ[ℂ] ℂ) (a : A) :
    algTrace (functionalDensity ω * a) = ω a := by
  rw [functionalDensity_def, algTrace_star_hsAdjoint_mul, star_one, one_mul,
    algTrace_complex_apply]

/-- Uniqueness characterization of the functional density: $\rho = \mathscr{D}[\omega]$ if and
only if $\mathrm{tr}(\rho a) = \omega(a)$ for all $a \in \mathcal{A}$. -/
theorem eq_functionalDensity_iff (ω : A →ₗ[ℂ] ℂ) (ρ : A) :
    ρ = functionalDensity ω ↔ ∀ a : A, algTrace (ρ * a) = ω a := by
  refine ⟨by rintro rfl a; exact algTrace_functionalDensity_mul ω a, fun h ↦ ?_⟩
  apply eq_of_forall_algTrace_mul_right_eq
  intro a
  rw [h a, algTrace_functionalDensity_mul]

/-- Additivity of `functionalDensity`. -/
@[simp]
theorem functionalDensity_add (ω₁ ω₂ : A →ₗ[ℂ] ℂ) :
    functionalDensity (ω₁ + ω₂) = functionalDensity ω₁ + functionalDensity ω₂ := by
  simp [functionalDensity_def]

/-- Subtraction law for `functionalDensity`. -/
@[simp]
theorem functionalDensity_sub (ω₁ ω₂ : A →ₗ[ℂ] ℂ) :
    functionalDensity (ω₁ - ω₂) = functionalDensity ω₁ - functionalDensity ω₂ := by
  simp [functionalDensity_def]

/-- Complex-linearity of `functionalDensity`: $\mathscr{D}[c \omega] = c \mathscr{D}[\omega]$. -/
@[simp]
theorem functionalDensity_smul (c : ℂ) (ω : A →ₗ[ℂ] ℂ) :
    functionalDensity (c • ω) = c • functionalDensity ω := by
  simp [functionalDensity_def, star_smul]

/-- The density of the zero functional is zero. -/
@[simp]
theorem functionalDensity_zero : functionalDensity (0 : A →ₗ[ℂ] ℂ) = 0 := by
  simp [functionalDensity_def]

/-- The density of the canonical trace $\mathrm{tr}$ is $1_{\mathcal{A}}$. -/
@[simp]
theorem functionalDensity_algTrace : functionalDensity (algTrace : A →ₗ[ℂ] ℂ) = 1 := by
  symm; rw [eq_functionalDensity_iff]; intro a; simp

/-- Density of a pulled-back functional $\omega \circ F$ equals $F^*(\mathscr{D}[\omega])$ whenever
$F$ is $\dagger$-preserving. -/
theorem functionalDensity_comp_of_isSelfAdjointMap {F : B →ₗ[ℂ] A} (hF : IsSelfAdjointMap F)
    (ω : A →ₗ[ℂ] ℂ) :
    functionalDensity (ω ∘ₗ F) = hsAdjoint F (functionalDensity ω) := by
  rw [functionalDensity_def, functionalDensity_def, hsAdjoint_comp, LinearMap.comp_apply,
    hF.hsAdjoint]

/-- A functional $\omega : \mathcal{A} \to \mathbb{C}$ is $\dagger$-preserving if and only if its
associated density $\mathscr{D}[\omega]$ is self-adjoint. -/
theorem isSelfAdjointMap_iff_isSelfAdjoint_functionalDensity (ω : A →ₗ[ℂ] ℂ) :
    IsSelfAdjointMap ω ↔ IsSelfAdjoint (functionalDensity ω) := by
  rw [isSelfAdjointMap_iff, IsSelfAdjoint]
  have htr : ∀ a : A, algTrace (star (functionalDensity ω) * a) = star (ω (star a)) := fun a ↦ by
    calc algTrace (star (functionalDensity ω) * a)
      _ = algTrace (star (star a * functionalDensity ω)) := by rw [star_mul, star_star]
      _ = star (algTrace (star a * functionalDensity ω)) := algTrace_star _
      _ = star (algTrace (functionalDensity ω * star a)) := by rw [algTrace_mul_comm]
      _ = star (ω (star a)) := by rw [algTrace_functionalDensity_mul]
  refine ⟨fun hω ↦ eq_of_forall_algTrace_mul_right_eq fun a ↦ ?_, fun hρ b ↦ ?_⟩
  · rw [htr a, hω a, star_star, algTrace_functionalDensity_mul]
  · have h1 := htr (star b)
    rw [hρ, algTrace_functionalDensity_mul, star_star] at h1
    exact h1

/-- A functional $\omega : \mathcal{A} \to \mathbb{C}$ is unital if and only if its associated
density has unit trace: $\mathrm{tr}(\mathscr{D}[\omega]) = 1$. -/
theorem isUnitalMap_iff_algTrace_functionalDensity_eq_one (ω : A →ₗ[ℂ] ℂ) :
    IsUnitalMap ω ↔ algTrace (functionalDensity ω) = 1 := by
  rw [isUnitalMap_iff, ← mul_one (functionalDensity ω), algTrace_functionalDensity_mul]

/-- A functional $\omega : \mathcal{A} \to \mathbb{C}$ is positive if and only if its associated
density $\mathscr{D}[\omega]$ is positive. -/
theorem isPositiveMap_iff_isPositive_functionalDensity (ω : A →ₗ[ℂ] ℂ) :
    IsPositiveMap ω ↔ IsPositive (functionalDensity ω) := by
  rw [isPositiveMap_iff, isPositive_iff_forall_algTrace_nonneg]
  constructor
  · intro h x hx
    rw [algTrace_mul_comm, algTrace_functionalDensity_mul]
    exact (isPositive_complex_iff (ω x)).mp (h x hx)
  · intro h x hx
    rw [isPositive_complex_iff, ← algTrace_functionalDensity_mul, algTrace_mul_comm]
    exact h x hx

/-- A functional $\omega : \mathcal{A} \to \mathbb{C}$ is a state if and only if its density
$\mathscr{D}[\omega]$ is positive with unit trace. -/
theorem isState_iff_functionalDensity (ω : A →ₗ[ℂ] ℂ) :
    IsState ω ↔ IsPositive (functionalDensity ω) ∧ algTrace (functionalDensity ω) = 1 := by
  rw [isState_iff, isPositiveMap_iff_isPositive_functionalDensity,
    isUnitalMap_iff_algTrace_functionalDensity_eq_one]

end HSAdjoint

section FunctionalDensityEquiv

/-- Linear equivalence $\mathscr{D} : \mathrm{Hom}(\mathcal{A}, \mathbb{C}) \simeq_{\mathbb{C}}
\mathcal{A}$ sending a linear functional $\omega$ to its density $\mathscr{D}[\omega]$. -/
@[expose]
def functionalDensityEquiv (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    [FiniteDimCStarAlg A] : (A →ₗ[ℂ] ℂ) ≃ₗ[ℂ] A where
  toFun := functionalDensity
  map_add' := functionalDensity_add
  map_smul' := functionalDensity_smul
  invFun ρ := algTrace ∘ₗ LinearMap.mulLeft ℂ ρ
  left_inv ω := by ext a; exact algTrace_functionalDensity_mul ω a
  right_inv ρ := by symm; rw [eq_functionalDensity_iff]; intro a; rfl

/-- Applying `functionalDensityEquiv A` gives `functionalDensity`. -/
@[simp, grind =]
theorem functionalDensityEquiv_apply {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] [FiniteDimCStarAlg A] (ω : A →ₗ[ℂ] ℂ) :
    functionalDensityEquiv A ω = functionalDensity ω := rfl

/-- Applying `(functionalDensityEquiv A).symm ρ` to $a$ evaluates $\mathrm{tr}(\rho a)$. -/
@[simp, grind =]
theorem functionalDensityEquiv_symm_apply {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] [FiniteDimCStarAlg A] (ρ a : A) :
    (functionalDensityEquiv A).symm ρ a = algTrace (ρ * a) := rfl

end FunctionalDensityEquiv

end Papers.arxiv_2202_03607
