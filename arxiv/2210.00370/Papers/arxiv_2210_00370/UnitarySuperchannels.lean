module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pádraig Daly, "Axiomatic Approach to
   Quantum Superchannels", arXiv:2210.00370 (v1), https://arxiv.org/abs/2210.00370. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2210_00370.SuperchannelCDP

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Characterization of Unitary Quantum Superchannels

Formalization of the unitary quantum superchannel results in Section 4 of Pádraig C. Daly,
*Axiomatic Approach to Quantum Superchannels* (`arXiv:2210.00370v1`), under standard Lean axioms.

## Main declarations

- `unitaryConjMap`, `unitaryTranspose`, `unitaryKronecker`,
  `isTracePreserving_unitaryConjMap`, `choiLift_symm_unitaryConj_kronecker_eq`, and
  `unitaryConj_kronecker_isQuantumSuperchannel`: unitary conjugation channels $C \mapsto U C U^*$,
  unitary transposes $U^T$, Kronecker products $U_1 \otimes U_2 \in \mathcal{U}(d \times r)$, the
  channel-level formula $(S(\phi))(X) = U_2 \phi(U_1^T X (U_1^T)^*) U_2^*$, and proof that
  conjugation by $U_1 \otimes U_2$ defines a quantum superchannel.
- `unitary_eq_kronecker_of_trace_orthog` and `unitary_superchannel_exists_kronecker`:
  factorization of trace-orthogonal (no-signaling) bipartite unitaries and the characterization
  theorem that every unitary quantum superchannel on $M_d(M_r)$ is induced by
  $U = U_1 \otimes U_2$.
- `unitaryConj_mem_extremePoints_cp_unital`, `diagBlockUnitaries`,
  `superchannelPreChoi_unitaryConj_kronecker`,
  `superchannelPreChoi_unitaryConj_kronecker_blockDiagonal`, and
  `rank_superchannelPreChoi_unitaryConj_kronecker`: extremality of unitary conjugation maps in the
  convex set of unital completely positive maps, outer-product and block-diagonal factorizations of
  $\mathrm{Tr}_{r_1}\mathrm{Tr}_{r_2} C_{\widetilde{S}}$, and the rank-$1$ identity
  $\mathrm{rank}(\mathrm{Tr}_{r_1}\mathrm{Tr}_{r_2} C_{\widetilde{S}}) = 1$.

## Source correspondence

Formalizes `main.tex` (`arXiv:2210.00370v1`), Section 4,
lines 439–476 (including the bipartite unitary factorization of Deschamps–Nechita–Pellegrini
2016, Theorem 2.3, cited at line 463).

-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder ComplexStarModule Kronecker Matrix MatrixOrder TensorProduct

namespace Papers.arxiv_2210_00370

/-! ### Unitary Conjugation Channels and Unitary Superchannel Example

Formalizes `main.tex` lines 439–449. -/

section UnitaryExample

private lemma cstarMatrix_star_mul_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) :
    star (CStarMatrix.ofMatrix U.1) * CStarMatrix.ofMatrix U.1 = 1 :=
  CStarMatrix.ofMatrix.symm.injective (Matrix.mem_unitaryGroup_iff'.mp U.2)

private lemma cstarMatrix_mul_star_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) :
    CStarMatrix.ofMatrix U.1 * star (CStarMatrix.ofMatrix U.1) = 1 :=
  CStarMatrix.ofMatrix.symm.injective (Matrix.mem_unitaryGroup_iff.mp U.2)

/-- Unitary conjugation map $C \mapsto U C U^*$ on `CStarMatrix n n ℂ`. -/
def unitaryConjMap {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix.unitaryGroup n ℂ) :
    CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ where
  toFun C := CStarMatrix.ofMatrix U.1 * C * star (CStarMatrix.ofMatrix U.1)
  map_add' C₁ C₂ := by rw [mul_add, add_mul]
  map_smul' c C := by rw [RingHom.id_apply, mul_smul_comm, smul_mul_assoc]

theorem unitaryConjMap_def {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) :
    unitaryConjMap U =
      { toFun := fun C ↦ CStarMatrix.ofMatrix U.1 * C * star (CStarMatrix.ofMatrix U.1)
        map_add' := fun C₁ C₂ ↦ by rw [mul_add, add_mul]
        map_smul' := fun c C ↦ by rw [RingHom.id_apply, mul_smul_comm, smul_mul_assoc] } := by
  rfl

@[simp, grind =]
theorem unitaryConjMap_apply {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (C : CStarMatrix n n ℂ) :
    unitaryConjMap U C = CStarMatrix.ofMatrix U.1 * C * star (CStarMatrix.ofMatrix U.1) := by rfl

theorem unitaryConjMap_mul {n : Type*} [Fintype n] [DecidableEq n]
    (U₁ U₂ : Matrix.unitaryGroup n ℂ) (C : CStarMatrix n n ℂ) :
    unitaryConjMap (U₁ * U₂) C = unitaryConjMap U₁ (unitaryConjMap U₂ C) := by
  have hmul : CStarMatrix.ofMatrix (U₁ * U₂).1 =
      CStarMatrix.ofMatrix U₁.1 * CStarMatrix.ofMatrix U₂.1 := by
    ext i j; rfl
  rw [unitaryConjMap_apply, unitaryConjMap_apply, unitaryConjMap_apply, hmul, star_mul]
  simp only [mul_assoc]

theorem unitaryConjMap_one {n : Type*} [Fintype n] [DecidableEq n] (C : CStarMatrix n n ℂ) :
    unitaryConjMap (1 : Matrix.unitaryGroup n ℂ) C = C := by
  have hone : CStarMatrix.ofMatrix (1 : Matrix.unitaryGroup n ℂ).1 = 1 := by ext i j; rfl
  rw [unitaryConjMap_apply, hone, star_one, one_mul, mul_one]

/-- Every unitary conjugation map $C \mapsto U C U^*$ is completely positive. -/
theorem isLinearMapCP_unitaryConjMap {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) :
    IsLinearMapCP (unitaryConjMap U) := by
  by_cases hn : Nonempty n
  · rcases hn with ⟨i₀⟩
    rw [isLinearMapCP_iff_exists_kraus]
    have hct : (star (CStarMatrix.ofMatrix U.1)).conjTranspose = CStarMatrix.ofMatrix U.1 := by
      ext i j
      change star (star (U.1 i j)) = U.1 i j
      exact star_star _
    refine ⟨fun s : n × n ↦ if s = (i₀, i₀) then star (CStarMatrix.ofMatrix U.1) else 0,
      fun X ↦ ?_⟩
    rw [Finset.sum_eq_single (i₀, i₀)]
    · simp only [ite_true, hct, unitaryConjMap_apply]
    · intro s _ hs; simp [hs]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · rw [isLinearMapCP_iff]
    intro k M _
    have hzero : M.map (unitaryConjMap U) = 0 := by
      ext p q i
      exact False.elim (hn ⟨i⟩)
    rw [hzero]

/-- Every unitary conjugation map $C \mapsto U C U^*$ is trace-preserving. -/
theorem isTracePreserving_unitaryConjMap {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) :
    QuantumInformation.IsTracePreserving (unitaryConjMap U) := by
  rw [QuantumInformation.isTracePreserving_iff]
  intro X
  calc CStarMatrix.trace (unitaryConjMap U X)
      = CStarMatrix.trace
          ((CStarMatrix.ofMatrix U.1 * X) * star (CStarMatrix.ofMatrix U.1)) := rfl
    _ = CStarMatrix.trace
          (star (CStarMatrix.ofMatrix U.1) * (CStarMatrix.ofMatrix U.1 * X)) :=
        CStarMatrix.trace_mul_comm _ _
    _ = CStarMatrix.trace
          ((star (CStarMatrix.ofMatrix U.1) * CStarMatrix.ofMatrix U.1) * X) := by
        rw [mul_assoc]
    _ = CStarMatrix.trace X := by rw [cstarMatrix_star_mul_unitary U, one_mul]

/-- Every unitary conjugation map $C \mapsto U C U^*$ is a CPTP quantum channel. -/
theorem isCPTP_unitaryConjMap {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) :
    IsCPTP (unitaryConjMap U) :=
  (isCPTP_iff _).mpr ⟨isLinearMapCP_unitaryConjMap U, isTracePreserving_unitaryConjMap U⟩

/-- The Hilbert–Schmidt dual of unitary conjugation by $U$ is unitary conjugation by $U^*$. -/
theorem hsAdjoint_unitaryConjMap {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) :
    hsAdjoint (unitaryConjMap U) = unitaryConjMap (star U) := by
  rw [hsAdjoint_eq_iff]
  intro A B
  have hstarU : CStarMatrix.ofMatrix (star U).1 = star (CStarMatrix.ofMatrix U.1) := by
    ext i j; rfl
  calc CStarMatrix.trace (star A * unitaryConjMap (star U) B)
      = CStarMatrix.trace ((star A * star (CStarMatrix.ofMatrix U.1) * B) *
          CStarMatrix.ofMatrix U.1) := by
        rw [unitaryConjMap_apply, hstarU, star_star]
        simp only [mul_assoc]
    _ = CStarMatrix.trace (CStarMatrix.ofMatrix U.1 *
          (star A * star (CStarMatrix.ofMatrix U.1) * B)) :=
        CStarMatrix.trace_mul_comm _ _
    _ = CStarMatrix.trace (star (unitaryConjMap U A) * B) := by
        rw [unitaryConjMap_apply, star_mul, star_mul, star_star]
        simp only [mul_assoc]

/-- Kronecker product $U_1 \otimes U_2 \in \mathcal{U}(d \times r)$ of two unitary matrices. -/
def unitaryKronecker {d r : Type*} [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
    (U₁ : Matrix.unitaryGroup d ℂ) (U₂ : Matrix.unitaryGroup r ℂ) :
    Matrix.unitaryGroup (d × r) ℂ :=
  ⟨U₁.1 ⊗ₖ U₂.1, by
    rw [Matrix.mem_unitaryGroup_iff']
    have h1 : U₁.1ᴴ * U₁.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U₁.2
    have h2 : U₂.1ᴴ * U₂.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U₂.2
    change (U₁.1 ⊗ₖ U₂.1)ᴴ * (U₁.1 ⊗ₖ U₂.1) = 1
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, h1, h2,
      Matrix.one_kronecker_one]⟩

theorem unitaryKronecker_def {d r : Type*} [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
    (U₁ : Matrix.unitaryGroup d ℂ) (U₂ : Matrix.unitaryGroup r ℂ) :
    (unitaryKronecker U₁ U₂).1 = U₁.1 ⊗ₖ U₂.1 := by rfl

@[simp, grind =]
theorem unitaryKronecker_apply {d r : Type*} [Fintype d] [DecidableEq d] [Fintype r]
    [DecidableEq r] (U₁ : Matrix.unitaryGroup d ℂ) (U₂ : Matrix.unitaryGroup r ℂ) (p q : d × r) :
    (unitaryKronecker U₁ U₂).1 p q = U₁.1 p.1 q.1 * U₂.1 p.2 q.2 := by rfl

/-- Transpose $U^T \in \mathcal{U}(n)$ of a unitary matrix $U \in \mathcal{U}(n)$. -/
def unitaryTranspose {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) : Matrix.unitaryGroup n ℂ :=
  ⟨U.1ᵀ, by
    rw [Matrix.mem_unitaryGroup_iff']
    have h : U.1 * U.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
    have hct : (U.1ᵀ)ᴴ = (U.1ᴴ)ᵀ := by ext i j; rfl
    change (U.1ᵀ)ᴴ * U.1ᵀ = 1
    rw [hct, ← Matrix.transpose_mul, h, Matrix.transpose_one]⟩

theorem unitaryTranspose_def {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) :
    (unitaryTranspose U).1 = U.1ᵀ := by rfl

@[simp, grind =]
theorem unitaryTranspose_apply {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (i j : n) :
    (unitaryTranspose U).1 i j = U.1 j i := by rfl

/-- Explicit channel-transformation formula for conjugation by $U_1 \otimes U_2$ in the Choi
picture: $(S(\phi))(X) = U_2 \phi(U_1^T X (U_1^T)^*) U_2^*$. -/
theorem choiLift_symm_unitaryConj_kronecker_eq
    {d r : Type*} [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
    (U₁ : Matrix.unitaryGroup d ℂ) (U₂ : Matrix.unitaryGroup r ℂ)
    (φ : CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix r r ℂ) :
    (flatChoiLift d r d r).symm (unitaryConjMap (unitaryKronecker U₁ U₂)) φ =
      (unitaryConjMap U₂).comp (φ.comp (unitaryConjMap (unitaryTranspose U₁))) := by
  have hchoi : CStarMatrix.choiMatrix
      ((flatChoiLift d r d r).symm (unitaryConjMap (unitaryKronecker U₁ U₂)) φ) =
      CStarMatrix.choiMatrix
        ((unitaryConjMap U₂).comp (φ.comp (unitaryConjMap (unitaryTranspose U₁)))) := by
    ext i j a b
    have hL : CStarMatrix.choiMatrix
        ((flatChoiLift d r d r).symm (unitaryConjMap (unitaryKronecker U₁ U₂)) φ) i j a b =
        unitaryConjMap (unitaryKronecker U₁ U₂)
          (CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix φ)) (i, a) (j, b) := by
      rw [choiMatrix_flatChoiLift_symm, CStarMatrix.blockNonUnitalStarAlgEquiv_symm_apply]
    have hR : CStarMatrix.choiMatrix
        ((unitaryConjMap U₂).comp (φ.comp (unitaryConjMap (unitaryTranspose U₁)))) i j a b =
        unitaryConjMap U₂
          (φ (unitaryConjMap (unitaryTranspose U₁) (CStarMatrix.stdBasis i j))) a b := rfl
    have hconj_std : unitaryConjMap (unitaryTranspose U₁) (CStarMatrix.stdBasis i j) =
        ∑ p : d, ∑ q : d, (U₁.1 i p * star (U₁.1 j q)) • CStarMatrix.stdBasis p q := by
      rw [unitaryConjMap_apply]
      ext p q
      have hL_std :
          (CStarMatrix.ofMatrix (unitaryTranspose U₁).1 * CStarMatrix.stdBasis i j *
              star (CStarMatrix.ofMatrix (unitaryTranspose U₁).1)) p q =
            U₁.1 i p * star (U₁.1 j q) := by
        rw [CStarMatrix.mul_apply, Finset.sum_eq_single j]
        · rw [CStarMatrix.mul_apply, Finset.sum_eq_single i]
          · change (unitaryTranspose U₁).1 p i * CStarMatrix.stdBasis i j i j *
                star ((unitaryTranspose U₁).1 q j) = U₁.1 i p * star (U₁.1 j q)
            simp [CStarMatrix.stdBasis_apply]
          · intro x _ hxi
            simp [CStarMatrix.stdBasis_apply, Ne.symm hxi]
          · intro hi; exact False.elim (hi (Finset.mem_univ i))
        · intro y _ hyj
          rw [CStarMatrix.mul_apply]
          refine mul_eq_zero_of_left (Finset.sum_eq_zero fun x _ ↦ ?_) _
          simp [CStarMatrix.stdBasis_apply, Ne.symm hyj]
        · intro hj; exact False.elim (hj (Finset.mem_univ j))
      have hR_std :
          (∑ x : d, ∑ y : d, (U₁.1 i x * star (U₁.1 j y)) • CStarMatrix.stdBasis x y) p q =
            U₁.1 i p * star (U₁.1 j q) := by
        simp only [CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
          CStarMatrix.stdBasis_apply]
        rw [Finset.sum_eq_single p]
        · rw [Finset.sum_eq_single q]
          · simp
          · intro y _ hyq; simp [hyq]
          · intro hq; exact False.elim (hq (Finset.mem_univ q))
        · intro x _ hxp
          exact Finset.sum_eq_zero fun y _ ↦ by simp [hxp]
        · intro hp; exact False.elim (hp (Finset.mem_univ p))
      exact hL_std.trans hR_std.symm
    rw [hL, hR, hconj_std]
    have hL_exp :
        unitaryConjMap (unitaryKronecker U₁ U₂)
          (CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix φ)) (i, a) (j, b) =
        ∑ q : d, ∑ e : r, ∑ p : d, ∑ c : r,
          U₁.1 i p * U₂.1 a c * φ (CStarMatrix.stdBasis p q) c e *
            (star (U₁.1 j q) * star (U₂.1 b e)) := by
      rw [unitaryConjMap_apply, CStarMatrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
      simp only [CStarMatrix.mul_apply, Fintype.sum_prod_type,
        CStarMatrix.blockNonUnitalStarAlgEquiv_apply, CStarMatrix.choiMatrix_apply,
        CStarMatrix.ofMatrix_apply, CStarMatrix.star_apply, unitaryKronecker_apply, star_mul,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
    have hR_exp :
        unitaryConjMap U₂
          (φ (∑ p : d, ∑ q : d, (U₁.1 i p * star (U₁.1 j q)) • CStarMatrix.stdBasis p q)) a b =
        ∑ p : d, ∑ q : d, ∑ e : r, ∑ c : r,
          (U₁.1 i p * star (U₁.1 j q)) *
            (U₂.1 a c * φ (CStarMatrix.stdBasis p q) c e * star (U₂.1 b e)) := by
      simp only [map_sum, map_smul, CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
        unitaryConjMap_apply, CStarMatrix.mul_apply, CStarMatrix.ofMatrix_apply,
        CStarMatrix.star_apply]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
    rw [hL_exp, hR_exp]
    trans ∑ q : d, ∑ p : d, ∑ e : r, ∑ c : r,
        U₁.1 i p * U₂.1 a c * φ (CStarMatrix.stdBasis p q) c e *
          (star (U₁.1 j q) * star (U₂.1 b e))
    · refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
        Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      ring
  exact (CStarMatrix.choiEquiv (n := d) (A := CStarMatrix r r ℂ)).injective hchoi

private lemma tensorMap_unitaryConj_kronecker_eq
    {d r : Type*} [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
    (U₁ : Matrix.unitaryGroup d ℂ) (U₂ : Matrix.unitaryGroup r ℂ)
    {d₃ r₃ : Type*} [Fintype d₃] [DecidableEq d₃] [Fintype r₃] [DecidableEq r₃]
    (Φ : (CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix r r ℂ) ⊗[ℂ]
      (CStarMatrix d₃ d₃ ℂ →ₗ[ℂ] CStarMatrix r₃ r₃ ℂ)) :
    linearMapTensorEmbed d r d₃ r₃
        (TensorProduct.map
          ((flatChoiLift d r d r).symm (unitaryConjMap (unitaryKronecker U₁ U₂)))
          LinearMap.id Φ) =
      (linearMapTensor (unitaryConjMap U₂) LinearMap.id).comp
        ((linearMapTensorEmbed d r d₃ r₃ Φ).comp
          (linearMapTensor (unitaryConjMap (unitaryTranspose U₁)) LinearMap.id)) := by
  refine TensorProduct.inductionOn (motive := fun w ↦
      linearMapTensorEmbed d r d₃ r₃
          (TensorProduct.map
            ((flatChoiLift d r d r).symm (unitaryConjMap (unitaryKronecker U₁ U₂)))
            LinearMap.id w) =
        (linearMapTensor (unitaryConjMap U₂) LinearMap.id).comp
          ((linearMapTensorEmbed d r d₃ r₃ w).comp
            (linearMapTensor (unitaryConjMap (unitaryTranspose U₁)) LinearMap.id))) Φ
    (fun φ ψ ↦ ?_)
    (fun u v hu hv ↦ by
      rw [map_add, map_add, map_add, LinearMap.add_comp, LinearMap.comp_add, hu, hv])
  simp only [TensorProduct.map_tmul, LinearMap.id_apply, linearMapTensorEmbed_tmul,
    choiLift_symm_unitaryConj_kronecker_eq]
  ext X p q
  have h1 : ∀ Y : CStarMatrix (d × d₃) (d × d₃) ℂ,
      linearMapTensor ((unitaryConjMap U₂).comp (φ.comp (unitaryConjMap (unitaryTranspose U₁))))
        ψ Y =
      linearMapTensor (unitaryConjMap U₂) LinearMap.id
        (linearMapTensor φ ψ
          (linearMapTensor (unitaryConjMap (unitaryTranspose U₁)) LinearMap.id Y)) := by
    intro Y
    conv_lhs => rw [CStarMatrix.matrix_eq_sum_stdBasis Y]
    conv_rhs => rw [CStarMatrix.matrix_eq_sum_stdBasis Y]
    simp only [map_sum, map_smul, stdBasis_prod, linearMapTensor_kronecker, LinearMap.comp_apply,
      LinearMap.id_apply]
  exact congrArg (fun Z ↦ Z p q) (h1 X)

/-- If $U_1 \in \mathcal{U}(d)$ and $U_2 \in \mathcal{U}(r)$ are unitary matrices, then
conjugation by $U_1 \otimes U_2$ in the Choi picture defines a quantum superchannel. -/
theorem unitaryConj_kronecker_isQuantumSuperchannel
    {d r : Type*} [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
    (U₁ : Matrix.unitaryGroup d ℂ) (U₂ : Matrix.unitaryGroup r ℂ) :
    IsQuantumSuperchannel
      ((flatChoiLift d r d r).symm (unitaryConjMap (unitaryKronecker U₁ U₂))) := by
  rw [isQuantumSuperchannel_iff]
  refine ⟨fun φ hφ ↦ ?_, fun d₃ r₃ _ _ Φ hΦ ↦ ?_, fun φ hφ ↦ ?_⟩
  · rw [choiLift_symm_unitaryConj_kronecker_eq]
    exact (isLinearMapCP_unitaryConjMap U₂).comp
      (hφ.comp (isLinearMapCP_unitaryConjMap (unitaryTranspose U₁)))
  · rw [tensorMap_unitaryConj_kronecker_eq]
    exact (isLinearMapCP_linearMapTensor (isLinearMapCP_unitaryConjMap U₂) isLinearMapCP_id).comp
      (hΦ.comp (isLinearMapCP_linearMapTensor
        (isLinearMapCP_unitaryConjMap (unitaryTranspose U₁)) isLinearMapCP_id))
  · rw [choiLift_symm_unitaryConj_kronecker_eq]
    exact (isTracePreserving_unitaryConjMap U₂).comp
      (hφ.comp (isTracePreserving_unitaryConjMap (unitaryTranspose U₁)))

end UnitaryExample

/-! ### Bipartite No-Signaling Unitary Factorization and Unitary Superchannels

Formalizes `main.tex` lines 450–464, including Deschamps–Nechita–Pellegrini (2016) Theorem 2.3. -/

section UnitarySuperchannelFactorization

private lemma exists_eq_smul_one_of_trace_mul_eq_zero
    {r : Type*} [Fintype r] [DecidableEq r] [Nonempty r]
    (M : CStarMatrix r r ℂ)
    (hM : ∀ Z : CStarMatrix r r ℂ, CStarMatrix.trace Z = 0 → CStarMatrix.trace (Z * M) = 0) :
    ∃ c : ℂ, M = c • (1 : CStarMatrix r r ℂ) := by
  obtain ⟨k₀⟩ := ‹Nonempty r›
  refine ⟨M k₀ k₀, ?_⟩
  ext a b
  rw [CStarMatrix.smul_apply, CStarMatrix.one_apply, smul_eq_mul]
  by_cases hab : a = b
  · subst hab
    simp only [ite_true, mul_one]
    by_cases hak : a = k₀
    · rw [hak]
    · have htr :
          CStarMatrix.trace (CStarMatrix.stdBasis a a - CStarMatrix.stdBasis k₀ k₀) = 0 := by
        simp [CStarMatrix.trace_stdBasis]
      have h0 := hM _ htr
      rw [sub_mul, CStarMatrix.trace_sub, ← star_star (CStarMatrix.stdBasis a a),
        CStarMatrix.star_stdBasis, trace_star_stdBasis_mul,
        ← star_star (CStarMatrix.stdBasis k₀ k₀), CStarMatrix.star_stdBasis,
        trace_star_stdBasis_mul, sub_eq_zero] at h0
      exact h0
  · simp only [hab, ite_false, mul_zero]
    have htr : CStarMatrix.trace (CStarMatrix.stdBasis b a) = 0 := by
      simp [CStarMatrix.trace_stdBasis, Ne.symm hab]
    have h0 := hM _ htr
    rw [← star_star (CStarMatrix.stdBasis b a), CStarMatrix.star_stdBasis,
      trace_star_stdBasis_mul] at h0
    exact h0

private lemma exists_hom_kronecker_one_of_trace_orthog
    {d r : Type*} [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r] [Nonempty r]
    (U : Matrix.unitaryGroup (d × r) ℂ)
    (hOrth : ∀ (X Y : CStarMatrix d d ℂ) (Z : CStarMatrix r r ℂ),
      CStarMatrix.trace Z = 0 →
      CStarMatrix.trace (unitaryConjMap U (cstarKronecker X Z) * cstarKronecker Y 1) = 0) :
    ∃ α : CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix d d ℂ,
      α 1 = 1 ∧
      (∀ X Y, α (X * Y) = α X * α Y) ∧
      (∀ X, α (star X) = star (α X)) ∧
      (∀ X, α X = 0 → X = 0) ∧
      (∀ Y, unitaryConjMap (star U) (cstarKronecker Y 1) = cstarKronecker (α Y) 1) := by
  obtain ⟨k₀⟩ := ‹Nonempty r›
  let W : CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix (d × r) (d × r) ℂ :=
    (unitaryConjMap (star U)).comp ((cstarKroneckerBilinear d d r r).flip 1)
  have hstarU : CStarMatrix.ofMatrix (star U).1 = star (CStarMatrix.ofMatrix U.1) := by
    ext p q; rfl
  have hW_apply (Y : CStarMatrix d d ℂ) :
      W Y = star (CStarMatrix.ofMatrix U.1) * cstarKronecker Y 1 * CStarMatrix.ofMatrix U.1 := by
    have h1 : W Y = unitaryConjMap (star U) (cstarKronecker Y 1) := by simp [W]
    rw [h1, unitaryConjMap_apply, hstarU, star_star]
  have hW_orth (X Y : CStarMatrix d d ℂ) (Z : CStarMatrix r r ℂ) (hZ : CStarMatrix.trace Z = 0) :
      CStarMatrix.trace (cstarKronecker X Z * W Y) = 0 := by
    have h1 : CStarMatrix.trace (unitaryConjMap U (cstarKronecker X Z) * cstarKronecker Y 1) =
        CStarMatrix.trace (cstarKronecker X Z * W Y) := by
      rw [unitaryConjMap_apply, hW_apply]
      calc CStarMatrix.trace ((CStarMatrix.ofMatrix U.1 * cstarKronecker X Z *
              star (CStarMatrix.ofMatrix U.1)) * cstarKronecker Y 1)
          = CStarMatrix.trace (CStarMatrix.ofMatrix U.1 * (cstarKronecker X Z *
              (star (CStarMatrix.ofMatrix U.1) * cstarKronecker Y 1))) := by simp only [mul_assoc]
        _ = CStarMatrix.trace ((cstarKronecker X Z *
              (star (CStarMatrix.ofMatrix U.1) * cstarKronecker Y 1)) *
              CStarMatrix.ofMatrix U.1) := CStarMatrix.trace_mul_comm _ _
        _ = CStarMatrix.trace (cstarKronecker X Z *
              (star (CStarMatrix.ofMatrix U.1) * cstarKronecker Y 1 *
                CStarMatrix.ofMatrix U.1)) := by simp only [mul_assoc]
    rw [← h1]
    exact hOrth X Y Z hZ
  let α : CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix d d ℂ :=
    { toFun := fun Y ↦ CStarMatrix.ofMatrix fun i j ↦ W Y (i, k₀) (j, k₀)
      map_add' := fun Y₁ Y₂ ↦ by
        ext i j
        rw [map_add]
        rfl
      map_smul' := fun c Y ↦ by
        ext i j
        rw [map_smul]
        rfl }
  have hW_eq (Y : CStarMatrix d d ℂ) : W Y = cstarKronecker (α Y) 1 := by
    ext ⟨i, a⟩ ⟨j, b⟩
    let B : CStarMatrix r r ℂ := CStarMatrix.ofMatrix fun u v ↦ W Y (i, u) (j, v)
    have hB : ∀ Z : CStarMatrix r r ℂ, CStarMatrix.trace Z = 0 → CStarMatrix.trace (Z * B) = 0 := by
      intro Z hZ
      have h0 := hW_orth (CStarMatrix.stdBasis j i) Y Z hZ
      have htr : CStarMatrix.trace (cstarKronecker (CStarMatrix.stdBasis j i) Z * W Y) =
          CStarMatrix.trace (Z * B) := by
        rw [cstarTrace_eq_sum, cstarTrace_eq_sum, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single j]
        · refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [CStarMatrix.mul_apply, CStarMatrix.mul_apply, Fintype.sum_prod_type,
            Finset.sum_eq_single i]
          · refine Finset.sum_congr rfl fun v _ ↦ ?_
            have hB_vu : B v u = W Y (i, v) (j, u) := rfl
            simp [hB_vu, CStarMatrix.stdBasis_apply]
          · intro i' _ hi'
            refine Finset.sum_eq_zero fun v _ ↦ ?_
            simp [CStarMatrix.stdBasis_apply, Ne.symm hi']
          · intro hi; exact False.elim (hi (Finset.mem_univ i))
        · intro j' _ hj'
          refine Finset.sum_eq_zero fun u _ ↦ ?_
          rw [CStarMatrix.mul_apply, Fintype.sum_prod_type]
          refine Finset.sum_eq_zero fun i' _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
          simp [CStarMatrix.stdBasis_apply, Ne.symm hj']
        · intro hj; exact False.elim (hj (Finset.mem_univ j))
      rwa [htr] at h0
    obtain ⟨c, hc⟩ := exists_eq_smul_one_of_trace_mul_eq_zero B hB
    have hck : B k₀ k₀ = c := by
      simpa using congrArg (fun M : CStarMatrix r r ℂ ↦ M k₀ k₀) hc
    have hcab : B a b = c * (1 : CStarMatrix r r ℂ) a b := by
      simpa using congrArg (fun M : CStarMatrix r r ℂ ↦ M a b) hc
    rw [cstarKronecker_apply]
    change B a b = B k₀ k₀ * (1 : CStarMatrix r r ℂ) a b
    rw [hck, hcab]
  have hkron_inj {X₁ X₂ : CStarMatrix d d ℂ}
      (h : cstarKronecker X₁ (1 : CStarMatrix r r ℂ) = cstarKronecker X₂ 1) : X₁ = X₂ := by
    ext i j
    simpa using congrArg (fun M : CStarMatrix (d × r) (d × r) ℂ ↦ M (i, k₀) (j, k₀)) h
  have hU_mul : CStarMatrix.ofMatrix U.1 * star (CStarMatrix.ofMatrix U.1) = 1 :=
    cstarMatrix_mul_star_unitary U
  have hU_mul' : star (CStarMatrix.ofMatrix U.1) * CStarMatrix.ofMatrix U.1 = 1 :=
    cstarMatrix_star_mul_unitary U
  have hW_conj (Y : CStarMatrix d d ℂ) :
      unitaryConjMap (star U) (cstarKronecker Y 1) = cstarKronecker (α Y) 1 := by
    have h1 : W Y = unitaryConjMap (star U) (cstarKronecker Y 1) := by simp [W]
    exact h1.symm.trans (hW_eq Y)
  refine ⟨α, ?_, ?_, ?_, ?_, hW_conj⟩
  · apply hkron_inj
    rw [← hW_eq 1, hW_apply, cstarKronecker_one_one, mul_one, hU_mul']
  · intro X Y
    apply hkron_inj
    rw [← hW_eq (X * Y), ← mul_one (1 : CStarMatrix r r ℂ), ← cstarKronecker_mul, ← hW_eq X,
      ← hW_eq Y, hW_apply, hW_apply, hW_apply]
    calc star (CStarMatrix.ofMatrix U.1) * cstarKronecker (X * Y) 1 * CStarMatrix.ofMatrix U.1
        = star (CStarMatrix.ofMatrix U.1) * (cstarKronecker X 1 * cstarKronecker Y 1) *
            CStarMatrix.ofMatrix U.1 := by rw [cstarKronecker_mul, mul_one]
      _ = star (CStarMatrix.ofMatrix U.1) * (cstarKronecker X 1 *
            (CStarMatrix.ofMatrix U.1 * star (CStarMatrix.ofMatrix U.1)) * cstarKronecker Y 1) *
            CStarMatrix.ofMatrix U.1 := by rw [hU_mul, mul_one]
      _ = (star (CStarMatrix.ofMatrix U.1) * cstarKronecker X 1 * CStarMatrix.ofMatrix U.1) *
            (star (CStarMatrix.ofMatrix U.1) * cstarKronecker Y 1 *
              CStarMatrix.ofMatrix U.1) := by simp only [mul_assoc]
  · intro X
    apply hkron_inj
    have h1s : (1 : CStarMatrix r r ℂ) = star 1 := (star_one (R := CStarMatrix r r ℂ)).symm
    rw [← hW_eq (star X)]
    conv_rhs => rw [h1s, ← cstarKronecker_star, ← hW_eq X]
    rw [hW_apply, hW_apply, star_mul, star_mul, star_star, cstarKronecker_star, star_one]
    simp only [mul_assoc]
  · intro X hX
    have h0 : W X = 0 := by rw [hW_eq, hX, cstarKronecker_zero_left]
    have h1 : CStarMatrix.ofMatrix U.1 * W X * star (CStarMatrix.ofMatrix U.1) = 0 := by
      rw [h0, mul_zero, zero_mul]
    have h2 : cstarKronecker X (1 : CStarMatrix r r ℂ) = 0 := by
      rw [hW_apply] at h1
      calc cstarKronecker X (1 : CStarMatrix r r ℂ)
          = (CStarMatrix.ofMatrix U.1 * star (CStarMatrix.ofMatrix U.1)) * cstarKronecker X 1 *
              (CStarMatrix.ofMatrix U.1 * star (CStarMatrix.ofMatrix U.1)) := by
            rw [hU_mul, one_mul, mul_one]
        _ = CStarMatrix.ofMatrix U.1 *
              (star (CStarMatrix.ofMatrix U.1) * cstarKronecker X 1 * CStarMatrix.ofMatrix U.1) *
              star (CStarMatrix.ofMatrix U.1) := by simp only [mul_assoc]
        _ = 0 := h1
    exact hkron_inj (h2.trans (cstarKronecker_zero_left 1).symm)

private lemma dotProduct_star_mulVec {d : Type*} [Fintype d]
    (u v : d → ℂ) (M : Matrix d d ℂ) :
    star u ⬝ᵥ (M *ᵥ v) = star (Mᴴ *ᵥ u) ⬝ᵥ v := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply, star_sum,
    star_mul, star_star, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma exists_unitary_conj_of_starAlgHom
    {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (α : CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix d d ℂ)
    (hmul : ∀ X Y, α (X * Y) = α X * α Y)
    (hstar : ∀ X, α (star X) = star (α X))
    (hinj : ∀ X, α X = 0 → X = 0) :
    ∃ U₁ : Matrix.unitaryGroup d ℂ,
      ∀ Y : CStarMatrix d d ℂ, α Y = unitaryConjMap (star U₁) Y := by
  have hof_add (M N : Matrix d d ℂ) :
      CStarMatrix.ofMatrix (M + N) = CStarMatrix.ofMatrix M + CStarMatrix.ofMatrix N := rfl
  have hof_smul (c : ℂ) (M : Matrix d d ℂ) :
      CStarMatrix.ofMatrix (c • M) = c • CStarMatrix.ofMatrix M := rfl
  let A : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ :=
    { toFun := fun M ↦ CStarMatrix.ofMatrix.symm (α (CStarMatrix.ofMatrix M))
      map_add' := fun M N ↦ by rw [hof_add, map_add]; rfl
      map_smul' := fun c M ↦ by rw [hof_smul, map_smul]; rfl }
  have hA_mul (M N : Matrix d d ℂ) : A (M * N) = A M * A N :=
    congrArg CStarMatrix.ofMatrix.symm (hmul (CStarMatrix.ofMatrix M) (CStarMatrix.ofMatrix N))
  have hA_star (M : Matrix d d ℂ) : A Mᴴ = (A M)ᴴ :=
    congrArg CStarMatrix.ofMatrix.symm (hstar (CStarMatrix.ofMatrix M))
  have hA_inj {M : Matrix d d ℂ} (hM : A M = 0) : M = 0 :=
    CStarMatrix.ofMatrix.injective (hinj _ (CStarMatrix.ofMatrix.symm.injective hM))
  let E : d → d → Matrix d d ℂ := fun i j ↦ Matrix.single i j 1
  have hE_mul (i j k l : d) : E i j * E k l = if j = k then E i l else 0 := by
    ext a b
    simp only [E, Matrix.mul_apply, Matrix.single_apply]
    by_cases hjk : j = k
    · subst hjk
      simp only [ite_true]
      rw [Finset.sum_eq_single j]
      · by_cases hai : i = a <;> by_cases hbl : l = b <;> simp [hai, hbl]
      · intro x _ hxj; simp [Ne.symm hxj]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    · simp only [hjk, ite_false, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hjx : j = x
      · subst hjx; simp [Ne.symm hjk]
      · simp [hjx]
  have hE_star (i j : d) : (E i j)ᴴ = E j i := by
    ext a b
    simp only [E, Matrix.conjTranspose_apply, Matrix.single_apply]
    by_cases h1 : i = b <;> by_cases h2 : j = a <;> simp [h1, h2]
  obtain ⟨i₀⟩ := ‹Nonempty d›
  let P : Matrix d d ℂ := A (E i₀ i₀)
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    have hE0 := hA_inj h0
    have hentry := congrArg (fun M : Matrix d d ℂ ↦ M i₀ i₀) hE0
    simp [E] at hentry
  have hP_idem : P * P = P := by
    change A (E i₀ i₀) * A (E i₀ i₀) = A (E i₀ i₀)
    rw [← hA_mul, hE_mul]
    simp
  obtain ⟨a₀, b₀, hab₀⟩ : ∃ a₀ b₀ : d, P a₀ b₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hP_ne (Matrix.ext h)
  let w : d → ℂ := P *ᵥ Pi.single b₀ 1
  have hw_ne : w a₀ ≠ 0 := by
    simpa [w, Matrix.mulVec_single] using hab₀
  have hPw : P *ᵥ w = w := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec, hP_idem]
  let nrm2 : ℝ := ∑ x : d, Complex.normSq (w x)
  have hnrm2_pos : 0 < nrm2 := by
    have hle : Complex.normSq (w a₀) ≤ nrm2 :=
      Finset.single_le_sum (fun x _ ↦ Complex.normSq_nonneg (w x)) (Finset.mem_univ a₀)
    exact lt_of_lt_of_le (Complex.normSq_pos.mpr hw_ne) hle
  have hww : star w ⬝ᵥ w = (nrm2 : ℂ) := by
    simp only [dotProduct, Pi.star_apply, nrm2, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj]
  let c₀ : ℂ := ((Real.sqrt nrm2 : ℝ)⁻¹ : ℂ)
  let v₀ : d → ℂ := c₀ • w
  have hPv₀ : P *ᵥ v₀ = v₀ := by
    simp [v₀, Matrix.mulVec_smul, hPw]
  have hv₀_norm : star v₀ ⬝ᵥ v₀ = 1 := by
    simp only [v₀, dotProduct, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul]
    have hsum : ∑ x : d, star (w x) * star c₀ * (c₀ * w x) =
        (star c₀ * c₀) * (star w ⬝ᵥ w) := by
      simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsum, hww]
    have hcc : star c₀ * c₀ = (((Real.sqrt nrm2)⁻¹ * (Real.sqrt nrm2)⁻¹ : ℝ) : ℂ) := by
      simp [c₀]
    rw [hcc, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (le_of_lt hnrm2_pos),
      inv_mul_cancel₀ (ne_of_gt hnrm2_pos), Complex.ofReal_one]
  let v : d → (d → ℂ) := fun i ↦ A (E i i₀) *ᵥ v₀
  have hv_ortho (i j : d) : star (v i) ⬝ᵥ v j = if i = j then 1 else 0 := by
    have hadj : star (v i) ⬝ᵥ v j =
        star v₀ ⬝ᵥ ((A (E i i₀))ᴴ *ᵥ (A (E j i₀) *ᵥ v₀)) := by
      have hd := dotProduct_star_mulVec v₀ (v j) (A (E i i₀))ᴴ
      rw [Matrix.conjTranspose_conjTranspose] at hd
      exact hd.symm
    calc star (v i) ⬝ᵥ v j
        = star v₀ ⬝ᵥ ((A (E i i₀))ᴴ *ᵥ (A (E j i₀) *ᵥ v₀)) := hadj
      _ = star v₀ ⬝ᵥ ((A (E i₀ i * E j i₀)) *ᵥ v₀) := by
          rw [← hA_star, hE_star, Matrix.mulVec_mulVec, ← hA_mul]
      _ = if i = j then 1 else 0 := by
          rw [hE_mul]
          split_ifs with hij
          · subst hij
            change star v₀ ⬝ᵥ (P *ᵥ v₀) = 1
            rw [hPv₀, hv₀_norm]
          · simp
  let W₁ : Matrix d d ℂ := Matrix.of fun a j ↦ v j a
  have hW₁_unitary : W₁ ∈ Matrix.unitaryGroup d ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    simpa [W₁, Matrix.mul_apply, dotProduct, Matrix.one_apply] using hv_ortho i j
  have hA_E (i j : d) : A (E i j) = W₁ * E i j * W₁ᴴ := by
    have hmul_W₁ : A (E i j) * W₁ = W₁ * E i j := by
      ext a k
      have hcol : (A (E i j) * W₁) a k = (A (E i j) *ᵥ v k) a := by
        simp [W₁, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      have hL : A (E i j) *ᵥ v k = if j = k then v i else 0 := by
        change A (E i j) *ᵥ (A (E k i₀) *ᵥ v₀) = _
        rw [Matrix.mulVec_mulVec, ← hA_mul, hE_mul]
        split_ifs with hjk
        · rfl
        · simp
      have hR : (W₁ * E i j) a k = (if j = k then v i else 0) a := by
        rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · by_cases hjk : j = k <;> simp [W₁, E, hjk]
        · intro x _ hxi
          simp [E, Ne.symm hxi]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      rw [hcol, hL, hR]
    have hW₁_mul : W₁ * W₁ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hW₁_unitary
    calc A (E i j) = A (E i j) * (W₁ * W₁ᴴ) := by rw [hW₁_mul, mul_one]
      _ = (A (E i j) * W₁) * W₁ᴴ := by rw [Matrix.mul_assoc]
      _ = (W₁ * E i j) * W₁ᴴ := by rw [hmul_W₁]
  let U₁ : Matrix.unitaryGroup d ℂ := star ⟨W₁, hW₁_unitary⟩
  have hstarU₁ : (star U₁).1 = W₁ := by
    change (star (star (⟨W₁, hW₁_unitary⟩ : Matrix.unitaryGroup d ℂ))).1 = W₁
    rw [star_star]
  refine ⟨U₁, fun Y ↦ ?_⟩
  ext a b
  have hY : A (CStarMatrix.ofMatrix.symm Y) =
      W₁ * CStarMatrix.ofMatrix.symm Y * W₁ᴴ := by
    have hdecomp : CStarMatrix.ofMatrix.symm Y =
        ∑ i : d, ∑ j : d, Y i j • E i j := by
      ext p q
      rw [Matrix.sum_apply, Finset.sum_eq_single p]
      · rw [Matrix.sum_apply, Finset.sum_eq_single q]
        · simp [E]
        · intro y _ hyq; simp [E, hyq]
        · intro hq; exact False.elim (hq (Finset.mem_univ q))
      · intro x _ hxp
        rw [Matrix.sum_apply]
        exact Finset.sum_eq_zero fun y _ ↦ by simp [E, hxp]
      · intro hp; exact False.elim (hp (Finset.mem_univ p))
    conv_lhs => rw [hdecomp]
    conv_rhs => rw [hdecomp]
    simp only [map_sum, map_smul, hA_E, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
      mul_smul_comm]
  have h1_entry := congrArg (fun M : Matrix d d ℂ ↦ M a b) hY
  have hRHS : (unitaryConjMap (star U₁) Y) a b =
      (W₁ * CStarMatrix.ofMatrix.symm Y * W₁ᴴ) a b := by
    rw [unitaryConjMap_apply, hstarU₁]
    rfl
  exact h1_entry.trans hRHS.symm

private lemma matrix_eq_one_kronecker_of_comm
    {d r : Type*} [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r] [Nonempty d]
    (V : Matrix (d × r) (d × r) ℂ)
    (hcomm : ∀ Y : Matrix d d ℂ, (Y ⊗ₖ (1 : Matrix r r ℂ)) * V = V * (Y ⊗ₖ 1)) :
    ∃ U₂m : Matrix r r ℂ, V = (1 : Matrix d d ℂ) ⊗ₖ U₂m := by
  obtain ⟨i₀⟩ := ‹Nonempty d›
  let U₂m : Matrix r r ℂ := fun a b ↦ V (i₀, a) (i₀, b)
  refine ⟨U₂m, ?_⟩
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst hij
    have hdiag := congrArg (fun M : Matrix (d × r) (d × r) ℂ ↦ M (i₀, a) (i, b))
      (hcomm (Matrix.single i₀ i 1))
    have hL : (((Matrix.single i₀ i (1 : ℂ)) ⊗ₖ (1 : Matrix r r ℂ)) * V) (i₀, a) (i, b) =
        V (i, a) (i, b) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single a]
        · simp [Matrix.kroneckerMap_apply]
        · intro y _ hya
          simp [Matrix.kroneckerMap_apply, Ne.symm hya]
        · intro ha; exact False.elim (ha (Finset.mem_univ a))
      · intro x _ hxi
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        simp [Matrix.kroneckerMap_apply, Ne.symm hxi]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    have hR : (V * ((Matrix.single i₀ i (1 : ℂ)) ⊗ₖ (1 : Matrix r r ℂ))) (i₀, a) (i, b) =
        V (i₀, a) (i₀, b) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single b]
        · simp [Matrix.kroneckerMap_apply]
        · intro y _ hyb
          simp [Matrix.kroneckerMap_apply, hyb]
        · intro hb; exact False.elim (hb (Finset.mem_univ b))
      · intro x _ hxi₀
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        simp [Matrix.kroneckerMap_apply, Ne.symm hxi₀]
      · intro hi₀; exact False.elim (hi₀ (Finset.mem_univ i₀))
    rw [hL, hR] at hdiag
    change V (i, a) (i, b) = (1 : Matrix d d ℂ) i i * U₂m a b
    rw [hdiag, Matrix.one_apply_eq, one_mul]
  · have hoff := congrArg (fun M : Matrix (d × r) (d × r) ℂ ↦ M (i, a) (j, b))
      (hcomm (Matrix.single i i 1))
    have hL : (((Matrix.single i i (1 : ℂ)) ⊗ₖ (1 : Matrix r r ℂ)) * V) (i, a) (j, b) =
        V (i, a) (j, b) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single a]
        · simp [Matrix.kroneckerMap_apply]
        · intro y _ hya
          simp [Matrix.kroneckerMap_apply, Ne.symm hya]
        · intro ha; exact False.elim (ha (Finset.mem_univ a))
      · intro x _ hxi
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        simp [Matrix.kroneckerMap_apply, Ne.symm hxi]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    have hR : (V * ((Matrix.single i i (1 : ℂ)) ⊗ₖ (1 : Matrix r r ℂ))) (i, a) (j, b) = 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      simp [Matrix.kroneckerMap_apply, hij]
    rw [hL, hR] at hoff
    change V (i, a) (j, b) = (1 : Matrix d d ℂ) i j * U₂m a b
    rw [hoff, Matrix.one_apply_ne hij, zero_mul]

/-- If $U \in \mathcal{U}(d \times r)$ satisfies
$\mathrm{Tr}[U(X \otimes Z)U^*(Y \otimes I_r)] = 0$ for all $X, Y \in M_d$ and all traceless
$Z \in M_r$, then $U = U_1 \otimes U_2$ for some unitaries $U_1 \in \mathcal{U}(d)$ and
$U_2 \in \mathcal{U}(r)$. -/
theorem unitary_eq_kronecker_of_trace_orthog
    {d r : Type*} [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
    [Nonempty d] [Nonempty r]
    (U : Matrix.unitaryGroup (d × r) ℂ)
    (hOrth : ∀ (X Y : CStarMatrix d d ℂ) (Z : CStarMatrix r r ℂ),
      CStarMatrix.trace Z = 0 →
      CStarMatrix.trace (unitaryConjMap U (cstarKronecker X Z) * cstarKronecker Y 1) = 0) :
    ∃ (U₁ : Matrix.unitaryGroup d ℂ) (U₂ : Matrix.unitaryGroup r ℂ),
      U.1 = U₁.1 ⊗ₖ U₂.1 := by
  obtain ⟨α, _, hαmul, hαstar, hαinj, hW⟩ := exists_hom_kronecker_one_of_trace_orthog U hOrth
  obtain ⟨U₁, hαU₁⟩ := exists_unitary_conj_of_starAlgHom α hαmul hαstar hαinj
  have hU₁_mul : U₁.1 * U₁.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U₁.2
  have hU₁_mul' : U₁.1ᴴ * U₁.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U₁.2
  have hU_mul : U.1 * U.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  have hU_mul' : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  let V : Matrix (d × r) (d × r) ℂ := (U₁.1ᴴ ⊗ₖ (1 : Matrix r r ℂ)) * U.1
  have hV_mul : V * Vᴴ = 1 := by
    dsimp [V]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one]
    calc (U₁.1ᴴ ⊗ₖ (1 : Matrix r r ℂ)) * U.1 * (U.1ᴴ * (U₁.1 ⊗ₖ 1))
        = (U₁.1ᴴ ⊗ₖ 1) * (U.1 * U.1ᴴ) * (U₁.1 ⊗ₖ 1) := by simp only [Matrix.mul_assoc]
      _ = (U₁.1ᴴ ⊗ₖ 1) * (U₁.1 ⊗ₖ 1) := by rw [hU_mul, Matrix.mul_one]
      _ = 1 := by rw [← Matrix.mul_kronecker_mul, hU₁_mul', mul_one, Matrix.one_kronecker_one]
  have hV_mul' : Vᴴ * V = 1 := by
    dsimp [V]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one]
    calc U.1ᴴ * (U₁.1 ⊗ₖ (1 : Matrix r r ℂ)) * ((U₁.1ᴴ ⊗ₖ 1) * U.1)
        = U.1ᴴ * ((U₁.1 ⊗ₖ 1) * (U₁.1ᴴ ⊗ₖ 1)) * U.1 := by simp only [Matrix.mul_assoc]
      _ = U.1ᴴ * (1 : Matrix (d × r) (d × r) ℂ) * U.1 := by
          rw [← Matrix.mul_kronecker_mul, hU₁_mul, mul_one, Matrix.one_kronecker_one]
      _ = 1 := by rw [Matrix.mul_one, hU_mul']
  have hV_comm (Y : Matrix d d ℂ) : (Y ⊗ₖ (1 : Matrix r r ℂ)) * V = V * (Y ⊗ₖ 1) := by
    have h1 := hW (CStarMatrix.ofMatrix (U₁.1 * Y * U₁.1ᴴ))
    rw [hαU₁] at h1
    have hconj : unitaryConjMap (star U₁) (CStarMatrix.ofMatrix (U₁.1 * Y * U₁.1ᴴ)) =
        CStarMatrix.ofMatrix Y := by
      have hmat : U₁.1ᴴ * (U₁.1 * Y * U₁.1ᴴ) * U₁.1 = Y := by
        calc U₁.1ᴴ * (U₁.1 * Y * U₁.1ᴴ) * U₁.1
            = (U₁.1ᴴ * U₁.1) * Y * (U₁.1ᴴ * U₁.1) := by simp only [Matrix.mul_assoc]
          _ = Y := by rw [hU₁_mul', one_mul, mul_one]
      have hstarU₁ : CStarMatrix.ofMatrix (star U₁).1 = star (CStarMatrix.ofMatrix U₁.1) := rfl
      rw [unitaryConjMap_apply, hstarU₁, star_star]
      exact CStarMatrix.ofMatrix.symm.injective hmat
    rw [hconj] at h1
    have hstarU : CStarMatrix.ofMatrix (star U).1 = star (CStarMatrix.ofMatrix U.1) := rfl
    rw [unitaryConjMap_apply, hstarU, star_star, cstarKronecker_def, cstarKronecker_def] at h1
    have h1_mat : U.1ᴴ * ((U₁.1 * Y * U₁.1ᴴ) ⊗ₖ (1 : Matrix r r ℂ)) * U.1 = Y ⊗ₖ 1 :=
      congrArg CStarMatrix.ofMatrix.symm h1
    have h2 : Vᴴ * (Y ⊗ₖ (1 : Matrix r r ℂ)) * V = Y ⊗ₖ 1 := by
      dsimp [V]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one]
      have hkron_mul : (U₁.1 ⊗ₖ (1 : Matrix r r ℂ)) * (Y ⊗ₖ 1) * (U₁.1ᴴ ⊗ₖ 1) =
          (U₁.1 * Y * U₁.1ᴴ) ⊗ₖ 1 := by
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, mul_one]
      calc U.1ᴴ * (U₁.1 ⊗ₖ (1 : Matrix r r ℂ)) * (Y ⊗ₖ 1) * ((U₁.1ᴴ ⊗ₖ 1) * U.1)
          = U.1ᴴ * ((U₁.1 ⊗ₖ 1) * (Y ⊗ₖ 1) * (U₁.1ᴴ ⊗ₖ 1)) * U.1 := by
            simp only [Matrix.mul_assoc]
        _ = U.1ᴴ * ((U₁.1 * Y * U₁.1ᴴ) ⊗ₖ 1) * U.1 := by rw [hkron_mul]
        _ = Y ⊗ₖ 1 := h1_mat
    calc (Y ⊗ₖ (1 : Matrix r r ℂ)) * V
        = (V * Vᴴ) * (Y ⊗ₖ 1) * V := by rw [hV_mul, Matrix.one_mul]
      _ = V * (Vᴴ * (Y ⊗ₖ 1) * V) := by simp only [Matrix.mul_assoc]
      _ = V * (Y ⊗ₖ 1) := by rw [h2]
  obtain ⟨U₂m, hV_eq⟩ := matrix_eq_one_kronecker_of_comm V hV_comm
  obtain ⟨i₀⟩ := ‹Nonempty d›
  have hU₂_unitary : U₂m ∈ Matrix.unitaryGroup r ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    have hV_unit := hV_mul'
    rw [hV_eq, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.conjTranspose_one, one_mul] at hV_unit
    ext a b
    have h1 := congrArg (fun M : Matrix (d × r) (d × r) ℂ ↦ M (i₀, a) (i₀, b)) hV_unit
    change (U₂mᴴ * U₂m) a b = (1 : Matrix r r ℂ) a b
    simpa [Matrix.kroneckerMap_apply, Matrix.one_apply] using h1
  refine ⟨U₁, ⟨U₂m, hU₂_unitary⟩, ?_⟩
  calc U.1
      = ((U₁.1 * U₁.1ᴴ) ⊗ₖ ((1 : Matrix r r ℂ) * 1)) * U.1 := by
        rw [hU₁_mul, mul_one, Matrix.one_kronecker_one, Matrix.one_mul]
    _ = (U₁.1 ⊗ₖ 1) * V := by
        rw [Matrix.mul_kronecker_mul, Matrix.mul_assoc]
    _ = (U₁.1 ⊗ₖ 1) * ((1 : Matrix d d ℂ) ⊗ₖ U₂m) := by rw [hV_eq]
    _ = U₁.1 ⊗ₖ U₂m := by rw [← Matrix.mul_kronecker_mul, mul_one, one_mul]

/-- If $U \in \mathcal{U}(d \times r)$ is a unitary matrix such that
$\widetilde{S}(C) = U C U^*$ defines a quantum superchannel on $M_d(M_r)$, then there exist
unitaries $U_1 \in \mathcal{U}(d)$ and $U_2 \in \mathcal{U}(r)$ such that $U = U_1 \otimes U_2$. -/
theorem unitary_superchannel_exists_kronecker
    {d r : Type*} [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
    [Nonempty d] [Nonempty r]
    (U : Matrix.unitaryGroup (d × r) ℂ)
    (hSC : IsQuantumSuperchannel ((flatChoiLift d r d r).symm (unitaryConjMap U))) :
    ∃ (U₁ : Matrix.unitaryGroup d ℂ) (U₂ : Matrix.unitaryGroup r ℂ),
      U.1 = U₁.1 ⊗ₖ U₂.1 := by
  have hflat := flatChoiLift_tp_preserving_of_isQuantumSuperchannel hSC
  rw [(flatChoiLift d r d r).apply_symm_apply] at hflat
  obtain ⟨N, _, _, hN⟩ := exists_unital_cp_partialTrace_eq (unitaryConjMap U) hflat.1 hflat.2
  refine unitary_eq_kronecker_of_trace_orthog U fun X Y Z hZ ↦ ?_
  have hstar_conj : unitaryConjMap U (cstarKronecker X Z) =
      star (unitaryConjMap U (star (cstarKronecker X Z))) := by
    rw [unitaryConjMap_apply, unitaryConjMap_apply, star_mul, star_mul, star_star, star_star]
    simp only [mul_assoc]
  calc CStarMatrix.trace (unitaryConjMap U (cstarKronecker X Z) * cstarKronecker Y 1)
      = CStarMatrix.trace
          (star (unitaryConjMap U (star (cstarKronecker X Z))) * cstarKronecker Y 1) := by
        rw [hstar_conj]
    _ = CStarMatrix.trace (star (star (cstarKronecker X Z)) *
          hsAdjoint (unitaryConjMap U) (cstarKronecker Y 1)) :=
        (cstarTrace_star_mul_hsAdjoint _ _ _).symm
    _ = CStarMatrix.trace (cstarKronecker X Z *
          cstarKronecker (hsAdjoint N Y) 1) := by
        rw [star_star, hsAdjoint_kronecker_one_eq (unitaryConjMap U) N hN Y]
    _ = CStarMatrix.trace (cstarKronecker (X * hsAdjoint N Y) (Z * 1)) := by
        rw [cstarKronecker_mul]
    _ = CStarMatrix.trace (X * hsAdjoint N Y) * CStarMatrix.trace Z := by
        rw [mul_one, cstarTrace_cstarKronecker]
    _ = 0 := by rw [hZ, mul_zero]

end UnitarySuperchannelFactorization

/-! ### Extremality and Rank-1 Double Partial Trace of Unitary Superchannels

Formalizes `main.tex` lines 465–476. -/

section RankOneAndExtremality

private lemma eq_id_of_convex_comb_unital_cp
    {n : Type*} [Fintype n] [DecidableEq n]
    {Ψ₁ Ψ₂ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ}
    (hCP₁ : IsLinearMapCP Ψ₁) (hCP₂ : IsLinearMapCP Ψ₂)
    (h1₁ : Ψ₁ 1 = 1)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hcomb : t • Ψ₁ + (1 - t) • Ψ₂ = LinearMap.id) :
    Ψ₁ = LinearMap.id := by
  by_cases hn : Nonempty n
  · rcases hn with ⟨i₀⟩
    obtain ⟨K, hK⟩ := (isLinearMapCP_iff_exists_kraus Ψ₁).mp hCP₁
    obtain ⟨L, hL⟩ := (isLinearMapCP_iff_exists_kraus Ψ₂).mp hCP₂
    have hortho (v w : n → ℂ) (hvw : star v ⬝ᵥ w = 0) (s : n × n) :
        star v ⬝ᵥ ((CStarMatrix.ofMatrix.symm (K s)) *ᵥ w) = 0 := by
      let P : CStarMatrix n n ℂ := CStarMatrix.ofMatrix (Matrix.vecMulVec v (star v))
      have hPw : (CStarMatrix.ofMatrix.symm P) *ᵥ w = 0 := by
        ext a
        have hsum : ∑ i : n, v a * star (v i) * w i = v a * (star v ⬝ᵥ w) := by
          simp only [dotProduct, Pi.star_apply, Finset.mul_sum, mul_assoc]
        change ∑ i : n, v a * star (v i) * w i = 0
        rw [hsum, hvw, mul_zero]
      let qform (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ) : ℂ :=
        star w ⬝ᵥ ((CStarMatrix.ofMatrix.symm (Φ P)) *ᵥ w)
      have hcomb_P : qform (t • Ψ₁ + (1 - t) • Ψ₂) = 0 := by
        rw [hcomb]
        simp [qform, hPw]
      have hqform_lin : qform (t • Ψ₁ + (1 - t) • Ψ₂) =
          (t : ℂ) * qform Ψ₁ + ((1 - t : ℝ) : ℂ) * qform Ψ₂ := by
        have hmat : CStarMatrix.ofMatrix.symm ((t • Ψ₁ + (1 - t) • Ψ₂) P) =
            (t : ℂ) • CStarMatrix.ofMatrix.symm (Ψ₁ P) +
              ((1 - t : ℝ) : ℂ) • CStarMatrix.ofMatrix.symm (Ψ₂ P) := by
          ext i j
          simp [Complex.real_smul]
        simp only [qform, hmat, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
          dotProduct_smul, smul_eq_mul]
      have hdot (M : CStarMatrix n n ℂ) :
          star w ⬝ᵥ ((CStarMatrix.ofMatrix.symm (M.conjTranspose * P * M)) *ᵥ w) =
            star (star v ⬝ᵥ ((CStarMatrix.ofMatrix.symm M) *ᵥ w)) *
              (star v ⬝ᵥ ((CStarMatrix.ofMatrix.symm M) *ᵥ w)) := by
        let u : n → ℂ := (CStarMatrix.ofMatrix.symm M) *ᵥ w
        have h1 : (CStarMatrix.ofMatrix.symm (M.conjTranspose * P * M)) *ᵥ w =
            (CStarMatrix.ofMatrix.symm M)ᴴ *ᵥ ((CStarMatrix.ofMatrix.symm P) *ᵥ u) := by
          change ((CStarMatrix.ofMatrix.symm M)ᴴ * CStarMatrix.ofMatrix.symm P *
            CStarMatrix.ofMatrix.symm M) *ᵥ w = _
          simp only [u, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        have h2 : star w ⬝ᵥ ((CStarMatrix.ofMatrix.symm M)ᴴ *ᵥ
            ((CStarMatrix.ofMatrix.symm P) *ᵥ u)) =
            star u ⬝ᵥ ((CStarMatrix.ofMatrix.symm P) *ᵥ u) := by
          have hd := dotProduct_star_mulVec w ((CStarMatrix.ofMatrix.symm P) *ᵥ u)
            (CStarMatrix.ofMatrix.symm M)ᴴ
          rwa [Matrix.conjTranspose_conjTranspose] at hd
        have h3 : star u ⬝ᵥ ((Matrix.vecMulVec v (star v)) *ᵥ u) =
            star (star v ⬝ᵥ u) * (star v ⬝ᵥ u) := by
          have hL3 : star u ⬝ᵥ ((Matrix.vecMulVec v (star v)) *ᵥ u) =
              ∑ a : n, ∑ b : n, star (u a) * (v a * star (v b) * u b) := by
            simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
              Finset.mul_sum]
          have hR3 : star (star v ⬝ᵥ u) * (star v ⬝ᵥ u) =
              ∑ a : n, ∑ b : n, star ((star v) a * u a) * ((star v) b * u b) := by
            rw [dotProduct, star_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
          rw [hL3, hR3]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          simp only [Pi.star_apply, star_mul, star_star]
          ring
        rw [h1, h2]
        simpa only [P, Equiv.symm_apply_apply, u] using h3
      have hterm_nonneg (M : CStarMatrix n n ℂ) :
          0 ≤ (star w ⬝ᵥ ((CStarMatrix.ofMatrix.symm (M.conjTranspose * P * M)) *ᵥ w)).re := by
        rw [hdot M, mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
        exact Complex.normSq_nonneg _
      have hsum_symm (F : n × n → CStarMatrix n n ℂ) :
          CStarMatrix.ofMatrix.symm (∑ x : n × n, F x) =
            ∑ x : n × n, CStarMatrix.ofMatrix.symm (F x) := by
        ext i j
        simp only [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.sum_apply, Matrix.sum_apply]
      have hqform_sum (Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ)
          (F : n × n → CStarMatrix n n ℂ)
          (hF : Φ P = ∑ x : n × n, (F x).conjTranspose * P * F x) :
          (qform Φ).re =
            ∑ x : n × n,
              (star w ⬝ᵥ ((CStarMatrix.ofMatrix.symm
                ((F x).conjTranspose * P * F x)) *ᵥ w)).re := by
        dsimp only [qform]
        rw [hF, hsum_symm]
        simp only [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
      have hΨ₂_nonneg : 0 ≤ (qform Ψ₂).re := by
        rw [hqform_sum Ψ₂ L (hL P)]
        exact Finset.sum_nonneg fun s' _ ↦ hterm_nonneg (L s')
      have hre : t * (qform Ψ₁).re + (1 - t) * (qform Ψ₂).re = 0 := by
        have h0 := congrArg Complex.re (hqform_lin.symm.trans hcomb_P)
        simpa using h0
      have h1_nonpos : (qform Ψ₁).re ≤ 0 := by
        have h2 : 0 ≤ (1 - t) * (qform Ψ₂).re :=
          mul_nonneg (sub_nonneg.mpr (le_of_lt ht1)) hΨ₂_nonneg
        nlinarith
      rw [hqform_sum Ψ₁ K (hK P)] at h1_nonpos
      have hs_le : (star w ⬝ᵥ ((CStarMatrix.ofMatrix.symm
          ((K s).conjTranspose * P * K s)) *ᵥ w)).re ≤ 0 := by
        by_contra hpos
        push Not at hpos
        have hsum_pos : 0 < ∑ s' : n × n, (star w ⬝ᵥ ((CStarMatrix.ofMatrix.symm
            ((K s').conjTranspose * P * K s')) *ᵥ w)).re :=
          lt_of_lt_of_le hpos (Finset.single_le_sum (fun s' _ ↦ hterm_nonneg (K s'))
            (Finset.mem_univ s))
        linarith
      have hs_eq : (star w ⬝ᵥ ((CStarMatrix.ofMatrix.symm
          ((K s).conjTranspose * P * K s)) *ᵥ w)).re = 0 :=
        le_antisymm hs_le (hterm_nonneg (K s))
      rw [hdot (K s), mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_zero] at hs_eq
      exact hs_eq
    have hK_scalar (s : n × n) : ∃ c : ℂ, K s = c • (1 : CStarMatrix n n ℂ) := by
      let M : Matrix n n ℂ := CStarMatrix.ofMatrix.symm (K s)
      have hsingle_dot (x y : n) :
          star (Pi.single x (1 : ℂ)) ⬝ᵥ Pi.single y (1 : ℂ) = if x = y then 1 else 0 := by
        rw [dotProduct, Finset.sum_eq_single x]
        · by_cases hxy : x = y <;> simp [hxy]
        · intro z _ hzx; simp [Pi.single_apply, hzx]
        · intro hx; exact False.elim (hx (Finset.mem_univ x))
      have hbilin (x y : n) :
          star (Pi.single x (1 : ℂ)) ⬝ᵥ (M *ᵥ Pi.single y (1 : ℂ)) = K s x y := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single y]
          · simp [M]
          · intro z _ hzy; simp [Pi.single_eq_of_ne hzy]
          · intro hy; exact False.elim (hy (Finset.mem_univ y))
        · intro z _ hzx; simp [Pi.single_eq_of_ne hzx]
        · intro hx; exact False.elim (hx (Finset.mem_univ x))
      have hoff (x y : n) (hxy : x ≠ y) : K s x y = 0 := by
        have hv : star (Pi.single x (1 : ℂ)) ⬝ᵥ Pi.single y (1 : ℂ) = 0 := by
          simp [hxy]
        exact (hbilin x y).symm.trans (hortho _ _ hv s)
      refine ⟨K s i₀ i₀, ?_⟩
      ext a b
      rw [CStarMatrix.smul_apply, CStarMatrix.one_apply, smul_eq_mul]
      by_cases hab : a = b
      · subst hab
        simp only [ite_true, mul_one]
        by_cases hai : a = i₀
        · rw [hai]
        · let va : n → ℂ := Pi.single a (1 : ℂ) - Pi.single i₀ (1 : ℂ)
          let wa : n → ℂ := Pi.single a (1 : ℂ) + Pi.single i₀ (1 : ℂ)
          have hv : star va ⬝ᵥ wa = 0 := by
            dsimp only [va, wa]
            rw [star_sub, sub_dotProduct, dotProduct_add, dotProduct_add,
              hsingle_dot, hsingle_dot, hsingle_dot, hsingle_dot]
            simp [hai, Ne.symm hai]
          have h0 := hortho va wa hv s
          dsimp only [va, wa] at h0
          rw [Matrix.mulVec_add, star_sub, sub_dotProduct, dotProduct_add, dotProduct_add] at h0
          change (star (Pi.single a (1 : ℂ)) ⬝ᵥ (M *ᵥ Pi.single a (1 : ℂ)) +
              star (Pi.single a (1 : ℂ)) ⬝ᵥ (M *ᵥ Pi.single i₀ (1 : ℂ))) -
            (star (Pi.single i₀ (1 : ℂ)) ⬝ᵥ (M *ᵥ Pi.single a (1 : ℂ)) +
              star (Pi.single i₀ (1 : ℂ)) ⬝ᵥ (M *ᵥ Pi.single i₀ (1 : ℂ))) = 0 at h0
          rw [hbilin, hbilin, hbilin, hbilin, hoff a i₀ hai, hoff i₀ a (Ne.symm hai),
            add_zero, zero_add, sub_eq_zero] at h0
          exact h0
      · simp only [hab, ite_false, mul_zero]
        exact hoff a b hab
    choose c hc using hK_scalar
    have hct (z : ℂ) :
        (z • (1 : CStarMatrix n n ℂ)).conjTranspose = star z • (1 : CStarMatrix n n ℂ) := by
      ext a b
      change star ((z • (1 : CStarMatrix n n ℂ)) b a) = (star z • (1 : CStarMatrix n n ℂ)) a b
      by_cases hab : a = b
      · subst hab; simp
      · have hba : b ≠ a := Ne.symm hab
        simp [hab, hba]
    have hΨ₁_smul (X : CStarMatrix n n ℂ) :
        Ψ₁ X = (∑ s : n × n, star (c s) * c s) • X := by
      rw [hK]
      simp only [hc, hct, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul,
        ← Finset.sum_smul]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
    have hsum1 : (∑ s : n × n, star (c s) * c s) = 1 := by
      have h1 := congrArg (fun M : CStarMatrix n n ℂ ↦ M i₀ i₀)
        ((hΨ₁_smul 1).symm.trans h1₁)
      simpa using h1
    ext X i j
    rw [hΨ₁_smul, hsum1, one_smul, LinearMap.id_apply]
  · ext X i
    exact False.elim (hn ⟨i⟩)

/-- Every unitary conjugation channel $\widetilde{S}(C) = U C U^*$ is an extreme point of the
convex set of unital completely positive maps on $M_n(\mathbb{C})$. -/
theorem unitaryConj_mem_extremePoints_cp_unital
    {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix.unitaryGroup n ℂ) :
    unitaryConjMap U ∈
      Set.extremePoints ℝ { Φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ |
        IsLinearMapCP Φ ∧ Φ 1 = 1 } := by
  have hU_one : unitaryConjMap U 1 = 1 := by
    rw [unitaryConjMap_apply, mul_one, cstarMatrix_mul_star_unitary U]
  have hU_mul_star : U * star U = 1 := Subtype.ext (Matrix.mem_unitaryGroup_iff.mp U.2)
  have hU_star_mul : star U * U = 1 := Subtype.ext (Matrix.mem_unitaryGroup_iff'.mp U.2)
  refine ⟨⟨isLinearMapCP_unitaryConjMap U, hU_one⟩, ?_⟩
  rintro Φ₁ hΦ₁ Φ₂ hΦ₂ ⟨t, s, ht0, hs0, hts, hcomb⟩
  have hs_eq : s = 1 - t := eq_sub_of_add_eq' hts
  subst hs_eq
  have ht1 : t < 1 := by linarith
  let adjU := unitaryConjMap (star U)
  have hadj_comp (Ψ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
      (unitaryConjMap U).comp (adjU.comp Ψ) = Ψ := by
    ext X i j
    have h1 := unitaryConjMap_mul U (star U) (Ψ X)
    rw [hU_mul_star, unitaryConjMap_one] at h1
    exact congrArg (fun M : CStarMatrix n n ℂ ↦ M i j) h1.symm
  have hadj_self : adjU.comp (unitaryConjMap U) = LinearMap.id := by
    ext X i j
    have h1 := unitaryConjMap_mul (star U) U X
    rw [hU_star_mul, unitaryConjMap_one] at h1
    exact congrArg (fun M : CStarMatrix n n ℂ ↦ M i j) h1.symm
  have hadj_1 : adjU 1 = 1 := by
    have h1 := congrArg (fun F ↦ F 1) hadj_self
    simpa [adjU, hU_one] using h1
  have hcomb' : t • (adjU.comp Φ₁) + (1 - t) • (adjU.comp Φ₂) = LinearMap.id := by
    calc t • (adjU.comp Φ₁) + (1 - t) • (adjU.comp Φ₂)
        = adjU.comp (t • Φ₁ + (1 - t) • Φ₂) := by
          ext X i j; simp
      _ = adjU.comp (unitaryConjMap U) := by rw [hcomb]
      _ = LinearMap.id := hadj_self
  have hΨ₁_eq := eq_id_of_convex_comb_unital_cp
    ((isLinearMapCP_unitaryConjMap (star U)).comp hΦ₁.1)
    ((isLinearMapCP_unitaryConjMap (star U)).comp hΦ₂.1)
    (by rw [LinearMap.comp_apply, hΦ₁.2, hadj_1]) ht0 ht1 hcomb'
  calc Φ₁ = (unitaryConjMap U).comp (adjU.comp Φ₁) := (hadj_comp Φ₁).symm
    _ = (unitaryConjMap U).comp LinearMap.id := by rw [hΨ₁_eq]
    _ = unitaryConjMap U := LinearMap.comp_id _

/-- Block-diagonal matrix $\mathrm{Diag}(U_1, \dots, U_1) = I_d \otimes U_1$ in
$M_{d \times d}(\mathbb{C})$. -/
def diagBlockUnitaries {d : Type*} [DecidableEq d] (U₁ : Matrix d d ℂ) :
    Matrix (d × d) (d × d) ℂ :=
  (1 : Matrix d d ℂ) ⊗ₖ U₁

@[simp, grind =]
theorem diagBlockUnitaries_apply {d : Type*} [DecidableEq d] (U₁ : Matrix d d ℂ)
    (p q : d × d) :
    diagBlockUnitaries U₁ p q = (1 : Matrix d d ℂ) p.1 q.1 * U₁ p.2 q.2 := by rfl

/-- Outer-product factorization of $\mathrm{Tr}_{r_1}\mathrm{Tr}_{r_2} C_{\widetilde{S}}$ for a
product unitary conjugation map $\widetilde{S}(C) = (U_1 \otimes U_2) C (U_1^* \otimes U_2^*)$:
$\mathrm{Tr}_{r_1}\mathrm{Tr}_{r_2} C_{\widetilde{S}} = |r| \cdot w w^*$ where
$w_{(i_1, i_2)} = (U_1)_{i_2, i_1}$. -/
theorem superchannelPreChoi_unitaryConj_kronecker
    {d r : Type*} [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
    (U₁ : Matrix.unitaryGroup d ℂ) (U₂ : Matrix.unitaryGroup r ℂ) :
    superchannelPreChoi (unitaryConjMap (unitaryKronecker U₁ U₂)) =
      (Fintype.card r : ℂ) •
        Matrix.vecMulVec (fun p : d × d ↦ U₁.1 p.2 p.1)
          (star (fun p : d × d ↦ U₁.1 p.2 p.1)) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [superchannelPreChoi_apply, unitaryConjMap_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, CStarMatrix.mul_apply,
    CStarMatrix.stdBasis_apply, CStarMatrix.star_apply, Fintype.sum_prod_type]
  simp only [CStarMatrix.ofMatrix_apply, unitaryKronecker_apply, star_mul]
  have hU₂ : ∑ k₁ : r, ∑ k₂ : r, star (U₂.1 k₂ k₁) * U₂.1 k₂ k₁ = (Fintype.card r : ℂ) := by
    have hdiag (k₁ : r) : ∑ k₂ : r, star (U₂.1 k₂ k₁) * U₂.1 k₂ k₁ = 1 := by
      have h1 := congrArg (fun M : Matrix r r ℂ ↦ M k₁ k₁) (Matrix.mem_unitaryGroup_iff'.mp U₂.2)
      simpa [Matrix.mul_apply] using h1
    simp_rw [hdiag]
    simp
  have hterm (k₁ k₂ : r) :
      (∑ x : d, ∑ y : r,
        (∑ a : d, ∑ b : r,
          (U₁.1 i₂ a * U₂.1 k₂ b) *
            (if (i₁, k₁) = (a, b) ∧ (j₁, k₁) = (x, y) then (1 : ℂ) else 0)) *
          (star (U₂.1 k₂ y) * star (U₁.1 j₂ x))) =
      (U₁.1 i₂ i₁ * star (U₁.1 j₂ j₁)) * (star (U₂.1 k₂ k₁) * U₂.1 k₂ k₁) := by
    rw [Finset.sum_eq_single j₁]
    · rw [Finset.sum_eq_single k₁]
      · have hinner :
            (∑ a : d, ∑ b : r,
              (U₁.1 i₂ a * U₂.1 k₂ b) *
                (if (i₁, k₁) = (a, b) ∧ (j₁, k₁) = (j₁, k₁) then (1 : ℂ) else 0)) =
            U₁.1 i₂ i₁ * U₂.1 k₂ k₁ := by
          rw [Finset.sum_eq_single i₁]
          · rw [Finset.sum_eq_single k₁]
            · simp only [and_self, ite_true, mul_one]
            · intro b _ hb; simp [Ne.symm hb]
            · intro hk; exact False.elim (hk (Finset.mem_univ k₁))
          · intro a _ ha
            refine Finset.sum_eq_zero fun b _ ↦ ?_
            simp [Ne.symm ha]
          · intro hi; exact False.elim (hi (Finset.mem_univ i₁))
        rw [hinner]
        ring
      · intro y _ hy
        refine mul_eq_zero_of_left
          (Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_) _
        simp [Ne.symm hy]
      · intro hk; exact False.elim (hk (Finset.mem_univ k₁))
    · intro x _ hx
      refine Finset.sum_eq_zero fun y _ ↦ mul_eq_zero_of_left
        (Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_) _
      simp [Ne.symm hx]
    · intro hj; exact False.elim (hj (Finset.mem_univ j₁))
  calc (∑ k₁ : r, ∑ k₂ : r,
        ∑ x : d, ∑ y : r,
          (∑ a : d, ∑ b : r,
            (U₁.1 i₂ a * U₂.1 k₂ b) *
              (if (i₁, k₁) = (a, b) ∧ (j₁, k₁) = (x, y) then (1 : ℂ) else 0)) *
            (star (U₂.1 k₂ y) * star (U₁.1 j₂ x)))
      = ∑ k₁ : r, ∑ k₂ : r,
          (U₁.1 i₂ i₁ * star (U₁.1 j₂ j₁)) * (star (U₂.1 k₂ k₁) * U₂.1 k₂ k₁) :=
        Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ hterm k₁ k₂
    _ = (U₁.1 i₂ i₁ * star (U₁.1 j₂ j₁)) *
          (∑ k₁ : r, ∑ k₂ : r, star (U₂.1 k₂ k₁) * U₂.1 k₂ k₁) := by
        simp_rw [← Finset.mul_sum]
    _ = (Fintype.card r : ℂ) * (U₁.1 i₂ i₁ * star (U₁.1 j₂ j₁)) := by
        rw [hU₂]
        ring

/-- Block-diagonal factorization (`main.tex` lines 471–472):
$\mathrm{Tr}_{r_1}\mathrm{Tr}_{r_2} C_{\widetilde{S}} = |r| \cdot \mathrm{Diag}(U_1, \dots, U_1)
\bigl(\sum_{i,j} E_{ij} \otimes E_{ij}\bigr) \mathrm{Diag}(U_1^*, \dots, U_1^*)$.
(Note: `main.tex` line 472 omits the scalar $|r|$ carried from line 471 typographically, which
does not affect rank $1$ for nonempty $r$.) -/
theorem superchannelPreChoi_unitaryConj_kronecker_blockDiagonal
    {d r : Type*} [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
    (U₁ : Matrix.unitaryGroup d ℂ) (U₂ : Matrix.unitaryGroup r ℂ) :
    superchannelPreChoi (unitaryConjMap (unitaryKronecker U₁ U₂)) =
      (Fintype.card r : ℂ) •
        (diagBlockUnitaries U₁.1 *
          (∑ i : d, ∑ j : d, Matrix.single i j (1 : ℂ) ⊗ₖ Matrix.single i j (1 : ℂ)) *
          (diagBlockUnitaries U₁.1)ᴴ) := by
  rw [superchannelPreChoi_unitaryConj_kronecker]
  congr 1
  have hmul : diagBlockUnitaries U₁.1 *
      (∑ i : d, ∑ j : d, Matrix.single i j (1 : ℂ) ⊗ₖ Matrix.single i j (1 : ℂ)) *
      (diagBlockUnitaries U₁.1)ᴴ =
      ∑ i : d, ∑ j : d,
        ((1 : Matrix d d ℂ) * Matrix.single i j (1 : ℂ) * (1 : Matrix d d ℂ)) ⊗ₖ
          (U₁.1 * Matrix.single i j (1 : ℂ) * U₁.1ᴴ) := by
    simp only [diagBlockUnitaries, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  rw [hmul]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    Matrix.one_mul, Matrix.mul_one, Matrix.single_apply]
  rw [Finset.sum_eq_single i₁ (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi])
    (fun hi ↦ False.elim (hi (Finset.mem_univ _)))]
  rw [Finset.sum_eq_single j₁ (fun j _ hj ↦ by simp [hj])
    (fun hj ↦ False.elim (hj (Finset.mem_univ _)))]
  simp only [and_self, ↓reduceIte, one_mul]
  have hentry : (U₁.1 * Matrix.single i₁ j₁ (1 : ℂ) * U₁.1ᴴ) i₂ j₂ =
      U₁.1 i₂ i₁ * star (U₁.1 j₂ j₁) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single j₁ (fun b _ hb ↦ by simp [hb.symm])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    rw [Finset.sum_eq_single i₁ (fun a _ ha ↦ by simp [ha.symm])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp
  rw [hentry]

/-- For any unitary superchannel $\widetilde{S}(C) = (U_1 \otimes U_2) C (U_1^* \otimes U_2^*)$
on nonempty finite index types $d$ and $r$, the double partial trace matrix
$\mathrm{Tr}_{r_1}\mathrm{Tr}_{r_2} C_{\widetilde{S}}$ has rank $1$. -/
theorem rank_superchannelPreChoi_unitaryConj_kronecker
    {d r : Type*} [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
    [Nonempty d] [Nonempty r]
    (U₁ : Matrix.unitaryGroup d ℂ) (U₂ : Matrix.unitaryGroup r ℂ) :
    (superchannelPreChoi (unitaryConjMap (unitaryKronecker U₁ U₂))).rank = 1 := by
  rw [superchannelPreChoi_unitaryConj_kronecker]
  let w : d × d → ℂ := fun p ↦ U₁.1 p.2 p.1
  have hr_ne : (Fintype.card r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hr_ne)]
  have hle : (Matrix.vecMulVec w (star w)).rank ≤ 1 := Matrix.rank_vecMulVec_le w (star w)
  have hpos : 0 < (Matrix.vecMulVec w (star w)).rank := by
    obtain ⟨i₀⟩ := ‹Nonempty d›
    have hsum : ∑ i₂ : d, star (U₁.1 i₂ i₀) * U₁.1 i₂ i₀ = 1 := by
      have h1 := congrArg (fun M : Matrix d d ℂ ↦ M i₀ i₀) (Matrix.mem_unitaryGroup_iff'.mp U₁.2)
      simpa [Matrix.mul_apply] using h1
    obtain ⟨i₂, _, hi₂⟩ : ∃ i₂ ∈ Finset.univ, star (U₁.1 i₂ i₀) * U₁.1 i₂ i₀ ≠ 0 := by
      by_contra h
      push Not at h
      rw [Finset.sum_eq_zero h] at hsum
      exact zero_ne_one hsum
    have hw_ne : w (i₀, i₂) ≠ 0 := right_ne_zero_of_mul hi₂
    refine Nat.pos_of_ne_zero fun hrank0 ↦ ?_
    rw [Matrix.rank, Submodule.finrank_eq_zero] at hrank0
    have hmem : (Matrix.vecMulVec w (star w)).mulVecLin (Pi.single (i₀, i₂) 1) ∈
        LinearMap.range (Matrix.vecMulVec w (star w)).mulVecLin :=
      LinearMap.mem_range_self _ _
    rw [hrank0, Submodule.mem_bot] at hmem
    have hentry :
        ((Matrix.vecMulVec w (star w)).mulVecLin (Pi.single (i₀, i₂) 1)) (i₀, i₂) =
          w (i₀, i₂) * star (w (i₀, i₂)) := by
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
        Pi.star_apply]
      rw [Finset.sum_eq_single (i₀, i₂)]
      · simp
      · intro p _ hp; simp [hp]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hmem, Pi.zero_apply] at hentry
    exact (mul_eq_zero.mp hentry.symm).elim hw_ne (fun h ↦ hw_ne (star_eq_zero.mp h))
  exact le_antisymm hle hpos

/-- For any unitary $U \in \mathcal{U}(d \times r)$ whose conjugation map induces a quantum
superchannel, the double partial trace $\mathrm{Tr}_{r_1}\mathrm{Tr}_{r_2} C_{\widetilde{S}}$ has
rank $1$. -/
theorem rank_superchannelPreChoi_unitaryConj
    {d r : Type*} [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
    [Nonempty d] [Nonempty r]
    (U : Matrix.unitaryGroup (d × r) ℂ)
    (hS : IsQuantumSuperchannel ((flatChoiLift d r d r).symm (unitaryConjMap U))) :
    (superchannelPreChoi (unitaryConjMap U)).rank = 1 := by
  obtain ⟨U₁, U₂, hU⟩ := unitary_superchannel_exists_kronecker U hS
  have hUeq : U = unitaryKronecker U₁ U₂ := Subtype.ext hU
  rw [hUeq]
  exact rank_superchannelPreChoi_unitaryConj_kronecker U₁ U₂

end RankOneAndExtremality

end Papers.arxiv_2210_00370
