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

public import Papers.arxiv_2210_00370.OperatorSystem

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Induced Choi Maps, Superchannel Extensions, and the Depolarizing Order Unit

Formalization of the induced Choi map characterization of quantum superchannels on $SCPTP$,
trace-scaling preservation, tensor products of QSCs, Arveson extension of QSCs to quantum
superchannels, explicit non-unique extensions, and the depolarizing-channel order unit from
Section 3 of Pádraig C. Daly, *Axiomatic Approach to Quantum Superchannels*
(`arXiv:2210.00370v1`), verified under standard Lean axioms.

## Main declarations

- `inducedChoiMap`, `isQSC_id`, `choiTensorShuffleEquiv`,
  `isQSC_iff_isCompletelyPositive_inducedChoiMap`,
  `isQuantumSuperchannel_iff_choiLift_cp_and_tp`: identity QSC, characterization of QSCs via
  complete positivity of $\widetilde{\Gamma} = R_2 \circ \Gamma \circ R_1^{-1}$, and Choi-lift
  characterization of ambient quantum superchannels.
- `exists_trace_scale_of_mem_scptpSubmodule`, `qsc_preserves_trace_scale`,
  `tensor_qsc_preserves_cptp`: preservation of the trace-scaling factor under QSCs and CPTP
  preservation under tensor products $\Gamma_1 \otimes \Gamma_2$.
- `stdBasis_blockDiag_not_mem_channelChoiSystem`, `channelChoiSystem_ne_top`,
  `exists_quantumSuperchannel_extension_of_isQSC`, `restrictToQSC`, `isQSC_restrictToQSC`:
  properness of $S(d, r)$ for $|d| > 1$, extension of every QSC to a quantum superchannel via
  Arveson's extension theorem, and restriction of quantum superchannels back to QSCs.
- `nonUniqueExt1`, `nonUniqueExt2`, `twoLadsKraus₁`, `twoLadsKraus₂`,
  `nonUniqueExt1_eq_trace_kraus`, `nonUniqueExt2_eq_trace_kraus`,
  `isQuantumSuperchannel_choiLift_symm_nonUniqueExt1`,
  `isQuantumSuperchannel_choiLift_symm_nonUniqueExt2`,
  `choiLift_symm_nonUniqueExt1_eq_on_scptpSubmodule`, `nonUniqueExt1_ne_nonUniqueExt2`:
  explicit distinct quantum superchannels on $\mathcal{L}(M_2, M_{r_1})$ agreeing on
  $SCPTP(2, r_1)$ together with their Kraus operators $V_1, V_2$.
- `choiMatrix_depolarizingChannel`, `choiMatrix_card_smul_depolarizingChannel`,
  `inducedChoiMap_isUnital_iff_map_depolarizing`, `isSelfAdjoint_choiMatrix_iff`,
  `exists_pos_smul_depolarizingChannel_sub_and_add_isCP`: order-unit (Archimedean) property of
  the depolarizing channel and characterization of unitality of $\widetilde{\Gamma}$.

## Source correspondence

Formalizes `main.tex` (`arXiv:2210.00370v1`), lines 149–230:
the induced Choi map, `isQSC_id` (line 163), complete-positivity characterization of QSCs
(lines 149–166), trace-scaling preservation and tensor-product remark (lines 168–176),
properness of $S(d, r)$ (line 187), extension of QSCs to quantum superchannels (`\label{2.7}`,
lines 188–199), non-uniqueness of extensions (`\label{2lads}`, lines 202–219), and the
depolarizing channel order-unit remark (lines 223–230).

-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder ComplexStarModule Kronecker Matrix MatrixOrder TensorProduct

namespace Papers.arxiv_2210_00370

/-! ### Induced Choi Map $\widetilde{\Gamma}$ and Characterization of QSCs -/

section InducedChoiAndQSC

/-- The induced Choi map $\widetilde{\Gamma} = R_2 \circ \Gamma \circ R_1^{-1} :
S(d_1, r_1) \to S(d_2, r_2)$ associated with a linear map $\Gamma : SCPTP(d_1, r_1) \to
SCPTP(d_2, r_2)$. -/
def inducedChoiMap {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype r₁]
    [DecidableEq r₁] [Nonempty d₁] [Fintype d₂] [DecidableEq d₂] [Fintype r₂]
    [DecidableEq r₂] [Nonempty d₂]
    (Γ : scptpSubmodule d₁ r₁ →ₗ[ℂ] scptpSubmodule d₂ r₂) :
    channelChoiSystem d₁ r₁ →ₗ[ℂ] channelChoiSystem d₂ r₂ :=
  ((scptpChoiEquiv d₂ r₂).toLinearMap.comp Γ).comp (scptpChoiEquiv d₁ r₁).symm.toLinearMap

/-- Unapplied unfolding equation for `inducedChoiMap`. -/
theorem inducedChoiMap_def {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype r₁]
    [DecidableEq r₁] [Nonempty d₁] [Fintype d₂] [DecidableEq d₂] [Fintype r₂]
    [DecidableEq r₂] [Nonempty d₂]
    (Γ : scptpSubmodule d₁ r₁ →ₗ[ℂ] scptpSubmodule d₂ r₂) :
    inducedChoiMap Γ =
      ((scptpChoiEquiv d₂ r₂).toLinearMap.comp Γ).comp
        (scptpChoiEquiv d₁ r₁).symm.toLinearMap := by
  rfl

/-- Applying `inducedChoiMap Γ` to $C_\phi$ yields $C_{\Gamma(\phi)}$ in $S(d_2, r_2)$. -/
@[simp, grind =]
theorem inducedChoiMap_scptpChoiEquiv {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype r₁] [DecidableEq r₁] [Nonempty d₁] [Fintype d₂] [DecidableEq d₂]
    [Fintype r₂] [DecidableEq r₂] [Nonempty d₂]
    (Γ : scptpSubmodule d₁ r₁ →ₗ[ℂ] scptpSubmodule d₂ r₂)
    (φ : scptpSubmodule d₁ r₁) :
    inducedChoiMap Γ (scptpChoiEquiv d₁ r₁ φ) = scptpChoiEquiv d₂ r₂ (Γ φ) := by
  simp [inducedChoiMap_def]

/-- Coercing `inducedChoiMap Γ (scptpChoiEquiv d₁ r₁ φ)` to the ambient block-matrix algebra
yields the Choi matrix of $\Gamma(\phi)$. -/
theorem coe_inducedChoiMap_apply {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype r₁] [DecidableEq r₁] [Nonempty d₁] [Fintype d₂] [DecidableEq d₂]
    [Fintype r₂] [DecidableEq r₂] [Nonempty d₂]
    (Γ : scptpSubmodule d₁ r₁ →ₗ[ℂ] scptpSubmodule d₂ r₂)
    (φ : scptpSubmodule d₁ r₁) :
    (inducedChoiMap Γ (scptpChoiEquiv d₁ r₁ φ) : CStarMatrix d₂ d₂ (CStarMatrix r₂ r₂ ℂ)) =
      CStarMatrix.choiMatrix (Γ φ).1 := by
  rw [inducedChoiMap_scptpChoiEquiv, coe_scptpChoiEquiv_apply]

/-- The identity map on $SCPTP(d, r)$ is a QSC. -/
theorem isQSC_id (d r : Type*) [Fintype d] [DecidableEq d] [Fintype r] :
    IsQSC (LinearMap.id : scptpSubmodule d r →ₗ[ℂ] scptpSubmodule d r) := by
  rw [isQSC_iff]
  refine ⟨fun _ hφ ↦ hφ, fun _ _ _ _ z hz ↦ ?_⟩
  simpa [TensorProduct.map_id] using hz

/-- Canonical block-shuffle non-unital `⋆`-algebra isomorphism reordering the Choi matrix of a
bipartite map from $M_{d_1 \times d_3}(M_{r_1 \times r_3})$ to
$M_{d_3 \times r_3}(M_{d_1}(M_{r_1}))$. -/
def choiTensorShuffleEquiv (d₁ r₁ d₃ r₃ : Type*)
    [Fintype d₁] [Fintype r₁] [Fintype d₃] [Fintype r₃] :
    CStarMatrix (d₁ × d₃) (d₁ × d₃) (CStarMatrix (r₁ × r₃) (r₁ × r₃) ℂ) ≃⋆ₐ[ℂ]
      CStarMatrix (d₃ × r₃) (d₃ × r₃) (CStarMatrix d₁ d₁ (CStarMatrix r₁ r₁ ℂ)) where
  toFun X := CStarMatrix.ofMatrix fun p₃ q₃ ↦ CStarMatrix.ofMatrix fun i₁ j₁ ↦
    CStarMatrix.ofMatrix fun a₁ b₁ ↦ X (i₁, p₃.1) (j₁, q₃.1) (a₁, p₃.2) (b₁, q₃.2)
  invFun Y := CStarMatrix.ofMatrix fun p q ↦ CStarMatrix.ofMatrix fun a b ↦
    Y (p.2, a.2) (q.2, b.2) p.1 q.1 a.1 b.1
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_mul' X Y :=
    CStarMatrix.ext fun ⟨i₃, a₃⟩ ⟨j₃, b₃⟩ ↦ CStarMatrix.ext fun i₁ j₁ ↦
      CStarMatrix.ext fun a₁ b₁ ↦ by
        simp only [CStarMatrix.mul_apply, CStarMatrix.sum_apply]
        change ∑ p : d₁ × d₃, ∑ a : r₁ × r₃,
            X (i₁, i₃) p (a₁, a₃) a * Y p (j₁, j₃) a (b₁, b₃) =
          ∑ p₃ : d₃ × r₃, ∑ k₁ : d₁, ∑ c₁ : r₁,
            X (i₁, i₃) (k₁, p₃.1) (a₁, a₃) (c₁, p₃.2) *
              Y (k₁, p₃.1) (j₁, j₃) (c₁, p₃.2) (b₁, b₃)
        rw [Fintype.sum_prod_type]
        conv_lhs =>
          arg 2; ext k₁
          arg 2; ext k₃
          rw [Fintype.sum_prod_type]
        conv_rhs =>
          rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₃ _ ↦ ?_
        conv_rhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  map_star' _ :=
    CStarMatrix.ext fun _ _ ↦ CStarMatrix.ext fun _ _ ↦ CStarMatrix.ext fun _ _ ↦ by
      simp only [CStarMatrix.star_apply]
      rfl

/-- Entrywise evaluation of `choiTensorShuffleEquiv`. -/
@[simp, grind =]
theorem choiTensorShuffleEquiv_apply {d₁ r₁ d₃ r₃ : Type*}
    [Fintype d₁] [Fintype r₁] [Fintype d₃] [Fintype r₃]
    (X : CStarMatrix (d₁ × d₃) (d₁ × d₃) (CStarMatrix (r₁ × r₃) (r₁ × r₃) ℂ))
    (p₃ q₃ : d₃ × r₃) (i₁ j₁ : d₁) (a₁ b₁ : r₁) :
    choiTensorShuffleEquiv d₁ r₁ d₃ r₃ X p₃ q₃ i₁ j₁ a₁ b₁ =
      X (i₁, p₃.1) (j₁, q₃.1) (a₁, p₃.2) (b₁, q₃.2) := by rfl

/-- Entrywise evaluation of `(choiTensorShuffleEquiv d₁ r₁ d₃ r₃).symm`. -/
@[simp, grind =]
theorem choiTensorShuffleEquiv_symm_apply {d₁ r₁ d₃ r₃ : Type*}
    [Fintype d₁] [Fintype r₁] [Fintype d₃] [Fintype r₃]
    (Y : CStarMatrix (d₃ × r₃) (d₃ × r₃) (CStarMatrix d₁ d₁ (CStarMatrix r₁ r₁ ℂ)))
    (p q : d₁ × d₃) (a b : r₁ × r₃) :
    (choiTensorShuffleEquiv d₁ r₁ d₃ r₃).symm Y p q a b =
      Y (p.2, a.2) (q.2, b.2) p.1 q.1 a.1 b.1 := by rfl

/-- `choiTensorShuffleEquiv` preserves and reflects positivity. -/
@[simp]
theorem choiTensorShuffleEquiv_nonneg_iff {d₁ r₁ d₃ r₃ : Type*}
    [Fintype d₁] [Fintype r₁] [Fintype d₃] [Fintype r₃]
    (X : CStarMatrix (d₁ × d₃) (d₁ × d₃) (CStarMatrix (r₁ × r₃) (r₁ × r₃) ℂ)) :
    0 ≤ choiTensorShuffleEquiv d₁ r₁ d₃ r₃ X ↔ 0 ≤ X :=
  ⟨fun h ↦ (choiTensorShuffleEquiv d₁ r₁ d₃ r₃).symm_apply_apply X ▸
      _root_.map_nonneg (choiTensorShuffleEquiv d₁ r₁ d₃ r₃).symm.toNonUnitalStarAlgHom h,
   fun h ↦ _root_.map_nonneg (choiTensorShuffleEquiv d₁ r₁ d₃ r₃).toNonUnitalStarAlgHom h⟩

/-- Under `choiTensorShuffleEquiv`, the $(p_3, q_3)$-block of the Choi matrix of a pure tensor
map $\phi \otimes \psi$ is $C_\psi(p_3, q_3) \cdot C_\phi$. -/
theorem choiTensorShuffleEquiv_choiMatrix_linearMapTensor
    {d₁ r₁ d₃ r₃ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype r₁]
    [Fintype d₃] [DecidableEq d₃] [Fintype r₃]
    (φ : CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ)
    (ψ : CStarMatrix d₃ d₃ ℂ →ₗ[ℂ] CStarMatrix r₃ r₃ ℂ)
    (p₃ q₃ : d₃ × r₃) :
    choiTensorShuffleEquiv d₁ r₁ d₃ r₃ (CStarMatrix.choiMatrix (linearMapTensor φ ψ)) p₃ q₃ =
      (CStarMatrix.choiMatrix ψ p₃.1 q₃.1 p₃.2 q₃.2) • CStarMatrix.choiMatrix φ := by
  ext i₁ j₁ a₁ b₁
  rw [choiTensorShuffleEquiv_apply, choiMatrix_linearMapTensor, cstarKronecker_apply,
    CStarMatrix.smul_apply, CStarMatrix.smul_apply, smul_eq_mul, mul_comm]

private def cstarMatrixReindexStarAlgEquiv {m n A : Type*} [Fintype m] [Fintype n]
    [NonUnitalNonAssocSemiring A] [StarRing A] [Module ℂ A] (e : m ≃ n) :
    CStarMatrix m m A ≃⋆ₐ[ℂ] CStarMatrix n n A where
  toFun X := CStarMatrix.ofMatrix fun i j ↦ X (e.symm i) (e.symm j)
  invFun Y := CStarMatrix.ofMatrix fun p q ↦ Y (e p) (e q)
  left_inv X := CStarMatrix.ext fun p q ↦ by
    change X (e.symm (e p)) (e.symm (e q)) = X p q
    simp
  right_inv Y := CStarMatrix.ext fun i j ↦ by
    change Y (e (e.symm i)) (e (e.symm j)) = Y i j
    simp
  map_mul' X Y := CStarMatrix.ext fun i j ↦ by
    simp only [CStarMatrix.mul_apply]
    change ∑ p : m, X (e.symm i) p * Y p (e.symm j) =
      ∑ k : n, X (e.symm i) (e.symm k) * Y (e.symm k) (e.symm j)
    exact (Equiv.sum_comp e.symm (fun p ↦ X (e.symm i) p * Y p (e.symm j))).symm
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  map_star' _ := CStarMatrix.ext fun _ _ ↦ by
    simp only [CStarMatrix.star_apply]
    rfl

private lemma cstarMatrixReindexStarAlgEquiv_apply {m n A : Type*} [Fintype m] [Fintype n]
    [NonUnitalNonAssocSemiring A] [StarRing A] [Module ℂ A]
    (e : m ≃ n) (X : CStarMatrix m m A) (i j : n) :
    cstarMatrixReindexStarAlgEquiv e X i j = X (e.symm i) (e.symm j) := rfl

private lemma cstarMatrixReindexStarAlgEquiv_nonneg_iff {m n A : Type*} [Fintype m] [Fintype n]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (e : m ≃ n) (X : CStarMatrix m m A) :
    0 ≤ cstarMatrixReindexStarAlgEquiv e X ↔ 0 ≤ X :=
  ⟨fun h ↦ (cstarMatrixReindexStarAlgEquiv e).symm_apply_apply X ▸
      _root_.map_nonneg (cstarMatrixReindexStarAlgEquiv e).symm.toNonUnitalStarAlgHom h,
   fun h ↦ _root_.map_nonneg (cstarMatrixReindexStarAlgEquiv e).toNonUnitalStarAlgHom h⟩

private lemma choiTensorShuffleEquiv_linearMapTensorEmbed_map_left
    {d₁ r₁ d₂ r₂ d₃ r₃ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype r₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype r₂] [Fintype d₃] [DecidableEq d₃] [Fintype r₃]
    (S : (CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) →ₗ[ℂ]
      (CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ))
    (Φ : (CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) ⊗[ℂ]
      (CStarMatrix d₃ d₃ ℂ →ₗ[ℂ] CStarMatrix r₃ r₃ ℂ)) :
    choiTensorShuffleEquiv d₂ r₂ d₃ r₃
        (CStarMatrix.choiMatrix (linearMapTensorEmbed d₂ r₂ d₃ r₃
          (TensorProduct.map S LinearMap.id Φ))) =
      (choiTensorShuffleEquiv d₁ r₁ d₃ r₃
        (CStarMatrix.choiMatrix (linearMapTensorEmbed d₁ r₁ d₃ r₃ Φ))).map
          (choiLift d₁ r₁ d₂ r₂ S) := by
  refine TensorProduct.inductionOn Φ ?_ ?_
  · intro φ ψ
    refine CStarMatrix.ext fun p₃ q₃ ↦ ?_
    simp only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq, linearMapTensorEmbed_tmul,
      choiTensorShuffleEquiv_choiMatrix_linearMapTensor, CStarMatrix.map_apply, map_smul,
      choiLift_apply]
  · intro u v hu hv
    have hL : choiTensorShuffleEquiv d₂ r₂ d₃ r₃
        (CStarMatrix.choiMatrix (linearMapTensorEmbed d₂ r₂ d₃ r₃
          (TensorProduct.map S LinearMap.id (u + v)))) =
        choiTensorShuffleEquiv d₂ r₂ d₃ r₃
          (CStarMatrix.choiMatrix (linearMapTensorEmbed d₂ r₂ d₃ r₃
            (TensorProduct.map S LinearMap.id u))) +
        choiTensorShuffleEquiv d₂ r₂ d₃ r₃
          (CStarMatrix.choiMatrix (linearMapTensorEmbed d₂ r₂ d₃ r₃
            (TensorProduct.map S LinearMap.id v))) := by
      refine CStarMatrix.ext fun _ _ ↦ CStarMatrix.ext fun _ _ ↦ CStarMatrix.ext fun _ _ ↦ ?_
      simp [CStarMatrix.choiMatrix_apply]
    have hR : choiTensorShuffleEquiv d₁ r₁ d₃ r₃
        (CStarMatrix.choiMatrix (linearMapTensorEmbed d₁ r₁ d₃ r₃ (u + v))) =
        choiTensorShuffleEquiv d₁ r₁ d₃ r₃
          (CStarMatrix.choiMatrix (linearMapTensorEmbed d₁ r₁ d₃ r₃ u)) +
        choiTensorShuffleEquiv d₁ r₁ d₃ r₃
          (CStarMatrix.choiMatrix (linearMapTensorEmbed d₁ r₁ d₃ r₃ v)) := by
      refine CStarMatrix.ext fun _ _ ↦ CStarMatrix.ext fun _ _ ↦ CStarMatrix.ext fun _ _ ↦ ?_
      simp [CStarMatrix.choiMatrix_apply]
    rw [hL, hu, hv, hR]
    exact CStarMatrix.ext fun _ _ ↦ by simp [CStarMatrix.map_apply]

private lemma exists_lift_choiTensorShuffleEquiv_scptp
    {d₁ r₁ d₃ r₃ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype r₁] [DecidableEq r₁]
    [Fintype d₃] [DecidableEq d₃] [Fintype r₃]
    (z : scptpSubmodule d₁ r₁ ⊗[ℂ] scptpSubmodule d₃ r₃) :
    ∃ N : CStarMatrix (d₃ × r₃) (d₃ × r₃) (channelChoiSystem d₁ r₁),
      N.map (channelChoiSystem d₁ r₁).subtype =
        choiTensorShuffleEquiv d₁ r₁ d₃ r₃
          (CStarMatrix.choiMatrix (scptpTensorEmbed d₁ r₁ d₃ r₃ z).1) := by
  have hmem : ∀ p₃ q₃ : d₃ × r₃,
      choiTensorShuffleEquiv d₁ r₁ d₃ r₃
        (CStarMatrix.choiMatrix (scptpTensorEmbed d₁ r₁ d₃ r₃ z).1) p₃ q₃ ∈
      channelChoiSystem d₁ r₁ := by
    refine TensorProduct.inductionOn (motive := fun w ↦ ∀ p₃ q₃ : d₃ × r₃,
        choiTensorShuffleEquiv d₁ r₁ d₃ r₃
          (CStarMatrix.choiMatrix (scptpTensorEmbed d₁ r₁ d₃ r₃ w).1) p₃ q₃ ∈
        channelChoiSystem d₁ r₁) z ?_ ?_
    · intro x y p₃ q₃
      rw [coe_scptpTensorEmbed_tmul, choiTensorShuffleEquiv_choiMatrix_linearMapTensor]
      exact (channelChoiSystem d₁ r₁).carrier.smul_mem _
        (choiMatrix_mem_channelChoiSystem_of_mem_scptpSubmodule x.2)
    · intro u v hu hv p₃ q₃
      have hadd : choiTensorShuffleEquiv d₁ r₁ d₃ r₃
          (CStarMatrix.choiMatrix (scptpTensorEmbed d₁ r₁ d₃ r₃ (u + v)).1) p₃ q₃ =
          choiTensorShuffleEquiv d₁ r₁ d₃ r₃
            (CStarMatrix.choiMatrix (scptpTensorEmbed d₁ r₁ d₃ r₃ u).1) p₃ q₃ +
          choiTensorShuffleEquiv d₁ r₁ d₃ r₃
            (CStarMatrix.choiMatrix (scptpTensorEmbed d₁ r₁ d₃ r₃ v).1) p₃ q₃ := by
        ext; simp [CStarMatrix.choiMatrix_apply]
      rw [hadd]
      exact add_mem (hu p₃ q₃) (hv p₃ q₃)
  refine ⟨CStarMatrix.ofMatrix fun p₃ q₃ ↦ ⟨_, hmem p₃ q₃⟩, ?_⟩
  exact CStarMatrix.ext fun _ _ ↦ rfl

private lemma choiTensorShuffleEquiv_scptp_map_left
    {d₁ r₁ d₂ r₂ d₃ r₃ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype r₁] [DecidableEq r₁]
    [Nonempty d₁] [Fintype d₂] [DecidableEq d₂] [Fintype r₂] [DecidableEq r₂]
    [Nonempty d₂] [Fintype d₃] [DecidableEq d₃] [Fintype r₃]
    (Γ : scptpSubmodule d₁ r₁ →ₗ[ℂ] scptpSubmodule d₂ r₂)
    (z : scptpSubmodule d₁ r₁ ⊗[ℂ] scptpSubmodule d₃ r₃)
    (N : CStarMatrix (d₃ × r₃) (d₃ × r₃) (channelChoiSystem d₁ r₁))
    (hN : N.map (channelChoiSystem d₁ r₁).subtype =
      choiTensorShuffleEquiv d₁ r₁ d₃ r₃
        (CStarMatrix.choiMatrix (scptpTensorEmbed d₁ r₁ d₃ r₃ z).1)) :
    choiTensorShuffleEquiv d₂ r₂ d₃ r₃
        (CStarMatrix.choiMatrix (scptpTensorEmbed d₂ r₂ d₃ r₃
          (TensorProduct.map Γ LinearMap.id z)).1) =
      (N.map (inducedChoiMap Γ)).map (channelChoiSystem d₂ r₂).subtype := by
  refine TensorProduct.inductionOn (motive := fun w ↦
    ∀ (M : CStarMatrix (d₃ × r₃) (d₃ × r₃) (channelChoiSystem d₁ r₁)),
      M.map (channelChoiSystem d₁ r₁).subtype =
        choiTensorShuffleEquiv d₁ r₁ d₃ r₃
          (CStarMatrix.choiMatrix (scptpTensorEmbed d₁ r₁ d₃ r₃ w).1) →
      choiTensorShuffleEquiv d₂ r₂ d₃ r₃
          (CStarMatrix.choiMatrix (scptpTensorEmbed d₂ r₂ d₃ r₃
            (TensorProduct.map Γ LinearMap.id w)).1) =
        (M.map (inducedChoiMap Γ)).map (channelChoiSystem d₂ r₂).subtype) z ?_ ?_ N hN
  · intro x y M hM
    refine CStarMatrix.ext fun p₃ q₃ ↦ ?_
    have hM_pq : M p₃ q₃ =
        (CStarMatrix.choiMatrix y.1 p₃.1 q₃.1 p₃.2 q₃.2) • scptpChoiEquiv d₁ r₁ x := by
      apply Subtype.ext
      have h1 : (M.map (channelChoiSystem d₁ r₁).subtype) p₃ q₃ =
          choiTensorShuffleEquiv d₁ r₁ d₃ r₃
            (CStarMatrix.choiMatrix (scptpTensorEmbed d₁ r₁ d₃ r₃ (x ⊗ₜ[ℂ] y)).1) p₃ q₃ :=
        congrArg (fun K ↦ K p₃ q₃) hM
      simp only [CStarMatrix.map_apply, OperatorSubsystem.subtype_apply,
        coe_scptpTensorEmbed_tmul, choiTensorShuffleEquiv_choiMatrix_linearMapTensor] at h1
      rw [h1, ← OperatorSubsystem.subtype_apply, map_smul, OperatorSubsystem.subtype_apply,
        coe_scptpChoiEquiv_apply]
    simp only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq, coe_scptpTensorEmbed_tmul,
      choiTensorShuffleEquiv_choiMatrix_linearMapTensor, CStarMatrix.map_apply, hM_pq, map_smul,
      inducedChoiMap_scptpChoiEquiv, OperatorSubsystem.subtype_apply, coe_scptpChoiEquiv_apply]
  · intro u v hu hv M hM
    obtain ⟨Nu, hNu⟩ := exists_lift_choiTensorShuffleEquiv_scptp u
    obtain ⟨Nv, hNv⟩ := exists_lift_choiTensorShuffleEquiv_scptp v
    have hL : choiTensorShuffleEquiv d₂ r₂ d₃ r₃
        (CStarMatrix.choiMatrix (scptpTensorEmbed d₂ r₂ d₃ r₃
          (TensorProduct.map Γ LinearMap.id (u + v))).1) =
        choiTensorShuffleEquiv d₂ r₂ d₃ r₃
          (CStarMatrix.choiMatrix (scptpTensorEmbed d₂ r₂ d₃ r₃
            (TensorProduct.map Γ LinearMap.id u)).1) +
        choiTensorShuffleEquiv d₂ r₂ d₃ r₃
          (CStarMatrix.choiMatrix (scptpTensorEmbed d₂ r₂ d₃ r₃
            (TensorProduct.map Γ LinearMap.id v)).1) := by
      refine CStarMatrix.ext fun _ _ ↦ CStarMatrix.ext fun _ _ ↦ CStarMatrix.ext fun _ _ ↦ ?_
      simp [CStarMatrix.choiMatrix_apply]
    have hR : choiTensorShuffleEquiv d₁ r₁ d₃ r₃
        (CStarMatrix.choiMatrix (scptpTensorEmbed d₁ r₁ d₃ r₃ (u + v)).1) =
        choiTensorShuffleEquiv d₁ r₁ d₃ r₃
          (CStarMatrix.choiMatrix (scptpTensorEmbed d₁ r₁ d₃ r₃ u).1) +
        choiTensorShuffleEquiv d₁ r₁ d₃ r₃
          (CStarMatrix.choiMatrix (scptpTensorEmbed d₁ r₁ d₃ r₃ v).1) := by
      refine CStarMatrix.ext fun _ _ ↦ CStarMatrix.ext fun _ _ ↦ CStarMatrix.ext fun _ _ ↦ ?_
      simp [CStarMatrix.choiMatrix_apply]
    rw [hL, hu Nu hNu, hv Nv hNv]
    refine CStarMatrix.ext fun p₃ q₃ ↦ ?_
    have hM_pq : M p₃ q₃ = Nu p₃ q₃ + Nv p₃ q₃ := by
      apply Subtype.ext
      have h1 : (M.map (channelChoiSystem d₁ r₁).subtype) p₃ q₃ =
          (Nu.map (channelChoiSystem d₁ r₁).subtype) p₃ q₃ +
          (Nv.map (channelChoiSystem d₁ r₁).subtype) p₃ q₃ := by
        rw [hM, hR, hNu, hNv, CStarMatrix.add_apply]
      simp only [CStarMatrix.map_apply] at h1
      simp only [← OperatorSubsystem.subtype_apply, map_add]
      exact h1
    simp only [CStarMatrix.add_apply, CStarMatrix.map_apply, hM_pq, map_add]

/-- Complete-positivity characterization of QSCs: a CPTP-preserving linear map
$\Gamma : SCPTP(d_1, r_1) \to SCPTP(d_2, r_2)$ is a QSC if and only if its induced Choi map
$\widetilde{\Gamma} : S(d_1, r_1) \to S(d_2, r_2)$ is completely positive. -/
theorem isQSC_iff_isCompletelyPositive_inducedChoiMap
    {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype r₁] [DecidableEq r₁]
    [Nonempty d₁] [Fintype d₂] [DecidableEq d₂] [Fintype r₂] [DecidableEq r₂] [Nonempty d₂]
    (Γ : scptpSubmodule d₁ r₁ →ₗ[ℂ] scptpSubmodule d₂ r₂)
    (hTP : ∀ φ : scptpSubmodule d₁ r₁, IsCPTP φ.1 → IsCPTP (Γ φ).1) :
    IsQSC Γ ↔ OperatorSubsystem.IsCompletelyPositive (inducedChoiMap Γ) := by
  rw [isQSC_iff, OperatorSubsystem.isCompletelyPositive_iff]
  refine ⟨fun ⟨_, hamp⟩ k M hM ↦ ?_, fun hcp ↦ ⟨hTP, fun d₃ r₃ _ _ z hz ↦ ?_⟩⟩
  · by_cases hk : k = 0
    · subst hk
      have h0 : (M.map (inducedChoiMap Γ)).map (channelChoiSystem d₂ r₂).subtype = 0 := by
        ext i; exact Fin.elim0 i
      rw [h0]
    · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
      let basisMap : Fin k → Fin k → scptpSubmodule (Fin 1) (Fin k) := fun a b ↦
        ⟨{ toFun := fun X ↦ X 0 0 • CStarMatrix.stdBasis a b
           map_add' := fun X Y ↦ by simp [add_smul]
           map_smul' := fun c X ↦ by simp [smul_smul] }, by
          rw [scptpSubmodule_fin_one_eq_top]; exact Submodule.mem_top⟩
      let z : scptpSubmodule d₁ r₁ ⊗[ℂ] scptpSubmodule (Fin 1) (Fin k) :=
        ∑ a : Fin k, ∑ b : Fin k, ((scptpChoiEquiv d₁ r₁).symm (M a b)) ⊗ₜ[ℂ] basisMap a b
      let eOne : Fin k ≃ Fin 1 × Fin k :=
        { toFun := fun a ↦ (0, a)
          invFun := fun p ↦ p.2
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨i, _⟩ ↦ by rw [Subsingleton.elim i 0] }
      let rReindex :=
        cstarMatrixReindexStarAlgEquiv (A := CStarMatrix d₁ d₁ (CStarMatrix r₁ r₁ ℂ)) eOne
      have hN_z : choiTensorShuffleEquiv d₁ r₁ (Fin 1) (Fin k)
          (CStarMatrix.choiMatrix (scptpTensorEmbed d₁ r₁ (Fin 1) (Fin k) z).1) =
          rReindex (M.map (channelChoiSystem d₁ r₁).subtype) := by
        have hchoi_sum : CStarMatrix.choiMatrix (scptpTensorEmbed d₁ r₁ (Fin 1) (Fin k) z).1 =
            ∑ a : Fin k, ∑ b : Fin k,
              CStarMatrix.choiMatrix (linearMapTensor
                ((scptpChoiEquiv d₁ r₁).symm (M a b)).1 (basisMap a b).1) := by
          ext p q u v
          simp only [z, map_sum, Submodule.coe_sum, coe_scptpTensorEmbed_tmul,
            CStarMatrix.choiMatrix_apply, LinearMap.sum_apply, CStarMatrix.sum_apply]
        refine CStarMatrix.ext fun ⟨i₃, a₃⟩ ⟨j₃, b₃⟩ ↦ CStarMatrix.ext fun i₁ j₁ ↦
          CStarMatrix.ext fun a₁ b₁ ↦ ?_
        rw [hchoi_sum]
        have hsum_entry : (choiTensorShuffleEquiv d₁ r₁ (Fin 1) (Fin k)
            (∑ a : Fin k, ∑ b : Fin k, CStarMatrix.choiMatrix (linearMapTensor
              ((scptpChoiEquiv d₁ r₁).symm (M a b)).1 (basisMap a b).1)))
              (i₃, a₃) (j₃, b₃) i₁ j₁ a₁ b₁ =
            ∑ a : Fin k, ∑ b : Fin k,
              (choiTensorShuffleEquiv d₁ r₁ (Fin 1) (Fin k)
                (CStarMatrix.choiMatrix (linearMapTensor
                  ((scptpChoiEquiv d₁ r₁).symm (M a b)).1 (basisMap a b).1)))
                (i₃, a₃) (j₃, b₃) i₁ j₁ a₁ b₁ := by
          simp only [choiTensorShuffleEquiv_apply, CStarMatrix.sum_apply]
        rw [hsum_entry]
        simp_rw [choiTensorShuffleEquiv_choiMatrix_linearMapTensor]
        have hbasis_entry : ∀ a b : Fin k,
            CStarMatrix.choiMatrix (basisMap a b).1 i₃ j₃ a₃ b₃ =
              if a = a₃ ∧ b = b₃ then 1 else 0 := fun a b ↦ by
          rw [Subsingleton.elim i₃ 0, Subsingleton.elim j₃ 0, CStarMatrix.choiMatrix_apply]
          change (CStarMatrix.stdBasis (0 : Fin 1) (0 : Fin 1) 0 0 •
            CStarMatrix.stdBasis a b) a₃ b₃ = _
          simp [CStarMatrix.stdBasis_apply]
        simp only [CStarMatrix.smul_apply, smul_eq_mul, hbasis_entry,
          choiMatrix_scptpChoiEquiv_symm]
        rw [Finset.sum_eq_single a₃]
        · rw [Finset.sum_eq_single b₃]
          · simp [rReindex, cstarMatrixReindexStarAlgEquiv_apply, eOne]
          · intro b _ hb; simp [hb]
          · intro hb; exact False.elim (hb (Finset.mem_univ b₃))
        · intro a _ ha
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          simp [ha]
        · intro ha; exact False.elim (ha (Finset.mem_univ a₃))
      have hz_cp : IsLinearMapCP (scptpTensorEmbed d₁ r₁ (Fin 1) (Fin k) z).1 := by
        rw [isLinearMapCP_iff_choiMatrix_nonneg, ← choiTensorShuffleEquiv_nonneg_iff, hN_z]
        exact (cstarMatrixReindexStarAlgEquiv_nonneg_iff eOne _).mpr hM
      have hGz_cp : IsLinearMapCP
          (scptpTensorEmbed d₂ r₂ (Fin 1) (Fin k) (TensorProduct.map Γ LinearMap.id z)).1 :=
        hamp 1 k Nat.one_pos hk_pos z hz_cp
      have hGz_pos : 0 ≤ choiTensorShuffleEquiv d₂ r₂ (Fin 1) (Fin k)
          (CStarMatrix.choiMatrix
            (scptpTensorEmbed d₂ r₂ (Fin 1) (Fin k) (TensorProduct.map Γ LinearMap.id z)).1) :=
        (choiTensorShuffleEquiv_nonneg_iff _).mpr
          ((isLinearMapCP_iff_choiMatrix_nonneg _).mp hGz_cp)
      let N : CStarMatrix (Fin 1 × Fin k) (Fin 1 × Fin k) (channelChoiSystem d₁ r₁) :=
        CStarMatrix.ofMatrix fun p q ↦ M p.2 q.2
      have hN_map : N.map (channelChoiSystem d₁ r₁).subtype =
          choiTensorShuffleEquiv d₁ r₁ (Fin 1) (Fin k)
            (CStarMatrix.choiMatrix (scptpTensorEmbed d₁ r₁ (Fin 1) (Fin k) z).1) := by
        rw [hN_z]
        exact CStarMatrix.ext fun ⟨_, _⟩ ⟨_, _⟩ ↦ rfl
      rw [choiTensorShuffleEquiv_scptp_map_left Γ z N hN_map] at hGz_pos
      let rReindex₂ :=
        cstarMatrixReindexStarAlgEquiv (A := CStarMatrix d₂ d₂ (CStarMatrix r₂ r₂ ℂ)) eOne
      have hN₂ : (N.map (inducedChoiMap Γ)).map (channelChoiSystem d₂ r₂).subtype =
          rReindex₂ ((M.map (inducedChoiMap Γ)).map (channelChoiSystem d₂ r₂).subtype) :=
        CStarMatrix.ext fun ⟨_, _⟩ ⟨_, _⟩ ↦ rfl
      rw [hN₂] at hGz_pos
      exact (cstarMatrixReindexStarAlgEquiv_nonneg_iff eOne _).mp hGz_pos
  · obtain ⟨N, hN⟩ := exists_lift_choiTensorShuffleEquiv_scptp z
    have hN_pos : 0 ≤ N.map (channelChoiSystem d₁ r₁).subtype := by
      rw [hN, choiTensorShuffleEquiv_nonneg_iff]
      exact (isLinearMapCP_iff_choiMatrix_nonneg _).mp hz
    have hGN_pos : 0 ≤ (N.map (inducedChoiMap Γ)).map (channelChoiSystem d₂ r₂).subtype := by
      let e : (Fin d₃ × Fin r₃) ≃ Fin (Fintype.card (Fin d₃ × Fin r₃)) := Fintype.equivFin _
      let rE :=
        cstarMatrixReindexStarAlgEquiv (A := CStarMatrix d₁ d₁ (CStarMatrix r₁ r₁ ℂ)) e
      let rE₂ :=
        cstarMatrixReindexStarAlgEquiv (A := CStarMatrix d₂ d₂ (CStarMatrix r₂ r₂ ℂ)) e
      let Ne : CStarMatrix (Fin (Fintype.card (Fin d₃ × Fin r₃)))
          (Fin (Fintype.card (Fin d₃ × Fin r₃))) (channelChoiSystem d₁ r₁) :=
        CStarMatrix.ofMatrix fun i j ↦ N (e.symm i) (e.symm j)
      have hNe_map : Ne.map (channelChoiSystem d₁ r₁).subtype =
          rE (N.map (channelChoiSystem d₁ r₁).subtype) :=
        CStarMatrix.ext fun _ _ ↦ rfl
      have hNe_pos : 0 ≤ Ne.map (channelChoiSystem d₁ r₁).subtype := by
        rw [hNe_map]
        exact (cstarMatrixReindexStarAlgEquiv_nonneg_iff e _).mpr hN_pos
      have hcp_Ne := hcp (Fintype.card (Fin d₃ × Fin r₃)) Ne hNe_pos
      have hNe₂_map : (Ne.map (inducedChoiMap Γ)).map (channelChoiSystem d₂ r₂).subtype =
          rE₂ ((N.map (inducedChoiMap Γ)).map (channelChoiSystem d₂ r₂).subtype) :=
        CStarMatrix.ext fun _ _ ↦ rfl
      rw [hNe₂_map] at hcp_Ne
      exact (cstarMatrixReindexStarAlgEquiv_nonneg_iff e _).mp hcp_Ne
    rw [isLinearMapCP_iff_choiMatrix_nonneg, ← choiTensorShuffleEquiv_nonneg_iff,
      choiTensorShuffleEquiv_scptp_map_left Γ z N hN]
    exact hGN_pos

/-- Ambient Choi-picture characterization of quantum superchannels: a linear map
$S : \mathcal{L}(M_{d_1}, M_{r_1}) \to \mathcal{L}(M_{d_2}, M_{r_2})$ is a quantum superchannel
if and only if its Choi lift $\widetilde{S} : M_{d_1}(M_{r_1}) \to M_{d_2}(M_{r_2})$ is
completely positive and $S$ preserves trace-preserving maps. -/
theorem isQuantumSuperchannel_iff_choiLift_cp_and_tp
    {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype r₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype r₂]
    (S : (CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) →ₗ[ℂ]
      (CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ)) :
    IsQuantumSuperchannel S ↔
      IsLinearMapCP (choiLift d₁ r₁ d₂ r₂ S) ∧
        (∀ φ, QuantumInformation.IsTracePreserving φ →
          QuantumInformation.IsTracePreserving (S φ)) := by
  rw [isQuantumSuperchannel_iff]
  refine ⟨fun ⟨_, hccp, htp⟩ ↦ ⟨(isLinearMapCP_iff _).mpr fun k M hM ↦ ?_, htp⟩,
    fun ⟨hcp, htp⟩ ↦ ⟨fun φ hφ ↦ ?_, fun d₃ r₃ _ _ Φ hΦ ↦ ?_, htp⟩⟩
  · by_cases hk : k = 0
    · subst hk
      have h0 : M.map (choiLift d₁ r₁ d₂ r₂ S) = 0 := by ext i; exact Fin.elim0 i
      rw [h0]
    · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
      let basisMap : Fin k → Fin k →
          (CStarMatrix (Fin 1) (Fin 1) ℂ →ₗ[ℂ] CStarMatrix (Fin k) (Fin k) ℂ) := fun a b ↦
        { toFun := fun X ↦ X 0 0 • CStarMatrix.stdBasis a b
          map_add' := fun X Y ↦ by simp [add_smul]
          map_smul' := fun c X ↦ by simp [smul_smul] }
      let Φ : (CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) ⊗[ℂ]
          (CStarMatrix (Fin 1) (Fin 1) ℂ →ₗ[ℂ] CStarMatrix (Fin k) (Fin k) ℂ) :=
        ∑ a : Fin k, ∑ b : Fin k,
          ((CStarMatrix.choiEquiv (n := d₁) (A := CStarMatrix r₁ r₁ ℂ)).symm (M a b)) ⊗ₜ[ℂ]
            basisMap a b
      let eOne : Fin k ≃ Fin 1 × Fin k :=
        { toFun := fun a ↦ (0, a)
          invFun := fun p ↦ p.2
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨i, _⟩ ↦ by rw [Subsingleton.elim i 0] }
      let rReindex :=
        cstarMatrixReindexStarAlgEquiv (A := CStarMatrix d₁ d₁ (CStarMatrix r₁ r₁ ℂ)) eOne
      have hM_Φ : choiTensorShuffleEquiv d₁ r₁ (Fin 1) (Fin k)
          (CStarMatrix.choiMatrix (linearMapTensorEmbed d₁ r₁ (Fin 1) (Fin k) Φ)) =
          rReindex M := by
        have hchoi_sum : CStarMatrix.choiMatrix (linearMapTensorEmbed d₁ r₁ (Fin 1) (Fin k) Φ) =
            ∑ a : Fin k, ∑ b : Fin k,
              CStarMatrix.choiMatrix (linearMapTensor
                ((CStarMatrix.choiEquiv (n := d₁) (A := CStarMatrix r₁ r₁ ℂ)).symm (M a b))
                (basisMap a b)) := by
          ext p q u v
          simp only [Φ, map_sum, linearMapTensorEmbed_tmul, CStarMatrix.choiMatrix_apply,
            LinearMap.sum_apply, CStarMatrix.sum_apply]
        refine CStarMatrix.ext fun ⟨i₃, a₃⟩ ⟨j₃, b₃⟩ ↦ CStarMatrix.ext fun i₁ j₁ ↦
          CStarMatrix.ext fun a₁ b₁ ↦ ?_
        rw [hchoi_sum]
        have hsum_entry : (choiTensorShuffleEquiv d₁ r₁ (Fin 1) (Fin k)
            (∑ a : Fin k, ∑ b : Fin k, CStarMatrix.choiMatrix (linearMapTensor
              ((CStarMatrix.choiEquiv (n := d₁) (A := CStarMatrix r₁ r₁ ℂ)).symm (M a b))
              (basisMap a b)))) (i₃, a₃) (j₃, b₃) i₁ j₁ a₁ b₁ =
            ∑ a : Fin k, ∑ b : Fin k,
              (choiTensorShuffleEquiv d₁ r₁ (Fin 1) (Fin k)
                (CStarMatrix.choiMatrix (linearMapTensor
                  ((CStarMatrix.choiEquiv (n := d₁) (A := CStarMatrix r₁ r₁ ℂ)).symm (M a b))
                  (basisMap a b)))) (i₃, a₃) (j₃, b₃) i₁ j₁ a₁ b₁ := by
          simp only [choiTensorShuffleEquiv_apply, CStarMatrix.sum_apply]
        rw [hsum_entry]
        simp_rw [choiTensorShuffleEquiv_choiMatrix_linearMapTensor]
        have hbasis_entry : ∀ a b : Fin k,
            CStarMatrix.choiMatrix (basisMap a b) i₃ j₃ a₃ b₃ =
              if a = a₃ ∧ b = b₃ then 1 else 0 := fun a b ↦ by
          rw [Subsingleton.elim i₃ 0, Subsingleton.elim j₃ 0, CStarMatrix.choiMatrix_apply]
          change (CStarMatrix.stdBasis (0 : Fin 1) (0 : Fin 1) 0 0 •
            CStarMatrix.stdBasis a b) a₃ b₃ = _
          simp [CStarMatrix.stdBasis_apply]
        have hchoi_symm : ∀ a b : Fin k,
            CStarMatrix.choiMatrix
              ((CStarMatrix.choiEquiv (n := d₁) (A := CStarMatrix r₁ r₁ ℂ)).symm (M a b)) =
              M a b := fun a b ↦
          (CStarMatrix.choiEquiv (n := d₁) (A := CStarMatrix r₁ r₁ ℂ)).apply_symm_apply (M a b)
        simp only [CStarMatrix.smul_apply, smul_eq_mul, hbasis_entry, hchoi_symm]
        rw [Finset.sum_eq_single a₃]
        · rw [Finset.sum_eq_single b₃]
          · simp [rReindex, cstarMatrixReindexStarAlgEquiv_apply, eOne]
          · intro b _ hb; simp [hb]
          · intro hb; exact False.elim (hb (Finset.mem_univ b₃))
        · intro a _ ha
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          simp [ha]
        · intro ha; exact False.elim (ha (Finset.mem_univ a₃))
      have hΦ_cp : IsLinearMapCP (linearMapTensorEmbed d₁ r₁ (Fin 1) (Fin k) Φ) := by
        rw [isLinearMapCP_iff_choiMatrix_nonneg, ← choiTensorShuffleEquiv_nonneg_iff, hM_Φ]
        exact (cstarMatrixReindexStarAlgEquiv_nonneg_iff eOne M).mpr hM
      have hSΦ_pos : 0 ≤ (choiTensorShuffleEquiv d₁ r₁ (Fin 1) (Fin k)
          (CStarMatrix.choiMatrix (linearMapTensorEmbed d₁ r₁ (Fin 1) (Fin k) Φ))).map
            (choiLift d₁ r₁ d₂ r₂ S) := by
        rw [← choiTensorShuffleEquiv_linearMapTensorEmbed_map_left,
          choiTensorShuffleEquiv_nonneg_iff]
        exact (isLinearMapCP_iff_choiMatrix_nonneg _).mp (hccp 1 k Nat.one_pos hk_pos Φ hΦ_cp)
      rw [hM_Φ] at hSΦ_pos
      let rReindex₂ :=
        cstarMatrixReindexStarAlgEquiv (A := CStarMatrix d₂ d₂ (CStarMatrix r₂ r₂ ℂ)) eOne
      have hmap_r : (rReindex M).map (choiLift d₁ r₁ d₂ r₂ S) =
          rReindex₂ (M.map (choiLift d₁ r₁ d₂ r₂ S)) :=
        CStarMatrix.ext fun ⟨_, _⟩ ⟨_, _⟩ ↦ rfl
      rw [hmap_r] at hSΦ_pos
      exact (cstarMatrixReindexStarAlgEquiv_nonneg_iff eOne _).mp hSΦ_pos
  · rw [isLinearMapCP_iff_choiMatrix_nonneg, ← choiLift_apply]
    exact hcp.map_nonneg ((isLinearMapCP_iff_choiMatrix_nonneg φ).mp hφ)
  · rw [isLinearMapCP_iff_choiMatrix_nonneg, ← choiTensorShuffleEquiv_nonneg_iff,
      choiTensorShuffleEquiv_linearMapTensorEmbed_map_left]
    let e : (Fin d₃ × Fin r₃) ≃ Fin (Fintype.card (Fin d₃ × Fin r₃)) := Fintype.equivFin _
    let rE :=
      cstarMatrixReindexStarAlgEquiv (A := CStarMatrix d₁ d₁ (CStarMatrix r₁ r₁ ℂ)) e
    let rE₂ :=
      cstarMatrixReindexStarAlgEquiv (A := CStarMatrix d₂ d₂ (CStarMatrix r₂ r₂ ℂ)) e
    have hM_pos : 0 ≤ rE (choiTensorShuffleEquiv d₁ r₁ (Fin d₃) (Fin r₃)
        (CStarMatrix.choiMatrix (linearMapTensorEmbed d₁ r₁ (Fin d₃) (Fin r₃) Φ))) :=
      (cstarMatrixReindexStarAlgEquiv_nonneg_iff e _).mpr
        ((choiTensorShuffleEquiv_nonneg_iff _).mpr
          ((isLinearMapCP_iff_choiMatrix_nonneg _).mp hΦ))
    have hcp_res := (isLinearMapCP_iff _).mp hcp (Fintype.card (Fin d₃ × Fin r₃)) _ hM_pos
    have hcomm : (rE (choiTensorShuffleEquiv d₁ r₁ (Fin d₃) (Fin r₃)
        (CStarMatrix.choiMatrix (linearMapTensorEmbed d₁ r₁ (Fin d₃) (Fin r₃) Φ)))).map
          (choiLift d₁ r₁ d₂ r₂ S) =
        rE₂ ((choiTensorShuffleEquiv d₁ r₁ (Fin d₃) (Fin r₃)
          (CStarMatrix.choiMatrix (linearMapTensorEmbed d₁ r₁ (Fin d₃) (Fin r₃) Φ))).map
            (choiLift d₁ r₁ d₂ r₂ S)) :=
      CStarMatrix.ext fun _ _ ↦ rfl
    rw [hcomm] at hcp_res
    exact (cstarMatrixReindexStarAlgEquiv_nonneg_iff e _).mp hcp_res

end InducedChoiAndQSC

/-! ### Trace-Scaling Preservation and Tensor Products of QSCs -/

section TraceScalingAndTensorQSC

/-- Every element $\phi \in SCPTP(d, r)$ scales traces uniformly: there exists $c \in \mathbb{C}$
such that $\mathrm{Tr}(\phi(X)) = c\,\mathrm{Tr}(X)$ for all $X \in M_d(\mathbb{C})$. -/
theorem exists_trace_scale_of_mem_scptpSubmodule
    {d r : Type*} [Fintype d] [Fintype r]
    {φ : CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix r r ℂ}
    (hφ : φ ∈ scptpSubmodule d r) :
    ∃ c : ℂ, ∀ X : CStarMatrix d d ℂ,
      CStarMatrix.trace (φ X) = c * CStarMatrix.trace X := by
  rw [scptpSubmodule_def d r] at hφ
  refine Submodule.span_induction
    (fun ψ hψ ↦ ⟨1, fun X ↦ by
      simp [((QuantumInformation.isTracePreserving_iff ψ).mp ((isCPTP_iff ψ).mp hψ).2) X]⟩)
    ⟨0, fun X ↦ by simp⟩ ?_ ?_ hφ
  · rintro _ _ _ _ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
    exact ⟨c₁ + c₂, fun X ↦ by simp [hc₁ X, hc₂ X, add_mul]⟩
  · rintro a _ _ ⟨c, hc⟩
    exact ⟨a * c, fun X ↦ by simp [hc X, mul_assoc]⟩

/-- Any CPTP-preserving linear map $\Gamma : SCPTP(d_1, r_1) \to SCPTP(d_2, r_2)$ (in particular
any QSC) preserves the trace-scaling factor $c$ of every $\phi \in SCPTP(d_1, r_1)$. -/
theorem qsc_preserves_trace_scale
    {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [Fintype r₁] [Fintype d₂] [Fintype r₂] [Nonempty d₁]
    {Γ : scptpSubmodule d₁ r₁ →ₗ[ℂ] scptpSubmodule d₂ r₂}
    (hTP : ∀ ψ : scptpSubmodule d₁ r₁, IsCPTP ψ.1 → IsCPTP (Γ ψ).1)
    (φ : scptpSubmodule d₁ r₁) {c : ℂ}
    (hc : ∀ X : CStarMatrix d₁ d₁ ℂ, CStarMatrix.trace (φ.1 X) = c * CStarMatrix.trace X) :
    ∀ Y : CStarMatrix d₂ d₂ ℂ,
      CStarMatrix.trace ((Γ φ).1 Y) = c * CStarMatrix.trace Y := by
  classical
  have hrel : ∀ (ψ : CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ),
      ψ ∈ Submodule.span ℂ { χ | IsCPTP χ } →
      ∀ (hψ : ψ ∈ scptpSubmodule d₁ r₁) (Y : CStarMatrix d₂ d₂ ℂ),
        (Fintype.card d₁ : ℂ) * CStarMatrix.trace ((Γ ⟨ψ, hψ⟩).1 Y) =
          CStarMatrix.trace (ψ 1) * CStarMatrix.trace Y := by
    intro ψ hspan
    refine Submodule.span_induction (fun χ hχ hχm Y ↦ ?_) (fun h0 Y ↦ ?_)
      (fun u v _ _ hu hv huv Y ↦ ?_) (fun a u _ hu hau Y ↦ ?_) hspan
    · have hχ_tp := (QuantumInformation.isTracePreserving_iff χ).mp ((isCPTP_iff χ).mp hχ).2
      have hΓχ_tp :=
        (QuantumInformation.isTracePreserving_iff _).mp ((isCPTP_iff _).mp (hTP ⟨χ, hχm⟩ hχ)).2
      rw [hχ_tp 1, CStarMatrix.trace_one, hΓχ_tp Y]
    · have hsub0 : (⟨0, h0⟩ : scptpSubmodule d₁ r₁) = 0 := rfl
      rw [hsub0, map_zero]
      simp
    · have hum : u ∈ scptpSubmodule d₁ r₁ := (mem_scptpSubmodule_iff d₁ r₁).mpr ‹_›
      have hvm : v ∈ scptpSubmodule d₁ r₁ := (mem_scptpSubmodule_iff d₁ r₁).mpr ‹_›
      have hsub : (⟨u + v, huv⟩ : scptpSubmodule d₁ r₁) = ⟨u, hum⟩ + ⟨v, hvm⟩ := rfl
      rw [hsub, map_add, Submodule.coe_add, LinearMap.add_apply, LinearMap.add_apply,
        CStarMatrix.trace_add, CStarMatrix.trace_add, mul_add, hu hum Y, hv hvm Y, add_mul]
    · have hum : u ∈ scptpSubmodule d₁ r₁ := (mem_scptpSubmodule_iff d₁ r₁).mpr ‹_›
      have hsub : (⟨a • u, hau⟩ : scptpSubmodule d₁ r₁) = a • ⟨u, hum⟩ := rfl
      rw [hsub, map_smul, Submodule.coe_smul, LinearMap.smul_apply, LinearMap.smul_apply,
        CStarMatrix.trace_smul, CStarMatrix.trace_smul, smul_eq_mul, smul_eq_mul,
        mul_left_comm (Fintype.card d₁ : ℂ) a, hu hum Y, mul_assoc]
  intro Y
  have h1 := hrel φ.1 ((mem_scptpSubmodule_iff d₁ r₁).mp φ.2) φ.2 Y
  have hc1 := hc 1
  rw [CStarMatrix.trace_one] at hc1
  rw [hc1] at h1
  have hd₁_ne : (Fintype.card d₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ hd₁_ne
  linear_combination h1

private lemma scptpTensorEmbed_comm_apply
    {a₁ b₁ a₂ b₂ : Type*} [Fintype a₁] [DecidableEq a₁] [Fintype b₁]
    [Fintype a₂] [DecidableEq a₂] [Fintype b₂]
    (u : scptpSubmodule a₁ b₁ ⊗[ℂ] scptpSubmodule a₂ b₂)
    (X : CStarMatrix (a₂ × a₁) (a₂ × a₁) ℂ) (p : b₂ × b₁) (q : b₂ × b₁) :
    (scptpTensorEmbed a₂ b₂ a₁ b₁ (TensorProduct.comm ℂ _ _ u)).1 X p q =
      (scptpTensorEmbed a₁ b₁ a₂ b₂ u).1
        (CStarMatrix.ofMatrix fun s t ↦ X (s.2, s.1) (t.2, t.1)) (p.2, p.1) (q.2, q.1) := by
  refine TensorProduct.inductionOn (motive := fun w ↦ ∀ X p q,
      (scptpTensorEmbed a₂ b₂ a₁ b₁ (TensorProduct.comm ℂ _ _ w)).1 X p q =
        (scptpTensorEmbed a₁ b₁ a₂ b₂ w).1
          (CStarMatrix.ofMatrix fun s t ↦ X (s.2, s.1) (t.2, t.1)) (p.2, p.1) (q.2, q.1))
    u ?_ ?_ X p q
  · intro x y X ⟨p₂, p₁⟩ ⟨q₂, q₁⟩
    simp only [TensorProduct.comm_tmul, coe_scptpTensorEmbed_tmul, linearMapTensor_apply,
      CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul, cstarKronecker_apply]
    conv_lhs => arg 2; ext i₂; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    conv_lhs => arg 2; ext i₂; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
      Finset.sum_congr rfl fun j₂ _ ↦ by
        rw [show CStarMatrix.ofMatrix (fun s t ↦ X (s.2, s.1) (t.2, t.1)) (i₁, i₂) (j₁, j₂) =
          X (i₂, i₁) (j₂, j₁) from rfl]
        ring
  · intro u₁ u₂ hu₁ hu₂ X p q
    simp only [map_add, Submodule.coe_add, LinearMap.add_apply, CStarMatrix.add_apply, hu₁, hu₂]

/-- Tensor products of QSCs preserve embedded CPTP maps: $\Gamma_1 \otimes \Gamma_2$ maps every
element in $SCPTP(d_1, r_1) \otimes SCPTP(d_3, r_3)$ whose embedded map is CPTP to an element
whose embedded map is CPTP. -/
theorem tensor_qsc_preserves_cptp
    {d₁ r₁ d₂ r₂ d₃ r₃ d₄ r₄ : Type*}
    [Fintype d₁] [DecidableEq d₁] [Fintype r₁] [Nonempty d₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype r₂] [Nonempty d₂]
    [Fintype d₃] [DecidableEq d₃] [Fintype r₃] [Nonempty d₃]
    [Fintype d₄] [DecidableEq d₄] [Fintype r₄] [Nonempty d₄]
    {Γ₁ : scptpSubmodule d₁ r₁ →ₗ[ℂ] scptpSubmodule d₂ r₂}
    {Γ₂ : scptpSubmodule d₃ r₃ →ₗ[ℂ] scptpSubmodule d₄ r₄}
    (hΓ₁ : IsQSC Γ₁) (hΓ₂ : IsQSC Γ₂)
    (z : scptpSubmodule d₁ r₁ ⊗[ℂ] scptpSubmodule d₃ r₃)
    (hz : IsCPTP (scptpTensorEmbed d₁ r₁ d₃ r₃ z).1) :
    IsCPTP (scptpTensorEmbed d₂ r₂ d₄ r₄ (TensorProduct.map Γ₁ Γ₂ z)).1 := by
  classical
  have hΓ₁_tp := ((isQSC_iff Γ₁).mp hΓ₁).1
  have hΓ₂_tp := ((isQSC_iff Γ₂).mp hΓ₂).1
  have hcp₁ : OperatorSubsystem.IsCompletelyPositive (inducedChoiMap Γ₁) :=
    (isQSC_iff_isCompletelyPositive_inducedChoiMap Γ₁ hΓ₁_tp).mp hΓ₁
  have hcp₂ : OperatorSubsystem.IsCompletelyPositive (inducedChoiMap Γ₂) :=
    (isQSC_iff_isCompletelyPositive_inducedChoiMap Γ₂ hΓ₂_tp).mp hΓ₂
  obtain ⟨hz_cp, hz_tp⟩ := (isCPTP_iff _).mp hz
  have hleft_cp : ∀ w : scptpSubmodule d₁ r₁ ⊗[ℂ] scptpSubmodule d₃ r₃,
      IsLinearMapCP (scptpTensorEmbed d₁ r₁ d₃ r₃ w).1 →
        IsLinearMapCP
          (scptpTensorEmbed d₂ r₂ d₃ r₃ (TensorProduct.map Γ₁ LinearMap.id w)).1 := by
    intro w hw
    obtain ⟨N, hN⟩ := exists_lift_choiTensorShuffleEquiv_scptp w
    have hN_pos : 0 ≤ N.map (channelChoiSystem d₁ r₁).subtype := by
      rw [hN, choiTensorShuffleEquiv_nonneg_iff]
      exact (isLinearMapCP_iff_choiMatrix_nonneg _).mp hw
    have hGN_pos : 0 ≤ (N.map (inducedChoiMap Γ₁)).map (channelChoiSystem d₂ r₂).subtype :=
      hcp₁.map_cstarMatrix_nonneg N hN_pos
    rw [isLinearMapCP_iff_choiMatrix_nonneg, ← choiTensorShuffleEquiv_nonneg_iff,
      choiTensorShuffleEquiv_scptp_map_left Γ₁ w N hN]
    exact hGN_pos
  let swapEmbed₁ : scptpSubmodule d₂ r₂ ⊗[ℂ] scptpSubmodule d₃ r₃ ≃ₗ[ℂ]
      scptpSubmodule d₃ r₃ ⊗[ℂ] scptpSubmodule d₂ r₂ := TensorProduct.comm ℂ _ _
  let swapEmbed₂ : scptpSubmodule d₂ r₂ ⊗[ℂ] scptpSubmodule d₄ r₄ ≃ₗ[ℂ]
      scptpSubmodule d₄ r₄ ⊗[ℂ] scptpSubmodule d₂ r₂ := TensorProduct.comm ℂ _ _
  let prodSwap₂₃ := cstarMatrixReindexStarAlgEquiv (A := ℂ) (Equiv.prodComm d₂ d₃)
  let prodSwap₂₄ := cstarMatrixReindexStarAlgEquiv (A := ℂ) (Equiv.prodComm r₂ r₄)
  let prodSwap₂₃' := cstarMatrixReindexStarAlgEquiv (A := ℂ) (Equiv.prodComm r₂ r₃)
  let prodSwap₂₄' := cstarMatrixReindexStarAlgEquiv (A := ℂ) (Equiv.prodComm d₂ d₄)
  have hright_cp : ∀ w : scptpSubmodule d₂ r₂ ⊗[ℂ] scptpSubmodule d₃ r₃,
      IsLinearMapCP (scptpTensorEmbed d₂ r₂ d₃ r₃ w).1 →
        IsLinearMapCP
          (scptpTensorEmbed d₂ r₂ d₄ r₄ (TensorProduct.map LinearMap.id Γ₂ w)).1 := by
    intro w hw
    have hw_swap : IsLinearMapCP (scptpTensorEmbed d₃ r₃ d₂ r₂ (swapEmbed₁ w)).1 := by
      rw [isLinearMapCP_iff] at hw ⊢
      intro k M hM
      let M' : CStarMatrix (Fin k) (Fin k) (CStarMatrix (d₂ × d₃) (d₂ × d₃) ℂ) :=
        M.map prodSwap₂₃.symm
      have hM' : 0 ≤ M' :=
        _root_.map_nonneg (CStarMatrix.mapₙₐ (n := Fin k) prodSwap₂₃.symm.toNonUnitalStarAlgHom) hM
      have hpos := hw k M' hM'
      let f' := CStarMatrix.mapₙₐ (n := Fin k) prodSwap₂₃'.toNonUnitalStarAlgHom
      have heq : M.map (scptpTensorEmbed d₃ r₃ d₂ r₂ (swapEmbed₁ w)).1 =
          f' (M'.map (scptpTensorEmbed d₂ r₂ d₃ r₃ w).1) :=
        CStarMatrix.ext fun i j ↦ CStarMatrix.ext fun ⟨p₃, p₂⟩ ⟨q₃, q₂⟩ ↦ by
          change (scptpTensorEmbed d₃ r₃ d₂ r₂ (swapEmbed₁ w)).1 (M i j) (p₃, p₂) (q₃, q₂) =
            (scptpTensorEmbed d₂ r₂ d₃ r₃ w).1
              (CStarMatrix.ofMatrix fun s t ↦ M i j (s.2, s.1) (t.2, t.1)) (p₂, p₃) (q₂, q₃)
          exact scptpTensorEmbed_comm_apply w (M i j) (p₃, p₂) (q₃, q₂)
      rw [heq]
      exact _root_.map_nonneg f' hpos
    obtain ⟨N, hN⟩ := exists_lift_choiTensorShuffleEquiv_scptp (swapEmbed₁ w)
    have hN_pos : 0 ≤ N.map (channelChoiSystem d₃ r₃).subtype := by
      rw [hN, choiTensorShuffleEquiv_nonneg_iff]
      exact (isLinearMapCP_iff_choiMatrix_nonneg _).mp hw_swap
    have hGN_pos : 0 ≤ (N.map (inducedChoiMap Γ₂)).map (channelChoiSystem d₄ r₄).subtype :=
      hcp₂.map_cstarMatrix_nonneg N hN_pos
    have hGswap_cp : IsLinearMapCP
        (scptpTensorEmbed d₄ r₄ d₂ r₂
          (TensorProduct.map Γ₂ LinearMap.id (swapEmbed₁ w))).1 := by
      rw [isLinearMapCP_iff_choiMatrix_nonneg, ← choiTensorShuffleEquiv_nonneg_iff,
        choiTensorShuffleEquiv_scptp_map_left Γ₂ (swapEmbed₁ w) N hN]
      exact hGN_pos
    have hcomm_eq : swapEmbed₂ (TensorProduct.map LinearMap.id Γ₂ w) =
        TensorProduct.map Γ₂ LinearMap.id (swapEmbed₁ w) := by
      refine TensorProduct.inductionOn w
        (fun _ _ ↦ rfl) (fun u₁ u₂ hu₁ hu₂ ↦ by simp only [map_add, hu₁, hu₂])
    rw [← hcomm_eq] at hGswap_cp
    rw [isLinearMapCP_iff] at hGswap_cp ⊢
    intro k M hM
    let M' : CStarMatrix (Fin k) (Fin k) (CStarMatrix (d₄ × d₂) (d₄ × d₂) ℂ) :=
      M.map prodSwap₂₄'
    have hM' : 0 ≤ M' :=
      _root_.map_nonneg (CStarMatrix.mapₙₐ prodSwap₂₄'.toNonUnitalStarAlgHom) hM
    have hpos := hGswap_cp k M' hM'
    let f' := CStarMatrix.mapₙₐ (n := Fin k) prodSwap₂₄.symm.toNonUnitalStarAlgHom
    have heq : M.map (scptpTensorEmbed d₂ r₂ d₄ r₄ (TensorProduct.map LinearMap.id Γ₂ w)).1 =
        f' (M'.map (scptpTensorEmbed d₄ r₄ d₂ r₂
          (swapEmbed₂ (TensorProduct.map LinearMap.id Γ₂ w))).1) :=
      CStarMatrix.ext fun i j ↦ CStarMatrix.ext fun ⟨p₂, p₄⟩ ⟨q₂, q₄⟩ ↦ by
        change (scptpTensorEmbed d₂ r₂ d₄ r₄ (TensorProduct.map LinearMap.id Γ₂ w)).1
            (M i j) (p₂, p₄) (q₂, q₄) =
          (scptpTensorEmbed d₄ r₄ d₂ r₂
            (swapEmbed₂ (TensorProduct.map LinearMap.id Γ₂ w))).1
            (CStarMatrix.ofMatrix fun s t ↦ M i j (s.2, s.1) (t.2, t.1)) (p₄, p₂) (q₄, q₂)
        have hrel := scptpTensorEmbed_comm_apply (TensorProduct.map LinearMap.id Γ₂ w)
          (CStarMatrix.ofMatrix fun s t : d₄ × d₂ ↦ M i j (s.2, s.1) (t.2, t.1)) (p₄, p₂) (q₄, q₂)
        have hmat : (CStarMatrix.ofMatrix fun s t : d₂ × d₄ ↦
            (CStarMatrix.ofMatrix fun s' t' : d₄ × d₂ ↦ M i j (s'.2, s'.1) (t'.2, t'.1))
              (s.2, s.1) (t.2, t.1)) = M i j :=
          CStarMatrix.ext fun ⟨_, _⟩ ⟨_, _⟩ ↦ rfl
        rw [hmat] at hrel
        exact hrel.symm
    rw [heq]
    exact _root_.map_nonneg f' hpos
  have hcomp : TensorProduct.map Γ₁ Γ₂ z =
      TensorProduct.map LinearMap.id Γ₂ (TensorProduct.map Γ₁ LinearMap.id z) := by
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id]
  rw [isCPTP_iff]
  refine ⟨?_, ?_⟩
  · rw [hcomp]
    exact hright_cp _ (hleft_cp z hz_cp)
  · rw [QuantumInformation.isTracePreserving_iff] at hz_tp ⊢
    have htr_scale : ∀ w : scptpSubmodule d₁ r₁ ⊗[ℂ] scptpSubmodule d₃ r₃,
        ∀ Y : CStarMatrix (d₂ × d₄) (d₂ × d₄) ℂ,
          (Fintype.card (d₁ × d₃) : ℂ) *
            CStarMatrix.trace ((scptpTensorEmbed d₂ r₂ d₄ r₄
              (TensorProduct.map Γ₁ Γ₂ w)).1 Y) =
          CStarMatrix.trace ((scptpTensorEmbed d₁ r₁ d₃ r₃ w).1 1) * CStarMatrix.trace Y := by
      intro w
      refine TensorProduct.inductionOn (motive := fun u ↦ ∀ Y,
          (Fintype.card (d₁ × d₃) : ℂ) *
            CStarMatrix.trace ((scptpTensorEmbed d₂ r₂ d₄ r₄
              (TensorProduct.map Γ₁ Γ₂ u)).1 Y) =
          CStarMatrix.trace ((scptpTensorEmbed d₁ r₁ d₃ r₃ u).1 1) * CStarMatrix.trace Y) w ?_ ?_
      · intro x y Y
        obtain ⟨c₁, hc₁⟩ := exists_trace_scale_of_mem_scptpSubmodule x.2
        obtain ⟨c₂, hc₂⟩ := exists_trace_scale_of_mem_scptpSubmodule y.2
        have hΓ₁c := qsc_preserves_trace_scale hΓ₁_tp x hc₁
        have hΓ₂c := qsc_preserves_trace_scale hΓ₂_tp y hc₂
        have hLHS : CStarMatrix.trace ((scptpTensorEmbed d₂ r₂ d₄ r₄
            (TensorProduct.map Γ₁ Γ₂ (x ⊗ₜ[ℂ] y))).1 Y) =
            (c₁ * c₂) * CStarMatrix.trace Y := by
          simp only [TensorProduct.map_tmul, coe_scptpTensorEmbed_tmul, linearMapTensor_apply]
          rw [← cstarTraceLinearMap_apply, map_sum]
          have hterm : ∀ (i₂ j₂ : d₂) (i₄ j₄ : d₄),
              cstarTraceLinearMap _ (Y (i₂, i₄) (j₂, j₄) •
                cstarKronecker ((Γ₁ x).1 (CStarMatrix.stdBasis i₂ j₂))
                  ((Γ₂ y).1 (CStarMatrix.stdBasis i₄ j₄))) =
              (c₁ * c₂) * (Y (i₂, i₄) (j₂, j₄) *
                (CStarMatrix.trace (CStarMatrix.stdBasis i₂ j₂) *
                  CStarMatrix.trace (CStarMatrix.stdBasis i₄ j₄))) := fun i₂ j₂ i₄ j₄ ↦ by
            simp only [map_smul, cstarTraceLinearMap_apply, cstarTrace_cstarKronecker, hΓ₁c, hΓ₂c,
              smul_eq_mul]
            ring
          simp_rw [map_sum, hterm, ← Finset.mul_sum]
          congr 1
          rw [cstarTrace_eq_sum, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
          rw [Finset.sum_eq_single i₂]
          · refine Finset.sum_congr rfl fun i₄ _ ↦ ?_
            rw [Finset.sum_eq_single i₄]
            · simp
            · intro j₄ _ hj₄; simp [Ne.symm hj₄]
            · intro hi₄; exact False.elim (hi₄ (Finset.mem_univ i₄))
          · intro j₂ _ hj₂
            exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hj₂]
          · intro hi₂; exact False.elim (hi₂ (Finset.mem_univ i₂))
        have hRHS : CStarMatrix.trace ((scptpTensorEmbed d₁ r₁ d₃ r₃ (x ⊗ₜ[ℂ] y)).1 1) =
            (c₁ * c₂) * (Fintype.card (d₁ × d₃) : ℂ) := by
          rw [coe_scptpTensorEmbed_tmul, ← cstarKronecker_one_one, linearMapTensor_kronecker,
            cstarTrace_cstarKronecker, hc₁ 1, hc₂ 1, CStarMatrix.trace_one, CStarMatrix.trace_one,
            Fintype.card_prod]
          push_cast
          ring
        rw [hLHS, hRHS]
        ring
      · intro u₁ u₂ hu₁ hu₂ Y
        simp only [map_add, Submodule.coe_add, LinearMap.add_apply, CStarMatrix.trace_add,
          mul_add, add_mul, hu₁ Y, hu₂ Y]
    intro Y
    have h1 := htr_scale z Y
    rw [hz_tp 1, CStarMatrix.trace_one] at h1
    have hd_ne : (Fintype.card (d₁ × d₃) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact mul_left_cancel₀ hd_ne h1

end TraceScalingAndTensorQSC

/-! ### Arveson Extension of QSCs to Quantum Superchannels (`\label{2.7}`) -/

section QSCExtension

/-- For distinct block indices $i_0 \ne i_1$ in $d$ and $a_0 \in r$, the standard matrix unit
$E_{(i_0, a_0), (i_0, a_0)}$ does not belong to $S(d, r)$. -/
theorem stdBasis_blockDiag_not_mem_channelChoiSystem
    {d r : Type*} [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
    {i₀ i₁ : d} (hne : i₀ ≠ i₁) (a₀ : r) :
    CStarMatrix.blockNonUnitalStarAlgEquiv.symm (CStarMatrix.stdBasis (i₀, a₀) (i₀, a₀)) ∉
      channelChoiSystem d r := by
  intro hmem
  have htr := ((mem_channelChoiSystem_iff d r).mp hmem).1 i₀ i₁
  simp [CStarMatrix.blockNonUnitalStarAlgEquiv_symm_apply, CStarMatrix.trace_def,
    Matrix.trace, CStarMatrix.stdBasis_apply, hne] at htr

/-- When $1 < |d|$ and $r$ is nonempty, $S(d, r)$ is a proper operator subsystem of $M_d(M_r)$. -/
theorem channelChoiSystem_ne_top
    (d r : Type*) [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
    [Nonempty r] (hd : 1 < Fintype.card d) :
    channelChoiSystem d r ≠ ⊤ := by
  obtain ⟨i₀, i₁, hne⟩ := Fintype.one_lt_card_iff.mp hd
  obtain ⟨a₀⟩ := ‹Nonempty r›
  intro htop
  have hmem : CStarMatrix.blockNonUnitalStarAlgEquiv.symm
      (CStarMatrix.stdBasis (i₀, a₀) (i₀, a₀)) ∈ channelChoiSystem d r := by
    rw [htop]
    exact OperatorSubsystem.mem_top _
  exact stdBasis_blockDiag_not_mem_channelChoiSystem hne a₀ hmem

/-- Every QSC $\Gamma : SCPTP(d_1, r_1) \to SCPTP(d_2, r_2)$ extends to a quantum superchannel
$S : \mathcal{L}(M_{d_1}, M_{r_1}) \to \mathcal{L}(M_{d_2}, M_{r_2})$. -/
theorem exists_quantumSuperchannel_extension_of_isQSC
    {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype r₁]
    [Nonempty d₁] [Fintype d₂] [DecidableEq d₂] [Fintype r₂] [Nonempty d₂]
    {Γ : scptpSubmodule d₁ r₁ →ₗ[ℂ] scptpSubmodule d₂ r₂} (hΓ : IsQSC Γ) :
    ∃ S : (CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) →ₗ[ℂ]
      (CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ),
      IsQuantumSuperchannel S ∧ ∀ φ : scptpSubmodule d₁ r₁, S φ.1 = (Γ φ).1 := by
  classical
  have hΓ_tp := ((isQSC_iff Γ).mp hΓ).1
  have hcp : OperatorSubsystem.IsCompletelyPositive (inducedChoiMap Γ) :=
    (isQSC_iff_isCompletelyPositive_inducedChoiMap Γ hΓ_tp).mp hΓ
  let flat₂ := CStarMatrix.blockNonUnitalStarAlgEquiv (m := d₂) (n := r₂) (A := ℂ)
  let flat₂Lin : CStarMatrix d₂ d₂ (CStarMatrix r₂ r₂ ℂ) →ₗ[ℂ]
      CStarMatrix (d₂ × r₂) (d₂ × r₂) ℂ :=
    { toFun := flat₂
      map_add' := map_add flat₂
      map_smul' := map_smul flat₂ }
  let unflat₂Lin : CStarMatrix (d₂ × r₂) (d₂ × r₂) ℂ →ₗ[ℂ]
      CStarMatrix d₂ d₂ (CStarMatrix r₂ r₂ ℂ) :=
    { toFun := flat₂.symm
      map_add' := map_add flat₂.symm
      map_smul' := map_smul flat₂.symm }
  let Φ : channelChoiSystem d₁ r₁ →ₗ[ℂ] CStarMatrix (d₂ × r₂) (d₂ × r₂) ℂ :=
    flat₂Lin.comp ((channelChoiSystem d₂ r₂).subtype.comp (inducedChoiMap Γ))
  have hΦ_cp : ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (channelChoiSystem d₁ r₁)),
      0 ≤ M.map (channelChoiSystem d₁ r₁).subtype → 0 ≤ M.map Φ := by
    intro k M hM
    have hpos := hcp.map_cstarMatrix_nonneg M hM
    have heq : M.map Φ =
        CStarMatrix.mapₙₐ flat₂.toNonUnitalStarAlgHom
          ((M.map (inducedChoiMap Γ)).map (channelChoiSystem d₂ r₂).subtype) :=
      CStarMatrix.ext fun _ _ ↦ rfl
    rw [heq]
    exact _root_.map_nonneg (CStarMatrix.mapₙₐ flat₂.toNonUnitalStarAlgHom) hpos
  obtain ⟨Ψ, hΨ_ext⟩ :=
    OperatorSubsystem.exists_completelyPositive_extension_cstarMatrix
      (channelChoiSystem d₁ r₁) Φ hΦ_cp
  let S' : CStarMatrix d₁ d₁ (CStarMatrix r₁ r₁ ℂ) →ₗ[ℂ]
      CStarMatrix d₂ d₂ (CStarMatrix r₂ r₂ ℂ) :=
    unflat₂Lin.comp Ψ.toLinearMap
  have hS'_cp : IsLinearMapCP S' := by
    rw [isLinearMapCP_iff]
    intro k M hM
    have heq : M.map S' =
        CStarMatrix.mapₙₐ flat₂.symm.toNonUnitalStarAlgHom (M.map Ψ) :=
      CStarMatrix.ext fun _ _ ↦ rfl
    rw [heq]
    exact _root_.map_nonneg (CStarMatrix.mapₙₐ flat₂.symm.toNonUnitalStarAlgHom)
      (Ψ.map_cstarMatrix_nonneg M hM)
  have hS'_ext : ∀ P : channelChoiSystem d₁ r₁,
      S' (P : CStarMatrix d₁ d₁ (CStarMatrix r₁ r₁ ℂ)) =
        (inducedChoiMap Γ P : CStarMatrix d₂ d₂ (CStarMatrix r₂ r₂ ℂ)) := by
    intro P
    have hS'_apply : S' (P : CStarMatrix d₁ d₁ (CStarMatrix r₁ r₁ ℂ)) =
        flat₂.symm (Ψ (P : CStarMatrix d₁ d₁ (CStarMatrix r₁ r₁ ℂ))) := rfl
    rw [hS'_apply, hΨ_ext P]
    exact flat₂.symm_apply_apply ((inducedChoiMap Γ P : CStarMatrix d₂ d₂ (CStarMatrix r₂ r₂ ℂ)))
  let S := (choiLift d₁ r₁ d₂ r₂).symm S'
  have hS_ext : ∀ φ : scptpSubmodule d₁ r₁, S φ.1 = (Γ φ).1 := by
    intro φ
    apply (CStarMatrix.choiEquiv (n := d₂) (A := CStarMatrix r₂ r₂ ℂ)).injective
    change CStarMatrix.choiMatrix (S φ.1) = CStarMatrix.choiMatrix (Γ φ).1
    rw [choiMatrix_choiLift_symm]
    have h1 := hS'_ext (scptpChoiEquiv d₁ r₁ φ)
    simpa [coe_scptpChoiEquiv_apply, coe_inducedChoiMap_apply] using h1
  have hS_tp : ∀ f : CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ,
      QuantumInformation.IsTracePreserving f → QuantumInformation.IsTracePreserving (S f) := by
    intro f hf
    let P : channelChoiSystem d₁ r₁ :=
      ⟨CStarMatrix.choiMatrix f, choiMatrix_mem_channelChoiSystem_of_isTracePreserving d₁ r₁ hf⟩
    let ψ : scptpSubmodule d₁ r₁ := (scptpChoiEquiv d₁ r₁).symm P
    have hfψ : f = ψ.1 := by
      apply (CStarMatrix.choiEquiv (n := d₁) (A := CStarMatrix r₁ r₁ ℂ)).injective
      change CStarMatrix.choiMatrix f = CStarMatrix.choiMatrix ψ.1
      rw [choiMatrix_scptpChoiEquiv_symm]
    have hψ_scale :
        ∀ X : CStarMatrix d₁ d₁ ℂ,
          CStarMatrix.trace (ψ.1 X) = 1 * CStarMatrix.trace X := fun X ↦ by
      rw [← hfψ, one_mul, (QuantumInformation.isTracePreserving_iff f).mp hf X]
    have hΓψ_scale := qsc_preserves_trace_scale hΓ_tp ψ hψ_scale
    rw [QuantumInformation.isTracePreserving_iff]
    intro Y
    rw [hfψ, hS_ext ψ, hΓψ_scale Y, one_mul]
  refine ⟨S, ?_, hS_ext⟩
  rw [isQuantumSuperchannel_iff_choiLift_cp_and_tp]
  have hchoiS : choiLift d₁ r₁ d₂ r₂ S = S' := (choiLift d₁ r₁ d₂ r₂).apply_symm_apply S'
  rw [hchoiS]
  exact ⟨hS'_cp, hS_tp⟩

/-- Every quantum superchannel maps $SCPTP(d, r)$ into $SCPTP(d', r')$. -/
theorem map_mem_scptpSubmodule_of_isQuantumSuperchannel {d r d' r' : Type*}
    [Fintype d] [DecidableEq d] [Fintype r]
    [Fintype d'] [DecidableEq d'] [Fintype r']
    {S : (CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix r r ℂ) →ₗ[ℂ]
      (CStarMatrix d' d' ℂ →ₗ[ℂ] CStarMatrix r' r' ℂ)}
    (hS : IsQuantumSuperchannel S)
    {φ : CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix r r ℂ}
    (hφ : φ ∈ scptpSubmodule d r) :
    S φ ∈ scptpSubmodule d' r' := by
  rw [scptpSubmodule_def] at hφ
  refine Submodule.span_induction (fun ψ hψ ↦ ?_) (by rw [map_zero]; exact zero_mem _)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
    (fun c _ _ h ↦ by rw [map_smul]; exact (scptpSubmodule d' r').smul_mem c h) hφ
  have hS' := (isQuantumSuperchannel_iff S).mp hS
  have hψ' := (isCPTP_iff ψ).mp hψ
  exact mem_scptpSubmodule_of_isCPTP d' r'
    ((isCPTP_iff _).mpr ⟨hS'.1 ψ hψ'.1, hS'.2.2 ψ hψ'.2⟩)

/-- Restriction of a quantum superchannel $S : \mathcal{L}(M_d, M_r) \to
\mathcal{L}(M_{d'}, M_{r'})$ to a linear map $SCPTP(d, r) \to SCPTP(d', r')$. -/
def restrictToQSC {d r d' r' : Type*} [Fintype d] [DecidableEq d] [Fintype r]
    [Fintype d'] [DecidableEq d'] [Fintype r']
    (S : (CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix r r ℂ) →ₗ[ℂ]
      (CStarMatrix d' d' ℂ →ₗ[ℂ] CStarMatrix r' r' ℂ))
    (hS : IsQuantumSuperchannel S) :
    scptpSubmodule d r →ₗ[ℂ] scptpSubmodule d' r' where
  toFun φ := ⟨S φ.1, map_mem_scptpSubmodule_of_isQuantumSuperchannel hS φ.2⟩
  map_add' φ ψ := Subtype.ext (S.map_add φ.1 ψ.1)
  map_smul' c φ := Subtype.ext (S.map_smul c φ.1)

@[simp, grind =]
theorem coe_restrictToQSC_apply {d r d' r' : Type*} [Fintype d] [DecidableEq d] [Fintype r]
    [Fintype d'] [DecidableEq d'] [Fintype r']
    (S : (CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix r r ℂ) →ₗ[ℂ]
      (CStarMatrix d' d' ℂ →ₗ[ℂ] CStarMatrix r' r' ℂ))
    (hS : IsQuantumSuperchannel S) (φ : scptpSubmodule d r) :
    (restrictToQSC S hS φ).1 = S φ.1 := by rfl

/-- Restricting any quantum superchannel to $SCPTP(d, r)$ yields a QSC. -/
theorem isQSC_restrictToQSC {d r d' r' : Type*} [Fintype d] [DecidableEq d] [Fintype r]
    [Fintype d'] [DecidableEq d'] [Fintype r']
    (S : (CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix r r ℂ) →ₗ[ℂ]
      (CStarMatrix d' d' ℂ →ₗ[ℂ] CStarMatrix r' r' ℂ))
    (hS : IsQuantumSuperchannel S) :
    IsQSC (restrictToQSC S hS) := by
  have hS' := (isQuantumSuperchannel_iff S).mp hS
  rw [isQSC_iff]
  refine ⟨fun φ hφ ↦ (isCPTP_iff _).mpr ⟨hS'.1 φ.1 ((isCPTP_iff _).mp hφ).1,
    hS'.2.2 φ.1 ((isCPTP_iff _).mp hφ).2⟩, fun d₃ r₃ hd₃ hr₃ z hz ↦ ?_⟩
  let ι :=
    TensorProduct.map (scptpSubmodule d r).subtype (scptpSubmodule (Fin d₃) (Fin r₃)).subtype
  have hOut : (scptpTensorEmbed d' r' (Fin d₃) (Fin r₃)
        (TensorProduct.map (restrictToQSC S hS) LinearMap.id z)).1 =
      linearMapTensorEmbed d' r' (Fin d₃) (Fin r₃) (TensorProduct.map S LinearMap.id (ι z)) :=
    TensorProduct.inductionOn z
      (fun x y ↦ by simp [ι]) (fun _ _ hu hv ↦ by simp only [map_add, Submodule.coe_add, hu, hv])
  rw [hOut]
  exact hS'.2.1 d₃ r₃ hd₃ hr₃ (ι z) (coe_scptpTensorEmbed_apply z ▸ hz)

end QSCExtension

/-! ### Non-Unique Extensions (`\label{2lads}`) -/

section NonUniqueExtensions

/-- First extension map $\widetilde{\Gamma}_1 : M_2(M_{r_1}) \to M_1(M_1)$ sending
$\begin{pmatrix} P_{00} & P_{01} \\ P_{10} & P_{11} \end{pmatrix} \mapsto \mathrm{Tr}(P_{00})$. -/
def nonUniqueExt1 (r₁ : Type*) [Fintype r₁] :
    CStarMatrix (Fin 2) (Fin 2) (CStarMatrix r₁ r₁ ℂ) →ₗ[ℂ]
      CStarMatrix (Fin 1) (Fin 1) (CStarMatrix (Fin 1) (Fin 1) ℂ) where
  toFun P :=
    CStarMatrix.ofMatrix fun _ _ ↦ CStarMatrix.ofMatrix fun _ _ ↦ CStarMatrix.trace (P 0 0)
  map_add' _ _ := CStarMatrix.ext fun _ _ ↦ CStarMatrix.ext fun _ _ ↦ CStarMatrix.trace_add _ _
  map_smul' c _ :=
    CStarMatrix.ext fun _ _ ↦ CStarMatrix.ext fun _ _ ↦ CStarMatrix.trace_smul c _

/-- Entrywise evaluation of `nonUniqueExt1`. -/
@[simp, grind =]
theorem nonUniqueExt1_apply {r₁ : Type*} [Fintype r₁]
    (P : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix r₁ r₁ ℂ)) (i j a b : Fin 1) :
    nonUniqueExt1 r₁ P i j a b = CStarMatrix.trace (P 0 0) := by rfl

/-- Second extension map $\widetilde{\Gamma}_2 : M_2(M_{r_1}) \to M_1(M_1)$ sending
$\begin{pmatrix} P_{00} & P_{01} \\ P_{10} & P_{11} \end{pmatrix} \mapsto \mathrm{Tr}(P_{11})$. -/
def nonUniqueExt2 (r₁ : Type*) [Fintype r₁] :
    CStarMatrix (Fin 2) (Fin 2) (CStarMatrix r₁ r₁ ℂ) →ₗ[ℂ]
      CStarMatrix (Fin 1) (Fin 1) (CStarMatrix (Fin 1) (Fin 1) ℂ) where
  toFun P :=
    CStarMatrix.ofMatrix fun _ _ ↦ CStarMatrix.ofMatrix fun _ _ ↦ CStarMatrix.trace (P 1 1)
  map_add' _ _ := CStarMatrix.ext fun _ _ ↦ CStarMatrix.ext fun _ _ ↦ CStarMatrix.trace_add _ _
  map_smul' c _ :=
    CStarMatrix.ext fun _ _ ↦ CStarMatrix.ext fun _ _ ↦ CStarMatrix.trace_smul c _

/-- Entrywise evaluation of `nonUniqueExt2`. -/
@[simp, grind =]
theorem nonUniqueExt2_apply {r₁ : Type*} [Fintype r₁]
    (P : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix r₁ r₁ ℂ)) (i j a b : Fin 1) :
    nonUniqueExt2 r₁ P i j a b = CStarMatrix.trace (P 1 1) := by rfl

private lemma isLinearMapCP_blockDiagTrace (r₁ : Type*) [Fintype r₁] (idx : Fin 2) :
    IsLinearMapCP
      { toFun := fun P : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix r₁ r₁ ℂ) ↦
          (CStarMatrix.ofMatrix fun _ _ ↦ CStarMatrix.ofMatrix fun _ _ ↦
              CStarMatrix.trace (P idx idx) :
            CStarMatrix (Fin 1) (Fin 1) (CStarMatrix (Fin 1) (Fin 1) ℂ))
        map_add' := fun _ _ ↦ CStarMatrix.ext fun _ _ ↦ CStarMatrix.ext fun _ _ ↦
          CStarMatrix.trace_add _ _
        map_smul' := fun c _ ↦ CStarMatrix.ext fun _ _ ↦ CStarMatrix.ext fun _ _ ↦
          CStarMatrix.trace_smul c _ } := by
  classical
  let flat₁ := CStarMatrix.blockNonUnitalStarAlgEquiv (m := Fin 2) (n := r₁) (A := ℂ)
  let flat₂ := CStarMatrix.blockNonUnitalStarAlgEquiv (m := Fin 1) (n := Fin 1) (A := ℂ)
  let Φ : CStarMatrix (Fin 2 × r₁) (Fin 2 × r₁) ℂ →ₗ[ℂ]
      CStarMatrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ :=
    { toFun := fun Y ↦ CStarMatrix.ofMatrix fun _ _ ↦ ∑ a : r₁, Y (idx, a) (idx, a)
      map_add' := fun _ _ ↦ CStarMatrix.ext fun _ _ ↦ Finset.sum_add_distrib
      map_smul' := fun c Y ↦ CStarMatrix.ext fun _ _ ↦ by
        change ∑ a : r₁, c * Y (idx, a) (idx, a) = c * ∑ a : r₁, Y (idx, a) (idx, a)
        rw [Finset.mul_sum] }
  have hΦ_apply (Y : CStarMatrix (Fin 2 × r₁) (Fin 2 × r₁) ℂ) (u v : Fin 1 × Fin 1) :
      Φ Y u v = ∑ a : r₁, Y (idx, a) (idx, a) := rfl
  have hΦ_cp : IsLinearMapCP Φ := by
    rw [isLinearMapCP_iff_choiMatrix_nonneg, ← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff,
      CStarMatrix.nonneg_iff_posSemidef]
    let d : (Fin 2 × r₁) × (Fin 1 × Fin 1) → ℝ :=
      fun s ↦ if s.1.1 = idx then 1 else 0
    have hdiag : CStarMatrix.ofMatrix.symm
        (CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix Φ)) =
        Matrix.diagonal (fun s ↦ (d s : ℂ)) := by
      ext ⟨p, u⟩ ⟨q, v⟩
      rw [Subsingleton.elim u (0, 0), Subsingleton.elim v (0, 0)]
      simp only [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.blockNonUnitalStarAlgEquiv_apply,
        CStarMatrix.choiMatrix_apply, hΦ_apply, CStarMatrix.stdBasis_apply, Matrix.diagonal_apply,
        Prod.mk.injEq, and_true, d]
      by_cases hpq : p = q
      · subst hpq
        simp only [↓reduceIte]
        by_cases hp1 : p.1 = idx
        · simp only [hp1, ↓reduceIte, Complex.ofReal_one]
          rw [Finset.sum_eq_single p.2]
          · have hp_eq : p = (idx, p.2) := Prod.ext hp1 rfl
            simp [← hp_eq]
          · intro a _ ha
            have hne : p ≠ (idx, a) := fun h ↦ ha (congrArg Prod.snd h).symm
            simp [hne]
          · intro ha; exact False.elim (ha (Finset.mem_univ p.2))
        · simp only [hp1, ↓reduceIte, Complex.ofReal_zero]
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          have hne : p ≠ (idx, a) := fun h ↦ hp1 (congrArg Prod.fst h)
          simp [hne]
      · simp only [hpq, ↓reduceIte]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        have hne : ¬ (p = (idx, a) ∧ q = (idx, a)) := fun ⟨h1, h2⟩ ↦ hpq (h1.trans h2.symm)
        simp [hne]
    rw [hdiag]
    exact Matrix.PosSemidef.diagonal fun s ↦ by dsimp [d]; split_ifs <;> norm_num
  rw [isLinearMapCP_iff] at hΦ_cp ⊢
  intro k M hM
  let Mflat : CStarMatrix (Fin k) (Fin k) (CStarMatrix (Fin 2 × r₁) (Fin 2 × r₁) ℂ) :=
    M.map flat₁
  have hMflat : 0 ≤ Mflat :=
    _root_.map_nonneg (CStarMatrix.mapₙₐ (n := Fin k) flat₁.toNonUnitalStarAlgHom) hM
  have hpos := hΦ_cp k Mflat hMflat
  let L : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix r₁ r₁ ℂ) →ₗ[ℂ]
      CStarMatrix (Fin 1) (Fin 1) (CStarMatrix (Fin 1) (Fin 1) ℂ) :=
    { toFun := fun P ↦ CStarMatrix.ofMatrix fun _ _ ↦ CStarMatrix.ofMatrix fun _ _ ↦
        CStarMatrix.trace (P idx idx)
      map_add' := fun _ _ ↦ CStarMatrix.ext fun _ _ ↦ CStarMatrix.ext fun _ _ ↦
        CStarMatrix.trace_add _ _
      map_smul' := fun c _ ↦ CStarMatrix.ext fun _ _ ↦ CStarMatrix.ext fun _ _ ↦
        CStarMatrix.trace_smul c _ }
  have hL_apply (P : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix r₁ r₁ ℂ)) (u v a b : Fin 1) :
      L P u v a b = CStarMatrix.trace (P idx idx) := rfl
  have heq : M.map L =
      CStarMatrix.mapₙₐ (n := Fin k) flat₂.symm.toNonUnitalStarAlgHom (Mflat.map Φ) :=
    CStarMatrix.ext fun i j ↦ CStarMatrix.ext fun u v ↦ CStarMatrix.ext fun a b ↦ by
      simp only [CStarMatrix.map_apply, hL_apply, cstarTrace_eq_sum]
      rfl
  rw [heq]
  exact _root_.map_nonneg (CStarMatrix.mapₙₐ (n := Fin k) flat₂.symm.toNonUnitalStarAlgHom) hpos

/-- $\widetilde{\Gamma}_1$ is completely positive. -/
theorem isLinearMapCP_nonUniqueExt1 (r₁ : Type*) [Fintype r₁] :
    IsLinearMapCP (nonUniqueExt1 r₁) :=
  isLinearMapCP_blockDiagTrace r₁ 0

/-- $\widetilde{\Gamma}_2$ is completely positive. -/
theorem isLinearMapCP_nonUniqueExt2 (r₁ : Type*) [Fintype r₁] :
    IsLinearMapCP (nonUniqueExt2 r₁) :=
  isLinearMapCP_blockDiagTrace r₁ 1

/-- The linear map on $\mathcal{L}(M_2, M_{r_1}) \to \mathcal{L}(M_1, M_1)$ induced by
$\widetilde{\Gamma}_1$ is a quantum superchannel. -/
theorem isQuantumSuperchannel_choiLift_symm_nonUniqueExt1 (r₁ : Type*) [Fintype r₁] :
    IsQuantumSuperchannel
      ((choiLift (Fin 2) r₁ (Fin 1) (Fin 1)).symm (nonUniqueExt1 r₁)) := by
  rw [isQuantumSuperchannel_iff_choiLift_cp_and_tp]
  refine ⟨by simpa using isLinearMapCP_nonUniqueExt1 r₁, fun φ hφ ↦ ?_⟩
  rw [isTracePreserving_iff_choiMatrix, choiMatrix_choiLift_symm]
  ext u v; rw [Subsingleton.elim u 0, Subsingleton.elim v 0,
    cstarBlockPartialTraceRight_apply, cstarTrace_eq_sum, Fintype.sum_unique]
  simp [(QuantumInformation.isTracePreserving_iff φ).mp hφ]

/-- The linear map on $\mathcal{L}(M_2, M_{r_1}) \to \mathcal{L}(M_1, M_1)$ induced by
$\widetilde{\Gamma}_2$ is a quantum superchannel. -/
theorem isQuantumSuperchannel_choiLift_symm_nonUniqueExt2 (r₁ : Type*) [Fintype r₁] :
    IsQuantumSuperchannel
      ((choiLift (Fin 2) r₁ (Fin 1) (Fin 1)).symm (nonUniqueExt2 r₁)) := by
  rw [isQuantumSuperchannel_iff_choiLift_cp_and_tp]
  refine ⟨by simpa using isLinearMapCP_nonUniqueExt2 r₁, fun φ hφ ↦ ?_⟩
  rw [isTracePreserving_iff_choiMatrix, choiMatrix_choiLift_symm]
  ext u v; rw [Subsingleton.elim u 0, Subsingleton.elim v 0,
    cstarBlockPartialTraceRight_apply, cstarTrace_eq_sum, Fintype.sum_unique]
  simp [(QuantumInformation.isTracePreserving_iff φ).mp hφ]

/-- $\widetilde{\Gamma}_1$ and $\widetilde{\Gamma}_2$ agree identically on $S(2, r_1)$. -/
theorem nonUniqueExt1_eq_nonUniqueExt2_on_channelChoiSystem
    {r₁ : Type*} [Fintype r₁] [DecidableEq r₁]
    {P : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix r₁ r₁ ℂ)}
    (hP : P ∈ channelChoiSystem (Fin 2) r₁) :
    nonUniqueExt1 r₁ P = nonUniqueExt2 r₁ P :=
  CStarMatrix.ext fun i j ↦ CStarMatrix.ext fun a b ↦ by
    rw [nonUniqueExt1_apply, nonUniqueExt2_apply]
    exact ((mem_channelChoiSystem_iff (Fin 2) r₁).mp hP).1 0 1

/-- Consequently, the two quantum superchannels corresponding to $\widetilde{\Gamma}_1$ and
$\widetilde{\Gamma}_2$ restrict to the exact same map on $SCPTP(2, r_1)$. -/
theorem choiLift_symm_nonUniqueExt1_eq_on_scptpSubmodule
    {r₁ : Type*} [Fintype r₁]
    (φ : scptpSubmodule (Fin 2) r₁) :
    (choiLift (Fin 2) r₁ (Fin 1) (Fin 1)).symm (nonUniqueExt1 r₁) φ.1 =
      (choiLift (Fin 2) r₁ (Fin 1) (Fin 1)).symm (nonUniqueExt2 r₁) φ.1 := by
  classical
  apply (CStarMatrix.choiEquiv (n := Fin 1) (A := CStarMatrix (Fin 1) (Fin 1) ℂ)).injective
  change CStarMatrix.choiMatrix
      ((choiLift (Fin 2) r₁ (Fin 1) (Fin 1)).symm (nonUniqueExt1 r₁) φ.1) =
    CStarMatrix.choiMatrix
      ((choiLift (Fin 2) r₁ (Fin 1) (Fin 1)).symm (nonUniqueExt2 r₁) φ.1)
  rw [choiMatrix_choiLift_symm, choiMatrix_choiLift_symm]
  exact nonUniqueExt1_eq_nonUniqueExt2_on_channelChoiSystem
    (choiMatrix_mem_channelChoiSystem_of_mem_scptpSubmodule φ.2)

/-- Yet $\widetilde{\Gamma}_1 \ne \widetilde{\Gamma}_2$ on $M_2(M_{r_1})$ whenever $r_1$ is
nonempty, demonstrating non-uniqueness of superchannel extensions of QSCs. -/
theorem nonUniqueExt1_ne_nonUniqueExt2
    (r₁ : Type*) [Fintype r₁] [Nonempty r₁] :
    nonUniqueExt1 r₁ ≠ nonUniqueExt2 r₁ := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty r₁›
  let P : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix r₁ r₁ ℂ) :=
    CStarMatrix.ofMatrix fun i j ↦ if i = 0 ∧ j = 0 then CStarMatrix.stdBasis a₀ a₀ else 0
  have hP00 : P 0 0 = CStarMatrix.stdBasis a₀ a₀ := rfl
  have hP11 : P 1 1 = 0 := rfl
  intro h
  have h0 : nonUniqueExt1 r₁ P 0 0 0 0 = nonUniqueExt2 r₁ P 0 0 0 0 :=
    congrArg (fun F ↦ F P 0 0 0 0) h
  rw [nonUniqueExt1_apply, nonUniqueExt2_apply, hP00, hP11] at h0
  simp at h0

/-- First Kraus operator $V_1 = \begin{pmatrix} I_{r_1} \\ 0 \end{pmatrix}$ for
$\widetilde{\Gamma}_1$. -/
def twoLadsKraus₁ (r₁ : Type*) [DecidableEq r₁] : CStarMatrix (Fin 2 × r₁) r₁ ℂ :=
  CStarMatrix.ofMatrix fun p b ↦ if p.1 = 0 ∧ p.2 = b then 1 else 0

/-- Second Kraus operator $V_2 = \begin{pmatrix} 0 \\ I_{r_1} \end{pmatrix}$ for
$\widetilde{\Gamma}_2$. -/
def twoLadsKraus₂ (r₁ : Type*) [DecidableEq r₁] : CStarMatrix (Fin 2 × r₁) r₁ ℂ :=
  CStarMatrix.ofMatrix fun p b ↦ if p.1 = 1 ∧ p.2 = b then 1 else 0

private lemma twoLadsKraus₁_apply {r₁ : Type*} [DecidableEq r₁] (p : Fin 2 × r₁) (b : r₁) :
    twoLadsKraus₁ r₁ p b = if p.1 = 0 ∧ p.2 = b then 1 else 0 := rfl

private lemma twoLadsKraus₂_apply {r₁ : Type*} [DecidableEq r₁] (p : Fin 2 × r₁) (b : r₁) :
    twoLadsKraus₂ r₁ p b = if p.1 = 1 ∧ p.2 = b then 1 else 0 := rfl

/-- Trace-Kraus formula $\widetilde{\Gamma}_1(P) = \mathrm{Tr}(V_1^* P V_1)$. -/
theorem nonUniqueExt1_eq_trace_kraus {r₁ : Type*} [Fintype r₁] [DecidableEq r₁]
    (P : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix r₁ r₁ ℂ)) (i j a b : Fin 1) :
    nonUniqueExt1 r₁ P i j a b =
      CStarMatrix.trace ((twoLadsKraus₁ r₁).conjTranspose *
        CStarMatrix.blockNonUnitalStarAlgEquiv P * twoLadsKraus₁ r₁) := by
  have hmul : (twoLadsKraus₁ r₁).conjTranspose *
      CStarMatrix.blockNonUnitalStarAlgEquiv P * twoLadsKraus₁ r₁ = P 0 0 := by
    ext x y
    simp [twoLadsKraus₁_apply, CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply,
      CStarMatrix.blockNonUnitalStarAlgEquiv_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [hmul, nonUniqueExt1_apply]

/-- Trace-Kraus formula $\widetilde{\Gamma}_2(P) = \mathrm{Tr}(V_2^* P V_2)$. -/
theorem nonUniqueExt2_eq_trace_kraus {r₁ : Type*} [Fintype r₁] [DecidableEq r₁]
    (P : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix r₁ r₁ ℂ)) (i j a b : Fin 1) :
    nonUniqueExt2 r₁ P i j a b =
      CStarMatrix.trace ((twoLadsKraus₂ r₁).conjTranspose *
        CStarMatrix.blockNonUnitalStarAlgEquiv P * twoLadsKraus₂ r₁) := by
  have hmul : (twoLadsKraus₂ r₁).conjTranspose *
      CStarMatrix.blockNonUnitalStarAlgEquiv P * twoLadsKraus₂ r₁ = P 1 1 := by
    ext x y
    simp [twoLadsKraus₂_apply, CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply,
      CStarMatrix.blockNonUnitalStarAlgEquiv_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [hmul, nonUniqueExt2_apply]

end NonUniqueExtensions

/-! ### The Depolarizing Channel as Order Unit -/

section DepolarizingOrderUnit

/-- The Choi matrix of the depolarizing channel $\Delta(\rho) = \frac{\mathrm{Tr}(\rho)}{r} I_r$
is $C_\Delta = \frac{1}{r} 1 \in S(d, r)$. -/
theorem choiMatrix_depolarizingChannel
    (d r : Type*) [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r] :
    CStarMatrix.choiMatrix (depolarizingChannel d r) =
      ((Fintype.card r : ℂ)⁻¹) • (1 : CStarMatrix d d (CStarMatrix r r ℂ)) :=
  CStarMatrix.ext fun i j ↦ CStarMatrix.ext fun a b ↦ by
    rw [CStarMatrix.choiMatrix_apply, depolarizingChannel_apply, CStarMatrix.trace_stdBasis,
      CStarMatrix.smul_apply, CStarMatrix.smul_apply, CStarMatrix.one_apply, CStarMatrix.one_apply]
    by_cases hij : i = j <;> by_cases hab : a = b <;> simp [hij, hab, div_eq_mul_inv]

/-- Scaling the depolarizing channel by $r$ yields the identity order unit $C_{r \Delta} = 1$ in
$S(d, r)$ for nonempty $r$. -/
theorem choiMatrix_card_smul_depolarizingChannel
    (d r : Type*) [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r] [Nonempty r] :
    CStarMatrix.choiMatrix ((Fintype.card r : ℂ) • depolarizingChannel d r) =
      (1 : CStarMatrix d d (CStarMatrix r r ℂ)) := by
  have hr : (Fintype.card r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsmul : CStarMatrix.choiMatrix ((Fintype.card r : ℂ) • depolarizingChannel d r) =
      (Fintype.card r : ℂ) • CStarMatrix.choiMatrix (depolarizingChannel d r) := by
    ext; simp [CStarMatrix.choiMatrix_apply]
  rw [hsmul, choiMatrix_depolarizingChannel, smul_smul, mul_inv_cancel₀ hr, one_smul]

/-- The induced Choi map $\widetilde{\Gamma}$ is unital ($\widetilde{\Gamma}(1) = 1$) if and only
if $\Gamma(r_1 \Delta_1) = r_2 \Delta_2$, exhibiting the depolarizing channel as the order unit
of $SCPTP(d, r)$. -/
theorem inducedChoiMap_isUnital_iff_map_depolarizing
    {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype r₁] [DecidableEq r₁]
    [Nonempty d₁] [Nonempty r₁] [Fintype d₂] [DecidableEq d₂] [Fintype r₂] [DecidableEq r₂]
    [Nonempty d₂] [Nonempty r₂]
    (Γ : scptpSubmodule d₁ r₁ →ₗ[ℂ] scptpSubmodule d₂ r₂) :
    OperatorSubsystem.IsUnital (inducedChoiMap Γ) ↔
      Γ ⟨(Fintype.card r₁ : ℂ) • depolarizingChannel d₁ r₁,
        (scptpSubmodule d₁ r₁).smul_mem _ depolarizingChannel_mem_scptpSubmodule⟩ =
      ⟨(Fintype.card r₂ : ℂ) • depolarizingChannel d₂ r₂,
        (scptpSubmodule d₂ r₂).smul_mem _ depolarizingChannel_mem_scptpSubmodule⟩ := by
  let u₁ : scptpSubmodule d₁ r₁ := ⟨(Fintype.card r₁ : ℂ) • depolarizingChannel d₁ r₁,
    (scptpSubmodule d₁ r₁).smul_mem _ depolarizingChannel_mem_scptpSubmodule⟩
  let u₂ : scptpSubmodule d₂ r₂ := ⟨(Fintype.card r₂ : ℂ) • depolarizingChannel d₂ r₂,
    (scptpSubmodule d₂ r₂).smul_mem _ depolarizingChannel_mem_scptpSubmodule⟩
  have hu₁ : scptpChoiEquiv d₁ r₁ u₁ = 1 := by
    apply Subtype.ext
    rw [coe_scptpChoiEquiv_apply, OperatorSubsystem.coe_one]
    exact choiMatrix_card_smul_depolarizingChannel d₁ r₁
  have hu₂ : scptpChoiEquiv d₂ r₂ u₂ = 1 := by
    apply Subtype.ext
    rw [coe_scptpChoiEquiv_apply, OperatorSubsystem.coe_one]
    exact choiMatrix_card_smul_depolarizingChannel d₂ r₂
  rw [OperatorSubsystem.isUnital_iff, ← hu₁, inducedChoiMap_scptpChoiEquiv, ← hu₂]
  exact (scptpChoiEquiv d₂ r₂).injective.eq_iff

/-- The Choi matrix $C_\phi$ is self-adjoint iff $\phi$ is Hermiticity-preserving. -/
theorem isSelfAdjoint_choiMatrix_iff {d r : Type*} [Finite d] [DecidableEq d]
    (φ : CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix r r ℂ) :
    IsSelfAdjoint (CStarMatrix.choiMatrix φ) ↔
      ∀ X : CStarMatrix d d ℂ, φ (star X) = star (φ X) := by
  constructor
  · intro hsa X
    have : Fintype d := Fintype.ofFinite d
    have hbasis (i j : d) : φ (star (CStarMatrix.stdBasis i j)) =
        star (φ (CStarMatrix.stdBasis i j)) := by
      rw [CStarMatrix.star_stdBasis]; ext a b
      exact (congrArg (fun M : CStarMatrix d d (CStarMatrix r r ℂ) ↦ M j i a b)
        hsa.star_eq).symm
    conv_lhs => rw [CStarMatrix.matrix_eq_sum_stdBasis X]
    conv_rhs => rw [CStarMatrix.matrix_eq_sum_stdBasis X]
    simp only [star_sum, map_sum, star_smul, map_smul, hbasis]
  · intro hstar
    ext i j a b
    have h := congrArg (fun Y : CStarMatrix r r ℂ ↦ Y a b) (hstar (CStarMatrix.stdBasis j i))
    rw [CStarMatrix.star_stdBasis] at h
    rw [CStarMatrix.star_apply, CStarMatrix.choiMatrix_apply, CStarMatrix.choiMatrix_apply]
    exact h.symm

/-- Order-unit (Archimedean) property of `r • depolarizingChannel d r` in $SCPTP(d, r)$: for
every Hermiticity-preserving map $\phi \in SCPTP(d, r)$, there exists $t > 0$ such that
$t (r \Delta) - \phi$ and $t (r \Delta) + \phi$ are completely positive. -/
theorem exists_pos_smul_depolarizingChannel_sub_and_add_isCP
    {d r : Type*} [Fintype d] [Fintype r] [DecidableEq r] [Nonempty r]
    (φ : scptpSubmodule d r) (hφ : ∀ X : CStarMatrix d d ℂ, φ.1 (star X) = star (φ.1 X)) :
    ∃ t : ℝ, 0 < t ∧
      IsLinearMapCP ((t : ℝ) • ((Fintype.card r : ℂ) • depolarizingChannel d r) - φ.1) ∧
      IsLinearMapCP ((t : ℝ) • ((Fintype.card r : ℂ) • depolarizingChannel d r) + φ.1) := by
  classical
  let P := CStarMatrix.choiMatrix φ.1
  have hsa : IsSelfAdjoint P := (isSelfAdjoint_choiMatrix_iff φ.1).mpr hφ
  let t : ℝ := ‖P‖ + 1
  have hunit : CStarMatrix.choiMatrix ((t : ℝ) • ((Fintype.card r : ℂ) • depolarizingChannel d r)) =
      (t : ℂ) • (1 : CStarMatrix d d (CStarMatrix r r ℂ)) := by
    ext i j a b
    have h1 := congrArg (fun M : CStarMatrix d d (CStarMatrix r r ℂ) ↦ M i j a b)
      (choiMatrix_card_smul_depolarizingChannel d r)
    simp only [CStarMatrix.choiMatrix_apply] at h1
    simp [CStarMatrix.choiMatrix_apply, Complex.real_smul, ← h1]
  have hsub_add (S : CStarMatrix d d (CStarMatrix r r ℂ)) (hS : 0 ≤ (‖P‖ : ℂ) • 1 + S) :
      0 ≤ (t : ℂ) • (1 : CStarMatrix d d (CStarMatrix r r ℂ)) + S := by
    have hadd : (t : ℂ) • (1 : CStarMatrix d d (CStarMatrix r r ℂ)) + S =
        ((‖P‖ : ℂ) • 1 + S) + (1 : CStarMatrix d d (CStarMatrix r r ℂ)) := by
      simp only [t, Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]; abel
    rw [hadd]; exact add_nonneg hS zero_le_one
  refine ⟨t, by positivity, ?_, ?_⟩
  · have hle := hsa.le_algebraMap_norm_self; rw [Algebra.algebraMap_eq_smul_one] at hle
    have hchoi : CStarMatrix.choiMatrix
        ((t : ℝ) • ((Fintype.card r : ℂ) • depolarizingChannel d r) - φ.1) =
        (t : ℂ) • (1 : CStarMatrix d d (CStarMatrix r r ℂ)) + (-P) := by
      ext; simp [← hunit, P, CStarMatrix.choiMatrix_apply, sub_eq_add_neg]
    rw [isLinearMapCP_iff_choiMatrix_nonneg, hchoi]
    exact hsub_add (-P) (by simpa [sub_eq_add_neg] using sub_nonneg.mpr hle)
  · have hle := hsa.neg_algebraMap_norm_le_self; rw [Algebra.algebraMap_eq_smul_one] at hle
    have hchoi : CStarMatrix.choiMatrix
        ((t : ℝ) • ((Fintype.card r : ℂ) • depolarizingChannel d r) + φ.1) =
        (t : ℂ) • (1 : CStarMatrix d d (CStarMatrix r r ℂ)) + P := by
      ext; simp [← hunit, P, CStarMatrix.choiMatrix_apply]
    rw [isLinearMapCP_iff_choiMatrix_nonneg, hchoi]
    exact hsub_add P (by have := sub_nonneg.mpr hle; rwa [sub_neg_eq_add, add_comm] at this)

end DepolarizingOrderUnit

end Papers.arxiv_2210_00370
