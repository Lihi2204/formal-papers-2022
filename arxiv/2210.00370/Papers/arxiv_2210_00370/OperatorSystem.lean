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

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2210_00370.Defs

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Channel Operator Systems, Complete Order Isomorphism, and Dimension Count

Formalization of the operator-system structure of $SCPTP(d, r)$ and $S(d, r)$, the $d = 1$
special case, and the dimension count and strict tensor inclusion from Section 3 of Pádraig C.
Daly, *Axiomatic Approach to Quantum Superchannels* (`arXiv:2210.00370v1`), verified under
standard Lean axioms.

## Main declarations

- `choiMatrix_mem_channelChoiSystem_of_mem_scptpSubmodule`,
  `exists_mem_scptpSubmodule_choiMatrix_eq`, `scptpChoiEquiv`: linear isomorphism
  $R : SCPTP(d, r) \xrightarrow{\sim} S(d, r)$ sending $\phi \mapsto C_\phi$.
- `blockShuffleEquiv`, `isLinearMapCP_matrixOfMapsToMap_iff_choi_nonneg`,
  `isSCPTPMatrixNonneg_iff_map_scptpChoiEquiv_nonneg`, `isCompleteOrderIso_scptpChoiEquiv`,
  `isCompleteOrderIso_choiEquiv`: complete order isomorphisms $SCPTP(d, r) \cong S(d, r)$ and
  $\mathcal{L}(M_d, M_r) \cong M_d(M_r)$ via the Choi–Jamiołkowski correspondence.
- `span_nonneg_cstarMatrix_eq_top`, `channelChoiSystem_eq_top_of_unique`,
  `scptpSubmodule_eq_top_of_unique`, `evalOneEquiv`, `isCompleteOrderIso_evalOneEquiv`,
  `scptpEvalOneEquiv`, `isSCPTPMatrixNonneg_iff_map_scptpEvalOneEquiv_nonneg`,
  `isCompleteOrderIso_scptpEvalOneEquiv`: the $d = 1$ complete order isomorphisms
  $\mathcal{L}(M_1, M_r) \cong SCPTP(1, r) \cong M_r(\mathbb{C})$.
- `finrank_channelChoiSystem`, `finrank_scptpSubmodule`, `scptp_tensor_dim_diff`,
  `scptp_tensor_dim_diff_pos`, `finrank_scptpTensor_lt_finrank_scptpSubmodule`,
  `not_surjective_scptpTensorEmbed`, `IsSCPTPTensorMatrixNonneg`: dimension formula
  $\dim_{\mathbb{C}} SCPTP(d, r) = d^2 r^2 - d^2 + 1$, strictness of the tensor inclusion
  $SCPTP(d_1, r_1) \otimes SCPTP(d_2, r_2) \subsetneq SCPTP(d_1 d_2, r_1 r_2)$, and the induced
  tensor matrix order.

## Source correspondence

Formalizes `main.tex` (`arXiv:2210.00370v1`), lines 93–134:
the $d = 1$ discussion (line 93), the Choi complete order isomorphism (`\label{2.2}`, lines
96–125), and the tensor-inclusion dimension remark (lines 127–134).

-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder ComplexStarModule Kronecker Matrix MatrixOrder TensorProduct

namespace Papers.arxiv_2210_00370

/-! ### Complete Order Isomorphism $SCPTP(d, r) \cong S(d, r)$ (`\label{2.2}`) -/

section ChoiOrderIso

/-- The Choi matrix of every map in $SCPTP(d, r)$ lies in the block-trace operator subsystem
$S(d, r)$. -/
theorem choiMatrix_mem_channelChoiSystem_of_mem_scptpSubmodule
    {d r : Type*} [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
    {φ : CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix r r ℂ}
    (hφ : φ ∈ scptpSubmodule d r) :
    CStarMatrix.choiMatrix φ ∈ channelChoiSystem d r := by
  rw [scptpSubmodule_def d r] at hφ
  refine Submodule.span_induction (fun ψ hψ ↦ ?_) ?_ (fun _ _ _ _ h₁ h₂ ↦ ?_)
    (fun c _ _ h ↦ ?_) hφ
  · exact choiMatrix_mem_channelChoiSystem_of_isTracePreserving d r ((isCPTP_iff ψ).mp hψ).2
  · have h0 : CStarMatrix.choiMatrix (0 : CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix r r ℂ) = 0 := by
      ext; simp [CStarMatrix.choiMatrix_apply]
    rw [h0]
    exact zero_mem (channelChoiSystem d r)
  · have hadd : ∀ ψ₁ ψ₂ : CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix r r ℂ,
        CStarMatrix.choiMatrix (ψ₁ + ψ₂) =
          CStarMatrix.choiMatrix ψ₁ + CStarMatrix.choiMatrix ψ₂ := by
      intro ψ₁ ψ₂; ext; simp [CStarMatrix.choiMatrix_apply]
    rw [hadd]
    exact add_mem h₁ h₂
  · have hsmul : ∀ (c : ℂ) (ψ : CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix r r ℂ),
        CStarMatrix.choiMatrix (c • ψ) = c • CStarMatrix.choiMatrix ψ := by
      intro c ψ; ext; simp [CStarMatrix.choiMatrix_apply]
    rw [hsmul]
    exact (channelChoiSystem d r).carrier.smul_mem c h

private lemma choiEquiv_symm_mem_scptpSubmodule_of_nonneg
    {d r : Type*} [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r] [Nonempty d]
    {Q : CStarMatrix d d (CStarMatrix r r ℂ)}
    (hQ_mem : Q ∈ channelChoiSystem d r) (hQ_pos : 0 ≤ Q) :
    (CStarMatrix.choiEquiv (n := d) (A := CStarMatrix r r ℂ)).symm Q ∈ scptpSubmodule d r := by
  by_cases hQ0 : Q = 0
  · subst hQ0
    simp
  · obtain ⟨i₀⟩ := ‹Nonempty d›
    let Qflat := CStarMatrix.blockNonUnitalStarAlgEquiv Q
    have hflat_pos : 0 ≤ Qflat :=
      (CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff Q).mpr hQ_pos
    have hflat_ne : Qflat ≠ 0 := fun h ↦ hQ0 (CStarMatrix.blockNonUnitalStarAlgEquiv.injective
      (by simpa [Qflat] using h))
    have htr_ne : CStarMatrix.trace Qflat ≠ 0 :=
      mt (cstarTrace_eq_zero_iff_of_nonneg hflat_pos).mp hflat_ne
    have htr_nonneg : 0 ≤ CStarMatrix.trace Qflat := cstarTrace_nonneg_of_nonneg hflat_pos
    have htr_eq : CStarMatrix.trace Qflat = (Fintype.card d : ℂ) * CStarMatrix.trace (Q i₀ i₀) := by
      rw [cstarTrace_eq_sum, Fintype.sum_prod_type]
      have hrow : ∀ i : d,
          ∑ a : r, Qflat (i, a) (i, a) = CStarMatrix.trace (Q i₀ i₀) := fun i ↦ by
        have h1 : ∑ a : r, Qflat (i, a) (i, a) = CStarMatrix.trace (Q i i) := by
          rw [cstarTrace_eq_sum]; rfl
        exact h1.trans (((mem_channelChoiSystem_iff d r).mp hQ_mem).1 i i₀)
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    set t : ℂ := CStarMatrix.trace (Q i₀ i₀)
    have hd_pos : (0 : ℝ) < (Fintype.card d : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hre_nonneg : 0 ≤ t.re := by
      have hre : 0 ≤ (CStarMatrix.trace Qflat).re := (Complex.nonneg_iff.mp htr_nonneg).1
      rw [htr_eq, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
        sub_zero] at hre
      exact nonneg_of_mul_nonneg_right hre hd_pos
    have him_zero : t.im = 0 := by
      have him : 0 = (CStarMatrix.trace Qflat).im := (Complex.nonneg_iff.mp htr_nonneg).2
      rw [htr_eq, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul,
        add_zero] at him
      exact (mul_eq_zero.mp him.symm).resolve_left hd_pos.ne'
    have ht_real : (t.re : ℂ) = t := Complex.ext rfl him_zero.symm
    have hc_pos : 0 < t.re := by
      refine lt_of_le_of_ne hre_nonneg fun h0 ↦ htr_ne ?_
      have ht0 : t = 0 := by rw [← ht_real, ← h0, Complex.ofReal_zero]
      rw [htr_eq, ht0, mul_zero]
    set c : ℝ := t.re
    let ψ : CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix r r ℂ :=
      (CStarMatrix.choiEquiv (n := d) (A := CStarMatrix r r ℂ)).symm (c⁻¹ • Q)
    have hchoi_ψ : CStarMatrix.choiMatrix ψ = c⁻¹ • Q :=
      (CStarMatrix.choiEquiv (n := d) (A := CStarMatrix r r ℂ)).apply_symm_apply _
    have hψ_cp : IsLinearMapCP ψ := by
      rw [isLinearMapCP_iff_choiMatrix_nonneg, hchoi_ψ]
      exact smul_nonneg (inv_nonneg.mpr hc_pos.le) hQ_pos
    have hψ_tp : QuantumInformation.IsTracePreserving ψ := by
      rw [isTracePreserving_iff_choiMatrix, hchoi_ψ]
      ext i j
      rw [cstarBlockPartialTraceRight_apply, CStarMatrix.smul_apply, cstarTrace_real_smul,
        CStarMatrix.one_apply]
      by_cases hij : i = j
      · subst hij
        have hdiag : CStarMatrix.trace (Q i i) = (c : ℂ) :=
          (((mem_channelChoiSystem_iff d r).mp hQ_mem).1 i i₀).trans ht_real.symm
        simp only [↓reduceIte, hdiag, ← Complex.ofReal_mul,
          inv_mul_cancel₀ hc_pos.ne', Complex.ofReal_one]
      · simp [hij, ((mem_channelChoiSystem_iff d r).mp hQ_mem).2 i j hij]
    have hψ_mem : ψ ∈ scptpSubmodule d r :=
      mem_scptpSubmodule_of_isCPTP d r ((isCPTP_iff ψ).mpr ⟨hψ_cp, hψ_tp⟩)
    have hQ_scale : (CStarMatrix.choiEquiv (n := d) (A := CStarMatrix r r ℂ)).symm Q =
        (c : ℂ) • ψ := by
      rw [← map_smul]
      congr 1
      ext i j a b
      have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
      simp [Complex.real_smul, ← mul_assoc, mul_inv_cancel₀ hc0]
    rw [hQ_scale]
    exact (scptpSubmodule d r).smul_mem (c : ℂ) hψ_mem

/-- Every element of $S(d, r)$ is the Choi matrix of an element of $SCPTP(d, r)$ for nonempty $d$,
proved via the four-positive decomposition in operator systems. -/
theorem exists_mem_scptpSubmodule_choiMatrix_eq
    {d r : Type*} [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r] [Nonempty d]
    {P : CStarMatrix d d (CStarMatrix r r ℂ)} (hP : P ∈ channelChoiSystem d r) :
    ∃ φ ∈ scptpSubmodule d r, CStarMatrix.choiMatrix φ = P := by
  obtain ⟨P₁, P₂, P₃, P₄, h1m, h2m, h3m, h4m, h1p, h2p, h3p, h4p, hdecomp⟩ :=
    exists_four_pos_decomp_of_isOperatorSystem (channelChoiSystem d r) hP
  let e := CStarMatrix.choiEquiv (n := d) (A := CStarMatrix r r ℂ)
  refine ⟨e.symm P, ?_, e.apply_symm_apply P⟩
  have hlin : e.symm P = (e.symm P₁ - e.symm P₂) + Complex.I • (e.symm P₃ - e.symm P₄) := by
    rw [hdecomp, map_add, map_sub, map_smul, map_sub]
  rw [hlin]
  exact add_mem
    (sub_mem (choiEquiv_symm_mem_scptpSubmodule_of_nonneg h1m h1p)
      (choiEquiv_symm_mem_scptpSubmodule_of_nonneg h2m h2p))
    ((scptpSubmodule d r).smul_mem Complex.I
      (sub_mem (choiEquiv_symm_mem_scptpSubmodule_of_nonneg h3m h3p)
        (choiEquiv_symm_mem_scptpSubmodule_of_nonneg h4m h4p)))

/-- The Choi–Jamiołkowski `ℂ`-linear isomorphism $R : SCPTP(d, r) \xrightarrow{\sim} S(d, r)$
sending $\phi \mapsto C_\phi$. -/
def scptpChoiEquiv (d r : Type*) [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
    [Nonempty d] :
    scptpSubmodule d r ≃ₗ[ℂ] channelChoiSystem d r :=
  LinearEquiv.ofBijective
    { toFun := fun φ ↦ ⟨CStarMatrix.choiMatrix φ.1,
        choiMatrix_mem_channelChoiSystem_of_mem_scptpSubmodule φ.2⟩
      map_add' := fun φ ψ ↦ Subtype.ext (by ext; simp [CStarMatrix.choiMatrix_apply])
      map_smul' := fun c φ ↦ Subtype.ext (by ext; simp [CStarMatrix.choiMatrix_apply]) }
    ⟨fun φ ψ h ↦ Subtype.ext
        ((CStarMatrix.choiEquiv (n := d) (A := CStarMatrix r r ℂ)).injective
          (congrArg Subtype.val h)),
     fun P ↦ by
       obtain ⟨φ, hφ_mem, hφ_eq⟩ := exists_mem_scptpSubmodule_choiMatrix_eq P.2
       exact ⟨⟨φ, hφ_mem⟩, Subtype.ext hφ_eq⟩⟩

/-- Coercion of `scptpChoiEquiv d r φ` to the ambient block-matrix algebra yields the Choi matrix
$C_\phi$. -/
@[simp, grind =]
theorem coe_scptpChoiEquiv_apply (d r : Type*) [Fintype d] [DecidableEq d]
    [Fintype r] [DecidableEq r] [Nonempty d]
    (φ : scptpSubmodule d r) :
    (scptpChoiEquiv d r φ : CStarMatrix d d (CStarMatrix r r ℂ)) = CStarMatrix.choiMatrix φ.1 := by
  rfl

/-- The Choi matrix of `(scptpChoiEquiv d r).symm P` recovers $P$. -/
@[simp, grind =]
theorem choiMatrix_scptpChoiEquiv_symm (d r : Type*) [Fintype d] [DecidableEq d]
    [Fintype r] [DecidableEq r] [Nonempty d]
    (P : channelChoiSystem d r) :
    CStarMatrix.choiMatrix ((scptpChoiEquiv d r).symm P).1 =
      (P : CStarMatrix d d (CStarMatrix r r ℂ)) :=
  congrArg Subtype.val ((scptpChoiEquiv d r).apply_symm_apply P)

/-- Canonical block-shuffle non-unital `⋆`-algebra isomorphism
$M_m(M_n(A)) \simeq_{\star} M_n(M_m(A))$. -/
def blockShuffleEquiv (m n A : Type*) [Fintype m] [Fintype n]
    [NonUnitalNonAssocSemiring A] [StarRing A] [Module ℂ A] :
    CStarMatrix m m (CStarMatrix n n A) ≃⋆ₐ[ℂ] CStarMatrix n n (CStarMatrix m m A) where
  toFun X := CStarMatrix.ofMatrix fun k l ↦ CStarMatrix.ofMatrix fun i j ↦ X i j k l
  invFun Y := CStarMatrix.ofMatrix fun i j ↦ CStarMatrix.ofMatrix fun k l ↦ Y k l i j
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_mul' X Y := CStarMatrix.ext fun k l ↦ CStarMatrix.ext fun i j ↦ by
    simp only [CStarMatrix.mul_apply, CStarMatrix.sum_apply]
    exact Finset.sum_comm
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  map_star' X := CStarMatrix.ext fun k l ↦ CStarMatrix.ext fun i j ↦ by
    simp only [CStarMatrix.star_apply]
    rfl

/-- Entrywise evaluation of `blockShuffleEquiv`. -/
@[simp, grind =]
theorem blockShuffleEquiv_apply {m n A : Type*} [Fintype m] [Fintype n]
    [NonUnitalNonAssocSemiring A] [StarRing A] [Module ℂ A]
    (X : CStarMatrix m m (CStarMatrix n n A)) (k l : n) (i j : m) :
    blockShuffleEquiv m n A X k l i j = X i j k l := by rfl

/-- Entrywise evaluation of `(blockShuffleEquiv m n A).symm`. -/
@[simp, grind =]
theorem blockShuffleEquiv_symm_apply {m n A : Type*} [Fintype m] [Fintype n]
    [NonUnitalNonAssocSemiring A] [StarRing A] [Module ℂ A]
    (Y : CStarMatrix n n (CStarMatrix m m A)) (i j : m) (k l : n) :
    (blockShuffleEquiv m n A).symm Y i j k l = Y k l i j := by rfl

/-- `blockShuffleEquiv` preserves and reflects positivity. -/
@[simp]
theorem blockShuffleEquiv_nonneg_iff {m n A : Type*} [Fintype m] [Fintype n]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (X : CStarMatrix m m (CStarMatrix n n A)) :
    0 ≤ blockShuffleEquiv m n A X ↔ 0 ≤ X :=
  ⟨fun h ↦ (blockShuffleEquiv m n A).symm_apply_apply X ▸
      _root_.map_nonneg (blockShuffleEquiv m n A).symm.toNonUnitalStarAlgHom h,
   fun h ↦ _root_.map_nonneg (blockShuffleEquiv m n A).toNonUnitalStarAlgHom h⟩

private lemma choiMatrix_matrixOfMapsToMap_eq_blockShuffleEquiv
    {n d r : Type*} [Fintype n] [Fintype d] [DecidableEq d] [Fintype r]
    (M : CStarMatrix n n (CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix r r ℂ)) :
    CStarMatrix.choiMatrix (matrixOfMapsToMap M) =
      blockShuffleEquiv n d (CStarMatrix r r ℂ) (M.map CStarMatrix.choiMatrix) := by
  ext i j u v a b
  simp [CStarMatrix.choiMatrix_apply]

/-- Ambient Choi order equivalence: a matrix $(\phi_{ij})$ of linear maps $M_d \to M_r$ defines a
completely positive map $x \mapsto (\phi_{ij}(x))$ if and only if $(C_{\phi_{ij}}) \ge 0$. -/
theorem isLinearMapCP_matrixOfMapsToMap_iff_choi_nonneg
    {n d r : Type*} [Fintype n] [Fintype d] [DecidableEq d] [Fintype r]
    (M : CStarMatrix n n (CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix r r ℂ)) :
    IsLinearMapCP (matrixOfMapsToMap M) ↔ 0 ≤ M.map CStarMatrix.choiMatrix := by
  rw [isLinearMapCP_iff_choiMatrix_nonneg, choiMatrix_matrixOfMapsToMap_eq_blockShuffleEquiv,
    blockShuffleEquiv_nonneg_iff]

/-- Complete order equivalence on $SCPTP(d, r)$: a $k \times k$ matrix $(\phi_{ij})$ over
$SCPTP(d, r)$ is positive in the matrix order on $SCPTP(d, r)$ if and only if
$(C_{\phi_{ij}}) \ge 0$ in $M_k(S(d, r))$. -/
theorem isSCPTPMatrixNonneg_iff_map_scptpChoiEquiv_nonneg
    {d r : Type*} [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
    [Nonempty d] {k : ℕ}
    (M : CStarMatrix (Fin k) (Fin k) (scptpSubmodule d r)) :
    IsSCPTPMatrixNonneg M ↔
      0 ≤ (M.map (scptpChoiEquiv d r)).map (channelChoiSystem d r).subtype := by
  have hmat : scptpMatrixToMap M = matrixOfMapsToMap (M.map Subtype.val) := by
    ext x i j a b
    simp
  rw [isSCPTPMatrixNonneg_iff, hmat, isLinearMapCP_matrixOfMapsToMap_iff_choi_nonneg]
  have hmap : (M.map Subtype.val).map CStarMatrix.choiMatrix =
      (M.map (scptpChoiEquiv d r)).map (channelChoiSystem d r).subtype := by
    ext i j u v a b
    simp
  rw [hmap]

/-- Complete order isomorphism between `scptpSubmodule d r` (equipped with its matrix order) and
`channelChoiSystem d r` via `scptpChoiEquiv`. -/
theorem isCompleteOrderIso_scptpChoiEquiv
    (d r : Type*) [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r] [Nonempty d] :
    (∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (scptpSubmodule d r)),
      IsSCPTPMatrixNonneg M ↔
        0 ≤ (M.map (scptpChoiEquiv d r)).map (channelChoiSystem d r).subtype) ∧
      Function.Surjective (scptpChoiEquiv d r) :=
  ⟨fun _ M ↦ isSCPTPMatrixNonneg_iff_map_scptpChoiEquiv_nonneg M,
    (scptpChoiEquiv d r).surjective⟩

/-- Complete order isomorphism $\phi \mapsto C_\phi$ between
$\mathcal{L}(M_d(\mathbb{C}), M_r(\mathbb{C}))$ and $M_d(M_r(\mathbb{C}))$. -/
theorem isCompleteOrderIso_choiEquiv
    (d r : Type*) [Fintype d] [DecidableEq d] [Fintype r] :
    (∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix r r ℂ)),
      IsLinearMapCP (matrixOfMapsToMap M) ↔
        0 ≤ M.map (CStarMatrix.choiEquiv (n := d) (A := CStarMatrix r r ℂ))) ∧
      Function.Surjective (CStarMatrix.choiEquiv (n := d) (A := CStarMatrix r r ℂ)) :=
  ⟨fun _ M ↦ isLinearMapCP_matrixOfMapsToMap_iff_choi_nonneg M,
    (CStarMatrix.choiEquiv (n := d) (A := CStarMatrix r r ℂ)).surjective⟩

end ChoiOrderIso

/-! ### The $d = 1$ Special Case -/

section DimOne

/-- Positive semidefinite matrices span the full matrix space $M_r(\mathbb{C})$. -/
theorem span_nonneg_cstarMatrix_eq_top (r : Type*) [Fintype r] :
    Submodule.span ℂ {X : CStarMatrix r r ℂ | 0 ≤ X} = ⊤ := by
  classical
  rw [Submodule.eq_top_iff']
  intro X
  obtain ⟨P₁, P₂, P₃, P₄, _, _, _, _, h1, h2, h3, h4, hdecomp⟩ :=
    exists_four_pos_decomp_of_isOperatorSystem
      (⊤ : OperatorSubsystem (CStarMatrix r r ℂ)) (OperatorSubsystem.mem_top X)
  rw [hdecomp]
  exact Submodule.add_mem _
    (Submodule.sub_mem _ (Submodule.subset_span h1) (Submodule.subset_span h2))
    (Submodule.smul_mem _ _
      (Submodule.sub_mem _ (Submodule.subset_span h3) (Submodule.subset_span h4)))

/-- When `Unique d` (in particular $d = \mathrm{Fin}\,1$), $S(d, r) = \top$. -/
theorem channelChoiSystem_eq_top_of_unique
    (d r : Type*) [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r] [Unique d] :
    channelChoiSystem d r = ⊤ := by
  ext P
  simp only [OperatorSubsystem.mem_top, iff_true, mem_channelChoiSystem_iff d r]
  refine ⟨fun i j ↦ ?_, fun i j hij ↦ False.elim (hij (Subsingleton.elim i j))⟩
  rw [Subsingleton.elim i j]

/-- When `Unique d`, $SCPTP(d, r) = \top$. -/
theorem scptpSubmodule_eq_top_of_unique
    (d r : Type*) [Fintype d] [Fintype r] [Unique d] :
    scptpSubmodule d r = ⊤ := by
  classical
  ext φ
  simp only [Submodule.mem_top, iff_true]
  have hchoi : CStarMatrix.choiMatrix φ ∈ channelChoiSystem d r := by
    rw [channelChoiSystem_eq_top_of_unique]
    exact OperatorSubsystem.mem_top _
  obtain ⟨ψ, hψ_mem, hψ_eq⟩ := exists_mem_scptpSubmodule_choiMatrix_eq hchoi
  have hφψ : φ = ψ :=
    (CStarMatrix.choiEquiv (n := d) (A := CStarMatrix r r ℂ)).injective hψ_eq.symm
  rwa [hφψ]

/-- Evaluation at the identity $\phi \mapsto \phi(1)$ as a `ℂ`-linear isomorphism
$\mathcal{L}(M_d, M_r) \simeq_{\mathbb{C}} M_r$ whenever `Unique d`. -/
def evalOneEquiv (d r : Type*) [Unique d] :
    (CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix r r ℂ) ≃ₗ[ℂ] CStarMatrix r r ℂ where
  toFun φ := φ 1
  invFun A :=
    { toFun := fun X ↦ X default default • A
      map_add' := fun X Y ↦ by simp [add_smul]
      map_smul' := fun c X ↦ by simp [smul_smul] }
  left_inv φ := by
    ext X a b
    have hX : X = X default default • (1 : CStarMatrix d d ℂ) := by
      ext i j
      rw [Subsingleton.elim i default, Subsingleton.elim j default]
      simp
    conv_rhs => rw [hX, map_smul]
    rfl
  right_inv A := by
    change (1 : CStarMatrix d d ℂ) default default • A = A
    simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Applying `evalOneEquiv` evaluates a linear map at $1$. -/
@[simp, grind =]
theorem evalOneEquiv_apply {d r : Type*} [Unique d]
    (φ : CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix r r ℂ) :
    evalOneEquiv d r φ = φ 1 := by rfl

/-- When `Unique d`, a matrix $(\phi_{ij})$ over $\mathcal{L}(M_d, M_r)$ defines a completely
positive map $x \mapsto (\phi_{ij}(x))$ if and only if $(\phi_{ij}(1)) \ge 0$ in $M_k(M_r)$. -/
theorem isLinearMapCP_matrixOfMapsToMap_iff_map_evalOneEquiv_nonneg
    {d r : Type*} [Fintype d] [Fintype r] [Unique d] {k : ℕ}
    (M : CStarMatrix (Fin k) (Fin k) (CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix r r ℂ)) :
    IsLinearMapCP (matrixOfMapsToMap M) ↔ 0 ≤ M.map (evalOneEquiv d r) := by
  classical
  rw [isLinearMapCP_matrixOfMapsToMap_iff_choi_nonneg]
  let e : CStarMatrix (Fin k) (Fin k) (CStarMatrix d d (CStarMatrix r r ℂ)) ≃⋆ₐ[ℂ]
      CStarMatrix (Fin k) (Fin k) (CStarMatrix r r ℂ) :=
    { toFun := fun X ↦ CStarMatrix.ofMatrix fun i j ↦ X i j default default
      invFun := fun Y ↦ CStarMatrix.ofMatrix fun i j ↦
        CStarMatrix.ofMatrix fun _ _ ↦ Y i j
      left_inv := fun X ↦ by
        ext i j u v a b
        rw [Subsingleton.elim u default, Subsingleton.elim v default]
        rfl
      right_inv := fun _ ↦ by ext; rfl
      map_mul' := fun X Y ↦ CStarMatrix.ext fun i j ↦ by
        simp only [CStarMatrix.mul_apply]
        change (∑ p : Fin k, X i p * Y p j) default default =
          ∑ p : Fin k, X i p default default * Y p j default default
        simp only [CStarMatrix.sum_apply, CStarMatrix.mul_apply, Fintype.sum_unique]
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl
      map_star' := fun X ↦ CStarMatrix.ext fun i j ↦ by
        simp only [CStarMatrix.star_apply]
        rfl }
  have h1 : (1 : CStarMatrix d d ℂ) = CStarMatrix.stdBasis default default := by
    ext u v
    rw [Subsingleton.elim u default, Subsingleton.elim v default]
    simp [CStarMatrix.stdBasis_apply]
  have heq : e (M.map CStarMatrix.choiMatrix) = M.map (evalOneEquiv d r) :=
    CStarMatrix.ext fun i j ↦ by
      simp [e, CStarMatrix.choiMatrix_apply, ← h1]
      rfl
  rw [← heq]
  exact ⟨fun h ↦ _root_.map_nonneg e.toNonUnitalStarAlgHom h,
    fun h ↦ e.symm_apply_apply (M.map CStarMatrix.choiMatrix) ▸
      _root_.map_nonneg e.symm.toNonUnitalStarAlgHom h⟩

/-- Complete order isomorphism $\mathcal{L}(M_d(\mathbb{C}), M_r(\mathbb{C})) \cong M_r(\mathbb{C})$
via $\phi \mapsto \phi(1)$ whenever `Unique d`. -/
theorem isCompleteOrderIso_evalOneEquiv
    (d r : Type*) [Fintype d] [Fintype r] [Unique d] :
    (∀ (k : ℕ)
      (M : CStarMatrix (Fin k) (Fin k) (CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix r r ℂ)),
      IsLinearMapCP (matrixOfMapsToMap M) ↔ 0 ≤ M.map (evalOneEquiv d r)) ∧
      Function.Surjective (evalOneEquiv d r) :=
  ⟨fun _ M ↦ isLinearMapCP_matrixOfMapsToMap_iff_map_evalOneEquiv_nonneg M,
    (evalOneEquiv d r).surjective⟩

/-- Complete order isomorphism $SCPTP(d, r) \simeq_{\mathbb{C}} M_r(\mathbb{C})$ sending
$\phi \mapsto \phi(1)$ whenever `Unique d`. -/
def scptpEvalOneEquiv (d r : Type*) [Fintype d] [Fintype r] [Unique d] :
    scptpSubmodule d r ≃ₗ[ℂ] CStarMatrix r r ℂ :=
  (LinearEquiv.ofTop (scptpSubmodule d r) (scptpSubmodule_eq_top_of_unique d r)).trans
    (evalOneEquiv d r)

/-- Applying `scptpEvalOneEquiv` evaluates the underlying map at $1$. -/
@[simp, grind =]
theorem scptpEvalOneEquiv_apply {d r : Type*} [Fintype d] [Fintype r] [Unique d]
    (φ : scptpSubmodule d r) :
    scptpEvalOneEquiv d r φ = φ.1 1 := by
  simp [scptpEvalOneEquiv]

/-- When `Unique d`, a matrix $(\phi_{ij})$ over $SCPTP(d, r)$ is positive if and only if
$(\phi_{ij}(1)) \ge 0$ in $M_k(M_r)$. -/
theorem isSCPTPMatrixNonneg_iff_map_scptpEvalOneEquiv_nonneg
    {d r : Type*} [Fintype d] [Fintype r] [Unique d] {k : ℕ}
    (M : CStarMatrix (Fin k) (Fin k) (scptpSubmodule d r)) :
    IsSCPTPMatrixNonneg M ↔ 0 ≤ M.map (scptpEvalOneEquiv d r) := by
  classical
  rw [isSCPTPMatrixNonneg_iff_map_scptpChoiEquiv_nonneg]
  let e : CStarMatrix (Fin k) (Fin k) (CStarMatrix d d (CStarMatrix r r ℂ)) ≃⋆ₐ[ℂ]
      CStarMatrix (Fin k) (Fin k) (CStarMatrix r r ℂ) :=
    { toFun := fun X ↦ CStarMatrix.ofMatrix fun i j ↦ X i j default default
      invFun := fun Y ↦ CStarMatrix.ofMatrix fun i j ↦
        CStarMatrix.ofMatrix fun _ _ ↦ Y i j
      left_inv := fun X ↦ by
        ext i j u v a b
        rw [Subsingleton.elim u default, Subsingleton.elim v default]
        rfl
      right_inv := fun _ ↦ by ext; rfl
      map_mul' := fun X Y ↦ CStarMatrix.ext fun i j ↦ by
        simp only [CStarMatrix.mul_apply]
        change (∑ p : Fin k, X i p * Y p j) default default =
          ∑ p : Fin k, X i p default default * Y p j default default
        simp only [CStarMatrix.sum_apply, CStarMatrix.mul_apply, Fintype.sum_unique]
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl
      map_star' := fun X ↦ CStarMatrix.ext fun i j ↦ by
        simp only [CStarMatrix.star_apply]
        rfl }
  have h1 : (1 : CStarMatrix d d ℂ) = CStarMatrix.stdBasis default default := by
    ext u v
    rw [Subsingleton.elim u default, Subsingleton.elim v default]
    simp [CStarMatrix.stdBasis_apply]
  have heq : e ((M.map (scptpChoiEquiv d r)).map (channelChoiSystem d r).subtype) =
      M.map (scptpEvalOneEquiv d r) := CStarMatrix.ext fun i j ↦ by
    simp [e, CStarMatrix.choiMatrix_apply, ← h1]
    rfl
  rw [← heq]
  exact ⟨fun h ↦ _root_.map_nonneg e.toNonUnitalStarAlgHom h,
    fun h ↦ e.symm_apply_apply
      ((M.map (scptpChoiEquiv d r)).map (channelChoiSystem d r).subtype) ▸
      _root_.map_nonneg e.symm.toNonUnitalStarAlgHom h⟩

/-- Complete order isomorphism $SCPTP(d, r) \cong M_r(\mathbb{C})$ via $\phi \mapsto \phi(1)$
whenever `Unique d`. -/
theorem isCompleteOrderIso_scptpEvalOneEquiv
    (d r : Type*) [Fintype d] [Fintype r] [Unique d] :
    (∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (scptpSubmodule d r)),
      IsSCPTPMatrixNonneg M ↔ 0 ≤ M.map (scptpEvalOneEquiv d r)) ∧
      Function.Surjective (scptpEvalOneEquiv d r) :=
  ⟨fun _ M ↦ isSCPTPMatrixNonneg_iff_map_scptpEvalOneEquiv_nonneg M,
    (scptpEvalOneEquiv d r).surjective⟩

/-- Specialization of $S(1, r) = \top$ to `Fin 1`. -/
theorem channelChoiSystem_fin_one_eq_top (r : Type*) [Fintype r] [DecidableEq r] :
    channelChoiSystem (Fin 1) r = ⊤ :=
  channelChoiSystem_eq_top_of_unique (Fin 1) r

/-- Specialization of $SCPTP(1, r) = \top$ to `Fin 1`. -/
theorem scptpSubmodule_fin_one_eq_top (r : Type*) [Fintype r] :
    scptpSubmodule (Fin 1) r = ⊤ :=
  scptpSubmodule_eq_top_of_unique (Fin 1) r

end DimOne

/-! ### Dimension Count and Strict Tensor Inclusion -/

section DimensionCount

private def cstarMatrixLinearEquivMatrix (m n : Type*) :
    CStarMatrix m n ℂ ≃ₗ[ℂ] Matrix m n ℂ where
  toFun := CStarMatrix.ofMatrix.symm
  invFun := CStarMatrix.ofMatrix
  left_inv := CStarMatrix.ofMatrix.apply_symm_apply
  right_inv := CStarMatrix.ofMatrix.symm_apply_apply
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def blockCStarMatrixLinearEquiv (d r : Type*) [Fintype d] [Fintype r] :
    CStarMatrix d d (CStarMatrix r r ℂ) ≃ₗ[ℂ] CStarMatrix (d × r) (d × r) ℂ where
  toFun := CStarMatrix.blockNonUnitalStarAlgEquiv
  invFun := CStarMatrix.blockNonUnitalStarAlgEquiv.symm
  left_inv := CStarMatrix.blockNonUnitalStarAlgEquiv.left_inv
  right_inv := CStarMatrix.blockNonUnitalStarAlgEquiv.right_inv
  map_add' := map_add CStarMatrix.blockNonUnitalStarAlgEquiv
  map_smul' := map_smul CStarMatrix.blockNonUnitalStarAlgEquiv

private lemma finrank_cstarMatrix_complex (m n : Type*) [Fintype m] [Fintype n] :
    Module.finrank ℂ (CStarMatrix m n ℂ) = Fintype.card m * Fintype.card n := by
  rw [(cstarMatrixLinearEquivMatrix m n).finrank_eq, Module.finrank_matrix, Module.finrank_self,
    mul_one]

private lemma finite_cstarMatrix_linearMap (d r : Type*) [Finite d] [Finite r] :
    Module.Finite ℂ (CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix r r ℂ) := by
  classical
  cases nonempty_fintype d
  cases nonempty_fintype r
  exact Module.Finite.equiv
    (((CStarMatrix.choiEquiv (n := d) (A := CStarMatrix r r ℂ)).trans
      (blockCStarMatrixLinearEquiv d r)).trans
        (cstarMatrixLinearEquivMatrix (d × r) (d × r))).symm

/-- Dimension formula $\dim_{\mathbb{C}} S(d, r) = d^2 r^2 - d^2 + 1$ for nonempty finite
$d, r$. -/
theorem finrank_channelChoiSystem
    (d r : Type*) [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
    [Nonempty d] [Nonempty r] :
    Module.finrank ℂ (channelChoiSystem d r) =
      Fintype.card d ^ 2 * Fintype.card r ^ 2 - Fintype.card d ^ 2 + 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty d›
  obtain ⟨a₀⟩ := ‹Nonempty r›
  have : Module.Finite ℂ (CStarMatrix d d ℂ) :=
    Module.Finite.equiv (cstarMatrixLinearEquivMatrix d d).symm
  have : Module.Finite ℂ (CStarMatrix d d (CStarMatrix r r ℂ)) :=
    Module.Finite.equiv
      ((blockCStarMatrixLinearEquiv d r).trans
        (cstarMatrixLinearEquivMatrix (d × r) (d × r))).symm
  let Ψ : CStarMatrix d d (CStarMatrix r r ℂ) →ₗ[ℂ] CStarMatrix d d ℂ :=
    { toFun := fun P ↦ cstarBlockPartialTraceRight P - CStarMatrix.trace (P i₀ i₀) • 1
      map_add' := fun P Q ↦ by simp [sub_add_sub_comm, add_smul]
      map_smul' := fun c P ↦ by simp [smul_sub, smul_smul] }
  have hΨ_apply (P : CStarMatrix d d (CStarMatrix r r ℂ)) :
      Ψ P = cstarBlockPartialTraceRight P - CStarMatrix.trace (P i₀ i₀) • 1 := rfl
  have hker : LinearMap.ker Ψ = (channelChoiSystem d r).carrier := by
    ext P
    rw [LinearMap.mem_ker, hΨ_apply, sub_eq_zero, OperatorSubsystem.mem_carrier,
      mem_channelChoiSystem_iff_partialTrace_eq_smul_one d r]
    constructor
    · intro h
      exact ⟨CStarMatrix.trace (P i₀ i₀), h⟩
    · rintro ⟨c, hc⟩
      have hi₀ := congrArg (fun M ↦ M i₀ i₀) hc
      simp only [cstarBlockPartialTraceRight_apply, CStarMatrix.smul_apply, CStarMatrix.one_apply,
        ↓reduceIte, smul_eq_mul, mul_one] at hi₀
      rw [hc, hi₀]
  let ev : CStarMatrix d d ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun M ↦ M i₀ i₀
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hev_apply (M : CStarMatrix d d ℂ) : ev M = M i₀ i₀ := rfl
  have hrange : LinearMap.range Ψ = LinearMap.ker ev := by
    ext M
    rw [LinearMap.mem_range, LinearMap.mem_ker, hev_apply]
    constructor
    · rintro ⟨P, rfl⟩
      rw [hΨ_apply]
      simp
    · intro hM
      let P₀ : CStarMatrix d d (CStarMatrix r r ℂ) :=
        CStarMatrix.ofMatrix fun i j ↦ M i j • CStarMatrix.stdBasis a₀ a₀
      have hP₀_entry (i j : d) : P₀ i j = M i j • CStarMatrix.stdBasis a₀ a₀ := rfl
      refine ⟨P₀, ?_⟩
      rw [hΨ_apply]
      have hpt : cstarBlockPartialTraceRight P₀ = M := by
        ext i j
        rw [cstarBlockPartialTraceRight_apply, hP₀_entry]
        simp
      have htr0 : CStarMatrix.trace (P₀ i₀ i₀) = 0 := by
        rw [hP₀_entry, hM, zero_smul, CStarMatrix.trace_zero]
      rw [hpt, htr0, zero_smul, sub_zero]
  have hev_surj : Function.Surjective ev := fun c ↦
    ⟨c • CStarMatrix.stdBasis i₀ i₀, by rw [hev_apply]; simp [CStarMatrix.stdBasis_apply]⟩
  have hfin_ev : Module.finrank ℂ (LinearMap.range ev) = 1 := by
    rw [LinearMap.range_eq_top.mpr hev_surj, finrank_top, Module.finrank_self]
  have hrn1 := LinearMap.finrank_range_add_finrank_ker ev
  rw [hfin_ev, ← hrange, finrank_cstarMatrix_complex d d, ← sq] at hrn1
  have hrn2 := LinearMap.finrank_range_add_finrank_ker Ψ
  have hdom : Module.finrank ℂ (CStarMatrix d d (CStarMatrix r r ℂ)) =
      Fintype.card d ^ 2 * Fintype.card r ^ 2 := by
    rw [(blockCStarMatrixLinearEquiv d r).finrank_eq,
      finrank_cstarMatrix_complex, Fintype.card_prod]
    ring
  rw [hker, hdom] at hrn2
  have hd_pos : 1 ≤ Fintype.card d ^ 2 := Nat.one_le_pow 2 _ Fintype.card_pos
  have hr_pos : 1 ≤ Fintype.card r ^ 2 := Nat.one_le_pow 2 _ Fintype.card_pos
  have hmul_ge : Fintype.card d ^ 2 ≤ Fintype.card d ^ 2 * Fintype.card r ^ 2 :=
    Nat.le_mul_of_pos_right _ hr_pos
  change Module.finrank ℂ (LinearMap.range Ψ) +
    Module.finrank ℂ (channelChoiSystem d r) = _ at hrn2
  omega

/-- Dimension formula $\dim_{\mathbb{C}} SCPTP(d, r) = d^2 r^2 - d^2 + 1$. -/
theorem finrank_scptpSubmodule
    (d r : Type*) [Fintype d] [Fintype r] [Nonempty d] [Nonempty r] :
    Module.finrank ℂ (scptpSubmodule d r) =
      Fintype.card d ^ 2 * Fintype.card r ^ 2 - Fintype.card d ^ 2 + 1 := by
  classical
  rw [(scptpChoiEquiv d r).finrank_eq, finrank_channelChoiSystem]

/-- Algebraic dimension-difference identity and nonnegativity between
$SCPTP(d_1 d_2, r_1 r_2)$ and $SCPTP(d_1, r_1) \otimes SCPTP(d_2, r_2)$ for
$d_1, d_2, r_1, r_2 \ge 1$. -/
theorem scptp_tensor_dim_diff (d₁ d₂ r₁ r₂ : ℤ)
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) :
    (d₁ ^ 2 * d₂ ^ 2 * r₁ ^ 2 * r₂ ^ 2 - d₁ ^ 2 * d₂ ^ 2 + 1) -
        (d₁ ^ 2 * r₁ ^ 2 - d₁ ^ 2 + 1) * (d₂ ^ 2 * r₂ ^ 2 - d₂ ^ 2 + 1) =
      d₁ ^ 2 * d₂ ^ 2 * (r₁ ^ 2 + r₂ ^ 2 - 2) - d₁ ^ 2 * (r₁ ^ 2 - 1) -
        d₂ ^ 2 * (r₂ ^ 2 - 1) ∧
    0 ≤ d₁ ^ 2 * d₂ ^ 2 * (r₁ ^ 2 + r₂ ^ 2 - 2) - d₁ ^ 2 * (r₁ ^ 2 - 1) -
        d₂ ^ 2 * (r₂ ^ 2 - 1) := by
  have hid : (d₁ ^ 2 * d₂ ^ 2 * r₁ ^ 2 * r₂ ^ 2 - d₁ ^ 2 * d₂ ^ 2 + 1) -
      (d₁ ^ 2 * r₁ ^ 2 - d₁ ^ 2 + 1) * (d₂ ^ 2 * r₂ ^ 2 - d₂ ^ 2 + 1) =
      d₁ ^ 2 * d₂ ^ 2 * (r₁ ^ 2 + r₂ ^ 2 - 2) - d₁ ^ 2 * (r₁ ^ 2 - 1) -
        d₂ ^ 2 * (r₂ ^ 2 - 1) := by
    ring
  have hfac : d₁ ^ 2 * d₂ ^ 2 * (r₁ ^ 2 + r₂ ^ 2 - 2) - d₁ ^ 2 * (r₁ ^ 2 - 1) -
      d₂ ^ 2 * (r₂ ^ 2 - 1) =
      (d₁ ^ 2 - 1) * d₂ ^ 2 * (r₂ ^ 2 - 1) + d₁ ^ 2 * (d₂ ^ 2 - 1) * (r₁ ^ 2 - 1) := by
    ring
  refine ⟨hid, ?_⟩
  rw [hfac]
  have hd₁' : 0 ≤ d₁ ^ 2 - 1 := by nlinarith
  have hd₂' : 0 ≤ d₂ ^ 2 - 1 := by nlinarith
  have hr₁' : 0 ≤ r₁ ^ 2 - 1 := by nlinarith
  have hr₂' : 0 ≤ r₂ ^ 2 - 1 := by nlinarith
  positivity

/-- Strict positivity of the dimension difference
$d_1^2 d_2^2 (r_1^2 + r_2^2 - 2) - d_1^2 (r_1^2 - 1) - d_2^2 (r_2^2 - 1)$ whenever
$d_1, d_2, r_1, r_2 \ge 1$ and $(2 \le d_2 \wedge 2 \le r_1) \vee (2 \le d_1 \wedge 2 \le r_2)$. -/
theorem scptp_tensor_dim_diff_pos (d₁ d₂ r₁ r₂ : ℤ)
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (hstrict : (2 ≤ d₂ ∧ 2 ≤ r₁) ∨ (2 ≤ d₁ ∧ 2 ≤ r₂)) :
    0 < d₁ ^ 2 * d₂ ^ 2 * (r₁ ^ 2 + r₂ ^ 2 - 2) - d₁ ^ 2 * (r₁ ^ 2 - 1) -
        d₂ ^ 2 * (r₂ ^ 2 - 1) := by
  have hfac : d₁ ^ 2 * d₂ ^ 2 * (r₁ ^ 2 + r₂ ^ 2 - 2) - d₁ ^ 2 * (r₁ ^ 2 - 1) -
      d₂ ^ 2 * (r₂ ^ 2 - 1) =
      (d₁ ^ 2 - 1) * d₂ ^ 2 * (r₂ ^ 2 - 1) + d₁ ^ 2 * (d₂ ^ 2 - 1) * (r₁ ^ 2 - 1) := by
    ring
  rw [hfac]
  have hd₁' : 0 ≤ d₁ ^ 2 - 1 := by nlinarith
  have hd₂' : 0 ≤ d₂ ^ 2 - 1 := by nlinarith
  have hr₁' : 0 ≤ r₁ ^ 2 - 1 := by nlinarith
  have hr₂' : 0 ≤ r₂ ^ 2 - 1 := by nlinarith
  rcases hstrict with ⟨hd₂s, hr₁s⟩ | ⟨hd₁s, hr₂s⟩
  · have hd₂p : 0 < d₂ ^ 2 - 1 := by nlinarith
    have hr₁p : 0 < r₁ ^ 2 - 1 := by nlinarith
    have hterm1 : 0 ≤ (d₁ ^ 2 - 1) * d₂ ^ 2 * (r₂ ^ 2 - 1) := by positivity
    have hterm2 : 0 < d₁ ^ 2 * (d₂ ^ 2 - 1) * (r₁ ^ 2 - 1) := by positivity
    linarith
  · have hd₁p : 0 < d₁ ^ 2 - 1 := by nlinarith
    have hr₂p : 0 < r₂ ^ 2 - 1 := by nlinarith
    have hterm1 : 0 < (d₁ ^ 2 - 1) * d₂ ^ 2 * (r₂ ^ 2 - 1) := by positivity
    have hterm2 : 0 ≤ d₁ ^ 2 * (d₂ ^ 2 - 1) * (r₁ ^ 2 - 1) := by positivity
    linarith

/-- Strict dimension inequality between $SCPTP(d_1, r_1) \otimes SCPTP(d_2, r_2)$ and
$SCPTP(d_1 \times d_2, r_1 \times r_2)$ whenever $(d_1 > 1 \wedge r_2 > 1)$ or
$(d_2 > 1 \wedge r_1 > 1)$. -/
theorem finrank_scptpTensor_lt_finrank_scptpSubmodule
    (d₁ r₁ d₂ r₂ : Type*) [Fintype d₁] [Fintype r₁] [Fintype d₂] [Fintype r₂]
    [Nonempty d₁] [Nonempty r₁] [Nonempty d₂] [Nonempty r₂]
    (hstrict : (1 < Fintype.card d₁ ∧ 1 < Fintype.card r₂) ∨
      (1 < Fintype.card d₂ ∧ 1 < Fintype.card r₁)) :
    Module.finrank ℂ (scptpSubmodule d₁ r₁ ⊗[ℂ] scptpSubmodule d₂ r₂) <
      Module.finrank ℂ (scptpSubmodule (d₁ × d₂) (r₁ × r₂)) := by
  rw [Module.finrank_tensorProduct, finrank_scptpSubmodule, finrank_scptpSubmodule,
    finrank_scptpSubmodule]
  zify [Nat.one_le_pow 2 _ Fintype.card_pos,
    Nat.le_mul_of_pos_right _ (Nat.one_le_pow 2 _ Fintype.card_pos)]
  rw [Fintype.card_prod, Fintype.card_prod]
  push_cast
  set a₁ : ℤ := (Fintype.card d₁ : ℤ)
  set a₂ : ℤ := (Fintype.card d₂ : ℤ)
  set b₁ : ℤ := (Fintype.card r₁ : ℤ)
  set b₂ : ℤ := (Fintype.card r₂ : ℤ)
  have ha₁ : 1 ≤ a₁ := Nat.one_le_cast.mpr Fintype.card_pos
  have ha₂ : 1 ≤ a₂ := Nat.one_le_cast.mpr Fintype.card_pos
  have hb₁ : 1 ≤ b₁ := Nat.one_le_cast.mpr Fintype.card_pos
  have hb₂ : 1 ≤ b₂ := Nat.one_le_cast.mpr Fintype.card_pos
  have hstrictℤ : (2 ≤ a₂ ∧ 2 ≤ b₁) ∨ (2 ≤ a₁ ∧ 2 ≤ b₂) := by
    rcases hstrict with ⟨hd₁, hr₂⟩ | ⟨hd₂, hr₁⟩
    · right
      have h1 : (1 : ℤ) < a₁ := Nat.one_lt_cast.mpr hd₁
      have h2 : (1 : ℤ) < b₂ := Nat.one_lt_cast.mpr hr₂
      exact ⟨by omega, by omega⟩
    · left
      have h1 : (1 : ℤ) < a₂ := Nat.one_lt_cast.mpr hd₂
      have h2 : (1 : ℤ) < b₁ := Nat.one_lt_cast.mpr hr₁
      exact ⟨by omega, by omega⟩
  have hpos := scptp_tensor_dim_diff_pos a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂ hstrictℤ
  have hid := (scptp_tensor_dim_diff a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂).1
  have hmul : (a₁ * a₂) ^ 2 * (b₁ * b₂) ^ 2 - (a₁ * a₂) ^ 2 + 1 =
      a₁ ^ 2 * a₂ ^ 2 * b₁ ^ 2 * b₂ ^ 2 - a₁ ^ 2 * a₂ ^ 2 + 1 := by ring
  linarith

private def singleMatrixLinearMap (d r : Type*) [Fintype d] [DecidableEq d]
    [DecidableEq r] (i j : d) (a b : r) :
    CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix r r ℂ :=
  (CStarMatrix.choiEquiv (n := d) (A := CStarMatrix r r ℂ)).symm
    (CStarMatrix.ofMatrix fun i' j' ↦ if i' = i ∧ j' = j then CStarMatrix.stdBasis a b else 0)

private lemma choiMatrix_singleMatrixLinearMap_apply {d r : Type*} [Fintype d] [DecidableEq d]
    [DecidableEq r] (i j i' j' : d) (a b a' b' : r) :
    CStarMatrix.choiMatrix (singleMatrixLinearMap d r i j a b) i' j' a' b' =
      if i' = i ∧ j' = j then (if a' = a ∧ b' = b then 1 else 0) else 0 := by
  have h : CStarMatrix.choiMatrix (singleMatrixLinearMap d r i j a b) =
      CStarMatrix.ofMatrix fun p q ↦ if p = i ∧ q = j then CStarMatrix.stdBasis a b else 0 :=
    (CStarMatrix.choiEquiv (n := d) (A := CStarMatrix r r ℂ)).apply_symm_apply _
  rw [h]
  change (if i' = i ∧ j' = j then CStarMatrix.stdBasis a b else 0) a' b' = _
  by_cases hij : i' = i ∧ j' = j
  · simp [hij, CStarMatrix.stdBasis_apply, eq_comm]
  · simp [hij]

private lemma sum_singleMatrixLinearMap_eq {d r : Type*} [Fintype d] [DecidableEq d]
    [Fintype r] [DecidableEq r] (φ : CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix r r ℂ) :
    ∑ i : d, ∑ j : d, ∑ a : r, ∑ b : r,
      φ (CStarMatrix.stdBasis i j) a b • singleMatrixLinearMap d r i j a b = φ := by
  apply (CStarMatrix.choiEquiv (n := d) (A := CStarMatrix r r ℂ)).injective
  rw [map_sum]
  simp_rw [map_sum, map_smul]
  ext i' j' a' b'
  simp only [CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
    CStarMatrix.choiEquiv_apply, choiMatrix_singleMatrixLinearMap_apply]
  rw [Finset.sum_eq_single i']
  · rw [Finset.sum_eq_single j']
    · rw [Finset.sum_eq_single a']
      · rw [Finset.sum_eq_single b']
        · simp [CStarMatrix.choiMatrix_apply]
        · intro b _ hb; simp [hb.symm]
        · intro hb; exact False.elim (hb (Finset.mem_univ b'))
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp [ha.symm]
      · intro ha; exact False.elim (ha (Finset.mem_univ a'))
    · intro j _ hj
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      simp [hj.symm]
    · intro hj; exact False.elim (hj (Finset.mem_univ j'))
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    simp [hi.symm]
  · intro hi; exact False.elim (hi (Finset.mem_univ i'))

/-- Injectivity of the canonical tensor embedding
$\mathcal{L}(M_{d_1}, M_{r_1}) \otimes \mathcal{L}(M_{d_2}, M_{r_2}) \to
\mathcal{L}(M_{d_1 \times d_2}, M_{r_1 \times r_2})$. -/
theorem linearMapTensorEmbed_injective
    (d₁ r₁ d₂ r₂ : Type*) [Fintype d₁] [DecidableEq d₁] [Finite r₁]
    [Fintype d₂] [DecidableEq d₂] [Finite r₂] :
    Function.Injective (linearMapTensorEmbed d₁ r₁ d₂ r₂) := by
  classical
  have : Fintype r₁ := Fintype.ofFinite r₁
  have : Fintype r₂ := Fintype.ofFinite r₂
  let inv : (CStarMatrix (d₁ × d₂) (d₁ × d₂) ℂ →ₗ[ℂ] CStarMatrix (r₁ × r₂) (r₁ × r₂) ℂ) →ₗ[ℂ]
      ((CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) ⊗[ℂ]
        (CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ)) :=
    { toFun := fun Φ ↦
        ∑ i₁ : d₁, ∑ j₁ : d₁, ∑ a₁ : r₁, ∑ b₁ : r₁,
        ∑ i₂ : d₂, ∑ j₂ : d₂, ∑ a₂ : r₂, ∑ b₂ : r₂,
          Φ (CStarMatrix.stdBasis (i₁, i₂) (j₁, j₂)) (a₁, a₂) (b₁, b₂) •
            (singleMatrixLinearMap d₁ r₁ i₁ j₁ a₁ b₁ ⊗ₜ[ℂ]
              singleMatrixLinearMap d₂ r₂ i₂ j₂ a₂ b₂)
      map_add' := fun Φ Ψ ↦ by
        simp only [LinearMap.add_apply, CStarMatrix.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c Φ ↦ by
        simp only [LinearMap.smul_apply, CStarMatrix.smul_apply, smul_eq_mul, mul_smul,
          Finset.smul_sum, RingHom.id_apply] }
  have hleft : ∀ z, inv (linearMapTensorEmbed d₁ r₁ d₂ r₂ z) = z := by
    intro z
    refine TensorProduct.inductionOn z (fun φ₁ φ₂ ↦ ?_)
      (fun u v hu hv ↦ by simp only [map_add, hu, hv])
    simp only [linearMapTensorEmbed_tmul]
    have hentry : ∀ (i₁ j₁ : d₁) (a₁ b₁ : r₁) (i₂ j₂ : d₂) (a₂ b₂ : r₂),
        (linearMapTensor φ₁ φ₂) (CStarMatrix.stdBasis (i₁, i₂) (j₁, j₂)) (a₁, a₂) (b₁, b₂) =
          φ₁ (CStarMatrix.stdBasis i₁ j₁) a₁ b₁ * φ₂ (CStarMatrix.stdBasis i₂ j₂) a₂ b₂ := by
      intro i₁ j₁ a₁ b₁ i₂ j₂ a₂ b₂
      have hc := congrArg (fun M ↦ M (a₁, a₂) (b₁, b₂))
        (choiMatrix_linearMapTensor φ₁ φ₂ (i₁, i₂) (j₁, j₂))
      simpa [CStarMatrix.choiMatrix_apply, cstarKronecker_apply] using hc
    have hsm : ∀ (c d : ℂ) (x : CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ)
        (y : CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ),
        (c * d) • (x ⊗ₜ[ℂ] y) = (c • x) ⊗ₜ[ℂ] (d • y) := by
      intro c d x y
      simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, mul_smul, smul_comm c d]
    have hinv : inv (linearMapTensor φ₁ φ₂) =
        (∑ i₁ : d₁, ∑ j₁ : d₁, ∑ a₁ : r₁, ∑ b₁ : r₁,
          φ₁ (CStarMatrix.stdBasis i₁ j₁) a₁ b₁ • singleMatrixLinearMap d₁ r₁ i₁ j₁ a₁ b₁) ⊗ₜ[ℂ]
        (∑ i₂ : d₂, ∑ j₂ : d₂, ∑ a₂ : r₂, ∑ b₂ : r₂,
          φ₂ (CStarMatrix.stdBasis i₂ j₂) a₂ b₂ • singleMatrixLinearMap d₂ r₂ i₂ j₂ a₂ b₂) := by
      symm
      rw [TensorProduct.sum_tmul]
      simp_rw [TensorProduct.sum_tmul, TensorProduct.tmul_sum]
      simp only [inv, LinearMap.coe_mk, AddHom.coe_mk, hentry, hsm]
    rw [hinv, sum_singleMatrixLinearMap_eq, sum_singleMatrixLinearMap_eq]
  exact Function.LeftInverse.injective hleft

/-- Injectivity of the canonical tensor inclusion
$SCPTP(d_1, r_1) \otimes SCPTP(d_2, r_2) \hookrightarrow SCPTP(d_1 \times d_2, r_1 \times r_2)$. -/
theorem scptpTensorEmbed_injective
    (d₁ r₁ d₂ r₂ : Type*) [Fintype d₁] [DecidableEq d₁] [Fintype r₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype r₂] :
    Function.Injective (scptpTensorEmbed d₁ r₁ d₂ r₂) := by
  obtain ⟨g₁, hg₁⟩ := LinearMap.exists_leftInverse_of_injective
    (scptpSubmodule d₁ r₁).subtype (Submodule.ker_subtype _)
  obtain ⟨g₂, hg₂⟩ := LinearMap.exists_leftInverse_of_injective
    (scptpSubmodule d₂ r₂).subtype (Submodule.ker_subtype _)
  intro z₁ z₂ hz
  have hcoe : linearMapTensorEmbed d₁ r₁ d₂ r₂
      (TensorProduct.map (scptpSubmodule d₁ r₁).subtype (scptpSubmodule d₂ r₂).subtype z₁) =
      linearMapTensorEmbed d₁ r₁ d₂ r₂
      (TensorProduct.map (scptpSubmodule d₁ r₁).subtype (scptpSubmodule d₂ r₂).subtype z₂) := by
    rw [← coe_scptpTensorEmbed_apply, ← coe_scptpTensorEmbed_apply, hz]
  have hmap := linearMapTensorEmbed_injective d₁ r₁ d₂ r₂ hcoe
  have hret := congrArg (TensorProduct.map g₁ g₂) hmap
  simpa [← LinearMap.comp_apply, ← TensorProduct.map_comp, hg₁, hg₂, TensorProduct.map_id]
    using hret

/-- Strictness of the tensor inclusion: `scptpTensorEmbed` is not surjective whenever
$(d_1 > 1 \wedge r_2 > 1)$ or $(d_2 > 1 \wedge r_1 > 1)$. -/
theorem not_surjective_scptpTensorEmbed
    (d₁ r₁ d₂ r₂ : Type*) [Fintype d₁] [DecidableEq d₁] [Fintype r₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype r₂]
    [Nonempty d₁] [Nonempty r₁] [Nonempty d₂] [Nonempty r₂]
    (hstrict : (1 < Fintype.card d₁ ∧ 1 < Fintype.card r₂) ∨
      (1 < Fintype.card d₂ ∧ 1 < Fintype.card r₁)) :
    ¬ Function.Surjective (scptpTensorEmbed d₁ r₁ d₂ r₂) := by
  intro hsurj
  have : Module.Finite ℂ (CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) :=
    finite_cstarMatrix_linearMap d₁ r₁
  have : Module.Finite ℂ (CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ) :=
    finite_cstarMatrix_linearMap d₂ r₂
  have hlt := finrank_scptpTensor_lt_finrank_scptpSubmodule d₁ r₁ d₂ r₂ hstrict
  have hle : Module.finrank ℂ (LinearMap.range (scptpTensorEmbed d₁ r₁ d₂ r₂)) ≤
      Module.finrank ℂ (scptpSubmodule d₁ r₁ ⊗[ℂ] scptpSubmodule d₂ r₂) :=
    LinearMap.finrank_range_le _
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hle
  omega

/-- The matrix order on $SCPTP(d_1, r_1) \otimes SCPTP(d_2, r_2)$ induced via the canonical
inclusion `scptpTensorEmbed` into $SCPTP(d_1 \times d_2, r_1 \times r_2)$. -/
def IsSCPTPTensorMatrixNonneg {d₁ r₁ d₂ r₂ : Type*}
    [Fintype d₁] [DecidableEq d₁] [Fintype r₁] [Fintype d₂] [DecidableEq d₂] [Fintype r₂]
    {k : ℕ}
    (M : CStarMatrix (Fin k) (Fin k) (scptpSubmodule d₁ r₁ ⊗[ℂ] scptpSubmodule d₂ r₂)) :
    Prop :=
  IsSCPTPMatrixNonneg (M.map (scptpTensorEmbed d₁ r₁ d₂ r₂))

theorem isSCPTPTensorMatrixNonneg_def {d₁ r₁ d₂ r₂ : Type*}
    [Fintype d₁] [DecidableEq d₁] [Fintype r₁] [Fintype d₂] [DecidableEq d₂] [Fintype r₂]
    {k : ℕ}
    (M : CStarMatrix (Fin k) (Fin k) (scptpSubmodule d₁ r₁ ⊗[ℂ] scptpSubmodule d₂ r₂)) :
    IsSCPTPTensorMatrixNonneg M ↔
      IsSCPTPMatrixNonneg (M.map (scptpTensorEmbed d₁ r₁ d₂ r₂)) := Iff.rfl

@[simp, grind =]
theorem isSCPTPTensorMatrixNonneg_iff {d₁ r₁ d₂ r₂ : Type*}
    [Fintype d₁] [DecidableEq d₁] [Fintype r₁] [Fintype d₂] [DecidableEq d₂] [Fintype r₂]
    {k : ℕ}
    (M : CStarMatrix (Fin k) (Fin k) (scptpSubmodule d₁ r₁ ⊗[ℂ] scptpSubmodule d₂ r₂)) :
    IsSCPTPTensorMatrixNonneg M ↔
      IsLinearMapCP (scptpMatrixToMap (M.map (scptpTensorEmbed d₁ r₁ d₂ r₂))) := by
  rw [isSCPTPTensorMatrixNonneg_def, isSCPTPMatrixNonneg_iff]

end DimensionCount

end Papers.arxiv_2210_00370
