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

public import Papers.arxiv_2210_00370.ExtremePoints
public import Papers.arxiv_2210_00370.SuperchannelCDP
public import Papers.arxiv_2210_00370.SuperchannelExtension

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Trace-Scaling, Non-TP QSC Extensions, and Tensor Products of Superchannel Extensions

Formalization of Subsections 3.1 and 3.2 of Pádraig C. Daly, *Axiomatic Approach to Quantum
Superchannels* (`arXiv:2210.00370v1`), verified under standard Lean axioms.

## Main declarations

- `cstarTrace_blockEquiv_of_trace_scale`, `trace_scale_scptpChoiEquiv_symm`,
  `cstarTrace_inducedChoiMap_eq`, `rescaled_inducedChoiMap_isCP_and_trace_preserving`:
  trace scaling on $S(d, r)$ and complete positivity plus trace preservation of
  $\frac{d_1}{d_2}\widetilde{\Gamma}$.
- `diagBlockMatrix`, `diagSuperMap`, `blockDiagUnit`, `diagSuperMap_maps_basis_iff_equations`,
  `diagSuperMap_eq_blockSums_of_equations`, `diagSuperMap_isTracePreserving_iff`: diagonal
  supermap family on $M_2(M_2)$ and exact criteria for preserving $S(2, 2)$ and full matrix trace.
- `noTPChoiExt`, `noTPExtSuperchannel`, `noTPExtQSC`, `isQSC_noTPExtQSC`,
  `not_exists_tp_pos_extension_noTPExtQSC`,
  `not_exists_tp_quantumSuperchannel_extension_noTPExtQSC`,
  `tpSuperchannelChoiExtensions_noTPExtQSC_eq_empty`: QSC on $SCPTP(2, 2)$ admitting no
  positive (hence no CP) trace-preserving extension.
- `choiProdFlattenEquiv`, `superchannelTensor`, `isQuantumSuperchannel_superchannelTensor`,
  `exists_tensor_qsc_extension`: tensor product of quantum superchannels and restriction to a QSC
  on $SCPTP(d_1 d_3, r_1 r_3)$.
- `diagTwoOne`, `diagTwoOne_not_mem_channelChoiSystem`, `restrictToQSC_superchannelTensor_id_ne`:
  non-uniqueness of restricted tensor QSCs on $S(4, 2)$ via a blockwise-traceless tensor element.
- `choiTensor_one_diagTwoOne_not_mem_channelChoiSystem`,
  `unshuffled_one_kronecker_diag_mem_channelChoiSystem`, `depolSuperchannel`,
  `exists_quantumSuperchannel_superchannelTensor_eq_on_scptp`: counterexamples to two
  unrestricted claims in Subsection 3.2 (`main.tex` lines 299–307 and line 322).

## Source correspondence

Formalizes `main.tex` (`arXiv:2210.00370v1`), Subsections 3.1–3.2
(lines 232–323). See `README.md#formalization-notes` for the two documented source discrepancies.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder ComplexStarModule Kronecker Matrix MatrixOrder TensorProduct

namespace Papers.arxiv_2210_00370

/-! ### Subsection 3.1: Trace-Scaling of $\widetilde{\Gamma}$ (`main.tex` L232–235) -/

section TraceScalingInducedChoi

/-- Flattened matrix trace of a block matrix equals the sum of traces of its diagonal blocks. -/
theorem cstarTrace_blockNonUnitalStarAlgEquiv {d r : Type*} [Fintype d] [Fintype r]
    (P : CStarMatrix d d (CStarMatrix r r ℂ)) :
    CStarMatrix.trace (CStarMatrix.blockNonUnitalStarAlgEquiv P) =
      ∑ i : d, CStarMatrix.trace (P i i) := by
  rw [cstarTrace_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cstarTrace_eq_sum]
  rfl

/-- If the linear map $\phi$ associated with $P \in M_d(M_r)$ scales traces by $c$, then the
flattened Choi matrix of $P$ has trace $c \cdot |d|$ and every diagonal block of $P$ has trace
$c$. -/
theorem cstarTrace_blockEquiv_of_trace_scale {d r : Type*} [Fintype d] [DecidableEq d]
    [Fintype r] (P : CStarMatrix d d (CStarMatrix r r ℂ)) {c : ℂ}
    (hc : ∀ X : CStarMatrix d d ℂ,
      CStarMatrix.trace ((CStarMatrix.choiEquiv (n := d) (A := CStarMatrix r r ℂ)).symm P X) =
        c * CStarMatrix.trace X) :
    CStarMatrix.trace (CStarMatrix.blockNonUnitalStarAlgEquiv P) = c * (Fintype.card d : ℂ) ∧
      ∀ i : d, CStarMatrix.trace (P i i) = c := by
  have hdiag : ∀ i : d, CStarMatrix.trace (P i i) = c := fun i ↦ by
    let φ := (CStarMatrix.choiEquiv (n := d) (A := CStarMatrix r r ℂ)).symm P
    have hchoi : CStarMatrix.choiMatrix φ = P := by
      rw [← CStarMatrix.choiEquiv_apply, LinearEquiv.apply_symm_apply]
    have hPii : P i i = φ (CStarMatrix.stdBasis i i) := by
      rw [← hchoi, CStarMatrix.choiMatrix_apply]
    rw [hPii, hc, CStarMatrix.trace_stdBasis]; simp
  refine ⟨?_, hdiag⟩
  rw [cstarTrace_blockNonUnitalStarAlgEquiv]
  simp_rw [hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- Any $P \in S(d, r)$ with nonempty $d$ corresponds to a map $\phi \in SCPTP(d, r)$ scaling
traces by $\mathrm{Tr}(P_{i_0 i_0})$, and $\mathrm{Tr}(\mathrm{flat}(P)) =
\mathrm{Tr}(P_{i_0 i_0}) |d|$. -/
theorem trace_scale_scptpChoiEquiv_symm {d r : Type*} [Fintype d] [DecidableEq d]
    [Fintype r] [DecidableEq r] [Nonempty d] (P : channelChoiSystem d r) (i₀ : d) :
    (∀ X : CStarMatrix d d ℂ,
      CStarMatrix.trace (((scptpChoiEquiv d r).symm P).1 X) =
        CStarMatrix.trace (P.1 i₀ i₀) * CStarMatrix.trace X) ∧
      CStarMatrix.trace (CStarMatrix.blockNonUnitalStarAlgEquiv P.1) =
        CStarMatrix.trace (P.1 i₀ i₀) * (Fintype.card d : ℂ) := by
  let φ := ((scptpChoiEquiv d r).symm P).1
  have hchoi : CStarMatrix.choiMatrix φ = P.1 := choiMatrix_scptpChoiEquiv_symm d r P
  have hscale : ∀ X : CStarMatrix d d ℂ,
      CStarMatrix.trace (φ X) = CStarMatrix.trace (P.1 i₀ i₀) * CStarMatrix.trace X := fun X ↦ by
    rw [CStarMatrix.apply_eq_sum_choiMatrix φ X, hchoi, ← cstarTraceLinearMap_apply, map_sum]
    have hdiag : ∀ i j : d, CStarMatrix.trace (X i j • P.1 i j) =
        if i = j then X i j * CStarMatrix.trace (P.1 i₀ i₀) else 0 := fun i j ↦ by
      rw [CStarMatrix.trace_smul, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp [((mem_channelChoiSystem_iff d r).mp P.2).1 i i₀]
      · simp [hij, ((mem_channelChoiSystem_iff d r).mp P.2).2 i j hij]
    simp_rw [map_sum, cstarTraceLinearMap_apply, hdiag, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, mul_comm _ (CStarMatrix.trace (P.1 i₀ i₀)), ← Finset.mul_sum,
      ← cstarTrace_eq_sum]
  refine ⟨hscale, ?_⟩
  rw [cstarTrace_blockNonUnitalStarAlgEquiv]
  have hblock : ∀ i : d, CStarMatrix.trace (P.1 i i) = CStarMatrix.trace (P.1 i₀ i₀) := fun i ↦
    ((mem_channelChoiSystem_iff d r).mp P.2).1 i i₀
  simp_rw [hblock, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- For any QSC $\Gamma : SCPTP(d_1, r_1) \to SCPTP(d_2, r_2)$, the induced Choi map
$\widetilde{\Gamma}$ scales the flattened matrix trace by $|d_2| / |d_1|$. -/
theorem cstarTrace_inducedChoiMap_eq {d₁ r₁ d₂ r₂ : Type*}
    [Fintype d₁] [DecidableEq d₁] [Fintype r₁] [DecidableEq r₁] [Nonempty d₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype r₂] [DecidableEq r₂] [Nonempty d₂]
    {Γ : scptpSubmodule d₁ r₁ →ₗ[ℂ] scptpSubmodule d₂ r₂} (hΓ : IsQSC Γ)
    (P : channelChoiSystem d₁ r₁) :
    CStarMatrix.trace (CStarMatrix.blockNonUnitalStarAlgEquiv (inducedChoiMap Γ P).1) =
      ((Fintype.card d₂ : ℂ) / (Fintype.card d₁ : ℂ)) *
        CStarMatrix.trace (CStarMatrix.blockNonUnitalStarAlgEquiv P.1) := by
  obtain ⟨i₁⟩ := ‹Nonempty d₁›
  let φ := (scptpChoiEquiv d₁ r₁).symm P
  have hP : P = scptpChoiEquiv d₁ r₁ φ := ((scptpChoiEquiv d₁ r₁).apply_symm_apply P).symm
  have hΓφ_scale :=
    qsc_preserves_trace_scale ((isQSC_iff Γ).mp hΓ).1 φ (trace_scale_scptpChoiEquiv_symm P i₁).1
  have hchoi_out : (inducedChoiMap Γ P).1 = CStarMatrix.choiMatrix (Γ φ).1 := by
    rw [hP, coe_inducedChoiMap_apply]
  have hQ_tr :
      CStarMatrix.trace (CStarMatrix.blockNonUnitalStarAlgEquiv (inducedChoiMap Γ P).1) =
        CStarMatrix.trace (P.1 i₁ i₁) * (Fintype.card d₂ : ℂ) := by
    rw [cstarTrace_blockNonUnitalStarAlgEquiv]
    have hdiag : ∀ j : d₂,
        CStarMatrix.trace ((inducedChoiMap Γ P).1 j j) = CStarMatrix.trace (P.1 i₁ i₁) :=
      fun j ↦ by
        rw [hchoi_out, CStarMatrix.choiMatrix_apply, hΓφ_scale, CStarMatrix.trace_stdBasis]; simp
    simp_rw [hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hd₁ : (Fintype.card d₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hQ_tr, (trace_scale_scptpChoiEquiv_symm P i₁).2]
  field_simp [hd₁]

/-- Nonnegative real scalar multiplication preserves complete positivity on operator subsystems. -/
theorem isCompletelyPositive_real_smul {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {E : OperatorSubsystem A} {F : OperatorSubsystem B} {φ : E →ₗ[ℂ] F}
    (hφ : OperatorSubsystem.IsCompletelyPositive φ) {c : ℝ} (hc : 0 ≤ c) :
    OperatorSubsystem.IsCompletelyPositive ((c : ℂ) • φ) := by
  rw [OperatorSubsystem.isCompletelyPositive_iff] at hφ ⊢
  intro k M hM
  have heq : (M.map ((c : ℂ) • φ)).map F.subtype = c • ((M.map φ).map F.subtype) := by
    ext i j; change (c : ℂ) • (φ (M i j) : B) = c • (φ (M i j) : B); rw [Complex.coe_smul]
  rw [heq]
  exact smul_nonneg hc (hφ k M hM)

/-- Rescaling the induced Choi map of a QSC by $|d_1| / |d_2|$ yields a completely positive
map $S(d_1, r_1) \to S(d_2, r_2)$ that preserves the flattened matrix trace. -/
theorem rescaled_inducedChoiMap_isCP_and_trace_preserving {d₁ r₁ d₂ r₂ : Type*}
    [Fintype d₁] [DecidableEq d₁] [Fintype r₁] [DecidableEq r₁] [Nonempty d₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype r₂] [DecidableEq r₂] [Nonempty d₂]
    {Γ : scptpSubmodule d₁ r₁ →ₗ[ℂ] scptpSubmodule d₂ r₂} (hΓ : IsQSC Γ) :
    let sc : ℝ := (Fintype.card d₁ : ℝ) / (Fintype.card d₂ : ℝ)
    let Φ : channelChoiSystem d₁ r₁ →ₗ[ℂ] channelChoiSystem d₂ r₂ :=
      (sc : ℂ) • inducedChoiMap Γ
    OperatorSubsystem.IsCompletelyPositive Φ ∧
      ∀ P : channelChoiSystem d₁ r₁,
        CStarMatrix.trace (CStarMatrix.blockNonUnitalStarAlgEquiv (Φ P).1) =
          CStarMatrix.trace (CStarMatrix.blockNonUnitalStarAlgEquiv P.1) := by
  intro sc Φ
  have hcp := (isQSC_iff_isCompletelyPositive_inducedChoiMap Γ ((isQSC_iff Γ).mp hΓ).1).mp hΓ
  refine ⟨isCompletelyPositive_real_smul hcp (by positivity), fun P ↦ ?_⟩
  have hflat : CStarMatrix.blockNonUnitalStarAlgEquiv (Φ P).1 =
      (sc : ℂ) • CStarMatrix.blockNonUnitalStarAlgEquiv (inducedChoiMap Γ P).1 := by
    change CStarMatrix.blockNonUnitalStarAlgEquiv ((sc : ℂ) • (inducedChoiMap Γ P).1) = _
    rw [map_smul]
  rw [hflat, CStarMatrix.trace_smul, smul_eq_mul, cstarTrace_inducedChoiMap_eq hΓ P]
  have hd₁ : (Fintype.card d₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hd₂ : (Fintype.card d₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hscC : (sc : ℂ) = (Fintype.card d₁ : ℂ) / (Fintype.card d₂ : ℂ) := by simp [sc]
  rw [hscC]; field_simp [hd₁, hd₂]

end TraceScalingInducedChoi

/-! ### Subsection 3.1: Diagonal Map Family on $M_2(M_2)$ and QSC with No TP Extension
(`main.tex` L237–289) -/

section NoTPExtension

/-- Diagonal $4 \times 4$ block matrix in $M_2(M_2)$ with diagonal entries indexed by
`Fin 2 × Fin 2`. -/
def diagBlockMatrix (v : Fin 2 × Fin 2 → ℂ) :
    CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
  CStarMatrix.ofMatrix fun i j ↦
    CStarMatrix.ofMatrix fun k l ↦ if i = j ∧ k = l then v (i, k) else 0

@[simp, grind =]
theorem diagBlockMatrix_apply (v : Fin 2 × Fin 2 → ℂ) (i j k l : Fin 2) :
    diagBlockMatrix v i j k l = if i = j ∧ k = l then v (i, k) else 0 := by rfl

@[simp]
theorem diagBlockMatrix_zero : diagBlockMatrix (0 : Fin 2 × Fin 2 → ℂ) = 0 := by ext; simp

/-- Trace of the $(i, i)$-diagonal block of `diagBlockMatrix v`. -/
theorem cstarTrace_diagBlockMatrix_block (v : Fin 2 × Fin 2 → ℂ) (i : Fin 2) :
    CStarMatrix.trace (diagBlockMatrix v i i) = v (i, 0) + v (i, 1) := by
  rw [cstarTrace_eq_sum, Fin.sum_univ_two]; simp

/-- Trace of any off-diagonal block of `diagBlockMatrix v` is zero. -/
theorem cstarTrace_diagBlockMatrix_offdiag (v : Fin 2 × Fin 2 → ℂ) {i j : Fin 2}
    (hij : i ≠ j) : CStarMatrix.trace (diagBlockMatrix v i j) = 0 := by
  rw [cstarTrace_eq_sum]; exact Finset.sum_eq_zero fun k _ ↦ by simp [hij]

/-- Full matrix trace of `diagBlockMatrix v`. -/
theorem cstarTrace_blockEquiv_diagBlockMatrix (v : Fin 2 × Fin 2 → ℂ) :
    CStarMatrix.trace (CStarMatrix.blockNonUnitalStarAlgEquiv (diagBlockMatrix v)) =
      ∑ p : Fin 2 × Fin 2, v p := by
  rw [cstarTrace_blockNonUnitalStarAlgEquiv, Fin.sum_univ_two, cstarTrace_diagBlockMatrix_block,
    cstarTrace_diagBlockMatrix_block, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]

/-- Four-parameter family of diagonal-to-diagonal linear maps on $M_2(M_2)$ sending
$E_{11} \mapsto \mathrm{Diag}(a)$, $E_{22} \mapsto \mathrm{Diag}(b)$,
$E_{33} \mapsto \mathrm{Diag}(c)$, $E_{44} \mapsto \mathrm{Diag}(d)$, and all off-diagonal
matrix units to $0$. -/
def diagSuperMap (a b c d : Fin 2 × Fin 2 → ℂ) :
    CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin 2) (Fin 2) ℂ) →ₗ[ℂ]
      CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin 2) (Fin 2) ℂ) where
  toFun P :=
    P 0 0 0 0 • diagBlockMatrix a + P 0 0 1 1 • diagBlockMatrix b +
      P 1 1 0 0 • diagBlockMatrix c + P 1 1 1 1 • diagBlockMatrix d
  map_add' P Q := by simp only [CStarMatrix.add_apply, add_smul]; abel
  map_smul' α P := by
    simp only [CStarMatrix.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]

@[simp, grind =]
theorem diagSuperMap_apply (a b c d : Fin 2 × Fin 2 → ℂ)
    (P : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin 2) (Fin 2) ℂ)) :
    diagSuperMap a b c d P =
      P 0 0 0 0 • diagBlockMatrix a + P 0 0 1 1 • diagBlockMatrix b +
        P 1 1 0 0 • diagBlockMatrix c + P 1 1 1 1 • diagBlockMatrix d := by rfl

/-- Standard diagonal matrix unit in $M_2(M_2)$ indexed by `(i, k) : Fin 2 × Fin 2`. -/
def blockDiagUnit (i k : Fin 2) :
    CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
  CStarMatrix.blockNonUnitalStarAlgEquiv.symm (CStarMatrix.stdBasis (i, k) (i, k))

@[simp, grind =]
theorem blockDiagUnit_apply (i k j₁ j₂ l₁ l₂ : Fin 2) :
    blockDiagUnit i k j₁ j₂ l₁ l₂ =
      if (i, k) = (j₁, l₁) ∧ (i, k) = (j₂, l₂) then 1 else 0 := by rfl

/-- Each diagonal basis unit `blockDiagUnit i k` is positive in $M_2(M_2)$. -/
theorem blockDiagUnit_nonneg (i k : Fin 2) : 0 ≤ blockDiagUnit i k := by
  rw [blockDiagUnit, CStarMatrix.blockNonUnitalStarAlgEquiv_symm_nonneg_iff]
  exact CStarMatrix.stdBasis_diag_nonneg (i, k)

@[simp]
theorem cstarTrace_blockEquiv_blockDiagUnit (i k : Fin 2) :
    CStarMatrix.trace (CStarMatrix.blockNonUnitalStarAlgEquiv (blockDiagUnit i k)) = 1 := by
  rw [blockDiagUnit, StarAlgEquiv.apply_symm_apply, CStarMatrix.trace_stdBasis]; simp

theorem diagSuperMap_blockDiagUnit_00 (a b c d : Fin 2 × Fin 2 → ℂ) :
    diagSuperMap a b c d (blockDiagUnit 0 0) = diagBlockMatrix a := by ext; simp

theorem diagSuperMap_blockDiagUnit_01 (a b c d : Fin 2 × Fin 2 → ℂ) :
    diagSuperMap a b c d (blockDiagUnit 0 1) = diagBlockMatrix b := by ext; simp

theorem diagSuperMap_blockDiagUnit_10 (a b c d : Fin 2 × Fin 2 → ℂ) :
    diagSuperMap a b c d (blockDiagUnit 1 0) = diagBlockMatrix c := by ext; simp

theorem diagSuperMap_blockDiagUnit_11 (a b c d : Fin 2 × Fin 2 → ℂ) :
    diagSuperMap a b c d (blockDiagUnit 1 1) = diagBlockMatrix d := by ext; simp

/-- Any off-diagonal basis element in $M_2(M_2)$ maps to $0$ under `diagSuperMap`. -/
theorem diagSuperMap_stdBasis_ne (a b c d : Fin 2 × Fin 2 → ℂ) {p q : Fin 2 × Fin 2}
    (hpq : p ≠ q) :
    diagSuperMap a b c d
        (CStarMatrix.blockNonUnitalStarAlgEquiv.symm (CStarMatrix.stdBasis p q)) = 0 := by
  ext i j k l
  simp only [diagSuperMap_apply, CStarMatrix.add_apply, CStarMatrix.smul_apply,
    CStarMatrix.blockNonUnitalStarAlgEquiv_symm_apply, CStarMatrix.stdBasis_apply,
    CStarMatrix.zero_apply]
  have hne : ∀ r : Fin 2 × Fin 2, ¬ (p = r ∧ q = r) := fun r ⟨h1, h2⟩ ↦ hpq (h1.trans h2.symm)
  simp [hne (0, 0), hne (0, 1), hne (1, 0), hne (1, 1)]

/-- The four sums $E_{11} + E_{33}$, $E_{11} + E_{44}$, $E_{22} + E_{33}$, $E_{22} + E_{44}$ all
belong to $S(2, 2)$ with diagonal-block traces equal to $1$. -/
theorem blockDiagUnit_add_mem_channelChoiSystem (k l : Fin 2) :
    blockDiagUnit 0 k + blockDiagUnit 1 l ∈ channelChoiSystem (Fin 2) (Fin 2) ∧
      CStarMatrix.trace ((blockDiagUnit 0 k + blockDiagUnit 1 l) 0 0) = 1 ∧
      CStarMatrix.trace ((blockDiagUnit 0 k + blockDiagUnit 1 l) 1 1) = 1 := by
  have h00 : CStarMatrix.trace ((blockDiagUnit 0 k + blockDiagUnit 1 l) 0 0) = 1 := by
    rw [cstarTrace_eq_sum, Fin.sum_univ_two]; fin_cases k <;> fin_cases l <;> simp
  have h11 : CStarMatrix.trace ((blockDiagUnit 0 k + blockDiagUnit 1 l) 1 1) = 1 := by
    rw [cstarTrace_eq_sum, Fin.sum_univ_two]; fin_cases k <;> fin_cases l <;> simp
  have hoff : ∀ i j : Fin 2, i ≠ j →
      CStarMatrix.trace ((blockDiagUnit 0 k + blockDiagUnit 1 l) i j) = 0 := fun i j hij ↦ by
    rw [cstarTrace_eq_sum, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp_all
  refine ⟨(mem_channelChoiSystem_iff (Fin 2) (Fin 2)).mpr ⟨fun i j ↦ ?_, hoff⟩, h00, h11⟩
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact h00.trans h11.symm | exact h11.trans h00.symm

/-- Exact algebraic characterization of `diagSuperMap a b c d` mapping the four channel-system
sums $E_{11}+E_{33}, E_{11}+E_{44}, E_{22}+E_{33}, E_{22}+E_{44}$ into $S(2, 2)$ with
diagonal-block traces $1$. -/
theorem diagSuperMap_maps_basis_iff_equations (a b c d : Fin 2 × Fin 2 → ℂ) :
    (∀ k l : Fin 2,
      diagSuperMap a b c d (blockDiagUnit 0 k + blockDiagUnit 1 l) ∈
          channelChoiSystem (Fin 2) (Fin 2) ∧
        CStarMatrix.trace (diagSuperMap a b c d (blockDiagUnit 0 k + blockDiagUnit 1 l) 0 0) = 1 ∧
        CStarMatrix.trace (diagSuperMap a b c d (blockDiagUnit 0 k + blockDiagUnit 1 l) 1 1) =
          1) ↔
      (a (0, 0) + c (0, 0) + a (0, 1) + c (0, 1) = 1 ∧
        a (1, 0) + c (1, 0) + a (1, 1) + c (1, 1) = 1 ∧
        a (0, 0) + d (0, 0) + a (0, 1) + d (0, 1) = 1 ∧
        a (1, 0) + d (1, 0) + a (1, 1) + d (1, 1) = 1 ∧
        b (0, 0) + c (0, 0) + b (0, 1) + c (0, 1) = 1 ∧
        b (1, 0) + c (1, 0) + b (1, 1) + c (1, 1) = 1 ∧
        b (0, 0) + d (0, 0) + b (0, 1) + d (0, 1) = 1 ∧
        b (1, 0) + d (1, 0) + b (1, 1) + d (1, 1) = 1) := by
  have heq : ∀ (x y : Fin 2 × Fin 2 → ℂ) (i : Fin 2),
      CStarMatrix.trace (diagBlockMatrix x i i + diagBlockMatrix y i i) =
        x (i, 0) + y (i, 0) + x (i, 1) + y (i, 1) := fun x y i ↦ by
    rw [CStarMatrix.trace_add, cstarTrace_diagBlockMatrix_block,
      cstarTrace_diagBlockMatrix_block]
    ring
  constructor
  · intro h
    have h00 := h 0 0; have h01 := h 0 1; have h10 := h 1 0; have h11 := h 1 1
    simp only [map_add, CStarMatrix.add_apply, diagSuperMap_blockDiagUnit_00,
      diagSuperMap_blockDiagUnit_01, diagSuperMap_blockDiagUnit_10,
      diagSuperMap_blockDiagUnit_11, heq] at h00 h01 h10 h11
    exact ⟨h00.2.1, h00.2.2, h01.2.1, h01.2.2, h10.2.1, h10.2.2, h11.2.1, h11.2.2⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ k l
    have ht0 : CStarMatrix.trace
        (diagSuperMap a b c d (blockDiagUnit 0 k + blockDiagUnit 1 l) 0 0) = 1 := by
      rw [map_add, CStarMatrix.add_apply]
      fin_cases k <;> fin_cases l <;> simp [heq, h1, h3, h5, h7]
    have ht1 : CStarMatrix.trace
        (diagSuperMap a b c d (blockDiagUnit 0 k + blockDiagUnit 1 l) 1 1) = 1 := by
      rw [map_add, CStarMatrix.add_apply]
      fin_cases k <;> fin_cases l <;> simp [heq, h2, h4, h6, h8]
    have hoff : ∀ i j : Fin 2, i ≠ j →
        CStarMatrix.trace (diagSuperMap a b c d (blockDiagUnit 0 k + blockDiagUnit 1 l) i j) = 0 :=
      fun i j hij ↦ by
        rw [map_add, CStarMatrix.add_apply, CStarMatrix.trace_add]
        fin_cases k <;> fin_cases l <;> simp [cstarTrace_diagBlockMatrix_offdiag _ hij]
    refine ⟨(mem_channelChoiSystem_iff (Fin 2) (Fin 2)).mpr ⟨fun i j ↦ ?_, hoff⟩, ht0, ht1⟩
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact ht0.trans ht1.symm | exact ht1.trans ht0.symm

/-- The block-trace equations imply $a_{0,0} + a_{0,1} = b_{0,0} + b_{0,1}$ and
$a_{1,0} + a_{1,1} = b_{1,0} + b_{1,1}$. -/
theorem diagSuperMap_eq_blockSums_of_equations {a b c : Fin 2 × Fin 2 → ℂ}
    (h1 : a (0, 0) + c (0, 0) + a (0, 1) + c (0, 1) = 1)
    (h2 : a (1, 0) + c (1, 0) + a (1, 1) + c (1, 1) = 1)
    (h5 : b (0, 0) + c (0, 0) + b (0, 1) + c (0, 1) = 1)
    (h6 : b (1, 0) + c (1, 0) + b (1, 1) + c (1, 1) = 1) :
    (a (0, 0) + a (0, 1) = b (0, 0) + b (0, 1)) ∧
      (a (1, 0) + a (1, 1) = b (1, 0) + b (1, 1)) :=
  ⟨by linear_combination h1 - h5, by linear_combination h2 - h6⟩

/-- `diagSuperMap a b c d` preserves the full matrix trace on all of $M_2(M_2)$ if and only if
each of $a, b, c, d$ sums to $1$. -/
theorem diagSuperMap_isTracePreserving_iff (a b c d : Fin 2 × Fin 2 → ℂ) :
    (∀ X : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin 2) (Fin 2) ℂ),
      CStarMatrix.trace (CStarMatrix.blockNonUnitalStarAlgEquiv (diagSuperMap a b c d X)) =
        CStarMatrix.trace (CStarMatrix.blockNonUnitalStarAlgEquiv X)) ↔
      ((∑ p : Fin 2 × Fin 2, a p = 1) ∧ (∑ p : Fin 2 × Fin 2, b p = 1) ∧
        (∑ p : Fin 2 × Fin 2, c p = 1) ∧ (∑ p : Fin 2 × Fin 2, d p = 1)) := by
  constructor
  · intro htp
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [cstarTrace_blockEquiv_diagBlockMatrix] using htp (blockDiagUnit 0 0)
    · simpa [cstarTrace_blockEquiv_diagBlockMatrix] using htp (blockDiagUnit 0 1)
    · simpa [cstarTrace_blockEquiv_diagBlockMatrix] using htp (blockDiagUnit 1 0)
    · simpa [cstarTrace_blockEquiv_diagBlockMatrix] using htp (blockDiagUnit 1 1)
  · rintro ⟨ha, hb, hc, hd⟩ X
    rw [diagSuperMap_apply, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      CStarMatrix.trace_add, CStarMatrix.trace_add, CStarMatrix.trace_add, CStarMatrix.trace_smul,
      CStarMatrix.trace_smul, CStarMatrix.trace_smul, CStarMatrix.trace_smul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, cstarTrace_blockEquiv_diagBlockMatrix,
      cstarTrace_blockEquiv_diagBlockMatrix, cstarTrace_blockEquiv_diagBlockMatrix,
      cstarTrace_blockEquiv_diagBlockMatrix, ha, hb, hc, hd, cstarTrace_blockNonUnitalStarAlgEquiv,
      Fin.sum_univ_two, cstarTrace_eq_sum, cstarTrace_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two]
    ring

private lemma isLinearMapCP_diagSuperMap_of_nonneg (a b c d : Fin 2 × Fin 2 → ℝ)
    (ha : ∀ p, 0 ≤ a p) (hb : ∀ p, 0 ≤ b p) (hc : ∀ p, 0 ≤ c p) (hd : ∀ p, 0 ≤ d p) :
    IsLinearMapCP (diagSuperMap (fun p ↦ (a p : ℂ)) (fun p ↦ (b p : ℂ))
      (fun p ↦ (c p : ℂ)) (fun p ↦ (d p : ℂ))) := by
  classical
  let flat := CStarMatrix.blockNonUnitalStarAlgEquiv (m := Fin 2) (n := Fin 2) (A := ℂ)
  let Φ : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ →ₗ[ℂ]
      CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    { toFun := fun Y ↦ flat (diagSuperMap (fun p ↦ (a p : ℂ)) (fun p ↦ (b p : ℂ))
        (fun p ↦ (c p : ℂ)) (fun p ↦ (d p : ℂ)) (flat.symm Y))
      map_add' := fun _ _ ↦ by rw [map_add, map_add, map_add]
      map_smul' := fun _ _ ↦ by rw [RingHom.id_apply, map_smul, map_smul, map_smul] }
  have hΦ_cp : IsLinearMapCP Φ := by
    rw [isLinearMapCP_iff_choiMatrix_nonneg, ← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff,
      CStarMatrix.nonneg_iff_posSemidef]
    let w : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → ℝ := fun ⟨p, q⟩ ↦
      if p = (0, 0) then a q else if p = (0, 1) then b q else if p = (1, 0) then c q else d q
    have hdiag : CStarMatrix.ofMatrix.symm
        (CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix Φ)) =
        Matrix.diagonal (fun s ↦ (w s : ℂ)) := by
      ext ⟨⟨i, k⟩, ⟨q₁, q₂⟩⟩ ⟨p', ⟨q'₁, q'₂⟩⟩
      simp only [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.blockNonUnitalStarAlgEquiv_apply,
        CStarMatrix.choiMatrix_apply, Matrix.diagonal_apply, Prod.mk.injEq, Φ, flat]
      change (diagSuperMap (fun x ↦ (a x : ℂ)) (fun x ↦ (b x : ℂ)) (fun x ↦ (c x : ℂ))
          (fun x ↦ (d x : ℂ)) (CStarMatrix.blockNonUnitalStarAlgEquiv.symm
            (CStarMatrix.stdBasis (i, k) p'))) q₁ q'₁ q₂ q'₂ = _
      by_cases hp : (i, k) = p'
      · rw [← hp]
        fin_cases i <;> fin_cases k <;> by_cases hq : (q₁, q₂) = (q'₁, q'₂) <;>
          simp [w, Prod.ext_iff, hq]
      · rw [diagSuperMap_stdBasis_ne _ _ _ _ hp]; simp [hp]
    rw [hdiag]
    refine Matrix.PosSemidef.diagonal fun ⟨p, q⟩ ↦ Complex.nonneg_iff.mpr ⟨?_, rfl⟩
    dsimp [w]; split_ifs <;> first | exact ha q | exact hb q | exact hc q | exact hd q
  rw [isLinearMapCP_iff] at hΦ_cp ⊢
  intro k M hM
  have hpos := hΦ_cp k (M.map flat)
    (_root_.map_nonneg (CStarMatrix.mapₙₐ (n := Fin k) flat.toNonUnitalStarAlgHom) hM)
  have heq : M.map (diagSuperMap (fun p ↦ (a p : ℂ)) (fun p ↦ (b p : ℂ))
      (fun p ↦ (c p : ℂ)) (fun p ↦ (d p : ℂ))) =
      CStarMatrix.mapₙₐ (n := Fin k) flat.symm.toNonUnitalStarAlgHom ((M.map flat).map Φ) := by
    ext i j u v k' l'
    change (diagSuperMap _ _ _ _ (M i j)) u v k' l' = (flat.symm (Φ (flat (M i j)))) u v k' l'
    simp [Φ, flat]
  rw [heq]
  exact _root_.map_nonneg (CStarMatrix.mapₙₐ (n := Fin k) flat.symm.toNonUnitalStarAlgHom) hpos

/-- Diagonal weight vector `(1/2, 1/2, 1, 0)` on `Fin 2 × Fin 2` for $A$. -/
def noTPVecA : Fin 2 × Fin 2 → ℂ
  | (0, 0) => 1 / 2 | (0, 1) => 1 / 2 | (1, 0) => 1 | (1, 1) => 0

/-- Diagonal weight vector `(1, 0, 0, 1)` on `Fin 2 × Fin 2` for $B$. -/
def noTPVecB : Fin 2 × Fin 2 → ℂ
  | (0, 0) => 1 | (0, 1) => 0 | (1, 0) => 0 | (1, 1) => 1

/-- Explicit completely positive map on $M_2(M_2)$ inducing a QSC on $SCPTP(2, 2)$ that has no
trace-preserving positive extension. -/
def noTPChoiExt :
    CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin 2) (Fin 2) ℂ) →ₗ[ℂ]
      CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
  diagSuperMap noTPVecA noTPVecB 0 0

/-- `noTPChoiExt` is completely positive. -/
theorem isLinearMapCP_noTPChoiExt : IsLinearMapCP noTPChoiExt := by
  let aR : Fin 2 × Fin 2 → ℝ
    | (0, 0) => 1 / 2 | (0, 1) => 1 / 2 | (1, 0) => 1 | (1, 1) => 0
  let bR : Fin 2 × Fin 2 → ℝ
    | (0, 0) => 1 | (0, 1) => 0 | (1, 0) => 0 | (1, 1) => 1
  have ha : (fun p ↦ (aR p : ℂ)) = noTPVecA := by
    ext ⟨i, k⟩; fin_cases i <;> fin_cases k <;> simp [aR, noTPVecA]
  have hb : (fun p ↦ (bR p : ℂ)) = noTPVecB := by
    ext ⟨i, k⟩; fin_cases i <;> fin_cases k <;> simp [bR, noTPVecB]
  have hc : (fun _ : Fin 2 × Fin 2 ↦ ((0 : ℝ) : ℂ)) = 0 := by ext; simp
  change IsLinearMapCP (diagSuperMap noTPVecA noTPVecB 0 0)
  rw [← ha, ← hb, ← hc]
  exact isLinearMapCP_diagSuperMap_of_nonneg aR bR 0 0
    (fun ⟨i, k⟩ ↦ by fin_cases i <;> fin_cases k <;> norm_num [aR])
    (fun ⟨i, k⟩ ↦ by fin_cases i <;> fin_cases k <;> norm_num [bR])
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)

/-- `noTPChoiExt` maps $S(2, 2)$ into $S(2, 2)$ and preserves the block partial trace on
$S(2, 2)$. -/
theorem noTPChoiExt_mem_channelChoiSystem
    {P : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin 2) (Fin 2) ℂ)}
    (hP : P ∈ channelChoiSystem (Fin 2) (Fin 2)) :
    noTPChoiExt P ∈ channelChoiSystem (Fin 2) (Fin 2) ∧
      cstarBlockPartialTraceRight (noTPChoiExt P) = cstarBlockPartialTraceRight P := by
  have htr01 : CStarMatrix.trace (P 0 0) = CStarMatrix.trace (P 1 1) :=
    ((mem_channelChoiSystem_iff (Fin 2) (Fin 2)).mp hP).1 0 1
  have h00_sum : P 0 0 0 0 + P 0 0 1 1 = CStarMatrix.trace (P 0 0) := by
    rw [cstarTrace_eq_sum, Fin.sum_univ_two]
  have hpt : cstarBlockPartialTraceRight (noTPChoiExt P) = cstarBlockPartialTraceRight P := by
    ext i j
    rw [cstarBlockPartialTraceRight_apply, cstarBlockPartialTraceRight_apply]
    change CStarMatrix.trace (diagSuperMap noTPVecA noTPVecB 0 0 P i j) =
      CStarMatrix.trace (P i j)
    simp only [diagSuperMap_apply, diagBlockMatrix_zero, smul_zero, add_zero]
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, CStarMatrix.add_apply, CStarMatrix.smul_apply, CStarMatrix.trace_add,
        CStarMatrix.trace_smul, smul_eq_mul, cstarTrace_diagBlockMatrix_block, noTPVecA, noTPVecB]
      linear_combination (1 : ℂ) * h00_sum
    · simp only [Fin.zero_eta, Fin.mk_one, CStarMatrix.add_apply, CStarMatrix.smul_apply,
        CStarMatrix.trace_add, CStarMatrix.trace_smul, smul_eq_mul,
        cstarTrace_diagBlockMatrix_offdiag _ (by decide : (0 : Fin 2) ≠ 1), mul_zero, add_zero]
      exact (((mem_channelChoiSystem_iff (Fin 2) (Fin 2)).mp hP).2 0 1 (by decide)).symm
    · simp only [Fin.zero_eta, Fin.mk_one, CStarMatrix.add_apply, CStarMatrix.smul_apply,
        CStarMatrix.trace_add, CStarMatrix.trace_smul, smul_eq_mul,
        cstarTrace_diagBlockMatrix_offdiag _ (by decide : (1 : Fin 2) ≠ 0), mul_zero, add_zero]
      exact (((mem_channelChoiSystem_iff (Fin 2) (Fin 2)).mp hP).2 1 0 (by decide)).symm
    · simp only [Fin.mk_one, CStarMatrix.add_apply, CStarMatrix.smul_apply, CStarMatrix.trace_add,
        CStarMatrix.trace_smul, smul_eq_mul, cstarTrace_diagBlockMatrix_block, noTPVecA, noTPVecB]
      linear_combination (1 : ℂ) * h00_sum + htr01
  obtain ⟨c, hc⟩ := (mem_channelChoiSystem_iff_partialTrace_eq_smul_one (Fin 2) (Fin 2)).mp hP
  exact ⟨(mem_channelChoiSystem_iff_partialTrace_eq_smul_one (Fin 2) (Fin 2)).mpr
    ⟨c, hpt.trans hc⟩, hpt⟩

/-- Ambient quantum superchannel corresponding to `noTPChoiExt`. -/
def noTPExtSuperchannel :
    (CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ) →ₗ[ℂ]
      (CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ) :=
  (choiLift (Fin 2) (Fin 2) (Fin 2) (Fin 2)).symm noTPChoiExt

/-- `noTPExtSuperchannel` is a quantum superchannel on $\mathcal{L}(M_2, M_2)$. -/
theorem isQuantumSuperchannel_noTPExtSuperchannel :
    IsQuantumSuperchannel noTPExtSuperchannel := by
  rw [isQuantumSuperchannel_iff_choiLift_cp_and_tp]
  refine ⟨?_, fun φ hφ ↦ ?_⟩
  · change IsLinearMapCP
      (choiLift (Fin 2) (Fin 2) (Fin 2) (Fin 2)
        ((choiLift (Fin 2) (Fin 2) (Fin 2) (Fin 2)).symm noTPChoiExt))
    rw [LinearEquiv.apply_symm_apply]; exact isLinearMapCP_noTPChoiExt
  · have hmem := choiMatrix_mem_channelChoiSystem_of_isTracePreserving (Fin 2) (Fin 2) hφ
    rw [isTracePreserving_iff_choiMatrix] at hφ ⊢
    change cstarBlockPartialTraceRight (CStarMatrix.choiMatrix
      ((choiLift (Fin 2) (Fin 2) (Fin 2) (Fin 2)).symm noTPChoiExt φ)) = 1
    rw [choiMatrix_choiLift_symm, (noTPChoiExt_mem_channelChoiSystem hmem).2, hφ]

/-- The QSC on $SCPTP(2, 2)$ induced by restricting `noTPExtSuperchannel`. -/
def noTPExtQSC : scptpSubmodule (Fin 2) (Fin 2) →ₗ[ℂ] scptpSubmodule (Fin 2) (Fin 2) where
  toFun φ := ⟨noTPExtSuperchannel φ.1, by
    have hmem : CStarMatrix.choiMatrix (noTPExtSuperchannel φ.1) ∈
        channelChoiSystem (Fin 2) (Fin 2) := by
      change CStarMatrix.choiMatrix
        ((choiLift (Fin 2) (Fin 2) (Fin 2) (Fin 2)).symm noTPChoiExt φ.1) ∈ _
      rw [choiMatrix_choiLift_symm]
      exact (noTPChoiExt_mem_channelChoiSystem
        (choiMatrix_mem_channelChoiSystem_of_mem_scptpSubmodule φ.2)).1
    obtain ⟨ψ, hψ_mem, hψ_eq⟩ := exists_mem_scptpSubmodule_choiMatrix_eq hmem
    have hφψ : noTPExtSuperchannel φ.1 = ψ :=
      (CStarMatrix.choiEquiv (n := Fin 2) (A := CStarMatrix (Fin 2) (Fin 2) ℂ)).injective
        hψ_eq.symm
    rwa [hφψ]⟩
  map_add' φ ψ := Subtype.ext (noTPExtSuperchannel.map_add φ.1 ψ.1)
  map_smul' α φ := Subtype.ext (noTPExtSuperchannel.map_smul α φ.1)

/-- The induced Choi map of `noTPExtQSC` agrees with `noTPChoiExt` on $S(2, 2)$. -/
theorem inducedChoiMap_noTPExtQSC_apply (P : channelChoiSystem (Fin 2) (Fin 2)) :
    (inducedChoiMap noTPExtQSC P).1 = noTPChoiExt P.1 := by
  let φ := (scptpChoiEquiv (Fin 2) (Fin 2)).symm P
  have hP : P = scptpChoiEquiv (Fin 2) (Fin 2) φ :=
    ((scptpChoiEquiv (Fin 2) (Fin 2)).apply_symm_apply P).symm
  rw [hP, coe_inducedChoiMap_apply]
  change CStarMatrix.choiMatrix
      ((choiLift (Fin 2) (Fin 2) (Fin 2) (Fin 2)).symm noTPChoiExt φ.1) =
    noTPChoiExt (scptpChoiEquiv (Fin 2) (Fin 2) φ).1
  rw [choiMatrix_choiLift_symm, coe_scptpChoiEquiv_apply]

/-- `noTPExtQSC` is a genuine QSC on $SCPTP(2, 2)$. -/
theorem isQSC_noTPExtQSC : IsQSC noTPExtQSC := by
  have htp : ∀ φ : scptpSubmodule (Fin 2) (Fin 2),
      IsCPTP φ.1 → IsCPTP (noTPExtQSC φ).1 := fun φ hφ ↦ by
    have hS := (isQuantumSuperchannel_iff _).mp isQuantumSuperchannel_noTPExtSuperchannel
    exact (isCPTP_iff _).mpr ⟨hS.1 φ.1 ((isCPTP_iff _).mp hφ).1,
      hS.2.2 φ.1 ((isCPTP_iff _).mp hφ).2⟩
  rw [isQSC_iff_isCompletelyPositive_inducedChoiMap noTPExtQSC htp,
    OperatorSubsystem.isCompletelyPositive_iff]
  intro k M hM
  have heq : (M.map (inducedChoiMap noTPExtQSC)).map (channelChoiSystem (Fin 2) (Fin 2)).subtype =
      (M.map (channelChoiSystem (Fin 2) (Fin 2)).subtype).map noTPChoiExt := by
    ext i j u v a b; simp [inducedChoiMap_noTPExtQSC_apply]
  rw [heq]
  exact ((isLinearMapCP_iff noTPChoiExt).mp isLinearMapCP_noTPChoiExt) k _ hM

/-- Main impossibility theorem: the QSC `noTPExtQSC` on $SCPTP(2, 2)$ admits NO positive
(and in particular no completely positive) linear extension $M_2(M_2) \to M_2(M_2)$ that
preserves the matrix trace. -/
theorem not_exists_tp_pos_extension_noTPExtQSC :
    ¬ ∃ S_tilde :
        CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin 2) (Fin 2) ℂ) →ₗ[ℂ]
          CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin 2) (Fin 2) ℂ),
      (∀ X, 0 ≤ X → 0 ≤ S_tilde X) ∧
      (∀ P : channelChoiSystem (Fin 2) (Fin 2),
        S_tilde P.1 = (inducedChoiMap noTPExtQSC P).1) ∧
      (∀ X, CStarMatrix.trace (CStarMatrix.blockNonUnitalStarAlgEquiv (S_tilde X)) =
        CStarMatrix.trace (CStarMatrix.blockNonUnitalStarAlgEquiv X)) := by
  rintro ⟨S_tilde, hpos, hext, htp⟩
  have hdiag_nonneg : ∀ (X : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin 2) (Fin 2) ℂ)),
      0 ≤ X → ∀ i k : Fin 2, 0 ≤ X i i k k := fun X hX i k ↦ by
    have hpsd := CStarMatrix.nonneg_iff_posSemidef.mp
      ((CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff X).mpr hX)
    have hval : star (Pi.single (i, k) (1 : ℂ)) ⬝ᵥ
        ((CStarMatrix.ofMatrix.symm (CStarMatrix.blockNonUnitalStarAlgEquiv X)) *ᵥ
          Pi.single (i, k) (1 : ℂ)) = X i i k k := by
      simp [dotProduct, Matrix.mulVec_single, Pi.single_apply]
    exact Complex.nonneg_iff.mpr
      ⟨by simpa [hval] using hpsd.re_dotProduct_nonneg (Pi.single (i, k) 1),
       (Complex.conj_eq_iff_im.mp
         (congrArg (fun M ↦ M i i k k) (IsSelfAdjoint.of_nonneg hX).star_eq)).symm⟩
  have hzero_of_add : ∀ {z w : ℂ}, 0 ≤ z → 0 ≤ w → z + w = 0 → w = 0 := fun {z w} hz hw hzw ↦
    Complex.ext (by
      have hre : z.re + w.re = 0 := by simpa using congrArg Complex.re hzw
      simp only [Complex.zero_re]
      linarith [(Complex.nonneg_iff.mp hz).1, (Complex.nonneg_iff.mp hw).1, hre])
      (Complex.nonneg_iff.mp hw).2.symm
  have ha_nonneg := hdiag_nonneg _ (hpos _ (blockDiagUnit_nonneg 0 0))
  have hb_nonneg := hdiag_nonneg _ (hpos _ (blockDiagUnit_nonneg 0 1))
  have hc_nonneg := hdiag_nonneg _ (hpos _ (blockDiagUnit_nonneg 1 0))
  let P13 : channelChoiSystem (Fin 2) (Fin 2) :=
    ⟨blockDiagUnit 0 0 + blockDiagUnit 1 0, (blockDiagUnit_add_mem_channelChoiSystem 0 0).1⟩
  let P23 : channelChoiSystem (Fin 2) (Fin 2) :=
    ⟨blockDiagUnit 0 1 + blockDiagUnit 1 0, (blockDiagUnit_add_mem_channelChoiSystem 1 0).1⟩
  have h13 : S_tilde P13.1 = diagBlockMatrix noTPVecA := by
    rw [hext P13, inducedChoiMap_noTPExtQSC_apply]; simp [noTPChoiExt, P13]
  have h23 : S_tilde P23.1 = diagBlockMatrix noTPVecB := by
    rw [hext P23, inducedChoiMap_noTPExtQSC_apply]; simp [noTPChoiExt, P23]
  have hc01 : S_tilde (blockDiagUnit 1 0) 0 0 1 1 = 0 :=
    hzero_of_add (hb_nonneg 0 1) (hc_nonneg 0 1)
      (by simpa [P23, map_add, noTPVecB] using congrArg (fun M ↦ M 0 0 1 1) h23)
  have hc10 : S_tilde (blockDiagUnit 1 0) 1 1 0 0 = 0 :=
    hzero_of_add (hb_nonneg 1 0) (hc_nonneg 1 0)
      (by simpa [P23, map_add, noTPVecB] using congrArg (fun M ↦ M 1 1 0 0) h23)
  have ha01 : S_tilde (blockDiagUnit 0 0) 0 0 1 1 = 1 / 2 := by
    simpa [P13, map_add, noTPVecA, hc01] using congrArg (fun M ↦ M 0 0 1 1) h13
  have ha10 : S_tilde (blockDiagUnit 0 0) 1 1 0 0 = 1 := by
    simpa [P13, map_add, noTPVecA, hc10] using congrArg (fun M ↦ M 1 1 0 0) h13
  have htr := htp (blockDiagUnit 0 0)
  rw [cstarTrace_blockEquiv_blockDiagUnit, cstarTrace_blockNonUnitalStarAlgEquiv, Fin.sum_univ_two,
    cstarTrace_eq_sum, cstarTrace_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two, ha01, ha10] at htr
  have hre_tr : (S_tilde (blockDiagUnit 0 0) 0 0 0 0).re + (1 / 2 : ℝ) +
      (1 + (S_tilde (blockDiagUnit 0 0) 1 1 1 1).re) = 1 := by
    simpa using congrArg Complex.re htr
  linarith [(Complex.nonneg_iff.mp (ha_nonneg 0 0)).1, (Complex.nonneg_iff.mp (ha_nonneg 1 1)).1]

/-- In particular, `noTPExtQSC` admits no quantum superchannel extension whose Choi lift
preserves the full matrix trace. -/
theorem not_exists_tp_quantumSuperchannel_extension_noTPExtQSC :
    ¬ ∃ S :
        (CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ) →ₗ[ℂ]
          (CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ),
      IsQuantumSuperchannel S ∧
      (∀ φ : scptpSubmodule (Fin 2) (Fin 2), S φ.1 = (noTPExtQSC φ).1) ∧
      (∀ X, CStarMatrix.trace (CStarMatrix.blockNonUnitalStarAlgEquiv
          (choiLift (Fin 2) (Fin 2) (Fin 2) (Fin 2) S X)) =
        CStarMatrix.trace (CStarMatrix.blockNonUnitalStarAlgEquiv X)) := by
  rintro ⟨S, hS, hS_ext, hS_tp⟩
  apply not_exists_tp_pos_extension_noTPExtQSC
  refine ⟨choiLift (Fin 2) (Fin 2) (Fin 2) (Fin 2) S, fun X hX ↦ ?_, fun P ↦ ?_, hS_tp⟩
  · exact ((isQuantumSuperchannel_iff_choiLift_cp_and_tp S).mp hS).1.map_nonneg hX
  · let φ := (scptpChoiEquiv (Fin 2) (Fin 2)).symm P
    have hP : P.1 = CStarMatrix.choiMatrix φ.1 := (choiMatrix_scptpChoiEquiv_symm _ _ P).symm
    rw [hP, choiLift_apply, hS_ext φ]
    have hP' : P = scptpChoiEquiv (Fin 2) (Fin 2) φ :=
      ((scptpChoiEquiv (Fin 2) (Fin 2)).apply_symm_apply P).symm
    conv_rhs => rw [hP', coe_inducedChoiMap_apply]

/-- Consequently, for any flattened Choi map $\widetilde{\Phi}$ extending `inducedChoiMap
noTPExtQSC` on $S(2, 2)$, the constrained CPTP extension set
`tpSuperchannelChoiExtensions Φtilde` is empty (`main.tex` line 437). -/
theorem tpSuperchannelChoiExtensions_eq_empty_of_eq_noTPExtQSC
    (Φtilde : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ →ₗ[ℂ]
      CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hΦ : ∀ P : channelChoiSystem (Fin 2) (Fin 2),
      Φtilde (CStarMatrix.blockNonUnitalStarAlgEquiv P.1) =
        CStarMatrix.blockNonUnitalStarAlgEquiv (inducedChoiMap noTPExtQSC P).1) :
    tpSuperchannelChoiExtensions Φtilde = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro Stilde hStilde
  rw [mem_tpSuperchannelChoiExtensions_iff] at hStilde
  obtain ⟨hStilde_cptp, hStilde_eq⟩ := hStilde
  let flat := CStarMatrix.blockNonUnitalStarAlgEquiv (m := Fin 2) (n := Fin 2) (A := ℂ)
  let S_tilde :
      CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin 2) (Fin 2) ℂ) →ₗ[ℂ]
        CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
    { toFun := fun X ↦ flat.symm (Stilde (flat X))
      map_add' := fun X Y ↦ by rw [map_add, map_add, map_add]
      map_smul' := fun c X ↦ by rw [RingHom.id_apply, map_smul, map_smul, map_smul] }
  apply not_exists_tp_pos_extension_noTPExtQSC
  refine ⟨S_tilde, fun X hX ↦ ?_, fun P ↦ ?_, fun X ↦ ?_⟩
  · have hpos := ((isCPTP_iff Stilde).mp hStilde_cptp).1.map_nonneg
      ((CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff X).mpr hX)
    exact (CStarMatrix.blockNonUnitalStarAlgEquiv_symm_nonneg_iff _).mpr hpos
  · have hP_mem : flat P.1 ∈ flatChannelChoiSystem (Fin 2) (Fin 2) := by
      rw [mem_flatChannelChoiSystem_iff, StarAlgEquiv.symm_apply_apply]
      exact P.2
    change flat.symm (Stilde (flat P.1)) = (inducedChoiMap noTPExtQSC P).1
    rw [hStilde_eq _ hP_mem, hΦ P, StarAlgEquiv.symm_apply_apply]
  · change CStarMatrix.trace (flat (flat.symm (Stilde (flat X)))) = CStarMatrix.trace (flat X)
    rw [StarAlgEquiv.apply_symm_apply]
    exact (QuantumInformation.isTracePreserving_iff Stilde).mp
      ((isCPTP_iff Stilde).mp hStilde_cptp).2 (flat X)

/-- Concrete instance: for the flattened Choi lift of `noTPExtSuperchannel`, the trace-preserving
CP extension set `tpSuperchannelChoiExtensions` is empty (`main.tex` line 437). -/
theorem tpSuperchannelChoiExtensions_noTPExtQSC_eq_empty :
    tpSuperchannelChoiExtensions
        (flatChoiLift (Fin 2) (Fin 2) (Fin 2) (Fin 2) noTPExtSuperchannel) = ∅ := by
  refine tpSuperchannelChoiExtensions_eq_empty_of_eq_noTPExtQSC _ fun P ↦ ?_
  rw [flatChoiLift_apply, StarAlgEquiv.symm_apply_apply]
  have hchoi : choiLift (Fin 2) (Fin 2) (Fin 2) (Fin 2) noTPExtSuperchannel P.1 =
      noTPChoiExt P.1 := by
    change choiLift (Fin 2) (Fin 2) (Fin 2) (Fin 2)
      ((choiLift (Fin 2) (Fin 2) (Fin 2) (Fin 2)).symm noTPChoiExt) P.1 = _
    rw [LinearEquiv.apply_symm_apply]
  rw [hchoi, inducedChoiMap_noTPExtQSC_apply]

end NoTPExtension

/-! ### Subsection 3.2: Tensor Product of Superchannel Extensions (`main.tex` L290–291) -/

section TensorSuperchannels

/-- Canonical `⋆`-algebra equivalence regrouping the flattened Choi matrix of a bipartite map
from $M_{d_1 \times d_2}(M_{r_1 \times r_2})$ to $M_{(d_1 \times r_1) \times (d_2 \times r_2)}$. -/
def choiProdFlattenEquiv (d₁ r₁ d₂ r₂ : Type*) [Fintype d₁] [Fintype r₁]
    [Fintype d₂] [Fintype r₂] :
    CStarMatrix (d₁ × d₂) (d₁ × d₂) (CStarMatrix (r₁ × r₂) (r₁ × r₂) ℂ) ≃⋆ₐ[ℂ]
      CStarMatrix ((d₁ × r₁) × (d₂ × r₂)) ((d₁ × r₁) × (d₂ × r₂)) ℂ where
  toFun X := CStarMatrix.ofMatrix fun p q ↦
    X (p.1.1, p.2.1) (q.1.1, q.2.1) (p.1.2, p.2.2) (q.1.2, q.2.2)
  invFun Y := CStarMatrix.ofMatrix fun i j ↦ CStarMatrix.ofMatrix fun a b ↦
    Y ((i.1, a.1), (i.2, a.2)) ((j.1, b.1), (j.2, b.2))
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_mul' X Y := CStarMatrix.ext fun ⟨⟨i₁, a₁⟩, ⟨i₂, a₂⟩⟩ ⟨⟨j₁, b₁⟩, ⟨j₂, b₂⟩⟩ ↦ by
    simp only [CStarMatrix.mul_apply, CStarMatrix.sum_apply]
    change ∑ k : d₁ × d₂, ∑ c : r₁ × r₂,
        X (i₁, i₂) k (a₁, a₂) c * Y k (j₁, j₂) c (b₁, b₂) =
      ∑ p : (d₁ × r₁) × (d₂ × r₂),
        X (i₁, i₂) (p.1.1, p.2.1) (a₁, a₂) (p.1.2, p.2.2) *
          Y (p.1.1, p.2.1) (j₁, j₂) (p.1.2, p.2.2) (b₁, b₂)
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (Equiv.prodProdProdComm d₁ d₂ r₁ r₂) _ _ fun _ ↦ rfl
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  map_star' _ := CStarMatrix.ext fun _ _ ↦ by simp only [CStarMatrix.star_apply]; rfl

@[simp, grind =]
theorem choiProdFlattenEquiv_apply {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [Fintype r₁]
    [Fintype d₂] [Fintype r₂]
    (X : CStarMatrix (d₁ × d₂) (d₁ × d₂) (CStarMatrix (r₁ × r₂) (r₁ × r₂) ℂ))
    (p q : (d₁ × r₁) × (d₂ × r₂)) :
    choiProdFlattenEquiv d₁ r₁ d₂ r₂ X p q =
      X (p.1.1, p.2.1) (q.1.1, q.2.1) (p.1.2, p.2.2) (q.1.2, q.2.2) := by rfl

@[simp, grind =]
theorem choiProdFlattenEquiv_symm_apply {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [Fintype r₁]
    [Fintype d₂] [Fintype r₂]
    (Y : CStarMatrix ((d₁ × r₁) × (d₂ × r₂)) ((d₁ × r₁) × (d₂ × r₂)) ℂ)
    (i j : d₁ × d₂) (a b : r₁ × r₂) :
    (choiProdFlattenEquiv d₁ r₁ d₂ r₂).symm Y i j a b =
      Y ((i.1, a.1), (i.2, a.2)) ((j.1, b.1), (j.2, b.2)) := by rfl

@[simp]
theorem choiProdFlattenEquiv_nonneg_iff {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [Fintype r₁]
    [Fintype d₂] [Fintype r₂]
    (X : CStarMatrix (d₁ × d₂) (d₁ × d₂) (CStarMatrix (r₁ × r₂) (r₁ × r₂) ℂ)) :
    0 ≤ choiProdFlattenEquiv d₁ r₁ d₂ r₂ X ↔ 0 ≤ X :=
  ⟨fun h ↦ (choiProdFlattenEquiv d₁ r₁ d₂ r₂).symm_apply_apply X ▸
      _root_.map_nonneg (choiProdFlattenEquiv d₁ r₁ d₂ r₂).symm.toNonUnitalStarAlgHom h,
   fun h ↦ _root_.map_nonneg (choiProdFlattenEquiv d₁ r₁ d₂ r₂).toNonUnitalStarAlgHom h⟩

private lemma choiProdFlattenEquiv_choiMatrix_linearMapTensor
    {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype r₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype r₂]
    (φ₁ : CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ)
    (φ₂ : CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ) :
    choiProdFlattenEquiv d₁ r₁ d₂ r₂ (CStarMatrix.choiMatrix (linearMapTensor φ₁ φ₂)) =
      cstarKronecker
        (CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix φ₁))
        (CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix φ₂)) := by
  ext ⟨⟨i₁, a₁⟩, ⟨i₂, a₂⟩⟩ ⟨⟨j₁, b₁⟩, ⟨j₂, b₂⟩⟩
  rw [choiProdFlattenEquiv_apply, choiMatrix_linearMapTensor, cstarKronecker_apply,
    cstarKronecker_apply, CStarMatrix.blockNonUnitalStarAlgEquiv_apply,
    CStarMatrix.blockNonUnitalStarAlgEquiv_apply]

/-- Tensor product $S_1 \otimes S_2$ of two ambient supermaps
$S_1 : \mathcal{L}(M_{d_1}, M_{r_1}) \to \mathcal{L}(M_{d_2}, M_{r_2})$ and
$S_2 : \mathcal{L}(M_{d_3}, M_{r_3}) \to \mathcal{L}(M_{d_4}, M_{r_4})$. -/
def superchannelTensor {d₁ r₁ d₂ r₂ d₃ r₃ d₄ r₄ : Type*}
    [Fintype d₁] [DecidableEq d₁] [Fintype r₁] [DecidableEq r₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype r₂]
    [Fintype d₃] [DecidableEq d₃] [Fintype r₃] [DecidableEq r₃]
    [Fintype d₄] [DecidableEq d₄] [Fintype r₄]
    (S₁ : (CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) →ₗ[ℂ]
      (CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ))
    (S₂ : (CStarMatrix d₃ d₃ ℂ →ₗ[ℂ] CStarMatrix r₃ r₃ ℂ) →ₗ[ℂ]
      (CStarMatrix d₄ d₄ ℂ →ₗ[ℂ] CStarMatrix r₄ r₄ ℂ)) :
    (CStarMatrix (d₁ × d₃) (d₁ × d₃) ℂ →ₗ[ℂ] CStarMatrix (r₁ × r₃) (r₁ × r₃) ℂ) →ₗ[ℂ]
      (CStarMatrix (d₂ × d₄) (d₂ × d₄) ℂ →ₗ[ℂ] CStarMatrix (r₂ × r₄) (r₂ × r₄) ℂ) :=
  let T := linearMapTensor (flatChoiLift d₁ r₁ d₂ r₂ S₁) (flatChoiLift d₃ r₃ d₄ r₄ S₂)
  let inLin :
      CStarMatrix (d₁ × d₃) (d₁ × d₃) (CStarMatrix (r₁ × r₃) (r₁ × r₃) ℂ) →ₗ[ℂ]
        CStarMatrix ((d₁ × r₁) × (d₃ × r₃)) ((d₁ × r₁) × (d₃ × r₃)) ℂ :=
    { toFun := choiProdFlattenEquiv d₁ r₁ d₃ r₃
      map_add' := map_add (choiProdFlattenEquiv d₁ r₁ d₃ r₃)
      map_smul' := map_smul (choiProdFlattenEquiv d₁ r₁ d₃ r₃) }
  let outLin :
      CStarMatrix ((d₂ × r₂) × (d₄ × r₄)) ((d₂ × r₂) × (d₄ × r₄)) ℂ →ₗ[ℂ]
        CStarMatrix (d₂ × d₄) (d₂ × d₄) (CStarMatrix (r₂ × r₄) (r₂ × r₄) ℂ) :=
    { toFun := (choiProdFlattenEquiv d₂ r₂ d₄ r₄).symm
      map_add' := map_add (choiProdFlattenEquiv d₂ r₂ d₄ r₄).symm
      map_smul' := map_smul (choiProdFlattenEquiv d₂ r₂ d₄ r₄).symm }
  (choiLift (d₁ × d₃) (r₁ × r₃) (d₂ × d₄) (r₂ × r₄)).symm ((outLin.comp T).comp inLin)

private lemma choiLift_superchannelTensor {d₁ r₁ d₂ r₂ d₃ r₃ d₄ r₄ : Type*}
    [Fintype d₁] [DecidableEq d₁] [Fintype r₁] [DecidableEq r₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype r₂]
    [Fintype d₃] [DecidableEq d₃] [Fintype r₃] [DecidableEq r₃]
    [Fintype d₄] [DecidableEq d₄] [Fintype r₄]
    (S₁ : (CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) →ₗ[ℂ]
      (CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ))
    (S₂ : (CStarMatrix d₃ d₃ ℂ →ₗ[ℂ] CStarMatrix r₃ r₃ ℂ) →ₗ[ℂ]
      (CStarMatrix d₄ d₄ ℂ →ₗ[ℂ] CStarMatrix r₄ r₄ ℂ))
    (P : CStarMatrix (d₁ × d₃) (d₁ × d₃) (CStarMatrix (r₁ × r₃) (r₁ × r₃) ℂ)) :
    choiLift (d₁ × d₃) (r₁ × r₃) (d₂ × d₄) (r₂ × r₄) (superchannelTensor S₁ S₂) P =
      (choiProdFlattenEquiv d₂ r₂ d₄ r₄).symm
        (linearMapTensor (flatChoiLift d₁ r₁ d₂ r₂ S₁) (flatChoiLift d₃ r₃ d₄ r₄ S₂)
          (choiProdFlattenEquiv d₁ r₁ d₃ r₃ P)) := by
  change choiLift (d₁ × d₃) (r₁ × r₃) (d₂ × d₄) (r₂ × r₄)
    ((choiLift (d₁ × d₃) (r₁ × r₃) (d₂ × d₄) (r₂ × r₄)).symm _) P = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- Applying `superchannelTensor S₁ S₂` to a pure tensor map $\phi_1 \otimes \phi_2$ yields
$S_1(\phi_1) \otimes S_2(\phi_2)$. -/
@[simp]
theorem superchannelTensor_linearMapTensor {d₁ r₁ d₂ r₂ d₃ r₃ d₄ r₄ : Type*}
    [Fintype d₁] [DecidableEq d₁] [Fintype r₁] [DecidableEq r₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype r₂]
    [Fintype d₃] [DecidableEq d₃] [Fintype r₃] [DecidableEq r₃]
    [Fintype d₄] [DecidableEq d₄] [Fintype r₄]
    (S₁ : (CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) →ₗ[ℂ]
      (CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ))
    (S₂ : (CStarMatrix d₃ d₃ ℂ →ₗ[ℂ] CStarMatrix r₃ r₃ ℂ) →ₗ[ℂ]
      (CStarMatrix d₄ d₄ ℂ →ₗ[ℂ] CStarMatrix r₄ r₄ ℂ))
    (φ₁ : CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ)
    (φ₂ : CStarMatrix d₃ d₃ ℂ →ₗ[ℂ] CStarMatrix r₃ r₃ ℂ) :
    superchannelTensor S₁ S₂ (linearMapTensor φ₁ φ₂) = linearMapTensor (S₁ φ₁) (S₂ φ₂) := by
  apply (CStarMatrix.choiEquiv (n := d₂ × d₄) (A := CStarMatrix (r₂ × r₄) (r₂ × r₄) ℂ)).injective
  change CStarMatrix.choiMatrix (superchannelTensor S₁ S₂ (linearMapTensor φ₁ φ₂)) =
    CStarMatrix.choiMatrix (linearMapTensor (S₁ φ₁) (S₂ φ₂))
  rw [← choiLift_apply, choiLift_superchannelTensor,
    choiProdFlattenEquiv_choiMatrix_linearMapTensor, linearMapTensor_kronecker,
    flatChoiLift_choiMatrix, flatChoiLift_choiMatrix,
    ← choiProdFlattenEquiv_choiMatrix_linearMapTensor, StarAlgEquiv.symm_apply_apply]

private lemma cstarPartialTraceRight_stdBasis_prod {d r : Type*} [DecidableEq d]
    [Fintype r] [DecidableEq r] (i j : d) (a b : r) :
    cstarPartialTraceRight (CStarMatrix.stdBasis (i, a) (j, b)) =
      if a = b then CStarMatrix.stdBasis i j else 0 := by
  ext u v
  rw [cstarPartialTraceRight_apply]
  by_cases hab : a = b
  · subst hab
    simp only [CStarMatrix.stdBasis_apply, Prod.mk.injEq, ↓reduceIte]
    rw [Finset.sum_eq_single a]
    · by_cases hi : i = u <;> by_cases hj : j = v <;> simp [hi, hj]
    · intro c _ hc; simp [hc.symm]
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
  · simp only [hab, ↓reduceIte, CStarMatrix.zero_apply, CStarMatrix.stdBasis_apply, Prod.mk.injEq]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    have hne : ¬ ((i = u ∧ a = c) ∧ j = v ∧ b = c) :=
      fun ⟨⟨_, h1⟩, _, h2⟩ ↦ hab (h1.trans h2.symm)
    simp [hne]

private lemma cstarPartialTraceRight_choiProdFlattenEquiv_symm_kronecker
    {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [Fintype r₁] [Fintype d₂] [Fintype r₂]
    (X : CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ) (Y : CStarMatrix (d₂ × r₂) (d₂ × r₂) ℂ) :
    cstarPartialTraceRight (CStarMatrix.blockNonUnitalStarAlgEquiv
      ((choiProdFlattenEquiv d₁ r₁ d₂ r₂).symm (cstarKronecker X Y))) =
    cstarKronecker (cstarPartialTraceRight X) (cstarPartialTraceRight Y) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [cstarPartialTraceRight_apply, CStarMatrix.blockNonUnitalStarAlgEquiv_apply,
    choiProdFlattenEquiv_symm_apply, cstarKronecker_apply, Fintype.sum_prod_type, Finset.sum_mul,
    Finset.mul_sum]
  exact Finset.sum_comm

/-- The tensor product `superchannelTensor S₁ S₂` of two quantum superchannels is again a
quantum superchannel. -/
theorem isQuantumSuperchannel_superchannelTensor {d₁ r₁ d₂ r₂ d₃ r₃ d₄ r₄ : Type*}
    [Fintype d₁] [DecidableEq d₁] [Fintype r₁] [DecidableEq r₁] [Nonempty r₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype r₂]
    [Fintype d₃] [DecidableEq d₃] [Fintype r₃] [DecidableEq r₃] [Nonempty r₃]
    [Fintype d₄] [DecidableEq d₄] [Fintype r₄]
    {S₁ : (CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) →ₗ[ℂ]
      (CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ)}
    {S₂ : (CStarMatrix d₃ d₃ ℂ →ₗ[ℂ] CStarMatrix r₃ r₃ ℂ) →ₗ[ℂ]
      (CStarMatrix d₄ d₄ ℂ →ₗ[ℂ] CStarMatrix r₄ r₄ ℂ)}
    (hS₁ : IsQuantumSuperchannel S₁) (hS₂ : IsQuantumSuperchannel S₂) :
    IsQuantumSuperchannel (superchannelTensor S₁ S₂) := by
  let T₁ := flatChoiLift d₁ r₁ d₂ r₂ S₁
  let T₂ := flatChoiLift d₃ r₃ d₄ r₄ S₂
  have hT_cp := isLinearMapCP_linearMapTensor
    (isLinearMapCP_flatChoiLift_of_isQuantumSuperchannel hS₁)
    (isLinearMapCP_flatChoiLift_of_isQuantumSuperchannel hS₂)
  rw [isQuantumSuperchannel_iff_choiLift_cp_and_tp]
  refine ⟨(isLinearMapCP_iff _).mpr fun k M hM ↦ ?_, fun Φ hΦ ↦ ?_⟩
  · have hM' : 0 ≤ M.map (choiProdFlattenEquiv d₁ r₁ d₃ r₃) :=
      _root_.map_nonneg
        (CStarMatrix.mapₙₐ (n := Fin k) (choiProdFlattenEquiv d₁ r₁ d₃ r₃).toNonUnitalStarAlgHom)
        hM
    have hpos := (isLinearMapCP_iff _).mp hT_cp k _ hM'
    have hmap : M.map (choiLift (d₁ × d₃) (r₁ × r₃) (d₂ × d₄) (r₂ × r₄)
          (superchannelTensor S₁ S₂)) =
        CStarMatrix.mapₙₐ (n := Fin k)
          (choiProdFlattenEquiv d₂ r₂ d₄ r₄).symm.toNonUnitalStarAlgHom
          ((M.map (choiProdFlattenEquiv d₁ r₁ d₃ r₃)).map (linearMapTensor T₁ T₂)) := by
      ext i j u v a b
      exact congrArg (fun Z ↦ Z u v a b) (choiLift_superchannelTensor S₁ S₂ (M i j))
    rw [hmap]
    exact _root_.map_nonneg
      (CStarMatrix.mapₙₐ (n := Fin k) (choiProdFlattenEquiv d₂ r₂ d₄ r₄).symm.toNonUnitalStarAlgHom)
      hpos
  · obtain ⟨N₁, _, hN₁_one, hN₁_eq⟩ :=
      exists_unital_cp_partialTrace_eq_of_isQuantumSuperchannel hS₁
    obtain ⟨N₂, _, hN₂_one, hN₂_eq⟩ :=
      exists_unital_cp_partialTrace_eq_of_isQuantumSuperchannel hS₂
    have hN₁' : ∀ X, cstarPartialTraceRight (T₁ X) = N₁ (cstarPartialTraceRight X) := hN₁_eq
    have hN₂' : ∀ Y, cstarPartialTraceRight (T₂ Y) = N₂ (cstarPartialTraceRight Y) := hN₂_eq
    rw [isTracePreserving_iff_choiMatrix] at hΦ ⊢
    rw [← choiLift_apply, choiLift_superchannelTensor, ← cstarPartialTraceRight_blockEquiv]
    let C := choiProdFlattenEquiv d₁ r₁ d₃ r₃ (CStarMatrix.choiMatrix Φ)
    have hpt_all : cstarPartialTraceRight (CStarMatrix.blockNonUnitalStarAlgEquiv
          ((choiProdFlattenEquiv d₂ r₂ d₄ r₄).symm (linearMapTensor T₁ T₂ C))) =
        linearMapTensor N₁ N₂ (cstarBlockPartialTraceRight (CStarMatrix.choiMatrix Φ)) := by
      have hterm : ∀ (i₁ j₁ : d₁) (a₁ b₁ : r₁) (i₃ j₃ : d₃) (a₃ b₃ : r₃),
          cstarPartialTraceRight (CStarMatrix.blockNonUnitalStarAlgEquiv
            ((choiProdFlattenEquiv d₂ r₂ d₄ r₄).symm
              (cstarKronecker (T₁ (CStarMatrix.stdBasis (i₁, a₁) (j₁, b₁)))
                (T₂ (CStarMatrix.stdBasis (i₃, a₃) (j₃, b₃)))))) =
            if a₁ = b₁ ∧ a₃ = b₃ then
              cstarKronecker (N₁ (CStarMatrix.stdBasis i₁ j₁)) (N₂ (CStarMatrix.stdBasis i₃ j₃))
            else 0 := by
        intro i₁ j₁ a₁ b₁ i₃ j₃ a₃ b₃
        rw [cstarPartialTraceRight_choiProdFlattenEquiv_symm_kronecker, hN₁', hN₂',
          cstarPartialTraceRight_stdBasis_prod, cstarPartialTraceRight_stdBasis_prod]
        by_cases h1 : a₁ = b₁ <;> by_cases h3 : a₃ = b₃ <;> simp [h1, h3]
      let F : CStarMatrix ((d₂ × r₂) × (d₄ × r₄)) ((d₂ × r₂) × (d₄ × r₄)) ℂ →ₗ[ℂ]
          CStarMatrix (d₂ × d₄) (d₂ × d₄) ℂ :=
        { toFun := fun Y ↦ cstarPartialTraceRight (CStarMatrix.blockNonUnitalStarAlgEquiv
            ((choiProdFlattenEquiv d₂ r₂ d₄ r₄).symm Y))
          map_add' := fun Y₁ Y₂ ↦ by rw [map_add, map_add, map_add]
          map_smul' := fun c Y ↦ by rw [RingHom.id_apply, map_smul, map_smul, map_smul] }
      change F (linearMapTensor T₁ T₂ C) =
        linearMapTensor N₁ N₂ (cstarBlockPartialTraceRight (CStarMatrix.choiMatrix Φ))
      rw [linearMapTensor_apply, map_sum]
      simp_rw [map_sum, map_smul]
      rw [Fintype.sum_prod_type]
      have hLHS : (∑ i₁ : d₁, ∑ a₁ : r₁, ∑ q₁ : d₁ × r₁, ∑ p₂ : d₃ × r₃, ∑ q₂ : d₃ × r₃,
          C ((i₁, a₁), p₂) (q₁, q₂) •
            F (cstarKronecker (T₁ (CStarMatrix.stdBasis (i₁, a₁) q₁))
              (T₂ (CStarMatrix.stdBasis p₂ q₂)))) =
          ∑ i₁ : d₁, ∑ a₁ : r₁, ∑ j₁ : d₁, ∑ i₃ : d₃, ∑ a₃ : r₃, ∑ j₃ : d₃,
            C ((i₁, a₁), (i₃, a₃)) ((j₁, a₁), (j₃, a₃)) •
              cstarKronecker (N₁ (CStarMatrix.stdBasis i₁ j₁))
                (N₂ (CStarMatrix.stdBasis i₃ j₃)) := by
        refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun a₁ _ ↦ ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        rw [Finset.sum_eq_single a₁]
        · rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i₃ _ ↦ Finset.sum_congr rfl fun a₃ _ ↦ ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun j₃ _ ↦ ?_
          rw [Finset.sum_eq_single a₃]
          · exact congrArg (C ((i₁, a₁), (i₃, a₃)) ((j₁, a₁), (j₃, a₃)) • ·)
              (by simpa [F] using hterm i₁ j₁ a₁ a₁ i₃ j₃ a₃ a₃)
          · intro b₃ _ hb₃
            have hz : F (cstarKronecker (T₁ (CStarMatrix.stdBasis (i₁, a₁) (j₁, a₁)))
                (T₂ (CStarMatrix.stdBasis (i₃, a₃) (j₃, b₃)))) = 0 := by
              simpa [F, hb₃.symm] using hterm i₁ j₁ a₁ a₁ i₃ j₃ a₃ b₃
            rw [hz, smul_zero]
          · intro ha₃; exact False.elim (ha₃ (Finset.mem_univ a₃))
        · intro b₁ _ hb₁
          refine Finset.sum_eq_zero fun p₂ _ ↦ Finset.sum_eq_zero fun q₂ _ ↦ ?_
          have hz : F (cstarKronecker (T₁ (CStarMatrix.stdBasis (i₁, a₁) (j₁, b₁)))
              (T₂ (CStarMatrix.stdBasis p₂ q₂))) = 0 := by
            simpa [F, hb₁.symm] using hterm i₁ j₁ a₁ b₁ p₂.1 q₂.1 p₂.2 q₂.2
          rw [hz, smul_zero]
        · intro ha₁; exact False.elim (ha₁ (Finset.mem_univ a₁))
      rw [hLHS, linearMapTensor_apply]
      refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i₃ _ ↦ ?_
      have hcomm : (∑ a₁ : r₁, ∑ a₃ : r₃, ∑ j₃ : d₃,
          C ((i₁, a₁), (i₃, a₃)) ((j₁, a₁), (j₃, a₃)) •
            cstarKronecker (N₁ (CStarMatrix.stdBasis i₁ j₁))
              (N₂ (CStarMatrix.stdBasis i₃ j₃))) =
          ∑ j₃ : d₃, ∑ a₁ : r₁, ∑ a₃ : r₃,
            C ((i₁, a₁), (i₃, a₃)) ((j₁, a₁), (j₃, a₃)) •
              cstarKronecker (N₁ (CStarMatrix.stdBasis i₁ j₁))
                (N₂ (CStarMatrix.stdBasis i₃ j₃)) := by
        conv_lhs => arg 2; ext a₁; rw [Finset.sum_comm]
        exact Finset.sum_comm
      rw [hcomm]
      refine Finset.sum_congr rfl fun j₃ _ ↦ ?_
      simp_rw [← Finset.sum_smul]
      congr 1
      rw [cstarBlockPartialTraceRight_apply, cstarTrace_eq_sum, Fintype.sum_prod_type]
      rfl
    rw [hpt_all, hΦ, ← cstarKronecker_one_one, linearMapTensor_kronecker, hN₁_one, hN₂_one,
      cstarKronecker_one_one]

/-- Extending two QSCs $\Gamma_1, \Gamma_2$ to quantum superchannels $S_1, S_2$ yields a quantum
superchannel $S_1 \otimes S_2$ whose restriction to $SCPTP(d_1 d_3, r_1 r_3)$ is a QSC agreeing
with $\Gamma_1 \otimes \Gamma_2$ on embedded tensors. -/
theorem exists_tensor_qsc_extension {d₁ r₁ d₂ r₂ d₃ r₃ d₄ r₄ : Type*}
    [Fintype d₁] [DecidableEq d₁] [Fintype r₁] [DecidableEq r₁] [Nonempty d₁] [Nonempty r₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype r₂] [Nonempty d₂]
    [Fintype d₃] [DecidableEq d₃] [Fintype r₃] [DecidableEq r₃] [Nonempty d₃] [Nonempty r₃]
    [Fintype d₄] [DecidableEq d₄] [Fintype r₄] [Nonempty d₄]
    {Γ₁ : scptpSubmodule d₁ r₁ →ₗ[ℂ] scptpSubmodule d₂ r₂}
    {Γ₂ : scptpSubmodule d₃ r₃ →ₗ[ℂ] scptpSubmodule d₄ r₄}
    (hΓ₁ : IsQSC Γ₁) (hΓ₂ : IsQSC Γ₂) :
    ∃ (S₁ : (CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) →ₗ[ℂ]
          (CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ))
      (S₂ : (CStarMatrix d₃ d₃ ℂ →ₗ[ℂ] CStarMatrix r₃ r₃ ℂ) →ₗ[ℂ]
          (CStarMatrix d₄ d₄ ℂ →ₗ[ℂ] CStarMatrix r₄ r₄ ℂ))
      (hS : IsQuantumSuperchannel (superchannelTensor S₁ S₂)),
      IsQuantumSuperchannel S₁ ∧ IsQuantumSuperchannel S₂ ∧
      (∀ φ₁ : scptpSubmodule d₁ r₁, S₁ φ₁.1 = (Γ₁ φ₁).1) ∧
      (∀ φ₂ : scptpSubmodule d₃ r₃, S₂ φ₂.1 = (Γ₂ φ₂).1) ∧
      IsQSC (restrictToQSC (superchannelTensor S₁ S₂) hS) ∧
      (∀ (x : scptpSubmodule d₁ r₁) (y : scptpSubmodule d₃ r₃),
        (restrictToQSC (superchannelTensor S₁ S₂) hS
          (scptpTensorEmbed d₁ r₁ d₃ r₃ (x ⊗ₜ[ℂ] y))).1 =
        linearMapTensor (Γ₁ x).1 (Γ₂ y).1) := by
  classical
  obtain ⟨S₁, hS₁, hS₁_ext⟩ := exists_quantumSuperchannel_extension_of_isQSC hΓ₁
  obtain ⟨S₂, hS₂, hS₂_ext⟩ := exists_quantumSuperchannel_extension_of_isQSC hΓ₂
  have hS := isQuantumSuperchannel_superchannelTensor hS₁ hS₂
  refine ⟨S₁, S₂, hS, hS₁, hS₂, hS₁_ext, hS₂_ext, isQSC_restrictToQSC _ hS, fun x y ↦ ?_⟩
  rw [coe_restrictToQSC_apply, coe_scptpTensorEmbed_tmul, superchannelTensor_linearMapTensor,
    hS₁_ext, hS₂_ext]

end TensorSuperchannels

/-! ### Subsection 3.2: Non-Uniqueness on $S(4, 2)$ and Source Discrepancy Counterexamples
(`main.tex` L293–323) -/

section TensorNonUniquenessAndErrata

/-- Diagonal $2 \times 2$ block matrix $\begin{pmatrix} a & 0 \\ 0 & b \end{pmatrix}$ in
$M_2(M_1)$. -/
def diagTwoOne (a b : ℂ) : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin 1) (Fin 1) ℂ) :=
  CStarMatrix.ofMatrix fun i j ↦
    CStarMatrix.ofMatrix fun _ _ ↦ if i = j then (if i = 0 then a else b) else 0

@[simp, grind =]
theorem diagTwoOne_apply (a b : ℂ) (i j : Fin 2) (u v : Fin 1) :
    diagTwoOne a b i j u v = if i = j then (if i = 0 then a else b) else 0 := by rfl

/-- For $a \ne b$, `diagTwoOne a b` does not belong to $S(2, 1)$. -/
theorem diagTwoOne_not_mem_channelChoiSystem {a b : ℂ} (hab : a ≠ b) :
    diagTwoOne a b ∉ channelChoiSystem (Fin 2) (Fin 1) := by
  intro hmem
  have h := ((mem_channelChoiSystem_iff (Fin 2) (Fin 1)).mp hmem).1 0 1
  simp only [cstarTrace_eq_sum, Fintype.sum_unique, diagTwoOne_apply, ↓reduceIte,
    Fin.one_eq_zero_iff] at h
  exact hab (by simpa using h)

/-- Evaluating `nonUniqueExt1 (Fin 1)` and `nonUniqueExt2 (Fin 1)` on `diagTwoOne a b` yields
$a$ and $b$ respectively. -/
theorem nonUniqueExt_diagTwoOne (a b : ℂ) :
    nonUniqueExt1 (Fin 1) (diagTwoOne a b) 0 0 0 0 = a ∧
      nonUniqueExt2 (Fin 1) (diagTwoOne a b) 0 0 0 0 = b := by
  constructor <;> simp [cstarTrace_eq_sum]

/-- The identity map on $\mathcal{L}(M_d, M_r)$ is a quantum superchannel. -/
theorem isQuantumSuperchannel_id (d r : Type*) [Fintype d] [DecidableEq d] [Fintype r] :
    IsQuantumSuperchannel
      (LinearMap.id :
        (CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix r r ℂ) →ₗ[ℂ]
          (CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix r r ℂ)) := by
  rw [isQuantumSuperchannel_iff]
  exact ⟨fun _ h ↦ h, fun _ _ _ _ _ h ↦ by simpa using h, fun _ h ↦ h⟩

/-- Traceless block element $E_{00} \otimes (E_{00} - E_{11}) \in S(2, 2)$ used to construct an
element of $S(4, 2)$ separating $\mathrm{id} \otimes S_a$ and $\mathrm{id} \otimes S_b$. -/
def tracelessBlock22 : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
  CStarMatrix.ofMatrix fun i j ↦
    if i = 0 ∧ j = 0 then CStarMatrix.stdBasis 0 0 - CStarMatrix.stdBasis 1 1 else 0

@[simp, grind =]
theorem tracelessBlock22_apply (i j : Fin 2) :
    tracelessBlock22 i j =
      if i = 0 ∧ j = 0 then CStarMatrix.stdBasis 0 0 - CStarMatrix.stdBasis 1 1 else 0 := by rfl

theorem tracelessBlock22_mem_channelChoiSystem :
    tracelessBlock22 ∈ channelChoiSystem (Fin 2) (Fin 2) := by
  rw [mem_channelChoiSystem_iff]
  refine ⟨fun i j ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [CStarMatrix.trace_sub, CStarMatrix.trace_stdBasis]
  · fin_cases i <;> fin_cases j <;> simp_all

/-- Repaired non-uniqueness theorem for tensor products of QSC extensions: tensoring the identity
superchannel on $\mathcal{L}(M_2, M_2)$ with the two extensions `S_a` and `S_b` of the same QSC
on $SCPTP(2, 1)$ yields distinct QSCs on $SCPTP(2 \times 2, 2 \times 1)$. -/
theorem restrictToQSC_superchannelTensor_id_ne :
    let S_id : (CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ) →ₗ[ℂ]
        (CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ) := LinearMap.id
    let S_a := (choiLift (Fin 2) (Fin 1) (Fin 1) (Fin 1)).symm (nonUniqueExt1 (Fin 1))
    let S_b := (choiLift (Fin 2) (Fin 1) (Fin 1) (Fin 1)).symm (nonUniqueExt2 (Fin 1))
    have hSa : IsQuantumSuperchannel S_a :=
      isQuantumSuperchannel_choiLift_symm_nonUniqueExt1 (Fin 1)
    have hSb : IsQuantumSuperchannel S_b :=
      isQuantumSuperchannel_choiLift_symm_nonUniqueExt2 (Fin 1)
    have hId : IsQuantumSuperchannel S_id := isQuantumSuperchannel_id (Fin 2) (Fin 2)
    have hTa : IsQuantumSuperchannel (superchannelTensor S_id S_a) :=
      isQuantumSuperchannel_superchannelTensor hId hSa
    have hTb : IsQuantumSuperchannel (superchannelTensor S_id S_b) :=
      isQuantumSuperchannel_superchannelTensor hId hSb
    restrictToQSC S_a hSa = restrictToQSC S_b hSb ∧
      restrictToQSC (superchannelTensor S_id S_a) hTa ≠
        restrictToQSC (superchannelTensor S_id S_b) hTb := by
  intro S_id S_a S_b hSa hSb hId hTa hTb
  refine ⟨by
    ext φ X a b
    rw [coe_restrictToQSC_apply, coe_restrictToQSC_apply]
    exact congrArg (fun f ↦ f X a b) (choiLift_symm_nonUniqueExt1_eq_on_scptpSubmodule φ),
    fun hne ↦ ?_⟩
  let φ₁ : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ :=
    (CStarMatrix.choiEquiv (n := Fin 2) (A := CStarMatrix (Fin 2) (Fin 2) ℂ)).symm
      tracelessBlock22
  let φ₂ : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 1) (Fin 1) ℂ :=
    (CStarMatrix.choiEquiv (n := Fin 2) (A := CStarMatrix (Fin 1) (Fin 1) ℂ)).symm
      (diagTwoOne 1 0)
  have hφ₁_choi : CStarMatrix.choiMatrix φ₁ = tracelessBlock22 :=
    (CStarMatrix.choiEquiv (n := Fin 2) (A := CStarMatrix (Fin 2) (Fin 2) ℂ)).apply_symm_apply _
  have hφ₂_choi : CStarMatrix.choiMatrix φ₂ = diagTwoOne 1 0 :=
    (CStarMatrix.choiEquiv (n := Fin 2) (A := CStarMatrix (Fin 1) (Fin 1) ℂ)).apply_symm_apply _
  let Φ := linearMapTensor φ₁ φ₂
  have hΦ_choi_mem : CStarMatrix.choiMatrix Φ ∈
      channelChoiSystem (Fin 2 × Fin 2) (Fin 2 × Fin 1) := by
    rw [mem_channelChoiSystem_iff]
    have hdiag : ∀ p : Fin 2 × Fin 2, CStarMatrix.trace (CStarMatrix.choiMatrix Φ p p) = 0 := by
      rintro ⟨i₁, _⟩
      rw [choiMatrix_linearMapTensor, cstarTrace_cstarKronecker, hφ₁_choi]
      have htr₁ : CStarMatrix.trace (tracelessBlock22 i₁ i₁) = 0 := by
        fin_cases i₁ <;> simp [CStarMatrix.trace_sub, CStarMatrix.trace_stdBasis]
      rw [htr₁, zero_mul]
    have hoff : ∀ p q : Fin 2 × Fin 2, p ≠ q →
        CStarMatrix.trace (CStarMatrix.choiMatrix Φ p q) = 0 := by
      rintro ⟨i₁, i₃⟩ ⟨j₁, j₃⟩ hpq
      rw [choiMatrix_linearMapTensor, cstarTrace_cstarKronecker, hφ₁_choi, hφ₂_choi]
      by_cases hij₁ : i₁ = j₁
      · have hij₃ : i₃ ≠ j₃ := fun h ↦ hpq (Prod.ext hij₁ h)
        have htr₂ : CStarMatrix.trace (diagTwoOne 1 0 i₃ j₃) = 0 := by
          rw [cstarTrace_eq_sum, Fintype.sum_unique]; simp [hij₃]
        rw [htr₂, mul_zero]
      · have htr₁ : CStarMatrix.trace (tracelessBlock22 i₁ j₁) = 0 := by
          fin_cases i₁ <;> fin_cases j₁ <;> simp_all
        rw [htr₁, zero_mul]
    exact ⟨fun p q ↦ (hdiag p).trans (hdiag q).symm, hoff⟩
  obtain ⟨Φ', hΦ'_mem, hΦ'_choi⟩ := exists_mem_scptpSubmodule_choiMatrix_eq hΦ_choi_mem
  have hΦ_eq : Φ = Φ' :=
    (CStarMatrix.choiEquiv (n := Fin 2 × Fin 2)
      (A := CStarMatrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ)).injective hΦ'_choi.symm
  have heval : superchannelTensor S_id S_a Φ = superchannelTensor S_id S_b Φ := by
    simpa [coe_restrictToQSC_apply] using congrArg (fun Γ ↦ (Γ ⟨Φ, hΦ_eq ▸ hΦ'_mem⟩).1) hne
  have hchoi_eq :
      CStarMatrix.choiMatrix (superchannelTensor S_id S_a Φ) (0, 0) (0, 0) (0, 0) (0, 0) =
        CStarMatrix.choiMatrix (superchannelTensor S_id S_b Φ) (0, 0) (0, 0) (0, 0) (0, 0) :=
    by rw [heval]
  simp only [Φ, S_id, superchannelTensor_linearMapTensor, choiMatrix_linearMapTensor,
    cstarKronecker_apply, LinearMap.id_apply, hφ₁_choi] at hchoi_eq
  have hSa_val : CStarMatrix.choiMatrix (S_a φ₂) 0 0 0 0 = 1 := by
    change CStarMatrix.choiMatrix
      ((choiLift (Fin 2) (Fin 1) (Fin 1) (Fin 1)).symm (nonUniqueExt1 (Fin 1)) φ₂) 0 0 0 0 = 1
    rw [choiMatrix_choiLift_symm, hφ₂_choi, (nonUniqueExt_diagTwoOne 1 0).1]
  have hSb_val : CStarMatrix.choiMatrix (S_b φ₂) 0 0 0 0 = 0 := by
    change CStarMatrix.choiMatrix
      ((choiLift (Fin 2) (Fin 1) (Fin 1) (Fin 1)).symm (nonUniqueExt2 (Fin 1)) φ₂) 0 0 0 0 = 0
    rw [choiMatrix_choiLift_symm, hφ₂_choi, (nonUniqueExt_diagTwoOne 1 0).2]
  have htraceless0 : tracelessBlock22 0 0 0 0 = 1 := by simp [CStarMatrix.stdBasis_apply]
  rw [htraceless0, hSa_val, hSb_val, one_mul, one_mul] at hchoi_eq
  exact one_ne_zero hchoi_eq

/-- Erratum Counterexample A: under the Choi tensor product on $M_{2 \times 2}(M_{2 \times 1})$,
the tensor product of $1 \in S(2, 2)$ and `diagTwoOne a b` does NOT belong to $S(4, 2)$ whenever
$a \ne b$. -/
theorem choiTensor_one_diagTwoOne_not_mem_channelChoiSystem {a b : ℂ} (hab : a ≠ b) :
    let φ₁ : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ :=
      (CStarMatrix.choiEquiv (n := Fin 2) (A := CStarMatrix (Fin 2) (Fin 2) ℂ)).symm 1
    let φ₂ : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 1) (Fin 1) ℂ :=
      (CStarMatrix.choiEquiv (n := Fin 2) (A := CStarMatrix (Fin 1) (Fin 1) ℂ)).symm
        (diagTwoOne a b)
    CStarMatrix.choiMatrix (linearMapTensor φ₁ φ₂) ∉
      channelChoiSystem (Fin 2 × Fin 2) (Fin 2 × Fin 1) := by
  intro φ₁ φ₂ hmem
  have hφ₁ : CStarMatrix.choiMatrix φ₁ = 1 :=
    (CStarMatrix.choiEquiv (n := Fin 2) (A := CStarMatrix (Fin 2) (Fin 2) ℂ)).apply_symm_apply 1
  have hφ₂ : CStarMatrix.choiMatrix φ₂ = diagTwoOne a b :=
    (CStarMatrix.choiEquiv (n := Fin 2) (A := CStarMatrix (Fin 1) (Fin 1) ℂ)).apply_symm_apply _
  have htr := ((mem_channelChoiSystem_iff (Fin 2 × Fin 2) (Fin 2 × Fin 1)).mp hmem).1 (0, 0) (0, 1)
  rw [choiMatrix_linearMapTensor, choiMatrix_linearMapTensor, cstarTrace_cstarKronecker,
    cstarTrace_cstarKronecker, hφ₁, hφ₂] at htr
  have h1 : CStarMatrix.trace
      ((1 : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin 2) (Fin 2) ℂ)) 0 0) = 2 := by
    simp [CStarMatrix.trace_one]
  have ha : CStarMatrix.trace (diagTwoOne a b 0 0) = a := by
    rw [cstarTrace_eq_sum, Fintype.sum_unique]; simp
  have hb : CStarMatrix.trace (diagTwoOne a b 1 1) = b := by
    rw [cstarTrace_eq_sum, Fintype.sum_unique]; simp
  rw [h1, ha, hb] at htr
  exact hab (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) htr)

/-- Companion explanation for Erratum A: the unshuffled Kronecker block matrix
$I_4 \otimes \mathrm{diag}(a, b)$ viewed as a $4 \times 4$ matrix of $2 \times 2$ blocks
belongs to $S(4, 2)$ because each diagonal $2 \times 2$ block has trace $a + b$. -/
theorem unshuffled_one_kronecker_diag_mem_channelChoiSystem (a b : ℂ) :
    let D : CStarMatrix (Fin 2) (Fin 2) ℂ :=
      CStarMatrix.ofMatrix (Matrix.diagonal fun k : Fin 2 ↦ if k = 0 then a else b)
    let M : CStarMatrix (Fin 4) (Fin 4) (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
      CStarMatrix.blockNonUnitalStarAlgEquiv.symm
        (cstarKronecker (1 : CStarMatrix (Fin 4) (Fin 4) ℂ) D)
    M ∈ channelChoiSystem (Fin 4) (Fin 2) ∧
      ∀ i : Fin 4, CStarMatrix.trace (M i i) = a + b := by
  intro D M
  have hdiag : ∀ i : Fin 4, CStarMatrix.trace (M i i) = a + b := fun i ↦ by
    rw [cstarTrace_eq_sum, Fin.sum_univ_two]; simp [M, D, cstarKronecker_apply]
  refine ⟨(mem_channelChoiSystem_iff (Fin 4) (Fin 2)).mpr
    ⟨fun i j ↦ (hdiag i).trans (hdiag j).symm, fun i j hij ↦ ?_⟩, hdiag⟩
  rw [cstarTrace_eq_sum, Fin.sum_univ_two]; simp [M, D, cstarKronecker_apply, hij]

/-- Constant depolarizing replacement quantum superchannel on $\mathcal{L}(M_2, M_2)$ sending
$\phi \mapsto \frac{1}{2}\mathrm{Tr}(C_\phi)\,\Delta_{2,2}$. -/
def depolSuperchannel :
    (CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ) →ₗ[ℂ]
      (CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ) where
  toFun φ :=
    ((1 / 2 : ℂ) * CStarMatrix.trace
        (CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix φ))) •
      depolarizingChannel (Fin 2) (Fin 2)
  map_add' φ ψ := by
    have hadd : CStarMatrix.choiMatrix (φ + ψ) =
        CStarMatrix.choiMatrix φ + CStarMatrix.choiMatrix ψ := by
      ext; simp [CStarMatrix.choiMatrix_apply]
    rw [hadd, map_add, CStarMatrix.trace_add, mul_add, add_smul]
  map_smul' c φ := by
    have hsmul : CStarMatrix.choiMatrix (c • φ) = c • CStarMatrix.choiMatrix φ := by
      ext; simp [CStarMatrix.choiMatrix_apply]
    rw [hsmul, map_smul, CStarMatrix.trace_smul, RingHom.id_apply, smul_eq_mul, smul_smul]
    congr 1; ring

private lemma flatChoiLift_depolSuperchannel_apply
    (C : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    flatChoiLift (Fin 2) (Fin 2) (Fin 2) (Fin 2) depolSuperchannel C =
      ((1 / 4 : ℂ) * CStarMatrix.trace C) •
        (1 : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  let φ := (CStarMatrix.choiEquiv (n := Fin 2) (A := CStarMatrix (Fin 2) (Fin 2) ℂ)).symm
    (CStarMatrix.blockNonUnitalStarAlgEquiv.symm C)
  have hchoi : CStarMatrix.choiMatrix φ = CStarMatrix.blockNonUnitalStarAlgEquiv.symm C :=
    (CStarMatrix.choiEquiv (n := Fin 2) (A := CStarMatrix (Fin 2) (Fin 2) ℂ)).apply_symm_apply _
  rw [flatChoiLift_apply, ← hchoi, choiLift_apply]
  change CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix (depolSuperchannel φ)) = _
  have hdep : CStarMatrix.choiMatrix (depolSuperchannel φ) =
      ((1 / 2 : ℂ) * CStarMatrix.trace C) •
        CStarMatrix.choiMatrix (depolarizingChannel (Fin 2) (Fin 2)) :=
    by ext i j a b; simp [depolSuperchannel, CStarMatrix.choiMatrix_apply, hchoi]
  rw [hdep, choiMatrix_depolarizingChannel, map_smul, map_smul, map_one, smul_smul]
  congr 1; simp only [Fintype.card_fin, Nat.cast_ofNat]; ring

/-- `depolSuperchannel` is a quantum superchannel on $\mathcal{L}(M_2, M_2)$. -/
theorem isQuantumSuperchannel_depolSuperchannel :
    IsQuantumSuperchannel depolSuperchannel := by
  rw [isQuantumSuperchannel_iff_choiLift_cp_and_tp]
  have hflat_cp : IsLinearMapCP (flatChoiLift (Fin 2) (Fin 2) (Fin 2) (Fin 2) depolSuperchannel) :=
    by
    rw [isLinearMapCP_iff_choiMatrix_nonneg, ← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff,
      CStarMatrix.nonneg_iff_posSemidef]
    have hdiag : CStarMatrix.ofMatrix.symm
        (CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix
          (flatChoiLift (Fin 2) (Fin 2) (Fin 2) (Fin 2) depolSuperchannel))) =
        (1 / 4 : ℝ) • (1 : Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))
          ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ) := by
      ext ⟨p, q⟩ ⟨p', q'⟩
      simp only [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.blockNonUnitalStarAlgEquiv_apply,
        CStarMatrix.choiMatrix_apply, flatChoiLift_depolSuperchannel_apply,
        CStarMatrix.trace_stdBasis, CStarMatrix.smul_apply, CStarMatrix.one_apply, smul_eq_mul,
        Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, Complex.real_smul]
      by_cases hp : p = p' <;> by_cases hq : q = q' <;> simp [hp, hq]
    rw [hdiag]
    exact (Matrix.PosSemidef.one (n := (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) (R := ℂ)).smul
      (by norm_num)
  refine ⟨(isLinearMapCP_iff _).mpr fun k M hM ↦ ?_, fun φ hφ ↦ ?_⟩
  · let flat := CStarMatrix.blockNonUnitalStarAlgEquiv (m := Fin 2) (n := Fin 2) (A := ℂ)
    have hpos := (isLinearMapCP_iff _).mp hflat_cp k (M.map flat)
      (_root_.map_nonneg (CStarMatrix.mapₙₐ (n := Fin k) flat.toNonUnitalStarAlgHom) hM)
    have heq : M.map (choiLift (Fin 2) (Fin 2) (Fin 2) (Fin 2) depolSuperchannel) =
        CStarMatrix.mapₙₐ (n := Fin k) flat.symm.toNonUnitalStarAlgHom
          ((M.map flat).map (flatChoiLift (Fin 2) (Fin 2) (Fin 2) (Fin 2) depolSuperchannel)) := by
      ext i j u v a b; simp [flatChoiLift_apply, flat]
    rw [heq]
    exact _root_.map_nonneg (CStarMatrix.mapₙₐ (n := Fin k) flat.symm.toNonUnitalStarAlgHom) hpos
  · have htr2 :
        CStarMatrix.trace (CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix φ)) =
          2 := by
      rw [cstarTrace_blockNonUnitalStarAlgEquiv, Fin.sum_univ_two, CStarMatrix.choiMatrix_apply,
        CStarMatrix.choiMatrix_apply, (QuantumInformation.isTracePreserving_iff φ).mp hφ,
        (QuantumInformation.isTracePreserving_iff φ).mp hφ, CStarMatrix.trace_stdBasis,
        CStarMatrix.trace_stdBasis]
      norm_num
    have hdep : depolSuperchannel φ = depolarizingChannel (Fin 2) (Fin 2) := by
      change ((1 / 2 : ℂ) * CStarMatrix.trace (CStarMatrix.blockNonUnitalStarAlgEquiv
        (CStarMatrix.choiMatrix φ))) • depolarizingChannel (Fin 2) (Fin 2) = _
      rw [htr2]; norm_num
    rw [hdep]
    exact ((isCPTP_iff _).mp isCPTP_depolarizingChannel).2

/-- Erratum Counterexample B: tensoring the constant depolarizing replacement superchannel
`depolSuperchannel` with `S_a` and `S_b` yields quantum superchannels that restrict to the EXACT
SAME QSC on all of $SCPTP(2 \times 2, 2 \times 1)$ ($S(4, 2)$). -/
theorem exists_quantumSuperchannel_superchannelTensor_eq_on_scptp :
    let S_a := (choiLift (Fin 2) (Fin 1) (Fin 1) (Fin 1)).symm (nonUniqueExt1 (Fin 1))
    let S_b := (choiLift (Fin 2) (Fin 1) (Fin 1) (Fin 1)).symm (nonUniqueExt2 (Fin 1))
    ∃ (S : (CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ) →ₗ[ℂ]
          (CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ))
      (hS : IsQuantumSuperchannel S),
      let hSa : IsQuantumSuperchannel S_a :=
        isQuantumSuperchannel_choiLift_symm_nonUniqueExt1 (Fin 1)
      let hSb : IsQuantumSuperchannel S_b :=
        isQuantumSuperchannel_choiLift_symm_nonUniqueExt2 (Fin 1)
      let hTa : IsQuantumSuperchannel (superchannelTensor S S_a) :=
        isQuantumSuperchannel_superchannelTensor hS hSa
      let hTb : IsQuantumSuperchannel (superchannelTensor S S_b) :=
        isQuantumSuperchannel_superchannelTensor hS hSb
      restrictToQSC (superchannelTensor S S_a) hTa =
        restrictToQSC (superchannelTensor S S_b) hTb := by
  intro S_a S_b
  refine ⟨depolSuperchannel, isQuantumSuperchannel_depolSuperchannel, ?_⟩
  intro hSa hSb hTa hTb
  ext Φ X u v
  have hchoi_mem := choiMatrix_mem_channelChoiSystem_of_mem_scptpSubmodule Φ.2
  have heq : superchannelTensor depolSuperchannel S_a Φ.1 =
      superchannelTensor depolSuperchannel S_b Φ.1 := by
    apply (CStarMatrix.choiEquiv (n := Fin 2 × Fin 1)
      (A := CStarMatrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ)).injective
    change CStarMatrix.choiMatrix (superchannelTensor depolSuperchannel S_a Φ.1) =
      CStarMatrix.choiMatrix (superchannelTensor depolSuperchannel S_b Φ.1)
    rw [← choiLift_apply, ← choiLift_apply, choiLift_superchannelTensor,
      choiLift_superchannelTensor]
    congr 1
    let T := flatChoiLift (Fin 2) (Fin 2) (Fin 2) (Fin 2) depolSuperchannel
    let Ta := flatChoiLift (Fin 2) (Fin 1) (Fin 1) (Fin 1) S_a
    let Tb := flatChoiLift (Fin 2) (Fin 1) (Fin 1) (Fin 1) S_b
    let C := choiProdFlattenEquiv (Fin 2) (Fin 2) (Fin 2) (Fin 1) (CStarMatrix.choiMatrix Φ.1)
    have hTab_std : ∀ (idx : Fin 2)
        (U : CStarMatrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ →ₗ[ℂ]
          CStarMatrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ),
        (∀ Y x y, U Y x y = Y (idx, 0) (idx, 0)) →
        ∀ p q : Fin 2 × Fin 1,
          U (CStarMatrix.stdBasis p q) = if p = (idx, 0) ∧ q = (idx, 0) then 1 else 0 :=
      fun idx U hU p q ↦ by
        ext x y
        rw [hU, CStarMatrix.stdBasis_apply, Subsingleton.elim x (0, 0),
          Subsingleton.elim y (0, 0)]
        split_ifs <;> simp
    have hTa_std := hTab_std 0 Ta fun Y x y ↦ by
      rw [flatChoiLift_apply, CStarMatrix.blockNonUnitalStarAlgEquiv_apply]
      change (choiLift (Fin 2) (Fin 1) (Fin 1) (Fin 1)
        ((choiLift (Fin 2) (Fin 1) (Fin 1) (Fin 1)).symm (nonUniqueExt1 (Fin 1)))
        (CStarMatrix.blockNonUnitalStarAlgEquiv.symm Y)) x.1 y.1 x.2 y.2 = _
      rw [LinearEquiv.apply_symm_apply, nonUniqueExt1_apply, cstarTrace_eq_sum, Fintype.sum_unique]
      rfl
    have hTb_std := hTab_std 1 Tb fun Y x y ↦ by
      rw [flatChoiLift_apply, CStarMatrix.blockNonUnitalStarAlgEquiv_apply]
      change (choiLift (Fin 2) (Fin 1) (Fin 1) (Fin 1)
        ((choiLift (Fin 2) (Fin 1) (Fin 1) (Fin 1)).symm (nonUniqueExt2 (Fin 1)))
        (CStarMatrix.blockNonUnitalStarAlgEquiv.symm Y)) x.1 y.1 x.2 y.2 = _
      rw [LinearEquiv.apply_symm_apply, nonUniqueExt2_apply, cstarTrace_eq_sum, Fintype.sum_unique]
      rfl
    have hT_std : ∀ p q : Fin 2 × Fin 2,
        T (CStarMatrix.stdBasis p q) = if p = q then (1 / 4 : ℂ) • 1 else 0 := fun p q ↦ by
      rw [flatChoiLift_depolSuperchannel_apply, CStarMatrix.trace_stdBasis]; split_ifs <;> simp
    have hsum : ∀ (idx : Fin 2)
        (U : CStarMatrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ →ₗ[ℂ]
          CStarMatrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ),
        (∀ p q, U (CStarMatrix.stdBasis p q) = if p = (idx, 0) ∧ q = (idx, 0) then 1 else 0) →
        linearMapTensor T U C =
          ((∑ p : Fin 2 × Fin 2, C (p, (idx, 0)) (p, (idx, 0))) * (1 / 4 : ℂ)) •
            (1 : CStarMatrix ((Fin 2 × Fin 2) × (Fin 1 × Fin 1))
              ((Fin 2 × Fin 2) × (Fin 1 × Fin 1)) ℂ) := fun idx U hU ↦ by
      rw [linearMapTensor_apply, Finset.sum_mul, Finset.sum_smul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_eq_single p]
      · rw [Finset.sum_eq_single (idx, 0)]
        · rw [Finset.sum_eq_single (idx, 0)]
          · simp [hT_std, hU, cstarKronecker_smul_left, smul_smul, mul_comm]
          · intro s _ hs; simp [hU, hs]
          · intro hs; exact False.elim (hs (Finset.mem_univ _))
        · intro r _ hr
          refine Finset.sum_eq_zero fun s _ ↦ ?_
          simp [hU, hr]
        · intro hr; exact False.elim (hr (Finset.mem_univ _))
      · intro q _ hq
        refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
        simp [hT_std, hq.symm]
      · intro hp; exact False.elim (hp (Finset.mem_univ p))
    rw [hsum 0 Ta hTa_std, hsum 1 Tb hTb_std]
    congr 2
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    have hblk := ((mem_channelChoiSystem_iff (Fin 2 × Fin 2) (Fin 2 × Fin 1)).mp hchoi_mem).1
      (i₁, 0) (i₁, 1)
    simp only [cstarTrace_eq_sum, Fintype.sum_prod_type, Fintype.sum_unique] at hblk
    simpa [C] using hblk
  rw [coe_restrictToQSC_apply, coe_restrictToQSC_apply]
  exact congrArg (fun ψ ↦ ψ X u v) heq

end TensorNonUniquenessAndErrata

end Papers.arxiv_2210_00370
