module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arindam Mitra, "Quantifying unsharpness of
   observables in an outcome-independent way", arXiv:2201.02578 (v1),
   https://arxiv.org/abs/2201.02578, DOI: https://doi.org/10.1007/s10773-022-05219-2. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_02578.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.Defs

/-!
# Liu–Luo Uncertainty Equivalence, Qubit Tomography, and Resource-Theoretic Results

This module formalizes Sections 2.4, 3.3, 5, and 6 of Arindam Mitra, *"Quantifying unsharpness
of observables in an outcome-independent way"* (`arXiv:2201.02578v1`):
1. Sections 2.4 and 3.3: positivity of the
   Liu–Luo noise operator $N^{\mathcal{A}}_\alpha$, quadratic-form representation and positive
   semidefiniteness of $F_\rho(\mathcal{A})$, sharpness characterization via $F_\rho(\mathcal{A})$
   and $f(\mathcal{A})$, and the exact trace/trace-norm identities relating $F_\rho(\mathcal{A})$
   to $\mathcal{E}^L(\rho; \mathcal{A})$, $\mathcal{E}^L(\mathcal{A})$, and
   $\mathcal{E}'^L(\mathcal{A})$.
2. Section 5: Pauli eigenstate tomography of an unknown qubit observable on
   $\mathbb{C}^2$ (`EuclideanSpace ℂ (Fin 2)`), closed-form minimum eigenvalue formula for
   positive contractions $0 \le T \le 1$, and experimental reconstruction of $\mathcal{E}^L$,
   $\mathcal{E}'^L$, $\mathcal{E}$, and $\mathcal{E}'$.
3. Section 6: pullback of rank-one PVMs under the depolarizing channel
   $\Gamma^t_d$ producing white-noise observables $\mathcal{A}^t$, and necessity of sharp PVMs
   for perfect orthogonal-state discrimination.

## Main declarations

- `Papers.arxiv_2201_02578.noiseOp_eq_sum_conj`, `Papers.arxiv_2201_02578.noiseOp_isPositive`,
  `Papers.arxiv_2201_02578.uncertaintyFunc_eq_quadratic_form`,
  `Papers.arxiv_2201_02578.uncertaintyMatrix_posSemidef`,
  `Papers.arxiv_2201_02578.trace_uncertaintyMatrix_eq_ludersUnsharpnessState`,
  `Papers.arxiv_2201_02578.traceNorm_uncertaintyMatrix_eq_ludersUnsharpnessState`,
  `Papers.arxiv_2201_02578.exists_isDensityOperator_traceNorm_uncertaintyMatrix_eq`,
  `Papers.arxiv_2201_02578.ludersUnsharpnessAvg_eq_traceNorm_avgUncertaintyMatrix`,
  `Papers.arxiv_2201_02578.entrywiseL1Unsharpness_eq_zero_iff_isSharpPOVM`: Sections 2.4 and 3.3.
- `Papers.arxiv_2201_02578.ketZPlus`, `Papers.arxiv_2201_02578.ketZMinus`,
  `Papers.arxiv_2201_02578.ketXPlus`, `Papers.arxiv_2201_02578.ketXMinus`,
  `Papers.arxiv_2201_02578.ketYPlus`, `Papers.arxiv_2201_02578.ketYMinus`,
  `Papers.arxiv_2201_02578.minEigenvalue_fin_two`,
  `Papers.arxiv_2201_02578.eMatrix_offDiag_eq_reconstruct`,
  `Papers.arxiv_2201_02578.exists_qubit_POVM_paper_eq36_ne_offDiag`: Section 5 qubit tomography.
- `Papers.arxiv_2201_02578.superopDual_depolarizingChannel_eq_whiteNoisePOVM`,
  `Papers.arxiv_2201_02578.not_isSharpPOVM_superopDual_depolarizingChannel`,
  `Papers.arxiv_2201_02578.isSharpPOVM_of_perfectDiscrimination_basis`,
  `Papers.arxiv_2201_02578.not_perfectDiscrimination_whiteNoisePOVM`:
  Section 6 resource results.

## Source correspondence

- `unsharpness_of-observables_v3.tex`:
  - Section 2.4 (, Eqs. (1)–(4))
  - Section 3.3 (, Eqs. (15)–(20))
  - Section 5 (, Eqs. (35)–(39))
  - Section 6

## Formalization Notes

See `Papers/arxiv_2201_02578/README.md` (`## Formalization Notes`; Section 5 displays $d$ in the
lower-right entry of $E^{\mathcal{A}}$ where the diagonal entries are $a$ and $b$, and Eq. (36)
omits a factor of $2$ in the reconstruction of $c$).
-/

public section

namespace Papers.arxiv_2201_02578

open QuantumInformation
open scoped InnerProductSpace ComplexOrder

section LiuLuoUncertainty

open Matrix

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Algebraic decomposition of the Liu–Luo noise operator for any POVM:
$N^{\mathcal{A}}_\alpha = \sum_i (\alpha_i \mathbb{I} - K^{\mathcal{A}}_\alpha) A_i
(\alpha_i \mathbb{I} - K^{\mathcal{A}}_\alpha)$ (Section 2.4). -/
theorem noiseOp_eq_sum_conj [Fintype ι] {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) (α : ι → ℝ) :
    noiseOp A α =
      ∑ i, ((α i : ℂ) • 1 - outcomeOp A α) * A i * ((α i : ℂ) • 1 - outcomeOp A α) := by
  let K : H →ₗ[ℂ] H := outcomeOp A α
  have hterm : ∀ i : ι,
      ((α i : ℂ) • 1 - K) * A i * ((α i : ℂ) • 1 - K) =
        ((α i ^ 2 : ℝ) : ℂ) • A i - K * ((α i : ℂ) • A i) - ((α i : ℂ) • A i) * K +
          K * A i * K := fun i ↦ by
    ext x
    simp only [sub_mul, mul_sub, smul_mul_assoc, one_mul, mul_smul_comm, mul_one,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp,
      smul_sub, smul_smul, Complex.ofReal_pow, ← sq]
    abel
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hK1 : (∑ i : ι, K * ((α i : ℂ) • A i)) = K * K := by
    rw [← Finset.mul_sum, ← outcomeOp_def]
  have hK2 : (∑ i : ι, ((α i : ℂ) • A i) * K) = K * K := by
    rw [← Finset.sum_mul, ← outcomeOp_def]
  have hK3 : (∑ i : ι, K * A i * K) = K * K := by
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hA.sum_eq_one, mul_one]
  rw [hK1, hK2, hK3, ← outcomeSqOp_def, noiseOp_def]
  change outcomeSqOp A α - K * K = outcomeSqOp A α - K * K - K * K + K * K
  abel

/-- The Liu–Luo noise operator $N^{\mathcal{A}}_\alpha$ is positive for any POVM $\mathcal{A}$ and
real outcome values $\alpha : \iota \to \mathbb{R}$. -/
theorem noiseOp_isPositive [Fintype ι] {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) (α : ι → ℝ) :
    (noiseOp A α).IsPositive := by
  rw [noiseOp_eq_sum_conj hA α]
  refine LinearMap.isPositive_sum _ fun i _ ↦ ?_
  let B : H →ₗ[ℂ] H := (α i : ℂ) • 1 - outcomeOp A α
  have hBsym : B.IsSymmetric := by
    have hKsym : (outcomeOp A α).IsSymmetric := by
      rw [outcomeOp_def]
      refine fun x y ↦ ?_
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_sum,
        inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hA.isSymmetric j x y]
    exact (LinearMap.IsSymmetric.one.smul (Complex.conj_ofReal _)).sub hKsym
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · change ⟪(B * A i * B) x, y⟫_ℂ = ⟪x, (B * A i * B) y⟫_ℂ
    simp only [mul_apply_eq_comp]
    rw [hBsym (A i (B x)) y, hA.isSymmetric i (B x) (B y), ← hBsym x (A i (B y))]
  · change 0 ≤ (⟪(B * A i * B) x, x⟫_ℂ).re
    simp only [mul_apply_eq_comp]
    rw [hBsym (A i (B x)) x]
    exact (hA.isPositive i).re_inner_nonneg_left (B x)

/-- Symmetry of the Liu–Luo uncertainty matrix $F_\rho(\mathcal{A})$. -/
theorem uncertaintyMatrix_isSymm [DecidableEq ι] (ρ : H →ₗ[ℂ] H) (A : ι → (H →ₗ[ℂ] H)) :
    (uncertaintyMatrix ρ A).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, uncertaintyMatrix_apply, eq_comm, add_comm]
  split_ifs with h
  · subst h; rfl
  · rfl

/-- Trace identity Eq. (15)–(16): for any density operator $\rho$ and POVM
$\mathcal{A}$, $\mathrm{Tr}[F_\rho(\mathcal{A})] = \mathcal{E}^L(\rho; \mathcal{A})$. -/
theorem trace_uncertaintyMatrix_eq_ludersUnsharpnessState [Fintype ι] [DecidableEq ι]
    {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ) {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    (uncertaintyMatrix ρ A).trace = ludersUnsharpnessState ρ A := by
  rw [Matrix.trace]
  have hdiag : ∀ i : ι, Matrix.diag (uncertaintyMatrix ρ A) i =
      (LinearMap.trace ℂ H (ρ * A i)).re - (LinearMap.trace ℂ H (ρ * (A i * A i))).re := fun i ↦ by
    simp only [Matrix.diag_apply, uncertaintyMatrix_apply, ↓reduceIte]
    have hhalf : (2 : ℂ)⁻¹ • (A i * A i + A i * A i) = A i * A i := by
      ext x
      simp only [LinearMap.smul_apply, LinearMap.add_apply, mul_apply_eq_comp]
      rw [← two_smul ℂ (A i (A i x)), smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
    rw [hhalf]
  simp_rw [hdiag, Finset.sum_sub_distrib, ← Complex.re_sum, ← map_sum, ← Finset.mul_sum,
    hA.sum_eq_one, mul_one, hρ.trace_eq_one, Complex.one_re, ← eMatrix_def,
    ludersUnsharpnessState_def, ludersRepeatProb_def]

/-- Nonnegativity of the entrywise $\ell^1$ uncertainty measure $f(\mathcal{A}) \ge 0$. -/
theorem entrywiseL1Unsharpness_nonneg [Fintype ι] [DecidableEq ι] (A : ι → (H →ₗ[ℂ] H)) :
    0 ≤ entrywiseL1Unsharpness A := by
  rw [entrywiseL1Unsharpness_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Quadratic-form identity Eq. (2):
$F_\rho(\mathcal{A}, \alpha) = \sum_{i,j} \alpha_i [F_\rho(\mathcal{A})]_{ij} \alpha_j$. -/
theorem uncertaintyFunc_eq_quadratic_form [Fintype ι] [DecidableEq ι] (ρ : H →ₗ[ℂ] H)
    (A : ι → (H →ₗ[ℂ] H)) (α : ι → ℝ) :
    uncertaintyFunc ρ A α = ∑ i, ∑ j, α i * uncertaintyMatrix ρ A i j * α j := by
  rw [uncertaintyFunc_def, noiseOp_def, mul_sub, map_sub, Complex.sub_re]
  have h1 : (LinearMap.trace ℂ H (ρ * outcomeSqOp A α)).re =
      ∑ i, ∑ j, α i * (if i = j then (LinearMap.trace ℂ H (ρ * A i)).re else 0) * α j := by
    rw [outcomeSqOp_def, Finset.mul_sum, map_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, mul_smul_comm, map_smul, smul_eq_mul, Complex.re_ofReal_mul]
      ring
    · intro j _ hji
      simp [hji.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have h2 : (LinearMap.trace ℂ H (ρ * (outcomeOp A α * outcomeOp A α))).re =
      ∑ i, ∑ j,
        α i * (LinearMap.trace ℂ H (ρ * ((2 : ℂ)⁻¹ • (A i * A j + A j * A i)))).re * α j := by
    let t : ι → ι → ℝ := fun i j ↦ (LinearMap.trace ℂ H (ρ * (A i * A j))).re
    have hlhs : (LinearMap.trace ℂ H (ρ * (outcomeOp A α * outcomeOp A α))).re =
        ∑ i, ∑ j, α i * t i j * α j := by
      rw [outcomeOp_def, Finset.sum_mul, Finset.mul_sum, map_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, map_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [t, smul_mul_assoc, mul_smul_comm, smul_smul, map_smul, smul_eq_mul,
        ← Complex.ofReal_mul, Complex.re_ofReal_mul]
      ring
    have hsymm : (∑ i, ∑ j, α i * t j i * α j) = ∑ i, ∑ j, α i * t i j * α j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hrhs :
        (∑ i, ∑ j,
          α i * (LinearMap.trace ℂ H (ρ * ((2 : ℂ)⁻¹ • (A i * A j + A j * A i)))).re * α j) =
          ∑ i, ∑ j, α i * ((t i j + t j i) / 2) * α j := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hterm :
          (LinearMap.trace ℂ H (ρ * ((2 : ℂ)⁻¹ • (A i * A j + A j * A i)))).re =
            (t i j + t j i) / 2 := by
        have htwo : (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) := by norm_num
        rw [mul_smul_comm, mul_add, map_smul, map_add, smul_eq_mul, htwo,
          Complex.re_ofReal_mul, Complex.add_re]
        dsimp only [t]
        ring
      rw [hterm]
    rw [hlhs, hrhs]
    have hsplit : (∑ i, ∑ j, α i * ((t i j + t j i) / 2) * α j) =
        ((∑ i, ∑ j, α i * t i j * α j) + (∑ i, ∑ j, α i * t j i * α j)) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsplit, hsymm]
    ring
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [uncertaintyMatrix_apply]
  ring

/-- Matrix dot-product form of Eq. (2):
$F_\rho(\mathcal{A}, \alpha) = \alpha \cdot (F_\rho(\mathcal{A}) \alpha)$. -/
theorem uncertaintyFunc_eq_dotProduct_mulVec [Fintype ι] [DecidableEq ι] (ρ : H →ₗ[ℂ] H)
    (A : ι → (H →ₗ[ℂ] H)) (α : ι → ℝ) :
    uncertaintyFunc ρ A α = dotProduct α (uncertaintyMatrix ρ A *ᵥ α) := by
  rw [uncertaintyFunc_eq_quadratic_form]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma isPositive_maximallyMixedState :
    (maximallyMixedState H).IsPositive := by
  rw [maximallyMixedState_def]
  have hnn : (0 : ℂ) ≤ (((Module.finrank ℂ H : ℝ)⁻¹ : ℝ) : ℂ) :=
    Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr (Nat.cast_nonneg _), rfl⟩
  simpa only [Complex.ofReal_inv, Complex.ofReal_natCast] using
    LinearMap.isPositive_one.smul_of_nonneg hnn

variable [FiniteDimensional ℂ H]

/-- Nonnegativity of the Liu–Luo uncertainty functional $F_\rho(\mathcal{A}, \alpha) \ge 0$ for
any positive operator $\rho$ and POVM $\mathcal{A}$ (Section 2.4). -/
theorem uncertaintyFunc_nonneg [Fintype ι] {ρ : H →ₗ[ℂ] H} (hρ : ρ.IsPositive)
    {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) (α : ι → ℝ) :
    0 ≤ uncertaintyFunc ρ A α := by
  rw [uncertaintyFunc_def]
  exact re_trace_mul_nonneg_of_isPositive hρ (noiseOp_isPositive hA α)

/-- Positive semidefiniteness of $F_\rho(\mathcal{A})$ for any positive operator $\rho$ and POVM
$\mathcal{A}$ (Section 2.4). -/
theorem uncertaintyMatrix_posSemidef [Fintype ι] [DecidableEq ι] {ρ : H →ₗ[ℂ] H}
    (hρ : ρ.IsPositive) {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    (uncertaintyMatrix ρ A).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (uncertaintyMatrix_isSymm ρ A)) fun α ↦ ?_
  rw [star_trivial, ← uncertaintyFunc_eq_dotProduct_mulVec]
  exact uncertaintyFunc_nonneg hρ hA α

/-- Positive semidefiniteness of the state-averaged uncertainty matrix $\mathcal{F}(\mathcal{A})$
for any POVM $\mathcal{A}$ (Section 2.4). -/
theorem avgUncertaintyMatrix_posSemidef [Fintype ι] [DecidableEq ι] {A : ι → (H →ₗ[ℂ] H)}
    (hA : IsOperatorPOVM A) : (avgUncertaintyMatrix A).PosSemidef := by
  rw [avgUncertaintyMatrix_def]
  exact uncertaintyMatrix_posSemidef isPositive_maximallyMixedState hA

/-- Trace-norm identity Eq. (18):
$\|F_\rho(\mathcal{A})\|_{\mathrm{tr}} = \mathcal{E}^L(\rho; \mathcal{A})$. -/
theorem traceNorm_uncertaintyMatrix_eq_ludersUnsharpnessState [Fintype ι] [DecidableEq ι]
    {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ) {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    (uncertaintyMatrix ρ A).traceNorm = ludersUnsharpnessState ρ A := by
  rw [(uncertaintyMatrix_posSemidef hρ.isPositive hA).traceNorm_eq_trace_real,
    trace_uncertaintyMatrix_eq_ludersUnsharpnessState hρ hA]

/-- Upper bound Eq. (17)–(19): for every density operator $\rho$ and POVM $\mathcal{A}$,
$\|F_\rho(\mathcal{A})\|_{\mathrm{tr}} \le \mathcal{E}^L(\mathcal{A})$. -/
theorem traceNorm_uncertaintyMatrix_le_ludersUnsharpness [Fintype ι] [DecidableEq ι]
    {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ) {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    (uncertaintyMatrix ρ A).traceNorm ≤ ludersUnsharpness A := by
  rw [traceNorm_uncertaintyMatrix_eq_ludersUnsharpnessState hρ hA,
    ludersUnsharpnessState_eq_re_trace hρ A, ludersUnsharpness_def]
  have hle := LinearMap.IsPositive.re_trace_mul_le_opNorm_mul_re_trace hρ.isPositive
    (eMatrix_le_one hA)
  simpa only [RCLike.re_to_complex, hρ.trace_eq_one, Complex.one_re, mul_one] using hle

/-- Attainment of the maximum Eq. (19): on a nontrivial Hilbert space $H$, there exists a density
operator $\rho$ achieving $\|F_\rho(\mathcal{A})\|_{\mathrm{tr}} = \mathcal{E}^L(\mathcal{A})$. -/
theorem exists_isDensityOperator_traceNorm_uncertaintyMatrix_eq [Nontrivial H] [Fintype ι]
    [DecidableEq ι] {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    ∃ ρ : H →ₗ[ℂ] H, IsDensityOperator ρ ∧
      (uncertaintyMatrix ρ A).traceNorm = ludersUnsharpness A := by
  obtain ⟨v, hv_norm, _, hv_op⟩ :=
    (eMatrix_isPositive hA).exists_unit_eigenvector_one_sub_opNorm (eMatrix_le_one hA)
  let ρ : H →ₗ[ℂ] H := (InnerProductSpace.rankOne ℂ v v : H →ₗ[ℂ] H)
  have hρ : IsDensityOperator ρ := isDensityOperator_rankOne hv_norm
  refine ⟨ρ, hρ, ?_⟩
  rw [traceNorm_uncertaintyMatrix_eq_ludersUnsharpnessState hρ hA, ludersUnsharpnessState_def,
    ludersRepeatProb_def, LinearMap.trace_mul_comm ℂ ρ (eMatrix A),
    trace_mul_rankOne_self (eMatrix A) v, ludersUnsharpness_def]
  simpa only [RCLike.re_to_complex] using hv_op.symm

/-- State-averaged trace-norm identity Eq. (20): on a nontrivial Hilbert space $H$,
$\mathcal{E}'^L(\mathcal{A}) = \|\mathcal{F}(\mathcal{A})\|_{\mathrm{tr}}$. -/
theorem ludersUnsharpnessAvg_eq_traceNorm_avgUncertaintyMatrix [Nontrivial H] [Fintype ι]
    [DecidableEq ι] {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    ludersUnsharpnessAvg A = (avgUncertaintyMatrix A).traceNorm := by
  rw [ludersUnsharpnessAvg_def, avgUncertaintyMatrix_def,
    traceNorm_uncertaintyMatrix_eq_ludersUnsharpnessState isDensityOperator_maximallyMixedState hA]

/-- For a sharp PVM $\mathcal{A}$, $F_\rho(\mathcal{A}) = 0$ for every operator $\rho$. -/
theorem uncertaintyMatrix_eq_zero_of_isSharpPOVM [Fintype ι] [DecidableEq ι] (ρ : H →ₗ[ℂ] H)
    {A : ι → (H →ₗ[ℂ] H)} (hA : IsSharpPOVM A) :
    uncertaintyMatrix ρ A = 0 := by
  ext i j
  rw [Matrix.zero_apply, uncertaintyMatrix_apply]
  rcases eq_or_ne i j with rfl | hij
  · have hhalf : (2 : ℂ)⁻¹ • (A i * A i + A i * A i) = A i := by
      ext x
      have hsq : A i (A i x) = A i x := LinearMap.congr_fun (hA.sq_eq_self i) x
      simp only [LinearMap.smul_apply, LinearMap.add_apply, mul_apply_eq_comp, hsq]
      rw [← two_smul ℂ (A i x), smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
    simp [hhalf]
  · simp [hij, hA.mul_eq_zero_of_ne hij, hA.mul_eq_zero_of_ne hij.symm]

private lemma isSharpPOVM_of_avgUncertaintyMatrix_diag_eq_zero [Nontrivial H] [Fintype ι]
    [DecidableEq ι] {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A)
    (hdiag : ∀ i : ι, avgUncertaintyMatrix A i i = 0) :
    IsSharpPOVM A := by
  refine ⟨hA, fun i ↦ ?_⟩
  have hii := hdiag i
  rw [avgUncertaintyMatrix_def, uncertaintyMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    at hii
  have hhalf : (2 : ℂ)⁻¹ • (A i * A i + A i * A i) = A i * A i := by
    ext x
    simp only [LinearMap.smul_apply, LinearMap.add_apply, mul_apply_eq_comp]
    rw [← two_smul ℂ (A i (A i x)), smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  rw [hhalf, sub_eq_zero, re_trace_maximallyMixedState_mul,
    re_trace_maximallyMixedState_mul] at hii
  have hd_ne : (Module.finrank ℂ H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hre : (LinearMap.trace ℂ H (A i)).re = (LinearMap.trace ℂ H (A i * A i)).re :=
    (div_left_inj₀ hd_ne).mp hii
  have him1 : (LinearMap.trace ℂ H (A i)).im = 0 := by
    have hpos := im_trace_mul_eq_zero_of_isPositive LinearMap.isPositive_one (hA.isPositive i)
    simpa only [one_mul] using hpos
  have him2 : (LinearMap.trace ℂ H (A i * A i)).im = 0 :=
    im_trace_mul_eq_zero_of_isPositive (hA.isPositive i) (hA.isPositive i)
  have htr : LinearMap.trace ℂ H (A i * A i) = LinearMap.trace ℂ H (A i) :=
    Complex.ext hre.symm (him2.trans him1.symm)
  exact ((hA.isPositive i).sq_eq_self_iff_trace_eq (hA.le_one i)).mpr htr

/-- On a nontrivial Hilbert space $H$, the state-averaged uncertainty matrix
$\mathcal{F}(\mathcal{A})$ vanishes if and only if $\mathcal{A}$ is a sharp PVM. -/
theorem avgUncertaintyMatrix_eq_zero_iff_isSharpPOVM [Nontrivial H] [Fintype ι] [DecidableEq ι]
    {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    avgUncertaintyMatrix A = 0 ↔ IsSharpPOVM A := by
  refine ⟨fun hzero ↦ isSharpPOVM_of_avgUncertaintyMatrix_diag_eq_zero hA fun i ↦ by
      rw [hzero]; rfl,
    fun hsharp ↦ ?_⟩
  rw [avgUncertaintyMatrix_def]
  exact uncertaintyMatrix_eq_zero_of_isSharpPOVM _ hsharp

/-- On a nontrivial Hilbert space $H$, $F_\rho(\mathcal{A}, \alpha) = 0$ for all density
operators $\rho$ and all $\alpha : \iota \to \mathbb{R}$ if and only if $\mathcal{A}$ is a sharp
PVM (Section 2.4). -/
theorem uncertaintyFunc_eq_zero_forall_iff_isSharpPOVM [Nontrivial H] [Fintype ι]
    {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    (∀ ρ : H →ₗ[ℂ] H, IsDensityOperator ρ → ∀ α : ι → ℝ, uncertaintyFunc ρ A α = 0) ↔
      IsSharpPOVM A := by
  classical
  refine ⟨fun h ↦ isSharpPOVM_of_avgUncertaintyMatrix_diag_eq_zero hA fun i ↦ ?_,
    fun hsharp ρ _ α ↦ ?_⟩
  · let e : ι → ℝ := fun m ↦ if m = i then 1 else 0
    have he := h (maximallyMixedState H) isDensityOperator_maximallyMixedState e
    rw [uncertaintyFunc_eq_quadratic_form, ← avgUncertaintyMatrix_def] at he
    have hdiag : (∑ p, ∑ q, e p * avgUncertaintyMatrix A p q * e q) =
        avgUncertaintyMatrix A i i := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i]
        · simp [e]
        · intro q _ hqi
          simp [e, hqi]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      · intro p _ hpi
        simp [e, hpi]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    exact hdiag ▸ he
  · rw [uncertaintyFunc_eq_dotProduct_mulVec, uncertaintyMatrix_eq_zero_of_isSharpPOVM ρ hsharp,
      Matrix.zero_mulVec, dotProduct_zero]

/-- Faithfulness of $f(\mathcal{A})$ (Section 2.4, Eq. (4)): on a nontrivial Hilbert space $H$,
$f(\mathcal{A}) = 0$ if and only if $\mathcal{A}$ is a sharp PVM. -/
theorem entrywiseL1Unsharpness_eq_zero_iff_isSharpPOVM [Nontrivial H] [Fintype ι] [DecidableEq ι]
    {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    entrywiseL1Unsharpness A = 0 ↔ IsSharpPOVM A := by
  rw [entrywiseL1Unsharpness_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _)]
  have hall : (∀ i ∈ (Finset.univ : Finset ι), ∑ j, |avgUncertaintyMatrix A i j| = 0) ↔
      avgUncertaintyMatrix A = 0 := by
    refine ⟨fun h ↦ ?_, fun h i _ ↦ by simp [h]⟩
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ abs_nonneg _)).mp
      (h i (Finset.mem_univ i)) j (Finset.mem_univ j)
    exact abs_eq_zero.mp hi
  rw [hall, avgUncertaintyMatrix_eq_zero_iff_isSharpPOVM hA]

/-- Nonnegativity of $F_\rho(\mathcal{A}, \alpha)$ for any density operator $\rho$ and POVM
$\mathcal{A}$. -/
theorem uncertaintyFunc_nonneg_of_isDensityOperator [Fintype ι] {ρ : H →ₗ[ℂ] H}
    (hρ : IsDensityOperator ρ) {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) (α : ι → ℝ) :
    0 ≤ uncertaintyFunc ρ A α :=
  uncertaintyFunc_nonneg hρ.isPositive hA α

/-- On a nontrivial Hilbert space $H$, $F_\rho(\mathcal{A}) = 0$ for all density operators $\rho$
if and only if $\mathcal{A}$ is a sharp PVM. -/
theorem uncertaintyMatrix_eq_zero_forall_iff_isSharpPOVM [Nontrivial H] [Fintype ι] [DecidableEq ι]
    {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    (∀ ρ : H →ₗ[ℂ] H, IsDensityOperator ρ → uncertaintyMatrix ρ A = 0) ↔ IsSharpPOVM A :=
  ⟨fun h ↦ (avgUncertaintyMatrix_eq_zero_iff_isSharpPOVM hA).mp
      (by rw [avgUncertaintyMatrix_def]; exact h _ isDensityOperator_maximallyMixedState),
    fun hsharp ρ _ ↦ uncertaintyMatrix_eq_zero_of_isSharpPOVM ρ hsharp⟩

end LiuLuoUncertainty

section QubitTomography

/-- The $+1$ eigenstate $|+,z\rangle = |0\rangle$ of Pauli-$Z$ in $\mathbb{C}^2$. -/
noncomputable def ketZPlus : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

/-- Definitional expansion of `ketZPlus`. -/
lemma ketZPlus_def : ketZPlus = WithLp.toLp 2 ![1, 0] := by rfl

/-- Zeroth coordinate of `ketZPlus`. -/
@[simp] lemma ketZPlus_ofLp_zero : ketZPlus.ofLp 0 = 1 := by rfl

/-- First coordinate of `ketZPlus`. -/
@[simp] lemma ketZPlus_ofLp_one : ketZPlus.ofLp 1 = 0 := by rfl

/-- The $-1$ eigenstate $|-,z\rangle = |1\rangle$ of Pauli-$Z$ in $\mathbb{C}^2$. -/
noncomputable def ketZMinus : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![0, 1]

/-- Definitional expansion of `ketZMinus`. -/
lemma ketZMinus_def : ketZMinus = WithLp.toLp 2 ![0, 1] := by rfl

/-- Zeroth coordinate of `ketZMinus`. -/
@[simp] lemma ketZMinus_ofLp_zero : ketZMinus.ofLp 0 = 0 := by rfl

/-- First coordinate of `ketZMinus`. -/
@[simp] lemma ketZMinus_ofLp_one : ketZMinus.ofLp 1 = 1 := by rfl

/-- The $+1$ eigenstate $|+,x\rangle = \frac{1}{\sqrt{2}}(|0\rangle + |1\rangle)$ of Pauli-$X$. -/
noncomputable def ketXPlus : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ)]

/-- Definitional expansion of `ketXPlus`. -/
lemma ketXPlus_def :
    ketXPlus = WithLp.toLp 2 ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ)] := by
  rfl

/-- Zeroth coordinate of `ketXPlus`. -/
@[simp] lemma ketXPlus_ofLp_zero : ketXPlus.ofLp 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by rfl

/-- First coordinate of `ketXPlus`. -/
@[simp] lemma ketXPlus_ofLp_one : ketXPlus.ofLp 1 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by rfl

/-- The $-1$ eigenstate $|-,x\rangle = \frac{1}{\sqrt{2}}(|0\rangle - |1\rangle)$ of Pauli-$X$. -/
noncomputable def ketXMinus : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![((1 / Real.sqrt 2 : ℝ) : ℂ), -((1 / Real.sqrt 2 : ℝ) : ℂ)]

/-- Definitional expansion of `ketXMinus`. -/
lemma ketXMinus_def :
    ketXMinus = WithLp.toLp 2 ![((1 / Real.sqrt 2 : ℝ) : ℂ), -((1 / Real.sqrt 2 : ℝ) : ℂ)] := by
  rfl

/-- Zeroth coordinate of `ketXMinus`. -/
@[simp] lemma ketXMinus_ofLp_zero : ketXMinus.ofLp 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by rfl

/-- First coordinate of `ketXMinus`. -/
@[simp] lemma ketXMinus_ofLp_one : ketXMinus.ofLp 1 = -((1 / Real.sqrt 2 : ℝ) : ℂ) := by rfl

/-- The $+1$ eigenstate $|+,y\rangle = \frac{1}{\sqrt{2}}(|0\rangle + i|1\rangle)$ of Pauli-$Y$. -/
noncomputable def ketYPlus : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I]

/-- Definitional expansion of `ketYPlus`. -/
lemma ketYPlus_def :
    ketYPlus =
      WithLp.toLp 2 ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I] := by
  rfl

/-- Zeroth coordinate of `ketYPlus`. -/
@[simp] lemma ketYPlus_ofLp_zero : ketYPlus.ofLp 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by rfl

/-- First coordinate of `ketYPlus`. -/
@[simp]
lemma ketYPlus_ofLp_one : ketYPlus.ofLp 1 = ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I := by rfl

/-- The $-1$ eigenstate $|-,y\rangle = \frac{1}{\sqrt{2}}(|0\rangle - i|1\rangle)$ of Pauli-$Y$. -/
noncomputable def ketYMinus : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![((1 / Real.sqrt 2 : ℝ) : ℂ), -(((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I)]

/-- Definitional expansion of `ketYMinus`. -/
lemma ketYMinus_def :
    ketYMinus =
      WithLp.toLp 2 ![((1 / Real.sqrt 2 : ℝ) : ℂ), -(((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I)] := by
  rfl

/-- Zeroth coordinate of `ketYMinus`. -/
@[simp] lemma ketYMinus_ofLp_zero : ketYMinus.ofLp 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by rfl

/-- First coordinate of `ketYMinus`. -/
@[simp]
lemma ketYMinus_ofLp_one : ketYMinus.ofLp 1 = -(((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) := by
  rfl

private lemma inv_sqrt_two_sq : (1 / Real.sqrt 2 : ℝ) ^ 2 = (1 / 2 : ℝ) := by
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]

/-- Unit norm $\| |+,z\rangle \| = 1$. -/
theorem norm_ketZPlus : ‖ketZPlus‖ = 1 := by
  have hsq : ‖ketZPlus‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
  nlinarith [norm_nonneg ketZPlus]

/-- Unit norm $\| |-,z\rangle \| = 1$. -/
theorem norm_ketZMinus : ‖ketZMinus‖ = 1 := by
  have hsq : ‖ketZMinus‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
  nlinarith [norm_nonneg ketZMinus]

/-- Unit norm $\| |+,x\rangle \| = 1$. -/
theorem norm_ketXPlus : ‖ketXPlus‖ = 1 := by
  have hsq : ‖ketXPlus‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [ketXPlus_ofLp_zero, ketXPlus_ofLp_one, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, inv_sqrt_two_sq]; norm_num
  nlinarith [norm_nonneg ketXPlus]

/-- Unit norm $\| |-,x\rangle \| = 1$. -/
theorem norm_ketXMinus : ‖ketXMinus‖ = 1 := by
  have hsq : ‖ketXMinus‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [ketXMinus_ofLp_zero, ketXMinus_ofLp_one, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, inv_sqrt_two_sq]; norm_num
  nlinarith [norm_nonneg ketXMinus]

/-- Unit norm $\| |+,y\rangle \| = 1$. -/
theorem norm_ketYPlus : ‖ketYPlus‖ = 1 := by
  have hsq : ‖ketYPlus‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [ketYPlus_ofLp_zero, ketYPlus_ofLp_one, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_sqrt_two_sq]; norm_num
  nlinarith [norm_nonneg ketYPlus]

/-- Unit norm $\| |-,y\rangle \| = 1$. -/
theorem norm_ketYMinus : ‖ketYMinus‖ = 1 := by
  have hsq : ‖ketYMinus‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [ketYMinus_ofLp_zero, ketYMinus_ofLp_one, norm_neg, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_sqrt_two_sq]; norm_num
  nlinarith [norm_nonneg ketYMinus]

/-- $|+,z\rangle\langle+,z|$ is a density operator. -/
theorem isDensityOperator_rankOne_ketZPlus :
    IsDensityOperator (InnerProductSpace.rankOne ℂ ketZPlus ketZPlus :
      EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  isDensityOperator_rankOne norm_ketZPlus

/-- $|-,z\rangle\langle-,z|$ is a density operator. -/
theorem isDensityOperator_rankOne_ketZMinus :
    IsDensityOperator (InnerProductSpace.rankOne ℂ ketZMinus ketZMinus :
      EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  isDensityOperator_rankOne norm_ketZMinus

/-- $|+,x\rangle\langle+,x|$ is a density operator. -/
theorem isDensityOperator_rankOne_ketXPlus :
    IsDensityOperator (InnerProductSpace.rankOne ℂ ketXPlus ketXPlus :
      EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  isDensityOperator_rankOne norm_ketXPlus

/-- $|-,x\rangle\langle-,x|$ is a density operator. -/
theorem isDensityOperator_rankOne_ketXMinus :
    IsDensityOperator (InnerProductSpace.rankOne ℂ ketXMinus ketXMinus :
      EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  isDensityOperator_rankOne norm_ketXMinus

/-- $|+,y\rangle\langle+,y|$ is a density operator. -/
theorem isDensityOperator_rankOne_ketYPlus :
    IsDensityOperator (InnerProductSpace.rankOne ℂ ketYPlus ketYPlus :
      EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  isDensityOperator_rankOne norm_ketYPlus

/-- $|-,y\rangle\langle-,y|$ is a density operator. -/
theorem isDensityOperator_rankOne_ketYMinus :
    IsDensityOperator (InnerProductSpace.rankOne ℂ ketYMinus ketYMinus :
      EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  isDensityOperator_rankOne norm_ketYMinus

private lemma toEuclideanLin_fin_two_ofLp (M : Matrix (Fin 2) (Fin 2) ℂ)
    (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    (Matrix.toEuclideanLin M v).ofLp i = M i 0 * v.ofLp 0 + M i 1 * v.ofLp 1 := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `ketZPlus` is a $+1$ eigenvector of Pauli-$Z$. -/
theorem pauliZMat_toEuclideanLin_ketZPlus :
    Matrix.toEuclideanLin (pauliZMat.map Complex.ofReal) ketZPlus = ketZPlus := by
  ext i
  fin_cases i <;> simp [toEuclideanLin_fin_two_ofLp]

/-- `ketZMinus` is a $-1$ eigenvector of Pauli-$Z$. -/
theorem pauliZMat_toEuclideanLin_ketZMinus :
    Matrix.toEuclideanLin (pauliZMat.map Complex.ofReal) ketZMinus = -ketZMinus := by
  ext i
  fin_cases i <;> simp [toEuclideanLin_fin_two_ofLp]

/-- `ketXPlus` is a $+1$ eigenvector of Pauli-$X$. -/
theorem pauliXMat_toEuclideanLin_ketXPlus :
    Matrix.toEuclideanLin (pauliXMat.map Complex.ofReal) ketXPlus = ketXPlus := by
  ext i
  fin_cases i <;> simp [toEuclideanLin_fin_two_ofLp]

/-- `ketXMinus` is a $-1$ eigenvector of Pauli-$X$. -/
theorem pauliXMat_toEuclideanLin_ketXMinus :
    Matrix.toEuclideanLin (pauliXMat.map Complex.ofReal) ketXMinus = -ketXMinus := by
  ext i
  fin_cases i <;> simp [toEuclideanLin_fin_two_ofLp]

/-- `ketYPlus` is a $+1$ eigenvector of Pauli-$Y$. -/
theorem pauliYMat_toEuclideanLin_ketYPlus :
    Matrix.toEuclideanLin pauliYMat ketYPlus = ketYPlus := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, toEuclideanLin_fin_two_ofLp, pauliYMat_apply_zero_zero,
      zero_mul, pauliYMat_apply_zero_one, ketYPlus_ofLp_zero, ketYPlus_ofLp_one, zero_add]
    calc
      -Complex.I * (((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I)
          = ((1 / Real.sqrt 2 : ℝ) : ℂ) * (-(Complex.I * Complex.I)) := by ring
      _ = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by rw [Complex.I_mul_I, neg_neg, mul_one]
  · simp only [Fin.mk_one, Fin.isValue, toEuclideanLin_fin_two_ofLp, pauliYMat_apply_one_zero,
      pauliYMat_apply_one_one, zero_mul, add_zero, ketYPlus_ofLp_zero, ketYPlus_ofLp_one]
    ring

/-- `ketYMinus` is a $-1$ eigenvector of Pauli-$Y$. -/
theorem pauliYMat_toEuclideanLin_ketYMinus :
    Matrix.toEuclideanLin pauliYMat ketYMinus = -ketYMinus := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, toEuclideanLin_fin_two_ofLp, pauliYMat_apply_zero_zero,
      zero_mul, pauliYMat_apply_zero_one, ketYMinus_ofLp_zero, ketYMinus_ofLp_one, zero_add,
      WithLp.ofLp_neg, Pi.neg_apply]
    calc
      -Complex.I * -(((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I)
          = ((1 / Real.sqrt 2 : ℝ) : ℂ) * (Complex.I * Complex.I) := by ring
      _ = -((1 / Real.sqrt 2 : ℝ) : ℂ) := by rw [Complex.I_mul_I]; ring
  · simp only [Fin.mk_one, Fin.isValue, toEuclideanLin_fin_two_ofLp, pauliYMat_apply_one_zero,
      pauliYMat_apply_one_one, zero_mul, add_zero, ketYMinus_ofLp_zero, ketYMinus_ofLp_one,
      WithLp.ofLp_neg, Pi.neg_apply]
    ring

private lemma inner_self_eq_ofReal_re_of_isSymmetric
    {T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)} (hT : T.IsSymmetric)
    (u : EuclideanSpace ℂ (Fin 2)) :
    ⟪u, T u⟫_ℂ = ((⟪u, T u⟫_ℂ).re : ℂ) := by
  have hconj : starRingEnd ℂ ⟪u, T u⟫_ℂ = ⟪u, T u⟫_ℂ := by
    rw [inner_conj_symm, hT u u]
  have him : (⟪u, T u⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.mp hconj
  exact Complex.ext rfl him

private lemma inner_ketZPlus_left (w : EuclideanSpace ℂ (Fin 2)) :
    ⟪ketZPlus, w⟫_ℂ = w.ofLp 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]

private lemma inner_ketZMinus_left (w : EuclideanSpace ℂ (Fin 2)) :
    ⟪ketZMinus, w⟫_ℂ = w.ofLp 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]

private lemma isSymmetric_apply_ofLp_zero
    {T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)} (hT : T.IsSymmetric)
    (x : EuclideanSpace ℂ (Fin 2)) :
    (T x).ofLp 0 =
      ((⟪ketZPlus, T ketZPlus⟫_ℂ).re : ℂ) * x.ofLp 0 +
        starRingEnd ℂ ⟪ketZMinus, T ketZPlus⟫_ℂ * x.ofLp 1 := by
  have hx : x = x.ofLp 0 • ketZPlus + x.ofLp 1 • ketZMinus := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hx, map_add, map_smul, map_smul]
  rw [← inner_ketZPlus_left, inner_add_right, inner_smul_right, inner_smul_right,
    inner_self_eq_ofReal_re_of_isSymmetric hT ketZPlus, ← hT ketZPlus ketZMinus,
    ← inner_conj_symm ketZMinus (T ketZPlus)]
  simp only [Complex.ofReal_re, starRingEnd_self_apply]
  ring

private lemma isSymmetric_apply_ofLp_one
    {T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)} (hT : T.IsSymmetric)
    (x : EuclideanSpace ℂ (Fin 2)) :
    (T x).ofLp 1 =
      ⟪ketZMinus, T ketZPlus⟫_ℂ * x.ofLp 0 +
        ((⟪ketZMinus, T ketZMinus⟫_ℂ).re : ℂ) * x.ofLp 1 := by
  have hx : x = x.ofLp 0 • ketZPlus + x.ofLp 1 • ketZMinus := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hx, map_add, map_smul, map_smul]
  rw [← inner_ketZMinus_left, inner_add_right, inner_smul_right, inner_smul_right,
    inner_self_eq_ofReal_re_of_isSymmetric hT ketZMinus]
  simp only [Complex.ofReal_re]
  ring

private lemma re_inner_rankOne_eq_re_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (ψ : H) (T : H →ₗ[ℂ] H) :
    (LinearMap.trace ℂ H ((InnerProductSpace.rankOne ℂ ψ ψ : H →ₗ[ℂ] H) * T)).re =
      (⟪ψ, T ψ⟫_ℂ).re := by
  rw [LinearMap.trace_mul_comm ℂ _ T, trace_mul_rankOne_self T ψ]

/-- Tomographic repeatability probability on $|+,z\rangle$ (Section 5, Eq. (34)). -/
theorem ludersRepeatProb_ketZPlus {ι : Type*} [Fintype ι]
    (A : ι → (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))) :
    ludersRepeatProb (InnerProductSpace.rankOne ℂ ketZPlus ketZPlus :
      EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) A =
      (⟪ketZPlus, eMatrix A ketZPlus⟫_ℂ).re := by
  rw [ludersRepeatProb_def, re_inner_rankOne_eq_re_inner]

/-- Tomographic repeatability probability on $|-,z\rangle$ (Section 5, Eq. (34)). -/
theorem ludersRepeatProb_ketZMinus {ι : Type*} [Fintype ι]
    (A : ι → (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))) :
    ludersRepeatProb (InnerProductSpace.rankOne ℂ ketZMinus ketZMinus :
      EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) A =
      (⟪ketZMinus, eMatrix A ketZMinus⟫_ℂ).re := by
  rw [ludersRepeatProb_def, re_inner_rankOne_eq_re_inner]

private lemma ketXPlus_eq_smul :
    ketXPlus = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (ketZPlus + ketZMinus) := by
  ext i; fin_cases i <;> simp

private lemma ketXMinus_eq_smul :
    ketXMinus = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (ketZPlus - ketZMinus) := by
  ext i; fin_cases i <;> simp

private lemma ketYPlus_eq_smul :
    ketYPlus = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (ketZPlus + Complex.I • ketZMinus) := by
  ext i; fin_cases i <;> simp

private lemma ketYMinus_eq_smul :
    ketYMinus = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (ketZPlus - Complex.I • ketZMinus) := by
  ext i; fin_cases i <;> simp

private lemma inner_ketZPlus_ketZMinus_of_isSymmetric
    {T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)} (hT : T.IsSymmetric) :
    ⟪ketZPlus, T ketZMinus⟫_ℂ = starRingEnd ℂ ⟪ketZMinus, T ketZPlus⟫_ℂ := by
  rw [← hT ketZPlus ketZMinus, inner_conj_symm]

private lemma re_inner_ketXPlus_of_isSymmetric
    {T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)} (hT : T.IsSymmetric) :
    (⟪ketXPlus, T ketXPlus⟫_ℂ).re =
      ((⟪ketZPlus, T ketZPlus⟫_ℂ).re + (⟪ketZMinus, T ketZMinus⟫_ℂ).re +
        2 * (⟪ketZMinus, T ketZPlus⟫_ℂ).re) / 2 := by
  rw [ketXPlus_eq_smul, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    ← mul_assoc, ← Complex.ofReal_mul, ← sq, inv_sqrt_two_sq, map_add, inner_add_left,
    inner_add_right, inner_add_right, inner_ketZPlus_ketZMinus_of_isSymmetric hT,
    Complex.re_ofReal_mul]
  simp only [Complex.add_re, Complex.conj_re]
  ring

private lemma re_inner_ketXMinus_of_isSymmetric
    {T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)} (hT : T.IsSymmetric) :
    (⟪ketXMinus, T ketXMinus⟫_ℂ).re =
      ((⟪ketZPlus, T ketZPlus⟫_ℂ).re + (⟪ketZMinus, T ketZMinus⟫_ℂ).re -
        2 * (⟪ketZMinus, T ketZPlus⟫_ℂ).re) / 2 := by
  rw [ketXMinus_eq_smul, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    ← mul_assoc, ← Complex.ofReal_mul, ← sq, inv_sqrt_two_sq, map_sub, inner_sub_left,
    inner_sub_right, inner_sub_right, inner_ketZPlus_ketZMinus_of_isSymmetric hT,
    Complex.re_ofReal_mul]
  simp only [Complex.sub_re, Complex.conj_re]
  ring

private lemma re_inner_ketYPlus_of_isSymmetric
    {T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)} (hT : T.IsSymmetric) :
    (⟪ketYPlus, T ketYPlus⟫_ℂ).re =
      ((⟪ketZPlus, T ketZPlus⟫_ℂ).re + (⟪ketZMinus, T ketZMinus⟫_ℂ).re +
        2 * (⟪ketZMinus, T ketZPlus⟫_ℂ).im) / 2 := by
  rw [ketYPlus_eq_smul, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    ← mul_assoc, ← Complex.ofReal_mul, ← sq, inv_sqrt_two_sq, map_add, map_smul,
    inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, Complex.conj_I,
    inner_ketZPlus_ketZMinus_of_isSymmetric hT, Complex.re_ofReal_mul]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma re_inner_ketYMinus_of_isSymmetric
    {T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)} (hT : T.IsSymmetric) :
    (⟪ketYMinus, T ketYMinus⟫_ℂ).re =
      ((⟪ketZPlus, T ketZPlus⟫_ℂ).re + (⟪ketZMinus, T ketZMinus⟫_ℂ).re -
        2 * (⟪ketZMinus, T ketZPlus⟫_ℂ).im) / 2 := by
  rw [ketYMinus_eq_smul, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    ← mul_assoc, ← Complex.ofReal_mul, ← sq, inv_sqrt_two_sq, map_sub, map_smul,
    inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, Complex.conj_I,
    inner_ketZPlus_ketZMinus_of_isSymmetric hT, Complex.re_ofReal_mul]
  simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Tomographic repeatability probability on $|+,x\rangle$ (Section 5, Eq. (34)). -/
theorem ludersRepeatProb_ketXPlus {ι : Type*} [Fintype ι]
    {A : ι → (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))} (hA : IsOperatorPOVM A) :
    ludersRepeatProb (InnerProductSpace.rankOne ℂ ketXPlus ketXPlus :
      EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) A =
      ((⟪ketZPlus, eMatrix A ketZPlus⟫_ℂ).re + (⟪ketZMinus, eMatrix A ketZMinus⟫_ℂ).re +
        2 * (⟪ketZMinus, eMatrix A ketZPlus⟫_ℂ).re) / 2 := by
  rw [ludersRepeatProb_def, re_inner_rankOne_eq_re_inner]
  exact re_inner_ketXPlus_of_isSymmetric (eMatrix_isPositive hA).isSymmetric

/-- Tomographic repeatability probability on $|-,x\rangle$ (Section 5, Eq. (34)). -/
theorem ludersRepeatProb_ketXMinus {ι : Type*} [Fintype ι]
    {A : ι → (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))} (hA : IsOperatorPOVM A) :
    ludersRepeatProb (InnerProductSpace.rankOne ℂ ketXMinus ketXMinus :
      EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) A =
      ((⟪ketZPlus, eMatrix A ketZPlus⟫_ℂ).re + (⟪ketZMinus, eMatrix A ketZMinus⟫_ℂ).re -
        2 * (⟪ketZMinus, eMatrix A ketZPlus⟫_ℂ).re) / 2 := by
  rw [ludersRepeatProb_def, re_inner_rankOne_eq_re_inner]
  exact re_inner_ketXMinus_of_isSymmetric (eMatrix_isPositive hA).isSymmetric

/-- Tomographic repeatability probability on $|+,y\rangle$ (Section 5, Eq. (34)). -/
theorem ludersRepeatProb_ketYPlus {ι : Type*} [Fintype ι]
    {A : ι → (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))} (hA : IsOperatorPOVM A) :
    ludersRepeatProb (InnerProductSpace.rankOne ℂ ketYPlus ketYPlus :
      EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) A =
      ((⟪ketZPlus, eMatrix A ketZPlus⟫_ℂ).re + (⟪ketZMinus, eMatrix A ketZMinus⟫_ℂ).re +
        2 * (⟪ketZMinus, eMatrix A ketZPlus⟫_ℂ).im) / 2 := by
  rw [ludersRepeatProb_def, re_inner_rankOne_eq_re_inner]
  exact re_inner_ketYPlus_of_isSymmetric (eMatrix_isPositive hA).isSymmetric

/-- Tomographic repeatability probability on $|-,y\rangle$ (Section 5, Eq. (34)). -/
theorem ludersRepeatProb_ketYMinus {ι : Type*} [Fintype ι]
    {A : ι → (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))} (hA : IsOperatorPOVM A) :
    ludersRepeatProb (InnerProductSpace.rankOne ℂ ketYMinus ketYMinus :
      EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) A =
      ((⟪ketZPlus, eMatrix A ketZPlus⟫_ℂ).re + (⟪ketZMinus, eMatrix A ketZMinus⟫_ℂ).re -
        2 * (⟪ketZMinus, eMatrix A ketZPlus⟫_ℂ).im) / 2 := by
  rw [ludersRepeatProb_def, re_inner_rankOne_eq_re_inner]
  exact re_inner_ketYMinus_of_isSymmetric (eMatrix_isPositive hA).isSymmetric

/-- Exact complex reconstruction of the off-diagonal entry $c = \langle -,z | E^{\mathcal{A}} |
+,z\rangle$ from the repeatability probabilities in the Pauli-$X$, Pauli-$Y$, and Pauli-$Z$
eigenstates (corrected version of Section 5, Eqs. (35)–(36)). -/
theorem eMatrix_offDiag_eq_reconstruct {ι : Type*} [Fintype ι]
    {A : ι → (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))} (hA : IsOperatorPOVM A) :
    ⟪ketZMinus, eMatrix A ketZPlus⟫_ℂ =
      ((ludersRepeatProb (InnerProductSpace.rankOne ℂ ketXPlus ketXPlus :
          EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) A -
        ludersRepeatProb (InnerProductSpace.rankOne ℂ ketZPlus ketZPlus :
          EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) A / 2 -
        ludersRepeatProb (InnerProductSpace.rankOne ℂ ketZMinus ketZMinus :
          EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) A / 2 : ℝ) : ℂ) +
      ((ludersRepeatProb (InnerProductSpace.rankOne ℂ ketYPlus ketYPlus :
          EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) A -
        ludersRepeatProb (InnerProductSpace.rankOne ℂ ketZPlus ketZPlus :
          EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) A / 2 -
        ludersRepeatProb (InnerProductSpace.rankOne ℂ ketZMinus ketZMinus :
          EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) A / 2 : ℝ) : ℂ) *
        Complex.I := by
  rw [ludersRepeatProb_ketXPlus hA, ludersRepeatProb_ketYPlus hA,
    ludersRepeatProb_ketZPlus, ludersRepeatProb_ketZMinus]
  apply Complex.ext
  · simp; ring
  · simp; ring

/-- The displayed expression in Eq. (36) of Section 5 equals $\frac{1}{2} c$ rather than $c$
(missing a factor of $2$ in front of each term). -/
theorem eMatrix_offDiag_half_eq_paper_eq36 {ι : Type*} [Fintype ι]
    {A : ι → (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))} (hA : IsOperatorPOVM A) :
    ((ludersRepeatProb (InnerProductSpace.rankOne ℂ ketXPlus ketXPlus :
          EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) A / 2 -
        ludersRepeatProb (InnerProductSpace.rankOne ℂ ketZPlus ketZPlus :
          EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) A / 4 -
        ludersRepeatProb (InnerProductSpace.rankOne ℂ ketZMinus ketZMinus :
          EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) A / 4 : ℝ) : ℂ) +
      ((ludersRepeatProb (InnerProductSpace.rankOne ℂ ketYPlus ketYPlus :
          EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) A / 2 -
        ludersRepeatProb (InnerProductSpace.rankOne ℂ ketZPlus ketZPlus :
          EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) A / 4 -
        ludersRepeatProb (InnerProductSpace.rankOne ℂ ketZMinus ketZMinus :
          EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) A / 4 : ℝ) : ℂ) *
        Complex.I =
      (2 : ℂ)⁻¹ * ⟪ketZMinus, eMatrix A ketZPlus⟫_ℂ := by
  rw [ludersRepeatProb_ketXPlus hA, ludersRepeatProb_ketYPlus hA,
    ludersRepeatProb_ketZPlus, ludersRepeatProb_ketZMinus]
  apply Complex.ext
  · simp; ring
  · simp; ring

/-- Nonnegativity of the characteristic discriminant $(a + b)^2 - 4(ab - |c|^2) \ge 0$ for any
qubit operator. -/
theorem discriminant_fin_two_nonneg
    (T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) :
    0 ≤ ((⟪ketZPlus, T ketZPlus⟫_ℂ).re + (⟪ketZMinus, T ketZMinus⟫_ℂ).re) ^ 2 -
      4 * ((⟪ketZPlus, T ketZPlus⟫_ℂ).re * (⟪ketZMinus, T ketZMinus⟫_ℂ).re -
        ‖⟪ketZMinus, T ketZPlus⟫_ℂ‖ ^ 2) := by
  nlinarith [sq_nonneg ((⟪ketZPlus, T ketZPlus⟫_ℂ).re - (⟪ketZMinus, T ketZMinus⟫_ℂ).re),
    sq_nonneg ‖⟪ketZMinus, T ketZPlus⟫_ℂ‖]

private lemma isSymmetric_minEigenvalue_fin_two
    {T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)} (hT : T.IsSymmetric) :
    hT.minEigenvalue =
      ((⟪ketZPlus, T ketZPlus⟫_ℂ).re + (⟪ketZMinus, T ketZMinus⟫_ℂ).re -
        Real.sqrt (((⟪ketZPlus, T ketZPlus⟫_ℂ).re + (⟪ketZMinus, T ketZMinus⟫_ℂ).re) ^ 2 -
          4 * ((⟪ketZPlus, T ketZPlus⟫_ℂ).re * (⟪ketZMinus, T ketZMinus⟫_ℂ).re -
            ‖⟪ketZMinus, T ketZPlus⟫_ℂ‖ ^ 2))) / 2 := by
  set a : ℝ := (⟪ketZPlus, T ketZPlus⟫_ℂ).re
  set b : ℝ := (⟪ketZMinus, T ketZMinus⟫_ℂ).re
  set c : ℂ := ⟪ketZMinus, T ketZPlus⟫_ℂ
  set disc : ℝ := (a + b) ^ 2 - 4 * (a * b - ‖c‖ ^ 2)
  set lam : ℝ := (a + b - Real.sqrt disc) / 2
  have hdisc_nonneg : 0 ≤ disc := discriminant_fin_two_nonneg T
  have hsqrt_sq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt hdisc_nonneg
  have hlam_eq : (lam - a) * (lam - b) = ‖c‖ ^ 2 := by
    dsimp only [lam, disc] at hsqrt_sq ⊢
    nlinarith
  have hstar_mul : starRingEnd ℂ c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hle : lam ≤ hT.minEigenvalue := by
    obtain ⟨v, hv_norm, hv_eig, _⟩ := hT.exists_unit_eigenvector_minEigenvalue
    set μ : ℝ := hT.minEigenvalue
    have hv0 := congr_arg (fun y : EuclideanSpace ℂ (Fin 2) ↦ y.ofLp 0) hv_eig
    have hv1 := congr_arg (fun y : EuclideanSpace ℂ (Fin 2) ↦ y.ofLp 1) hv_eig
    rw [isSymmetric_apply_ofLp_zero hT] at hv0
    rw [isSymmetric_apply_ofLp_one hT] at hv1
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hv0 hv1
    have hrel0 : ((μ - a : ℝ) : ℂ) * v.ofLp 0 = starRingEnd ℂ c * v.ofLp 1 := by
      push_cast; linear_combination -hv0
    have hrel1 : ((μ - b : ℝ) : ℂ) * v.ofLp 1 = c * v.ofLp 0 := by
      push_cast; linear_combination -hv1
    have hne : v.ofLp 0 ≠ 0 ∨ v.ofLp 1 ≠ 0 := by
      by_contra h0
      push Not at h0
      have hv_zero : v = 0 := by
        ext i; fin_cases i <;> simp [h0.1, h0.2]
      rw [hv_zero, norm_zero] at hv_norm
      norm_num at hv_norm
    have hμ_eq : (μ - a) * (μ - b) = ‖c‖ ^ 2 := by
      have hc_eq : (((μ - a) * (μ - b) : ℝ) : ℂ) = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
        rcases hne with hv0_ne | hv1_ne
        · apply mul_right_cancel₀ hv0_ne
          calc (((μ - a) * (μ - b) : ℝ) : ℂ) * v.ofLp 0
              = ((μ - b : ℝ) : ℂ) * (((μ - a : ℝ) : ℂ) * v.ofLp 0) := by push_cast; ring
            _ = starRingEnd ℂ c * (((μ - b : ℝ) : ℂ) * v.ofLp 1) := by rw [hrel0]; ring
            _ = (starRingEnd ℂ c * c) * v.ofLp 0 := by rw [hrel1]; ring
            _ = ((‖c‖ ^ 2 : ℝ) : ℂ) * v.ofLp 0 := by rw [hstar_mul]
        · apply mul_right_cancel₀ hv1_ne
          calc (((μ - a) * (μ - b) : ℝ) : ℂ) * v.ofLp 1
              = ((μ - a : ℝ) : ℂ) * (((μ - b : ℝ) : ℂ) * v.ofLp 1) := by push_cast; ring
            _ = c * (((μ - a : ℝ) : ℂ) * v.ofLp 0) := by rw [hrel1]; ring
            _ = (starRingEnd ℂ c * c) * v.ofLp 1 := by rw [hrel0]; ring
            _ = ((‖c‖ ^ 2 : ℝ) : ℂ) * v.ofLp 1 := by rw [hstar_mul]
      exact Complex.ofReal_injective hc_eq
    by_contra hlt
    push Not at hlt
    have h1 : (2 * μ - (a + b)) ^ 2 = Real.sqrt disc ^ 2 := by
      rw [hsqrt_sq]
      dsimp only [disc]
      nlinarith
    have h2 : 2 * μ - (a + b) < -Real.sqrt disc := by
      dsimp only [lam] at hlt
      linarith
    have hsqrt_nn : 0 ≤ Real.sqrt disc := Real.sqrt_nonneg disc
    nlinarith
  have hge : hT.minEigenvalue ≤ lam := by
    by_cases hc : c = 0
    · have hdisc_diag : disc = (a - b) ^ 2 := by
        dsimp only [disc]
        rw [hc, norm_zero]
        ring
      by_cases hab : a ≤ b
      · have hlam_a : lam = a := by
          dsimp only [lam]
          rw [hdisc_diag, Real.sqrt_sq_eq_abs, abs_of_nonpos (sub_nonpos.mpr hab)]
          ring
        rw [hlam_a]
        exact hT.minEigenvalue_le_re_inner norm_ketZPlus
      · push Not at hab
        have hlam_b : lam = b := by
          dsimp only [lam]
          rw [hdisc_diag, Real.sqrt_sq_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab.le)]
          ring
        rw [hlam_b]
        exact hT.minEigenvalue_le_re_inner norm_ketZMinus
    · let w : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![((lam - b : ℝ) : ℂ), c]
      have hw_ne : w ≠ 0 := by
        intro hw0
        have hw1 := congr_arg (fun y : EuclideanSpace ℂ (Fin 2) ↦ y.ofLp 1) hw0
        dsimp only [w] at hw1
        simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one,
          WithLp.ofLp_zero, Pi.zero_apply] at hw1
        exact hc hw1
      have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
      have hw_eig : T w = (lam : ℂ) • w := by
        ext i
        fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
        · rw [isSymmetric_apply_ofLp_zero hT]
          simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, w,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          have hc0 : starRingEnd ℂ c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := hstar_mul
          have hgoal_real : a * (lam - b) + ‖c‖ ^ 2 = lam * (lam - b) := by
            linarith
          calc
            (a : ℂ) * ((lam - b : ℝ) : ℂ) + starRingEnd ℂ c * c
                = ((a * (lam - b) + ‖c‖ ^ 2 : ℝ) : ℂ) := by rw [hc0]; push_cast; ring
            _ = ((lam * (lam - b) : ℝ) : ℂ) := by rw [hgoal_real]
            _ = (lam : ℂ) * ((lam - b : ℝ) : ℂ) := by push_cast; ring
        · rw [isSymmetric_apply_ofLp_one hT]
          simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, w,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          push_cast
          ring
      let u : EuclideanSpace ℂ (Fin 2) := ((‖w‖⁻¹ : ℝ) : ℂ) • w
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hw_norm_pos.le),
          inv_mul_cancel₀ hw_norm_pos.ne']
      have hu_eig : T u = (lam : ℂ) • u := by
        dsimp only [u]
        rw [map_smul, hw_eig, smul_comm]
      have hre : (⟪u, T u⟫_ℂ).re = lam := by
        rw [hu_eig, inner_smul_right, inner_self_eq_norm_sq_to_K, hu_norm]
        simp
      rw [← hre]
      exact hT.minEigenvalue_le_re_inner hu_norm
  exact le_antisymm hge hle

/-- Closed-form minimum eigenvalue of any positive operator $0 \le T \le 1$ on
$\mathbb{C}^2$ (Section 5). -/
theorem minEigenvalue_fin_two {T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)}
    (hT : T.IsPositive) :
    hT.isSymmetric.minEigenvalue =
      ((⟪ketZPlus, T ketZPlus⟫_ℂ).re + (⟪ketZMinus, T ketZMinus⟫_ℂ).re -
        Real.sqrt (((⟪ketZPlus, T ketZPlus⟫_ℂ).re + (⟪ketZMinus, T ketZMinus⟫_ℂ).re) ^ 2 -
          4 * ((⟪ketZPlus, T ketZPlus⟫_ℂ).re * (⟪ketZMinus, T ketZMinus⟫_ℂ).re -
            ‖⟪ketZMinus, T ketZPlus⟫_ℂ‖ ^ 2))) / 2 :=
  isSymmetric_minEigenvalue_fin_two hT.isSymmetric

private lemma re_trace_fin_two
    (T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) :
    (LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 2)) T).re =
      (⟪ketZPlus, T ketZPlus⟫_ℂ).re + (⟪ketZMinus, T ketZMinus⟫_ℂ).re := by
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  have hb0 : b 0 = ketZPlus := by
    ext i; fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
  have hb1 : b 1 = ketZMinus := by
    ext i; fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
  rw [LinearMap.trace_eq_sum_inner T b, Fin.sum_univ_two, hb0, hb1, Complex.add_re]

/-- Closed-form qubit formula for $\mathcal{E}^L(\mathcal{A})$ (Section 5). -/
theorem ludersUnsharpness_qubit_eq {ι : Type*} [Fintype ι]
    {A : ι → (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))} (hA : IsOperatorPOVM A) :
    ludersUnsharpness A =
      1 - ((⟪ketZPlus, eMatrix A ketZPlus⟫_ℂ).re + (⟪ketZMinus, eMatrix A ketZMinus⟫_ℂ).re -
        Real.sqrt (((⟪ketZPlus, eMatrix A ketZPlus⟫_ℂ).re +
          (⟪ketZMinus, eMatrix A ketZMinus⟫_ℂ).re) ^ 2 -
          4 * ((⟪ketZPlus, eMatrix A ketZPlus⟫_ℂ).re *
            (⟪ketZMinus, eMatrix A ketZMinus⟫_ℂ).re -
            ‖⟪ketZMinus, eMatrix A ketZPlus⟫_ℂ‖ ^ 2))) / 2 := by
  rw [ludersUnsharpness_def,
    (eMatrix_isPositive hA).opNorm_one_sub_eq_one_sub_minEigenvalue (eMatrix_le_one hA),
    minEigenvalue_fin_two (eMatrix_isPositive hA)]

/-- Closed-form qubit formula for $\mathcal{E}'^L(\mathcal{A})$ (Section 5). -/
theorem ludersUnsharpnessAvg_qubit_eq {ι : Type*} [Fintype ι]
    (A : ι → (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))) :
    ludersUnsharpnessAvg A =
      1 - ((⟪ketZPlus, eMatrix A ketZPlus⟫_ℂ).re +
        (⟪ketZMinus, eMatrix A ketZMinus⟫_ℂ).re) / 2 := by
  rw [ludersUnsharpnessAvg_eq_one_sub, finrank_euclideanSpace_fin, re_trace_fin_two]
  norm_num

/-- Closed-form qubit formula for $\mathcal{E}(\mathcal{A})$ (Section 5). -/
theorem unsharpness_qubit_eq {ι : Type*} [Fintype ι]
    {A : ι → (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))} (hA : IsOperatorPOVM A) :
    unsharpness A =
      1 - ((⟪ketZPlus, xMatrix A ketZPlus⟫_ℂ).re + (⟪ketZMinus, xMatrix A ketZMinus⟫_ℂ).re -
        Real.sqrt (((⟪ketZPlus, xMatrix A ketZPlus⟫_ℂ).re +
          (⟪ketZMinus, xMatrix A ketZMinus⟫_ℂ).re) ^ 2 -
          4 * ((⟪ketZPlus, xMatrix A ketZPlus⟫_ℂ).re *
            (⟪ketZMinus, xMatrix A ketZMinus⟫_ℂ).re -
            ‖⟪ketZMinus, xMatrix A ketZPlus⟫_ℂ‖ ^ 2))) / 2 := by
  rw [unsharpness_def,
    (xMatrix_isPositive hA).opNorm_one_sub_eq_one_sub_minEigenvalue (xMatrix_le_one hA),
    minEigenvalue_fin_two (xMatrix_isPositive hA)]

/-- Closed-form qubit formula for $\mathcal{E}'(\mathcal{A})$ (Section 5). -/
theorem unsharpnessAvg_qubit_eq {ι : Type*} [Fintype ι]
    (A : ι → (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))) :
    unsharpnessAvg A =
      1 - ((⟪ketZPlus, xMatrix A ketZPlus⟫_ℂ).re +
        (⟪ketZMinus, xMatrix A ketZMinus⟫_ℂ).re) / 2 := by
  rw [unsharpnessAvg_eq_one_sub, finrank_euclideanSpace_fin, re_trace_fin_two]
  norm_num

/-- Separation witness for Eq. (36) of Section 5: there exists a binary qubit POVM for which
the paper's Eq. (36) formula differs from $c = \langle -,z | E^{\mathcal{A}} | +,z\rangle$. -/
theorem exists_qubit_POVM_paper_eq36_ne_offDiag :
    ∃ A : Fin 2 → (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)),
      IsOperatorPOVM A ∧
      ((ludersRepeatProb (InnerProductSpace.rankOne ℂ ketXPlus ketXPlus :
            EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) A / 2 -
          ludersRepeatProb (InnerProductSpace.rankOne ℂ ketZPlus ketZPlus :
            EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) A / 4 -
          ludersRepeatProb (InnerProductSpace.rankOne ℂ ketZMinus ketZMinus :
            EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) A / 4 : ℝ) : ℂ) +
        ((ludersRepeatProb (InnerProductSpace.rankOne ℂ ketYPlus ketYPlus :
            EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) A / 2 -
          ludersRepeatProb (InnerProductSpace.rankOne ℂ ketZPlus ketZPlus :
            EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) A / 4 -
          ludersRepeatProb (InnerProductSpace.rankOne ℂ ketZMinus ketZMinus :
            EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) A / 4 : ℝ) : ℂ) *
          Complex.I ≠
        ⟪ketZMinus, eMatrix A ketZPlus⟫_ℂ := by
  let P : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (InnerProductSpace.rankOne ℂ ketXPlus ketXPlus :
      EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
  let A : Fin 2 → (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    ![((1 / 2 : ℝ) : ℂ) • P, 1 - ((1 / 2 : ℝ) : ℂ) • P]
  have hP_pos : P.IsPositive :=
    (ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr
      (InnerProductSpace.isPositive_rankOne_self ketXPlus)
  have hhalf_pos : (((1 / 2 : ℝ) : ℂ) • P).IsPositive :=
    hP_pos.smul_of_nonneg (Complex.nonneg_iff.mpr ⟨by norm_num, by simp⟩)
  have hP_le_one : P ≤ 1 := by
    refine ⟨LinearMap.IsSymmetric.one.sub hP_pos.isSymmetric, fun x ↦ ?_⟩
    have hid : (1 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) x = x := rfl
    have hPx : RCLike.re ⟪P x, x⟫_ℂ = ‖⟪ketXPlus, x⟫_ℂ‖ ^ 2 := by
      simp only [P, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
        inner_smul_left, RCLike.re_to_complex, ← Complex.normSq_eq_conj_mul_self,
        Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hcs : ‖⟪ketXPlus, x⟫_ℂ‖ ≤ ‖x‖ := by
      simpa only [norm_ketXPlus, one_mul] using norm_inner_le_norm ketXPlus x
    rw [LinearMap.sub_apply, hid, inner_sub_left, map_sub,
      inner_self_eq_norm_sq (𝕜 := ℂ) x, hPx]
    nlinarith [norm_nonneg ⟪ketXPlus, x⟫_ℂ, norm_nonneg x]
  have hA : IsOperatorPOVM A := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact hhalf_pos
      · refine ⟨LinearMap.IsSymmetric.one.sub hhalf_pos.isSymmetric, fun x ↦ ?_⟩
        have h1 := (LinearMap.le_def.mp hP_le_one).re_inner_nonneg_left x
        have h2 := hP_pos.re_inner_nonneg_left x
        have hA1 : A 1 = 1 - ((1 / 2 : ℝ) : ℂ) • P := rfl
        have hid : (1 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) x = x := rfl
        dsimp only [Fin.mk_one, Fin.isValue]
        rw [hA1, LinearMap.sub_apply, LinearMap.smul_apply, hid, inner_sub_left, inner_smul_left,
          Complex.conj_ofReal, map_sub]
        simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
        rw [LinearMap.sub_apply, hid, inner_sub_left, map_sub] at h1
        simp only [RCLike.re_to_complex] at h1 h2
        nlinarith
    · rw [Fin.sum_univ_two]
      simp [A]
  refine ⟨A, hA, ?_⟩
  rw [eMatrix_offDiag_half_eq_paper_eq36 hA]
  have hP_sq : P * P = P := by
    ext x
    simp only [mul_apply_eq_comp, P, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
      inner_smul_right]
    have h1 : ⟪ketXPlus, ketXPlus⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, norm_ketXPlus]
      simp
    rw [h1, mul_one]
  have hE : eMatrix A = 1 - ((1 / 2 : ℝ) : ℂ) • P := by
    refine LinearMap.ext fun x ↦ ?_
    rw [eMatrix_apply, Fin.sum_univ_two]
    have hA0 : ∀ y, A 0 y = ((1 / 2 : ℝ) : ℂ) • P y := fun _ ↦ rfl
    have hA1 : ∀ y, A 1 y = y - ((1 / 2 : ℝ) : ℂ) • P y := fun _ ↦ rfl
    have hP2 : P (P x) = P x := LinearMap.congr_fun hP_sq x
    have hc : ((1 / 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) = ((1 / 4 : ℝ) : ℂ) := by
      push_cast; norm_num
    have hc2 : ((1 / 4 : ℝ) : ℂ) • P x + ((1 / 4 : ℝ) : ℂ) • P x =
        ((1 / 2 : ℝ) : ℂ) • P x := by
      rw [← add_smul]; congr 1; push_cast; norm_num
    rw [hA0, hA0, hA1, hA1, map_smul, map_sub, map_smul, hP2, smul_smul, smul_sub, smul_smul, hc]
    calc ((1 / 4 : ℝ) : ℂ) • P x +
          (x - ((1 / 2 : ℝ) : ℂ) • P x - (((1 / 2 : ℝ) : ℂ) • P x - ((1 / 4 : ℝ) : ℂ) • P x))
        = (((1 / 4 : ℝ) : ℂ) • P x + ((1 / 4 : ℝ) : ℂ) • P x) +
          (x - ((1 / 2 : ℝ) : ℂ) • P x - ((1 / 2 : ℝ) : ℂ) • P x) := by abel
      _ = ((1 / 2 : ℝ) : ℂ) • P x +
          (x - ((1 / 2 : ℝ) : ℂ) • P x - ((1 / 2 : ℝ) : ℂ) • P x) := by rw [hc2]
      _ = x - ((1 / 2 : ℝ) : ℂ) • P x := by abel
  have hc_val : ⟪ketZMinus, eMatrix A ketZPlus⟫_ℂ = -((1 / 4 : ℝ) : ℂ) := by
    have h01 : ⟪ketZMinus, ketZPlus⟫_ℂ = 0 := by simp [PiLp.inner_apply, Fin.sum_univ_two]
    have hPx : ⟪ketZMinus, P ketZPlus⟫_ℂ = ((1 / 2 : ℝ) : ℂ) := by
      simp only [P, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
        inner_smul_right, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
        ketZMinus_ofLp_zero, ketZMinus_ofLp_one, ketXPlus_ofLp_zero, ketXPlus_ofLp_one,
        ketZPlus_ofLp_zero, ketZPlus_ofLp_one, Complex.conj_ofReal]
      norm_num
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← sq, inv_pow,
        Real.sq_sqrt (by norm_num)]
      push_cast; norm_num
    rw [hE, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, inner_sub_right,
      inner_smul_right, h01, hPx]
    norm_num
  rw [hc_val]
  norm_num

end QubitTomography

section ResourceTheory

variable {ι κ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- If $\{A_i\}_{i \in \iota}$ sums to $\mathbb{I}_H$ and each $A_i$ has unit trace, then
$|\iota| = \dim_{\mathbb{C}} H$ (Section 6). -/
theorem card_eq_finrank_of_sum_eq_one_of_trace_eq_one [Fintype ι] {A : ι → (H →ₗ[ℂ] H)}
    (hsum : ∑ i, A i = 1) (htr : ∀ i, LinearMap.trace ℂ H (A i) = 1) :
    Fintype.card ι = Module.finrank ℂ H := by
  have h := congr_arg (LinearMap.trace ℂ H) hsum
  simp only [map_sum, htr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    LinearMap.trace_one] at h
  exact Nat.cast_injective h

/-- The Heisenberg dual $(\Gamma^t_H)^*(\mathcal{A})$ of the depolarizing channel on a resolution
of the identity with unit-trace effects equals the white-noise observable $\mathcal{A}^t$
(Section 6). -/
theorem superopDual_depolarizingChannel_eq_whiteNoisePOVM [Fintype ι] {A : ι → (H →ₗ[ℂ] H)}
    (hsum : ∑ i, A i = 1) (htr : ∀ i, LinearMap.trace ℂ H (A i) = 1) (t : ℝ) :
    (fun i ↦ superopDual (operatorDepolarizingChannel H t) (A i)) = whiteNoisePOVM t A := by
  have hcard := card_eq_finrank_of_sum_eq_one_of_trace_eq_one hsum htr
  funext i; refine LinearMap.ext fun x ↦ ?_
  rw [superopDual_depolarizingChannel, whiteNoisePOVM_apply, htr i, one_smul,
    maximallyMixedState_def]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_smul, hcard, div_eq_mul_inv,
    Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]

private lemma unsharpness_le_ludersUnsharpness [Fintype ι] {A : ι →
    (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    unsharpness A ≤ ludersUnsharpness A := by
  rw [unsharpness_def, ludersUnsharpness_def]
  exact (xMatrix_le_one hA).opNorm_le_of_le
    (by rw [LinearMap.le_def, sub_sub_sub_cancel_left]; exact eMatrix_le_xMatrix hA)

private lemma ludersUnsharpness_eq_zero_of_isSharpPOVM [Fintype ι] {A : ι → (H →ₗ[ℂ] H)}
    (hA : IsSharpPOVM A) : ludersUnsharpness A = 0 := by
  have he : eMatrix A = 1 := by
    rw [eMatrix_def]; simp_rw [hA.sq_eq_self]; exact hA.isPOVM.sum_eq_one
  rw [ludersUnsharpness_def, he, sub_self, map_zero, norm_zero]

private lemma unsharpness_whiteNoisePOVM_pos_of_trace_eq_one [Fintype ι] {A : ι → (H →ₗ[ℂ] H)}
    (hA : IsOperatorPOVM A) (htr : ∀ i, LinearMap.trace ℂ H (A i) = 1) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t < 1) (hd : 2 ≤ Module.finrank ℂ H) :
    0 < unsharpness (whiteNoisePOVM t A) := by
  have hfinpos : 0 < Module.finrank ℂ H := by omega
  have hcard := card_eq_finrank_of_sum_eq_one_of_trace_eq_one hA.sum_eq_one htr
  have hcard_gt : (1 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 1 < Fintype.card ι)
  have hcard_pos : (0 : ℝ) < Fintype.card ι := by linarith
  set μ : ℝ := t + (1 - t) / (Fintype.card ι : ℝ)
  have hμ_lt : μ < 1 := by
    have hdiv : (1 - t) / (Fintype.card ι : ℝ) < 1 - t :=
      (div_lt_iff₀ hcard_pos).mpr (lt_mul_of_one_lt_right (sub_pos.mpr ht1) hcard_gt)
    linarith
  have : Nontrivial H := Module.nontrivial_of_finrank_pos hfinpos
  have hB : IsOperatorPOVM (whiteNoisePOVM t A) := isPOVM_whiteNoisePOVM ht0 ht1.le hA
  have hnorm : ∀ i, ‖(whiteNoisePOVM t A i).toContinuousLinearMap‖ ≤ μ := fun i ↦ by
    have hclm : (whiteNoisePOVM t A i).toContinuousLinearMap =
        (t : ℂ) • (A i).toContinuousLinearMap +
          (((1 - t) / (Fintype.card ι : ℝ) : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
      ext x; simp
    have hq : 0 ≤ (1 - t) / (Fintype.card ι : ℝ) := div_nonneg (sub_nonneg.mpr ht1.le) hcard_pos.le
    calc ‖(whiteNoisePOVM t A i).toContinuousLinearMap‖
        ≤ ‖(t : ℂ) • (A i).toContinuousLinearMap‖ +
            ‖(((1 - t) / (Fintype.card ι : ℝ) : ℝ) : ℂ) • (1 : H →L[ℂ] H)‖ :=
          hclm ▸ norm_add_le _ _
      _ = t * ‖(A i).toContinuousLinearMap‖ +
            (1 - t) / (Fintype.card ι : ℝ) * ‖(1 : H →L[ℂ] H)‖ := by
          rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg ht0, Real.norm_of_nonneg hq]
      _ ≤ t * 1 + (1 - t) / (Fintype.card ι : ℝ) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hA.opNorm_le_one i) ht0)
            (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le hq)
      _ = μ := by dsimp only [μ]; ring
  let v : H := stdOrthonormalBasis ℂ H ⟨0, hfinpos⟩
  have hv : ‖v‖ = 1 := (stdOrthonormalBasis ℂ H).norm_eq_one ⟨0, hfinpos⟩
  have hvv : ⟪v, v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; simp
  have hsum_v : (∑ i : ι, (⟪v, whiteNoisePOVM t A i v⟫_ℂ).re) = 1 := by
    have h1 : (∑ i : ι, ⟪v, whiteNoisePOVM t A i v⟫_ℂ) = 1 := by
      rw [← inner_sum, ← LinearMap.sum_apply, hB.sum_eq_one]; exact hvv
    have hre := congr_arg Complex.re h1
    rwa [Complex.re_sum, Complex.one_re] at hre
  have hx_le : (⟪v, xMatrix (whiteNoisePOVM t A) v⟫_ℂ).re ≤ μ := by
    rw [xMatrix_apply, inner_sum, Complex.re_sum]
    calc ∑ i, (⟪v, (‖(whiteNoisePOVM t A i).toContinuousLinearMap‖ : ℂ) •
          whiteNoisePOVM t A i v⟫_ℂ).re
        = ∑ i, ‖(whiteNoisePOVM t A i).toContinuousLinearMap‖ *
            (⟪v, whiteNoisePOVM t A i v⟫_ℂ).re := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inner_smul_right, Complex.re_ofReal_mul]
      _ ≤ ∑ i, μ * (⟪v, whiteNoisePOVM t A i v⟫_ℂ).re :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (hnorm i) ((hB.isPositive i).re_inner_nonneg_right v)
      _ = μ := by rw [← Finset.mul_sum, hsum_v, mul_one]
  have hre_ge : 1 - μ ≤ (⟪v, (1 - xMatrix (whiteNoisePOVM t A)) v⟫_ℂ).re := by
    rw [LinearMap.sub_apply, one_apply_eq_self, inner_sub_right, Complex.sub_re, hvv,
      Complex.one_re]
    linarith
  have h2 := Complex.re_le_norm ⟪v, (1 - xMatrix (whiteNoisePOVM t A)) v⟫_ℂ
  have h3 := norm_inner_le_norm (𝕜 := ℂ) v ((1 - xMatrix (whiteNoisePOVM t A)) v)
  have h4 := (1 - xMatrix (whiteNoisePOVM t A)).toContinuousLinearMap.le_opNorm v
  change ‖(1 - xMatrix (whiteNoisePOVM t A)) v‖ ≤ _ at h4
  rw [hv, one_mul] at h3
  rw [hv, mul_one] at h4
  rw [unsharpness_def]; linarith

/-- Under $\Gamma^t_H$ ($0 \le t < 1$, $\dim H \ge 2$), the pullback of a rank-one PVM satisfies
$\mathcal{E}((\Gamma^t_H)^*(\mathcal{A})) > 0$ (Section 6). -/
theorem unsharpness_superopDual_depolarizingChannel_pos [Fintype ι] {A : ι → (H →ₗ[ℂ] H)}
    (hA : IsSharpPOVM A) (htr : ∀ i, LinearMap.trace ℂ H (A i) = 1) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t < 1) (hd : 2 ≤ Module.finrank ℂ H) :
    0 < unsharpness (fun i ↦ superopDual (operatorDepolarizingChannel H t) (A i)) := by
  rw [superopDual_depolarizingChannel_eq_whiteNoisePOVM hA.isPOVM.sum_eq_one htr t]
  exact unsharpness_whiteNoisePOVM_pos_of_trace_eq_one hA.isPOVM htr ht0 ht1 hd

/-- Under $\Gamma^t_H$ ($0 \le t < 1$, $\dim H \ge 2$), the pullback of a rank-one PVM satisfies
$\mathcal{E}^L((\Gamma^t_H)^*(\mathcal{A})) > 0$ (Section 6). -/
theorem ludersUnsharpness_superopDual_depolarizingChannel_pos [Fintype ι] {A : ι → (H →ₗ[ℂ] H)}
    (hA : IsSharpPOVM A) (htr : ∀ i, LinearMap.trace ℂ H (A i) = 1) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t < 1) (hd : 2 ≤ Module.finrank ℂ H) :
    0 < ludersUnsharpness (fun i ↦ superopDual (operatorDepolarizingChannel H t) (A i)) := by
  have hfinpos : 0 < Module.finrank ℂ H := by omega
  have : Nontrivial H := Module.nontrivial_of_finrank_pos hfinpos
  have hB : IsOperatorPOVM (fun i ↦ superopDual (operatorDepolarizingChannel H t) (A i)) := by
    rw [superopDual_depolarizingChannel_eq_whiteNoisePOVM hA.isPOVM.sum_eq_one htr t]
    exact isPOVM_whiteNoisePOVM ht0 ht1.le hA.isPOVM
  exact (unsharpness_superopDual_depolarizingChannel_pos hA htr ht0 ht1 hd).trans_le
    (unsharpness_le_ludersUnsharpness hB)

/-- Under $\Gamma^t_H$ ($0 \le t < 1$, $\dim H \ge 2$), the pullback $(\Gamma^t_H)^*(\mathcal{A})$
of a rank-one PVM is not sharp (Section 6). -/
theorem not_isSharpPOVM_superopDual_depolarizingChannel [Fintype ι] {A : ι → (H →ₗ[ℂ] H)}
    (hA : IsSharpPOVM A) (htr : ∀ i, LinearMap.trace ℂ H (A i) = 1) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t < 1) (hd : 2 ≤ Module.finrank ℂ H) :
    ¬ IsSharpPOVM (fun i ↦ superopDual (operatorDepolarizingChannel H t) (A i)) := by
  intro hsharp
  have hpos := ludersUnsharpness_superopDual_depolarizingChannel_pos hA htr ht0 ht1 hd
  rw [ludersUnsharpness_eq_zero_of_isSharpPOVM hsharp] at hpos
  exact lt_irrefl 0 hpos

/-- Any POVM perfectly distinguishing an orthonormal family $\{\psi_k\}$ annihilates $\psi_k$ on
all other outcomes $j \ne k$ (Section 6). -/
theorem apply_eq_zero_of_ne_of_perfectDiscrimination [Fintype κ]
    {A : κ → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) {ψ : κ → H} (hψ : Orthonormal ℂ ψ)
    (hdisc : ∀ k, (LinearMap.trace ℂ H
      ((InnerProductSpace.rankOne ℂ (ψ k) (ψ k) : H →ₗ[ℂ] H) * A k)).re = 1)
    {j k : κ} (hjk : j ≠ k) : A j (ψ k) = 0 := by
  classical
  have hsum : (∑ i : κ, (⟪ψ k, A i (ψ k)⟫_ℂ).re) = 1 := by
    have h1 : (∑ i : κ, ⟪ψ k, A i (ψ k)⟫_ℂ) = 1 := by
      rw [← inner_sum, ← LinearMap.sum_apply, hA.sum_eq_one]
      change ⟪ψ k, ψ k⟫_ℂ = 1
      rw [inner_self_eq_norm_sq_to_K, hψ.1 k]; simp
    have hre := congr_arg Complex.re h1
    rwa [Complex.re_sum, Complex.one_re] at hre
  have hkk : (⟪ψ k, A k (ψ k)⟫_ℂ).re = 1 := by
    rw [← re_inner_rankOne_eq_re_inner]; exact hdisc k
  have htwo : (⟪ψ k, A k (ψ k)⟫_ℂ).re + (⟪ψ k, A j (ψ k)⟫_ℂ).re ≤
      ∑ i : κ, (⟪ψ k, A i (ψ k)⟫_ℂ).re := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({k, j} : Finset κ))
      fun i _ _ ↦ (hA.isPositive i).re_inner_nonneg_right (ψ k)
    rwa [Finset.sum_pair hjk.symm] at hle
  have hj_re : (⟪ψ k, A j (ψ k)⟫_ℂ).re = 0 :=
    le_antisymm (by linarith) ((hA.isPositive j).re_inner_nonneg_right (ψ k))
  have hsq : ‖(hA.isPositive j).sqrt (ψ k)‖ ^ 2 = 0 := by
    rw [(hA.isPositive j).norm_sqrt_apply_sq, RCLike.re_to_complex,
      hA.isSymmetric j (ψ k) (ψ k), hj_re]
  have hsqrt0 : (hA.isPositive j).sqrt (ψ k) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  rw [← (hA.isPositive j).sqrt_sq, LinearMap.comp_apply, hsqrt0, map_zero]

/-- Any POVM perfectly distinguishing an orthonormal family $\{\psi_k\}$ satisfies
$A_k \psi_k = \psi_k$ (Section 6). -/
theorem apply_eq_self_of_perfectDiscrimination [Fintype κ]
    {A : κ → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) {ψ : κ → H} (hψ : Orthonormal ℂ ψ)
    (hdisc : ∀ k, (LinearMap.trace ℂ H
      ((InnerProductSpace.rankOne ℂ (ψ k) (ψ k) : H →ₗ[ℂ] H) * A k)).re = 1)
    (k : κ) : A k (ψ k) = ψ k := by
  have hsum : (∑ j : κ, A j (ψ k)) = ψ k := by
    rw [← LinearMap.sum_apply, hA.sum_eq_one]; rfl
  trans ∑ j : κ, A j (ψ k)
  · rw [Finset.sum_eq_single k]
    · intro j _ hjk; exact apply_eq_zero_of_ne_of_perfectDiscrimination hA hψ hdisc hjk
    · intro hk; exact absurd (Finset.mem_univ k) hk
  · exact hsum

/-- Any POVM perfectly distinguishing an orthonormal basis $b$ of $H$ equals $\{|b_k\rangle\langle
b_k|\}$ (Section 6). -/
theorem eq_rankOne_of_perfectDiscrimination_basis [Fintype κ]
    {A : κ → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) (b : OrthonormalBasis κ ℂ H)
    (hdisc : ∀ k, (LinearMap.trace ℂ H
      ((InnerProductSpace.rankOne ℂ (b k) (b k) : H →ₗ[ℂ] H) * A k)).re = 1)
    (k : κ) : A k = (InnerProductSpace.rankOne ℂ (b k) (b k) : H →ₗ[ℂ] H) := by
  refine b.toBasis.ext fun j ↦ ?_
  change A k (b j) = (InnerProductSpace.rankOne ℂ (b k) (b k) : H →ₗ[ℂ] H) (b j)
  by_cases hjk : k = j
  · subst hjk
    rw [apply_eq_self_of_perfectDiscrimination hA b.orthonormal hdisc k]
    simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply]
    rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 k]; simp
  · rw [apply_eq_zero_of_ne_of_perfectDiscrimination hA b.orthonormal hdisc hjk]
    simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
      b.orthonormal.2 hjk, zero_smul]

/-- Any POVM perfectly distinguishing an orthonormal basis $b$ of $H$ is a sharp PVM
(Section 6). -/
theorem isSharpPOVM_of_perfectDiscrimination_basis [Fintype κ]
    {A : κ → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) (b : OrthonormalBasis κ ℂ H)
    (hdisc : ∀ k, (LinearMap.trace ℂ H
      ((InnerProductSpace.rankOne ℂ (b k) (b k) : H →ₗ[ℂ] H) * A k)).re = 1) :
    IsSharpPOVM A := by
  refine ⟨hA, fun k ↦ ?_⟩
  rw [eq_rankOne_of_perfectDiscrimination_basis hA b hdisc k]
  refine LinearMap.ext fun x ↦ ?_
  simp only [mul_apply_eq_comp, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
    inner_smul_right]
  rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 k]; simp

/-- No white-noise fuzzified observable $\mathcal{B}^\lambda$ ($0 \le \lambda < 1$) with at least
two outcomes can perfectly distinguish an orthonormal family (Section 6). -/
theorem not_perfectDiscrimination_whiteNoisePOVM [Fintype κ]
    {B : κ → (H →ₗ[ℂ] H)} (hB : IsOperatorPOVM B) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hcard : 2 ≤ Fintype.card κ) {ψ : κ → H} (hψ : Orthonormal ℂ ψ) :
    ¬ ∀ k, (LinearMap.trace ℂ H
      ((InnerProductSpace.rankOne ℂ (ψ k) (ψ k) : H →ₗ[ℂ] H) *
        whiteNoisePOVM lam B k)).re = 1 := by
  intro hdisc
  obtain ⟨k⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card κ)
  have hinner : ⟪ψ k, ψ k⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ.1 k]; simp
  have hk := hdisc k
  rw [re_inner_rankOne_eq_re_inner, whiteNoisePOVM_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, one_apply_eq_self, inner_add_right,
    inner_smul_right, inner_smul_right, hinner, mul_one, Complex.add_re,
    Complex.re_ofReal_mul, Complex.ofReal_re] at hk
  have hBk : (⟪ψ k, B k (ψ k)⟫_ℂ).re ≤ 1 := by
    have h1 := (hB.le_one k).re_inner_nonneg_right (ψ k)
    have hid : (1 : H →ₗ[ℂ] H) (ψ k) = ψ k := rfl
    rw [LinearMap.sub_apply, hid, inner_sub_right, map_sub] at h1
    simp only [RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ) (ψ k), hψ.1 k, one_pow,
      sub_nonneg] at h1
    exact h1
  have hcard_gt : (1 : ℝ) < Fintype.card κ := by exact_mod_cast (by omega : 1 < Fintype.card κ)
  have hcard_pos : (0 : ℝ) < Fintype.card κ := by linarith
  have hdiv : (1 - lam) / (Fintype.card κ : ℝ) < 1 - lam :=
    (div_lt_iff₀ hcard_pos).mpr (lt_mul_of_one_lt_right (sub_pos.mpr hlam1) hcard_gt)
  have hmul : lam * (⟪ψ k, B k (ψ k)⟫_ℂ).re ≤ lam := mul_le_of_le_one_right hlam0 hBk
  linarith

/-- For $n \ge 2$, the free uniform observable $\mathcal{T}^n = \{\frac{1}{n}\mathbb{I}\}$ cannot
perfectly distinguish an orthonormal family of $n$ states (Section 6). -/
theorem not_perfectDiscrimination_uniformPOVM {n : ℕ} (hn : 2 ≤ n)
    {ψ : Fin n → H} (hψ : Orthonormal ℂ ψ) :
    ¬ ∀ k, (LinearMap.trace ℂ H
      ((InnerProductSpace.rankOne ℂ (ψ k) (ψ k) : H →ₗ[ℂ] H) *
        uniformPOVM H n k)).re = 1 := by
  intro hdisc
  let k : Fin n := ⟨0, by omega⟩
  have hinner : ⟪ψ k, ψ k⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ.1 k]; simp
  have hk := hdisc k
  rw [re_inner_rankOne_eq_re_inner, uniformPOVM_apply, LinearMap.smul_apply, one_apply_eq_self,
    inner_smul_right, hinner, mul_one, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    Complex.ofReal_re] at hk
  have hn_gt : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hinv : (n : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hn_gt
  linarith

end ResourceTheory

end Papers.arxiv_2201_02578
