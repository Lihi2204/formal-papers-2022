module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisabet Edvardsson, J Lukas K König,
   Marcus Stålhammar, "Biorthogonal Renormalization", arXiv:2212.06004 (v2),
   https://arxiv.org/abs/2212.06004. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_06004.Defs

/-!
# State Transfer Between Hilbert Spaces and Position Vectors (`arXiv:2212.06004v2`)

Formalization of Sections 3.3 and 3.4 of
*Biorthogonal Renormalization* (`arXiv:2212.06004v2`, `main-IOP.tex`):

* Inter-space transfer equivalence `transferEquiv`, dual eigenvector
  pullback `adjoint_symm_transferEquiv_left`, metric pullback
  `basisIndepMetric_eq_pullbackMetric`, and unitary equivalence `transferUnitary` between
  `MetricAmended` spaces.
* Preservation of state expansions and probabilities (`transferEquiv_expansion_preserves_probs`,
  `energyProb_transferEquiv_eq`), observable conjugation `transferConj`, `G`-self-adjointness
  (`isMetricSelfAdjoint_transferConj_iff`), eigenvalues (`hasEigenvalue_transferConj_iff`),
  expectation values (`metricExpectation_transferConj`), and Hamiltonians
  (`transferConj_hamiltonian`).
* Position-vector expansions on `EuclideanSpace ℂ (Fin N)` (`posVec_expansion`,
  `inner_single_weightedGramOperator`, `inner_single_weightedGramOperator_self`), norm-system
  equivalence (`normPres_eq_mulVec`), invertibility/positive-cone existence
  (`exists_pos_weightedGram_preserving_diagonal_of_isUnit`), operator extensionality
  (`eq_inner_single_weightedGram_iff_eq`), the off-diagonal overlap obstruction
  (`no_weightedGram_preserving_all_inner_of_not_orthogonal`), and explicit `2 × 2` witnesses
  (`exists_pos_weightedGram_preserving_diagonal_and_not_off_diagonal`,
  `erratum_L467_norm_pres_counterexample`).

## Formalization Notes

* `main-IOP.tex`, line 467: the text states without qualification that
  the `N × N` diagonal norm-preservation system `\label{eq:normpres}` defines weights `g₂`
  preserving all position-vector norms; `normPres_eq_mulVec`,
  `exists_pos_weightedGram_preserving_diagonal_of_isUnit`, and
  `erratum_L467_norm_pres_counterexample` show that invertibility (`IsUnit M.det`) and positive-cone
  membership (`∀ n, 0 < (M⁻¹ *ᵥ d₁) n`) are necessary and can both fail for `2 × 2` Hamiltonians
  with distinct eigenvalues.
-/

public section

namespace Papers.arxiv_2212_06004

open Complex ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace Matrix

section StateTransfer

section BasisMaps

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Inter-space transfer equivalence `\mathcal{T} : H ≃L[ℂ] H` mapping `R₁ n ↦ R₂ n`. -/
noncomputable def transferEquiv {R₁ L₁ R₂ L₂ : ι → H}
    (h₁ : IsBiorthogonalPair R₁ L₁) (h₂ : IsBiorthogonalPair R₂ L₂) : H ≃L[ℂ] H :=
  let e : H ≃ₗ[ℂ] H := h₁.basisRight.equiv h₂.basisRight (Equiv.refl ι)
  { toLinearEquiv := e
    continuous_toFun := e.toLinearMap.continuous_of_finiteDimensional
    continuous_invFun := e.symm.toLinearMap.continuous_of_finiteDimensional }

/-- Definitional characterization of `transferEquiv` as a function `H → H`. -/
theorem transferEquiv_def {R₁ L₁ R₂ L₂ : ι → H}
    (h₁ : IsBiorthogonalPair R₁ L₁) (h₂ : IsBiorthogonalPair R₂ L₂) :
    (transferEquiv h₁ h₂ : H → H) = ⇑(h₁.basisRight.equiv h₂.basisRight (Equiv.refl ι)) := by
  rw [transferEquiv]; rfl

/-- Underlying `LinearEquiv` of `transferEquiv`. -/
theorem transferEquiv_toLinearEquiv {R₁ L₁ R₂ L₂ : ι → H}
    (h₁ : IsBiorthogonalPair R₁ L₁) (h₂ : IsBiorthogonalPair R₂ L₂) :
    (transferEquiv h₁ h₂).toLinearEquiv = h₁.basisRight.equiv h₂.basisRight (Equiv.refl ι) := by
  rw [transferEquiv]

/-- Forward action on right eigenvectors: `transferEquiv h₁ h₂ (R₁ n) = R₂ n`. -/
@[simp]
theorem transferEquiv_apply_right {R₁ L₁ R₂ L₂ : ι → H}
    (h₁ : IsBiorthogonalPair R₁ L₁) (h₂ : IsBiorthogonalPair R₂ L₂) (n : ι) :
    transferEquiv h₁ h₂ (R₁ n) = R₂ n := by
  have hcoe : transferEquiv h₁ h₂ (R₁ n) =
      (h₁.basisRight.equiv h₂.basisRight (Equiv.refl ι)) (R₁ n) :=
    congrFun (transferEquiv_def h₁ h₂) (R₁ n)
  rw [hcoe, ← h₁.basisRight_apply n, Module.Basis.equiv_apply, Equiv.refl_apply,
    h₂.basisRight_apply]

/-- Inverse action on right eigenvectors: `(transferEquiv h₁ h₂).symm (R₂ n) = R₁ n`. -/
@[simp]
theorem transferEquiv_symm_apply_right {R₁ L₁ R₂ L₂ : ι → H}
    (h₁ : IsBiorthogonalPair R₁ L₁) (h₂ : IsBiorthogonalPair R₂ L₂) (n : ι) :
    (transferEquiv h₁ h₂).symm (R₂ n) = R₁ n := by
  rw [ContinuousLinearEquiv.symm_apply_eq, transferEquiv_apply_right]

/-- The inverse of `transferEquiv h₁ h₂` coincides with `transferEquiv h₂ h₁`. -/
theorem transferEquiv_symm_eq [Finite ι] {R₁ L₁ R₂ L₂ : ι → H}
    (h₁ : IsBiorthogonalPair R₁ L₁) (h₂ : IsBiorthogonalPair R₂ L₂) :
    (transferEquiv h₁ h₂).symm = transferEquiv h₂ h₁ := by
  have hclm : ((transferEquiv h₁ h₂).symm : H →L[ℂ] H) = (transferEquiv h₂ h₁ : H →L[ℂ] H) :=
    h₂.clm_ext_right fun n ↦ by
      change (transferEquiv h₁ h₂).symm (R₂ n) = transferEquiv h₂ h₁ (R₂ n)
      rw [transferEquiv_symm_apply_right, transferEquiv_apply_right]
  ext x; exact DFunLike.congr_fun hclm x

/-- `transferEquiv h₁ h₁` is the identity equivalence. -/
theorem transferEquiv_self [Finite ι] {R₁ L₁ : ι → H} (h₁ : IsBiorthogonalPair R₁ L₁) :
    transferEquiv h₁ h₁ = ContinuousLinearEquiv.refl ℂ H := by
  have hclm : (transferEquiv h₁ h₁ : H →L[ℂ] H) = ContinuousLinearMap.id ℂ H :=
    h₁.clm_ext_right fun n ↦ by
      change transferEquiv h₁ h₁ (R₁ n) = R₁ n
      exact transferEquiv_apply_right h₁ h₁ n
  ext x; exact DFunLike.congr_fun hclm x

/-- Composition law for `transferEquiv`. -/
theorem transferEquiv_trans [Finite ι] {R₁ L₁ R₂ L₂ R₃ L₃ : ι → H}
    (h₁ : IsBiorthogonalPair R₁ L₁) (h₂ : IsBiorthogonalPair R₂ L₂)
    (h₃ : IsBiorthogonalPair R₃ L₃) :
    (transferEquiv h₁ h₂).trans (transferEquiv h₂ h₃) = transferEquiv h₁ h₃ := by
  have hclm : (((transferEquiv h₁ h₂).trans (transferEquiv h₂ h₃)) : H →L[ℂ] H) =
      (transferEquiv h₁ h₃ : H →L[ℂ] H) :=
    h₁.clm_ext_right fun n ↦ by
      change transferEquiv h₂ h₃ (transferEquiv h₁ h₂ (R₁ n)) = transferEquiv h₁ h₃ (R₁ n)
      rw [transferEquiv_apply_right, transferEquiv_apply_right, transferEquiv_apply_right]
  ext x; exact DFunLike.congr_fun hclm x

/-- Dual bra pairing `\bra{L_n^{(1)}} \mathcal{T}^{-1} = \bra{L_n^{(2)}}` under matching
diagonal overlaps `⟪L₁ n, R₁ n⟫_ℂ = ⟪L₂ n, R₂ n⟫_ℂ`. -/
theorem inner_left_symm_transferEquiv [Finite ι] {R₁ L₁ R₂ L₂ : ι → H}
    (h₁ : IsBiorthogonalPair R₁ L₁) (h₂ : IsBiorthogonalPair R₂ L₂)
    (hLR : ∀ n, ⟪L₁ n, R₁ n⟫_ℂ = ⟪L₂ n, R₂ n⟫_ℂ) (n : ι) (x : H) :
    ⟪L₁ n, (transferEquiv h₁ h₂).symm x⟫_ℂ = ⟪L₂ n, x⟫_ℂ := by
  have := Fintype.ofFinite ι
  have hcheck : ∀ m : ι, ⟪L₁ n, (transferEquiv h₁ h₂).symm (R₂ m)⟫_ℂ = ⟪L₂ n, R₂ m⟫_ℂ := fun m ↦ by
    rw [transferEquiv_symm_apply_right]
    by_cases hnm : n = m
    · subst hnm; exact hLR n
    · rw [h₁.inner_ne hnm, h₂.inner_ne hnm]
  conv_lhs => rw [← h₂.sum_expansion x]
  conv_rhs => rw [← h₂.sum_expansion x]
  simp_rw [map_sum, map_smul, inner_sum, inner_smul_right, hcheck]

/-- Adjoint transfer of left eigenvectors `(\mathcal{T}^{-1})^\dagger (L_n^{(1)}) = L_n^{(2)}`
assuming `⟪L₁ n, R₁ n⟫_ℂ = ⟪L₂ n, R₂ n⟫_ℂ`. -/
theorem adjoint_symm_transferEquiv_left [Finite ι] [CompleteSpace H] {R₁ L₁ R₂ L₂ : ι → H}
    (h₁ : IsBiorthogonalPair R₁ L₁) (h₂ : IsBiorthogonalPair R₂ L₂)
    (hLR : ∀ n, ⟪L₁ n, R₁ n⟫_ℂ = ⟪L₂ n, R₂ n⟫_ℂ) (n : ι) :
    ((transferEquiv h₁ h₂).symm : H →L[ℂ] H).adjoint (L₁ n) = L₂ n := by
  refine ext_inner_right ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact inner_left_symm_transferEquiv h₁ h₂ hLR n x

end BasisMaps

section MetricAndUnitary

variable {H ι : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Action of `transferEquiv` on a linear combination of `R₁`. -/
theorem transferEquiv_sum_smul [FiniteDimensional ℂ H] {R₁ L₁ R₂ L₂ : ι → H}
    (h₁ : IsBiorthogonalPair R₁ L₁) (h₂ : IsBiorthogonalPair R₂ L₂) (c : ι → ℂ) :
    transferEquiv h₁ h₂ (∑ n, c n • R₁ n) = ∑ n, c n • R₂ n := by
  simp only [map_sum, map_smul, transferEquiv_apply_right]

/-- Coordinate formula for `transferEquiv h₁ h₂ x`. -/
theorem transferEquiv_apply [FiniteDimensional ℂ H] {R₁ L₁ R₂ L₂ : ι → H}
    (h₁ : IsBiorthogonalPair R₁ L₁) (h₂ : IsBiorthogonalPair R₂ L₂) (x : H) :
    transferEquiv h₁ h₂ x = ∑ n, (⟪L₁ n, x⟫_ℂ / ⟪L₁ n, R₁ n⟫_ℂ) • R₂ n := by
  conv_lhs => rw [← h₁.sum_expansion x]
  exact transferEquiv_sum_smul h₁ h₂ _

variable [FiniteDimensional ℂ H] [CompleteSpace H]

/-- Metric pullback identity `G_1 = \mathcal{T}^\dagger G_2 \mathcal{T}` whenever
`‖R₁ n‖ = ‖R₂ n‖` for all `n`. -/
theorem basisIndepMetric_eq_pullbackMetric {R₁ L₁ R₂ L₂ : ι → H}
    (h₁ : IsBiorthogonalPair R₁ L₁) (h₂ : IsBiorthogonalPair R₂ L₂) (hnorm : ∀ n, ‖R₁ n‖ = ‖R₂ n‖) :
    basisIndepMetric R₁ L₁ =
      InnerProductSpace.pullbackMetric (transferEquiv h₁ h₂) (basisIndepMetric R₂ L₂) := by
  refine h₁.clm_ext_inner_right fun m k ↦ ?_
  rw [InnerProductSpace.inner_pullbackMetric_apply, transferEquiv_apply_right,
    transferEquiv_apply_right]
  by_cases hmk : m = k
  · subst hmk
    rw [inner_right_basisIndepMetric_self h₁, inner_right_basisIndepMetric_self h₂, hnorm]
  · rw [inner_right_basisIndepMetric_ne h₁ hmk, inner_right_basisIndepMetric_ne h₂ hmk]

/-- Specialization of `basisIndepMetric_eq_pullbackMetric` for unit-norm right eigenvectors
(`main-IOP.tex`, Eq. 391). -/
theorem basisIndepMetric_eq_pullbackMetric_of_norm_one {R₁ L₁ R₂ L₂ : ι → H}
    (h₁ : IsBiorthogonalPair R₁ L₁) (h₂ : IsBiorthogonalPair R₂ L₂)
    (h₁_norm : ∀ n, ‖R₁ n‖ = 1) (h₂_norm : ∀ n, ‖R₂ n‖ = 1) :
    basisIndepMetric R₁ L₁ =
      InnerProductSpace.pullbackMetric (transferEquiv h₁ h₂) (basisIndepMetric R₂ L₂) :=
  basisIndepMetric_eq_pullbackMetric h₁ h₂ fun n ↦ (h₁_norm n).trans (h₂_norm n).symm

/-- Unitary equivalence `MetricAmended (basisIndepMetric R₁ L₁) _ ≃ₗᵢ[ℂ]
MetricAmended (basisIndepMetric R₂ L₂) _` induced by `transferEquiv h₁ h₂`. -/
noncomputable def transferUnitary {R₁ L₁ R₂ L₂ : ι → H}
    (h₁ : IsBiorthogonalPair R₁ L₁) (h₂ : IsBiorthogonalPair R₂ L₂) (hnorm : ∀ n, ‖R₁ n‖ = ‖R₂ n‖) :
    MetricAmended (basisIndepMetric R₁ L₁) (isStrictlyPositive_basisIndepMetric h₁) ≃ₗᵢ[ℂ]
      MetricAmended (basisIndepMetric R₂ L₂) (isStrictlyPositive_basisIndepMetric h₂) :=
  (MetricAmended.congr (basisIndepMetric_eq_pullbackMetric h₁ h₂ hnorm)).trans
    (MetricAmended.pullbackUnitary (transferEquiv h₁ h₂) (basisIndepMetric R₂ L₂)
      (isStrictlyPositive_basisIndepMetric h₂))

/-- Definitional characterization of `transferUnitary`. -/
theorem transferUnitary_def {R₁ L₁ R₂ L₂ : ι → H}
    (h₁ : IsBiorthogonalPair R₁ L₁) (h₂ : IsBiorthogonalPair R₂ L₂) (hnorm : ∀ n, ‖R₁ n‖ = ‖R₂ n‖) :
    (transferUnitary h₁ h₂ hnorm :
      MetricAmended (basisIndepMetric R₁ L₁) (isStrictlyPositive_basisIndepMetric h₁) →
        MetricAmended (basisIndepMetric R₂ L₂) (isStrictlyPositive_basisIndepMetric h₂)) =
      fun u ↦ ⟨transferEquiv h₁ h₂ u.val⟩ := by
  ext u; rw [transferUnitary]; simp

/-- Forward evaluation of `transferUnitary`. -/
@[simp, grind =]
theorem transferUnitary_apply {R₁ L₁ R₂ L₂ : ι → H}
    (h₁ : IsBiorthogonalPair R₁ L₁) (h₂ : IsBiorthogonalPair R₂ L₂) (hnorm : ∀ n, ‖R₁ n‖ = ‖R₂ n‖)
    (u : MetricAmended (basisIndepMetric R₁ L₁) (isStrictlyPositive_basisIndepMetric h₁)) :
    transferUnitary h₁ h₂ hnorm u = ⟨transferEquiv h₁ h₂ u.val⟩ :=
  congrFun (transferUnitary_def h₁ h₂ hnorm) u

/-- Inverse evaluation of `transferUnitary`. -/
@[simp, grind =]
theorem transferUnitary_symm_apply {R₁ L₁ R₂ L₂ : ι → H}
    (h₁ : IsBiorthogonalPair R₁ L₁) (h₂ : IsBiorthogonalPair R₂ L₂) (hnorm : ∀ n, ‖R₁ n‖ = ‖R₂ n‖)
    (v : MetricAmended (basisIndepMetric R₂ L₂) (isStrictlyPositive_basisIndepMetric h₂)) :
    (transferUnitary h₁ h₂ hnorm).symm v = ⟨(transferEquiv h₁ h₂).symm v.val⟩ := by
  rw [LinearIsometryEquiv.symm_apply_eq, transferUnitary_apply]; ext; simp

/-- Preservation of the basis-independent inner product under `transferEquiv`. -/
theorem inner_basisIndepMetric_transferEquiv {R₁ L₁ R₂ L₂ : ι → H}
    (h₁ : IsBiorthogonalPair R₁ L₁) (h₂ : IsBiorthogonalPair R₂ L₂) (hnorm : ∀ n, ‖R₁ n‖ = ‖R₂ n‖)
    (α β : H) :
    ⟪transferEquiv h₁ h₂ α, basisIndepMetric R₂ L₂ (transferEquiv h₁ h₂ β)⟫_ℂ =
      ⟪α, basisIndepMetric R₁ L₁ β⟫_ℂ := by
  rw [basisIndepMetric_eq_pullbackMetric h₁ h₂ hnorm, InnerProductSpace.inner_pullbackMetric_apply]

/-- Transfer of state expansions `α = ∑ n, c n • R₁ n` preserves expansion coefficients and
metric inner products (`main-IOP.tex`, lines 403–411). -/
theorem transferEquiv_expansion_preserves_probs {R₁ L₁ R₂ L₂ : ι → H}
    (h₁ : IsBiorthogonalPair R₁ L₁) (h₂ : IsBiorthogonalPair R₂ L₂) (hnorm : ∀ n, ‖R₁ n‖ = ‖R₂ n‖)
    {c : ι → ℂ} {α : H} (hα : α = ∑ n, c n • R₁ n) (β : H) :
    transferEquiv h₁ h₂ α = ∑ n, c n • R₂ n ∧
      ⟪α, basisIndepMetric R₁ L₁ β⟫_ℂ =
        ⟪transferEquiv h₁ h₂ α, basisIndepMetric R₂ L₂ (transferEquiv h₁ h₂ β)⟫_ℂ :=
  ⟨hα ▸ transferEquiv_sum_smul h₁ h₂ c,
    (inner_basisIndepMetric_transferEquiv h₁ h₂ hnorm α β).symm⟩

/-- For unit-normalized right eigenvectors, the energy probability `|c n|^2` of an eigenstate
measurement is preserved identically under `transferEquiv`. -/
theorem energyProb_transferEquiv_eq {R₁ L₁ R₂ L₂ : ι → H}
    (h₁ : IsBiorthogonalPair R₁ L₁) (h₂ : IsBiorthogonalPair R₂ L₂)
    (h₁_norm : ∀ n, ‖R₁ n‖ = 1) (h₂_norm : ∀ n, ‖R₂ n‖ = 1)
    {c : ι → ℂ} {α : H} (hα : α = ∑ n, c n • R₁ n) (n : ι) :
    Complex.normSq ⟪R₂ n, basisIndepMetric R₂ L₂ (transferEquiv h₁ h₂ α)⟫_ℂ =
        Complex.normSq (c n) ∧
      Complex.normSq ⟪R₁ n, basisIndepMetric R₁ L₁ α⟫_ℂ = Complex.normSq (c n) := by
  classical
  have h1 : ⟪R₁ n, basisIndepMetric R₁ L₁ α⟫_ℂ = c n := by
    rw [hα, map_sum, inner_sum]
    simp_rw [map_smul, inner_smul_right]
    refine (Finset.sum_eq_single n (fun m _ hmn ↦ ?_)
      (fun hn ↦ (hn (Finset.mem_univ n)).elim)).trans ?_
    · rw [inner_right_basisIndepMetric_ne h₁ hmn.symm, mul_zero]
    · rw [inner_right_basisIndepMetric_self h₁, h₁_norm n]; norm_num
  have h2 : ⟪R₂ n, basisIndepMetric R₂ L₂ (transferEquiv h₁ h₂ α)⟫_ℂ = c n := by
    rw [← transferEquiv_apply_right h₁ h₂ n, inner_basisIndepMetric_transferEquiv h₁ h₂
      (fun k ↦ (h₁_norm k).trans (h₂_norm k).symm), h1]
  rw [h1, h2]; exact ⟨rfl, rfl⟩

end MetricAndUnitary

section TransferConj

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Operator conjugation `Q ↦ \mathcal{T} Q \mathcal{T}^{-1}` (`main-IOP.tex`, line 417). -/
noncomputable def transferConj {R₁ L₁ R₂ L₂ : ι → H}
    (h₁ : IsBiorthogonalPair R₁ L₁) (h₂ : IsBiorthogonalPair R₂ L₂) (Q : H →L[ℂ] H) : H →L[ℂ] H :=
  (transferEquiv h₁ h₂ : H →L[ℂ] H).comp (Q.comp ((transferEquiv h₁ h₂).symm : H →L[ℂ] H))

/-- Definitional equation for `transferConj`. -/
theorem transferConj_def {R₁ L₁ R₂ L₂ : ι → H}
    (h₁ : IsBiorthogonalPair R₁ L₁) (h₂ : IsBiorthogonalPair R₂ L₂) (Q : H →L[ℂ] H) :
    transferConj h₁ h₂ Q =
      (transferEquiv h₁ h₂ : H →L[ℂ] H).comp (Q.comp ((transferEquiv h₁ h₂).symm : H →L[ℂ] H)) := by
  rw [transferConj]

/-- Pointwise evaluation of `transferConj`. -/
@[simp, grind =]
theorem transferConj_apply {R₁ L₁ R₂ L₂ : ι → H}
    (h₁ : IsBiorthogonalPair R₁ L₁) (h₂ : IsBiorthogonalPair R₂ L₂) (Q : H →L[ℂ] H) (x : H) :
    transferConj h₁ h₂ Q x = transferEquiv h₁ h₂ (Q ((transferEquiv h₁ h₂).symm x)) := by
  rw [transferConj_def]; rfl

/-- Conjugation intertwines `transferEquiv`:
`transferConj h₁ h₂ Q (transferEquiv h₁ h₂ x) = transferEquiv h₁ h₂ (Q x)`. -/
theorem transferConj_apply_transferEquiv {R₁ L₁ R₂ L₂ : ι → H}
    (h₁ : IsBiorthogonalPair R₁ L₁) (h₂ : IsBiorthogonalPair R₂ L₂) (Q : H →L[ℂ] H) (x : H) :
    transferConj h₁ h₂ Q (transferEquiv h₁ h₂ x) = transferEquiv h₁ h₂ (Q x) := by
  simp

/-- `transferConj` preserves the identity operator. -/
@[simp]
theorem transferConj_id {R₁ L₁ R₂ L₂ : ι → H}
    (h₁ : IsBiorthogonalPair R₁ L₁) (h₂ : IsBiorthogonalPair R₂ L₂) :
    transferConj h₁ h₂ (ContinuousLinearMap.id ℂ H) = ContinuousLinearMap.id ℂ H := by
  ext x; simp

/-- `transferConj` preserves operator composition. -/
@[simp]
theorem transferConj_comp {R₁ L₁ R₂ L₂ : ι → H}
    (h₁ : IsBiorthogonalPair R₁ L₁) (h₂ : IsBiorthogonalPair R₂ L₂) (P Q : H →L[ℂ] H) :
    transferConj h₁ h₂ (P.comp Q) = (transferConj h₁ h₂ P).comp (transferConj h₁ h₂ Q) := by
  ext x; simp

/-- Eigenvalue and eigenvector correspondence under `transferConj` (`main-IOP.tex`, line 426). -/
theorem hasEigenvalue_transferConj_iff {R₁ L₁ R₂ L₂ : ι → H}
    (h₁ : IsBiorthogonalPair R₁ L₁) (h₂ : IsBiorthogonalPair R₂ L₂)
    (Q : H →L[ℂ] H) (v : H) (μ : ℂ) :
    (transferConj h₁ h₂ Q) (transferEquiv h₁ h₂ v) = μ • (transferEquiv h₁ h₂ v) ↔ Q v = μ • v := by
  rw [transferConj_apply_transferEquiv, ← map_smul]
  exact (transferEquiv h₁ h₂).injective.eq_iff

/-- Intertwining of Hamiltonians sharing spectrum `E`: `\mathcal{T} H_1 \mathcal{T}^{-1} = H_2`
(`main-IOP.tex`, line 438). -/
theorem transferConj_hamiltonian [Finite ι] {R₁ L₁ R₂ L₂ : ι → H}
    (h₁ : IsBiorthogonalPair R₁ L₁) (h₂ : IsBiorthogonalPair R₂ L₂)
    (H₁ H₂ : H →L[ℂ] H) {E : ι → ℂ}
    (hH₁ : ∀ n, H₁ (R₁ n) = E n • R₁ n) (hH₂ : ∀ n, H₂ (R₂ n) = E n • R₂ n) :
    transferConj h₁ h₂ H₁ = H₂ := by
  refine h₂.clm_ext_right fun n ↦ ?_
  rw [transferConj_apply, transferEquiv_symm_apply_right, hH₁ n, map_smul,
    transferEquiv_apply_right, hH₂ n]

end TransferConj

section MetricTransfer

variable {H ι : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] [CompleteSpace H]

/-- Preservation of `G`-self-adjoint observables under `transferConj`
(`main-IOP.tex`, Eqs. 421–425). -/
theorem isMetricSelfAdjoint_transferConj_iff {R₁ L₁ R₂ L₂ : ι → H}
    (h₁ : IsBiorthogonalPair R₁ L₁) (h₂ : IsBiorthogonalPair R₂ L₂) (hnorm : ∀ n, ‖R₁ n‖ = ‖R₂ n‖)
    (Q : H →L[ℂ] H) :
    IsMetricSelfAdjoint (basisIndepMetric R₂ L₂) (transferConj h₁ h₂ Q) ↔
      IsMetricSelfAdjoint (basisIndepMetric R₁ L₁) Q := by
  have hiff : ∀ (G Q' : H →L[ℂ] H),
      IsMetricSelfAdjoint G Q' ↔ ∀ x y : H, ⟪x, G (Q' y)⟫_ℂ = ⟪Q' x, G y⟫_ℂ := fun G Q' ↦ by
    rw [isMetricSelfAdjoint_iff]
    refine ⟨fun h x y ↦ ?_, fun h ↦ ?_⟩
    · rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.comp_apply, h]
    · ext y; refine ext_inner_left ℂ fun x ↦ ?_
      change ⟪x, G (Q' y)⟫_ℂ = ⟪x, Q'.adjoint (G y)⟫_ℂ
      rw [ContinuousLinearMap.adjoint_inner_right, h x y]
  rw [hiff, hiff]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · simpa only [transferConj_apply_transferEquiv,
      inner_basisIndepMetric_transferEquiv h₁ h₂ hnorm] using
        h (transferEquiv h₁ h₂ x) (transferEquiv h₁ h₂ y)
  · obtain ⟨x', rfl⟩ := (transferEquiv h₁ h₂).surjective x
    obtain ⟨y', rfl⟩ := (transferEquiv h₁ h₂).surjective y
    simpa only [transferConj_apply_transferEquiv,
      inner_basisIndepMetric_transferEquiv h₁ h₂ hnorm] using h x' y'

/-- Preservation of metric expectation values under `transferEquiv` and `transferConj`
(`main-IOP.tex`, Eq. 429). -/
theorem metricExpectation_transferConj {R₁ L₁ R₂ L₂ : ι → H}
    (h₁ : IsBiorthogonalPair R₁ L₁) (h₂ : IsBiorthogonalPair R₂ L₂) (hnorm : ∀ n, ‖R₁ n‖ = ‖R₂ n‖)
    (α : H) (Q : H →L[ℂ] H) :
    metricExpectation (basisIndepMetric R₂ L₂) (transferEquiv h₁ h₂ α) (transferConj h₁ h₂ Q) =
      metricExpectation (basisIndepMetric R₁ L₁) α Q := by
  rw [metricExpectation_def, metricExpectation_def, transferConj_apply_transferEquiv,
    inner_basisIndepMetric_transferEquiv h₁ h₂ hnorm,
    inner_basisIndepMetric_transferEquiv h₁ h₂ hnorm]

end MetricTransfer

end StateTransfer

section PositionVectors

/-- Expansion of a standard lattice position vector `e_k = EuclideanSpace.single k 1` in the
right eigenbasis `R`. -/
theorem posVec_expansion {N : ℕ} {R L : Fin N → EuclideanSpace ℂ (Fin N)}
    (h : IsBiorthogonalPair R L) (k : Fin N) :
    ∑ n, (⟪L n, EuclideanSpace.single k (1 : ℂ)⟫_ℂ / ⟪L n, R n⟫_ℂ) • R n =
      EuclideanSpace.single k (1 : ℂ) :=
  h.sum_expansion (EuclideanSpace.single k (1 : ℂ))

/-- General matrix-element expansion of `weightedGramOperator L g` in biorthogonal coordinates. -/
theorem inner_weightedGramOperator_expansion {H ι : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {R L : ι → H} (h : IsBiorthogonalPair R L) (g : ι → ℂ) (x y : H) :
    ⟪x, weightedGramOperator L g y⟫_ℂ =
      ∑ n, g n * starRingEnd ℂ (⟪L n, x⟫_ℂ / ⟪L n, R n⟫_ℂ) *
        (⟪L n, y⟫_ℂ / ⟪L n, R n⟫_ℂ) * (Complex.normSq ⟪L n, R n⟫_ℂ : ℂ) := by
  rw [inner_weightedGramOperator_right]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hne : ⟪L n, R n⟫_ℂ ≠ 0 := h.inner_self_ne_zero n
  have hns : (Complex.normSq ⟪L n, R n⟫_ℂ : ℂ) = starRingEnd ℂ ⟪L n, R n⟫_ℂ * ⟪L n, R n⟫_ℂ :=
    Complex.normSq_eq_conj_mul_self
  have hconj : ⟪x, L n⟫_ℂ = starRingEnd ℂ ⟪L n, x⟫_ℂ := (inner_conj_symm _ _).symm
  rw [map_div₀, hns, hconj]
  have hstar_ne : starRingEnd ℂ ⟪L n, R n⟫_ℂ ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hne
  field_simp

/-- Matrix element `\langle e_k | G | e_l \rangle` of `weightedGramOperator L g` expanded in
position-vector coordinates `c k n = ⟪L n, e_k⟫_ℂ / ⟪L n, R n⟫_ℂ`. -/
theorem inner_single_weightedGramOperator {N : ℕ} {R L : Fin N → EuclideanSpace ℂ (Fin N)}
    (h : IsBiorthogonalPair R L) (g : Fin N → ℂ) (k l : Fin N) :
    ⟪EuclideanSpace.single k (1 : ℂ),
        weightedGramOperator L g (EuclideanSpace.single l (1 : ℂ))⟫_ℂ =
      ∑ n, g n * starRingEnd ℂ (⟪L n, EuclideanSpace.single k (1 : ℂ)⟫_ℂ / ⟪L n, R n⟫_ℂ) *
        (⟪L n, EuclideanSpace.single l (1 : ℂ)⟫_ℂ / ⟪L n, R n⟫_ℂ) *
        (Complex.normSq ⟪L n, R n⟫_ℂ : ℂ) :=
  inner_weightedGramOperator_expansion h g _ _

/-- Diagonal norm expansion `\langle e_k | G | e_k \rangle = \sum_n g_n |c_{kn} \langle L_n |
R_n \rangle|^2`. -/
theorem inner_single_weightedGramOperator_self {N : ℕ} {R L : Fin N → EuclideanSpace ℂ (Fin N)}
    (h : IsBiorthogonalPair R L) (g : Fin N → ℂ) (k : Fin N) :
    ⟪EuclideanSpace.single k (1 : ℂ),
        weightedGramOperator L g (EuclideanSpace.single k (1 : ℂ))⟫_ℂ =
      ∑ n, g n * (Complex.normSq
        ((⟪L n, EuclideanSpace.single k (1 : ℂ)⟫_ℂ / ⟪L n, R n⟫_ℂ) * ⟪L n, R n⟫_ℂ) : ℂ) := by
  rw [inner_single_weightedGramOperator h g k k]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Complex.normSq_mul, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_conj_mul_self]
  ring

private lemma inner_single_weightedGramOperator_ofReal_eq {N : ℕ}
    {R L : Fin N → EuclideanSpace ℂ (Fin N)} (h : IsBiorthogonalPair R L)
    (g : Fin N → ℝ) (k : Fin N) :
    ⟪EuclideanSpace.single k (1 : ℂ),
        weightedGramOperator L (Complex.ofReal ∘ g) (EuclideanSpace.single k (1 : ℂ))⟫_ℂ =
      (((Matrix.of fun k n ↦
        Complex.normSq ⟪L n, EuclideanSpace.single k (1 : ℂ)⟫_ℂ) *ᵥ g) k : ℂ) := by
  rw [inner_single_weightedGramOperator_self h (Complex.ofReal ∘ g) k, Matrix.mulVec, dotProduct,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Function.comp_apply, div_mul_cancel₀ _ (h.inner_self_ne_zero n), Matrix.of_apply,
    Complex.ofReal_mul, mul_comm]

/-- Matrix characterization of the diagonal norm-preservation system (`\label{eq:normpres}`,
`main-IOP.tex:463-467`): equality of all position norms holds iff `M *ᵥ g₂ = d₁`. -/
theorem normPres_eq_mulVec {N : ℕ} {R₁ L₁ R₂ L₂ : Fin N → EuclideanSpace ℂ (Fin N)}
    (h₁ : IsBiorthogonalPair R₁ L₁) (h₂ : IsBiorthogonalPair R₂ L₂) (g₁ g₂ : Fin N → ℝ) :
    (∀ k : Fin N,
      ⟪EuclideanSpace.single k (1 : ℂ),
        weightedGramOperator L₂ (Complex.ofReal ∘ g₂) (EuclideanSpace.single k (1 : ℂ))⟫_ℂ =
      ⟪EuclideanSpace.single k (1 : ℂ),
        weightedGramOperator L₁ (Complex.ofReal ∘ g₁) (EuclideanSpace.single k (1 : ℂ))⟫_ℂ) ↔
    (Matrix.of fun k n ↦
        Complex.normSq ⟪L₂ n, EuclideanSpace.single k (1 : ℂ)⟫_ℂ) *ᵥ g₂ =
      fun k ↦
        (⟪EuclideanSpace.single k (1 : ℂ),
          weightedGramOperator L₁ (Complex.ofReal ∘ g₁)
            (EuclideanSpace.single k (1 : ℂ))⟫_ℂ).re := by
  constructor
  · intro hk; ext k
    have hre := congrArg Complex.re (hk k)
    rw [inner_single_weightedGramOperator_ofReal_eq h₂ g₂ k, Complex.ofReal_re] at hre
    exact hre
  · intro hmul k
    rw [inner_single_weightedGramOperator_ofReal_eq h₂ g₂ k, congrFun hmul k,
      inner_single_weightedGramOperator_ofReal_eq h₁ g₁ k, Complex.ofReal_re]

/-- Sufficient invertibility and positive-cone criterion for diagonal norm preservation
(`main-IOP.tex:463-467`): when `IsUnit M.det` and `∀ n, 0 < (M⁻¹ *ᵥ d₁) n`, there exists a
unique `g₂ : Fin N → ℝ` with `∀ n, 0 < g₂ n`, `IsStrictlyPositive (weightedGramOperator L₂ ...)`,
and `⟪e_k, G₂ e_k⟫_ℂ = ⟪e_k, G₁ e_k⟫_ℂ` for all `k`. -/
theorem exists_pos_weightedGram_preserving_diagonal_of_isUnit {N : ℕ}
    {R₂ L₂ : Fin N → EuclideanSpace ℂ (Fin N)} (h₂ : IsBiorthogonalPair R₂ L₂)
    (G₁ : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))
    (hG₁ : ∀ k : Fin N,
      (⟪EuclideanSpace.single k (1 : ℂ), G₁ (EuclideanSpace.single k (1 : ℂ))⟫_ℂ).im = 0)
    (hdet : IsUnit
      (Matrix.of fun k n : Fin N ↦
        Complex.normSq ⟪L₂ n, EuclideanSpace.single k (1 : ℂ)⟫_ℂ).det)
    (hpos : ∀ n : Fin N,
      0 < ((Matrix.of fun k n : Fin N ↦
        Complex.normSq ⟪L₂ n, EuclideanSpace.single k (1 : ℂ)⟫_ℂ)⁻¹ *ᵥ fun k : Fin N ↦
          (⟪EuclideanSpace.single k (1 : ℂ), G₁ (EuclideanSpace.single k (1 : ℂ))⟫_ℂ).re) n) :
    ∃! g₂ : Fin N → ℝ,
      (∀ n : Fin N, 0 < g₂ n) ∧
      IsStrictlyPositive (weightedGramOperator L₂ (Complex.ofReal ∘ g₂)) ∧
      (∀ k : Fin N,
        ⟪EuclideanSpace.single k (1 : ℂ),
          weightedGramOperator L₂ (Complex.ofReal ∘ g₂) (EuclideanSpace.single k (1 : ℂ))⟫_ℂ =
        ⟪EuclideanSpace.single k (1 : ℂ), G₁ (EuclideanSpace.single k (1 : ℂ))⟫_ℂ) := by
  let M : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun k n : Fin N ↦ Complex.normSq ⟪L₂ n, EuclideanSpace.single k (1 : ℂ)⟫_ℂ
  let d₁ : Fin N → ℝ :=
    fun k ↦ (⟪EuclideanSpace.single k (1 : ℂ), G₁ (EuclideanSpace.single k (1 : ℂ))⟫_ℂ).re
  refine ⟨M⁻¹ *ᵥ d₁, ⟨hpos, ?_, ?_⟩, ?_⟩
  · exact isStrictlyPositive_weightedGramOperator h₂.span_left_eq_top fun n ↦
      ⟨Complex.ofReal_im _, by rw [Function.comp_apply, Complex.ofReal_re]; exact hpos n⟩
  · intro k
    have hmul : M *ᵥ (M⁻¹ *ᵥ d₁) = d₁ := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
    rw [inner_single_weightedGramOperator_ofReal_eq h₂ (M⁻¹ *ᵥ d₁) k, congrFun hmul k]
    exact Complex.ext rfl (hG₁ k).symm
  · rintro g₂ ⟨_, _, hg₂⟩
    have hmul : M *ᵥ g₂ = d₁ := by
      ext k; have hre := congrArg Complex.re (hg₂ k)
      rw [inner_single_weightedGramOperator_ofReal_eq h₂ g₂ k, Complex.ofReal_re] at hre
      exact hre
    calc g₂ = (1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ g₂ := (Matrix.one_mulVec g₂).symm
      _ = (M⁻¹ * M) *ᵥ g₂ := by rw [Matrix.nonsing_inv_mul M hdet]
      _ = M⁻¹ *ᵥ (M *ᵥ g₂) := (Matrix.mulVec_mulVec g₂ M⁻¹ M).symm
      _ = M⁻¹ *ᵥ d₁ := by rw [hmul]

/-- Expansion of any vector `x : EuclideanSpace ℂ (Fin N)` in the standard lattice basis. -/
theorem single_sum_repr {N : ℕ} (x : EuclideanSpace ℂ (Fin N)) :
    ∑ k : Fin N, x k • EuclideanSpace.single k (1 : ℂ) = x := by
  ext j; simp [Pi.single_apply]

private lemma isBiorthogonalPair_single (N : ℕ) :
    IsBiorthogonalPair
      (fun k : Fin N ↦ EuclideanSpace.single k (1 : ℂ))
      (fun k : Fin N ↦ EuclideanSpace.single k (1 : ℂ)) := by
  refine IsBiorthogonalPair.of_isBiorthogonal
    (EuclideanSpace.orthonormal_single.isBiorthogonal_self) ?_
  refine Submodule.eq_top_iff'.mpr fun x ↦ ?_
  rw [← single_sum_repr x]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- Two bounded operators on `EuclideanSpace ℂ (Fin N)` agree on all position-basis matrix
elements `\langle e_k | G | e_l \rangle` if and only if they are equal. -/
theorem eq_inner_single_weightedGram_iff_eq {N : ℕ}
    (G₁ G₂ : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) :
    (∀ k l : Fin N,
      ⟪EuclideanSpace.single k (1 : ℂ), G₁ (EuclideanSpace.single l (1 : ℂ))⟫_ℂ =
        ⟪EuclideanSpace.single k (1 : ℂ), G₂ (EuclideanSpace.single l (1 : ℂ))⟫_ℂ) ↔
      G₁ = G₂ :=
  ⟨fun hkl ↦ (isBiorthogonalPair_single N).clm_ext_inner_right hkl, fun heq _ _ ↦ by rw [heq]⟩

/-- Right eigenvectors `R` are mutually orthogonal under every `weightedGramOperator L g`. -/
theorem inner_right_weightedGramOperator_right_ne {H ι : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {R L : ι → H}
    (h : IsBiorthogonalPair R L) (g : ι → ℂ) {m n : ι} (hmn : m ≠ n) :
    ⟪R m, weightedGramOperator L g (R n)⟫_ℂ = 0 := by
  rw [inner_weightedGramOperator_right]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hkn : k = n
  · subst hkn
    rw [show ⟪R m, L k⟫_ℂ = 0 from by rw [← inner_conj_symm, h.inner_ne hmn.symm, map_zero],
      mul_zero, zero_mul]
  · rw [h.inner_ne hkn, mul_zero]

/-- General overlap obstruction (`main-IOP.tex`, lines 467–468): whenever `R₂` is not
`G₁`-orthogonal (`∃ m ≠ n, ⟪R₂ m, G₁ (R₂ n)⟫_ℂ ≠ 0`), no constants `g₂ : Fin N → ℂ` can
preserve all position-basis inner products `⟪e_k, G_2 e_l⟫_ℂ = ⟪e_k, G_1 e_l⟫_ℂ`. -/
theorem no_weightedGram_preserving_all_inner_of_not_orthogonal {N : ℕ}
    {R₂ L₂ : Fin N → EuclideanSpace ℂ (Fin N)} (h₂ : IsBiorthogonalPair R₂ L₂)
    (G₁ : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))
    (hnot : ∃ m n : Fin N, m ≠ n ∧ ⟪R₂ m, G₁ (R₂ n)⟫_ℂ ≠ 0) :
    ¬ ∃ g₂ : Fin N → ℂ, ∀ k l : Fin N,
      ⟪EuclideanSpace.single k (1 : ℂ),
        weightedGramOperator L₂ g₂ (EuclideanSpace.single l (1 : ℂ))⟫_ℂ =
      ⟪EuclideanSpace.single k (1 : ℂ), G₁ (EuclideanSpace.single l (1 : ℂ))⟫_ℂ := by
  rintro ⟨g₂, hg₂⟩
  have hG : weightedGramOperator L₂ g₂ = G₁ :=
    (eq_inner_single_weightedGram_iff_eq (weightedGramOperator L₂ g₂) G₁).mp hg₂
  obtain ⟨m, n, hmn, hne⟩ := hnot
  exact hne (hG ▸ inner_right_weightedGramOperator_right_ne h₂ g₂ hmn)

private noncomputable def posWitnessR₂ : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
  ![!₂[(1 : ℂ), 0], !₂[(1 : ℂ), 1]]

private noncomputable def posWitnessL₂ : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
  ![!₂[(1 : ℂ), -1], !₂[(0 : ℂ), 1]]

private lemma posWitness₂_isBiorthogonalPair : IsBiorthogonalPair posWitnessR₂ posWitnessL₂ := by
  rw [isBiorthogonalPair_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;>
      simp_all [posWitnessR₂, posWitnessL₂, EuclideanSpace.inner_toLp_toLp, dotProduct,
        Fin.sum_univ_two]
  · fin_cases i <;>
      simp [posWitnessR₂, posWitnessL₂, EuclideanSpace.inner_toLp_toLp, dotProduct,
        Fin.sum_univ_two]
  · refine Submodule.eq_top_iff'.mpr fun x ↦ ?_
    rw [show x = (x 0 - x 1) • posWitnessR₂ 0 + x 1 • posWitnessR₂ 1 from by
      ext j; fin_cases j <;> simp [posWitnessR₂]]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

/-- Explicit `2 × 2` witness confirming Section 3.4 (`main-IOP.tex`, line 467): diagonal position
norms CAN be preserved by strictly positive weights `g₂`, yet off-diagonal overlaps fail (and no
weights `g : Fin 2 → ℂ` preserve all matrix elements). -/
theorem exists_pos_weightedGram_preserving_diagonal_and_not_off_diagonal :
    ∃ (R₁ L₁ R₂ L₂ : Fin 2 → EuclideanSpace ℂ (Fin 2)) (g₁ g₂ : Fin 2 → ℂ),
      IsBiorthogonalPair R₁ L₁ ∧ IsBiorthogonalPair R₂ L₂ ∧
      (∀ n, (g₁ n).im = 0 ∧ 0 < (g₁ n).re) ∧ (∀ n, (g₂ n).im = 0 ∧ 0 < (g₂ n).re) ∧
      IsStrictlyPositive (weightedGramOperator L₁ g₁) ∧
      IsStrictlyPositive (weightedGramOperator L₂ g₂) ∧
      (∀ k : Fin 2,
        ⟪EuclideanSpace.single k (1 : ℂ),
          weightedGramOperator L₂ g₂ (EuclideanSpace.single k (1 : ℂ))⟫_ℂ =
        ⟪EuclideanSpace.single k (1 : ℂ),
          weightedGramOperator L₁ g₁ (EuclideanSpace.single k (1 : ℂ))⟫_ℂ) ∧
      ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℂ),
          weightedGramOperator L₂ g₂ (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))⟫_ℂ ≠
        ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℂ),
          weightedGramOperator L₁ g₁ (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))⟫_ℂ ∧
      ¬ ∃ g : Fin 2 → ℂ, ∀ k l : Fin 2,
        ⟪EuclideanSpace.single k (1 : ℂ),
          weightedGramOperator L₂ g (EuclideanSpace.single l (1 : ℂ))⟫_ℂ =
        ⟪EuclideanSpace.single k (1 : ℂ),
          weightedGramOperator L₁ g₁ (EuclideanSpace.single l (1 : ℂ))⟫_ℂ := by
  let R₁ : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun k ↦ EuclideanSpace.single k (1 : ℂ)
  let g₁ : Fin 2 → ℂ := ![1, 2]
  let g₂ : Fin 2 → ℂ := ![1, 1]
  have h₁ : IsBiorthogonalPair R₁ R₁ := isBiorthogonalPair_single 2
  have h₂ : IsBiorthogonalPair posWitnessR₂ posWitnessL₂ := posWitness₂_isBiorthogonalPair
  have hg₁ : ∀ n, (g₁ n).im = 0 ∧ 0 < (g₁ n).re := fun n ↦ by fin_cases n <;> norm_num [g₁]
  have hg₂ : ∀ n, (g₂ n).im = 0 ∧ 0 < (g₂ n).re := fun n ↦ by fin_cases n <;> norm_num [g₂]
  have hsp₁ : IsStrictlyPositive (weightedGramOperator R₁ g₁) :=
    isStrictlyPositive_weightedGramOperator h₁.span_left_eq_top hg₁
  have hsp₂ : IsStrictlyPositive (weightedGramOperator posWitnessL₂ g₂) :=
    isStrictlyPositive_weightedGramOperator h₂.span_left_eq_top hg₂
  have hdiag : ∀ k : Fin 2,
      ⟪EuclideanSpace.single k (1 : ℂ),
        weightedGramOperator posWitnessL₂ g₂ (EuclideanSpace.single k (1 : ℂ))⟫_ℂ =
      ⟪EuclideanSpace.single k (1 : ℂ),
        weightedGramOperator R₁ g₁ (EuclideanSpace.single k (1 : ℂ))⟫_ℂ := fun k ↦ by
    rw [inner_weightedGramOperator_right, inner_weightedGramOperator_right]
    fin_cases k
    · simp [R₁, posWitnessL₂, g₁, g₂, Fin.sum_univ_two, EuclideanSpace.inner_single_left,
        EuclideanSpace.inner_single_right, PiLp.single_apply]
    · simp [R₁, posWitnessL₂, g₁, g₂, Fin.sum_univ_two, EuclideanSpace.inner_single_left,
        EuclideanSpace.inner_single_right, PiLp.single_apply]
      norm_num
  have hoff :
      ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℂ),
        weightedGramOperator posWitnessL₂ g₂ (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))⟫_ℂ ≠
      ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℂ),
        weightedGramOperator R₁ g₁ (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))⟫_ℂ := by
    rw [inner_weightedGramOperator_right, inner_weightedGramOperator_right]
    simp [R₁, posWitnessL₂, g₁, g₂, Fin.sum_univ_two, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_right, PiLp.single_apply]
  have hno : ¬ ∃ g : Fin 2 → ℂ, ∀ k l : Fin 2,
      ⟪EuclideanSpace.single k (1 : ℂ),
        weightedGramOperator posWitnessL₂ g (EuclideanSpace.single l (1 : ℂ))⟫_ℂ =
      ⟪EuclideanSpace.single k (1 : ℂ),
        weightedGramOperator R₁ g₁ (EuclideanSpace.single l (1 : ℂ))⟫_ℂ := by
    refine no_weightedGram_preserving_all_inner_of_not_orthogonal h₂
      (weightedGramOperator R₁ g₁) ⟨0, 1, by decide, ?_⟩
    rw [inner_weightedGramOperator_right]
    simp [R₁, posWitnessR₂, g₁, Fin.sum_univ_two, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_right]
  exact ⟨R₁, R₁, posWitnessR₂, posWitnessL₂, g₁, g₂, h₁, h₂, hg₁, hg₂, hsp₁, hsp₂, hdiag, hoff,
    hno⟩

/-- Sharp `2 × 2` counterexamples refining the unqualified solvability claim in Section 3.4
(`main-IOP.tex`, line 467): (a) Hermitian Pauli-X (`±1`) gives singular `Ma` and NO solution `g₂`;
(b) non-Hermitian `posWitnessR₂, posWitnessL₂` (`[[0, 1], [0, 1]]`) with `g₁ = ![3, 1]` gives
invertible `Mb` (`det = 1`) yet forces `g₂ 0 = 3`, `g₂ 1 = -2` (not strictly positive). -/
theorem erratum_L467_norm_pres_counterexample :
    let e : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun k ↦ EuclideanSpace.single k (1 : ℂ)
    let s : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    let R₂a : Fin 2 → EuclideanSpace ℂ (Fin 2) := ![!₂[s, s], !₂[s, -s]]
    let H₂a := rankOne ℂ (e 0) (e 1) + rankOne ℂ (e 1) (e 0)
    let G₁a := weightedGramOperator e ![1, 2]
    let Ma : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun k n ↦ Complex.normSq ⟪R₂a n, e k⟫_ℂ
    let R₂b : Fin 2 → EuclideanSpace ℂ (Fin 2) := ![!₂[(1 : ℂ), 0], !₂[(1 : ℂ), 1]]
    let L₂b : Fin 2 → EuclideanSpace ℂ (Fin 2) := ![!₂[(1 : ℂ), -1], !₂[(0 : ℂ), 1]]
    let H₂b := rankOne ℂ (e 0) (e 1) + rankOne ℂ (e 1) (e 1)
    let G₁b := weightedGramOperator e ![3, 1]
    let Mb : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun k n ↦ Complex.normSq ⟪L₂b n, e k⟫_ℂ
    (IsBiorthogonal ℂ R₂a R₂a ∧ IsBiorthogonalPair R₂a R₂a ∧
      IsSelfAdjoint H₂a ∧ H₂a (R₂a 0) = (1 : ℂ) • R₂a 0 ∧ H₂a (R₂a 1) = (-1 : ℂ) • R₂a 1 ∧
      IsStrictlyPositive G₁a ∧ ¬ IsUnit Ma.det ∧
      ¬ ∃ g₂ : Fin 2 → ℂ, ∀ k : Fin 2,
        ⟪e k, weightedGramOperator R₂a g₂ (e k)⟫_ℂ = ⟪e k, G₁a (e k)⟫_ℂ) ∧
    (IsBiorthogonal ℂ L₂b R₂b ∧ IsBiorthogonalPair R₂b L₂b ∧
      H₂b (R₂b 0) = (0 : ℂ) • R₂b 0 ∧ H₂b (R₂b 1) = (1 : ℂ) • R₂b 1 ∧
      H₂b.adjoint (L₂b 0) = (0 : ℂ) • L₂b 0 ∧ H₂b.adjoint (L₂b 1) = (1 : ℂ) • L₂b 1 ∧
      IsStrictlyPositive G₁b ∧ IsUnit Mb.det ∧
      ∀ g₂ : Fin 2 → ℂ,
        (∀ k : Fin 2, ⟪e k, weightedGramOperator L₂b g₂ (e k)⟫_ℂ = ⟪e k, G₁b (e k)⟫_ℂ) →
        g₂ 0 = 3 ∧ g₂ 1 = -2 ∧ (g₂ 1).re < 0 ∧
          ¬ IsStrictlyPositive (weightedGramOperator L₂b g₂)) := by
  intro e s R₂a H₂a G₁a Ma R₂b L₂b H₂b G₁b Mb
  have hs_ne : s ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)))
  have hs_conj : starRingEnd ℂ s = s := Complex.conj_ofReal _
  have hs_sq : s * s = ((2⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have hs_ns : Complex.normSq s = 2⁻¹ := by
    rw [Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have hsp : ∀ g : Fin 2 → ℂ, (∀ n, (g n).im = 0 ∧ 0 < (g n).re) →
      IsStrictlyPositive (weightedGramOperator e g) :=
    fun _ ↦ isStrictlyPositive_weightedGramOperator (isBiorthogonalPair_single 2).span_left_eq_top
  have hdiag_e : ∀ (w : Fin 2 → ℂ) (k : Fin 2), ⟪e k, weightedGramOperator e w (e k)⟫_ℂ = w k :=
    fun w k ↦ by
      rw [inner_weightedGramOperator_right, Fin.sum_univ_two]
      fin_cases k <;> simp [e, EuclideanSpace.inner_single_right]
  have hbio_a : IsBiorthogonal ℂ R₂a R₂a := (isBiorthogonal_iff_ite).mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [R₂a] <;> rw [EuclideanSpace.inner_toLp_toLp] <;>
      simp [dotProduct, Fin.sum_univ_two, hs_conj, hs_sq] <;> norm_num
  have hspan_a : Submodule.span ℂ (Set.range R₂a) = ⊤ := Submodule.eq_top_iff'.mpr fun x ↦ by
    rw [show x = ((x 0 + x 1) / (2 * s)) • R₂a 0 + ((x 0 - x 1) / (2 * s)) • R₂a 1 from by
      ext j; fin_cases j <;> simp [R₂a] <;> field_simp [hs_ne] <;> ring]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have hno_a : ¬ ∃ g₂ : Fin 2 → ℂ, ∀ k : Fin 2,
      ⟪e k, weightedGramOperator R₂a g₂ (e k)⟫_ℂ = ⟪e k, G₁a (e k)⟫_ℂ := by
    rintro ⟨g₂, hg₂⟩
    have hval (k : Fin 2) :
        ⟪e k, weightedGramOperator R₂a g₂ (e k)⟫_ℂ = g₂ 0 * (s * s) + g₂ 1 * (s * s) := by
      rw [inner_weightedGramOperator_right]
      fin_cases k <;> simp [e, R₂a, Fin.sum_univ_two, EuclideanSpace.inner_single_left,
        EuclideanSpace.inner_single_right, hs_conj] <;> ring
    have h12 : (![1, 2] : Fin 2 → ℂ) 0 = (![1, 2] : Fin 2 → ℂ) 1 := by
      rw [← hdiag_e ![1, 2] 0, ← hdiag_e ![1, 2] 1, ← hg₂ 0, ← hg₂ 1, hval 0, hval 1]
    norm_num at h12
  have hbio_b : IsBiorthogonal ℂ L₂b R₂b := (isBiorthogonal_iff_ite).mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [L₂b, R₂b] <;> rw [EuclideanSpace.inner_toLp_toLp] <;>
      simp [dotProduct, Fin.sum_univ_two]
  have hfail_b : ∀ g₂ : Fin 2 → ℂ,
      (∀ k : Fin 2, ⟪e k, weightedGramOperator L₂b g₂ (e k)⟫_ℂ = ⟪e k, G₁b (e k)⟫_ℂ) →
      g₂ 0 = 3 ∧ g₂ 1 = -2 ∧ (g₂ 1).re < 0 ∧
        ¬ IsStrictlyPositive (weightedGramOperator L₂b g₂) := by
    intro g₂ hg₂
    have hL : ⟪e 0, weightedGramOperator L₂b g₂ (e 0)⟫_ℂ = g₂ 0 ∧
        ⟪e 1, weightedGramOperator L₂b g₂ (e 1)⟫_ℂ = g₂ 0 + g₂ 1 := by
      rw [inner_weightedGramOperator_right, inner_weightedGramOperator_right]
      simp [e, L₂b, Fin.sum_univ_two, EuclideanSpace.inner_single_left,
        EuclideanSpace.inner_single_right]
    have hg0 : g₂ 0 = 3 := (hL.1.symm.trans (hg₂ 0)).trans (hdiag_e ![3, 1] 0)
    have h01 : g₂ 0 + g₂ 1 = 1 := (hL.2.symm.trans (hg₂ 1)).trans (hdiag_e ![3, 1] 1)
    have hg1 : g₂ 1 = -2 := by linear_combination h01 - hg0
    refine ⟨hg0, hg1, by rw [hg1]; norm_num, fun hsp₂ ↦ ?_⟩
    have hnn := hsp₂.re_inner_nonneg (R₂b 1)
    have hval : ⟪R₂b 1, weightedGramOperator L₂b g₂ (R₂b 1)⟫_ℂ = -2 := by
      rw [inner_weightedGramOperator_right, Fin.sum_univ_two]
      simp [R₂b, L₂b, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_two, hg1]
    rw [hval] at hnn; norm_num at hnn
  refine ⟨⟨hbio_a, IsBiorthogonalPair.of_isBiorthogonal hbio_a hspan_a, ?_, ?_, ?_, ?_, ?_, hno_a⟩,
    ⟨hbio_b, posWitness₂_isBiorthogonalPair, ?_, ?_, ?_, ?_, ?_, ?_, hfail_b⟩⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff', map_add, adjoint_rankOne, adjoint_rankOne,
      add_comm]
  · ext j; fin_cases j <;> simp [H₂a, R₂a, e, EuclideanSpace.inner_single_left]
  · ext j; fin_cases j <;> simp [H₂a, R₂a, e, EuclideanSpace.inner_single_left]
  · exact hsp _ fun n ↦ by fin_cases n <;> norm_num
  · rw [show Ma.det = 0 from by
      rw [Matrix.det_fin_two]; simp [Ma, R₂a, e, EuclideanSpace.inner_single_right, hs_ns]]
    exact not_isUnit_zero
  · ext j; fin_cases j <;> simp [H₂b, R₂b, e, EuclideanSpace.inner_single_left]
  · ext j; fin_cases j <;> simp [H₂b, R₂b, e, EuclideanSpace.inner_single_left]
  · ext j; fin_cases j <;> simp [H₂b, L₂b, e, adjoint_rankOne, EuclideanSpace.inner_single_left]
  · ext j; fin_cases j <;> simp [H₂b, L₂b, e, adjoint_rankOne, EuclideanSpace.inner_single_left]
  · exact hsp _ fun n ↦ by fin_cases n <;> norm_num
  · rw [show Mb.det = 1 from by
      rw [Matrix.det_fin_two]; simp [Mb, L₂b, e, EuclideanSpace.inner_single_right]]
    exact isUnit_one

end PositionVectors

end Papers.arxiv_2212_06004

end
