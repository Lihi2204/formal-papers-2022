module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Claeys, "A new perspective on the
   fictitious space lemma", arXiv:2207.03865, https://arxiv.org/abs/2207.03865. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.Spectral.RayleighExtremal
public import Papers.arxiv_2207_03865.WeightedPseudoInverse
public import TauCeti.Analysis.Normed.Lp.Diagonal.Positive

import Mathlib.Analysis.PSeries

/-!
# Extremal Rayleigh Principle and the Fictitious Space Lemma

Formalization of Section 3 of Xavier Claeys,
*"A new perspective on the fictitious space lemma"* (`arXiv:2207.03865v1`), covering:

* Extremal spectral characterization (Lemma 3.1):
  `minimax_sInf_spectrum`, `minimax_sSup_spectrum`, `minimax_isLeast_spectrum`, and
  `minimax_isGreatest_spectrum`.
* Scalar-product invariance remark:
  `rayleigh_invariance_isStrictlyPositive_sInf`, `rayleigh_invariance_isStrictlyPositive_sSup`,
  `rayleigh_invariance_linearEquiv_sInf`, `rayleigh_invariance_linearEquiv_sSup`.
* Reformulation via the weighted pseudoinverse (Eq. (7), Eq. (8)), automatic coercivity
  (`isStrictlyPositive_of_fictitious_lower`), and the fictitious space lemma (Lemma 3.2, Eq. (6))
  including optimality equivalence and its un-strengthened `[FiniteDimensional]` specialization.
* Infinite-dimensional counterexample (`counterexample_lemma32_uncoercive_lp`) showing why uniform
  coercivity (`IsStrictlyPositive B`) cannot be omitted when `dim V = ∞`, and joint non-vacuity
  witnesses (`witness_fictitiousSpace_finTwo`, `witness_fictitiousSpace_lp`).

## Main declarations

* Extremal Rayleigh principle (Lemma 3.1):
  `Papers.arxiv_2207_03865.minimax_sInf_spectrum`,
  `Papers.arxiv_2207_03865.minimax_sSup_spectrum`,
  `Papers.arxiv_2207_03865.minimax_isLeast_spectrum`,
  `Papers.arxiv_2207_03865.minimax_isGreatest_spectrum`,
  `Papers.arxiv_2207_03865.rayleigh_invariance_isStrictlyPositive_sInf`,
  `Papers.arxiv_2207_03865.rayleigh_invariance_isStrictlyPositive_sSup`,
  `Papers.arxiv_2207_03865.rayleigh_invariance_linearEquiv_sInf`,
  `Papers.arxiv_2207_03865.rayleigh_invariance_linearEquiv_sSup`.
* Intermediate proof identities (Eq. (7), Eq. (8)):
  `Papers.arxiv_2207_03865.fictitious_lower_iff_weightedPseudoInverse`,
  `Papers.arxiv_2207_03865.fictitious_upper_iff_weightedPseudoInverse`,
  `Papers.arxiv_2207_03865.fictitious_bounds_iff_spectralEstimat2`,
  `Papers.arxiv_2207_03865.isStrictlyPositive_of_fictitious_lower`,
  `Papers.arxiv_2207_03865.re_inner_weightedGram_precond`,
  `Papers.arxiv_2207_03865.weightedGram_comp_precond_eq_adjoint_comp`,
  `Papers.arxiv_2207_03865.selfAdjoint_comp_precond_eq_adjoint_comp`.
* Fictitious space lemma (Lemma 3.2):
  `Papers.arxiv_2207_03865.fictitious_bounds_iff_spectralEstimate`,
  `Papers.arxiv_2207_03865.fictitious_space_lemma`,
  `Papers.arxiv_2207_03865.fictitious_space_lemma_rayleigh_optimal`,
  `Papers.arxiv_2207_03865.fictitious_space_lemma_finiteDimensional`.
* Counterexample & witnesses:
  `Papers.arxiv_2207_03865.counterexample_lemma32_uncoercive_lp`,
  `Papers.arxiv_2207_03865.witness_fictitiousSpace_finTwo`,
  `Papers.arxiv_2207_03865.witness_fictitiousSpace_lp`.

## Source correspondence

* Section 3 (Lemma 3.1, scalar-product invariance, Lemma 3.2, Eq. (6), Eq. (7), Eq. (8)).

## Formalization notes

* Lemma 3.2 requires `IsStrictlyPositive B` (uniform coercivity / bounded invertibility of `B`) in
  infinite dimensions; see `counterexample_lemma32_uncoercive_lp` and
  `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap
open scoped InnerProductSpace InnerProduct lp

namespace Papers.arxiv_2207_03865

section MinimaxAndInvariance

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma rayleighQuotient_eq_re_inner_div {T : H →L[𝕜] H} (x : H) :
    T.rayleighQuotient x = RCLike.re ⟪T x, x⟫_𝕜 / RCLike.re ⟪x, x⟫_𝕜 := by
  rw [rayleighQuotient, reApplyInnerSelf_apply, norm_sq_eq_re_inner (𝕜 := 𝕜), inner_re_symm]

/-- Extremal spectral infimum via Rayleigh quotients:
for self-adjoint `T : H →L[𝕜] H`, `sInf (spectrum ℝ T) = inf_{x ≠ 0} Re ⟪T x, x⟫ / Re ⟪x, x⟫`. -/
theorem minimax_sInf_spectrum [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]
    {T : H →L[𝕜] H} (hT : IsSelfAdjoint T) :
    sInf (spectrum ℝ T) =
      sInf ((fun x : H ↦ RCLike.re ⟪T x, x⟫_𝕜 / RCLike.re ⟪x, x⟫_𝕜) '' ({0} : Set H)ᶜ) := by
  rw [sInf_spectrum_eq_sInf_rayleighQuotient hT]
  exact congrArg sInf (by ext r; simp [rayleighQuotient_eq_re_inner_div])

/-- Extremal spectral supremum via Rayleigh quotients:
for self-adjoint `T : H →L[𝕜] H`, `sSup (spectrum ℝ T) = sup_{x ≠ 0} Re ⟪T x, x⟫ / Re ⟪x, x⟫`. -/
theorem minimax_sSup_spectrum [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]
    {T : H →L[𝕜] H} (hT : IsSelfAdjoint T) :
    sSup (spectrum ℝ T) =
      sSup ((fun x : H ↦ RCLike.re ⟪T x, x⟫_𝕜 / RCLike.re ⟪x, x⟫_𝕜) '' ({0} : Set H)ᶜ) := by
  rw [sSup_spectrum_eq_sSup_rayleighQuotient hT]
  exact congrArg sSup (by ext r; simp [rayleighQuotient_eq_re_inner_div])

/-- On a nontrivial complete Hilbert space, the Rayleigh-quotient infimum is the least element of
`spectrum ℝ T`. -/
theorem minimax_isLeast_spectrum [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]
    [Nontrivial H] {T : H →L[𝕜] H} (hT : IsSelfAdjoint T) :
    IsLeast (spectrum ℝ T)
      (sInf ((fun x : H ↦ RCLike.re ⟪T x, x⟫_𝕜 / RCLike.re ⟪x, x⟫_𝕜) '' ({0} : Set H)ᶜ)) := by
  simpa only [rayleighQuotient_eq_re_inner_div] using isLeast_spectrum_sInf_rayleighQuotient hT

/-- On a nontrivial complete Hilbert space, the Rayleigh-quotient supremum is the greatest element
of `spectrum ℝ T`. -/
theorem minimax_isGreatest_spectrum [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]
    [Nontrivial H] {T : H →L[𝕜] H} (hT : IsSelfAdjoint T) :
    IsGreatest (spectrum ℝ T)
      (sSup ((fun x : H ↦ RCLike.re ⟪T x, x⟫_𝕜 / RCLike.re ⟪x, x⟫_𝕜) '' ({0} : Set H)ᶜ)) := by
  simpa only [rayleighQuotient_eq_re_inner_div] using isGreatest_spectrum_sSup_rayleighQuotient hT

/-- Scalar-product invariance of Rayleigh infima under strictly positive weight operators
`S₁, S₂` for which `T` is self-adjoint (`Sᵢ ∘L T = T.adjoint ∘L Sᵢ`). -/
theorem rayleigh_invariance_isStrictlyPositive_sInf {S₁ S₂ T : H →L[𝕜] H}
    (hS₁ : IsStrictlyPositive S₁) (hS₂ : IsStrictlyPositive S₂)
    (hT₁ : S₁ ∘L T = T.adjoint ∘L S₁) (hT₂ : S₂ ∘L T = T.adjoint ∘L S₂) :
    sInf ((fun x : H ↦ RCLike.re ⟪S₁ (T x), x⟫_𝕜 / RCLike.re ⟪S₁ x, x⟫_𝕜) ''
      ({0} : Set H)ᶜ) =
      sInf ((fun x : H ↦ RCLike.re ⟪S₂ (T x), x⟫_𝕜 / RCLike.re ⟪S₂ x, x⟫_𝕜) ''
        ({0} : Set H)ᶜ) :=
  sInf_weightedRayleighQuotient_eq_of_isStrictlyPositive hS₁ hS₂ hT₁ hT₂

/-- Scalar-product invariance of Rayleigh suprema under strictly positive weight operators
`S₁, S₂` for which `T` is self-adjoint (`Sᵢ ∘L T = T.adjoint ∘L Sᵢ`). -/
theorem rayleigh_invariance_isStrictlyPositive_sSup {S₁ S₂ T : H →L[𝕜] H}
    (hS₁ : IsStrictlyPositive S₁) (hS₂ : IsStrictlyPositive S₂)
    (hT₁ : S₁ ∘L T = T.adjoint ∘L S₁) (hT₂ : S₂ ∘L T = T.adjoint ∘L S₂) :
    sSup ((fun x : H ↦ RCLike.re ⟪S₁ (T x), x⟫_𝕜 / RCLike.re ⟪S₁ x, x⟫_𝕜) ''
      ({0} : Set H)ᶜ) =
      sSup ((fun x : H ↦ RCLike.re ⟪S₂ (T x), x⟫_𝕜 / RCLike.re ⟪S₂ x, x⟫_𝕜) ''
        ({0} : Set H)ᶜ) :=
  sSup_weightedRayleighQuotient_eq_of_isStrictlyPositive hS₁ hS₂ hT₁ hT₂

end MinimaxAndInvariance

section LinearEquivRemark

/-- Scalar-product invariance of Rayleigh infima across two complete Hilbert spaces `H₁, H₂`
intertwined by a `𝕜`-linear bijection `e : H₁ ≃ₗ[𝕜] H₂`. -/
theorem rayleigh_invariance_linearEquiv_sInf {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    (e : H₁ ≃ₗ[𝕜] H₂) {T₁ : H₁ →L[𝕜] H₁} {T₂ : H₂ →L[𝕜] H₂}
    (hT₁ : IsSelfAdjoint T₁) (hT₂ : IsSelfAdjoint T₂)
    (hconj : ∀ x : H₁, e (T₁ x) = T₂ (e x)) :
    sInf ((fun x : H₁ ↦ RCLike.re ⟪T₁ x, x⟫_𝕜 / RCLike.re ⟪x, x⟫_𝕜) '' ({0} : Set H₁)ᶜ) =
      sInf ((fun y : H₂ ↦ RCLike.re ⟪T₂ y, y⟫_𝕜 / RCLike.re ⟪y, y⟫_𝕜) '' ({0} : Set H₂)ᶜ) := by
  have heq := sInf_rayleighQuotient_eq_of_linearEquiv e hT₁ hT₂ hconj
  simpa only [rayleighQuotient_eq_re_inner_div] using heq

/-- Scalar-product invariance of Rayleigh suprema across two complete Hilbert spaces `H₁, H₂`
intertwined by a `𝕜`-linear bijection `e : H₁ ≃ₗ[𝕜] H₂`. -/
theorem rayleigh_invariance_linearEquiv_sSup {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    (e : H₁ ≃ₗ[𝕜] H₂) {T₁ : H₁ →L[𝕜] H₁} {T₂ : H₂ →L[𝕜] H₂}
    (hT₁ : IsSelfAdjoint T₁) (hT₂ : IsSelfAdjoint T₂)
    (hconj : ∀ x : H₁, e (T₁ x) = T₂ (e x)) :
    sSup ((fun x : H₁ ↦ RCLike.re ⟪T₁ x, x⟫_𝕜 / RCLike.re ⟪x, x⟫_𝕜) '' ({0} : Set H₁)ᶜ) =
      sSup ((fun y : H₂ ↦ RCLike.re ⟪T₂ y, y⟫_𝕜 / RCLike.re ⟪y, y⟫_𝕜) '' ({0} : Set H₂)ᶜ) := by
  have heq := sSup_rayleighQuotient_eq_of_linearEquiv e hT₁ hT₂ hconj
  simpa only [rayleighQuotient_eq_re_inner_div] using heq

end LinearEquivRemark

section FictitiousSpaceSection

variable {𝕜 V H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Equivalence between hypothesis (i) of the fictitious space lemma and the lower
weighted-pseudoinverse inequality in `\eqref{SpectralEstimat2}` for `0 ≤ c_lo`. -/
theorem fictitious_lower_iff_weightedPseudoInverse (R : V →L[𝕜] H)
    (hsurj : Function.Surjective R) (A : H →L[𝕜] H) (B : V →L[𝕜] V) (hB : IsStrictlyPositive B)
    {c_lo : ℝ} (hc_lo : 0 ≤ c_lo) :
    (∀ u : H, ∃ v : V, R v = u ∧ c_lo * RCLike.re ⟪B v, v⟫_𝕜 ≤ RCLike.re ⟪A u, u⟫_𝕜) ↔
      ∀ u : H, c_lo * RCLike.re ⟪B (weightedPseudoInverse R hsurj B hB u),
          weightedPseudoInverse R hsurj B hB u⟫_𝕜 ≤
        RCLike.re ⟪A u, u⟫_𝕜 := by
  refine ⟨fun h u ↦ ?_, fun h u ↦ ⟨weightedPseudoInverse R hsurj B hB u,
    apply_weightedPseudoInverse R hsurj B hB u, h u⟩⟩
  obtain ⟨v, hRv, hv⟩ := h u
  have hmin := weightedPseudoInverse_min_re_inner R hsurj B hB hRv
  exact (mul_le_mul_of_nonneg_left hmin hc_lo).trans hv

/-- Equivalence between hypothesis (ii) of the fictitious space lemma and the upper
weighted-pseudoinverse inequality in `\eqref{SpectralEstimat2}` for `0 ≤ c_hi`. -/
theorem fictitious_upper_iff_weightedPseudoInverse (R : V →L[𝕜] H)
    (hsurj : Function.Surjective R) (A : H →L[𝕜] H) (B : V →L[𝕜] V) (hB : IsStrictlyPositive B)
    {c_hi : ℝ} (hc_hi : 0 ≤ c_hi) :
    (∀ v : V, RCLike.re ⟪A (R v), R v⟫_𝕜 ≤ c_hi * RCLike.re ⟪B v, v⟫_𝕜) ↔
      ∀ u : H, RCLike.re ⟪A u, u⟫_𝕜 ≤
        c_hi * RCLike.re ⟪B (weightedPseudoInverse R hsurj B hB u),
          weightedPseudoInverse R hsurj B hB u⟫_𝕜 := by
  refine ⟨fun h u ↦ ?_, fun h v ↦ ?_⟩
  · simpa only [apply_weightedPseudoInverse] using h (weightedPseudoInverse R hsurj B hB u)
  · have hmin := weightedPseudoInverse_min_re_inner R hsurj B hB (x := v) (y := R v) rfl
    exact (h (R v)).trans (mul_le_mul_of_nonneg_left hmin hc_hi)

/-- Combined equivalence between hypotheses (i)–(ii) of the fictitious space lemma and
`\eqref{SpectralEstimat2}` for `0 ≤ c_lo` and `0 ≤ c_hi`. -/
theorem fictitious_bounds_iff_spectralEstimat2 (R : V →L[𝕜] H)
    (hsurj : Function.Surjective R) (A : H →L[𝕜] H) (B : V →L[𝕜] V) (hB : IsStrictlyPositive B)
    {c_lo c_hi : ℝ} (hc_lo : 0 ≤ c_lo) (hc_hi : 0 ≤ c_hi) :
    ((∀ u : H, ∃ v : V, R v = u ∧ c_lo * RCLike.re ⟪B v, v⟫_𝕜 ≤ RCLike.re ⟪A u, u⟫_𝕜) ∧
        ∀ v : V, RCLike.re ⟪A (R v), R v⟫_𝕜 ≤ c_hi * RCLike.re ⟪B v, v⟫_𝕜) ↔
      ∀ u : H, c_lo * RCLike.re ⟪B (weightedPseudoInverse R hsurj B hB u),
            weightedPseudoInverse R hsurj B hB u⟫_𝕜 ≤
          RCLike.re ⟪A u, u⟫_𝕜 ∧
        RCLike.re ⟪A u, u⟫_𝕜 ≤
          c_hi * RCLike.re ⟪B (weightedPseudoInverse R hsurj B hB u),
            weightedPseudoInverse R hsurj B hB u⟫_𝕜 := by
  rw [forall_and, fictitious_lower_iff_weightedPseudoInverse R hsurj A B hB hc_lo,
    fictitious_upper_iff_weightedPseudoInverse R hsurj A B hB hc_hi]

/-- Hypothesis (i) with `0 < c_lo`, surjective `R`, strictly positive `B`, and self-adjoint `A`
automatically forces `A` to be uniformly coercive and strictly positive. -/
theorem isStrictlyPositive_of_fictitious_lower (R : V →L[𝕜] H) (hsurj : Function.Surjective R)
    {A : H →L[𝕜] H} (hA : IsSelfAdjoint A) {B : V →L[𝕜] V} (hB : IsStrictlyPositive B)
    {c_lo : ℝ} (hc_lo : 0 < c_lo)
    (hi : ∀ u : H, ∃ v : V, R v = u ∧ c_lo * RCLike.re ⟪B v, v⟫_𝕜 ≤ RCLike.re ⟪A u, u⟫_𝕜) :
    IsStrictlyPositive A := by
  let := ContinuousLinearMap.realAlgebra (𝕜 := 𝕜) (E := H)
  let := ContinuousLinearMap.realIsScalarTower (𝕜 := 𝕜) (E := H)
  rcases subsingleton_or_nontrivial H with _ | _
  · exact IsStrictlyPositive.iff_of_unital.mpr
      ⟨by rw [Subsingleton.elim A 0], isUnit_of_subsingleton A⟩
  · obtain ⟨u₀, hu₀⟩ := exists_ne (0 : H)
    obtain ⟨v₀, hv₀⟩ := hsurj u₀
    have hR_ne : R ≠ 0 := fun hR0 ↦ hu₀ (by rw [← hv₀, hR0, zero_apply])
    have hR_pos : 0 < ‖R‖ := norm_pos_iff.mpr hR_ne
    obtain ⟨_, cB, hcB, hBcoer⟩ := isStrictlyPositive_iff_exists_coercive.mp hB
    set α : ℝ := c_lo * cB / ‖R‖ ^ 2
    have hα : 0 < α := by positivity
    refine isStrictlyPositive_of_lowerFormBoundOn hA hα ((lowerFormBoundOn_iff A ⊤ α).mpr ?_)
    intro u _
    obtain ⟨v, hRv, hv⟩ := hi u
    have hnorm_u : ‖u‖ ^ 2 ≤ ‖R‖ ^ 2 * ‖v‖ ^ 2 := by
      have h1 : ‖u‖ ≤ ‖R‖ * ‖v‖ := hRv ▸ R.le_opNorm v
      nlinarith [norm_nonneg u, norm_nonneg R, norm_nonneg v]
    have hB_le : cB * ‖v‖ ^ 2 ≤ RCLike.re ⟪B v, v⟫_𝕜 := by
      rw [inner_re_symm]
      exact hBcoer v
    have hmul1 : α * ‖u‖ ^ 2 ≤ α * (‖R‖ ^ 2 * ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hnorm_u hα.le
    have hmul2 : α * (‖R‖ ^ 2 * ‖v‖ ^ 2) = c_lo * (cB * ‖v‖ ^ 2) := by
      simp only [α]
      field_simp [hR_pos.ne']
    have hmul3 : c_lo * (cB * ‖v‖ ^ 2) ≤ c_lo * RCLike.re ⟪B v, v⟫_𝕜 :=
      mul_le_mul_of_nonneg_left hB_le hc_lo.le
    exact hmul1.trans (hmul2 ▸ hmul3.trans hv)

/-- Quadratic-form identity `(S (M (A u)), u) = (A u, u)` for
`S = (R†_B).adjoint ∘L B ∘L R†_B` and `M = R ∘L Ring.inverse B ∘L R.adjoint`. -/
theorem re_inner_weightedGram_precond (R : V →L[𝕜] H) (hsurj : Function.Surjective R)
    (A : H →L[𝕜] H) (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) (u : H) :
    RCLike.re ⟪((weightedPseudoInverse R hsurj B hB).adjoint ∘L B ∘L
        weightedPseudoInverse R hsurj B hB) ((R ∘L Ring.inverse B ∘L R.adjoint ∘L A) u),
        u⟫_𝕜 =
      RCLike.re ⟪A u, u⟫_𝕜 := by
  have hcomp :
      (((weightedPseudoInverse R hsurj B hB).adjoint ∘L B ∘L
          weightedPseudoInverse R hsurj B hB) ∘L
        (R ∘L Ring.inverse B ∘L R.adjoint ∘L A)) = A := by
    calc (((weightedPseudoInverse R hsurj B hB).adjoint ∘L B ∘L
            weightedPseudoInverse R hsurj B hB) ∘L
          (R ∘L Ring.inverse B ∘L R.adjoint ∘L A))
        = ((((weightedPseudoInverse R hsurj B hB).adjoint ∘L B ∘L
              weightedPseudoInverse R hsurj B hB) ∘L
            (R ∘L Ring.inverse B ∘L R.adjoint)) ∘L A) := by simp only [comp_assoc]
      _ = A := by
            rw [weightedGram_comp_schurComplement_eq_one R hsurj B hB, one_def, id_comp]
  have heval :
      ((weightedPseudoInverse R hsurj B hB).adjoint ∘L B ∘L
          weightedPseudoInverse R hsurj B hB)
        ((R ∘L Ring.inverse B ∘L R.adjoint ∘L A) u) = A u :=
    DFunLike.congr_fun hcomp u
  rw [heval]

/-- Self-adjointness of `T := R ∘L Ring.inverse B ∘L R.adjoint ∘L A` with respect to the weighted
inner product induced by `S := (R†_B).adjoint ∘L B ∘L R†_B`. -/
theorem weightedGram_comp_precond_eq_adjoint_comp (R : V →L[𝕜] H) (hsurj : Function.Surjective R)
    {A : H →L[𝕜] H} (hA : IsSelfAdjoint A) (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) :
    ((weightedPseudoInverse R hsurj B hB).adjoint ∘L B ∘L weightedPseudoInverse R hsurj B hB) ∘L
        (R ∘L Ring.inverse B ∘L R.adjoint ∘L A) =
      (R ∘L Ring.inverse B ∘L R.adjoint ∘L A).adjoint ∘L
        ((weightedPseudoInverse R hsurj B hB).adjoint ∘L B ∘L
          weightedPseudoInverse R hsurj B hB) := by
  let S :=
    (weightedPseudoInverse R hsurj B hB).adjoint ∘L B ∘L weightedPseudoInverse R hsurj B hB
  let M := R ∘L Ring.inverse B ∘L R.adjoint
  have hSM : S ∘L M = 1 := weightedGram_comp_schurComplement_eq_one R hsurj B hB
  have hMS : M ∘L S = 1 := schurComplement_comp_weightedGram_eq_one R hsurj B hB
  have hMsa : M.adjoint = M :=
    (isStrictlyPositive_iff_exists_coercive.mp
      (isStrictlyPositive_schurComplement R hsurj B hB)).1.adjoint_eq
  have h1 : S ∘L (R ∘L Ring.inverse B ∘L R.adjoint ∘L A) = A := by
    calc S ∘L (R ∘L Ring.inverse B ∘L R.adjoint ∘L A)
        = (S ∘L M) ∘L A := by simp only [M, comp_assoc]
      _ = A := by rw [hSM, one_def, id_comp]
  have h2 : (R ∘L Ring.inverse B ∘L R.adjoint ∘L A).adjoint ∘L S = A := by
    calc (R ∘L Ring.inverse B ∘L R.adjoint ∘L A).adjoint ∘L S
        = (M ∘L A).adjoint ∘L S := by simp only [M, comp_assoc]
      _ = (A.adjoint ∘L M.adjoint) ∘L S := by rw [adjoint_comp]
      _ = A ∘L (M ∘L S) := by rw [hA.adjoint_eq, hMsa, comp_assoc]
      _ = A := by rw [hMS, one_def, comp_id]
  exact h1.trans h2.symm

/-- Self-adjointness of `T := R ∘L Ring.inverse B ∘L R.adjoint ∘L A` with respect to the inner
product induced by `A`. -/
theorem selfAdjoint_comp_precond_eq_adjoint_comp (R : V →L[𝕜] H)
    {A : H →L[𝕜] H} (hA : IsSelfAdjoint A) (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) :
    A ∘L (R ∘L Ring.inverse B ∘L R.adjoint ∘L A) =
      (R ∘L Ring.inverse B ∘L R.adjoint ∘L A).adjoint ∘L A := by
  have hBsa : IsSelfAdjoint B := (isStrictlyPositive_iff_exists_coercive.mp hB).1
  obtain ⟨u, hu⟩ := hB.isUnit
  have hBinv : (Ring.inverse B).adjoint = Ring.inverse B := by
    rw [← hu, Ring.inverse_unit u]
    have h1 : (u : V →L[𝕜] V) ∘L (↑u⁻¹ : V →L[𝕜] V) = 1 := by
      rw [← mul_def, u.mul_inv]
    calc (↑u⁻¹ : V →L[𝕜] V).adjoint
        = (↑u⁻¹ : V →L[𝕜] V).adjoint ∘L ((u : V →L[𝕜] V) ∘L (↑u⁻¹ : V →L[𝕜] V)) := by
            rw [h1, one_def, comp_id]
      _ = ((↑u⁻¹ : V →L[𝕜] V).adjoint ∘L (u : V →L[𝕜] V).adjoint) ∘L (↑u⁻¹ : V →L[𝕜] V) := by
            rw [hu, hBsa.adjoint_eq, comp_assoc]
      _ = ((u : V →L[𝕜] V) ∘L (↑u⁻¹ : V →L[𝕜] V)).adjoint ∘L (↑u⁻¹ : V →L[𝕜] V) := by
            rw [adjoint_comp]
      _ = ↑u⁻¹ := by rw [h1, adjoint_one, one_def, id_comp]
  rw [adjoint_comp, adjoint_comp, adjoint_comp, adjoint_adjoint, hBinv, hA.adjoint_eq]
  simp only [comp_assoc]

private lemma re_inner_weightedGram_eq (R : V →L[𝕜] H) (hsurj : Function.Surjective R)
    (B : V →L[𝕜] V) (hB : IsStrictlyPositive B) (u : H) :
    RCLike.re ⟪((weightedPseudoInverse R hsurj B hB).adjoint ∘L B ∘L
        weightedPseudoInverse R hsurj B hB) u, u⟫_𝕜 =
      RCLike.re ⟪B (weightedPseudoInverse R hsurj B hB u),
        weightedPseudoInverse R hsurj B hB u⟫_𝕜 := by
  simp only [comp_apply, adjoint_inner_left]

/-- Exact equivalence between the fictitious space assumptions (i)–(ii) and the spectral
estimate `\eqref{SpectralEstimate}` whenever `A` and `B` are strictly positive and
`c_lo, c_hi ≥ 0`. -/
theorem fictitious_bounds_iff_spectralEstimate (R : V →L[𝕜] H) (hsurj : Function.Surjective R)
    {A : H →L[𝕜] H} (hA : IsStrictlyPositive A) {B : V →L[𝕜] V} (hB : IsStrictlyPositive B)
    {c_lo c_hi : ℝ} (hc_lo : 0 ≤ c_lo) (hc_hi : 0 ≤ c_hi) :
    ((∀ u : H, ∃ v : V, R v = u ∧ c_lo * RCLike.re ⟪B v, v⟫_𝕜 ≤ RCLike.re ⟪A u, u⟫_𝕜) ∧
        ∀ v : V, RCLike.re ⟪A (R v), R v⟫_𝕜 ≤ c_hi * RCLike.re ⟪B v, v⟫_𝕜) ↔
      ∀ u : H, c_lo * RCLike.re ⟪A u, u⟫_𝕜 ≤
            RCLike.re ⟪A ((R ∘L Ring.inverse B ∘L R.adjoint ∘L A) u), u⟫_𝕜 ∧
          RCLike.re ⟪A ((R ∘L Ring.inverse B ∘L R.adjoint ∘L A) u), u⟫_𝕜 ≤
            c_hi * RCLike.re ⟪A u, u⟫_𝕜 := by
  let S :=
    (weightedPseudoInverse R hsurj B hB).adjoint ∘L B ∘L weightedPseudoInverse R hsurj B hB
  let T := R ∘L Ring.inverse B ∘L R.adjoint ∘L A
  have hS : IsStrictlyPositive S := isStrictlyPositive_weightedGram R hsurj B hB
  have hAsa : IsSelfAdjoint A := (isStrictlyPositive_iff_exists_coercive.mp hA).1
  have hST : S ∘L T = T.adjoint ∘L S :=
    weightedGram_comp_precond_eq_adjoint_comp R hsurj hAsa B hB
  have hAT : A ∘L T = T.adjoint ∘L A :=
    selfAdjoint_comp_precond_eq_adjoint_comp R hAsa B hB
  rw [fictitious_bounds_iff_spectralEstimat2 R hsurj A B hB hc_lo hc_hi]
  have hSform : (∀ u : H, c_lo * RCLike.re ⟪B (weightedPseudoInverse R hsurj B hB u),
        weightedPseudoInverse R hsurj B hB u⟫_𝕜 ≤ RCLike.re ⟪A u, u⟫_𝕜 ∧
      RCLike.re ⟪A u, u⟫_𝕜 ≤ c_hi * RCLike.re ⟪B (weightedPseudoInverse R hsurj B hB u),
        weightedPseudoInverse R hsurj B hB u⟫_𝕜) ↔
      ∀ u : H, c_lo * RCLike.re ⟪S u, u⟫_𝕜 ≤ RCLike.re ⟪S (T u), u⟫_𝕜 ∧
        RCLike.re ⟪S (T u), u⟫_𝕜 ≤ c_hi * RCLike.re ⟪S u, u⟫_𝕜 := by
    refine forall_congr' fun u ↦ ?_
    rw [re_inner_weightedGram_eq R hsurj B hB u, re_inner_weightedGram_precond R hsurj A B hB u]
  exact hSform.trans
    (forall_re_inner_weighted_le_iff_of_isStrictlyPositive hS hA hST hAT c_lo c_hi)

/-- **Fictitious Space Lemma** (`\label{FictitiousSpaceLemma}`, `\eqref{SpectralEstimate}`):
given Hilbert spaces `H, V`, a surjective bounded operator `R : V →L[𝕜] H`, self-adjoint
`A : H →L[𝕜] H`, strictly positive `B : V →L[𝕜] V`, and `c_lo, c_hi > 0` satisfying (i) and (ii):
1. `c_lo * Re ⟪A u, u⟫ ≤ Re ⟪A ((R B⁻¹ R* A) u), u⟫ ≤ c_hi * Re ⟪A u, u⟫` for all `u : H`;
2. `c_lo` is optimal for (i) among positive constants iff it is optimal for the lower bound of
   (1);
3. `c_hi` is optimal for (ii) among positive constants iff it is optimal for the upper bound of
   (1). -/
theorem fictitious_space_lemma (R : V →L[𝕜] H) (hsurj : Function.Surjective R)
    {A : H →L[𝕜] H} (hA : IsSelfAdjoint A) {B : V →L[𝕜] V} (hB : IsStrictlyPositive B)
    {c_lo c_hi : ℝ} (hc_lo : 0 < c_lo) (hc_hi : 0 < c_hi)
    (hi : ∀ u : H, ∃ v : V, R v = u ∧ c_lo * RCLike.re ⟪B v, v⟫_𝕜 ≤ RCLike.re ⟪A u, u⟫_𝕜)
    (hii : ∀ v : V, RCLike.re ⟪A (R v), R v⟫_𝕜 ≤ c_hi * RCLike.re ⟪B v, v⟫_𝕜) :
    (∀ u : H, c_lo * RCLike.re ⟪A u, u⟫_𝕜 ≤
          RCLike.re ⟪A ((R ∘L Ring.inverse B ∘L R.adjoint ∘L A) u), u⟫_𝕜 ∧
        RCLike.re ⟪A ((R ∘L Ring.inverse B ∘L R.adjoint ∘L A) u), u⟫_𝕜 ≤
          c_hi * RCLike.re ⟪A u, u⟫_𝕜) ∧
      ((∀ c' : ℝ, 0 < c' →
          (∀ u : H, ∃ v : V, R v = u ∧ c' * RCLike.re ⟪B v, v⟫_𝕜 ≤ RCLike.re ⟪A u, u⟫_𝕜) →
          c' ≤ c_lo) ↔
        (∀ c' : ℝ, 0 < c' →
          (∀ u : H, c' * RCLike.re ⟪A u, u⟫_𝕜 ≤
            RCLike.re ⟪A ((R ∘L Ring.inverse B ∘L R.adjoint ∘L A) u), u⟫_𝕜) →
          c' ≤ c_lo)) ∧
      ((∀ c' : ℝ, 0 < c' →
          (∀ v : V, RCLike.re ⟪A (R v), R v⟫_𝕜 ≤ c' * RCLike.re ⟪B v, v⟫_𝕜) →
          c_hi ≤ c') ↔
        (∀ c' : ℝ, 0 < c' →
          (∀ u : H, RCLike.re ⟪A ((R ∘L Ring.inverse B ∘L R.adjoint ∘L A) u), u⟫_𝕜 ≤
            c' * RCLike.re ⟪A u, u⟫_𝕜) →
          c_hi ≤ c')) := by
  have hAsp : IsStrictlyPositive A := isStrictlyPositive_of_fictitious_lower R hsurj hA hB hc_lo hi
  let S :=
    (weightedPseudoInverse R hsurj B hB).adjoint ∘L B ∘L weightedPseudoInverse R hsurj B hB
  let T := R ∘L Ring.inverse B ∘L R.adjoint ∘L A
  have hS : IsStrictlyPositive S := isStrictlyPositive_weightedGram R hsurj B hB
  have hST : S ∘L T = T.adjoint ∘L S := weightedGram_comp_precond_eq_adjoint_comp R hsurj hA B hB
  have hAT : A ∘L T = T.adjoint ∘L A := selfAdjoint_comp_precond_eq_adjoint_comp R hA B hB
  have hest :=
    (fictitious_bounds_iff_spectralEstimate R hsurj hAsp hB hc_lo.le hc_hi.le).mp ⟨hi, hii⟩
  have hlo_iff : ∀ c' : ℝ, 0 < c' →
      ((∀ u : H, ∃ v : V, R v = u ∧ c' * RCLike.re ⟪B v, v⟫_𝕜 ≤ RCLike.re ⟪A u, u⟫_𝕜) ↔
        ∀ u : H, c' * RCLike.re ⟪A u, u⟫_𝕜 ≤ RCLike.re ⟪A (T u), u⟫_𝕜) := fun c' hc' ↦ by
    rw [fictitious_lower_iff_weightedPseudoInverse R hsurj A B hB hc'.le]
    have hSlo : (∀ u : H, c' * RCLike.re ⟪B (weightedPseudoInverse R hsurj B hB u),
          weightedPseudoInverse R hsurj B hB u⟫_𝕜 ≤ RCLike.re ⟪A u, u⟫_𝕜) ↔
        ∀ u : H, c' * RCLike.re ⟪S u, u⟫_𝕜 ≤ RCLike.re ⟪S (T u), u⟫_𝕜 := by
      refine forall_congr' fun u ↦ ?_
      rw [re_inner_weightedGram_eq R hsurj B hB u, re_inner_weightedGram_precond R hsurj A B hB u]
    exact hSlo.trans (forall_re_inner_weighted_lower_iff_of_isStrictlyPositive hS hAsp hST hAT c')
  have hhi_iff : ∀ c' : ℝ, 0 < c' →
      ((∀ v : V, RCLike.re ⟪A (R v), R v⟫_𝕜 ≤ c' * RCLike.re ⟪B v, v⟫_𝕜) ↔
        ∀ u : H, RCLike.re ⟪A (T u), u⟫_𝕜 ≤ c' * RCLike.re ⟪A u, u⟫_𝕜) := fun c' hc' ↦ by
    rw [fictitious_upper_iff_weightedPseudoInverse R hsurj A B hB hc'.le]
    have hShi : (∀ u : H, RCLike.re ⟪A u, u⟫_𝕜 ≤
          c' * RCLike.re ⟪B (weightedPseudoInverse R hsurj B hB u),
            weightedPseudoInverse R hsurj B hB u⟫_𝕜) ↔
        ∀ u : H, RCLike.re ⟪S (T u), u⟫_𝕜 ≤ c' * RCLike.re ⟪S u, u⟫_𝕜 := by
      refine forall_congr' fun u ↦ ?_
      rw [re_inner_weightedGram_eq R hsurj B hB u, re_inner_weightedGram_precond R hsurj A B hB u]
    exact hShi.trans (forall_re_inner_weighted_upper_iff_of_isStrictlyPositive hS hAsp hST hAT c')
  refine ⟨hest, ?_, ?_⟩
  · exact ⟨fun h c' hc' hspec ↦ h c' hc' ((hlo_iff c' hc').mpr hspec),
      fun h c' hc' hlow ↦ h c' hc' ((hlo_iff c' hc').mp hlow)⟩
  · exact ⟨fun h c' hc' hspec ↦ h c' hc' ((hhi_iff c' hc').mpr hspec),
      fun h c' hc' hup ↦ h c' hc' ((hhi_iff c' hc').mp hup)⟩

/-- Spectral and `A`-Rayleigh optimality characterization in the nontrivial case: under the
hypotheses of `fictitious_space_lemma` and `[Nontrivial H]`, `c_lo` and `c_hi` bracket the real
spectrum and `A`-weighted Rayleigh quotient of `T = R ∘L Ring.inverse B ∘L R.adjoint ∘L A`, with
equality at optimal constants. -/
theorem fictitious_space_lemma_rayleigh_optimal
    [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] [Nontrivial H]
    (R : V →L[𝕜] H) (hsurj : Function.Surjective R)
    {A : H →L[𝕜] H} (hA : IsSelfAdjoint A) {B : V →L[𝕜] V} (hB : IsStrictlyPositive B)
    {c_lo c_hi : ℝ} (hc_lo : 0 < c_lo) (hc_hi : 0 < c_hi)
    (hi : ∀ u : H, ∃ v : V, R v = u ∧ c_lo * RCLike.re ⟪B v, v⟫_𝕜 ≤ RCLike.re ⟪A u, u⟫_𝕜)
    (hii : ∀ v : V, RCLike.re ⟪A (R v), R v⟫_𝕜 ≤ c_hi * RCLike.re ⟪B v, v⟫_𝕜) :
    let T := R ∘L Ring.inverse B ∘L R.adjoint ∘L A
    c_lo ≤ sInf (spectrum ℝ T) ∧ sSup (spectrum ℝ T) ≤ c_hi ∧
      ((∀ c' : ℝ, 0 < c' →
          (∀ u : H, ∃ v : V, R v = u ∧ c' * RCLike.re ⟪B v, v⟫_𝕜 ≤ RCLike.re ⟪A u, u⟫_𝕜) →
          c' ≤ c_lo) →
        c_lo = sInf (spectrum ℝ T) ∧
          c_lo = sInf ((fun u : H ↦ RCLike.re ⟪A (T u), u⟫_𝕜 / RCLike.re ⟪A u, u⟫_𝕜) ''
            ({0} : Set H)ᶜ)) ∧
      ((∀ c' : ℝ, 0 < c' →
          (∀ v : V, RCLike.re ⟪A (R v), R v⟫_𝕜 ≤ c' * RCLike.re ⟪B v, v⟫_𝕜) →
          c_hi ≤ c') →
        c_hi = sSup (spectrum ℝ T) ∧
          c_hi = sSup ((fun u : H ↦ RCLike.re ⟪A (T u), u⟫_𝕜 / RCLike.re ⟪A u, u⟫_𝕜) ''
            ({0} : Set H)ᶜ)) := by
  intro T
  have hAsp : IsStrictlyPositive A := isStrictlyPositive_of_fictitious_lower R hsurj hA hB hc_lo hi
  have hAT : A ∘L T = T.adjoint ∘L A := selfAdjoint_comp_precond_eq_adjoint_comp R hA B hB
  obtain ⟨hest, hopt_lo, hopt_hi⟩ :=
    fictitious_space_lemma R hsurj hA hB hc_lo hc_hi hi hii
  have hray_lo : sInf ((fun u : H ↦ RCLike.re ⟪A (T u), u⟫_𝕜 / RCLike.re ⟪A u, u⟫_𝕜) ''
      ({0} : Set H)ᶜ) = sInf (spectrum ℝ T) :=
    sInf_weightedRayleighQuotient_eq_sInf_spectrum hAsp hAT
  have hray_hi : sSup ((fun u : H ↦ RCLike.re ⟪A (T u), u⟫_𝕜 / RCLike.re ⟪A u, u⟫_𝕜) ''
      ({0} : Set H)ᶜ) = sSup (spectrum ℝ T) :=
    sSup_weightedRayleighQuotient_eq_sSup_spectrum hAsp hAT
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : H)
  have hA_ne : ({0} : Set H)ᶜ.Nonempty := ⟨u₀, hu₀⟩
  have hApos : ∀ u : H, u ≠ 0 → 0 < RCLike.re ⟪A u, u⟫_𝕜 := fun u hu ↦ by
    obtain ⟨_, cA, hcA, hAcoer⟩ := isStrictlyPositive_iff_exists_coercive.mp hAsp
    have h1 := hAcoer u
    rw [inner_re_symm] at h1
    exact lt_of_lt_of_le (mul_pos hcA (sq_pos_of_pos (norm_pos_iff.mpr hu))) h1
  have hc_lo_spec : c_lo ≤ sInf (spectrum ℝ T) := by
    rw [← hray_lo]
    refine le_csInf (hA_ne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    exact (le_div_iff₀ (hApos u hu)).mpr (hest u).1
  have hc_hi_spec : sSup (spectrum ℝ T) ≤ c_hi := by
    rw [← hray_hi]
    refine csSup_le (hA_ne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    exact (div_le_iff₀ (hApos u hu)).mpr (hest u).2
  have hATpos : ∀ u : H, u ≠ 0 → 0 < RCLike.re ⟪A (T u), u⟫_𝕜 := fun u hu ↦
    lt_of_lt_of_le (mul_pos hc_lo (hApos u hu)) (hest u).1
  refine ⟨hc_lo_spec, hc_hi_spec, fun hmax ↦ ?_, fun hmin ↦ ?_⟩
  · have h_opt := hopt_lo.mp hmax
    have hinf_pos : 0 < sInf (spectrum ℝ T) := lt_of_lt_of_le hc_lo hc_lo_spec
    have hinf_mem : ∀ u : H, sInf (spectrum ℝ T) * RCLike.re ⟪A u, u⟫_𝕜 ≤
        RCLike.re ⟪A (T u), u⟫_𝕜 := fun u ↦ by
      by_cases hu : u = 0
      · simp [hu]
      · refine (le_div_iff₀ (hApos u hu)).mp ?_
        rw [← hray_lo]
        exact csInf_le ⟨0, by rintro _ ⟨v, hv, rfl⟩; exact (div_nonneg (hATpos v hv).le
          (hApos v hv).le)⟩ ⟨u, hu, rfl⟩
    have hle : sInf (spectrum ℝ T) ≤ c_lo := h_opt _ hinf_pos hinf_mem
    have heq : c_lo = sInf (spectrum ℝ T) := le_antisymm hc_lo_spec hle
    exact ⟨heq, heq.trans hray_lo.symm⟩
  · have h_opt := hopt_hi.mp hmin
    have hsup_pos : 0 < sSup (spectrum ℝ T) := by
      have hTtilde_sa : IsSelfAdjoint (CFC.sqrt A ∘L T ∘L invSqrt A) :=
        isSelfAdjoint_cfcSqrt_conj_of_comp_eq hAsp hAT
      obtain ⟨μ, hμ⟩ := spectrum_real_nonempty hTtilde_sa
      have hspec_eq : spectrum ℝ (CFC.sqrt A ∘L T ∘L invSqrt A) = spectrum ℝ T :=
        spectrum_real_eq_of_linearEquiv (cfcSqrtEquiv hAsp).symm.toLinearEquiv fun v ↦ by
          simp [cfcSqrtEquiv_symm_apply, invSqrt_apply_cfcSqrt hAsp]
      have hμ_T : μ ∈ spectrum ℝ T := hspec_eq ▸ hμ
      exact lt_of_lt_of_le hc_lo (hc_lo_spec.trans
        ((csInf_le (bddBelow_spectrum_real T) hμ_T).trans
          (le_csSup (bddAbove_spectrum_real T) hμ_T)))
    have hsup_mem : ∀ u : H, RCLike.re ⟪A (T u), u⟫_𝕜 ≤
        sSup (spectrum ℝ T) * RCLike.re ⟪A u, u⟫_𝕜 := fun u ↦ by
      by_cases hu : u = 0
      · simp [hu]
      · refine (div_le_iff₀ (hApos u hu)).mp ?_
        rw [← hray_hi]
        have hbdd : BddAbove ((fun v : H ↦ RCLike.re ⟪A (T v), v⟫_𝕜 / RCLike.re ⟪A v, v⟫_𝕜) ''
            ({0} : Set H)ᶜ) := ⟨c_hi, by
          rintro _ ⟨v, hv, rfl⟩
          exact (div_le_iff₀ (hApos v hv)).mpr (hest v).2⟩
        exact le_csSup hbdd ⟨u, hu, rfl⟩
    have hge : c_hi ≤ sSup (spectrum ℝ T) := h_opt _ hsup_pos hsup_mem
    have heq : c_hi = sSup (spectrum ℝ T) := le_antisymm hge hc_hi_spec
    exact ⟨heq, heq.trans hray_hi.symm⟩

/-- Finite-dimensional specialization of the fictitious space lemma assuming only self-adjointness
and pointwise positive definiteness `∀ v ≠ 0, 0 < Re ⟪B v, v⟫` on `B`. -/
theorem fictitious_space_lemma_finiteDimensional [FiniteDimensional 𝕜 V]
    (R : V →L[𝕜] H) (hsurj : Function.Surjective R)
    {A : H →L[𝕜] H} (hA : IsSelfAdjoint A)
    {B : V →L[𝕜] V} (hB_sa : IsSelfAdjoint B)
    (hB_pos : ∀ v : V, v ≠ 0 → 0 < RCLike.re ⟪B v, v⟫_𝕜)
    {c_lo c_hi : ℝ} (hc_lo : 0 < c_lo) (hc_hi : 0 < c_hi)
    (hi : ∀ u : H, ∃ v : V, R v = u ∧ c_lo * RCLike.re ⟪B v, v⟫_𝕜 ≤ RCLike.re ⟪A u, u⟫_𝕜)
    (hii : ∀ v : V, RCLike.re ⟪A (R v), R v⟫_𝕜 ≤ c_hi * RCLike.re ⟪B v, v⟫_𝕜) :
    ∀ u : H, c_lo * RCLike.re ⟪A u, u⟫_𝕜 ≤
        RCLike.re ⟪A ((R ∘L Ring.inverse B ∘L R.adjoint ∘L A) u), u⟫_𝕜 ∧
      RCLike.re ⟪A ((R ∘L Ring.inverse B ∘L R.adjoint ∘L A) u), u⟫_𝕜 ≤
        c_hi * RCLike.re ⟪A u, u⟫_𝕜 :=
  have hB : IsStrictlyPositive B := isStrictlyPositive_of_isSelfAdjoint_of_forall_pos hB_sa hB_pos
  (fictitious_space_lemma R hsurj hA hB hc_lo hc_hi hi hii).1

end FictitiousSpaceSection

section CounterexampleAndWitnesses

private lemma memℓp_invSq_two : Memℓp (fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2)⁻¹) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  have hsum : Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2)⁻¹ := by
    simpa only [Function.comp_def, Nat.cast_succ] using
      (Real.summable_nat_pow_inv.mpr one_lt_two).comp_injective Nat.succ_injective
  refine hsum.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  rw [ENNReal.toReal_ofNat, Real.norm_eq_abs, abs_of_pos (by positivity), Real.rpow_two, inv_pow]
  have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ 2 := one_le_pow₀ (by linarith)
  have h2 : (n + 1 : ℝ) ^ 2 ≤ ((n + 1 : ℝ) ^ 2) ^ 2 := le_self_pow₀ h1 (by norm_num)
  exact inv_anti₀ (by positivity) h2

private lemma memℓp_invSucc_lp2 : Memℓp (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  have hsum : Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2)⁻¹ := by
    simpa only [Function.comp_def, Nat.cast_succ] using
      (Real.summable_nat_pow_inv.mpr one_lt_two).comp_injective Nat.succ_injective
  refine hsum.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  rw [ENNReal.toReal_ofNat, Real.norm_eq_abs, abs_of_pos (by positivity), Real.rpow_two, inv_pow]

/-- Infinite-dimensional counterexample showing why uniform coercivity (`IsStrictlyPositive B`)
cannot be omitted from the fictitious space lemma on `H = V = ℓ²(ℕ, ℝ)`. With `R = 1`,
`B x n = (n + 1)⁻² x_n`, and `A = B + ⟪v₀, ·⟫ v₀` where `v₀ n = (n + 1)⁻²`:
1. Both `A` and `B` are bounded, self-adjoint, and pointwise positive definite, `R` is surjective,
   and `c_lo = 1 > 0`, `c_hi = 1 + ‖w‖² > 0` satisfy conditions (i) and (ii),
2. Yet `¬ IsUnit B`,
3. `R.adjoint (A (lp.single 2 0 1)) ∉ Set.range B` (so `B⁻¹` fails to exist even unboundedly on
   `R* (A e₀)`), and
4. The lower spectral bound fails for `Ring.inverse B` at `u₀ = lp.single 2 0 1`. -/
theorem counterexample_lemma32_uncoercive_lp :
    ∃ (R : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (A B : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (c_lo c_hi : ℝ),
      Function.Surjective R ∧
      IsSelfAdjoint A ∧ (∀ u : lp (fun _ : ℕ ↦ ℝ) 2, u ≠ 0 → 0 < ⟪A u, u⟫_ℝ) ∧
      IsSelfAdjoint B ∧ (∀ v : lp (fun _ : ℕ ↦ ℝ) 2, v ≠ 0 → 0 < ⟪B v, v⟫_ℝ) ∧
      0 < c_lo ∧ 0 < c_hi ∧
      (∀ u : lp (fun _ : ℕ ↦ ℝ) 2, ∃ v : lp (fun _ : ℕ ↦ ℝ) 2,
        R v = u ∧ c_lo * ⟪B v, v⟫_ℝ ≤ ⟪A u, u⟫_ℝ) ∧
      (∀ v : lp (fun _ : ℕ ↦ ℝ) 2, ⟪A (R v), R v⟫_ℝ ≤ c_hi * ⟪B v, v⟫_ℝ) ∧
      ¬ IsUnit B ∧
      R.adjoint (A (lp.single 2 0 (1 : ℝ))) ∉ Set.range B ∧
      ⟪A ((R ∘L Ring.inverse B ∘L R.adjoint ∘L A) (lp.single 2 0 (1 : ℝ))),
          lp.single 2 0 (1 : ℝ)⟫_ℝ <
        c_lo * ⟪A (lp.single 2 0 (1 : ℝ)), lp.single 2 0 (1 : ℝ)⟫_ℝ := by
  let R : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := 1
  let b : lp (fun _ : ℕ ↦ ℝ) ⊤ := ⟨fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2)⁻¹, memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith : (1 : ℝ) ≤ n + 1))⟩⟩
  let bHalf : lp (fun _ : ℕ ↦ ℝ) ⊤ := ⟨fun n : ℕ ↦ (n + 1 : ℝ)⁻¹, memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ n + 1)⟩⟩
  let B : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := lp.diagonalCLM (p := 2) b
  let BHalf : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := lp.diagonalCLM (p := 2) bHalf
  let w : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun n : ℕ ↦ (n + 1 : ℝ)⁻¹, memℓp_invSucc_lp2⟩
  let v₀ : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2)⁻¹, memℓp_invSq_two⟩
  let P : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := (innerSL ℝ v₀).smulRight v₀
  let A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := B + P
  let c_lo : ℝ := 1
  let c_hi : ℝ := 1 + ‖w‖ ^ 2
  have hBsa : IsSelfAdjoint B := (lp.isSelfAdjoint_diagonalCLM_iff b).mpr fun _ ↦ by simp
  have hBHalf_sa : IsSelfAdjoint BHalf :=
    (lp.isSelfAdjoint_diagonalCLM_iff bHalf).mpr fun _ ↦ by simp
  have hPsa : IsSelfAdjoint P := by
    rw [isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪⟪v₀, x⟫_ℝ • v₀, y⟫_ℝ = ⟪x, ⟪v₀, y⟫_ℝ • v₀⟫_ℝ
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [real_inner_comm v₀ x, real_inner_comm x v₀]
    ring
  have hAsa : IsSelfAdjoint A := hBsa.add hPsa
  have hA_inner (u : lp (fun _ : ℕ ↦ ℝ) 2) : ⟪A u, u⟫_ℝ = ⟪B u, u⟫_ℝ + ⟪v₀, u⟫_ℝ ^ 2 := by
    change ⟪B u + ⟪v₀, u⟫_ℝ • v₀, u⟫_ℝ = ⟪B u, u⟫_ℝ + ⟪v₀, u⟫_ℝ ^ 2
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
    ring
  have hBpos : ∀ v : lp (fun _ : ℕ ↦ ℝ) 2, v ≠ 0 → 0 < ⟪B v, v⟫_ℝ := by
    intro v hv
    have hne : ∃ k : ℕ, v k ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (by ext n; exact h n)
    obtain ⟨k, hk⟩ := hne
    rw [lp.inner_eq_tsum]
    have hterm_pos : 0 < ⟪B v k, v k⟫_ℝ := by
      have hterm : ⟪B v k, v k⟫_ℝ = ((k + 1 : ℝ) ^ 2)⁻¹ * v k ^ 2 := by
        simp only [B, lp.diagonalCLM_apply, b, RCLike.inner_apply, conj_trivial]
        ring
      rw [hterm]
      exact mul_pos (by positivity) (sq_pos_of_ne_zero hk)
    exact hterm_pos.trans_le ((lp.summable_inner (𝕜 := ℝ) (B v) v).le_tsum k fun n _ ↦ by
      have hterm : ⟪B v n, v n⟫_ℝ = ((n + 1 : ℝ) ^ 2)⁻¹ * v n ^ 2 := by
        simp only [B, lp.diagonalCLM_apply, b, RCLike.inner_apply, conj_trivial]
        ring
      rw [hterm]
      positivity)
  have hApos : ∀ u : lp (fun _ : ℕ ↦ ℝ) 2, u ≠ 0 → 0 < ⟪A u, u⟫_ℝ := fun u hu ↦ by
    rw [hA_inner u]
    linarith [hBpos u hu, sq_nonneg ⟪v₀, u⟫_ℝ]
  have hB_eq_half : ∀ u : lp (fun _ : ℕ ↦ ℝ) 2, ⟪B u, u⟫_ℝ = ‖BHalf u‖ ^ 2 := fun u ↦ by
    rw [lp.inner_eq_tsum, norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real, lp.inner_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    simp only [B, BHalf, lp.diagonalCLM_apply, b, bHalf, RCLike.inner_apply, conj_trivial]
    have hsq : ((n + 1 : ℝ) ^ 2)⁻¹ = (n + 1 : ℝ)⁻¹ * (n + 1 : ℝ)⁻¹ := by
      rw [sq, mul_inv]
    rw [hsq]
    ring
  have hv₀_eq : BHalf w = v₀ := by
    ext n
    simp only [BHalf, lp.diagonalCLM_apply, bHalf, w, v₀]
    rw [← mul_inv, ← sq]
  have hii : ∀ v : lp (fun _ : ℕ ↦ ℝ) 2, ⟪A (R v), R v⟫_ℝ ≤ c_hi * ⟪B v, v⟫_ℝ := fun v ↦ by
    change ⟪A v, v⟫_ℝ ≤ c_hi * ⟪B v, v⟫_ℝ
    rw [hA_inner v, hB_eq_half v]
    have hinner : ⟪v₀, v⟫_ℝ = ⟪w, BHalf v⟫_ℝ := by
      rw [← hv₀_eq]
      nth_rw 1 [← hBHalf_sa.adjoint_eq]
      exact adjoint_inner_left BHalf v w
    have hcs : ⟪v₀, v⟫_ℝ ^ 2 ≤ ‖w‖ ^ 2 * ‖BHalf v‖ ^ 2 := by
      rw [hinner]
      have hsq : |⟪w, BHalf v⟫_ℝ| ^ 2 ≤ (‖w‖ * ‖BHalf v‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm w (BHalf v)) 2
      rwa [sq_abs, mul_pow] at hsq
    simp only [c_hi]
    linarith
  have hnotUnit : ¬ IsUnit B := by
    rintro ⟨u, hu⟩
    let C : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := ↑u⁻¹
    obtain ⟨k, hk⟩ := exists_nat_gt ‖C‖
    have hCB : C ∘L B = 1 := by
      calc C ∘L B = (↑u⁻¹ : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) * ↑u := by
            rw [← mul_def, hu]
        _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hBe : B (lp.single 2 k (1 : ℝ)) = ((k + 1 : ℝ) ^ 2)⁻¹ • lp.single 2 k (1 : ℝ) := by
      ext n
      by_cases hnk : n = k
      · subst hnk; simp [B, b]
      · simp [B, lp.single_apply, hnk]
    have heq : lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ) =
        ((k + 1 : ℝ) ^ 2)⁻¹ • C (lp.single 2 k (1 : ℝ)) := by
      calc lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ)
          = (C ∘L B) (lp.single 2 k (1 : ℝ)) := by rw [hCB, one_apply_eq_self]
        _ = C (B (lp.single 2 k (1 : ℝ))) := rfl
        _ = ((k + 1 : ℝ) ^ 2)⁻¹ • C (lp.single 2 k (1 : ℝ)) := by rw [hBe, map_smul]
    have hnorm : (1 : ℝ) ≤ ((k + 1 : ℝ) ^ 2)⁻¹ * ‖C‖ := by
      have h1 : ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ)‖ = 1 := by
        rw [lp.norm_single (by norm_num)]; simp
      calc (1 : ℝ) = ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ)‖ := h1.symm
        _ = ‖((k + 1 : ℝ) ^ 2)⁻¹ • C (lp.single 2 k (1 : ℝ))‖ := congrArg norm heq
        _ = ((k + 1 : ℝ) ^ 2)⁻¹ * ‖C (lp.single 2 k (1 : ℝ))‖ := by
              rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        _ ≤ ((k + 1 : ℝ) ^ 2)⁻¹ * (‖C‖ * ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ)‖) := by
              gcongr; exact C.le_opNorm _
        _ = ((k + 1 : ℝ) ^ 2)⁻¹ * ‖C‖ := by rw [h1, mul_one]
    have hsq_pos : (0 : ℝ) < (k + 1 : ℝ) ^ 2 := by positivity
    have hpow_ge : (k : ℝ) + 1 ≤ (k + 1 : ℝ) ^ 2 := by
      have hk1 : (1 : ℝ) ≤ k + 1 := by linarith
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hnorm hsq_pos.le
    rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hsq_pos.ne', one_mul] at hmul
    linarith
  let u₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
    have hv := congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z 0) h0
    simp [u₀] at hv
  have hnotRange : R.adjoint (A u₀) ∉ Set.range B := by
    rintro ⟨z, hz⟩
    have hRadj : R.adjoint = 1 := adjoint_one
    have hPv₀ : P u₀ = v₀ := by
      have hin : ⟪v₀, u₀⟫_ℝ = 1 := by
        change ⟪v₀, lp.single 2 0 (1 : ℝ)⟫_ℝ = 1
        rw [lp.inner_single_right]
        simp [v₀]
      change ⟪v₀, u₀⟫_ℝ • v₀ = v₀
      rw [hin, one_smul]
    have hBz : B (z - u₀) = v₀ := by
      rw [map_sub, sub_eq_iff_eq_add]
      rw [hRadj, one_apply_eq_self] at hz
      simpa only [A, add_apply, hPv₀, add_comm] using hz
    have hdiff_coord : ∀ n : ℕ, (z - u₀) n = 1 := fun n ↦ by
      have hcoord := congrArg (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ x n) hBz
      simp only [B, lp.diagonalCLM_apply, b, v₀] at hcoord
      have hne : ((n + 1 : ℝ) ^ 2)⁻¹ ≠ 0 := by positivity
      exact mul_left_cancel₀ hne (hcoord.trans (mul_one _).symm)
    have htend : Filter.Tendsto (fun n : ℕ ↦ ⟪(z - u₀) n, (z - u₀) n⟫_ℝ) Filter.atTop (nhds 0) :=
      (lp.summable_inner (𝕜 := ℝ) (z - u₀) (z - u₀)).tendsto_atTop_zero
    have hconst : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 0) := by
      refine htend.congr fun n ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, hdiff_coord n, mul_one]
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hconst)
  have hfail : ⟪A ((R ∘L Ring.inverse B ∘L R.adjoint ∘L A) u₀), u₀⟫_ℝ <
      c_lo * ⟪A u₀, u₀⟫_ℝ := by
    rw [Ring.inverse_non_unit B hnotUnit, zero_comp, comp_zero, zero_apply, map_zero,
      inner_zero_left, one_mul]
    exact hApos u₀ hu₀_ne
  exact ⟨R, A, B, c_lo, c_hi, Function.surjective_id, hAsa, hApos, hBsa, hBpos,
    zero_lt_one, by positivity, fun u ↦ ⟨u, rfl, by simp [c_lo, hA_inner u, sq_nonneg]⟩,
    hii, hnotUnit, hnotRange, hfail⟩

/-- Concrete finite-dimensional joint non-vacuity witness for the fictitious space lemma:
for `R(x₀, x₁) = x₀ + x₁`, `B = diag(1, 4)`, and `A = 2 • 1` on `ℝ`, all hypotheses hold jointly
with `c_lo = 5 / 2` and `c_hi = 5 / 2`. -/
theorem witness_fictitiousSpace_finTwo :
    ∃ (R : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (A : ℝ →L[ℝ] ℝ)
      (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (c_lo c_hi : ℝ),
      Function.Surjective R ∧
      IsSelfAdjoint A ∧
      IsStrictlyPositive B ∧
      0 < c_lo ∧ 0 < c_hi ∧
      (∀ u : ℝ, ∃ v : EuclideanSpace ℝ (Fin 2),
        R v = u ∧ c_lo * ⟪B v, v⟫_ℝ ≤ ⟪A u, u⟫_ℝ) ∧
      (∀ v : EuclideanSpace ℝ (Fin 2), ⟪A (R v), R v⟫_ℝ ≤ c_hi * ⟪B v, v⟫_ℝ) ∧
      (∀ u : ℝ, c_lo * ⟪A u, u⟫_ℝ ≤
            ⟪A ((R ∘L Ring.inverse B ∘L R.adjoint ∘L A) u), u⟫_ℝ ∧
          ⟪A ((R ∘L Ring.inverse B ∘L R.adjoint ∘L A) u), u⟫_ℝ ≤ c_hi * ⟪A u, u⟫_ℝ) := by
  obtain ⟨R, _, B, hB, hR_apply, hB_eq, -, _, -, _, -⟩ := witness_weightedMoorePenrose_finTwo
  have hsurj : Function.Surjective R := fun y ↦ ⟨WithLp.toLp 2 ![y, 0], by
    rw [hR_apply]; simp⟩
  let A : ℝ →L[ℝ] ℝ := (2 : ℝ) • (1 : ℝ →L[ℝ] ℝ)
  have hA : IsSelfAdjoint A := by
    rw [isSelfAdjoint_iff_isSymmetric]
    intro x y
    simp only [coe_coe, A, smul_apply, one_apply_eq_self, smul_eq_mul, RCLike.inner_apply,
      conj_trivial]
    ring
  have hB1 : ∀ v : EuclideanSpace ℝ (Fin 2), ⟪B v, v⟫_ℝ = v 0 ^ 2 + 4 * v 1 ^ 2 := fun v ↦ by
    rw [hB_eq]
    simp only [diagFinTwo_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hA1 : ∀ u : ℝ, ⟪A u, u⟫_ℝ = 2 * u ^ 2 := fun u ↦ by
    simp only [A, smul_apply, one_apply_eq_self, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    ring
  have hi : ∀ u : ℝ, ∃ v : EuclideanSpace ℝ (Fin 2),
      R v = u ∧ (5 / 2 : ℝ) * ⟪B v, v⟫_ℝ ≤ ⟪A u, u⟫_ℝ := fun u ↦ by
    refine ⟨WithLp.toLp 2 ![4 / 5 * u, 1 / 5 * u], ?_, ?_⟩
    · rw [hR_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · rw [hB1, hA1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
  have hii : ∀ v : EuclideanSpace ℝ (Fin 2),
      ⟪A (R v), R v⟫_ℝ ≤ (5 / 2 : ℝ) * ⟪B v, v⟫_ℝ := fun v ↦ by
    rw [hA1, hB1, hR_apply v]
    nlinarith [sq_nonneg (v 0 - 4 * v 1)]
  have hest := (fictitious_space_lemma R hsurj hA hB (by norm_num) (by norm_num) hi hii).1
  exact ⟨R, A, B, 5 / 2, 5 / 2, hsurj, hA, hB, by norm_num, by norm_num, hi, hii,
    fun u ↦ by simpa only [RCLike.re_to_real] using hest u⟩

private noncomputable def witnessLpSeqA : lp (fun _ : ℕ ↦ ℝ) ⊤ :=
  ⟨fun n : ℕ ↦ 2 + (n + 1 : ℝ)⁻¹, memℓp_infty ⟨3, by
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h1 : (n + 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ n + 1)
    linarith⟩⟩

private noncomputable def witnessLpSeqB : lp (fun _ : ℕ ↦ ℝ) ⊤ :=
  ⟨fun n : ℕ ↦ 1 + (n + 1 : ℝ)⁻¹, memℓp_infty ⟨2, by
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h1 : (n + 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ n + 1)
    linarith⟩⟩

private lemma witnessLpSeqA_apply (n : ℕ) : witnessLpSeqA n = 2 + (n + 1 : ℝ)⁻¹ := rfl

private lemma witnessLpSeqB_apply (n : ℕ) : witnessLpSeqB n = 1 + (n + 1 : ℝ)⁻¹ := rfl

private noncomputable def witnessLpR :
    WithLp 2 (lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  WithLp.fstL 2 ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2) +
    WithLp.sndL 2 ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2)

private noncomputable def witnessLpA :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.diagonalCLM (p := 2) witnessLpSeqA

private noncomputable def witnessLpB :
    WithLp 2 (lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2) →L[ℝ]
      WithLp 2 (lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2) :=
  blockOp (1 : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) 0 0
    (lp.diagonalCLM (p := 2) witnessLpSeqB)

private lemma witnessLpR_apply (x y : lp (fun _ : ℕ ↦ ℝ) 2) :
    witnessLpR (WithLp.toLp 2 (x, y)) = x + y := rfl

private lemma witnessLpA_apply_coord (u : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    witnessLpA u n = (2 + (n + 1 : ℝ)⁻¹) * u n := by
  change lp.diagonalCLM (p := 2) witnessLpSeqA u n = (2 + (n + 1 : ℝ)⁻¹) * u n
  rw [lp.diagonalCLM_apply, witnessLpSeqA_apply]

/-- Concrete infinite-dimensional additive Schwarz witness on `H = ℓ²(ℕ, ℝ)` and
`V = WithLp 2 (H × H)` with `R(x₁, x₂) = x₁ + x₂`, `A = diag(2 + (n + 1)⁻¹)`, and
`B = diag(1, diag(1 + (n + 1)⁻¹))`: all hypotheses of `fictitious_space_lemma` hold jointly with
`c_lo = 1` and `c_hi = 6` (`ker R ≠ ⊥`, non-scalar `A` and `B`). -/
theorem witness_fictitiousSpace_lp :
    ∃ (R : WithLp 2 (lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2) →L[ℝ]
        lp (fun _ : ℕ ↦ ℝ) 2)
      (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (B : WithLp 2 (lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2) →L[ℝ]
        WithLp 2 (lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2))
      (c_lo c_hi : ℝ),
      Function.Surjective R ∧
      R.ker ≠ ⊥ ∧
      IsSelfAdjoint A ∧
      IsStrictlyPositive B ∧
      0 < c_lo ∧ 0 < c_hi ∧
      (∀ u : lp (fun _ : ℕ ↦ ℝ) 2,
        ∃ v : WithLp 2 (lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2),
          R v = u ∧ c_lo * ⟪B v, v⟫_ℝ ≤ ⟪A u, u⟫_ℝ) ∧
      (∀ v : WithLp 2 (lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2),
        ⟪A (R v), R v⟫_ℝ ≤ c_hi * ⟪B v, v⟫_ℝ) ∧
      (∀ u : lp (fun _ : ℕ ↦ ℝ) 2, c_lo * ⟪A u, u⟫_ℝ ≤
            ⟪A ((R ∘L Ring.inverse B ∘L R.adjoint ∘L A) u), u⟫_ℝ ∧
          ⟪A ((R ∘L Ring.inverse B ∘L R.adjoint ∘L A) u), u⟫_ℝ ≤ c_hi * ⟪A u, u⟫_ℝ) := by
  have hsurj : Function.Surjective witnessLpR := fun u ↦ ⟨WithLp.toLp 2 (u, 0), by
    rw [witnessLpR_apply, add_zero]⟩
  have hker : witnessLpR.ker ≠ ⊥ := by
    let e0 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
    let k0 : WithLp 2 (lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2) := WithLp.toLp 2 (e0, -e0)
    have hmem : k0 ∈ witnessLpR.ker := by
      rw [LinearMap.mem_ker, coe_coe, witnessLpR_apply, add_neg_cancel]
    have hne : k0 ≠ 0 := fun h0 ↦ by
      have hf := congrArg (fun z : WithLp 2 (lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2) ↦
        z.fst 0) h0
      simp [k0, e0] at hf
    intro hbot
    rw [hbot, Submodule.mem_bot] at hmem
    exact hne hmem
  have hAsa : IsSelfAdjoint witnessLpA :=
    (lp.isSelfAdjoint_diagonalCLM_iff witnessLpSeqA).mpr fun _ ↦ by simp
  have hBdiag_sa : IsSelfAdjoint (lp.diagonalCLM (p := 2) witnessLpSeqB) :=
    (lp.isSelfAdjoint_diagonalCLM_iff witnessLpSeqB).mpr fun _ ↦ by simp
  have hBsa : IsSelfAdjoint witnessLpB :=
    isSelfAdjoint_blockOp_iff.mpr ⟨IsSelfAdjoint.one _, hBdiag_sa, by simp⟩
  have hA_bounds : ∀ u : lp (fun _ : ℕ ↦ ℝ) 2,
      2 * ‖u‖ ^ 2 ≤ ⟪witnessLpA u, u⟫_ℝ ∧ ⟪witnessLpA u, u⟫_ℝ ≤ 3 * ‖u‖ ^ 2 := fun u ↦ by
    have hnorm : ‖u‖ ^ 2 = ∑' n : ℕ, ⟪u n, u n⟫_ℝ := by
      rw [norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real, lp.inner_eq_tsum]
    have hA_sum : ⟪witnessLpA u, u⟫_ℝ = ∑' n : ℕ, (2 + (n + 1 : ℝ)⁻¹) * u n ^ 2 := by
      rw [lp.inner_eq_tsum]
      refine tsum_congr fun n ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, witnessLpA_apply_coord]
      ring
    have hsum_uu : Summable fun n : ℕ ↦ ⟪u n, u n⟫_ℝ := lp.summable_inner (𝕜 := ℝ) u u
    have hsum_Au : Summable fun n : ℕ ↦ (2 + (n + 1 : ℝ)⁻¹) * u n ^ 2 := by
      refine (lp.summable_inner (𝕜 := ℝ) (witnessLpA u) u).congr fun n ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, witnessLpA_apply_coord]
      ring
    rw [hA_sum, hnorm, ← tsum_mul_left, ← tsum_mul_left]
    refine ⟨Summable.tsum_le_tsum (fun n ↦ ?_) (hsum_uu.mul_left 2) hsum_Au,
      Summable.tsum_le_tsum (fun n ↦ ?_) hsum_Au (hsum_uu.mul_left 3)⟩
    · rw [RCLike.inner_apply, conj_trivial]
      nlinarith [sq_nonneg (u n), show (0 : ℝ) < (n + 1 : ℝ)⁻¹ by positivity]
    · rw [RCLike.inner_apply, conj_trivial]
      have hinv : (n + 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ n + 1)
      nlinarith [sq_nonneg (u n)]
  have hB_inner : ∀ v : WithLp 2 (lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2),
      ⟪witnessLpB v, v⟫_ℝ =
        ‖v.fst‖ ^ 2 + ∑' n : ℕ, (1 + (n + 1 : ℝ)⁻¹) * v.snd n ^ 2 := fun v ↦ by
    have hdiag : ⟪v.snd, lp.diagonalCLM (p := 2) witnessLpSeqB v.snd⟫_ℝ =
        ∑' n : ℕ, (1 + (n + 1 : ℝ)⁻¹) * v.snd n ^ 2 := by
      rw [real_inner_comm, lp.inner_eq_tsum]
      refine tsum_congr fun n ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, lp.diagonalCLM_apply, witnessLpSeqB_apply]
      ring
    have h1 : ⟪v.fst, (1 : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) v.fst⟫_ℝ =
        ‖v.fst‖ ^ 2 := by
      rw [one_apply_eq_self, norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real]
    have hswap : ⟪witnessLpB v, v⟫_ℝ = ⟪v, witnessLpB v⟫_ℝ := real_inner_comm _ _
    rw [hswap]
    dsimp only [witnessLpB]
    rw [inner_blockOp_apply, zero_apply, zero_apply, inner_zero_right, inner_zero_right,
      add_zero, add_zero, h1, hdiag]
  have hB_coer : ∀ v : WithLp 2 (lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2),
      1 * ‖v‖ ^ 2 ≤ ⟪witnessLpB v, v⟫_ℝ := fun v ↦ by
    rw [one_mul, WithLp.prod_norm_sq_eq_of_L2, hB_inner v]
    have hnorm2 : ‖v.snd‖ ^ 2 = ∑' n : ℕ, ⟪v.snd n, v.snd n⟫_ℝ := by
      rw [norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real, lp.inner_eq_tsum]
    have hsum_vv : Summable fun n : ℕ ↦ ⟪v.snd n, v.snd n⟫_ℝ :=
      lp.summable_inner (𝕜 := ℝ) v.snd v.snd
    have hsum_Bv : Summable fun n : ℕ ↦ (1 + (n + 1 : ℝ)⁻¹) * v.snd n ^ 2 := by
      refine (lp.summable_inner (𝕜 := ℝ)
        (lp.diagonalCLM (p := 2) witnessLpSeqB v.snd) v.snd).congr fun n ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, lp.diagonalCLM_apply, witnessLpSeqB_apply]
      ring
    have hle : ‖v.snd‖ ^ 2 ≤ ∑' n : ℕ, (1 + (n + 1 : ℝ)⁻¹) * v.snd n ^ 2 := by
      rw [hnorm2]
      refine Summable.tsum_le_tsum (fun n ↦ ?_) hsum_vv hsum_Bv
      rw [RCLike.inner_apply, conj_trivial]
      nlinarith [sq_nonneg (v.snd n), show (0 : ℝ) < (n + 1 : ℝ)⁻¹ by positivity]
    linarith
  have hBsp : IsStrictlyPositive witnessLpB :=
    isStrictlyPositive_iff_exists_coercive.mpr ⟨hBsa, 1, zero_lt_one, fun v ↦ by
      rw [inner_re_symm, RCLike.re_to_real]
      exact hB_coer v⟩
  have hi : ∀ u : lp (fun _ : ℕ ↦ ℝ) 2,
      ∃ v : WithLp 2 (lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2),
        witnessLpR v = u ∧ (1 : ℝ) * ⟪witnessLpB v, v⟫_ℝ ≤ ⟪witnessLpA u, u⟫_ℝ := fun u ↦ by
    refine ⟨WithLp.toLp 2 (u, 0), by rw [witnessLpR_apply, add_zero], ?_⟩
    rw [one_mul, hB_inner]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, lp.coeFn_zero, Pi.zero_apply, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, tsum_zero, add_zero]
    linarith [(hA_bounds u).1, sq_nonneg ‖u‖]
  have hii : ∀ v : WithLp 2 (lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2),
      ⟪witnessLpA (witnessLpR v), witnessLpR v⟫_ℝ ≤ (6 : ℝ) * ⟪witnessLpB v, v⟫_ℝ := fun v ↦ by
    have hRnorm : ‖witnessLpR v‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 := by
      have hadd : ‖witnessLpR v‖ ≤ ‖v.fst‖ + ‖v.snd‖ := by
        change ‖v.fst + v.snd‖ ≤ ‖v.fst‖ + ‖v.snd‖
        exact norm_add_le _ _
      rw [WithLp.prod_norm_sq_eq_of_L2]
      nlinarith [norm_nonneg (witnessLpR v), norm_nonneg v.fst, norm_nonneg v.snd,
        sq_nonneg (‖v.fst‖ - ‖v.snd‖)]
    have h1 := (hA_bounds (witnessLpR v)).2
    have h2 := hB_coer v
    linarith
  have hest := (fictitious_space_lemma witnessLpR hsurj hAsa hBsp zero_lt_one (by norm_num)
    hi hii).1
  exact ⟨witnessLpR, witnessLpA, witnessLpB, 1, 6, hsurj, hker, hAsa, hBsp, zero_lt_one,
    by norm_num, hi, hii, fun u ↦ by simpa only [RCLike.re_to_real] using hest u⟩

end CounterexampleAndWitnesses

end Papers.arxiv_2207_03865
