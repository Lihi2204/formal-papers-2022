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
# Basis-Independent Inner Product and Spectral Projectors (`arXiv:2212.06004v2`)

Formalization of Section `\label{sec:indepIP}` of *Biorthogonal Renormalization*
(`arXiv:2212.06004v2`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_06004.operator_eq_sum_rankOne_left`,
  `Papers.arxiv_2212_06004.inner_right_weightedGram_matrix`,
  `Papers.arxiv_2212_06004.eq_weightedGramOperator_of_orthogonal_right`,
  `Papers.arxiv_2212_06004.isSymmetric_weightedGramOperator_iff`,
  `Papers.arxiv_2212_06004.weightedGramOperator_eq_frameOp`,
  `Papers.arxiv_2212_06004.isStrictlyPositive_weightedGramOperator_iff`,
  `Papers.arxiv_2212_06004.weightedGramOperator_one_eq_biorthogonal`: rank-one dyadic
  expansion, diagonalization under right-eigenvector orthogonality, frame-operator Gram form,
  positivity characterization, and recovery of `biorthogonalInner`.
* `Papers.arxiv_2212_06004.inner_right_weightedGram_ne_zero`,
  `Papers.arxiv_2212_06004.probAmplitude_expansion`,
  `Papers.arxiv_2212_06004.metricTransitionProb_mem_Icc`,
  `Papers.arxiv_2212_06004.metricTransitionProb_weightedGram_mem_Icc`,
  `Papers.arxiv_2212_06004.metricTransitionProb_eigenvector_eq_zero`: probabilistic amplitude
  expansion, transition probabilities in `[0, 1]`, and eigenstate stationarity.
* `Papers.arxiv_2212_06004.spectralProjector_comp`,
  `Papers.arxiv_2212_06004.sum_spectralProjector_eq_one`,
  `Papers.arxiv_2212_06004.hamiltonian_eq_sum_spectralProjector`,
  `Papers.arxiv_2212_06004.erratum_L336_counterexample`: biorthogonal spectral projectors,
  resolution of the identity, and a `2 × 2` non-Hermitian counterexample to the L336 formula.
* `Papers.arxiv_2212_06004.basisIndepMetric_rescale`,
  `Papers.arxiv_2212_06004.basisIndepMetric_equiv`,
  `Papers.arxiv_2212_06004.basisIndepMetric_eq_one_of_isSelfAdjoint`,
  `Papers.arxiv_2212_06004.basisIndepMetric_state_expansion`,
  `Papers.arxiv_2212_06004.metricExpectation_weightedGram_eigenvector`,
  `Papers.arxiv_2212_06004.metricExpectation_basisIndepMetric_eigenvector`: gauge/permutation
  invariance, Hermitian limit `G = 1`, normalized state expansion, and eigenstate expectations.

## Source correspondence

Cites `main-IOP.tex` (`arXiv:2212.06004v2`):
* `\label{sec:indepIP}` (lines 281–365, Eqs.
  `\label{eq:inner_product_def}`–`\label{eq:finalgram}`, Constraints
  `\label{const:1}`–`\label{const:4}`).

## Formalization Notes

* `main-IOP.tex`, line 336: `erratum_L336_counterexample` constructs a
  non-Hermitian `2 × 2` system on `EuclideanSpace ℂ (Fin 2)` with eigenvalues `±1` and
  `⟪L 0, R 0⟫_ℂ = -Complex.I`, proving that `paperProjectorWrong` fails idempotence and
  spectral reconstruction while `spectralProjector` satisfies both.
-/

public section

namespace Papers.arxiv_2212_06004

open Complex ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace

private lemma inner_right_left_mul_self {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (R L : ι → H) (n : ι) :
    ⟪R n, L n⟫_ℂ * ⟪L n, R n⟫_ℂ = (Complex.normSq ⟪L n, R n⟫_ℂ : ℂ) := by
  rw [Complex.normSq_eq_conj_mul_self, inner_conj_symm]

private lemma inner_right_left_of_ne {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {R L : ι → H} (hpair : IsBiorthogonalPair R L) {m n : ι}
    (hmn : m ≠ n) : ⟪R m, L n⟫_ℂ = 0 := by
  rw [← inner_conj_symm, hpair.inner_ne hmn.symm, map_zero]

/-- Diagonal pairing `⟪R n, weightedGramOperator L d (R n)⟫_ℂ = d n * |⟪L n, R n⟫_ℂ|²`. -/
theorem inner_right_weightedGram_self {H ι : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {R L : ι → H} (hpair : IsBiorthogonalPair R L) (d : ι → ℂ)
    (n : ι) :
    ⟪R n, weightedGramOperator L d (R n)⟫_ℂ = d n * (Complex.normSq ⟪L n, R n⟫_ℂ : ℂ) := by
  rw [inner_weightedGramOperator_right, Finset.sum_eq_single n]
  · rw [mul_assoc, inner_right_left_mul_self]
  · intro k _ hkn; rw [hpair.inner_ne hkn, mul_zero]
  · intro hn; exact (hn (Finset.mem_univ n)).elim

/-- Off-diagonal orthogonality `⟪R m, weightedGramOperator L d (R n)⟫_ℂ = 0` for `m ≠ n`. -/
theorem inner_right_weightedGram_ne {H ι : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {R L : ι → H} (hpair : IsBiorthogonalPair R L) (d : ι → ℂ)
    {m n : ι} (hmn : m ≠ n) : ⟪R m, weightedGramOperator L d (R n)⟫_ℂ = 0 := by
  rw [inner_weightedGramOperator_right]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hkn : k = n
  · subst hkn; rw [inner_right_left_of_ne hpair hmn, mul_zero, zero_mul]
  · rw [hpair.inner_ne hkn, mul_zero]

private lemma basisIndepMetric_weights_pos {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {R L : ι → H} (hpair : IsBiorthogonalPair R L) (k : ι) :
    (((‖R k‖ ^ 2 / Complex.normSq ⟪L k, R k⟫_ℂ : ℝ) : ℂ)).im = 0 ∧
      0 < (((‖R k‖ ^ 2 / Complex.normSq ⟪L k, R k⟫_ℂ : ℝ) : ℂ)).re :=
  ⟨Complex.ofReal_im _, by
    rw [Complex.ofReal_re]
    exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr (hpair.right_ne_zero k)))
      (Complex.normSq_pos.mpr (hpair.inner_self_ne_zero k))⟩

section ExpansionAndDiagonalization

variable {H ι : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Matrix element identity (Eq. 306) for an operator expanded in left rank-one dyads
`∑ m, ∑ n, g m n • |L_m⟩⟨L_n|`: `⟪R k, G (R l)⟫_ℂ = g k l * ⟪R k, L k⟫_ℂ * ⟪L l, R l⟫_ℂ`. -/
theorem inner_right_weightedGram_matrix {R L : ι → H} (hpair : IsBiorthogonalPair R L)
    (g : ι → ι → ℂ) (k l : ι) :
    ⟪R k, (∑ m, ∑ n, g m n • InnerProductSpace.rankOne ℂ (L m) (L n)) (R l)⟫_ℂ =
      g k l * ⟪R k, L k⟫_ℂ * ⟪L l, R l⟫_ℂ := by
  classical
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    InnerProductSpace.rankOne_apply, inner_sum, inner_smul_right]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single l]
    · ring
    · intro n _ hnl; rw [hpair.inner_ne hnl, zero_mul, mul_zero]
    · intro hl; exact (hl (Finset.mem_univ l)).elim
  · intro m _ hmk
    exact Finset.sum_eq_zero fun n _ ↦ by
      rw [inner_right_left_of_ne hpair hmk.symm, mul_zero, mul_zero]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

/-- Expansion of any bounded operator `G : H →L[ℂ] H` in left rank-one dyads
`G = ∑ m, ∑ n, g m n • |L_m⟩⟨L_n|` with unique coefficients
`g m n = ⟪R m, G (R n)⟫_ℂ / (⟪R m, L m⟫_ℂ * ⟪L n, R n⟫_ℂ)` (`main-IOP.tex`, Eq. 298). -/
theorem operator_eq_sum_rankOne_left {R L : ι → H} (hpair : IsBiorthogonalPair R L)
    (G : H →L[ℂ] H) :
    G = ∑ m, ∑ n,
      (⟪R m, G (R n)⟫_ℂ / (⟪R m, L m⟫_ℂ * ⟪L n, R n⟫_ℂ)) •
        InnerProductSpace.rankOne ℂ (L m) (L n) := by
  refine hpair.clm_ext_inner_right fun k l ↦ ?_
  rw [inner_right_weightedGram_matrix hpair, mul_assoc,
    div_mul_cancel₀ _ (mul_ne_zero (hpair.inner_right_left_ne_zero k) (hpair.inner_self_ne_zero l))]

/-- Uniqueness of the left rank-one expansion coefficients of `G : H →L[ℂ] H`. -/
theorem operator_eq_sum_rankOne_left_unique {R L : ι → H} (hpair : IsBiorthogonalPair R L)
    {G : H →L[ℂ] H} {g : ι → ι → ℂ}
    (hG : G = ∑ m, ∑ n, g m n • InnerProductSpace.rankOne ℂ (L m) (L n)) (m n : ι) :
    g m n = ⟪R m, G (R n)⟫_ℂ / (⟪R m, L m⟫_ℂ * ⟪L n, R n⟫_ℂ) := by
  have hmat : ⟪R m, G (R n)⟫_ℂ = g m n * (⟪R m, L m⟫_ℂ * ⟪L n, R n⟫_ℂ) := by
    rw [hG, inner_right_weightedGram_matrix hpair, mul_assoc]
  rw [hmat, mul_div_cancel_right₀ _
    (mul_ne_zero (hpair.inner_right_left_ne_zero m) (hpair.inner_self_ne_zero n))]

/-- Diagonalization formula (Eqs. 302–310): if `⟪R k, G (R l)⟫_ℂ = 0` for `k ≠ l`, then
`G = weightedGramOperator L d` with `d n = ⟪R n, G (R n)⟫_ℂ / Complex.normSq ⟪L n, R n⟫_ℂ`. -/
theorem eq_weightedGramOperator_of_orthogonal_right_formula {R L : ι → H}
    (hpair : IsBiorthogonalPair R L) {G : H →L[ℂ] H}
    (horth : ∀ k l, k ≠ l → ⟪R k, G (R l)⟫_ℂ = 0) :
    G = weightedGramOperator L fun n ↦
      ⟪R n, G (R n)⟫_ℂ / (Complex.normSq ⟪L n, R n⟫_ℂ : ℂ) := by
  classical
  refine hpair.clm_ext_inner_right fun k l ↦ ?_
  by_cases hkl : k = l
  · subst hkl
    have hns : (Complex.normSq ⟪L k, R k⟫_ℂ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr (hpair.inner_self_ne_zero k)).ne'
    rw [inner_right_weightedGram_self hpair, div_mul_cancel₀ _ hns]
  · rw [horth k l hkl, inner_right_weightedGram_ne hpair _ hkl]

/-- Characterization of diagonal Gram operators (Eqs. 302–310): `G` makes distinct right
eigenvectors orthogonal iff `G = weightedGramOperator L d` for some `d : ι → ℂ`. -/
theorem eq_weightedGramOperator_of_orthogonal_right {R L : ι → H}
    (hpair : IsBiorthogonalPair R L) (G : H →L[ℂ] H) :
    (∀ k l, k ≠ l → ⟪R k, G (R l)⟫_ℂ = 0) ↔ ∃ d : ι → ℂ, G = weightedGramOperator L d :=
  ⟨fun horth ↦ ⟨_, eq_weightedGramOperator_of_orthogonal_right_formula hpair horth⟩,
    fun ⟨d, hd⟩ _ _ hkl ↦ hd ▸ inner_right_weightedGram_ne hpair d hkl⟩

/-- Symmetry of `weightedGramOperator L d` is equivalent to reality of all weights `d n` (L312). -/
theorem isSymmetric_weightedGramOperator_iff {R L : ι → H} (hpair : IsBiorthogonalPair R L)
    (d : ι → ℂ) :
    (weightedGramOperator L d).IsSymmetric ↔ ∀ n, (d n).im = 0 := by
  refine ⟨fun hsymm n ↦ ?_, fun hd x y ↦ ?_⟩
  · have him : (⟪R n, weightedGramOperator L d (R n)⟫_ℂ).im = 0 := by
      have heq : ⟪R n, weightedGramOperator L d (R n)⟫_ℂ =
          star ⟪R n, weightedGramOperator L d (R n)⟫_ℂ := by
        rw [← starRingEnd_apply, inner_conj_symm]
        exact (hsymm.apply_clm (R n) (R n)).symm
      have hneg := congrArg Complex.im heq
      rw [Complex.star_def, Complex.conj_im] at hneg
      linarith
    rw [inner_right_weightedGram_self hpair, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_add] at him
    exact (mul_eq_zero.mp him).resolve_right
      (Complex.normSq_pos.mpr (hpair.inner_self_ne_zero n)).ne'
  · change ⟪weightedGramOperator L d x, y⟫_ℂ = ⟪x, weightedGramOperator L d y⟫_ℂ
    rw [weightedGramOperator_apply, sum_inner, inner_weightedGramOperator_right]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hd_real : ((d n).re : ℂ) = d n := Complex.ext rfl (hd n).symm
    rw [inner_smul_left, ← hd_real, map_mul, Complex.conj_ofReal, inner_conj_symm]

/-- Gram / frame-operator identification (`main-IOP.tex`, line 312): for nonnegative real
weights `(g n).im = 0` and `0 ≤ (g n).re`, `weightedGramOperator L g` equals the continuous
frame operator of `n ↦ Real.sqrt (g n).re • L n`. -/
theorem weightedGramOperator_eq_frameOp (L : ι → H) {g : ι → ℂ}
    (hg : ∀ n, (g n).im = 0 ∧ 0 ≤ (g n).re) :
    weightedGramOperator L g = FiniteFrame.frameOp ℂ (fun n ↦ Real.sqrt (g n).re • L n) := by
  ext x
  rw [weightedGramOperator_apply, FiniteFrame.frameOp_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hg_eq : ((g n).re : ℂ) = g n := Complex.ext rfl (hg n).1.symm
  have hs : ((Real.sqrt (g n).re : ℝ) : ℂ) * ((Real.sqrt (g n).re : ℝ) : ℂ) = g n := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hg n).2, hg_eq]
  simp_rw [← Complex.coe_smul]
  rw [inner_smul_left, Complex.conj_ofReal, smul_smul]
  congr 1
  calc g n * ⟪L n, x⟫_ℂ
      = (((Real.sqrt (g n).re : ℝ) : ℂ) * ((Real.sqrt (g n).re : ℝ) : ℂ)) * ⟪L n, x⟫_ℂ := by
        rw [hs]
    _ = ((Real.sqrt (g n).re : ℝ) : ℂ) * ⟪L n, x⟫_ℂ * ((Real.sqrt (g n).re : ℝ) : ℂ) := by
        ring

/-- Strict positivity of `weightedGramOperator L d` is equivalent to `d n` being real and
strictly positive for every `n` (`main-IOP.tex`, line 312). -/
theorem isStrictlyPositive_weightedGramOperator_iff [FiniteDimensional ℂ H] [CompleteSpace H]
    {R L : ι → H} (hpair : IsBiorthogonalPair R L) (d : ι → ℂ) :
    IsStrictlyPositive (weightedGramOperator L d) ↔ ∀ n, (d n).im = 0 ∧ 0 < (d n).re := by
  refine ⟨fun hsp ↦ ?_, fun hd ↦ isStrictlyPositive_weightedGramOperator hpair.span_left_eq_top hd⟩
  have him : ∀ n, (d n).im = 0 :=
    (isSymmetric_weightedGramOperator_iff hpair d).mp hsp.isSymmetric
  obtain ⟨c, hc, hcoer⟩ := InnerProductSpace.exists_coercive_bound hsp
  refine fun n ↦ ⟨him n, ?_⟩
  have hdiag : ⟪R n, weightedGramOperator L d (R n)⟫_ℂ =
      (((d n).re * Complex.normSq ⟪L n, R n⟫_ℂ : ℝ) : ℂ) := by
    rw [inner_right_weightedGram_self hpair, Complex.ofReal_mul]
    congr 1
    exact Complex.ext rfl (by simp [him n])
  have hbound : c * ‖R n‖ ^ 2 ≤ (d n).re * Complex.normSq ⟪L n, R n⟫_ℂ := by
    have hcR := hcoer (R n)
    change c * ‖R n‖ ^ 2 ≤ (⟪R n, weightedGramOperator L d (R n)⟫_ℂ).re at hcR
    rwa [hdiag, Complex.ofReal_re] at hcR
  exact pos_of_mul_pos_left
    ((mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr (hpair.right_ne_zero n)))).trans_le hbound)
    (Complex.normSq_pos.mpr (hpair.inner_self_ne_zero n)).le

/-- Specializing `weightedGramOperator L d` to `d = 1` recovers `FiniteFrame.frameOp ℂ L` and
`biorthogonalInner L α β` (`main-IOP.tex`, line 312); when `IsBiorthogonal ℂ L R`, the pairing on
`(R m, R n)` is `δ_{mn}`. -/
theorem weightedGramOperator_one_eq_biorthogonal {R L : ι → H} (hbio : IsBiorthogonal ℂ L R) :
    weightedGramOperator L 1 = FiniteFrame.frameOp ℂ L ∧
      (∀ α β : H, ⟪α, weightedGramOperator L 1 β⟫_ℂ = biorthogonalInner L α β) ∧
      (∀ n, ⟪R n, weightedGramOperator L 1 (R n)⟫_ℂ = 1) ∧
      (∀ m n, m ≠ n → ⟪R m, weightedGramOperator L 1 (R n)⟫_ℂ = 0) := by
  refine ⟨weightedGramOperator_one L, fun α β ↦ by
    rw [weightedGramOperator_one, biorthogonalInner_eq_inner_frameOp], fun n ↦ ?_, fun m n hmn ↦ ?_⟩
  · rw [inner_weightedGramOperator_right, Finset.sum_eq_single n]
    · have h1 : ⟪R n, L n⟫_ℂ = 1 := by rw [← inner_conj_symm, hbio.inner_self n, map_one]
      rw [Pi.one_apply, one_mul, h1, hbio.inner_self n, mul_one]
    · intro k _ hkn; rw [hbio.inner_ne hkn, mul_zero]
    · intro hn; exact (hn (Finset.mem_univ n)).elim
  · rw [inner_weightedGramOperator_right]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hkn : k = n
    · subst hkn
      have h0 : ⟪R m, L k⟫_ℂ = 0 := by rw [← inner_conj_symm, hbio.inner_ne hmn.symm, map_zero]
      rw [h0, mul_zero, zero_mul]
    · rw [hbio.inner_ne hkn, mul_zero]

end ExpansionAndDiagonalization

section ProbabilisticInterpretation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Transition probabilities in any strictly positive metric `G` are real and lie in `[0, 1]`
(`main-IOP.tex`, line 326). -/
theorem metricTransitionProb_mem_Icc {G : H →L[ℂ] H} (hG : IsStrictlyPositive G) {α β : H}
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    (metricTransitionProb G α β).im = 0 ∧
      (metricTransitionProb G α β).re ∈ Set.Icc (0 : ℝ) 1 := by
  let u : MetricAmended G hG := ⟨α⟩
  let v : MetricAmended G hG := ⟨β⟩
  have hu_ne : u ≠ 0 := fun h ↦ hα (congrArg MetricAmended.val h)
  have hv_ne : v ≠ 0 := fun h ↦ hβ (congrArg MetricAmended.val h)
  have hu_sq : ⟪α, G α⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [← MetricAmended.inner_def (Θ := G) (hΘ := hG) u u, inner_self_eq_norm_sq_to_K]; norm_cast
  have hv_sq : ⟪β, G β⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [← MetricAmended.inner_def (Θ := G) (hΘ := hG) v v, inner_self_eq_norm_sq_to_K]; norm_cast
  have huv : ⟪α, G β⟫_ℂ * ⟪β, G α⟫_ℂ = (Complex.normSq ⟪u, v⟫_ℂ : ℂ) := by
    rw [← MetricAmended.inner_def (Θ := G) (hΘ := hG) u v,
      ← MetricAmended.inner_def (Θ := G) (hΘ := hG) v u]
    conv_lhs => rhs; rw [← inner_conj_symm v u]
    exact Complex.mul_conj _
  have hden : 0 < ‖u‖ ^ 2 * ‖v‖ ^ 2 :=
    mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hu_ne)) (sq_pos_of_pos (norm_pos_iff.mpr hv_ne))
  have hcs : Complex.normSq ⟪u, v⟫_ℂ ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    calc Complex.normSq ⟪u, v⟫_ℂ = ‖⟪u, v⟫_ℂ‖ ^ 2 := Complex.normSq_eq_norm_sq _
      _ ≤ (‖u‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm u v) 2
      _ = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by ring
  rw [metricTransitionProb_def, huv, hu_sq, hv_sq, ← Complex.ofReal_mul, ← Complex.ofReal_div]
  exact ⟨Complex.ofReal_im _, by
    rw [Complex.ofReal_re]
    exact ⟨div_nonneg (Complex.normSq_nonneg _) hden.le, div_le_one_of_le₀ hcs hden.le⟩⟩

section IndexedProbabilistic

variable {ι : Type*} [Fintype ι]

/-- For `G = weightedGramOperator L d` with `d n > 0` real, `⟪R n, G (R n)⟫_ℂ` is real and
strictly positive (`(d n).re * |⟪L n, R n⟫_ℂ|^2`), while `⟪R m, G (R n)⟫_ℂ = 0` for `m ≠ n`
(stationarity / vanishing transition probability between distinct eigenstates, L326). -/
theorem inner_right_weightedGram_ne_zero {R L : ι → H} (hpair : IsBiorthogonalPair R L)
    {d : ι → ℂ} (hd : ∀ n, (d n).im = 0 ∧ 0 < (d n).re) (m n : ι) :
    ⟪R n, weightedGramOperator L d (R n)⟫_ℂ =
        (((d n).re * Complex.normSq ⟪L n, R n⟫_ℂ : ℝ) : ℂ) ∧
      (⟪R n, weightedGramOperator L d (R n)⟫_ℂ).im = 0 ∧
      0 < (⟪R n, weightedGramOperator L d (R n)⟫_ℂ).re ∧
      (m ≠ n → ⟪R m, weightedGramOperator L d (R n)⟫_ℂ = 0) := by
  have hdiag : ⟪R n, weightedGramOperator L d (R n)⟫_ℂ =
      (((d n).re * Complex.normSq ⟪L n, R n⟫_ℂ : ℝ) : ℂ) := by
    rw [inner_right_weightedGram_self hpair, Complex.ofReal_mul]
    exact congrArg (· * _) (Complex.ext rfl (by simp [(hd n).1]))
  refine ⟨hdiag, ?_, ?_, fun hmn ↦ inner_right_weightedGram_ne hpair d hmn⟩
  · rw [hdiag, Complex.ofReal_im]
  · rw [hdiag, Complex.ofReal_re]
    exact mul_pos (hd n).2 (Complex.normSq_pos.mpr (hpair.inner_self_ne_zero n))

/-- Transition probabilities in `weightedGramOperator L d` (`d n > 0` real) lie in `[0, 1]`. -/
theorem metricTransitionProb_weightedGram_mem_Icc [FiniteDimensional ℂ H] [CompleteSpace H]
    {R L : ι → H} (hpair : IsBiorthogonalPair R L) {d : ι → ℂ}
    (hd : ∀ n, (d n).im = 0 ∧ 0 < (d n).re) {α β : H} (hα : α ≠ 0) (hβ : β ≠ 0) :
    (metricTransitionProb (weightedGramOperator L d) α β).im = 0 ∧
      (metricTransitionProb (weightedGramOperator L d) α β).re ∈ Set.Icc (0 : ℝ) 1 :=
  metricTransitionProb_mem_Icc (isStrictlyPositive_weightedGramOperator hpair.span_left_eq_top hd)
    hα hβ

/-- Stationarity (`main-IOP.tex`, line 326): transition probability between distinct right
eigenvectors `R m` and `R n` (`m ≠ n`) vanishes in `weightedGramOperator L d`. -/
theorem metricTransitionProb_eigenvector_eq_zero {R L : ι → H} (hpair : IsBiorthogonalPair R L)
    (d : ι → ℂ) {m n : ι} (hmn : m ≠ n) :
    metricTransitionProb (weightedGramOperator L d) (R m) (R n) = 0 := by
  rw [metricTransitionProb_def, inner_right_weightedGram_ne hpair d hmn, zero_mul, zero_div]

/-- Probabilistic-amplitude state expansion and Parseval norm identity (Eqs. 318–323) for any
positive diagonal metric `G = weightedGramOperator L d`. -/
theorem probAmplitude_expansion {R L : ι → H} (hpair : IsBiorthogonalPair R L)
    {G : H →L[ℂ] H} {d : ι → ℂ} (hG : G = weightedGramOperator L d)
    (hd : ∀ n, (d n).im = 0 ∧ 0 < (d n).re) (Ψ : H) :
    let c : ι → ℂ := fun n ↦ ⟪R n, G Ψ⟫_ℂ / ((Real.sqrt (⟪R n, G (R n)⟫_ℂ).re : ℝ) : ℂ)
    Ψ = ∑ n, c n • ((Real.sqrt (⟪R n, G (R n)⟫_ℂ).re)⁻¹ : ℝ) • R n ∧
      ⟪Ψ, G Ψ⟫_ℂ = ((∑ n, Complex.normSq (c n) : ℝ) : ℂ) := by
  intro c
  have hdiag : ∀ n, (⟪R n, G (R n)⟫_ℂ).im = 0 ∧ 0 < (⟪R n, G (R n)⟫_ℂ).re := fun n ↦
    hG ▸ ⟨(inner_right_weightedGram_ne_zero hpair hd n n).2.1,
      (inner_right_weightedGram_ne_zero hpair hd n n).2.2.1⟩
  have hsqrt_sq : ∀ n, ((Real.sqrt (⟪R n, G (R n)⟫_ℂ).re : ℝ) : ℂ) *
      ((Real.sqrt (⟪R n, G (R n)⟫_ℂ).re : ℝ) : ℂ) = ⟪R n, G (R n)⟫_ℂ := fun n ↦ by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hdiag n).2.le]
    exact Complex.ext rfl (hdiag n).1.symm
  have hsqrt_ne : ∀ n, ((Real.sqrt (⟪R n, G (R n)⟫_ℂ).re : ℝ) : ℂ) ≠ 0 := fun n ↦
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hdiag n).2).ne'
  have hG_ne : ∀ n, ⟪R n, G (R n)⟫_ℂ ≠ 0 := fun n h0 ↦ (hdiag n).2.ne' (by rw [h0, Complex.zero_re])
  have hcoeff : ∀ n, c n * (((Real.sqrt (⟪R n, G (R n)⟫_ℂ).re)⁻¹ : ℝ) : ℂ) =
      ⟪L n, Ψ⟫_ℂ / ⟪L n, R n⟫_ℂ := fun n ↦ by
    have hΨ_inner : ⟪R n, G Ψ⟫_ℂ = (⟪L n, Ψ⟫_ℂ / ⟪L n, R n⟫_ℂ) * ⟪R n, G (R n)⟫_ℂ := by
      conv_lhs => rw [← hpair.sum_expansion Ψ]
      rw [map_sum, inner_sum, Finset.sum_eq_single n]
      · rw [map_smul, inner_smul_right]
      · intro k _ hkn
        rw [map_smul, inner_smul_right, hG, inner_right_weightedGram_ne hpair d hkn.symm, mul_zero]
      · intro hn; exact (hn (Finset.mem_univ n)).elim
    dsimp only [c]
    rw [hΨ_inner, Complex.ofReal_inv]
    have hsq : ((Real.sqrt (⟪R n, G (R n)⟫_ℂ).re : ℝ) : ℂ) ^ 2 = ⟪R n, G (R n)⟫_ℂ := by
      rw [sq, hsqrt_sq n]
    field_simp [hsqrt_ne n, hG_ne n]; rw [hsq]
  have hexp_Ψ : Ψ = ∑ n, c n • ((Real.sqrt (⟪R n, G (R n)⟫_ℂ).re)⁻¹ : ℝ) • R n := by
    calc Ψ = ∑ n, (⟪L n, Ψ⟫_ℂ / ⟪L n, R n⟫_ℂ) • R n := (hpair.sum_expansion Ψ).symm
      _ = ∑ n, (c n * (((Real.sqrt (⟪R n, G (R n)⟫_ℂ).re)⁻¹ : ℝ) : ℂ)) • R n :=
          Finset.sum_congr rfl fun n _ ↦ by rw [hcoeff n]
      _ = ∑ n, c n • ((Real.sqrt (⟪R n, G (R n)⟫_ℂ).re)⁻¹ : ℝ) • R n :=
          Finset.sum_congr rfl fun n _ ↦ by rw [mul_smul, Complex.coe_smul]
  refine ⟨hexp_Ψ, ?_⟩
  have hexp_C : Ψ = ∑ n, (c n * (((Real.sqrt (⟪R n, G (R n)⟫_ℂ).re)⁻¹ : ℝ) : ℂ)) • R n := by
    rw [hexp_Ψ]; exact Finset.sum_congr rfl fun n _ ↦ by rw [← Complex.coe_smul, ← mul_smul]
  conv_lhs => rw [hexp_C]
  simp_rw [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_eq_single m]
  · let s : ℂ := ((Real.sqrt (⟪R m, G (R m)⟫_ℂ).re : ℝ) : ℂ)
    have hs_ne : s ≠ 0 := hsqrt_ne m
    have hinv_cancel : (s⁻¹ * s⁻¹) * ⟪R m, G (R m)⟫_ℂ = 1 := by
      calc (s⁻¹ * s⁻¹) * ⟪R m, G (R m)⟫_ℂ = (s⁻¹ * s⁻¹) * (s * s) :=
            congrArg ((s⁻¹ * s⁻¹) * ·) (hsqrt_sq m).symm
        _ = 1 := by field_simp [hs_ne]
    calc starRingEnd ℂ (c m * (((Real.sqrt (⟪R m, G (R m)⟫_ℂ).re)⁻¹ : ℝ) : ℂ)) *
          (c m * (((Real.sqrt (⟪R m, G (R m)⟫_ℂ).re)⁻¹ : ℝ) : ℂ) * ⟪R m, G (R m)⟫_ℂ)
        = (starRingEnd ℂ (c m) * c m) * ((s⁻¹ * s⁻¹) * ⟪R m, G (R m)⟫_ℂ) := by
          rw [map_mul, Complex.conj_ofReal, Complex.ofReal_inv]; ring
      _ = (Complex.normSq (c m) : ℂ) := by
          rw [Complex.normSq_eq_conj_mul_self.symm, hinv_cancel, mul_one]
  · intro n _ hnm
    rw [hG, inner_right_weightedGram_ne hpair d hnm.symm, mul_zero, mul_zero]
  · intro hm; exact (hm (Finset.mem_univ m)).elim

end IndexedProbabilistic

end ProbabilisticInterpretation

section SpectralProjectorsAndMetric

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Orthogonality and idempotence `P_m ∘L P_n = δ_{mn} P_n` (`main-IOP.tex`, line 336). -/
theorem spectralProjector_comp [DecidableEq ι] {R L : ι → H} (hpair : IsBiorthogonalPair R L)
    (m n : ι) :
    (spectralProjector R L m).comp (spectralProjector R L n) =
      if m = n then spectralProjector R L n else 0 := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, spectralProjector_apply, inner_smul_right]
  split_ifs with hmn
  · subst hmn
    rw [spectralProjector_apply]; congr 1
    field_simp [hpair.inner_self_ne_zero m]
  · simp [hpair.inner_ne hmn]

section FiniteProjectors

variable [Fintype ι]

/-- Resolution of the identity `∑ n, spectralProjector R L n = 1`. -/
theorem sum_spectralProjector_eq_one {R L : ι → H} (hpair : IsBiorthogonalPair R L) :
    ∑ n, spectralProjector R L n = 1 := by
  ext x
  simp only [FunLike.coe_sum, Finset.sum_apply, spectralProjector_apply, one_apply_eq_self]
  have heq : (∑ n, ((⟪L n, R n⟫_ℂ)⁻¹ * ⟪L n, x⟫_ℂ) • R n) =
      ∑ n, (⟪L n, x⟫_ℂ / ⟪L n, R n⟫_ℂ) • R n :=
    Finset.sum_congr rfl fun n _ ↦ by rw [inv_mul_eq_div]
  rw [heq, hpair.sum_expansion x]

/-- Spectral decomposition `H_op = ∑ n, E n • spectralProjector R L n` (`main-IOP.tex`, Eq. 334). -/
theorem hamiltonian_eq_sum_spectralProjector {R L : ι → H} (hpair : IsBiorthogonalPair R L)
    (H_op : H →L[ℂ] H) {E : ι → ℂ} (hR : ∀ n, H_op (R n) = E n • R n) :
    H_op = ∑ n, E n • spectralProjector R L n := by
  refine hpair.clm_ext_right fun k ↦ ?_
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    spectralProjector_apply, smul_smul]
  rw [Finset.sum_eq_single k]
  · rw [inv_mul_cancel₀ (hpair.inner_self_ne_zero k), mul_one, hR k]
  · intro n _ hnk; rw [hpair.inner_ne hnk, mul_zero, mul_zero, zero_smul]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

end FiniteProjectors

/-- Explicit `2 × 2` non-Hermitian counterexample to the literal L336 projector formula
`|R_n⟩⟨L_n| / ⟨R_n|L_n⟩` (`main-IOP.tex`, line 336): on `EuclideanSpace ℂ (Fin 2)` with
`H_op = [[1, -2], [0, -1]]`, `R = ![!₂[1, 0], !₂[1, 1]]`, `L = ![!₂[I, -I], !₂[0, 1]]`,
`paperProjectorWrong R L 0` fails idempotence and `∑ E n • paperProjectorWrong R L n ≠ H_op`,
whereas `spectralProjector` satisfies both. -/
theorem erratum_L336_counterexample :
    let e0 : EuclideanSpace ℂ (Fin 2) := !₂[(1 : ℂ), 0]
    let e1 : EuclideanSpace ℂ (Fin 2) := !₂[(0 : ℂ), 1]
    let R : Fin 2 → EuclideanSpace ℂ (Fin 2) := ![!₂[(1 : ℂ), 0], !₂[(1 : ℂ), 1]]
    let L : Fin 2 → EuclideanSpace ℂ (Fin 2) := ![!₂[Complex.I, -Complex.I], !₂[(0 : ℂ), 1]]
    let H_op : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      InnerProductSpace.rankOne ℂ e0 e0 +
        (-2 : ℂ) • InnerProductSpace.rankOne ℂ e0 e1 +
        (-1 : ℂ) • InnerProductSpace.rankOne ℂ e1 e1
    Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) = 2 ∧
      H_op ≠ H_op.adjoint ∧
      H_op (R 0) = (1 : ℂ) • R 0 ∧
      H_op (R 1) = (-1 : ℂ) • R 1 ∧
      IsBiorthogonalPair R L ∧
      ⟪L 0, R 0⟫_ℂ = -Complex.I ∧
      (paperProjectorWrong R L 0).comp (paperProjectorWrong R L 0) ≠ paperProjectorWrong R L 0 ∧
      (1 : ℂ) • paperProjectorWrong R L 0 + (-1 : ℂ) • paperProjectorWrong R L 1 ≠ H_op ∧
      (spectralProjector R L 0).comp (spectralProjector R L 0) = spectralProjector R L 0 ∧
      (1 : ℂ) • spectralProjector R L 0 + (-1 : ℂ) • spectralProjector R L 1 = H_op := by
  intro e0 e1 R L H_op
  have hL0R0 : ⟪L 0, R 0⟫_ℂ = -Complex.I := by
    simp [L, R, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_two]
  have hR0L0 : ⟪R 0, L 0⟫_ℂ = Complex.I := by
    simp [L, R, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_two]
  have hpair : IsBiorthogonalPair R L := by
    rw [isBiorthogonalPair_iff]
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, Submodule.eq_top_iff'.mpr fun x ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;>
        simp_all [L, R, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_two]
    · fin_cases i <;> simp [L, R, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_two]
    · rw [show x = (x 0 - x 1) • R 0 + x 1 • R 1 from by ext j; fin_cases j <;> simp [R]]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have hH0 : H_op (R 0) = (1 : ℂ) • R 0 := by
    ext j; simp only [H_op, add_apply, smul_apply, InnerProductSpace.rankOne_apply,
      PiLp.inner_apply, R, e0, e1, Fin.sum_univ_two]; fin_cases j <;> simp
  have hH1 : H_op (R 1) = (-1 : ℂ) • R 1 := by
    ext j; simp only [H_op, add_apply, smul_apply, InnerProductSpace.rankOne_apply,
      PiLp.inner_apply, R, e0, e1, Fin.sum_univ_two]; fin_cases j <;> simp; norm_num
  have hnonherm : H_op ≠ H_op.adjoint := fun heq ↦ by
    have hpt : ⟪H_op (R 0), e1⟫_ℂ = ⟪R 0, H_op e1⟫_ℂ := by
      calc ⟪H_op (R 0), e1⟫_ℂ = ⟪H_op.adjoint (R 0), e1⟫_ℂ := by rw [← heq]
        _ = ⟪R 0, H_op e1⟫_ℂ := ContinuousLinearMap.adjoint_inner_left H_op e1 (R 0)
    have hlhs : ⟪H_op (R 0), e1⟫_ℂ = 0 := by
      rw [hH0, one_smul]; simp [R, e1, PiLp.inner_apply, Fin.sum_univ_two]
    have hrhs : ⟪R 0, H_op e1⟫_ℂ = -2 := by
      simp only [H_op, add_apply, smul_apply, InnerProductSpace.rankOne_apply, PiLp.inner_apply, R,
        e0, e1, Fin.sum_univ_two]
      simp
    rw [hlhs, hrhs] at hpt; norm_num at hpt
  have hW0 : paperProjectorWrong R L 0 (R 0) = (-1 : ℂ) • R 0 := by
    rw [paperProjectorWrong_apply, hR0L0, hL0R0]; simp
  have hW1 : paperProjectorWrong R L 1 (R 0) = 0 := by
    rw [paperProjectorWrong_apply, hpair.inner_ne (by decide), mul_zero, zero_smul]
  have hspec := hamiltonian_eq_sum_spectralProjector hpair H_op (E := ![1, -1]) fun n ↦ by
    fin_cases n <;> [exact hH0; exact hH1]
  rw [Fin.sum_univ_two] at hspec
  refine ⟨finrank_euclideanSpace_fin, hnonherm, hH0, hH1, hpair, hL0R0, ?_, ?_, ?_, hspec.symm⟩
  · intro heq; have hpt := DFunLike.congr_fun heq (R 0)
    rw [ContinuousLinearMap.comp_apply, hW0, map_smul, hW0, smul_smul] at hpt
    have hcoef := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hpt
    simp [R] at hcoef; norm_num at hcoef
  · intro heq; have hpt := DFunLike.congr_fun heq (R 0)
    simp only [add_apply, smul_apply, hW0, hW1, smul_zero, add_zero, hH0, smul_smul] at hpt
    have hcoef := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hpt
    simp [R] at hcoef; norm_num at hcoef
  · simpa using spectralProjector_comp hpair 0 0

section BasisIndepMetricProperties

variable [Fintype ι]

/-- Gauge/scale invariance of `basisIndepMetric` (Constraint 3): rescaling `R` and `L` by any
nonzero scalars `c, d : ι → ℂ` leaves `basisIndepMetric R L` unchanged. -/
theorem basisIndepMetric_rescale (R L : ι → H) {c d : ι → ℂ}
    (hc : ∀ n, c n ≠ 0) (hd : ∀ n, d n ≠ 0) :
    basisIndepMetric (fun n ↦ c n • R n) (fun n ↦ d n • L n) = basisIndepMetric R L := by
  ext x
  simp only [basisIndepMetric_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hnc : Complex.normSq (c n) ≠ 0 := (Complex.normSq_pos.mpr (hc n)).ne'
  have hnd : Complex.normSq (d n) ≠ 0 := (Complex.normSq_pos.mpr (hd n)).ne'
  have hnum : ‖c n • R n‖ ^ 2 = Complex.normSq (c n) * ‖R n‖ ^ 2 := by
    rw [norm_smul, mul_pow, Complex.sq_norm]
  have hden : Complex.normSq ⟪d n • L n, c n • R n⟫_ℂ =
      Complex.normSq (d n) * Complex.normSq (c n) * Complex.normSq ⟪L n, R n⟫_ℂ := by
    rw [inner_smul_left, inner_smul_right, Complex.normSq_mul, Complex.normSq_mul,
      Complex.normSq_conj]; ring
  have hfrac : (‖c n • R n‖ ^ 2 / Complex.normSq ⟪d n • L n, c n • R n⟫_ℂ : ℝ) =
      (Complex.normSq (d n))⁻¹ * (‖R n‖ ^ 2 / Complex.normSq ⟪L n, R n⟫_ℂ) := by
    rw [hnum, hden]
    by_cases hLR : Complex.normSq ⟪L n, R n⟫_ℂ = 0
    · simp [hLR]
    · field_simp [hnc, hnd, hLR]
  rw [hfrac, Complex.ofReal_mul, Complex.ofReal_inv, inner_smul_left, starRingEnd_apply, smul_smul]
  congr 1
  have hns : (Complex.normSq (d n) : ℂ) = star (d n) * d n := by
    rw [Complex.normSq_eq_conj_mul_self, starRingEnd_apply]
  rw [hns]; field_simp [star_ne_zero.mpr (hd n), hd n]

/-- Permutation invariance of `basisIndepMetric`: reindexing `(R, L)` along `σ : ι' ≃ ι`
preserves `basisIndepMetric`. -/
theorem basisIndepMetric_equiv {ι' : Type*} [Fintype ι'] (R L : ι → H) (σ : ι' ≃ ι) :
    basisIndepMetric (R ∘ σ) (L ∘ σ) = basisIndepMetric R L := by
  ext x; simp only [basisIndepMetric_apply]
  exact σ.sum_comp fun n ↦
    (((‖R n‖ ^ 2 / Complex.normSq ⟪L n, R n⟫_ℂ : ℝ) : ℂ) * ⟪L n, x⟫_ℂ) • L n

/-- Hermitian limit (Constraint 2, `main-IOP.tex`, line 348): for a self-adjoint operator `H_op`
with distinct eigenvalues `E` and biorthogonal right/left eigenbases `(R, L)`,
`basisIndepMetric R L = 1`. -/
theorem basisIndepMetric_eq_one_of_isSelfAdjoint [CompleteSpace H]
    {H_op : H →L[ℂ] H} (hH : IsSelfAdjoint H_op) {E : ι → ℂ} (hE : Function.Injective E)
    {R L : ι → H} (hR : ∀ n, H_op (R n) = E n • R n)
    (hL : ∀ n, H_op.adjoint (L n) = star (E n) • L n)
    (hpair : IsBiorthogonalPair R L) :
    basisIndepMetric R L = 1 := by
  have hE_real : ∀ n, star (E n) = E n := fun n ↦ by
    have h1 : ⟪R n, H_op (R n)⟫_ℂ = E n * ⟪R n, R n⟫_ℂ := by rw [hR n, inner_smul_right]
    have h2 : ⟪R n, H_op (R n)⟫_ℂ = star (E n) * ⟪R n, R n⟫_ℂ := by
      rw [← hH.adjoint_eq, ContinuousLinearMap.adjoint_inner_right, hR n, inner_smul_left,
        starRingEnd_apply]
    exact mul_right_cancel₀ (inner_self_ne_zero.mpr (hpair.right_ne_zero n)) (h2.symm.trans h1)
  have hR_orth : ∀ m n, m ≠ n → ⟪R m, R n⟫_ℂ = 0 := fun m n hmn ↦ by
    have h1 : ⟪R m, H_op (R n)⟫_ℂ = E n * ⟪R m, R n⟫_ℂ := by rw [hR n, inner_smul_right]
    have h2 : ⟪R m, H_op (R n)⟫_ℂ = E m * ⟪R m, R n⟫_ℂ := by
      rw [← hH.adjoint_eq, ContinuousLinearMap.adjoint_inner_right, hR m, inner_smul_left,
        starRingEnd_apply, hE_real m]
    exact (mul_eq_zero.mp (by linear_combination h1.symm.trans h2 :
      (E n - E m) * ⟪R m, R n⟫_ℂ = 0)).resolve_left (sub_ne_zero.mpr (hE.ne hmn.symm))
  have hRL_orth : ∀ m n, m ≠ n → ⟪R m, L n⟫_ℂ = 0 := fun m n hmn ↦ by
    have h1 : ⟪R m, H_op (L n)⟫_ℂ = E n * ⟪R m, L n⟫_ℂ := by
      rw [← hH.adjoint_eq, hL n, hE_real n, inner_smul_right]
    have h2 : ⟪R m, H_op (L n)⟫_ℂ = E m * ⟪R m, L n⟫_ℂ := by
      rw [← hH.adjoint_eq, ContinuousLinearMap.adjoint_inner_right, hR m, inner_smul_left,
        starRingEnd_apply, hE_real m]
    exact (mul_eq_zero.mp (by linear_combination h1.symm.trans h2 :
      (E n - E m) * ⟪R m, L n⟫_ℂ = 0)).resolve_left (sub_ne_zero.mpr (hE.ne hmn.symm))
  have hL_prop : ∀ n, ∃ α : ℂ, α ≠ 0 ∧ L n = α • R n := fun n ↦ by
    let c : ι → ℂ := fun m ↦ ⟪L m, L n⟫_ℂ / ⟪L m, R m⟫_ℂ
    have hexp : ∑ m, c m • R m = L n := hpair.sum_expansion (L n)
    have hc_zero : ∀ k, k ≠ n → c k = 0 := fun k hkn ↦ by
      have hinner : ⟪R k, L n⟫_ℂ = c k * ⟪R k, R k⟫_ℂ := by
        conv_lhs => rw [← hexp]
        rw [inner_sum, Finset.sum_eq_single k (fun m _ hmk ↦ by
          rw [inner_smul_right, hR_orth k m hmk.symm, mul_zero])
          (fun hk ↦ (hk (Finset.mem_univ k)).elim), inner_smul_right]
      rw [hRL_orth k n hkn] at hinner
      exact (mul_eq_zero.mp hinner.symm).resolve_right
        (inner_self_ne_zero.mpr (hpair.right_ne_zero k))
    have hLn : L n = c n • R n := by
      rw [← hexp, Finset.sum_eq_single n (fun k _ hkn ↦ by rw [hc_zero k hkn, zero_smul])
        (fun hn ↦ (hn (Finset.mem_univ n)).elim)]
    exact ⟨c n, fun h0 ↦ hpair.left_ne_zero n (by rwa [h0, zero_smul] at hLn), hLn⟩
  have hP_sa : ∀ n, (spectralProjector R L n).adjoint = spectralProjector R L n := fun n ↦ by
    obtain ⟨α, hα, hLn⟩ := hL_prop n
    have hP_eq : spectralProjector R L n =
        (⟪R n, R n⟫_ℂ)⁻¹ • InnerProductSpace.rankOne ℂ (R n) (R n) := by
      ext x; rw [spectralProjector_apply, smul_apply, InnerProductSpace.rankOne_apply, hLn,
        inner_smul_left, inner_smul_left, starRingEnd_apply, smul_smul]; congr 1
      rw [inv_mul_eq_div, inv_mul_eq_div]; exact mul_div_mul_left _ _ (star_ne_zero.mpr hα)
    rw [hP_eq, map_smulₛₗ, starRingEnd_apply, star_inv₀, InnerProductSpace.adjoint_rankOne]
    have hRR : star ⟪R n, R n⟫_ℂ = ⟪R n, R n⟫_ℂ := by rw [← starRingEnd_apply, inner_conj_symm]
    rw [hRR]
  rw [basisIndepMetric_eq_sum_adjoint_comp_spectralProjector]; classical
  calc ∑ n, (spectralProjector R L n).adjoint.comp (spectralProjector R L n)
      = ∑ n, (spectralProjector R L n).comp (spectralProjector R L n) :=
          Finset.sum_congr rfl fun n _ ↦ by rw [hP_sa n]
    _ = ∑ n, spectralProjector R L n :=
          Finset.sum_congr rfl fun n _ ↦ by simp [spectralProjector_comp hpair n n]
    _ = 1 := sum_spectralProjector_eq_one hpair

/-- Normalized state expansion (Eq. `\label{eq:representation}`, `main-IOP.tex`, Eq. 345) and
Parseval norm identity for `basisIndepMetric R L`. -/
theorem basisIndepMetric_state_expansion {R L : ι → H} (hpair : IsBiorthogonalPair R L) (Ψ : H) :
    let c : ι → ℂ := fun n ↦ ⟪R n, basisIndepMetric R L Ψ⟫_ℂ / ((‖R n‖ : ℝ) : ℂ)
    Ψ = ∑ n, c n • ((‖R n‖⁻¹ : ℝ) : ℂ) • R n ∧
      ⟪Ψ, basisIndepMetric R L Ψ⟫_ℂ = ((∑ n, Complex.normSq (c n) : ℝ) : ℂ) := by
  obtain ⟨hexp, hnorm⟩ := probAmplitude_expansion hpair (basisIndepMetric_def R L)
    (basisIndepMetric_weights_pos hpair) Ψ
  have hsqrt : ∀ n, Real.sqrt (⟪R n, basisIndepMetric R L (R n)⟫_ℂ).re = ‖R n‖ := fun n ↦ by
    rw [inner_right_basisIndepMetric_self hpair n, Complex.ofReal_re,
      Real.sqrt_sq (norm_nonneg (R n))]
  refine ⟨?_, by simpa only [hsqrt] using hnorm⟩
  conv_lhs => rw [hexp]
  exact Finset.sum_congr rfl fun n _ ↦ by simp only [hsqrt n, Complex.coe_smul]

/-- Eigenstate expectation value identity (`main-IOP.tex`, line 363) for any positive diagonal
metric `weightedGramOperator L g`: on `r • R n` (`r ≠ 0`),
`metricExpectation (weightedGramOperator L g) (r • R n) Q` equals `⟪L n, Q (R n)⟫_ℂ / ⟪L n, R n⟫_ℂ`
and agrees with `biorthogonalExpectation L (r • R n) Q`. -/
theorem metricExpectation_weightedGram_eigenvector {R L : ι → H} (hpair : IsBiorthogonalPair R L)
    {g : ι → ℂ} (hg : ∀ k, (g k).im = 0 ∧ 0 < (g k).re) (Q : H →L[ℂ] H) {r : ℂ} (hr : r ≠ 0)
    (n : ι) :
    metricExpectation (weightedGramOperator L g) (r • R n) Q =
        ⟪L n, Q (R n)⟫_ℂ / ⟪L n, R n⟫_ℂ ∧
      metricExpectation (weightedGramOperator L g) (r • R n) Q =
        biorthogonalExpectation L (r • R n) Q := by
  have hg_ne : g n ≠ 0 := fun h0 ↦ (hg n).2.ne' (by rw [h0, Complex.zero_re])
  have hnum : ⟪R n, weightedGramOperator L g (Q (R n))⟫_ℂ =
      g n * ⟪R n, L n⟫_ℂ * ⟪L n, Q (R n)⟫_ℂ := by
    rw [inner_weightedGramOperator_right, Finset.sum_eq_single n (fun k _ hkn ↦ by
      rw [inner_right_left_of_ne hpair hkn.symm, mul_zero, zero_mul])
      (fun hn ↦ (hn (Finset.mem_univ n)).elim)]
  have hmain : metricExpectation (weightedGramOperator L g) (r • R n) Q =
      ⟪L n, Q (R n)⟫_ℂ / ⟪L n, R n⟫_ℂ := by
    rw [metricExpectation_def, map_smul, map_smul, inner_smul_left, inner_smul_right, map_smul,
      inner_smul_left, inner_smul_right, hnum, inner_right_weightedGram_self hpair,
      ← inner_right_left_mul_self]
    field_simp [hr, (map_ne_zero (starRingEnd ℂ)).mpr hr, hg_ne, hpair.inner_right_left_ne_zero n,
      hpair.inner_self_ne_zero n]
  refine ⟨hmain, ?_⟩
  rw [hmain, biorthogonalExpectation_def, biorthogonalInner_def, biorthogonalInner_def,
    associatedVector_def]
  have hassoc : ∑ k, ⟪L k, r • R n⟫_ℂ • L k = (r * ⟪L n, R n⟫_ℂ) • L n := by
    rw [Finset.sum_eq_single n (fun k _ hkn ↦ by
      rw [inner_smul_right, hpair.inner_ne hkn, mul_zero, zero_smul])
      (fun hn ↦ (hn (Finset.mem_univ n)).elim), inner_smul_right]
  rw [hassoc, map_smul, inner_smul_left, inner_smul_left]
  simp_rw [inner_smul_right, starRingEnd_apply, star_mul']
  have h1 : star r ≠ 0 := star_ne_zero.mpr hr
  have h2 : star ⟪L n, R n⟫_ℂ ≠ 0 := star_ne_zero.mpr (hpair.inner_self_ne_zero n)
  field_simp [h1, h2, hpair.inner_self_ne_zero n, hr]

/-- Eigenstate expectation value identity (`main-IOP.tex`, line 363) for `basisIndepMetric R L`.
-/
theorem metricExpectation_basisIndepMetric_eigenvector {R L : ι → H}
    (hpair : IsBiorthogonalPair R L) (Q : H →L[ℂ] H) {r : ℂ} (hr : r ≠ 0) (n : ι) :
    metricExpectation (basisIndepMetric R L) (r • R n) Q =
        ⟪L n, Q (R n)⟫_ℂ / ⟪L n, R n⟫_ℂ ∧
      metricExpectation (basisIndepMetric R L) (r • R n) Q =
        biorthogonalExpectation L (r • R n) Q := by
  rw [basisIndepMetric_def]
  exact metricExpectation_weightedGram_eigenvector hpair (basisIndepMetric_weights_pos hpair) Q hr n

end BasisIndepMetricProperties

end SpectralProjectorsAndMetric

end Papers.arxiv_2212_06004

end
