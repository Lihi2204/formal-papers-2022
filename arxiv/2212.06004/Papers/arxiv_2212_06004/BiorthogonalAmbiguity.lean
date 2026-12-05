module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisabet Edvardsson, J Lukas K König,
   Marcus Stålhammar, "Biorthogonal Renormalization", arXiv:2212.06004 (v1),
   https://arxiv.org/abs/2212.06004. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_06004.Defs

/-!
# Biorthogonal Inner Product, Rescaling Ambiguity, and Eigenstate Invariance (`arXiv:2212.06004v1`)

Formalization of Sections 2.1, 2.2 (general rescaling ambiguity and two-level separation witness),
and 2.3 of *Biorthogonal Renormalization* (`arXiv:2212.06004v1`):
* Coordinate formula, positive definiteness, `MetricAmended` Hilbert space realization,
  transition probabilities in `[0, 1]`, rank-one expansion, and equivalence of biorthogonal
  Hermiticity, `G`-self-adjointness, `MetricAmended.conjIota` self-adjointness, and real
  expectation values.
* Non-uniqueness of eigenvector normalization `R'_n = c_n R_n`, `L'_n = (c_n*)^{-1} L_n`,
  transformed inner products, energy probabilities `energyMeasProb`, Hamiltonian expectations,
  and a two-dimensional separation witness.
* Invariance of biorthogonal expectation values in right eigenstates.

## Source correspondence

Cites `main-IOP.tex` (`arXiv:2212.06004v1`):
* `\label{sec:boip}` (L123–160, `\label{eq:alphadef}`–`\label{eq:EVBO}`): Section 1.
* `\label{sec:compham}` (L162–207, `\label{eq:secondip}`–`\label{eq:second_expvalue}`): Section 2.
* `\label{sec:expvales}` (L241–258): Section 3.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2212_06004

open Complex ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace

/-! ### Section 2.1: The Biorthogonal Inner Product -/

section MatrixRep

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Matrix representation `q_{mn} = ⟪L m, Q (R n)⟫_ℂ` of `Q`. -/
noncomputable def biorthogonalMatrix (R L : ι → H) (Q : H →L[ℂ] H) : Matrix ι ι ℂ :=
  fun m n ↦ ⟪L m, Q (R n)⟫_ℂ

/-- Definitional equation for `biorthogonalMatrix`. -/
theorem biorthogonalMatrix_def (R L : ι → H) (Q : H →L[ℂ] H) :
    biorthogonalMatrix R L Q = fun m n ↦ ⟪L m, Q (R n)⟫_ℂ := by ext m n; rw [biorthogonalMatrix]

/-- Entrywise evaluation of `biorthogonalMatrix`. -/
@[simp, grind =]
theorem biorthogonalMatrix_apply (R L : ι → H) (Q : H →L[ℂ] H) (m n : ι) :
    biorthogonalMatrix R L Q m n = ⟪L m, Q (R n)⟫_ℂ := by rw [biorthogonalMatrix]

end MatrixRep

section BiorthogonalInnerProduct

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]

/-- Biorthogonal coordinate extraction: `⟪L n, ∑ m, a m • R m⟫_ℂ = a n`. -/
theorem inner_left_sum_of_isBiorthogonal {R L : ι → H} (hbio : IsBiorthogonal ℂ L R)
    (a : ι → ℂ) (n : ι) : ⟪L n, ∑ m, a m • R m⟫_ℂ = a n := by
  simp_rw [inner_sum, inner_smul_right]
  rw [Finset.sum_eq_single n]
  · rw [hbio.inner_self n, mul_one]
  · intro m _ hmn; rw [hbio.inner_ne hmn.symm, mul_zero]
  · intro hn; exact (hn (Finset.mem_univ n)).elim

/-- Formula `\label{eq:associated_state}`: `associatedVector L (∑ n, a n • R n) = ∑ n, a n • L n`.
-/
theorem associatedVector_eq_sum_of_isBiorthogonal {R L : ι → H} (hbio : IsBiorthogonal ℂ L R)
    (a : ι → ℂ) : associatedVector L (∑ n, a n • R n) = ∑ n, a n • L n := by
  rw [associatedVector_def]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [inner_left_sum_of_isBiorthogonal hbio]

/-- Coordinate sum formula `\label{eq:firstip}` for `biorthogonalInner L α β`. -/
theorem biorthogonalInner_eq_sum (L : ι → H) (α β : H) :
    biorthogonalInner L α β = ∑ n, starRingEnd ℂ ⟪L n, α⟫_ℂ * ⟪L n, β⟫_ℂ := by
  rw [biorthogonalInner_def, associatedVector_def, sum_inner]
  exact Finset.sum_congr rfl fun n _ ↦ inner_smul_left _ _ _

/-- Coordinate expansion `\label{eq:firstip}` for `α = ∑ n, a n • R n` and `β = ∑ n, b n • R n`.
-/
theorem biorthogonalInner_eq_sum_coeffs {R L : ι → H} (hbio : IsBiorthogonal ℂ L R)
    {a b : ι → ℂ} {α β : H} (hα : α = ∑ n, a n • R n) (hβ : β = ∑ n, b n • R n) :
    biorthogonalInner L α β = ∑ n, starRingEnd ℂ (a n) * b n := by
  rw [biorthogonalInner_eq_sum, hα, hβ]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [inner_left_sum_of_isBiorthogonal hbio, inner_left_sum_of_isBiorthogonal hbio]

/-- Conjugate symmetry of `biorthogonalInner`. -/
theorem biorthogonalInner_conj_symm (L : ι → H) (α β : H) :
    starRingEnd ℂ (biorthogonalInner L α β) = biorthogonalInner L β α := by
  rw [biorthogonalInner_eq_inner_frameOp, biorthogonalInner_eq_inner_frameOp, inner_conj_symm,
    (FiniteFrame.isSymmetric_frameOp (𝕜 := ℂ) L).apply_clm]

/-- Self-pairing `biorthogonalInner L α α` equals `∑ n, Complex.normSq ⟪L n, α⟫_ℂ`. -/
theorem biorthogonalInner_self_eq_sum_normSq (L : ι → H) (α : H) :
    biorthogonalInner L α α = ((∑ n, Complex.normSq ⟪L n, α⟫_ℂ : ℝ) : ℂ) := by
  rw [biorthogonalInner_eq_sum, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun n _ ↦ Complex.normSq_eq_conj_mul_self.symm

/-- Positive definiteness of `biorthogonalInner L α α` for a normalized biorthogonal spanning pair.
-/
theorem biorthogonalInner_self_pos [FiniteDimensional ℂ H] {R L : ι → H}
    (hbio : IsBiorthogonal ℂ L R) (hspan : Submodule.span ℂ (Set.range R) = ⊤)
    {α : H} (hα : α ≠ 0) :
    (biorthogonalInner L α α).im = 0 ∧ 0 < (biorthogonalInner L α α).re := by
  have hspanL := (IsBiorthogonalPair.of_isBiorthogonal hbio hspan).span_left_eq_top
  refine ⟨by rw [biorthogonalInner_self_eq_sum_normSq, Complex.ofReal_im], ?_⟩
  rw [biorthogonalInner_self_eq_sum_normSq, Complex.ofReal_re]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _) fun hzero ↦ hα ?_
  have hL0 : ∀ n, ⟪L n, α⟫_ℂ = 0 := fun n ↦ Complex.normSq_eq_zero.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Complex.normSq_nonneg _).mp hzero.symm
      n (Finset.mem_univ n)
  refine ext_inner_left ℂ fun y ↦ ?_
  have hy : y ∈ Submodule.span ℂ (Set.range L) := hspanL ▸ Submodule.mem_top
  rw [inner_zero_right]
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
    (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hy
  rintro _ ⟨n, rfl⟩; exact hL0 n

/-- Strict positivity of `FiniteFrame.frameOp ℂ L` from normalized biorthogonal spanning `(R, L)`.
-/
theorem isStrictlyPositive_frameOp_of_isBiorthogonal [FiniteDimensional ℂ H] [CompleteSpace H]
    {R L : ι → H} (hbio : IsBiorthogonal ℂ L R) (hspan : Submodule.span ℂ (Set.range R) = ⊤) :
    IsStrictlyPositive (FiniteFrame.frameOp ℂ L) :=
  isStrictlyPositive_frameOp_of_span
    (IsBiorthogonalPair.of_isBiorthogonal hbio hspan).span_left_eq_top

/-- Identification of `biorthogonalInner L` with the `InnerProductSpace` pairing on
`MetricAmended (FiniteFrame.frameOp ℂ L) hsp` (realizing `\mathcal{H}_B`). -/
theorem biorthogonalInner_eq_metricAmended {L : ι → H}
    (hsp : IsStrictlyPositive (FiniteFrame.frameOp ℂ L)) (α β : H) :
    biorthogonalInner L α β =
      ⟪(⟨α⟩ : MetricAmended (FiniteFrame.frameOp ℂ L) hsp), ⟨β⟩⟫_ℂ := by
  rw [biorthogonalInner_eq_inner_frameOp, MetricAmended.inner_def]

/-- Norm-squared ratio formula for `transitionProb L α β`. -/
theorem transitionProb_eq_normSq_div (L : ι → H) (α β : H) :
    transitionProb L α β =
      ((Complex.normSq (biorthogonalInner L α β) /
        ((biorthogonalInner L α α).re * (biorthogonalInner L β β).re) : ℝ) : ℂ) := by
  rw [transitionProb_def, ← biorthogonalInner_conj_symm L α β, Complex.mul_conj]
  have him : ∀ x : H, biorthogonalInner L x x = ((biorthogonalInner L x x).re : ℂ) := fun x ↦ by
    rw [biorthogonalInner_self_eq_sum_normSq, Complex.ofReal_re]
  rw [Complex.ofReal_div, Complex.ofReal_mul, ← him α, ← him β]

/-- Transition probabilities lie in `[0, 1]` by Cauchy–Schwarz in `MetricAmended`. -/
theorem transitionProb_mem_Icc [FiniteDimensional ℂ H] [CompleteSpace H] {R L : ι → H}
    (hbio : IsBiorthogonal ℂ L R) (hspan : Submodule.span ℂ (Set.range R) = ⊤)
    {α β : H} (hα : α ≠ 0) (hβ : β ≠ 0) :
    (transitionProb L α β).im = 0 ∧
      0 ≤ (transitionProb L α β).re ∧ (transitionProb L α β).re ≤ 1 := by
  let hsp := isStrictlyPositive_frameOp_of_isBiorthogonal hbio hspan
  let u : MetricAmended (FiniteFrame.frameOp ℂ L) hsp := ⟨α⟩
  let v : MetricAmended (FiniteFrame.frameOp ℂ L) hsp := ⟨β⟩
  have hu : ‖u‖ ^ 2 = (biorthogonalInner L α α).re := by
    rw [MetricAmended.norm_sq_eq, ← biorthogonalInner_eq_inner_frameOp, RCLike.re_to_complex]
  have hv : ‖v‖ ^ 2 = (biorthogonalInner L β β).re := by
    rw [MetricAmended.norm_sq_eq, ← biorthogonalInner_eq_inner_frameOp, RCLike.re_to_complex]
  have hsq : Complex.normSq (biorthogonalInner L α β) ≤
      (biorthogonalInner L α α).re * (biorthogonalInner L β β).re := by
    calc Complex.normSq (biorthogonalInner L α β) = ‖⟪u, v⟫_ℂ‖ ^ 2 := by
          rw [← biorthogonalInner_eq_metricAmended hsp α β, Complex.normSq_eq_norm_sq]
      _ ≤ (‖u‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm u v) 2
      _ = (biorthogonalInner L α α).re * (biorthogonalInner L β β).re := by rw [mul_pow, hu, hv]
  have hden : 0 < (biorthogonalInner L α α).re * (biorthogonalInner L β β).re :=
    mul_pos (biorthogonalInner_self_pos hbio hspan hα).2
      (biorthogonalInner_self_pos hbio hspan hβ).2
  rw [transitionProb_eq_normSq_div, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, div_nonneg (Complex.normSq_nonneg _) hden.le, div_le_one_of_le₀ hsq hden.le⟩

/-- Rank-one operator expansion `Q = ∑ m, ∑ n, ⟪L m, Q (R n)⟫_ℂ • |R m⟩⟨L n|` (L157). -/
theorem operator_eq_sum_rankOne {R L : ι → H} (hbio : IsBiorthogonal ℂ L R)
    (hspan : Submodule.span ℂ (Set.range R) = ⊤) (Q : H →L[ℂ] H) :
    Q = ∑ m, ∑ n, ⟪L m, Q (R n)⟫_ℂ • InnerProductSpace.rankOne ℂ (R m) (L n) := by
  refine (IsBiorthogonalPair.of_isBiorthogonal hbio hspan).clm_ext_right fun k ↦ ?_
  simp only [sum_apply, smul_apply, InnerProductSpace.rankOne_apply, smul_smul]
  have hinner : ∀ m, (∑ n, (⟪L m, Q (R n)⟫_ℂ * ⟪L n, R k⟫_ℂ) • R m) =
      ⟪L m, Q (R k)⟫_ℂ • R m := fun m ↦ by
    rw [Finset.sum_eq_single k]
    · rw [hbio.inner_self k, mul_one]
    · intro n _ hnk; rw [hbio.inner_ne hnk, mul_zero, zero_smul]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  simp_rw [hinner]
  exact ((IsBiorthogonalPair.sum_expansion_of_isBiorthogonal hbio hspan) (Q (R k))).symm

/-- Equivalence of biorthogonal Hermiticity (`Matrix.IsHermitian (q Q)`), `G`-self-adjointness,
self-adjointness on `MetricAmended`, and real expectation numerators (L159). -/
theorem isHermitian_matrix_iff_isMetricSelfAdjoint [CompleteSpace H]
    {R L : ι → H} (hbio : IsBiorthogonal ℂ L R) (hspan : Submodule.span ℂ (Set.range R) = ⊤)
    (hsp : IsStrictlyPositive (FiniteFrame.frameOp ℂ L)) (Q : H →L[ℂ] H) :
    (Matrix.IsHermitian (biorthogonalMatrix R L Q) ↔
      IsMetricSelfAdjoint (FiniteFrame.frameOp ℂ L) Q) ∧
    (IsMetricSelfAdjoint (FiniteFrame.frameOp ℂ L) Q ↔
      IsSelfAdjoint (MetricAmended.conjIota (FiniteFrame.frameOp ℂ L) hsp Q)) ∧
    (IsSelfAdjoint (MetricAmended.conjIota (FiniteFrame.frameOp ℂ L) hsp Q) ↔
      ∀ α : H, (biorthogonalInner L α (Q α)).im = 0) := by
  let G := FiniteFrame.frameOp ℂ L
  have hL_val : ∀ x y : H, ⟪(MetricAmended.conjIota G hsp Q : MetricAmended G hsp →ₗ[ℂ]
      MetricAmended G hsp) ⟨x⟩, ⟨y⟩⟫_ℂ = biorthogonalInner L (Q x) y := fun x y ↦ by
    rw [ContinuousLinearMap.coe_coe, MetricAmended.conjIota_apply, MetricAmended.inner_def]
    dsimp; rw [← biorthogonalInner_eq_inner_frameOp]
  have hR_val : ∀ x y : H, ⟪⟨x⟩, (MetricAmended.conjIota G hsp Q : MetricAmended G hsp →ₗ[ℂ]
      MetricAmended G hsp) ⟨y⟩⟫_ℂ = biorthogonalInner L x (Q y) := fun x y ↦ by
    rw [ContinuousLinearMap.coe_coe, MetricAmended.conjIota_apply, MetricAmended.inner_def]
    dsimp; rw [← biorthogonalInner_eq_inner_frameOp]
  have h23 : IsMetricSelfAdjoint G Q ↔ IsSelfAdjoint (MetricAmended.conjIota G hsp Q) := by
    rw [isMetricSelfAdjoint_iff, MetricAmended.isSelfAdjoint_conjIota_iff, eq_comm]
  have h34 : IsSelfAdjoint (MetricAmended.conjIota G hsp Q) ↔
      ∀ α : H, (biorthogonalInner L α (Q α)).im = 0 := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric,
      LinearMap.isSymmetric_iff_inner_map_self_real]
    refine ⟨fun h α ↦ ?_, fun h u ↦ ?_⟩
    · have hu := h ⟨α⟩
      rw [hL_val, biorthogonalInner_conj_symm] at hu
      rw [← Complex.conj_eq_iff_im]
      exact (biorthogonalInner_conj_symm L α (Q α)).trans hu.symm
    · have him : starRingEnd ℂ (biorthogonalInner L u.val (Q u.val)) =
          biorthogonalInner L u.val (Q u.val) := Complex.conj_eq_iff_im.mpr (h u.val)
      calc starRingEnd ℂ ⟪(MetricAmended.conjIota G hsp Q : MetricAmended G hsp →ₗ[ℂ]
              MetricAmended G hsp) u, u⟫_ℂ
          = starRingEnd ℂ (biorthogonalInner L (Q u.val) u.val) := by rw [hL_val u.val u.val]
        _ = biorthogonalInner L u.val (Q u.val) := biorthogonalInner_conj_symm _ _ _
        _ = starRingEnd ℂ (biorthogonalInner L u.val (Q u.val)) := him.symm
        _ = biorthogonalInner L (Q u.val) u.val := biorthogonalInner_conj_symm _ _ _
        _ = ⟪(MetricAmended.conjIota G hsp Q : MetricAmended G hsp →ₗ[ℂ]
              MetricAmended G hsp) u, u⟫_ℂ := (hL_val u.val u.val).symm
  have h14 : Matrix.IsHermitian (biorthogonalMatrix R L Q) →
      ∀ α : H, (biorthogonalInner L α (Q α)).im = 0 := by
    intro hH α
    have hQα : Q α = ∑ n, ⟪L n, α⟫_ℂ • Q (R n) := by
      conv_lhs => rw [← IsBiorthogonalPair.sum_expansion_of_isBiorthogonal hbio hspan α]
      simp_rw [map_sum, map_smul]
    have hquad : biorthogonalInner L α (Q α) =
        ∑ m, ∑ n, starRingEnd ℂ ⟪L m, α⟫_ℂ * biorthogonalMatrix R L Q m n * ⟪L n, α⟫_ℂ := by
      rw [biorthogonalInner_eq_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hQα, inner_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by
        rw [inner_smul_right, biorthogonalMatrix_apply]; ring
    rw [← Complex.conj_eq_iff_im, hquad, map_sum]
    simp_rw [map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    have hmn : starRingEnd ℂ (biorthogonalMatrix R L Q n m) = biorthogonalMatrix R L Q m n :=
      hH.apply m n
    rw [hmn]; ring
  have h31 : IsSelfAdjoint (MetricAmended.conjIota G hsp Q) →
      Matrix.IsHermitian (biorthogonalMatrix R L Q) := by
    intro hSA; refine Matrix.IsHermitian.ext fun m n ↦ ?_
    have hsym := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hSA) ⟨R n⟩ ⟨R m⟩
    rw [hL_val, hR_val] at hsym
    have hleft : biorthogonalInner L (Q (R n)) (R m) =
        starRingEnd ℂ (biorthogonalMatrix R L Q m n) := by
      rw [← biorthogonalInner_conj_symm, biorthogonalInner_eq_sum, Finset.sum_eq_single m]
      · rw [hbio.inner_self m, map_one, one_mul, biorthogonalMatrix_apply]
      · intro k _ hkm; rw [hbio.inner_ne hkm, map_zero, zero_mul]
      · intro hm; exact (hm (Finset.mem_univ m)).elim
    have hright : biorthogonalInner L (R n) (Q (R m)) = biorthogonalMatrix R L Q n m := by
      rw [biorthogonalInner_eq_sum, Finset.sum_eq_single n]
      · rw [hbio.inner_self n, map_one, one_mul, biorthogonalMatrix_apply]
      · intro k _ hkn; rw [hbio.inner_ne hkn, map_zero, zero_mul]
      · intro hn; exact (hn (Finset.mem_univ n)).elim
    rw [hleft, hright] at hsym
    rw [← starRingEnd_apply, ← hsym, RingHomCompTriple.comp_apply, RingHom.id_apply]
  exact ⟨⟨fun h ↦ h23.mpr (h34.mpr (h14 h)), fun h ↦ h31 (h23.mp h)⟩, h23, h34⟩

/-- Expectation values of biorthogonally Hermitian operators are real (L159). -/
theorem biorthogonalExpectation_im_eq_zero_of_isHermitian [FiniteDimensional ℂ H] [CompleteSpace H]
    {R L : ι → H} (hbio : IsBiorthogonal ℂ L R) (hspan : Submodule.span ℂ (Set.range R) = ⊤)
    {Q : H →L[ℂ] H} (hQ : Matrix.IsHermitian (biorthogonalMatrix R L Q))
    {α : H} (hα : α ≠ 0) : (biorthogonalExpectation L α Q).im = 0 := by
  let hsp := isStrictlyPositive_frameOp_of_isBiorthogonal hbio hspan
  have heq := isHermitian_matrix_iff_isMetricSelfAdjoint hbio hspan hsp Q
  have him : (biorthogonalInner L α (Q α)).im = 0 :=
    (heq.2.2.mp (heq.2.1.mp (heq.1.mp hQ))) α
  have hden := biorthogonalInner_self_pos hbio hspan hα
  have hnum_eq : biorthogonalInner L α (Q α) = ((biorthogonalInner L α (Q α)).re : ℂ) :=
    Complex.ext rfl him
  have hden_eq : biorthogonalInner L α α = ((biorthogonalInner L α α).re : ℂ) :=
    Complex.ext rfl hden.1
  rw [biorthogonalExpectation_def, hnum_eq, hden_eq, ← Complex.ofReal_div, Complex.ofReal_im]

end BiorthogonalInnerProduct

/-! ### Section 2.2: Rescaling Ambiguity -/

section RescalingAmbiguity

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Rescaled right basis vectors `R'_n = c_n • R_n` (Sec. `\label{sec:compham}`). -/
noncomputable def rescaledRight (R : ι → H) (c : ι → ℂ) (n : ι) : H := c n • R n

/-- Definitional equation for `rescaledRight`. -/
theorem rescaledRight_def (R : ι → H) (c : ι → ℂ) :
    rescaledRight R c = fun n ↦ c n • R n := by funext n; rw [rescaledRight]

/-- Pointwise evaluation of `rescaledRight`. -/
@[simp, grind =]
theorem rescaledRight_apply (R : ι → H) (c : ι → ℂ) (n : ι) :
    rescaledRight R c n = c n • R n := by rw [rescaledRight]

/-- Rescaled left basis vectors `L'_n = (c_n*)^{-1} • L_n` (Sec. `\label{sec:compham}`). -/
noncomputable def rescaledLeft (L : ι → H) (c : ι → ℂ) (n : ι) : H :=
  (starRingEnd ℂ (c n))⁻¹ • L n

/-- Definitional equation for `rescaledLeft`. -/
theorem rescaledLeft_def (L : ι → H) (c : ι → ℂ) :
    rescaledLeft L c = fun n ↦ (starRingEnd ℂ (c n))⁻¹ • L n := by funext n; rw [rescaledLeft]

/-- Pointwise evaluation of `rescaledLeft`. -/
@[simp, grind =]
theorem rescaledLeft_apply (L : ι → H) (c : ι → ℂ) (n : ι) :
    rescaledLeft L c n = (starRingEnd ℂ (c n))⁻¹ • L n := by rw [rescaledLeft]

/-- Left inner product against `rescaledLeft L c n`: `⟪L'_n, α⟫_ℂ = ⟪L_n, α⟫_ℂ / c_n`. -/
theorem inner_rescaledLeft (L : ι → H) (c : ι → ℂ) (n : ι) (α : H) :
    ⟪rescaledLeft L c n, α⟫_ℂ = ⟪L n, α⟫_ℂ / c n := by
  rw [rescaledLeft_apply, inner_smul_left, map_inv₀, RingHomCompTriple.comp_apply,
    RingHom.id_apply, inv_mul_eq_div]

/-- Nonzero rescaling `(c_n R_n, (c_n*)^{-1} L_n)` preserves normalized biorthogonality and
spanning (L164, L169). -/
theorem isBiorthogonal_rescaled {R L : ι → H} (hbio : IsBiorthogonal ℂ L R)
    (hspan : Submodule.span ℂ (Set.range R) = ⊤) {c : ι → ℂ} (hc : ∀ n, c n ≠ 0) :
    IsBiorthogonal ℂ (rescaledLeft L c) (rescaledRight R c) ∧
      Submodule.span ℂ (Set.range (rescaledRight R c)) = ⊤ := by
  classical
  refine ⟨(isBiorthogonal_iff_ite).mpr fun m n ↦ ?_, ?_⟩
  · rw [inner_rescaledLeft, rescaledRight_apply, inner_smul_right]
    split_ifs with hmn
    · subst hmn; rw [hbio.inner_self m, mul_one, div_self (hc m)]
    · rw [hbio.inner_ne hmn, mul_zero, zero_div]
  · have hd : ∀ n, (starRingEnd ℂ (c n))⁻¹ ≠ 0 :=
      fun n ↦ inv_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr (hc n))
    simpa [rescaledRight_def] using
      ((IsBiorthogonalPair.of_isBiorthogonal hbio hspan).rescale hc hd).span_right_eq_top

section Indexed

variable [Fintype ι]

/-- Rescaled basis expansion `\alpha = \sum_n (a_n / c_n) R'_n` with
`a_n / c_n = \langle L'_n | \alpha \rangle` (L172). -/
theorem rescaled_sum_expansion {R L : ι → H} (hbio : IsBiorthogonal ℂ L R)
    (hspan : Submodule.span ℂ (Set.range R) = ⊤) {c : ι → ℂ} (hc : ∀ n, c n ≠ 0)
    {a : ι → ℂ} {α : H} (hα : α = ∑ n, a n • R n) :
    α = ∑ n, (a n / c n) • rescaledRight R c n ∧
      ∀ n, a n / c n = ⟪rescaledLeft L c n, α⟫_ℂ := by
  have hres := isBiorthogonal_rescaled hbio hspan hc
  have hcoord : ∀ n, a n / c n = ⟪rescaledLeft L c n, α⟫_ℂ := fun n ↦ by
    rw [inner_rescaledLeft, hα, inner_left_sum_of_isBiorthogonal hbio]
  refine ⟨?_, hcoord⟩
  have hexp := (IsBiorthogonalPair.sum_expansion_of_isBiorthogonal hres.1 hres.2 α).symm
  simp_rw [← hcoord] at hexp
  exact hexp

/-- Associated vector `\ket{\tilde{\alpha}'}` in the rescaled basis (L176). -/
theorem associatedVector_rescaled (L : ι → H) (c : ι → ℂ) (α : H) :
    associatedVector (rescaledLeft L c) α = ∑ n, (⟪L n, α⟫_ℂ / c n) • rescaledLeft L c n := by
  rw [associatedVector_def]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [inner_rescaledLeft]

/-- Rescaled biorthogonal inner product `\label{eq:secondip}` (L180–182). -/
theorem biorthogonalInner_rescaled_eq (L : ι → H) {c : ι → ℂ} (hc : ∀ n, c n ≠ 0) (α β : H) :
    biorthogonalInner (rescaledLeft L c) α β =
      ∑ n, starRingEnd ℂ ⟪L n, α⟫_ℂ * ⟪L n, β⟫_ℂ / (Complex.normSq (c n) : ℂ) := by
  rw [biorthogonalInner_eq_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [inner_rescaledLeft, inner_rescaledLeft, map_div₀]
  have hns : (Complex.normSq (c n) : ℂ) = starRingEnd ℂ (c n) * c n :=
    Complex.normSq_eq_conj_mul_self
  rw [hns]
  field_simp [hc n, (map_ne_zero (starRingEnd ℂ)).mpr (hc n)]

/-- Energy measurement probability `p_n` in the biorthogonal inner product (L190–197). -/
noncomputable def energyMeasProb (R L : ι → H) (α : H) (n : ι) : ℂ :=
  (⟪L n, α⟫_ℂ * biorthogonalInner L α (R n)) / (biorthogonalInner L α α * ⟪L n, R n⟫_ℂ)

/-- Definitional equation for `energyMeasProb`. -/
theorem energyMeasProb_def (R L : ι → H) (α : H) (n : ι) :
    energyMeasProb R L α n =
      (⟪L n, α⟫_ℂ * biorthogonalInner L α (R n)) / (biorthogonalInner L α α * ⟪L n, R n⟫_ℂ) := by
  rw [energyMeasProb]

/-- Coordinate formula `p_n = |a_n|^2 / ∑_m |a_m|^2` for `energyMeasProb` (L191–192). -/
theorem energyMeasProb_eq {R L : ι → H} (hbio : IsBiorthogonal ℂ L R) (α : H) (n : ι) :
    energyMeasProb R L α n =
      ((Complex.normSq ⟪L n, α⟫_ℂ / ∑ m, Complex.normSq ⟪L m, α⟫_ℂ : ℝ) : ℂ) := by
  rw [energyMeasProb_def, hbio.inner_self n, mul_one, biorthogonalInner_self_eq_sum_normSq]
  have hR : biorthogonalInner L α (R n) = starRingEnd ℂ ⟪L n, α⟫_ℂ := by
    rw [biorthogonalInner_eq_sum, Finset.sum_eq_single n]
    · rw [hbio.inner_self n, mul_one]
    · intro m _ hmn; rw [hbio.inner_ne hmn, mul_zero]
    · intro hn; exact (hn (Finset.mem_univ n)).elim
  rw [hR, Complex.mul_conj, Complex.ofReal_div]

/-- Rescaled energy measurement probability `p'_n` formula (L194–196). -/
theorem energyMeasProb_rescaled_eq {R L : ι → H} (hbio : IsBiorthogonal ℂ L R)
    (hspan : Submodule.span ℂ (Set.range R) = ⊤) {c : ι → ℂ} (hc : ∀ k, c k ≠ 0)
    (α : H) (n : ι) :
    energyMeasProb (rescaledRight R c) (rescaledLeft L c) α n =
      ((Complex.normSq ⟪L n, α⟫_ℂ / Complex.normSq (c n) /
        ∑ m, (Complex.normSq ⟪L m, α⟫_ℂ / Complex.normSq (c m)) : ℝ) : ℂ) := by
  rw [energyMeasProb_eq (isBiorthogonal_rescaled hbio hspan hc).1]
  have hns : ∀ m, Complex.normSq ⟪rescaledLeft L c m, α⟫_ℂ =
      Complex.normSq ⟪L m, α⟫_ℂ / Complex.normSq (c m) := fun m ↦ by
    rw [inner_rescaledLeft, Complex.normSq_div]
  simp_rw [hns]

/-- Hamiltonian expectation value `\langle H \rangle` (L201). -/
theorem biorthogonalExpectation_hamiltonian {R L : ι → H}
    (hbio : IsBiorthogonal ℂ L R) (hspan : Submodule.span ℂ (Set.range R) = ⊤)
    (H_op : H →L[ℂ] H) {E : ι → ℂ} (hR : ∀ n, H_op (R n) = E n • R n) (α : H) :
    biorthogonalExpectation L α H_op =
      (∑ n, E n * (Complex.normSq ⟪L n, α⟫_ℂ : ℂ)) / (∑ n, (Complex.normSq ⟪L n, α⟫_ℂ : ℂ)) := by
  have hHα : H_op α = ∑ n, (⟪L n, α⟫_ℂ * E n) • R n := by
    conv_lhs => rw [← IsBiorthogonalPair.sum_expansion_of_isBiorthogonal hbio hspan α]
    simp_rw [map_sum, map_smul, hR, smul_smul]
  have hnum : biorthogonalInner L α (H_op α) = ∑ n, E n * (Complex.normSq ⟪L n, α⟫_ℂ : ℂ) := by
    rw [biorthogonalInner_eq_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hHα, inner_left_sum_of_isBiorthogonal hbio, Complex.normSq_eq_conj_mul_self]; ring
  rw [biorthogonalExpectation_def, hnum, biorthogonalInner_self_eq_sum_normSq, Complex.ofReal_sum]

/-- Rescaled Hamiltonian expectation value `\langle H \rangle'` (`\label{eq:second_expvalue}`,
L203–204). -/
theorem biorthogonalExpectation_rescaled_hamiltonian {R L : ι → H}
    (hbio : IsBiorthogonal ℂ L R) (hspan : Submodule.span ℂ (Set.range R) = ⊤)
    {c : ι → ℂ} (hc : ∀ n, c n ≠ 0) (H_op : H →L[ℂ] H) {E : ι → ℂ}
    (hR : ∀ n, H_op (R n) = E n • R n) (α : H) :
    biorthogonalExpectation (rescaledLeft L c) α H_op =
      (∑ n, E n * ((Complex.normSq ⟪L n, α⟫_ℂ / Complex.normSq (c n) : ℝ) : ℂ)) /
        (∑ n, ((Complex.normSq ⟪L n, α⟫_ℂ / Complex.normSq (c n) : ℝ) : ℂ)) := by
  have hres := isBiorthogonal_rescaled hbio hspan hc
  have hR' : ∀ n, H_op (rescaledRight R c n) = E n • rescaledRight R c n := fun n ↦ by
    rw [rescaledRight_apply, map_smul, hR n, smul_comm]
  rw [biorthogonalExpectation_hamiltonian hres.1 hres.2 H_op hR' α]
  have hns : ∀ n, Complex.normSq ⟪rescaledLeft L c n, α⟫_ℂ =
      Complex.normSq ⟪L n, α⟫_ℂ / Complex.normSq (c n) := fun n ↦ by
    rw [inner_rescaledLeft, Complex.normSq_div]
  simp_rw [hns]

end Indexed

section SeparationWitness

/-- Real diagonal Hermitian operator `∑ i, E_i |e_i⟩⟨e_i|` on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def diagOpFinTwo (E : Fin 2 → ℝ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  ∑ i : Fin 2, (E i : ℂ) •
    InnerProductSpace.rankOne ℂ (EuclideanSpace.basisFun (Fin 2) ℂ i)
      (EuclideanSpace.basisFun (Fin 2) ℂ i)

/-- Definitional equation for `diagOpFinTwo`. -/
theorem diagOpFinTwo_def (E : Fin 2 → ℝ) :
    diagOpFinTwo E = ∑ i : Fin 2, (E i : ℂ) •
      InnerProductSpace.rankOne ℂ (EuclideanSpace.basisFun (Fin 2) ℂ i)
        (EuclideanSpace.basisFun (Fin 2) ℂ i) := by rw [diagOpFinTwo]

/-- Pointwise evaluation of `diagOpFinTwo`. -/
@[simp, grind =]
theorem diagOpFinTwo_apply (E : Fin 2 → ℝ) (x : EuclideanSpace ℂ (Fin 2)) :
    diagOpFinTwo E x =
      ∑ i : Fin 2, ((E i : ℂ) * x i) • EuclideanSpace.basisFun (Fin 2) ℂ i := by
  rw [diagOpFinTwo_def]
  simp only [sum_apply, smul_apply, InnerProductSpace.rankOne_apply, smul_smul,
    EuclideanSpace.basisFun_inner]

/-- Action of `diagOpFinTwo E` on the standard orthonormal basis vectors. -/
theorem diagOpFinTwo_basis (E : Fin 2 → ℝ) (i : Fin 2) :
    diagOpFinTwo E (EuclideanSpace.basisFun (Fin 2) ℂ i) =
      (E i : ℂ) • EuclideanSpace.basisFun (Fin 2) ℂ i := by
  have horth := orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal
  rw [diagOpFinTwo_apply, Finset.sum_eq_single i]
  · rw [← EuclideanSpace.basisFun_inner (Fin 2) ℂ, horth i i]
    split_ifs with h
    · rw [mul_one]
    · exact (h rfl).elim
  · intro j _ hji
    rw [← EuclideanSpace.basisFun_inner (Fin 2) ℂ, horth j i]
    split_ifs with h
    · exact (hji h).elim
    · rw [mul_zero, zero_smul]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Ambiguity separation witness (L186, L198, L206): on `EuclideanSpace ℂ (Fin 2)`, rescaling
the orthonormal basis by `c = ![1, 2]` strictly changes `(α, α)_B`, `p_0`, and `⟨H_op⟩_B` for
`α = e₀ + e₁` and any real diagonal Hermitian operator `diagOpFinTwo E` with `E 0 ≠ E 1`. -/
theorem ambiguity_separation_witness (E : Fin 2 → ℝ) (hE : E 0 ≠ E 1) :
    let e : Fin 2 → EuclideanSpace ℂ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℂ
    let H_op := diagOpFinTwo E
    let α : EuclideanSpace ℂ (Fin 2) := e 0 + e 1
    let c : Fin 2 → ℂ := ![1, 2]
    IsBiorthogonal ℂ e e ∧ Submodule.span ℂ (Set.range e) = ⊤ ∧
      IsSelfAdjoint H_op ∧ Matrix.IsHermitian (biorthogonalMatrix e e H_op) ∧
      (∀ i, H_op (e i) = (E i : ℂ) • e i) ∧ (∀ i, c i ≠ 0) ∧ α ≠ 0 ∧
      biorthogonalInner e α α ≠ biorthogonalInner (rescaledLeft e c) α α ∧
      energyMeasProb e e α 0 ≠ energyMeasProb (rescaledRight e c) (rescaledLeft e c) α 0 ∧
      biorthogonalExpectation e α H_op ≠ biorthogonalExpectation (rescaledLeft e c) α H_op := by
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  let e : Fin 2 → EuclideanSpace ℂ (Fin 2) := b
  let H_op := diagOpFinTwo E
  let α : EuclideanSpace ℂ (Fin 2) := e 0 + e 1
  let c : Fin 2 → ℂ := ![1, 2]
  have hbio : IsBiorthogonal ℂ e e := b.orthonormal.isBiorthogonal_self
  have hspan : Submodule.span ℂ (Set.range e) = ⊤ := b.toBasis.span_eq
  have hH_eig : ∀ i, H_op (e i) = (E i : ℂ) • e i := diagOpFinTwo_basis E
  have hH_sa : IsSelfAdjoint H_op := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    rw [ContinuousLinearMap.coe_coe, diagOpFinTwo_apply, sum_inner, diagOpFinTwo_apply, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, EuclideanSpace.basisFun_inner,
      ← inner_conj_symm x (EuclideanSpace.basisFun (Fin 2) ℂ i),
      EuclideanSpace.basisFun_inner, map_mul, Complex.conj_ofReal]; ring
  have hH_mat : Matrix.IsHermitian (biorthogonalMatrix e e H_op) := by
    refine Matrix.IsHermitian.ext fun m n ↦ ?_
    rw [biorthogonalMatrix_apply, biorthogonalMatrix_apply, hH_eig, hH_eig, inner_smul_right,
      inner_smul_right, ← starRingEnd_apply, map_mul, Complex.conj_ofReal, inner_conj_symm]
    fin_cases m <;> fin_cases n <;> simp [hbio.inner_ne]
  have hc : ∀ i, c i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [c]
  have hα_coord : ∀ i : Fin 2, ⟪e i, α⟫_ℂ = 1 := fun i ↦ by
    rw [inner_add_right]
    fin_cases i
    · dsimp; rw [hbio.inner_self 0, hbio.inner_ne (by decide), add_zero]
    · dsimp; rw [hbio.inner_ne (by decide), hbio.inner_self 1, zero_add]
  have hα_ne : α ≠ 0 := fun h0 ↦ by
    have h1 := hα_coord 0; rw [h0, inner_zero_right] at h1; exact zero_ne_one h1
  have hns : ∀ i : Fin 2, Complex.normSq ⟪e i, α⟫_ℂ = 1 := fun i ↦ by
    rw [hα_coord i, Complex.normSq_one]
  have hc0 : Complex.normSq (c 0) = 1 := by simp [c]
  have hc1 : Complex.normSq (c 1) = 4 := by simp [c]; norm_num
  have hip1 : biorthogonalInner e α α = 2 := by
    rw [biorthogonalInner_self_eq_sum_normSq, Fin.sum_univ_two, hns 0, hns 1]; norm_num
  have hip2 : biorthogonalInner (rescaledLeft e c) α α = 5 / 4 := by
    rw [biorthogonalInner_rescaled_eq e hc α α, Fin.sum_univ_two]
    simp_rw [← Complex.normSq_eq_conj_mul_self, hns, hc0, hc1]; norm_num
  have hp1 : energyMeasProb e e α 0 = 1 / 2 := by
    rw [energyMeasProb_eq hbio, Fin.sum_univ_two, hns 0, hns 1]; norm_num
  have hp2 : energyMeasProb (rescaledRight e c) (rescaledLeft e c) α 0 = 4 / 5 := by
    rw [energyMeasProb_rescaled_eq hbio hspan hc α 0, Fin.sum_univ_two, hns 0, hns 1, hc0, hc1]
    norm_num
  have hexp1 : biorthogonalExpectation e α H_op = ((E 0 : ℂ) + (E 1 : ℂ)) / 2 := by
    rw [biorthogonalExpectation_hamiltonian hbio hspan H_op hH_eig α, Fin.sum_univ_two,
      Fin.sum_univ_two, hns 0, hns 1]; norm_num
  have hexp2 : biorthogonalExpectation (rescaledLeft e c) α H_op =
      (4 * (E 0 : ℂ) + (E 1 : ℂ)) / 5 := by
    rw [biorthogonalExpectation_rescaled_hamiltonian hbio hspan hc H_op hH_eig α,
      Fin.sum_univ_two, Fin.sum_univ_two, hns 0, hns 1, hc0, hc1]; norm_num; ring
  have hE_ne : (E 0 : ℂ) ≠ (E 1 : ℂ) := fun h ↦ hE (Complex.ofReal_injective h)
  refine ⟨hbio, hspan, hH_sa, hH_mat, hH_eig, hc, hα_ne, ?_, ?_, ?_⟩
  · rw [hip1, hip2]; norm_num
  · rw [hp1, hp2]; norm_num
  · rw [hexp1, hexp2]; intro heq; apply hE_ne; linear_combination -(10 / 3 : ℂ) * heq

end SeparationWitness

end RescalingAmbiguity

/-! ### Section 2.3: Expectation Values in Eigenstates -/

section EigenstateInvariance

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]

/-- Biorthogonal expectation value in `r • R n` for any `IsBiorthogonalPair` (unnormalized). -/
theorem biorthogonalExpectation_eigenvector_of_pair {R L : ι → H}
    (hpair : IsBiorthogonalPair R L) (Q : H →L[ℂ] H) (n : ι) {r : ℂ} (hr : r ≠ 0) :
    biorthogonalExpectation L (r • R n) Q = ⟪L n, Q (R n)⟫_ℂ / ⟪L n, R n⟫_ℂ := by
  have hinner : ∀ y : H, biorthogonalInner L (r • R n) y =
      starRingEnd ℂ r * starRingEnd ℂ ⟪L n, R n⟫_ℂ * ⟪L n, y⟫_ℂ := fun y ↦ by
    rw [biorthogonalInner_eq_sum, Finset.sum_eq_single n]
    · rw [inner_smul_right, map_mul]
    · intro k _ hkn; rw [inner_smul_right, hpair.inner_ne hkn, mul_zero, map_zero, zero_mul]
    · intro hn; exact (hn (Finset.mem_univ n)).elim
  rw [biorthogonalExpectation_def, hinner (Q (r • R n)), hinner (r • R n),
    map_smul, inner_smul_right, inner_smul_right]
  have hd := hpair.inner_self_ne_zero n
  field_simp [hr, (map_ne_zero (starRingEnd ℂ)).mpr hr, hd,
    (map_ne_zero (starRingEnd ℂ)).mpr hd]
  rw [mul_div_cancel_left₀ _ ((map_ne_zero (starRingEnd ℂ)).mpr hd)]

/-- Biorthogonal expectation value in `r • R n` for normalized `(R, L)` (`L249`). -/
theorem biorthogonalExpectation_eigenvector {R L : ι → H}
    (hbio : IsBiorthogonal ℂ L R) (hspan : Submodule.span ℂ (Set.range R) = ⊤)
    (Q : H →L[ℂ] H) (n : ι) {r : ℂ} (hr : r ≠ 0) :
    biorthogonalExpectation L (r • R n) Q = ⟪L n, Q (R n)⟫_ℂ := by
  rw [biorthogonalExpectation_eigenvector_of_pair
    (IsBiorthogonalPair.of_isBiorthogonal hbio hspan) Q n hr, hbio.inner_self n, div_one]

/-- Expectation-value invariance in eigenstates under basis rescaling (L249). -/
theorem biorthogonalExpectation_rescaled_eigenvector {R L : ι → H}
    (hbio : IsBiorthogonal ℂ L R) (hspan : Submodule.span ℂ (Set.range R) = ⊤)
    (Q : H →L[ℂ] H) (n : ι) {r : ℂ} (hr : r ≠ 0) {c : ι → ℂ} (hc : ∀ k, c k ≠ 0) :
    biorthogonalExpectation (rescaledLeft L c) ((r / c n) • rescaledRight R c n) Q =
      biorthogonalExpectation L (r • R n) Q := by
  have hres := isBiorthogonal_rescaled hbio hspan hc
  rw [biorthogonalExpectation_eigenvector hres.1 hres.2 Q n (div_ne_zero hr (hc n)),
    biorthogonalExpectation_eigenvector hbio hspan Q n hr,
    inner_rescaledLeft, rescaledRight_apply, map_smul, inner_smul_right,
    mul_div_cancel_left₀ _ (hc n)]

/-- Invariance of Hamiltonian eigenvalue expectation values in eigenstates under rescaling (L245).
-/
theorem biorthogonalExpectation_hamiltonian_eigenvector {R L : ι → H}
    (hbio : IsBiorthogonal ℂ L R) (hspan : Submodule.span ℂ (Set.range R) = ⊤)
    (H_op : H →L[ℂ] H) {E : ι → ℂ} (hR : ∀ k, H_op (R k) = E k • R k)
    (n : ι) {r : ℂ} (hr : r ≠ 0) {c : ι → ℂ} (hc : ∀ k, c k ≠ 0) :
    biorthogonalExpectation (rescaledLeft L c) (r • R n) H_op = E n ∧
      biorthogonalExpectation L (r • R n) H_op = E n := by
  have heq : (r / c n) • rescaledRight R c n = r • R n := by
    rw [rescaledRight_apply, smul_smul, div_mul_cancel₀ _ (hc n)]
  have horig : biorthogonalExpectation L (r • R n) H_op = E n := by
    rw [biorthogonalExpectation_eigenvector hbio hspan H_op n hr, hR n, inner_smul_right,
      hbio.inner_self n, mul_one]
  refine ⟨?_, horig⟩
  rw [← heq, biorthogonalExpectation_rescaled_eigenvector hbio hspan H_op n hr hc, horig]

end EigenstateInvariance

end Papers.arxiv_2212_06004

end
