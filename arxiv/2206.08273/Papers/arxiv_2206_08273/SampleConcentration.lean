module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangxi Li, Ruilin Ye, Xuanqiang Zhao, and
   Xin Wang, "Concentration of Data Encoding in Parameterized Quantum Circuits",
   arXiv:2206.08273 (v1), https://arxiv.org/abs/2206.08273, Advances in Neural Information
   Processing Systems (NeurIPS), 2022, 35: 19456-19469. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2206_08273.GeneralCircuit
public import Papers.arxiv_2206_08273.SpectralBounds

/-!
# Empirical Sample Concentration for Quantum Data Encoding

Formalization under standard Lean axioms of the finite-sample concentration bound (Corollary 1)
from *Concentration of Data Encoding in Parameterized Quantum Circuits* (`arXiv:2206.08273v1`,
Section 2.2 and Supplementary Material Appendix C).

## Main declarations

- Empirical states: `empiricalAverageState`, `empiricalAverageState_def`,
  `empiricalAverageState_apply`, `isDensityMatrix_empiricalAverageState`,
  `observableExpectation_empiricalAverageState`, `norm_apply_le_one_of_isDensityMatrix`,
  `integrable_matrix_of_isDensityMatrix`, `integrable_empiricalAverageState`,
  `integral_empiricalAverageState`, `integral_empiricalAverageState_eq`.
- Observable bounds: `re_trace_mul_nonneg_of_posSemidef`,
  `observableExpectation_mem_Icc_of_posSemidef`, `abs_observableExpectation_le_one`,
  `im_trace_mul_eq_zero_of_isHermitian`, `norm_trace_mul_eq_abs_re_of_isHermitian`.
- Block independence & Hoeffding: `iIndepFun_comp_blocks`, `hoeffding_sum_sub_integral_ge_le`,
  `hoeffding_abs_sum_sub_integral_ge_le`, `hoeffding_abs_empiricalMean_sub_integral_le`,
  `hoeffding_empiricalMean_sub_integral_le`.
- Corollary 1: `exp_neg_depth_mul_sq_le_of_depth_ge`, `empirical_vs_expected_concentration`,
  `coro_probability`, `coro_probability_norm`.

## Source correspondence

- Section 2.2, Corollary 1 (Eq. (8), lines 308–314) & Appendix C (Corollary 1, Eqs. (S62)–(S70),
  lines 1098–1140 of `arXiv_v1.tex`): `empiricalAverageState`, `iIndepFun_comp_blocks`,
  `hoeffding_abs_empiricalMean_sub_integral_le`, `exp_neg_depth_mul_sq_le_of_depth_ge`,
  `empirical_vs_expected_concentration`, `coro_probability`.
-/

public section

namespace Papers.arxiv_2206_08273

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal ComplexOrder Matrix.Norms.L2Operator

/-! ### Empirical Average Quantum State -/

section EmpiricalAverage

/-- The empirical average quantum state $\frac{1}{|\iota|} \sum_{m \in \iota} \rho_m$. -/
noncomputable def empiricalAverageState {ι ι' : Type*} [Fintype ι]
    (ρ : ι → Matrix ι' ι' ℂ) : Matrix ι' ι' ℂ :=
  ((Fintype.card ι : ℝ)⁻¹ : ℂ) • ∑ m : ι, ρ m

/-- Definitional expansion of `empiricalAverageState`. -/
theorem empiricalAverageState_def {ι ι' : Type*} [Fintype ι] (ρ : ι → Matrix ι' ι' ℂ) :
    empiricalAverageState ρ = ((Fintype.card ι : ℝ)⁻¹ : ℂ) • ∑ m : ι, ρ m := by rfl

/-- Entrywise evaluation of `empiricalAverageState`. -/
@[simp, grind =]
theorem empiricalAverageState_apply {ι ι' : Type*} [Fintype ι]
    (ρ : ι → Matrix ι' ι' ℂ) (r c : ι') :
    empiricalAverageState ρ r c = ((Fintype.card ι : ℝ)⁻¹ : ℂ) * ∑ m : ι, ρ m r c := by
  simp [empiricalAverageState_def, Matrix.sum_apply]

/-- The empirical average of a nonempty finite family of density matrices is a density matrix. -/
theorem isDensityMatrix_empiricalAverageState {ι ι' : Type*} [Fintype ι] [Nonempty ι]
    [Fintype ι'] {ρ : ι → Matrix ι' ι' ℂ} (hρ : ∀ m : ι, (ρ m).IsDensityMatrix) :
    (empiricalAverageState ρ).IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨?_, ?_⟩
  · have hsum_psd : (∑ m : ι, ρ m).PosSemidef := Finset.sum_induction ρ (fun A ↦ A.PosSemidef)
      (fun _ _ hA hB ↦ hA.add hB) Matrix.PosSemidef.zero fun m _ ↦ (hρ m).posSemidef
    rw [empiricalAverageState_def, ← Complex.ofReal_inv, ← RCLike.ofReal_eq_complex_ofReal,
      ← RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact hsum_psd.smul (by positivity)
  · rw [empiricalAverageState_def, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul,
      Finset.sum_congr rfl fun m _ ↦ (hρ m).trace, Finset.sum_const, Finset.card_univ,
      nsmul_one, ← Complex.ofReal_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), Complex.ofReal_one]

/-- Linearity of `observableExpectation` with respect to `empiricalAverageState`. -/
theorem observableExpectation_empiricalAverageState {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (H : Matrix ι' ι' ℂ) (ρ : ι → Matrix ι' ι' ℂ) :
    observableExpectation H (empiricalAverageState ρ) =
      (Fintype.card ι : ℝ)⁻¹ * ∑ m : ι, observableExpectation H (ρ m) := by
  simp_rw [observableExpectation_def, empiricalAverageState_def, Matrix.mul_smul, Matrix.mul_sum,
    Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum]

/-- Every entry of a complex density matrix has norm at most one. -/
theorem norm_apply_le_one_of_isDensityMatrix {ι : Type*} [Fintype ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsDensityMatrix) (i j : ι) : ‖ρ i j‖ ≤ 1 := by
  have hdiag (k : ι) : 0 ≤ (ρ k k).re ∧ (ρ k k).im = 0 ∧ (ρ k k).re ≤ 1 := by
    have hk := RCLike.nonneg_iff.mp (hρ.posSemidef.diag_nonneg (i := k))
    have htr : (ρ k k).re ≤ ∑ k' : ι, (ρ k' k').re := Finset.single_le_sum (fun k' _ ↦
      (RCLike.nonneg_iff.mp (hρ.posSemidef.diag_nonneg (i := k'))).1) (Finset.mem_univ k)
    have hre : ∑ k' : ι, (ρ k' k').re = 1 := by
      simpa [Matrix.trace, Complex.re_sum] using congrArg Complex.re hρ.trace
    exact ⟨hk.1, hk.2, htr.trans_eq hre⟩
  have hdet := RCLike.nonneg_iff.mp ((hρ.posSemidef.submatrix ![i, j]).det_nonneg) |>.1
  simp only [Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at hdet
  have hji : ρ j i = star (ρ i j) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hρ.isHermitian.eq j) i).symm
  have hprod_re : (ρ i i * ρ j j).re = (ρ i i).re * (ρ j j).re := by
    simp [Complex.mul_re, (hdiag i).2.1, (hdiag j).2.1]
  have hsq_re : (ρ i j * ρ j i).re = ‖ρ i j‖ ^ 2 := by
    rw [hji, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [RCLike.re_eq_complex_re, Complex.sub_re, hprod_re, hsq_re, sub_nonneg] at hdet
  have hsq1 : ‖ρ i j‖ ^ 2 ≤ 1 := hdet.trans
    ((mul_le_mul (hdiag i).2.2 (hdiag j).2.2 (hdiag j).1 zero_le_one).trans_eq (one_mul 1))
  nlinarith [norm_nonneg (ρ i j)]

/-- On a finite measure space, any a.e.-measurable family of density matrices is Bochner
integrable. -/
theorem integrable_matrix_of_isDensityMatrix {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ρ : Ω → Matrix ι ι ℂ} (hρ_meas : AEMeasurable ρ P)
    (hρ_dm : ∀ ω, (ρ ω).IsDensityMatrix) : Integrable ρ P :=
  integrable_matrix_of_norm_bound hρ_meas fun ω r c ↦
    norm_apply_le_one_of_isDensityMatrix (hρ_dm ω) r c

/-- The empirical average of Bochner-integrable random matrices is Bochner integrable. -/
theorem integrable_empiricalAverageState {ι ι' Ω : Type*} [Fintype ι] [Fintype ι']
    [DecidableEq ι'] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ρ : ι → Ω → Matrix ι' ι' ℂ}
    (hρ : ∀ m : ι, Integrable (ρ m) P) :
    Integrable (fun ω ↦ empiricalAverageState (fun m ↦ ρ m ω)) P := by
  simp_rw [empiricalAverageState_def]
  exact (integrable_finsetSum Finset.univ fun m _ ↦ hρ m).smul (((Fintype.card ι : ℝ)⁻¹ : ℂ))

/-- Bochner expectation commutes with `empiricalAverageState`. -/
theorem integral_empiricalAverageState {ι ι' Ω : Type*} [Fintype ι] [Fintype ι']
    [DecidableEq ι'] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ρ : ι → Ω → Matrix ι' ι' ℂ}
    (hρ : ∀ m : ι, Integrable (ρ m) P) :
    ∫ ω, empiricalAverageState (fun m ↦ ρ m ω) ∂P =
      empiricalAverageState (fun m ↦ ∫ ω, ρ m ω ∂P) := by
  simp_rw [empiricalAverageState_def]
  rw [integral_smul, integral_finsetSum Finset.univ fun m _ ↦ hρ m]

/-- The Bochner expectation of an empirical average of `M > 0` random matrices sharing a common
expectation `ρbar` equals `ρbar`. -/
theorem integral_empiricalAverageState_eq {Ω ι' : Type*} [Fintype ι'] [DecidableEq ι']
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {M : ℕ} (hM : 0 < M)
    {ρ : Fin M → Ω → Matrix ι' ι' ℂ} {ρbar : Matrix ι' ι' ℂ}
    (hρ : ∀ m : Fin M, Integrable (ρ m) P) (hmean : ∀ m : Fin M, ∫ ω, ρ m ω ∂P = ρbar) :
    ∫ ω, empiricalAverageState (fun m ↦ ρ m ω) ∂P = ρbar := by
  rw [integral_empiricalAverageState hρ, empiricalAverageState_def]
  simp_rw [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ M ρbar, smul_smul]
  rw [← Complex.ofReal_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hM.ne'), Complex.ofReal_one, one_smul]

end EmpiricalAverage

/-! ### Positivity and Bounded Observable Expectation -/

section ObservableBounds

/-- For positive semidefinite complex matrices `A` and `B`, `0 ≤ (A * B).trace.re`. -/
theorem re_trace_mul_nonneg_of_posSemidef {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  classical
  let V : Matrix ι ι ℂ := (hB.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  let D : Matrix ι ι ℂ := diagonal (RCLike.ofReal ∘ hB.isHermitian.eigenvalues)
  have hBspec : B = V * D * Vᴴ := by
    simpa [V, D, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
      hB.isHermitian.spectral_theorem
  have htr : (A * B).trace = (Vᴴ * A * V * D).trace := by
    rw [hBspec]; simp only [← Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  have hdiag (i : ι) : 0 ≤ ((Vᴴ * A * V) i i).re :=
    (RCLike.nonneg_iff.mp ((hA.conjTranspose_mul_mul_same V).diag_nonneg (i := i))).1
  rw [htr, Matrix.trace, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_diagonal, Function.comp_apply,
    RCLike.ofReal_eq_complex_ofReal, Complex.re_mul_ofReal, D]
  exact mul_nonneg (hdiag i) (hB.eigenvalues_nonneg i)

/-- For a POVM-like effect `0 ≤ A ≤ 1` and a density matrix `ρ`,
`observableExpectation A ρ ∈ Set.Icc 0 1`. -/
theorem observableExpectation_mem_Icc_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A ρ : Matrix ι ι ℂ} (hA : A.PosSemidef) (hA1 : (1 - A).PosSemidef)
    (hρ : ρ.IsDensityMatrix) :
    observableExpectation A ρ ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [observableExpectation_def]; exact re_trace_mul_nonneg_of_posSemidef hA hρ.posSemidef
  · have h1 := re_trace_mul_nonneg_of_posSemidef hA1 hρ.posSemidef
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hρ.trace, Complex.sub_re,
      Complex.one_re, sub_nonneg] at h1
    rwa [observableExpectation_def]

/-- For a Hermitian observable `H` with eigenvalues in `[-1, 1]` and a density matrix `ρ`,
`|observableExpectation H ρ| ≤ 1`. -/
theorem abs_observableExpectation_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H ρ : Matrix ι ι ℂ} (hH : H.IsHermitian) (hHeig : ∀ i, |hH.eigenvalues i| ≤ 1)
    (hρ : ρ.IsDensityMatrix) :
    |observableExpectation H ρ| ≤ 1 := by
  rw [observableExpectation_def]
  exact (abs_re_trace_mul_le_traceNorm hH hHeig hρ.isHermitian).trans_eq
    (by rw [hρ.posSemidef.traceNorm_eq_re_trace, hρ.re_trace])

/-- The trace of a product of two complex Hermitian matrices has zero imaginary part. -/
theorem im_trace_mul_eq_zero_of_isHermitian {ι : Type*} [Fintype ι]
    {H Δ : Matrix ι ι ℂ} (hH : H.IsHermitian) (hΔ : Δ.IsHermitian) :
    ((H * Δ).trace).im = 0 := by
  have hconj : star (H * Δ).trace = (H * Δ).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hΔ.eq, hH.eq,
      Matrix.trace_mul_comm]
  have him := congrArg Complex.im hconj
  simp only [RCLike.star_def, Complex.conj_im] at him; linarith

/-- For two complex Hermitian matrices `H` and `Δ`, `‖(H * Δ).trace‖ = |((H * Δ).trace).re|`. -/
theorem norm_trace_mul_eq_abs_re_of_isHermitian {ι : Type*} [Fintype ι]
    {H Δ : Matrix ι ι ℂ} (hH : H.IsHermitian) (hΔ : Δ.IsHermitian) :
    ‖(H * Δ).trace‖ = |((H * Δ).trace).re| := by
  rw [← Complex.re_add_im (H * Δ).trace, im_trace_mul_eq_zero_of_isHermitian hH hΔ,
    Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real, Real.norm_eq_abs]; simp

end ObservableBounds

/-! ### Block Independence and Hoeffding Concentration -/

section Hoeffding

/-- Measurable block transformations of disjoint rows `m ↦ (m, ·)` of a mutually independent
array `X : ι × κ → Ω → β` form a mutually independent family indexed by `ι`. -/
theorem iIndepFun_comp_blocks {ι κ Ω β γ : Type*} [Finite κ]
    [MeasurableSpace β] [MeasurableSpace γ] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : ι × κ → Ω → β} (hX : iIndepFun X P) (hmX : ∀ p : ι × κ, AEMeasurable (X p) P)
    {g : ι → (κ → β) → γ} (hg : ∀ m : ι, Measurable (g m)) :
    iIndepFun (fun m ω ↦ g m (fun k ↦ X (m, k) ω)) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  induction S using Finset.induction_on with
  | empty => simp [measure_univ]
  | @insert m₀ S hm₀ ih =>
    have hsets_S : ∀ m ∈ S, MeasurableSet (sets m) :=
      fun m hm ↦ hsets m (Finset.mem_insert_of_mem hm)
    have hind : IndepFun (fun ω ↦ g m₀ (fun k ↦ X (m₀, k) ω))
        (fun ω (m : S) ↦ g m.1 (fun k ↦ X (m.1, k) ω)) P := by
      refine indepFun_comp_of_disjoint hX hmX
        (e₁ := fun k : κ ↦ (m₀, k)) (e₂ := fun p : S × κ ↦ (p.1.1, p.2))
        (fun k p h ↦ hm₀ ((Prod.mk.inj h).1.symm ▸ p.1.2)) (hg m₀)
        (measurable_pi_iff.mpr fun m ↦ (hg m.1).comp
          (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (m, k)))
    let T₁ : Set γ := sets m₀
    let T₂ : Set (S → γ) := Set.univ.pi (fun m : S ↦ sets m.1)
    have hinter_eq : (⋂ m ∈ insert m₀ S, (fun ω ↦ g m (fun k ↦ X (m, k) ω)) ⁻¹' sets m) =
        ((fun ω ↦ g m₀ (fun k ↦ X (m₀, k) ω)) ⁻¹' T₁) ∩
          ((fun ω (m : S) ↦ g m.1 (fun k ↦ X (m.1, k) ω)) ⁻¹' T₂) := by
      ext ω; simp [T₁, T₂, Finset.mem_insert]
    have hpre₂ : ((fun ω (m : S) ↦ g m.1 (fun k ↦ X (m.1, k) ω)) ⁻¹' T₂) =
        (⋂ m ∈ S, (fun ω ↦ g m (fun k ↦ X (m, k) ω)) ⁻¹' sets m) := by ext ω; simp [T₂]
    rw [hinter_eq, hind.measure_inter_preimage_eq_mul T₁ T₂
        (hsets m₀ (Finset.mem_insert_self m₀ S)) (MeasurableSet.univ_pi fun m ↦ hsets_S m.1 m.2),
      hpre₂, ih hsets_S, Finset.prod_insert hm₀]

/-- One-sided Hoeffding inequality for sums of bounded mutually independent random variables. -/
theorem hoeffding_sum_sub_integral_ge_le {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Y : ι → Ω → ℝ} (hY_indep : iIndepFun Y P) (hmY : ∀ m, AEMeasurable (Y m) P)
    {a b : ℝ} (hYb : ∀ m, ∀ᵐ ω ∂P, Y m ω ∈ Set.Icc a b) (s : Finset ι) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ ∑ m ∈ s, (Y m ω - P[Y m])} ≤
      Real.exp (-2 * t ^ 2 / ((s.card : ℝ) * (b - a) ^ 2)) := by
  have : IsProbabilityMeasure P := hY_indep.isProbabilityMeasure
  let c : ℝ≥0 := (‖b - a‖₊ / 2) ^ 2
  have hZ_indep : iIndepFun (fun m ω ↦ Y m ω - P[Y m]) P := by
    simpa only [Function.comp_def] using
      hY_indep.comp (fun m y ↦ y - P[Y m]) (fun _ ↦ measurable_sub_const _)
  have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hZ_indep
    (c := fun _ ↦ c) (s := s) (fun m _ ↦ hasSubgaussianMGF_of_mem_Icc (hmY m) (hYb m)) ht
  have hexp : -t ^ 2 / (2 * ((∑ _ ∈ s, c : ℝ≥0) : ℝ)) =
      -2 * t ^ 2 / ((s.card : ℝ) * (b - a) ^ 2) := by
    have hc : (c : ℝ) = (b - a) ^ 2 / 4 := by
      simp only [c, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
        Real.norm_eq_abs]
      rw [div_pow, sq_abs]; norm_num
    rw [Finset.sum_const, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, hc]
    by_cases hzero : (s.card : ℝ) * (b - a) ^ 2 = 0
    · rw [hzero, show 2 * ((s.card : ℝ) * ((b - a) ^ 2 / 4)) = 0 by linarith, div_zero, div_zero]
    · field_simp [hzero]; ring
  exact htail.trans_eq (congrArg Real.exp hexp)

/-- Two-sided Hoeffding inequality for sums of bounded mutually independent random variables. -/
theorem hoeffding_abs_sum_sub_integral_ge_le {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Y : ι → Ω → ℝ} (hY_indep : iIndepFun Y P) (hmY : ∀ m, AEMeasurable (Y m) P)
    {a b : ℝ} (hYb : ∀ m, ∀ᵐ ω ∂P, Y m ω ∈ Set.Icc a b) (s : Finset ι) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |∑ m ∈ s, (Y m ω - P[Y m])|} ≤
      2 * Real.exp (-2 * t ^ 2 / ((s.card : ℝ) * (b - a) ^ 2)) := by
  have : IsProbabilityMeasure P := hY_indep.isProbabilityMeasure
  let Z : ι → Ω → ℝ := fun m ω ↦ Y m ω - P[Y m]
  have hsub : {ω | t ≤ |∑ m ∈ s, Z m ω|} ⊆
      {ω | t ≤ ∑ m ∈ s, Z m ω} ∪ {ω | t ≤ ∑ m ∈ s, (-Y m ω - P[fun ω' ↦ -Y m ω'])} := by
    intro ω hω; simp only [Set.mem_ofPred_eq] at hω
    rcases le_abs.mp hω with hpos | hneg
    · exact Or.inl hpos
    · right
      have hneg_eq : ∑ m ∈ s, (-Y m ω - P[fun ω' ↦ -Y m ω']) = -∑ m ∈ s, Z m ω := by
        simp_rw [integral_neg, Z, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      simpa only [Set.mem_ofPred_eq, hneg_eq] using hneg
  have hpos := hoeffding_sum_sub_integral_ge_le hY_indep hmY hYb s ht
  have hneg_indep : iIndepFun (fun m ω ↦ -Y m ω) P := by
    simpa only [Function.comp_def] using hY_indep.comp (fun _ y ↦ -y) (fun _ ↦ measurable_neg)
  have hneg := hoeffding_sum_sub_integral_ge_le hneg_indep (fun m ↦ (hmY m).neg)
    (a := -b) (b := -a) (fun m ↦ by
      filter_upwards [hYb m] with ω hω; exact ⟨neg_le_neg hω.2, neg_le_neg hω.1⟩) s ht
  rw [show (-a - -b) ^ 2 = (b - a) ^ 2 from by ring] at hneg
  linarith [(measureReal_mono hsub).trans (measureReal_union_le (μ := P) _ _)]

private lemma mean_hoeffding_exponent_eq {M : ℕ} (hM : 0 < M) (a b δ : ℝ) :
    -2 * ((M : ℝ) * δ) ^ 2 / (((Finset.univ : Finset (Fin M)).card : ℝ) * (b - a) ^ 2) =
      -2 * (M : ℝ) * δ ^ 2 / (b - a) ^ 2 := by
  rw [Finset.card_univ, Fintype.card_fin]
  by_cases hba : b - a = 0
  · simp [hba]
  · have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    field_simp [hba, hM0]

private lemma empiricalMean_complement_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (u : Ω → ℝ) (δ B : ℝ) (htail : P.real {ω | δ ≤ u ω} ≤ B) :
    1 - B ≤ P.real {ω | u ω ≤ δ} := by
  have h1 : 1 ≤ P.real {ω | u ω ≤ δ} + P.real {ω | δ ≤ u ω} := by
    calc (1 : ℝ) = P.real Set.univ := probReal_univ.symm
      _ ≤ P.real ({ω | u ω ≤ δ} ∪ {ω | δ ≤ u ω}) :=
          measureReal_mono fun ω _ ↦ le_total (u ω) δ
      _ ≤ P.real {ω | u ω ≤ δ} + P.real {ω | δ ≤ u ω} := measureReal_union_le _ _
  linarith

/-- Two-sided Hoeffding concentration bound for the empirical mean of `M > 0` bounded mutually
independent random variables. -/
theorem hoeffding_abs_empiricalMean_sub_integral_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {M : ℕ} (hM : 0 < M) {Y : Fin M → Ω → ℝ} (hY_indep : iIndepFun Y P)
    (hmY : ∀ m, AEMeasurable (Y m) P) {a b : ℝ} (hYb : ∀ m, ∀ᵐ ω ∂P, Y m ω ∈ Set.Icc a b)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    1 - 2 * Real.exp (-2 * (M : ℝ) * δ ^ 2 / (b - a) ^ 2) ≤
      P.real {ω | |(M : ℝ)⁻¹ * ∑ m : Fin M, (Y m ω - P[Y m])| ≤ δ} := by
  have : IsProbabilityMeasure P := hY_indep.isProbabilityMeasure
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hset_eq : {ω | δ ≤ |(M : ℝ)⁻¹ * ∑ m : Fin M, (Y m ω - P[Y m])|} =
      {ω | (M : ℝ) * δ ≤ |∑ m : Fin M, (Y m ω - P[Y m])|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, abs_mul, abs_inv, abs_of_pos hMpos, le_inv_mul_iff₀ hMpos]
  have htail := hoeffding_abs_sum_sub_integral_ge_le hY_indep hmY hYb Finset.univ
    (mul_nonneg hMpos.le hδ)
  rw [mean_hoeffding_exponent_eq hM a b δ, ← hset_eq] at htail
  exact empiricalMean_complement_le _ δ _ htail

/-- One-sided upper-tail Hoeffding concentration bound (without factor `2`) for the empirical
mean of `M > 0` bounded mutually independent random variables. -/
theorem hoeffding_empiricalMean_sub_integral_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {M : ℕ} (hM : 0 < M) {Y : Fin M → Ω → ℝ} (hY_indep : iIndepFun Y P)
    (hmY : ∀ m, AEMeasurable (Y m) P) {a b : ℝ} (hYb : ∀ m, ∀ᵐ ω ∂P, Y m ω ∈ Set.Icc a b)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    1 - Real.exp (-2 * (M : ℝ) * δ ^ 2 / (b - a) ^ 2) ≤
      P.real {ω | (M : ℝ)⁻¹ * ∑ m : Fin M, (Y m ω - P[Y m]) ≤ δ} := by
  have : IsProbabilityMeasure P := hY_indep.isProbabilityMeasure
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hset_eq : {ω | δ ≤ (M : ℝ)⁻¹ * ∑ m : Fin M, (Y m ω - P[Y m])} =
      {ω | (M : ℝ) * δ ≤ ∑ m : Fin M, (Y m ω - P[Y m])} := by
    ext ω; simp only [Set.mem_ofPred_eq, le_inv_mul_iff₀ hMpos]
  have htail := hoeffding_sum_sub_integral_ge_le hY_indep hmY hYb Finset.univ
    (mul_nonneg hMpos.le hδ)
  rw [mean_hoeffding_exponent_eq hM a b δ, ← hset_eq] at htail
  exact empiricalMean_complement_le _ δ _ htail

end Hoeffding

/-! ### Sample Concentration for Quantum Data Encoding (Corollary 1) -/

section Corollary1

/-- Depth threshold conversion: when `D ≥ (σ₀ ^ 2)⁻¹ * ((n + 4) * log 2 + 2 * log (1 / ε))` for
`σ₀ > 0` and `ε ∈ (0, 1)`, we have `(2 ^ n - 1) * exp (-D * σ₀ ^ 2) ≤ ε ^ 2 / 16`. -/
theorem exp_neg_depth_mul_sq_le_of_depth_ge {n D : ℕ} {σ₀ ε : ℝ}
    (hσ₀ : 0 < σ₀) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hD : (σ₀ ^ 2)⁻¹ * (((n : ℝ) + 4) * Real.log 2 + 2 * Real.log (1 / ε)) ≤ (D : ℝ)) :
    ((2 : ℝ) ^ n - 1) * Real.exp (-(D : ℝ) * σ₀ ^ 2) ≤ ε ^ 2 / 16 := by
  have hmul : ((n : ℝ) + 4) * Real.log 2 + 2 * Real.log (1 / ε) ≤ (D : ℝ) * σ₀ ^ 2 := by
    rwa [inv_mul_le_iff₀ (sq_pos_of_pos hσ₀), mul_comm (σ₀ ^ 2) (D : ℝ)] at hD
  have hexp_le : Real.exp (-(D : ℝ) * σ₀ ^ 2) ≤ ε ^ 2 / (16 * (2 : ℝ) ^ n) := by
    have hlog_eq : -(((n : ℝ) + 4) * Real.log 2 + 2 * Real.log (1 / ε)) =
        Real.log (ε ^ 2 / (16 * (2 : ℝ) ^ n)) := by
      have h16 : (16 : ℝ) * (2 : ℝ) ^ n = (2 : ℝ) ^ (n + 4) := by
        rw [pow_add]; norm_num [mul_comm]
      rw [h16, Real.log_div (pow_ne_zero 2 hε.1.ne') (by positivity),
        Real.log_pow, Real.log_pow, one_div, Real.log_inv]
      push_cast; ring
    exact (Real.exp_le_exp.mpr (by linarith)).trans_eq
      (Real.exp_log (div_pos (sq_pos_of_pos hε.1) (by positivity)))
  have h2n : (0 : ℝ) ≤ (2 : ℝ) ^ n - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  calc ((2 : ℝ) ^ n - 1) * Real.exp (-(D : ℝ) * σ₀ ^ 2)
      ≤ ((2 : ℝ) ^ n - 1) * (ε ^ 2 / (16 * (2 : ℝ) ^ n)) := mul_le_mul_of_nonneg_left hexp_le h2n
    _ ≤ (2 : ℝ) ^ n * (ε ^ 2 / (16 * (2 : ℝ) ^ n)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = ε ^ 2 / 16 := by field_simp [pow_ne_zero n (two_ne_zero' ℝ)]

/-- Reusable finite-sample concentration bound for any family of mutually independent random
$n$-qubit density matrices `ρ : Fin M → Ω → Matrix (QubitIndex n) (QubitIndex n) ℂ` sharing a
common expectation `ρbar` whose Petz–Rényi divergence from `maxMixedState n` is bounded by
`log2 (1 + B)` with `0 ≤ B ≤ ε ^ 2 / 16`. -/
theorem empirical_vs_expected_concentration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {n M : ℕ} (hM : 0 < M)
    {ρ : Fin M → Ω → Matrix (QubitIndex n) (QubitIndex n) ℂ}
    (hρ_indep : iIndepFun ρ P) (hρ_meas : ∀ m, AEMeasurable (ρ m) P)
    (hρ_dm : ∀ m ω, (ρ m ω).IsDensityMatrix)
    {ρbar : Matrix (QubitIndex n) (QubitIndex n) ℂ}
    (hρ_mean : ∀ m, ∫ ω, ρ m ω ∂P = ρbar)
    {H : Matrix (QubitIndex n) (QubitIndex n) ℂ} (hH : H.IsHermitian)
    (hHeig : ∀ i, |hH.eigenvalues i| ≤ 1)
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε) (hBε : B ≤ ε ^ 2 / 16)
    (hD2 : petzRenyiD2 ρbar (maxMixedState n) ≤ log2 (1 + B)) :
    1 - 2 * Real.exp (-(M : ℝ) * ε ^ 2 / 8) ≤
      P.real {ω | |((H * (empiricalAverageState (fun m ↦ ρ m ω) -
        maxMixedState n)).trace).re| ≤ ε} := by
  have : IsProbabilityMeasure P := hρ_indep.isProbabilityMeasure
  have hρ_int : ∀ m, Integrable (ρ m) P :=
    fun m ↦ integrable_matrix_of_isDensityMatrix (hρ_meas m) (hρ_dm m)
  have hρbar_dm : ρbar.IsDensityMatrix :=
    hρ_mean ⟨0, hM⟩ ▸ isDensityMatrix_integral (hρ_int ⟨0, hM⟩) (hρ_dm ⟨0, hM⟩)
  let obsCLM : Matrix (QubitIndex n) (QubitIndex n) ℂ →L[ℝ] ℝ :=
    { toFun := fun A ↦ observableExpectation H A,
      map_add' := fun _ _ ↦ by simp [observableExpectation_def, Matrix.mul_add, Matrix.trace_add],
      map_smul' := fun _ _ ↦ by simp [observableExpectation_def, Matrix.trace_smul],
      cont := by
        simp_rw [observableExpectation_def]
        exact Complex.continuous_re.comp
          (continuous_const.matrix_mul continuous_id).matrix_trace }
  let Y : Fin M → Ω → ℝ := fun m ω ↦ observableExpectation H (ρ m ω)
  have hY_indep : iIndepFun Y P :=
    hρ_indep.comp (fun _ A ↦ observableExpectation H A) (fun _ ↦ obsCLM.continuous.measurable)
  have hYb : ∀ m, ∀ᵐ ω ∂P, Y m ω ∈ Set.Icc (-1 : ℝ) 1 := fun m ↦ Filter.Eventually.of_forall
    fun ω ↦ abs_le.mp (abs_observableExpectation_le_one hH hHeig (hρ_dm m ω))
  have hY_mean (m : Fin M) : P[Y m] = observableExpectation H ρbar := by
    change ∫ ω, obsCLM (ρ m ω) ∂P = obsCLM ρbar
    rw [obsCLM.integral_comp_comm (hρ_int m), hρ_mean m]
  have hBias := abs_re_trace_sub_maxMixedState_le_half_eps hH hHeig hρbar_dm hB hε hBε hD2
  have hHoeff := hoeffding_abs_empiricalMean_sub_integral_le hM hY_indep
    (fun m ↦ obsCLM.continuous.measurable.comp_aemeasurable (hρ_meas m)) hYb
    (div_nonneg hε zero_le_two)
  rw [show -2 * (M : ℝ) * (ε / 2) ^ 2 / (1 - (-1 : ℝ)) ^ 2 = -(M : ℝ) * ε ^ 2 / 8 by ring]
    at hHoeff
  refine hHoeff.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hmean_sum : (M : ℝ)⁻¹ * ∑ m : Fin M, (Y m ω - P[Y m]) =
      observableExpectation H (empiricalAverageState fun m ↦ ρ m ω) -
        observableExpectation H ρbar := by
    simp_rw [hY_mean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_sub]
    rw [observableExpectation_empiricalAverageState, Fintype.card_fin]; congr 1; field_simp [hM0]
  have hsplit : ((H * (empiricalAverageState (fun m ↦ ρ m ω) - maxMixedState n)).trace).re =
      ((M : ℝ)⁻¹ * ∑ m : Fin M, (Y m ω - P[Y m])) +
        ((H * (ρbar - maxMixedState n)).trace).re := by
    rw [hmean_sum, observableExpectation_def, observableExpectation_def, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Complex.sub_re, Complex.sub_re]; ring
  rw [hsplit]
  exact (abs_add_le _ _).trans ((add_le_add hω hBias).trans_eq (add_halves ε))

/-- Finite-sample concentration bound for a general $U3$-Etg encoding circuit: with `M > 0` i.i.d.
Gaussian parameter samples and circuit depth
`D ≥ (σ₀ ^ 2)⁻¹ * ((n + 4) * log 2 + 2 * log (1 / ε))`, the empirical average encoded state
concentrates around `maxMixedState n` with respect to any bounded Hermitian observable `H` with
probability at least `1 - 2 * exp (-M * ε ^ 2 / 8)`. -/
theorem coro_probability {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {n D M : ℕ} (hM : 0 < M)
    {X : Fin M × Fin n × Fin D × Fin 3 → Ω → ℝ}
    {μ σ : Fin n → Fin D → Fin 3 → ℝ}
    {Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ}
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ m j d k, HasLaw (X (m, j, d, k))
      (gaussianReal (μ j d k) ⟨(σ j d k) ^ 2, sq_nonneg (σ j d k)⟩) P)
    (hEtg : ∀ i, (Etg i)ᴴ * Etg i = 1)
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hσ : ∀ j d k, σ₀ ≤ σ j d k)
    {H : Matrix (QubitIndex n) (QubitIndex n) ℂ} (hH : H.IsHermitian)
    (hHeig : ∀ i, |hH.eigenvalues i| ≤ 1)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hD : (σ₀ ^ 2)⁻¹ * (((n : ℝ) + 4) * Real.log 2 + 2 * Real.log (1 / ε)) ≤ (D : ℝ)) :
    1 - 2 * Real.exp (-(M : ℝ) * ε ^ 2 / 8) ≤
      P.real {ω | |((H * (empiricalAverageState (fun m : Fin M ↦
        u3EtgEncodedState (fun j d k ↦ X (m, j, d, k) ω) Etg) -
        maxMixedState n)).trace).re| ≤ ε} := by
  let g : (Fin n × Fin D × Fin 3 → ℝ) → Matrix (QubitIndex n) (QubitIndex n) ℂ :=
    fun u ↦ u3EtgEncodedState (fun j d k ↦ u (j, d, k)) Etg
  have hg_meas : Measurable g :=
    (Matrix.ofMeasurableEquiv (QubitIndex n) (QubitIndex n) ℂ).measurable.comp
      (measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun c ↦
        ((continuous_u3EtgEncodedState_entry Etg r c).comp (continuous_pi fun j ↦
          continuous_pi fun d ↦ continuous_pi fun k ↦ continuous_apply (j, d, k))).measurable)
  have hmX : ∀ p : Fin M × Fin n × Fin D × Fin 3, AEMeasurable (X p) P :=
    fun p ↦ (hX_law p.1 p.2.1 p.2.2.1 p.2.2.2).aemeasurable
  exact empirical_vs_expected_concentration hM
    (iIndepFun_comp_blocks hX_indep hmX (g := fun _ ↦ g) (fun _ ↦ hg_meas))
    (fun m ↦ hg_meas.comp_aemeasurable (aemeasurable_pi_iff.mpr fun p ↦ hmX (m, p)))
    (fun _ _ ↦ isDensityMatrix_u3EtgEncodedState _ hEtg)
    (fun m ↦ integral_u3EtgEncodedState_eq (hX_indep.precomp fun p₁ p₂ h ↦ by simpa using h)
      (fun j d k ↦ hX_law m j d k) hEtg)
    hH hHeig (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (Real.exp_nonneg _))
    hε.1.le (exp_neg_depth_mul_sq_le_of_depth_ge hσ₀ hε hD)
    (petzRenyiD2_expectedU3EtgState_le μ σ hEtg hσ₀.le hσ)

/-- Complex-norm variant of the finite-sample concentration bound for `u3EtgEncodedState`. -/
theorem coro_probability_norm {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {n D M : ℕ} (hM : 0 < M)
    {X : Fin M × Fin n × Fin D × Fin 3 → Ω → ℝ}
    {μ σ : Fin n → Fin D → Fin 3 → ℝ}
    {Etg : Fin (D - 1) → Matrix (QubitIndex n) (QubitIndex n) ℂ}
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ m j d k, HasLaw (X (m, j, d, k))
      (gaussianReal (μ j d k) ⟨(σ j d k) ^ 2, sq_nonneg (σ j d k)⟩) P)
    (hEtg : ∀ i, (Etg i)ᴴ * Etg i = 1)
    {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hσ : ∀ j d k, σ₀ ≤ σ j d k)
    {H : Matrix (QubitIndex n) (QubitIndex n) ℂ} (hH : H.IsHermitian)
    (hHeig : ∀ i, |hH.eigenvalues i| ≤ 1)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hD : (σ₀ ^ 2)⁻¹ * (((n : ℝ) + 4) * Real.log 2 + 2 * Real.log (1 / ε)) ≤ (D : ℝ)) :
    1 - 2 * Real.exp (-(M : ℝ) * ε ^ 2 / 8) ≤
      P.real {ω | ‖(H * (empiricalAverageState (fun m : Fin M ↦
        u3EtgEncodedState (fun j d k ↦ X (m, j, d, k) ω) Etg) -
        maxMixedState n)).trace‖ ≤ ε} := by
  have : IsProbabilityMeasure P := hX_indep.isProbabilityMeasure
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  refine (coro_probability hM hX_indep hX_law hEtg hσ₀ hσ hH hHeig hε hD).trans
    (measureReal_mono fun ω hω ↦ ?_)
  have hΔ : (empiricalAverageState (fun m : Fin M ↦
      u3EtgEncodedState (fun j d k ↦ X (m, j, d, k) ω) Etg) - maxMixedState n).IsHermitian :=
    (isDensityMatrix_empiricalAverageState (ι := Fin M)
      (fun _ ↦ isDensityMatrix_u3EtgEncodedState _ hEtg)).isHermitian.sub
      (isDensityMatrix_maxMixedState n).isHermitian
  simpa only [Set.mem_ofPred_eq, norm_trace_mul_eq_abs_re_of_isHermitian hH hΔ] using hω

end Corollary1

end Papers.arxiv_2206_08273
