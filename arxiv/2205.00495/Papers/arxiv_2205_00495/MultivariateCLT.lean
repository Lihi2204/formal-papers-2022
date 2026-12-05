module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam W. Marcus, "Finite Free Point
   Processes", arXiv:2205.00495 (v1), https://arxiv.org/abs/2205.00495. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00495.MultivariateConvolution

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Multivariate Central Limit Theorem for Transformed Characteristic Polynomials

This module formalizes Lemma 4.2 of Section 4.2 in
Adam W. Marcus, *Finite Free Point Processes* (`arXiv:2205.00495v1`), under standard Lean axioms:

1. **Normalized partial sums and stacked-minor moment bounds** (`cltPartialSum`,
   `minorSumCoeff_smul`, `isJointSPMBiInvariant_smul`,
   `integrable_and_abs_integral_minorSumCoeff_le`, `coeff_bivarSeriesDiffApply_monomialXYZ`).
2. **Multivariate polynomial central limit theorem** (`tendsto_expect_transGenCharPoly_clt`,
   `tendsto_eval_expect_transGenCharPoly_clt`, `tendsto_expect_transGenCharPoly_clt_iid`).

## Source correspondence

Corresponds to `main.super.tex` (`arXiv:2205.00495v1`):
- `\label{lem:myCLT}`, `\label{eq:bmpoly}`: `cltPartialSum`, `tendsto_expect_transGenCharPoly_clt`,
  `tendsto_eval_expect_transGenCharPoly_clt`, `tendsto_expect_transGenCharPoly_clt_iid`.

## Formalization Notes

None in this section.
-/

public section

namespace Papers.arxiv_2205_00495

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix NNReal Nat Polynomial Topology

/-! ### 1. Multivariate Central Limit Theorem for Transformed Characteristic Polynomials -/

section MultivariateCLT

/-- Normalized partial sum $C_m(\omega) = m^{-1/2} \sum_{i=0}^{m-1} A_i(\omega)$ of a sequence of
random matrices. -/
noncomputable def cltPartialSum {m_rows n_cols : ℕ} {Ω : Type*}
    (A : ℕ → Ω → Matrix (Fin m_rows) (Fin n_cols) ℝ) (m : ℕ) (ω : Ω) :
    Matrix (Fin m_rows) (Fin n_cols) ℝ :=
  (Real.sqrt (m : ℝ))⁻¹ • ∑ i ∈ Finset.range m, A i ω

/-- Definitional unfolding of `cltPartialSum`. -/
theorem cltPartialSum_def {m_rows n_cols : ℕ} {Ω : Type*}
    (A : ℕ → Ω → Matrix (Fin m_rows) (Fin n_cols) ℝ) (m : ℕ) (ω : Ω) :
    cltPartialSum A m ω = (Real.sqrt (m : ℝ))⁻¹ • ∑ i ∈ Finset.range m, A i ω := by rfl

/-- Pointwise evaluation of `cltPartialSum`. -/
@[simp, grind =]
theorem cltPartialSum_apply {m_rows n_cols : ℕ} {Ω : Type*}
    (A : ℕ → Ω → Matrix (Fin m_rows) (Fin n_cols) ℝ) (m : ℕ) (ω : Ω) :
    cltPartialSum A m ω = (Real.sqrt (m : ℝ))⁻¹ • ∑ i ∈ Finset.range m, A i ω := by rfl

/-- Homogeneous scaling of `minorSumCoeff` under scalar multiplication of each matrix block:
$\mathrm{minorSumCoeff}(a A, b B; r, s) = (a^2)^r (b^2)^s \mathrm{minorSumCoeff}(A, B; r, s)$. -/
theorem minorSumCoeff_smul {n₁ n₂ k : ℕ} (A : Matrix (Fin n₁) (Fin k) ℝ)
    (B : Matrix (Fin n₂) (Fin k) ℝ) (a b : ℝ) (r s : ℕ) :
    minorSumCoeff (a • A) (b • B) r s = (a ^ 2) ^ r * (b ^ 2) ^ s * minorSumCoeff A B r s := by
  simp only [minorSumCoeff_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I₁ hI₁ ↦ Finset.sum_congr rfl fun I₂ hI₂ ↦
    Finset.sum_congr rfl fun K hK ↦ ?_
  have hr := (Finset.mem_powersetCard.mp hI₁).2
  have hs := (Finset.mem_powersetCard.mp hI₂).2
  have hk := (Finset.mem_powersetCard.mp hK).2
  have hcard : I₁.card + I₂.card = K.card := by omega
  rw [stackedMinor_def, stackedMinor_def, dite_eq_left hcard, dite_eq_left hcard]
  let scale : Fin (I₁.card + I₂.card) → ℝ := Fin.append (fun _ ↦ a) (fun _ ↦ b)
  have hmat : stackedMatrix (a • A) (b • B) I₁ I₂ K rfl rfl hcard.symm =
      Matrix.of fun i j ↦ scale i * stackedMatrix A B I₁ I₂ K rfl rfl hcard.symm i j := by
    ext i j; cases i using Fin.addCases <;>
      simp [stackedMatrix_apply, scale, Fin.append_left, Fin.append_right]
  rw [hmat, Matrix.det_mul_column, show ∏ i, scale i = a ^ r * b ^ s by
    rw [Fin.prod_univ_add]; simp [scale, Fin.append_left, Fin.append_right, hr, hs]]; ring

private theorem measurable_smul_pair {n₁ n₂ k : ℕ} (c₁ c₂ : ℝ) :
    Measurable fun p : Matrix (Fin n₁) (Fin k) ℝ × Matrix (Fin n₂) (Fin k) ℝ ↦
      (c₁ • p.1, c₂ • p.2) :=
  (Measurable.of_eval_matrix _ fun _ _ ↦
    measurable_const.mul (Matrix.measurable_apply.comp measurable_fst)).prodMk
    (Measurable.of_eval_matrix _ fun _ _ ↦
      measurable_const.mul (Matrix.measurable_apply.comp measurable_snd))

private theorem measurable_spm_pair_action {n₁ n₂ k : ℕ} (Q₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (Q₂ : Matrix (Fin n₂) (Fin n₂) ℝ) (R : Matrix (Fin k) (Fin k) ℝ) :
    Measurable fun p : Matrix (Fin n₁) (Fin k) ℝ × Matrix (Fin n₂) (Fin k) ℝ ↦
      (Q₁ * p.1 * R, Q₂ * p.2 * R) := by
  refine (Measurable.of_eval_matrix _ fun _ _ ↦ ?_).prodMk
    (Measurable.of_eval_matrix _ fun _ _ ↦ ?_) <;> simp only [Matrix.mul_apply]
  · exact Finset.measurable_sum _ fun _ _ ↦ (Finset.measurable_sum _ fun _ _ ↦
      measurable_const.mul (Matrix.measurable_apply.comp measurable_fst)).mul measurable_const
  · exact Finset.measurable_sum _ fun _ _ ↦ (Finset.measurable_sum _ fun _ _ ↦
      measurable_const.mul (Matrix.measurable_apply.comp measurable_snd)).mul measurable_const

/-- Joint $\mathcal{SPM}$-bi-invariance is preserved under independent scalar rescalings of the two
matrix components. -/
theorem isJointSPMBiInvariant_smul {n₁ n₂ k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {C : Ω → Matrix (Fin n₁) (Fin k) ℝ} {D : Ω → Matrix (Fin n₂) (Fin k) ℝ}
    (hCD : IsJointSPMBiInvariant μ C D) (c₁ c₂ : ℝ) :
    IsJointSPMBiInvariant μ (fun ω ↦ c₁ • C ω) (fun ω ↦ c₂ • D ω) := fun Q₁ hQ₁ Q₂ hQ₂ R hR ↦ by
  simpa [Function.comp_def, Matrix.mul_smul, Matrix.smul_mul] using
    (hCD Q₁ hQ₁ Q₂ hQ₂ R hR).comp (measurable_smul_pair c₁ c₂)

private theorem support_expectMvPoly_transGenCharPoly_subset {n₁ n₂ k : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω)
    (C : Ω → Matrix (Fin n₁) (Fin k) ℝ) (D : Ω → Matrix (Fin n₂) (Fin k) ℝ) :
    (expectMvPoly μ (fun ω ↦ transGenCharPoly (C ω) (D ω))).support ⊆ suppBound k n₁ n₂ := by
  intro e he
  rw [MvPolynomial.mem_support_iff, coeff_expectMvPoly_of_support_subset μ (S := suppBound k n₁ n₂)
    (fun _ _ hu ↦ MvPolynomial.notMem_support_iff.mp
      fun hm ↦ hu (support_transGenCharPoly_subset _ _ hm))] at he
  by_contra hnot
  exact he (by
    rw [show (fun ω ↦ (transGenCharPoly (C ω) (D ω)).coeff e) = fun _ ↦ 0 from funext fun _ ↦
      MvPolynomial.notMem_support_iff.mp fun hm ↦ hnot (support_transGenCharPoly_subset _ _ hm),
      integral_zero])

private theorem holderTriple_div_nat_clt {m a : ℕ} (ha : 1 ≤ a) :
    ENNReal.HolderTriple ((m : ℝ≥0∞) / (a : ℝ≥0∞)) (m : ℝ≥0∞)
      ((m : ℝ≥0∞) / ((a + 1 : ℕ) : ℝ≥0∞)) := by
  refine ⟨?_⟩
  rw [ENNReal.inv_div (.inl (ENNReal.natCast_ne_top a)) (.inl (Nat.cast_ne_zero.mpr (by omega))),
    ENNReal.inv_div (.inl (ENNReal.natCast_ne_top (a + 1)))
      (.inl (Nat.cast_ne_zero.mpr (by omega))), ← one_div]
  simp only [div_eq_mul_inv, Nat.cast_add, Nat.cast_one]; ring

private theorem integrable_and_norm_integral_finset_prod_le {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Finset ι} {f : ι → Ω → ℝ} {m : ℕ} {M : ℝ≥0}
    (hm : s.card ≤ m)
    (hf : ∀ i ∈ s, MemLp (f i) (m : ℝ≥0∞) μ ∧ eLpNorm (f i) (m : ℝ≥0∞) μ ≤ M) :
    Integrable (fun ω ↦ ∏ i ∈ s, f i ω) μ ∧ |∫ ω, (∏ i ∈ s, f i ω) ∂μ| ≤ (M : ℝ) ^ s.card := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have hmem : ∀ (t : Finset ι), t.Nonempty → t.card ≤ m →
        (∀ i ∈ t, MemLp (f i) (m : ℝ≥0∞) μ ∧ eLpNorm (f i) (m : ℝ≥0∞) μ ≤ M) →
        MemLp (fun ω ↦ ∏ i ∈ t, f i ω) ((m : ℝ≥0∞) / (t.card : ℝ≥0∞)) μ ∧
          eLpNorm (fun ω ↦ ∏ i ∈ t, f i ω) ((m : ℝ≥0∞) / (t.card : ℝ≥0∞)) μ ≤
            (M : ℝ≥0∞) ^ t.card := fun t ↦ by
      induction t using Finset.induction_on with
      | empty => intro h; exact absurd h Finset.not_nonempty_empty
      | insert a t hat ih =>
        intro _ hcm hft
        rcases t.eq_empty_or_nonempty with rfl | ht
        · simpa using hft a (Finset.mem_singleton_self a)
        · have hci := Finset.card_insert_of_notMem hat
          have ht_ih := ih ht (by omega) fun i hi ↦ hft i (Finset.mem_insert_of_mem hi)
          have ha_ft := hft a (Finset.mem_insert_self a t)
          have htriple := holderTriple_div_nat_clt (m := m) ht.card_pos
          have h1 := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := (m : ℝ≥0∞) / (t.card : ℝ≥0∞))
            (q := (m : ℝ≥0∞)) (r := (m : ℝ≥0∞) / ((t.card + 1 : ℕ) : ℝ≥0∞))
            (· * ·) 1 continuous_mul ht_ih.1.aestronglyMeasurable ha_ft.1.aestronglyMeasurable
            (Filter.Eventually.of_forall fun _ ↦ by simp) (hpqr := htriple)
          rw [ENNReal.coe_one, one_mul] at h1
          rw [show (fun ω ↦ ∏ i ∈ insert a t, f i ω) = fun ω ↦ (∏ i ∈ t, f i ω) * f a ω from
            funext fun _ ↦ by rw [Finset.prod_insert hat, mul_comm], hci, pow_succ]
          exact ⟨MemLp.fun_mul ht_ih.1 ha_ft.1 (hpqr := htriple),
            h1.trans (mul_le_mul' ht_ih.2 ha_ft.2)⟩
    have hs_res := hmem s hs hm hf
    have hp1 : (1 : ℝ≥0∞) ≤ (m : ℝ≥0∞) / (s.card : ℝ≥0∞) := by
      rw [ENNReal.le_div_iff_mul_le (.inl (Nat.cast_ne_zero.mpr hs.card_pos.ne'))
        (.inl (ENNReal.natCast_ne_top s.card)), one_mul]
      exact Nat.cast_le.mpr hm
    have hint : Integrable (fun ω ↦ ∏ i ∈ s, f i ω) μ :=
      memLp_one_iff_integrable.mp (hs_res.1.mono_exponent hp1)
    have hmono := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp1 hs_res.1.aestronglyMeasurable
    rw [measure_univ, ENNReal.one_rpow, mul_one] at hmono
    have he1 : eLpNorm (fun ω ↦ ∏ i ∈ s, f i ω) 1 μ ≤ ((M ^ s.card : ℝ≥0) : ℝ≥0∞) := by
      simpa [ENNReal.coe_pow] using hmono.trans hs_res.2
    refine ⟨hint, ?_⟩
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_lintegral_norm _).trans <| by
      simp_rw [ofReal_norm, ← eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable]
      simpa using ENNReal.toReal_mono ENNReal.coe_ne_top he1

private theorem abs_integral_finset_sum_le {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {g : ι → Ω → ℝ} (B : ℝ)
    (hint : ∀ i ∈ s, Integrable (g i) μ) (hb : ∀ i ∈ s, |∫ ω, g i ω ∂μ| ≤ B) :
    |∫ ω, (∑ i ∈ s, g i ω) ∂μ| ≤ (s.card : ℝ) * B := by
  rw [integral_finsetSum s hint]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hb).trans (by simp))

/-- Integrability and $L^{2k}$ Hölder moment bound for `minorSumCoeff` when every entry of $C$ and
$D$ belongs to $L^{2k}(\mu)$ with norm at most $M$. -/
theorem integrable_and_abs_integral_minorSumCoeff_le {n₁ n₂ k : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {C : Ω → Matrix (Fin n₁) (Fin k) ℝ} {D : Ω → Matrix (Fin n₂) (Fin k) ℝ} {M : ℝ≥0}
    (hC : ∀ a b, MemLp (fun ω ↦ C ω a b) ((2 * k : ℕ) : ℝ≥0∞) μ ∧
      eLpNorm (fun ω ↦ C ω a b) ((2 * k : ℕ) : ℝ≥0∞) μ ≤ M)
    (hD : ∀ a b, MemLp (fun ω ↦ D ω a b) ((2 * k : ℕ) : ℝ≥0∞) μ ∧
      eLpNorm (fun ω ↦ D ω a b) ((2 * k : ℕ) : ℝ≥0∞) μ ≤ M)
    {r s : ℕ} (hrs : r + s ≤ k) :
    Integrable (fun ω ↦ minorSumCoeff (C ω) (D ω) r s) μ ∧
      |∫ ω, minorSumCoeff (C ω) (D ω) r s ∂μ| ≤
        (n₁.choose r : ℝ) * (n₂.choose s : ℝ) * (k.choose (r + s) : ℝ) *
          (((r + s) ! : ℝ) ^ 2) * (M : ℝ) ^ (2 * (r + s)) := by
  classical
  simp only [minorSumCoeff_def]
  have hterm_I : ∀ I₁ ∈ (Finset.univ : Finset (Fin n₁)).powersetCard r,
      ∀ I₂ ∈ (Finset.univ : Finset (Fin n₂)).powersetCard s,
      ∀ K ∈ (Finset.univ : Finset (Fin k)).powersetCard (r + s),
        Integrable (fun ω ↦ (stackedMinor (C ω) (D ω) I₁ I₂ K) ^ 2) μ ∧
          |∫ ω, (stackedMinor (C ω) (D ω) I₁ I₂ K) ^ 2 ∂μ| ≤
            (((r + s) ! : ℝ) ^ 2) * (M : ℝ) ^ (2 * (r + s)) := by
    intro I₁ hI₁ I₂ hI₂ K hK
    have h1 := (Finset.mem_powersetCard.mp hI₁).2
    have h2 := (Finset.mem_powersetCard.mp hI₂).2
    have h3 := (Finset.mem_powersetCard.mp hK).2
    have hK' : K.card = I₁.card + I₂.card := by omega
    let m := I₁.card + I₂.card
    have hm_rs : m = r + s := by omega
    let entry : ∀ (π₁ π₂ : Equiv.Perm (Fin m)), Fin m ⊕ Fin m → Ω → ℝ := fun π₁ π₂ x ω ↦
      Sum.elim (fun i ↦ stackedMatrix (C ω) (D ω) I₁ I₂ K rfl rfl hK' (π₁ i) i)
        (fun i ↦ stackedMatrix (C ω) (D ω) I₁ I₂ K rfl rfl hK' (π₂ i) i) x
    have hentry_lp : ∀ π₁ π₂ x, MemLp (entry π₁ π₂ x) ((2 * k : ℕ) : ℝ≥0∞) μ ∧
        eLpNorm (entry π₁ π₂ x) ((2 * k : ℕ) : ℝ≥0∞) μ ≤ M := fun π₁ π₂ x ↦ by
      have hmat : ∀ i j : Fin m,
          MemLp (fun ω ↦ stackedMatrix (C ω) (D ω) I₁ I₂ K rfl rfl hK' i j) ((2 * k : ℕ) : ℝ≥0∞) μ ∧
            eLpNorm (fun ω ↦ stackedMatrix (C ω) (D ω) I₁ I₂ K rfl rfl hK' i j)
              ((2 * k : ℕ) : ℝ≥0∞) μ ≤ M := fun i j ↦ by
        cases i using Fin.addCases with
        | left a => simpa [stackedMatrix_apply, Fin.append_left] using hC _ _
        | right b => simpa [stackedMatrix_apply, Fin.append_right] using hD _ _
      cases x with | inl i => exact hmat (π₁ i) i | inr i => exact hmat (π₂ i) i
    have hexp : ∀ ω, (stackedMinor (C ω) (D ω) I₁ I₂ K) ^ 2 =
        ∑ π₁ : Equiv.Perm (Fin m), ∑ π₂ : Equiv.Perm (Fin m),
          (((Equiv.Perm.sign π₁ : ℤ) : ℝ) * ((Equiv.Perm.sign π₂ : ℤ) : ℝ)) *
            ∏ x : Fin m ⊕ Fin m, entry π₁ π₂ x ω := fun ω ↦ by
      rw [stackedMinor_def, dite_eq_left hK'.symm, Matrix.det_apply', sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        rw [Fintype.prod_sumElim]; exact mul_mul_mul_comm _ _ _ _
    have hprod_int : ∀ π₁ π₂ : Equiv.Perm (Fin m),
        Integrable (fun ω ↦ ∏ x : Fin m ⊕ Fin m, entry π₁ π₂ x ω) μ ∧
          |∫ ω, (∏ x : Fin m ⊕ Fin m, entry π₁ π₂ x ω) ∂μ| ≤ (M : ℝ) ^ (2 * m) := fun π₁ π₂ ↦ by
      have hc : (Finset.univ : Finset (Fin m ⊕ Fin m)).card = 2 * m := by
        rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin]; omega
      simpa [hc] using integrable_and_norm_integral_finset_prod_le
        (s := (Finset.univ : Finset (Fin m ⊕ Fin m))) (f := entry π₁ π₂)
        (m := 2 * k) (M := M) (by omega) (fun x _ ↦ hentry_lp π₁ π₂ x)
    simp_rw [hexp]
    refine ⟨integrable_finsetSum _ fun π₁ _ ↦ integrable_finsetSum _ fun π₂ _ ↦
      (hprod_int π₁ π₂).1.const_mul _, ?_⟩
    refine (abs_integral_finset_sum_le Finset.univ
      ((Finset.univ : Finset (Equiv.Perm (Fin m))).card * (M : ℝ) ^ (2 * m))
      (fun π₁ _ ↦ integrable_finsetSum _ fun π₂ _ ↦ (hprod_int π₁ π₂).1.const_mul _)
      (fun π₁ _ ↦ abs_integral_finset_sum_le Finset.univ ((M : ℝ) ^ (2 * m))
        (fun π₂ _ ↦ (hprod_int π₁ π₂).1.const_mul _) fun π₂ _ ↦ ?_)).trans ?_
    · rw [integral_const_mul, abs_mul, abs_mul]
      have hs1 : |((Equiv.Perm.sign π₁ : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign π₁) with h | h <;> simp [h]
      have hs2 : |((Equiv.Perm.sign π₂ : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign π₂) with h | h <;> simp [h]
      simpa [hs1, hs2] using (hprod_int π₁ π₂).2
    · simp only [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, hm_rs]; ring_nf; rfl
  let B₀ : ℝ := (((r + s) ! : ℝ) ^ 2) * (M : ℝ) ^ (2 * (r + s))
  refine ⟨integrable_finsetSum _ fun I₁ hI₁ ↦ integrable_finsetSum _ fun I₂ hI₂ ↦
    integrable_finsetSum _ fun K hK ↦ (hterm_I I₁ hI₁ I₂ hI₂ K hK).1, ?_⟩
  refine (abs_integral_finset_sum_le _
    (((Finset.univ : Finset (Fin n₂)).powersetCard s).card *
      (((Finset.univ : Finset (Fin k)).powersetCard (r + s)).card * B₀))
    (fun I₁ hI₁ ↦ integrable_finsetSum _ fun I₂ hI₂ ↦
      integrable_finsetSum _ fun K hK ↦ (hterm_I I₁ hI₁ I₂ hI₂ K hK).1)
    (fun I₁ hI₁ ↦ abs_integral_finset_sum_le _
      (((Finset.univ : Finset (Fin k)).powersetCard (r + s)).card * B₀)
      (fun I₂ hI₂ ↦ integrable_finsetSum _ fun K hK ↦ (hterm_I I₁ hI₁ I₂ hI₂ K hK).1)
      (fun I₂ hI₂ ↦ abs_integral_finset_sum_le _ B₀
        (fun K hK ↦ (hterm_I I₁ hI₁ I₂ hI₂ K hK).1)
        (fun K hK ↦ (hterm_I I₁ hI₁ I₂ hI₂ K hK).2)))).trans ?_
  simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, B₀]; ring_nf; rfl

private theorem coeff_mul_fin2Exp_series (S₁ S₂ : MvPowerSeries (Fin 2) ℝ) (r s : ℕ) :
    MvPowerSeries.coeff (fin2Exp r s) (S₁ * S₂) =
      ∑ a ∈ Finset.range (r + 1), ∑ b ∈ Finset.range (s + 1),
        MvPowerSeries.coeff (fin2Exp a b) S₁ *
          MvPowerSeries.coeff (fin2Exp (r - a) (s - b)) S₂ := by
  classical
  rw [MvPowerSeries.coeff_mul]
  have hbij : (∑ x ∈ Finset.antidiagonal (fin2Exp r s),
      MvPowerSeries.coeff x.1 S₁ * MvPowerSeries.coeff x.2 S₂) =
      ∑ p ∈ Finset.antidiagonal r ×ˢ Finset.antidiagonal s,
        MvPowerSeries.coeff (fin2Exp p.1.1 p.2.1) S₁ *
          MvPowerSeries.coeff (fin2Exp p.1.2 p.2.2) S₂ := by
    refine Finset.sum_bij' (fun uv _ ↦ ((uv.1 0, uv.2 0), (uv.1 1, uv.2 1)))
      (fun p _ ↦ (fin2Exp p.1.1 p.2.1, fin2Exp p.1.2 p.2.2)) ?_ ?_ ?_ ?_ ?_
    · intro uv huv; rw [Finset.mem_antidiagonal] at huv
      exact Finset.mem_product.mpr
        ⟨Finset.mem_antidiagonal.mpr (by simpa using congrFun (congrArg DFunLike.coe huv) 0),
         Finset.mem_antidiagonal.mpr (by simpa using congrFun (congrArg DFunLike.coe huv) 1)⟩
    · intro p hp; rw [Finset.mem_product, Finset.mem_antidiagonal, Finset.mem_antidiagonal] at hp
      rw [Finset.mem_antidiagonal, fin2Exp_add, hp.1, hp.2]
    · intro uv _; exact Prod.ext (eq_fin2Exp uv.1).symm (eq_fin2Exp uv.2).symm
    · intro _ _; simp
    · intro uv _; dsimp only; rw [← eq_fin2Exp uv.1, ← eq_fin2Exp uv.2]
  rw [hbij, Finset.sum_product, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk _ _

private theorem expBivarSeries_pow (α β : ℝ) (L : ℕ) :
    (expBivarSeries α β) ^ L = expBivarSeries ((L : ℝ) * α) ((L : ℝ) * β) := by
  induction L with
  | zero => simp
  | succ L ih => rw [pow_succ, ih, expBivarSeries_add]; push_cast; ring_nf

private theorem abs_coeff_expBivarSeries_le {α β K : ℝ} (hα : |α| ≤ K) (hβ : |β| ≤ K) (a b : ℕ) :
    |MvPowerSeries.coeff (fin2Exp a b) (expBivarSeries α β)| ≤
      (K ^ a / (a ! : ℝ)) * (K ^ b / (b ! : ℝ)) := by
  have hK : 0 ≤ K := (abs_nonneg α).trans hα
  rw [coeff_expBivarSeries, abs_mul, abs_div, abs_div, abs_pow, abs_pow,
    abs_of_pos (by exact_mod_cast Nat.factorial_pos a : (0 : ℝ) < a !),
    abs_of_pos (by exact_mod_cast Nat.factorial_pos b : (0 : ℝ) < b !)]
  exact mul_le_mul
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hα a) (by positivity))
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hβ b) (by positivity))
    (by positivity) (by positivity)

private theorem abs_coeff_mul_series_le_exp_bound {r s : ℕ} {P Q : MvPowerSeries (Fin 2) ℝ}
    {α β : ℝ} (hα : 0 ≤ α)
    (hP : ∀ a ≤ r, ∀ b ≤ s,
      |MvPowerSeries.coeff (fin2Exp a b) P| ≤ (α ^ a / (a ! : ℝ)) * (α ^ b / (b ! : ℝ)))
    (hQ : ∀ a ≤ r, ∀ b ≤ s,
      |MvPowerSeries.coeff (fin2Exp a b) Q| ≤ (β ^ a / (a ! : ℝ)) * (β ^ b / (b ! : ℝ))) :
    ∀ u ≤ r, ∀ v ≤ s,
      |MvPowerSeries.coeff (fin2Exp u v) (P * Q)| ≤
        ((α + β) ^ u / (u ! : ℝ)) * ((α + β) ^ v / (v ! : ℝ)) := by
  have hbinom : ∀ (n : ℕ) (x y : ℝ),
      (∑ a ∈ Finset.range (n + 1), (x ^ a / (a ! : ℝ)) * (y ^ (n - a) / ((n - a) ! : ℝ))) =
        (x + y) ^ n / (n ! : ℝ) := fun n x y ↦ by
    rw [add_pow, Finset.sum_div]; refine Finset.sum_congr rfl fun a ha ↦ ?_
    have han := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hch : (n.choose a : ℝ) * (a ! : ℝ) * ((n - a) ! : ℝ) = (n ! : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial han
    have hfa : (a ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfb : ((n - a) ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hnc : (n.choose a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos han).ne'
    rw [← hch]; field_simp [hfa, hfb, hnc]
  intro u hu v hv; rw [coeff_mul_fin2Exp_series]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun a ha ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_).trans
      (by rw [← Finset.sum_mul, hbinom u α β]))
  have hau := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  refine (Finset.sum_le_sum fun b hb ↦ ?_).trans (by rw [← Finset.mul_sum, hbinom v α β])
  have hbv := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  rw [abs_mul]
  exact (mul_le_mul (hP a (hau.trans hu) b (hbv.trans hv))
    (hQ (u - a) (by omega) (v - b) (by omega)) (abs_nonneg _) (by positivity)).trans_eq (by ring)

private theorem abs_coeff_prod_series_le_exp_bound {r s : ℕ} {H : ℕ → MvPowerSeries (Fin 2) ℝ}
    {α : ℝ} (hα : 0 ≤ α) (L : ℕ)
    (hH : ∀ i < L, ∀ a ≤ r, ∀ b ≤ s,
      |MvPowerSeries.coeff (fin2Exp a b) (H i)| ≤ (α ^ a / (a ! : ℝ)) * (α ^ b / (b ! : ℝ))) :
    ∀ u ≤ r, ∀ v ≤ s,
      |MvPowerSeries.coeff (fin2Exp u v) (∏ i ∈ Finset.range L, H i)| ≤
        (((L : ℝ) * α) ^ u / (u ! : ℝ)) * (((L : ℝ) * α) ^ v / (v ! : ℝ)) := by
  induction L with
  | zero =>
    intro u _ v _; classical
    have h00_z : fin2Exp 0 0 = 0 := by simp [fin2Exp_def]
    simp only [Finset.range_zero, Finset.prod_empty, Nat.cast_zero, zero_mul,
      MvPowerSeries.coeff_one]
    by_cases huv : fin2Exp u v = 0
    · obtain ⟨rfl, rfl⟩ := fin2Exp_inj.mp (huv.trans h00_z.symm); simp [h00_z]
    · rw [ite_eq_right huv, abs_zero]; positivity
  | succ L ih =>
    intro u hu v hv; rw [Finset.prod_range_succ]
    simpa [Nat.cast_add, Nat.cast_one, add_one_mul] using
      abs_coeff_mul_series_le_exp_bound (r := r) (s := s)
        (P := ∏ i ∈ Finset.range L, H i) (Q := H L) (by positivity)
        (ih fun i hi ↦ hH i (Nat.lt_succ_of_lt hi)) (hH L (Nat.lt_succ_self L)) u hu v hv

private theorem prod_sub_pow_telescoping {R : Type*} [CommRing R] (f : ℕ → R) (G : R) (m : ℕ) :
    (∏ i ∈ Finset.range m, f i) - G ^ m =
      ∑ j ∈ Finset.range m, (∏ i ∈ Finset.range j, f i) * G ^ (m - 1 - j) * (f j - G) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, pow_succ, Finset.sum_range_succ,
      show (∏ i ∈ Finset.range m, f i) * f m - G ^ m * G =
        ((∏ i ∈ Finset.range m, f i) - G ^ m) * G + (∏ i ∈ Finset.range m, f i) * (f m - G) by ring,
      ih, Finset.sum_mul, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have := Finset.mem_range.mp hj
    rw [show m - j = m - 1 - j + 1 by omega, pow_succ]; ring

private theorem tendsto_coeff_prod_bivarPoly (c₁ c₂ C : ℝ) (hC : 0 ≤ C)
    (F : ℕ → ℕ → MvPolynomial (Fin 2) ℝ)
    (h00 : ∀ m : ℕ, 1 ≤ m → ∀ i < m, (F m i).coeff (fin2Exp 0 0) = 1)
    (h10 : ∀ m : ℕ, 1 ≤ m → ∀ i < m, (F m i).coeff (fin2Exp 1 0) = c₁ / (m : ℝ))
    (h01 : ∀ m : ℕ, 1 ≤ m → ∀ i < m, (F m i).coeff (fin2Exp 0 1) = c₂ / (m : ℝ))
    (hrem : ∀ m : ℕ, 1 ≤ m → ∀ i < m, ∀ a b : ℕ, 2 ≤ a + b →
      |(F m i).coeff (fin2Exp a b)| ≤ C / (m : ℝ) ^ (a + b))
    (r s : ℕ) :
    Tendsto (fun m : ℕ ↦ (∏ i ∈ Finset.range m, F m i).coeff (fin2Exp r s))
      atTop (nhds (MvPowerSeries.coeff (fin2Exp r s) (expBivarSeries c₁ c₂))) := by
  let M₀ : ℝ := max 1 (max (max |c₁| |c₂|) C)
  have hM₀_one : 1 ≤ M₀ := le_max_left _ _
  have hM₀_c1 : |c₁| ≤ M₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hM₀_c2 : |c₂| ≤ M₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hM₀_C : C ≤ M₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hfrs : (1 : ℝ) ≤ (r ! : ℝ) * (s ! : ℝ) :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos r)
      (by exact_mod_cast Nat.factorial_pos s)
  let B : ℝ := ((r ! : ℝ) * (s ! : ℝ)) * M₀
  have hB_one : 1 ≤ B := one_le_mul_of_one_le_of_one_le hfrs hM₀_one
  have hM₀_le_B : M₀ ≤ B := le_mul_of_one_le_left (by positivity) hfrs
  have hsingle_F : ∀ (m : ℕ), 1 ≤ m → ∀ i < m, ∀ a ≤ r, ∀ b ≤ s,
      |MvPowerSeries.coeff (fin2Exp a b) (F m i : MvPowerSeries (Fin 2) ℝ)| ≤
        ((B / (m : ℝ)) ^ a / (a ! : ℝ)) * ((B / (m : ℝ)) ^ b / (b ! : ℝ)) := by
    intro m hm i him a ha b hb; rw [MvPolynomial.coeff_coe]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    by_cases h0 : a + b = 0
    · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by omega, by omega⟩; rw [h00 m hm i him]; simp
    · by_cases h1 : a + b = 1
      · rcases (show (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [h10 m hm i him, abs_div, abs_of_pos hm_pos]
          simpa using div_le_div_of_nonneg_right (hM₀_c1.trans hM₀_le_B) hm_pos.le
        · rw [h01 m hm i him, abs_div, abs_of_pos hm_pos]
          simpa using div_le_div_of_nonneg_right (hM₀_c2.trans hM₀_le_B) hm_pos.le
      · refine (hrem m hm i him a b (by omega)).trans ?_
        rw [show ((B / (m : ℝ)) ^ a / (a ! : ℝ)) * ((B / (m : ℝ)) ^ b / (b ! : ℝ)) =
          (B ^ (a + b) / ((a ! : ℝ) * (b ! : ℝ))) / (m : ℝ) ^ (a + b) by
            rw [div_pow, div_pow, pow_add, pow_add]; ring]
        refine div_le_div_of_nonneg_right ?_ (pow_pos hm_pos _).le
        have hfab_le : (a ! : ℝ) * (b ! : ℝ) ≤ (r ! : ℝ) * (s ! : ℝ) :=
          mul_le_mul (by exact_mod_cast Nat.factorial_le ha)
            (by exact_mod_cast Nat.factorial_le hb) (by positivity) (by positivity)
        have hfab_pos : (0 : ℝ) < (a ! : ℝ) * (b ! : ℝ) := by positivity
        rw [le_div_iff₀ hfab_pos]
        calc C * ((a ! : ℝ) * (b ! : ℝ))
            ≤ M₀ ^ (a + b) * ((r ! : ℝ) * (s ! : ℝ)) :=
              mul_le_mul (hM₀_C.trans (le_self_pow₀ hM₀_one (by omega))) hfab_le
                hfab_pos.le (by positivity)
          _ ≤ M₀ ^ (a + b) * ((r ! : ℝ) * (s ! : ℝ)) ^ (a + b) :=
              mul_le_mul_of_nonneg_left (le_self_pow₀ hfrs (by omega)) (by positivity)
          _ = B ^ (a + b) := by dsimp [B]; ring
  let C₂ : ℝ := C + B ^ (r + s)
  have hdiff : Tendsto (fun m : ℕ ↦ (∏ i ∈ Finset.range m, F m i).coeff (fin2Exp r s) -
      MvPowerSeries.coeff (fin2Exp r s) (expBivarSeries c₁ c₂)) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds (x := (r + 1 : ℝ) * (s + 1 : ℝ) * (2 * B) ^ (r + s) * C₂)).div_atTop
        tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [Real.norm_eq_abs]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    let E : MvPowerSeries (Fin 2) ℝ := expBivarSeries (c₁ / (m : ℝ)) (c₂ / (m : ℝ))
    have hEm : E ^ m = expBivarSeries c₁ c₂ := by
      dsimp [E]; rw [expBivarSeries_pow, mul_div_cancel₀ _ hm_pos.ne', mul_div_cancel₀ _ hm_pos.ne']
    have hcoe_prod : ∀ k : ℕ, ((∏ i ∈ Finset.range k, F m i : MvPolynomial (Fin 2) ℝ) :
        MvPowerSeries (Fin 2) ℝ) = ∏ i ∈ Finset.range k, (F m i : MvPowerSeries (Fin 2) ℝ) := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [Finset.prod_range_succ, Finset.prod_range_succ, MvPolynomial.coe_mul, ih]
    have hcoe : (∏ i ∈ Finset.range m, F m i).coeff (fin2Exp r s) -
        MvPowerSeries.coeff (fin2Exp r s) (expBivarSeries c₁ c₂) =
        MvPowerSeries.coeff (fin2Exp r s)
          ((∏ i ∈ Finset.range m, (F m i : MvPowerSeries (Fin 2) ℝ)) - E ^ m) := by
      rw [hEm, map_sub, ← hcoe_prod m, MvPolynomial.coeff_coe]
    rw [hcoe, prod_sub_pow_telescoping (fun i ↦ (F m i : MvPowerSeries (Fin 2) ℝ)) E m, map_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (g := fun _ ↦ ((r : ℝ) + 1) * ((s : ℝ) + 1) * (2 * B) ^ (r + s) * (C₂ / (m : ℝ) ^ 2))
      fun j hj ↦ ?_).trans ?_)
    · have hjm : j < m := Finset.mem_range.mp hj
      have hF_prod : ∀ a ≤ r, ∀ b ≤ s,
          |MvPowerSeries.coeff (fin2Exp a b)
            (∏ i ∈ Finset.range j, (F m i : MvPowerSeries (Fin 2) ℝ))| ≤
            (B ^ a / (a ! : ℝ)) * (B ^ b / (b ! : ℝ)) := fun a ha b hb ↦ by
        refine (abs_coeff_prod_series_le_exp_bound (r := r) (s := s)
          (H := fun i ↦ (F m i : MvPowerSeries (Fin 2) ℝ)) (α := B / (m : ℝ)) (by positivity) j
          (fun i hi ↦ hsingle_F m hm i (hi.trans hjm)) a ha b hb).trans ?_
        have hjB : (j : ℝ) * (B / (m : ℝ)) ≤ B :=
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hjm.le) (by positivity)).trans_eq
            (mul_div_cancel₀ B hm_pos.ne')
        exact mul_le_mul
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hjB a) (by positivity))
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hjB b) (by positivity))
          (by positivity) (by positivity)
      have hE_pow : ∀ a ≤ r, ∀ b ≤ s,
          |MvPowerSeries.coeff (fin2Exp a b) (E ^ (m - 1 - j))| ≤
            (B ^ a / (a ! : ℝ)) * (B ^ b / (b ! : ℝ)) := fun a _ b _ ↦ by
        have hcB : ∀ c : ℝ, |c| ≤ B → |((m - 1 - j : ℕ) : ℝ) * (c / (m : ℝ))| ≤ B := fun c hc ↦ by
          rw [abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hm_pos]
          exact (mul_le_mul (by exact_mod_cast (show m - 1 - j ≤ m by omega))
            (div_le_div_of_nonneg_right hc hm_pos.le) (by positivity) hm_pos.le).trans_eq
            (mul_div_cancel₀ B hm_pos.ne')
        dsimp [E]; rw [expBivarSeries_pow]
        exact abs_coeff_expBivarSeries_le (hcB c₁ (hM₀_c1.trans hM₀_le_B))
          (hcB c₂ (hM₀_c2.trans hM₀_le_B)) a b
      have hUG_bound : ∀ u ≤ r, ∀ v ≤ s,
          |MvPowerSeries.coeff (fin2Exp u v)
            ((∏ i ∈ Finset.range j, (F m i : MvPowerSeries (Fin 2) ℝ)) * E ^ (m - 1 - j))| ≤
            (2 * B) ^ (r + s) := fun u hu v hv ↦ by
        have hmul := abs_coeff_mul_series_le_exp_bound (r := r) (s := s)
          (by positivity) hF_prod hE_pow u hu v hv
        rw [← two_mul] at hmul
        exact hmul.trans ((mul_le_mul
          (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos u))
          (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos v))
          (by positivity) (by positivity)).trans
          ((pow_add (2 * B) u v).symm ▸ pow_le_pow_right₀ (by linarith) (by omega)))
      have hR_bound : ∀ a ≤ r, ∀ b ≤ s,
          |MvPowerSeries.coeff (fin2Exp a b) ((F m j : MvPowerSeries (Fin 2) ℝ) - E)| ≤
            C₂ / (m : ℝ) ^ 2 := fun a ha b hb ↦ by
        rw [map_sub, MvPolynomial.coeff_coe]
        by_cases h0 : a + b = 0
        · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by omega, by omega⟩
          dsimp [E, C₂]; rw [h00 m hm j hjm, coeff_expBivarSeries]
          simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, ne_eq, one_ne_zero,
            not_false_eq_true, div_self, mul_one, sub_self, abs_zero]
          positivity
        · by_cases h1 : a + b = 1
          · rcases (show (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · dsimp [E, C₂]; rw [h10 m hm j hjm, coeff_expBivarSeries]
              simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, pow_zero,
                Nat.factorial_zero, ne_eq, one_ne_zero, not_false_eq_true, div_self, mul_one,
                sub_self, abs_zero]
              positivity
            · dsimp [E, C₂]; rw [h01 m hm j hjm, coeff_expBivarSeries]
              simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, ne_eq, one_ne_zero,
                not_false_eq_true, div_self, pow_one, Nat.factorial_one, div_one, one_mul,
                sub_self, abs_zero]
              positivity
          · have hab2 : 2 ≤ a + b := by omega
            have hF_ab : |(F m j).coeff (fin2Exp a b)| ≤ C / (m : ℝ) ^ 2 :=
              (hrem m hm j hjm a b hab2).trans (div_le_div_of_nonneg_left hC (pow_pos hm_pos 2)
                (pow_le_pow_right₀ (by exact_mod_cast hm) hab2))
            have hE_ab : |MvPowerSeries.coeff (fin2Exp a b) E| ≤ B ^ (r + s) / (m : ℝ) ^ 2 := by
              have h1' : |c₁ / (m : ℝ)| ≤ B / (m : ℝ) := by
                rw [abs_div, abs_of_pos hm_pos]
                exact div_le_div_of_nonneg_right (hM₀_c1.trans hM₀_le_B) hm_pos.le
              have h2' : |c₂ / (m : ℝ)| ≤ B / (m : ℝ) := by
                rw [abs_div, abs_of_pos hm_pos]
                exact div_le_div_of_nonneg_right (hM₀_c2.trans hM₀_le_B) hm_pos.le
              refine (abs_coeff_expBivarSeries_le h1' h2' a b).trans ?_
              rw [div_pow, div_pow, show (B ^ a / (m : ℝ) ^ a / (a ! : ℝ)) *
                  (B ^ b / (m : ℝ) ^ b / (b ! : ℝ)) =
                  ((B ^ a / (a ! : ℝ)) * (B ^ b / (b ! : ℝ))) / (m : ℝ) ^ (a + b) by
                rw [pow_add]; ring]
              have hBab : (B ^ a / (a ! : ℝ)) * (B ^ b / (b ! : ℝ)) ≤ B ^ (r + s) :=
                (mul_le_mul (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos a))
                  (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos b))
                  (by positivity) (by positivity)).trans
                  ((pow_add B a b).symm ▸ pow_le_pow_right₀ hB_one (by omega))
              exact (div_le_div_of_nonneg_right hBab (pow_pos hm_pos _).le).trans
                (div_le_div_of_nonneg_left (by positivity) (pow_pos hm_pos 2)
                  (pow_le_pow_right₀ (by exact_mod_cast hm) hab2))
            dsimp [C₂]; rw [add_div]; exact (abs_sub _ _).trans (add_le_add hF_ab hE_ab)
      rw [coeff_mul_fin2Exp_series]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
        (g := fun _ ↦ (s + 1 : ℝ) * ((2 * B) ^ (r + s) * (C₂ / (m : ℝ) ^ 2)))
        fun a ha ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_).trans ?_)
      · have har := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        refine (Finset.sum_le_sum (g := fun _ ↦ (2 * B) ^ (r + s) * (C₂ / (m : ℝ) ^ 2))
          fun b hb ↦ ?_).trans (by simp)
        have hbs := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
        rw [abs_mul]
        exact mul_le_mul (hUG_bound a har b hbs) (hR_bound (r - a) (by omega) (s - b) (by omega))
          (abs_nonneg _) (by positivity)
      · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring_nf; rfl
    · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [sq]; field_simp [hm_pos.ne']; rfl
  simpa using hdiff.add_const (MvPowerSeries.coeff (fin2Exp r s) (expBivarSeries c₁ c₂))

private theorem memLp_finset_sum_clt {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ} {p : ℝ≥0∞} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact MemLp.zero
  | insert a s has ih =>
    rw [show (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω from
      funext fun _ ↦ Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem expect_transGenCharPoly_cltPartialSum_eq_prod {n₁ n₂ k : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : ℕ → Ω → Matrix (Fin n₁) (Fin k) ℝ} {B : ℕ → Ω → Matrix (Fin n₂) (Fin k) ℝ}
    (h_indep : iIndepFun (fun i ω ↦ (A i ω, B i ω)) μ)
    (h_inv : ∀ i, IsJointSPMBiInvariant μ (A i) (B i))
    (hA_lp : ∀ i a b, MemLp (fun ω ↦ A i ω a b) ((2 * k : ℕ) : ℝ≥0∞) μ)
    (hB_lp : ∀ i a b, MemLp (fun ω ↦ B i ω a b) ((2 * k : ℕ) : ℝ≥0∞) μ) (m : ℕ) :
    expectMvPoly μ (fun ω ↦ transGenCharPoly (cltPartialSum A m ω) (cltPartialSum B m ω)) =
      bivarPolyDiffApply (∏ i ∈ Finset.range m, mvPolyToBivarPoly k n₁ n₂
        (expectMvPoly μ (fun ω ↦ transGenCharPoly ((Real.sqrt (m : ℝ))⁻¹ • A i ω)
          ((Real.sqrt (m : ℝ))⁻¹ • B i ω)))) (monomialXYZ k n₁ n₂) := by
  let sc : ℝ := (Real.sqrt (m : ℝ))⁻¹
  let A' : ℕ → Ω → Matrix (Fin n₁) (Fin k) ℝ := fun i ω ↦ sc • A i ω
  let B' : ℕ → Ω → Matrix (Fin n₂) (Fin k) ℝ := fun i ω ↦ sc • B i ω
  let F : ℕ → MvPolynomial (Fin 2) ℝ := fun i ↦
    mvPolyToBivarPoly k n₁ n₂ (expectMvPoly μ (fun ω ↦ transGenCharPoly (A' i ω) (B' i ω)))
  have hae : ∀ i, AEMeasurable (fun ω ↦ (A i ω, B i ω)) μ := fun i ↦
    (h_inv i 1 one_mem_spmSet 1 one_mem_spmSet 1 one_mem_spmSet).aemeasurable_fst
  have hind_step : ∀ j : ℕ, expectMvPoly μ (fun ω ↦
      transGenCharPoly (∑ i ∈ Finset.range j, A' i ω) (∑ i ∈ Finset.range j, B' i ω)) =
      bivarPolyDiffApply (∏ i ∈ Finset.range j, F i) (monomialXYZ k n₁ n₂) := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      have hind0 := h_indep.indepFun_finset₀ (Finset.range j) ({j} : Finset ℕ) (by simp) hae
      let sumMap : (Finset.range j → Matrix (Fin n₁) (Fin k) ℝ × Matrix (Fin n₂) (Fin k) ℝ) →
          Matrix (Fin n₁) (Fin k) ℝ × Matrix (Fin n₂) (Fin k) ℝ :=
        fun u ↦ (∑ x : Finset.range j, sc • (u x).1, ∑ x : Finset.range j, sc • (u x).2)
      have hsum_meas : Measurable sumMap := by
        refine (Measurable.of_eval_matrix _ fun _ _ ↦ ?_).prodMk
          (Measurable.of_eval_matrix _ fun _ _ ↦ ?_) <;>
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        · exact Finset.measurable_sum _ fun x _ ↦ measurable_const.mul
            (Matrix.measurable_apply.comp (measurable_fst.comp (measurable_pi_apply x)))
        · exact Finset.measurable_sum _ fun x _ ↦ measurable_const.mul
            (Matrix.measurable_apply.comp (measurable_snd.comp (measurable_pi_apply x)))
      have hind_pair : IndepFun
          (fun ω ↦ (∑ i ∈ Finset.range j, A' i ω, ∑ i ∈ Finset.range j, B' i ω))
          (fun ω ↦ (A' j ω, B' j ω)) μ := by
        have hcomp := hind0.comp hsum_meas
          ((measurable_smul_pair sc sc).comp (measurable_pi_apply ⟨j, Finset.mem_singleton_self j⟩))
        have hL : (sumMap ∘ fun ω (x : Finset.range j) ↦ (A x.1 ω, B x.1 ω)) =
            fun ω ↦ (∑ i ∈ Finset.range j, A' i ω, ∑ i ∈ Finset.range j, B' i ω) := by
          ext ω : 1; dsimp only [Function.comp_apply, sumMap, A', B']
          rw [Finset.univ_eq_attach, Finset.sum_attach (Finset.range j) (fun i ↦ sc • A i ω),
            Finset.sum_attach (Finset.range j) (fun i ↦ sc • B i ω)]
        rwa [hL] at hcomp
      simpa only [Finset.sum_range_succ, Finset.prod_range_succ] using
        expect_transGenCharPoly_add_of_isJointSPMBiInvariant hind_pair
          (isJointSPMBiInvariant_smul (h_inv j) sc sc)
          (fun a b ↦ by
            simp_rw [Matrix.sum_apply]
            exact memLp_finset_sum_clt fun i _ ↦ (hA_lp i a b).const_mul sc)
          (fun a b ↦ by
            simp_rw [Matrix.sum_apply]
            exact memLp_finset_sum_clt fun i _ ↦ (hB_lp i a b).const_mul sc)
          (fun a b ↦ (hA_lp j a b).const_mul sc) (fun a b ↦ (hB_lp j a b).const_mul sc)
          ih (expect_transGenCharPoly_eq_bivarPolyDiffApply μ (A' j) (B' j)).symm
  rw [show (fun ω ↦ transGenCharPoly (cltPartialSum A m ω) (cltPartialSum B m ω)) =
    fun ω ↦ transGenCharPoly (∑ i ∈ Finset.range m, A' i ω) (∑ i ∈ Finset.range m, B' i ω) from
    funext fun _ ↦ by simp [cltPartialSum_apply, Finset.smul_sum, A', B', sc], hind_step m]

/-- Coefficient extraction for `bivarSeriesDiffApply` acting on `monomialXYZ k n₁ n₂`. -/
theorem coeff_bivarSeriesDiffApply_monomialXYZ (S : MvPowerSeries (Fin 2) ℝ)
    {k n₁ n₂ r s : ℕ} (hr : r ≤ n₁) (hs : s ≤ n₂) (hrs : r + s ≤ k) :
    (bivarSeriesDiffApply S (monomialXYZ k n₁ n₂)).coeff
        (fin3Exp (k - (r + s)) (n₁ - r) (n₂ - s)) =
      MvPowerSeries.coeff (fin2Exp r s) S * (k.descFactorial (r + s) : ℝ) *
        (n₁.descFactorial r : ℝ) * (n₂.descFactorial s : ℝ) := by
  classical
  rw [bivarSeriesDiffApply_monomialXYZ, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single r, Finset.sum_eq_single s]
  · rw [ite_eq_left hrs, MvPolynomial.coeff_monomial, ite_eq_left rfl]
  · intro s' hs' hss'; split_ifs with h1
    · rw [MvPolynomial.coeff_monomial, ite_eq_right]; intro h2
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs')
      have := (fin3Exp_inj.mp h2).2.2; exact hss' (by omega)
    · simp
  · intro abs; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hs)) abs
  · intro r' hr' hrr'; refine Finset.sum_eq_zero fun s' _ ↦ ?_; split_ifs with h1
    · rw [MvPolynomial.coeff_monomial, ite_eq_right]; intro h2
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr')
      have := (fin3Exp_inj.mp h2).2.1; exact hrr' (by omega)
    · simp
  · intro abs; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)) abs

private theorem mem_support_bivarSeriesDiffApply_monomialXYZ {S : MvPowerSeries (Fin 2) ℝ}
    {k n₁ n₂ : ℕ} {m : Fin 3 →₀ ℕ}
    (hm : m ∈ (bivarSeriesDiffApply S (monomialXYZ k n₁ n₂)).support) :
    ∃ r s : ℕ, r ≤ n₁ ∧ s ≤ n₂ ∧ r + s ≤ k ∧
      m = fin3Exp (k - (r + s)) (n₁ - r) (n₂ - s) := by
  classical
  rw [MvPolynomial.mem_support_iff, bivarSeriesDiffApply_monomialXYZ, MvPolynomial.coeff_sum] at hm
  obtain ⟨r, hr, hrm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [MvPolynomial.coeff_sum] at hrm
  obtain ⟨s, hs, hsm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrm
  split_ifs at hsm with hrs
  · rw [MvPolynomial.coeff_monomial] at hsm; split_ifs at hsm with heq
    · exact ⟨r, s, Nat.lt_succ_iff.mp (Finset.mem_range.mp hr),
        Nat.lt_succ_iff.mp (Finset.mem_range.mp hs), hrs, heq.symm⟩
    · exact absurd rfl hsm
  · simp at hsm

/-- Multivariate polynomial central limit theorem (coefficientwise convergence): for mutually
independent jointly $\mathcal{SPM}$-bi-invariant random matrix pairs $(A_i, B_i)$ with uniformly
bounded $L^{2k}$ entry norms and expected traces
$\mathbb{E}[\mathrm{Tr}(A_i A_i^{\mathsf{T}})] = \theta_1 n_1 k$ and
$\mathbb{E}[\mathrm{Tr}(B_i B_i^{\mathsf{T}})] = \theta_2 n_2 k$, every coefficient of
$\mathbb{E}[q_{C_m, D_m}]$ converges as $m \to \infty$ to the corresponding coefficient of
$e^{\theta_1 \partial_x \partial_y + \theta_2 \partial_x \partial_z}\{x^k y^{n_1} z^{n_2}\}$. -/
theorem tendsto_expect_transGenCharPoly_clt {n₁ n₂ k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : ℕ → Ω → Matrix (Fin n₁) (Fin k) ℝ} {B : ℕ → Ω → Matrix (Fin n₂) (Fin k) ℝ} {θ₁ θ₂ : ℝ}
    (h_indep : iIndepFun (fun i ω ↦ (A i ω, B i ω)) μ)
    (h_inv : ∀ i, IsJointSPMBiInvariant μ (A i) (B i))
    (hA_bdd : ∃ M : ℝ≥0, ∀ i a b, MemLp (fun ω ↦ A i ω a b) ((2 * k : ℕ) : ℝ≥0∞) μ ∧
      eLpNorm (fun ω ↦ A i ω a b) ((2 * k : ℕ) : ℝ≥0∞) μ ≤ M)
    (hB_bdd : ∃ M : ℝ≥0, ∀ i a b, MemLp (fun ω ↦ B i ω a b) ((2 * k : ℕ) : ℝ≥0∞) μ ∧
      eLpNorm (fun ω ↦ B i ω a b) ((2 * k : ℕ) : ℝ≥0∞) μ ≤ M)
    (hA_tr : ∀ i, ∫ ω, (A i ω * (A i ω)ᵀ).trace ∂μ = θ₁ * (n₁ : ℝ) * (k : ℝ))
    (hB_tr : ∀ i, ∫ ω, (B i ω * (B i ω)ᵀ).trace ∂μ = θ₂ * (n₂ : ℝ) * (k : ℝ))
    (e : Fin 3 →₀ ℕ) :
    Tendsto (fun m : ℕ ↦ (expectMvPoly μ (fun ω ↦
        transGenCharPoly (cltPartialSum A m ω) (cltPartialSum B m ω))).coeff e)
      atTop
      (nhds ((bivarSeriesDiffApply (expBivarSeries θ₁ θ₂) (monomialXYZ k n₁ n₂)).coeff e)) := by
  obtain ⟨MA, hMA⟩ := hA_bdd; obtain ⟨MB, hMB⟩ := hB_bdd
  let M : ℝ≥0 := max (max MA MB) 1
  have hM_one : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right (max MA MB) 1
  have hA_M : ∀ i a b, MemLp (fun ω ↦ A i ω a b) ((2 * k : ℕ) : ℝ≥0∞) μ ∧
      eLpNorm (fun ω ↦ A i ω a b) ((2 * k : ℕ) : ℝ≥0∞) μ ≤ M := fun i a b ↦
    ⟨(hMA i a b).1, (hMA i a b).2.trans (ENNReal.coe_le_coe.mpr
      ((le_max_left MA MB).trans (le_max_left _ 1)))⟩
  have hB_M : ∀ i a b, MemLp (fun ω ↦ B i ω a b) ((2 * k : ℕ) : ℝ≥0∞) μ ∧
      eLpNorm (fun ω ↦ B i ω a b) ((2 * k : ℕ) : ℝ≥0∞) μ ≤ M := fun i a b ↦
    ⟨(hMB i a b).1, (hMB i a b).2.trans (ENNReal.coe_le_coe.mpr
      ((le_max_right MA MB).trans (le_max_left _ 1)))⟩
  let F : ℕ → ℕ → MvPolynomial (Fin 2) ℝ := fun m i ↦ mvPolyToBivarPoly k n₁ n₂
    (expectMvPoly μ (fun ω ↦
      transGenCharPoly ((Real.sqrt (m : ℝ))⁻¹ • A i ω) ((Real.sqrt (m : ℝ))⁻¹ • B i ω)))
  simp_rw [fun m ↦ expect_transGenCharPoly_cltPartialSum_eq_prod h_indep h_inv
    (fun i a b ↦ (hA_M i a b).1) (fun i a b ↦ (hB_M i a b).1) m]
  by_cases he : ∃ r s : ℕ, r ≤ n₁ ∧ s ≤ n₂ ∧ r + s ≤ k ∧
      e = fin3Exp (k - (r + s)) (n₁ - r) (n₂ - s)
  · obtain ⟨r, s, hr, hs, hrs, rfl⟩ := he
    let c₁ : ℝ := if 1 ≤ n₁ ∧ 1 ≤ k then θ₁ else 0
    let c₂ : ℝ := if 1 ≤ n₂ ∧ 1 ≤ k then θ₂ else 0
    let C : ℝ := (2 : ℝ) ^ n₁ * (2 : ℝ) ^ n₂ * (2 : ℝ) ^ k * ((k ! : ℝ) ^ 2) * (M : ℝ) ^ (2 * k)
    have hF_coeff : ∀ (m : ℕ), 1 ≤ m → ∀ (i a b : ℕ), (F m i).coeff (fin2Exp a b) =
        if a ≤ n₁ ∧ b ≤ n₂ ∧ a + b ≤ k then
          ((∫ ω, minorSumCoeff (A i ω) (B i ω) a b ∂μ) /
            ((k.descFactorial (a + b) : ℝ) * (n₁.descFactorial a : ℝ) *
              (n₂.descFactorial b : ℝ))) / (m : ℝ) ^ (a + b)
        else 0 := fun m _ i a b ↦ by
      dsimp only [F]; rw [coeff_mvPolyToBivarPoly]
      split_ifs with hcond
      · rcases hcond with ⟨ha, hb, hab⟩
        rw [coeff_expectMvPoly_of_support_subset μ (S := suppBound k n₁ n₂) fun _ _ hu ↦
          MvPolynomial.notMem_support_iff.mp fun hmem ↦
            hu (support_transGenCharPoly_subset _ _ hmem)]
        have hcongr : (fun ω ↦ (transGenCharPoly ((Real.sqrt (m : ℝ))⁻¹ • A i ω)
            ((Real.sqrt (m : ℝ))⁻¹ • B i ω)).coeff (fin3Exp (k - (a + b)) (n₁ - a) (n₂ - b))) =
            fun ω ↦ ((m : ℝ) ^ (a + b))⁻¹ * minorSumCoeff (A i ω) (B i ω) a b := funext fun _ ↦ by
          rw [coeff_transGenCharPoly_minor _ _ ha hb hab, minorSumCoeff_smul, inv_pow,
            Real.sq_sqrt (Nat.cast_nonneg m), ← pow_add, inv_pow]
        rw [hcongr, integral_const_mul, div_div]; ring
      · rfl
    have h00 : ∀ m : ℕ, 1 ≤ m → ∀ i < m, (F m i).coeff (fin2Exp 0 0) = 1 := fun m hm i _ ↦ by
      rw [hF_coeff m hm i 0 0, ite_eq_left ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩]; simp
    have h10 : ∀ m : ℕ, 1 ≤ m → ∀ i < m, (F m i).coeff (fin2Exp 1 0) = c₁ / (m : ℝ) :=
        fun m hm i _ ↦ by
      rw [hF_coeff m hm i 1 0]
      by_cases h1 : 1 ≤ n₁ ∧ 1 ≤ k
      · rw [ite_eq_left ⟨h1.1, Nat.zero_le _, by omega⟩, show c₁ = θ₁ from ite_eq_left h1]
        simp_rw [minorSumCoeff_one_zero, hA_tr i, add_zero, pow_one, Nat.descFactorial_one,
          Nat.descFactorial_zero, Nat.cast_one, mul_one]
        congr 1; field_simp [show (n₁ : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega),
          show (k : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega)]
      · rw [ite_eq_right (fun hc ↦ h1 ⟨hc.1, by omega⟩),
          show c₁ = 0 from ite_eq_right h1, zero_div]
    have h01 : ∀ m : ℕ, 1 ≤ m → ∀ i < m, (F m i).coeff (fin2Exp 0 1) = c₂ / (m : ℝ) :=
        fun m hm i _ ↦ by
      rw [hF_coeff m hm i 0 1]
      by_cases h2 : 1 ≤ n₂ ∧ 1 ≤ k
      · rw [ite_eq_left ⟨Nat.zero_le _, h2.1, by omega⟩, show c₂ = θ₂ from ite_eq_left h2]
        simp_rw [minorSumCoeff_zero_one, hB_tr i, zero_add, pow_one, Nat.descFactorial_one,
          Nat.descFactorial_zero, Nat.cast_one, mul_one]
        congr 1; field_simp [show (n₂ : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega),
          show (k : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega)]
      · rw [ite_eq_right (fun hc ↦ h2 ⟨hc.2.1, by omega⟩),
          show c₂ = 0 from ite_eq_right h2, zero_div]
    have hchoose_two_pow : ∀ (N u : ℕ), (N.choose u : ℝ) ≤ (2 : ℝ) ^ N := fun N u ↦ by
      exact_mod_cast (by
        simpa [Finset.card_powersetCard] using Finset.card_le_card
          (show (Finset.univ : Finset (Fin N)).powersetCard u ⊆ Finset.univ.powerset from
            fun S _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ S)) : N.choose u ≤ 2 ^ N)
    have hrem : ∀ m : ℕ, 1 ≤ m → ∀ i < m, ∀ a b : ℕ, 2 ≤ a + b →
        |(F m i).coeff (fin2Exp a b)| ≤ C / (m : ℝ) ^ (a + b) := fun m hm i _ a b _ ↦ by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      rw [hF_coeff m hm i a b]; split_ifs with hcond
      · rcases hcond with ⟨ha, hb, hab⟩
        rw [abs_div, abs_div, abs_of_pos (pow_pos hm_pos _)]
        refine div_le_div_of_nonneg_right ?_ (pow_pos hm_pos _).le
        have hden : (1 : ℝ) ≤ |(k.descFactorial (a + b) : ℝ) *
            (n₁.descFactorial a : ℝ) * (n₂.descFactorial b : ℝ)| := by
          rw [abs_of_nonneg (by positivity)]
          exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.descFactorial_pos.mpr hab)
            (Nat.descFactorial_pos.mpr ha)) (Nat.descFactorial_pos.mpr hb)
        refine (div_le_self (abs_nonneg _) hden).trans
          ((integrable_and_abs_integral_minorSumCoeff_le (hA_M i) (hB_M i) hab).2.trans ?_)
        dsimp [C]
        exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (hchoose_two_pow n₁ a)
          (hchoose_two_pow n₂ b) (by positivity) (by positivity)) (hchoose_two_pow k (a + b))
          (by positivity) (by positivity))
          (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.factorial_le hab) 2)
          (by positivity) (by positivity))
          (pow_le_pow_right₀ hM_one (by omega)) (by positivity) (by positivity)
      · rw [abs_zero]; dsimp [C]; positivity
    have hlim_rs := tendsto_coeff_prod_bivarPoly c₁ c₂ C (by dsimp [C]; positivity)
      F h00 h10 h01 hrem r s
    simp_rw [coeff_bivarPolyDiffApply_monomialXYZ _ hr hs hrs,
      coeff_bivarSeriesDiffApply_monomialXYZ _ hr hs hrs]
    rw [coeff_expBivarSeries] at hlim_rs ⊢
    have hc1_pow : c₁ ^ r = θ₁ ^ r := by
      rcases eq_or_ne r 0 with rfl | hr0
      · simp
      · rw [show c₁ = θ₁ from ite_eq_left ⟨by omega, by omega⟩]
    have hc2_pow : c₂ ^ s = θ₂ ^ s := by
      rcases eq_or_ne s 0 with rfl | hs0
      · simp
      · rw [show c₂ = θ₂ from ite_eq_left ⟨by omega, by omega⟩]
    rw [← hc1_pow, ← hc2_pow]
    simpa only [mul_assoc] using hlim_rs.mul_const
      ((k.descFactorial (r + s) : ℝ) * ((n₁.descFactorial r : ℝ) * (n₂.descFactorial s : ℝ)))
  · have hL : (fun m : ℕ ↦ (bivarPolyDiffApply (∏ i ∈ Finset.range m, F m i)
        (monomialXYZ k n₁ n₂)).coeff e) = fun _ ↦ 0 := funext fun m ↦
      MvPolynomial.notMem_support_iff.mp fun hmem ↦
        he (mem_support_bivarPolyDiffApply_monomialXYZ hmem)
    have hR : (bivarSeriesDiffApply (expBivarSeries θ₁ θ₂) (monomialXYZ k n₁ n₂)).coeff e = 0 :=
      MvPolynomial.notMem_support_iff.mp fun hmem ↦
        he (mem_support_bivarSeriesDiffApply_monomialXYZ hmem)
    rw [hL, hR]
    exact tendsto_const_nhds

/-- Pointwise evaluation convergence form of the multivariate polynomial central limit theorem. -/
theorem tendsto_eval_expect_transGenCharPoly_clt {n₁ n₂ k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : ℕ → Ω → Matrix (Fin n₁) (Fin k) ℝ} {B : ℕ → Ω → Matrix (Fin n₂) (Fin k) ℝ} {θ₁ θ₂ : ℝ}
    (h_indep : iIndepFun (fun i ω ↦ (A i ω, B i ω)) μ)
    (h_inv : ∀ i, IsJointSPMBiInvariant μ (A i) (B i))
    (hA_bdd : ∃ M : ℝ≥0, ∀ i a b, MemLp (fun ω ↦ A i ω a b) ((2 * k : ℕ) : ℝ≥0∞) μ ∧
      eLpNorm (fun ω ↦ A i ω a b) ((2 * k : ℕ) : ℝ≥0∞) μ ≤ M)
    (hB_bdd : ∃ M : ℝ≥0, ∀ i a b, MemLp (fun ω ↦ B i ω a b) ((2 * k : ℕ) : ℝ≥0∞) μ ∧
      eLpNorm (fun ω ↦ B i ω a b) ((2 * k : ℕ) : ℝ≥0∞) μ ≤ M)
    (hA_tr : ∀ i, ∫ ω, (A i ω * (A i ω)ᵀ).trace ∂μ = θ₁ * (n₁ : ℝ) * (k : ℝ))
    (hB_tr : ∀ i, ∫ ω, (B i ω * (B i ω)ᵀ).trace ∂μ = θ₂ * (n₂ : ℝ) * (k : ℝ))
    (v : Fin 3 → ℝ) :
    Tendsto (fun m : ℕ ↦ MvPolynomial.eval v
        (expectMvPoly μ (fun ω ↦ transGenCharPoly (cltPartialSum A m ω) (cltPartialSum B m ω))))
      atTop (nhds (MvPolynomial.eval v
        (bivarSeriesDiffApply (expBivarSeries θ₁ θ₂) (monomialXYZ k n₁ n₂)))) := by
  classical
  have heval_supp : ∀ (P : MvPolynomial (Fin 3) ℝ), P.support ⊆ suppBound k n₁ n₂ →
      MvPolynomial.eval v P = ∑ e ∈ suppBound k n₁ n₂, P.coeff e * (e.prod fun n d ↦ v n ^ d) := by
    intro P hP; conv_lhs => rw [P.as_sum, map_sum]
    simp_rw [MvPolynomial.eval_monomial]
    exact Finset.sum_subset hP fun e _ he ↦ by rw [MvPolynomial.notMem_support_iff.mp he, zero_mul]
  have hsuppR : (bivarSeriesDiffApply (expBivarSeries θ₁ θ₂)
      (monomialXYZ k n₁ n₂)).support ⊆ suppBound k n₁ n₂ := fun e he ↦ by
    obtain ⟨r, s, _, _, _, rfl⟩ := mem_support_bivarSeriesDiffApply_monomialXYZ he
    simp [mem_suppBound_iff]
  simp_rw [fun m ↦ heval_supp _ (support_expectMvPoly_transGenCharPoly_subset μ _ _),
    heval_supp _ hsuppR]
  have htend : ∀ S : Finset (Fin 3 →₀ ℕ),
      Tendsto (fun m : ℕ ↦ ∑ e ∈ S,
        (expectMvPoly μ (fun ω ↦ transGenCharPoly (cltPartialSum A m ω)
          (cltPartialSum B m ω))).coeff e * (e.prod fun n d ↦ v n ^ d)) atTop
        (nhds (∑ e ∈ S, (bivarSeriesDiffApply (expBivarSeries θ₁ θ₂)
          (monomialXYZ k n₁ n₂)).coeff e * (e.prod fun n d ↦ v n ^ d))) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S haS ih =>
      simp_rw [Finset.sum_insert haS]
      exact ((tendsto_expect_transGenCharPoly_clt h_indep h_inv hA_bdd hB_bdd hA_tr hB_tr
        a).mul_const _).add ih
  exact htend (suppBound k n₁ n₂)

private theorem iid_memLp_bdd_matrix {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {C : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} {p : ℝ≥0∞}
    (hid : ∀ i a b, IdentDistrib (fun ω ↦ C i ω a b) (fun ω ↦ C 0 ω a b) μ μ)
    (h0 : ∀ a b, MemLp (fun ω ↦ C 0 ω a b) p μ) :
    ∃ M : ℝ≥0, ∀ i a b, MemLp (fun ω ↦ C i ω a b) p μ ∧ eLpNorm (fun ω ↦ C i ω a b) p μ ≤ M := by
  refine ⟨(Finset.univ : Finset (Fin m × Fin n)).sup fun q ↦
    (eLpNorm (fun ω ↦ C 0 ω q.1 q.2) p μ).toNNReal, fun i a b ↦
    ⟨(hid i a b).symm.memLp_snd (h0 a b), ?_⟩⟩
  rw [(hid i a b).eLpNorm_eq, ← ENNReal.coe_toNNReal (h0 a b).eLpNorm_ne_top, ENNReal.coe_le_coe]
  exact Finset.le_sup (f := fun q : Fin m × Fin n ↦
    (eLpNorm (fun ω ↦ C 0 ω q.1 q.2) p μ).toNNReal) (Finset.mem_univ (a, b))

private theorem measurable_matrix_mul_transpose_trace {m n : ℕ} :
    Measurable fun M : Matrix (Fin m) (Fin n) ℝ ↦ (M * Mᵀ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.measurable_sum _ fun _ _ ↦ Finset.measurable_sum _ fun _ _ ↦
    Matrix.measurable_apply.mul Matrix.measurable_apply

/-- Identically distributed specialization of `tendsto_expect_transGenCharPoly_clt`. -/
theorem tendsto_expect_transGenCharPoly_clt_iid {n₁ n₂ k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : ℕ → Ω → Matrix (Fin n₁) (Fin k) ℝ} {B : ℕ → Ω → Matrix (Fin n₂) (Fin k) ℝ} {θ₁ θ₂ : ℝ}
    (h_indep : iIndepFun (fun i ω ↦ (A i ω, B i ω)) μ)
    (h_iid : ∀ i, IdentDistrib (fun ω ↦ (A i ω, B i ω)) (fun ω ↦ (A 0 ω, B 0 ω)) μ μ)
    (h_inv0 : IsJointSPMBiInvariant μ (A 0) (B 0))
    (hA0_lp : ∀ a b, MemLp (fun ω ↦ A 0 ω a b) ((2 * k : ℕ) : ℝ≥0∞) μ)
    (hB0_lp : ∀ a b, MemLp (fun ω ↦ B 0 ω a b) ((2 * k : ℕ) : ℝ≥0∞) μ)
    (hA0_tr : ∫ ω, (A 0 ω * (A 0 ω)ᵀ).trace ∂μ = θ₁ * (n₁ : ℝ) * (k : ℝ))
    (hB0_tr : ∫ ω, (B 0 ω * (B 0 ω)ᵀ).trace ∂μ = θ₂ * (n₂ : ℝ) * (k : ℝ))
    (e : Fin 3 →₀ ℕ) :
    Tendsto (fun m : ℕ ↦ (expectMvPoly μ (fun ω ↦
        transGenCharPoly (cltPartialSum A m ω) (cltPartialSum B m ω))).coeff e)
      atTop (nhds ((bivarSeriesDiffApply (expBivarSeries θ₁ θ₂) (monomialXYZ k n₁ n₂)).coeff e)) :=
  tendsto_expect_transGenCharPoly_clt h_indep
    (fun i Q₁ hQ₁ Q₂ hQ₂ R hR ↦ (h_iid i).trans
      ((h_inv0 Q₁ hQ₁ Q₂ hQ₂ R hR).trans
        ((h_iid i).symm.comp (measurable_spm_pair_action Q₁ Q₂ R))))
    (iid_memLp_bdd_matrix (fun i _ _ ↦ (h_iid i).comp (Matrix.measurable_apply.comp measurable_fst))
      hA0_lp)
    (iid_memLp_bdd_matrix (fun i _ _ ↦ (h_iid i).comp (Matrix.measurable_apply.comp measurable_snd))
      hB0_lp)
    (fun i ↦ ((h_iid i).comp (measurable_matrix_mul_transpose_trace.comp
      measurable_fst)).integral_eq.trans hA0_tr)
    (fun i ↦ ((h_iid i).comp (measurable_matrix_mul_transpose_trace.comp
      measurable_snd)).integral_eq.trans hB0_tr) e

end MultivariateCLT

end Papers.arxiv_2205_00495
