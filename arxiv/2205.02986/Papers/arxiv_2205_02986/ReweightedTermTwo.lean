module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cong Ma, Reese Pathak, Martin J.
   Wainwright, "Optimally tackling covariate shift in RKHS-based nonparametric regression",
   arXiv:2205.02986, https://arxiv.org/abs/2205.02986, DOI: https://doi.org/10.1214/23-aos2268.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02986.ReweightedTermTwoMean
public import PaperLib.Probability.EmpiricalProcess.Bousquet

/-!
# High-Probability Concentration for the Quadratic Empirical Process (`EqnKento`)

This module combines Bousquet's empirical-process concentration inequality with the Rademacher
expectation bound `termTwoB_expectation_le` and deterministic truncation bias `termTwoA_le` to
establish `termTwoB_le` and `termTwo_le`
under standard Lean axioms.

## Source correspondence

* `CovariateShift.tex`, Section 4.3 (`EqnBoundTermTwoB`, `EqnDeviationBoundTermTwoB`, `EqnKento`).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2205_02986

noncomputable section

/-- High-probability Bousquet concentration bound for `termTwoB`:
for any $n \ge 1$, with $P^n$-probability at least $1 - 1 / n^{10}$,
$\mathrm{Term}_{2b} \le 12000 \sqrt{V^2 \log^2(n) / n} \Psi(r, \mu)$. -/
theorem termTwoB_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {P Q : Measure X} [IsProbabilityMeasure P]
    {ρ : X → ℝ} {V_sq : ℝ} (hLR : IsMomentBoundedLR P Q ρ V_sq)
    {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ) (hφ : IsEigenfunBounded φ)
    {R r : ℝ} (hr : 0 < r) (hR : 0 ≤ R) {n : ℕ} (hn : 1 ≤ n) :
    MeasurableSet {x : Fin n → X |
      termTwoB (H := H) P Q ρ (Real.sqrt ((n : ℝ) * V_sq)) R r x ≤
        12000 * Real.sqrt (V_sq * (Real.log n) ^ 2 / n) * RKHS.kernelComplexity μ R r} ∧
      1 - 1 / (n : ℝ) ^ 10 ≤
        (Measure.pi fun _ : Fin n ↦ P).real {x : Fin n → X |
          termTwoB (H := H) P Q ρ (Real.sqrt ((n : ℝ) * V_sq)) R r x ≤
            12000 * Real.sqrt (V_sq * (Real.log n) ^ 2 / n) * RKHS.kernelComplexity μ R r} := by
  set τ := Real.sqrt ((n : ℝ) * V_sq)
  set Ψ := RKHS.kernelComplexity μ R r
  set Pn := Measure.pi fun _ : Fin n ↦ P
  set B := 12000 * Real.sqrt (V_sq * (Real.log n) ^ 2 / n) * Ψ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hV_pos : 0 < V_sq := lt_of_lt_of_le zero_lt_one hLR.one_le_moment
  have hτ_nn : 0 ≤ τ := Real.sqrt_nonneg _
  have hΨ_nn : 0 ≤ Ψ := RKHS.kernelComplexity_nonneg hM.mercer_eigenvalues.nonneg R r
  set u := denseBallSeq hM hR r
  set f : ℕ → X → ℝ := fun k z ↦
    truncatedLR ρ τ z * ((u k).1 z) ^ 2 - ∫ z', truncatedLR ρ τ z' * ((u k).1 z') ^ 2 ∂P
  have hf_meas : ∀ k : ℕ, Measurable (f k) := fun k ↦
    ((measurable_truncatedLR hLR.hasLR.measurable_lr τ).mul
      ((hM.measurable_apply (u k).1).pow_const 2)).sub measurable_const
  have hf_int : ∀ k : ℕ, Integrable (fun z ↦ truncatedLR ρ τ z * ((u k).1 z) ^ 2) P := fun k ↦
    integrable_truncatedLR_mul_sq hM hφ hLR.hasLR.measurable_lr hLR.hasLR.nonneg_lr hτ_nn (u k).1
  have hterm_meas : Measurable (fun x : Fin n → X ↦ termTwoB (H := H) P Q ρ τ R r x) := by
    have heq : (fun x : Fin n → X ↦ termTwoB (H := H) P Q ρ τ R r x) = fun x : Fin n → X ↦
        (n : ℝ)⁻¹ * ⨆ k : ℕ, |∑ i : Fin n, f k (x i)| := by
      ext x; exact termTwoB_eq_inv_mul_iSup hLR hM hφ hr hR hn x
    rw [heq]
    exact measurable_const.mul (Measurable.iSup fun k ↦
      continuous_abs.measurable.comp (Finset.measurable_sum _ fun i _ ↦
        (hf_meas k).comp (measurable_pi_apply i)))
  have hE_meas : MeasurableSet {x : Fin n → X | termTwoB (H := H) P Q ρ τ R r x ≤ B} :=
    hterm_meas measurableSet_Iic
  refine ⟨hE_meas, ?_⟩
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · norm_num
  · have hlog_half : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := half_le_log_nat hn2
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    rcases hΨ_nn.eq_or_lt with hΨ0 | hΨ_pos
    · have hB0 : B = 0 := by simp [B, ← hΨ0]
      have hterm0 : ∀ x : Fin n → X, termTwoB (H := H) P Q ρ τ R r x = 0 := fun x ↦ by
        rw [termTwoB_eq_inv_mul_iSup hLR hM hφ hr hR hn x]
        have hf0 : ∀ k z, truncatedLR ρ τ z * ((u k).1 z) ^ 2 = 0 := fun k z ↦ by
          have hz := sq_apply_le_ten_mul_kernelComplexity hM hφ hr hR (u k).2 z
          rw [show RKHS.kernelComplexity μ R r = 0 from hΨ0.symm, mul_zero] at hz
          have hsq0 : ((u k).1 z) ^ 2 = 0 := le_antisymm hz (sq_nonneg _)
          simp [hsq0]
        have hfk0 : ∀ k, (∑ i : Fin n, f k (x i)) = 0 := fun k ↦
          Finset.sum_eq_zero fun i _ ↦ by
            have h0 := hf0 k (x i)
            have hint0 : ∫ z', truncatedLR ρ τ z' * ((u k).1 z') ^ 2 ∂P = 0 := by
              rw [integral_congr_ae (Eventually.of_forall (hf0 k)), integral_zero]
            dsimp [f]
            rw [h0, hint0, sub_zero]
        have hsup0 : (⨆ k : ℕ, |∑ i : Fin n, f k (x i)|) = 0 := by
          simp [hfk0]
        rw [hsup0, mul_zero]
      have huniv : {x : Fin n → X | termTwoB (H := H) P Q ρ τ R r x ≤ B} = Set.univ := by
        ext x; simp [hterm0 x, hB0]
      rw [huniv, probReal_univ]
      have hdiv_nn : 0 ≤ 1 / (n : ℝ) ^ 10 := by positivity
      linarith
    · set a := 10 * τ * Ψ
      have ha_pos : 0 < a := by
        have hτ_pos : 0 < τ := Real.sqrt_pos.mpr (mul_pos hn_pos hV_pos)
        positivity
      have hf_bdd : ∀ (k : ℕ) (z : X), |f k z| ≤ a := fun k z ↦ by
        have hnn : ∀ z', 0 ≤ truncatedLR ρ τ z' * ((u k).1 z') ^ 2 := fun z' ↦
          mul_nonneg (truncatedLR_nonneg (hLR.hasLR.nonneg_lr z') hτ_nn) (sq_nonneg _)
        have hle : ∀ z', truncatedLR ρ τ z' * ((u k).1 z') ^ 2 ≤ a := fun z' ↦
          (mul_le_mul (truncatedLR_le_level ρ τ z')
            (sq_apply_le_ten_mul_kernelComplexity hM hφ hr hR (u k).2 z') (sq_nonneg _)
            hτ_nn).trans_eq (by dsimp [a]; ring)
        have h1 : 0 ≤ ∫ z', truncatedLR ρ τ z' * ((u k).1 z') ^ 2 ∂P := integral_nonneg hnn
        have h2 : ∫ z', truncatedLR ρ τ z' * ((u k).1 z') ^ 2 ∂P ≤ a :=
          (integral_mono (hf_int k) (integrable_const a) hle).trans_eq (by simp)
        exact abs_le.mpr ⟨by linarith [hnn z], by linarith [hle z]⟩
      have hf_mean : ∀ (k : ℕ) (i : Fin n), ∫ x, f k (x i) ∂Pn = 0 := fun k i ↦ by
        have hmp := measurePreserving_eval (fun _ : Fin n ↦ P) i
        have heq_int : ∫ x : Fin n → X, f k (x i) ∂Pn = ∫ z : X, f k z ∂P := by
          conv_rhs => rw [← hmp.map_eq]
          exact (integral_map hmp.measurable.aemeasurable (hf_meas k).aestronglyMeasurable).symm
        rw [heq_int]
        exact (integral_sub (hf_int k) (integrable_const _)).trans (by simp)
      set Z : (Fin n → X) → ℝ := fun x ↦ ⨆ k : ℕ, |∑ i : Fin n, f k (x i)|
      set t := 11960 * Real.sqrt ((n : ℝ) * V_sq) * Real.log (n : ℝ) * Ψ
      have ht_nn : 0 ≤ t := by positivity
      have hbous := measureReal_iSup_abs_sum_ge_le_bousquet (X := fun i (x : Fin n → X) ↦ x i)
        (fun i ↦ measurable_pi_apply i) (iIndepFun_pi fun _ ↦ aemeasurable_id)
        hf_meas ha_pos.le hf_bdd hf_mean ht_nn
      dsimp only at hbous
      set EZ := ∫ x', Z x' ∂Pn
      set σsq := ⨆ k : ℕ, ∑ i : Fin n, ∫ x : Fin n → X, (f k (x i)) ^ 2 ∂Pn
      have hEZ_le : EZ ≤ 20 * Real.sqrt ((n : ℝ) * V_sq) * Ψ := by
        have hE_tb := termTwoB_expectation_le hLR hM hφ hr hR hn
        have hZ_eq : ∀ x : Fin n → X, Z x = (n : ℝ) * termTwoB (H := H) P Q ρ τ R r x := fun x ↦ by
          rw [termTwoB_eq_inv_mul_iSup hLR hM hφ hr hR hn x, ← mul_assoc,
            mul_inv_cancel₀ hn_pos.ne', one_mul]
        have heq_EZ : EZ = (n : ℝ) * ∫ x, termTwoB (H := H) P Q ρ τ R r x ∂Pn := by
          dsimp [EZ]; simp_rw [hZ_eq, integral_const_mul]
        rw [heq_EZ]
        calc (n : ℝ) * ∫ x, termTwoB (H := H) P Q ρ τ R r x ∂Pn
            ≤ (n : ℝ) * (20 * Real.sqrt (V_sq / n) * Ψ) :=
              mul_le_mul_of_nonneg_left hE_tb hn_pos.le
          _ = 20 * ((n : ℝ) / Real.sqrt (n : ℝ)) * Real.sqrt V_sq * Ψ := by
              rw [Real.sqrt_div hV_pos.le]; ring
          _ = 20 * Real.sqrt (n : ℝ) * Real.sqrt V_sq * Ψ := by
              have hn_div : (n : ℝ) / Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) := by
                rw [div_eq_iff (Real.sqrt_pos.mpr hn_pos).ne', Real.mul_self_sqrt hn_pos.le]
              rw [hn_div]
          _ = 20 * Real.sqrt ((n : ℝ) * V_sq) * Ψ := by
              rw [Real.sqrt_mul hn_pos.le]; ring
      have hEZ_nn : 0 ≤ EZ := by
        refine integral_nonneg fun x ↦ ?_
        have hbddZ : BddAbove (Set.range fun k : ℕ ↦ |∑ i : Fin n, f k (x i)|) := by
          refine ⟨(n : ℝ) * a, ?_⟩
          rintro _ ⟨k, rfl⟩
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun i _ ↦ hf_bdd k (x i)).trans_eq (by simp))
        exact (abs_nonneg _).trans (le_ciSup hbddZ 0)
      have hσ_le : σsq ≤ 100 * (n : ℝ) * V_sq * Ψ ^ 2 := by
        refine ciSup_le fun k ↦ ?_
        have hvar_k : ∀ i : Fin n, ∫ x : Fin n → X, (f k (x i)) ^ 2 ∂Pn ≤ 100 * V_sq * Ψ ^ 2 := by
          intro i
          have hmp := measurePreserving_eval (fun _ : Fin n ↦ P) i
          have heq_i : ∫ x : Fin n → X, (f k (x i)) ^ 2 ∂Pn = ∫ z : X, (f k z) ^ 2 ∂P := by
            conv_rhs => rw [← hmp.map_eq]
            exact (integral_map hmp.measurable.aemeasurable
              ((hf_meas k).pow_const 2).aestronglyMeasurable).symm
          rw [heq_i]
          set g_k : X → ℝ := fun z ↦ truncatedLR ρ τ z * ((u k).1 z) ^ 2
          set m_k := ∫ z', g_k z' ∂P
          have hvar_le : ∫ z, (f k z) ^ 2 ∂P ≤ ∫ z, (g_k z) ^ 2 ∂P := by
            have hg_sq_int : Integrable (fun z ↦ (g_k z) ^ 2) P :=
              Integrable.of_bound
                (((measurable_truncatedLR hLR.hasLR.measurable_lr τ).mul
                  ((hM.measurable_apply (u k).1).pow_const 2)).pow_const 2).aestronglyMeasurable
                (a ^ 2) (Eventually.of_forall fun z ↦ by
                  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _)
                    ((abs_of_nonneg (mul_nonneg (truncatedLR_nonneg (hLR.hasLR.nonneg_lr z) hτ_nn)
                      (sq_nonneg _))).symm ▸ (mul_le_mul (truncatedLR_le_level ρ τ z)
                        (sq_apply_le_ten_mul_kernelComplexity hM hφ hr hR (u k).2 z)
                        (sq_nonneg _) hτ_nn).trans_eq (by dsimp [a]; ring)) 2)
            have hexp : ∫ z, (f k z) ^ 2 ∂P =
                (∫ z, (g_k z) ^ 2 ∂P) - 2 * m_k * (∫ z, g_k z ∂P) + m_k ^ 2 := by
              have h1 : (fun z : X ↦ (f k z) ^ 2) =
                  fun z ↦ ((g_k z) ^ 2 - (2 * m_k) * g_k z) + m_k ^ 2 := by
                ext z; dsimp [f, g_k, m_k]; ring
              have hg_2m_int : Integrable (fun z ↦ (2 * m_k) * g_k z) P :=
                (hf_int k).const_mul (2 * m_k)
              have hg_sub_int : Integrable (fun z ↦ (g_k z) ^ 2 - (2 * m_k) * g_k z) P :=
                hg_sq_int.sub hg_2m_int
              rw [h1, integral_add hg_sub_int (integrable_const _),
                integral_sub hg_sq_int hg_2m_int, integral_const_mul,
                integral_const, probReal_univ, smul_eq_mul, one_mul]
            have hmk_eq : ∫ z, g_k z ∂P = m_k := rfl
            rw [hexp, hmk_eq]
            nlinarith [sq_nonneg m_k]
          have hg_sq_le : ∫ z, (g_k z) ^ 2 ∂P ≤ 100 * V_sq * Ψ ^ 2 := by
            have hpw : ∀ z : X, (g_k z) ^ 2 ≤ (10 * Ψ) ^ 2 * (truncatedLR ρ τ z) ^ 2 := fun z ↦ by
              dsimp [g_k]; rw [mul_pow]
              have h4 : (((u k).1 z) ^ 2) ^ 2 ≤ (10 * Ψ) ^ 2 :=
                pow_le_pow_left₀ (sq_nonneg _)
                  (sq_apply_le_ten_mul_kernelComplexity hM hφ hr hR (u k).2 z) 2
              calc (truncatedLR ρ τ z) ^ 2 * (((u k).1 z) ^ 2) ^ 2
                  ≤ (truncatedLR ρ τ z) ^ 2 * (10 * Ψ) ^ 2 :=
                    mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
                _ = (10 * Ψ) ^ 2 * (truncatedLR ρ τ z) ^ 2 := by ring
            have hg_sq_int : Integrable (fun z ↦ (g_k z) ^ 2) P :=
              (hLR.integrable_truncatedLR_sq hτ_nn |>.const_mul ((10 * Ψ) ^ 2)).mono'
                ((((measurable_truncatedLR hLR.hasLR.measurable_lr τ).mul
                  ((hM.measurable_apply (u k).1).pow_const 2)).pow_const 2).aestronglyMeasurable)
                (Eventually.of_forall fun z ↦ by
                  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpw z)
            calc ∫ z, (g_k z) ^ 2 ∂P
                ≤ ∫ z, (10 * Ψ) ^ 2 * (truncatedLR ρ τ z) ^ 2 ∂P :=
                  integral_mono hg_sq_int
                    ((hLR.integrable_truncatedLR_sq hτ_nn).const_mul _) hpw
              _ = (10 * Ψ) ^ 2 * ∫ z, (truncatedLR ρ τ z) ^ 2 ∂P := integral_const_mul _ _
              _ ≤ (10 * Ψ) ^ 2 * V_sq :=
                  mul_le_mul_of_nonneg_left (hLR.integral_truncatedLR_sq_le hτ_nn) (sq_nonneg _)
              _ = 100 * V_sq * Ψ ^ 2 := by ring
          exact hvar_le.trans hg_sq_le
        calc ∑ i : Fin n, ∫ x : Fin n → X, (f k (x i)) ^ 2 ∂Pn
            ≤ ∑ _i : Fin n, (100 * V_sq * Ψ ^ 2) := Finset.sum_le_sum fun i _ ↦ hvar_k i
          _ = 100 * (n : ℝ) * V_sq * Ψ ^ 2 := by simp; ring
      have hsub_event : {x : Fin n → X | termTwoB (H := H) P Q ρ τ R r x ≤ B}ᶜ ⊆
          {x : Fin n → X | EZ + t ≤ Z x} := by
        intro x hx
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx ⊢
        have hZ_eq : Z x = (n : ℝ) * termTwoB (H := H) P Q ρ τ R r x := by
          rw [termTwoB_eq_inv_mul_iSup hLR hM hφ hr hR hn x, ← mul_assoc,
            mul_inv_cancel₀ hn_pos.ne', one_mul]
        have hnB : (n : ℝ) * B = 12000 * Real.sqrt ((n : ℝ) * V_sq) * Real.log (n : ℝ) * Ψ := by
          dsimp [B]
          rw [Real.sqrt_div (by positivity), Real.sqrt_mul hV_pos.le,
            Real.sqrt_sq hlog_pos.le, Real.sqrt_mul hn_pos.le]
          have h1 : (n : ℝ) * (12000 * (Real.sqrt V_sq * Real.log n / Real.sqrt n) * Ψ) =
              12000 * (((n : ℝ) / Real.sqrt n) * Real.sqrt V_sq) * Real.log n * Ψ := by ring
          have h2 : (n : ℝ) / Real.sqrt n = Real.sqrt n := by
            rw [div_eq_iff (Real.sqrt_pos.mpr hn_pos).ne', Real.mul_self_sqrt hn_pos.le]
          rw [h1, h2]
        have h40 : EZ ≤ 40 * Real.sqrt ((n : ℝ) * V_sq) * Real.log (n : ℝ) * Ψ := by
          have h12 : (1 : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith
          calc EZ ≤ 20 * Real.sqrt ((n : ℝ) * V_sq) * Ψ := hEZ_le
            _ = (20 * Real.sqrt ((n : ℝ) * V_sq) * Ψ) * 1 := by ring
            _ ≤ (20 * Real.sqrt ((n : ℝ) * V_sq) * Ψ) * (2 * Real.log (n : ℝ)) :=
                mul_le_mul_of_nonneg_left h12 (by positivity)
            _ = 40 * Real.sqrt ((n : ℝ) * V_sq) * Real.log (n : ℝ) * Ψ := by ring
        have hEZt_le : EZ + t ≤ (n : ℝ) * B := by rw [hnB]; dsimp [t]; linarith
        linarith [mul_lt_mul_of_pos_left hx hn_pos]
      have hσ_nn : 0 ≤ σsq := by
        have hb : BddAbove (Set.range fun k : ℕ ↦
            ∑ i : Fin n, ∫ x : Fin n → X, (f k (x i)) ^ 2 ∂Pn) := by
          refine ⟨(n : ℝ) * a ^ 2, ?_⟩
          rintro _ ⟨k, rfl⟩
          refine (Finset.sum_le_sum (g := fun _ ↦ a ^ 2) fun i _ ↦ ?_).trans_eq
            (by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
          have hint_sq : Integrable (fun x : Fin n → X ↦ (f k (x i)) ^ 2) Pn :=
            Integrable.of_bound
              (((hf_meas k).comp (measurable_pi_apply i)).pow_const 2).aestronglyMeasurable
              (a ^ 2) (Eventually.of_forall fun x ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hf_bdd k (x i)) 2)
          exact (integral_mono hint_sq (integrable_const (a ^ 2)) fun x ↦ by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf_bdd k (x i)) 2).trans_eq
            (by simp)
        exact (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _).trans
          (le_ciSup hb 0)
      set denom := 2 * (σsq + 2 * a * EZ) + (2 / 3) * a * t
      have hdenom_pos : 0 < denom := by
        have ht_pos : 0 < t := by dsimp [t]; positivity
        dsimp [denom]; positivity
      have hdenom_le : denom ≤
          100000 * (n : ℝ) * V_sq * Real.log (n : ℝ) * Ψ ^ 2 := by
        set S := (n : ℝ) * V_sq
        have hS_pos : 0 < S := mul_pos hn_pos hV_pos
        have hS_sq : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS_pos.le
        have h2aEZ : 2 * a * EZ ≤ 400 * S * Ψ ^ 2 := by
          calc 2 * a * EZ ≤ 2 * (10 * Real.sqrt S * Ψ) * (20 * Real.sqrt S * Ψ) :=
                mul_le_mul_of_nonneg_left hEZ_le (by positivity)
            _ = 400 * (Real.sqrt S * Real.sqrt S) * Ψ ^ 2 := by ring
            _ = 400 * S * Ψ ^ 2 := by rw [hS_sq]
        have h23at : (2 / 3) * a * t ≤ 80000 * S * Real.log (n : ℝ) * Ψ ^ 2 := by
          calc (2 / 3) * a * t
              = (239200 / 3 : ℝ) * (Real.sqrt S * Real.sqrt S) * Real.log (n : ℝ) * Ψ ^ 2 := by
                  dsimp [a, t, τ, S]; ring
            _ = (239200 / 3 : ℝ) * S * Real.log (n : ℝ) * Ψ ^ 2 := by rw [hS_sq]
            _ ≤ 80000 * S * Real.log (n : ℝ) * Ψ ^ 2 := by
                have hpos : 0 ≤ S * Real.log (n : ℝ) * Ψ ^ 2 := by positivity
                nlinarith
        have hσ_S : σsq ≤ 100 * S * Ψ ^ 2 := by
          have := hσ_le; simpa [S, mul_assoc] using this
        have h1000 : 2 * (σsq + 2 * a * EZ) ≤ 1000 * S * Ψ ^ 2 := by linarith
        have h1000_log : 1000 * S * Ψ ^ 2 ≤ 2000 * S * Real.log (n : ℝ) * Ψ ^ 2 := by
          have h12 : (1 : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith
          calc 1000 * S * Ψ ^ 2 = (1000 * S * Ψ ^ 2) * 1 := by ring
            _ ≤ (1000 * S * Ψ ^ 2) * (2 * Real.log (n : ℝ)) :=
                mul_le_mul_of_nonneg_left h12 (by positivity)
            _ = 2000 * S * Real.log (n : ℝ) * Ψ ^ 2 := by ring
        have hsum_d : denom ≤ 82000 * S * Real.log (n : ℝ) * Ψ ^ 2 := by
          dsimp [denom]; linarith
        have h82 : 82000 * S * Real.log (n : ℝ) * Ψ ^ 2 ≤
            100000 * S * Real.log (n : ℝ) * Ψ ^ 2 := by
          have hpos : 0 ≤ S * Real.log (n : ℝ) * Ψ ^ 2 := by positivity
          nlinarith
        exact hsum_d.trans (h82.trans_eq (by dsimp [S]; ring))
      have hexp_le : -(t ^ 2 / denom) ≤ -(10 * Real.log (n : ℝ)) := by
        have ht2 : t ^ 2 = 143041600 * ((n : ℝ) * V_sq * (Real.log (n : ℝ)) ^ 2 * Ψ ^ 2) := by
          dsimp [t]
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hn_pos.le hV_pos.le)]
          ring
        have hfrac : 10 * Real.log (n : ℝ) ≤ t ^ 2 / denom := by
          rw [le_div_iff₀ hdenom_pos]
          calc 10 * Real.log (n : ℝ) * denom
              ≤ 10 * Real.log (n : ℝ) * (100000 * (n : ℝ) * V_sq * Real.log (n : ℝ) * Ψ ^ 2) :=
                mul_le_mul_of_nonneg_left hdenom_le (by positivity)
            _ = 1000000 * ((n : ℝ) * V_sq * (Real.log (n : ℝ)) ^ 2 * Ψ ^ 2) := by ring
            _ ≤ t ^ 2 := by
                rw [ht2]
                have hpos : 0 ≤ (n : ℝ) * V_sq * (Real.log (n : ℝ)) ^ 2 * Ψ ^ 2 := by positivity
                linarith
        linarith
      have hcompl_le : Pn.real {x : Fin n → X | termTwoB (H := H) P Q ρ τ R r x ≤ B}ᶜ ≤
          1 / (n : ℝ) ^ 10 :=
        (measureReal_mono hsub_event).trans (hbous.trans
          ((Real.exp_le_exp.mpr hexp_le).trans_eq (exp_neg_nat_mul_log hn 10)))
      have hprob := probReal_compl_eq_one_sub (μ := Pn) hE_meas
      linarith

/-- Combined truncation + concentration bound for `Term₂`:
for any $n \ge 1$, with $P^n$-probability at least $1 - 1 / n^{10}$, every
$h \in \mathcal{F}^*(r)$ satisfies
$|\|h\|_{L^2(Q)}^2 - \frac{1}{n} \sum_{i=1}^n \rho_\tau(x_i) h(x_i)^2| \le
25000 \sqrt{V^2 \log^3(n) / n} \Psi(r, \mu)$. -/
theorem termTwo_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {X : Type*} [MeasurableSpace X] [RKHS ℝ H X ℝ]
    {P Q : Measure X} [IsProbabilityMeasure P]
    {ρ : X → ℝ} {V_sq : ℝ} (hLR : IsMomentBoundedLR P Q ρ V_sq)
    {μ : ℕ → ℝ} {φ : ℕ → X → ℝ} (hM : MercerRKHS H Q μ φ) (hφ : IsEigenfunBounded φ)
    {R r : ℝ} (hr : 0 < r) (hR : 0 ≤ R) {n : ℕ} (hn : 1 ≤ n) :
    let τ := Real.sqrt ((n : ℝ) * V_sq)
    let C := 25000 * Real.sqrt (V_sq * (Real.log n) ^ 3 / n) * RKHS.kernelComplexity μ R r
    ∃ E₂ : Set (Fin n → X),
      MeasurableSet E₂ ∧
      1 - 1 / (n : ℝ) ^ 10 ≤ (Measure.pi fun _ : Fin n ↦ P).real E₂ ∧
      ∀ x ∈ E₂, ∀ h : localizedShiftedBall (H := H) Q R r,
        |l2ErrorSq Q h.1 0 -
          (n : ℝ)⁻¹ * ∑ i : Fin n, truncatedLR ρ τ (x i) * (h.1 (x i)) ^ 2| ≤ C := by
  set τ := Real.sqrt ((n : ℝ) * V_sq)
  set Ψ := RKHS.kernelComplexity μ R r
  set B := 12000 * Real.sqrt (V_sq * (Real.log n) ^ 2 / n) * Ψ
  set C := 25000 * Real.sqrt (V_sq * (Real.log n) ^ 3 / n) * Ψ
  set u := denseBallSeq hM hR r
  let E₂ : Set (Fin n → X) := {x : Fin n → X | ∀ h : localizedShiftedBall (H := H) Q R r,
    |l2ErrorSq Q h.1 0 - (n : ℝ)⁻¹ * ∑ i : Fin n, truncatedLR ρ τ (x i) * (h.1 (x i)) ^ 2| ≤ C}
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hτ_nn : 0 ≤ τ := Real.sqrt_nonneg _
  have hE₂_eq : E₂ = {x : Fin n → X | ⨆ k : ℕ,
      |l2ErrorSq Q (u k).1 0 -
        (n : ℝ)⁻¹ * ∑ i : Fin n, truncatedLR ρ τ (x i) * ((u k).1 (x i)) ^ 2| ≤ C} := by
    ext x
    have hcont0 : Continuous (fun f : H ↦ l2ErrorSq Q f 0) := by
      have hfun : (fun f : H ↦ l2ErrorSq Q f 0) = fun f : H ↦ l2ErrorSq Q f (0 : H) := by
        ext f; simp [l2ErrorSq_def]
      rw [hfun]
      exact hM.continuous_l2ErrorSq_left 0
    have hF_cont : Continuous (fun f : H ↦
        |l2ErrorSq Q f 0 - (n : ℝ)⁻¹ * ∑ i : Fin n, truncatedLR ρ τ (x i) * (f (x i)) ^ 2|) :=
      Continuous.abs (hcont0.sub
        (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
          continuous_const.mul ((RKHS.continuous_eval_const (x i)).pow 2))))
    have hF_bdd : BddAbove (Set.range fun h : localizedShiftedBall (H := H) Q R r ↦
        |l2ErrorSq Q h.1 0 -
          (n : ℝ)⁻¹ * ∑ i : Fin n, truncatedLR ρ τ (x i) * (h.1 (x i)) ^ 2|) := by
      refine ⟨r ^ 2 + 10 * τ * Ψ, ?_⟩
      rintro _ ⟨h, rfl⟩
      have h1 : 0 ≤ l2ErrorSq Q h.1 0 := l2ErrorSq_nonneg Q _ 0
      have h2 : l2ErrorSq Q h.1 0 ≤ r ^ 2 := (mem_localizedShiftedBall_iff.mp h.2).1
      have h3 : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, truncatedLR ρ τ (x i) * (h.1 (x i)) ^ 2 :=
        mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun i _ ↦
          mul_nonneg (truncatedLR_nonneg (hLR.hasLR.nonneg_lr (x i)) hτ_nn) (sq_nonneg _))
      have h4 : (n : ℝ)⁻¹ * ∑ i : Fin n, truncatedLR ρ τ (x i) * (h.1 (x i)) ^ 2 ≤ 10 * τ * Ψ := by
        have hterm_le : ∀ i ∈ (Finset.univ : Finset (Fin n)),
            truncatedLR ρ τ (x i) * (h.1 (x i)) ^ 2 ≤ 10 * τ * Ψ := fun i _ ↦
          (mul_le_mul (truncatedLR_le_level ρ τ (x i))
            (sq_apply_le_ten_mul_kernelComplexity hM hφ hr hR h.2 (x i))
            (sq_nonneg _) hτ_nn).trans_eq (by ring)
        have hsum_le : ∑ i : Fin n, truncatedLR ρ τ (x i) * (h.1 (x i)) ^ 2 ≤
            (n : ℝ) * (10 * τ * Ψ) :=
          (Finset.sum_le_sum hterm_le).trans_eq (by simp)
        calc (n : ℝ)⁻¹ * ∑ i : Fin n, truncatedLR ρ τ (x i) * (h.1 (x i)) ^ 2
            ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (10 * τ * Ψ)) :=
              mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)
          _ = 10 * τ * Ψ := by field_simp [hn_pos.ne']
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hiSup_eq := iSup_eq_iSup_denseBallSeq hM hR r hF_cont hF_bdd
    change (∀ h, _) ↔ (⨆ k : ℕ, _) ≤ C
    constructor
    · intro hx; exact ciSup_le fun k ↦ hx (u k)
    · intro hsup h; exact (le_ciSup hF_bdd h).trans (hiSup_eq ▸ hsup)
  have hE₂_meas : MeasurableSet E₂ := by
    rw [hE₂_eq]
    have hm : Measurable (fun x : Fin n → X ↦ ⨆ k : ℕ,
        |l2ErrorSq Q (u k).1 0 -
          (n : ℝ)⁻¹ * ∑ i : Fin n, truncatedLR ρ τ (x i) * ((u k).1 (x i)) ^ 2|) :=
      Measurable.iSup fun k ↦ continuous_abs.measurable.comp
        (measurable_const.sub (measurable_const.mul
          (Finset.measurable_sum _ fun i _ ↦
            ((measurable_truncatedLR hLR.hasLR.measurable_lr τ).comp (measurable_pi_apply i)).mul
              (((hM.measurable_apply (u k).1).comp (measurable_pi_apply i)).pow_const 2))))
    exact hm measurableSet_Iic
  refine ⟨E₂, hE₂_meas, ?_, fun _ hx h ↦ hx h⟩
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · norm_num
  · obtain ⟨_, hE2b_prob⟩ := termTwoB_le hLR hM hφ hr hR hn
    have hV_pos : 0 < V_sq := lt_of_lt_of_le zero_lt_one hLR.one_le_moment
    have hΨ_nn : 0 ≤ Ψ := RKHS.kernelComplexity_nonneg hM.mercer_eigenvalues.nonneg R r
    have hlog_half : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := half_le_log_nat hn2
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hsub : {x : Fin n → X | termTwoB (H := H) P Q ρ τ R r x ≤ B} ⊆ E₂ := by
      intro x hx h
      have h2a := (termTwoA_le hLR hM hφ hr hR hn).1 h
      have h2b_bdd : BddAbove (Set.range fun h' : localizedShiftedBall (H := H) Q R r ↦
          |(∫ z, truncatedLR ρ τ z * (h'.1 z) ^ 2 ∂P) -
            (n : ℝ)⁻¹ * ∑ i : Fin n, truncatedLR ρ τ (x i) * (h'.1 (x i)) ^ 2|) := by
        refine ⟨10 * τ * Ψ, ?_⟩
        rintro _ ⟨h', rfl⟩
        have hpt : ∀ z, 0 ≤ truncatedLR ρ τ z * (h'.1 z) ^ 2 ∧
            truncatedLR ρ τ z * (h'.1 z) ^ 2 ≤ 10 * τ * Ψ := fun z ↦
          ⟨mul_nonneg (truncatedLR_nonneg (hLR.hasLR.nonneg_lr z) hτ_nn) (sq_nonneg _),
            (mul_le_mul (truncatedLR_le_level ρ τ z)
              (sq_apply_le_ten_mul_kernelComplexity hM hφ hr hR h'.2 z)
              (sq_nonneg _) hτ_nn).trans_eq (by ring)⟩
        have h1 : 0 ≤ ∫ z, truncatedLR ρ τ z * (h'.1 z) ^ 2 ∂P :=
          integral_nonneg fun z ↦ (hpt z).1
        have h2 : ∫ z, truncatedLR ρ τ z * (h'.1 z) ^ 2 ∂P ≤ 10 * τ * Ψ :=
          (integral_mono (integrable_truncatedLR_mul_sq hM hφ hLR.hasLR.measurable_lr
            hLR.hasLR.nonneg_lr hτ_nn h'.1) (integrable_const _) fun z ↦ (hpt z).2).trans_eq
            (by simp)
        have h3 : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, truncatedLR ρ τ (x i) * (h'.1 (x i)) ^ 2 :=
          mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun i _ ↦ (hpt (x i)).1)
        have h4 : (n : ℝ)⁻¹ * ∑ i : Fin n, truncatedLR ρ τ (x i) * (h'.1 (x i)) ^ 2 ≤
            10 * τ * Ψ := by
          have hsum_le : ∑ i : Fin n, truncatedLR ρ τ (x i) * (h'.1 (x i)) ^ 2 ≤
              (n : ℝ) * (10 * τ * Ψ) :=
            (Finset.sum_le_sum fun i _ ↦ (hpt (x i)).2).trans_eq (by simp)
          calc (n : ℝ)⁻¹ * ∑ i : Fin n, truncatedLR ρ τ (x i) * (h'.1 (x i)) ^ 2
              ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (10 * τ * Ψ)) :=
                mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)
            _ = 10 * τ * Ψ := by field_simp [hn_pos.ne']
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have h2b : |(∫ z, truncatedLR ρ τ z * (h.1 z) ^ 2 ∂P) -
            (n : ℝ)⁻¹ * ∑ i : Fin n, truncatedLR ρ τ (x i) * (h.1 (x i)) ^ 2| ≤ B :=
        (le_ciSup h2b_bdd h).trans (by rw [← termTwoB_def]; exact hx)
      have htri : |l2ErrorSq Q h.1 0 -
            (n : ℝ)⁻¹ * ∑ i : Fin n, truncatedLR ρ τ (x i) * (h.1 (x i)) ^ 2| ≤
          20 * Real.sqrt (V_sq / n) * Ψ + B := by
        have := abs_add_le
          (l2ErrorSq Q h.1 0 - ∫ z, truncatedLR ρ τ z * (h.1 z) ^ 2 ∂P)
          ((∫ z, truncatedLR ρ τ z * (h.1 z) ^ 2 ∂P) -
            (n : ℝ)⁻¹ * ∑ i : Fin n, truncatedLR ρ τ (x i) * (h.1 (x i)) ^ 2)
        have heq : (l2ErrorSq Q h.1 0 - ∫ z, truncatedLR ρ τ z * (h.1 z) ^ 2 ∂P) +
            ((∫ z, truncatedLR ρ τ z * (h.1 z) ^ 2 ∂P) -
              (n : ℝ)⁻¹ * ∑ i : Fin n, truncatedLR ρ τ (x i) * (h.1 (x i)) ^ 2) =
            l2ErrorSq Q h.1 0 -
              (n : ℝ)⁻¹ * ∑ i : Fin n, truncatedLR ρ τ (x i) * (h.1 (x i)) ^ 2 := by ring
        rw [heq] at this
        linarith
      have hcmp1 : Real.sqrt (V_sq / n) ≤ 4 * Real.sqrt (V_sq * (Real.log n) ^ 3 / n) := by
        have hr1 : V_sq / n ≤ 16 * (V_sq * (Real.log n) ^ 3 / n) := by
          have hpow : (1 / 8 : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := by
            have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / 2) hlog_half 3
            linarith
          have hnn : 0 ≤ V_sq / n := by positivity
          calc V_sq / n = (V_sq / n) * (16 * (1 / 16)) := by ring
            _ ≤ (V_sq / n) * (16 * (Real.log (n : ℝ)) ^ 3) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) hnn
            _ = 16 * (V_sq * (Real.log n) ^ 3 / n) := by ring
        calc Real.sqrt (V_sq / n)
            ≤ Real.sqrt (16 * (V_sq * (Real.log n) ^ 3 / n)) := Real.sqrt_le_sqrt hr1
          _ = 4 * Real.sqrt (V_sq * (Real.log n) ^ 3 / n) := by
              rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_mul (by norm_num),
                Real.sqrt_sq (by norm_num)]
      have hcmp2 : Real.sqrt (V_sq * (Real.log n) ^ 2 / n) ≤
          2 * Real.sqrt (V_sq * (Real.log n) ^ 3 / n) := by
        have hr2 : V_sq * (Real.log n) ^ 2 / n ≤ 4 * (V_sq * (Real.log n) ^ 3 / n) := by
          have hnn : 0 ≤ V_sq * (Real.log n) ^ 2 / n := by positivity
          calc V_sq * (Real.log n) ^ 2 / n
              = (V_sq * (Real.log n) ^ 2 / n) * 1 := by ring
            _ ≤ (V_sq * (Real.log n) ^ 2 / n) * (4 * Real.log (n : ℝ)) :=
                mul_le_mul_of_nonneg_left (by linarith) hnn
            _ = 4 * (V_sq * (Real.log n) ^ 3 / n) := by ring
        calc Real.sqrt (V_sq * (Real.log n) ^ 2 / n)
            ≤ Real.sqrt (4 * (V_sq * (Real.log n) ^ 3 / n)) := Real.sqrt_le_sqrt hr2
          _ = 2 * Real.sqrt (V_sq * (Real.log n) ^ 3 / n) := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by norm_num),
                Real.sqrt_sq (by norm_num)]
      have hle_C : 20 * Real.sqrt (V_sq / n) * Ψ + B ≤ C := by
        have h1 : 20 * Real.sqrt (V_sq / n) * Ψ ≤
            80 * Real.sqrt (V_sq * (Real.log n) ^ 3 / n) * Ψ :=
          mul_le_mul_of_nonneg_right (by linarith) hΨ_nn
        have h2 : B ≤ 24000 * Real.sqrt (V_sq * (Real.log n) ^ 3 / n) * Ψ := by
          dsimp [B]
          exact mul_le_mul_of_nonneg_right (by linarith) hΨ_nn
        have hsqrt_nn : 0 ≤ Real.sqrt (V_sq * (Real.log n) ^ 3 / n) * Ψ := by positivity
        dsimp [C]
        linarith
      exact htri.trans hle_C
    exact hE2b_prob.trans (measureReal_mono hsub)

end

end Papers.arxiv_2205_02986
