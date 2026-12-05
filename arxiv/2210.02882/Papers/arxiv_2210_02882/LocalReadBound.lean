module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saad Mohamad, Hamad Alamri, Abdelhamid
   Bouchachia, "Scaling up Stochastic Gradient Descent for Non-convex Optimisation",
   arXiv:2210.02882 (v1), https://arxiv.org/abs/2210.02882. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2210_02882.SyntheticProcess
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation

/-!
# Filtration Adaptedness, Conditional Expectations, and Local Read Bounds

Deterministic local synthetic sequence bounds, filtration adaptedness and uniform boundedness of
global DPSGD sequences, conditional expectation and martingale-difference variance bounds under
Assumptions 2–6, and the repaired local shared-memory read bound (Lemma 1) of Mohamad, Alamri,
and Bouchachia (`arXiv:2210.02882v1`, Section 6), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2210_02882.norm_localWriteSeq_sub_le`,
  `Papers.arxiv_2210_02882.norm_localReadSeq_sub_le`,
  `Papers.arxiv_2210_02882.norm_localReadSeq_succ_sub_sq_le`
- `Papers.arxiv_2210_02882.measurable_dpsgdMasterSeq`,
  `Papers.arxiv_2210_02882.measurable_dpsgdWorkerRead`,
  `Papers.arxiv_2210_02882.measurable_maskedStochGrad_step`,
  `Papers.arxiv_2210_02882.exists_norm_dpsgdMasterSeq_le`,
  `Papers.arxiv_2210_02882.exists_norm_dpsgdWorkerRead_le`
- `Papers.arxiv_2210_02882.condExp_fin_indep_uniform`,
  `Papers.arxiv_2210_02882.condExp_meanGradNormSq_step`,
  `Papers.arxiv_2210_02882.condExp_masked_stochastic_grad_step`,
  `Papers.arxiv_2210_02882.condExp_martingale_diff_eq_zero`,
  `Papers.arxiv_2210_02882.integral_martingale_diff_norm_sq_le`,
  `Papers.arxiv_2210_02882.integral_martingale_diff_norm_sq_le_var_add`
- `Papers.arxiv_2210_02882.condExp_meanGradNormSq_le`,
  `Papers.arxiv_2210_02882.integral_meanGradNormSq_le`,
  `Papers.arxiv_2210_02882.integral_meanGradNormSq_le_pow_mul`,
  `Papers.arxiv_2210_02882.integral_norm_stochGrad_sq_le_pow_mul_sq`

## Source correspondence & errata

- `DPSGD_main.tex`, Section 6, line 607, Lemma 1 Eqs. `\label{proof_55}`–`\label{proof_6}`
  (lines 609–618), and Eqs. `\label{proof_2}`–`\label{proof_6}` (lines 629–658).
- Errata (`README.md#formalization-notes`): Eq. `\label{proof_55}` requires non-strict $\le$
  (equality at stationary
  points), and Eq. `\label{proof_6}` requires $\mu > 1$, $\eta \ge 0$, positive denominator
  $1 - \eta - \frac{9\eta(D+1)L^2(\mu^{D+1}-1)}{\mu-1} > 0$, and componentwise $L$-smoothness.
-/

public section

namespace Papers.arxiv_2210_02882

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped RealInnerProductSpace

section DeterministicLocalBounds

variable {d n : ℕ}

private lemma norm_toEuclideanLin_sub_le_of_isBinaryDiag {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsBinaryDiag A) (hB : IsBinaryDiag B) (x : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.toEuclideanLin A x - Matrix.toEuclideanLin B x‖ ≤ ‖x‖ := by
  rcases isBinaryDiag_iff.mp hA with ⟨hAd, hAb⟩; rcases isBinaryDiag_iff.mp hB with ⟨hBd, hBb⟩
  refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg x)).2
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]; refine Finset.sum_le_sum fun k _ ↦ ?_
  have hsub : (Matrix.toEuclideanLin A x - Matrix.toEuclideanLin B x).ofLp k =
      (A k k - B k k) * x.ofLp k := by
    change (Matrix.toEuclideanLin A x).ofLp k - (Matrix.toEuclideanLin B x).ofLp k = _
    rw [toEuclideanLin_apply_of_isDiag hAd, toEuclideanLin_apply_of_isDiag hBd, sub_mul]
  rw [hsub, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
  have hd : (A k k - B k k) ^ 2 ≤ 1 := by
    rcases hAb k with h | h <;> rcases hBb k with h' | h' <;> simp [h, h']
  nlinarith [sq_nonneg (x.ofLp k)]

private lemma localReadSeq_zero_lr (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) {a : ℕ → ℕ}
    (P : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ) (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin n) (u₀ : EuclideanSpace ℝ (Fin d)) {b : ℕ} (hab : a b ≤ b) :
    localReadSeq fComp 0 a P S idx u₀ b = u₀ := by
  rw [localReadSeq_eq fComp 0 P S idx u₀ hab, localWriteSeq_eq_sub_sum]; simp

/-- Deterministic drift bound $\|u_b - u_0\| \le |\eta|\, b\, V$ for local synthetic writes. -/
theorem norm_localWriteSeq_sub_le (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (a : ℕ → ℕ) (P : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ) (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin n) (u₀ : EuclideanSpace ℝ (Fin d)) {b : ℕ} {V : ℝ}
    (hS : ∀ j < b, IsBinaryDiag (S j))
    (hgrad : ∀ j < b, ‖gradient (fComp (idx j)) (localReadSeq fComp η a P S idx u₀ j)‖ ≤ V) :
    ‖localWriteSeq fComp η a P S idx u₀ b - u₀‖ ≤ |η| * (b : ℝ) * V := by
  rw [localWriteSeq_eq_sub_sum, sub_sub_cancel_left, norm_neg]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ |η| * V) fun j hj ↦ ?_).trans_eq
    (by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc, mul_left_comm]))
  have hjb := Finset.mem_range.mp hj; rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (((hS j hjb).norm_toEuclideanLin_le _).trans (hgrad j hjb)) (abs_nonneg η)

/-- Deterministic drift bound $\|\hat u_b - u_0\| \le |\eta|\, b\, V$ for local synthetic reads. -/
theorem norm_localReadSeq_sub_le (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    {a : ℕ → ℕ} (P : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ) (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin n) (u₀ : EuclideanSpace ℝ (Fin d)) {b : ℕ} {V : ℝ}
    (hab : a b ≤ b) (hS : ∀ j < b, IsBinaryDiag (S j)) (hP : ∀ r, IsBinaryDiag (P b r))
    (hgrad : ∀ j < b, ‖gradient (fComp (idx j)) (localReadSeq fComp η a P S idx u₀ j)‖ ≤ V) :
    ‖localReadSeq fComp η a P S idx u₀ b - u₀‖ ≤ |η| * (b : ℝ) * V := by
  rw [localReadSeq_eq fComp η P S idx u₀ hab, sub_right_comm]
  have hw := norm_localWriteSeq_sub_le fComp η a P S idx u₀
    (fun j hj ↦ hS j (lt_of_lt_of_le hj hab)) (fun j hj ↦ hgrad j (lt_of_lt_of_le hj hab))
  have hr : ‖η • ∑ j ∈ Finset.Ico (a b) b, Matrix.toEuclideanLin (P b (j - a b))
        (gradient (fComp (idx j)) (localReadSeq fComp η a P S idx u₀ j))‖ ≤
      |η| * ((b - a b : ℕ) : ℝ) * V := by
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ V) fun j hj ↦
        ((hP (j - a b)).norm_toEuclideanLin_le _).trans
          (hgrad j (Finset.mem_Ico.mp hj).2)).trans_eq
            (by simp [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]))) (abs_nonneg η)
  exact (norm_sub_le _ _).trans ((add_le_add hw hr).trans_eq (by rw [Nat.cast_sub hab]; ring))

private noncomputable def effectiveMask (a : ℕ → ℕ) (P : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ) (b r : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  if r < a b then S r else if r < b then P b (r - a b) else 0

private lemma localReadSeq_eq_u0_sub_range (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ) {a : ℕ → ℕ} (P : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ) (idx : ℕ → Fin n)
    (u₀ : EuclideanSpace ℝ (Fin d)) {b m : ℕ} (hab : a b ≤ b) (hbm : b ≤ m) :
    localReadSeq fComp η a P S idx u₀ b =
      u₀ - η • ∑ r ∈ Finset.range m, Matrix.toEuclideanLin (effectiveMask a P S b r)
        (gradient (fComp (idx r)) (localReadSeq fComp η a P S idx u₀ r)) := by
  rw [localReadSeq_eq fComp η P S idx u₀ hab, localWriteSeq_eq_sub_sum, ← Finset.smul_sum,
    sub_sub, ← smul_add]; congr 2
  rw [← Finset.sum_range_add_sum_Ico _ hbm, ← Finset.sum_range_add_sum_Ico _ hab,
    Finset.sum_eq_zero (s := Finset.Ico b m) fun r hr ↦ by
      have hge := (Finset.mem_Ico.mp hr).1
      simp [effectiveMask, not_lt.mpr (hab.trans hge), not_lt.mpr hge], add_zero]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun r hr ↦ by simp [effectiveMask, Finset.mem_range.mp hr])
    (Finset.sum_congr rfl fun r hr ↦ by
      rcases Finset.mem_Ico.mp hr with ⟨hge, hlt⟩; simp [effectiveMask, not_lt.mpr hge, hlt])

/-- Sharp step-difference bound for consecutive local reads via common-prefix cancellation. -/
theorem norm_localReadSeq_succ_sub_sq_le (fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ) {a : ℕ → ℕ} {D : ℕ} (P : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ) (idx : ℕ → Fin n) (u₀ : EuclideanSpace ℝ (Fin d))
    {j : ℕ} (ha : ∀ b, a b ≤ b ∧ b - a b ≤ D) (hS : ∀ r ≤ j, IsBinaryDiag (S r))
    (hPj : ∀ r, IsBinaryDiag (P j r)) (hPsucc : ∀ r, IsBinaryDiag (P (j + 1) r)) :
    ‖localReadSeq fComp η a P S idx u₀ (j + 1) - localReadSeq fComp η a P S idx u₀ j‖ ^ 2 ≤
      η ^ 2 * ((D + 1 : ℕ) : ℝ) * ∑ r ∈ Finset.Icc (j - D) j,
        ‖gradient (fComp (idx r)) (localReadSeq fComp η a P S idx u₀ r)‖ ^ 2 := by
  let g := fun r ↦ gradient (fComp (idx r)) (localReadSeq fComp η a P S idx u₀ r)
  let diffTerm := fun r ↦ Matrix.toEuclideanLin (effectiveMask a P S (j + 1) r) (g r) -
    Matrix.toEuclideanLin (effectiveMask a P S j r) (g r)
  have hsub : localReadSeq fComp η a P S idx u₀ (j + 1) - localReadSeq fComp η a P S idx u₀ j =
      -(η • ∑ r ∈ Finset.Icc (j - D) j, diffTerm r) := by
    rw [localReadSeq_eq_u0_sub_range fComp η P S idx u₀ (ha (j + 1)).1 le_rfl,
      localReadSeq_eq_u0_sub_range fComp η P S idx u₀ (ha j).1 (Nat.le_succ j),
      sub_sub_sub_cancel_left, ← neg_sub (η • _), ← smul_sub, ← Finset.sum_sub_distrib]
    apply congrArg (fun v ↦ -(η • v)); symm
    refine Finset.sum_subset (fun r hr ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hr).2)) fun r hr hnot ↦ ?_
    have hrle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hrlt : r < j - D := not_le.mp fun hge ↦ hnot (Finset.mem_Icc.mpr ⟨hge, hrle⟩)
    simp only [diffTerm, effectiveMask, show r < a j by have := (ha j).2; omega,
      show r < a (j + 1) by have := (ha (j + 1)).2; omega, ↓reduceIte, sub_self]
  have hbin : ∀ k ≤ j + 1, (∀ r, IsBinaryDiag (P k r)) →
      ∀ r ≤ j, IsBinaryDiag (effectiveMask a P S k r) := fun k _ hPk r hr ↦ by
    dsimp only [effectiveMask]; split_ifs <;> [exact hS r hr; exact hPk _; exact isBinaryDiag_zero]
  have hnorm_sum : ‖∑ r ∈ Finset.Icc (j - D) j, diffTerm r‖ ≤ ∑ r ∈ Finset.Icc (j - D) j, ‖g r‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr ↦ norm_toEuclideanLin_sub_le_of_isBinaryDiag
      (hbin (j + 1) le_rfl hPsucc r (Finset.mem_Icc.mp hr).2)
      (hbin j (Nat.le_succ j) hPj r (Finset.mem_Icc.mp hr).2) (g r))
  have hcard : ((Finset.Icc (j - D) j).card : ℝ) ≤ ((D + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc (j - D) j).card ≤ D + 1)
  have hsq : ‖∑ r ∈ Finset.Icc (j - D) j, diffTerm r‖ ^ 2 ≤
      ((D + 1 : ℕ) : ℝ) * ∑ r ∈ Finset.Icc (j - D) j, ‖g r‖ ^ 2 :=
    (sq_le_sq' (by linarith [norm_nonneg (∑ r ∈ Finset.Icc (j - D) j, diffTerm r)])
      hnorm_sum).trans (_root_.sq_sum_le_card_mul_sum_sq.trans
        (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
  rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left hsq (sq_nonneg η)

end DeterministicLocalBounds

section GenericCondExp

variable {d n : ℕ} {Ω : Type*} {m₀ mΩ : MeasurableSpace Ω} {μ : Measure Ω}

private lemma measurable_indexed_fin {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {I : Ω → Fin n} {Φ : Fin n → Ω → E}
    (hI : Measurable[m₀] I) (hΦ : ∀ i₀ : Fin n, Measurable[m₀] (Φ i₀)) :
    Measurable[m₀] (fun ω ↦ Φ (I ω) ω) := by
  rw [show (fun ω ↦ Φ (I ω) ω) =
      fun ω ↦ ∑ i₀ : Fin n, Set.indicator {ω' | I ω' = i₀} (Φ i₀) ω from funext fun ω ↦ by
    symm; refine (Finset.sum_eq_single (I ω) (fun i₀ _ hne ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans
      (Set.indicator_of_mem (show ω ∈ {ω' | I ω' = I ω} from rfl) _)
    exact Set.indicator_of_notMem (show ω ∉ {ω' | I ω' = i₀} from fun h ↦ hne h.symm) _]
  exact Finset.measurable_sum Finset.univ fun i₀ _ ↦
    (hΦ i₀).indicator (hI (DiscreteMeasurableSpace.forall_measurableSet ({i₀} : Set (Fin n))))

private lemma measurable_toEuclideanLin_apply {A : Ω → Matrix (Fin d) (Fin d) ℝ}
    {v : Ω → EuclideanSpace ℝ (Fin d)} (hA : Measurable[m₀] A) (hv : Measurable[m₀] v) :
    Measurable[m₀] (fun ω ↦ Matrix.toEuclideanLin (A ω) (v ω)) :=
  (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp <|
    measurable_pi_iff.mpr fun k ↦ Finset.measurable_sum Finset.univ fun l _ ↦
      ((measurable_pi_apply l).comp ((measurable_pi_apply k).comp hA)).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) l).measurable.comp hv)

private lemma integrable_of_bdd {E : Type*} (μ : Measure Ω) [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {g : Ω → E} (hg : Measurable[mΩ] g) {C : ℝ} (hb : ∀ ω : Ω, ‖g ω‖ ≤ C) : Integrable g μ :=
  ⟨hg.aestronglyMeasurable, HasFiniteIntegral.of_bounded (Eventually.of_forall hb)⟩

private lemma integrable_sq_of_bdd {E : Type*} (μ : Measure Ω) [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {g : Ω → E} (hg : Measurable[mΩ] g) {C : ℝ} (hb : ∀ ω : Ω, ‖g ω‖ ≤ C) :
    Integrable (fun ω ↦ ‖g ω‖ ^ 2) μ :=
  integrable_of_bdd μ ((continuous_norm.pow 2).measurable.comp hg) (C := C ^ 2) fun ω ↦
    (Real.norm_of_nonneg (sq_nonneg _)).trans_le
      (sq_le_sq' (by linarith [norm_nonneg (g ω), hb ω]) (hb ω))

private lemma integral_sq_le_of_bdd {E : Type*} (μ : Measure Ω) [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {g : Ω → E} (hg : Measurable[mΩ] g) {C : ℝ} (hb : ∀ ω : Ω, ‖g ω‖ ≤ C) :
    ∫ ω, ‖g ω‖ ^ 2 ∂μ ≤ C ^ 2 :=
  (integral_mono (integrable_sq_of_bdd μ hg hb) (integrable_const _) fun ω ↦
    sq_le_sq' (by linarith [norm_nonneg (g ω), hb ω]) (hb ω)).trans_eq (by simp)

/-- Finite-indicator independence averaging lemma for uniform random indices on
$\mathrm{Fin}\,n$. -/
theorem condExp_fin_indep_uniform {E : Type*} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (hm₀ : m₀ ≤ mΩ) {I : Ω → Fin n} {Φ : Fin n → Ω → E}
    (hIm : Measurable[mΩ] I) (hunif : ∀ i₀ : Fin n, μ.real {ω | I ω = i₀} = (n : ℝ)⁻¹)
    (hindep : ProbabilityTheory.Indep (MeasurableSpace.comap I ⊤) m₀ μ)
    (hΦm : ∀ i₀ : Fin n, Measurable[m₀] (Φ i₀))
    (hΦbdd : ∀ i₀ : Fin n, ∃ C : ℝ, ∀ ω : Ω, ‖Φ i₀ ω‖ ≤ C) :
    μ[(fun ω ↦ Φ (I ω) ω) | m₀] =ᵐ[μ] fun ω ↦ (n : ℝ)⁻¹ • ∑ i₀ : Fin n, Φ i₀ ω := by
  let ind : Fin n → Ω → ℝ := fun i₀ ↦ Set.indicator {ω | I ω = i₀} (fun _ ↦ (1 : ℝ))
  have hm₁ : MeasurableSpace.comap I ⊤ ≤ mΩ := fun _ ⟨s, _, hs⟩ ↦
    hs ▸ hIm (DiscreteMeasurableSpace.forall_measurableSet s)
  have hsm1 : ∀ i₀, StronglyMeasurable[MeasurableSpace.comap I ⊤] (ind i₀) := fun i₀ ↦
    stronglyMeasurable_const.indicator ⟨{i₀}, trivial, rfl⟩
  have hind_b : ∀ i₀ ω, ‖ind i₀ ω‖ ≤ 1 := fun i₀ ω ↦ by by_cases h : I ω = i₀ <;> simp [ind, h]
  have hprod_int : ∀ i₀ : Fin n, Integrable (ind i₀ • Φ i₀) μ := fun i₀ ↦ by
    rcases hΦbdd i₀ with ⟨C, hC⟩
    exact integrable_of_bdd μ
      (((hsm1 i₀).measurable.mono hm₁ le_rfl).smul ((hΦm i₀).mono hm₀ le_rfl)) (C := C) fun ω ↦ by
        change ‖ind i₀ ω • Φ i₀ ω‖ ≤ C; rw [norm_smul]
        exact (mul_le_mul_of_nonneg_right (hind_b i₀ ω) (norm_nonneg _)).trans
          ((one_mul _).trans_le (hC ω))
  have hterm : ∀ i₀, μ[ind i₀ • Φ i₀ | m₀] =ᵐ[μ] fun ω ↦ (n : ℝ)⁻¹ • Φ i₀ ω := fun i₀ ↦ by
    have hint : ∫ ω, ind i₀ ω ∂μ = (n : ℝ)⁻¹ :=
      (integral_indicator_one (hm₁ _ ⟨{i₀}, trivial, rfl⟩)).trans (hunif i₀)
    filter_upwards [condExp_smul_of_aestronglyMeasurable_right
      (integrable_of_bdd μ ((hsm1 i₀).measurable.mono hm₁ le_rfl) (hind_b i₀))
      (hprod_int i₀) (hΦm i₀).stronglyMeasurable.aestronglyMeasurable,
      condExp_indep_eq hm₁ hm₀ (hsm1 i₀) hindep] with ω hp hc
    exact hp.trans (by simp [hc, hint])
  rw [show (fun ω ↦ Φ (I ω) ω) = ∑ i₀ : Fin n, ind i₀ • Φ i₀ from funext fun ω ↦ by
    rw [Finset.sum_apply]; symm
    refine (Finset.sum_eq_single (f := fun i₀ ↦ (ind i₀ • Φ i₀) ω) (I ω) (fun i₀ _ hne ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp [ind])
    simp [ind, Set.indicator_of_notMem (show ω ∉ {ω' | I ω' = i₀} from fun h ↦ hne h.symm)]]
  filter_upwards [condExp_finsetSum (fun i₀ _ ↦ hprod_int i₀) m₀,
    eventually_all.mpr hterm] with ω hsum hall
  rw [hsum, Finset.sum_apply, Finset.smul_sum]; exact Finset.sum_congr rfl fun i₀ _ ↦ hall i₀

private lemma integrable_and_condExp_smul_of_bdd {E : Type*} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] (hm₀ : m₀ ≤ mΩ)
    {w : Ω → ℝ} {c C : ℝ} {φ : Ω → E} (hw_m : Measurable[mΩ] w) (hw_b : ∀ ω, ‖w ω‖ ≤ 1)
    (hw_ce : μ[w | m₀] =ᵐ[μ] fun _ ↦ c) (hφ_m : Measurable[m₀] φ) (hφ_b : ∀ ω, ‖φ ω‖ ≤ C) :
    Integrable (w • φ) μ ∧ μ[w • φ | m₀] =ᵐ[μ] fun ω ↦ c • φ ω := by
  have hw_i := integrable_of_bdd μ hw_m hw_b
  have hprod_i : Integrable (w • φ) μ :=
    integrable_of_bdd μ (hw_m.smul (hφ_m.mono hm₀ le_rfl)) fun ω ↦ by
      change ‖w ω • φ ω‖ ≤ C; rw [norm_smul]
      exact (mul_le_mul_of_nonneg_right (hw_b ω) (norm_nonneg _)).trans
        ((one_mul _).trans_le (hφ_b ω))
  refine ⟨hprod_i, ?_⟩
  filter_upwards [condExp_smul_of_aestronglyMeasurable_right hw_i hprod_i
    hφ_m.stronglyMeasurable.aestronglyMeasurable, hw_ce] with ω hp hc
  have hp' : μ[w • φ | m₀] ω = μ[w | m₀] ω • φ ω := hp
  have hc' : μ[w | m₀] ω = c := hc
  rw [hp', hc']

private lemma condExp_sub_eq_zero [IsProbabilityMeasure μ] (hm₀ : m₀ ≤ mΩ)
    {X Y : Ω → EuclideanSpace ℝ (Fin d)} (hXm : Measurable[mΩ] X) (hYm : Measurable[m₀] Y)
    {CX CY : ℝ} (hXb : ∀ ω, ‖X ω‖ ≤ CX) (hYb : ∀ ω, ‖Y ω‖ ≤ CY) (hce : μ[X | m₀] =ᵐ[μ] Y) :
    μ[X - Y | m₀] =ᵐ[μ] 0 := by
  have hXi := integrable_of_bdd μ hXm hXb
  have hYi := integrable_of_bdd μ (hYm.mono hm₀ le_rfl) hYb
  have hY_ce := condExp_of_stronglyMeasurable hm₀ hYm.stronglyMeasurable hYi
  filter_upwards [condExp_sub hXi hYi m₀, hce] with ω hs hc
  have hs' : μ[X - Y | m₀] ω = μ[X | m₀] ω - μ[Y | m₀] ω := hs
  have hc' : μ[X | m₀] ω = Y ω := hc
  rw [hs', hc', congrFun hY_ce ω, sub_self]; rfl

private lemma integral_norm_add_sq_of_condExp_zero [IsProbabilityMeasure μ] (hm₀ : m₀ ≤ mΩ)
    {U W : Ω → EuclideanSpace ℝ (Fin d)} (hU_m : Measurable[mΩ] U) (hW_m : Measurable[m₀] W)
    {CU CW : ℝ} (hCU : 0 ≤ CU) (hU_b : ∀ ω, ‖U ω‖ ≤ CU) (hW_b : ∀ ω, ‖W ω‖ ≤ CW)
    (hU_ce : μ[U | m₀] =ᵐ[μ] 0) :
    ∫ ω, ‖U ω + W ω‖ ^ 2 ∂μ = ∫ ω, ‖U ω‖ ^ 2 ∂μ + ∫ ω, ‖W ω‖ ^ 2 ∂μ := by
  have hW_mΩ := hW_m.mono hm₀ le_rfl
  have hU2_int := integrable_sq_of_bdd μ hU_m hU_b
  have hW2_int := integrable_sq_of_bdd μ hW_mΩ hW_b
  have hUW_int : Integrable (fun ω ↦ innerSL ℝ (U ω) (W ω)) μ :=
    integrable_of_bdd μ (continuous_inner.measurable.comp (hU_m.prodMk hW_mΩ)) fun ω ↦ by
      simp only [innerSL_apply_apply, Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hU_b ω) (hW_b ω) (norm_nonneg _) hCU)
  have hcross : ∫ ω, ⟪U ω, W ω⟫ ∂μ = 0 := by
    have hce : μ[(fun ω ↦ innerSL ℝ (U ω) (W ω)) | m₀] =ᵐ[μ] 0 := by
      filter_upwards [condExp_bilin_of_stronglyMeasurable_right (innerSL ℝ) hW_m.stronglyMeasurable
        hUW_int (integrable_of_bdd μ hU_m hU_b), hU_ce] with ω hb1 hb2
      rw [hb1, hb2]; simp
    rw [show (fun ω ↦ ⟪U ω, W ω⟫) = fun ω ↦ innerSL ℝ (U ω) (W ω) from rfl,
      ← integral_condExp hm₀, integral_congr_ae hce, Pi.zero_def, integral_zero]
  have h2UW : Integrable (fun ω ↦ 2 * ⟪U ω, W ω⟫) μ := hUW_int.const_mul 2
  have hU2_add : Integrable (fun ω ↦ ‖U ω‖ ^ 2 + 2 * ⟪U ω, W ω⟫) μ := hU2_int.add h2UW
  calc
    ∫ ω, ‖U ω + W ω‖ ^ 2 ∂μ =
        ∫ ω, (‖U ω‖ ^ 2 + 2 * ⟪U ω, W ω⟫) + ‖W ω‖ ^ 2 ∂μ :=
      integral_congr_ae (.of_forall fun ω ↦ norm_add_sq_real (U ω) (W ω))
    _ = (∫ ω, ‖U ω‖ ^ 2 ∂μ + ∫ ω, 2 * ⟪U ω, W ω⟫ ∂μ) + ∫ ω, ‖W ω‖ ^ 2 ∂μ := by
      rw [integral_add hU2_add hW2_int, integral_add hU2_int h2UW]
    _ = ∫ ω, ‖U ω‖ ^ 2 ∂μ + ∫ ω, ‖W ω‖ ^ 2 ∂μ := by
      rw [integral_const_mul, hcross, mul_zero, add_zero]

end GenericCondExp

section GlobalDPSGDBounds

variable {d n M tildeB D D' : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {ℱ : Filtration ℕ mΩ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {fComp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {a : ℕ → ℕ} {τ : ℕ → Fin M → ℕ}
  {readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
  {writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
  {idx : ℕ → Fin M → ℕ → Ω → Fin n} {S : Matrix (Fin d) (Fin d) ℝ} {α V σ L μRate : ℝ}

private lemma dpsgdStepIdx_mono_right (t : ℕ) (m : Fin M) {j b : ℕ} (hjb : j ≤ b) :
    dpsgdStepIdx M tildeB t m j ≤ dpsgdStepIdx M tildeB t m b := by
  rw [dpsgdStepIdx_apply, dpsgdStepIdx_apply]; omega

private lemma dpsgdStepIdx_succ_le_of_lt (t : ℕ) (m : Fin M) {j b : ℕ} (hjb : j < b) :
    dpsgdStepIdx M tildeB t m j + 1 ≤ dpsgdStepIdx M tildeB t m b := by
  rw [dpsgdStepIdx_apply, dpsgdStepIdx_apply]; omega

private lemma toEuclideanLin_eq_sum_basis {A : Matrix (Fin d) (Fin d) ℝ}
    (hAd : A.IsDiag) (g : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin A g =
      ∑ k : Fin d, A k k • (g.ofLp k • EuclideanSpace.basisFun (Fin d) ℝ k) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr' (Matrix.toEuclideanLin A g)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [EuclideanSpace.basisFun_inner]
  change ((Matrix.toEuclideanLin A g).ofLp k) • EuclideanSpace.basisFun (Fin d) ℝ k = _
  rw [toEuclideanLin_apply_of_isDiag hAd, mul_smul]

private lemma continuous_gradient_of_assumption4
    (h4 : Assumption4UnbiasedBoundedGrad f fComp V σ) : Continuous (gradient f) := by
  rcases assumption4UnbiasedBoundedGrad_iff.mp h4 with ⟨_, _, _, h4c, hunb, _⟩
  have hc : ∀ i : Fin n, Continuous (gradient (fComp i)) := fun i ↦ (h4c i).2
  rw [funext hunb]; fun_prop

private lemma norm_toEuclideanLin_S_grad_le
    (h3 : Assumption3MaskCondPosDef μ ℱ M tildeB writeMask S α)
    (h4 : Assumption4UnbiasedBoundedGrad f fComp V σ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.toEuclideanLin S (gradient f x)‖ ≤ V := by
  rcases assumption3MaskCondPosDef_iff.mp h3 with ⟨_, _, hSd, _, hα0, hSα1, _⟩
  have hsq : ‖Matrix.toEuclideanLin S (gradient f x)‖ ^ 2 ≤ ‖gradient f x‖ ^ 2 :=
    (norm_toEuclideanLin_sq_le_diagQuadForm hSd
      (fun k ↦ hα0.le.trans (hSα1 k).1) (fun k ↦ (hSα1 k).2) (gradient f x)).trans <| by
      rw [diagQuadForm_apply, EuclideanSpace.norm_sq_eq]; refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]; nlinarith [(hSα1 k).2, sq_nonneg ((gradient f x).ofLp k)]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2.trans (h4.norm_gradient_le x)

private abbrev maskStepAlg (ℱ : Filtration ℕ mΩ) (M tildeB t : ℕ) (m : Fin M) (b : ℕ)
    (writeMask : ℕ → Fin M → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) : MeasurableSpace Ω :=
  ℱ (dpsgdStepIdx M tildeB t m b) ⊔ MeasurableSpace.comap (writeMask t m b) inferInstance

private lemma sum_Icc_pow_sub_le (hμ : 1 < μRate) (j D : ℕ) :
    ∑ r ∈ Finset.Icc (j - D) j, μRate ^ (j - r) ≤ (μRate ^ (D + 1) - 1) / (μRate - 1) := by
  have hinj : Set.InjOn (fun r ↦ j - r) ↑(Finset.Icc (j - D) j) := fun r₁ hr₁ r₂ hr₂ heq ↦ by
    dsimp only at heq; have := (Finset.mem_Icc.mp hr₁).2; have := (Finset.mem_Icc.mp hr₂).2; omega
  rw [← Finset.sum_image hinj]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range (D + 1)) (fun k hk ↦ ?_)
    (fun _ _ _ ↦ pow_nonneg (by linarith) _)).trans_eq
      (eq_div_of_mul_eq (sub_ne_zero.mpr hμ.ne') ?_)
  · rcases Finset.mem_image.mp hk with ⟨r, hr, rfl⟩
    have := (Finset.mem_Icc.mp hr).1; exact Finset.mem_range.mpr (by omega)
  · clear hinj; induction (D + 1) with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring

private lemma integrable_sum_pi {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {g : ι → Ω → E} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (∑ i ∈ s, g i) μ := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma meanGradNormSq_le_sq
    (h4 : Assumption4UnbiasedBoundedGrad f fComp V σ) (x : EuclideanSpace ℝ (Fin d)) :
    meanGradNormSq fComp x ≤ V ^ 2 := by
  rcases assumption4UnbiasedBoundedGrad_iff.mp h4 with ⟨hn, _, _, _, _, h4V, _⟩
  rw [meanGradNormSq_apply]; have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ ↦ V ^ 2) fun i _ ↦
    sq_le_sq' (by linarith [norm_nonneg (gradient (fComp i) x)]) (h4V i x))
    (inv_nonneg.mpr hnR.le)).trans_eq (by simp [Finset.sum_const, hnR.ne'])

/-- Continuous functions of measurable, uniformly bounded random vectors are integrable. -/
theorem integrable_comp_of_measurable_of_bdd {F : Type*} [IsFiniteMeasure μ]
    [NormedAddCommGroup F] {X : Ω → EuclideanSpace ℝ (Fin d)} {φ : EuclideanSpace ℝ (Fin d) → F}
    (hφ : Continuous φ) (hX : Measurable X) (hXb : ∃ R : ℝ, ∀ ω : Ω, ‖X ω‖ ≤ R) :
    Integrable (fun ω ↦ φ (X ω)) μ := by
  rcases hXb with ⟨R, hR⟩
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).exists_bound_of_continuousOn
      hφ.continuousOn
  refine ⟨hφ.comp_aestronglyMeasurable hX.aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (Eventually.of_forall fun ω ↦ hC (X ω) ?_)⟩
  rw [Metric.mem_closedBall, dist_zero_right]; exact hR ω

/-- Uniform sample-path norm bound for $v_t(\omega)$. -/
theorem exists_norm_dpsgdMasterSeq_le (ρ : ℕ → ℝ) (η : ℝ) (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
    (readMask : ℕ → Fin M → ℕ → ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (idx : ℕ → Fin M → ℕ → Ω → Fin n) (v₀ : EuclideanSpace ℝ (Fin d))
    (h3 : Assumption3MaskCondPosDef μ ℱ M tildeB writeMask S α)
    (h4 : Assumption4UnbiasedBoundedGrad f fComp V σ) (t : ℕ) :
    ∃ R : ℝ, ∀ ω : Ω,
      ‖dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀ t ω‖ ≤ R := by
  rcases assumption3MaskCondPosDef_iff.mp h3 with ⟨h3bin, _⟩
  rcases assumption4UnbiasedBoundedGrad_iff.mp h4 with ⟨_, _, _, _, _, h4V, _⟩
  induction t with
  | zero => exact ⟨‖v₀‖, fun _ ↦ by simp⟩
  | succ t ih =>
    rcases ih with ⟨R, hR⟩; refine ⟨R + |η * ρ t| * (M : ℝ) * (tildeB : ℝ) * V, fun ω ↦ ?_⟩
    let vSeq := dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀
    have hinner : ∀ m : Fin M, ‖∑ b ∈ Finset.range tildeB, Matrix.toEuclideanLin
          (writeMask t m b ω) (gradient (fComp (idx t m b ω))
            (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω))‖ ≤
        (tildeB : ℝ) * V := fun m ↦
      (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ V) fun b _ ↦
        ((h3bin t m b ω).norm_toEuclideanLin_le _).trans (h4V _ _)).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul]))
    have hstep : ‖vSeq (t + 1) ω - vSeq t ω‖ ≤ |η * ρ t| * (M : ℝ) * (tildeB : ℝ) * V := by
      dsimp only [vSeq]
      rw [dpsgdMasterSeq_succ_sub, norm_smul, norm_neg, Real.norm_eq_abs, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
        ((Finset.sum_le_sum (g := fun _ ↦ (tildeB : ℝ) * V) fun m _ ↦ hinner m).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul]))) (abs_nonneg _)
    have htri := norm_add_le (vSeq t ω) (vSeq (t + 1) ω - vSeq t ω)
    rw [add_sub_cancel] at htri; linarith [hR ω]

/-- Uniform sample-path norm bound for $\hat u_{t-\tau_{t,m}, m, b}(\omega)$. -/
theorem exists_norm_dpsgdWorkerRead_le (ρ : ℕ → ℝ) (η : ℝ) (idx : ℕ → Fin M → ℕ → Ω → Fin n)
    (v₀ : EuclideanSpace ℝ (Fin d))
    (h3 : Assumption3MaskCondPosDef μ ℱ M tildeB writeMask S α)
    (h4 : Assumption4UnbiasedBoundedGrad f fComp V σ)
    (h5 : Assumption5BoundedDelays ℱ M tildeB D D' a τ readMask) (t : ℕ) (m : Fin M) (b : ℕ) :
    ∃ R : ℝ, ∀ ω : Ω,
      ‖dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω‖ ≤ R := by
  rcases assumption3MaskCondPosDef_iff.mp h3 with ⟨h3bin, _⟩
  rcases assumption4UnbiasedBoundedGrad_iff.mp h4 with ⟨_, _, _, _, _, h4V, _⟩
  rcases assumption5BoundedDelays_iff.mp h5 with ⟨h5a, _, h5bin, _⟩
  rcases exists_norm_dpsgdMasterSeq_le ρ η a τ readMask idx v₀ h3 h4 (t - min t (τ t m)) with
    ⟨R₀, hR₀⟩
  refine ⟨R₀ + |η| * (b : ℝ) * V, fun ω ↦ ?_⟩
  set u₀ := dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀ (t - min t (τ t m)) ω
  have hsub : ‖dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω - u₀‖ ≤
      |η| * (b : ℝ) * V := by
    rw [dpsgdWorkerRead_eq_localReadSeq]
    exact norm_localReadSeq_sub_le fComp η (fun j r ↦ readMask t m j r ω)
      (fun j ↦ writeMask t m j ω) (fun j ↦ idx t m j ω) u₀ (h5a b).1
      (fun j _ ↦ h3bin t m j ω) (fun r ↦ h5bin t m b r ω) (fun j _ ↦ h4V _ _)
  have htri := norm_add_le u₀
    (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω - u₀)
  rw [add_sub_cancel] at htri; linarith [hR₀ ω]

section SharedAssumptions

variable (ρ : ℕ → ℝ) (η : ℝ) (v₀ : EuclideanSpace ℝ (Fin d))
  (h3 : Assumption3MaskCondPosDef μ ℱ M tildeB writeMask S α)
  (h4 : Assumption4UnbiasedBoundedGrad f fComp V σ)
  (h5 : Assumption5BoundedDelays ℱ M tildeB D D' a τ readMask)
  (h6 : Assumption6SamplesIndepUniform μ ℱ M tildeB idx)
include h3 h4 h5 h6

private lemma measurable_workerRead_of_master_le {t : ℕ}
    (hmaster : ∀ s ≤ t, Measurable[ℱ (s * M * tildeB)]
      (dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀ s)) (m : Fin M) :
    ∀ b ≤ tildeB, Measurable[ℱ (dpsgdStepIdx M tildeB t m b)]
      (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b) := by
  rcases assumption3MaskCondPosDef_iff.mp h3 with ⟨_, h3m, _⟩
  rcases assumption4UnbiasedBoundedGrad_iff.mp h4 with ⟨_, _, _, h4c, _⟩
  rcases assumption5BoundedDelays_iff.mp h5 with ⟨h5a, h5τ, _, h5m⟩
  rcases assumption6SamplesIndepUniform_iff.mp h6 with ⟨_, _, h6m, _⟩
  let uRead := dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m
  intro b; induction b using Nat.strong_induction_on with
  | ind b ih =>
    intro hb; have hab := (h5a b).1
    change Measurable[ℱ (dpsgdStepIdx M tildeB t m b)] (uRead b)
    rw [show uRead b = fun ω ↦
        (dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀ (t - τ t m) ω -
          ∑ j ∈ Finset.range (a b), η • Matrix.toEuclideanLin (writeMask t m j ω)
            (gradient (fComp (idx t m j ω)) (uRead j ω))) -
          η • ∑ j ∈ Finset.Ico (a b) b, Matrix.toEuclideanLin (readMask t m b (j - a b) ω)
            (gradient (fComp (idx t m j ω)) (uRead j ω)) from funext fun ω ↦ by
      dsimp only [uRead]
      rw [dpsgdWorkerRead_eq fComp ρ η tildeB τ readMask writeMask idx v₀ t m hab ω,
        dpsgdWorkerWrite_eq_sub_sum,
        dpsgdWorkerWrite_zero fComp ρ η tildeB a readMask writeMask idx v₀ (h5τ t m).1 ω]]
    have hm0 := (hmaster (t - τ t m) (Nat.sub_le t _)).mono
      (ℱ.mono (le_trans (Nat.mul_le_mul_right tildeB (Nat.mul_le_mul_right M (Nat.sub_le t _)))
        (mul_le_dpsgdStepIdx M tildeB t m b))) le_rfl
    have hgrad_m : ∀ j < b, Measurable[ℱ (dpsgdStepIdx M tildeB t m b)]
        (fun ω ↦ gradient (fComp (idx t m j ω)) (uRead j ω)) := fun j hjb ↦
      measurable_indexed_fin
        ((h6m t m j (lt_of_lt_of_le hjb hb)).mono (ℱ.mono (dpsgdStepIdx_succ_le_of_lt t m hjb))
          le_rfl) fun i₀ ↦ (h4c i₀).2.measurable.comp
            ((ih j hjb (lt_of_lt_of_le hjb hb).le).mono
              (ℱ.mono (dpsgdStepIdx_mono_right t m hjb.le)) le_rfl)
    refine (hm0.sub (Finset.measurable_sum (Finset.range (a b)) fun j hj ↦ ?_)).sub
      ((Finset.measurable_sum (Finset.Ico (a b) b) fun j hj ↦
        measurable_toEuclideanLin_apply (h5m t m b hb (j - a b))
          (hgrad_m j (Finset.mem_Ico.mp hj).2)).const_smul η)
    have hjb := lt_of_lt_of_le (Finset.mem_range.mp hj) hab
    exact (measurable_toEuclideanLin_apply ((h3m t m j (lt_of_lt_of_le hjb hb)).mono
      (ℱ.mono (dpsgdStepIdx_succ_le_of_lt t m hjb)) le_rfl) (hgrad_m j hjb)).const_smul η

/-- Global master sequence $v_t$ is adapted to $\mathcal{F}_{t M \tilde B}$. -/
theorem measurable_dpsgdMasterSeq (t : ℕ) :
    Measurable[ℱ (t * M * tildeB)]
      (dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀ t) := by
  let vSeq := dpsgdMasterSeq fComp ρ η tildeB a τ readMask writeMask idx v₀
  suffices hstrong : ∀ k ≤ t, Measurable[ℱ (k * M * tildeB)] (vSeq k) from hstrong t le_rfl
  induction t with
  | zero =>
    intro k hk; obtain rfl : k = 0 := Nat.le_zero.mp hk
    rw [show vSeq 0 = fun _ ↦ v₀ from funext fun ω ↦ dpsgdMasterSeq_zero _ _ _ _ _ _ _ _ _ _ ω]
    exact measurable_const
  | succ t ih =>
    intro k hk; rcases Nat.of_le_succ hk with hle | rfl
    · exact ih k hle
    · rcases assumption3MaskCondPosDef_iff.mp h3 with ⟨_, h3m, _⟩
      rcases assumption4UnbiasedBoundedGrad_iff.mp h4 with ⟨_, _, _, h4c, _⟩
      rcases assumption6SamplesIndepUniform_iff.mp h6 with ⟨_, _, h6m, _⟩
      rw [show vSeq (t + 1) = fun ω ↦ vSeq t ω + (-(η * ρ t)) • ∑ m : Fin M,
          ∑ b ∈ Finset.range tildeB, Matrix.toEuclideanLin (writeMask t m b ω)
            (gradient (fComp (idx t m b ω))
              (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω)) from
        funext fun ω ↦ by
          dsimp only [vSeq]
          rw [← dpsgdMasterSeq_succ_sub fComp ρ η tildeB a τ readMask writeMask idx v₀ t ω,
            add_sub_cancel]]
      refine ((ih t le_rfl).mono
        (ℱ.mono (Nat.mul_le_mul_right tildeB (Nat.mul_le_mul_right M (Nat.le_succ t)))) le_rfl).add
        ((Finset.measurable_sum Finset.univ fun m _ ↦
          Finset.measurable_sum (Finset.range tildeB) fun b hb ↦ ?_).const_smul (-(η * ρ t)))
      have hbB := Finset.mem_range.mp hb; have hle_step := dpsgdStepIdx_succ_le_mul_succ t m hbB
      have hread := (measurable_workerRead_of_master_le ρ η v₀ h3 h4 h5 h6 ih m b hbB.le).mono
        (ℱ.mono (le_trans (Nat.le_succ _) hle_step)) le_rfl
      exact measurable_toEuclideanLin_apply ((h3m t m b hbB).mono (ℱ.mono hle_step) le_rfl)
        (measurable_indexed_fin ((h6m t m b hbB).mono (ℱ.mono hle_step) le_rfl)
          fun i₀ ↦ (h4c i₀).2.measurable.comp hread)

/-- Worker read sequence $\hat u_{t-\tau_{t,m}, m, b}$ is adapted to $\mathcal{F}_{\mathrm{step}}$
for $b \le \tilde B$. -/
theorem measurable_dpsgdWorkerRead (t : ℕ) (m : Fin M) {b : ℕ} (hb : b ≤ tildeB) :
    Measurable[ℱ (dpsgdStepIdx M tildeB t m b)]
      (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b) :=
  measurable_workerRead_of_master_le ρ η v₀ h3 h4 h5 h6
    (fun s _ ↦ measurable_dpsgdMasterSeq ρ η v₀ h3 h4 h5 h6 s) m b hb

private lemma measurable_stochGrad_step (t : ℕ) (m : Fin M) {b : ℕ} (hb : b < tildeB) :
    Measurable[ℱ (dpsgdStepIdx M tildeB t m b + 1)]
      (fun ω ↦ gradient (fComp (idx t m b ω))
        (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω)) := by
  rcases assumption4UnbiasedBoundedGrad_iff.mp h4 with ⟨_, _, _, h4c, _⟩
  rcases assumption6SamplesIndepUniform_iff.mp h6 with ⟨_, _, h6m, _⟩
  exact measurable_indexed_fin (h6m t m b hb) fun i₀ ↦ (h4c i₀).2.measurable.comp
    ((measurable_dpsgdWorkerRead ρ η v₀ h3 h4 h5 h6 t m hb.le).mono (ℱ.mono (Nat.le_succ _)) le_rfl)

/-- Masked stochastic gradient $S_{t,m,b}\nabla f_{i_{t,m,b}}(\hat u)$ is adapted to
$\mathcal{F}_{\mathrm{step}(t,m,b)+1}$ for $b < \tilde B$. -/
theorem measurable_maskedStochGrad_step (t : ℕ) (m : Fin M) {b : ℕ} (hb : b < tildeB) :
    Measurable[ℱ (dpsgdStepIdx M tildeB t m b + 1)]
      (fun ω ↦ Matrix.toEuclideanLin (writeMask t m b ω) (gradient (fComp (idx t m b ω))
        (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω))) :=
  measurable_toEuclideanLin_apply ((assumption3MaskCondPosDef_iff.mp h3).2.1 t m b hb)
    (measurable_stochGrad_step ρ η v₀ h3 h4 h5 h6 t m hb)

private lemma measurable_S_grad_workerRead (t : ℕ) (m : Fin M) {b : ℕ} (hb : b ≤ tildeB) :
    Measurable[ℱ (dpsgdStepIdx M tildeB t m b)]
      (fun ω ↦ Matrix.toEuclideanLin S (gradient f
        (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω))) :=
  measurable_toEuclideanLin_apply (A := fun _ ↦ S) measurable_const
    ((continuous_gradient_of_assumption4 h4).measurable.comp
      (measurable_dpsgdWorkerRead ρ η v₀ h3 h4 h5 h6 t m hb))

section ProbabilityBounds

variable [IsProbabilityMeasure μ]

/-- Conditional expectation of $\|\nabla f_{i_{t,m,b}}(\hat u)\|^2$ given $\mathcal{F}_s$ equals
$q(\hat u)$ (`DPSGD_main.tex`, Section 6, line 607). -/
theorem condExp_meanGradNormSq_step (t : ℕ) (m : Fin M) {b : ℕ} (hb : b < tildeB) :
    μ[(fun ω ↦ ‖gradient (fComp (idx t m b ω))
        (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω)‖ ^ 2) |
        ℱ (dpsgdStepIdx M tildeB t m b)] =ᵐ[μ]
      fun ω ↦ meanGradNormSq fComp
        (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω) := by
  rcases assumption4UnbiasedBoundedGrad_iff.mp h4 with ⟨_, _, _, h4c, _, h4V, _⟩
  rcases assumption6SamplesIndepUniform_iff.mp h6 with ⟨_, h6u, h6m, h6i⟩
  let hat_u := dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b
  have hu_m := measurable_dpsgdWorkerRead ρ η v₀ h3 h4 h5 h6 t m hb.le
  have hce := condExp_fin_indep_uniform (μ := μ)
    (Φ := fun i₀ ω ↦ ‖gradient (fComp i₀) (hat_u ω)‖ ^ 2) (ℱ.le _)
    ((h6m t m b hb).mono (ℱ.le _) le_rfl) (h6u t m b) (h6i t m b hb)
    (fun i₀ ↦ ((continuous_norm.pow 2).comp (h4c i₀).2).measurable.comp hu_m)
    (fun i₀ ↦ ⟨V ^ 2, fun ω ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le
      (sq_le_sq' (by linarith [norm_nonneg (gradient (fComp i₀) (hat_u ω))]) (h4V i₀ _))⟩)
  filter_upwards [hce] with ω hω
  dsimp only [hat_u] at hω ⊢; rw [hω, meanGradNormSq_apply, smul_eq_mul]

private lemma condExp_masked_stochastic_grad_given_mask
    (h2 : Assumption2MaskSampleIndep μ ℱ M tildeB idx writeMask)
    (t : ℕ) (m : Fin M) {b : ℕ} (hb : b < tildeB) :
    μ[(fun ω ↦ Matrix.toEuclideanLin (writeMask t m b ω) (gradient (fComp (idx t m b ω))
        (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω))) |
        maskStepAlg ℱ M tildeB t m b writeMask] =ᵐ[μ]
      fun ω ↦ Matrix.toEuclideanLin (writeMask t m b ω) (gradient f
        (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω)) := by
  rcases assumption2MaskSampleIndep_iff.mp h2 with ⟨_, h2i⟩
  rcases assumption3MaskCondPosDef_iff.mp h3 with ⟨h3bin, h3m, _⟩
  rcases assumption4UnbiasedBoundedGrad_iff.mp h4 with ⟨_, _, _, h4c, hunb, h4V, _⟩
  rcases assumption6SamplesIndepUniform_iff.mp h6 with ⟨_, h6u, h6m, _⟩
  let hat_u := dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b
  have hm₁ : maskStepAlg ℱ M tildeB t m b writeMask ≤ mΩ :=
    sup_le (ℱ.le _) (((h3m t m b hb).mono (ℱ.le _) le_rfl).comap_le)
  have hu_m1 : Measurable[maskStepAlg ℱ M tildeB t m b writeMask] hat_u :=
    (measurable_dpsgdWorkerRead ρ η v₀ h3 h4 h5 h6 t m hb.le).mono le_sup_left le_rfl
  have hwm_m1 : Measurable[maskStepAlg ℱ M tildeB t m b writeMask] (writeMask t m b) :=
    (Measurable.of_comap_le le_rfl).mono le_sup_right le_rfl
  have hce := condExp_fin_indep_uniform (μ := μ)
    (Φ := fun i₀ ω ↦ Matrix.toEuclideanLin (writeMask t m b ω) (gradient (fComp i₀) (hat_u ω)))
    hm₁ ((h6m t m b hb).mono (ℱ.le _) le_rfl) (h6u t m b) (h2i t m b hb)
    (fun i₀ ↦ measurable_toEuclideanLin_apply hwm_m1 ((h4c i₀).2.measurable.comp hu_m1))
    (fun i₀ ↦ ⟨V, fun ω ↦ ((h3bin t m b ω).norm_toEuclideanLin_le _).trans (h4V i₀ _)⟩)
  filter_upwards [hce] with ω hω
  dsimp only [hat_u] at hω ⊢; rw [hω, ← map_sum, ← map_smul, ← hunb]

/-- Conditional expectation of $S_{t,m,b}\nabla f_{i_{t,m,b}}(\hat u)$ given $\mathcal{F}_s$ equals
$S \nabla f(\hat u)$ (`DPSGD_main.tex`, Section 6, Eq. `\label{proof_2}`). -/
theorem condExp_masked_stochastic_grad_step
    (h2 : Assumption2MaskSampleIndep μ ℱ M tildeB idx writeMask)
    (t : ℕ) (m : Fin M) {b : ℕ} (hb : b < tildeB) :
    μ[(fun ω ↦ Matrix.toEuclideanLin (writeMask t m b ω) (gradient (fComp (idx t m b ω))
        (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω))) |
        ℱ (dpsgdStepIdx M tildeB t m b)] =ᵐ[μ]
      fun ω ↦ Matrix.toEuclideanLin S (gradient f
        (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω)) := by
  rcases assumption3MaskCondPosDef_iff.mp h3 with ⟨h3bin, h3m, hSd, _, _, _, h3ce⟩
  let s := dpsgdStepIdx M tildeB t m b
  let hat_u := dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b
  have hm₁ : maskStepAlg ℱ M tildeB t m b writeMask ≤ mΩ :=
    sup_le (ℱ.le s) (((h3m t m b hb).mono (ℱ.le (s + 1)) le_rfl).comap_le)
  have htower := (condExp_condExp_of_le (μ := μ) le_sup_left hm₁).symm.trans
    (condExp_congr_ae (m := ℱ s)
      (condExp_masked_stochastic_grad_given_mask ρ η v₀ h3 h4 h5 h6 h2 t m hb))
  have hgf_m : Measurable[ℱ s] (fun ω ↦ gradient f (hat_u ω)) :=
    (continuous_gradient_of_assumption4 h4).measurable.comp
      (measurable_dpsgdWorkerRead ρ η v₀ h3 h4 h5 h6 t m hb.le)
  let vk : Fin d → Ω → EuclideanSpace ℝ (Fin d) :=
    fun k ω ↦ (gradient f (hat_u ω)).ofLp k • EuclideanSpace.basisFun (Fin d) ℝ k
  have hcoord : ∀ k : Fin d, Integrable ((fun ω ↦ writeMask t m b ω k k) • vk k) μ ∧
      μ[(fun ω ↦ writeMask t m b ω k k) • vk k | ℱ s] =ᵐ[μ] fun ω ↦ S k k • vk k ω := fun k ↦
    integrable_and_condExp_smul_of_bdd (ℱ.le s)
      ((measurable_pi_apply k).comp
        ((measurable_pi_apply k).comp ((h3m t m b hb).mono (ℱ.le (s + 1)) le_rfl)))
      (fun ω ↦ (Real.norm_of_nonneg ((h3bin t m b ω).entry_nonneg k k)).trans_le
        ((h3bin t m b ω).diag_le_one k))
      (h3ce t m b hb k k)
      (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).measurable.comp hgf_m).smul_const _)
      (C := V) fun ω ↦ by
        dsimp only [vk]; rw [norm_smul, (EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one k, mul_one]
        exact (PiLp.norm_apply_le (gradient f (hat_u ω)) k).trans (h4.norm_gradient_le _)
  refine htower.trans ?_
  rw [show (fun ω ↦ Matrix.toEuclideanLin (writeMask t m b ω) (gradient f (hat_u ω))) =
      ∑ k : Fin d, (fun ω ↦ writeMask t m b ω k k) • vk k from funext fun ω ↦ by
    rw [toEuclideanLin_eq_sum_basis (isBinaryDiag_iff.mp (h3bin t m b ω)).1, Finset.sum_apply]; rfl]
  filter_upwards [condExp_finsetSum (fun k _ ↦ (hcoord k).1) (ℱ s),
    eventually_all.mpr fun k ↦ (hcoord k).2] with ω hsum hall
  rw [hsum, Finset.sum_apply, toEuclideanLin_eq_sum_basis hSd]
  exact Finset.sum_congr rfl fun k _ ↦ hall k

/-- Martingale-difference property: $\mathbb{E}[S_{t,m,b}\nabla f_{i_{t,m,b}}(\hat u) -
S\nabla f(\hat u) \mid \mathcal{F}_s] = 0$. -/
theorem condExp_martingale_diff_eq_zero
    (h2 : Assumption2MaskSampleIndep μ ℱ M tildeB idx writeMask)
    (t : ℕ) (m : Fin M) {b : ℕ} (hb : b < tildeB) :
    μ[(fun ω ↦ Matrix.toEuclideanLin (writeMask t m b ω) (gradient (fComp (idx t m b ω))
          (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω)) -
        Matrix.toEuclideanLin S (gradient f
          (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω))) |
        ℱ (dpsgdStepIdx M tildeB t m b)] =ᵐ[μ] 0 :=
  condExp_sub_eq_zero (ℱ.le _)
    ((measurable_maskedStochGrad_step ρ η v₀ h3 h4 h5 h6 t m hb).mono (ℱ.le _) le_rfl)
    (measurable_S_grad_workerRead ρ η v₀ h3 h4 h5 h6 t m hb.le)
    (fun ω ↦ (((assumption3MaskCondPosDef_iff.mp h3).1 t m b ω).norm_toEuclideanLin_le _).trans
      ((assumption4UnbiasedBoundedGrad_iff.mp h4).2.2.2.2.2.1 _ _))
    (fun _ ↦ norm_toEuclideanLin_S_grad_le h3 h4 _)
    (condExp_masked_stochastic_grad_step ρ η v₀ h3 h4 h5 h6 h2 t m hb)

/-- Uniform second-moment bound $\mathbb{E}\|S_{t,m,b}\nabla f_i(\hat u) - S\nabla f(\hat u)\|^2
\le V^2$. -/
theorem integral_martingale_diff_norm_sq_le
    (h2 : Assumption2MaskSampleIndep μ ℱ M tildeB idx writeMask)
    (t : ℕ) (m : Fin M) {b : ℕ} (hb : b < tildeB) :
    ∫ ω, ‖Matrix.toEuclideanLin (writeMask t m b ω) (gradient (fComp (idx t m b ω))
          (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω)) -
        Matrix.toEuclideanLin S (gradient f
          (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω))‖ ^ 2 ∂μ ≤
      V ^ 2 := by
  rcases assumption4UnbiasedBoundedGrad_iff.mp h4 with ⟨_, hV0, _, _, _, h4V, _⟩
  let s := dpsgdStepIdx M tildeB t m b
  let hat_u := dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b
  let X := fun ω ↦ Matrix.toEuclideanLin (writeMask t m b ω)
    (gradient (fComp (idx t m b ω)) (hat_u ω))
  let Y := fun ω ↦ Matrix.toEuclideanLin S (gradient f (hat_u ω))
  have hX_m : Measurable[mΩ] X :=
    (measurable_maskedStochGrad_step ρ η v₀ h3 h4 h5 h6 t m hb).mono (ℱ.le _) le_rfl
  have hY_m : Measurable[ℱ s] Y := measurable_S_grad_workerRead ρ η v₀ h3 h4 h5 h6 t m hb.le
  have hX_b : ∀ ω, ‖X ω‖ ≤ V := fun ω ↦
    (((assumption3MaskCondPosDef_iff.mp h3).1 t m b ω).norm_toEuclideanLin_le _).trans (h4V _ _)
  have hY_b : ∀ ω, ‖Y ω‖ ≤ V := fun ω ↦ norm_toEuclideanLin_S_grad_le h3 h4 (hat_u ω)
  have hpyth := integral_norm_add_sq_of_condExp_zero (μ := μ) (ℱ.le s)
    (hX_m.sub (hY_m.mono (ℱ.le s) le_rfl)) hY_m (by linarith : 0 ≤ 2 * V)
    (fun ω ↦ (norm_sub_le _ _).trans (by linarith [hX_b ω, hY_b ω])) hY_b
    (condExp_martingale_diff_eq_zero ρ η v₀ h3 h4 h5 h6 h2 t m hb)
  simp only [Pi.sub_apply, sub_add_cancel] at hpyth
  have hX2_le := integral_sq_le_of_bdd μ hX_m hX_b
  have hY2_nn : 0 ≤ ∫ ω, ‖Y ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  change ∫ ω, ‖X ω - Y ω‖ ^ 2 ∂μ ≤ V ^ 2; linarith

/-- Sharper variance-mask decomposition bound $\mathbb{E}\|S_{t,m,b}\nabla f_i(\hat u) -
S\nabla f(\hat u)\|^2 \le \sigma^2 + (1 - \alpha) V^2$ when $\alpha \le 1$. -/
theorem integral_martingale_diff_norm_sq_le_var_add
    (h2 : Assumption2MaskSampleIndep μ ℱ M tildeB idx writeMask)
    (hα1 : α ≤ 1) (t : ℕ) (m : Fin M) {b : ℕ} (hb : b < tildeB) :
    ∫ ω, ‖Matrix.toEuclideanLin (writeMask t m b ω) (gradient (fComp (idx t m b ω))
          (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω)) -
        Matrix.toEuclideanLin S (gradient f
          (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω))‖ ^ 2 ∂μ ≤
      σ ^ 2 + (1 - α) * V ^ 2 := by
  rcases assumption3MaskCondPosDef_iff.mp h3 with ⟨h3bin, h3m, hSd, _, _, hSα1, h3ce⟩
  rcases assumption4UnbiasedBoundedGrad_iff.mp h4 with ⟨_, hV0, _, h4c, _, h4V, h4σ⟩
  rcases assumption6SamplesIndepUniform_iff.mp h6 with ⟨_, h6u, h6m, h6i⟩
  let s := dpsgdStepIdx M tildeB t m b
  let hat_u := dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b
  let A := fun ω ↦ Matrix.toEuclideanLin (writeMask t m b ω)
    (gradient (fComp (idx t m b ω)) (hat_u ω) - gradient f (hat_u ω))
  let B := fun ω ↦ Matrix.toEuclideanLin (writeMask t m b ω) (gradient f (hat_u ω)) -
    Matrix.toEuclideanLin S (gradient f (hat_u ω))
  have hm₁ : maskStepAlg ℱ M tildeB t m b writeMask ≤ mΩ :=
    sup_le (ℱ.le s) (((h3m t m b hb).mono (ℱ.le (s + 1)) le_rfl).comap_le)
  have hu_m := measurable_dpsgdWorkerRead ρ η v₀ h3 h4 h5 h6 t m hb.le
  have hgf_m : Measurable[ℱ s] (fun ω ↦ gradient f (hat_u ω)) :=
    (continuous_gradient_of_assumption4 h4).measurable.comp hu_m
  have hsg_m1 : Measurable[maskStepAlg ℱ M tildeB t m b writeMask]
      (fun ω ↦ Matrix.toEuclideanLin (writeMask t m b ω) (gradient f (hat_u ω))) :=
    measurable_toEuclideanLin_apply ((Measurable.of_comap_le le_rfl).mono le_sup_right le_rfl)
      (hgf_m.mono le_sup_left le_rfl)
  have hB_m1 : Measurable[maskStepAlg ℱ M tildeB t m b writeMask] B := hsg_m1.sub
    ((measurable_S_grad_workerRead ρ η v₀ h3 h4 h5 h6 t m hb.le).mono le_sup_left le_rfl)
  have hdiff_m : Measurable[mΩ]
      (fun ω ↦ gradient (fComp (idx t m b ω)) (hat_u ω) - gradient f (hat_u ω)) :=
    ((measurable_stochGrad_step ρ η v₀ h3 h4 h5 h6 t m hb).mono (ℱ.le _) le_rfl).sub
      (hgf_m.mono (ℱ.le s) le_rfl)
  have hA_m : Measurable[mΩ] A :=
    measurable_toEuclideanLin_apply ((h3m t m b hb).mono (ℱ.le (s + 1)) le_rfl) hdiff_m
  have hdiff_b : ∀ ω,
      ‖gradient (fComp (idx t m b ω)) (hat_u ω) - gradient f (hat_u ω)‖ ≤ 2 * V := fun ω ↦
    (norm_sub_le _ _).trans <| by
      linarith [h4V (idx t m b ω) (hat_u ω), h4.norm_gradient_le (hat_u ω)]
  have hA_b : ∀ ω, ‖A ω‖ ≤ 2 * V := fun ω ↦
    ((h3bin t m b ω).norm_toEuclideanLin_le _).trans (hdiff_b ω)
  have hB_b : ∀ ω, ‖B ω‖ ≤ 2 * V := fun ω ↦ (norm_sub_le _ _).trans <| by
    linarith [((h3bin t m b ω).norm_toEuclideanLin_le _).trans (h4.norm_gradient_le (hat_u ω)),
      norm_toEuclideanLin_S_grad_le h3 h4 (hat_u ω)]
  have hA_ce : μ[A | maskStepAlg ℱ M tildeB t m b writeMask] =ᵐ[μ] 0 := by
    rw [show A = (fun ω ↦ Matrix.toEuclideanLin (writeMask t m b ω)
        (gradient (fComp (idx t m b ω)) (hat_u ω))) -
      fun ω ↦ Matrix.toEuclideanLin (writeMask t m b ω) (gradient f (hat_u ω)) from
      funext fun ω ↦ by dsimp only [A]; rw [map_sub]; rfl]
    exact condExp_sub_eq_zero hm₁
      ((measurable_maskedStochGrad_step ρ η v₀ h3 h4 h5 h6 t m hb).mono (ℱ.le _) le_rfl) hsg_m1
      (fun ω ↦ ((h3bin t m b ω).norm_toEuclideanLin_le _).trans (h4V _ _))
      (fun ω ↦ ((h3bin t m b ω).norm_toEuclideanLin_le _).trans (h4.norm_gradient_le _))
      (condExp_masked_stochastic_grad_given_mask ρ η v₀ h3 h4 h5 h6 h2 t m hb)
  have hpyth :=
    integral_norm_add_sq_of_condExp_zero (μ := μ) hm₁ hA_m hB_m1 (by linarith) hA_b hB_b hA_ce
  simp_rw [show ∀ ω, A ω + B ω = Matrix.toEuclideanLin (writeMask t m b ω)
    (gradient (fComp (idx t m b ω)) (hat_u ω)) - Matrix.toEuclideanLin S (gradient f (hat_u ω)) from
    fun ω ↦ by dsimp only [A, B]; rw [map_sub, sub_add_sub_cancel]] at hpyth
  have hA_bound : ∫ ω, ‖A ω‖ ^ 2 ∂μ ≤ σ ^ 2 := by
    have hce := condExp_fin_indep_uniform (μ := μ)
      (Φ := fun i₀ ω ↦ ‖gradient (fComp i₀) (hat_u ω) - gradient f (hat_u ω)‖ ^ 2) (ℱ.le s)
      ((h6m t m b hb).mono (ℱ.le (s + 1)) le_rfl) (h6u t m b) (h6i t m b hb)
      (fun i₀ ↦
        (continuous_norm.pow 2).measurable.comp (((h4c i₀).2.measurable.comp hu_m).sub hgf_m))
      (fun i₀ ↦ ⟨(2 * V) ^ 2, fun ω ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le
        (sq_le_sq'
          (by linarith [norm_nonneg (gradient (fComp i₀) (hat_u ω) - gradient f (hat_u ω))])
          ((norm_sub_le _ _).trans
            (by linarith [h4V i₀ (hat_u ω), h4.norm_gradient_le (hat_u ω)])))⟩)
    refine (integral_mono (integrable_sq_of_bdd μ hA_m hA_b)
      (integrable_sq_of_bdd μ hdiff_m hdiff_b) fun ω ↦
        pow_le_pow_left₀ (norm_nonneg _) ((h3bin t m b ω).norm_toEuclideanLin_le _) 2).trans ?_
    rw [← integral_condExp (ℱ.le s)]
    refine (integral_mono_ae integrable_condExp (integrable_const (σ ^ 2)) ?_).trans_eq (by simp)
    filter_upwards [hce] with ω hω; rw [hω, smul_eq_mul]; exact h4σ (hat_u ω)
  have hB_bound : ∫ ω, ‖B ω‖ ^ 2 ∂μ ≤ (1 - α) * V ^ 2 := by
    let wDiag : Fin d → Ω → ℝ := fun k ω ↦ writeMask t m b ω k k
    let gk : Fin d → Ω → ℝ := fun k ω ↦ ((gradient f (hat_u ω)).ofLp k) ^ 2
    let fk : Fin d → Ω → ℝ := fun k ω ↦ (1 - 2 * S k k) * (wDiag k • gk k) ω + (S k k) ^ 2 * gk k ω
    have hgk_m : ∀ k, Measurable[ℱ s] (gk k) := fun k ↦ (continuous_pow 2).measurable.comp
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).measurable.comp hgf_m)
    have hgk_b : ∀ k ω, ‖gk k ω‖ ≤ V ^ 2 := fun k ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 := (PiLp.norm_apply_le (gradient f (hat_u ω)) k).trans (h4.norm_gradient_le _)
      rw [Real.norm_eq_abs] at h1; exact sq_le_sq.mpr (h1.trans_eq (abs_of_nonneg hV0).symm)
    have hgk_int : ∀ k, Integrable (gk k) μ := fun k ↦
      integrable_of_bdd μ ((hgk_m k).mono (ℱ.le s) le_rfl) (hgk_b k)
    have hwg : ∀ k, Integrable (wDiag k • gk k) μ ∧
        μ[wDiag k • gk k | ℱ s] =ᵐ[μ] fun ω ↦ S k k • gk k ω := fun k ↦
      integrable_and_condExp_smul_of_bdd (ℱ.le s)
        ((measurable_pi_apply k).comp
          ((measurable_pi_apply k).comp ((h3m t m b hb).mono (ℱ.le (s + 1)) le_rfl)))
        (fun ω ↦ (Real.norm_of_nonneg ((h3bin t m b ω).entry_nonneg k k)).trans_le
          ((h3bin t m b ω).diag_le_one k))
        (h3ce t m b hb k k) (hgk_m k) (hgk_b k)
    have hfk_int : ∀ k, Integrable (fk k) μ := fun k ↦
      ((hwg k).1.const_mul _).add ((hgk_int k).const_mul _)
    have hcoord_eq : ∀ ω, ‖B ω‖ ^ 2 = ∑ k : Fin d, fk k ω := fun ω ↦ by
      rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hb_k : (B ω).ofLp k =
          (writeMask t m b ω k k - S k k) * (gradient f (hat_u ω)).ofLp k := by
        change (Matrix.toEuclideanLin (writeMask t m b ω) _).ofLp k -
          (Matrix.toEuclideanLin S _).ofLp k = _
        rw [toEuclideanLin_apply_of_isDiag (isBinaryDiag_iff.mp (h3bin t m b ω)).1,
          toEuclideanLin_apply_of_isDiag hSd, sub_mul]
      rw [hb_k, Real.norm_eq_abs, sq_abs, mul_pow]; dsimp only [fk, wDiag, gk]
      change _ = (1 - 2 * S k k) * (writeMask t m b ω k k * _) + _
      have := (h3bin t m b ω).diag_sq_eq k; nlinarith
    have hterm_le : ∀ k : Fin d, ∫ ω, fk k ω ∂μ ≤ (1 - α) * ∫ ω, gk k ω ∂μ := fun k ↦ by
      have hwg_eq : ∫ ω, (wDiag k • gk k) ω ∂μ = S k k * ∫ ω, gk k ω ∂μ := by
        rw [← integral_condExp (ℱ.le s), integral_congr_ae (hwg k).2]
        simp_rw [smul_eq_mul, integral_const_mul]
      have hlin : ∫ ω, fk k ω ∂μ = S k k * (1 - S k k) * ∫ ω, gk k ω ∂μ := by
        dsimp only [fk]; rw [integral_add ((hwg k).1.const_mul _) ((hgk_int k).const_mul _),
          integral_const_mul, integral_const_mul, hwg_eq]; ring
      rw [hlin]
      exact mul_le_mul_of_nonneg_right (by nlinarith [(hSα1 k).1, sq_nonneg (1 - S k k)])
        (integral_nonneg fun _ ↦ sq_nonneg _)
    simp_rw [hcoord_eq]; rw [integral_finsetSum Finset.univ fun k _ ↦ hfk_int k]
    have hsum_gk : ∑ k : Fin d, ∫ ω, gk k ω ∂μ ≤ V ^ 2 := by
      rw [← integral_finsetSum Finset.univ fun k _ ↦ hgk_int k]
      refine (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)).trans_le
        (integral_sq_le_of_bdd μ (hgf_m.mono (ℱ.le s) le_rfl) fun _ ↦ h4.norm_gradient_le _)
      change ∑ k : Fin d, gk k ω = ‖gradient f (hat_u ω)‖ ^ 2; rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [gk]; rw [Real.norm_eq_abs, sq_abs]
    exact (Finset.sum_le_sum fun k _ ↦ hterm_le k).trans
      ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left hsum_gk (by linarith)))
  linarith [hpyth, hA_bound, hB_bound]

private lemma integrable_meanGradNormSq_workerRead (t : ℕ) (m : Fin M) {k : ℕ} (hk : k ≤ tildeB) :
    Integrable (fun ω ↦ meanGradNormSq fComp
      (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m k ω)) μ := by
  rcases assumption4UnbiasedBoundedGrad_iff.mp h4 with ⟨_, _, _, h4c, _⟩
  have hc : ∀ i : Fin n, Continuous (gradient (fComp i)) := fun i ↦ (h4c i).2
  exact integrable_comp_of_measurable_of_bdd (by rw [meanGradNormSq_def]; fun_prop)
    ((measurable_dpsgdWorkerRead ρ η v₀ h3 h4 h5 h6 t m hk).mono (ℱ.le _) le_rfl)
    (exists_norm_dpsgdWorkerRead_le ρ η idx v₀ h3 h4 h5 t m k)

section Lemma1

variable (hSmoothComp : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (fComp i) (gradient (fComp i)))
  (hη : 0 ≤ η) (hμ : 1 < μRate)
  (hden : 0 < 1 - η - 9 * η * ((D + 1 : ℕ) : ℝ) * L ^ 2 * (μRate ^ (D + 1) - 1) / (μRate - 1))
  (hstep : (1 - η - 9 * η * ((D + 1 : ℕ) : ℝ) * L ^ 2 *
    (μRate ^ (D + 1) - 1) / (μRate - 1))⁻¹ ≤ μRate)
include hSmoothComp hη hμ hden hstep

/-- **Repaired Lemma 1 (conditional-expectation form)** (`DPSGD_main.tex`, Eqs. `\label{proof_55}`
and `\label{proof_6}`, lines 609–618). -/
theorem condExp_meanGradNormSq_le (t : ℕ) (m : Fin M) {j : ℕ} (hj : j + 1 ≤ tildeB) :
    μ[(fun ω ↦ meanGradNormSq fComp
        (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m j ω)) |
        ℱ (t * M * tildeB)] ≤ᵐ[μ]
      μRate • μ[(fun ω ↦ meanGradNormSq fComp
        (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m (j + 1) ω)) |
        ℱ (t * M * tildeB)] := by
  let m_t := ℱ (t * M * tildeB)
  let uRead := dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m
  let Q : ℕ → Ω → ℝ := fun k ω ↦ meanGradNormSq fComp (uRead k ω)
  rcases hη.eq_or_lt with rfl | hη_pos
  · rcases assumption5BoundedDelays_iff.mp h5 with ⟨h5a, _⟩
    change μ[Q j | m_t] ≤ᵐ[μ] μRate • μ[Q (j + 1) | m_t]
    rw [show Q j = Q (j + 1) from funext fun ω ↦ by
      simp only [Q, uRead, dpsgdWorkerRead_eq_localReadSeq]
      rw [localReadSeq_zero_lr _ _ _ _ _ (h5a j).1, localReadSeq_zero_lr _ _ _ _ _ (h5a (j + 1)).1]]
    filter_upwards [condExp_nonneg (m := m_t) (f := Q (j + 1))
      (Eventually.of_forall fun _ ↦ meanGradNormSq_nonneg fComp _)] with ω hnn
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hnn ⊢; nlinarith [hμ, hnn]
  · revert hj; induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      rcases assumption3MaskCondPosDef_iff.mp h3 with ⟨h3bin, _⟩
      rcases assumption4UnbiasedBoundedGrad_iff.mp h4 with ⟨hn, _, _, _, _, h4V, _⟩
      rcases assumption5BoundedDelays_iff.mp h5 with ⟨h5a, _, h5bin, _⟩
      let G : ℕ → Ω → ℝ := fun r ω ↦ ‖gradient (fComp (idx t m r ω)) (uRead r ω)‖ ^ 2
      let C_step : ℝ := 9 * η * ((D + 1 : ℕ) : ℝ) * L ^ 2
      have hC_nn : 0 ≤ C_step := by positivity
      have h1η : 0 < 1 - η := by
        have hg : 0 ≤ C_step * (μRate ^ (D + 1) - 1) / (μRate - 1) :=
          div_nonneg (mul_nonneg hC_nn (sub_nonneg.mpr (one_le_pow₀ hμ.le))) (sub_nonneg.mpr hμ.le)
        linarith
      have h_iter : ∀ k ≤ j, μ[Q (j - k) | m_t] ≤ᵐ[μ] (μRate ^ k) • μ[Q j | m_t] := by
        intro k; induction k with
        | zero =>
          simp only [zero_le, tsub_zero, pow_zero, one_smul, forall_const]
          exact .of_forall fun _ ↦ le_rfl
        | succ k ihk =>
          intro hkj; have h1 := ih (j - (k + 1)) (by omega) (by omega)
          rw [show j - (k + 1) + 1 = j - k by omega] at h1
          filter_upwards [h1, ihk (Nat.le_of_succ_le hkj)] with ω ha hb
          simp only [Pi.smul_apply, smul_eq_mul] at ha hb ⊢; rw [pow_succ']; nlinarith
      have hpw : ∀ ω : Ω, (1 - η) * Q j ω ≤
          Q (j + 1) ω + C_step * ∑ r ∈ Finset.Icc (j - D) j, G r ω := fun ω ↦ by
        let uj := uRead j ω; let uj1 := uRead (j + 1) ω
        have hcomp : ∀ i : Fin n, (1 - η) * ‖gradient (fComp i) uj‖ ^ 2 ≤
            ‖gradient (fComp i) uj1‖ ^ 2 + (L ^ 2 / η) * ‖uj1 - uj‖ ^ 2 := fun i ↦ by
          set A := ‖gradient (fComp i) uj1‖
          set B := ‖gradient (fComp i) uj‖
          set C := L * ‖uj1 - uj‖
          have hl := (hSmoothComp i).lipschitz uj uj1; rw [norm_sub_rev uj uj1] at hl
          have hlip : B ≤ A + C := by
            linarith [norm_sub_norm_le (gradient (fComp i) uj) (gradient (fComp i) uj1)]
          have hBsq := mul_le_mul_of_nonneg_left
            (sq_le_sq' (by linarith [norm_nonneg (gradient (fComp i) uj)]) hlip) h1η.le
          have hid : A ^ 2 + (L ^ 2 / η) * ‖uj1 - uj‖ ^ 2 - (1 - η) * (A + C) ^ 2 =
              (η * A - (1 - η) * C) ^ 2 / η + C ^ 2 := by
            dsimp only [C]; field_simp [hη_pos.ne']; ring
          linarith [div_nonneg (sq_nonneg (η * A - (1 - η) * C)) hη_pos.le, sq_nonneg C]
        have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have havg : (1 - η) * Q j ω ≤ Q (j + 1) ω + (L ^ 2 / η) * ‖uj1 - uj‖ ^ 2 := by
          change (1 - η) * meanGradNormSq fComp uj ≤
            meanGradNormSq fComp uj1 + (L ^ 2 / η) * ‖uj1 - uj‖ ^ 2
          rw [meanGradNormSq_apply, meanGradNormSq_apply, ← mul_assoc, mul_comm (1 - η), mul_assoc,
            Finset.mul_sum]
          refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hcomp i)
            (inv_nonneg.mpr hnR.le)).trans_eq ?_
          rw [Finset.sum_add_distrib, mul_add]; simp [Finset.sum_const, hnR.ne']
        have hstep_diff :
            ‖uj1 - uj‖ ^ 2 ≤ η ^ 2 * ((D + 1 : ℕ) : ℝ) * ∑ r ∈ Finset.Icc (j - D) j, G r ω := by
          dsimp only [uj, uj1, uRead, G]; simp_rw [dpsgdWorkerRead_eq_localReadSeq]
          exact norm_localReadSeq_succ_sub_sq_le fComp η (fun r s ↦ readMask t m r s ω)
            (fun r ↦ writeMask t m r ω) (fun r ↦ idx t m r ω) _ h5a (fun r _ ↦ h3bin t m r ω)
            (fun r ↦ h5bin t m j r ω) (fun r ↦ h5bin t m (j + 1) r ω)
        have hmul := mul_le_mul_of_nonneg_left hstep_diff (div_nonneg (sq_nonneg L) hη_pos.le)
        have hcoef : (L ^ 2 / η) * (η ^ 2 * ((D + 1 : ℕ) : ℝ) * ∑ r ∈ Finset.Icc (j - D) j, G r ω) ≤
            C_step * ∑ r ∈ Finset.Icc (j - D) j, G r ω := by
          rw [← mul_assoc, show (L ^ 2 / η) * (η ^ 2 * ((D + 1 : ℕ) : ℝ)) =
            η * ((D + 1 : ℕ) : ℝ) * L ^ 2 by field_simp [hη_pos.ne']]
          refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          dsimp only [C_step]; linarith [show 0 ≤ η * ((D + 1 : ℕ) : ℝ) * L ^ 2 by positivity]
        linarith
      have hG_int : ∀ r ∈ Finset.Icc (j - D) j, Integrable (G r) μ := fun r hr ↦
        integrable_sq_of_bdd μ ((measurable_stochGrad_step ρ η v₀ h3 h4 h5 h6 t m
          (lt_of_le_of_lt (Finset.mem_Icc.mp hr).2 hj)).mono (ℱ.le _) le_rfl) fun _ ↦ h4V _ _
      have hQj_int :=
        integrable_meanGradNormSq_workerRead ρ η v₀ h3 h4 h5 h6 t m (Nat.le_of_succ_le hj)
      have hQj1_int := integrable_meanGradNormSq_workerRead ρ η v₀ h3 h4 h5 h6 t m hj
      have hsumG_int := integrable_sum_pi (Finset.Icc (j - D) j) hG_int
      have hp_ce := condExp_mono (m := m_t) (hQj_int.smul (1 - η))
        (hQj1_int.add (hsumG_int.smul C_step)) (Eventually.of_forall fun ω ↦ by
          simp only [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul]; exact hpw ω)
      have hG_each : ∀ r : ↥(Finset.Icc (j - D) j),
          ∀ᵐ ω ∂μ, μ[G r.1 | m_t] ω ≤ μRate ^ (j - r.1) * μ[Q j | m_t] ω := fun ⟨r, hr⟩ ↦ by
        have hrj := (Finset.mem_Icc.mp hr).2
        have htower : μ[G r | m_t] =ᵐ[μ] μ[Q r | m_t] :=
          (condExp_condExp_of_le (ℱ.mono (mul_le_dpsgdStepIdx M tildeB t m r))
            (ℱ.le _)).symm.trans (condExp_congr_ae
              (condExp_meanGradNormSq_step ρ η v₀ h3 h4 h5 h6 t m (lt_of_le_of_lt hrj hj)))
        have hiter_r := h_iter (j - r) (Nat.sub_le j r)
        rw [Nat.sub_sub_self hrj] at hiter_r; exact htower.trans_le hiter_r
      have hQj_nn0 : ∀ᵐ ω ∂μ, (0 : ℝ) ≤ Q j ω :=
        Eventually.of_forall fun ω ↦ meanGradNormSq_nonneg fComp (uRead j ω)
      have hQj1_nn0 : ∀ᵐ ω ∂μ, (0 : ℝ) ≤ Q (j + 1) ω :=
        Eventually.of_forall fun ω ↦ meanGradNormSq_nonneg fComp (uRead (j + 1) ω)
      change μ[Q j | m_t] ≤ᵐ[μ] μRate • μ[Q (j + 1) | m_t]
      filter_upwards [hp_ce, condExp_smul (1 - η) (Q j) m_t,
        condExp_add hQj1_int (hsumG_int.smul C_step) m_t,
        condExp_smul C_step (∑ r ∈ Finset.Icc (j - D) j, G r) m_t,
        condExp_finsetSum hG_int m_t, eventually_all.mpr hG_each,
        condExp_nonneg (m := m_t) hQj_nn0, condExp_nonneg (m := m_t) hQj1_nn0]
        with ω h1 h2 h3_ce h4_ce h5_ce h6_ce hQj_nn hQj1_nn
      simp only [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul]
        at h1 h2 h3_ce h4_ce h5_ce hQj_nn hQj1_nn ⊢
      rw [h2, h3_ce, h4_ce, h5_ce] at h1
      have hsum_le : ∑ r ∈ Finset.Icc (j - D) j, μ[G r | m_t] ω ≤
          ((μRate ^ (D + 1) - 1) / (μRate - 1)) * μ[Q j | m_t] ω :=
        (Finset.sum_le_sum fun r hr ↦ h6_ce ⟨r, hr⟩).trans ((Finset.sum_mul _ _ _).symm.trans_le
          (mul_le_mul_of_nonneg_right (sum_Icc_pow_sub_le hμ j D) hQj_nn))
      let den := 1 - η - 9 * η * ((D + 1 : ℕ) : ℝ) * L ^ 2 * (μRate ^ (D + 1) - 1) / (μRate - 1)
      have hden_mul : den * μ[Q j | m_t] ω ≤ μ[Q (j + 1) | m_t] ω := by
        have hC_mul := mul_le_mul_of_nonneg_left hsum_le hC_nn
        rw [show den = 1 - η - C_step * ((μRate ^ (D + 1) - 1) / (μRate - 1)) by
          dsimp only [den, C_step]; rw [mul_div_assoc]]; linarith
      have hm := mul_le_mul_of_nonneg_left hden_mul (inv_nonneg.mpr hden.le)
      rw [← mul_assoc, inv_mul_cancel₀ hden.ne', one_mul] at hm
      exact hm.trans (mul_le_mul_of_nonneg_right hstep hQj1_nn)

/-- **Repaired Lemma 1 (full-expectation form)** (`DPSGD_main.tex`, Eqs. `\label{proof_55}` and
`\label{proof_6}`). -/
theorem integral_meanGradNormSq_le (t : ℕ) (m : Fin M) {j : ℕ} (hj : j + 1 ≤ tildeB) :
    ∫ ω, meanGradNormSq fComp
        (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m j ω) ∂μ ≤
      μRate * ∫ ω, meanGradNormSq fComp
        (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m (j + 1) ω) ∂μ := by
  have hce := condExp_meanGradNormSq_le ρ η v₀ h3 h4 h5 h6 hSmoothComp hη hμ hden hstep t m hj
  rw [← integral_condExp (ℱ.le (t * M * tildeB))]
  refine (integral_mono_ae integrable_condExp (integrable_condExp.smul μRate) hce).trans_eq ?_
  simp_rw [Pi.smul_apply, integral_smul, smul_eq_mul, integral_condExp (ℱ.le (t * M * tildeB))]

/-- Iterated geometric bound on $\mathbb{E}[q(\hat u_{t,m,j})]$ for $j \le b \le \tilde B$. -/
theorem integral_meanGradNormSq_le_pow_mul (t : ℕ) (m : Fin M) {j b : ℕ}
    (hjb : j ≤ b) (hb : b ≤ tildeB) :
    ∫ ω, meanGradNormSq fComp
        (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m j ω) ∂μ ≤
      μRate ^ (b - j) * ∫ ω, meanGradNormSq fComp
        (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m b ω) ∂μ := by
  induction b with
  | zero => obtain rfl : j = 0 := Nat.le_zero.mp hjb; simp
  | succ b ih =>
    rcases Nat.of_le_succ hjb with hle | rfl
    · have h1 := ih hle (Nat.le_of_succ_le hb)
      have h2 := integral_meanGradNormSq_le ρ η v₀ h3 h4 h5 h6 hSmoothComp hη hμ hden hstep t m hb
      rw [show b + 1 - j = (b - j) + 1 by omega, pow_succ, mul_assoc]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith) _))
    · simp

/-- Iterated geometric bound $\mathbb{E}\|\nabla f_{i_{t,m,j}}(\hat u_{t,m,j})\|^2 \le
\mu_{\mathrm{rate}}^{b - j} V^2$ for $j < b \le \tilde B$. -/
theorem integral_norm_stochGrad_sq_le_pow_mul_sq (t : ℕ) (m : Fin M) {j b : ℕ}
    (hjb : j < b) (hb : b ≤ tildeB) :
    ∫ ω, ‖gradient (fComp (idx t m j ω))
        (dpsgdWorkerRead fComp ρ η tildeB a τ readMask writeMask idx v₀ t m j ω)‖ ^ 2 ∂μ ≤
      μRate ^ (b - j) * V ^ 2 := by
  rw [← integral_condExp (ℱ.le (dpsgdStepIdx M tildeB t m j)),
    integral_congr_ae (condExp_meanGradNormSq_step ρ η v₀ h3 h4 h5 h6 t m (lt_of_lt_of_le hjb hb))]
  refine (integral_meanGradNormSq_le_pow_mul ρ η v₀ h3 h4 h5 h6 hSmoothComp hη hμ hden hstep
    t m hjb.le hb).trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith) _))
  exact (integral_mono (integrable_meanGradNormSq_workerRead ρ η v₀ h3 h4 h5 h6 t m hb)
    (integrable_const _) fun ω ↦ meanGradNormSq_le_sq h4 _).trans_eq (by simp)

end Lemma1

end ProbabilityBounds

end SharedAssumptions

end GlobalDPSGDBounds

end Papers.arxiv_2210_02882
