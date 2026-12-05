module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludwig Frank,
   "Moment Generating Stirling Numbers and Applications", arXiv:2206.08837,
   https://arxiv.org/abs/2206.08837. Original paper copyright (c) 2022 Ludwig Frank,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import Mathlib.Data.Matrix.Block
public import TauCeti.Probability.Process.MarkovChain

/-!
# Discrete-Time Markov Chains: Passage and Recurrence Time Distributions

Block-partitioned discrete-time Markov chains on $M \oplus \overline{M}$ and the distributions
of their $k$-th passage and recurrence times (Ludwig Frank, *Moment Generating Stirling Numbers
and Applications*, `arXiv:2206.08837`, Section 3, lines 495--565).

## Main declarations

- `blockTransitionMatrix`, `blockTransitionMatrix_def`, `blockMarkovKernel`.
- `visitCountRight`, `visitCountLeft`, `passageRightEvent`, `recurrenceLeftEvent`.
- `passageRightProb`, `recurrenceLeftProb`, `passageLeftProb`, `recurrenceRightProb`.
- `passageRightProb_one`, `recurrenceLeftProb_one_one`, `recurrenceLeftProb_one_of_two_le`,
  `recurrenceLeftProb_one_eq_mul_passageLeftProb`, `passageRightProb_one_of_card_eq_one`,
  `shiftedPhaseType_prob`.

## Source correspondence

Source file: `main.tex`, Section 3 (lines 495--565):

- Eq. `\label{1}` & lines 500--538: `blockTransitionMatrix`, `blockMarkovKernel`,
  `visitCountRight`, `visitCountLeft`, `passageRightEvent`, `recurrenceLeftEvent`,
  `passageRightProb`, `recurrenceLeftProb`, `passageLeftProb`, `recurrenceRightProb`.
- Lemma 3.1 (`\label{lemma1_neu}`, `\label{lemma1a}`--`\label{lemma1d}`, lines 541--550):
  `passageRightProb_one`, `recurrenceLeftProb_one_one`, `recurrenceLeftProb_one_of_two_le`,
  `recurrenceLeftProb_one_eq_mul_passageLeftProb`, `passageRightProb_one_of_card_eq_one`.
- Shifted discrete phase-type distribution (line 557): `shiftedPhaseType_prob`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_08837

open scoped Finset ENNReal NNReal
open MeasureTheory ProbabilityTheory Matrix

/-! ### Block-partitioned discrete-time Markov chain and path events -/

section BlockDefinitions

variable {M M' : Type*}

/-- The block-partitioned transition matrix
$\mathbf{P} = \begin{pmatrix} \mathbf{P}_M & \mathbf{P}_{M\overline{M}} \\
\mathbf{P}_{\overline{M}M} & \mathbf{P}_{\overline{M}} \end{pmatrix}$ on $M \oplus \overline{M}$. -/
def blockTransitionMatrix (P_M : Matrix M M ℝ) (P_MM' : Matrix M M' ℝ)
    (P_M'M : Matrix M' M ℝ) (P_M' : Matrix M' M' ℝ) : Matrix (M ⊕ M') (M ⊕ M') ℝ :=
  Matrix.fromBlocks P_M P_MM' P_M'M P_M'

/-- Unfolding of `blockTransitionMatrix`. -/
theorem blockTransitionMatrix_def (P_M : Matrix M M ℝ) (P_MM' : Matrix M M' ℝ)
    (P_M'M : Matrix M' M ℝ) (P_M' : Matrix M' M' ℝ) :
    blockTransitionMatrix P_M P_MM' P_M'M P_M' = Matrix.fromBlocks P_M P_MM' P_M'M P_M' := rfl

@[simp]
theorem blockTransitionMatrix_inl_inl (P_M : Matrix M M ℝ) (P_MM' : Matrix M M' ℝ)
    (P_M'M : Matrix M' M ℝ) (P_M' : Matrix M' M' ℝ) (i j : M) :
    blockTransitionMatrix P_M P_MM' P_M'M P_M' (Sum.inl i) (Sum.inl j) = P_M i j := rfl

@[simp]
theorem blockTransitionMatrix_inl_inr (P_M : Matrix M M ℝ) (P_MM' : Matrix M M' ℝ)
    (P_M'M : Matrix M' M ℝ) (P_M' : Matrix M' M' ℝ) (i : M) (j : M') :
    blockTransitionMatrix P_M P_MM' P_M'M P_M' (Sum.inl i) (Sum.inr j) = P_MM' i j := rfl

@[simp]
theorem blockTransitionMatrix_inr_inl (P_M : Matrix M M ℝ) (P_MM' : Matrix M M' ℝ)
    (P_M'M : Matrix M' M ℝ) (P_M' : Matrix M' M' ℝ) (i : M') (j : M) :
    blockTransitionMatrix P_M P_MM' P_M'M P_M' (Sum.inr i) (Sum.inl j) = P_M'M i j := rfl

@[simp]
theorem blockTransitionMatrix_inr_inr (P_M : Matrix M M ℝ) (P_MM' : Matrix M M' ℝ)
    (P_M'M : Matrix M' M ℝ) (P_M' : Matrix M' M' ℝ) (i j : M') :
    blockTransitionMatrix P_M P_MM' P_M'M P_M' (Sum.inr i) (Sum.inr j) = P_M' i j := rfl

/-- The Markov kernel on the discrete state space $M \oplus \overline{M}$ induced by a
row-stochastic transition matrix `P`. -/
noncomputable def blockMarkovKernel [Fintype M] [Fintype M'] [MeasurableSpace (M ⊕ M')]
    [MeasurableSingletonClass (M ⊕ M')] (P : Matrix (M ⊕ M') (M ⊕ M') ℝ) :
    Kernel (M ⊕ M') (M ⊕ M') :=
  Kernel.ofFunOfCountable fun x ↦ ∑ y : M ⊕ M', ENNReal.ofReal (P x y) • Measure.dirac y

lemma blockMarkovKernel_apply_singleton [Fintype M] [Fintype M'] [MeasurableSpace (M ⊕ M')]
    [MeasurableSingletonClass (M ⊕ M')] (P : Matrix (M ⊕ M') (M ⊕ M') ℝ)
    (x y : M ⊕ M') :
    blockMarkovKernel P x {y} = ENNReal.ofReal (P x y) := by
  classical
  have h : blockMarkovKernel P x = ∑ z : M ⊕ M', ENNReal.ofReal (P x z) • Measure.dirac z := rfl
  rw [h, sum_apply]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton y),
    Set.indicator_apply, Set.mem_singleton_iff]
  rw [Finset.sum_eq_single y]
  · simp
  · intro b _ hby; simp [hby]
  · intro hy; exact (hy (Finset.mem_univ y)).elim

lemma isMarkovKernel_blockMarkovKernel [Fintype M] [Fintype M'] [MeasurableSpace (M ⊕ M')]
    [MeasurableSingletonClass (M ⊕ M')] {P : Matrix (M ⊕ M') (M ⊕ M') ℝ}
    (hP : IsStochasticMatrix P) : IsMarkovKernel (blockMarkovKernel P) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  have h : blockMarkovKernel P x = ∑ y : M ⊕ M', ENNReal.ofReal (P x y) • Measure.dirac y := rfl
  rw [h, sum_apply]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ hP.nonneg x y), hP.row_sum x, ENNReal.ofReal_one]

/-- Number of visits to $\overline{M}$ during steps $1, \dots, r$ along a trajectory $\omega$. -/
def visitCountRight (ω : ℕ → M ⊕ M') (r : ℕ) : ℕ :=
  #{t ∈ Finset.Icc 1 r | (ω t).isRight}

/-- Unfolding of `visitCountRight`. -/
theorem visitCountRight_def (ω : ℕ → M ⊕ M') (r : ℕ) :
    visitCountRight ω r = #{t ∈ Finset.Icc 1 r | (ω t).isRight} := rfl

/-- Number of visits to $M$ during steps $1, \dots, r$ along a trajectory $\omega$. -/
def visitCountLeft (ω : ℕ → M ⊕ M') (r : ℕ) : ℕ :=
  #{t ∈ Finset.Icc 1 r | (ω t).isLeft}

/-- Unfolding of `visitCountLeft`. -/
theorem visitCountLeft_def (ω : ℕ → M ⊕ M') (r : ℕ) :
    visitCountLeft ω r = #{t ∈ Finset.Icc 1 r | (ω t).isLeft} := rfl

/-- The event $\{\mathcal{N}_k = n,\, X_n = \mathrm{inr}(j)\}$ that the $k$-th visit to
$\overline{M}$ occurs for the first time at step $n$ in state $j \in \overline{M}$. -/
def passageRightEvent (k n : ℕ) (j : M') : Set (ℕ → M ⊕ M') :=
  {ω | 1 ≤ n ∧ visitCountRight ω n = k ∧
    (∀ t ∈ Finset.Ico 1 n, visitCountRight ω t < k) ∧ ω n = Sum.inr j}

/-- Unfolding of `passageRightEvent`. -/
theorem passageRightEvent_def (k n : ℕ) (j : M') :
    passageRightEvent k n j =
      {ω : ℕ → M ⊕ M' | 1 ≤ n ∧ visitCountRight ω n = k ∧
        (∀ t ∈ Finset.Ico 1 n, visitCountRight ω t < k) ∧ ω n = Sum.inr j} := rfl

/-- The event $\{\mathcal{R}_k = n,\, X_n = \mathrm{inl}(j)\}$ that the $k$-th return to $M$
occurs for the first time at step $n$ in state $j \in M$. -/
def recurrenceLeftEvent (k n : ℕ) (j : M) : Set (ℕ → M ⊕ M') :=
  {ω | 1 ≤ n ∧ visitCountLeft ω n = k ∧
    (∀ t ∈ Finset.Ico 1 n, visitCountLeft ω t < k) ∧ ω n = Sum.inl j}

/-- Unfolding of `recurrenceLeftEvent`. -/
theorem recurrenceLeftEvent_def (k n : ℕ) (j : M) :
    recurrenceLeftEvent k n j =
      {ω : ℕ → M ⊕ M' | 1 ≤ n ∧ visitCountLeft ω n = k ∧
        (∀ t ∈ Finset.Ico 1 n, visitCountLeft ω t < k) ∧ ω n = Sum.inl j} := rfl

end BlockDefinitions

section BlockProbabilities

variable {M M' : Type*} [Fintype M] [Fintype M']

/-- Matrix probability $P(\mathcal{N}_k = n)$ for $k \ge 1$ and $n \in \mathbb{N}$ under the
homogeneous discrete-time Markov chain started in $M$. -/
noncomputable def passageRightProb (P : Matrix (M ⊕ M') (M ⊕ M') ℝ)
    (hP : IsStochasticMatrix P) (k n : ℕ) : Matrix M M' ℝ :=
  let _ : MeasurableSpace (M ⊕ M') := ⊤
  have : MeasurableSingletonClass (M ⊕ M') := ⟨fun _ ↦ trivial⟩
  have := isMarkovKernel_blockMarkovKernel hP
  Matrix.of fun i j ↦
    (TauCeti.Probability.markovChainLaw (Measure.dirac (Sum.inl i)) (blockMarkovKernel P)).real
      (passageRightEvent k n j)

/-- Entry formula for `passageRightProb`. -/
theorem passageRightProb_apply (P : Matrix (M ⊕ M') (M ⊕ M') ℝ)
    (hP : IsStochasticMatrix P) (k n : ℕ) (i : M) (j : M') :
    passageRightProb P hP k n i j =
      let _ : MeasurableSpace (M ⊕ M') := ⊤
      have : MeasurableSingletonClass (M ⊕ M') := ⟨fun _ ↦ trivial⟩
      have := isMarkovKernel_blockMarkovKernel hP
      (TauCeti.Probability.markovChainLaw (Measure.dirac (Sum.inl i)) (blockMarkovKernel P)).real
        (passageRightEvent k n j) := rfl

/-- Matrix probability $P(\mathcal{R}_k = n)$ for $k \ge 1$ and $n \in \mathbb{N}$ under the
homogeneous discrete-time Markov chain started in $M$. -/
noncomputable def recurrenceLeftProb (P : Matrix (M ⊕ M') (M ⊕ M') ℝ)
    (hP : IsStochasticMatrix P) (k n : ℕ) : Matrix M M ℝ :=
  let _ : MeasurableSpace (M ⊕ M') := ⊤
  have : MeasurableSingletonClass (M ⊕ M') := ⟨fun _ ↦ trivial⟩
  have := isMarkovKernel_blockMarkovKernel hP
  Matrix.of fun i j ↦
    (TauCeti.Probability.markovChainLaw (Measure.dirac (Sum.inl i)) (blockMarkovKernel P)).real
      (recurrenceLeftEvent k n j)

/-- Entry formula for `recurrenceLeftProb`. -/
theorem recurrenceLeftProb_apply (P : Matrix (M ⊕ M') (M ⊕ M') ℝ)
    (hP : IsStochasticMatrix P) (k n : ℕ) (i j : M) :
    recurrenceLeftProb P hP k n i j =
      let _ : MeasurableSpace (M ⊕ M') := ⊤
      have : MeasurableSingletonClass (M ⊕ M') := ⟨fun _ ↦ trivial⟩
      have := isMarkovKernel_blockMarkovKernel hP
      (TauCeti.Probability.markovChainLaw (Measure.dirac (Sum.inl i)) (blockMarkovKernel P)).real
        (recurrenceLeftEvent k n j) := rfl

/-- Swapped passage-time matrix probability $P(\overline{\mathcal{N}}_k = n)$ obtained by
interchanging $M$ and $\overline{M}$. -/
noncomputable def passageLeftProb (P : Matrix (M ⊕ M') (M ⊕ M') ℝ)
    (hP : IsStochasticMatrix P) (k n : ℕ) : Matrix M' M ℝ :=
  passageRightProb (P.submatrix Sum.swap Sum.swap)
    ⟨fun x y ↦ hP.nonneg _ _, fun x ↦ by
      simpa [Matrix.submatrix_apply, Fintype.sum_sum_type, add_comm] using hP.row_sum (Sum.swap x)⟩
    k n

/-- Unfolding of `passageLeftProb`. -/
theorem passageLeftProb_def (P : Matrix (M ⊕ M') (M ⊕ M') ℝ)
    (hP : IsStochasticMatrix P) (k n : ℕ) :
    passageLeftProb P hP k n =
      passageRightProb (P.submatrix Sum.swap Sum.swap)
        ⟨fun x y ↦ hP.nonneg _ _, fun x ↦ by
          simpa [Matrix.submatrix_apply, Fintype.sum_sum_type, add_comm] using
            hP.row_sum (Sum.swap x)⟩
        k n := rfl

/-- Swapped recurrence-time matrix probability $P(\overline{\mathcal{R}}_k = n)$ obtained by
interchanging $M$ and $\overline{M}$. -/
noncomputable def recurrenceRightProb (P : Matrix (M ⊕ M') (M ⊕ M') ℝ)
    (hP : IsStochasticMatrix P) (k n : ℕ) : Matrix M' M' ℝ :=
  recurrenceLeftProb (P.submatrix Sum.swap Sum.swap)
    ⟨fun x y ↦ hP.nonneg _ _, fun x ↦ by
      simpa [Matrix.submatrix_apply, Fintype.sum_sum_type, add_comm] using hP.row_sum (Sum.swap x)⟩
    k n

/-- Unfolding of `recurrenceRightProb`. -/
theorem recurrenceRightProb_def (P : Matrix (M ⊕ M') (M ⊕ M') ℝ)
    (hP : IsStochasticMatrix P) (k n : ℕ) :
    recurrenceRightProb P hP k n =
      recurrenceLeftProb (P.submatrix Sum.swap Sum.swap)
        ⟨fun x y ↦ hP.nonneg _ _, fun x ↦ by
          simpa [Matrix.submatrix_apply, Fintype.sum_sum_type, add_comm] using
            hP.row_sum (Sum.swap x)⟩
        k n := rfl

lemma passageLeftProb_eq (P_M : Matrix M M ℝ) (P_MM' : Matrix M M' ℝ)
    (P_M'M : Matrix M' M ℝ) (P_M' : Matrix M' M' ℝ)
    (hP : IsStochasticMatrix (blockTransitionMatrix P_M P_MM' P_M'M P_M'))
    (hP' : IsStochasticMatrix (blockTransitionMatrix P_M' P_M'M P_MM' P_M)) (k n : ℕ) :
    passageLeftProb (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP k n =
      passageRightProb (blockTransitionMatrix P_M' P_M'M P_MM' P_M) hP' k n := by
  have hswap : (blockTransitionMatrix P_M P_MM' P_M'M P_M').submatrix Sum.swap Sum.swap =
      blockTransitionMatrix P_M' P_M'M P_MM' P_M :=
    Matrix.fromBlocks_submatrix_sum_swap_sum_swap P_M P_MM' P_M'M P_M'
  unfold passageLeftProb
  generalize_proofs h1
  revert h1
  rw [hswap]
  intro _; rfl

lemma recurrenceRightProb_eq (P_M : Matrix M M ℝ) (P_MM' : Matrix M M' ℝ)
    (P_M'M : Matrix M' M ℝ) (P_M' : Matrix M' M' ℝ)
    (hP : IsStochasticMatrix (blockTransitionMatrix P_M P_MM' P_M'M P_M'))
    (hP' : IsStochasticMatrix (blockTransitionMatrix P_M' P_M'M P_MM' P_M)) (k n : ℕ) :
    recurrenceRightProb (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP k n =
      recurrenceLeftProb (blockTransitionMatrix P_M' P_M'M P_MM' P_M) hP' k n := by
  have hswap : (blockTransitionMatrix P_M P_MM' P_M'M P_M').submatrix Sum.swap Sum.swap =
      blockTransitionMatrix P_M' P_M'M P_MM' P_M :=
    Matrix.fromBlocks_submatrix_sum_swap_sum_swap P_M P_MM' P_M'M P_M'
  unfold recurrenceRightProb
  generalize_proofs h1
  revert h1
  rw [hswap]
  intro _; rfl

@[simp]
theorem passageRightProb_zero (P : Matrix (M ⊕ M') (M ⊕ M') ℝ) (hP : IsStochasticMatrix P)
    (k : ℕ) : passageRightProb P hP k 0 = 0 := by
  ext i j
  simp [passageRightProb, passageRightEvent]

@[simp]
theorem recurrenceLeftProb_zero (P : Matrix (M ⊕ M') (M ⊕ M') ℝ) (hP : IsStochasticMatrix P)
    (k : ℕ) : recurrenceLeftProb P hP k 0 = 0 := by
  ext i j
  simp [recurrenceLeftProb, recurrenceLeftEvent]

lemma markovChainLaw_cylinder_real [MeasurableSpace (M ⊕ M')]
    [MeasurableSingletonClass (M ⊕ M')] (P : Matrix (M ⊕ M') (M ⊕ M') ℝ)
    (hP : IsStochasticMatrix P) [IsMarkovKernel (blockMarkovKernel P)]
    (x₀ : M ⊕ M') (n : ℕ) (S : Finset (Fin (n + 1) → M ⊕ M')) [DecidableEq (M ⊕ M')] :
    (TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (blockMarkovKernel P)).real
        {ω | (fun t : Fin (n + 1) ↦ ω t.1) ∈ S} =
      ∑ w ∈ S, (if w 0 = x₀ then 1 else 0) * ∏ t : Fin n, P (w t.castSucc) (w t.succ) := by
  let proj : (ℕ → M ⊕ M') → (Fin (n + 1) → M ⊕ M') := fun ω t ↦ ω t.1
  have hmeas : Measurable proj := Measurable.of_eval fun t ↦ measurable_pi_apply t.1
  have hpre : {ω | proj ω ∈ S} = proj ⁻¹' (S : Set _) := rfl
  rw [hpre, measureReal_def, ← Measure.map_apply hmeas (Finset.measurableSet S),
    ← sum_measure_singleton]
  have hterm : ∀ w ∈ S,
      (((TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (blockMarkovKernel P)).map proj)
        {w}).toReal =
        (if w 0 = x₀ then 1 else 0) * ∏ t : Fin n, P (w t.castSucc) (w t.succ) := fun w _ ↦ by
    rw [TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton]
    simp only [blockMarkovKernel_apply_singleton P]
    by_cases hw0 : w 0 = x₀
    · simp only [hw0, ↓reduceIte, Measure.dirac_apply_of_mem (Set.mem_singleton x₀), one_mul,
        ENNReal.toReal_prod, ENNReal.toReal_ofReal (hP.nonneg _ _)]
    · simp [hw0, Measure.dirac_apply' _ (measurableSet_singleton _), Ne.symm hw0]
  rw [ENNReal.toReal_sum (fun w _ ↦ measure_ne_top _ _)]
  exact Finset.sum_congr rfl hterm

lemma markovChainLaw_real_inter_start [MeasurableSpace (M ⊕ M')]
    [MeasurableSingletonClass (M ⊕ M')] (P : Matrix (M ⊕ M') (M ⊕ M') ℝ)
    [IsMarkovKernel (blockMarkovKernel P)] (x₀ : M ⊕ M') (E : Set (ℕ → M ⊕ M')) :
    (TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (blockMarkovKernel P)).real E =
      (TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (blockMarkovKernel P)).real
        (E ∩ {ω | ω 0 = x₀}) := by
  have hcompl0 : TauCeti.Probability.markovChainLaw (Measure.dirac x₀)
      (blockMarkovKernel P) {ω | ω 0 = x₀}ᶜ = 0 := by
    have hmeas : MeasurableSet {ω : ℕ → M ⊕ M' | ω 0 = x₀} :=
      measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
    have h0 := TauCeti.Probability.markovChainLaw_map_eval_zero (Measure.dirac x₀)
      (blockMarkovKernel P)
    have h1 : TauCeti.Probability.markovChainLaw (Measure.dirac x₀)
        (blockMarkovKernel P) {ω | ω 0 = x₀} = 1 := by
      have hpre : ({ω : ℕ → M ⊕ M' | ω 0 = x₀} : Set _) = (fun x ↦ x 0) ⁻¹' {x₀} := rfl
      rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton _), h0]
      simp
    have huniv := measure_add_measure_compl
      (μ := TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (blockMarkovKernel P)) hmeas
    rw [measure_univ, h1] at huniv
    by_contra hne
    exact absurd huniv (ne_of_gt (ENNReal.lt_add_right ENNReal.one_ne_top hne))
  have heq : TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (blockMarkovKernel P) E =
      TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (blockMarkovKernel P)
        (E ∩ {ω | ω 0 = x₀}) := by
    apply le_antisymm _ (measure_mono Set.inter_subset_left)
    calc TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (blockMarkovKernel P) E
        = TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (blockMarkovKernel P)
            ((E ∩ {ω | ω 0 = x₀}) ∪ (E \ {ω | ω 0 = x₀})) := by
          rw [Set.inter_union_sdiff]
      _ ≤ TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (blockMarkovKernel P)
            (E ∩ {ω | ω 0 = x₀}) +
          TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (blockMarkovKernel P)
            (E \ {ω | ω 0 = x₀}) := measure_union_le _ _
      _ = TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (blockMarkovKernel P)
            (E ∩ {ω | ω 0 = x₀}) := by
          rw [measure_mono_null (fun _ h ↦ ((Set.mem_sdiff _).mp h).2) hcompl0, add_zero]
  simp only [measureReal_def, heq]

private lemma matrix_pow_mul_apply_eq_sum {M' : Type*} [DecidableEq M] {P_M : Matrix M M ℝ}
    {P_MM' : Matrix M M' ℝ} (m : ℕ) (i : M) (j : M') :
    (P_M ^ m * P_MM') i j =
      ∑ u : Fin m → M,
        (∏ t : Fin m, P_M ((Fin.cons i u : Fin (m + 1) → M) t.castSucc)
          ((Fin.cons i u : Fin (m + 1) → M) t.succ)) *
          P_MM' ((Fin.cons i u : Fin (m + 1) → M) (Fin.last m)) j := by
  induction m generalizing i with
  | zero =>
    have h0 : ∀ u : Fin 0 → M, u = fun _ ↦ i := fun u ↦ funext fun x ↦ x.elim0
    simp [h0]
  | succ m ih =>
    rw [pow_succ', Matrix.mul_assoc, Matrix.mul_apply]
    simp_rw [ih, Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (m + 1) ↦ M) _ _ fun p ↦ ?_
    rcases p with ⟨x, u⟩
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have h0 : (Fin.cons i (Fin.cons x u) : Fin (m + 2) → M) (Fin.castSucc 0) = i := rfl
    have hs : ∀ t : Fin m, (Fin.cons i (Fin.cons x u) : Fin (m + 2) → M) t.succ.castSucc =
        (Fin.cons x u : Fin (m + 1) → M) t.castSucc := fun _ ↦ rfl
    have hlast : (Fin.cons i (Fin.cons x u) : Fin (m + 2) → M) (Fin.last (m + 1)) =
        (Fin.cons x u : Fin (m + 1) → M) (Fin.last m) := rfl
    simp_rw [h0, hs, hlast]
    ring

private lemma passageRightEvent_one_iff {M M' : Type*} (n : ℕ) (hn : 1 ≤ n) (j : M')
    (ω : ℕ → M ⊕ M') :
    ω ∈ passageRightEvent 1 n j ↔
      (∀ t : Fin (n - 1), (ω (t.1 + 1)).isLeft) ∧ ω n = Sum.inr j := by
  simp only [passageRightEvent, visitCountRight, hn, true_and]
  constructor
  · rintro ⟨_, hlt, hlast⟩
    refine ⟨fun t ↦ ?_, hlast⟩
    have ht_mem : t.1 + 1 ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hlt_t := hlt (t.1 + 1) ht_mem
    have hsub : #{s ∈ Finset.Icc 1 (t.1 + 1) | (ω s).isRight} = 0 := by omega
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hsub
    have hmem : t.1 + 1 ∈ Finset.Icc 1 (t.1 + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hnot := hsub hmem
    cases hω : ω (t.1 + 1) <;> simp [hω] at hnot ⊢
  · rintro ⟨hleft, hlast⟩
    have hempty : ∀ m : ℕ, m < n → #{s ∈ Finset.Icc 1 m | (ω s).isRight} = 0 := by
      intro m hmn
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro s hs
      rcases Finset.mem_Icc.mp hs with ⟨hs1, hsm⟩
      have hl := hleft ⟨s - 1, by omega⟩
      rw [(by omega : s - 1 + 1 = s)] at hl
      cases hω : ω s <;> simp [hω] at hl ⊢
    refine ⟨?_, fun t ht ↦ ?_, hlast⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.filter_insert]
      simp [hlast, hempty m (by omega)]
    · rw [hempty t (Finset.mem_Ico.mp ht).2]; omega

/-- Lemma 3.1a: for $n \ge 1$,
$P(\mathcal{N}_1 = n) = \mathbf{P}_M^{n-1} \cdot \mathbf{P}_{M\overline{M}}$. -/
theorem passageRightProb_one [DecidableEq M] (P_M : Matrix M M ℝ) (P_MM' : Matrix M M' ℝ)
    (P_M'M : Matrix M' M ℝ) (P_M' : Matrix M' M' ℝ)
    (hP : IsStochasticMatrix (blockTransitionMatrix P_M P_MM' P_M'M P_M'))
    {n : ℕ} (hn : 1 ≤ n) :
    passageRightProb (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP 1 n =
      P_M ^ (n - 1) * P_MM' := by
  classical
  let : MeasurableSpace (M ⊕ M') := ⊤
  have hsing : MeasurableSingletonClass (M ⊕ M') := ⟨fun _ ↦ trivial⟩
  have hmk : IsMarkovKernel (blockMarkovKernel (blockTransitionMatrix P_M P_MM' P_M'M P_M')) :=
    isMarkovKernel_blockMarkovKernel hP
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  ext i j
  simp only [passageRightProb, Matrix.of_apply]
  let P := blockTransitionMatrix P_M P_MM' P_M'M P_M'
  let S : Finset (Fin (m + 2) → M ⊕ M') := Finset.univ.filter fun w ↦
    w 0 = Sum.inl i ∧ (∀ t : Fin m, (w ⟨t.1 + 1, by omega⟩).isLeft) ∧
      w ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ = Sum.inr j
  have hev : passageRightEvent (M := M) (M' := M') 1 (m + 1) j ∩ {ω | ω 0 = Sum.inl i} =
      {ω | (fun t : Fin (m + 2) ↦ ω t.1) ∈ S} := by
    ext ω
    have hiff := passageRightEvent_one_iff (M := M) (M' := M') (m + 1) (by omega) j ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hiff, S,
      Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [markovChainLaw_real_inter_start P (Sum.inl i), hev,
    markovChainLaw_cylinder_real P hP (Sum.inl i) (m + 1) S,
    show m + 1 - 1 = m from rfl, matrix_pow_mul_apply_eq_sum m i j]
  symm
  let embed : (Fin m → M) → (Fin (m + 2) → M ⊕ M') := fun u t ↦
    Fin.lastCases (Sum.inr j) (fun s ↦ Sum.inl ((Fin.cons i u : Fin (m + 1) → M) s)) t
  refine Finset.sum_nbij' embed
    (fun w t ↦ match w ⟨t.1 + 1, by omega⟩ with | Sum.inl x => x | Sum.inr _ => i)
    ?_ ?_ ?_ ?_ ?_
  · intro u _
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, fun t ↦ ?_, ?_⟩
    · rw [show (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc from rfl]
      dsimp only [embed]; rw [Fin.lastCases_castSucc, Fin.cons_zero]
    · have hcast : (⟨t.1 + 1, by omega⟩ : Fin (m + 2)) = t.succ.castSucc := rfl
      rw [hcast]; dsimp only [embed]; rw [Fin.lastCases_castSucc]; simp
    · rw [show (⟨m + 1, Nat.lt_succ_self (m + 1)⟩ : Fin (m + 2)) = Fin.last (m + 1) from rfl]
      dsimp only [embed]; rw [Fin.lastCases_last]
  · intro _ _; exact Finset.mem_univ _
  · intro u _; ext t
    have hcast : (⟨t.1 + 1, by omega⟩ : Fin (m + 2)) = t.succ.castSucc := rfl
    dsimp only [embed]; rw [hcast, Fin.lastCases_castSucc, Fin.cons_succ]
  · intro w hw
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rcases hw with ⟨hw0, hwleft, hwlast⟩
    ext t
    refine Fin.lastCases ?_ (fun s ↦ ?_) t
    · dsimp only [embed]; rw [Fin.lastCases_last]; exact hwlast.symm
    · dsimp only [embed]; rw [Fin.lastCases_castSucc]
      cases s using Fin.cases with
      | zero => rw [Fin.cons_zero]; exact hw0.symm
      | succ t' =>
        have hl := hwleft t'
        cases hval : w ⟨t'.1 + 1, by omega⟩ with
        | inl x =>
          rw [Fin.cons_succ]
          have hcast : (⟨t'.1 + 1, by omega⟩ : Fin (m + 2)) = t'.succ.castSucc := rfl
          rw [← hcast, hval]
        | inr y => simp [hval] at hl
  · intro u _
    have h0 : embed u 0 = Sum.inl i := by
      dsimp only [embed]
      rw [show (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc from rfl,
        Fin.lastCases_castSucc, Fin.cons_zero]
    simp only [h0, ↓reduceIte, one_mul, Fin.prod_univ_castSucc]
    have hlast_prod : P (embed u (Fin.last m).castSucc) (embed u (Fin.last (m + 1))) =
        P_MM' ((Fin.cons i u : Fin (m + 1) → M) (Fin.last m)) j := by
      dsimp only [embed, P, blockTransitionMatrix]
      rw [Fin.lastCases_castSucc, Fin.lastCases_last, Matrix.fromBlocks_apply₁₂]
    rw [← hlast_prod]
    have hmid : (∏ t : Fin m, P (embed u t.castSucc.castSucc) (embed u t.castSucc.succ)) =
        ∏ t : Fin m, P_M ((Fin.cons i u : Fin (m + 1) → M) t.castSucc)
          ((Fin.cons i u : Fin (m + 1) → M) t.succ) := by
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      have h1 : embed u t.castSucc.castSucc =
          Sum.inl ((Fin.cons i u : Fin (m + 1) → M) t.castSucc) := by
        dsimp only [embed]; rw [Fin.lastCases_castSucc]
      have h2 : embed u t.castSucc.succ =
          Sum.inl ((Fin.cons i u : Fin (m + 1) → M) t.succ) := by
        have hc : t.castSucc.succ = t.succ.castSucc := rfl
        dsimp only [embed]; rw [hc, Fin.lastCases_castSucc]
      rw [h1, h2]
      exact (Matrix.fromBlocks_apply₁₁ P_M P_MM' P_M'M P_M' _ _).symm
    rw [← hmid]
    rfl

/-- Lemma 3.1b (`\label{lemma1da}`, $n = 1$): $P(\mathcal{R}_1 = 1) = \mathbf{P}_M$. -/
theorem recurrenceLeftProb_one_one (P_M : Matrix M M ℝ) (P_MM' : Matrix M M' ℝ)
    (P_M'M : Matrix M' M ℝ) (P_M' : Matrix M' M' ℝ)
    (hP : IsStochasticMatrix (blockTransitionMatrix P_M P_MM' P_M'M P_M')) :
    recurrenceLeftProb (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP 1 1 = P_M := by
  classical
  let : MeasurableSpace (M ⊕ M') := ⊤
  have hsing : MeasurableSingletonClass (M ⊕ M') := ⟨fun _ ↦ trivial⟩
  have hmk : IsMarkovKernel (blockMarkovKernel (blockTransitionMatrix P_M P_MM' P_M'M P_M')) :=
    isMarkovKernel_blockMarkovKernel hP
  ext i j
  simp only [recurrenceLeftProb, Matrix.of_apply]
  let P := blockTransitionMatrix P_M P_MM' P_M'M P_M'
  let S : Finset (Fin 2 → M ⊕ M') := Finset.univ.filter fun w ↦
    w 0 = Sum.inl i ∧ w 1 = Sum.inl j
  have hev : recurrenceLeftEvent (M := M) (M' := M') 1 1 j ∩ {ω | ω 0 = Sum.inl i} =
      {ω | (fun t : Fin 2 ↦ ω t.1) ∈ S} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, recurrenceLeftEvent, visitCountLeft,
      Finset.Icc_self, Finset.Ico_self, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
      le_refl, true_and, S, Finset.mem_filter, Finset.mem_univ]
    constructor
    · rintro ⟨⟨_, h1⟩, h0⟩; exact ⟨h0, h1⟩
    · rintro ⟨h0, h1⟩
      have h1' : ω 1 = Sum.inl j := h1
      refine ⟨⟨?_, h1⟩, h0⟩
      rw [Finset.filter_eq_self.mpr (by simp [h1']), Finset.card_singleton]
  rw [markovChainLaw_real_inter_start P (Sum.inl i), hev,
    markovChainLaw_cylinder_real P hP (Sum.inl i) 1 S]
  let w₀ : Fin 2 → M ⊕ M' := ![Sum.inl i, Sum.inl j]
  have hS : S = {w₀} := by
    ext w
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, funext_iff,
      Fin.forall_fin_two, w₀, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hS, Finset.sum_singleton]
  have hw0 : w₀ 0 = Sum.inl i := rfl
  have hw1 : w₀ 1 = Sum.inl j := rfl
  simp only [hw0, ↓reduceIte, one_mul, Fin.prod_univ_one, Fin.castSucc_zero, Fin.succ_zero_eq_one,
    hw1]
  exact Matrix.fromBlocks_apply₁₁ P_M P_MM' P_M'M P_M' i j

/-- Lemma 3.1b (`\label{lemma1da}`, $n \ge 2$):
$P(\mathcal{R}_1 = n) = \mathbf{P}_{M\overline{M}} \cdot \mathbf{P}_{\overline{M}}^{n-2} \cdot
\mathbf{P}_{\overline{M}M}$. -/
theorem recurrenceLeftProb_one_of_two_le [DecidableEq M'] (P_M : Matrix M M ℝ)
    (P_MM' : Matrix M M' ℝ) (P_M'M : Matrix M' M ℝ) (P_M' : Matrix M' M' ℝ)
    (hP : IsStochasticMatrix (blockTransitionMatrix P_M P_MM' P_M'M P_M'))
    {n : ℕ} (hn : 2 ≤ n) :
    recurrenceLeftProb (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP 1 n =
      P_MM' * P_M' ^ (n - 2) * P_M'M := by
  classical
  let : MeasurableSpace (M ⊕ M') := ⊤
  have hsing : MeasurableSingletonClass (M ⊕ M') := ⟨fun _ ↦ trivial⟩
  have hmk : IsMarkovKernel (blockMarkovKernel (blockTransitionMatrix P_M P_MM' P_M'M P_M')) :=
    isMarkovKernel_blockMarkovKernel hP
  ext i j
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel, recurrenceLeftProb, Matrix.of_apply]
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp_rw [matrix_pow_mul_apply_eq_sum m _ j, Finset.mul_sum]
  rw [Finset.sum_comm]
  let P := blockTransitionMatrix P_M P_MM' P_M'M P_M'
  let S : Finset (Fin (m + 3) → M ⊕ M') := Finset.univ.filter fun w ↦
    w 0 = Sum.inl i ∧ (∀ t : Fin (m + 1), (w ⟨t.1 + 1, by omega⟩).isRight) ∧
      w ⟨m + 2, Nat.lt_succ_self _⟩ = Sum.inl j
  have hev : recurrenceLeftEvent (M := M) (M' := M') 1 (m + 2) j ∩ {ω | ω 0 = Sum.inl i} =
      {ω | (fun t : Fin (m + 3) ↦ ω t.1) ∈ S} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, S, Finset.mem_filter, Finset.mem_univ,
      true_and]
    have hiff := passageRightEvent_one_iff (M := M') (M' := M) (m + 2) (by omega) j
      (fun t ↦ Sum.swap (ω t))
    have hsame : (ω ∈ recurrenceLeftEvent 1 (m + 2) j) ↔
        ((fun t ↦ Sum.swap (ω t)) ∈ passageRightEvent 1 (m + 2) j) := by
      simp only [recurrenceLeftEvent, passageRightEvent, visitCountLeft, visitCountRight]
      refine and_congr_right fun _ ↦ and_congr ?_ (and_congr ?_ ?_)
      · have hfl : {t ∈ Finset.Icc 1 (m + 2) | (ω t).isLeft} =
            {t ∈ Finset.Icc 1 (m + 2) | (Sum.swap (ω t)).isRight} := by
          ext s; simp only [Finset.mem_filter]; cases ω s <;> simp
        rw [hfl]
      · refine forall₂_congr fun t _ ↦ ?_
        have hfl : {s ∈ Finset.Icc 1 t | (ω s).isLeft} =
            {s ∈ Finset.Icc 1 t | (Sum.swap (ω s)).isRight} := by
          ext s; simp only [Finset.mem_filter]; cases ω s <;> simp
        rw [hfl]
      · cases hω : ω (m + 2) <;> simp [hω]
    rw [hsame, hiff]
    constructor
    · rintro ⟨⟨hr, hlast⟩, h0⟩
      refine ⟨h0, fun t ↦ ?_, ?_⟩
      · have hrt := hr t
        cases hω : ω (t.1 + 1) <;> simp [hω] at hrt ⊢
      · cases hω : ω (m + 2) with
        | inl x =>
          simp only [hω, Sum.swap_inl, Sum.inr.injEq] at hlast
          exact congrArg Sum.inl hlast
        | inr y =>
          simp only [hω, Sum.swap_inr, reduceCtorEq] at hlast
    · rintro ⟨h0, hr, hlast⟩
      refine ⟨⟨fun t ↦ ?_, by simp [hlast]⟩, h0⟩
      have hrt := hr t
      cases hω : ω (t.1 + 1) <;> simp [hω] at hrt ⊢
  rw [markovChainLaw_real_inter_start P (Sum.inl i), hev,
    markovChainLaw_cylinder_real P hP (Sum.inl i) (m + 2) S, ← Fintype.sum_prod_type']
  rcases isEmpty_or_nonempty M' with hM' | hM'
  · have hS0 : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have hr0 := hw.2.1 0
      cases h1 : w 1 with
      | inl _ => simp [h1] at hr0
      | inr y => exact hM'.false y
    simp [hS0]
  · symm
    let embed : (Fin m → M') × M' → (Fin (m + 3) → M ⊕ M') := fun p t ↦
      Fin.lastCases (Sum.inl j)
        (Fin.cons (Sum.inl i) (fun r ↦ Sum.inr ((Fin.cons p.2 p.1 : Fin (m + 1) → M') r))) t
    refine Finset.sum_nbij' embed
      (fun w ↦ (fun t : Fin m ↦ match w ⟨t.1 + 2, by omega⟩ with
          | Sum.inr y => y
          | Sum.inl _ => Classical.arbitrary M',
        match w 1 with | Sum.inr y => y | Sum.inl _ => Classical.arbitrary M'))
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨u, y₀⟩ _
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, fun t ↦ ?_, ?_⟩
      · rw [show (0 : Fin (m + 3)) = (0 : Fin (m + 2)).castSucc from rfl]
        dsimp only [embed]; rw [Fin.lastCases_castSucc, Fin.cons_zero]
      · have hcast : (⟨t.1 + 1, by omega⟩ : Fin (m + 3)) = t.succ.castSucc := rfl
        rw [hcast]; dsimp only [embed]; rw [Fin.lastCases_castSucc, Fin.cons_succ]; simp
      · rw [show (⟨m + 2, Nat.lt_succ_self _⟩ : Fin (m + 3)) = Fin.last (m + 2) from rfl]
        dsimp only [embed]; rw [Fin.lastCases_last]
    · intro _ _; exact Finset.mem_univ _
    · rintro ⟨u, y₀⟩ _
      refine Prod.ext (funext fun t ↦ ?_) ?_
      · have hcast : (⟨t.1 + 2, by omega⟩ : Fin (m + 3)) = t.succ.succ.castSucc := rfl
        dsimp only [embed]
        rw [hcast, Fin.lastCases_castSucc, Fin.cons_succ, Fin.cons_succ]
      · have hcast : (1 : Fin (m + 3)) = (0 : Fin (m + 1)).succ.castSucc := rfl
        dsimp only [embed]
        rw [hcast, Fin.lastCases_castSucc, Fin.cons_succ, Fin.cons_zero]
    · intro w hw
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rcases hw with ⟨hw0, hwright, hwlast⟩
      ext t
      refine Fin.lastCases ?_ (fun s ↦ ?_) t
      · dsimp only [embed]; rw [Fin.lastCases_last]; exact hwlast.symm
      · dsimp only [embed]; rw [Fin.lastCases_castSucc]
        cases s using Fin.cases with
        | zero => rw [Fin.cons_zero]; exact hw0.symm
        | succ r =>
          cases r using Fin.cases with
          | zero =>
            have hr0 := hwright 0
            cases h1 : w 1 with
            | inl x => simp [h1] at hr0
            | inr y =>
              rw [Fin.cons_succ, Fin.cons_zero]
              have hcast : (1 : Fin (m + 3)) = ((0 : Fin (m + 1)).succ).castSucc := rfl
              rw [← hcast, h1]
          | succ t' =>
            have hrt := hwright t'.succ
            cases h2 : w ⟨t'.1 + 2, by omega⟩ with
            | inl x => simp [h2] at hrt
            | inr y =>
              rw [Fin.cons_succ, Fin.cons_succ]
              have hcast : (⟨t'.1 + 2, by omega⟩ : Fin (m + 3)) = t'.succ.succ.castSucc := rfl
              rw [← hcast, h2]
    · rintro ⟨u, y₀⟩ _
      have h0 : embed (u, y₀) 0 = Sum.inl i := by
        dsimp only [embed]
        rw [show (0 : Fin (m + 3)) = (0 : Fin (m + 2)).castSucc from rfl,
          Fin.lastCases_castSucc, Fin.cons_zero]
      simp only [h0, ↓reduceIte, one_mul]
      conv_rhs => rw [Fin.prod_univ_succ]
      have h1' : embed (u, y₀) (0 : Fin (m + 2)).succ = Sum.inr y₀ := by
        have h1 : (0 : Fin (m + 2)).succ = (0 : Fin (m + 1)).succ.castSucc := rfl
        dsimp only [embed]
        rw [h1, Fin.lastCases_castSucc, Fin.cons_succ, Fin.cons_zero]
      have hstep0 : P (embed (u, y₀) (Fin.castSucc 0)) (embed (u, y₀) (Fin.succ 0)) =
          P_MM' i y₀ := by
        have h0' : embed (u, y₀) (Fin.castSucc 0) = Sum.inl i := h0
        rw [h0', h1']
        change blockTransitionMatrix P_M P_MM' P_M'M P_M' (Sum.inl i) (Sum.inr y₀) = _
        rw [blockTransitionMatrix, Matrix.fromBlocks_apply₁₂]
      rw [hstep0]
      conv_rhs => rw [Fin.prod_univ_castSucc]
      have hsteplast : P (embed (u, y₀) (Fin.last m).castSucc.succ)
          (embed (u, y₀) (Fin.last (m + 1)).succ) =
            P_M'M ((Fin.cons y₀ u : Fin (m + 1) → M') (Fin.last m)) j := by
        have ha : embed (u, y₀) (Fin.last m).castSucc.succ =
            Sum.inr ((Fin.cons y₀ u : Fin (m + 1) → M') (Fin.last m)) := by
          have h1 : (Fin.last m).castSucc.succ = (Fin.last m : Fin (m + 1)).succ.castSucc := rfl
          dsimp only [embed]
          rw [h1, Fin.lastCases_castSucc, Fin.cons_succ]
        have hb : embed (u, y₀) (Fin.last (m + 1)).succ = Sum.inl j := by
          have h2 : (Fin.last (m + 1)).succ = Fin.last (m + 2) := rfl
          dsimp only [embed]
          rw [h2, Fin.lastCases_last]
        rw [ha, hb]
        change blockTransitionMatrix P_M P_MM' P_M'M P_M' (Sum.inr _) (Sum.inl j) = _
        rw [blockTransitionMatrix, Matrix.fromBlocks_apply₂₁]
      rw [← hsteplast]
      have hmid : (∏ t : Fin m, P (embed (u, y₀) t.castSucc.succ.castSucc)
            (embed (u, y₀) t.castSucc.succ.succ)) =
          ∏ t : Fin m, P_M' ((Fin.cons y₀ u : Fin (m + 1) → M') t.castSucc)
            ((Fin.cons y₀ u : Fin (m + 1) → M') t.succ) := by
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        have h1 : embed (u, y₀) t.castSucc.succ.castSucc =
            Sum.inr ((Fin.cons y₀ u : Fin (m + 1) → M') t.castSucc) := by
          dsimp only [embed]
          rw [Fin.lastCases_castSucc, Fin.cons_succ]
        have h2 : embed (u, y₀) t.castSucc.succ.succ =
            Sum.inr ((Fin.cons y₀ u : Fin (m + 1) → M') t.succ) := by
          have hc : t.castSucc.succ.succ = t.succ.succ.castSucc := rfl
          dsimp only [embed]
          rw [hc, Fin.lastCases_castSucc, Fin.cons_succ]
        rw [h1, h2]
        change blockTransitionMatrix P_M P_MM' P_M'M P_M' (Sum.inr _) (Sum.inr _) = _
        rw [blockTransitionMatrix, Matrix.fromBlocks_apply₂₂]
      rw [← hmid]
      rfl

/-- Lemma 3.1c: for $n \ge 2$,
$P(\mathcal{R}_1 = n) = \mathbf{P}_{M\overline{M}} \cdot P(\overline{\mathcal{N}}_1 = n - 1)$. -/
theorem recurrenceLeftProb_one_eq_mul_passageLeftProb (P_M : Matrix M M ℝ) (P_MM' : Matrix M M' ℝ)
    (P_M'M : Matrix M' M ℝ) (P_M' : Matrix M' M' ℝ)
    (hP : IsStochasticMatrix (blockTransitionMatrix P_M P_MM' P_M'M P_M'))
    {n : ℕ} (hn : 2 ≤ n) :
    recurrenceLeftProb (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP 1 n =
      P_MM' * passageLeftProb (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP 1 (n - 1) := by
  classical
  have hswap : (blockTransitionMatrix P_M P_MM' P_M'M P_M').submatrix Sum.swap Sum.swap =
      blockTransitionMatrix P_M' P_M'M P_MM' P_M :=
    Matrix.fromBlocks_submatrix_sum_swap_sum_swap P_M P_MM' P_M'M P_M'
  have hswap_stoch : IsStochasticMatrix (blockTransitionMatrix P_M' P_M'M P_MM' P_M) :=
    ⟨fun x y ↦ by rw [← hswap]; exact hP.nonneg _ _, fun x ↦ by
      rw [← hswap]
      simpa [Matrix.submatrix_apply, Fintype.sum_sum_type, add_comm] using hP.row_sum (Sum.swap x)⟩
  rw [recurrenceLeftProb_one_of_two_le P_M P_MM' P_M'M P_M' hP hn,
    passageLeftProb_eq P_M P_MM' P_M'M P_M' hP hswap_stoch,
    passageRightProb_one P_M' P_M'M P_MM' P_M hswap_stoch (by omega : 1 ≤ n - 1),
    (by omega : n - 1 - 1 = n - 2), Matrix.mul_assoc]

/-- Lemma 3.1d: if $|\overline{M}| = 1$, then for $n \ge 1$,
$P(\mathcal{N}_1 = n) = \mathbf{P}_M^{n-1} \cdot (\mathbf{I} - \mathbf{P}_M) \cdot
\mathbf{E}_{M\overline{M}}$, where $\mathbf{E}_{M\overline{M}}$ is the all-ones
$M \times \overline{M}$ matrix. -/
theorem passageRightProb_one_of_card_eq_one [DecidableEq M] (P_M : Matrix M M ℝ)
    (P_MM' : Matrix M M' ℝ) (P_M'M : Matrix M' M ℝ) (P_M' : Matrix M' M' ℝ)
    (hP : IsStochasticMatrix (blockTransitionMatrix P_M P_MM' P_M'M P_M'))
    (hcard : Fintype.card M' = 1) {n : ℕ} (hn : 1 ≤ n) :
    passageRightProb (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP 1 n =
      P_M ^ (n - 1) * (1 - P_M) * Matrix.of (fun (_ : M) (_ : M') ↦ (1 : ℝ)) := by
  classical
  rw [passageRightProb_one P_M P_MM' P_M'M P_M' hP hn, Matrix.mul_assoc]
  congr 1
  obtain ⟨y₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card M')
  have huniq : ∀ y : M', y = y₀ := fun y ↦ Fintype.card_le_one_iff.mp (by omega) y y₀
  ext i y
  rw [huniq y]
  have hrow := hP.row_sum (Sum.inl i)
  rw [Fintype.sum_sum_type] at hrow
  simp only [blockTransitionMatrix, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂] at hrow
  have hsum : ∑ y' : M', P_MM' i y' = P_MM' i y₀ :=
    Finset.sum_eq_single y₀ (fun y' _ hy' ↦ (hy' (huniq y')).elim)
      (fun hy' ↦ (hy' (Finset.mem_univ y₀)).elim)
  rw [hsum] at hrow
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, mul_one,
    Finset.sum_sub_distrib, Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  linarith

/-- Shifted discrete phase-type distribution $PH_D(\mathbf{P}_{\overline{M}M}, \mathbf{P}_M)$
(line 557): when $|\overline{M}| = 1$, for all $n \ge 1$,
$P(\overline{\mathcal{R}}_1 = n + 1) = \mathbf{P}_{\overline{M}M} \cdot \mathbf{P}_M^{n-1} \cdot
(\mathbf{I} - \mathbf{P}_M) \cdot \mathbf{E}_{M\overline{M}}$. -/
theorem shiftedPhaseType_prob [DecidableEq M] (P_M : Matrix M M ℝ) (P_MM' : Matrix M M' ℝ)
    (P_M'M : Matrix M' M ℝ) (P_M' : Matrix M' M' ℝ)
    (hP : IsStochasticMatrix (blockTransitionMatrix P_M P_MM' P_M'M P_M'))
    (hcard : Fintype.card M' = 1) {n : ℕ} (hn : 1 ≤ n) :
    recurrenceRightProb (blockTransitionMatrix P_M P_MM' P_M'M P_M') hP 1 (n + 1) =
      P_M'M * P_M ^ (n - 1) * (1 - P_M) * Matrix.of (fun (_ : M) (_ : M') ↦ (1 : ℝ)) := by
  classical
  have hswap : (blockTransitionMatrix P_M P_MM' P_M'M P_M').submatrix Sum.swap Sum.swap =
      blockTransitionMatrix P_M' P_M'M P_MM' P_M :=
    Matrix.fromBlocks_submatrix_sum_swap_sum_swap P_M P_MM' P_M'M P_M'
  have hswap_stoch : IsStochasticMatrix (blockTransitionMatrix P_M' P_M'M P_MM' P_M) :=
    ⟨fun x y ↦ by rw [← hswap]; exact hP.nonneg _ _, fun x ↦ by
      rw [← hswap]
      simpa [Matrix.submatrix_apply, Fintype.sum_sum_type, add_comm] using hP.row_sum (Sum.swap x)⟩
  rw [recurrenceRightProb_eq P_M P_MM' P_M'M P_M' hP hswap_stoch,
    recurrenceLeftProb_one_of_two_le P_M' P_M'M P_MM' P_M hswap_stoch (by omega : 2 ≤ n + 1),
    (by omega : n + 1 - 2 = n - 1)]
  have h2 := passageRightProb_one_of_card_eq_one P_M P_MM' P_M'M P_M' hP hcard (by omega : 1 ≤ 1)
  rw [passageRightProb_one P_M P_MM' P_M'M P_M' hP (by omega : 1 ≤ 1)] at h2
  simp only [Nat.sub_self, pow_zero, Matrix.one_mul] at h2
  rw [h2, ← Matrix.mul_assoc]

end BlockProbabilities

end Papers.arxiv_2206_08837
