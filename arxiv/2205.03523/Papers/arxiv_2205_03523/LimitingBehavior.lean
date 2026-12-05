module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shih Yu Chang, "Random Parametrization Double Tensors Integrals and Their Applications",
arXiv:2205.03523 (v2), https://arxiv.org/abs/2205.03523. Original paper copyright (c) 2022 Shih Yu
Chang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2205_03523.Perturbation

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Limiting Behavior of Random Parametrization Double Tensor Integrals

Formalizes convergence in the $r$-th mean for random square tensors, Markov tail probability
bounds, deterministic and $L^1(\Omega)$ continuity of parametrization double tensor integrals
$T_\psi$ for symbols $\psi \in \Psi_U$, and the repaired derivative-limit theorem under $T_\psi$
(Section 5 of `arXiv:2205.03523v2`), together with an explicit counterexample to the unguarded
finite-support symbol formula in the derivative lemma.

## Main declarations

- `ConvergesInRthMean`, `ConvergesInMean`, `convergesInRthMean_def`, `convergesInMean_def`,
  `convergesInRthMean_one_iff`, `ConvergesInMean.const`, `ConvergesInMean.add`,
  `ConvergesInMean.sub`, `ConvergesInMean.smul`: convergence in the $r$-th mean and in the $1$-st
  mean for sequences of random square tensors.
- `prob_norm_ge_le_of_le_mul`: Markov tail probability estimate for random square tensors bounded
  in spectral norm by a nonnegative integrable majorant.
- `norm_pdti_sub_pdti_le_of_lipschitz`, `opNorm_pdtiCLM_sub_le_of_lipschitz`,
  `lemma6_tendsto_pdti_deterministic`, `lemma6_tendsto_pdtiCLM_deterministic`,
  `lemma6_tendsto_pdti`, `lemma6_tendsto_pdtiCLM`: Lipschitz operator perturbation bounds and
  deterministic / $L^1(\Omega)$ continuity of $T_\psi$ (both pointwise in $\mathcal{X}$ and in
  operator norm $\|T_{\psi,t} - T_{\psi,0}\|$) for symbols $\psi \in \Psi_U$.
- `diffQuotA`, `lemma7_tendsto_pdti_apply`, `lemma7_tendsto_derivative`,
  `lemma7_random_tendsto_pdti_apply`, `lemma7_random_tendsto_in_mean`,
  `erratum_lemma7_finite_support_counterexample`: repaired deterministic and $L^1(\Omega)$
  derivative-limit theorems under $T_\psi$, paired with a scalar $1 \times 1$ counterexample
  refuting the unguarded finite-support specification $\mathrm{supp}(\psi) \subseteq
  \mathrm{Sp}(\mathcal{E}_0) \times \mathrm{Sp}(\mathcal{E}_0)$.

## Source correspondence

- `\label{def:conv in mean}` (Section 5, Definition 1, lines 751–775):
  `ConvergesInRthMean`, `ConvergesInMean`, `convergesInRthMean_one_iff`,
  `ConvergesInMean.add`, `ConvergesInMean.sub`, `ConvergesInMean.smul`.
- `\label{lma:conv of T psi t}` (Section 5, Lemma 6, lines 798–964):
  `norm_pdti_sub_pdti_le_of_lipschitz`, `opNorm_pdtiCLM_sub_le_of_lipschitz`,
  `lemma6_tendsto_pdti_deterministic`, `lemma6_tendsto_pdtiCLM_deterministic`,
  `lemma6_tendsto_pdti`, `lemma6_tendsto_pdtiCLM`.
- `\label{lma:derivative after T psi action}` (Section 5, Lemma 7, lines 968–1055):
  `diffQuotA`, `lemma7_tendsto_pdti_apply`, `lemma7_tendsto_derivative`,
  `lemma7_random_tendsto_pdti_apply`, `lemma7_random_tendsto_in_mean`,
  `erratum_lemma7_finite_support_counterexample`.

## Formalization Notes

- In `\label{def:conv in mean}` (Section 5, Definition 1, Eqs. (43)–(45), lines 756, 762, 768 of
  `arXiv:2205.03523v2`), convergence in the $r$-th mean ($\mathcal{X}_n \xrightarrow{r}
  \mathcal{X}$) is stated with $\mathbb{E}(\|\mathcal{X}_n\|)$, $\mathbb{E}(\|\mathcal{X}\|)$, and
  $\lim_{n \to \infty} \mathbb{E}(\|\mathcal{X}_n - \mathcal{X}\|) = 0$, typographically omitting
  the exponent $r$ (line 775 then restricts all random limits in the paper to $r = 1$, where both
  coincide via `convergesInRthMean_one_iff`). `ConvergesInRthMean` restores the $r$-th power
  $\|\cdot\|^r$ while `ConvergesInMean` formalizes the $r = 1$ notion used throughout Section 5.
- In `\label{lma:derivative after T psi action}` (Section 5, Eq. (60) /
  `\label{eq3:lma:derivative after T psi action}`, lines 1006–1010 of `arXiv:2205.03523v2`), the
  symbol $\psi$ is defined to equal the divided-difference quotient on $\mathrm{Sp}(\mathcal{E}_0)
  \times \mathrm{Sp}(\mathcal{E}_0)$ and $0$ otherwise. However, the proof applies Theorem 2 at
  $t \neq 0$ to obtain $\mathcal{B}_t = T_{\psi, t}(
  \mathcal{A}_t)$, which requires $\psi$ to match the divided-difference quotient on
  $\mathrm{Sp}(\mathcal{E}_t) \times \mathrm{Sp}(\mathcal{E}_0)$ for $t \neq 0$ near $0$. For the
  $1 \times 1$ Hermitian family $\mathcal{E}_t = (1 + t) I$ with $f = \mathrm{id}$, $g = h \equiv
  1$, and $m = n = k = 1$, we have $\mathrm{Sp}(\mathcal{E}_0) = \{1\}$ while $\mathrm{Sp}(
  \mathcal{E}_t) = \{1 + t\}$ for $t \neq 0$, so the truncated symbol $\psi_0$ vanishes identically,
  giving $T_{\psi_0, t}(\mathcal{A}_t) = 0$ for all $t \neq 0$ and $T_{\psi_0}(\mathcal{A}_0) = 0$,
  whereas $\mathcal{A}_t = \mathcal{B}_t = I$ for all $t \neq 0$ and $\mathcal{B}_0 = I \neq 0$
  (`erratum_lemma7_finite_support_counterexample`). Requiring $\psi \in \Psi_U$ to agree with the
  divided-difference quotient on $\mathrm{Sp}(\mathcal{E}_t) \times \mathrm{Sp}(\mathcal{E}_0)$
  for $t$ in a punctured neighborhood of $0$ restores both the deterministic and $L^1(\Omega)$
  derivative limits (`lemma7_tendsto_derivative`, `lemma7_random_tendsto_in_mean`).
-/

public section

open Matrix MeasureTheory Set Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators NNReal Topology

namespace Papers.arxiv_2205_03523

/-! ### Convergence in the $r$-th Mean and Markov Tail Inequality -/

section ConvergenceInMean

variable {N : ℕ} {I : Fin N → ℕ}

/-- A sequence of random square tensors $\mathcal{X}_n$ converges in the $r$-th mean to
$\mathcal{X}_0$ with respect to the spectral norm $\|\cdot\|$ if
$\mathbb{E}(\|\mathcal{X}_n\|^r) < \infty$, $\mathbb{E}(\|\mathcal{X}_0\|^r) < \infty$, and
$\lim_{n \to \infty} \mathbb{E}(\|\mathcal{X}_n - \mathcal{X}_0\|^r) = 0$. -/
@[expose] def ConvergesInRthMean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → SquareTensor N I) (X₀ : Ω → SquareTensor N I) (r : ℝ) : Prop :=
  (∀ n : ℕ, Integrable (fun ω ↦ ‖X n ω‖ ^ r) μ) ∧
    Integrable (fun ω ↦ ‖X₀ ω‖ ^ r) μ ∧
    Tendsto (fun n : ℕ ↦ ∫ ω, ‖X n ω - X₀ ω‖ ^ r ∂μ) atTop (𝓝 0)

lemma convergesInRthMean_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → SquareTensor N I) (X₀ : Ω → SquareTensor N I) (r : ℝ) :
    ConvergesInRthMean μ X X₀ r =
      ((∀ n : ℕ, Integrable (fun ω ↦ ‖X n ω‖ ^ r) μ) ∧
        Integrable (fun ω ↦ ‖X₀ ω‖ ^ r) μ ∧
        Tendsto (fun n : ℕ ↦ ∫ ω, ‖X n ω - X₀ ω‖ ^ r ∂μ) atTop (𝓝 0)) := rfl

/-- A sequence of random square tensors $\mathcal{X}_n$ converges in mean ($1$-st mean) to
$\mathcal{X}_0$ if $\mathbb{E}(\|\mathcal{X}_n\|) < \infty$,
$\mathbb{E}(\|\mathcal{X}_0\|) < \infty$, and
$\lim_{n \to \infty} \mathbb{E}(\|\mathcal{X}_n - \mathcal{X}_0\|) = 0$. -/
@[expose] def ConvergesInMean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → SquareTensor N I) (X₀ : Ω → SquareTensor N I) : Prop :=
  (∀ n : ℕ, Integrable (fun ω ↦ ‖X n ω‖) μ) ∧
    Integrable (fun ω ↦ ‖X₀ ω‖) μ ∧
    Tendsto (fun n : ℕ ↦ ∫ ω, ‖X n ω - X₀ ω‖ ∂μ) atTop (𝓝 0)

lemma convergesInMean_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → SquareTensor N I) (X₀ : Ω → SquareTensor N I) :
    ConvergesInMean μ X X₀ =
      ((∀ n : ℕ, Integrable (fun ω ↦ ‖X n ω‖) μ) ∧
        Integrable (fun ω ↦ ‖X₀ ω‖) μ ∧
        Tendsto (fun n : ℕ ↦ ∫ ω, ‖X n ω - X₀ ω‖ ∂μ) atTop (𝓝 0)) := rfl

/-- Convergence in the $1$-st mean coincides with `ConvergesInMean`. -/
@[simp, grind =]
theorem convergesInRthMean_one_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → SquareTensor N I) (X₀ : Ω → SquareTensor N I) :
    ConvergesInRthMean μ X X₀ 1 ↔ ConvergesInMean μ X X₀ := by
  simp [convergesInRthMean_def, convergesInMean_def]

lemma ConvergesInMean.integrable_norm_seq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → SquareTensor N I} {X₀ : Ω → SquareTensor N I}
    (h : ConvergesInMean μ X X₀) (n : ℕ) :
    Integrable (fun ω ↦ ‖X n ω‖) μ := h.1 n

lemma ConvergesInMean.integrable_norm_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → SquareTensor N I} {X₀ : Ω → SquareTensor N I}
    (h : ConvergesInMean μ X X₀) :
    Integrable (fun ω ↦ ‖X₀ ω‖) μ := h.2.1

lemma ConvergesInMean.tendsto_integral_norm_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → SquareTensor N I} {X₀ : Ω → SquareTensor N I}
    (h : ConvergesInMean μ X X₀) :
    Tendsto (fun n : ℕ ↦ ∫ ω, ‖X n ω - X₀ ω‖ ∂μ) atTop (𝓝 0) := h.2.2

/-- A constant sequence of random square tensors with integrable norm converges in mean to
itself. -/
theorem ConvergesInMean.const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X₀ : Ω → SquareTensor N I) (hX₀ : Integrable (fun ω ↦ ‖X₀ ω‖) μ) :
    ConvergesInMean μ (fun _ ↦ X₀) X₀ := by
  refine ⟨fun _ ↦ hX₀, hX₀, ?_⟩
  simp

/-- Sum of two sequences of random square tensors converging in mean converges in mean to the sum
of their limits. -/
theorem ConvergesInMean.add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → SquareTensor N I} {X₀ Y₀ : Ω → SquareTensor N I}
    (hX : ConvergesInMean μ X X₀) (hY : ConvergesInMean μ Y Y₀)
    (hXm : ∀ n : ℕ, AEStronglyMeasurable (X n) μ) (hX₀m : AEStronglyMeasurable X₀ μ)
    (hYm : ∀ n : ℕ, AEStronglyMeasurable (Y n) μ) (hY₀m : AEStronglyMeasurable Y₀ μ) :
    ConvergesInMean μ (fun n ω ↦ X n ω + Y n ω) (fun ω ↦ X₀ ω + Y₀ ω) := by
  refine ⟨fun n ↦ ((hX.1 n).add (hY.1 n)).mono' ((hXm n).add (hYm n)).norm
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_add_le _ _), ?_, ?_⟩
  · refine (hX.2.1.add hY.2.1).mono' (hX₀m.add hY₀m).norm (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_add_le _ _
  · refine squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using hX.2.2.add hY.2.2)
    have hXsub : Integrable (fun ω ↦ ‖X n ω - X₀ ω‖) μ :=
      ((hX.1 n).add hX.2.1).mono' ((hXm n).sub hX₀m).norm
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_sub_le _ _)
    have hYsub : Integrable (fun ω ↦ ‖Y n ω - Y₀ ω‖) μ :=
      ((hY.1 n).add hY.2.1).mono' ((hYm n).sub hY₀m).norm
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_sub_le _ _)
    have hsum : Integrable (fun ω ↦ ‖(X n ω + Y n ω) - (X₀ ω + Y₀ ω)‖) μ :=
      (hXsub.add hYsub).mono' (((hXm n).add (hYm n)).sub (hX₀m.add hY₀m)).norm
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _), add_sub_add_comm]; exact norm_add_le _ _)
    calc ∫ ω, ‖(X n ω + Y n ω) - (X₀ ω + Y₀ ω)‖ ∂μ
        ≤ ∫ ω, (‖X n ω - X₀ ω‖ + ‖Y n ω - Y₀ ω‖) ∂μ := by
          refine integral_mono hsum (hXsub.add hYsub) fun ω ↦ ?_
          rw [add_sub_add_comm]; exact norm_add_le _ _
      _ = (∫ ω, ‖X n ω - X₀ ω‖ ∂μ) + ∫ ω, ‖Y n ω - Y₀ ω‖ ∂μ := integral_add hXsub hYsub

/-- Difference of two sequences of random square tensors converging in mean converges in mean to
the difference of their limits. -/
theorem ConvergesInMean.sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → SquareTensor N I} {X₀ Y₀ : Ω → SquareTensor N I}
    (hX : ConvergesInMean μ X X₀) (hY : ConvergesInMean μ Y Y₀)
    (hXm : ∀ n : ℕ, AEStronglyMeasurable (X n) μ) (hX₀m : AEStronglyMeasurable X₀ μ)
    (hYm : ∀ n : ℕ, AEStronglyMeasurable (Y n) μ) (hY₀m : AEStronglyMeasurable Y₀ μ) :
    ConvergesInMean μ (fun n ω ↦ X n ω - Y n ω) (fun ω ↦ X₀ ω - Y₀ ω) := by
  have hnegY : ConvergesInMean μ (fun n ω ↦ -Y n ω) (fun ω ↦ -Y₀ ω) := by
    refine ⟨fun n ↦ by simpa using hY.1 n, by simpa using hY.2.1, ?_⟩
    have hrew : (fun n : ℕ ↦ ∫ ω, ‖-Y n ω - -Y₀ ω‖ ∂μ) =
        fun n : ℕ ↦ ∫ ω, ‖Y n ω - Y₀ ω‖ ∂μ := by
      ext n; congr 1; ext ω; rw [neg_sub_neg, norm_sub_rev]
    rw [hrew]; exact hY.2.2
  simpa [sub_eq_add_neg] using
    hX.add hnegY hXm hX₀m (fun n ↦ (hYm n).neg) hY₀m.neg

/-- Scalar multiple of a sequence of random square tensors converging in mean converges in mean to
the scalar multiple of its limit. -/
theorem ConvergesInMean.smul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (c : ℂ) {X : ℕ → Ω → SquareTensor N I} {X₀ : Ω → SquareTensor N I}
    (hX : ConvergesInMean μ X X₀) :
    ConvergesInMean μ (fun n ω ↦ c • X n ω) (fun ω ↦ c • X₀ ω) := by
  refine ⟨fun n ↦ by simpa [norm_smul] using (hX.1 n).const_mul ‖c‖,
    by simpa [norm_smul] using hX.2.1.const_mul ‖c‖, ?_⟩
  have hrew : (fun n : ℕ ↦ ∫ ω, ‖c • X n ω - c • X₀ ω‖ ∂μ) =
      fun n : ℕ ↦ ‖c‖ * ∫ ω, ‖X n ω - X₀ ω‖ ∂μ := by
    ext n; simp_rw [← smul_sub, norm_smul, integral_const_mul]
  rw [hrew]; simpa using hX.2.2.const_mul ‖c‖

/-- Markov tail probability bound for random square tensors: if `‖Y ω‖ ≤ C * Z ω` pointwise with
`Integrable Z P`, then for every `θ > 0`,
`P.real {ω | θ ≤ ‖Y ω‖} ≤ (C / θ) * ∫ ω, Z ω ∂P`. -/
theorem prob_norm_ge_le_of_le_mul {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Y : Ω → SquareTensor N I} {Z : Ω → ℝ} {C θ : ℝ}
    (hθ : 0 < θ) (hYm : AEStronglyMeasurable Y P) (hZ_int : Integrable Z P)
    (hbound : ∀ ω : Ω, ‖Y ω‖ ≤ C * Z ω) :
    P.real {ω : Ω | θ ≤ ‖Y ω‖} ≤ (C / θ) * ∫ ω, Z ω ∂P := by
  have hY_int : Integrable (fun ω ↦ ‖Y ω‖) P :=
    (hZ_int.const_mul C).mono' hYm.norm (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hbound ω)
  have hmarkov : θ * P.real {ω : Ω | θ ≤ ‖Y ω‖} ≤ ∫ ω, ‖Y ω‖ ∂P :=
    MeasureTheory.mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω ↦ norm_nonneg (Y ω)) hY_int θ
  have hint_le : ∫ ω, ‖Y ω‖ ∂P ≤ C * ∫ ω, Z ω ∂P :=
    (integral_mono hY_int (hZ_int.const_mul C) hbound).trans_eq (integral_const_mul C Z)
  rw [div_mul_eq_mul_div, le_div_iff₀' hθ]
  exact hmarkov.trans hint_le

end ConvergenceInMean

/-! ### Continuity of $T_\psi$ on $\Psi_U$ (Lemma 6) -/

section ContinuityOnPsiU

variable {N : ℕ} {I : Fin N → ℕ}

private lemma dimProd_cast_le_sq (N : ℕ) (I : Fin N → ℕ) :
    (dimProd N I : ℝ) ≤ (dimProd N I : ℝ) ^ 2 := by
  have hnat : dimProd N I ≤ dimProd N I ^ 2 := by
    simpa [sq] using Nat.le_mul_self (dimProd N I)
  exact_mod_cast hnat

private lemma norm_pdti_sub_pdti_le_of_psi_approx {ψ ψ_ε : ℝ × ℝ → ℂ}
    {EA EA₀ EB EB₀ : SquareTensor N I}
    (hEA : EA.IsHermitian) (hEA₀ : EA₀.IsHermitian)
    (hEB : EB.IsHermitian) (hEB₀ : EB₀.IsHermitian)
    (hdiff : MemPsi (ψ - ψ_ε)) (X : SquareTensor N I) :
    ‖pdti hEA hEB ψ X - pdti hEA₀ hEB₀ ψ X‖ ≤
      2 * (dimProd N I : ℝ) ^ 2 * psiNorm (ψ - ψ_ε) * ‖X‖ +
        ‖pdti hEA hEB ψ_ε X - pdti hEA₀ hEB₀ ψ_ε X‖ := by
  have hsplit : pdti hEA hEB ψ X - pdti hEA₀ hEB₀ ψ X =
      pdti hEA hEB (ψ - ψ_ε) X +
        (pdti hEA hEB ψ_ε X - pdti hEA₀ hEB₀ ψ_ε X) -
        pdti hEA₀ hEB₀ (ψ - ψ_ε) X := by
    rw [pdti_sub_left, pdti_sub_left]; abel
  have h1 : ‖pdti hEA hEB (ψ - ψ_ε) X‖ ≤
      (dimProd N I : ℝ) ^ 2 * psiNorm (ψ - ψ_ε) * ‖X‖ :=
    lemma2_norm_pdti_le hEA hEB hdiff X
  have h2 : ‖pdti hEA₀ hEB₀ (ψ - ψ_ε) X‖ ≤
      (dimProd N I : ℝ) ^ 2 * psiNorm (ψ - ψ_ε) * ‖X‖ :=
    lemma2_norm_pdti_le hEA₀ hEB₀ hdiff X
  calc ‖pdti hEA hEB ψ X - pdti hEA₀ hEB₀ ψ X‖
      ≤ ‖pdti hEA hEB (ψ - ψ_ε) X + (pdti hEA hEB ψ_ε X - pdti hEA₀ hEB₀ ψ_ε X)‖ +
          ‖pdti hEA₀ hEB₀ (ψ - ψ_ε) X‖ := by rw [hsplit]; exact norm_sub_le _ _
    _ ≤ (‖pdti hEA hEB (ψ - ψ_ε) X‖ + ‖pdti hEA hEB ψ_ε X - pdti hEA₀ hEB₀ ψ_ε X‖) +
          ‖pdti hEA₀ hEB₀ (ψ - ψ_ε) X‖ :=
        add_le_add_left (norm_add_le _ _) _
    _ ≤ 2 * (dimProd N I : ℝ) ^ 2 * psiNorm (ψ - ψ_ε) * ‖X‖ +
          ‖pdti hEA hEB ψ_ε X - pdti hEA₀ hEB₀ ψ_ε X‖ := by linarith

/-- Lipschitz operator perturbation estimate for a symbol $\psi_\varepsilon$ admitting a finite
measure factorization with uniformly bounded, uniformly $K$-Lipschitz factors. -/
theorem norm_pdti_sub_pdti_le_of_lipschitz {α : Type} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {gA gB : α → ℝ → ℂ} {ψ_ε : ℝ × ℝ → ℂ}
    (hrep : IsPsiRep μ gA gB ψ_ε) {M : ℝ} (hM : 0 ≤ M)
    (hgA_sup : ∀ σ : α, funcSupNorm (gA σ) ≤ M)
    (hgB_sup : ∀ σ : α, funcSupNorm (gB σ) ≤ M)
    {K : ℝ≥0} (hgA_lip : ∀ σ : α, LipschitzWith K (gA σ))
    (hgB_lip : ∀ σ : α, LipschitzWith K (gB σ))
    {EA EA₀ EB EB₀ : SquareTensor N I}
    (hEA : EA.IsHermitian) (hEA₀ : EA₀.IsHermitian)
    (hEB : EB.IsHermitian) (hEB₀ : EB₀.IsHermitian)
    (X : SquareTensor N I) :
    ‖pdti hEA hEB ψ_ε X - pdti hEA₀ hEB₀ ψ_ε X‖ ≤
      μ.real Set.univ * ((dimProd N I : ℝ) ^ 2 * (K : ℝ) * M * ‖X‖) *
        (‖EA - EA₀‖ + ‖EB - EB₀‖) := by
  have hint1 := integrable_pdtiRep_integrand hEA hEB hrep X
  have hint0 := integrable_pdtiRep_integrand hEA₀ hEB₀ hrep X
  obtain ⟨_, hbA, hbB, -⟩ := isPsiRep_iff.mp hrep
  rw [← pdtiRep_eq_pdti hEA hEB hrep X, ← pdtiRep_eq_pdti hEA₀ hEB₀ hrep X,
    pdtiRep_def, pdtiRep_def, ← integral_sub hint1 hint0]
  have hpt : ∀ σ : α,
      ‖einsteinProd (einsteinProd (spectralFunSum hEA (gA σ)) X) (spectralFunSum hEB (gB σ)) -
        einsteinProd (einsteinProd (spectralFunSum hEA₀ (gA σ)) X)
          (spectralFunSum hEB₀ (gB σ))‖ ≤
        ((dimProd N I : ℝ) ^ 2 * (K : ℝ) * M * ‖X‖) * (‖EA - EA₀‖ + ‖EB - EB₀‖) := by
    intro σ
    have htele :
        einsteinProd (einsteinProd (spectralFunSum hEA (gA σ)) X) (spectralFunSum hEB (gB σ)) -
          einsteinProd (einsteinProd (spectralFunSum hEA₀ (gA σ)) X)
            (spectralFunSum hEB₀ (gB σ)) =
          einsteinProd (einsteinProd (spectralFunSum hEA (gA σ) - spectralFunSum hEA₀ (gA σ)) X)
            (spectralFunSum hEB (gB σ)) +
          einsteinProd (einsteinProd (spectralFunSum hEA₀ (gA σ)) X)
            (spectralFunSum hEB (gB σ) - spectralFunSum hEB₀ (gB σ)) := by
      rw [sub_einsteinProd, sub_einsteinProd, einsteinProd_sub]; abel
    have hA_diff : ‖spectralFunSum hEA (gA σ) - spectralFunSum hEA₀ (gA σ)‖ ≤
        (dimProd N I : ℝ) * (K : ℝ) * ‖EA - EA₀‖ :=
      norm_spectralFunSum_sub_le hEA hEA₀ (hgA_lip σ)
    have hB_diff : ‖spectralFunSum hEB (gB σ) - spectralFunSum hEB₀ (gB σ)‖ ≤
        (dimProd N I : ℝ) * (K : ℝ) * ‖EB - EB₀‖ :=
      norm_spectralFunSum_sub_le hEB hEB₀ (hgB_lip σ)
    have hA₀_bnd : ‖spectralFunSum hEA₀ (gA σ)‖ ≤ M :=
      norm_spectralFunSum_le hEA₀ hM fun i ↦
        (norm_apply_le_funcSupNorm (hbA σ) _).trans (hgA_sup σ)
    have hB_bnd : ‖spectralFunSum hEB (gB σ)‖ ≤ M :=
      norm_spectralFunSum_le hEB hM fun j ↦
        (norm_apply_le_funcSupNorm (hbB σ) _).trans (hgB_sup σ)
    have hd_sq : (dimProd N I : ℝ) ≤ (dimProd N I : ℝ) ^ 2 := dimProd_cast_le_sq N I
    have hterm1 :
        ‖einsteinProd (einsteinProd (spectralFunSum hEA (gA σ) - spectralFunSum hEA₀ (gA σ)) X)
          (spectralFunSum hEB (gB σ))‖ ≤
          ((dimProd N I : ℝ) ^ 2 * (K : ℝ) * M * ‖X‖) * ‖EA - EA₀‖ := by
      calc ‖einsteinProd (einsteinProd (spectralFunSum hEA (gA σ) - spectralFunSum hEA₀ (gA σ)) X)
              (spectralFunSum hEB (gB σ))‖
          ≤ (‖spectralFunSum hEA (gA σ) - spectralFunSum hEA₀ (gA σ)‖ * ‖X‖) *
              ‖spectralFunSum hEB (gB σ)‖ :=
            (norm_einsteinProd_le _ _).trans
              (mul_le_mul_of_nonneg_right (norm_einsteinProd_le _ _) (norm_nonneg _))
        _ ≤ (((dimProd N I : ℝ) * (K : ℝ) * ‖EA - EA₀‖) * ‖X‖) * M :=
            mul_le_mul (mul_le_mul_of_nonneg_right hA_diff (norm_nonneg _)) hB_bnd (norm_nonneg _)
              (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (NNReal.coe_nonneg _))
                (norm_nonneg _)) (norm_nonneg _))
        _ = ((dimProd N I : ℝ) * (K : ℝ) * M * ‖X‖) * ‖EA - EA₀‖ := by ring
        _ ≤ ((dimProd N I : ℝ) ^ 2 * (K : ℝ) * M * ‖X‖) * ‖EA - EA₀‖ := by
            gcongr
    have hterm2 :
        ‖einsteinProd (einsteinProd (spectralFunSum hEA₀ (gA σ)) X)
          (spectralFunSum hEB (gB σ) - spectralFunSum hEB₀ (gB σ))‖ ≤
          ((dimProd N I : ℝ) ^ 2 * (K : ℝ) * M * ‖X‖) * ‖EB - EB₀‖ := by
      calc ‖einsteinProd (einsteinProd (spectralFunSum hEA₀ (gA σ)) X)
              (spectralFunSum hEB (gB σ) - spectralFunSum hEB₀ (gB σ))‖
          ≤ (‖spectralFunSum hEA₀ (gA σ)‖ * ‖X‖) *
              ‖spectralFunSum hEB (gB σ) - spectralFunSum hEB₀ (gB σ)‖ :=
            (norm_einsteinProd_le _ _).trans
              (mul_le_mul_of_nonneg_right (norm_einsteinProd_le _ _) (norm_nonneg _))
        _ ≤ (M * ‖X‖) * ((dimProd N I : ℝ) * (K : ℝ) * ‖EB - EB₀‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hA₀_bnd (norm_nonneg _)) hB_diff (norm_nonneg _)
              (mul_nonneg hM (norm_nonneg _))
        _ = ((dimProd N I : ℝ) * (K : ℝ) * M * ‖X‖) * ‖EB - EB₀‖ := by ring
        _ ≤ ((dimProd N I : ℝ) ^ 2 * (K : ℝ) * M * ‖X‖) * ‖EB - EB₀‖ := by
            gcongr
    rw [htele, mul_add]
    exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
  exact (norm_integral_le_of_norm_le_const (Eventually.of_forall hpt)).trans_eq
    (by rw [mul_comm _ (μ.real Set.univ)]; ring)

/-- Deterministic continuity of $T_\psi$ under Hermitian perturbations (Lemma 6, deterministic
case): if $\psi \in \Psi_U$, $\lim_{t \to 0} \|\mathcal{E}_{A,t} - \mathcal{E}_{A,0}\| = 0$,
and $\lim_{t \to 0} \|\mathcal{E}_{B,t} - \mathcal{E}_{B,0}\| = 0$, then
$\lim_{t \to 0} \|T_{\psi,t}(\mathcal{X}) - T_{\psi,0}(\mathcal{X})\| = 0$. -/
theorem lemma6_tendsto_pdti_deterministic {ψ : ℝ × ℝ → ℂ} (hψ : MemPsiU ψ)
    {EA EB : ℝ → SquareTensor N I}
    (hEA : ∀ t : ℝ, (EA t).IsHermitian) (hEB : ∀ t : ℝ, (EB t).IsHermitian)
    (htA : Tendsto (fun t : ℝ ↦ ‖EA t - EA 0‖) (𝓝 0) (𝓝 0))
    (htB : Tendsto (fun t : ℝ ↦ ‖EB t - EB 0‖) (𝓝 0) (𝓝 0))
    (X : SquareTensor N I) :
    Tendsto (fun t : ℝ ↦ ‖pdti (hEA t) (hEB t) ψ X - pdti (hEA 0) (hEB 0) ψ X‖)
      (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let d : ℝ := (dimProd N I : ℝ) ^ 2
  have hd : 0 ≤ d := sq_nonneg _
  let η : ℝ := ε / (3 * (d * ‖X‖ + 1))
  have hη : 0 < η := by positivity
  obtain ⟨α, mα, μ, gA, gB, ψ_ε, K, M, hfin, hrep, ⟨hM, hgA_sup, hgB_sup⟩,
    ⟨hgA_lip, hgB_lip⟩, ⟨hdiff_mem, hdiff_norm⟩⟩ :=
    exists_lipschitz_rep_approx_of_memPsiU hψ hη
  let Clip : ℝ := μ.real Set.univ * (d * (K : ℝ) * M * ‖X‖)
  have hClip : 0 ≤ Clip := by positivity
  have ht_sum : Tendsto (fun t : ℝ ↦ Clip * (‖EA t - EA 0‖ + ‖EB t - EB 0‖)) (𝓝 0) (𝓝 0) := by
    simpa using (htA.add htB).const_mul Clip
  filter_upwards [(Metric.tendsto_nhds.mp ht_sum) (ε / 3) (by linarith)] with t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have happrox : 2 * d * psiNorm (ψ - ψ_ε) * ‖X‖ ≤ 2 * ε / 3 := by
    have h1 : 2 * d * psiNorm (ψ - ψ_ε) * ‖X‖ ≤ (2 * (d * ‖X‖ + 1)) * η := by
      calc 2 * d * psiNorm (ψ - ψ_ε) * ‖X‖
          = (2 * d * ‖X‖) * psiNorm (ψ - ψ_ε) := by ring
        _ ≤ (2 * (d * ‖X‖ + 1)) * η :=
            mul_le_mul (by linarith [mul_nonneg hd (norm_nonneg X)]) hdiff_norm.le
              (psiNorm_nonneg _) (by positivity)
    have h2 : (2 * (d * ‖X‖ + 1)) * η = 2 * ε / 3 := by
      dsimp [η]; field_simp [(by positivity : 0 < d * ‖X‖ + 1).ne']
    exact h1.trans_eq h2
  have hlip := norm_pdti_sub_pdti_le_of_lipschitz hrep hM hgA_sup hgB_sup hgA_lip hgB_lip
    (hEA t) (hEA 0) (hEB t) (hEB 0) X
  have htot := norm_pdti_sub_pdti_le_of_psi_approx (hEA t) (hEA 0) (hEB t) (hEB 0) hdiff_mem X
  dsimp [d, Clip] at happrox htot ht
  linarith

/-- Continuity in the $1$-st mean of random parametrization double tensor integrals (Lemma 6):
if $\psi \in \Psi_U$ and two families of random Hermitian tensors $\mathcal{E}_{A,t},
\mathcal{E}_{B,t}$ satisfy $\lim_{t \to 0} \mathbb{E}(\|\mathcal{E}_{A,t} - \mathcal{E}_{A,0}\|)
= 0$ and $\lim_{t \to 0} \mathbb{E}(\|\mathcal{E}_{B,t} - \mathcal{E}_{B,0}\|) = 0$ over a
finite measure space $(\Omega, P)$, then
$\lim_{t \to 0} \mathbb{E}(\|T_{\psi,t}(\mathcal{X}) - T_{\psi,0}(\mathcal{X})\|) = 0$. -/
theorem lemma6_tendsto_pdti {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {ψ : ℝ × ℝ → ℂ} (hψ : MemPsiU ψ)
    {EA EB : ℝ → Ω → SquareTensor N I}
    (hEA : ∀ t : ℝ, ∀ ω : Ω, (EA t ω).IsHermitian)
    (hEB : ∀ t : ℝ, ∀ ω : Ω, (EB t ω).IsHermitian)
    (X : SquareTensor N I)
    (hpdti_meas : ∀ᶠ t : ℝ in 𝓝 0,
      AEStronglyMeasurable (fun ω ↦ pdti (hEA t ω) (hEB t ω) ψ X) P)
    (hintA : ∀ᶠ t : ℝ in 𝓝 0, Integrable (fun ω ↦ ‖EA t ω - EA 0 ω‖) P)
    (hintB : ∀ᶠ t : ℝ in 𝓝 0, Integrable (fun ω ↦ ‖EB t ω - EB 0 ω‖) P)
    (htA : Tendsto (fun t : ℝ ↦ ∫ ω, ‖EA t ω - EA 0 ω‖ ∂P) (𝓝 0) (𝓝 0))
    (htB : Tendsto (fun t : ℝ ↦ ∫ ω, ‖EB t ω - EB 0 ω‖ ∂P) (𝓝 0) (𝓝 0)) :
    Tendsto (fun t : ℝ ↦
      ∫ ω, ‖pdti (hEA t ω) (hEB t ω) ψ X - pdti (hEA 0 ω) (hEB 0 ω) ψ X‖ ∂P)
      (𝓝 0) (𝓝 0) := by
  by_cases hP0 : P.real Set.univ = 0
  · have hP_univ : P Set.univ = 0 := by
      rw [Measure.real_def, ENNReal.toReal_eq_zero_iff] at hP0
      exact hP0.resolve_right (measure_ne_top P Set.univ)
    have hP_zero : P = 0 := Measure.measure_univ_eq_zero.mp hP_univ
    simp [hP_zero]
  · have hP_pos : 0 < P.real Set.univ :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hP0)
    rw [Metric.tendsto_nhds]
    intro ε hε
    let d : ℝ := (dimProd N I : ℝ) ^ 2
    have hd : 0 ≤ d := sq_nonneg _
    let η : ℝ := ε / (3 * P.real Set.univ * (d * ‖X‖ + 1))
    have hη : 0 < η := by positivity
    obtain ⟨α, mα, μ, gA, gB, ψ_ε, K, M, hfin, hrep, ⟨hM, hgA_sup, hgB_sup⟩,
      ⟨hgA_lip, hgB_lip⟩, ⟨hdiff_mem, hdiff_norm⟩⟩ :=
      exists_lipschitz_rep_approx_of_memPsiU hψ hη
    let Clip : ℝ := μ.real Set.univ * (d * (K : ℝ) * M * ‖X‖)
    have hClip : 0 ≤ Clip := by positivity
    have ht_sum : Tendsto
        (fun t : ℝ ↦ Clip * ((∫ ω, ‖EA t ω - EA 0 ω‖ ∂P) + ∫ ω, ‖EB t ω - EB 0 ω‖ ∂P))
        (𝓝 0) (𝓝 0) := by
      simpa using (htA.add htB).const_mul Clip
    have h0_meas : AEStronglyMeasurable (fun ω ↦ pdti (hEA 0 ω) (hEB 0 ω) ψ X) P :=
      hpdti_meas.self_of_nhds
    filter_upwards [hpdti_meas, hintA, hintB,
      (Metric.tendsto_nhds.mp ht_sum) (ε / 3) (by linarith)] with t ht_meas hA_int hB_int ht
    have hClip_nn : 0 ≤ Clip * ((∫ ω, ‖EA t ω - EA 0 ω‖ ∂P) + ∫ ω, ‖EB t ω - EB 0 ω‖ ∂P) :=
      mul_nonneg hClip (add_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
        (integral_nonneg fun _ ↦ norm_nonneg _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hClip_nn] at ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    let φ : Ω → ℝ := fun ω ↦ ‖pdti (hEA t ω) (hEB t ω) ψ X - pdti (hEA 0 ω) (hEB 0 ω) ψ X‖
    have hφ_int : Integrable φ P := by
      refine (integrable_const (2 * d * psiNorm ψ * ‖X‖)).mono' (ht_meas.sub h0_meas).norm
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      have hb1 := lemma2_norm_pdti_le (hEA t ω) (hEB t ω) hψ.memPsi X
      have hb0 := lemma2_norm_pdti_le (hEA 0 ω) (hEB 0 ω) hψ.memPsi X
      calc ‖pdti (hEA t ω) (hEB t ω) ψ X - pdti (hEA 0 ω) (hEB 0 ω) ψ X‖
          ≤ ‖pdti (hEA t ω) (hEB t ω) ψ X‖ + ‖pdti (hEA 0 ω) (hEB 0 ω) ψ X‖ := norm_sub_le _ _
        _ ≤ 2 * d * psiNorm ψ * ‖X‖ := by dsimp [d]; linarith
    let maj : Ω → ℝ := fun ω ↦
      (2 * d * η * ‖X‖) + Clip * (‖EA t ω - EA 0 ω‖ + ‖EB t ω - EB 0 ω‖)
    have hmaj_int : Integrable maj P :=
      (integrable_const _).add ((hA_int.add hB_int).const_mul Clip)
    have hpt_le : ∀ ω : Ω, φ ω ≤ maj ω := fun ω ↦ by
      have h1 := norm_pdti_sub_pdti_le_of_psi_approx (hEA t ω) (hEA 0 ω) (hEB t ω) (hEB 0 ω)
        hdiff_mem X
      have h2 := norm_pdti_sub_pdti_le_of_lipschitz hrep hM hgA_sup hgB_sup hgA_lip hgB_lip
        (hEA t ω) (hEA 0 ω) (hEB t ω) (hEB 0 ω) X
      have h3 : 2 * d * psiNorm (ψ - ψ_ε) * ‖X‖ ≤ 2 * d * η * ‖X‖ := by
        have hle : psiNorm (ψ - ψ_ε) ≤ η := hdiff_norm.le
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hle (by positivity)) (norm_nonneg X)
      dsimp [φ, maj, d, Clip] at h1 h2 h3 ⊢
      linarith
    have hint_le : ∫ ω, φ ω ∂P ≤
        P.real Set.univ * (2 * d * η * ‖X‖) +
          Clip * ((∫ ω, ‖EA t ω - EA 0 ω‖ ∂P) + ∫ ω, ‖EB t ω - EB 0 ω‖ ∂P) := by
      calc ∫ ω, φ ω ∂P ≤ ∫ ω, maj ω ∂P := integral_mono hφ_int hmaj_int hpt_le
        _ = (∫ _ : Ω, (2 * d * η * ‖X‖) ∂P) +
              ∫ ω, Clip * (‖EA t ω - EA 0 ω‖ + ‖EB t ω - EB 0 ω‖) ∂P :=
            integral_add (integrable_const _) ((hA_int.add hB_int).const_mul Clip)
        _ = P.real Set.univ * (2 * d * η * ‖X‖) +
              Clip * ((∫ ω, ‖EA t ω - EA 0 ω‖ ∂P) + ∫ ω, ‖EB t ω - EB 0 ω‖ ∂P) := by
            rw [integral_const, smul_eq_mul, integral_const_mul, integral_add hA_int hB_int]
    have hfirst_le : P.real Set.univ * (2 * d * η * ‖X‖) ≤ 2 * ε / 3 := by
      have h1 : P.real Set.univ * (2 * d * η * ‖X‖) ≤
          (2 * P.real Set.univ * (d * ‖X‖ + 1)) * η := by
        calc P.real Set.univ * (2 * d * η * ‖X‖)
            = (2 * P.real Set.univ * (d * ‖X‖)) * η := by ring
          _ ≤ (2 * P.real Set.univ * (d * ‖X‖ + 1)) * η :=
              mul_le_mul_of_nonneg_right (by nlinarith) hη.le
      have h2 : (2 * P.real Set.univ * (d * ‖X‖ + 1)) * η = 2 * ε / 3 := by
        dsimp [η]; field_simp [hP_pos.ne', (by positivity : 0 < d * ‖X‖ + 1).ne']
      exact h1.trans_eq h2
    dsimp [d, Clip] at hint_le hfirst_le ht
    linarith

private lemma opNorm_pdtiCLM_sub_le_of_psi_approx {ψ ψ_ε : ℝ × ℝ → ℂ}
    {EA EA₀ EB EB₀ : SquareTensor N I}
    (hEA : EA.IsHermitian) (hEA₀ : EA₀.IsHermitian)
    (hEB : EB.IsHermitian) (hEB₀ : EB₀.IsHermitian)
    (hdiff : MemPsi (ψ - ψ_ε)) :
    ‖pdtiCLM hEA hEB ψ - pdtiCLM hEA₀ hEB₀ ψ‖ ≤
      2 * (dimProd N I : ℝ) ^ 2 * psiNorm (ψ - ψ_ε) +
        ‖pdtiCLM hEA hEB ψ_ε - pdtiCLM hEA₀ hEB₀ ψ_ε‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (add_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (psiNorm_nonneg _))
      (norm_nonneg _)) fun X ↦ ?_
  rw [sub_apply, pdtiCLM_apply, pdtiCLM_apply, add_mul]
  refine (norm_pdti_sub_pdti_le_of_psi_approx hEA hEA₀ hEB hEB₀ hdiff X).trans ?_
  gcongr
  simpa [sub_apply] using
    (pdtiCLM hEA hEB ψ_ε - pdtiCLM hEA₀ hEB₀ ψ_ε).le_opNorm X

/-- Continuous-linear-map operator-norm Lipschitz perturbation estimate for `pdtiCLM` under a
finite-measure uniformly bounded, uniformly $K$-Lipschitz factorization. -/
theorem opNorm_pdtiCLM_sub_le_of_lipschitz {α : Type} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {gA gB : α → ℝ → ℂ} {ψ_ε : ℝ × ℝ → ℂ}
    (hrep : IsPsiRep μ gA gB ψ_ε) {M : ℝ} (hM : 0 ≤ M)
    (hgA_sup : ∀ σ : α, funcSupNorm (gA σ) ≤ M)
    (hgB_sup : ∀ σ : α, funcSupNorm (gB σ) ≤ M)
    {K : ℝ≥0} (hgA_lip : ∀ σ : α, LipschitzWith K (gA σ))
    (hgB_lip : ∀ σ : α, LipschitzWith K (gB σ))
    {EA EA₀ EB EB₀ : SquareTensor N I}
    (hEA : EA.IsHermitian) (hEA₀ : EA₀.IsHermitian)
    (hEB : EB.IsHermitian) (hEB₀ : EB₀.IsHermitian) :
    ‖pdtiCLM hEA hEB ψ_ε - pdtiCLM hEA₀ hEB₀ ψ_ε‖ ≤
      μ.real Set.univ * ((dimProd N I : ℝ) ^ 2 * (K : ℝ) * M) *
        (‖EA - EA₀‖ + ‖EB - EB₀‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun X ↦ ?_
  rw [sub_apply, pdtiCLM_apply, pdtiCLM_apply]
  exact (norm_pdti_sub_pdti_le_of_lipschitz hrep hM hgA_sup hgB_sup hgA_lip hgB_lip
    hEA hEA₀ hEB hEB₀ X).trans_eq (by ring)

/-- Deterministic operator-norm continuity of $T_\psi$ (`pdtiCLM`) under Hermitian perturbations
(Lemma 6, operator-norm deterministic form): for $\psi \in \Psi_U$,
$\lim_{t \to 0} \|T_{\psi,t} - T_{\psi,0}\| = 0$. -/
theorem lemma6_tendsto_pdtiCLM_deterministic {ψ : ℝ × ℝ → ℂ} (hψ : MemPsiU ψ)
    {EA EB : ℝ → SquareTensor N I}
    (hEA : ∀ t : ℝ, (EA t).IsHermitian) (hEB : ∀ t : ℝ, (EB t).IsHermitian)
    (htA : Tendsto (fun t : ℝ ↦ ‖EA t - EA 0‖) (𝓝 0) (𝓝 0))
    (htB : Tendsto (fun t : ℝ ↦ ‖EB t - EB 0‖) (𝓝 0) (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ ‖pdtiCLM (hEA t) (hEB t) ψ - pdtiCLM (hEA 0) (hEB 0) ψ‖)
      (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let d : ℝ := (dimProd N I : ℝ) ^ 2
  have hd : 0 ≤ d := sq_nonneg _
  let η : ℝ := ε / (3 * (d + 1))
  have hη : 0 < η := by positivity
  obtain ⟨α, mα, μ, gA, gB, ψ_ε, K, M, hfin, hrep, ⟨hM, hgA_sup, hgB_sup⟩,
    ⟨hgA_lip, hgB_lip⟩, ⟨hdiff_mem, hdiff_norm⟩⟩ :=
    exists_lipschitz_rep_approx_of_memPsiU hψ hη
  let Clip : ℝ := μ.real Set.univ * (d * (K : ℝ) * M)
  have ht_sum : Tendsto (fun t : ℝ ↦ Clip * (‖EA t - EA 0‖ + ‖EB t - EB 0‖)) (𝓝 0) (𝓝 0) := by
    simpa using (htA.add htB).const_mul Clip
  filter_upwards [(Metric.tendsto_nhds.mp ht_sum) (ε / 3) (by linarith)] with t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have happrox : 2 * d * psiNorm (ψ - ψ_ε) ≤ 2 * ε / 3 := by
    calc 2 * d * psiNorm (ψ - ψ_ε)
        ≤ (2 * (d + 1)) * η :=
          mul_le_mul (by linarith) hdiff_norm.le (psiNorm_nonneg _) (by positivity)
      _ = 2 * ε / 3 := by dsimp [η]; field_simp [(by positivity : 0 < d + 1).ne']
  have hlip := opNorm_pdtiCLM_sub_le_of_lipschitz hrep hM hgA_sup hgB_sup hgA_lip hgB_lip
    (hEA t) (hEA 0) (hEB t) (hEB 0)
  have htot := opNorm_pdtiCLM_sub_le_of_psi_approx (hEA t) (hEA 0) (hEB t) (hEB 0) hdiff_mem
  dsimp [d, Clip] at happrox htot ht
  linarith

/-- Continuity in the $1$-st mean in operator norm of random parametrization double tensor
integrals (Lemma 6, `paraDTI_v2.tex:815`): if $\psi \in \Psi_U$ and
$\lim_{t \to 0} \mathbb{E}(\|\mathcal{E}_{A,t} - \mathcal{E}_{A,0}\|) = 0$,
$\lim_{t \to 0} \mathbb{E}(\|\mathcal{E}_{B,t} - \mathcal{E}_{B,0}\|) = 0$ over a finite measure
space $(\Omega, P)$, then $\lim_{t \to 0} \mathbb{E}(\|T_{\psi,t} - T_{\psi,0}\|) = 0$. -/
theorem lemma6_tendsto_pdtiCLM {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {ψ : ℝ × ℝ → ℂ} (hψ : MemPsiU ψ)
    {EA EB : ℝ → Ω → SquareTensor N I}
    (hEA : ∀ t : ℝ, ∀ ω : Ω, (EA t ω).IsHermitian)
    (hEB : ∀ t : ℝ, ∀ ω : Ω, (EB t ω).IsHermitian)
    (hpdti_meas : ∀ᶠ t : ℝ in 𝓝 0,
      AEStronglyMeasurable (fun ω ↦ pdtiCLM (hEA t ω) (hEB t ω) ψ) P)
    (hintA : ∀ᶠ t : ℝ in 𝓝 0, Integrable (fun ω ↦ ‖EA t ω - EA 0 ω‖) P)
    (hintB : ∀ᶠ t : ℝ in 𝓝 0, Integrable (fun ω ↦ ‖EB t ω - EB 0 ω‖) P)
    (htA : Tendsto (fun t : ℝ ↦ ∫ ω, ‖EA t ω - EA 0 ω‖ ∂P) (𝓝 0) (𝓝 0))
    (htB : Tendsto (fun t : ℝ ↦ ∫ ω, ‖EB t ω - EB 0 ω‖ ∂P) (𝓝 0) (𝓝 0)) :
    Tendsto (fun t : ℝ ↦
      ∫ ω, ‖pdtiCLM (hEA t ω) (hEB t ω) ψ - pdtiCLM (hEA 0 ω) (hEB 0 ω) ψ‖ ∂P)
      (𝓝 0) (𝓝 0) := by
  by_cases hP0 : P.real Set.univ = 0
  · have hP_univ : P Set.univ = 0 := by
      rw [Measure.real_def, ENNReal.toReal_eq_zero_iff] at hP0
      exact hP0.resolve_right (measure_ne_top P Set.univ)
    simp [Measure.measure_univ_eq_zero.mp hP_univ]
  · have hP_pos : 0 < P.real Set.univ := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hP0)
    rw [Metric.tendsto_nhds]
    intro ε hε
    let d : ℝ := (dimProd N I : ℝ) ^ 2
    have hd : 0 ≤ d := sq_nonneg _
    let η : ℝ := ε / (3 * P.real Set.univ * (d + 1))
    have hη : 0 < η := by positivity
    obtain ⟨α, mα, μ, gA, gB, ψ_ε, K, M, hfin, hrep, ⟨hM, hgA_sup, hgB_sup⟩,
      ⟨hgA_lip, hgB_lip⟩, ⟨hdiff_mem, hdiff_norm⟩⟩ :=
      exists_lipschitz_rep_approx_of_memPsiU hψ hη
    let Clip : ℝ := μ.real Set.univ * (d * (K : ℝ) * M)
    have hClip : 0 ≤ Clip := by positivity
    have ht_sum : Tendsto
        (fun t : ℝ ↦ Clip * ((∫ ω, ‖EA t ω - EA 0 ω‖ ∂P) + ∫ ω, ‖EB t ω - EB 0 ω‖ ∂P))
        (𝓝 0) (𝓝 0) := by
      simpa using (htA.add htB).const_mul Clip
    have h0_meas : AEStronglyMeasurable (fun ω ↦ pdtiCLM (hEA 0 ω) (hEB 0 ω) ψ) P :=
      hpdti_meas.self_of_nhds
    filter_upwards [hpdti_meas, hintA, hintB,
      (Metric.tendsto_nhds.mp ht_sum) (ε / 3) (by linarith)] with t ht_meas hA_int hB_int ht
    have hClip_nn : 0 ≤ Clip * ((∫ ω, ‖EA t ω - EA 0 ω‖ ∂P) + ∫ ω, ‖EB t ω - EB 0 ω‖ ∂P) :=
      mul_nonneg hClip (add_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
        (integral_nonneg fun _ ↦ norm_nonneg _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hClip_nn] at ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    let φ : Ω → ℝ := fun ω ↦ ‖pdtiCLM (hEA t ω) (hEB t ω) ψ - pdtiCLM (hEA 0 ω) (hEB 0 ω) ψ‖
    have hφ_int : Integrable φ P := by
      refine (integrable_const (2 * d * psiNorm ψ)).mono' (ht_meas.sub h0_meas).norm
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      have hb1 := lemma2_opNorm_pdtiCLM_le (hEA t ω) (hEB t ω) hψ.memPsi
      have hb0 := lemma2_opNorm_pdtiCLM_le (hEA 0 ω) (hEB 0 ω) hψ.memPsi
      calc ‖pdtiCLM (hEA t ω) (hEB t ω) ψ - pdtiCLM (hEA 0 ω) (hEB 0 ω) ψ‖
          ≤ ‖pdtiCLM (hEA t ω) (hEB t ω) ψ‖ + ‖pdtiCLM (hEA 0 ω) (hEB 0 ω) ψ‖ := norm_sub_le _ _
        _ ≤ 2 * d * psiNorm ψ := by dsimp [d]; linarith
    let maj : Ω → ℝ := fun ω ↦ (2 * d * η) + Clip * (‖EA t ω - EA 0 ω‖ + ‖EB t ω - EB 0 ω‖)
    have hmaj_int : Integrable maj P :=
      (integrable_const _).add ((hA_int.add hB_int).const_mul Clip)
    have hpt_le : ∀ ω : Ω, φ ω ≤ maj ω := fun ω ↦ by
      have h1 := opNorm_pdtiCLM_sub_le_of_psi_approx (hEA t ω) (hEA 0 ω) (hEB t ω) (hEB 0 ω)
        hdiff_mem
      have h2 := opNorm_pdtiCLM_sub_le_of_lipschitz hrep hM hgA_sup hgB_sup hgA_lip hgB_lip
        (hEA t ω) (hEA 0 ω) (hEB t ω) (hEB 0 ω)
      have h3 : 2 * d * psiNorm (ψ - ψ_ε) ≤ 2 * d * η :=
        mul_le_mul_of_nonneg_left hdiff_norm.le (by positivity)
      dsimp [φ, maj, d, Clip] at h1 h2 h3 ⊢
      linarith
    have hint_le : ∫ ω, φ ω ∂P ≤
        P.real Set.univ * (2 * d * η) +
          Clip * ((∫ ω, ‖EA t ω - EA 0 ω‖ ∂P) + ∫ ω, ‖EB t ω - EB 0 ω‖ ∂P) := by
      calc ∫ ω, φ ω ∂P ≤ ∫ ω, maj ω ∂P := integral_mono hφ_int hmaj_int hpt_le
        _ = (∫ _ : Ω, (2 * d * η) ∂P) +
              ∫ ω, Clip * (‖EA t ω - EA 0 ω‖ + ‖EB t ω - EB 0 ω‖) ∂P :=
            integral_add (integrable_const _) ((hA_int.add hB_int).const_mul Clip)
        _ = P.real Set.univ * (2 * d * η) +
              Clip * ((∫ ω, ‖EA t ω - EA 0 ω‖ ∂P) + ∫ ω, ‖EB t ω - EB 0 ω‖ ∂P) := by
            rw [integral_const, smul_eq_mul, integral_const_mul, integral_add hA_int hB_int]
    have hfirst_le : P.real Set.univ * (2 * d * η) ≤ 2 * ε / 3 := by
      calc P.real Set.univ * (2 * d * η)
          ≤ (2 * P.real Set.univ * (d + 1)) * η := by nlinarith
        _ = 2 * ε / 3 := by
            dsimp [η]; field_simp [hP_pos.ne', (by positivity : 0 < d + 1).ne']
    dsimp [d, Clip] at hint_le hfirst_le ht
    linarith

end ContinuityOnPsiU

/-! ### Derivative Tensor Limit Under $T_\psi$ and Counterexample (Lemma 7) -/

section DerivativeLimit

variable {N : ℕ} {I : Fin N → ℕ}

/-- Scaled functional-calculus difference quotient
$\mathcal{A}_t = g(\mathcal{E}_t^m) \star_N \frac{f(\mathcal{E}_t^k) - f(\mathcal{E}_0^k)}{t^k}
\star_N g(\mathcal{E}_0^m)$ appearing in the derivative relation under $T_\psi$. -/
@[expose] noncomputable def diffQuotA (E : ℝ → SquareTensor N I) (g f : ℝ → ℝ) (m k : ℕ) (t : ℝ) :
    SquareTensor N I :=
  einsteinProd (einsteinProd (cfc g (E t ^ m))
    ((1 / ((t : ℂ) ^ k)) • (cfc f (E t ^ k) - cfc f (E 0 ^ k))))
    (cfc g (E 0 ^ m))

lemma diffQuotA_def (E : ℝ → SquareTensor N I) (g f : ℝ → ℝ) (m k : ℕ) (t : ℝ) :
    diffQuotA E g f m k t =
      einsteinProd (einsteinProd (cfc g (E t ^ m))
        ((1 / ((t : ℂ) ^ k)) • (cfc f (E t ^ k) - cfc f (E 0 ^ k))))
        (cfc g (E 0 ^ m)) := rfl

private lemma diffQuotA_id_eq {E : ℝ → SquareTensor N I} {t : ℝ}
    (hE_t : (E t).IsHermitian) (hE_0 : (E 0).IsHermitian)
    (g : ℝ → ℝ) (m k : ℕ) :
    diffQuotA E g id m k t =
      einsteinProd (einsteinProd (cfc g (E t ^ m))
        ((1 / ((t : ℂ) ^ k)) • (E t ^ k - E 0 ^ k)))
        (cfc g (E 0 ^ m)) := by
  have hid_t : cfc (id : ℝ → ℝ) (E t ^ k) = E t ^ k := by
    rw [← spectralFunSum_comp_natPow_eq_cfc hE_t id k]
    simpa [Complex.ofReal_pow] using spectralFunSum_natPow hE_t k
  have hid_0 : cfc (id : ℝ → ℝ) (E 0 ^ k) = E 0 ^ k := by
    rw [← spectralFunSum_comp_natPow_eq_cfc hE_0 id k]
    simpa [Complex.ofReal_pow] using spectralFunSum_natPow hE_0 k
  rw [diffQuotA_def, hid_t, hid_0]

private lemma diffQuotA_eq_pdti {E : ℝ → SquareTensor N I} {t : ℝ}
    (hE_t : (E t).IsHermitian) (hE_0 : (E 0).IsHermitian)
    {f g h : ℝ → ℝ} {m n k : ℕ} {ψ : ℝ × ℝ → ℂ}
    (hg_t : ∀ x ∈ spectrum ℝ (E t), g (x ^ m) ≠ 0)
    (hg_0 : ∀ y ∈ spectrum ℝ (E 0), g (y ^ m) ≠ 0)
    (hψ : ∀ x ∈ spectrum ℝ (E t), ∀ y ∈ spectrum ℝ (E 0), x ^ k ≠ y ^ k →
      ψ (x, y) = ((h (x ^ n) / g (x ^ m)) *
        ((f (x ^ k) - f (y ^ k)) / (x ^ k - y ^ k)) *
        (h (y ^ n) / g (y ^ m)) : ℂ)) :
    diffQuotA E h f n k t = pdti hE_t hE_0 ψ (diffQuotA E g id m k t) := by
  let c : ℂ := 1 / ((t : ℂ) ^ k)
  have hpert := thm2_perturbation_of_eqOn_ne hE_t hE_0 hg_t hg_0 hψ (c • (1 : SquareTensor N I))
  have hlhs :
      einsteinProd (einsteinProd (cfc h (E t ^ n))
        (einsteinProd (cfc f (E t ^ k)) (c • (1 : SquareTensor N I)) -
          einsteinProd (c • (1 : SquareTensor N I)) (cfc f (E 0 ^ k))))
        (cfc h (E 0 ^ n)) = diffQuotA E h f n k t := by
    rw [einsteinProd_smul, einsteinProd_one, smul_einsteinProd, one_einsteinProd, ← smul_sub,
      diffQuotA_def]
  have hrhs :
      einsteinProd (einsteinProd (cfc g (E t ^ m))
        (einsteinProd (E t ^ k) (c • (1 : SquareTensor N I)) -
          einsteinProd (c • (1 : SquareTensor N I)) (E 0 ^ k)))
        (cfc g (E 0 ^ m)) = diffQuotA E g id m k t := by
    rw [einsteinProd_smul, einsteinProd_one, smul_einsteinProd, one_einsteinProd, ← smul_sub,
      diffQuotA_id_eq hE_t hE_0]
  rwa [hlhs, hrhs] at hpert

/-- Continuity of $T_{\psi, t}(\mathcal{A}_t)$ as $t \to 0$ when $\psi \in \Psi_U$,
$\mathcal{E}_t \to \mathcal{E}_0$, and $\mathcal{A}_t \to \mathcal{A}_0$ in spectral norm. -/
theorem lemma7_tendsto_pdti_apply {ψ : ℝ × ℝ → ℂ} (hψ : MemPsiU ψ)
    {E : ℝ → SquareTensor N I} (hE : ∀ t : ℝ, (E t).IsHermitian)
    (htE : Tendsto (fun t : ℝ ↦ ‖E t - E 0‖) (𝓝 0) (𝓝 0))
    {A_t : ℝ → SquareTensor N I} {A₀ : SquareTensor N I}
    (htA : Tendsto (fun t : ℝ ↦ ‖A_t t - A₀‖) (𝓝 0) (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ ‖pdti (hE t) (hE 0) ψ (A_t t) - pdti (hE 0) (hE 0) ψ A₀‖)
      (𝓝 0) (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ ‖pdti (hE t) (hE 0) ψ (A_t t - A₀)‖) (𝓝 0) (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun t ↦ lemma2_norm_pdti_le (hE t) (hE 0) hψ.memPsi (A_t t - A₀)) ?_
    simpa using htA.const_mul ((dimProd N I : ℝ) ^ 2 * psiNorm ψ)
  have h2 : Tendsto (fun t : ℝ ↦ ‖pdti (hE t) (hE 0) ψ A₀ - pdti (hE 0) (hE 0) ψ A₀‖)
      (𝓝 0) (𝓝 0) :=
    lemma6_tendsto_pdti_deterministic hψ hE (fun _ ↦ hE 0) htE (by simp) A₀
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) (by simpa using h1.add h2)
  have hsplit : pdti (hE t) (hE 0) ψ (A_t t) - pdti (hE 0) (hE 0) ψ A₀ =
      pdti (hE t) (hE 0) ψ (A_t t - A₀) +
        (pdti (hE t) (hE 0) ψ A₀ - pdti (hE 0) (hE 0) ψ A₀) := by
    rw [pdti_sub_right]; abel
  rw [hsplit]
  exact norm_add_le _ _

/-- Repaired deterministic derivative limit under $T_\psi$ (Lemma 7): if $\psi \in \Psi_U$
agrees with the divided-difference quotient
$(h(x^n)/g(x^m)) ((f(x^k) - f(y^k))/(x^k - y^k)) (h(y^n)/g(y^m))$ on off-diagonal spectral pairs
$(x, y) \in \mathrm{Sp}(\mathcal{E}_t) \times \mathrm{Sp}(\mathcal{E}_0)$ for $t$ in a punctured
neighborhood of $0$, and if $\mathcal{A}_t = g(\mathcal{E}_t^m) \star_N t^{-k}(\mathcal{E}_t^k -
\mathcal{E}_0^k) \star_N g(\mathcal{E}_0^m) \to \mathcal{A}_0$ as $t \to 0$, then
$\mathcal{B}_t = h(\mathcal{E}_t^n) \star_N t^{-k}(f(\mathcal{E}_t^k) - f(\mathcal{E}_0^k))
\star_N h(\mathcal{E}_0^n)$ converges to $T_\psi(\mathcal{A}_0)$ as $t \to 0$. -/
theorem lemma7_tendsto_derivative {ψ : ℝ × ℝ → ℂ} (hψ : MemPsiU ψ)
    {E : ℝ → SquareTensor N I} (hE : ∀ t : ℝ, (E t).IsHermitian)
    (htE : Tendsto (fun t : ℝ ↦ ‖E t - E 0‖) (𝓝 0) (𝓝 0))
    {f g h : ℝ → ℝ} {m n k : ℕ}
    (hg_0 : ∀ y ∈ spectrum ℝ (E 0), g (y ^ m) ≠ 0)
    (hg_t : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ x ∈ spectrum ℝ (E t), g (x ^ m) ≠ 0)
    (hψ_eq : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ x ∈ spectrum ℝ (E t), ∀ y ∈ spectrum ℝ (E 0),
      x ^ k ≠ y ^ k →
      ψ (x, y) = ((h (x ^ n) / g (x ^ m)) *
        ((f (x ^ k) - f (y ^ k)) / (x ^ k - y ^ k)) *
        (h (y ^ n) / g (y ^ m)) : ℂ))
    {A₀ : SquareTensor N I}
    (htA : Tendsto (fun t : ℝ ↦ ‖diffQuotA E g id m k t - A₀‖) (𝓝[≠] 0) (𝓝 0)) :
    Tendsto (diffQuotA E h f n k) (𝓝[≠] 0) (𝓝 (pdti (hE 0) (hE 0) ψ A₀)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto
      (fun t : ℝ ↦ ‖pdti (hE t) (hE 0) ψ (diffQuotA E g id m k t - A₀)‖) (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun t ↦ lemma2_norm_pdti_le (hE t) (hE 0) hψ.memPsi _) ?_
    simpa using htA.const_mul ((dimProd N I : ℝ) ^ 2 * psiNorm ψ)
  have h2 : Tendsto (fun t : ℝ ↦ ‖pdti (hE t) (hE 0) ψ A₀ - pdti (hE 0) (hE 0) ψ A₀‖)
      (𝓝[≠] 0) (𝓝 0) :=
    (lemma6_tendsto_pdti_deterministic hψ hE (fun _ ↦ hE 0) htE (by simp) A₀).mono_left
      nhdsWithin_le_nhds
  have hpdti_lim : Tendsto
      (fun t : ℝ ↦ ‖pdti (hE t) (hE 0) ψ (diffQuotA E g id m k t) - pdti (hE 0) (hE 0) ψ A₀‖)
      (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) (by simpa using h1.add h2)
    have hsplit : pdti (hE t) (hE 0) ψ (diffQuotA E g id m k t) - pdti (hE 0) (hE 0) ψ A₀ =
        pdti (hE t) (hE 0) ψ (diffQuotA E g id m k t - A₀) +
          (pdti (hE t) (hE 0) ψ A₀ - pdti (hE 0) (hE 0) ψ A₀) := by
      rw [pdti_sub_right]; abel
    rw [hsplit]
    exact norm_add_le _ _
  refine hpdti_lim.congr' ?_
  filter_upwards [hg_t, hψ_eq] with t hgt hψt
  rw [diffQuotA_eq_pdti (f := f) (g := g) (h := h) (m := m) (n := n) (k := k) (ψ := ψ)
    (hE t) (hE 0) hgt hg_0 hψt]

private lemma tendsto_integral_norm_pdti_sub_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ψ : ℝ × ℝ → ℂ} (hψ : MemPsiU ψ)
    {E : ℝ → Ω → SquareTensor N I} (hE : ∀ t : ℝ, ∀ ω : Ω, (E t ω).IsHermitian)
    {A₀ : Ω → SquareTensor N I}
    (hpdti_A₀_meas : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      AEStronglyMeasurable (fun ω ↦ pdti (hE t ω) (hE 0 ω) ψ (A₀ ω)) P)
    (hpdti_0_meas : AEStronglyMeasurable (fun ω ↦ pdti (hE 0 ω) (hE 0 ω) ψ (A₀ ω)) P)
    (hintE : ∀ᶠ t : ℝ in 𝓝[≠] 0, Integrable (fun ω ↦ ‖E t ω - E 0 ω‖) P)
    (hintA₀ : Integrable (fun ω ↦ ‖A₀ ω‖) P)
    (htE : Tendsto (fun t : ℝ ↦ ∫ ω, ‖E t ω - E 0 ω‖ ∂P) (𝓝[≠] 0) (𝓝 0)) :
    Tendsto (fun t : ℝ ↦
      ∫ ω, ‖pdti (hE t ω) (hE 0 ω) ψ (A₀ ω) - pdti (hE 0 ω) (hE 0 ω) ψ (A₀ ω)‖ ∂P)
      (𝓝[≠] 0) (𝓝 0) := by
  let d : ℝ := (dimProd N I : ℝ) ^ 2
  have hd : 0 ≤ d := sq_nonneg _
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := ε / (3 * (2 * d * (∫ ω, ‖A₀ ω‖ ∂P) + 1))
  have hη_den : 0 < 2 * d * (∫ ω, ‖A₀ ω‖ ∂P) + 1 := by
    have : 0 ≤ ∫ ω, ‖A₀ ω‖ ∂P := integral_nonneg fun _ ↦ norm_nonneg _
    positivity
  have hη : 0 < η := by positivity
  obtain ⟨α, mα, μ, gA, gB, ψ_ε, K, M, hfin, hrep, ⟨hM, hgA_sup, hgB_sup⟩,
    ⟨hgA_lip, hgB_lip⟩, ⟨hdiff_mem, hdiff_norm⟩⟩ :=
    exists_lipschitz_rep_approx_of_memPsiU hψ hη
  let C_ε : ℝ := 2 * d * psiNorm ψ_ε
  have hC_ε : 0 ≤ C_ε := mul_nonneg (mul_nonneg zero_le_two hd) (psiNorm_nonneg _)
  let n₀ : Ω → ℝ := hintA₀.aestronglyMeasurable.mk (fun ω ↦ ‖A₀ ω‖)
  have hn₀_meas : Measurable n₀ := hintA₀.aestronglyMeasurable.measurable_mk
  have hn₀_ae : ∀ᵐ ω ∂P, ‖A₀ ω‖ = n₀ ω := hintA₀.aestronglyMeasurable.ae_eq_mk
  let B : ℕ → Set Ω := fun R ↦ {ω : Ω | (R : ℝ) < n₀ ω}
  have hB_meas : ∀ R : ℕ, MeasurableSet (B R) := fun R ↦ measurableSet_lt measurable_const hn₀_meas
  have htail_lim : Tendsto (fun R : ℕ ↦ ∫ ω, (B R).indicator (fun ω ↦ ‖A₀ ω‖) ω ∂P)
      atTop (𝓝 0) := by
    rw [← integral_zero (α := Ω) (G := ℝ) (μ := P)]
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖A₀ ω‖)
      (fun R ↦ hintA₀.aestronglyMeasurable.indicator (hB_meas R)) hintA₀
      (fun R ↦ Eventually.of_forall fun ω ↦ by
        by_cases h : ω ∈ B R <;> simp [h, norm_nonneg]) ?_
    refine Eventually.of_forall fun ω ↦ tendsto_atTop_of_eventually_const
      (i₀ := ⌈n₀ ω⌉₊ + 1) fun R hR ↦ ?_
    have hnot : ω ∉ B R := by
      simp only [B, Set.mem_ofPred_eq, not_lt]
      have hceil : (⌈n₀ ω⌉₊ : ℝ) ≤ R := Nat.cast_le.mpr (by omega)
      linarith [Nat.le_ceil (n₀ ω)]
    exact Set.indicator_of_notMem hnot _
  obtain ⟨R, hR_tail⟩ := (htail_lim.eventually
    (gt_mem_nhds (show (0 : ℝ) < ε / (3 * (C_ε + 1)) by positivity))).exists
  let Clip : ℝ := μ.real Set.univ * (d * (K : ℝ) * M * (R : ℝ))
  have hClip : 0 ≤ Clip := by positivity
  have ht_clip : Tendsto (fun t : ℝ ↦ Clip * ∫ ω, ‖E t ω - E 0 ω‖ ∂P) (𝓝[≠] 0) (𝓝 0) := by
    simpa using htE.const_mul Clip
  filter_upwards [hpdti_A₀_meas, hintE,
    (Metric.tendsto_nhds.mp ht_clip) (ε / 3) (by linarith)] with t ht_meas hE_int ht
  have hClip_nn : 0 ≤ Clip * ∫ ω, ‖E t ω - E 0 ω‖ ∂P :=
    mul_nonneg hClip (integral_nonneg fun _ ↦ norm_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hClip_nn] at ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  let φ : Ω → ℝ := fun ω ↦ ‖pdti (hE t ω) (hE 0 ω) ψ (A₀ ω) - pdti (hE 0 ω) (hE 0 ω) ψ (A₀ ω)‖
  have hφ_int : Integrable φ P := by
    refine (hintA₀.const_mul (2 * d * psiNorm ψ)).mono' (ht_meas.sub hpdti_0_meas).norm
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hb1 := lemma2_norm_pdti_le (hE t ω) (hE 0 ω) hψ.memPsi (A₀ ω)
    have hb0 := lemma2_norm_pdti_le (hE 0 ω) (hE 0 ω) hψ.memPsi (A₀ ω)
    calc φ ω ≤ ‖pdti (hE t ω) (hE 0 ω) ψ (A₀ ω)‖ + ‖pdti (hE 0 ω) (hE 0 ω) ψ (A₀ ω)‖ :=
          norm_sub_le _ _
      _ ≤ 2 * d * psiNorm ψ * ‖A₀ ω‖ := by dsimp [d]; linarith
  let maj : Ω → ℝ := fun ω ↦
    (2 * d * η) * ‖A₀ ω‖ + C_ε * (B R).indicator (fun ω ↦ ‖A₀ ω‖) ω + Clip * ‖E t ω - E 0 ω‖
  have hmaj_int : Integrable maj P :=
    ((hintA₀.const_mul _).add ((hintA₀.indicator (hB_meas R)).const_mul C_ε)).add
      (hE_int.const_mul Clip)
  have hae_le : φ ≤ᵐ[P] maj := by
    filter_upwards [hn₀_ae] with ω hω_eq
    have h1 := norm_pdti_sub_pdti_le_of_psi_approx (hE t ω) (hE 0 ω) (hE 0 ω) (hE 0 ω)
      hdiff_mem (A₀ ω)
    have h2 : 2 * d * psiNorm (ψ - ψ_ε) * ‖A₀ ω‖ ≤ (2 * d * η) * ‖A₀ ω‖ := by
      have hle : psiNorm (ψ - ψ_ε) ≤ η := hdiff_norm.le
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hle (by positivity)) (norm_nonneg (A₀ ω))
    have h3 : ‖pdti (hE t ω) (hE 0 ω) ψ_ε (A₀ ω) - pdti (hE 0 ω) (hE 0 ω) ψ_ε (A₀ ω)‖ ≤
        C_ε * (B R).indicator (fun ω ↦ ‖A₀ ω‖) ω + Clip * ‖E t ω - E 0 ω‖ := by
      by_cases hωB : ω ∈ B R
      · rw [Set.indicator_of_mem hωB]
        have hb1 := lemma2_norm_pdti_le (hE t ω) (hE 0 ω) hrep.memPsi (A₀ ω)
        have hb0 := lemma2_norm_pdti_le (hE 0 ω) (hE 0 ω) hrep.memPsi (A₀ ω)
        have hnonneg : 0 ≤ Clip * ‖E t ω - E 0 ω‖ := mul_nonneg hClip (norm_nonneg _)
        calc ‖pdti (hE t ω) (hE 0 ω) ψ_ε (A₀ ω) - pdti (hE 0 ω) (hE 0 ω) ψ_ε (A₀ ω)‖
            ≤ ‖pdti (hE t ω) (hE 0 ω) ψ_ε (A₀ ω)‖ + ‖pdti (hE 0 ω) (hE 0 ω) ψ_ε (A₀ ω)‖ :=
              norm_sub_le _ _
          _ ≤ C_ε * ‖A₀ ω‖ + Clip * ‖E t ω - E 0 ω‖ := by dsimp [C_ε, d]; linarith
      · rw [Set.indicator_of_notMem hωB, mul_zero, zero_add]
        have hnormR : ‖A₀ ω‖ ≤ (R : ℝ) := by
          rw [hω_eq]; simpa [B] using hωB
        have hlip := norm_pdti_sub_pdti_le_of_lipschitz hrep hM hgA_sup hgB_sup hgA_lip hgB_lip
          (hE t ω) (hE 0 ω) (hE 0 ω) (hE 0 ω) (A₀ ω)
        rw [sub_self, norm_zero, add_zero] at hlip
        have hmono : μ.real Set.univ * (d * (K : ℝ) * M * ‖A₀ ω‖) * ‖E t ω - E 0 ω‖ ≤
            Clip * ‖E t ω - E 0 ω‖ := by
          dsimp [Clip]; gcongr
        exact hlip.trans hmono
    dsimp [φ, maj, d] at h1 h2 h3 ⊢
    linarith
  have hint_le : ∫ ω, φ ω ∂P ≤
      (2 * d * η) * (∫ ω, ‖A₀ ω‖ ∂P) +
        C_ε * (∫ ω, (B R).indicator (fun ω ↦ ‖A₀ ω‖) ω ∂P) +
        Clip * ∫ ω, ‖E t ω - E 0 ω‖ ∂P := by
    calc ∫ ω, φ ω ∂P ≤ ∫ ω, maj ω ∂P := integral_mono_ae hφ_int hmaj_int hae_le
      _ = (∫ ω, ((2 * d * η) * ‖A₀ ω‖ + C_ε * (B R).indicator (fun ω ↦ ‖A₀ ω‖) ω) ∂P) +
            ∫ ω, Clip * ‖E t ω - E 0 ω‖ ∂P :=
          integral_add ((hintA₀.const_mul _).add ((hintA₀.indicator (hB_meas R)).const_mul C_ε))
            (hE_int.const_mul Clip)
      _ = ((∫ ω, (2 * d * η) * ‖A₀ ω‖ ∂P) +
            ∫ ω, C_ε * (B R).indicator (fun ω ↦ ‖A₀ ω‖) ω ∂P) +
            ∫ ω, Clip * ‖E t ω - E 0 ω‖ ∂P := by
          rw [integral_add (hintA₀.const_mul _) ((hintA₀.indicator (hB_meas R)).const_mul C_ε)]
      _ = (2 * d * η) * (∫ ω, ‖A₀ ω‖ ∂P) +
            C_ε * (∫ ω, (B R).indicator (fun ω ↦ ‖A₀ ω‖) ω ∂P) +
            Clip * ∫ ω, ‖E t ω - E 0 ω‖ ∂P := by
          rw [integral_const_mul, integral_const_mul, integral_const_mul]
  have h1_le : (2 * d * η) * (∫ ω, ‖A₀ ω‖ ∂P) ≤ ε / 3 := by
    have hnonneg : 0 ≤ ∫ ω, ‖A₀ ω‖ ∂P := integral_nonneg fun _ ↦ norm_nonneg _
    have hle : (2 * d * η) * (∫ ω, ‖A₀ ω‖ ∂P) ≤ (2 * d * (∫ ω, ‖A₀ ω‖ ∂P) + 1) * η := by
      calc (2 * d * η) * (∫ ω, ‖A₀ ω‖ ∂P)
          = (2 * d * (∫ ω, ‖A₀ ω‖ ∂P)) * η := by ring
        _ ≤ (2 * d * (∫ ω, ‖A₀ ω‖ ∂P) + 1) * η :=
            mul_le_mul_of_nonneg_right (by linarith) hη.le
    have heq : (2 * d * (∫ ω, ‖A₀ ω‖ ∂P) + 1) * η = ε / 3 := by
      dsimp [η]; field_simp [hη_den.ne']
    exact hle.trans_eq heq
  have h2_lt : C_ε * (∫ ω, (B R).indicator (fun ω ↦ ‖A₀ ω‖) ω ∂P) < ε / 3 := by
    have hnonneg : 0 ≤ ∫ ω, (B R).indicator (fun ω ↦ ‖A₀ ω‖) ω ∂P :=
      integral_nonneg fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) ω
    have hle : C_ε * (∫ ω, (B R).indicator (fun ω ↦ ‖A₀ ω‖) ω ∂P) ≤
        (C_ε + 1) * (∫ ω, (B R).indicator (fun ω ↦ ‖A₀ ω‖) ω ∂P) :=
      mul_le_mul_of_nonneg_right (by linarith) hnonneg
    have hmul : (C_ε + 1) * (∫ ω, (B R).indicator (fun ω ↦ ‖A₀ ω‖) ω ∂P) < ε / 3 := by
      calc (C_ε + 1) * (∫ ω, (B R).indicator (fun ω ↦ ‖A₀ ω‖) ω ∂P)
          < (C_ε + 1) * (ε / (3 * (C_ε + 1))) :=
            mul_lt_mul_of_pos_left hR_tail (by positivity : 0 < C_ε + 1)
        _ = ε / 3 := by field_simp [(by positivity : 0 < C_ε + 1).ne']
    exact hle.trans_lt hmul
  dsimp [d, Clip] at hint_le h1_le ht
  linarith

/-- Convergence in the $1$-st mean of $T_{\psi, t}(\mathcal{A}_t)$ to $T_\psi(\mathcal{A}_0)$
for random Hermitian tensors $\mathcal{E}_t$ and random inputs $\mathcal{A}_t$ over a measure space
$(\Omega, P)$. -/
theorem lemma7_random_tendsto_pdti_apply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ψ : ℝ × ℝ → ℂ} (hψ : MemPsiU ψ)
    {E : ℝ → Ω → SquareTensor N I} (hE : ∀ t : ℝ, ∀ ω : Ω, (E t ω).IsHermitian)
    {A_t : ℝ → Ω → SquareTensor N I} {A₀ : Ω → SquareTensor N I}
    (hpdti_t_meas : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      AEStronglyMeasurable (fun ω ↦ pdti (hE t ω) (hE 0 ω) ψ (A_t t ω)) P)
    (hpdti_A₀_meas : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      AEStronglyMeasurable (fun ω ↦ pdti (hE t ω) (hE 0 ω) ψ (A₀ ω)) P)
    (hpdti_0_meas : AEStronglyMeasurable (fun ω ↦ pdti (hE 0 ω) (hE 0 ω) ψ (A₀ ω)) P)
    (hintE : ∀ᶠ t : ℝ in 𝓝[≠] 0, Integrable (fun ω ↦ ‖E t ω - E 0 ω‖) P)
    (hintA : ∀ᶠ t : ℝ in 𝓝[≠] 0, Integrable (fun ω ↦ ‖A_t t ω - A₀ ω‖) P)
    (hintA₀ : Integrable (fun ω ↦ ‖A₀ ω‖) P)
    (htE : Tendsto (fun t : ℝ ↦ ∫ ω, ‖E t ω - E 0 ω‖ ∂P) (𝓝[≠] 0) (𝓝 0))
    (htA : Tendsto (fun t : ℝ ↦ ∫ ω, ‖A_t t ω - A₀ ω‖ ∂P) (𝓝[≠] 0) (𝓝 0)) :
    Tendsto (fun t : ℝ ↦
      ∫ ω, ‖pdti (hE t ω) (hE 0 ω) ψ (A_t t ω) - pdti (hE 0 ω) (hE 0 ω) ψ (A₀ ω)‖ ∂P)
      (𝓝[≠] 0) (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦
      ∫ ω, ‖pdti (hE t ω) (hE 0 ω) ψ (A_t t ω - A₀ ω)‖ ∂P) (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      ?_ (by simpa using htA.const_mul ((dimProd N I : ℝ) ^ 2 * psiNorm ψ))
    filter_upwards [hpdti_t_meas, hpdti_A₀_meas, hintA] with t ht_m hA₀_m hA_int
    have hdiff_m : AEStronglyMeasurable
        (fun ω ↦ pdti (hE t ω) (hE 0 ω) ψ (A_t t ω - A₀ ω)) P := by
      have : (fun ω ↦ pdti (hE t ω) (hE 0 ω) ψ (A_t t ω - A₀ ω)) =
          fun ω ↦ pdti (hE t ω) (hE 0 ω) ψ (A_t t ω) - pdti (hE t ω) (hE 0 ω) ψ (A₀ ω) := by
        funext ω; exact pdti_sub_right _ _ _ _ _
      rw [this]; exact ht_m.sub hA₀_m
    have hint_lhs : Integrable (fun ω ↦ ‖pdti (hE t ω) (hE 0 ω) ψ (A_t t ω - A₀ ω)‖) P :=
      (hA_int.const_mul ((dimProd N I : ℝ) ^ 2 * psiNorm ψ)).mono' hdiff_m.norm
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact lemma2_norm_pdti_le (hE t ω) (hE 0 ω) hψ.memPsi _)
    calc ∫ ω, ‖pdti (hE t ω) (hE 0 ω) ψ (A_t t ω - A₀ ω)‖ ∂P
        ≤ ∫ ω, ((dimProd N I : ℝ) ^ 2 * psiNorm ψ) * ‖A_t t ω - A₀ ω‖ ∂P :=
          integral_mono hint_lhs (hA_int.const_mul _) fun ω ↦
            lemma2_norm_pdti_le (hE t ω) (hE 0 ω) hψ.memPsi _
      _ = ((dimProd N I : ℝ) ^ 2 * psiNorm ψ) * ∫ ω, ‖A_t t ω - A₀ ω‖ ∂P :=
          integral_const_mul _ _
  have h2 := tendsto_integral_norm_pdti_sub_of_integrable hψ hE hpdti_A₀_meas hpdti_0_meas
    hintE hintA₀ htE
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    ?_ (by simpa using h1.add h2)
  filter_upwards [hpdti_t_meas, hpdti_A₀_meas, hintA] with t ht_m hA₀_m hA_int
  have hlhs_int : Integrable (fun ω ↦
      ‖pdti (hE t ω) (hE 0 ω) ψ (A_t t ω) - pdti (hE 0 ω) (hE 0 ω) ψ (A₀ ω)‖) P := by
    refine ((hA_int.const_mul ((dimProd N I : ℝ) ^ 2 * psiNorm ψ)).add
      (hintA₀.const_mul (2 * (dimProd N I : ℝ) ^ 2 * psiNorm ψ))).mono'
      (ht_m.sub hpdti_0_meas).norm (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hsplit : pdti (hE t ω) (hE 0 ω) ψ (A_t t ω) - pdti (hE 0 ω) (hE 0 ω) ψ (A₀ ω) =
        pdti (hE t ω) (hE 0 ω) ψ (A_t t ω - A₀ ω) +
          (pdti (hE t ω) (hE 0 ω) ψ (A₀ ω) - pdti (hE 0 ω) (hE 0 ω) ψ (A₀ ω)) := by
      rw [pdti_sub_right]; abel
    have hb1 := lemma2_norm_pdti_le (hE t ω) (hE 0 ω) hψ.memPsi (A_t t ω - A₀ ω)
    have hb2 := lemma2_norm_pdti_le (hE t ω) (hE 0 ω) hψ.memPsi (A₀ ω)
    have hb3 := lemma2_norm_pdti_le (hE 0 ω) (hE 0 ω) hψ.memPsi (A₀ ω)
    calc ‖pdti (hE t ω) (hE 0 ω) ψ (A_t t ω) - pdti (hE 0 ω) (hE 0 ω) ψ (A₀ ω)‖
        ≤ ‖pdti (hE t ω) (hE 0 ω) ψ (A_t t ω - A₀ ω)‖ +
            (‖pdti (hE t ω) (hE 0 ω) ψ (A₀ ω)‖ + ‖pdti (hE 0 ω) (hE 0 ω) ψ (A₀ ω)‖) := by
          rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)
      _ ≤ ((dimProd N I : ℝ) ^ 2 * psiNorm ψ) * ‖A_t t ω - A₀ ω‖ +
            (2 * (dimProd N I : ℝ) ^ 2 * psiNorm ψ) * ‖A₀ ω‖ := by linarith
  have h1_int : Integrable (fun ω ↦ ‖pdti (hE t ω) (hE 0 ω) ψ (A_t t ω - A₀ ω)‖) P := by
    have hdiff_m : AEStronglyMeasurable
        (fun ω ↦ pdti (hE t ω) (hE 0 ω) ψ (A_t t ω - A₀ ω)) P := by
      have : (fun ω ↦ pdti (hE t ω) (hE 0 ω) ψ (A_t t ω - A₀ ω)) =
          fun ω ↦ pdti (hE t ω) (hE 0 ω) ψ (A_t t ω) - pdti (hE t ω) (hE 0 ω) ψ (A₀ ω) := by
        funext ω; exact pdti_sub_right _ _ _ _ _
      rw [this]; exact ht_m.sub hA₀_m
    exact (hA_int.const_mul ((dimProd N I : ℝ) ^ 2 * psiNorm ψ)).mono' hdiff_m.norm
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact lemma2_norm_pdti_le (hE t ω) (hE 0 ω) hψ.memPsi _)
  have h2_int : Integrable (fun ω ↦
      ‖pdti (hE t ω) (hE 0 ω) ψ (A₀ ω) - pdti (hE 0 ω) (hE 0 ω) ψ (A₀ ω)‖) P :=
    (hintA₀.const_mul (2 * (dimProd N I : ℝ) ^ 2 * psiNorm ψ)).mono'
      (hA₀_m.sub hpdti_0_meas).norm (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        have hb2 := lemma2_norm_pdti_le (hE t ω) (hE 0 ω) hψ.memPsi (A₀ ω)
        have hb3 := lemma2_norm_pdti_le (hE 0 ω) (hE 0 ω) hψ.memPsi (A₀ ω)
        calc ‖pdti (hE t ω) (hE 0 ω) ψ (A₀ ω) - pdti (hE 0 ω) (hE 0 ω) ψ (A₀ ω)‖
            ≤ ‖pdti (hE t ω) (hE 0 ω) ψ (A₀ ω)‖ + ‖pdti (hE 0 ω) (hE 0 ω) ψ (A₀ ω)‖ :=
              norm_sub_le _ _
          _ ≤ (2 * (dimProd N I : ℝ) ^ 2 * psiNorm ψ) * ‖A₀ ω‖ := by linarith)
  calc ∫ ω, ‖pdti (hE t ω) (hE 0 ω) ψ (A_t t ω) - pdti (hE 0 ω) (hE 0 ω) ψ (A₀ ω)‖ ∂P
      ≤ ∫ ω, (‖pdti (hE t ω) (hE 0 ω) ψ (A_t t ω - A₀ ω)‖ +
          ‖pdti (hE t ω) (hE 0 ω) ψ (A₀ ω) - pdti (hE 0 ω) (hE 0 ω) ψ (A₀ ω)‖) ∂P := by
        refine integral_mono hlhs_int (h1_int.add h2_int) fun ω ↦ ?_
        have hsplit : pdti (hE t ω) (hE 0 ω) ψ (A_t t ω) - pdti (hE 0 ω) (hE 0 ω) ψ (A₀ ω) =
            pdti (hE t ω) (hE 0 ω) ψ (A_t t ω - A₀ ω) +
              (pdti (hE t ω) (hE 0 ω) ψ (A₀ ω) - pdti (hE 0 ω) (hE 0 ω) ψ (A₀ ω)) := by
          rw [pdti_sub_right]; abel
        rw [hsplit]; exact norm_add_le _ _
    _ = (∫ ω, ‖pdti (hE t ω) (hE 0 ω) ψ (A_t t ω - A₀ ω)‖ ∂P) +
          ∫ ω, ‖pdti (hE t ω) (hE 0 ω) ψ (A₀ ω) - pdti (hE 0 ω) (hE 0 ω) ψ (A₀ ω)‖ ∂P :=
        integral_add h1_int h2_int

/-- Repaired random $L^1(\Omega)$ derivative limit under $T_\psi$ (Lemma 7, random case):
for random Hermitian tensors $\mathcal{E}_t$ over a measure space $(\Omega, P)$ and
$\psi \in \Psi_U$ matching the divided-difference quotient on $\mathrm{Sp}(\mathcal{E}_t(\omega))
\times \mathrm{Sp}(\mathcal{E}_0(\omega))$ for $t$ in a punctured neighborhood of $0$,
$\mathcal{B}_t(\omega) = h(\mathcal{E}_t(\omega)^n) \star_N t^{-k}(f(\mathcal{E}_t(\omega)^k) -
f(\mathcal{E}_0(\omega)^k)) \star_N h(\mathcal{E}_0(\omega)^n)$ converges in $L^1(\Omega)$
to $T_\psi(\mathcal{A}_0)$ as $t \to 0$. -/
theorem lemma7_random_tendsto_in_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ψ : ℝ × ℝ → ℂ} (hψ : MemPsiU ψ)
    {E : ℝ → Ω → SquareTensor N I} (hE : ∀ t : ℝ, ∀ ω : Ω, (E t ω).IsHermitian)
    {f g h : ℝ → ℝ} {m n k : ℕ}
    (hg_0 : ∀ ω : Ω, ∀ y ∈ spectrum ℝ (E 0 ω), g (y ^ m) ≠ 0)
    (hg_t : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ ω : Ω, ∀ x ∈ spectrum ℝ (E t ω), g (x ^ m) ≠ 0)
    (hψ_eq : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ ω : Ω, ∀ x ∈ spectrum ℝ (E t ω), ∀ y ∈ spectrum ℝ (E 0 ω),
      x ^ k ≠ y ^ k →
      ψ (x, y) = ((h (x ^ n) / g (x ^ m)) *
        ((f (x ^ k) - f (y ^ k)) / (x ^ k - y ^ k)) *
        (h (y ^ n) / g (y ^ m)) : ℂ))
    {A₀ : Ω → SquareTensor N I}
    (hpdti_t_meas : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      AEStronglyMeasurable (fun ω ↦
        pdti (hE t ω) (hE 0 ω) ψ (diffQuotA (fun s ↦ E s ω) g id m k t)) P)
    (hpdti_A₀_meas : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      AEStronglyMeasurable (fun ω ↦ pdti (hE t ω) (hE 0 ω) ψ (A₀ ω)) P)
    (hpdti_0_meas : AEStronglyMeasurable (fun ω ↦ pdti (hE 0 ω) (hE 0 ω) ψ (A₀ ω)) P)
    (hintE : ∀ᶠ t : ℝ in 𝓝[≠] 0, Integrable (fun ω ↦ ‖E t ω - E 0 ω‖) P)
    (hintA : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      Integrable (fun ω ↦ ‖diffQuotA (fun s ↦ E s ω) g id m k t - A₀ ω‖) P)
    (hintA₀ : Integrable (fun ω ↦ ‖A₀ ω‖) P)
    (htE : Tendsto (fun t : ℝ ↦ ∫ ω, ‖E t ω - E 0 ω‖ ∂P) (𝓝[≠] 0) (𝓝 0))
    (htA : Tendsto (fun t : ℝ ↦
      ∫ ω, ‖diffQuotA (fun s ↦ E s ω) g id m k t - A₀ ω‖ ∂P) (𝓝[≠] 0) (𝓝 0)) :
    Tendsto (fun t : ℝ ↦
      ∫ ω, ‖diffQuotA (fun s ↦ E s ω) h f n k t -
        pdti (hE 0 ω) (hE 0 ω) ψ (A₀ ω)‖ ∂P)
      (𝓝[≠] 0) (𝓝 0) := by
  have hlim := lemma7_random_tendsto_pdti_apply hψ hE
    (A_t := fun t ω ↦ diffQuotA (fun s ↦ E s ω) g id m k t)
    hpdti_t_meas hpdti_A₀_meas hpdti_0_meas hintE hintA hintA₀ htE htA
  refine hlim.congr' ?_
  filter_upwards [hg_t, hψ_eq] with t hgt hψt
  congr 1; ext ω
  rw [diffQuotA_eq_pdti (f := f) (g := g) (h := h) (m := m) (n := n) (k := k) (ψ := ψ)
    (hE t ω) (hE 0 ω) (hgt ω) (hg_0 ω) (hψt ω)]

/-- Counterexample refuting the unguarded finite-support symbol specification in Lemma 7:
for the $1 \times 1$ Hermitian family $\mathcal{E}_t = (1 + t) I$, $f = \mathrm{id}$,
$g = h \equiv 1$, and $m = n = k = 1$, the symbol $\psi_0$ truncated to $\mathrm{Sp}(\mathcal{E}_0)
\times \mathrm{Sp}(\mathcal{E}_0) = \{(1, 1)\}$ vanishes identically (hence belongs to $\Psi_U$), so
$T_{\psi_0, t}(\mathcal{A}_t) = 0$ for all $t \neq 0$ and $T_{\psi_0}(\mathcal{A}_0) = 0$, whereas
$\mathcal{A}_t = \mathcal{B}_t = I$ for all $t \neq 0$ and $\mathcal{B}_0 = I \neq 0$. -/
theorem erratum_lemma7_finite_support_counterexample :
    let I : Fin 1 → ℕ := fun _ ↦ 1
    let E : ℝ → SquareTensor 1 I := fun t ↦ ((1 + t : ℝ) : ℂ) • (1 : SquareTensor 1 I)
    let oneFn : ℝ → ℝ := fun _ ↦ 1
    let ψ₀ : ℝ × ℝ → ℂ :=
      perturbationSymbolMinus (E 0) (E 0) id oneFn oneFn oneFn oneFn 1 1 1 1 1 1
    ∃ (hE : ∀ t : ℝ, (E t).IsHermitian),
      Tendsto (fun t : ℝ ↦ ‖E t - E 0‖) (𝓝 0) (𝓝 0) ∧
      MemPsiU ψ₀ ∧
      (∀ t : ℝ, t ≠ 0 → diffQuotA E oneFn id 1 1 t = (1 : SquareTensor 1 I)) ∧
      (∀ t : ℝ, t ≠ 0 →
        pdti (hE t) (hE 0) ψ₀ (diffQuotA E oneFn id 1 1 t) = 0) ∧
      pdti (hE 0) (hE 0) ψ₀ (1 : SquareTensor 1 I) = 0 ∧
      (1 : SquareTensor 1 I) ≠ 0 := by
  intro I E oneFn ψ₀
  have hE : ∀ t : ℝ, (E t).IsHermitian := fun t ↦ by
    simp [E, Matrix.IsHermitian]
  have hEt_sub : ∀ t : ℝ, E t - E 0 = (t : ℂ) • (1 : SquareTensor 1 I) := fun t ↦ by
    dsimp [E]; simp [add_smul]
  have htE : Tendsto (fun t : ℝ ↦ ‖E t - E 0‖) (𝓝 0) (𝓝 0) := by
    have hnorm : (fun t : ℝ ↦ ‖E t - E 0‖) = fun t : ℝ ↦ |t| := by
      ext t; rw [hEt_sub t, norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_one, mul_one]
    rw [hnorm]
    simpa using (continuous_abs.tendsto (0 : ℝ))
  have hψ₀_zero : ψ₀ = 0 := by
    ext ⟨x, y⟩
    dsimp [ψ₀]
    rw [perturbationSymbolMinus_def]
    by_cases hmem : (x, y) ∈ spectrum ℝ (E 0) ×ˢ spectrum ℝ (E 0)
    · rw [Set.indicator_of_mem hmem]
      have hE0 : E 0 = (1 : SquareTensor 1 I) := by simp [E]
      have hx1 : x = 1 := by
        have hx := hmem.1; rw [hE0, spectrum.one_eq, Set.mem_singleton_iff] at hx; exact hx
      have hy1 : y = 1 := by
        have hy := hmem.2; rw [hE0, spectrum.one_eq, Set.mem_singleton_iff] at hy; exact hy
      simp [hx1, hy1]
    · rw [Set.indicator_of_notMem hmem]
  have hψ₀_memU : MemPsiU ψ₀ := by
    rw [hψ₀_zero]
    have hrep0 : IsPsiRep (Measure.dirac ())
        (fun _ ↦ (fun _ : ℝ ↦ (0 : ℂ))) (fun _ ↦ (fun _ : ℝ ↦ (0 : ℂ))) 0 := by
      convert isPsiRep_mul_sep IsBoundedFunc.zero IsBoundedFunc.zero using 1
      ext ⟨x, y⟩; simp
    exact memPsiU_of_isPsiRep_lipschitz (K := 0) hrep0
      (fun _ ↦ LipschitzWith.const' (0 : ℂ)) (fun _ ↦ LipschitzWith.const' (0 : ℂ))
  have hcfc_one : ∀ t : ℝ, cfc oneFn (E t ^ 1) = (1 : SquareTensor 1 I) := fun t ↦ by
    rw [← spectralFunSum_comp_natPow_eq_cfc (hE t) oneFn 1]
    exact spectralFunSum_one (hE t)
  have hdiff : ∀ t : ℝ, t ≠ 0 → diffQuotA E oneFn id 1 1 t = (1 : SquareTensor 1 I) := by
    intro t ht
    rw [diffQuotA_id_eq (hE t) (hE 0), hcfc_one t, hcfc_one 0, one_einsteinProd, einsteinProd_one,
      pow_one, pow_one, pow_one, hEt_sub t, smul_smul, one_div_mul_cancel
        (Complex.ofReal_ne_zero.mpr ht), one_smul]
  have hne_one : (1 : SquareTensor 1 I) ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_fun h0 (fun _ ↦ 0)) (fun _ ↦ 0)
    simp at h00
  refine ⟨hE, htE, hψ₀_memU, hdiff, ?_, ?_, hne_one⟩
  · intro t _; rw [hψ₀_zero, pdti_zero_left]
  · rw [hψ₀_zero, pdti_zero_left]

end DerivativeLimit

end Papers.arxiv_2205_03523
