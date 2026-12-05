module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jelena Diakonikolas, Chenghui Li, Swati
   Padmanabhan, Chaobing Song, "A Fast Scale-Invariant Algorithm for Non-negative Least Squares
   with Non-negative Data", arXiv:2203.03808, https://arxiv.org/abs/2203.03808. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_03808.MultiEpochRestart

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Adaptive Restart Stopping Epoch and Linear-Convergence Complexity Guarantees

Formalization under standard Lean axioms of the adaptive outer stopping rule and end-to-end linear
convergence complexity guarantees of Algorithm $\mathcal{A}$ ("SI-NNLS+ with Restarts"), completing
Theorem 1.2 and Theorem 4.2:

1. **Adaptive outer stopping rule and trajectory invariants**: outer stopping epoch
   `restartStopEpoch`, deterministic epoch cap `maxRestartEpochs`, output `adaptiveRestartOutput`,
   cumulative sparse operation count `adaptiveRestartOps`, measurability, box/orthant invariance,
   almost-sure cap `ae_restartStopEpoch_le_maxRestartEpochs`, and almost-sure residual accuracy
   `ae_naturalResidual_adaptiveRestartOutput_le`.
2. **Linear-convergence complexity guarantees (`scaledObj` and general `quadNNLSObj`)**: Bochner
   integrability `integrable_adaptiveRestartOps`, natural-residual bounds
   (`adaptiveRestart_residual_and_ops`, `adaptiveRestart_residual_and_ops_of_le_div_exp`, and
   `adaptiveRestart_residual_and_ops_modulus`), proximal post-processing (`primalTargetResidual`,
   `proxStepOps`, `adaptiveRestartPrimalOutput`, `adaptiveRestartPrimalOps`), multiplicative primal
   optimality-gap bounds
   $O(\mathrm{nnz}(\mathbf{A})(\log n + \sqrt{n}/\mu)\log(n/(\mu\bar{\varepsilon})))$ and
   $O(\mathrm{nnz}(\mathbf{A})(\log n + \sqrt{n}/\mu)\log(1/\bar{\varepsilon}))$ (both for an
   arbitrary error-bound constant $\mu$ and specialized directly to `nnlsErrorModulus A`), and
   general positive-$\mathbf{c}$ guarantees `adaptiveRestart_quadNNLSObj_of_le_one` and
   `adaptiveRestart_quadNNLSObj_small_eps` for `quadNNLSObj A c`.
3. **Underdetermined intended-domain non-vacuity witness**: concrete $3 \times 4$ (`m = 3 < 4 = n`)
   non-degenerate nonnegative matrix witness `finThreeFour_underdetermined_adaptiveRestart_witness`
   with nontrivial kernel (non-strong convexity).

## Main declarations

- `restartStopEpoch`, `adaptiveRestartOutput`, `adaptiveRestartOps`, `maxRestartEpochs`,
  `measurable_restartStopEpoch`, `measurable_adaptiveRestartOutput`,
  `measurable_adaptiveRestartOps`, `adaptiveRestartOutput_mem_optBox`,
  `adaptiveRestartOutput_mem_nonnegOrthantSet`, `ae_restartStopEpoch_le_maxRestartEpochs`,
  `ae_naturalResidual_adaptiveRestartOutput_le`.
- `integrable_adaptiveRestartOps`, `integral_adaptiveRestartOps_le_maxRestartEpochs`,
  `adaptiveRestart_residual_and_ops`, `adaptiveRestart_residual_and_ops_of_le_div_exp`,
  `adaptiveRestart_residual_and_ops_modulus`, `primalTargetResidual`, `proxStepOps`,
  `adaptiveRestartPrimalOutput`, `adaptiveRestartPrimalOps`, `adaptiveRestart_primal_and_ops`,
  `adaptiveRestart_primal_and_ops_of_le_one`, `adaptiveRestart_primal_and_ops_small_eps`,
  `adaptiveRestart_primal_and_ops_modulus_of_le_one`,
  `adaptiveRestart_primal_and_ops_modulus_small_eps`, `adaptiveRestart_quadNNLSObj_of_le_one`,
  `adaptiveRestart_quadNNLSObj_small_eps`, `finThreeFour_underdetermined_adaptiveRestart_witness`.

## Source correspondence

- `introduction.tex`:  (formalized in
  `adaptiveRestart_primal_and_ops_small_eps`, `adaptiveRestart_primal_and_ops_modulus_small_eps`,
  and `adaptiveRestart_quadNNLSObj_small_eps`).
- `analysis.tex`:  (formalized in
  `adaptiveRestart_residual_and_ops`, `adaptiveRestart_residual_and_ops_of_le_div_exp`,
  `adaptiveRestart_primal_and_ops_of_le_one`, `adaptiveRestart_primal_and_ops_modulus_of_le_one`,
  and `adaptiveRestart_quadNNLSObj_of_le_one`).
- `appendices.tex`: proof of  (lines 424–463).

## Formalization Notes

None.
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2203_03808

/-! ### Adaptive outer stopping rule and trajectory invariants -/

section AdaptiveStopping

private lemma measurable_piecewise_toNat {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {τ : α → ℕ∞} {g : ℕ → α → β} (hτ : Measurable τ) (hg : ∀ d, Measurable (g d)) :
    Measurable (fun a ↦ g (τ a).toNat a) := by
  intro U hU
  have htoNat := (Measurable.of_discrete (f := ENat.toNat)).comp hτ
  have hdecomp : (fun a ↦ g (τ a).toNat a) ⁻¹' U =
      ⋃ d : ℕ, ({a | (τ a).toNat = d} ∩ g d ⁻¹' U) := by
    ext a; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨d, hd, h⟩ ↦ hd.symm ▸ h⟩
  rw [hdecomp]
  exact MeasurableSet.iUnion fun d ↦ (htoNat (measurableSet_singleton d)).inter (hg d hU)

private lemma measurable_enat_of_lt {α : Type*} [MeasurableSpace α] {τ : α → ℕ∞}
    (hlt : ∀ i : ℕ, MeasurableSet {a | (i : ℕ∞) < τ a}) : Measurable τ := by
  refine ENat.measurable_iff.mpr fun d ↦ ?_
  change MeasurableSet {a | τ a = (d : ℕ∞)}
  rcases d with _ | d
  · have : {a | τ a = ((0 : ℕ) : ℕ∞)} = {a | ((0 : ℕ) : ℕ∞) < τ a}ᶜ := by
      ext a; simp [nonpos_iff_eq_zero]
    rw [this]; exact (hlt 0).compl
  · have : {a | τ a = ((d + 1 : ℕ) : ℕ∞)} =
        {a | (d : ℕ∞) < τ a} ∩ {a | ((d + 1 : ℕ) : ℕ∞) < τ a}ᶜ := by
      ext a; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, not_lt]
      cases h : τ a with
      | top => exact iff_of_false (ENat.top_ne_natCast (d + 1)) (by simp)
      | coe r => simp only [Nat.cast_inj, Nat.cast_lt, Nat.cast_le]; omega
    rw [this]; exact (hlt d).inter (hlt (d + 1)).compl

/-- Adaptive outer stopping epoch `T ∈ ℕ∞` of Algorithm $\mathcal{A}$: the first epoch `m : ℕ`
satisfying `naturalResidual A (restartEpochIter A x₀ ω m) ≤ ε`. -/
noncomputable def restartStopEpoch {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ω : ℕ → ℕ → Fin n) : ℕ∞ :=
  sInf {t : ℕ∞ | ∃ d : ℕ, t = (d : ℕ∞) ∧
    naturalResidual A (restartEpochIter A x₀ ω d) ≤ ε}

lemma restartStopEpoch_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ω : ℕ → ℕ → Fin n) :
    restartStopEpoch A ε x₀ ω =
      sInf {t : ℕ∞ | ∃ d : ℕ, t = (d : ℕ∞) ∧
        naturalResidual A (restartEpochIter A x₀ ω d) ≤ ε} := by rfl

/-- If epoch `d` satisfies `naturalResidual A (restartEpochIter A x₀ ω d) ≤ ε`, then
`restartStopEpoch A ε x₀ ω ≤ d`. -/
theorem restartStopEpoch_le_of_naturalResidual_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (ω : ℕ → ℕ → Fin n) {d : ℕ}
    (hd : naturalResidual A (restartEpochIter A x₀ ω d) ≤ ε) :
    restartStopEpoch A ε x₀ ω ≤ (d : ℕ∞) :=
  sInf_le ⟨d, rfl, hd⟩

/-- Event characterization `(i : ℕ∞) < restartStopEpoch A ε x₀ ω` iff every epoch `d ≤ i` has
`ε < r(x_d)`. -/
theorem natCast_lt_restartStopEpoch_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ω : ℕ → ℕ → Fin n) (i : ℕ) :
    (i : ℕ∞) < restartStopEpoch A ε x₀ ω ↔
      ∀ d ≤ i, ε < naturalResidual A (restartEpochIter A x₀ ω d) := by
  have hsucc : (i : ℕ∞) < restartStopEpoch A ε x₀ ω ↔
      ((i + 1 : ℕ) : ℕ∞) ≤ restartStopEpoch A ε x₀ ω := by
    cases h : restartStopEpoch A ε x₀ ω with
    | top => simp
    | coe r => simp only [Nat.cast_lt, Nat.cast_le]; omega
  rw [hsucc, restartStopEpoch_def, le_sInf_iff]
  refine ⟨fun h d hd ↦ ?_, fun h k hk ↦ ?_⟩
  · by_contra hle
    push Not at hle
    have hd_ge : i + 1 ≤ d := Nat.cast_le.mp (h (d : ℕ∞) ⟨d, rfl, hle⟩)
    omega
  · obtain ⟨d, rfl, hd⟩ := hk
    by_contra hlt
    have hd_le : d ≤ i := by have : d < i + 1 := Nat.cast_lt.mp (lt_of_not_ge hlt); omega
    exact (h d hd_le).not_ge hd

/-- `restartStopEpoch A ε x₀ ω < ⊤` iff some finite epoch `d` achieves `r(x_d) ≤ ε`. -/
theorem restartStopEpoch_lt_top_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ω : ℕ → ℕ → Fin n) :
    restartStopEpoch A ε x₀ ω < ⊤ ↔
      ∃ d : ℕ, naturalResidual A (restartEpochIter A x₀ ω d) ≤ ε := by
  refine ⟨fun hlt ↦ ?_, fun ⟨d, hd⟩ ↦
    lt_of_le_of_lt (restartStopEpoch_le_of_naturalResidual_le A ε x₀ ω hd) (ENat.natCast_lt_top d)⟩
  by_contra hne
  push Not at hne
  have hempty : {t : ℕ∞ | ∃ d : ℕ, t = (d : ℕ∞) ∧
      naturalResidual A (restartEpochIter A x₀ ω d) ≤ ε} = ∅ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro d _ hle
    exact (hne d).not_ge hle
  rw [restartStopEpoch_def, hempty, sInf_empty] at hlt
  exact lt_irrefl ⊤ hlt

/-- Whenever `restartStopEpoch A ε x₀ ω < ⊤`, the iterate at `(restartStopEpoch A ε x₀ ω).toNat`
satisfies `naturalResidual A _ ≤ ε`. -/
theorem naturalResidual_restartEpochIter_toNat_le_of_lt_top {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {ω : ℕ → ℕ → Fin n}
    (hlt : restartStopEpoch A ε x₀ ω < ⊤) :
    naturalResidual A (restartEpochIter A x₀ ω (restartStopEpoch A ε x₀ ω).toNat) ≤ ε := by
  classical
  have hex := (restartStopEpoch_lt_top_iff A ε x₀ ω).mp hlt
  let d₀ := Nat.find hex
  have hd₀_spec : naturalResidual A (restartEpochIter A x₀ ω d₀) ≤ ε := Nat.find_spec hex
  have heq : restartStopEpoch A ε x₀ ω = (d₀ : ℕ∞) := by
    refine le_antisymm (restartStopEpoch_le_of_naturalResidual_le A ε x₀ ω hd₀_spec) ?_
    rw [restartStopEpoch_def, le_sInf_iff]
    rintro k ⟨d, rfl, hd⟩
    exact Nat.cast_le.mpr (Nat.find_min' hex hd)
  rw [heq, ENat.toNat_natCast]
  exact hd₀_spec

/-- Adaptive output iterate of Algorithm $\mathcal{A}$ ("SI-NNLS+ with Restarts"): returns `x₀` if
`restartStopEpoch A ε x₀ ω = ⊤`, otherwise returns
`restartEpochIter A x₀ ω (restartStopEpoch A ε x₀ ω).toNat`. -/
noncomputable def adaptiveRestartOutput {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ω : ℕ → ℕ → Fin n) : EuclideanSpace ℝ (Fin n) :=
  if restartStopEpoch A ε x₀ ω = ⊤ then x₀
  else restartEpochIter A x₀ ω (restartStopEpoch A ε x₀ ω).toNat

lemma adaptiveRestartOutput_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ω : ℕ → ℕ → Fin n) :
    adaptiveRestartOutput A ε x₀ ω = if restartStopEpoch A ε x₀ ω = ⊤ then x₀
      else restartEpochIter A x₀ ω (restartStopEpoch A ε x₀ ω).toNat := by rfl

/-- Uniform representation `adaptiveRestartOutput A ε x₀ ω = restartEpochIter A x₀ ω T.toNat`. -/
theorem adaptiveRestartOutput_eq_restartEpochIter_toNat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (ω : ℕ → ℕ → Fin n) :
    adaptiveRestartOutput A ε x₀ ω =
      restartEpochIter A x₀ ω (restartStopEpoch A ε x₀ ω).toNat := by
  rw [adaptiveRestartOutput_def]; split_ifs with htop
  · rw [htop, ENat.toNat_top, restartEpochIter_zero]
  · rfl

/-- Total adaptive arithmetic-operation count accumulated across all executed halving epochs of
Algorithm $\mathcal{A}$. -/
noncomputable def adaptiveRestartOps {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ω : ℕ → ℕ → Fin n) : ℕ :=
  ∑ t ∈ Finset.range (restartStopEpoch A ε x₀ ω).toNat,
    epochLazyOps A (restartEpochIter A x₀ ω t) (ω t)

lemma adaptiveRestartOps_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ω : ℕ → ℕ → Fin n) :
    adaptiveRestartOps A ε x₀ ω = ∑ t ∈ Finset.range (restartStopEpoch A ε x₀ ω).toNat,
      epochLazyOps A (restartEpochIter A x₀ ω t) (ω t) := by rfl

/-- Deterministic upper bound on the number of halving epochs needed to reduce `r(x₀)` to at most
`ε`: `0` when `r(x₀) ≤ ε`, and `⌈log(r(x₀) / ε) / log 2⌉` otherwise. -/
noncomputable def maxRestartEpochs {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ :=
  if naturalResidual A x₀ ≤ ε then 0
  else Nat.ceil (Real.log (naturalResidual A x₀ / ε) / Real.log 2)

lemma maxRestartEpochs_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    maxRestartEpochs A ε x₀ = if naturalResidual A x₀ ≤ ε then 0
      else Nat.ceil (Real.log (naturalResidual A x₀ / ε) / Real.log 2) := by rfl

/-- Measurability of `restartStopEpoch A ε x₀` (`n ≥ 2`). -/
theorem measurable_restartStopEpoch {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hn : 2 ≤ n) :
    Measurable (restartStopEpoch A ε x₀) := by
  refine measurable_enat_of_lt fun i ↦ ?_
  have heq : {ω | (i : ℕ∞) < restartStopEpoch A ε x₀ ω} = ⋂ d ∈ Finset.range (i + 1),
      {ω | ε < naturalResidual A (restartEpochIter A x₀ ω d)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, natCast_lt_restartStopEpoch_iff, Set.mem_iInter,
      Finset.mem_range, Nat.lt_succ_iff]
  rw [heq]
  exact Finset.measurableSet_biInter _ fun d _ ↦ measurableSet_lt measurable_const
    ((continuous_naturalResidual A).measurable.comp (measurable_restartEpochIter A x₀ hn d))

/-- Measurability of `adaptiveRestartOutput A ε x₀` (`n ≥ 2`). -/
theorem measurable_adaptiveRestartOutput {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hn : 2 ≤ n) :
    Measurable (adaptiveRestartOutput A ε x₀) := by
  have heq : adaptiveRestartOutput A ε x₀ =
      fun ω ↦ restartEpochIter A x₀ ω (restartStopEpoch A ε x₀ ω).toNat :=
    funext fun ω ↦ adaptiveRestartOutput_eq_restartEpochIter_toNat A ε x₀ ω
  rw [heq]
  exact measurable_piecewise_toNat (measurable_restartStopEpoch A ε x₀ hn)
    (measurable_restartEpochIter A x₀ hn)

/-- Measurability of `adaptiveRestartOps A ε x₀` (`n ≥ 2`). -/
theorem measurable_adaptiveRestartOps {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hn : 2 ≤ n) :
    Measurable (adaptiveRestartOps A ε x₀) :=
  measurable_piecewise_toNat
    (g := fun d ω ↦ ∑ t ∈ Finset.range d, epochLazyOps A (restartEpochIter A x₀ ω t) (ω t))
    (measurable_restartStopEpoch A ε x₀ hn) fun d ↦ by
      induction d with
      | zero => simp
      | succ d ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add ((measurable_uncurry_epochLazyOps A).comp
          ((measurable_restartEpochIter A x₀ hn d).prodMk (measurable_pi_apply d)))

/-- Pointwise box invariance of `adaptiveRestartOutput` when `x₀ ∈ optBox A` and `n ≥ 2`. -/
theorem adaptiveRestartOutput_mem_optBox {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (ε : ℝ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ optBox A) (hn : 2 ≤ n) (ω : ℕ → ℕ → Fin n) :
    adaptiveRestartOutput A ε x₀ ω ∈ optBox A := by
  rw [adaptiveRestartOutput_eq_restartEpochIter_toNat]
  exact restartEpochIter_mem_optBox hx₀ hn ω _

/-- Pointwise orthant invariance of `adaptiveRestartOutput` when `x₀ ∈ nonnegOrthantSet n` and
`n ≥ 2`. -/
theorem adaptiveRestartOutput_mem_nonnegOrthantSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ nonnegOrthantSet n) (hn : 2 ≤ n)
    (ω : ℕ → ℕ → Fin n) :
    adaptiveRestartOutput A ε x₀ ω ∈ nonnegOrthantSet n := by
  rw [adaptiveRestartOutput_eq_restartEpochIter_toNat]
  exact restartEpochIter_mem_nonnegOrthantSet A hx₀ hn ω _

private lemma naturalResidual_div_pow_maxRestartEpochs_le {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {ε : ℝ} (hε : 0 < ε) (x₀ : EuclideanSpace ℝ (Fin n)) :
    naturalResidual A x₀ / (2 : ℝ) ^ (maxRestartEpochs A ε x₀) ≤ ε := by
  rw [maxRestartEpochs_def]
  split_ifs with hle
  · simpa using hle
  · push Not at hle
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    set M := Nat.ceil (Real.log (naturalResidual A x₀ / ε) / Real.log 2)
    have hmul : Real.log (naturalResidual A x₀ / ε) ≤ (M : ℝ) * Real.log 2 :=
      (div_le_iff₀ hlog2_pos).mp (Nat.le_ceil _)
    have hexp : naturalResidual A x₀ / ε ≤ (2 : ℝ) ^ M := by
      have hex := Real.exp_le_exp.mpr hmul
      rw [Real.exp_log (div_pos (lt_trans hε hle) hε), ← Real.log_pow,
        Real.exp_log (by positivity)] at hex
      exact hex
    have h1 : naturalResidual A x₀ ≤ (2 : ℝ) ^ M * ε := (div_le_iff₀ hε).mp hexp
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)

/-- Almost-sure epoch cap (`n ≥ 4`, `ε > 0`): `restartStopEpoch A ε x₀ ω ≤ maxRestartEpochs A ε x₀`
for `restartMeasure n`-almost every `ω`. -/
theorem ae_restartStopEpoch_le_maxRestartEpochs {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {μ : ℝ}
    (hA : IsNNLSPlusMatrix A) (hμ : IsNNLSErrorBoundConst A μ) (hn : 4 ≤ n)
    {ε : ℝ} (hε : 0 < ε) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ ω ∂(restartMeasure n),
      restartStopEpoch A ε x₀ ω ≤ (maxRestartEpochs A ε x₀ : ℕ∞) := by
  filter_upwards [ae_naturalResidual_restartEpochIter_le hA hμ hn x₀
    (maxRestartEpochs A ε x₀)] with ω hdecay
  exact restartStopEpoch_le_of_naturalResidual_le A ε x₀ ω
    (hdecay.trans (naturalResidual_div_pow_maxRestartEpochs_le A hε x₀))

/-- Almost-sure finiteness of `restartStopEpoch A ε x₀` (`n ≥ 4`, `ε > 0`). -/
theorem ae_restartStopEpoch_lt_top {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {μ : ℝ}
    (hA : IsNNLSPlusMatrix A) (hμ : IsNNLSErrorBoundConst A μ) (hn : 4 ≤ n)
    {ε : ℝ} (hε : 0 < ε) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ ω ∂(restartMeasure n), restartStopEpoch A ε x₀ ω < ⊤ := by
  filter_upwards [ae_restartStopEpoch_le_maxRestartEpochs hA hμ hn hε x₀] with ω hle
  exact lt_of_le_of_lt hle (ENat.natCast_lt_top _)

/-- Almost-sure bound `(restartStopEpoch A ε x₀ ω).toNat ≤ maxRestartEpochs A ε x₀` (`n ≥ 4`,
`ε > 0`). -/
theorem ae_restartStopEpoch_toNat_le_maxRestartEpochs {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {μ : ℝ} (hA : IsNNLSPlusMatrix A) (hμ : IsNNLSErrorBoundConst A μ) (hn : 4 ≤ n)
    {ε : ℝ} (hε : 0 < ε) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ ω ∂(restartMeasure n),
      (restartStopEpoch A ε x₀ ω).toNat ≤ maxRestartEpochs A ε x₀ := by
  filter_upwards [ae_restartStopEpoch_le_maxRestartEpochs hA hμ hn hε x₀] with ω hle
  have hlt : restartStopEpoch A ε x₀ ω < ⊤ := lt_of_le_of_lt hle (ENat.natCast_lt_top _)
  exact Nat.cast_le.mp (by rwa [ENat.natCast_toNat hlt.ne])

/-- Almost-sure natural-residual accuracy of `adaptiveRestartOutput` (`n ≥ 4`, `ε > 0`):
`naturalResidual A (adaptiveRestartOutput A ε x₀ ω) ≤ ε` for `restartMeasure n`-almost every `ω`. -/
theorem ae_naturalResidual_adaptiveRestartOutput_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {μ : ℝ} (hA : IsNNLSPlusMatrix A) (hμ : IsNNLSErrorBoundConst A μ) (hn : 4 ≤ n)
    {ε : ℝ} (hε : 0 < ε) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ ω ∂(restartMeasure n),
      naturalResidual A (adaptiveRestartOutput A ε x₀ ω) ≤ ε := by
  filter_upwards [ae_restartStopEpoch_lt_top hA hμ hn hε x₀] with ω hlt
  rw [adaptiveRestartOutput_eq_restartEpochIter_toNat]
  exact naturalResidual_restartEpochIter_toNat_le_of_lt_top A ε x₀ hlt

end AdaptiveStopping

/-! ### Main Restart Complexity Guarantees (Natural Residual and Primal Optimality Gap) -/

section RestartComplexity

private lemma one_lt_log_of_four_le {n : ℕ} (hn : 4 ≤ n) : 1 < Real.log (n : ℝ) := by
  have : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])

private lemma lintegral_adaptiveRestartOps_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {μ : ℝ}
    (hA : IsNNLSPlusMatrix A) (hμ : IsNNLSErrorBoundConst A μ) (hn : 4 ≤ n)
    {ε : ℝ} (hε : 0 < ε) (x₀ : EuclideanSpace ℝ (Fin n)) :
    (∫⁻ ω, (adaptiveRestartOps A ε x₀ ω : ℝ≥0∞) ∂(restartMeasure n)) ≤
      ENNReal.ofReal ((maxRestartEpochs A ε x₀ : ℝ) *
        (576 * (matrixNNZ A : ℝ) * (Real.log (n : ℝ) + Real.sqrt (n : ℝ) / μ))) := by
  set M := maxRestartEpochs A ε x₀
  set C : ℝ := 576 * (matrixNNZ A : ℝ) * (Real.log (n : ℝ) + Real.sqrt (n : ℝ) / μ)
  have hae_le : (fun ω ↦ (adaptiveRestartOps A ε x₀ ω : ℝ≥0∞)) ≤ᵐ[restartMeasure n]
      fun ω ↦ ∑ t ∈ Finset.range M, (epochLazyOps A (restartEpochIter A x₀ ω t) (ω t) : ℝ≥0∞) := by
    filter_upwards [ae_restartStopEpoch_toNat_le_maxRestartEpochs hA hμ hn hε x₀] with ω hle
    rw [adaptiveRestartOps_def, Nat.cast_sum]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hle)
  have hmeas_t : ∀ t ∈ Finset.range M, Measurable (fun ω : ℕ → ℕ → Fin n ↦
      (epochLazyOps A (restartEpochIter A x₀ ω t) (ω t) : ℝ≥0∞)) := fun t _ ↦
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ≥0∞))).comp
      ((measurable_uncurry_epochLazyOps A).comp
        ((measurable_restartEpochIter A x₀ (by omega) t).prodMk (measurable_pi_apply t)))
  calc
    ∫⁻ ω, (adaptiveRestartOps A ε x₀ ω : ℝ≥0∞) ∂(restartMeasure n)
      ≤ ∑ t ∈ Finset.range M, ∫⁻ ω,
          (epochLazyOps A (restartEpochIter A x₀ ω t) (ω t) : ℝ≥0∞) ∂(restartMeasure n) :=
        (lintegral_mono_ae hae_le).trans_eq (lintegral_finsetSum _ hmeas_t)
    _ ≤ ∑ _ ∈ Finset.range M, ENNReal.ofReal C :=
        Finset.sum_le_sum fun t _ ↦ lintegral_epochLazyOps_restartEpochIter_le hA hμ hn x₀ t
    _ = ENNReal.ofReal ((M : ℝ) * C) := by
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg M)]

/-- Bochner integrability of `(adaptiveRestartOps A ε x₀ · : ℝ)` under `restartMeasure n` (`n ≥ 4`,
`ε > 0`). -/
theorem integrable_adaptiveRestartOps {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {μ : ℝ}
    (hA : IsNNLSPlusMatrix A) (hμ : IsNNLSErrorBoundConst A μ) (hn : 4 ≤ n)
    {ε : ℝ} (hε : 0 < ε) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun ω ↦ (adaptiveRestartOps A ε x₀ ω : ℝ)) (restartMeasure n) := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ (adaptiveRestartOps A ε x₀ ω : ℝ))
      (restartMeasure n) :=
    ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
      (measurable_adaptiveRestartOps A ε x₀ (by omega))).aestronglyMeasurable
  rw [← lintegral_ofReal_ne_top_iff_integrable hmeas
    (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _),
    show (fun ω ↦ ENNReal.ofReal (adaptiveRestartOps A ε x₀ ω : ℝ)) =
      fun ω ↦ (adaptiveRestartOps A ε x₀ ω : ℝ≥0∞) by ext ω; simp]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (lintegral_adaptiveRestartOps_le hA hμ hn hε x₀)

/-- Expected total sparse arithmetic-operation bound for Algorithm $\mathcal{A}$ in terms of
`maxRestartEpochs` (`n ≥ 4`, `ε > 0`, arbitrary `x₀`). -/
theorem integral_adaptiveRestartOps_le_maxRestartEpochs {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {μ : ℝ} (hA : IsNNLSPlusMatrix A) (hμ : IsNNLSErrorBoundConst A μ) (hn : 4 ≤ n)
    {ε : ℝ} (hε : 0 < ε) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∫ ω, (adaptiveRestartOps A ε x₀ ω : ℝ) ∂(restartMeasure n) ≤
      (maxRestartEpochs A ε x₀ : ℝ) *
        (576 * (matrixNNZ A : ℝ) * (Real.log (n : ℝ) + Real.sqrt (n : ℝ) / μ)) := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ (adaptiveRestartOps A ε x₀ ω : ℝ))
      (restartMeasure n) :=
    ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
      (measurable_adaptiveRestartOps A ε x₀ (by omega))).aestronglyMeasurable
  have hrhs_nn : 0 ≤ (maxRestartEpochs A ε x₀ : ℝ) *
      (576 * (matrixNNZ A : ℝ) * (Real.log (n : ℝ) + Real.sqrt (n : ℝ) / μ)) := by
    have := one_lt_log_of_four_le hn; have := hμ.pos; positivity
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
    hmeas, show (fun ω ↦ ENNReal.ofReal (adaptiveRestartOps A ε x₀ ω : ℝ)) =
      fun ω ↦ (adaptiveRestartOps A ε x₀ ω : ℝ≥0∞) by ext ω; simp]
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (lintegral_adaptiveRestartOps_le hA hμ hn hε x₀)
  rwa [ENNReal.toReal_ofReal hrhs_nn] at hle

private lemma maxRestartEpochs_cast_le_three_mul_max {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {ε : ℝ} (hε : 0 < ε) (x₀ : EuclideanSpace ℝ (Fin n)) :
    (maxRestartEpochs A ε x₀ : ℝ) ≤ 3 * max 1 (Real.log (naturalResidual A x₀ / ε)) := by
  rw [maxRestartEpochs_def]
  split_ifs with hle
  · simp only [Nat.cast_zero]
    linarith [le_max_left (1 : ℝ) (Real.log (naturalResidual A x₀ / ε))]
  · push Not at hle
    have hlog_nn : 0 ≤ Real.log (naturalResidual A x₀ / ε) :=
      (Real.log_pos ((one_lt_div hε).mpr hle)).le
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog2_pos : 0 < Real.log 2 := by linarith
    have : Real.log (naturalResidual A x₀ / ε) / Real.log 2 ≤
        2 * Real.log (naturalResidual A x₀ / ε) := (div_le_iff₀ hlog2_pos).mpr (by nlinarith)
    have := Nat.ceil_lt_add_one (div_nonneg hlog_nn hlog2_pos.le)
    linarith [le_max_left (1 : ℝ) (Real.log (naturalResidual A x₀ / ε)),
      le_max_right (1 : ℝ) (Real.log (naturalResidual A x₀ / ε))]

/-- Unconditional natural-residual accuracy and sparse arithmetic-operation complexity of
Algorithm $\mathcal{A}$ initialized at `x₀ = 0` (`n ≥ 4`, `ε > 0`):
1. `adaptiveRestartOutput A ε 0 ω ∈ optBox A` (and hence `∈ nonnegOrthantSet n`) for every `ω`,
2. `naturalResidual A (adaptiveRestartOutput A ε 0 ω) ≤ ε` for `restartMeasure n`-almost every `ω`,
3. `𝔼[adaptiveRestartOps A ε 0] ≤ 1728 * nnz(A) * (log n + √n / μ) * max 1 (log(r(0) / ε))`. -/
theorem adaptiveRestart_residual_and_ops {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {μ ε : ℝ}
    (hA : IsNNLSPlusMatrix A) (hμ : IsNNLSErrorBoundConst A μ) (hn : 4 ≤ n) (hε : 0 < ε) :
    (∀ ω, adaptiveRestartOutput A ε 0 ω ∈ optBox A) ∧
      (∀ ω, adaptiveRestartOutput A ε 0 ω ∈ nonnegOrthantSet n) ∧
      (∀ᵐ ω ∂(restartMeasure n), naturalResidual A (adaptiveRestartOutput A ε 0 ω) ≤ ε) ∧
      (∫ ω, (adaptiveRestartOps A ε 0 ω : ℝ) ∂(restartMeasure n) ≤
        1728 * (matrixNNZ A : ℝ) * (Real.log (n : ℝ) + Real.sqrt (n : ℝ) / μ) *
          max 1 (Real.log (naturalResidual A 0 / ε))) := by
  have hC_nn : 0 ≤ 576 * (matrixNNZ A : ℝ) * (Real.log (n : ℝ) + Real.sqrt (n : ℝ) / μ) := by
    have := one_lt_log_of_four_le hn; have := hμ.pos; positivity
  exact ⟨fun ω ↦ adaptiveRestartOutput_mem_optBox ε (zero_mem_optBox A) (by omega) ω,
    fun ω ↦ adaptiveRestartOutput_mem_nonnegOrthantSet A ε (zero_mem_nonnegOrthantSet n)
      (by omega) ω,
    ae_naturalResidual_adaptiveRestartOutput_le hA hμ hn hε 0,
    ((integral_adaptiveRestartOps_le_maxRestartEpochs hA hμ hn hε 0).trans
      (mul_le_mul_of_nonneg_right (maxRestartEpochs_cast_le_three_mul_max A hε 0) hC_nn)).trans_eq
      (by ring)⟩

/-- Exact logarithmic natural-residual complexity bound of Algorithm $\mathcal{A}$ in the regime
`0 < ε ≤ r(0) / exp 1` (so `1 ≤ log(r(0) / ε)`): expected arithmetic operations are at most
`1728 * matrixNNZ A * (Real.log n + Real.sqrt n / μ) * Real.log (naturalResidual A 0 / ε)`. -/
theorem adaptiveRestart_residual_and_ops_of_le_div_exp {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {μ ε : ℝ} (hA : IsNNLSPlusMatrix A) (hμ : IsNNLSErrorBoundConst A μ) (hn : 4 ≤ n)
    (hε : 0 < ε) (hε_small : ε ≤ naturalResidual A 0 / Real.exp 1) :
    (∀ ω, adaptiveRestartOutput A ε 0 ω ∈ optBox A) ∧
      (∀ ω, adaptiveRestartOutput A ε 0 ω ∈ nonnegOrthantSet n) ∧
      (∀ᵐ ω ∂(restartMeasure n), naturalResidual A (adaptiveRestartOutput A ε 0 ω) ≤ ε) ∧
      (∫ ω, (adaptiveRestartOps A ε 0 ω : ℝ) ∂(restartMeasure n) ≤
        1728 * (matrixNNZ A : ℝ) * (Real.log (n : ℝ) + Real.sqrt (n : ℝ) / μ) *
          Real.log (naturalResidual A 0 / ε)) := by
  obtain ⟨hbox, hnn, hae, hops⟩ := adaptiveRestart_residual_and_ops hA hμ hn hε
  have hexp_le : Real.exp 1 ≤ naturalResidual A 0 / ε :=
    (le_div_iff₀ hε).mpr (by linarith [(le_div_iff₀ (Real.exp_pos 1)).mp hε_small])
  have hlog_ge : 1 ≤ Real.log (naturalResidual A 0 / ε) := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hexp_le
  rw [max_eq_right hlog_ge] at hops
  exact ⟨hbox, hnn, hae, hops⟩

/-- Binder-free specialization of `adaptiveRestart_residual_and_ops` directly to the canonical
Mangasarian–Ren error-bound modulus `nnlsErrorModulus A` (`n ≥ 4`, `ε > 0`). -/
theorem adaptiveRestart_residual_and_ops_modulus {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {ε : ℝ} (hA : IsNNLSPlusMatrix A) (hn : 4 ≤ n) (hε : 0 < ε) :
    let μ := nnlsErrorModulus A
    (∀ ω, adaptiveRestartOutput A ε 0 ω ∈ optBox A) ∧
      (∀ ω, adaptiveRestartOutput A ε 0 ω ∈ nonnegOrthantSet n) ∧
      (∀ᵐ ω ∂(restartMeasure n), naturalResidual A (adaptiveRestartOutput A ε 0 ω) ≤ ε) ∧
      (∫ ω, (adaptiveRestartOps A ε 0 ω : ℝ) ∂(restartMeasure n) ≤
        1728 * (matrixNNZ A : ℝ) * (Real.log (n : ℝ) + Real.sqrt (n : ℝ) / μ) *
          max 1 (Real.log (naturalResidual A 0 / ε))) :=
  adaptiveRestart_residual_and_ops hA (isNNLSErrorBoundConst_nnlsErrorModulus hA) hn hε

/-- Target natural-residual tolerance passed to Algorithm $\mathcal{A}$ to construct a point with
relative primal optimality gap at most `εBar`:
`r(0) / √(2 n ((n - 1) + (n + 1) / μ) / εBar)`. -/
noncomputable def primalTargetResidual {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (μ εBar : ℝ) : ℝ :=
  naturalResidual A 0 / Real.sqrt (2 * (n : ℝ) * (((n : ℝ) - 1) + ((n : ℝ) + 1) / μ) / εBar)

lemma primalTargetResidual_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (μ εBar : ℝ) :
    primalTargetResidual A μ εBar = naturalResidual A 0 /
      Real.sqrt (2 * (n : ℝ) * (((n : ℝ) - 1) + ((n : ℝ) + 1) / μ) / εBar) := by rfl

/-- Arithmetic-operation count for evaluating the final proximal post-processing step
`proxStep A x = Π_{ℝ_+^n}(x - Λ⁻¹ (Aᵀ (A x) - 1))` using sparse matrix-vector products. -/
noncomputable def proxStepOps {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℕ :=
  4 * matrixNNZ A + 6 * n

lemma proxStepOps_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    proxStepOps A = 4 * matrixNNZ A + 6 * n := by rfl

/-- Post-processed primal output constructed by running Algorithm $\mathcal{A}$ to tolerance
`primalTargetResidual A μ εBar` from `x₀ = 0` and applying one proximal step `proxStep A` (returning
`0` directly when `1 ≤ εBar`, since `f(0) - f(x⋆) = |f(x⋆)| ≤ εBar |f(x⋆)|`). -/
noncomputable def adaptiveRestartPrimalOutput {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (μ εBar : ℝ) (ω : ℕ → ℕ → Fin n) : EuclideanSpace ℝ (Fin n) :=
  if 1 ≤ εBar then 0
  else proxStep A (adaptiveRestartOutput A (primalTargetResidual A μ εBar) 0 ω)

lemma adaptiveRestartPrimalOutput_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (μ εBar : ℝ) (ω : ℕ → ℕ → Fin n) :
    adaptiveRestartPrimalOutput A μ εBar ω = if 1 ≤ εBar then 0
      else proxStep A (adaptiveRestartOutput A (primalTargetResidual A μ εBar) 0 ω) := by rfl

/-- Total sparse arithmetic-operation count for constructing `adaptiveRestartPrimalOutput`,
counting `0` when `1 ≤ εBar` (direct return of `0`) and the multi-epoch restart operations plus the
final `proxStep` evaluation when `εBar < 1`. -/
noncomputable def adaptiveRestartPrimalOps {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (μ εBar : ℝ) (ω : ℕ → ℕ → Fin n) : ℕ :=
  if 1 ≤ εBar then 0
  else adaptiveRestartOps A (primalTargetResidual A μ εBar) 0 ω + proxStepOps A

lemma adaptiveRestartPrimalOps_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (μ εBar : ℝ) (ω : ℕ → ℕ → Fin n) :
    adaptiveRestartPrimalOps A μ εBar ω = if 1 ≤ εBar then 0
      else adaptiveRestartOps A (primalTargetResidual A μ εBar) 0 ω + proxStepOps A := by rfl

private lemma primalTargetResidual_pos {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {μ εBar : ℝ}
    (hA : IsNNLSPlusMatrix A) (hμ : IsNNLSErrorBoundConst A μ) (hn : 4 ≤ n) (hε : 0 < εBar) :
    0 < primalTargetResidual A μ εBar := by
  have : NeZero n := ⟨by omega⟩
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hr0 : 0 < naturalResidual A 0 := naturalResidual_zero_pos hA
  have hμ_pos : 0 < μ := hμ.pos
  have hK : (0 : ℝ) < ((n : ℝ) - 1) + ((n : ℝ) + 1) / μ := by
    have : (0 : ℝ) < ((n : ℝ) + 1) / μ := by positivity
    linarith
  rw [primalTargetResidual_def]; exact div_pos hr0 (Real.sqrt_pos.mpr (by positivity))

private lemma integrable_adaptiveRestartPrimalOps {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {μ εBar : ℝ} (hA : IsNNLSPlusMatrix A) (hμ : IsNNLSErrorBoundConst A μ) (hn : 4 ≤ n)
    (hε : 0 < εBar) :
    Integrable (fun ω ↦ (adaptiveRestartPrimalOps A μ εBar ω : ℝ)) (restartMeasure n) := by
  have : NeZero n := ⟨by omega⟩
  by_cases hge : 1 ≤ εBar
  · simp_rw [adaptiveRestartPrimalOps_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hge),
      Nat.cast_zero]
    exact integrable_zero _ _ _
  · simp_rw [adaptiveRestartPrimalOps_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hge h),
      Nat.cast_add]
    exact (integrable_adaptiveRestartOps hA hμ hn
      (primalTargetResidual_pos hA hμ hn hε) 0).add (integrable_const _)

private lemma adaptiveRestart_primal_and_ops_of_lt_one {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {μ εBar : ℝ} {xStar : EuclideanSpace ℝ (Fin n)} (hA : IsNNLSPlusMatrix A)
    (hμ : IsNNLSErrorBoundConst A μ) (hxStar : IsScaledNNLSOpt A xStar) (hn : 4 ≤ n)
    (hε : 0 < εBar) (hε_lt : εBar < 1) :
    (∀ ω, adaptiveRestartPrimalOutput A μ εBar ω ∈ nonnegOrthantSet n) ∧
      (∀ᵐ ω ∂(restartMeasure n),
        scaledObj A (adaptiveRestartPrimalOutput A μ εBar ω) - scaledObj A xStar ≤
          εBar * |scaledObj A xStar|) ∧
      (∫ ω, (adaptiveRestartPrimalOps A μ εBar ω : ℝ) ∂(restartMeasure n) ≤
        3466 * (matrixNNZ A : ℝ) * (Real.log (n : ℝ) + Real.sqrt (n : ℝ) / μ) *
          Real.log ((n : ℝ) / (μ * εBar))) := by
  have : NeZero n := ⟨by omega⟩
  have hnot : ¬ (1 ≤ εBar) := not_le.mpr hε_lt
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hμ_pos : 0 < μ := hμ.pos
  have hμ_le : μ ≤ 1 := hμ.le_one hA
  have hlog_n : 1 < Real.log (n : ℝ) := one_lt_log_of_four_le hn
  set ε := primalTargetResidual A μ εBar
  have hε_pos : 0 < ε := primalTargetResidual_pos hA hμ hn hε
  obtain ⟨-, -, hae_res, hops_res⟩ := adaptiveRestart_residual_and_ops hA hμ hn hε_pos
  have hout_eq : ∀ ω, adaptiveRestartPrimalOutput A μ εBar ω =
      proxStep A (adaptiveRestartOutput A ε 0 ω) := fun ω ↦ by
    rw [adaptiveRestartPrimalOutput_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)]
  have hops_eq : ∀ ω, (adaptiveRestartPrimalOps A μ εBar ω : ℝ) =
      (adaptiveRestartOps A ε 0 ω : ℝ) + (proxStepOps A : ℝ) := fun ω ↦ by
    rw [adaptiveRestartPrimalOps_def,
      ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h), Nat.cast_add]
  refine ⟨fun ω ↦ by rw [hout_eq]; exact proxStep_mem_nonnegOrthantSet A _, ?_, ?_⟩
  · filter_upwards [hae_res] with ω hres
    rw [hout_eq]
    set y := adaptiveRestartOutput A ε 0 ω
    set K : ℝ := ((n : ℝ) - 1) + ((n : ℝ) + 1) / μ
    have hK_pos : 0 < K := by
      have : 0 < ((n : ℝ) + 1) / μ := by positivity
      dsimp only [K]; linarith
    have hD_pos : 0 < 2 * (n : ℝ) * K / εBar := by positivity
    have hres_sq : (naturalResidual A y) ^ 2 ≤
        (naturalResidual A 0) ^ 2 / (2 * (n : ℝ) * K / εBar) := by
      have hsq := pow_le_pow_left₀ (naturalResidual_nonneg A y) hres 2
      dsimp only [ε] at hsq
      rwa [primalTargetResidual_def, div_pow, Real.sq_sqrt hD_pos.le] at hsq
    have h1 := hres_sq.trans (div_le_div_of_nonneg_right
      (naturalResidual_zero_sq_le_two_mul_abs_scaledObj hA hxStar) hD_pos.le)
    have h2 : K * (naturalResidual A y) ^ 2 ≤ εBar * |scaledObj A xStar| :=
      (mul_le_mul_of_nonneg_left h1 hK_pos.le).trans_eq (by
        field_simp [hn_pos.ne', hK_pos.ne', hε.ne'])
    exact (scaledObj_proxStep_sub_le hA hμ hxStar y).trans h2
  · have hμε_le1 : μ * εBar ≤ 1 := by nlinarith
    have hlog_ge_logn : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) / (μ * εBar)) :=
      Real.log_le_log hn_pos ((le_div_iff₀ (mul_pos hμ_pos hε)).mpr (by nlinarith))
    have hlog_gt1 : 1 < Real.log ((n : ℝ) / (μ * εBar)) := lt_of_lt_of_le hlog_n hlog_ge_logn
    have hlog_le : max 1 (Real.log (naturalResidual A 0 / ε)) ≤
        2 * Real.log ((n : ℝ) / (μ * εBar)) := by
      have hr0 : 0 < naturalResidual A 0 := naturalResidual_zero_pos hA
      set D : ℝ := 2 * (n : ℝ) * (((n : ℝ) - 1) + ((n : ℝ) + 1) / μ) / εBar
      have hD_pos : 0 < D := by
        have : 0 < ((n : ℝ) + 1) / μ := by positivity
        have : 0 < ((n : ℝ) - 1) + ((n : ℝ) + 1) / μ := by linarith
        dsimp only [D]; positivity
      have hD_le : D ≤ 6 * (n : ℝ) ^ 2 / (μ * εBar) := by
        have hterm : ((n : ℝ) - 1) + ((n : ℝ) + 1) / μ ≤ 3 * (n : ℝ) / μ := by
          have : (n : ℝ) ≤ (n : ℝ) / μ := (le_div_iff₀ hμ_pos).mpr (by nlinarith)
          have : ((n : ℝ) + 1) / μ ≤ 2 * (n : ℝ) / μ :=
            div_le_div_of_nonneg_right (by linarith) hμ_pos.le
          linarith [show (n : ℝ) / μ + 2 * (n : ℝ) / μ = 3 * (n : ℝ) / μ by ring]
        exact (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hterm (by positivity)) hε.le).trans_eq
          (by field_simp [hμ_pos.ne', hε.ne']; ring)
      have hlog6n : Real.log (6 * (n : ℝ)) ≤ 3 * Real.log (n : ℝ) :=
        (Real.log_le_log (by positivity) (by nlinarith : 6 * (n : ℝ) ≤ (n : ℝ) ^ 3)).trans_eq
          (by rw [Real.log_pow]; norm_num)
      have hlogD : Real.log (Real.sqrt D) ≤ 2 * Real.log ((n : ℝ) / (μ * εBar)) := by
        rw [Real.log_sqrt hD_pos.le]
        have h1 := Real.log_le_log hD_pos hD_le
        have hprod : 6 * (n : ℝ) ^ 2 / (μ * εBar) = (6 * (n : ℝ)) * ((n : ℝ) / (μ * εBar)) := by
          field_simp [hμ_pos.ne', hε.ne']
        rw [hprod, Real.log_mul (by positivity) (by positivity)] at h1; linarith
      rw [show naturalResidual A 0 / ε = Real.sqrt D by
        dsimp only [ε]; rw [primalTargetResidual_def, div_div_cancel₀ hr0.ne']]
      exact max_le (by linarith) hlogD
    simp_rw [hops_eq]
    rw [integral_add (integrable_adaptiveRestartOps hA hμ hn hε_pos 0) (integrable_const _),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hprox_le : (proxStepOps A : ℝ) ≤ 10 * (matrixNNZ A : ℝ) := by
      have hnnz : (n : ℝ) ≤ (matrixNNZ A : ℝ) := Nat.cast_le.mpr hA.le_matrixNNZ
      rw [proxStepOps_def]; push_cast; linarith
    have hops_bound : ∫ ω, (adaptiveRestartOps A ε 0 ω : ℝ) ∂(restartMeasure n) ≤
        3456 * (matrixNNZ A : ℝ) * (Real.log (n : ℝ) + Real.sqrt (n : ℝ) / μ) *
          Real.log ((n : ℝ) / (μ * εBar)) :=
      (hops_res.trans (mul_le_mul_of_nonneg_left hlog_le (by positivity))).trans_eq (by ring)
    have hprox_scaled : 10 * (matrixNNZ A : ℝ) ≤
        10 * (matrixNNZ A : ℝ) * (Real.log (n : ℝ) + Real.sqrt (n : ℝ) / μ) *
          Real.log ((n : ℝ) / (μ * εBar)) := by
      have : (1 : ℝ) ≤ Real.log (n : ℝ) + Real.sqrt (n : ℝ) / μ := by
        have : 0 ≤ Real.sqrt (n : ℝ) / μ := by positivity
        linarith
      exact ((mul_le_mul_of_nonneg_left (by nlinarith : (1 : ℝ) ≤
        (Real.log (n : ℝ) + Real.sqrt (n : ℝ) / μ) * Real.log ((n : ℝ) / (μ * εBar)))
        (by positivity : 0 ≤ 10 * (matrixNNZ A : ℝ))).trans_eq (by ring)).trans' (by linarith)
    linarith

/-- Unconditional multiplicative primal optimality-gap accuracy and sparse expected
arithmetic-operation complexity of Algorithm $\mathcal{A}$ with proximal post-processing (`n ≥ 4`,
arbitrary `εBar > 0`):
1. `adaptiveRestartPrimalOutput A μ εBar ω ∈ nonnegOrthantSet n` for every `ω`,
2. `f(adaptiveRestartPrimalOutput A μ εBar ω) - f(x⋆) ≤ εBar * |f(x⋆)|` almost surely,
3. expected operations `≤ 3466 * nnz(A) * (log n + √n / μ) * max 1 (log(n / (μ * εBar)))`. -/
theorem adaptiveRestart_primal_and_ops {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {μ εBar : ℝ} {xStar : EuclideanSpace ℝ (Fin n)} (hA : IsNNLSPlusMatrix A)
    (hμ : IsNNLSErrorBoundConst A μ) (hxStar : IsScaledNNLSOpt A xStar) (hn : 4 ≤ n)
    (hε : 0 < εBar) :
    (∀ ω, adaptiveRestartPrimalOutput A μ εBar ω ∈ nonnegOrthantSet n) ∧
      (∀ᵐ ω ∂(restartMeasure n),
        scaledObj A (adaptiveRestartPrimalOutput A μ εBar ω) - scaledObj A xStar ≤
          εBar * |scaledObj A xStar|) ∧
      (∫ ω, (adaptiveRestartPrimalOps A μ εBar ω : ℝ) ∂(restartMeasure n) ≤
        3466 * (matrixNNZ A : ℝ) * (Real.log (n : ℝ) + Real.sqrt (n : ℝ) / μ) *
          max 1 (Real.log ((n : ℝ) / (μ * εBar)))) := by
  have hlog_n : 1 < Real.log (n : ℝ) := one_lt_log_of_four_le hn
  have hμ_pos : 0 < μ := hμ.pos
  rcases lt_or_ge εBar 1 with hlt | hge
  · obtain ⟨hfeas, hae, hops⟩ :=
      adaptiveRestart_primal_and_ops_of_lt_one hA hμ hxStar hn hε hlt
    exact ⟨hfeas, hae, hops.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))⟩
  · have hout0 : ∀ ω, adaptiveRestartPrimalOutput A μ εBar ω = 0 := fun ω ↦ by
      rw [adaptiveRestartPrimalOutput_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hge)]
    have hops0 : ∀ ω, (adaptiveRestartPrimalOps A μ εBar ω : ℝ) = 0 := fun ω ↦ by
      rw [adaptiveRestartPrimalOps_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hge),
        Nat.cast_zero]
    have hgap0 : scaledObj A 0 - scaledObj A xStar ≤ εBar * |scaledObj A xStar| := by
      have hnonpos : scaledObj A xStar ≤ 0 := by
        simpa only [scaledObj_zero] using hxStar.2 0 (zero_mem_nonnegOrthantSet n)
      rw [scaledObj_zero, zero_sub, ← abs_of_nonpos hnonpos]
      nlinarith [abs_nonneg (scaledObj A xStar)]
    refine ⟨fun ω ↦ by rw [hout0]; exact zero_mem_nonnegOrthantSet n,
      Filter.Eventually.of_forall fun ω ↦ by rw [hout0]; exact hgap0, ?_⟩
    simp_rw [hops0]; rw [integral_zero]
    have : (0 : ℝ) ≤ max 1 (Real.log ((n : ℝ) / (μ * εBar))) := by
      linarith [le_max_left (1 : ℝ) (Real.log ((n : ℝ) / (μ * εBar)))]
    positivity

/-- Exact logarithmic multiplicative primal optimality-gap complexity of Algorithm $\mathcal{A}$
for `0 < εBar ≤ 1` (`n ≥ 4`):
1. `adaptiveRestartPrimalOutput A μ εBar ω ∈ nonnegOrthantSet n` for every `ω`,
2. `f(adaptiveRestartPrimalOutput A μ εBar ω) - f(x⋆) ≤ εBar * |f(x⋆)|` almost surely,
3. expected operations `≤ 3466 * nnz(A) * (log n + √n / μ) * log(n / (μ * εBar))`. -/
theorem adaptiveRestart_primal_and_ops_of_le_one {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {μ εBar : ℝ} {xStar : EuclideanSpace ℝ (Fin n)} (hA : IsNNLSPlusMatrix A)
    (hμ : IsNNLSErrorBoundConst A μ) (hxStar : IsScaledNNLSOpt A xStar) (hn : 4 ≤ n)
    (hε : 0 < εBar) (hε_le : εBar ≤ 1) :
    (∀ ω, adaptiveRestartPrimalOutput A μ εBar ω ∈ nonnegOrthantSet n) ∧
      (∀ᵐ ω ∂(restartMeasure n),
        scaledObj A (adaptiveRestartPrimalOutput A μ εBar ω) - scaledObj A xStar ≤
          εBar * |scaledObj A xStar|) ∧
      (∫ ω, (adaptiveRestartPrimalOps A μ εBar ω : ℝ) ∂(restartMeasure n) ≤
        3466 * (matrixNNZ A : ℝ) * (Real.log (n : ℝ) + Real.sqrt (n : ℝ) / μ) *
          Real.log ((n : ℝ) / (μ * εBar))) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hfeas, hae, hops⟩ := adaptiveRestart_primal_and_ops hA hμ hxStar hn hε
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hμ_pos : 0 < μ := hμ.pos
  have hμ_le : μ ≤ 1 := hμ.le_one hA
  have hμε_le1 : μ * εBar ≤ 1 := by nlinarith
  have hlog_ge : 1 ≤ Real.log ((n : ℝ) / (μ * εBar)) := (one_lt_log_of_four_le hn).le.trans
    (Real.log_le_log hn_pos ((le_div_iff₀ (mul_pos hμ_pos hε)).mpr (by nlinarith)))
  rw [max_eq_right hlog_ge] at hops
  exact ⟨hfeas, hae, hops⟩

/-- Asymptotic small-tolerance multiplicative primal complexity bound (`n ≥ 4`, `0 < εBar ≤ μ / n`):
1. `adaptiveRestartPrimalOutput A μ εBar ω ∈ nonnegOrthantSet n` for every `ω`,
2. `f(adaptiveRestartPrimalOutput A μ εBar ω) - f(x⋆) ≤ εBar * |f(x⋆)|` almost surely,
3. expected operations `≤ 6932 * nnz(A) * (log n + √n / μ) * log(1 / εBar)`. -/
theorem adaptiveRestart_primal_and_ops_small_eps {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {μ εBar : ℝ} {xStar : EuclideanSpace ℝ (Fin n)} (hA : IsNNLSPlusMatrix A)
    (hμ : IsNNLSErrorBoundConst A μ) (hxStar : IsScaledNNLSOpt A xStar) (hn : 4 ≤ n)
    (hε : 0 < εBar) (hε_small : εBar ≤ μ / (n : ℝ)) :
    (∀ ω, adaptiveRestartPrimalOutput A μ εBar ω ∈ nonnegOrthantSet n) ∧
      (∀ᵐ ω ∂(restartMeasure n),
        scaledObj A (adaptiveRestartPrimalOutput A μ εBar ω) - scaledObj A xStar ≤
          εBar * |scaledObj A xStar|) ∧
      (∫ ω, (adaptiveRestartPrimalOps A μ εBar ω : ℝ) ∂(restartMeasure n) ≤
        6932 * (matrixNNZ A : ℝ) * (Real.log (n : ℝ) + Real.sqrt (n : ℝ) / μ) *
          Real.log (1 / εBar)) := by
  have : NeZero n := ⟨by omega⟩
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hμ_pos : 0 < μ := hμ.pos
  have hμ_le : μ ≤ 1 := hμ.le_one hA
  have hlog_n : 1 < Real.log (n : ℝ) := one_lt_log_of_four_le hn
  obtain ⟨hfeas, hae, hops⟩ := adaptiveRestart_primal_and_ops_of_le_one hA hμ hxStar hn hε
    (hε_small.trans ((div_le_iff₀ hn_pos).mpr (by linarith)))
  have hratio_le : (n : ℝ) / (μ * εBar) ≤ (1 / εBar) ^ 2 := by
    have hmul : εBar * (n : ℝ) ≤ μ := (le_div_iff₀ hn_pos).mp hε_small
    have hinv : (n : ℝ) / μ ≤ 1 / εBar := (div_le_div_iff₀ hμ_pos hε).mpr (by linarith)
    calc (n : ℝ) / (μ * εBar)
        = ((n : ℝ) / μ) * (1 / εBar) := by field_simp [hμ_pos.ne', hε.ne']
      _ ≤ (1 / εBar) * (1 / εBar) := mul_le_mul_of_nonneg_right hinv (by positivity)
      _ = (1 / εBar) ^ 2 := (sq _).symm
  have hlog_le : Real.log ((n : ℝ) / (μ * εBar)) ≤ 2 * Real.log (1 / εBar) :=
    (Real.log_le_log (by positivity) hratio_le).trans_eq (by rw [Real.log_pow]; norm_num)
  exact ⟨hfeas, hae, (hops.trans (mul_le_mul_of_nonneg_left hlog_le (by positivity))).trans_eq
    (by ring)⟩

/-- Binder-free specialization of `adaptiveRestart_primal_and_ops_of_le_one` directly to
`nnlsErrorModulus A` (`n ≥ 4`, `0 < εBar ≤ 1`). -/
theorem adaptiveRestart_primal_and_ops_modulus_of_le_one {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {εBar : ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hA : IsNNLSPlusMatrix A) (hxStar : IsScaledNNLSOpt A xStar) (hn : 4 ≤ n)
    (hε : 0 < εBar) (hε_le : εBar ≤ 1) :
    let μ := nnlsErrorModulus A
    (∀ ω, adaptiveRestartPrimalOutput A μ εBar ω ∈ nonnegOrthantSet n) ∧
      (∀ᵐ ω ∂(restartMeasure n),
        scaledObj A (adaptiveRestartPrimalOutput A μ εBar ω) - scaledObj A xStar ≤
          εBar * |scaledObj A xStar|) ∧
      (∫ ω, (adaptiveRestartPrimalOps A μ εBar ω : ℝ) ∂(restartMeasure n) ≤
        3466 * (matrixNNZ A : ℝ) * (Real.log (n : ℝ) + Real.sqrt (n : ℝ) / μ) *
          Real.log ((n : ℝ) / (μ * εBar))) :=
  adaptiveRestart_primal_and_ops_of_le_one hA (isNNLSErrorBoundConst_nnlsErrorModulus hA)
    hxStar hn hε hε_le

/-- Binder-free specialization of `adaptiveRestart_primal_and_ops_small_eps` directly to
`nnlsErrorModulus A` (`n ≥ 4`, `0 < εBar ≤ nnlsErrorModulus A / n`). -/
theorem adaptiveRestart_primal_and_ops_modulus_small_eps {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {εBar : ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hA : IsNNLSPlusMatrix A) (hxStar : IsScaledNNLSOpt A xStar) (hn : 4 ≤ n)
    (hε : 0 < εBar) (hε_small : εBar ≤ nnlsErrorModulus A / (n : ℝ)) :
    let μ := nnlsErrorModulus A
    (∀ ω, adaptiveRestartPrimalOutput A μ εBar ω ∈ nonnegOrthantSet n) ∧
      (∀ᵐ ω ∂(restartMeasure n),
        scaledObj A (adaptiveRestartPrimalOutput A μ εBar ω) - scaledObj A xStar ≤
          εBar * |scaledObj A xStar|) ∧
      (∫ ω, (adaptiveRestartPrimalOps A μ εBar ω : ℝ) ∂(restartMeasure n) ≤
        6932 * (matrixNNZ A : ℝ) * (Real.log (n : ℝ) + Real.sqrt (n : ℝ) / μ) *
          Real.log (1 / εBar)) :=
  adaptiveRestart_primal_and_ops_small_eps hA (isNNLSErrorBoundConst_nnlsErrorModulus hA)
    hxStar hn hε hε_small

/-- General positive-`c` multiplicative primal complexity guarantee of Algorithm $\mathcal{A}$ for
`quadNNLSObj A c` (`n ≥ 4`, `0 < εBar ≤ 1`, `∀ j, 0 < c j`): running `adaptiveRestartPrimalOutput`
on `rescaleCols A c` with `μ = nnlsErrorModulus (rescaleCols A c)` and applying `unscaleVec c`
returns `x̃ ∈ nonnegOrthantSet n` satisfying `f̄(x̃) - f̄(x⋆) ≤ εBar * |f̄(x⋆)|` almost surely with
expected sparse operations (including `n` final coordinate divisions) at most
`3467 * matrixNNZ A * (log n + √n / μ) * log(n / (μ * εBar))`. -/
theorem adaptiveRestart_quadNNLSObj_of_le_one {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {c xStar : EuclideanSpace ℝ (Fin n)} {εBar : ℝ} (hA : IsNNLSPlusMatrix A)
    (hc : ∀ j, 0 < c j) (hxStar_nn : xStar ∈ nonnegOrthantSet n)
    (hxStar_min : ∀ x ∈ nonnegOrthantSet n, quadNNLSObj A c xStar ≤ quadNNLSObj A c x)
    (hn : 4 ≤ n) (hε : 0 < εBar) (hε_le : εBar ≤ 1) :
    let Ac := rescaleCols A c
    let μ := nnlsErrorModulus Ac
    let out := fun ω ↦ unscaleVec c (adaptiveRestartPrimalOutput Ac μ εBar ω)
    (∀ ω, out ω ∈ nonnegOrthantSet n) ∧
      (∀ᵐ ω ∂(restartMeasure n),
        quadNNLSObj A c (out ω) - quadNNLSObj A c xStar ≤ εBar * |quadNNLSObj A c xStar|) ∧
      (∫ ω, ((adaptiveRestartPrimalOps Ac μ εBar ω + n : ℕ) : ℝ) ∂(restartMeasure n) ≤
        3467 * (matrixNNZ A : ℝ) * (Real.log (n : ℝ) + Real.sqrt (n : ℝ) / μ) *
          Real.log ((n : ℝ) / (μ * εBar))) := by
  have : NeZero n := ⟨by omega⟩
  set Ac := rescaleCols A c
  set μ := nnlsErrorModulus Ac
  have hAc : IsNNLSPlusMatrix Ac := hA.rescaleCols hc
  have hμ : IsNNLSErrorBoundConst Ac μ := isNNLSErrorBoundConst_nnlsErrorModulus hAc
  have hxStar_scaled : IsScaledNNLSOpt Ac (rescaleVec c xStar) :=
    (isScaledNNLSOpt_rescaleCols_iff A hc).mpr ⟨hxStar_nn, hxStar_min⟩
  obtain ⟨hfeas, hae, hops⟩ :=
    adaptiveRestart_primal_and_ops_of_le_one hAc hμ hxStar_scaled hn hε hε_le
  refine ⟨fun ω ↦ unscaleVec_mem_nonnegOrthantSet hc (hfeas ω), ?_, ?_⟩
  · filter_upwards [hae] with ω hω
    have hval : quadNNLSObj A c (unscaleVec c (adaptiveRestartPrimalOutput Ac μ εBar ω)) =
        scaledObj Ac (adaptiveRestartPrimalOutput Ac μ εBar ω) := by
      rw [← scaledObj_rescaleCols_rescaleVec A hc, rescaleVec_unscaleVec hc]
    have hopt : quadNNLSObj A c xStar = scaledObj Ac (rescaleVec c xStar) :=
      (scaledObj_rescaleCols_rescaleVec A hc xStar).symm
    rw [hval, hopt]
    exact hω
  · have hint := integrable_adaptiveRestartPrimalOps hAc hμ hn hε
    simp_rw [Nat.cast_add]
    rw [integral_add hint (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
      one_mul]
    rw [matrixNNZ_rescaleCols A hc] at hops
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hμ_pos : 0 < μ := hμ.pos
    have hμ_le : μ ≤ 1 := hμ.le_one hAc
    have hμε_le1 : μ * εBar ≤ 1 := by nlinarith
    have hlog_n : 1 < Real.log (n : ℝ) := one_lt_log_of_four_le hn
    have hlog_ge : 1 ≤ Real.log ((n : ℝ) / (μ * εBar)) := hlog_n.le.trans
      (Real.log_le_log hn_pos ((le_div_iff₀ (mul_pos hμ_pos hε)).mpr (by nlinarith)))
    have hfac1 : 1 ≤ Real.log (n : ℝ) + Real.sqrt (n : ℝ) / μ := by
      have : 0 ≤ Real.sqrt (n : ℝ) / μ := by positivity
      linarith
    have hnnz : (n : ℝ) ≤ (matrixNNZ A : ℝ) := Nat.cast_le.mpr hA.le_matrixNNZ
    have hn_le : (n : ℝ) ≤ (matrixNNZ A : ℝ) * (Real.log (n : ℝ) + Real.sqrt (n : ℝ) / μ) *
        Real.log ((n : ℝ) / (μ * εBar)) := by
      calc (n : ℝ)
          ≤ (matrixNNZ A : ℝ) := hnnz
        _ ≤ (matrixNNZ A : ℝ) * ((Real.log (n : ℝ) + Real.sqrt (n : ℝ) / μ) *
              Real.log ((n : ℝ) / (μ * εBar))) :=
            le_mul_of_one_le_right (Nat.cast_nonneg _) (by nlinarith)
        _ = (matrixNNZ A : ℝ) * (Real.log (n : ℝ) + Real.sqrt (n : ℝ) / μ) *
              Real.log ((n : ℝ) / (μ * εBar)) := by ring
    linarith

/-- General positive-`c` small-tolerance linear-convergence complexity guarantee for
`quadNNLSObj A c` (`n ≥ 4`, `0 < εBar ≤ μ / n`, `∀ j, 0 < c j`): returns
`x̃ ∈ nonnegOrthantSet n` satisfying `f̄(x̃) - f̄(x⋆) ≤ εBar * |f̄(x⋆)|` almost surely in at most
`6934 * matrixNNZ A * (log n + √n / μ) * log(1 / εBar)` expected arithmetic operations. -/
theorem adaptiveRestart_quadNNLSObj_small_eps {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {c xStar : EuclideanSpace ℝ (Fin n)} {εBar : ℝ} (hA : IsNNLSPlusMatrix A)
    (hc : ∀ j, 0 < c j) (hxStar_nn : xStar ∈ nonnegOrthantSet n)
    (hxStar_min : ∀ x ∈ nonnegOrthantSet n, quadNNLSObj A c xStar ≤ quadNNLSObj A c x)
    (hn : 4 ≤ n) (hε : 0 < εBar)
    (hε_small : εBar ≤ nnlsErrorModulus (rescaleCols A c) / (n : ℝ)) :
    let Ac := rescaleCols A c
    let μ := nnlsErrorModulus Ac
    let out := fun ω ↦ unscaleVec c (adaptiveRestartPrimalOutput Ac μ εBar ω)
    (∀ ω, out ω ∈ nonnegOrthantSet n) ∧
      (∀ᵐ ω ∂(restartMeasure n),
        quadNNLSObj A c (out ω) - quadNNLSObj A c xStar ≤ εBar * |quadNNLSObj A c xStar|) ∧
      (∫ ω, ((adaptiveRestartPrimalOps Ac μ εBar ω + n : ℕ) : ℝ) ∂(restartMeasure n) ≤
        6934 * (matrixNNZ A : ℝ) * (Real.log (n : ℝ) + Real.sqrt (n : ℝ) / μ) *
          Real.log (1 / εBar)) := by
  have : NeZero n := ⟨by omega⟩
  set Ac := rescaleCols A c
  set μ := nnlsErrorModulus Ac
  have hAc : IsNNLSPlusMatrix Ac := hA.rescaleCols hc
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hμ_pos : 0 < μ := nnlsErrorModulus_pos hAc
  have hμ_le : μ ≤ 1 := nnlsErrorModulus_le_one hAc
  have hlog_n : 1 < Real.log (n : ℝ) := one_lt_log_of_four_le hn
  obtain ⟨hfeas, hae, hops⟩ := adaptiveRestart_quadNNLSObj_of_le_one hA hc hxStar_nn hxStar_min
    hn hε (hε_small.trans ((div_le_iff₀ hn_pos).mpr (by linarith)))
  have hratio_le : (n : ℝ) / (μ * εBar) ≤ (1 / εBar) ^ 2 := by
    have hmul : εBar * (n : ℝ) ≤ μ := (le_div_iff₀ hn_pos).mp hε_small
    have hinv : (n : ℝ) / μ ≤ 1 / εBar := (div_le_div_iff₀ hμ_pos hε).mpr (by linarith)
    calc (n : ℝ) / (μ * εBar)
        = ((n : ℝ) / μ) * (1 / εBar) := by field_simp [hμ_pos.ne', hε.ne']
      _ ≤ (1 / εBar) * (1 / εBar) := mul_le_mul_of_nonneg_right hinv (by positivity)
      _ = (1 / εBar) ^ 2 := (sq _).symm
  have hlog_le : Real.log ((n : ℝ) / (μ * εBar)) ≤ 2 * Real.log (1 / εBar) :=
    (Real.log_le_log (by positivity) hratio_le).trans_eq (by rw [Real.log_pow]; norm_num)
  exact ⟨hfeas, hae, (hops.trans (mul_le_mul_of_nonneg_left hlog_le (by positivity))).trans_eq
    (by ring)⟩

end RestartComplexity

/-! ### Underdetermined intended-domain non-vacuity witness (`3 × 4`) -/

section UnderdeterminedWitness

/-- Concrete intended-domain non-vacuity witness on a genuinely underdetermined `3 × 4`
(`m = 3 < 4 = n`) non-degenerate nonnegative matrix `A = [I_3 | 1_3]`, verifying
`IsNondegenerateNNMatrix`, `IsNNLSPlusMatrix`, nontrivial kernel (non-strong convexity),
`0 < nnlsErrorModulus A ≤ 1`, and the main natural-residual and primal complexity guarantees. -/
theorem finThreeFour_underdetermined_adaptiveRestart_witness :
    let A : Matrix (Fin 3) (Fin 4) ℝ :=
      Matrix.of ![![1, 0, 0, 1], ![0, 1, 0, 1], ![0, 0, 1, 1]]
    let μ : ℝ := nnlsErrorModulus A
    IsNondegenerateNNMatrix A ∧ IsNNLSPlusMatrix A ∧
      (∃ v : EuclideanSpace ℝ (Fin 4), v ≠ 0 ∧ A.toEuclideanLin v = 0) ∧
      0 < μ ∧ μ ≤ 1 ∧
      (∀ ω, adaptiveRestartOutput A (1 / 10) 0 ω ∈ optBox A) ∧
      (∀ᵐ ω ∂(restartMeasure 4),
        naturalResidual A (adaptiveRestartOutput A (1 / 10) 0 ω) ≤ 1 / 10) ∧
      (∫ ω, (adaptiveRestartOps A (1 / 10) 0 ω : ℝ) ∂(restartMeasure 4) ≤
        1728 * (matrixNNZ A : ℝ) * (Real.log (4 : ℝ) + Real.sqrt (4 : ℝ) / μ) *
          max 1 (Real.log (naturalResidual A 0 / (1 / 10)))) ∧
      ∃ xStar : EuclideanSpace ℝ (Fin 4), IsScaledNNLSOpt A xStar ∧
        (∀ ω, adaptiveRestartPrimalOutput A μ (1 / 10) ω ∈ nonnegOrthantSet 4) ∧
        (∀ᵐ ω ∂(restartMeasure 4),
          scaledObj A (adaptiveRestartPrimalOutput A μ (1 / 10) ω) - scaledObj A xStar ≤
            (1 / 10 : ℝ) * |scaledObj A xStar|) ∧
        (∫ ω, (adaptiveRestartPrimalOps A μ (1 / 10) ω : ℝ) ∂(restartMeasure 4) ≤
          3466 * (matrixNNZ A : ℝ) * (Real.log (4 : ℝ) + Real.sqrt (4 : ℝ) / μ) *
            Real.log ((4 : ℝ) / (μ * (1 / 10)))) := by
  let A : Matrix (Fin 3) (Fin 4) ℝ :=
    Matrix.of ![![1, 0, 0, 1], ![0, 1, 0, 1], ![0, 0, 1, 1]]
  have hA_nd : IsNondegenerateNNMatrix A := by
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [A],
      fun i ↦ by fin_cases i <;> [exact ⟨0, by norm_num [A]⟩; exact ⟨1, by norm_num [A]⟩;
        exact ⟨2, by norm_num [A]⟩],
      fun j ↦ by fin_cases j <;> [exact ⟨0, by norm_num [A]⟩; exact ⟨1, by norm_num [A]⟩;
        exact ⟨2, by norm_num [A]⟩; exact ⟨0, by norm_num [A]⟩]⟩
  have hA : IsNNLSPlusMatrix A := hA_nd.isNNLSPlusMatrix
  have hker : ∃ v : EuclideanSpace ℝ (Fin 4), v ≠ 0 ∧ A.toEuclideanLin v = 0 :=
    ⟨WithLp.toLp 2 ![1, 1, 1, -1], fun h0 ↦ by
      have h := congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0) h0; norm_num at h,
      by ext i; fin_cases i <;> simp [A, Matrix.toLpLin_apply]⟩
  have hμ := isNNLSErrorBoundConst_nnlsErrorModulus hA
  obtain ⟨hbox, -, hae_res, hops_res⟩ :=
    adaptiveRestart_residual_and_ops hA hμ (by decide) (ε := 1 / 10) (by norm_num)
  obtain ⟨xStar, hxStar⟩ := exists_isScaledNNLSOpt hA
  obtain ⟨hfeas_p, hae_p, hops_p⟩ :=
    adaptiveRestart_primal_and_ops_of_le_one hA hμ hxStar (by decide)
      (εBar := 1 / 10) (by norm_num) (by norm_num)
  exact ⟨hA_nd, hA, hker, nnlsErrorModulus_pos hA, nnlsErrorModulus_le_one hA, hbox, hae_res,
    by simpa using hops_res, ⟨xStar, hxStar, hfeas_p, hae_p, by simpa using hops_p⟩⟩

end UnderdeterminedWitness

end Papers.arxiv_2203_03808
