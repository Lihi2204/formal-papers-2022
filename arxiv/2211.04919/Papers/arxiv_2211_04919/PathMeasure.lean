module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jader E. Brasil, Elismar R. Oliveira,
   Rafael Rigão Souza, "Thermodynamic formalism for general iterated function systems with
   measures", arXiv:2211.04919, https://arxiv.org/abs/2211.04919. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Authors: Jader E. Brasil, Elismar R. Oliveira, Rafael Rigão Souza.
Title: "Thermodynamic formalism for general iterated function systems with measures",
arXiv:2211.04919 (arXiv:2211.04919v1), https://arxiv.org/abs/2211.04919.
Copyright © 2022 Jader E. Brasil, Elismar R. Oliveira, Rafael Rigão Souza.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Provided without warranties; see Section 5 (Disclaimer of Warranties and Limitation of
Liability) of CC BY 4.0. This Lean 4 module is an AI-generated formalization adapted from
the source preprint. No endorsement by the original authors is implied.
-/

public import Mathlib.Probability.Kernel.Composition.CompProd
public import Papers.arxiv_2211_04919.TransferOperator
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Iterated Path Kernels and Path Measures for IFSm

Formalization of Proposition 2.2 and Remark 2.3 from Section 2 of Jader E. Brasil, Elismar R.
Oliveira, and Rafael Rigão Souza, *Thermodynamic
formalism for general iterated function systems with measures* (`arXiv:2211.04919v1`,
https://arxiv.org/abs/2211.04919).

## Main declarations

- `ifsPathKernel`, `ifsPathMeasure`: recursive $N$-step transition kernel and path measure $P_x^q$
  on $\Theta^N$.
- `lintegral_ifsPathMeasure_succ`, `integral_ifsPathMeasure_succ`, `ifsPathMeasure_univ_pi_succ`,
  `ifsPathMeasure_real_univ_pi_succ`, `measurable_ifsPathMeasure_univ_pi`: step disintegration,
  cylinder product formulas, and Borel measurability.
- `ifsTransferOp_pow_eq_integral_ifsPathMeasure`,
  `ifsTransferOp_pow_one_eq_integral_ifsPathMeasure`, `ifsTransferOp_pow_one_eq_measureReal_univ`:
  $N$-step orbit expectation formulas for $B_q^N(f)$ and $B_q^N(1)(x)$.

## Source correspondence

- `arXiv:2211.04919v1`, Section 2, Proposition 2.2 and
  Remark 2.3: `ifsPathKernel`, `ifsPathMeasure`, `integral_ifsPathMeasure_succ`,
  `ifsPathMeasure_univ_pi_succ`, `ifsPathMeasure_real_univ_pi_succ`,
  `measurable_ifsPathMeasure_univ_pi`, `ifsTransferOp_pow_eq_integral_ifsPathMeasure`,
  `ifsTransferOp_pow_one_eq_integral_ifsPathMeasure`, `ifsTransferOp_pow_one_eq_measureReal_univ`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace Papers.arxiv_2211_04919

/-! ### 5. Iterated Path Kernel & Path Measure $P_x^q$ on $\Theta^N$ -/

section PathMeasure

private def finConsMeasurableEquiv {Θ : Type*} [MeasurableSpace Θ] (N : ℕ) :
    (Θ × (Fin N → Θ)) ≃ᵐ (Fin (N + 1) → Θ) where
  toFun p := Fin.cons p.1 p.2
  invFun ω := (ω 0, Fin.tail ω)
  left_inv p := by simp
  right_inv ω := by simp
  measurable_toFun := by
    rw [measurable_pi_iff]
    intro i
    refine Fin.cases ?_ ?_ i
    · exact measurable_fst
    · intro j
      exact (measurable_pi_apply j).comp measurable_snd
  measurable_invFun :=
    (measurable_pi_apply 0).prodMk
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.succ)

section GeneralPathKernel

variable {Θ X : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ]
  [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace (Θ × X)] [BorelSpace X]

/-- Recursive $N$-step path kernel $X \to \mathcal{M}(\Theta^N)$ of an `IFSm` $(\tau, q)$:
for $N = 0$ it is the constant Dirac mass at the empty tuple, and for $N + 1$ it samples
$\theta_0 \sim q_x$ and $(\theta_1, \dots, \theta_N) \sim P_{\tau_{\theta_0}(x)}^q$, concatenated
via `Fin.cons`. -/
noncomputable def ifsPathKernel {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) : (N : ℕ) → Kernel X (Fin N → Θ)
  | 0 => Kernel.const X (Measure.dirac Fin.elim0)
  | N + 1 =>
    Kernel.map
      (hR.kernel ⊗ₖ
        Kernel.comap (ifsPathKernel hR N) (fun p : X × Θ ↦ τ p.2 p.1)
          hR.isContinuousIFS.measurable_uncurry_swap)
      (fun p : Θ × (Fin N → Θ) ↦ Fin.cons p.1 p.2)

@[simp, grind =]
theorem ifsPathKernel_zero {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) :
    ifsPathKernel hR 0 = Kernel.const X (Measure.dirac Fin.elim0) := by
  rfl

theorem ifsPathKernel_succ {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) (N : ℕ) :
    ifsPathKernel hR (N + 1) =
      Kernel.map
        (hR.kernel ⊗ₖ
          Kernel.comap (ifsPathKernel hR N) (fun p : X × Θ ↦ τ p.2 p.1)
            hR.isContinuousIFS.measurable_uncurry_swap)
        (fun p : Θ × (Fin N → Θ) ↦ Fin.cons p.1 p.2) := by
  rfl

/-- For every horizon $N \in \mathbb{N}$, `ifsPathKernel hR N` is a finite transition kernel. -/
instance instIsFiniteKernelIfsPathKernel {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) (N : ℕ) :
    IsFiniteKernel (ifsPathKernel hR N) := by
  induction N with
  | zero =>
    rw [ifsPathKernel_zero]
    infer_instance
  | succ N ih =>
    rw [ifsPathKernel_succ]
    infer_instance

/-- For a normalized `IFSm`, `ifsPathKernel hR.isMeasuredIFS N` is a Markov kernel for all $N$. -/
theorem IsNormalizedMeasuredIFS.isMarkovKernel_ifsPathKernel {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsNormalizedMeasuredIFS τ q) (N : ℕ) :
    IsMarkovKernel (ifsPathKernel hR.isMeasuredIFS N) := by
  have : IsMarkovKernel hR.isMeasuredIFS.kernel := hR.isMarkovKernel
  induction N with
  | zero =>
    rw [ifsPathKernel_zero]
    infer_instance
  | succ N ih =>
    rw [ifsPathKernel_succ]
    exact Kernel.IsMarkovKernel.map _ (finConsMeasurableEquiv N).measurable

/-- The $N$-step path measure $P_x^q$ on $\Theta^N$ starting from $x \in X$ for an `IFSm`
$(\tau, q)$. -/
noncomputable def ifsPathMeasure {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) (N : ℕ) (x : X) : Measure (Fin N → Θ) :=
  ifsPathKernel hR N x

theorem ifsPathMeasure_def {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) (N : ℕ) (x : X) :
    ifsPathMeasure hR N x = ifsPathKernel hR N x := by
  rfl

@[simp, grind =]
theorem ifsPathMeasure_zero {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) (x : X) :
    ifsPathMeasure hR 0 x = Measure.dirac Fin.elim0 := by
  simp [ifsPathMeasure_def]

/-- Each path measure $P_x^q$ on $\Theta^N$ is a finite measure. -/
instance instIsFiniteMeasureIfsPathMeasure {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) (N : ℕ) (x : X) :
    IsFiniteMeasure (ifsPathMeasure hR N x) := by
  rw [ifsPathMeasure_def]
  infer_instance

/-- For a normalized `IFSm`, each path measure $P_x^q$ on $\Theta^N$ is a probability measure. -/
theorem IsNormalizedMeasuredIFS.isProbabilityMeasure_ifsPathMeasure
    {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsNormalizedMeasuredIFS τ q) (N : ℕ) (x : X) :
    IsProbabilityMeasure (ifsPathMeasure hR.isMeasuredIFS N x) := by
  have := hR.isMarkovKernel_ifsPathKernel N
  rw [ifsPathMeasure_def]
  infer_instance

/-- Zero-step Lebesgue integral against $P_x^q$ on $\Theta^0$. -/
@[grind =]
theorem lintegral_ifsPathMeasure_zero {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) (x : X) (F : (Fin 0 → Θ) → ℝ≥0∞) :
    ∫⁻ ω, F ω ∂ifsPathMeasure hR 0 x = F Fin.elim0 := by
  have hF : F = fun _ ↦ F Fin.elim0 := funext fun ω ↦ congrArg F (Subsingleton.elim ω Fin.elim0)
  rw [ifsPathMeasure_zero, hF]
  simp

/-- Step recursive Lebesgue integral formula for $P_x^q$ on $\Theta^{N+1}$. -/
theorem lintegral_ifsPathMeasure_succ {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) (N : ℕ) (x : X) {F : (Fin (N + 1) → Θ) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ ω, F ω ∂ifsPathMeasure hR (N + 1) x =
      ∫⁻ θ₀, (∫⁻ ω', F (Fin.cons θ₀ ω') ∂ifsPathMeasure hR N (τ θ₀ x)) ∂q x := by
  let η : Kernel (X × Θ) (Fin N → Θ) :=
    Kernel.comap (ifsPathKernel hR N) (fun p : X × Θ ↦ τ p.2 p.1)
      hR.isContinuousIFS.measurable_uncurry_swap
  have hmap : ifsPathMeasure hR (N + 1) x =
      ((hR.kernel ⊗ₖ η) x).map (finConsMeasurableEquiv N) := by
    rw [ifsPathMeasure_def, ifsPathKernel_succ]
    exact Kernel.map_apply _ (finConsMeasurableEquiv N).measurable x
  have hFm : Measurable (fun a : Θ × (Fin N → Θ) ↦ F (finConsMeasurableEquiv N a)) :=
    hF.comp (finConsMeasurableEquiv N).measurable
  rw [hmap, (finConsMeasurableEquiv N).measurableEmbedding.lintegral_map,
    Kernel.lintegral_compProd hR.kernel η x hFm]
  simp [η, ifsPathMeasure_def, finConsMeasurableEquiv]

/-- Zero-step Bochner integral against $P_x^q$ on $\Theta^0$. -/
@[grind =]
theorem integral_ifsPathMeasure_zero {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) (x : X) (F : (Fin 0 → Θ) → ℝ) :
    ∫ ω, F ω ∂ifsPathMeasure hR 0 x = F Fin.elim0 := by
  have hF : F = fun _ ↦ F Fin.elim0 := funext fun ω ↦ congrArg F (Subsingleton.elim ω Fin.elim0)
  rw [ifsPathMeasure_zero, hF]
  simp

/-- Step recursive Bochner integral formula for any integrable observable
$F : \Theta^{N+1} \to \mathbb{R}$ against the path measure $P_x^q$:
$\int_{\Theta^{N+1}} F(\omega) \, dP_x^q(\omega) =
\int_\Theta \left(\int_{\Theta^N} F(\theta_0, \omega') \,
dP_{\tau_{\theta_0}(x)}^q(\omega')\right) dq_x(\theta_0)$. -/
theorem integral_ifsPathMeasure_succ {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) (N : ℕ) (x : X) {F : (Fin (N + 1) → Θ) → ℝ}
    (hF : Integrable F (ifsPathMeasure hR (N + 1) x)) :
    ∫ ω, F ω ∂ifsPathMeasure hR (N + 1) x =
      ∫ θ₀, (∫ ω', F (Fin.cons θ₀ ω') ∂ifsPathMeasure hR N (τ θ₀ x)) ∂q x := by
  let η : Kernel (X × Θ) (Fin N → Θ) :=
    Kernel.comap (ifsPathKernel hR N) (fun p : X × Θ ↦ τ p.2 p.1)
      hR.isContinuousIFS.measurable_uncurry_swap
  have hmap : ifsPathMeasure hR (N + 1) x =
      ((hR.kernel ⊗ₖ η) x).map (finConsMeasurableEquiv N) := by
    rw [ifsPathMeasure_def, ifsPathKernel_succ]
    exact Kernel.map_apply _ (finConsMeasurableEquiv N).measurable x
  have hF' : Integrable (fun a : Θ × (Fin N → Θ) ↦ F (finConsMeasurableEquiv N a))
      ((hR.kernel ⊗ₖ η) x) := by
    change Integrable (F ∘ finConsMeasurableEquiv N) ((hR.kernel ⊗ₖ η) x)
    rwa [← (finConsMeasurableEquiv N).measurableEmbedding.integrable_map_iff, ← hmap]
  rw [hmap, (finConsMeasurableEquiv N).measurableEmbedding.integral_map,
    ProbabilityTheory.integral_compProd hF']
  simp [η, ifsPathMeasure_def, finConsMeasurableEquiv]

/-- Any measurable bounded real function on $\Theta^N$ is integrable against $P_x^q$. -/
theorem integrable_ifsPathMeasure_of_bounded {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) (N : ℕ) (x : X) {F : (Fin N → Θ) → ℝ}
    (hF_meas : Measurable F) {C : ℝ} (hF_bdd : ∀ ω, ‖F ω‖ ≤ C) :
    Integrable F (ifsPathMeasure hR N x) :=
  (integrable_const C).mono' hF_meas.aestronglyMeasurable (Filter.Eventually.of_forall hF_bdd)

/-- Measurability of $x \mapsto P_x^q(E)$ for any measurable event $E \subseteq \Theta^N$. -/
theorem measurable_ifsPathMeasure_apply {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) (N : ℕ) {E : Set (Fin N → Θ)} (hE : MeasurableSet E) :
    Measurable (fun x : X ↦ ifsPathMeasure hR N x E) := by
  simp_rw [ifsPathMeasure_def]
  exact Kernel.measurable_coe (ifsPathKernel hR N) hE

/-- Measurability of cylinder masses $x \mapsto P_x^q(\Theta_0 \times \dots \times \Theta_{N-1})$
in `ℝ≥0∞` for measurable sets $\Theta_i \subseteq \Theta$. -/
theorem measurable_ifsPathMeasure_univ_pi {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) (N : ℕ) {S : Fin N → Set Θ} (hS : ∀ i, MeasurableSet (S i)) :
    Measurable (fun x : X ↦ ifsPathMeasure hR N x (Set.univ.pi S)) :=
  measurable_ifsPathMeasure_apply hR N (MeasurableSet.univ_pi hS)

/-- Measurability of real cylinder masses
$x \mapsto (P_x^q).real(\Theta_0 \times \dots \times \Theta_{N-1})$. -/
theorem measurable_ifsPathMeasure_real_univ_pi {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) (N : ℕ) {S : Fin N → Set Θ} (hS : ∀ i, MeasurableSet (S i)) :
    Measurable (fun x : X ↦ (ifsPathMeasure hR N x).real (Set.univ.pi S)) :=
  (measurable_ifsPathMeasure_univ_pi hR N hS).ennreal_toReal

/-- Cylinder product recurrence in `ℝ≥0∞` for the path measure $P_x^q$:
$P_x^q(\Theta_0 \times \dots \times \Theta_N) =
\int_{\Theta_0} P_{\tau_{\theta_0}(x)}^q(\Theta_1 \times \dots \times \Theta_N) \,
dq_x(\theta_0)$. -/
theorem ifsPathMeasure_univ_pi_succ {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) (N : ℕ) (x : X) {S : Fin (N + 1) → Set Θ}
    (hS : ∀ i, MeasurableSet (S i)) :
    ifsPathMeasure hR (N + 1) x (Set.univ.pi S) =
      ∫⁻ θ₀ in S 0, ifsPathMeasure hR N (τ θ₀ x) (Set.univ.pi (Fin.tail S)) ∂q x := by
  have hpre : (fun p : Θ × (Fin N → Θ) ↦ Fin.cons p.1 p.2) ⁻¹' Set.univ.pi S =
      S 0 ×ˢ Set.univ.pi (Fin.tail S) := by
    ext ⟨θ₀, ω'⟩
    simp [Set.mem_pi, Fin.forall_fin_succ, Fin.tail]
  have hmeas_cons :
      Measurable (fun p : Θ × (Fin N → Θ) ↦ (Fin.cons p.1 p.2 : Fin (N + 1) → Θ)) := by
    simpa [finConsMeasurableEquiv] using (finConsMeasurableEquiv N).measurable
  rw [ifsPathMeasure_def, ifsPathKernel_succ,
    Kernel.map_apply' _ hmeas_cons x (MeasurableSet.univ_pi hS), hpre,
    Kernel.compProd_apply_prod (hS 0) (MeasurableSet.univ_pi (t := Fin.tail S) fun i ↦ hS i.succ)]
  simp [ifsPathMeasure_def]

/-- Real-valued cylinder product recurrence for the path measure $P_x^q$:
$(P_x^q).real(\Theta_0 \times \dots \times \Theta_N) =
\int_{\Theta_0} (P_{\tau_{\theta_0}(x)}^q).real(\Theta_1 \times \dots \times \Theta_N) \,
dq_x(\theta_0)$. -/
theorem ifsPathMeasure_real_univ_pi_succ {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) (N : ℕ) (x : X) {S : Fin (N + 1) → Set Θ}
    (hS : ∀ i, MeasurableSet (S i)) :
    (ifsPathMeasure hR (N + 1) x).real (Set.univ.pi S) =
      ∫ θ₀ in S 0, (ifsPathMeasure hR N (τ θ₀ x)).real (Set.univ.pi (Fin.tail S)) ∂q x := by
  have hfin_q : IsFiniteMeasure (q x) := hR.isFiniteMeasure x
  let E : Set (Fin N → Θ) := Set.univ.pi (Fin.tail S)
  have hmeas_θ : Measurable (fun θ₀ : Θ ↦ (ifsPathMeasure hR N (τ θ₀ x)).real E) :=
    (measurable_ifsPathMeasure_real_univ_pi hR N fun i ↦ hS i.succ).comp
      (hR.isContinuousIFS.measurable_uncurry.comp (measurable_id.prodMk measurable_const))
  rw [Measure.real, ifsPathMeasure_univ_pi_succ hR N x hS,
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
      hmeas_θ.aestronglyMeasurable.restrict]
  congr 1
  refine lintegral_congr fun θ₀ ↦ ?_
  rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top (ifsPathMeasure hR N (τ θ₀ x)) E)]

/-- Explicit two-step cylinder formula:
$P_x^q(\Theta_0 \times \Theta_1) =
\int_{\Theta_0} q_{\tau_{\theta_0}(x)}(\Theta_1) \, dq_x(\theta_0)$. -/
theorem ifsPathMeasure_univ_pi_two {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) (x : X) {S : Fin 2 → Set Θ} (hS : ∀ i, MeasurableSet (S i)) :
    ifsPathMeasure hR 2 x (Set.univ.pi S) =
      ∫⁻ θ₀ in S 0, q (τ θ₀ x) (S 1) ∂q x := by
  rw [ifsPathMeasure_univ_pi_succ hR 1 x hS]
  refine setLIntegral_congr_fun (hS 0) fun θ₀ _ ↦ ?_
  rw [ifsPathMeasure_univ_pi_succ hR 0 (τ θ₀ x) (S := Fin.tail S) (fun i ↦ hS i.succ)]
  have huniv : Set.univ.pi (Fin.tail (Fin.tail S)) = (Set.univ : Set (Fin 0 → Θ)) := by
    ext ω
    simp
  simp_rw [huniv, ifsPathMeasure_zero]
  simp [Fin.tail]

end GeneralPathKernel

section TransferOpPowers

variable {Θ X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]

/-- General $N$-step path-integral representation of the iterated transfer operator:
$(B_q^N f)(x) = \int_{\Theta^N} f(\mathrm{ifsOrbit}\,\tau\,x\,\omega) \, dP_x^q(\omega)$ for every
$f \in C(X, \mathbb{R})$ and $x \in X$. -/
theorem ifsTransferOp_pow_eq_integral_ifsPathMeasure {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) (N : ℕ) (f : C(X, ℝ)) (x : X) :
    ((ifsTransferOp hR ^ N) f) x =
      ∫ ω, f (ifsOrbit τ x ω) ∂ifsPathMeasure hR N x := by
  induction N generalizing x with
  | zero => simp
  | succ N ih =>
    have hcont : Continuous (fun ω : Fin (N + 1) → Θ ↦ f (ifsOrbit τ x ω)) :=
      f.continuous.comp ((hR.isContinuousIFS.continuous_ifsOrbit (N + 1)).comp
        (continuous_const.prodMk continuous_id))
    have hint : Integrable (fun ω : Fin (N + 1) → Θ ↦ f (ifsOrbit τ x ω))
        (ifsPathMeasure hR (N + 1) x) :=
      integrable_ifsPathMeasure_of_bounded hR (N + 1) x hcont.measurable
        (fun ω ↦ ContinuousMap.norm_coe_le_norm f (ifsOrbit τ x ω))
    rw [pow_succ', mul_apply_eq_comp, ifsTransferOp_apply,
      integral_ifsPathMeasure_succ hR N x hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ₀ ↦ ?_)
    dsimp only
    rw [ih (τ θ₀ x)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by dsimp only; rw [ifsOrbit_cons])

/-- $N$-th iteration identity for the transfer operator at the constant function $1$:
$(B_q^N 1)(x) = \int_{\Theta^N} 1 \, dP_x^q(\theta_0, \dots, \theta_{N-1})$. -/
theorem ifsTransferOp_pow_one_eq_integral_ifsPathMeasure {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) (N : ℕ) (x : X) :
    ((ifsTransferOp hR ^ N) 1) x = ∫ _, (1 : ℝ) ∂ifsPathMeasure hR N x := by
  simpa using ifsTransferOp_pow_eq_integral_ifsPathMeasure hR N 1 x

/-- Evaluation of $(B_q^N 1)(x)$ as the real total mass $(P_x^q).real(\Theta^N)$ of the $N$-step
path measure. -/
theorem ifsTransferOp_pow_one_eq_measureReal_univ {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) (N : ℕ) (x : X) :
    ((ifsTransferOp hR ^ N) 1) x = (ifsPathMeasure hR N x).real Set.univ := by
  rw [ifsTransferOp_pow_one_eq_integral_ifsPathMeasure, integral_const, smul_eq_mul, mul_one]

end TransferOpPowers

end PathMeasure

end Papers.arxiv_2211_04919
