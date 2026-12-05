module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aldo Gael Carranza, Sanath Kumar
   Krishnamurthy, Susan Athey, "Flexible and Efficient Contextual Bandits with Heterogeneous
   Treatment Effect Oracles", arXiv:2203.16668 (v1), https://arxiv.org/abs/2203.16668. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16668.ActionKernel
public import Papers.arxiv_2203_16668.RLossDefs
public import Papers.arxiv_2203_16668.Schedules
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-!
# Sequential Stochastic Contextual Bandit Trajectory Process

This module constructs the canonical sequential stochastic contextual bandit trajectory space,
Ionescu-Tulcea transition kernels (`hteigwStepKernel`), trajectory probability measure
(`hteigwTrajMeasure`), safety-check status (`isSafeThrough`, `lastSafeEpoch`), active epoch and
kernel extractors (`trajEpochKernel`, `trajActiveKernel`), and the high-probability good-oracle
event `eventReg` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2203_16668.RoundObs`, `Papers.arxiv_2203_16668.obsToData`,
  `Papers.arxiv_2203_16668.roundObsMeasure`, `Papers.arxiv_2203_16668.roundObsKernel`:
  single-round observation space $(x, r, a)$, observable-data projection $(x, a, r(a))$, and
  conditional round-observation kernels.
- `Papers.arxiv_2203_16668.TrajState`, `Papers.arxiv_2203_16668.histObs`,
  `Papers.arxiv_2203_16668.trajObs`, `Papers.arxiv_2203_16668.histPrefixData`,
  `Papers.arxiv_2203_16668.trajPrefixData`, `Papers.arxiv_2203_16668.epochBatch`,
  `Papers.arxiv_2203_16668.histPrevBatch`, `Papers.arxiv_2203_16668.histBatchObs`:
  Ionescu-Tulcea trajectory state space and prefix/batch dataset extractors.
- `Papers.arxiv_2203_16668.firstTriggerIdx`, `Papers.arxiv_2203_16668.histActiveEpoch`,
  `Papers.arxiv_2203_16668.histActiveModel`, `Papers.arxiv_2203_16668.histActionKernel`,
  `Papers.arxiv_2203_16668.hteigwStepKernel`, `Papers.arxiv_2203_16668.hteigwTrajMeasure`:
  adaptive safety-check state machine, HTEIGW transition kernels, and canonical trajectory
  probability measure.
- `Papers.arxiv_2203_16668.isSafeThrough`, `Papers.arxiv_2203_16668.histSafeThrough`,
  `Papers.arxiv_2203_16668.lastSafeEpoch`, `Papers.arxiv_2203_16668.trajModel`,
  `Papers.arxiv_2203_16668.trajEpochKernel`, `Papers.arxiv_2203_16668.trajActiveKernel`,
  `Papers.arxiv_2203_16668.eventReg`: safety predicates, last safe epoch $\hat{m}$, epoch/active
  kernels, and the good-oracle event $\mathcal{E}_{\mathrm{Reg}}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2203.16668v1`):
- Section 4: `RoundObs`, `TrajState`, `histActiveEpoch`,
  `hteigwStepKernel`, `hteigwTrajMeasure`.
- Appendix B.1, B.3 & B.4: `isSafeThrough`,
  `lastSafeEpoch`, `trajModel`, `trajEpochKernel`, `eventReg`.

## Formalization Notes

- Appendix B.3 & B.4 write confidence
  $\delta' / m^2$ instead of $\delta' / (m+1)^2$; `eventReg` uses
  $\delta_{\mathrm{conf}} / (2(m+1)^2)$ matching `Algorithm 1` (line 267).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Preorder
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2203_16668

/-! ### 1. Single-Round Observation Space and Disintegration -/

section SingleRoundObservation

/-- Single-round full observation $(x_t, r_t, a_t) \in \mathcal{X} \times [0, 1]^{\mathcal{A}}
\times \mathcal{A}$ in the stochastic contextual bandit interaction. -/
abbrev RoundObs (X A : Type*) := (X × (A → unitInterval)) × A

/-- Projection from a full round observation $(x_t, r_t, a_t)$ to the revealed bandit tuple
$(x_t, a_t, r_t(a_t))$. -/
def obsToData {X A : Type*} (q : RoundObs X A) : X × A × unitInterval :=
  (q.1.1, q.2, q.1.2 q.2)

/-- Definitional unfolding of `obsToData`. -/
theorem obsToData_def {X A : Type*} (q : RoundObs X A) :
    obsToData q = (q.1.1, q.2, q.1.2 q.2) := by rfl

/-- Measurability of `obsToData`. -/
@[fun_prop]
theorem measurable_obsToData {X : Type*} [MeasurableSpace X]
    {A : Type*} [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A] :
    Measurable (obsToData (X := X) (A := A)) := by
  refine (measurable_fst.comp measurable_fst).prodMk (measurable_snd.prodMk ?_)
  intro s hs
  have hpre : (fun q : RoundObs X A ↦ q.1.2 q.2) ⁻¹' s =
      ⋃ a : A, ((fun q : RoundObs X A ↦ q.1.2 a) ⁻¹' s) ∩ (Prod.snd ⁻¹' {a}) := by
    ext q; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun a ↦
    ((measurable_pi_apply a).comp (measurable_snd.comp measurable_fst)) hs |>.inter
      (measurable_snd (measurableSet_singleton a))

/-- Joint probability measure of $(x, r, a)$ in a single round when $(x, r) \sim D$ and
$a \sim p(\cdot \mid x)$. -/
def roundObsMeasure {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (D : Measure (X × (A → unitInterval))) (p : Kernel X A) : Measure (RoundObs X A) :=
  D ⊗ₘ (p.comap Prod.fst measurable_fst)

/-- Definitional unfolding of `roundObsMeasure`. -/
theorem roundObsMeasure_def {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (D : Measure (X × (A → unitInterval))) (p : Kernel X A) :
    roundObsMeasure D p = D ⊗ₘ (p.comap Prod.fst measurable_fst) := by rfl

/-- `roundObsMeasure D p` is a probability measure whenever `D` is a probability measure and `p`
is a Markov kernel. -/
instance instIsProbabilityMeasureRoundObsMeasure {X A : Type*} [MeasurableSpace X]
    [MeasurableSpace A] (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (p : Kernel X A) [IsMarkovKernel p] :
    IsProbabilityMeasure (roundObsMeasure D p) := by
  rw [roundObsMeasure_def]
  infer_instance

/-- Pushing `roundObsMeasure D p` forward along `obsToData` recovers `inducedDataDist D p`. -/
theorem map_obsToData_roundObsMeasure {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (D : Measure (X × (A → unitInterval))) (p : Kernel X A) :
    (roundObsMeasure D p).map obsToData = inducedDataDist D p := by
  rw [roundObsMeasure_def, inducedDataDist_def]
  rfl

/-- Parameterized single-round observation kernel `Kernel Θ (RoundObs X A)` induced by `D` and a
parameterized action-selection kernel `p : Kernel (Θ × X) A`. -/
def roundObsKernel {Θ X A : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [MeasurableSpace A] (D : Measure (X × (A → unitInterval)))
    (p : Kernel (Θ × X) A) : Kernel Θ (RoundObs X A) :=
  (Kernel.const Θ D) ⊗ₖ
    (p.comap (fun q : Θ × (X × (A → unitInterval)) ↦ (q.1, q.2.1))
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))

/-- Definitional unfolding of `roundObsKernel`. -/
theorem roundObsKernel_def {Θ X A : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [MeasurableSpace A] (D : Measure (X × (A → unitInterval)))
    (p : Kernel (Θ × X) A) :
    roundObsKernel D p =
      (Kernel.const Θ D) ⊗ₖ
        (p.comap (fun q : Θ × (X × (A → unitInterval)) ↦ (q.1, q.2.1))
          (measurable_fst.prodMk (measurable_fst.comp measurable_snd))) := by rfl

/-- `roundObsKernel D p` is a Markov kernel whenever `D` is a probability measure and `p` is a
Markov kernel. -/
instance instIsMarkovKernelRoundObsKernel {Θ X A : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [MeasurableSpace A] (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (p : Kernel (Θ × X) A) [IsMarkovKernel p] :
    IsMarkovKernel (roundObsKernel D p) := by
  rw [roundObsKernel_def]
  infer_instance

/-- Fiberwise evaluation of `roundObsKernel D p` at `θ` equals `roundObsMeasure` for the fiber
kernel `p(θ, ·)`. -/
theorem roundObsKernel_apply {Θ X A : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [MeasurableSpace A] (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (p : Kernel (Θ × X) A) [IsMarkovKernel p] (θ : Θ) :
    roundObsKernel D p θ =
      roundObsMeasure D (p.comap (Prod.mk θ) measurable_prodMk_left) := by
  ext s hs
  rw [roundObsKernel_def, Kernel.compProd_apply hs, roundObsMeasure_def, Measure.compProd_apply hs]
  simp [Kernel.const_apply, Kernel.comap_apply]

private lemma integrable_of_fintype_obs {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (ν : Measure α) [IsFiniteMeasure ν] (g : α → ℝ) :
    Integrable g ν := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hg : g = fun x ↦ ∑ a : α, Set.indicator ({a} : Set α) (fun _ ↦ g a) x := by
    ext x; simp
  rw [hg]
  refine integrable_finsetSum Finset.univ fun a _ ↦ ?_
  rw [integrable_indicator_iff (measurableSet_singleton a)]
  exact integrableOn_const (hs := measure_ne_top ν {a})

/-- Disintegration of bounded measurable functions against `roundObsMeasure D p`. -/
theorem integral_roundObsMeasure {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (p : Kernel X A) [IsMarkovKernel p]
    {f : RoundObs X A → ℝ} (hf : Integrable f (roundObsMeasure D p)) :
    ∫ z, f z ∂(roundObsMeasure D p) =
      ∫ xr, ∑ a : A, (p xr.1).real {a} * f (xr, a) ∂D := by
  rw [roundObsMeasure_def, Measure.integral_compProd hf]
  refine integral_congr_ae (Eventually.of_forall fun xr ↦ ?_)
  dsimp only
  rw [Kernel.comap_apply, integral_fintype (integrable_of_fintype_obs (p xr.1) _)]
  simp [smul_eq_mul]

end SingleRoundObservation

/-! ### 2. Trajectory State Space and Sequential HTEIGW Process -/

section TrajectoryProcess

/-- State space at step $k \in \mathbb{N}$ of the sequential bandit trajectory: `PUnit` at
initial step $0$, and `RoundObs X A` at every round $k = t \ge 1$. -/
@[expose] def TrajState (X A : Type*) : ℕ → Type _
  | 0 => PUnit
  | _ + 1 => RoundObs X A

/-- Canonical measurable space on `TrajState X A k`. -/
instance instMeasurableSpaceTrajState {X A : Type*} [MeasurableSpace X]
    [MeasurableSpace A] : ∀ k : ℕ, MeasurableSpace (TrajState X A k)
  | 0 => inferInstanceAs (MeasurableSpace PUnit)
  | _ + 1 => inferInstanceAs (MeasurableSpace (RoundObs X A))

/-- Extract the round observation at round $1 \le r \le n$ from a prefix trajectory
$h : \prod_{k \le n} \mathrm{TrajState}\ X\ A\ k$. -/
@[expose] def histObs {X A : Type*} {n : ℕ} (h : Π k : Iic n, TrajState X A k) :
    ∀ r : ℕ, 1 ≤ r → r ≤ n → RoundObs X A
  | 0, hr1, _ => absurd hr1 (by omega)
  | k + 1, _, hrn => h ⟨k + 1, mem_Iic.2 hrn⟩

/-- Evaluating `histObs` at round `k + 1`. -/
@[simp]
theorem histObs_succ {X A : Type*} {n : ℕ} (h : Π k : Iic n, TrajState X A k)
    (k : ℕ) (hr1 : 1 ≤ k + 1) (hrn : k + 1 ≤ n) :
    histObs h (k + 1) hr1 hrn = h ⟨k + 1, mem_Iic.2 hrn⟩ := rfl

/-- Extract the round observation at round $r \ge 1$ from a full trajectory $\omega$. -/
@[expose] def trajObs {X A : Type*} (ω : Π k : ℕ, TrajState X A k) :
    ∀ r : ℕ, 1 ≤ r → RoundObs X A
  | 0, hr1 => absurd hr1 (by omega)
  | k + 1, _ => ω (k + 1)

/-- Extracting round $r$ from `frestrictLe n ω` agrees with `trajObs ω r`. -/
theorem histObs_frestrictLe {X A : Type*} (ω : Π k : ℕ, TrajState X A k)
    {r n : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    histObs (frestrictLe n ω) r hr1 hrn = trajObs ω r hr1 := by
  cases r with
  | zero => omega
  | succ k => rfl

/-- Extracting round $r$ from `frestrictLe₂ hmn h` agrees with extracting from `h`. -/
theorem histObs_frestrictLe₂ {X A : Type*} {m n : ℕ} (hmn : m ≤ n)
    (h : Π k : Iic n, TrajState X A k) {r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    histObs (frestrictLe₂ hmn h) r hr1 hrm = histObs h r hr1 (hrm.trans hmn) := by
  cases r with
  | zero => omega
  | succ k => rfl

/-- Prefix dataset $\Gamma_t = \{(x_s, a_s, r_s(a_s))\}_{s=1}^t$ extracted from a prefix trajectory
up to round $n \ge t$. -/
def histPrefixData {X A : Type*} {n : ℕ} (h : Π k : Iic n, TrajState X A k)
    (t : ℕ) (htn : t ≤ n) : Fin t → X × A × unitInterval :=
  fun j ↦ obsToData (histObs h (j.1 + 1) (by omega) (by have := j.isLt; omega))

/-- Definitional unfolding of `histPrefixData`. -/
theorem histPrefixData_def {X A : Type*} {n : ℕ} (h : Π k : Iic n, TrajState X A k)
    (t : ℕ) (htn : t ≤ n) :
    histPrefixData h t htn =
      fun j ↦ obsToData (histObs h (j.1 + 1) (by omega) (by have := j.isLt; omega)) := by rfl

/-- Prefix dataset $\Gamma_t$ extracted from a full trajectory $\omega$. -/
def trajPrefixData {X A : Type*} (ω : Π k : ℕ, TrajState X A k) (t : ℕ) :
    Fin t → X × A × unitInterval :=
  fun j ↦ obsToData (trajObs ω (j.1 + 1) (by omega))

/-- Definitional unfolding of `trajPrefixData`. -/
theorem trajPrefixData_def {X A : Type*} (ω : Π k : ℕ, TrajState X A k) (t : ℕ) :
    trajPrefixData ω t = fun j ↦ obsToData (trajObs ω (j.1 + 1) (by omega)) := by rfl

/-- Prefix data of `frestrictLe n ω` equals `trajPrefixData ω t`. -/
theorem histPrefixData_frestrictLe {X A : Type*} (ω : Π k : ℕ, TrajState X A k)
    {t n : ℕ} (htn : t ≤ n) :
    histPrefixData (frestrictLe n ω) t htn = trajPrefixData ω t := by
  funext j; simp only [histPrefixData_def, trajPrefixData_def]; rw [histObs_frestrictLe]

/-- Prefix data of `frestrictLe₂ hmn h` equals `histPrefixData h t`. -/
theorem histPrefixData_frestrictLe₂ {X A : Type*} {m n : ℕ} (hmn : m ≤ n)
    (h : Π k : Iic n, TrajState X A k) (t : ℕ) (htm : t ≤ m) :
    histPrefixData (frestrictLe₂ hmn h) t htm = histPrefixData h t (htm.trans hmn) := by
  funext j; simp only [histPrefixData_def]; rw [histObs_frestrictLe₂]

/-- Measurability of `histObs`. -/
@[fun_prop]
theorem measurable_histObs {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (n r : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    Measurable (fun h : Π k : Iic n, TrajState X A k ↦ histObs h r hr1 hrn) := by
  cases r with
  | zero => omega
  | succ k =>
    exact measurable_pi_apply (a := (⟨k + 1, mem_Iic.2 hrn⟩ : Iic n))

/-- Measurability of `histPrefixData`. -/
@[fun_prop]
theorem measurable_histPrefixData {X : Type*} [MeasurableSpace X]
    {A : Type*} [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (n t : ℕ) (htn : t ≤ n) :
    Measurable (fun h : Π k : Iic n, TrajState X A k ↦ histPrefixData h t htn) :=
  Measurable.of_eval fun j ↦
    measurable_obsToData.comp
      (measurable_histObs n (j.1 + 1) (by omega) (by have := j.isLt; omega))

/-- Batch of observations $H_{\tau_m} \setminus H_{\tau_{m-1}}$ collected during epoch $m \ge 1$
along trajectory $\omega$. -/
def epochBatch {X A : Type*} (τ : ℕ → ℕ) (ω : Π k : ℕ, TrajState X A k) (m : ℕ) :
    Fin (τ m - τ (m - 1)) → X × A × unitInterval :=
  fun j ↦ obsToData (trajObs ω (τ (m - 1) + j.1 + 1) (by omega))

/-- Definitional unfolding of `epochBatch`. -/
theorem epochBatch_def {X A : Type*} (τ : ℕ → ℕ) (ω : Π k : ℕ, TrajState X A k) (m : ℕ) :
    epochBatch τ ω m = fun j ↦ obsToData (trajObs ω (τ (m - 1) + j.1 + 1) (by omega)) := by rfl

/-- Batch of observations $H_{\tau_{m-1}} \setminus H_{\tau_{m-2}}$ from epoch $m - 1$ ($m \ge 2$)
extracted from a prefix trajectory up to round $n \ge \tau_{m-1}$. -/
def histPrevBatch {X A : Type*} (τ : ℕ → ℕ) (hτ : StrictMono τ)
    {n : ℕ} (h : Π k : Iic n, TrajState X A k) {m : ℕ} (hm2 : 2 ≤ m)
    (hmn : τ (m - 1) ≤ n) :
    Fin (τ (m - 1) - τ (m - 2)) → X × A × unitInterval :=
  fun j ↦
    have hlt : j.1 < τ (m - 1) - τ (m - 2) := j.isLt
    have htau : τ (m - 2) ≤ τ (m - 1) := hτ.monotone (by omega)
    obsToData (histObs h (τ (m - 2) + j.1 + 1) (by omega) (by omega))

/-- Definitional unfolding of `histPrevBatch`. -/
theorem histPrevBatch_def {X A : Type*} (τ : ℕ → ℕ) (hτ : StrictMono τ)
    {n : ℕ} (h : Π k : Iic n, TrajState X A k) {m : ℕ} (hm2 : 2 ≤ m)
    (hmn : τ (m - 1) ≤ n) (j : Fin (τ (m - 1) - τ (m - 2))) :
    histPrevBatch τ hτ h hm2 hmn j =
      obsToData (histObs h (τ (m - 2) + j.1 + 1) (by omega) (by
        have hlt := j.isLt; have := hτ.monotone (by omega : m - 2 ≤ m - 1); omega)) := by rfl

/-- Measurability of `histPrevBatch`. -/
@[fun_prop]
theorem measurable_histPrevBatch {X : Type*} [MeasurableSpace X]
    {A : Type*} [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (n m : ℕ) (hm2 : 2 ≤ m) (hmn : τ (m - 1) ≤ n) :
    Measurable (fun h : Π k : Iic n, TrajState X A k ↦ histPrevBatch τ hτ h hm2 hmn) :=
  Measurable.of_eval fun j ↦
    measurable_obsToData.comp (measurable_histObs n (τ (m - 2) + j.1 + 1) (by omega) _)

/-- Batch observation extractor on `TrajState X A`: returns the $b - a$ full round observations
in $(a, b]$. -/
def histBatchObs {X A : Type*} (a b : ℕ) (h : Π i : Iic b, TrajState X A i) :
    Fin (b - a) → RoundObs X A :=
  fun j ↦ histObs h (a + j.1 + 1) (by omega) (by have := j.isLt; omega)

/-- Definitional unfolding of `histBatchObs`. -/
theorem histBatchObs_def {X A : Type*} (a b : ℕ) (h : Π i : Iic b, TrajState X A i) :
    histBatchObs a b h =
      fun j ↦ histObs h (a + j.1 + 1) (by omega) (by have := j.isLt; omega) := by rfl

/-- Measurability of `histBatchObs`. -/
@[fun_prop]
theorem measurable_histBatchObs {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (a b : ℕ) : Measurable (histBatchObs (X := X) (A := A) a b) :=
  Measurable.of_eval fun j ↦
    measurable_histObs b (a + j.1 + 1) (by omega) (by have := j.isLt; omega)

/-- On restricted full trajectories, `epochBatch` agrees with `obsToData ∘ histBatchObs`. -/
theorem epochBatch_eq_obsToData_histBatchObs {X A : Type*} (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (ω : Π k : ℕ, TrajState X A k) {m : ℕ} (hm : 1 ≤ m) :
    epochBatch τ ω m =
      fun j ↦ obsToData (histBatchObs (τ (m - 1)) (τ m) (frestrictLe (τ m) ω) j) := by
  funext j
  have hj := j.isLt
  have htau : τ (m - 1) ≤ τ m := hτ.monotone (by omega)
  simp only [epochBatch_def, histBatchObs_def]
  rw [histObs_frestrictLe]

/-- On `frestrictLe₂` prefixes, `histPrevBatch` agrees with `histPrevBatch` on the larger prefix. -/
theorem histPrevBatch_frestrictLe₂ {X A : Type*} (τ : ℕ → ℕ) (hτ : StrictMono τ)
    {k n : ℕ} (hkn : k ≤ n) (h : Π i : Iic n, TrajState X A i) {m : ℕ} (hm2 : 2 ≤ m)
    (hmk : τ (m - 1) ≤ k) :
    histPrevBatch τ hτ (frestrictLe₂ hkn h) hm2 hmk =
      histPrevBatch τ hτ h hm2 (hmk.trans hkn) := by
  funext j
  simp only [histPrevBatch_def]
  rw [histObs_frestrictLe₂]

private lemma trajObs_congr {X A : Type*} (ω : Π k : ℕ, TrajState X A k)
    {r₁ r₂ : ℕ} (h₁ : 1 ≤ r₁) (h₂ : 1 ≤ r₂) (heq : r₁ = r₂) :
    trajObs ω r₁ h₁ = trajObs ω r₂ h₂ := by
  subst heq; rfl

/-- On `frestrictLe` prefixes, `histPrevBatch` agrees with `epochBatch` of epoch $m - 1$. -/
theorem histPrevBatch_frestrictLe {X A : Type*} (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (ω : Π k : ℕ, TrajState X A k) {n m : ℕ} (hm2 : 2 ≤ m) (hmn : τ (m - 1) ≤ n) :
    histPrevBatch τ hτ (frestrictLe n ω) hm2 hmn = epochBatch τ ω (m - 1) := by
  funext j
  simp only [histPrevBatch_def, epochBatch_def]
  rw [histObs_frestrictLe]
  exact congrArg obsToData
    (trajObs_congr ω _ _ (congrArg (fun t ↦ τ t + j.1 + 1) (by omega)))

/-- First round index $j \in \mathrm{Fin}\ n$ (representing round $j + 1$) at which the safety check
returns `some mHat`. -/
def firstTriggerIdx {X A : Type*}
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    {n : ℕ} (h : Π k : Iic n, TrajState X A k) : Option (Fin n) :=
  Fin.find? fun j : Fin n ↦
    (safetyCheck (j.1 + 1) (histPrefixData h (j.1 + 1) (by have := j.isLt; omega))).isSome

/-- Definitional unfolding of `firstTriggerIdx`. -/
theorem firstTriggerIdx_def {X A : Type*}
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    {n : ℕ} (h : Π k : Iic n, TrajState X A k) :
    firstTriggerIdx safetyCheck h =
      Fin.find? (fun j : Fin n ↦
        (safetyCheck (j.1 + 1)
          (histPrefixData h (j.1 + 1) (by have := j.isLt; omega))).isSome) := by
  rfl

private lemma measurableSet_safetyCheck_eq {X : Type*} [MeasurableSpace X]
    {A : Type*} [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    (hSafetyMeas : ∀ t (v : Option ℕ), MeasurableSet (safetyCheck t ⁻¹' {v}))
    (n : ℕ) (j : Fin n) (v : Option ℕ) :
    MeasurableSet {h : Π k : Iic n, TrajState X A k |
      safetyCheck (j.1 + 1) (histPrefixData h (j.1 + 1) (by have := j.isLt; omega)) = v} :=
  (measurable_histPrefixData n (j.1 + 1) (by have := j.isLt; omega)) (hSafetyMeas (j.1 + 1) v)

/-- Active epoch selected at the start of round $n + 1$ given prefix history $h$ up to round $n$:
equals $m(n + 1)$ while safe, and otherwise locks onto the clamped fallback epoch
$\min(\max(\hat{m}, 1), m(r))$ from the earliest trigger round $r \le n$. -/
def histActiveEpoch {X A : Type*} (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    {n : ℕ} (h : Π k : Iic n, TrajState X A k) : ℕ :=
  match firstTriggerIdx safetyCheck h with
  | none => epochOfRound τ hτ (n + 1)
  | some j =>
    have hj := j.isLt
    match safetyCheck (j.1 + 1) (histPrefixData h (j.1 + 1) (by omega)) with
    | none => epochOfRound τ hτ (n + 1)
    | some mHat => min (max mHat 1) (epochOfRound τ hτ (j.1 + 1))

/-- Every active epoch selected by `histActiveEpoch` is at least $1$. -/
theorem one_le_histActiveEpoch {X A : Type*} (τ : ℕ → ℕ) (hτ0 : τ 0 = 0)
    (hτ : StrictMono τ) (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    {n : ℕ} (h : Π k : Iic n, TrajState X A k) :
    1 ≤ histActiveEpoch τ hτ safetyCheck h := by
  rcases hft : firstTriggerIdx safetyCheck h with _ | j
  · simp only [histActiveEpoch, hft]
    exact epochOfRound_pos τ hτ0 hτ (by omega)
  · have hj := j.isLt
    rcases hsc : safetyCheck (j.1 + 1) (histPrefixData h (j.1 + 1) (by omega)) with _ | mHat
    · simp only [histActiveEpoch, hft, hsc]
      exact epochOfRound_pos τ hτ0 hτ (by omega)
    · simp only [histActiveEpoch, hft, hsc]
      exact le_min (le_max_right mHat 1) (epochOfRound_pos τ hτ0 hτ (by omega))

/-- Every active epoch at round $n + 1$ is at most $m(n + 1)$. -/
theorem histActiveEpoch_le_epochOfRound {X A : Type*} (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    {n : ℕ} (h : Π k : Iic n, TrajState X A k) :
    histActiveEpoch τ hτ safetyCheck h ≤ epochOfRound τ hτ (n + 1) := by
  rcases hft : firstTriggerIdx safetyCheck h with _ | j
  · simp only [histActiveEpoch, hft, le_rfl]
  · have hj := j.isLt
    rcases hsc : safetyCheck (j.1 + 1) (histPrefixData h (j.1 + 1) (by omega)) with _ | mHat
    · simp only [histActiveEpoch, hft, hsc, le_rfl]
    · simp only [histActiveEpoch, hft, hsc]
      exact (min_le_right _ _).trans (epochOfRound_monotone τ hτ (by omega : j.1 + 1 ≤ n + 1))

/-- Measurability of `histActiveEpoch`. -/
@[fun_prop]
theorem measurable_histActiveEpoch {X : Type*} [MeasurableSpace X]
    {A : Type*} [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    (hSafetyMeas : ∀ t (v : Option ℕ), MeasurableSet (safetyCheck t ⁻¹' {v})) (n : ℕ) :
    Measurable (fun h : Π k : Iic n, TrajState X A k ↦ histActiveEpoch τ hτ safetyCheck h) := by
  classical
  have hsing : ∀ m : ℕ, MeasurableSet
      ((fun h : Π k : Iic n, TrajState X A k ↦ histActiveEpoch τ hτ safetyCheck h) ⁻¹' {m}) := by
    intro m
    let safeSet : Fin n → Set (Π k : Iic n, TrajState X A k) := fun j ↦
      {h | safetyCheck (j.1 + 1) (histPrefixData h (j.1 + 1) (by have := j.isLt; omega)) = none}
    have hsafeSet : ∀ j : Fin n, MeasurableSet (safeSet j) := fun j ↦
      measurableSet_safetyCheck_eq safetyCheck hSafetyMeas n j none
    have hnone_eq : (⋂ j : Fin n, safeSet j) = {h : Π k : Iic n, TrajState X A k |
        firstTriggerIdx safetyCheck h = none} := by
      ext h; simp [safeSet, firstTriggerIdx]
    have hnoneSet : MeasurableSet {h : Π k : Iic n, TrajState X A k |
        firstTriggerIdx safetyCheck h = none} :=
      hnone_eq ▸ MeasurableSet.iInter hsafeSet
    let trigSet : Fin n → ℕ → Set (Π k : Iic n, TrajState X A k) := fun j mHat ↦
      (⋂ i : Fin n, if i < j then safeSet i else Set.univ) ∩ (safeSet j)ᶜ ∩
        {h | safetyCheck (j.1 + 1) (histPrefixData h (j.1 + 1) (by have := j.isLt; omega)) =
          some mHat}
    have htrigSet : ∀ j mHat, MeasurableSet (trigSet j mHat) := fun j mHat ↦
      ((MeasurableSet.iInter fun i ↦ by
        split_ifs
        · exact hsafeSet i
        · exact MeasurableSet.univ).inter
        (hsafeSet j).compl).inter
        (measurableSet_safetyCheck_eq safetyCheck hSafetyMeas n j (some mHat))
    have hpre_eq : (fun h : Π k : Iic n, TrajState X A k ↦ histActiveEpoch τ hτ safetyCheck h) ⁻¹'
        {m} =
        (if epochOfRound τ hτ (n + 1) = m then
          {h : Π k : Iic n, TrajState X A k | firstTriggerIdx safetyCheck h = none} else ∅) ∪
        ⋃ (j : Fin n) (mHat : ℕ),
          if min (max mHat 1) (epochOfRound τ hτ (j.1 + 1)) = m then trigSet j mHat else ∅ := by
      ext h
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion,
        Set.mem_ite_empty_right]
      constructor
      · intro hm
        rcases hft : firstTriggerIdx safetyCheck h with _ | j
        · exact Or.inl ⟨by simpa [histActiveEpoch, hft] using hm, hft⟩
        · have hj := j.isLt
          have hft' := hft
          rw [firstTriggerIdx, Fin.find?_eq_some_iff] at hft'
          rcases hft' with ⟨hjsome, hjmin⟩
          rcases hsc : safetyCheck (j.1 + 1) (histPrefixData h (j.1 + 1) (by omega)) with _ | mHat
          · exfalso; simp [hsc] at hjsome
          · have heq : min (max mHat 1) (epochOfRound τ hτ (j.1 + 1)) = m := by
              simpa [histActiveEpoch, hft, hsc] using hm
            refine Or.inr ⟨j, mHat, heq, ⟨⟨?_, by simp [safeSet, hsc]⟩, hsc⟩⟩
            rw [Set.mem_iInter]
            intro i
            split_ifs with hij
            · have hi := hjmin i hij
              change safetyCheck (i.1 + 1) (histPrefixData h (i.1 + 1) (by omega)) = none
              cases hci : safetyCheck (i.1 + 1) (histPrefixData h (i.1 + 1) (by omega)) with
              | none => rfl
              | some _ => simp [hci] at hi
            · exact Set.mem_univ _
      · rintro (⟨heq, hft⟩ | ⟨j, mHat, heq, ⟨⟨hbefore, _⟩, hsc⟩⟩)
        · rw [histActiveEpoch, hft, heq]
        · have hj := j.isLt
          have hft : firstTriggerIdx safetyCheck h = some j := by
            rw [firstTriggerIdx, Fin.find?_eq_some_iff]
            refine ⟨by rw [hsc]; rfl, fun i hij ↦ ?_⟩
            have hi := (Set.mem_iInter.mp hbefore) i
            simp only [hij, ↓reduceIte] at hi
            change safetyCheck (i.1 + 1) (histPrefixData h (i.1 + 1) (by omega)) = none at hi
            rw [hi]; rfl
          simp only [histActiveEpoch, hft]
          rw [hsc]
          exact heq
    rw [hpre_eq]
    refine MeasurableSet.union (by split_ifs <;> simp [hnoneSet])
      (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun mHat ↦ ?_)
    split_ifs
    · exact htrigSet j mHat
    · exact MeasurableSet.empty
  intro s _
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  exact MeasurableSet.biUnion s.to_countable fun m _ ↦ hsing m

/-- Active treatment effect model used at round $n + 1$ given prefix history $h$ up to round
$n$. -/
def histActiveModel {X A : Type*} (τ : ℕ → ℕ) (hτ0 : τ 0 = 0)
    (hτ : StrictMono τ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    {n : ℕ} (h : Π k : Iic n, TrajState X A k) : X → A → ℝ :=
  let m := histActiveEpoch τ hτ safetyCheck h
  if hm2 : 2 ≤ m then
    have hm_le : m ≤ epochOfRound τ hτ (n + 1) :=
      histActiveEpoch_le_epochOfRound τ hτ safetyCheck h
    have hmn : τ (m - 1) ≤ n := by
      have htau_mono : τ (m - 1) ≤ τ (epochOfRound τ hτ (n + 1) - 1) :=
        hτ.monotone (by omega)
      have hlt : τ (epochOfRound τ hτ (n + 1) - 1) < n + 1 :=
        tau_pred_lt_of_pos τ hτ0 hτ (by omega)
      omega
    oracle (τ (m - 1) - τ (m - 2)) (histPrevBatch τ hτ h hm2 hmn)
  else
    0

/-- When `histActiveEpoch` is less than `2`, `histActiveModel` is identically `0`. -/
theorem histActiveModel_of_lt_two {X A : Type*} (τ : ℕ → ℕ) (hτ0 : τ 0 = 0)
    (hτ : StrictMono τ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    {n : ℕ} (h : Π k : Iic n, TrajState X A k)
    (hm : ¬ 2 ≤ histActiveEpoch τ hτ safetyCheck h) :
    histActiveModel τ hτ0 hτ oracle safetyCheck h = 0 := by
  simp only [histActiveModel, hm, ↓reduceDIte]

/-- When `histActiveEpoch` equals `m ≥ 2` with `τ (m - 1) ≤ n`, `histActiveModel` evaluates
`oracle` on `histPrevBatch`. -/
theorem histActiveModel_of_eq_of_two_le {X A : Type*} (τ : ℕ → ℕ) (hτ0 : τ 0 = 0)
    (hτ : StrictMono τ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    {n : ℕ} (h : Π k : Iic n, TrajState X A k) {m : ℕ}
    (heq : histActiveEpoch τ hτ safetyCheck h = m) (hm2 : 2 ≤ m) (hmn : τ (m - 1) ≤ n) :
    histActiveModel τ hτ0 hτ oracle safetyCheck h =
      oracle (τ (m - 1) - τ (m - 2)) (histPrevBatch τ hτ h hm2 hmn) := by
  have hm2' : 2 ≤ histActiveEpoch τ hτ safetyCheck h := by rwa [heq]
  dsimp only [histActiveModel]
  simp only [hm2', ↓reduceDIte]
  have hbatch_congr : ∀ {m₁ m₂ : ℕ} (hm_eq : m₁ = m₂) (h1 : 2 ≤ m₁) (h2 : τ (m₁ - 1) ≤ n)
      (h1' : 2 ≤ m₂) (h2' : τ (m₂ - 1) ≤ n),
      oracle (τ (m₁ - 1) - τ (m₁ - 2)) (histPrevBatch τ hτ h h1 h2) =
        oracle (τ (m₂ - 1) - τ (m₂ - 2)) (histPrevBatch τ hτ h h1' h2') := by
    intro m₁ m₂ hm_eq _ _ _ _
    subst hm_eq; rfl
  exact hbatch_congr heq hm2' _ hm2 hmn

/-- Measurability of `histActiveModel`. -/
@[fun_prop]
theorem measurable_histActiveModel {X : Type*} [MeasurableSpace X]
    {A : Type*} [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (τ : ℕ → ℕ) (hτ0 : τ 0 = 0) (hτ : StrictMono τ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (hOracleMeas : ∀ k a, Measurable (fun q : (Fin k → X × A × unitInterval) × X ↦
      oracle k q.1 q.2 a))
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    (hSafetyMeas : ∀ t (v : Option ℕ), MeasurableSet (safetyCheck t ⁻¹' {v})) (n : ℕ) (a : A) :
    Measurable (fun q : (Π k : Iic n, TrajState X A k) × X ↦
      histActiveModel τ hτ0 hτ oracle safetyCheck q.1 q.2 a) := by
  classical
  let M := epochOfRound τ hτ (n + 1)
  let term : ℕ → (Π k : Iic n, TrajState X A k) → X → ℝ := fun m h x ↦
    if hm2 : 2 ≤ m then
      if hm_le : m ≤ M then
        have hmn : τ (m - 1) ≤ n := by
          have htau_mono : τ (m - 1) ≤ τ (M - 1) := hτ.monotone (by omega)
          have hlt : τ (M - 1) < n + 1 := tau_pred_lt_of_pos τ hτ0 hτ (by omega)
          omega
        oracle (τ (m - 1) - τ (m - 2)) (histPrevBatch τ hτ h hm2 hmn) x a
      else 0
    else 0
  have heq : (fun q : (Π k : Iic n, TrajState X A k) × X ↦
      histActiveModel τ hτ0 hτ oracle safetyCheck q.1 q.2 a) =
      fun q ↦ ∑ m ∈ Finset.Icc 1 M,
        if histActiveEpoch τ hτ safetyCheck q.1 = m then term m q.1 q.2 else 0 := by
    funext ⟨h, x⟩
    dsimp only
    have hle : histActiveEpoch τ hτ safetyCheck h ≤ M :=
      histActiveEpoch_le_epochOfRound τ hτ safetyCheck h
    have hmem : histActiveEpoch τ hτ safetyCheck h ∈ Finset.Icc 1 M :=
      Finset.mem_Icc.mpr ⟨one_le_histActiveEpoch τ hτ0 hτ safetyCheck h, hle⟩
    rw [Finset.sum_ite_eq (Finset.Icc 1 M) (histActiveEpoch τ hτ safetyCheck h)
      (fun m ↦ term m h x)]
    simp only [hmem, ↓reduceIte, histActiveModel, term]
    by_cases hm2 : 2 ≤ histActiveEpoch τ hτ safetyCheck h
    · simp only [hm2, hle, ↓reduceDIte]
    · simp only [hm2, ↓reduceDIte]; rfl
  rw [heq]
  refine Finset.measurable_sum (Finset.Icc 1 M) fun m hm_mem ↦ Measurable.ite ?_ ?_ measurable_const
  · exact (measurable_histActiveEpoch τ hτ safetyCheck hSafetyMeas n).comp measurable_fst
      (measurableSet_singleton m)
  · have hmem_le : m ≤ M := (Finset.mem_Icc.mp hm_mem).2
    dsimp only [term]
    split_ifs with hm2
    · have hmn : τ (m - 1) ≤ n := by
        have hlt : τ (M - 1) < n + 1 := tau_pred_lt_of_pos τ hτ0 hτ (by omega)
        have htau_mono : τ (m - 1) ≤ τ (M - 1) := hτ.monotone (by omega)
        omega
      exact (hOracleMeas _ a).comp
        ((measurable_histPrevBatch τ hτ n m hm2 hmn).prodMap measurable_id)
    · exact measurable_const

/-- Active action-selection Markov kernel at round $n + 1$ given prefix history $h$ up to round
$n$. -/
def histActionKernel {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (τ : ℕ → ℕ) (hτ0 : τ 0 = 0) (hτ : StrictMono τ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (hOracleMeas : ∀ k a, Measurable (fun q : (Fin k → X × A × unitInterval) × X ↦
      oracle k q.1 q.2 a))
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    (hSafetyMeas : ∀ t (v : Option ℕ), MeasurableSet (safetyCheck t ⁻¹' {v}))
    (ξ : ℕ → ℝ → ℝ) (δConf : ℝ) (n : ℕ) :
    Kernel ((Π k : Iic n, TrajState X A k) × X) A :=
  hteigwParamKernel
    (histActiveModel τ hτ0 hτ oracle safetyCheck)
    (measurable_histActiveModel τ hτ0 hτ oracle hOracleMeas safetyCheck hSafetyMeas n)
    (fun h ↦ igwLearningRate (Fintype.card A) ξ δConf τ (histActiveEpoch τ hτ safetyCheck h))
    (Measurable.of_discrete.comp (measurable_histActiveEpoch τ hτ safetyCheck hSafetyMeas n))
    (fun _ ↦ igwLearningRate_nonneg _ _ _ _ _)

/-- Definitional unfolding of `histActionKernel`. -/
theorem histActionKernel_def {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (τ : ℕ → ℕ) (hτ0 : τ 0 = 0) (hτ : StrictMono τ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (hOracleMeas : ∀ k a, Measurable (fun q : (Fin k → X × A × unitInterval) × X ↦
      oracle k q.1 q.2 a))
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    (hSafetyMeas : ∀ t (v : Option ℕ), MeasurableSet (safetyCheck t ⁻¹' {v}))
    (ξ : ℕ → ℝ → ℝ) (δConf : ℝ) (n : ℕ) :
    histActionKernel τ hτ0 hτ oracle hOracleMeas safetyCheck hSafetyMeas ξ δConf n =
      hteigwParamKernel
        (histActiveModel τ hτ0 hτ oracle safetyCheck)
        (measurable_histActiveModel τ hτ0 hτ oracle hOracleMeas safetyCheck hSafetyMeas n)
        (fun h ↦ igwLearningRate (Fintype.card A) ξ δConf τ (histActiveEpoch τ hτ safetyCheck h))
        (Measurable.of_discrete.comp (measurable_histActiveEpoch τ hτ safetyCheck hSafetyMeas n))
        (fun _ ↦ igwLearningRate_nonneg _ _ _ _ _) := by rfl

/-- `histActionKernel` is a Markov kernel. -/
instance instIsMarkovKernelHistActionKernel {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (τ : ℕ → ℕ) (hτ0 : τ 0 = 0) (hτ : StrictMono τ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (hOracleMeas : ∀ k a, Measurable (fun q : (Fin k → X × A × unitInterval) × X ↦
      oracle k q.1 q.2 a))
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    (hSafetyMeas : ∀ t (v : Option ℕ), MeasurableSet (safetyCheck t ⁻¹' {v}))
    (ξ : ℕ → ℝ → ℝ) (δConf : ℝ) (n : ℕ) :
    IsMarkovKernel
      (histActionKernel τ hτ0 hτ oracle hOracleMeas safetyCheck hSafetyMeas ξ δConf n) := by
  rw [histActionKernel_def]
  infer_instance

/-- One-step Ionescu-Tulcea transition kernel of HTEIGW from history up to round $n$ to the next
round observation at round $n + 1$. -/
def hteigwStepKernel {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval)))
    (τ : ℕ → ℕ) (hτ0 : τ 0 = 0) (hτ : StrictMono τ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (hOracleMeas : ∀ k a, Measurable (fun q : (Fin k → X × A × unitInterval) × X ↦
      oracle k q.1 q.2 a))
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    (hSafetyMeas : ∀ t (v : Option ℕ), MeasurableSet (safetyCheck t ⁻¹' {v}))
    (ξ : ℕ → ℝ → ℝ) (δConf : ℝ) (n : ℕ) :
    Kernel (Π k : Iic n, TrajState X A k) (TrajState X A (n + 1)) :=
  roundObsKernel D (histActionKernel τ hτ0 hτ oracle hOracleMeas safetyCheck hSafetyMeas ξ δConf n)

/-- Definitional unfolding of `hteigwStepKernel`. -/
theorem hteigwStepKernel_def {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval)))
    (τ : ℕ → ℕ) (hτ0 : τ 0 = 0) (hτ : StrictMono τ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (hOracleMeas : ∀ k a, Measurable (fun q : (Fin k → X × A × unitInterval) × X ↦
      oracle k q.1 q.2 a))
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    (hSafetyMeas : ∀ t (v : Option ℕ), MeasurableSet (safetyCheck t ⁻¹' {v}))
    (ξ : ℕ → ℝ → ℝ) (δConf : ℝ) (n : ℕ) :
    hteigwStepKernel D τ hτ0 hτ oracle hOracleMeas safetyCheck hSafetyMeas ξ δConf n =
      roundObsKernel D
        (histActionKernel τ hτ0 hτ oracle hOracleMeas safetyCheck hSafetyMeas ξ δConf n) := by rfl

/-- `hteigwStepKernel` is a Markov kernel. -/
instance instIsMarkovKernelHteigwStepKernel {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (τ : ℕ → ℕ) (hτ0 : τ 0 = 0) (hτ : StrictMono τ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (hOracleMeas : ∀ k a, Measurable (fun q : (Fin k → X × A × unitInterval) × X ↦
      oracle k q.1 q.2 a))
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    (hSafetyMeas : ∀ t (v : Option ℕ), MeasurableSet (safetyCheck t ⁻¹' {v}))
    (ξ : ℕ → ℝ → ℝ) (δConf : ℝ) (n : ℕ) :
    IsMarkovKernel
      (hteigwStepKernel D τ hτ0 hτ oracle hOracleMeas safetyCheck hSafetyMeas ξ δConf n) := by
  exact instIsMarkovKernelRoundObsKernel D
    (histActionKernel τ hτ0 hτ oracle hOracleMeas safetyCheck hSafetyMeas ξ δConf n)

/-- Canonical trajectory probability measure of the HTEIGW algorithm via the Ionescu-Tulcea
theorem. -/
def hteigwTrajMeasure {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (τ : ℕ → ℕ) (hτ0 : τ 0 = 0) (hτ : StrictMono τ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (hOracleMeas : ∀ k a, Measurable (fun q : (Fin k → X × A × unitInterval) × X ↦
      oracle k q.1 q.2 a))
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    (hSafetyMeas : ∀ t (v : Option ℕ), MeasurableSet (safetyCheck t ⁻¹' {v}))
    (ξ : ℕ → ℝ → ℝ) (δConf : ℝ) :
    Measure (Π k : ℕ, TrajState X A k) :=
  Kernel.trajMeasure (Measure.dirac (PUnit.unit : TrajState X A 0))
    (hteigwStepKernel D τ hτ0 hτ oracle hOracleMeas safetyCheck hSafetyMeas ξ δConf)

/-- Definitional unfolding of `hteigwTrajMeasure`. -/
theorem hteigwTrajMeasure_def {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (τ : ℕ → ℕ) (hτ0 : τ 0 = 0) (hτ : StrictMono τ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (hOracleMeas : ∀ k a, Measurable (fun q : (Fin k → X × A × unitInterval) × X ↦
      oracle k q.1 q.2 a))
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    (hSafetyMeas : ∀ t (v : Option ℕ), MeasurableSet (safetyCheck t ⁻¹' {v}))
    (ξ : ℕ → ℝ → ℝ) (δConf : ℝ) :
    hteigwTrajMeasure D τ hτ0 hτ oracle hOracleMeas safetyCheck hSafetyMeas ξ δConf =
      Kernel.trajMeasure (Measure.dirac (PUnit.unit : TrajState X A 0))
        (hteigwStepKernel D τ hτ0 hτ oracle hOracleMeas safetyCheck hSafetyMeas ξ δConf) := by rfl

/-- `hteigwTrajMeasure` is a probability measure. -/
instance instIsProbabilityMeasureHteigwTrajMeasure {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (τ : ℕ → ℕ) (hτ0 : τ 0 = 0) (hτ : StrictMono τ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (hOracleMeas : ∀ k a, Measurable (fun q : (Fin k → X × A × unitInterval) × X ↦
      oracle k q.1 q.2 a))
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    (hSafetyMeas : ∀ t (v : Option ℕ), MeasurableSet (safetyCheck t ⁻¹' {v}))
    (ξ : ℕ → ℝ → ℝ) (δConf : ℝ) :
    IsProbabilityMeasure
      (hteigwTrajMeasure D τ hτ0 hτ oracle hOracleMeas safetyCheck hSafetyMeas ξ δConf) := by
  have hmk : ∀ n, IsMarkovKernel
      (hteigwStepKernel D τ hτ0 hτ oracle hOracleMeas safetyCheck hSafetyMeas ξ δConf n) :=
    fun n ↦ inferInstance
  have hdirac : IsProbabilityMeasure (Measure.dirac (PUnit.unit : TrajState X A 0)) :=
    @Measure.dirac.isProbabilityMeasure (TrajState X A 0)
      (instMeasurableSpaceTrajState 0) PUnit.unit
  rw [hteigwTrajMeasure_def]
  exact @Kernel.instIsProbabilityMeasureForallTrajMeasure (TrajState X A)
    instMeasurableSpaceTrajState
    (hteigwStepKernel D τ hτ0 hτ oracle hOracleMeas safetyCheck hSafetyMeas ξ δConf) hmk
    (Measure.dirac (PUnit.unit : TrajState X A 0)) hdirac

end TrajectoryProcess

/-! ### 3. Safety Status, Last Safe Epoch, and High-Probability Event `eventReg` -/

section SafetyAndEventReg

/-- Predicate stating that the safety check has not triggered through the end of round $t$ along
trajectory $\omega$. -/
def isSafeThrough {X A : Type*}
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    (ω : Π k : ℕ, TrajState X A k) (t : ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r ≤ t → safetyCheck r (trajPrefixData ω r) = none

/-- Characterization of `isSafeThrough`. -/
@[simp, grind =]
theorem isSafeThrough_iff {X A : Type*}
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    (ω : Π k : ℕ, TrajState X A k) (t : ℕ) :
    isSafeThrough safetyCheck ω t ↔
      ∀ r : ℕ, 1 ≤ r → r ≤ t → safetyCheck r (trajPrefixData ω r) = none := Iff.rfl

/-- Monotonicity of `isSafeThrough` under prefix restriction $t_1 \le t_2$. -/
theorem isSafeThrough_mono {X A : Type*}
    {safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ}
    {ω : Π k : ℕ, TrajState X A k} {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (h : isSafeThrough safetyCheck ω t₂) :
    isSafeThrough safetyCheck ω t₁ :=
  fun r hr1 hr2 ↦ h r hr1 (hr2.trans hle)

/-- Prefix predicate stating that `safetyCheck` returned `none` on all rounds $1 \le r \le n$. -/
def histSafeThrough {X A : Type*}
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    {n : ℕ} (h : Π k : Iic n, TrajState X A k) : Prop :=
  firstTriggerIdx safetyCheck h = none

/-- Characterization of `histSafeThrough`. -/
theorem histSafeThrough_iff {X A : Type*}
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    {n : ℕ} (h : Π k : Iic n, TrajState X A k) :
    histSafeThrough safetyCheck h ↔
      ∀ j : Fin n, safetyCheck (j.1 + 1)
        (histPrefixData h (j.1 + 1) (by have := j.isLt; omega)) = none := by
  simp [histSafeThrough, firstTriggerIdx_def]

private lemma safetyCheck_congr_idx {X A : Type*}
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    {t₁ t₂ : ℕ} (ht : t₁ = t₂)
    (d₁ : Fin t₁ → X × A × unitInterval) (d₂ : Fin t₂ → X × A × unitInterval)
    (hd : ∀ i (hi : i < t₁), d₁ ⟨i, hi⟩ = d₂ ⟨i, ht ▸ hi⟩) :
    safetyCheck t₁ d₁ = safetyCheck t₂ d₂ := by
  subst ht
  congr 1
  funext i
  exact hd i.1 i.isLt

/-- Equivalence between `histSafeThrough safetyCheck (frestrictLe n ω)` and
`isSafeThrough safetyCheck ω n`. -/
theorem histSafeThrough_frestrictLe_iff {X A : Type*}
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    (ω : Π k : ℕ, TrajState X A k) (n : ℕ) :
    histSafeThrough safetyCheck (frestrictLe n ω) ↔ isSafeThrough safetyCheck ω n := by
  rw [histSafeThrough_iff, isSafeThrough_iff]
  constructor
  · intro h r hr1 hrn
    have hj := h ⟨r - 1, by omega⟩
    have hr_eq : (r - 1) + 1 = r := Nat.sub_add_cancel hr1
    refine (safetyCheck_congr_idx safetyCheck hr_eq _ _ fun i hi ↦ ?_).symm.trans hj
    simp only [histPrefixData_frestrictLe]
    rfl
  · intro h j
    rw [histPrefixData_frestrictLe]
    exact h (j.1 + 1) (by omega) (by have := j.isLt; omega)

/-- Restriction monotonicity for `histSafeThrough`. -/
theorem histSafeThrough_mono {X A : Type*}
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    {m n : ℕ} (hmn : m ≤ n) {h : Π k : Iic n, TrajState X A k}
    (hsafe : histSafeThrough safetyCheck h) :
    histSafeThrough safetyCheck (frestrictLe₂ hmn h) := by
  rw [histSafeThrough_iff] at hsafe ⊢
  intro j
  have hj := j.isLt
  rw [histPrefixData_frestrictLe₂ hmn h (j.1 + 1) (by omega)]
  exact hsafe ⟨j.1, by omega⟩

/-- Measurability of `{h | histSafeThrough safetyCheck h}`. -/
theorem measurableSet_histSafeThrough {X : Type*} [MeasurableSpace X]
    {A : Type*} [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    (hSafetyMeas : ∀ t (v : Option ℕ), MeasurableSet (safetyCheck t ⁻¹' {v})) (n : ℕ) :
    MeasurableSet {h : Π k : Iic n, TrajState X A k | histSafeThrough safetyCheck h} := by
  have heq : {h : Π k : Iic n, TrajState X A k | histSafeThrough safetyCheck h} =
      ⋂ j : Fin n, {h : Π k : Iic n, TrajState X A k |
        safetyCheck (j.1 + 1) (histPrefixData h (j.1 + 1) (by have := j.isLt; omega)) = none} := by
    ext h; simp [histSafeThrough_iff]
  rw [heq]
  exact MeasurableSet.iInter fun j ↦ measurableSet_safetyCheck_eq safetyCheck hSafetyMeas n j none

/-- While safe through step `n`, `histActiveEpoch` equals `epochOfRound τ hτ (n + 1)`. -/
theorem histActiveEpoch_eq_of_safe {X A : Type*} (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    {n : ℕ} {h : Π k : Iic n, TrajState X A k} (hsafe : histSafeThrough safetyCheck h) :
    histActiveEpoch τ hτ safetyCheck h = epochOfRound τ hτ (n + 1) := by
  rw [histActiveEpoch, show firstTriggerIdx safetyCheck h = none from hsafe]

/-- Last safe epoch $\hat{m} \in \mathbb{N} \cup \{\infty\}$ determined by `safetyCheck` along
trajectory $\omega$. -/
def lastSafeEpoch {X A : Type*} (τ : ℕ → ℕ)
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    (ω : Π k : ℕ, TrajState X A k) : WithTop ℕ :=
  sSup {w : WithTop ℕ | ∃ m : ℕ, w = (m : WithTop ℕ) ∧ isSafeThrough safetyCheck ω (τ m)}

/-- Definitional unfolding of `lastSafeEpoch`. -/
theorem lastSafeEpoch_def {X A : Type*} (τ : ℕ → ℕ)
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    (ω : Π k : ℕ, TrajState X A k) :
    lastSafeEpoch τ safetyCheck ω =
      sSup {w : WithTop ℕ | ∃ m : ℕ, w = (m : WithTop ℕ) ∧
        isSafeThrough safetyCheck ω (τ m)} := by rfl

/-- For every epoch $m \ge 1$, $m \le \hat{m}(\omega)$ holds if and only if the algorithm remains
safe through round $\tau_m$. -/
theorem coe_le_lastSafeEpoch_iff {X A : Type*} (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    (ω : Π k : ℕ, TrajState X A k) {m : ℕ} (hm : 1 ≤ m) :
    (m : WithTop ℕ) ≤ lastSafeEpoch τ safetyCheck ω ↔ isSafeThrough safetyCheck ω (τ m) := by
  constructor
  · intro hle
    have hlt : ((m - 1 : ℕ) : WithTop ℕ) < lastSafeEpoch τ safetyCheck ω :=
      lt_of_lt_of_le (Nat.cast_lt.mpr (by omega : m - 1 < m)) hle
    obtain ⟨w, ⟨k, rfl, hk⟩, hmk⟩ := lt_sSup_iff.mp hlt
    have hmk' : m ≤ k := by have := Nat.cast_lt.mp hmk; omega
    exact isSafeThrough_mono (hτ.monotone hmk') hk
  · intro hsafe
    exact le_sSup ⟨m, rfl, hsafe⟩

/-- Treatment effect model $\hat{g}_m$ at epoch $m$ along trajectory $\omega$: $\hat{g}_1 = 0$,
and for $m \ge 1$, $\hat{g}_{m+1}$ is the oracle output on `epochBatch τ ω m`. -/
def trajModel {X A : Type*} (τ : ℕ → ℕ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (ω : Π k : ℕ, TrajState X A k) : ℕ → X → A → ℝ
  | 0 => 0
  | 1 => 0
  | k + 2 => oracle (τ (k + 1) - τ k) (epochBatch τ ω (k + 1))

/-- `trajModel` is $0$ at epoch $0$. -/
@[simp]
theorem trajModel_zero {X A : Type*} (τ : ℕ → ℕ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (ω : Π k : ℕ, TrajState X A k) :
    trajModel τ oracle ω 0 = 0 := by rfl

/-- `trajModel` is $0$ at epoch $1$. -/
@[simp]
theorem trajModel_one {X A : Type*} (τ : ℕ → ℕ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (ω : Π k : ℕ, TrajState X A k) :
    trajModel τ oracle ω 1 = 0 := by rfl

/-- Evaluation of `trajModel` at $m + 1$ ($m \ge 1$) equals the oracle output on epoch $m$'s
batch. -/
@[simp]
theorem trajModel_succ {X A : Type*} (τ : ℕ → ℕ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (ω : Π k : ℕ, TrajState X A k) {m : ℕ} (hm : 1 ≤ m) :
    trajModel τ oracle ω (m + 1) =
      oracle (τ m - τ (m - 1)) (epochBatch τ ω m) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  rfl

/-- Measurability of `x ↦ trajModel τ oracle ω m x a`. -/
@[fun_prop]
theorem measurable_trajModel_apply {X : Type*} [MeasurableSpace X] {A : Type*} [MeasurableSpace A]
    (τ : ℕ → ℕ) (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (hOracleMeas : ∀ k a, Measurable (fun q : (Fin k → X × A × unitInterval) × X ↦
      oracle k q.1 q.2 a))
    (ω : Π k : ℕ, TrajState X A k) (m : ℕ) (a : A) :
    Measurable (fun x ↦ trajModel τ oracle ω m x a) := by
  cases m with
  | zero => exact measurable_const
  | succ k =>
    cases k with
    | zero => exact measurable_const
    | succ k' => exact (hOracleMeas _ a).comp (measurable_const.prodMk measurable_id)

/-- The epoch-$m$ IGW action selection kernel $p_m(\cdot \mid x)$ along trajectory $\omega$. -/
def trajEpochKernel {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    (τ : ℕ → ℕ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (hOracleMeas : ∀ k a, Measurable (fun q : (Fin k → X × A × unitInterval) × X ↦
      oracle k q.1 q.2 a))
    (ξ : ℕ → ℝ → ℝ) (δConf : ℝ) (ω : Π k : ℕ, TrajState X A k) (m : ℕ) : Kernel X A :=
  hteigwKernel (trajModel τ oracle ω m)
    (measurable_trajModel_apply τ oracle hOracleMeas ω m)
    (igwLearningRate (Fintype.card A) ξ δConf τ m)
    (igwLearningRate_nonneg _ _ _ _ _)

/-- Definitional unfolding of `trajEpochKernel`. -/
theorem trajEpochKernel_def {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    (τ : ℕ → ℕ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (hOracleMeas : ∀ k a, Measurable (fun q : (Fin k → X × A × unitInterval) × X ↦
      oracle k q.1 q.2 a))
    (ξ : ℕ → ℝ → ℝ) (δConf : ℝ) (ω : Π k : ℕ, TrajState X A k) (m : ℕ) :
    trajEpochKernel τ oracle hOracleMeas ξ δConf ω m =
      hteigwKernel (trajModel τ oracle ω m)
        (measurable_trajModel_apply τ oracle hOracleMeas ω m)
        (igwLearningRate (Fintype.card A) ξ δConf τ m)
        (igwLearningRate_nonneg _ _ _ _ _) := by rfl

/-- `trajEpochKernel` is a Markov kernel. -/
instance instIsMarkovKernelTrajEpochKernel {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    (τ : ℕ → ℕ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (hOracleMeas : ∀ k a, Measurable (fun q : (Fin k → X × A × unitInterval) × X ↦
      oracle k q.1 q.2 a))
    (ξ : ℕ → ℝ → ℝ) (δConf : ℝ) (ω : Π k : ℕ, TrajState X A k) (m : ℕ) :
    IsMarkovKernel (trajEpochKernel τ oracle hOracleMeas ξ δConf ω m) := by
  rw [trajEpochKernel_def]
  infer_instance

/-- Fiberwise measurability of `x ↦ histActiveModel ... h x a`. -/
theorem measurable_histActiveModel_apply {X : Type*} [MeasurableSpace X]
    {A : Type*} [MeasurableSpace A]
    (τ : ℕ → ℕ) (hτ0 : τ 0 = 0) (hτ : StrictMono τ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (hOracleMeas : ∀ k a, Measurable (fun q : (Fin k → X × A × unitInterval) × X ↦
      oracle k q.1 q.2 a))
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    {n : ℕ} (h : Π k : Iic n, TrajState X A k) (a : A) :
    Measurable (fun x ↦ histActiveModel τ hτ0 hτ oracle safetyCheck h x a) := by
  dsimp only [histActiveModel]
  split_ifs
  · exact (hOracleMeas _ a).comp (measurable_const.prodMk measurable_id)
  · exact measurable_const

/-- Active action-selection Markov kernel at round $n + 1$ along prefix history $h$. -/
def trajActiveKernel {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    (τ : ℕ → ℕ) (hτ0 : τ 0 = 0) (hτ : StrictMono τ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (hOracleMeas : ∀ k a, Measurable (fun q : (Fin k → X × A × unitInterval) × X ↦
      oracle k q.1 q.2 a))
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    (ξ : ℕ → ℝ → ℝ) (δConf : ℝ) {n : ℕ} (h : Π k : Iic n, TrajState X A k) : Kernel X A :=
  hteigwKernel (histActiveModel τ hτ0 hτ oracle safetyCheck h)
    (measurable_histActiveModel_apply τ hτ0 hτ oracle hOracleMeas safetyCheck h)
    (igwLearningRate (Fintype.card A) ξ δConf τ (histActiveEpoch τ hτ safetyCheck h))
    (igwLearningRate_nonneg _ _ _ _ _)

/-- Definitional unfolding of `trajActiveKernel`. -/
theorem trajActiveKernel_def {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    (τ : ℕ → ℕ) (hτ0 : τ 0 = 0) (hτ : StrictMono τ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (hOracleMeas : ∀ k a, Measurable (fun q : (Fin k → X × A × unitInterval) × X ↦
      oracle k q.1 q.2 a))
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    (ξ : ℕ → ℝ → ℝ) (δConf : ℝ) {n : ℕ} (h : Π k : Iic n, TrajState X A k) :
    trajActiveKernel τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf h =
      hteigwKernel (histActiveModel τ hτ0 hτ oracle safetyCheck h)
        (measurable_histActiveModel_apply τ hτ0 hτ oracle hOracleMeas safetyCheck h)
        (igwLearningRate (Fintype.card A) ξ δConf τ (histActiveEpoch τ hτ safetyCheck h))
        (igwLearningRate_nonneg _ _ _ _ _) := by rfl

/-- `trajActiveKernel` is a Markov kernel. -/
instance instIsMarkovKernelTrajActiveKernel {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    (τ : ℕ → ℕ) (hτ0 : τ 0 = 0) (hτ : StrictMono τ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (hOracleMeas : ∀ k a, Measurable (fun q : (Fin k → X × A × unitInterval) × X ↦
      oracle k q.1 q.2 a))
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    (ξ : ℕ → ℝ → ℝ) (δConf : ℝ) {n : ℕ} (h : Π k : Iic n, TrajState X A k) :
    IsMarkovKernel
      (trajActiveKernel τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf h) := by
  rw [trajActiveKernel_def]
  infer_instance

/-- Fiber evaluation of `hteigwStepKernel D ... n` at prefix `h` equals `roundObsMeasure D`
with `trajActiveKernel`. -/
theorem hteigwStepKernel_apply_eq {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (τ : ℕ → ℕ) (hτ0 : τ 0 = 0) (hτ : StrictMono τ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (hOracleMeas : ∀ k a, Measurable (fun q : (Fin k → X × A × unitInterval) × X ↦
      oracle k q.1 q.2 a))
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    (hSafetyMeas : ∀ t (v : Option ℕ), MeasurableSet (safetyCheck t ⁻¹' {v}))
    (ξ : ℕ → ℝ → ℝ) (δConf : ℝ) (n : ℕ) (h : Π k : Iic n, TrajState X A k) :
    hteigwStepKernel D τ hτ0 hτ oracle hOracleMeas safetyCheck hSafetyMeas ξ δConf n h =
      roundObsMeasure D
        (trajActiveKernel τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf h) := by
  change roundObsKernel D
      (histActionKernel τ hτ0 hτ oracle hOracleMeas safetyCheck hSafetyMeas ξ δConf n) h =
    roundObsMeasure D
      (trajActiveKernel τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf h)
  rw [roundObsKernel_apply]
  congr 1
  ext x s hs
  rw [Kernel.comap_apply, histActionKernel_def, hteigwParamKernel_apply, trajActiveKernel_def]

private lemma oracle_batch_congr {X A : Type*}
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (τ : ℕ → ℕ) (ω : Π k : ℕ, TrajState X A k) {m₁ m₂ : ℕ} (hm : m₁ = m₂) :
    oracle (τ (m₁ - 1) - τ (m₁ - 2)) (epochBatch τ ω (m₁ - 1)) =
      oracle (τ (m₂ - 1) - τ (m₂ - 2)) (epochBatch τ ω (m₂ - 1)) := by
  subst hm; rfl

private lemma hteigwKernel_congr {X A : Type*} [MeasurableSpace X]
    [Fintype A] [Nonempty A] [MeasurableSpace A]
    {g₁ g₂ : X → A → ℝ} (hg : g₁ = g₂) (hg₁ : ∀ a, Measurable (fun x ↦ g₁ x a))
    (hg₂ : ∀ a, Measurable (fun x ↦ g₂ x a))
    {γ₁ γ₂ : ℝ} (hγ : γ₁ = γ₂) (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) :
    hteigwKernel g₁ hg₁ γ₁ hγ₁ = hteigwKernel g₂ hg₂ γ₂ hγ₂ := by
  subst hg hγ; rfl

private lemma trajModel_eq_oracle_of_two_le {X A : Type*} (τ : ℕ → ℕ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (ω : Π k : ℕ, TrajState X A k) {m : ℕ} (hm : 2 ≤ m) :
    trajModel τ oracle ω m =
      oracle (τ (m - 1) - τ (m - 2)) (epochBatch τ ω (m - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rfl

/-- While safe through round `n`, `trajActiveKernel` at `frestrictLe n ω` coincides with
`trajEpochKernel` at epoch `epochOfRound τ hτ (n + 1)`. -/
theorem trajActiveKernel_eq_trajEpochKernel_of_safe {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    (τ : ℕ → ℕ) (hτ0 : τ 0 = 0) (hτ : StrictMono τ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (hOracleMeas : ∀ k a, Measurable (fun q : (Fin k → X × A × unitInterval) × X ↦
      oracle k q.1 q.2 a))
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    (ξ : ℕ → ℝ → ℝ) (δConf : ℝ) (n : ℕ) (ω : Π k : ℕ, TrajState X A k)
    (hsafe : isSafeThrough safetyCheck ω n) :
    trajActiveKernel τ hτ0 hτ oracle hOracleMeas safetyCheck ξ δConf (frestrictLe n ω) =
      trajEpochKernel τ oracle hOracleMeas ξ δConf ω (epochOfRound τ hτ (n + 1)) := by
  have hs : histSafeThrough safetyCheck (frestrictLe n ω) :=
    (histSafeThrough_frestrictLe_iff safetyCheck ω n).mpr hsafe
  have hepoch : histActiveEpoch τ hτ safetyCheck (frestrictLe n ω) =
      epochOfRound τ hτ (n + 1) :=
    histActiveEpoch_eq_of_safe τ hτ safetyCheck hs
  have hmod : histActiveModel τ hτ0 hτ oracle safetyCheck (frestrictLe n ω) =
      trajModel τ oracle ω (epochOfRound τ hτ (n + 1)) := by
    by_cases hm2 : 2 ≤ histActiveEpoch τ hτ safetyCheck (frestrictLe n ω)
    · have hm2' : 2 ≤ epochOfRound τ hτ (n + 1) := by rwa [← hepoch]
      dsimp only [histActiveModel]
      simp only [hm2, ↓reduceDIte]
      rw [histPrevBatch_frestrictLe, trajModel_eq_oracle_of_two_le τ oracle ω hm2']
      exact oracle_batch_congr oracle τ ω hepoch
    · have hm2' : ¬ 2 ≤ epochOfRound τ hτ (n + 1) := by rwa [← hepoch]
      have hm1 : 1 ≤ epochOfRound τ hτ (n + 1) := epochOfRound_pos τ hτ0 hτ (by omega)
      have hm_eq : epochOfRound τ hτ (n + 1) = 1 := by omega
      dsimp only [histActiveModel]
      simp only [hm2, ↓reduceDIte]
      rw [hm_eq, trajModel_one]
  rw [trajActiveKernel_def, trajEpochKernel_def]
  exact hteigwKernel_congr hmod _ _ (congrArg _ hepoch) _ _

/-- High-probability good-oracle event $\mathcal{E}_{\mathrm{Reg}}$: for every epoch
$1 \le m \le \min(m^*, \hat{m})$, the canonical $R$-loss excess risk of $\hat{g}_{m+1}$ under $p_m$
is at most $2 \xi\big(\tau_m - \tau_{m-1},\, \frac{\delta_{\mathrm{conf}}}{2(m+1)^2}\big)$. -/
def eventReg {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (𝒢 : Set (X → A → ℝ)) (τ : ℕ → ℕ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (hOracleMeas : ∀ k a, Measurable (fun q : (Fin k → X × A × unitInterval) × X ↦
      oracle k q.1 q.2 a))
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    (ξ : ℕ → ℝ → ℝ) (δConf C₀ : ℝ) : Set (Π k : ℕ, TrajState X A k) :=
  {ω | ∀ m : ℕ, 1 ≤ m →
    (m : WithTop ℕ) ≤
      min (safeThresholdEpoch ξ δConf τ C₀ (rLossMisspecification D 𝒢))
        (lastSafeEpoch τ safetyCheck ω) →
    rLossExcessRiskCanonical D (trajEpochKernel τ oracle hOracleMeas ξ δConf ω m)
        (trajModel τ oracle ω (m + 1)) ≤
      2 * ξ (τ m - τ (m - 1)) (δConf / (2 * ((m + 1 : ℕ) : ℝ) ^ 2))}

/-- Characterization of membership in `eventReg`. -/
@[simp, grind =]
theorem mem_eventReg_iff {X : Type*} [MeasurableSpace X]
    {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (𝒢 : Set (X → A → ℝ)) (τ : ℕ → ℕ)
    (oracle : ∀ k : ℕ, (Fin k → X × A × unitInterval) → X → A → ℝ)
    (hOracleMeas : ∀ k a, Measurable (fun q : (Fin k → X × A × unitInterval) × X ↦
      oracle k q.1 q.2 a))
    (safetyCheck : ∀ t : ℕ, (Fin t → X × A × unitInterval) → Option ℕ)
    (ξ : ℕ → ℝ → ℝ) (δConf C₀ : ℝ) (ω : Π k : ℕ, TrajState X A k) :
    ω ∈ eventReg D 𝒢 τ oracle hOracleMeas safetyCheck ξ δConf C₀ ↔
      ∀ m : ℕ, 1 ≤ m →
        (m : WithTop ℕ) ≤
          min (safeThresholdEpoch ξ δConf τ C₀ (rLossMisspecification D 𝒢))
            (lastSafeEpoch τ safetyCheck ω) →
        rLossExcessRiskCanonical D (trajEpochKernel τ oracle hOracleMeas ξ δConf ω m)
            (trajModel τ oracle ω (m + 1)) ≤
          2 * ξ (τ m - τ (m - 1)) (δConf / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)) := Iff.rfl

end SafetyAndEventReg

end Papers.arxiv_2203_16668
