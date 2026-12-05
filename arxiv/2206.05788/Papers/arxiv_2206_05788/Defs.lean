module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Audrey Renson, Michael Hudgens, Alexander
   Keil, Paul Zivich, Allison Aiello, "Identifying and estimating effects of sustained
   interventions under parallel trends assumptions", arXiv:2206.05788 (v1),
   https://arxiv.org/abs/2206.05788, DOI: https://doi.org/10.1111/biom.13862. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Longitudinal Histories, Sustained Interventions, and Parallel Trends $g$-Formulas

Foundational definitions and operator APIs for longitudinal observational studies with
time-varying covariates $W_t$, discrete treatments $A_t$, and real-valued outcomes $Y_t$ over
discrete time points $t \in \{0, 1, \dots, \tau\}$.

## Main declarations

- `Papers.arxiv_2206_05788.hist`, `Papers.arxiv_2206_05788.histPrefix`,
  `Papers.arxiv_2206_05788.histSigma`
- `Papers.arxiv_2206_05788.DynamicRegime`, `Papers.arxiv_2206_05788.staticRegime`,
  `Papers.arxiv_2206_05788.regimeEvent`, `Papers.arxiv_2206_05788.staticRegimeEvent`
- `Papers.arxiv_2206_05788.IsStaggeredDiscontinuationDyn`,
  `Papers.arxiv_2206_05788.IsStaggeredDiscontinuation`,
  `Papers.arxiv_2206_05788.HasSequentialPositivityDyn`,
  `Papers.arxiv_2206_05788.HasSequentialPositivity`
- `Papers.arxiv_2206_05788.iterCondExp`, `Papers.arxiv_2206_05788.seqGFormulaTerm`,
  `Papers.arxiv_2206_05788.gFormulaParamDyn`, `Papers.arxiv_2206_05788.gFormulaParam`,
  `Papers.arxiv_2206_05788.ptGFormulaParamDyn`, `Papers.arxiv_2206_05788.ptGFormulaParam`,
  `Papers.arxiv_2206_05788.causalMean`, `Papers.arxiv_2206_05788.seqKernelGFormulaTerm`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2206.05788v1`):
-  (Section 2.1): longitudinal histories $\overline W_t, \overline A_t$, static
  treatment strategy $\overline a^*$, and staggered discontinuation design $\Pr(A_0 = a_0^*) = 1$.
-  and : sequential positivity on observed histories.
-  and : parallel trends $g$-formula functionals
  $\psi_t$ and $\psi_t^g$ and target causal means $\mu_t = \mathbb{E}\{Y_t(\overline a^*)\}$.
-  and : standard $g$-formula functionals $\phi_{j,k}$ and
  iterated conditional expectation representation.

## Formalization Notes

None.
-/

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace Papers.arxiv_2206_05788

@[expose] public section

section Histories

variable {Ω α : Type*}

/-- The observed history $\overline{X}_k(\omega) = (X_0(\omega), \dots, X_k(\omega))$ of a
discrete-time stochastic process $X : \mathbb{N} \to \Omega \to \alpha$ up to time $k$. -/
def hist (X : ℕ → Ω → α) (k : ℕ) (ω : Ω) : Fin (k + 1) → α :=
  fun i ↦ X i.1 ω

/-- Definitional equation for `hist`. -/
theorem hist_def (X : ℕ → Ω → α) (k : ℕ) :
    hist X k = fun ω (i : Fin (k + 1)) ↦ X i.1 ω := rfl

/-- Pointwise evaluation of `hist`. -/
@[simp, grind =] theorem hist_apply (X : ℕ → Ω → α) (k : ℕ) (ω : Ω) (i : Fin (k + 1)) :
    hist X k ω i = X i.1 ω := rfl

/-- Truncation of a length-$(k+1)$ history $\overline{w}_k$ to its length-$(m+1)$ prefix
$\overline{w}_m$ for $m \le k$. -/
def histPrefix {m k : ℕ} (hmk : m ≤ k) (w : Fin (k + 1) → α) : Fin (m + 1) → α :=
  fun i ↦ w ⟨i.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp i.2) hmk)⟩

/-- Definitional equation for `histPrefix`. -/
theorem histPrefix_def {m k : ℕ} (hmk : m ≤ k) (w : Fin (k + 1) → α) :
    histPrefix hmk w =
      fun i ↦ w ⟨i.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp i.2) hmk)⟩ := rfl

/-- Pointwise evaluation of `histPrefix`. -/
@[simp, grind =] theorem histPrefix_apply {m k : ℕ} (hmk : m ≤ k) (w : Fin (k + 1) → α)
    (i : Fin (m + 1)) :
    histPrefix hmk w i =
      w ⟨i.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp i.2) hmk)⟩ := rfl

/-- Truncating the history of $X$ from time $k$ to $m \le k$ recovers `hist X m`. -/
@[simp] theorem histPrefix_hist (X : ℕ → Ω → α) {m k : ℕ} (hmk : m ≤ k) (ω : Ω) :
    histPrefix hmk (hist X k ω) = hist X m ω := by
  ext i; rfl

/-- Truncating a history to the same horizon is the identity. -/
@[simp] theorem histPrefix_self (k : ℕ) (w : Fin (k + 1) → α) :
    histPrefix (le_refl k) w = w := by
  ext i; rfl

/-- Successive truncations of a history compose. -/
theorem histPrefix_trans {l m k : ℕ} (hlm : l ≤ m) (hmk : m ≤ k) (w : Fin (k + 1) → α) :
    histPrefix hlm (histPrefix hmk w) = histPrefix (le_trans hlm hmk) w := by
  ext i; rfl

/-- Measurability of `histPrefix`. -/
theorem measurable_histPrefix [MeasurableSpace α] {m k : ℕ} (hmk : m ≤ k) :
    Measurable (histPrefix (α := α) hmk) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

/-- The $\sigma$-algebra $\sigma(\overline{X}_k)$ generated by the history up to time $k$. -/
@[instance_reducible] def histSigma (X : ℕ → Ω → α) [MeasurableSpace α] (k : ℕ) :
    MeasurableSpace Ω :=
  MeasurableSpace.comap (hist X k) inferInstance

/-- Definitional equation for `histSigma`. -/
theorem histSigma_def (X : ℕ → Ω → α) [MeasurableSpace α] (k : ℕ) :
    histSigma X k = MeasurableSpace.comap (hist X k) inferInstance := rfl

/-- `hist X k` is measurable when every coordinate $X_t$ is measurable. -/
theorem measurable_hist [MeasurableSpace Ω] [MeasurableSpace α] {X : ℕ → Ω → α}
    (hX : ∀ t, Measurable (X t)) (k : ℕ) :
    Measurable (hist X k) :=
  Measurable.of_eval fun i ↦ hX i.1

/-- `hist X k` is measurable with respect to `histSigma X k`. -/
theorem measurable_hist_histSigma [MeasurableSpace α] (X : ℕ → Ω → α) (k : ℕ) :
    Measurable[histSigma X k] (hist X k) :=
  Measurable.of_comap_le le_rfl

/-- `histSigma X k` is a sub-$\sigma$-algebra of the ambient measurable space when all $X_t$ are
measurable. -/
theorem histSigma_le [MeasurableSpace Ω] [MeasurableSpace α] {X : ℕ → Ω → α}
    (hX : ∀ t, Measurable (X t)) (k : ℕ) :
    histSigma X k ≤ ‹MeasurableSpace Ω› :=
  (measurable_hist hX k).comap_le

/-- The history filtration $k \mapsto \sigma(\overline{X}_k)$ is monotone. -/
theorem histSigma_mono [MeasurableSpace α] (X : ℕ → Ω → α) {m k : ℕ} (hmk : m ≤ k) :
    histSigma X m ≤ histSigma X k := by
  have hcomp : hist X m = histPrefix hmk ∘ hist X k := by
    ext ω i; rfl
  rw [histSigma_def, hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_histPrefix hmk).comap_le

/-- Any measurable function of $\overline{X}_k$ is `histSigma X k`-measurable. -/
theorem measurable_comp_hist_histSigma [MeasurableSpace α] {β : Type*} [MeasurableSpace β]
    (X : ℕ → Ω → α) (k : ℕ) {f : (Fin (k + 1) → α) → β} (hf : Measurable f) :
    Measurable[histSigma X k] (fun ω ↦ f (hist X k ω)) :=
  hf.comp (measurable_hist_histSigma X k)

/-- Every coordinate $X_m$ with $m \le k$ is `histSigma X k`-measurable. -/
theorem measurable_coord_histSigma [MeasurableSpace α] (X : ℕ → Ω → α) {m k : ℕ} (hmk : m ≤ k) :
    Measurable[histSigma X k] (X m) := by
  have heq : X m = fun ω ↦ hist X k ω ⟨m, Nat.lt_succ_of_le hmk⟩ := rfl
  rw [heq]
  exact measurable_comp_hist_histSigma X k (measurable_pi_apply _)

end Histories

section RegimesAndEvents

variable {Ω 𝒲 𝒜 : Type*}

/-- A dynamic treatment regime $\overline{g} = (g_0, g_1, \dots)$, where $g_k(\overline{w}_k)$
specifies the treatment assigned at time $k$ given covariate history $\overline{w}_k$. -/
abbrev DynamicRegime (𝒲 𝒜 : Type*) : Type _ :=
  (k : ℕ) → (Fin (k + 1) → 𝒲) → 𝒜

/-- A static intervention plan $\overline{a}^* = (a_0^*, a_1^*, \dots)$ viewed as a dynamic
regime independent of covariate history. -/
def staticRegime (a : ℕ → 𝒜) : DynamicRegime 𝒲 𝒜 :=
  fun k _ ↦ a k

/-- Definitional equation for `staticRegime`. -/
theorem staticRegime_def (a : ℕ → 𝒜) :
    staticRegime (𝒲 := 𝒲) a = fun k _ ↦ a k := rfl

/-- Evaluation of `staticRegime`. -/
@[simp, grind =] theorem staticRegime_apply (a : ℕ → 𝒜) (k : ℕ) (w : Fin (k + 1) → 𝒲) :
    staticRegime a k w = a k := rfl

/-- The event $\{\overline{A}_k = \overline{g}_k(\overline{W}_k)\}$ that observed treatments
follow regime $\overline{g}$ through time $k$. -/
def regimeEvent (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜) (g : DynamicRegime 𝒲 𝒜) (k : ℕ) : Set Ω :=
  {ω | ∀ i : Fin (k + 1), A i.1 ω = g i.1 (hist W i.1 ω)}

/-- Definitional equation for `regimeEvent`. -/
theorem regimeEvent_def (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜) (g : DynamicRegime 𝒲 𝒜) (k : ℕ) :
    regimeEvent W A g k = {ω | ∀ i : Fin (k + 1), A i.1 ω = g i.1 (hist W i.1 ω)} := rfl

/-- Membership characterization for `regimeEvent`. -/
@[simp, grind =] theorem mem_regimeEvent_iff (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜)
    (g : DynamicRegime 𝒲 𝒜) (k : ℕ) (ω : Ω) :
    ω ∈ regimeEvent W A g k ↔ ∀ i : Fin (k + 1), A i.1 ω = g i.1 (hist W i.1 ω) := Iff.rfl

/-- The event $\{\overline{A}_k = \overline{a}_k^*\}$ that observed treatments match a static
treatment plan $\overline{a}^*$ through time $k$. -/
def staticRegimeEvent (A : ℕ → Ω → 𝒜) (a : ℕ → 𝒜) (k : ℕ) : Set Ω :=
  {ω | ∀ i : Fin (k + 1), A i.1 ω = a i.1}

/-- Definitional equation for `staticRegimeEvent`. -/
theorem staticRegimeEvent_def (A : ℕ → Ω → 𝒜) (a : ℕ → 𝒜) (k : ℕ) :
    staticRegimeEvent A a k = {ω | ∀ i : Fin (k + 1), A i.1 ω = a i.1} := rfl

/-- Membership characterization for `staticRegimeEvent`. -/
@[simp, grind =] theorem mem_staticRegimeEvent_iff (A : ℕ → Ω → 𝒜) (a : ℕ → 𝒜) (k : ℕ) (ω : Ω) :
    ω ∈ staticRegimeEvent A a k ↔ ∀ i : Fin (k + 1), A i.1 ω = a i.1 := Iff.rfl

/-- For a static intervention plan, `regimeEvent` coincides with `staticRegimeEvent`. -/
@[simp] theorem regimeEvent_staticRegime (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜) (a : ℕ → 𝒜) (k : ℕ) :
    regimeEvent W A (staticRegime (𝒲 := 𝒲) a) k = staticRegimeEvent A a k := rfl

/-- Regime adherence events shrink as the horizon $k$ increases. -/
theorem regimeEvent_anti (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜) (g : DynamicRegime 𝒲 𝒜)
    {m k : ℕ} (hmk : m ≤ k) :
    regimeEvent W A g k ⊆ regimeEvent W A g m := by
  intro ω hω i
  exact hω ⟨i.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp i.2) hmk)⟩

/-- Static regime adherence events shrink as the horizon $k$ increases. -/
theorem staticRegimeEvent_anti (A : ℕ → Ω → 𝒜) (a : ℕ → 𝒜) {m k : ℕ} (hmk : m ≤ k) :
    staticRegimeEvent A a k ⊆ staticRegimeEvent A a m :=
  regimeEvent_anti (fun _ _ ↦ ()) A (staticRegime a) hmk

/-- One-step decomposition of `regimeEvent W A g (m + 1)`. -/
theorem regimeEvent_succ_eq_inter (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜) (g : DynamicRegime 𝒲 𝒜)
    (m : ℕ) :
    regimeEvent W A g (m + 1) =
      regimeEvent W A g m ∩ {ω | A (m + 1) ω = g (m + 1) (hist W (m + 1) ω)} := by
  ext ω
  simp only [mem_regimeEvent_iff, mem_inter_iff, mem_ofPred_eq]
  constructor
  · intro h
    exact ⟨fun i ↦ h ⟨i.1, Nat.lt_succ_of_lt i.2⟩, h ⟨m + 1, Nat.lt_succ_self (m + 1)⟩⟩
  · rintro ⟨hm, hlast⟩ ⟨i, hi⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact hm ⟨i, hlt⟩
    · exact hlast

/-- At time $0$, `regimeEvent W A g 0` is the single-time event $\{A_0 = g_0(\overline{W}_0)\}$. -/
theorem regimeEvent_zero_eq (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜) (g : DynamicRegime 𝒲 𝒜) :
    regimeEvent W A g 0 = {ω | A 0 ω = g 0 (hist W 0 ω)} := by
  ext ω
  simp only [mem_regimeEvent_iff, mem_ofPred_eq]
  exact ⟨fun h ↦ h ⟨0, Nat.zero_lt_one⟩, fun h ⟨i, hi⟩ ↦ by
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    exact h⟩

/-- Measurability of `regimeEvent` when treatments, covariates, and decision rules are measurable
and equality on $\mathcal{A}$ is measurable. -/
theorem measurableSet_regimeEvent [MeasurableSpace Ω] [MeasurableSpace 𝒲] [MeasurableSpace 𝒜]
    [MeasurableEq 𝒜] {W : ℕ → Ω → 𝒲} {A : ℕ → Ω → 𝒜} {g : DynamicRegime 𝒲 𝒜}
    (hW : ∀ t, Measurable (W t)) (hA : ∀ t, Measurable (A t))
    (hg : ∀ t, Measurable (g t)) (k : ℕ) :
    MeasurableSet (regimeEvent W A g k) := by
  have heq : regimeEvent W A g k =
      ⋂ i : Fin (k + 1), {ω | A i.1 ω = g i.1 (hist W i.1 ω)} := by
    ext ω; simp
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ ?_
  exact measurableSet_eq_fun (hA i.1) ((hg i.1).comp (measurable_hist hW i.1))

/-- Measurability of `staticRegimeEvent` when treatments are measurable and singletons in
$\mathcal{A}$ are measurable. -/
theorem measurableSet_staticRegimeEvent [MeasurableSpace Ω] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] {A : ℕ → Ω → 𝒜} (hA : ∀ t, Measurable (A t))
    (a : ℕ → 𝒜) (k : ℕ) :
    MeasurableSet (staticRegimeEvent A a k) := by
  have heq : staticRegimeEvent A a k =
      ⋂ i : Fin (k + 1), A i.1 ⁻¹' {a i.1} := by
    ext ω; simp
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ ?_
  exact (hA i.1) (measurableSet_singleton (a i.1))

/-- **Staggered discontinuation design** for a dynamic regime $\overline{g}$: at baseline $t = 0$,
all units follow the initial treatment rule almost surely, i.e.
$\Pr\{A_0 = g_0(\overline{W}_0)\} = 1$. -/
def IsStaggeredDiscontinuationDyn [MeasurableSpace Ω] (P : Measure Ω)
    (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜) (g : DynamicRegime 𝒲 𝒜) : Prop :=
  P (regimeEvent W A g 0) = 1

/-- Definitional equation for `IsStaggeredDiscontinuationDyn`. -/
theorem isStaggeredDiscontinuationDyn_def [MeasurableSpace Ω] (P : Measure Ω)
    (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜) (g : DynamicRegime 𝒲 𝒜) :
    IsStaggeredDiscontinuationDyn P W A g = (P (regimeEvent W A g 0) = 1) := rfl

/-- **Staggered discontinuation design** for a static intervention plan $\overline{a}^*$:
$\Pr(A_0 = a_0^*) = 1$. -/
def IsStaggeredDiscontinuation [MeasurableSpace Ω] (P : Measure Ω)
    (A : ℕ → Ω → 𝒜) (a : ℕ → 𝒜) : Prop :=
  P (staticRegimeEvent A a 0) = 1

/-- Definitional equation for `IsStaggeredDiscontinuation`. -/
theorem isStaggeredDiscontinuation_def [MeasurableSpace Ω] (P : Measure Ω)
    (A : ℕ → Ω → 𝒜) (a : ℕ → 𝒜) :
    IsStaggeredDiscontinuation P A a = (P (staticRegimeEvent A a 0) = 1) := rfl

/-- Static staggered discontinuation is equivalent to dynamic staggered discontinuation under
`staticRegime a`. -/
theorem isStaggeredDiscontinuation_iff_dyn [MeasurableSpace Ω] (P : Measure Ω)
    (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜) (a : ℕ → 𝒜) :
    IsStaggeredDiscontinuation P A a ↔
      IsStaggeredDiscontinuationDyn P W A (staticRegime (𝒲 := 𝒲) a) :=
  Iff.rfl

/-- Under a staggered discontinuation design on a probability space (with measurable baseline
regime event), conditioning on the baseline regime event leaves $P$ unchanged. -/
theorem cond_regimeEvent_zero_eq_self [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → 𝒲} {A : ℕ → Ω → 𝒜} {g : DynamicRegime 𝒲 𝒜}
    (hE0 : MeasurableSet (regimeEvent W A g 0))
    (hstag : IsStaggeredDiscontinuationDyn P W A g) :
    P[|regimeEvent W A g 0] = P := by
  have hcompl : P (regimeEvent W A g 0)ᶜ = 0 := by
    rw [measure_compl hE0 (measure_ne_top P _), hstag, measure_univ, tsub_self]
  ext s hs
  have hdiff : P (s \ regimeEvent W A g 0) = 0 :=
    measure_mono_null (fun _ hx ↦ hx.2) hcompl
  rw [cond_apply' hs, hstag, inv_one, one_mul, ← measure_inter_add_sdiff s hE0,
    Set.inter_comm, hdiff, add_zero]

/-- **Sequential positivity** (Assumption 2 / Assumption 5) for a dynamic regime $\overline{g}$
up to horizon $\tau$:
1. Every regime-adherence event $\{\overline{A}_k = \overline{g}_k(\overline{W}_k)\}$ for
   $k \le \tau$ has positive probability; and
2. For each $1 \le t \le \tau$ (assuming $\overline{W}_t$ is measurable), the distribution of
   $\overline{W}_t$ given $\overline{A}_{t-1} = \overline{g}_{t-1}(\overline{W}_{t-1})$ is
   absolutely continuous with respect to the distribution of $\overline{W}_t$ given
   $\overline{A}_t = \overline{g}_t(\overline{W}_t)$. -/
def HasSequentialPositivityDyn [MeasurableSpace Ω] [MeasurableSpace 𝒲] (P : Measure Ω)
    (W : ℕ → Ω → 𝒲) (hW : ∀ t, Measurable (W t))
    (A : ℕ → Ω → 𝒜) (g : DynamicRegime 𝒲 𝒜) (τ : ℕ) : Prop :=
  (∀ k ≤ τ, P (regimeEvent W A g k) ≠ 0) ∧
  (∀ t, 1 ≤ t → t ≤ τ →
    (P[|regimeEvent W A g (t - 1)]).trim (histSigma_le hW t) ≪
      (P[|regimeEvent W A g t]).trim (histSigma_le hW t))

/-- Definitional equation for `HasSequentialPositivityDyn`. -/
theorem hasSequentialPositivityDyn_def [MeasurableSpace Ω] [MeasurableSpace 𝒲] (P : Measure Ω)
    (W : ℕ → Ω → 𝒲) (hW : ∀ t, Measurable (W t))
    (A : ℕ → Ω → 𝒜) (g : DynamicRegime 𝒲 𝒜) (τ : ℕ) :
    HasSequentialPositivityDyn P W hW A g τ =
      ((∀ k ≤ τ, P (regimeEvent W A g k) ≠ 0) ∧
       (∀ t, 1 ≤ t → t ≤ τ →
         (P[|regimeEvent W A g (t - 1)]).trim (histSigma_le hW t) ≪
           (P[|regimeEvent W A g t]).trim (histSigma_le hW t))) := rfl

/-- **Sequential positivity** (Assumption 2) for a static treatment plan $\overline{a}^*$ up to
horizon $\tau$. -/
def HasSequentialPositivity [MeasurableSpace Ω] [MeasurableSpace 𝒲] (P : Measure Ω)
    (W : ℕ → Ω → 𝒲) (hW : ∀ t, Measurable (W t))
    (A : ℕ → Ω → 𝒜) (a : ℕ → 𝒜) (τ : ℕ) : Prop :=
  HasSequentialPositivityDyn P W hW A (staticRegime (𝒲 := 𝒲) a) τ

/-- Definitional equation for `HasSequentialPositivity`. -/
theorem hasSequentialPositivity_def [MeasurableSpace Ω] [MeasurableSpace 𝒲] (P : Measure Ω)
    (W : ℕ → Ω → 𝒲) (hW : ∀ t, Measurable (W t))
    (A : ℕ → Ω → 𝒜) (a : ℕ → 𝒜) (τ : ℕ) :
    HasSequentialPositivity P W hW A a τ =
      HasSequentialPositivityDyn P W hW A (staticRegime (𝒲 := 𝒲) a) τ := rfl

/-- Static sequential positivity coincides with dynamic sequential positivity for `staticRegime a`.
-/
@[simp] theorem hasSequentialPositivity_iff_dyn [MeasurableSpace Ω] [MeasurableSpace 𝒲]
    (P : Measure Ω) (W : ℕ → Ω → 𝒲) (hW : ∀ t, Measurable (W t))
    (A : ℕ → Ω → 𝒜) (a : ℕ → 𝒜) (τ : ℕ) :
    HasSequentialPositivity P W hW A a τ ↔
      HasSequentialPositivityDyn P W hW A (staticRegime (𝒲 := 𝒲) a) τ :=
  Iff.rfl

/-- Under sequential positivity, every regime adherence event for $k \le \tau$ has positive
probability. -/
theorem HasSequentialPositivityDyn.event_ne_zero [MeasurableSpace Ω] [MeasurableSpace 𝒲]
    {P : Measure Ω} {W : ℕ → Ω → 𝒲} {hW : ∀ t, Measurable (W t)} {A : ℕ → Ω → 𝒜}
    {g : DynamicRegime 𝒲 𝒜} {τ : ℕ} (hpos : HasSequentialPositivityDyn P W hW A g τ)
    {k : ℕ} (hk : k ≤ τ) :
    P (regimeEvent W A g k) ≠ 0 :=
  hpos.1 k hk

/-- Under sequential positivity, conditioning $P$ on `regimeEvent W A g k` yields a genuine
probability measure for every $k \le \tau$. -/
theorem HasSequentialPositivityDyn.isProbabilityMeasure_cond [MeasurableSpace Ω]
    [MeasurableSpace 𝒲] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → 𝒲} {hW : ∀ t, Measurable (W t)} {A : ℕ → Ω → 𝒜}
    {g : DynamicRegime 𝒲 𝒜} {τ : ℕ}
    (hpos : HasSequentialPositivityDyn P W hW A g τ) {k : ℕ} (hk : k ≤ τ) :
    IsProbabilityMeasure (P[|regimeEvent W A g k]) :=
  cond_isProbabilityMeasure (hpos.1 k hk)

/-- Under sequential positivity, any `histSigma W (m + 1)`-measurable property that holds
`P[|regimeEvent W A g (m + 1)]`-a.e. also holds `P[|regimeEvent W A g m]`-a.e. -/
theorem HasSequentialPositivityDyn.ae_prev_of_ae_succ [MeasurableSpace Ω] [MeasurableSpace 𝒲]
    {P : Measure Ω} {W : ℕ → Ω → 𝒲} {hW : ∀ t, Measurable (W t)}
    {A : ℕ → Ω → 𝒜} {g : DynamicRegime 𝒲 𝒜} {τ m : ℕ} (hm : m + 1 ≤ τ)
    (hpos : HasSequentialPositivityDyn P W hW A g τ) {h₁ h₂ : Ω → ℝ}
    (hh₁ : StronglyMeasurable[histSigma W (m + 1)] h₁)
    (hh₂ : StronglyMeasurable[histSigma W (m + 1)] h₂)
    (hae : h₁ =ᵐ[P[|regimeEvent W A g (m + 1)]] h₂) :
    h₁ =ᵐ[P[|regimeEvent W A g m]] h₂ := by
  have hmeas_set : MeasurableSet[histSigma W (m + 1)] {ω | h₁ ω ≠ h₂ ω} :=
    (measurableSet_eq_fun hh₁.measurable hh₂.measurable).compl
  have hnull_succ : ((P[|regimeEvent W A g (m + 1)]).trim (histSigma_le hW (m + 1)))
      {ω | h₁ ω ≠ h₂ ω} = 0 := by
    rw [trim_measurableSet_eq (histSigma_le hW (m + 1)) hmeas_set]
    exact ae_iff.mp hae
  have hnull_prev : ((P[|regimeEvent W A g m]).trim (histSigma_le hW (m + 1)))
      {ω | h₁ ω ≠ h₂ ω} = 0 := by
    have hac := hpos.2 (m + 1) (by omega) hm
    simpa only [Nat.add_sub_cancel] using hac hnull_succ
  rw [trim_measurableSet_eq (histSigma_le hW (m + 1)) hmeas_set] at hnull_prev
  exact ae_iff.mpr hnull_prev

end RegimesAndEvents

section IteratedCondExpAndGFormula

variable {Ω 𝒲 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲]

/-- Auxiliary downward recursion for `iterCondExp`: `iterCondExpAux P W A g k Z d` applies `d`
iterated conditional expectations starting from `Z` at stage `k + 1`. -/
noncomputable def iterCondExpAux (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜)
    (g : DynamicRegime 𝒲 𝒜) (k : ℕ) (Z : Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => Z
  | d + 1 =>
      let m := k - d
      (P[|regimeEvent W A g m])[iterCondExpAux P W A g k Z d | histSigma W m]

/-- Backward iterated conditional expectation $Q^{(k,m)}(Z)$ for a dynamic regime $\overline{g}$,
defined by $Q^{(k, k+1)}(Z) = Z$ and
$$Q^{(k,m)}(Z) = \mathbb{E}[Q^{(k,m+1)}(Z) \mid \overline{W}_m, \overline{A}_m =
\overline{g}_m(\overline{W}_m)]$$
for $0 \le m \le k$. -/
noncomputable def iterCondExp (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜)
    (g : DynamicRegime 𝒲 𝒜) (k m : ℕ) (Z : Ω → ℝ) : Ω → ℝ :=
  iterCondExpAux P W A g k Z (k + 1 - m)

/-- Definitional equation for `iterCondExp`. -/
theorem iterCondExp_def (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜)
    (g : DynamicRegime 𝒲 𝒜) (k m : ℕ) (Z : Ω → ℝ) :
    iterCondExp P W A g k m Z = iterCondExpAux P W A g k Z (k + 1 - m) := rfl

/-- Base case $m = k + 1$: `iterCondExp P W A g k (k + 1) Z = Z`. -/
@[simp] theorem iterCondExp_succ_self (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜)
    (g : DynamicRegime 𝒲 𝒜) (k : ℕ) (Z : Ω → ℝ) :
    iterCondExp P W A g k (k + 1) Z = Z := by
  simp [iterCondExp_def, iterCondExpAux]

/-- Backward step for $m \le k$: `iterCondExp P W A g k m Z` is the conditional expectation of
`iterCondExp P W A g k (m + 1) Z` given $\overline{W}_m$ under
$P[\cdot \mid \text{regimeEvent } W \, A \, g \, m]$. -/
theorem iterCondExp_eq_condExp (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜)
    (g : DynamicRegime 𝒲 𝒜) {k m : ℕ} (hmk : m ≤ k) (Z : Ω → ℝ) :
    iterCondExp P W A g k m Z =
      (P[|regimeEvent W A g m])[iterCondExp P W A g k (m + 1) Z | histSigma W m] := by
  have hsub1 : k + 1 - m = (k - m) + 1 := by omega
  have hsub2 : k - (k - m) = m := by omega
  have hsub3 : k - m = k + 1 - (m + 1) := by omega
  rw [iterCondExp_def, hsub1, iterCondExpAux, hsub2, hsub3, iterCondExp_def]

/-- For $m \le k$, `iterCondExp P W A g k m Z` is strongly measurable with respect to
`histSigma W m`. -/
theorem stronglyMeasurable_iterCondExp (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜)
    (g : DynamicRegime 𝒲 𝒜) {k m : ℕ} (hmk : m ≤ k) (Z : Ω → ℝ) :
    StronglyMeasurable[histSigma W m] (iterCondExp P W A g k m Z) := by
  rw [iterCondExp_eq_condExp P W A g hmk Z]
  exact stronglyMeasurable_condExp

/-- For $m \le k$, `iterCondExp P W A g k m Z` is integrable under
$P[\cdot \mid \text{regimeEvent } W \, A \, g \, m]$. -/
theorem integrable_iterCondExp (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜)
    (g : DynamicRegime 𝒲 𝒜) {k m : ℕ} (hmk : m ≤ k) (Z : Ω → ℝ) :
    Integrable (iterCondExp P W A g k m Z) (P[|regimeEvent W A g m]) := by
  rw [iterCondExp_eq_condExp P W A g hmk Z]
  exact integrable_condExp

/-- Sequential $g$-formula expectation term
$$\mathcal{G}_k(Z) := \mathbb{E}\big[Q^{(k,0)}(Z) \;\big|\; A_0 = g_0(\overline{W}_0)\big]$$
for a dynamic regime $\overline{g}$. -/
noncomputable def seqGFormulaTerm (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜)
    (g : DynamicRegime 𝒲 𝒜) (k : ℕ) (Z : Ω → ℝ) : ℝ :=
  ∫ ω, iterCondExp P W A g k 0 Z ω ∂(P[|regimeEvent W A g 0])

/-- Definitional equation for `seqGFormulaTerm`. -/
theorem seqGFormulaTerm_def (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜)
    (g : DynamicRegime 𝒲 𝒜) (k : ℕ) (Z : Ω → ℝ) :
    seqGFormulaTerm P W A g k Z =
      ∫ ω, iterCondExp P W A g k 0 Z ω ∂(P[|regimeEvent W A g 0]) := rfl

/-- Standard $g$-formula functional $\phi_{j,k}^g$ for dynamic regime $\overline{g}$. -/
noncomputable def gFormulaParamDyn (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜)
    (g : DynamicRegime 𝒲 𝒜) (j k : ℕ) (Y : ℕ → Ω → ℝ) : ℝ :=
  seqGFormulaTerm P W A g k (Y j)

/-- Definitional equation for `gFormulaParamDyn`. -/
theorem gFormulaParamDyn_def (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜)
    (g : DynamicRegime 𝒲 𝒜) (j k : ℕ) (Y : ℕ → Ω → ℝ) :
    gFormulaParamDyn P W A g j k Y = seqGFormulaTerm P W A g k (Y j) := rfl

/-- Standard $g$-formula functional $\phi_{j,k}$ (Equation `eq:gform`) for a static intervention
plan $\overline{a}^*$. -/
noncomputable def gFormulaParam (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜)
    (a : ℕ → 𝒜) (j k : ℕ) (Y : ℕ → Ω → ℝ) : ℝ :=
  gFormulaParamDyn P W A (staticRegime (𝒲 := 𝒲) a) j k Y

/-- Definitional equation for `gFormulaParam`. -/
theorem gFormulaParam_def (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜)
    (a : ℕ → 𝒜) (j k : ℕ) (Y : ℕ → Ω → ℝ) :
    gFormulaParam P W A a j k Y = gFormulaParamDyn P W A (staticRegime (𝒲 := 𝒲) a) j k Y := rfl

/-- Parallel trends $g$-formula functional $\psi_t^g$ for a dynamic regime $\overline{g}$:
$$\psi_t^g := \mathbb{E}(Y_0) + \sum_{k=1}^t \mathcal{G}_k(Y_k - Y_{k-1}).$$ -/
noncomputable def ptGFormulaParamDyn (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜)
    (g : DynamicRegime 𝒲 𝒜) (t : ℕ) (Y : ℕ → Ω → ℝ) : ℝ :=
  (∫ ω, Y 0 ω ∂P) + ∑ k ∈ Icc 1 t, seqGFormulaTerm P W A g k (fun ω ↦ Y k ω - Y (k - 1) ω)

/-- Definitional equation for `ptGFormulaParamDyn`. -/
theorem ptGFormulaParamDyn_def (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜)
    (g : DynamicRegime 𝒲 𝒜) (t : ℕ) (Y : ℕ → Ω → ℝ) :
    ptGFormulaParamDyn P W A g t Y =
      (∫ ω, Y 0 ω ∂P) +
        ∑ k ∈ Icc 1 t, seqGFormulaTerm P W A g k (fun ω ↦ Y k ω - Y (k - 1) ω) := rfl

/-- At $t = 0$, $\psi_0^g = \mathbb{E}(Y_0)$. -/
@[simp] theorem ptGFormulaParamDyn_zero (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜)
    (g : DynamicRegime 𝒲 𝒜) (Y : ℕ → Ω → ℝ) :
    ptGFormulaParamDyn P W A g 0 Y = ∫ ω, Y 0 ω ∂P := by
  simp [ptGFormulaParamDyn_def]

/-- Parallel trends $g$-formula functional $\psi_t$ (Lemma `lem:gform`) for a static intervention
plan $\overline{a}^*$. -/
noncomputable def ptGFormulaParam (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜)
    (a : ℕ → 𝒜) (t : ℕ) (Y : ℕ → Ω → ℝ) : ℝ :=
  ptGFormulaParamDyn P W A (staticRegime (𝒲 := 𝒲) a) t Y

/-- Definitional equation for `ptGFormulaParam`. -/
theorem ptGFormulaParam_def (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜)
    (a : ℕ → 𝒜) (t : ℕ) (Y : ℕ → Ω → ℝ) :
    ptGFormulaParam P W A a t Y = ptGFormulaParamDyn P W A (staticRegime (𝒲 := 𝒲) a) t Y := rfl

/-- At $t = 0$, $\psi_0 = \mathbb{E}(Y_0)$. -/
@[simp] theorem ptGFormulaParam_zero (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜)
    (a : ℕ → 𝒜) (Y : ℕ → Ω → ℝ) :
    ptGFormulaParam P W A a 0 Y = ∫ ω, Y 0 ω ∂P :=
  ptGFormulaParamDyn_zero P W A (staticRegime (𝒲 := 𝒲) a) Y

/-- Target causal parameter $\mu_t = \mathbb{E}\{Y_t(\overline{a}^*)\}$ (or $\mu_t^g =
\mathbb{E}\{Y_t(\overline{g})\}$) given a potential outcome process `Y_pot`. -/
noncomputable def causalMean (P : Measure Ω) (Y_pot : ℕ → Ω → ℝ) (t : ℕ) : ℝ :=
  ∫ ω, Y_pot t ω ∂P

/-- Definitional equation for `causalMean`. -/
theorem causalMean_def (P : Measure Ω) (Y_pot : ℕ → Ω → ℝ) (t : ℕ) :
    causalMean P Y_pot t = ∫ ω, Y_pot t ω ∂P := rfl

/-- Extend a length-$(m+1)$ covariate history $\overline{w}_m$ with a new observation $w_{m+1}$
to obtain a length-$(m+2)$ history. -/
def snocHist {α : Type*} {m : ℕ} (w : Fin (m + 1) → α) (x : α) : Fin (m + 2) → α :=
  Fin.snoc w x

/-- Definitional equation for `snocHist`. -/
theorem snocHist_def {α : Type*} {m : ℕ} (w : Fin (m + 1) → α) (x : α) :
    snocHist w x = Fin.snoc w x := rfl

/-- Truncating `snocHist w x` back to horizon $m$ recovers `w`. -/
@[simp] theorem histPrefix_snocHist {α : Type*} {m : ℕ} (w : Fin (m + 1) → α) (x : α) :
    histPrefix (Nat.le_succ m) (snocHist w x) = w := by
  ext i
  exact Fin.snoc_castSucc (α := fun _ ↦ α) x w i

/-- The last coordinate of `snocHist w x` is `x`. -/
@[simp] theorem snocHist_last {α : Type*} {m : ℕ} (w : Fin (m + 1) → α) (x : α) :
    snocHist w x (Fin.last (m + 1)) = x := by
  simp [snocHist_def]

omit [MeasurableSpace Ω] in
/-- Combining `hist X m ω` with `X (m + 1) ω` via `snocHist` yields `hist X (m + 1) ω`. -/
@[simp] theorem snocHist_hist {α : Type*} {X : ℕ → Ω → α} (m : ℕ) (ω : Ω) :
    snocHist (hist X m ω) (X (m + 1) ω) = hist X (m + 1) ω := by
  ext ⟨i, hi⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
  · simp [snocHist_def, Fin.snoc, hlt]
  · exact Fin.snoc_last (α := fun _ ↦ α) (X (m + 1) ω) (hist X m ω)

/-- Auxiliary downward kernel integration recursion for `seqKernelGFormulaTerm`: integrates a
function of length-$(k+1)$ histories sequentially against Markov kernels
$\kappa_m(\cdot \mid \overline{w}_m)$. -/
noncomputable def seqKernelIter (κ : (m : ℕ) → Kernel (Fin (m + 1) → 𝒲) 𝒲) (k : ℕ)
    (h : (Fin (k + 1) → 𝒲) → ℝ) : (d : ℕ) → (Fin (k - d + 1) → 𝒲) → ℝ
  | 0 => h
  | d + 1 =>
      fun w ↦ ∫ x, seqKernelIter κ k h d
        (by
          by_cases hd : d + 1 ≤ k
          · have hidx : k - d + 1 = (k - (d + 1) + 1) + 1 := by omega
            exact hidx ▸ snocHist w x
          · exact fun _ ↦ w ⟨0, Nat.zero_lt_succ _⟩)
        ∂(κ (k - (d + 1)) w)

/-- Product-of-conditional-laws $g$-formula integral
$$\int h(\overline{w}_k) \prod_{m=0}^k
dF(w_m \mid \overline{w}_{m-1}, \overline{g}_{m-1}(\overline{w}_{m-1}))$$
represented via initial law $\mu_0$ on $\mathcal{W}$ and transition Markov kernels $\kappa_m$. -/
noncomputable def seqKernelGFormulaTerm (μ₀ : Measure 𝒲)
    (κ : (m : ℕ) → Kernel (Fin (m + 1) → 𝒲) 𝒲) (k : ℕ)
    (h : (Fin (k + 1) → 𝒲) → ℝ) : ℝ :=
  ∫ w₀, seqKernelIter κ k h k (by rw [Nat.sub_self]; exact fun _ ↦ w₀) ∂μ₀

/-- Definitional equation for `seqKernelGFormulaTerm`. -/
theorem seqKernelGFormulaTerm_def (μ₀ : Measure 𝒲)
    (κ : (m : ℕ) → Kernel (Fin (m + 1) → 𝒲) 𝒲) (k : ℕ)
    (h : (Fin (k + 1) → 𝒲) → ℝ) :
    seqKernelGFormulaTerm μ₀ κ k h =
      ∫ w₀, seqKernelIter κ k h k (by rw [Nat.sub_self]; exact fun _ ↦ w₀) ∂μ₀ := rfl

end IteratedCondExpAndGFormula

section LinearityAndBridge

variable {Ω 𝒲 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲]

/-- Stagewise integrability of the backward iterated conditional expectations $Q^{(k, m+1)}(Z)$
with respect to $P[\cdot \mid \overline{A}_m = \overline{g}_m(\overline{W}_m)]$ for all
$m \le k$. -/
def IsIterIntegrable (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜)
    (g : DynamicRegime 𝒲 𝒜) (k : ℕ) (Z : Ω → ℝ) : Prop :=
  ∀ m ≤ k, Integrable (iterCondExp P W A g k (m + 1) Z) (P[|regimeEvent W A g m])

/-- Definitional equation for `IsIterIntegrable`. -/
theorem isIterIntegrable_def (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜)
    (g : DynamicRegime 𝒲 𝒜) (k : ℕ) (Z : Ω → ℝ) :
    IsIterIntegrable P W A g k Z =
      ∀ m ≤ k, Integrable (iterCondExp P W A g k (m + 1) Z) (P[|regimeEvent W A g m]) := rfl

/-- Pointwise a.e. congruence under `P[|regimeEvent W A g k]` propagates through all stages of
`iterCondExp` under sequential positivity. -/
theorem iterCondExp_congr_ae {P : Measure Ω}
    {W : ℕ → Ω → 𝒲} {hW : ∀ t, Measurable (W t)} {A : ℕ → Ω → 𝒜} {g : DynamicRegime 𝒲 𝒜}
    {τ k : ℕ} (hk : k ≤ τ) (hpos : HasSequentialPositivityDyn P W hW A g τ)
    {Z₁ Z₂ : Ω → ℝ} (hZ : Z₁ =ᵐ[P[|regimeEvent W A g k]] Z₂) :
    ∀ m ≤ k, iterCondExp P W A g k m Z₁ =ᵐ[P[|regimeEvent W A g m]]
      iterCondExp P W A g k m Z₂ := by
  intro m hmk
  obtain ⟨d, rfl⟩ : ∃ d, k = m + d := ⟨k - m, by omega⟩
  induction d generalizing m with
  | zero =>
      simp only [Nat.add_zero] at hZ ⊢
      rw [iterCondExp_eq_condExp P W A g le_rfl Z₁, iterCondExp_eq_condExp P W A g le_rfl Z₂,
        iterCondExp_succ_self, iterCondExp_succ_self]
      exact condExp_congr_ae hZ
  | succ d ih =>
      have hm_le : m ≤ m + (d + 1) := by omega
      have hm1_le : m + 1 ≤ m + (d + 1) := by omega
      have hsub : m + (d + 1) = (m + 1) + d := by omega
      have hih : iterCondExp P W A g (m + (d + 1)) (m + 1) Z₁ =ᵐ[P[|regimeEvent W A g (m + 1)]]
          iterCondExp P W A g (m + (d + 1)) (m + 1) Z₂ := by
        rw [hsub] at hk hZ ⊢
        exact ih (m + 1) hk hZ (Nat.le_add_right (m + 1) d)
      have hae_prev :
          iterCondExp P W A g (m + (d + 1)) (m + 1) Z₁ =ᵐ[P[|regimeEvent W A g m]]
            iterCondExp P W A g (m + (d + 1)) (m + 1) Z₂ :=
        hpos.ae_prev_of_ae_succ (le_trans hm1_le hk)
          (stronglyMeasurable_iterCondExp P W A g hm1_le Z₁)
          (stronglyMeasurable_iterCondExp P W A g hm1_le Z₂) hih
      rw [iterCondExp_eq_condExp P W A g hm_le Z₁, iterCondExp_eq_condExp P W A g hm_le Z₂]
      exact condExp_congr_ae hae_prev

/-- `seqGFormulaTerm` respects `P[|regimeEvent W A g k]`-a.e. equality. -/
theorem seqGFormulaTerm_congr_ae {P : Measure Ω}
    {W : ℕ → Ω → 𝒲} {hW : ∀ t, Measurable (W t)} {A : ℕ → Ω → 𝒜} {g : DynamicRegime 𝒲 𝒜}
    {τ k : ℕ} (hk : k ≤ τ) (hpos : HasSequentialPositivityDyn P W hW A g τ)
    {Z₁ Z₂ : Ω → ℝ} (hZ : Z₁ =ᵐ[P[|regimeEvent W A g k]] Z₂) :
    seqGFormulaTerm P W A g k Z₁ = seqGFormulaTerm P W A g k Z₂ := by
  rw [seqGFormulaTerm_def, seqGFormulaTerm_def]
  exact integral_congr_ae (iterCondExp_congr_ae hk hpos hZ 0 (Nat.zero_le k))

/-- Subtraction linearity of `iterCondExp` for stagewise-integrable random variables. -/
theorem iterCondExp_sub {P : Measure Ω}
    {W : ℕ → Ω → 𝒲} {hW : ∀ t, Measurable (W t)} {A : ℕ → Ω → 𝒜} {g : DynamicRegime 𝒲 𝒜}
    {τ k : ℕ} (hk : k ≤ τ) (hpos : HasSequentialPositivityDyn P W hW A g τ)
    {Z₁ Z₂ : Ω → ℝ} (hZ₁ : IsIterIntegrable P W A g k Z₁)
    (hZ₂ : IsIterIntegrable P W A g k Z₂) :
    ∀ m ≤ k, iterCondExp P W A g k m (fun ω ↦ Z₁ ω - Z₂ ω) =ᵐ[P[|regimeEvent W A g m]]
      fun ω ↦ iterCondExp P W A g k m Z₁ ω - iterCondExp P W A g k m Z₂ ω := by
  intro m hmk
  obtain ⟨d, rfl⟩ : ∃ d, k = m + d := ⟨k - m, by omega⟩
  induction d generalizing m with
  | zero =>
      simp only [Nat.add_zero] at hZ₁ hZ₂ ⊢
      rw [iterCondExp_eq_condExp P W A g le_rfl _, iterCondExp_eq_condExp P W A g le_rfl Z₁,
        iterCondExp_eq_condExp P W A g le_rfl Z₂,
        iterCondExp_succ_self, iterCondExp_succ_self, iterCondExp_succ_self]
      have h1 : Integrable Z₁ (P[|regimeEvent W A g m]) := by
        simpa only [iterCondExp_succ_self] using hZ₁ m le_rfl
      have h2 : Integrable Z₂ (P[|regimeEvent W A g m]) := by
        simpa only [iterCondExp_succ_self] using hZ₂ m le_rfl
      exact condExp_sub h1 h2 (histSigma W m)
  | succ d ih =>
      have hm_le : m ≤ m + (d + 1) := by omega
      have hm1_le : m + 1 ≤ m + (d + 1) := by omega
      have hsub : m + (d + 1) = (m + 1) + d := by omega
      have hZ₁' : IsIterIntegrable P W A g ((m + 1) + d) Z₁ := hsub ▸ hZ₁
      have hZ₂' : IsIterIntegrable P W A g ((m + 1) + d) Z₂ := hsub ▸ hZ₂
      have hih : iterCondExp P W A g (m + (d + 1)) (m + 1) (fun ω ↦ Z₁ ω - Z₂ ω)
          =ᵐ[P[|regimeEvent W A g (m + 1)]]
          fun ω ↦ iterCondExp P W A g (m + (d + 1)) (m + 1) Z₁ ω -
            iterCondExp P W A g (m + (d + 1)) (m + 1) Z₂ ω := by
        rw [hsub] at hk ⊢
        exact ih (m + 1) hk hZ₁' hZ₂' (Nat.le_add_right (m + 1) d)
      have hae_prev : iterCondExp P W A g (m + (d + 1)) (m + 1) (fun ω ↦ Z₁ ω - Z₂ ω)
          =ᵐ[P[|regimeEvent W A g m]]
          fun ω ↦ iterCondExp P W A g (m + (d + 1)) (m + 1) Z₁ ω -
            iterCondExp P W A g (m + (d + 1)) (m + 1) Z₂ ω :=
        hpos.ae_prev_of_ae_succ (le_trans hm1_le hk)
          (stronglyMeasurable_iterCondExp P W A g hm1_le _)
          ((stronglyMeasurable_iterCondExp P W A g hm1_le Z₁).sub
            (stronglyMeasurable_iterCondExp P W A g hm1_le Z₂)) hih
      rw [iterCondExp_eq_condExp P W A g hm_le _, iterCondExp_eq_condExp P W A g hm_le Z₁,
        iterCondExp_eq_condExp P W A g hm_le Z₂]
      exact (condExp_congr_ae hae_prev).trans
        (condExp_sub (hZ₁ m hm_le) (hZ₂ m hm_le) (histSigma W m))

/-- Linearity of `seqGFormulaTerm` with respect to subtraction of stagewise-integrable random
variables. -/
theorem seqGFormulaTerm_sub {P : Measure Ω}
    {W : ℕ → Ω → 𝒲} {hW : ∀ t, Measurable (W t)} {A : ℕ → Ω → 𝒜} {g : DynamicRegime 𝒲 𝒜}
    {τ k : ℕ} (hk : k ≤ τ) (hpos : HasSequentialPositivityDyn P W hW A g τ)
    {Z₁ Z₂ : Ω → ℝ} (hZ₁ : IsIterIntegrable P W A g k Z₁)
    (hZ₂ : IsIterIntegrable P W A g k Z₂) :
    seqGFormulaTerm P W A g k (fun ω ↦ Z₁ ω - Z₂ ω) =
      seqGFormulaTerm P W A g k Z₁ - seqGFormulaTerm P W A g k Z₂ := by
  rw [seqGFormulaTerm_def, seqGFormulaTerm_def, seqGFormulaTerm_def,
    integral_congr_ae (iterCondExp_sub hk hpos hZ₁ hZ₂ 0 (Nat.zero_le k)),
    integral_sub (integrable_iterCondExp P W A g (Nat.zero_le k) Z₁)
      (integrable_iterCondExp P W A g (Nat.zero_le k) Z₂)]

end LinearityAndBridge

end

end Papers.arxiv_2206_05788
