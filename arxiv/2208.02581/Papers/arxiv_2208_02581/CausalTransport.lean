module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémi Lassalle, "A mass transport approach
   to the optimization of adapted couplings of real valued random variables", arXiv:2208.02581,
   https://arxiv.org/abs/2208.02581. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.MeasurableSpace.NullAugmentation
public import Mathlib.Probability.CDF
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Process.Filtration
public import TauCeti.MeasureTheory.OptimalTransport.Disintegration

/-!
# Null-Completions, Stopped Borel Filtrations, and Transport Kernels

This module formalizes Section 2 of Rémi Lassalle, *"A mass transport approach to the
optimization of adapted couplings of real valued random variables"* (`arXiv:2208.02581`), under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2208.02581».nullNegligible`, `Papers.«arxiv-2208.02581».nullCompletion`:
  the collection $\mathcal{N}^\nu$ of subsets of $\nu$-null Borel sets and the $\nu$-completion
  $\mathcal{G}^\nu = \sigma(\mathcal{G} \cup \mathcal{N}^\nu)$, with equivalence to
  `eventuallyMeasurableSpace` and almost-everywhere measurability characterizations.
- `Papers.«arxiv-2208.02581».stoppedGeneratingSet`, `Papers.«arxiv-2208.02581».stoppedSigma`,
  `Papers.«arxiv-2208.02581».stoppedFiltration`:
  the generating class $\mathcal{C}_t = \{(-\infty, a] \mid a < t\}$ and stopped Borel filtration
  $\mathcal{B}_t(\mathbb{R}) = \{A \in \mathcal{B}(\mathbb{R}) \mid A \subseteq (-\infty, t)
  \text{ or } [t, +\infty) \subseteq A\}$, together with $\sigma(\mathcal{C}_t)$,
  $\rho_t^{-1}(\mathcal{B}(\mathbb{R}))$, and $\rho_t \circ \rho_u = \rho_{\min(t, u)}$
  (`min_comp_min`) identities and function measurability characterizations.
- `Papers.«arxiv-2208.02581».IsTransportKernel`, `Papers.«arxiv-2208.02581».kernelPhi`,
  `Papers.«arxiv-2208.02581».condCdf`:
  transport kernels $Q_\gamma$, evaluation maps $\phi_B(x) = Q_\gamma^x(B)$, existence via
  `Measure.condKernel`, $\eta$-almost-everywhere uniqueness, and conditional cumulative
  distribution functions $F^\gamma_x(y)$ with Stieltjes / càdlàg regularity.

## Source correspondence

Source file: `AdaptedCouplArxivV2.tex` (`arXiv:2208.02581`)

- Section 2 (`\label{section1}`, `\label{Ctdef}`, `\label{phibdef}`, `\label{eqmle4}`):
  `nullNegligible`, `nullCompletion`, `stoppedGeneratingSet`, `stoppedSigma`, `stoppedFiltration`,
  `IsTransportKernel`, `exists_isTransportKernel`, `IsTransportKernel.ae_eq`, `kernelPhi`,
  `condCdf`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory MeasurableSpace ProbabilityTheory Set Topology
open scoped ENNReal NNReal symmDiff

namespace Papers.arxiv_2208_02581

/-! ### Section 2.1: Null-negligible sets and $\nu$-completions -/

section NullCompletion

variable {α : Type*}

/-- The collection $\mathcal{N}^\nu = \{N \subseteq \alpha \mid \exists A \in \mathcal{B},
N \subseteq A \wedge \nu(A) = 0\}$ of subsets of ambient measurable $\nu$-null sets. -/
def nullNegligible [MeasurableSpace α] (ν : Measure α) : Set (Set α) :=
  {N : Set α | ∃ A : Set α, MeasurableSet A ∧ N ⊆ A ∧ ν A = 0}

/-- Definitional unfolding of `nullNegligible`. -/
theorem nullNegligible_def [MeasurableSpace α] (ν : Measure α) :
    nullNegligible ν = {N : Set α | ∃ A : Set α, MeasurableSet A ∧ N ⊆ A ∧ ν A = 0} :=
  rfl

/-- A subset belongs to `nullNegligible ν` if and only if its outer measure under $\nu$ is zero. -/
@[simp, grind =]
theorem mem_nullNegligible_iff [MeasurableSpace α] {ν : Measure α} {N : Set α} :
    N ∈ nullNegligible ν ↔ ν N = 0 := by
  constructor
  · rintro ⟨A, _, hNA, hA0⟩
    exact measure_mono_null hNA hA0
  · intro hN
    exact ⟨toMeasurable ν N, measurableSet_toMeasurable ν N, subset_toMeasurable ν N, by
      rw [measure_toMeasurable, hN]⟩

/-- The $\nu$-completion $\mathcal{G}^\nu = \sigma(\mathcal{G} \cup \mathcal{N}^\nu)$ of a
$\sigma$-algebra $m$ with respect to an ambient measure $\nu$. -/
@[instance_reducible]
def nullCompletion (m : MeasurableSpace α) [MeasurableSpace α] (ν : Measure α) :
    MeasurableSpace α :=
  MeasurableSpace.generateFrom ({s : Set α | MeasurableSet[m] s} ∪ nullNegligible ν)

/-- Definitional unfolding of `nullCompletion`. -/
theorem nullCompletion_def (m : MeasurableSpace α) [MeasurableSpace α] (ν : Measure α) :
    nullCompletion m ν =
      MeasurableSpace.generateFrom ({s : Set α | MeasurableSet[m] s} ∪ nullNegligible ν) :=
  rfl

/-- Every $m$-measurable set is measurable in `nullCompletion m ν`. -/
theorem measurableSet_nullCompletion_of_measurableSet {m : MeasurableSpace α} [MeasurableSpace α]
    (ν : Measure α) {s : Set α} (hs : MeasurableSet[m] s) :
    MeasurableSet[nullCompletion m ν] s :=
  measurableSet_generateFrom (Or.inl hs)

/-- Every $\nu$-null subset is measurable in `nullCompletion m ν`. -/
theorem measurableSet_nullCompletion_of_null (m : MeasurableSpace α) [MeasurableSpace α]
    {ν : Measure α} {N : Set α} (hN : ν N = 0) :
    MeasurableSet[nullCompletion m ν] N :=
  measurableSet_generateFrom (Or.inr (mem_nullNegligible_iff.mpr hN))

/-- Every $\sigma$-algebra $m$ is contained in its $\nu$-completion `nullCompletion m ν`. -/
theorem le_nullCompletion (m : MeasurableSpace α) [MeasurableSpace α] (ν : Measure α) :
    m ≤ nullCompletion m ν :=
  fun _ hs ↦ measurableSet_nullCompletion_of_measurableSet ν hs

/-- `nullCompletion` is monotone in the $\sigma$-algebra argument. -/
theorem nullCompletion_mono {m₁ m₂ : MeasurableSpace α} [MeasurableSpace α] (ν : Measure α)
    (hm : m₁ ≤ m₂) :
    nullCompletion m₁ ν ≤ nullCompletion m₂ ν :=
  generateFrom_le fun _ hs ↦ hs.elim
    (fun hs₁ ↦ measurableSet_nullCompletion_of_measurableSet ν (hm _ hs₁))
    (fun hN ↦ measurableSet_generateFrom (Or.inr hN))

/-- `nullCompletion` is idempotent: $(\mathcal{G}^\nu)^\nu = \mathcal{G}^\nu$. -/
@[simp, grind =]
theorem nullCompletion_idem (m : MeasurableSpace α) [MeasurableSpace α] (ν : Measure α) :
    nullCompletion (nullCompletion m ν) ν = nullCompletion m ν :=
  le_antisymm
    (generateFrom_le fun _ hs ↦ hs.elim id (fun hN ↦ measurableSet_generateFrom (Or.inr hN)))
    (le_nullCompletion (nullCompletion m ν) ν)

/-- `nullCompletion m ν` coincides with Mathlib's `eventuallyMeasurableSpace m (ae ν)`. -/
theorem nullCompletion_eq_eventuallyMeasurableSpace (m : MeasurableSpace α) [MeasurableSpace α]
    (ν : Measure α) :
    nullCompletion m ν = eventuallyMeasurableSpace m (ae ν) := by
  refine le_antisymm ?_ ?_
  · refine generateFrom_le ?_
    rintro s (hs | hN)
    · exact ⟨s, hs, Eventually.of_forall fun _ ↦ by rfl⟩
    · exact ⟨∅, @MeasurableSet.empty α m, ae_eq_empty.mpr (mem_nullNegligible_iff.mp hN)⟩
  · intro s ⟨B, hB, hsB⟩
    have hdiff : ν (s ∆ B) = 0 := measure_symmDiff_eq_zero_iff.mpr hsB
    have hB' : MeasurableSet[nullCompletion m ν] B :=
      measurableSet_nullCompletion_of_measurableSet ν hB
    have hdiff' : MeasurableSet[nullCompletion m ν] (s ∆ B) :=
      measurableSet_nullCompletion_of_null m hdiff
    simpa only [symmDiff_symmDiff_cancel_right] using
      @MeasurableSet.symmDiff α (nullCompletion m ν) (s ∆ B) B hdiff' hB'

/-- A set is measurable in `nullCompletion m ν` if and only if it is $\nu$-almost everywhere equal
to an $m$-measurable set. -/
@[simp]
theorem measurableSet_nullCompletion_iff {m : MeasurableSpace α} [MeasurableSpace α]
    {ν : Measure α} {s : Set α} :
    MeasurableSet[nullCompletion m ν] s ↔ ∃ B : Set α, MeasurableSet[m] B ∧ s =ᵐ[ν] B := by
  rw [nullCompletion_eq_eventuallyMeasurableSpace]
  rfl

/-- Under a complete measure $\nu$, `nullCompletion m ν` agrees with
`MeasureTheory.augmentSigma`. -/
theorem nullCompletion_eq_augmentSigma (m : MeasurableSpace α) [MeasurableSpace α]
    (ν : Measure α) [ν.IsComplete] :
    nullCompletion m ν = MeasureTheory.augmentSigma m ν := by
  rw [nullCompletion_eq_eventuallyMeasurableSpace,
    MeasureTheory.augmentSigma_eq_eventuallyMeasurableSpace]

/-- Every set measurable in `nullCompletion m ν` for $m \le m_0$ is $\nu$-null measurable. -/
theorem nullMeasurableSet_of_measurableSet_nullCompletion {m : MeasurableSpace α}
    [m₀ : MeasurableSpace α] {ν : Measure α} (hm : m ≤ m₀) {s : Set α}
    (hs : MeasurableSet[nullCompletion m ν] s) :
    NullMeasurableSet s ν := by
  obtain ⟨B, hB, hsB⟩ := measurableSet_nullCompletion_iff.mp hs
  exact ⟨B, hm B hB, hsB⟩

private lemma exists_measurable_ae_eq_ennreal_of_nullCompletion {m : MeasurableSpace α}
    [MeasurableSpace α] {ν : Measure α} {h : α → ℝ≥0∞}
    (hh : Measurable[nullCompletion m ν] h) :
    ∃ h' : α → ℝ≥0∞, Measurable[m] h' ∧ h =ᵐ[ν] h' := by
  have hB_ex : ∀ (n k : ℕ), ∃ B : Set α, MeasurableSet[m] B ∧
      {x : α | ((k + 1 : ℝ≥0∞) / 2 ^ n) ≤ h x} =ᵐ[ν] B := fun n k ↦
    measurableSet_nullCompletion_iff.mp (hh measurableSet_Ici)
  choose B hBm hBae using hB_ex
  let step : ℕ → ℕ → α → ℝ≥0∞ := fun n k x ↦
    (B n k).indicator (fun _ ↦ ((k + 1 : ℝ≥0∞) / 2 ^ n)) x
  have hstep_meas : ∀ n k, Measurable[m] (step n k) := fun n k ↦
    (@measurable_const ℝ≥0∞ α _ m _).indicator (hBm n k)
  refine ⟨fun x ↦ ⨆ (n : ℕ) (k : ℕ), step n k x,
    Measurable.iSup fun n ↦ Measurable.iSup fun k ↦ hstep_meas n k, ?_⟩
  have hall : ∀ᵐ x ∂ν, ∀ n k : ℕ, (((k + 1 : ℝ≥0∞) / 2 ^ n) ≤ h x) ↔ x ∈ B n k := by
    rw [ae_all_iff]
    intro n
    rw [ae_all_iff]
    intro k
    filter_upwards [hBae n k] with x hx
    exact hx
  filter_upwards [hall] with x hx
  refine le_antisymm ?_ (iSup₂_le fun n k ↦ ?_)
  · by_cases hhx : h x = ∞
    · have hall_top : ∀ k : ℕ, ((k + 1 : ℝ≥0∞) / 2 ^ 0) ≤ ⨆ (n' : ℕ) (k'' : ℕ), step n' k'' x := by
        intro k
        have hmem : x ∈ B 0 k := (hx 0 k).mp (hhx ▸ le_top)
        exact le_iSup₂_of_le 0 k (by simp [step, Set.indicator_of_mem, hmem])
      have hsup_top : (⨆ (n' : ℕ) (k'' : ℕ), step n' k'' x) = ∞ := by
        refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
        obtain ⟨k, hk⟩ := exists_nat_gt (r : ℝ)
        have hk' : (r : ℝ≥0∞) ≤ ((k + 1 : ℝ≥0∞) / 2 ^ 0) := by
          simp only [pow_zero, div_one]
          exact_mod_cast (hk.le.trans (le_add_of_nonneg_right zero_le_one))
        exact hk'.trans (hall_top k)
      rw [hsup_top]
      exact le_top
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_two_pow_lt (a := ε) (by positivity)
      have hn' : ((2 : ℝ≥0∞) ^ n)⁻¹ ≤ ε := by
        rw [ENNReal.inv_pow]
        exact hn.le
      obtain ⟨k, hk_lo, hk_hi⟩ :
          ∃ k : ℕ, ((k : ℝ≥0∞) / 2 ^ n) ≤ h x ∧ h x < ((k + 1 : ℝ≥0∞) / 2 ^ n) := by
        have hfin : h x * 2 ^ n ≠ ∞ :=
          ENNReal.mul_ne_top hhx (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
        refine ⟨⌊(h x * 2 ^ n).toReal⌋₊, ?_, ?_⟩
        · have hle1 : ((⌊(h x * 2 ^ n).toReal⌋₊ : ℕ) : ℝ≥0∞) ≤
              ENNReal.ofReal (h x * 2 ^ n).toReal := by
            rw [← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal (Nat.floor_le ENNReal.toReal_nonneg)
          rw [ENNReal.ofReal_toReal hfin] at hle1
          exact (ENNReal.div_le_iff (by positivity)
            (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)).mpr hle1
        · have hlt1 : ENNReal.ofReal (h x * 2 ^ n).toReal <
              ((⌊(h x * 2 ^ n).toReal⌋₊ + 1 : ℕ) : ℝ≥0∞) := by
            rw [← ENNReal.ofReal_natCast]
            refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr ?_
            rw [Nat.cast_add, Nat.cast_one]
            exact Nat.lt_floor_add_one _
          rw [ENNReal.ofReal_toReal hfin, Nat.cast_add, Nat.cast_one] at hlt1
          exact (ENNReal.lt_div_iff_mul_lt (Or.inl (by positivity))
            (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))).mpr hlt1
      rcases eq_or_ne k 0 with rfl | hk0
      · simp only [Nat.cast_zero, zero_add] at hk_hi
        have h1 : ((1 : ℝ≥0∞) / 2 ^ n) = ((2 : ℝ≥0∞) ^ n)⁻¹ := one_div _
        rw [h1] at hk_hi
        exact hk_hi.le.trans (hn'.trans le_add_self)
      · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        have hmem : x ∈ B n k' := (hx n k').mp (by simpa [Nat.cast_add] using hk_lo)
        have hstep_le : ((k' + 1 : ℝ≥0∞) / 2 ^ n) ≤ ⨆ (n' : ℕ) (k'' : ℕ), step n' k'' x :=
          le_iSup₂_of_le n k' (by simp [step, Set.indicator_of_mem, hmem])
        have hdiff : ((k' + 1 + 1 : ℝ≥0∞) / 2 ^ n) =
            ((k' + 1 : ℝ≥0∞) / 2 ^ n) + ((2 : ℝ≥0∞) ^ n)⁻¹ := by
          rw [ENNReal.add_div, one_div]
        calc h x ≤ ((k' + 1 + 1 : ℝ≥0∞) / 2 ^ n) := by simpa [Nat.cast_add] using hk_hi.le
          _ = ((k' + 1 : ℝ≥0∞) / 2 ^ n) + ((2 : ℝ≥0∞) ^ n)⁻¹ := hdiff
          _ ≤ (⨆ (n' : ℕ) (k'' : ℕ), step n' k'' x) + ε := add_le_add hstep_le hn'
  · by_cases hmem : x ∈ B n k
    · simpa [step, Set.indicator_of_mem, hmem] using (hx n k).mpr hmem
    · simp [step, Set.indicator_of_notMem, hmem]

/-- A real-valued function $f : \alpha \to \mathbb{R}$ is measurable with respect to
`nullCompletion m ν` if and only if it is $\nu$-almost everywhere equal to an $m$-measurable
function. -/
theorem measurable_nullCompletion_iff {m : MeasurableSpace α} [MeasurableSpace α]
    {ν : Measure α} {f : α → ℝ} :
    Measurable[nullCompletion m ν] f ↔ ∃ g : α → ℝ, Measurable[m] g ∧ f =ᵐ[ν] g := by
  constructor
  · intro hf
    obtain ⟨h₁, hh₁m, hh₁ae⟩ := exists_measurable_ae_eq_ennreal_of_nullCompletion
      (ENNReal.measurable_ofReal.comp hf)
    obtain ⟨h₂, hh₂m, hh₂ae⟩ := exists_measurable_ae_eq_ennreal_of_nullCompletion
      (ENNReal.measurable_ofReal.comp hf.neg)
    refine ⟨fun x ↦ (h₁ x).toReal - (h₂ x).toReal,
      hh₁m.ennreal_toReal.sub hh₂m.ennreal_toReal, ?_⟩
    filter_upwards [hh₁ae, hh₂ae] with x hx₁ hx₂
    simp only [Function.comp_apply, Pi.neg_apply] at hx₁ hx₂
    rw [← hx₁, ← hx₂]
    rcases le_total 0 (f x) with hfx | hfx
    · rw [ENNReal.toReal_ofReal hfx, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hfx),
        ENNReal.toReal_zero, sub_zero]
    · rw [ENNReal.ofReal_of_nonpos hfx, ENNReal.toReal_zero, zero_sub,
        ENNReal.toReal_ofReal (neg_nonneg.mpr hfx), neg_neg]
  · rintro ⟨g, hg, hfg⟩ s hs
    rw [measurableSet_nullCompletion_iff]
    exact ⟨g ⁻¹' s, hg hs, hfg.preimage s⟩

end NullCompletion

/-! ### Section 2.2: Stopped Borel filtration $(\mathcal{B}_t(\mathbb{R}))_{t \in \mathbb{R}}$ -/

section StoppedFiltration

/-- The generating family $\mathcal{C}_t = \{(-\infty, a] \mid a < t\}$ of half-infinite closed
intervals strictly below $t \in \mathbb{R}$. -/
def stoppedGeneratingSet (t : ℝ) : Set (Set ℝ) :=
  {s : Set ℝ | ∃ a < t, s = Iic a}

/-- Definitional unfolding of `stoppedGeneratingSet`. -/
theorem stoppedGeneratingSet_def (t : ℝ) :
    stoppedGeneratingSet t = {s : Set ℝ | ∃ a < t, s = Iic a} :=
  rfl

/-- Membership characterization for `stoppedGeneratingSet`. -/
@[simp, grind =]
theorem mem_stoppedGeneratingSet_iff {t : ℝ} {s : Set ℝ} :
    s ∈ stoppedGeneratingSet t ↔ ∃ a < t, s = Iic a :=
  Iff.rfl

/-- `stoppedGeneratingSet t` is a $\pi$-system: the intersection of two rays $(-\infty, a]$ and
$(-\infty, b]$ with $a, b < t$ is $(-\infty, \min(a, b)]$ with $\min(a, b) < t$. -/
theorem isPiSystem_stoppedGeneratingSet (t : ℝ) :
    IsPiSystem (stoppedGeneratingSet t) := by
  rintro s₁ ⟨a, ha, rfl⟩ s₂ ⟨b, hb, rfl⟩ _
  exact ⟨min a b, min_lt_iff.mpr (Or.inl ha), Iic_inter_Iic⟩

/-- The stopped Borel $\sigma$-algebra $\mathcal{B}_t(\mathbb{R}) = \{A \in \mathcal{B}(\mathbb{R})
\mid A \subseteq (-\infty, t) \text{ or } [t, +\infty) \subseteq A\}$ at time $t \in \mathbb{R}$. -/
@[instance_reducible]
def stoppedSigma (t : ℝ) : MeasurableSpace ℝ where
  MeasurableSet' A := MeasurableSet A ∧ (A ⊆ Iio t ∨ Ici t ⊆ A)
  measurableSet_empty := ⟨MeasurableSet.empty, Or.inl (empty_subset _)⟩
  measurableSet_compl := by
    rintro A ⟨hA, hsub | hsup⟩
    · refine ⟨hA.compl, Or.inr ?_⟩
      rw [← compl_Iio]
      exact compl_subset_compl.mpr hsub
    · refine ⟨hA.compl, Or.inl ?_⟩
      have hcompl : (Ici t)ᶜ = Iio t := compl_Ici
      rw [← hcompl]
      exact compl_subset_compl.mpr hsup
  measurableSet_iUnion := by
    intro f hf
    refine ⟨MeasurableSet.iUnion fun n ↦ (hf n).1, ?_⟩
    by_cases hex : ∃ n, Ici t ⊆ f n
    · obtain ⟨n, hn⟩ := hex
      exact Or.inr (hn.trans (subset_iUnion f n))
    · push Not at hex
      refine Or.inl (iUnion_subset fun n ↦ ?_)
      rcases (hf n).2 with hsub | hsup
      · exact hsub
      · exact (hex n hsup).elim

/-- Explicit characterization of measurable sets in `stoppedSigma t`. -/
theorem measurableSet_stoppedSigma_iff (t : ℝ) (A : Set ℝ) :
    MeasurableSet[stoppedSigma t] A ↔ MeasurableSet A ∧ (A ⊆ Iio t ∨ Ici t ⊆ A) :=
  Iff.rfl

/-- Every set measurable in `stoppedSigma t` is Borel measurable on $\mathbb{R}$. -/
theorem stoppedSigma_le (t : ℝ) : stoppedSigma t ≤ (inferInstance : MeasurableSpace ℝ) :=
  fun _ hA ↦ hA.1

/-- `stoppedSigma` is monotone with respect to time $t \in \mathbb{R}$. -/
theorem stoppedSigma_mono : Monotone stoppedSigma := by
  intro s t hst A ⟨hA, hcase⟩
  rcases hcase with hsub | hsup
  · exact ⟨hA, Or.inl (hsub.trans (Iio_subset_Iio hst))⟩
  · exact ⟨hA, Or.inr ((Ici_subset_Ici.mpr hst).trans hsup)⟩

/-- The stopped Borel filtration $(\mathcal{B}_t(\mathbb{R}))_{t \in \mathbb{R}}$ bundled as a
`MeasureTheory.Filtration` on $(\mathbb{R}, \mathcal{B}(\mathbb{R}))$. -/
def stoppedFiltration : Filtration ℝ (inferInstance : MeasurableSpace ℝ) where
  seq := stoppedSigma
  mono' := stoppedSigma_mono
  le' := stoppedSigma_le

/-- Evaluation of `stoppedFiltration` at time $t$ is `stoppedSigma t`. -/
@[simp, grind =]
theorem stoppedFiltration_apply (t : ℝ) : stoppedFiltration t = stoppedSigma t :=
  rfl

/-- Every ray $(-\infty, a]$ with $a < t$ is measurable in `stoppedSigma t`. -/
theorem measurableSet_stoppedSigma_Iic {a t : ℝ} (hat : a < t) :
    MeasurableSet[stoppedSigma t] (Iic a) :=
  ⟨measurableSet_Iic, Or.inl fun _ hx ↦ lt_of_le_of_lt hx hat⟩

/-- Both $(-\infty, t)$ and $[t, +\infty)$ are measurable in `stoppedSigma t`. -/
theorem measurableSet_stoppedSigma_Iio (t : ℝ) : MeasurableSet[stoppedSigma t] (Iio t) :=
  ⟨measurableSet_Iio, Or.inl Subset.rfl⟩

/-- The upper ray $[t, +\infty)$ is measurable in `stoppedSigma t`. -/
theorem measurableSet_stoppedSigma_Ici (t : ℝ) : MeasurableSet[stoppedSigma t] (Ici t) :=
  ⟨measurableSet_Ici, Or.inr Subset.rfl⟩

/-- `stoppedSigma t` coincides with the $\sigma$-algebra $\sigma(\mathcal{C}_t)$ generated by
`stoppedGeneratingSet t`. -/
theorem stoppedSigma_eq_generateFrom (t : ℝ) :
    stoppedSigma t = MeasurableSpace.generateFrom (stoppedGeneratingSet t) := by
  refine le_antisymm ?_ ?_
  · intro A ⟨hA, hcase⟩
    have hIio_m : MeasurableSet[MeasurableSpace.generateFrom (stoppedGeneratingSet t)] (Iio t) := by
      have heq : Iio t = ⋃ (q : ℚ) (_ : (q : ℝ) < t), Iic (q : ℝ) := by
        ext x
        simp only [mem_Iio, mem_iUnion, mem_Iic]
        exact ⟨fun hxt ↦ let ⟨q, hxq, hqt⟩ := exists_rat_btwn hxt; ⟨q, hqt, hxq.le⟩,
          fun ⟨q, hqt, hxq⟩ ↦ lt_of_le_of_lt hxq hqt⟩
      rw [heq]
      refine MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun hqt ↦ ?_
      exact measurableSet_generateFrom ⟨q, hqt, rfl⟩
    have hb_inter : ∀ B : Set ℝ, MeasurableSet B →
        MeasurableSet[MeasurableSpace.generateFrom (stoppedGeneratingSet t)] (B ∩ Iio t) := by
      let m' : MeasurableSpace ℝ := {
        MeasurableSet' B :=
          MeasurableSet[MeasurableSpace.generateFrom (stoppedGeneratingSet t)] (B ∩ Iio t)
        measurableSet_empty := by
          rw [empty_inter]
          exact @MeasurableSet.empty ℝ (MeasurableSpace.generateFrom (stoppedGeneratingSet t))
        measurableSet_compl := fun B hB ↦ by
          have heq : Bᶜ ∩ Iio t = Iio t \ (B ∩ Iio t) := by
            ext x
            simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff]
            tauto
          rw [heq]
          exact hIio_m.diff hB
        measurableSet_iUnion := fun f hf ↦ by
          rw [iUnion_inter]
          exact MeasurableSet.iUnion hf
      }
      have hle : Real.measurableSpace ≤ m' := by
        rw [show Real.measurableSpace = borel ℝ from rfl, Real.borel_eq_generateFrom_Iic_rat]
        refine generateFrom_le ?_
        rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
        change MeasurableSet[MeasurableSpace.generateFrom (stoppedGeneratingSet t)]
          (Iic (q : ℝ) ∩ Iio t)
        rcases lt_or_ge (q : ℝ) t with hqt | htq
        · have heq : Iic (q : ℝ) ∩ Iio t = Iic (q : ℝ) :=
            inter_eq_left.mpr fun _ hx ↦ lt_of_le_of_lt hx hqt
          rw [heq]
          exact measurableSet_generateFrom ⟨q, hqt, rfl⟩
        · have heq : Iic (q : ℝ) ∩ Iio t = Iio t :=
            inter_eq_right.mpr fun _ hx ↦ (le_of_lt hx).trans htq
          rw [heq]
          exact hIio_m
      exact fun B hB ↦ hle B hB
    rcases hcase with hsub | hsup
    · have heq : A = A ∩ Iio t := (inter_eq_left.mpr hsub).symm
      rw [heq]
      exact hb_inter A hA
    · have heq : A = (A ∩ Iio t) ∪ Ici t := by
        ext x
        simp only [mem_union, mem_inter_iff, mem_Iio, mem_Ici]
        rcases lt_or_ge x t with hxt | htx
        · exact ⟨fun hx ↦ Or.inl ⟨hx, hxt⟩,
            fun h ↦ h.elim And.left fun hge ↦ absurd hxt (not_lt.mpr hge)⟩
        · exact ⟨fun _ ↦ Or.inr htx, fun _ ↦ hsup htx⟩
      rw [heq]
      have hIci_m :
          MeasurableSet[MeasurableSpace.generateFrom (stoppedGeneratingSet t)] (Ici t) := by
        rw [← compl_Iio]
        exact hIio_m.compl
      exact (hb_inter A hA).union hIci_m
  · refine generateFrom_le ?_
    rintro _ ⟨a, hat, rfl⟩
    exact measurableSet_stoppedSigma_Iic hat

/-- `stoppedSigma t` coincides with the pullback $\rho_t^{-1}(\mathcal{B}(\mathbb{R}))$ of the Borel
$\sigma$-algebra along the continuous truncation map $\rho_t(s) = \min(s, t)$. -/
theorem stoppedSigma_eq_comap_min (t : ℝ) :
    stoppedSigma t = MeasurableSpace.comap (fun s : ℝ ↦ min s t) inferInstance := by
  refine le_antisymm ?_ ?_
  · intro A ⟨hA, hcase⟩
    rcases hcase with hsub | hsup
    · refine ⟨A ∩ Iio t, hA.inter measurableSet_Iio, ?_⟩
      ext x
      simp only [mem_preimage, mem_inter_iff, mem_Iio]
      rcases lt_or_ge x t with hxt | htx
      · rw [min_eq_left hxt.le]
        exact ⟨fun ⟨hx, _⟩ ↦ hx, fun hx ↦ ⟨hx, hxt⟩⟩
      · rw [min_eq_right htx]
        exact ⟨fun ⟨_, htt⟩ ↦ (lt_irrefl t htt).elim,
          fun hx ↦ (lt_irrefl t (lt_of_le_of_lt htx (hsub hx))).elim⟩
    · refine ⟨A ∪ Ici t, hA.union measurableSet_Ici, ?_⟩
      ext x
      simp only [mem_preimage, mem_union, mem_Ici]
      rcases lt_or_ge x t with hxt | htx
      · rw [min_eq_left hxt.le]
        exact ⟨fun h ↦ h.elim id fun hge ↦ (not_le.mpr hxt hge).elim, fun hx ↦ Or.inl hx⟩
      · rw [min_eq_right htx]
        exact ⟨fun _ ↦ hsup htx, fun _ ↦ Or.inr le_rfl⟩
  · rintro _ ⟨B, hB, rfl⟩
    have hcont : Continuous (fun s : ℝ ↦ min s t) := continuous_id.min continuous_const
    refine ⟨hcont.measurable hB, ?_⟩
    by_cases htB : t ∈ B
    · refine Or.inr fun x htx ↦ ?_
      simp only [mem_preimage, min_eq_right htx]
      exact htB
    · refine Or.inl fun x hx ↦ ?_
      simp only [mem_preimage] at hx
      by_contra hge
      simp only [mem_Iio, not_lt] at hge
      rw [min_eq_right hge] at hx
      exact htB hx

/-- Composition law $\rho_t \circ \rho_u = \rho_{\min(t, u)}$ for the truncation maps
$\rho_t(s) = \min(s, t)$. -/
theorem min_comp_min (t u s : ℝ) : min (min s u) t = min s (min t u) := by
  rw [min_assoc, min_comm u t]

/-- Characterization of `stoppedSigma t`-measurable functions $f : \mathbb{R} \to \mathbb{R}$: a
function is $\mathcal{B}_t(\mathbb{R})$-measurable if and only if it is Borel measurable and
constant on $[t, +\infty)$. -/
theorem measurable_stoppedSigma_iff {t : ℝ} {f : ℝ → ℝ} :
    Measurable[stoppedSigma t] f ↔ Measurable f ∧ ∃ c : ℝ, ∀ x ≥ t, f x = c := by
  classical
  constructor
  · intro hf
    refine ⟨hf.mono (stoppedSigma_le t) le_rfl, f t, fun x htx ↦ ?_⟩
    have hsingleton : MeasurableSet[stoppedSigma t] (f ⁻¹' {f t}) :=
      hf (MeasurableSet.singleton (f t))
    rcases hsingleton.2 with hsub | hsup
    · exfalso
      have ht : t ∈ f ⁻¹' {f t} := rfl
      exact lt_irrefl t (hsub ht)
    · exact hsup htx
  · rintro ⟨hf, c, hc⟩
    have hfeq : f = fun x ↦ if x < t then f x else c := by
      ext x
      split_ifs with hxt
      · rfl
      · exact hc x (not_lt.mp hxt)
    rw [hfeq]
    intro B hB
    have hpre : (fun x ↦ if x < t then f x else c) ⁻¹' B =
        if c ∈ B then (f ⁻¹' B ∩ Iio t) ∪ Ici t else f ⁻¹' B ∩ Iio t := by
      ext x
      by_cases hcB : c ∈ B <;> by_cases hxt : x < t
      · simp [hcB, hxt]
      · simp [hcB, hxt, not_lt.mp hxt]
      · simp [hcB, hxt]
      · simp [hcB, hxt]
    rw [hpre]
    split_ifs with hcB
    · exact ⟨((hf hB).inter measurableSet_Iio).union measurableSet_Ici, Or.inr subset_union_right⟩
    · exact ⟨(hf hB).inter measurableSet_Iio, Or.inl inter_subset_right⟩

/-- Characterization of $\mathcal{B}_t(\mathbb{R})^\eta$-measurable real functions: a function
$f : \mathbb{R} \to \mathbb{R}$ is measurable with respect to `nullCompletion (stoppedSigma t) η`
if and only if there exist a Borel measurable function $g : \mathbb{R} \to \mathbb{R}$ and $c \in
\mathbb{R}$ such that $f =^\eta g$ and $g(x) = c$ for all $x \ge t$. -/
theorem measurable_nullCompletion_stoppedSigma_iff {t : ℝ} {η : Measure ℝ} {f : ℝ → ℝ} :
    Measurable[nullCompletion (stoppedSigma t) η] f ↔
      ∃ (g : ℝ → ℝ) (c : ℝ), Measurable g ∧ f =ᵐ[η] g ∧ ∀ x ≥ t, g x = c := by
  rw [measurable_nullCompletion_iff]
  constructor
  · rintro ⟨g, hg, hfg⟩
    obtain ⟨hgm, c, hc⟩ := measurable_stoppedSigma_iff.mp hg
    exact ⟨g, c, hgm, hfg, hc⟩
  · rintro ⟨g, c, hgm, hfg, hc⟩
    exact ⟨g, measurable_stoppedSigma_iff.mpr ⟨hgm, c, hc⟩, hfg⟩

/-- For a Borel measurable function $f : \mathbb{R} \to \mathbb{R}$, measurability with respect to
$\mathcal{B}_t(\mathbb{R})^\eta$ is equivalent to the existence of a constant $c \in \mathbb{R}$
such that $f(x) = c$ for $\eta$-almost every $x \ge t$ (automatically satisfied when
$\eta([t, +\infty)) = 0$). -/
theorem measurable_nullCompletion_stoppedSigma_iff_of_measurable {t : ℝ} {η : Measure ℝ}
    {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable[nullCompletion (stoppedSigma t) η] f ↔
      ∃ c : ℝ, ∀ᵐ x ∂η, t ≤ x → f x = c := by
  rw [measurable_nullCompletion_stoppedSigma_iff]
  constructor
  · rintro ⟨g, c, _, hfg, hc⟩
    refine ⟨c, ?_⟩
    filter_upwards [hfg] with x hxeq htx
    rw [hxeq, hc x htx]
  · rintro ⟨c, hae⟩
    refine ⟨fun x ↦ if x < t then f x else c, c, ?_, ?_, fun x htx ↦ ?_⟩
    · exact Measurable.ite measurableSet_Iio hf measurable_const
    · filter_upwards [hae] with x hx
      split_ifs with hxt
      · rfl
      · exact hx (not_lt.mp hxt)
    · simp [not_lt.mpr htx]

end StoppedFiltration

/-! ### Section 2.3: Transport plans, transport kernels, and conditional CDFs -/

section TransportKernels

/-- A **transport kernel** $Q_\gamma : \mathbb{R} \to M_1(\mathbb{R})$ associated with a measure
$\gamma$ on $\mathbb{R} \times \mathbb{R}$ and source measure $\eta$ on $\mathbb{R}$ assigns a
probability measure $Q x$ to every $x \in \mathbb{R}$, varies measurably on Borel sets, and
disintegrates $\gamma$ on measurable rectangles via $\gamma(A \times B) = \int_A Q^x(B)\, d\eta(x)$.
-/
structure IsTransportKernel (η : Measure ℝ) (γ : Measure (ℝ × ℝ)) (Q : ℝ → Measure ℝ) : Prop where
  /-- Every fiber $Q(x)$ is a Borel probability measure on $\mathbb{R}$. -/
  isProbabilityMeasure : ∀ x : ℝ, IsProbabilityMeasure (Q x)
  /-- For every Borel set $B \subseteq \mathbb{R}$, $x \mapsto (Q x).\mathrm{real}(B)$ is Borel
  measurable. -/
  measurable_real : ∀ B : Set ℝ, MeasurableSet B → Measurable (fun x : ℝ ↦ (Q x).real B)
  /-- Disintegration identity on Borel rectangles $A \times B$. -/
  apply_prod : ∀ A B : Set ℝ, MeasurableSet A → MeasurableSet B →
    γ (A ×ˢ B) = ∫⁻ x in A, Q x B ∂η

/-- The evaluation function $\phi_B(x) = (Q x).\mathrm{real}(B)$ giving the proportion of mass at
$x \in \mathbb{R}$ transported into $B \subseteq \mathbb{R}$ by the kernel $Q$. -/
def kernelPhi (Q : ℝ → Measure ℝ) (B : Set ℝ) (x : ℝ) : ℝ :=
  (Q x).real B

/-- Definitional unfolding of `kernelPhi`. -/
theorem kernelPhi_def (Q : ℝ → Measure ℝ) (B : Set ℝ) (x : ℝ) :
    kernelPhi Q B x = (Q x).real B :=
  rfl

/-- Pointwise evaluation of `kernelPhi`. -/
@[simp, grind =]
theorem kernelPhi_apply (Q : ℝ → Measure ℝ) (B : Set ℝ) (x : ℝ) :
    kernelPhi Q B x = (Q x).real B :=
  rfl

/-- The conditional cumulative distribution function $F^\gamma_x(y) = \mathrm{cdf}(Q x)(y)$
associated with a kernel $Q : \mathbb{R} \to \mathrm{Measure}\,\mathbb{R}$. -/
def condCdf (Q : ℝ → Measure ℝ) (x y : ℝ) : ℝ :=
  ProbabilityTheory.cdf (Q x) y

/-- Definitional unfolding of `condCdf`. -/
theorem condCdf_def (Q : ℝ → Measure ℝ) (x y : ℝ) :
    condCdf Q x y = ProbabilityTheory.cdf (Q x) y :=
  rfl

/-- Pointwise evaluation of `condCdf`. -/
@[simp, grind =]
theorem condCdf_apply (Q : ℝ → Measure ℝ) (x y : ℝ) :
    condCdf Q x y = ProbabilityTheory.cdf (Q x) y :=
  rfl

/-- When $Q(x)$ is a probability measure, `condCdf Q x y` equals `kernelPhi Q (Iic y) x`
($(Q x).\mathrm{real}((-\infty, y])$). -/
theorem condCdf_eq_kernelPhi_Iic {Q : ℝ → Measure ℝ} (x y : ℝ) [IsProbabilityMeasure (Q x)] :
    condCdf Q x y = kernelPhi Q (Iic y) x := by
  rw [condCdf_apply, ProbabilityTheory.cdf_eq_real, kernelPhi_apply]

/-- `condCdf Q x` is monotone in $y$ for every $x \in \mathbb{R}$. -/
theorem condCdf_mono (Q : ℝ → Measure ℝ) (x : ℝ) : Monotone (condCdf Q x) :=
  ProbabilityTheory.monotone_cdf (Q x)

/-- `condCdf Q x` is right-continuous (`ContinuousWithinAt` on $[y, +\infty)$) at every
$y \in \mathbb{R}$. -/
theorem condCdf_rightContinuous (Q : ℝ → Measure ℝ) (x y : ℝ) :
    ContinuousWithinAt (condCdf Q x) (Ici y) y :=
  (ProbabilityTheory.cdf (Q x)).right_continuous y

/-- `condCdf Q x` admits finite left limits at every $y \in \mathbb{R}$ (together with
`condCdf_rightContinuous`, establishing the càdlàg property along the second variable). -/
theorem condCdf_tendsto_nhdsWithin_Iio (Q : ℝ → Measure ℝ) (x y : ℝ) :
    ∃ l ∈ Icc (0 : ℝ) 1, Tendsto (condCdf Q x) (𝓝[<] y) (𝓝 l) := by
  have hmono : Monotone (condCdf Q x) := condCdf_mono Q x
  have hlim : Tendsto (condCdf Q x) (𝓝[<] y) (𝓝 (sSup ((condCdf Q x) '' Iio y))) :=
    hmono.tendsto_nhdsLT y
  refine ⟨sSup ((condCdf Q x) '' Iio y), ⟨?_, ?_⟩, hlim⟩
  · exact ge_of_tendsto' hlim fun z ↦ ProbabilityTheory.cdf_nonneg (Q x) z
  · exact le_of_tendsto' hlim fun z ↦ ProbabilityTheory.cdf_le_one (Q x) z

/-- `condCdf Q x y` lies in $[0, 1]$ for all $x, y \in \mathbb{R}$. -/
theorem condCdf_mem_Icc (Q : ℝ → Measure ℝ) (x y : ℝ) :
    condCdf Q x y ∈ Icc (0 : ℝ) 1 :=
  ⟨ProbabilityTheory.cdf_nonneg (Q x) y, ProbabilityTheory.cdf_le_one (Q x) y⟩

/-- For any transport kernel $Q$, $x \mapsto Q x B$ (`ENNReal`-valued) is Borel measurable for every
Borel set $B \subseteq \mathbb{R}$. -/
theorem IsTransportKernel.measurable_apply {η : Measure ℝ} {γ : Measure (ℝ × ℝ)}
    {Q : ℝ → Measure ℝ} (hQ : IsTransportKernel η γ Q) {B : Set ℝ} (hB : MeasurableSet B) :
    Measurable (fun x : ℝ ↦ Q x B) := by
  have heq : (fun x : ℝ ↦ Q x B) = fun x : ℝ ↦ ENNReal.ofReal ((Q x).real B) := by
    ext x
    have : IsProbabilityMeasure (Q x) := hQ.isProbabilityMeasure x
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top (Q x) B)]
  rw [heq]
  exact ENNReal.measurable_ofReal.comp (hQ.measurable_real B hB)

/-- Bundling a transport kernel $Q$ into a `ProbabilityTheory.Kernel ℝ ℝ`. -/
def IsTransportKernel.toKernel {η : Measure ℝ} {γ : Measure (ℝ × ℝ)} {Q : ℝ → Measure ℝ}
    (hQ : IsTransportKernel η γ Q) : Kernel ℝ ℝ where
  toFun := Q
  measurable' := Measure.measurable_of_measurable_coe Q fun _ hB ↦ hQ.measurable_apply hB

/-- Pointwise evaluation of `IsTransportKernel.toKernel`. -/
@[simp, grind =]
theorem IsTransportKernel.toKernel_apply {η : Measure ℝ} {γ : Measure (ℝ × ℝ)}
    {Q : ℝ → Measure ℝ} (hQ : IsTransportKernel η γ Q) (x : ℝ) :
    hQ.toKernel x = Q x :=
  rfl

/-- `IsTransportKernel.toKernel` is a Markov kernel. -/
instance IsTransportKernel.instIsMarkovKernelToKernel {η : Measure ℝ} {γ : Measure (ℝ × ℝ)}
    {Q : ℝ → Measure ℝ} (hQ : IsTransportKernel η γ Q) :
    IsMarkovKernel hQ.toKernel :=
  ⟨fun x ↦ hQ.isProbabilityMeasure x⟩

/-- Along the first variable $x$, `condCdf Q · y` is Borel measurable for every transport kernel
$Q$ and every $y \in \mathbb{R}$. -/
theorem IsTransportKernel.measurable_condCdf_fst {η : Measure ℝ} {γ : Measure (ℝ × ℝ)}
    {Q : ℝ → Measure ℝ} (hQ : IsTransportKernel η γ Q) (y : ℝ) :
    Measurable (fun x : ℝ ↦ condCdf Q x y) := by
  have heq : (fun x : ℝ ↦ condCdf Q x y) = kernelPhi Q (Iic y) := by
    ext x
    have : IsProbabilityMeasure (Q x) := hQ.isProbabilityMeasure x
    exact condCdf_eq_kernelPhi_Iic x y
  rw [heq]
  exact hQ.measurable_real (Iic y) measurableSet_Iic

/-- Real-valued Bochner rectangle disintegration formula
$\gamma.\mathrm{real}(A \times B) = \int_A \phi_B(x)\, d\eta(x)$ for a transport kernel $Q$ when
$\eta$ is a finite measure. -/
theorem IsTransportKernel.real_apply_prod {η : Measure ℝ} [IsFiniteMeasure η]
    {γ : Measure (ℝ × ℝ)} {Q : ℝ → Measure ℝ} (hQ : IsTransportKernel η γ Q)
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    γ.real (A ×ˢ B) = ∫ x in A, (Q x).real B ∂η := by
  rw [measureReal_def, hQ.apply_prod A B hA hB]
  have hnonneg : 0 ≤ᵐ[η.restrict A] fun x : ℝ ↦ (Q x).real B :=
    Eventually.of_forall fun _ ↦ measureReal_nonneg
  have hint : IntegrableOn (fun x : ℝ ↦ (Q x).real B) A η := by
    refine Integrable.integrableOn ?_
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (hQ.measurable_real B hB).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    have : IsProbabilityMeasure (Q x) := hQ.isProbabilityMeasure x
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := Q x))
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg hint.aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  have : IsProbabilityMeasure (Q x) := hQ.isProbabilityMeasure x
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top (Q x) B)]

/-- A transport kernel $Q$ for $\gamma$ over a finite source measure $\eta$ reconstructs $\gamma$
as the composition-product $\eta \otimes_m Q$. -/
theorem IsTransportKernel.compProd_eq {η : Measure ℝ} [IsFiniteMeasure η]
    {γ : Measure (ℝ × ℝ)} {Q : ℝ → Measure ℝ} (hQ : IsTransportKernel η γ Q) :
    η ⊗ₘ hQ.toKernel = γ := by
  have hγ_univ : γ univ = η univ := by
    rw [← univ_prod_univ, hQ.apply_prod univ univ MeasurableSet.univ MeasurableSet.univ]
    simp only [Measure.restrict_univ]
    have h1 : ∀ x : ℝ, Q x univ = 1 := fun x ↦ by
      have : IsProbabilityMeasure (Q x) := hQ.isProbabilityMeasure x
      exact measure_univ
    simp [h1]
  have : IsFiniteMeasure γ := ⟨by rw [hγ_univ]; exact measure_lt_top η univ⟩
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  rw [Measure.compProd_apply_prod hA hB, hQ.apply_prod A B hA hB]
  rfl

/-- Existence of a transport kernel $Q_\gamma$ for every transport plan $\gamma \in \Pi(\eta, \nu)$
between Borel probability measures on $\mathbb{R}$. -/
theorem exists_isTransportKernel {η ν : Measure ℝ} [IsProbabilityMeasure η]
    {γ : Measure (ℝ × ℝ)} (hγ : TauCeti.IsCoupling γ η ν) :
    ∃ Q : ℝ → Measure ℝ, IsTransportKernel η γ Q := by
  have : IsFiniteMeasure γ := hγ.isFiniteMeasure
  refine ⟨fun x ↦ γ.condKernel x, fun _ ↦ inferInstance, fun B hB ↦ ?_, fun A B hA hB ↦ ?_⟩
  · exact ENNReal.measurable_toReal.comp (Kernel.measurable_coe γ.condKernel hB)
  · conv_lhs => rw [← hγ.compProd_condKernel]
    rw [Measure.compProd_apply_prod hA hB]

/-- $\eta$-almost-everywhere uniqueness of transport kernels: any two transport kernels $Q_1, Q_2$
associated with $\gamma \in \Pi(\eta, \nu)$ agree outside an $\eta$-null set. -/
theorem IsTransportKernel.ae_eq {η ν : Measure ℝ} [IsProbabilityMeasure η]
    {γ : Measure (ℝ × ℝ)} (hγ : TauCeti.IsCoupling γ η ν)
    {Q₁ Q₂ : ℝ → Measure ℝ} (hQ₁ : IsTransportKernel η γ Q₁) (hQ₂ : IsTransportKernel η γ Q₂) :
    ∀ᵐ x ∂η, Q₁ x = Q₂ x := by
  have : IsFiniteMeasure γ := hγ.isFiniteMeasure
  have h₁ : hQ₁.toKernel =ᵐ[η] γ.condKernel :=
    (hγ.ae_eq_condKernel_iff_compProd_eq hQ₁.toKernel).mpr hQ₁.compProd_eq
  have h₂ : hQ₂.toKernel =ᵐ[η] γ.condKernel :=
    (hγ.ae_eq_condKernel_iff_compProd_eq hQ₂.toKernel).mpr hQ₂.compProd_eq
  filter_upwards [h₁, h₂] with x hx₁ hx₂
  exact hx₁.trans hx₂.symm

end TransportKernels

end Papers.arxiv_2208_02581
