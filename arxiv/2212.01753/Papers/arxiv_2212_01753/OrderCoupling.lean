module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Bhasin, Sayar Karmakar, Moumanti
   Podder, Souvik Roy, "Ergodicity of a generalized probabilistic cellular automaton with
   parity-based neighbourhoods", arXiv:2212.01753, https://arxiv.org/abs/2212.01753. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01753.Basic
public import PaperLib.Probability.Coupling.MonotoneCoupling

/-!
# Order-Theoretic Coupling and Monotonicity of the Envelope GPCA

Coupled random-map representation of the envelope GPCA `Ê_{p,q}` via independent site labels
`SiteLabel` (`trap`, `target`, `open_`), coordinatewise linear stochastic dominance (`DomLe` for
`0 < ? < 1`) and diamond stochastic dominance (`DiamondDomLe` for `0 ◁ ? ▷ 1`), and proofs of
antitonicity (`lemma_basic_1`) and monotonicity (`lemma_basic_2`).

## Main declarations

- `Papers.arxiv_2212_01753.diracPM`, `Papers.arxiv_2212_01753.toDiamondConfig`,
  `Papers.arxiv_2212_01753.DomLe`, `Papers.arxiv_2212_01753.DiamondDomLe`: Dirac probability
  measures, diamond configuration equivalence, and coordinatewise stochastic dominance relations.
- `Papers.arxiv_2212_01753.SiteLabel`, `Papers.arxiv_2212_01753.siteLabelPMF`,
  `Papers.arxiv_2212_01753.rowLaw`, `Papers.arxiv_2212_01753.localUpdate`,
  `Papers.arxiv_2212_01753.rowStep`, `Papers.arxiv_2212_01753.map_rowStep_rowLaw`: coupled
  random-map representation of `Ê_{p,q}`.
- `Papers.arxiv_2212_01753.lemma_basic_1`, `Papers.arxiv_2212_01753.lemma_basic_2`:
  antitonicity of `Ê_{p,q}` under `0 < ? < 1` and monotonicity under `0 ◁ ? ▷ 1`.

## Source correspondence

- `mainTCS.tex` (`arXiv:2212.01753`, Section 2.1 and Section 3):
  - Site label alphabet and row update: `SiteLabel`, `siteLabelPMF`, `rowLaw`, `localUpdate`,
    `rowStep`.
  - `\ref{lemma:basic_1}`, `\ref{lemma:basic_2}`: `lemma_basic_1`, `lemma_basic_2`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2212_01753

/-! ### Order-Theoretic Coupling and Monotonicity of the Envelope GPCA -/

section OrderCoupling

/-- Dirac probability measure concentrated at a point `x`. -/
noncomputable def diracPM {α : Type*} [MeasurableSpace α] (x : α) : ProbabilityMeasure α :=
  ⟨Measure.dirac x, inferInstance⟩

@[simp]
theorem coe_diracPM {α : Type*} [MeasurableSpace α] (x : α) :
    ((diracPM x : ProbabilityMeasure α) : Measure α) = Measure.dirac x := rfl

/-- Measurable equivalence identifying `(ℤ → EnvSymbol)` with `(ℤ → DiamondEnv)` carrying
the coordinatewise information partial order `0 ◁ ? ▷ 1`. -/
def toDiamondConfig : (ℤ → EnvSymbol) ≃ᵐ (ℤ → DiamondEnv) where
  toFun η x := DiamondEnv.ofEnv (η x)
  invFun η x := DiamondEnv.toEnv (η x)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_iff.mpr fun x ↦ measurable_pi_apply x
  measurable_invFun := measurable_pi_iff.mpr fun x ↦ measurable_pi_apply x

@[simp]
theorem toDiamondConfig_apply (η : ℤ → EnvSymbol) (x : ℤ) :
    toDiamondConfig η x = DiamondEnv.ofEnv (η x) := rfl

@[simp]
theorem toDiamondConfig_symm_apply (η : ℤ → DiamondEnv) (x : ℤ) :
    toDiamondConfig.symm η x = DiamondEnv.toEnv (η x) := rfl

/-- First-order stochastic dominance on `ℤ → EnvSymbol` for the linear order `0 < ? < 1`. -/
def DomLe (μ ν : Measure (ℤ → EnvSymbol)) : Prop :=
  ProbabilityTheory.IsStochasticallyDominated μ ν

theorem domLe_def (μ ν : Measure (ℤ → EnvSymbol)) :
    DomLe μ ν = ProbabilityTheory.IsStochasticallyDominated μ ν := rfl

@[simp]
theorem domLe_iff {μ ν : Measure (ℤ → EnvSymbol)} :
    DomLe μ ν ↔ ProbabilityTheory.IsStochasticallyDominated μ ν := Iff.rfl

theorem DomLe.refl (μ : Measure (ℤ → EnvSymbol)) : DomLe μ μ :=
  ProbabilityTheory.IsStochasticallyDominated.refl μ

theorem DomLe.trans {μ ν ρ : Measure (ℤ → EnvSymbol)} (h₁ : DomLe μ ν) (h₂ : DomLe ν ρ) :
    DomLe μ ρ :=
  ProbabilityTheory.IsStochasticallyDominated.trans h₁ h₂

/-- First-order stochastic dominance on `ℤ → EnvSymbol` for the diamond order `0 ◁ ? ▷ 1`. -/
def DiamondDomLe (μ ν : Measure (ℤ → EnvSymbol)) : Prop :=
  ProbabilityTheory.IsStochasticallyDominated (μ.map toDiamondConfig) (ν.map toDiamondConfig)

theorem diamondDomLe_def (μ ν : Measure (ℤ → EnvSymbol)) : DiamondDomLe μ ν =
    ProbabilityTheory.IsStochasticallyDominated (μ.map toDiamondConfig) (ν.map toDiamondConfig) :=
  rfl

@[simp]
theorem diamondDomLe_iff {μ ν : Measure (ℤ → EnvSymbol)} : DiamondDomLe μ ν ↔
    ProbabilityTheory.IsStochasticallyDominated (μ.map toDiamondConfig) (ν.map toDiamondConfig) :=
  Iff.rfl

theorem DiamondDomLe.refl (μ : Measure (ℤ → EnvSymbol)) : DiamondDomLe μ μ :=
  ProbabilityTheory.IsStochasticallyDominated.refl _

theorem DiamondDomLe.trans {μ ν ρ : Measure (ℤ → EnvSymbol)}
    (h₁ : DiamondDomLe μ ν) (h₂ : DiamondDomLe ν ρ) : DiamondDomLe μ ρ :=
  ProbabilityTheory.IsStochasticallyDominated.trans h₁ h₂

theorem domLe_dirac_zero (μ : ProbabilityMeasure (ℤ → EnvSymbol)) :
    DomLe ((diracPM (fun _ ↦ EnvSymbol.zero) : ProbabilityMeasure (ℤ → EnvSymbol)) :
      Measure (ℤ → EnvSymbol)) (μ : Measure (ℤ → EnvSymbol)) := by
  classical
  rw [domLe_iff, isStochasticallyDominated_iff]
  refine ⟨by simp, fun U hU_meas hU_upper ↦ ?_⟩
  rw [coe_diracPM, Measure.dirac_apply' _ hU_meas, Set.indicator_apply]
  by_cases h0 : (fun _ : ℤ ↦ EnvSymbol.zero) ∈ U
  · have huniv : U = Set.univ := by ext η; simpa using hU_upper (fun _ ↦ bot_le) h0
    rw [ite_eq_left h0, huniv, measure_univ]; simp
  · rw [ite_eq_right h0]; simp

theorem domLe_dirac_one (μ : ProbabilityMeasure (ℤ → EnvSymbol)) :
    DomLe (μ : Measure (ℤ → EnvSymbol))
      ((diracPM (fun _ ↦ EnvSymbol.one) : ProbabilityMeasure (ℤ → EnvSymbol)) :
        Measure (ℤ → EnvSymbol)) := by
  classical
  rw [domLe_iff, isStochasticallyDominated_iff]
  refine ⟨by simp, fun U hU_meas hU_upper ↦ ?_⟩
  rw [coe_diracPM, Measure.dirac_apply' _ hU_meas, Set.indicator_apply]
  by_cases h1 : (fun _ : ℤ ↦ EnvSymbol.one) ∈ U
  · rw [ite_eq_left h1]; exact (measure_mono (Set.subset_univ U)).trans_eq measure_univ
  · have hempty : U = ∅ := by
      ext η; simp only [Set.mem_empty_iff_false, iff_false]
      exact fun hη ↦ h1 (hU_upper (fun _ ↦ le_top) hη)
    rw [ite_eq_right h1, hempty, measure_empty]

theorem diamondDomLe_dirac_qmark (μ : ProbabilityMeasure (ℤ → EnvSymbol)) :
    DiamondDomLe (μ : Measure (ℤ → EnvSymbol))
      ((diracPM (fun _ ↦ EnvSymbol.qmark) : ProbabilityMeasure (ℤ → EnvSymbol)) :
        Measure (ℤ → EnvSymbol)) := by
  classical
  rw [diamondDomLe_iff, isStochasticallyDominated_iff]
  refine ⟨by simp, fun U hU_meas hU_upper ↦ ?_⟩
  rw [coe_diracPM, Measure.map_apply toDiamondConfig.measurable hU_meas,
    Measure.map_apply toDiamondConfig.measurable hU_meas,
    Measure.dirac_apply' _ (toDiamondConfig.measurable hU_meas),
    Set.indicator_apply, Set.mem_preimage]
  by_cases hq : toDiamondConfig (fun _ : ℤ ↦ EnvSymbol.qmark) ∈ U
  · rw [ite_eq_left hq]; exact (measure_mono (Set.subset_univ U)).trans_eq measure_univ
  · have hempty : U = ∅ := by
      ext η; simp only [Set.mem_empty_iff_false, iff_false]
      exact fun hη ↦ hq (hU_upper (fun _ ↦ le_top) hη)
    simp [hempty]

/-- Site label in the percolation game: trap (`p`), target (`q`), or open (`1 - p - q`). -/
inductive SiteLabel : Type
  | trap : SiteLabel
  | target : SiteLabel
  | open_ : SiteLabel
  deriving DecidableEq, Repr

namespace SiteLabel

/-- Equivalence between `SiteLabel` and `Fin 3`. -/
def equivFin3 : SiteLabel ≃ Fin 3 where
  toFun
    | trap => 0
    | target => 1
    | open_ => 2
  invFun
    | ⟨0, _⟩ => trap
    | ⟨1, _⟩ => target
    | ⟨2, _⟩ => open_
  left_inv x := by cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

@[simp]
theorem equivFin3_symm_zero : equivFin3.symm 0 = trap := rfl

@[simp]
theorem equivFin3_symm_one : equivFin3.symm 1 = target := rfl

@[simp]
theorem equivFin3_symm_two : equivFin3.symm 2 = open_ := rfl

instance : Fintype SiteLabel := Fintype.ofEquiv (Fin 3) equivFin3.symm

instance : TopologicalSpace SiteLabel := ⊥

instance : DiscreteTopology SiteLabel := ⟨rfl⟩

instance : MeasurableSpace SiteLabel := ⊤

instance : DiscreteMeasurableSpace SiteLabel := ⟨fun _ ↦ trivial⟩

@[simp]
theorem card_eq : Fintype.card SiteLabel = 3 := Fintype.card_congr equivFin3

end SiteLabel

/-- Probability weight assigned to each `SiteLabel`. -/
def siteLabelRule (p q : ℝ) : SiteLabel → ℝ
  | SiteLabel.trap => p
  | SiteLabel.target => q
  | SiteLabel.open_ => 1 - p - q

theorem siteLabelRule_def (p q : ℝ) (l : SiteLabel) : siteLabelRule p q l = match l with
    | SiteLabel.trap => p
    | SiteLabel.target => q
    | SiteLabel.open_ => 1 - p - q := rfl

@[simp]
theorem siteLabelRule_trap (p q : ℝ) : siteLabelRule p q SiteLabel.trap = p := rfl

@[simp]
theorem siteLabelRule_target (p q : ℝ) : siteLabelRule p q SiteLabel.target = q := rfl

@[simp]
theorem siteLabelRule_open (p q : ℝ) : siteLabelRule p q SiteLabel.open_ = 1 - p - q := rfl

theorem siteLabelRule_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (l : SiteLabel) : 0 ≤ siteLabelRule p q l := by
  cases l <;> dsimp [siteLabelRule] <;> linarith

theorem sum_siteLabelRule_eq_one (p q : ℝ) : ∑ l : SiteLabel, siteLabelRule p q l = 1 := by
  rw [Fintype.sum_equiv SiteLabel.equivFin3 _
    (fun i ↦ siteLabelRule p q (SiteLabel.equivFin3.symm i)) (fun _ ↦ by simp),
    Fin.sum_univ_three]
  simp only [SiteLabel.equivFin3_symm_zero, SiteLabel.equivFin3_symm_one,
    SiteLabel.equivFin3_symm_two, siteLabelRule_def]
  ring

/-- Single-vertex probability mass function on `SiteLabel`. -/
noncomputable def siteLabelPMF (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) :
    PMF SiteLabel :=
  ⟨fun l ↦ ENNReal.ofReal (siteLabelRule p q l), by
    have hsum : ∑ l : SiteLabel, ENNReal.ofReal (siteLabelRule p q l) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun l _ ↦ siteLabelRule_nonneg hp hq hpq l),
        sum_siteLabelRule_eq_one, ENNReal.ofReal_one]
    exact hsum ▸ hasSum_fintype _⟩

@[simp]
theorem siteLabelPMF_apply (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (l : SiteLabel) : siteLabelPMF p q hp hq hpq l = ENNReal.ofReal (siteLabelRule p q l) := rfl

/-- Product probability measure for one horizontal row of site labels on `ℤ`. -/
noncomputable def rowLaw (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) :
    Measure (ℤ → SiteLabel) :=
  Measure.infinitePi fun _ ↦ (siteLabelPMF p q hp hq hpq).toMeasure

theorem rowLaw_def (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) :
    rowLaw p q hp hq hpq =
      Measure.infinitePi fun _ ↦ (siteLabelPMF p q hp hq hpq).toMeasure := rfl

instance (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) :
    IsProbabilityMeasure (rowLaw p q hp hq hpq) := by
  rw [rowLaw_def]; infer_instance

/-- Deterministic local update rule for one cell given its site label and neighbours `(a₀, a₁)`. -/
def localUpdate (ω : SiteLabel) (a₀ a₁ : EnvSymbol) : EnvSymbol :=
  match ω with
  | SiteLabel.trap => EnvSymbol.zero
  | SiteLabel.target => EnvSymbol.one
  | SiteLabel.open_ =>
    if a₀ = EnvSymbol.zero ∧ a₁ = EnvSymbol.zero then EnvSymbol.one
    else if a₀ ≠ EnvSymbol.one ∧ a₁ ≠ EnvSymbol.one then EnvSymbol.qmark else EnvSymbol.zero

theorem localUpdate_def (ω : SiteLabel) (a₀ a₁ : EnvSymbol) : localUpdate ω a₀ a₁ = match ω with
    | SiteLabel.trap => EnvSymbol.zero
    | SiteLabel.target => EnvSymbol.one
    | SiteLabel.open_ =>
      if a₀ = EnvSymbol.zero ∧ a₁ = EnvSymbol.zero then EnvSymbol.one
      else if a₀ ≠ EnvSymbol.one ∧ a₁ ≠ EnvSymbol.one then EnvSymbol.qmark
      else EnvSymbol.zero := rfl

@[simp]
theorem localUpdate_trap (a₀ a₁ : EnvSymbol) :
    localUpdate SiteLabel.trap a₀ a₁ = EnvSymbol.zero := rfl

@[simp]
theorem localUpdate_target (a₀ a₁ : EnvSymbol) :
    localUpdate SiteLabel.target a₀ a₁ = EnvSymbol.one := rfl

theorem localUpdate_open (a₀ a₁ : EnvSymbol) : localUpdate SiteLabel.open_ a₀ a₁ =
    if a₀ = EnvSymbol.zero ∧ a₁ = EnvSymbol.zero then EnvSymbol.one
    else if a₀ ≠ EnvSymbol.one ∧ a₁ ≠ EnvSymbol.one then EnvSymbol.qmark
    else EnvSymbol.zero := rfl

/-- Deterministic one-row update map driven by a row of site labels `ω : ℤ → SiteLabel`. -/
def rowStep (ω : ℤ → SiteLabel) (η : ℤ → EnvSymbol) : ℤ → EnvSymbol :=
  fun x ↦ localUpdate (ω x) (η (nbrPair x).1) (η (nbrPair x).2)

theorem rowStep_def (ω : ℤ → SiteLabel) (η : ℤ → EnvSymbol) :
    rowStep ω η = fun x ↦ localUpdate (ω x) (η (nbrPair x).1) (η (nbrPair x).2) := rfl

@[simp]
theorem rowStep_apply (ω : ℤ → SiteLabel) (η : ℤ → EnvSymbol) (x : ℤ) :
    rowStep ω η x = localUpdate (ω x) (η (nbrPair x).1) (η (nbrPair x).2) := rfl

private def localUpdate3 : (SiteLabel × EnvSymbol) × EnvSymbol → EnvSymbol :=
  fun q ↦ localUpdate q.1.1 q.1.2 q.2

@[fun_prop]
theorem measurable_rowStep (η : ℤ → EnvSymbol) : Measurable fun ω ↦ rowStep ω η :=
  measurable_pi_iff.mpr fun x ↦ (Measurable.of_discrete :
    Measurable fun l : SiteLabel ↦ localUpdate l (η (nbrPair x).1) (η (nbrPair x).2)).comp
    (measurable_pi_apply x)

@[fun_prop]
theorem measurable_uncurry_rowStep :
    Measurable (Function.uncurry rowStep : (ℤ → SiteLabel) × (ℤ → EnvSymbol) → ℤ → EnvSymbol) := by
  refine measurable_pi_iff.mpr fun x ↦ ?_
  change Measurable (localUpdate3 ∘
    fun p : (ℤ → SiteLabel) × (ℤ → EnvSymbol) ↦ ((p.1 x, p.2 (nbrPair x).1), p.2 (nbrPair x).2))
  exact Measurable.of_discrete.comp
    ((((measurable_pi_apply x).comp measurable_fst).prodMk
      ((measurable_pi_apply (nbrPair x).1).comp measurable_snd)).prodMk
      ((measurable_pi_apply (nbrPair x).2).comp measurable_snd))

/-- Pushing `rowLaw` forward along `ω ↦ rowStep ω η` reproduces `envKernel η`. -/
theorem map_rowStep_rowLaw {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (η : ℤ → EnvSymbol) :
    (rowLaw p q hp hq hpq).map (fun ω ↦ rowStep ω η) = envKernel p q hp hq hpq η := by
  rw [rowLaw_def, envKernel_apply, envStepMeasure_def]
  apply Measure.eq_infinitePi; intro s t _
  rw [Measure.map_apply (measurable_rowStep η) (.pi s.countable_toSet fun _ _ ↦ .of_discrete)]
  have hpre : (fun ω ↦ rowStep ω η) ⁻¹' ((s : Set ℤ).pi t) = (s : Set ℤ).pi
      (fun x ↦ {l : SiteLabel | localUpdate l (η (nbrPair x).1) (η (nbrPair x).2) ∈ t x}) := by
    ext ω; simp [rowStep_apply]
  rw [hpre, Measure.infinitePi_pi _ fun _ _ ↦ .of_discrete]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [PMF.toMeasure_apply _ .of_discrete, PMF.toMeasure_apply _ .of_discrete,
    tsum_fintype, tsum_fintype,
    Fintype.sum_equiv SiteLabel.equivFin3 _
      (fun i ↦ ({l : SiteLabel | localUpdate l (η (nbrPair x).1) (η (nbrPair x).2) ∈ t x}).indicator
        (siteLabelPMF p q hp hq hpq) (SiteLabel.equivFin3.symm i)) (fun _ ↦ by simp),
    Fintype.sum_equiv EnvSymbol.equivFin3 _
      (fun i ↦ (t x).indicator (envSitePMF p q hp hq hpq (η (nbrPair x).1) (η (nbrPair x).2))
        (EnvSymbol.equivFin3.symm i)) (fun _ ↦ by simp),
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [SiteLabel.equivFin3_symm_zero, SiteLabel.equivFin3_symm_one,
    SiteLabel.equivFin3_symm_two, EnvSymbol.equivFin3_symm_zero,
    EnvSymbol.equivFin3_symm_qmark, EnvSymbol.equivFin3_symm_one]
  have hr : 0 ≤ 1 - p - q := by linarith
  set a₀ := η (nbrPair x).1
  set a₁ := η (nbrPair x).2
  have hL1 : ({l : SiteLabel | localUpdate l a₀ a₁ ∈ t x}).indicator
      (siteLabelPMF p q hp hq hpq) SiteLabel.trap =
      ENNReal.ofReal ((t x).indicator (fun _ ↦ p) EnvSymbol.zero) := by
    by_cases h : EnvSymbol.zero ∈ t x
    · rw [Set.indicator_of_mem (show SiteLabel.trap ∈ {l | localUpdate l a₀ a₁ ∈ t x} from h),
        Set.indicator_of_mem h]; rfl
    · rw [Set.indicator_of_notMem (show SiteLabel.trap ∉ {l | localUpdate l a₀ a₁ ∈ t x} from h),
        Set.indicator_of_notMem h, ENNReal.ofReal_zero]
  have hL2 : ({l : SiteLabel | localUpdate l a₀ a₁ ∈ t x}).indicator
      (siteLabelPMF p q hp hq hpq) SiteLabel.target =
      ENNReal.ofReal ((t x).indicator (fun _ ↦ q) EnvSymbol.one) := by
    by_cases h : EnvSymbol.one ∈ t x
    · rw [Set.indicator_of_mem (show SiteLabel.target ∈ {l | localUpdate l a₀ a₁ ∈ t x} from h),
        Set.indicator_of_mem h]; rfl
    · rw [Set.indicator_of_notMem
        (show SiteLabel.target ∉ {l | localUpdate l a₀ a₁ ∈ t x} from h),
        Set.indicator_of_notMem h, ENNReal.ofReal_zero]
  have hL3 : ({l : SiteLabel | localUpdate l a₀ a₁ ∈ t x}).indicator
      (siteLabelPMF p q hp hq hpq) SiteLabel.open_ =
      ENNReal.ofReal ((t x).indicator (fun _ ↦ 1 - p - q)
        (localUpdate SiteLabel.open_ a₀ a₁)) := by
    by_cases h : localUpdate SiteLabel.open_ a₀ a₁ ∈ t x
    · rw [Set.indicator_of_mem (show SiteLabel.open_ ∈ {l | localUpdate l a₀ a₁ ∈ t x} from h),
        Set.indicator_of_mem h]; rfl
    · rw [Set.indicator_of_notMem
        (show SiteLabel.open_ ∉ {l | localUpdate l a₀ a₁ ∈ t x} from h),
        Set.indicator_of_notMem h, ENNReal.ofReal_zero]
  have hR : ∀ b, (t x).indicator (envSitePMF p q hp hq hpq a₀ a₁) b =
      ENNReal.ofReal ((t x).indicator (fun _ ↦ envRule p q a₀ a₁ b) b) := fun b ↦ by
    by_cases h : b ∈ t x
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]; rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, ENNReal.ofReal_zero]
  rw [hL1, hL2, hL3, hR, hR, hR,
    ← ENNReal.ofReal_add (Set.indicator_nonneg (fun _ _ ↦ hp) _)
      (Set.indicator_nonneg (fun _ _ ↦ hq) _),
    ← ENNReal.ofReal_add (add_nonneg (Set.indicator_nonneg (fun _ _ ↦ hp) _)
      (Set.indicator_nonneg (fun _ _ ↦ hq) _)) (Set.indicator_nonneg (fun _ _ ↦ hr) _),
    ← ENNReal.ofReal_add (Set.indicator_nonneg (fun _ _ ↦ envRule_nonneg hp hq hpq _ _ _) _)
      (Set.indicator_nonneg (fun _ _ ↦ envRule_nonneg hp hq hpq _ _ _) _),
    ← ENNReal.ofReal_add (add_nonneg
      (Set.indicator_nonneg (fun _ _ ↦ envRule_nonneg hp hq hpq _ _ _) _)
      (Set.indicator_nonneg (fun _ _ ↦ envRule_nonneg hp hq hpq _ _ _) _))
      (Set.indicator_nonneg (fun _ _ ↦ envRule_nonneg hp hq hpq _ _ _) _)]
  congr 1
  rcases a₀ with _ | _ | _ <;> rcases a₁ with _ | _ | _ <;>
    by_cases h0 : EnvSymbol.zero ∈ t x <;> by_cases hq' : EnvSymbol.qmark ∈ t x <;>
    by_cases h1' : EnvSymbol.one ∈ t x <;>
    simp [localUpdate_open, envRule_def, h0, hq', h1'] <;> ring

theorem localUpdate_antitone (l : SiteLabel) {a₀ a₁ b₀ b₁ : EnvSymbol}
    (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁) : localUpdate l b₀ b₁ ≤ localUpdate l a₀ a₁ := by
  cases l <;> [simp; simp;
    (cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;> revert h₀ h₁ <;> decide)]

theorem rowStep_antitone (ω : ℤ → SiteLabel) : Antitone (rowStep ω) :=
  fun _ _ h x ↦ localUpdate_antitone (ω x) (h _) (h _)

theorem localUpdate_diamond_mono (l : SiteLabel) {a₀ a₁ b₀ b₁ : EnvSymbol}
    (h₀ : DiamondEnv.ofEnv a₀ ≤ DiamondEnv.ofEnv b₀)
    (h₁ : DiamondEnv.ofEnv a₁ ≤ DiamondEnv.ofEnv b₁) :
    DiamondEnv.ofEnv (localUpdate l a₀ a₁) ≤ DiamondEnv.ofEnv (localUpdate l b₀ b₁) := by
  cases l <;> [simp; simp;
    (cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;> revert h₀ h₁ <;> decide)]

theorem rowStep_diamond_mono (ω : ℤ → SiteLabel) :
    Monotone fun x : ℤ → DiamondEnv ↦ toDiamondConfig (rowStep ω (toDiamondConfig.symm x)) :=
  fun _ _ h x ↦ localUpdate_diamond_mono (ω x) (h _) (h _)

private lemma measurableSet_le_pi {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [LE α] :
    MeasurableSet {z : (ℤ → α) × (ℤ → α) | z.1 ≤ z.2} := by
  have heq : {z : (ℤ → α) × (ℤ → α) | z.1 ≤ z.2} =
      ⋂ x : ℤ, (fun z : (ℤ → α) × (ℤ → α) ↦ (z.1 x, z.2 x)) ⁻¹' {p : α × α | p.1 ≤ p.2} := by
    ext z; simp [Pi.le_def]
  rw [heq]; exact MeasurableSet.iInter fun x ↦
    (((measurable_pi_apply x).comp measurable_fst).prodMk
      ((measurable_pi_apply x).comp measurable_snd)) (Set.toFinite _).measurableSet

/-- Coupled random-map monotone coupling of `envKernel η₂` and `envKernel η₁` when `η₁ ≤ η₂`. -/
theorem isMonotoneCoupling_envKernel {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    {η₁ η₂ : ℤ → EnvSymbol} (hη : η₁ ≤ η₂) :
    ProbabilityTheory.IsMonotoneCoupling
      ((rowLaw p q hp hq hpq).map (fun ω ↦ (rowStep ω η₂, rowStep ω η₁)))
      (envKernel p q hp hq hpq η₂) (envKernel p q hp hq hpq η₁) := by
  have hm₂ : Measurable fun ω ↦ rowStep ω η₂ := measurable_rowStep η₂
  have hm₁ : Measurable fun ω ↦ rowStep ω η₁ := measurable_rowStep η₁
  rw [isMonotoneCoupling_iff]; refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Measure.fst_map_prodMk₀ hm₂.aemeasurable hm₁.aemeasurable, map_rowStep_rowLaw]
  · rw [Measure.snd_map_prodMk₀ hm₂.aemeasurable hm₁.aemeasurable, map_rowStep_rowLaw]
  · rw [ae_map_iff (hm₂.prodMk hm₁).aemeasurable measurableSet_le_pi]
    exact ae_of_all _ fun ω ↦ rowStep_antitone ω hη

/-- Coupled random-map monotone coupling in the diamond order `0 ◁ ? ▷ 1`. -/
theorem isMonotoneCoupling_diamond_envKernel {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1) {η₁ η₂ : ℤ → DiamondEnv} (hη : η₁ ≤ η₂) :
    ProbabilityTheory.IsMonotoneCoupling
      ((rowLaw p q hp hq hpq).map
        (fun ω ↦ (toDiamondConfig (rowStep ω (toDiamondConfig.symm η₁)),
          toDiamondConfig (rowStep ω (toDiamondConfig.symm η₂)))))
      ((envKernel p q hp hq hpq (toDiamondConfig.symm η₁)).map toDiamondConfig)
      ((envKernel p q hp hq hpq (toDiamondConfig.symm η₂)).map toDiamondConfig) := by
  have hm₁ : Measurable fun ω ↦ toDiamondConfig (rowStep ω (toDiamondConfig.symm η₁)) :=
    toDiamondConfig.measurable.comp (measurable_rowStep _)
  have hm₂ : Measurable fun ω ↦ toDiamondConfig (rowStep ω (toDiamondConfig.symm η₂)) :=
    toDiamondConfig.measurable.comp (measurable_rowStep _)
  rw [isMonotoneCoupling_iff]; refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Measure.fst_map_prodMk₀ hm₁.aemeasurable hm₂.aemeasurable,
      ← map_rowStep_rowLaw hp hq hpq (toDiamondConfig.symm η₁),
      Measure.map_map toDiamondConfig.measurable (measurable_rowStep _)]; rfl
  · rw [Measure.snd_map_prodMk₀ hm₁.aemeasurable hm₂.aemeasurable,
      ← map_rowStep_rowLaw hp hq hpq (toDiamondConfig.symm η₂),
      Measure.map_map toDiamondConfig.measurable (measurable_rowStep _)]; rfl
  · rw [ae_map_iff (hm₁.prodMk hm₂).aemeasurable measurableSet_le_pi]
    exact ae_of_all _ fun ω ↦ rowStep_diamond_mono ω hη

/-- Antitonicity of the envelope GPCA `Ê_{p,q}` under the linear order `0 < ? < 1`. -/
theorem lemma_basic_1 {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    {μ ν : Measure (ℤ → EnvSymbol)} [IsFiniteMeasure μ] (h : DomLe μ ν) :
    DomLe (envKernel p q hp hq hpq ∘ₘ ν) (envKernel p q hp hq hpq ∘ₘ μ) := by
  rw [domLe_iff] at h; rw [domLe_iff, isStochasticallyDominated_iff]
  refine ⟨?_, fun U hU_meas hU_upper ↦ ?_⟩
  · simp_rw [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _), measure_univ,
      lintegral_one, h.measure_univ_eq]
  · simp_rw [Measure.bind_apply hU_meas (Kernel.aemeasurable _)]
    exact h.lintegral_le_of_antitone (fun _ _ hη ↦
      (isMonotoneCoupling_envKernel hp hq hpq hη).isStochasticallyDominated.measure_upperSet_le
        hU_meas hU_upper) ((envKernel p q hp hq hpq).measurable_coe hU_meas)

/-- Monotonicity of the envelope GPCA `Ê_{p,q}` under the diamond order `0 ◁ ? ▷ 1`. -/
theorem lemma_basic_2 {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    {μ ν : Measure (ℤ → EnvSymbol)} (h : DiamondDomLe μ ν) :
    DiamondDomLe (envKernel p q hp hq hpq ∘ₘ μ) (envKernel p q hp hq hpq ∘ₘ ν) := by
  rw [diamondDomLe_iff] at h; rw [diamondDomLe_iff, isStochasticallyDominated_iff]
  refine ⟨?_, fun U hU_meas hU_upper ↦ ?_⟩
  · have huniv := h.measure_univ_eq
    simp_rw [Measure.map_apply toDiamondConfig.measurable MeasurableSet.univ, preimage_univ,
      Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _), measure_univ,
      lintegral_one] at huniv ⊢; exact huniv
  · have hpre : MeasurableSet (toDiamondConfig ⁻¹' U) := toDiamondConfig.measurable hU_meas
    simp_rw [Measure.map_apply toDiamondConfig.measurable hU_meas,
      Measure.bind_apply hpre (Kernel.aemeasurable _)]
    let g : (ℤ → DiamondEnv) → ℝ≥0∞ :=
      fun ζ ↦ envKernel p q hp hq hpq (toDiamondConfig.symm ζ) (toDiamondConfig ⁻¹' U)
    have hg_meas : Measurable g :=
      ((envKernel p q hp hq hpq).measurable_coe hpre).comp toDiamondConfig.symm.measurable
    have hg_mono : Monotone g := fun _ _ hζ ↦ by
      simpa only [g, Measure.map_apply toDiamondConfig.measurable hU_meas] using
        (isMonotoneCoupling_diamond_envKernel hp hq hpq
          hζ).isStochasticallyDominated.measure_upperSet_le hU_meas hU_upper
    simpa only [g, lintegral_map hg_meas toDiamondConfig.measurable,
      MeasurableEquiv.symm_apply_apply] using h.lintegral_le_of_monotone hg_mono hg_meas

theorem domLe_kernelPush_envKernel {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    {μ ν : ProbabilityMeasure (ℤ → EnvSymbol)}
    (h : DomLe (μ : Measure (ℤ → EnvSymbol)) (ν : Measure (ℤ → EnvSymbol))) :
    DomLe (kernelPush (envKernel p q hp hq hpq) ν : Measure (ℤ → EnvSymbol))
      (kernelPush (envKernel p q hp hq hpq) μ : Measure (ℤ → EnvSymbol)) := by
  simpa only [coe_kernelPush] using lemma_basic_1 hp hq hpq h

theorem diamondDomLe_kernelPush_envKernel {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1) {μ ν : ProbabilityMeasure (ℤ → EnvSymbol)}
    (h : DiamondDomLe (μ : Measure (ℤ → EnvSymbol)) (ν : Measure (ℤ → EnvSymbol))) :
    DiamondDomLe (kernelPush (envKernel p q hp hq hpq) μ : Measure (ℤ → EnvSymbol))
      (kernelPush (envKernel p q hp hq hpq) ν : Measure (ℤ → EnvSymbol)) := by
  simpa only [coe_kernelPush] using lemma_basic_2 hp hq hpq h

theorem domLe_kernelIter_even_envKernel {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    {μ ν : ProbabilityMeasure (ℤ → EnvSymbol)}
    (h : DomLe (μ : Measure (ℤ → EnvSymbol)) (ν : Measure (ℤ → EnvSymbol))) (m : ℕ) :
    DomLe (kernelIter (envKernel p q hp hq hpq) (2 * m) μ : Measure (ℤ → EnvSymbol))
      (kernelIter (envKernel p q hp hq hpq) (2 * m) ν : Measure (ℤ → EnvSymbol)) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, kernelIter_succ, kernelIter_succ,
      kernelIter_succ, kernelIter_succ]
    exact domLe_kernelPush_envKernel hp hq hpq (domLe_kernelPush_envKernel hp hq hpq ih)

theorem domLe_kernelIter_odd_envKernel {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    {μ ν : ProbabilityMeasure (ℤ → EnvSymbol)}
    (h : DomLe (μ : Measure (ℤ → EnvSymbol)) (ν : Measure (ℤ → EnvSymbol))) (m : ℕ) :
    DomLe (kernelIter (envKernel p q hp hq hpq) (2 * m + 1) ν : Measure (ℤ → EnvSymbol))
      (kernelIter (envKernel p q hp hq hpq) (2 * m + 1) μ : Measure (ℤ → EnvSymbol)) := by
  rw [kernelIter_succ, kernelIter_succ]
  exact domLe_kernelPush_envKernel hp hq hpq (domLe_kernelIter_even_envKernel hp hq hpq h m)

theorem diamondDomLe_kernelIter_envKernel {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1) {μ ν : ProbabilityMeasure (ℤ → EnvSymbol)}
    (h : DiamondDomLe (μ : Measure (ℤ → EnvSymbol)) (ν : Measure (ℤ → EnvSymbol))) (t : ℕ) :
    DiamondDomLe (kernelIter (envKernel p q hp hq hpq) t μ : Measure (ℤ → EnvSymbol))
      (kernelIter (envKernel p q hp hq hpq) t ν : Measure (ℤ → EnvSymbol)) := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    rw [kernelIter_succ, kernelIter_succ]
    exact diamondDomLe_kernelPush_envKernel hp hq hpq ih

end OrderCoupling

end Papers.arxiv_2212_01753
