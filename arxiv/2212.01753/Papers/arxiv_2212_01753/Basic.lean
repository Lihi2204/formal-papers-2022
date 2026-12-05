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

public import PaperLib.Probability.Coupling.MonotoneCoupling
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.Instances.Discrete

import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Parity-Based GPCA and Envelope GPCA: Foundations

Foundational definitions, canonical carriers, transition kernels, cylinder sets, and
weak-convergence topology for the one-dimensional parity-based generalized probabilistic cellular
automaton (GPCA) `E_{p,q}` on `{0, 1}^ℤ` and its envelope GPCA `Ê_{p,q}` on `{0, ?, 1}^ℤ`.

## Main declarations

- `Papers.arxiv_2212_01753.InParamSpace`, `Papers.arxiv_2212_01753.openProb`: parameter space
  `𝒮 = {(p, q) ∈ [0, 1]² : 0 < p + q ≤ 1}` and open-site probability `r = 1 - p - q`.
- `Papers.arxiv_2212_01753.EnvSymbol`, `Papers.arxiv_2212_01753.DiamondEnv`: three-letter
  envelope alphabet `{0, ?, 1}` equipped with the linear order `0 < ? < 1` (`EnvSymbol`) and the
  information partial order `0 ◁ ? ▷ 1` (`DiamondEnv`).
- `Papers.arxiv_2212_01753.embedFin2`, `Papers.arxiv_2212_01753.embedConfig`: canonical closed
  and measurable embeddings of `{0, 1}` into `{0, ?, 1}` and `{0, 1}^ℤ` into `{0, ?, 1}^ℤ`.
- `Papers.arxiv_2212_01753.nbrPair`: parity-dependent neighbour pair `(x, x + 1)` for even `x` and
  `(x + 1, x + 2)` for odd `x`.
- `Papers.arxiv_2212_01753.gpcaRule`, `Papers.arxiv_2212_01753.envRule`,
  `Papers.arxiv_2212_01753.gpcaKernel`, `Papers.arxiv_2212_01753.envKernel`: local stochastic
  update rules and Markov transition kernels for `E_{p,q}` and `Ê_{p,q}`.
- `Papers.arxiv_2212_01753.IsStationary`, `Papers.arxiv_2212_01753.IsErgodic`,
  `Papers.arxiv_2212_01753.cyl`, `Papers.arxiv_2212_01753.gpcaCyl`,
  `Papers.arxiv_2212_01753.tendsto_envPM_iff_forall_cyl`,
  `Papers.arxiv_2212_01753.tendsto_gpcaPM_iff_forall_cyl`,
  `Papers.arxiv_2212_01753.continuous_envPush`,
  `Papers.arxiv_2212_01753.continuous_gpcaPush`: stationarity, weak-convergence ergodicity,
  contiguous cylinder events, and weak continuity of one-step pushforward.

## Source correspondence

- `mainTCS.tex` (`arXiv:2212.01753`, Section 1.1, Section 2.2,
  Section 2.3, Section 4):
  - `\ref{parameter_space}`: `InParamSpace`, `openProb`.
  - `\ref{PCA_rule_1}`, `\ref{PCA_rule_2}`: `gpcaRule`, `gpcaKernel`.
  - `\ref{envelope_PCA_rule_1}`, `\ref{envelope_PCA_rule_2}`, `\ref{envelope_PCA_rule_3}`:
    `EnvSymbol`, `envRule`, `envKernel`.
  - Section 2.2 ergodicity definition and Section 4 cylinder sets: `IsStationary`, `IsErgodic`,
    `cyl`, `gpcaCyl`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2212_01753

/-! ### Parameter Space -/

section ParameterSpace

/-- Parameter space `𝒮 = {(p, q) ∈ [0, 1]² : 0 < p + q ≤ 1}` for the GPCA and percolation game. -/
def InParamSpace (p q : ℝ) : Prop :=
  0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ q ∧ q ≤ 1 ∧ 0 < p + q ∧ p + q ≤ 1

/-- Definitional unfolding of `InParamSpace`. -/
theorem inParamSpace_def (p q : ℝ) :
    InParamSpace p q = (0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ q ∧ q ≤ 1 ∧ 0 < p + q ∧ p + q ≤ 1) := rfl

/-- Characterization of membership in the parameter space `𝒮`. -/
@[simp]
theorem inParamSpace_iff {p q : ℝ} :
    InParamSpace p q ↔ 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ q ∧ q ≤ 1 ∧ 0 < p + q ∧ p + q ≤ 1 := Iff.rfl

/-- Open-site probability `r = 1 - p - q`. -/
def openProb (p q : ℝ) : ℝ := 1 - p - q

/-- Definitional unfolding of `openProb`. -/
theorem openProb_def (p q : ℝ) : openProb p q = 1 - p - q := rfl

@[simp]
theorem openProb_eq (p q : ℝ) : openProb p q = 1 - p - q := rfl

theorem InParamSpace.p_nonneg {p q : ℝ} (h : InParamSpace p q) : 0 ≤ p := h.1

theorem InParamSpace.p_le_one {p q : ℝ} (h : InParamSpace p q) : p ≤ 1 := h.2.1

theorem InParamSpace.q_nonneg {p q : ℝ} (h : InParamSpace p q) : 0 ≤ q := h.2.2.1

theorem InParamSpace.q_le_one {p q : ℝ} (h : InParamSpace p q) : q ≤ 1 := h.2.2.2.1

theorem InParamSpace.add_pos {p q : ℝ} (h : InParamSpace p q) : 0 < p + q := h.2.2.2.2.1

theorem InParamSpace.add_le_one {p q : ℝ} (h : InParamSpace p q) : p + q ≤ 1 := h.2.2.2.2.2

theorem InParamSpace.openProb_nonneg {p q : ℝ} (h : InParamSpace p q) : 0 ≤ openProb p q := by
  rw [openProb_def]; linarith [h.add_le_one]

theorem InParamSpace.openProb_le_one {p q : ℝ} (h : InParamSpace p q) : openProb p q ≤ 1 := by
  rw [openProb_def]; linarith [h.p_nonneg, h.q_nonneg]

theorem InParamSpace.add_openProb {p q : ℝ} : p + q + openProb p q = 1 := by
  rw [openProb_def]; ring

end ParameterSpace

/-! ### Alphabets, Orders, and Canonical Embeddings -/

section Alphabets

/-- Three-symbol envelope alphabet `{0, ?, 1}`. -/
inductive EnvSymbol : Type
  | zero : EnvSymbol
  | qmark : EnvSymbol
  | one : EnvSymbol
  deriving DecidableEq, Repr

namespace EnvSymbol

/-- Equivalence between `EnvSymbol` and `Fin 3`. -/
def equivFin3 : EnvSymbol ≃ Fin 3 where
  toFun
    | zero => 0
    | qmark => 1
    | one => 2
  invFun
    | ⟨0, _⟩ => zero
    | ⟨1, _⟩ => qmark
    | ⟨2, _⟩ => one
  left_inv x := by cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

@[simp]
theorem equivFin3_symm_zero : equivFin3.symm 0 = zero := rfl

@[simp]
theorem equivFin3_symm_qmark : equivFin3.symm 1 = qmark := rfl

@[simp]
theorem equivFin3_symm_one : equivFin3.symm 2 = one := rfl

instance : Fintype EnvSymbol :=
  Fintype.ofEquiv (Fin 3) equivFin3.symm

instance : TopologicalSpace EnvSymbol := ⊥

instance : DiscreteTopology EnvSymbol := ⟨rfl⟩

instance : MeasurableSpace EnvSymbol := ⊤

instance : DiscreteMeasurableSpace EnvSymbol := ⟨fun _ ↦ trivial⟩

/-- Natural-number encoding `0 ↦ 0`, `? ↦ 1`, `1 ↦ 2` inducing `0 < ? < 1`. -/
def toNat : EnvSymbol → ℕ
  | zero => 0
  | qmark => 1
  | one => 2

theorem toNat_injective : Function.Injective toNat := by
  intro a b h
  cases a <;> cases b <;> simp_all [toNat]

instance : LinearOrder EnvSymbol :=
  LinearOrder.lift' toNat toNat_injective

instance : BoundedOrder EnvSymbol where
  top := one
  le_top a := by cases a <;> decide
  bot := zero
  bot_le a := by cases a <;> decide

@[simp]
theorem bot_eq : (⊥ : EnvSymbol) = zero := rfl

@[simp]
theorem top_eq : (⊤ : EnvSymbol) = one := rfl

@[simp]
theorem card_eq : Fintype.card EnvSymbol = 3 :=
  Fintype.card_congr equivFin3

end EnvSymbol

/-- Type synonym for `EnvSymbol` carrying the information partial order `0 ◁ ? ▷ 1`. -/
def DiamondEnv : Type := EnvSymbol

namespace DiamondEnv

/-- Coercion from `EnvSymbol` to `DiamondEnv`. -/
def ofEnv (x : EnvSymbol) : DiamondEnv := x

/-- Coercion from `DiamondEnv` to `EnvSymbol`. -/
def toEnv (x : DiamondEnv) : EnvSymbol := x

instance : Fintype DiamondEnv := inferInstanceAs (Fintype EnvSymbol)

instance : DecidableEq DiamondEnv := inferInstanceAs (DecidableEq EnvSymbol)

instance : TopologicalSpace DiamondEnv := inferInstanceAs (TopologicalSpace EnvSymbol)

instance : DiscreteTopology DiamondEnv := inferInstanceAs (DiscreteTopology EnvSymbol)

instance : MeasurableSpace DiamondEnv := inferInstanceAs (MeasurableSpace EnvSymbol)

instance : DiscreteMeasurableSpace DiamondEnv :=
  inferInstanceAs (DiscreteMeasurableSpace EnvSymbol)

/-- Information partial order relation `0 ◁ ? ▷ 1` on `DiamondEnv`. -/
def leRel (a b : DiamondEnv) : Prop :=
  a = b ∨ toEnv b = EnvSymbol.qmark

theorem leRel_def (a b : DiamondEnv) :
    leRel a b = (a = b ∨ toEnv b = EnvSymbol.qmark) := rfl

instance : DecidableRel leRel := fun a b ↦
  inferInstanceAs (Decidable (a = b ∨ toEnv b = EnvSymbol.qmark))

instance : PartialOrder DiamondEnv where
  le := leRel
  lt a b := leRel a b ∧ ¬ leRel b a
  le_refl a := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hbc with rfl | hc
    · exact hab
    · exact Or.inr hc
  le_antisymm a b hab hba := by
    rcases hab with rfl | hb
    · rfl
    · rcases hba with rfl | ha
      · rfl
      · exact ha.trans hb.symm
  lt_iff_le_not_ge _ _ := Iff.rfl

instance : DecidableRel (· ≤ · : DiamondEnv → DiamondEnv → Prop) := fun a b ↦
  inferInstanceAs (Decidable (leRel a b))

instance : DecidableRel (· < · : DiamondEnv → DiamondEnv → Prop) := fun a b ↦
  inferInstanceAs (Decidable (leRel a b ∧ ¬ leRel b a))

instance : OrderTop DiamondEnv where
  top := ofEnv EnvSymbol.qmark
  le_top _ := Or.inr rfl

@[simp]
theorem top_eq : (⊤ : DiamondEnv) = ofEnv EnvSymbol.qmark := rfl

@[simp]
theorem le_iff {a b : DiamondEnv} :
    a ≤ b ↔ a = b ∨ toEnv b = EnvSymbol.qmark := Iff.rfl

end DiamondEnv

/-- Canonical injection `{0, 1} → {0, ?, 1}`. -/
def embedFin2 : Fin 2 → EnvSymbol
  | ⟨0, _⟩ => EnvSymbol.zero
  | ⟨1, _⟩ => EnvSymbol.one

theorem embedFin2_def (a : Fin 2) :
    embedFin2 a = match a with | ⟨0, _⟩ => EnvSymbol.zero | ⟨1, _⟩ => EnvSymbol.one := rfl

@[simp]
theorem embedFin2_zero : embedFin2 0 = EnvSymbol.zero := rfl

@[simp]
theorem embedFin2_one : embedFin2 1 = EnvSymbol.one := rfl

theorem embedFin2_injective : Function.Injective embedFin2 := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all

theorem embedFin2_strictMono : StrictMono embedFin2 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> revert hab <;> decide

@[simp]
theorem embedFin2_ne_qmark (a : Fin 2) : embedFin2 a ≠ EnvSymbol.qmark := by
  fin_cases a <;> decide

/-- Coordinatewise canonical injection `{0, 1}^ℤ → {0, ?, 1}^ℤ`. -/
def embedConfig (η : ℤ → Fin 2) : ℤ → EnvSymbol :=
  fun x ↦ embedFin2 (η x)

theorem embedConfig_def (η : ℤ → Fin 2) :
    embedConfig η = fun x ↦ embedFin2 (η x) := rfl

@[simp]
theorem embedConfig_apply (η : ℤ → Fin 2) (x : ℤ) :
    embedConfig η x = embedFin2 (η x) := rfl

theorem embedConfig_injective : Function.Injective embedConfig := by
  intro η₁ η₂ h
  funext x
  exact embedFin2_injective (congrFun h x)

theorem embedConfig_monotone : Monotone embedConfig := by
  intro η₁ η₂ h x
  exact embedFin2_strictMono.monotone (h x)

@[fun_prop]
theorem continuous_embedConfig : Continuous embedConfig :=
  continuous_pi fun x ↦ continuous_of_discreteTopology.comp (continuous_apply x)

@[fun_prop]
theorem measurable_embedConfig : Measurable embedConfig :=
  continuous_embedConfig.measurable

theorem range_embedConfig :
    Set.range embedConfig = Set.pi Set.univ (fun _ : ℤ ↦ {EnvSymbol.zero, EnvSymbol.one}) := by
  ext ζ
  simp only [Set.mem_range, Set.mem_pi, Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_true_left]
  constructor
  · rintro ⟨η, rfl⟩ x
    have hx : η x = 0 ∨ η x = 1 := by omega
    rcases hx with h0 | h1
    · left; simp [h0]
    · right; simp [h1]
  · intro hx
    refine ⟨fun x ↦ if ζ x = EnvSymbol.zero then 0 else 1, ?_⟩
    funext x
    rcases hx x with h0 | h1
    · simp [h0]
    · have hne : ζ x ≠ EnvSymbol.zero := by rw [h1]; decide
      rw [embedConfig_apply, ite_eq_right (fun h ↦ absurd h hne), embedFin2_one, h1]

theorem isClosedEmbedding_embedConfig : IsClosedEmbedding embedConfig :=
  continuous_embedConfig.isClosedEmbedding embedConfig_injective

theorem measurableEmbedding_embedConfig : MeasurableEmbedding embedConfig :=
  isClosedEmbedding_embedConfig.measurableEmbedding

end Alphabets

/-! ### Parity-Based Neighbourhoods -/

section Neighbourhoods

/-- Ordered neighbour pair `(x, x + 1)` if `x` is even, and `(x + 1, x + 2)` if `x` is odd. -/
def nbrPair (x : ℤ) : ℤ × ℤ :=
  if Even x then (x, x + 1) else (x + 1, x + 2)

theorem nbrPair_def (x : ℤ) :
    nbrPair x = if Even x then (x, x + 1) else (x + 1, x + 2) := rfl

@[simp]
theorem nbrPair_even {x : ℤ} (hx : Even x) : nbrPair x = (x, x + 1) :=
  ite_eq_left hx

@[simp]
theorem nbrPair_odd {x : ℤ} (hx : ¬ Even x) : nbrPair x = (x + 1, x + 2) :=
  ite_eq_right fun h ↦ absurd h hx

theorem nbrPair_two_mul (n : ℤ) : nbrPair (2 * n) = (2 * n, 2 * n + 1) :=
  nbrPair_even ⟨n, two_mul n⟩

theorem nbrPair_two_mul_sub_one (n : ℤ) : nbrPair (2 * n - 1) = (2 * n, 2 * n + 1) := by
  have hodd : ¬ Even (2 * n - 1) := by
    rw [Int.not_even_iff_odd]
    exact ⟨n - 1, by ring⟩
  rw [nbrPair_odd hodd]
  ring_nf

theorem nbrPair_two_mul_add_one (n : ℤ) : nbrPair (2 * n + 1) = (2 * n + 2, 2 * n + 3) := by
  have hodd : ¬ Even (2 * n + 1) := by
    rw [Int.not_even_iff_odd]
    exact ⟨n, rfl⟩
  rw [nbrPair_odd hodd]
  ring_nf

theorem nbrPair_shift_two (x : ℤ) :
    nbrPair (x + 2) = ((nbrPair x).1 + 2, (nbrPair x).2 + 2) := by
  have hev : Even (x + 2) ↔ Even x := by
    rw [show x + 2 = x + 1 + 1 by ring, Int.even_add_one, Int.even_add_one, not_not]
  by_cases hx : Even x
  · have hx2 : Even (x + 2) := hev.mpr hx
    simp [hx, hx2]
    ring
  · have hx2 : ¬ Even (x + 2) := mt hev.mp hx
    simp [hx, hx2]
    ring

end Neighbourhoods

/-! ### Local Stochastic Rules and Markov Transition Kernels -/

section RulesAndKernels

/-- Local stochastic update rule `φ_{p,q}` on `{0, 1}`:
`(0, 0) ↦ (p, 1 - p)` and `(a₀, a₁) ≠ (0, 0) ↦ (1 - q, q)`. -/
def gpcaRule (p q : ℝ) (a₀ a₁ b : Fin 2) : ℝ :=
  if a₀ = 0 ∧ a₁ = 0 then
    if b = 0 then p else 1 - p
  else
    if b = 0 then 1 - q else q

theorem gpcaRule_def (p q : ℝ) (a₀ a₁ b : Fin 2) :
    gpcaRule p q a₀ a₁ b =
      if a₀ = 0 ∧ a₁ = 0 then if b = 0 then p else 1 - p
      else if b = 0 then 1 - q else q := rfl

@[simp]
theorem gpcaRule_zero_zero_zero (p q : ℝ) : gpcaRule p q 0 0 0 = p := by
  simp [gpcaRule_def]

@[simp]
theorem gpcaRule_zero_zero_one (p q : ℝ) : gpcaRule p q 0 0 1 = 1 - p := by
  simp [gpcaRule_def]

@[simp]
theorem gpcaRule_of_ne_zero {p q : ℝ} {a₀ a₁ : Fin 2} (h : ¬ (a₀ = 0 ∧ a₁ = 0)) :
    gpcaRule p q a₀ a₁ 0 = 1 - q := by
  simp [gpcaRule_def, h]

@[simp]
theorem gpcaRule_of_ne_one {p q : ℝ} {a₀ a₁ : Fin 2} (h : ¬ (a₀ = 0 ∧ a₁ = 0)) :
    gpcaRule p q a₀ a₁ 1 = q := by
  simp [gpcaRule_def, h]

theorem gpcaRule_nonneg {p q : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (a₀ a₁ b : Fin 2) : 0 ≤ gpcaRule p q a₀ a₁ b := by
  rw [gpcaRule_def]
  split_ifs <;> linarith

theorem sum_gpcaRule_eq_one (p q : ℝ) (a₀ a₁ : Fin 2) :
    ∑ b : Fin 2, gpcaRule p q a₀ a₁ b = 1 := by
  rw [Fin.sum_univ_two, gpcaRule_def, gpcaRule_def]
  split_ifs <;> simp_all

/-- Local stochastic update rule `φ̂_{p,q}` for the envelope GPCA on `{0, ?, 1}`:
- `(0, 0) ↦ p δ_0 + (1 - p) δ_1`
- `{0, ?}² \ {(0, 0)} ↦ p δ_0 + q δ_1 + (1 - p - q) δ_?`
- `{0, ?, 1}² \ {0, ?}² ↦ (1 - q) δ_0 + q δ_1`. -/
def envRule (p q : ℝ) (a₀ a₁ b : EnvSymbol) : ℝ :=
  if a₀ = EnvSymbol.zero ∧ a₁ = EnvSymbol.zero then
    match b with
    | EnvSymbol.zero => p
    | EnvSymbol.qmark => 0
    | EnvSymbol.one => 1 - p
  else if a₀ ≠ EnvSymbol.one ∧ a₁ ≠ EnvSymbol.one then
    match b with
    | EnvSymbol.zero => p
    | EnvSymbol.qmark => 1 - p - q
    | EnvSymbol.one => q
  else
    match b with
    | EnvSymbol.zero => 1 - q
    | EnvSymbol.qmark => 0
    | EnvSymbol.one => q

theorem envRule_def (p q : ℝ) (a₀ a₁ b : EnvSymbol) :
    envRule p q a₀ a₁ b =
      if a₀ = EnvSymbol.zero ∧ a₁ = EnvSymbol.zero then
        match b with
        | EnvSymbol.zero => p
        | EnvSymbol.qmark => 0
        | EnvSymbol.one => 1 - p
      else if a₀ ≠ EnvSymbol.one ∧ a₁ ≠ EnvSymbol.one then
        match b with
        | EnvSymbol.zero => p
        | EnvSymbol.qmark => 1 - p - q
        | EnvSymbol.one => q
      else
        match b with
        | EnvSymbol.zero => 1 - q
        | EnvSymbol.qmark => 0
        | EnvSymbol.one => q := rfl

@[simp]
theorem envRule_zero_zero_zero (p q : ℝ) :
    envRule p q EnvSymbol.zero EnvSymbol.zero EnvSymbol.zero = p := by
  simp [envRule_def]

@[simp]
theorem envRule_zero_zero_qmark (p q : ℝ) :
    envRule p q EnvSymbol.zero EnvSymbol.zero EnvSymbol.qmark = 0 := by
  simp [envRule_def]

@[simp]
theorem envRule_zero_zero_one (p q : ℝ) :
    envRule p q EnvSymbol.zero EnvSymbol.zero EnvSymbol.one = 1 - p := by
  simp [envRule_def]

@[simp]
theorem envRule_embedFin2 (p q : ℝ) (a₀ a₁ b : Fin 2) :
    envRule p q (embedFin2 a₀) (embedFin2 a₁) (embedFin2 b) = gpcaRule p q a₀ a₁ b := by
  fin_cases a₀ <;> fin_cases a₁ <;> fin_cases b <;> simp [envRule_def, gpcaRule_def]

@[simp]
theorem envRule_embedFin2_qmark (p q : ℝ) (a₀ a₁ : Fin 2) :
    envRule p q (embedFin2 a₀) (embedFin2 a₁) EnvSymbol.qmark = 0 := by
  fin_cases a₀ <;> fin_cases a₁ <;> simp [envRule_def]

theorem envRule_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (a₀ a₁ b : EnvSymbol) : 0 ≤ envRule p q a₀ a₁ b := by
  rw [envRule_def]
  split_ifs <;> cases b <;> dsimp <;> linarith

theorem sum_envRule_eq_one (p q : ℝ) (a₀ a₁ : EnvSymbol) :
    ∑ b : EnvSymbol, envRule p q a₀ a₁ b = 1 := by
  rw [Fintype.sum_equiv EnvSymbol.equivFin3 _
    (fun i ↦ envRule p q a₀ a₁ (EnvSymbol.equivFin3.symm i)) (fun x ↦ by simp)]
  rw [Fin.sum_univ_three]
  simp only [EnvSymbol.equivFin3, Equiv.coe_fn_symm_mk, envRule_def]
  split_ifs <;> ring

/-- Single-site transition PMF for `E_{p,q}` given neighbour values `(a₀, a₁) ∈ {0, 1}²`. -/
noncomputable def gpcaSitePMF (p q : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (a₀ a₁ : Fin 2) : PMF (Fin 2) :=
  ⟨fun b ↦ ENNReal.ofReal (gpcaRule p q a₀ a₁ b), by
    have hsum : ∑ b : Fin 2, ENNReal.ofReal (gpcaRule p q a₀ a₁ b) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ gpcaRule_nonneg hp hp1 hq hq1 a₀ a₁ b),
        sum_gpcaRule_eq_one, ENNReal.ofReal_one]
    exact hsum ▸ hasSum_fintype _⟩

@[simp]
theorem gpcaSitePMF_apply (p q : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (a₀ a₁ b : Fin 2) :
    gpcaSitePMF p q hp hp1 hq hq1 a₀ a₁ b = ENNReal.ofReal (gpcaRule p q a₀ a₁ b) := rfl

/-- Single-site transition PMF for `Ê_{p,q}` given neighbour values `(a₀, a₁) ∈ {0, ?, 1}²`. -/
noncomputable def envSitePMF (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (a₀ a₁ : EnvSymbol) : PMF EnvSymbol :=
  ⟨fun b ↦ ENNReal.ofReal (envRule p q a₀ a₁ b), by
    have hsum : ∑ b : EnvSymbol, ENNReal.ofReal (envRule p q a₀ a₁ b) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ envRule_nonneg hp hq hpq a₀ a₁ b),
        sum_envRule_eq_one, ENNReal.ofReal_one]
    exact hsum ▸ hasSum_fintype _⟩

@[simp]
theorem envSitePMF_apply (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (a₀ a₁ b : EnvSymbol) :
    envSitePMF p q hp hq hpq a₀ a₁ b = ENNReal.ofReal (envRule p q a₀ a₁ b) := rfl

private lemma measurable_infinitePi_local {A : Type*} [Finite A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] (f : (ℤ → A) → Measure (ℤ → A))
    (μ : (ℤ → A) → ℤ → Measure A) [∀ η x, IsProbabilityMeasure (μ η x)]
    (hf : ∀ η, f η = Measure.infinitePi (μ η))
    (hlocal : ∀ x b, Measurable fun η : ℤ → A ↦ μ η x {b}) :
    Measurable f := by
  classical
  have hfeq : f = fun η ↦ Measure.infinitePi (μ η) := funext hf
  rw [hfeq]
  let _ := Fintype.ofFinite A
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_measurableCylinders.symm isSetSemiring_measurableCylinders.isPiSystem
    (fun s hs ↦ ?_)
  obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders s).1 hs
  have hS_eq : S = ⋃ x ∈ Finset.univ.filter (· ∈ S), ({x} : Set (Π i : I, A)) := by
    ext x; simp
  have hpi : ∀ η : ℤ → A, Measure.infinitePi (μ η) (cylinder I S) =
      ∑ x ∈ Finset.univ.filter (· ∈ S), ∏ i : I, μ η i.1 {x i} := by
    intro η
    rw [Measure.infinitePi_cylinder _ hS]
    conv_lhs => rw [hS_eq]
    rw [measure_biUnion_finset (fun _ _ _ _ hne ↦ disjoint_singleton.2 hne)
      (fun x _ ↦ measurableSet_singleton x)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp
  simp_rw [hpi]
  refine Finset.measurable_sum _ fun x _ ↦ Finset.measurable_prod _ fun i _ ↦ hlocal i.1 (x i)

/-- One-step product measure for `E_{p,q}` starting from `η : ℤ → Fin 2`. -/
noncomputable def gpcaStepMeasure (p q : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (η : ℤ → Fin 2) : Measure (ℤ → Fin 2) :=
  Measure.infinitePi fun x ↦
    (gpcaSitePMF p q hp hp1 hq hq1 (η (nbrPair x).1) (η (nbrPair x).2)).toMeasure

instance (p q : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) (η : ℤ → Fin 2) :
    IsProbabilityMeasure (gpcaStepMeasure p q hp hp1 hq hq1 η) := by
  rw [gpcaStepMeasure]
  infer_instance

/-- Markov transition kernel for the parity-based GPCA `E_{p,q}` on `{0, 1}^ℤ`. -/
noncomputable def gpcaKernel (p q : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    Kernel (ℤ → Fin 2) (ℤ → Fin 2) where
  toFun := gpcaStepMeasure p q hp hp1 hq hq1
  measurable' := by
    refine measurable_infinitePi_local (gpcaStepMeasure p q hp hp1 hq hq1)
      (fun η x ↦ (gpcaSitePMF p q hp hp1 hq hq1 (η (nbrPair x).1) (η (nbrPair x).2)).toMeasure)
      (fun _ ↦ rfl) fun x b ↦ ?_
    have hpair : Measurable fun η : ℤ → Fin 2 ↦ (η (nbrPair x).1, η (nbrPair x).2) :=
      (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    intro s _
    exact hpair (MeasurableSet.of_discrete (s :=
      {z : Fin 2 × Fin 2 | (gpcaSitePMF p q hp hp1 hq hq1 z.1 z.2).toMeasure {b} ∈ s}))

@[simp]
theorem gpcaKernel_apply (p q : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (η : ℤ → Fin 2) :
    gpcaKernel p q hp hp1 hq hq1 η = gpcaStepMeasure p q hp hp1 hq hq1 η := rfl

instance (p q : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    IsMarkovKernel (gpcaKernel p q hp hp1 hq hq1) :=
  ⟨fun η ↦ inferInstanceAs (IsProbabilityMeasure (gpcaStepMeasure p q hp hp1 hq hq1 η))⟩

theorem gpcaKernel_apply_pi (p q : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (η : ℤ → Fin 2) (s : Finset ℤ) (t : ℤ → Set (Fin 2)) :
    gpcaKernel p q hp hp1 hq hq1 η ((s : Set ℤ).pi t) =
      ∏ x ∈ s, (gpcaSitePMF p q hp hp1 hq hq1 (η (nbrPair x).1) (η (nbrPair x).2)).toMeasure
        (t x) := by
  rw [gpcaKernel_apply, gpcaStepMeasure,
    Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete)]

/-- One-step product measure for the envelope GPCA `Ê_{p,q}` starting from `η : ℤ → EnvSymbol`. -/
noncomputable def envStepMeasure (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (η : ℤ → EnvSymbol) : Measure (ℤ → EnvSymbol) :=
  Measure.infinitePi fun x ↦
    (envSitePMF p q hp hq hpq (η (nbrPair x).1) (η (nbrPair x).2)).toMeasure

theorem envStepMeasure_def (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (η : ℤ → EnvSymbol) :
    envStepMeasure p q hp hq hpq η =
      Measure.infinitePi fun x ↦
        (envSitePMF p q hp hq hpq (η (nbrPair x).1) (η (nbrPair x).2)).toMeasure :=
  rfl

instance (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) (η : ℤ → EnvSymbol) :
    IsProbabilityMeasure (envStepMeasure p q hp hq hpq η) := by
  rw [envStepMeasure]
  infer_instance

/-- Markov transition kernel for the envelope GPCA `Ê_{p,q}` on `{0, ?, 1}^ℤ`. -/
noncomputable def envKernel (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) :
    Kernel (ℤ → EnvSymbol) (ℤ → EnvSymbol) where
  toFun := envStepMeasure p q hp hq hpq
  measurable' := by
    refine measurable_infinitePi_local (envStepMeasure p q hp hq hpq)
      (fun η x ↦ (envSitePMF p q hp hq hpq (η (nbrPair x).1) (η (nbrPair x).2)).toMeasure)
      (fun _ ↦ rfl) fun x b ↦ ?_
    have hpair : Measurable fun η : ℤ → EnvSymbol ↦ (η (nbrPair x).1, η (nbrPair x).2) :=
      (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    intro s _
    exact hpair (MeasurableSet.of_discrete (s :=
      {z : EnvSymbol × EnvSymbol | (envSitePMF p q hp hq hpq z.1 z.2).toMeasure {b} ∈ s}))

@[simp]
theorem envKernel_apply (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (η : ℤ → EnvSymbol) :
    envKernel p q hp hq hpq η = envStepMeasure p q hp hq hpq η := rfl

instance (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) :
    IsMarkovKernel (envKernel p q hp hq hpq) :=
  ⟨fun η ↦ inferInstanceAs (IsProbabilityMeasure (envStepMeasure p q hp hq hpq η))⟩

theorem envKernel_apply_pi (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (η : ℤ → EnvSymbol) (s : Finset ℤ) (t : ℤ → Set EnvSymbol) :
    envKernel p q hp hq hpq η ((s : Set ℤ).pi t) =
      ∏ x ∈ s, (envSitePMF p q hp hq hpq (η (nbrPair x).1) (η (nbrPair x).2)).toMeasure
        (t x) := by
  rw [envKernel_apply, envStepMeasure,
    Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete)]

/-- Restricting the envelope transition kernel `Ê_{p,q}` to binary configurations `{0, 1}^ℤ`
reproduces the GPCA transition kernel `E_{p,q}`. -/
theorem map_embedConfig_gpcaKernel {p q : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hpq : p + q ≤ 1) (η : ℤ → Fin 2) :
    (gpcaKernel p q hp hp1 hq hq1 η).map embedConfig =
      envKernel p q hp hq hpq (embedConfig η) := by
  rw [gpcaKernel_apply, gpcaStepMeasure, envKernel_apply, envStepMeasure]
  apply Measure.eq_infinitePi
  intro s t _
  rw [Measure.map_apply measurable_embedConfig (.pi s.countable_toSet fun _ _ ↦ .of_discrete)]
  have hpre : embedConfig ⁻¹' ((s : Set ℤ).pi t) =
      (s : Set ℤ).pi (fun x ↦ embedFin2 ⁻¹' t x) := by ext ζ; simp
  have h1 : (Measure.infinitePi fun x ↦
      (gpcaSitePMF p q hp hp1 hq hq1 (η (nbrPair x).1) (η (nbrPair x).2)).toMeasure)
      ((s : Set ℤ).pi (fun x ↦ embedFin2 ⁻¹' t x)) =
      ∏ x ∈ s, (gpcaSitePMF p q hp hp1 hq hq1 (η (nbrPair x).1) (η (nbrPair x).2)).toMeasure
        (embedFin2 ⁻¹' t x) :=
    Measure.infinitePi_pi _ fun _ _ ↦ .of_discrete
  rw [hpre, h1]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [PMF.toMeasure_apply _ .of_discrete, PMF.toMeasure_apply _ .of_discrete,
    tsum_fintype, tsum_fintype, Fin.sum_univ_two,
    Fintype.sum_equiv EnvSymbol.equivFin3 _
      (fun i ↦ (t x).indicator (envSitePMF p q hp hq hpq
        (embedConfig η (nbrPair x).1) (embedConfig η (nbrPair x).2))
        (EnvSymbol.equivFin3.symm i)) (fun _ ↦ by simp),
    Fin.sum_univ_three]
  simp only [EnvSymbol.equivFin3, Equiv.coe_fn_symm_mk, embedConfig_apply]
  by_cases h0 : EnvSymbol.zero ∈ t x <;> by_cases hq' : EnvSymbol.qmark ∈ t x <;>
    by_cases h1 : EnvSymbol.one ∈ t x <;>
    simp [h0, hq', h1] <;>
    simp only [← embedFin2_zero, ← embedFin2_one, envRule_embedFin2]

end RulesAndKernels

/-! ### Stationarity, Iterates, Cylinders, and Weak Convergence -/

section DynamicsAndCylinders

/-- One-step pushforward of a probability measure along a Markov kernel. -/
noncomputable def kernelPush {α : Type*} [MeasurableSpace α] (κ : Kernel α α)
    [IsMarkovKernel κ] (μ : ProbabilityMeasure α) : ProbabilityMeasure α :=
  ⟨κ ∘ₘ (μ : Measure α), inferInstance⟩

@[simp]
theorem coe_kernelPush {α : Type*} [MeasurableSpace α] (κ : Kernel α α)
    [IsMarkovKernel κ] (μ : ProbabilityMeasure α) :
    ((kernelPush κ μ : ProbabilityMeasure α) : Measure α) = κ ∘ₘ (μ : Measure α) := rfl

/-- `t`-step iterate of a Markov kernel acting on a probability measure. -/
noncomputable def kernelIter {α : Type*} [MeasurableSpace α] (κ : Kernel α α)
    [IsMarkovKernel κ] (t : ℕ) (μ : ProbabilityMeasure α) : ProbabilityMeasure α :=
  (kernelPush κ)^[t] μ

@[simp]
theorem kernelIter_zero {α : Type*} [MeasurableSpace α] (κ : Kernel α α)
    [IsMarkovKernel κ] (μ : ProbabilityMeasure α) :
    kernelIter κ 0 μ = μ := rfl

@[simp]
theorem kernelIter_succ {α : Type*} [MeasurableSpace α] (κ : Kernel α α)
    [IsMarkovKernel κ] (t : ℕ) (μ : ProbabilityMeasure α) :
    kernelIter κ (t + 1) μ = kernelPush κ (kernelIter κ t μ) :=
  Function.iterate_succ_apply' (kernelPush κ) t μ

theorem kernelIter_succ' {α : Type*} [MeasurableSpace α] (κ : Kernel α α)
    [IsMarkovKernel κ] (t : ℕ) (μ : ProbabilityMeasure α) :
    kernelIter κ (t + 1) μ = kernelIter κ t (kernelPush κ μ) :=
  Function.iterate_succ_apply (kernelPush κ) t μ

/-- Stationarity of a probability measure `μ` under a Markov kernel `κ`. -/
def IsStationary {α : Type*} [MeasurableSpace α] (κ : Kernel α α) [IsMarkovKernel κ]
    (μ : ProbabilityMeasure α) : Prop :=
  kernelPush κ μ = μ

theorem isStationary_def {α : Type*} [MeasurableSpace α] (κ : Kernel α α) [IsMarkovKernel κ]
    (μ : ProbabilityMeasure α) :
    IsStationary κ μ = (kernelPush κ μ = μ) := rfl

@[simp]
theorem isStationary_iff {α : Type*} [MeasurableSpace α] (κ : Kernel α α) [IsMarkovKernel κ]
    (μ : ProbabilityMeasure α) :
    IsStationary κ μ ↔ kernelPush κ μ = μ := Iff.rfl

theorem IsStationary.kernelIter_eq {α : Type*} [MeasurableSpace α] (κ : Kernel α α)
    [IsMarkovKernel κ] {μ : ProbabilityMeasure α} (h : IsStationary κ μ) (t : ℕ) :
    kernelIter κ t μ = μ := by
  induction t with
  | zero => rfl
  | succ t ih => rw [kernelIter_succ, ih, h]

/-- Ergodicity of a Markov kernel `κ` on a topological state space: existence of a unique
stationary probability measure `μ` toward which `κ^t ν` converges weakly for every initial
probability measure `ν`. -/
def IsErgodic {α : Type*} [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α]
    (κ : Kernel α α) [IsMarkovKernel κ] : Prop :=
  (∃! μ : ProbabilityMeasure α, IsStationary κ μ) ∧
    ∀ μ ν : ProbabilityMeasure α, IsStationary κ μ →
      Tendsto (fun t : ℕ ↦ kernelIter κ t ν) atTop (𝓝 μ)

theorem isErgodic_def {α : Type*} [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α]
    (κ : Kernel α α) [IsMarkovKernel κ] :
    IsErgodic κ = ((∃! μ : ProbabilityMeasure α, IsStationary κ μ) ∧
      ∀ μ ν : ProbabilityMeasure α, IsStationary κ μ →
        Tendsto (fun t : ℕ ↦ kernelIter κ t ν) atTop (𝓝 μ)) := rfl

theorem isErgodic_of_exists_stationary_tendsto {α : Type*} [MeasurableSpace α]
    [TopologicalSpace α] [OpensMeasurableSpace α] [T2Space (ProbabilityMeasure α)]
    (κ : Kernel α α) [IsMarkovKernel κ] (μ : ProbabilityMeasure α) (hstat : IsStationary κ μ)
    (htend : ∀ ν : ProbabilityMeasure α, Tendsto (fun t : ℕ ↦ kernelIter κ t ν) atTop (𝓝 μ)) :
    IsErgodic κ := by
  refine ⟨⟨μ, hstat, fun μ' hstat' ↦ ?_⟩, fun μ' ν hstat' ↦ ?_⟩
  · have hconst : Tendsto (fun t : ℕ ↦ kernelIter κ t μ') atTop (𝓝 μ') := by
      simp [hstat'.kernelIter_eq]
    exact tendsto_nhds_unique hconst (htend μ')
  · have hconst : Tendsto (fun t : ℕ ↦ kernelIter κ t μ') atTop (𝓝 μ') := by
      simp [hstat'.kernelIter_eq]
    have heq : μ' = μ := tendsto_nhds_unique hconst (htend μ')
    exact heq ▸ htend ν

/-- Contiguous finite cylinder set `{η : ℤ → EnvSymbol | ∀ j < k, η (i + j) = w j}`. -/
def cyl (i : ℤ) {k : ℕ} (w : Fin k → EnvSymbol) : Set (ℤ → EnvSymbol) :=
  {η | ∀ j : Fin k, η (i + j.1) = w j}

theorem cyl_def (i : ℤ) {k : ℕ} (w : Fin k → EnvSymbol) :
    cyl i w = {η | ∀ j : Fin k, η (i + j.1) = w j} := rfl

@[simp]
theorem mem_cyl_iff {i : ℤ} {k : ℕ} {w : Fin k → EnvSymbol} {η : ℤ → EnvSymbol} :
    η ∈ cyl i w ↔ ∀ j : Fin k, η (i + j.1) = w j := Iff.rfl

/-- Contiguous finite cylinder set on `{0, 1}^ℤ`. -/
def gpcaCyl (i : ℤ) {k : ℕ} (w : Fin k → Fin 2) : Set (ℤ → Fin 2) :=
  {η | ∀ j : Fin k, η (i + j.1) = w j}

theorem gpcaCyl_def (i : ℤ) {k : ℕ} (w : Fin k → Fin 2) :
    gpcaCyl i w = {η | ∀ j : Fin k, η (i + j.1) = w j} := rfl

@[simp]
theorem mem_gpcaCyl_iff {i : ℤ} {k : ℕ} {w : Fin k → Fin 2} {η : ℤ → Fin 2} :
    η ∈ gpcaCyl i w ↔ ∀ j : Fin k, η (i + j.1) = w j := Iff.rfl

@[simp]
theorem preimage_embedConfig_cyl (i : ℤ) {k : ℕ} (w : Fin k → Fin 2) :
    embedConfig ⁻¹' cyl i (fun j ↦ embedFin2 (w j)) = gpcaCyl i w := by
  ext η
  simp [embedConfig_apply, embedFin2_injective.eq_iff]

/-- General finite-support cylinder set `{η : ℤ → A | ∀ i ∈ I, η i = f i}`. -/
def finCyl {A : Type*} (I : Finset ℤ) (f : ℤ → A) : Set (ℤ → A) :=
  {η | ∀ i ∈ I, η i = f i}

theorem finCyl_def {A : Type*} (I : Finset ℤ) (f : ℤ → A) :
    finCyl I f = {η | ∀ i ∈ I, η i = f i} := rfl

@[simp]
theorem mem_finCyl_iff {A : Type*} {I : Finset ℤ} {f η : ℤ → A} :
    η ∈ finCyl I f ↔ ∀ i ∈ I, η i = f i := Iff.rfl

theorem finCyl_eq_pi {A : Type*} (I : Finset ℤ) (f : ℤ → A) :
    finCyl I f = (I : Set ℤ).pi (fun i ↦ {f i}) := by
  ext η
  simp [finCyl]

theorem isOpen_finCyl {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (I : Finset ℤ) (f : ℤ → A) : IsOpen (finCyl I f) := by
  rw [finCyl_eq_pi]
  exact isOpen_set_pi I.finite_toSet fun _ _ ↦ isOpen_discrete _

theorem isClosed_finCyl {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (I : Finset ℤ) (f : ℤ → A) : IsClosed (finCyl I f) := by
  rw [finCyl_eq_pi]
  exact isClosed_set_pi fun _ _ ↦ isClosed_discrete _

theorem measurableSet_finCyl {A : Type*} [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (I : Finset ℤ) (f : ℤ → A) : MeasurableSet (finCyl I f) := by
  rw [finCyl_eq_pi]
  exact MeasurableSet.pi I.countable_toSet fun _ _ ↦ MeasurableSet.of_discrete

/-- Half-open integer interval `[i, i + k)` as a `Finset ℤ`. -/
def intervalFinset (i : ℤ) (k : ℕ) : Finset ℤ :=
  Finset.Ico i (i + k)

theorem mem_intervalFinset_iff (i : ℤ) (k : ℕ) (x : ℤ) :
    x ∈ intervalFinset i k ↔ ∃ j : Fin k, x = i + j.1 := by
  simp only [intervalFinset, Finset.mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩
    have hnonneg : 0 ≤ x - i := by omega
    have hnat : (x - i).toNat < k := by omega
    refine ⟨⟨(x - i).toNat, hnat⟩, ?_⟩
    dsimp
    rw [Int.toNat_of_nonneg hnonneg]
    ring
  · rintro ⟨⟨j, hj⟩, rfl⟩
    omega

private lemma cyl_eq_pi (i : ℤ) {k : ℕ} (w : Fin k → EnvSymbol) :
    cyl i w = (intervalFinset i k : Set ℤ).pi
      (fun x ↦ if hx : ∃ j : Fin k, x = i + j.1 then {w hx.choose} else Set.univ) := by
  ext η
  simp only [mem_cyl_iff, Set.mem_pi, Finset.mem_coe, mem_intervalFinset_iff]
  constructor
  · rintro h x ⟨j, rfl⟩
    have hex : ∃ j' : Fin k, i + (j : ℤ) = i + (j' : ℤ) := ⟨j, rfl⟩
    rw [dite_eq_left hex, Set.mem_singleton_iff]
    have hjeq : hex.choose = j := Fin.ext (by have := hex.choose_spec; omega)
    rw [hjeq]
    exact h j
  · intro h j
    have hex : ∃ j' : Fin k, i + (j : ℤ) = i + (j' : ℤ) := ⟨j, rfl⟩
    have h1 := h (i + j.1) hex
    rw [dite_eq_left hex, Set.mem_singleton_iff] at h1
    have hjeq : hex.choose = j := Fin.ext (by have := hex.choose_spec; omega)
    rwa [hjeq] at h1

private lemma gpcaCyl_eq_pi (i : ℤ) {k : ℕ} (w : Fin k → Fin 2) :
    gpcaCyl i w = (intervalFinset i k : Set ℤ).pi
      (fun x ↦ if hx : ∃ j : Fin k, x = i + j.1 then {w hx.choose} else Set.univ) := by
  ext η
  simp only [mem_gpcaCyl_iff, Set.mem_pi, Finset.mem_coe, mem_intervalFinset_iff]
  constructor
  · rintro h x ⟨j, rfl⟩
    have hex : ∃ j' : Fin k, i + (j : ℤ) = i + (j' : ℤ) := ⟨j, rfl⟩
    rw [dite_eq_left hex, Set.mem_singleton_iff]
    have hjeq : hex.choose = j := Fin.ext (by have := hex.choose_spec; omega)
    rw [hjeq]
    exact h j
  · intro h j
    have hex : ∃ j' : Fin k, i + (j : ℤ) = i + (j' : ℤ) := ⟨j, rfl⟩
    have h1 := h (i + j.1) hex
    rw [dite_eq_left hex, Set.mem_singleton_iff] at h1
    have hjeq : hex.choose = j := Fin.ext (by have := hex.choose_spec; omega)
    rwa [hjeq] at h1

theorem cyl_eq_finCyl (i : ℤ) {k : ℕ} (w : Fin k → EnvSymbol) :
    ∃ f : ℤ → EnvSymbol, cyl i w = finCyl (intervalFinset i k) f := by
  classical
  refine ⟨fun x ↦ if hx : ∃ j : Fin k, x = i + j.1 then w hx.choose else EnvSymbol.zero, ?_⟩
  ext η
  simp only [mem_cyl_iff, finCyl]
  constructor
  · intro h x hx
    obtain ⟨j, rfl⟩ := (mem_intervalFinset_iff i k x).1 hx
    have hex : ∃ j' : Fin k, i + (j : ℤ) = i + (j' : ℤ) := ⟨j, rfl⟩
    rw [dite_eq_left hex]
    have hjeq : hex.choose = j := Fin.ext (by have := hex.choose_spec; omega)
    rw [hjeq]
    exact h j
  · intro h j
    have hex : ∃ j' : Fin k, i + (j : ℤ) = i + (j' : ℤ) := ⟨j, rfl⟩
    have h1 := h (i + j.1) ((mem_intervalFinset_iff i k _).2 hex)
    rw [dite_eq_left hex] at h1
    have hjeq : hex.choose = j := Fin.ext (by have := hex.choose_spec; omega)
    rwa [hjeq] at h1

theorem gpcaCyl_eq_finCyl (i : ℤ) {k : ℕ} (w : Fin k → Fin 2) :
    ∃ f : ℤ → Fin 2, gpcaCyl i w = finCyl (intervalFinset i k) f := by
  classical
  refine ⟨fun x ↦ if hx : ∃ j : Fin k, x = i + j.1 then w hx.choose else 0, ?_⟩
  ext η
  simp only [mem_gpcaCyl_iff, finCyl]
  constructor
  · intro h x hx
    obtain ⟨j, rfl⟩ := (mem_intervalFinset_iff i k x).1 hx
    have hex : ∃ j' : Fin k, i + (j : ℤ) = i + (j' : ℤ) := ⟨j, rfl⟩
    rw [dite_eq_left hex]
    have hjeq : hex.choose = j := Fin.ext (by have := hex.choose_spec; omega)
    rw [hjeq]
    exact h j
  · intro h j
    have hex : ∃ j' : Fin k, i + (j : ℤ) = i + (j' : ℤ) := ⟨j, rfl⟩
    have h1 := h (i + j.1) ((mem_intervalFinset_iff i k _).2 hex)
    rw [dite_eq_left hex] at h1
    have hjeq : hex.choose = j := Fin.ext (by have := hex.choose_spec; omega)
    rwa [hjeq] at h1

theorem isOpen_cyl (i : ℤ) {k : ℕ} (w : Fin k → EnvSymbol) : IsOpen (cyl i w) := by
  obtain ⟨f, hf⟩ := cyl_eq_finCyl i w
  exact hf ▸ isOpen_finCyl _ f

theorem isClosed_cyl (i : ℤ) {k : ℕ} (w : Fin k → EnvSymbol) : IsClosed (cyl i w) := by
  obtain ⟨f, hf⟩ := cyl_eq_finCyl i w
  exact hf ▸ isClosed_finCyl _ f

theorem measurableSet_cyl (i : ℤ) {k : ℕ} (w : Fin k → EnvSymbol) : MeasurableSet (cyl i w) :=
  (isOpen_cyl i w).measurableSet

theorem isOpen_gpcaCyl (i : ℤ) {k : ℕ} (w : Fin k → Fin 2) : IsOpen (gpcaCyl i w) := by
  obtain ⟨f, hf⟩ := gpcaCyl_eq_finCyl i w
  exact hf ▸ isOpen_finCyl _ f

theorem isClosed_gpcaCyl (i : ℤ) {k : ℕ} (w : Fin k → Fin 2) : IsClosed (gpcaCyl i w) := by
  obtain ⟨f, hf⟩ := gpcaCyl_eq_finCyl i w
  exact hf ▸ isClosed_finCyl _ f

theorem measurableSet_gpcaCyl (i : ℤ) {k : ℕ} (w : Fin k → Fin 2) :
    MeasurableSet (gpcaCyl i w) :=
  (isOpen_gpcaCyl i w).measurableSet

private lemma continuous_indicator_of_isClopen {X : Type*} [TopologicalSpace X]
    {s : Set X} (hs : IsClopen s) (c : ℝ) : Continuous (s.indicator (fun _ ↦ c)) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ s
  · exact (continuousAt_const : ContinuousAt (fun _ ↦ c) x).congr
      (Filter.eventuallyEq_of_mem (hs.isOpen.mem_nhds hx) fun y hy ↦
        (Set.indicator_of_mem hy (fun _ ↦ c)).symm)
  · exact (continuousAt_const : ContinuousAt (fun _ ↦ (0 : ℝ)) x).congr
      (Filter.eventuallyEq_of_mem (hs.isClosed.isOpen_compl.mem_nhds hx) fun y hy ↦
        (Set.indicator_of_notMem hy (fun _ ↦ c)).symm)

private lemma tendsto_measure_of_tendsto_probabilityMeasure_of_isClopen
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X]
    {ι : Type*} {L : Filter ι} (μs : ι → ProbabilityMeasure X) (μ : ProbabilityMeasure X)
    (h : Tendsto μs L (𝓝 μ)) {s : Set X} (hs : IsClopen s) :
    Tendsto (fun n ↦ (μs n : Measure X) s) L (𝓝 ((μ : Measure X) s)) := by
  let f : C(X, ℝ) := ⟨s.indicator (fun _ ↦ (1 : ℝ)), continuous_indicator_of_isClopen hs 1⟩
  have hcont : Continuous (fun ν : ProbabilityMeasure X ↦ ∫ x, f x ∂(ν : Measure X)) :=
    ProbabilityMeasure.continuous_integral_continuousMap f
  have hint : Tendsto (fun n ↦ ∫ x, f x ∂(μs n : Measure X)) L
      (𝓝 (∫ x, f x ∂(μ : Measure X))) :=
    (hcont.tendsto μ).comp h
  have heval : ∀ ν : ProbabilityMeasure X,
      ∫ x, f x ∂(ν : Measure X) = ((ν : Measure X) s).toReal := by
    intro ν
    change ∫ x, s.indicator (1 : X → ℝ) x ∂(ν : Measure X) = _
    rw [integral_indicator_one hs.isOpen.measurableSet]
    rfl
  simp_rw [heval] at hint
  exact (ENNReal.tendsto_toReal_iff (fun _ ↦ measure_ne_top _ s) (measure_ne_top _ s)).1 hint

private lemma isPiSystem_finCyl {A : Type*} :
    IsPiSystem {s : Set (ℤ → A) | ∃ (I : Finset ℤ) (f : ℤ → A), s = finCyl I f} := by
  classical
  rintro s ⟨I₁, f₁, rfl⟩ t ⟨I₂, f₂, rfl⟩ ⟨η₀, hη₁, hη₂⟩
  refine ⟨I₁ ∪ I₂, η₀, ?_⟩
  ext η
  simp only [Set.mem_inter_iff, finCyl, Finset.mem_union]
  constructor
  · rintro ⟨h1, h2⟩ i (hi | hi)
    · exact (h1 i hi).trans (hη₁ i hi).symm
    · exact (h2 i hi).trans (hη₂ i hi).symm
  · intro h
    refine ⟨fun i hi ↦ (h i (Or.inl hi)).trans (hη₁ i hi),
      fun i hi ↦ (h i (Or.inr hi)).trans (hη₂ i hi)⟩

private lemma exists_finCyl_subset_isOpen {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (u : Set (ℤ → A)) (hu : IsOpen u) (x : ℤ → A) (hx : x ∈ u) :
    ∃ s ∈ {s : Set (ℤ → A) | ∃ (I : Finset ℤ) (f : ℤ → A), s = finCyl I f},
      s ∈ 𝓝 x ∧ s ⊆ u := by
  rw [isOpen_pi_iff] at hu
  obtain ⟨I, t, ht, hsub⟩ := hu x hx
  refine ⟨finCyl I x, ⟨I, x, rfl⟩, (isOpen_finCyl I x).mem_nhds (fun _ _ ↦ rfl), ?_⟩
  intro η hη
  exact hsub fun i hi ↦ (hη i hi).symm ▸ (ht i hi).2

private lemma finCyl_subset_intervalFinset (I : Finset ℤ) :
    ∃ (i : ℤ) (k : ℕ), I ⊆ intervalFinset i k := by
  by_cases hI : I.Nonempty
  · let a := I.min' hI
    let b := I.max' hI
    have hab : a ≤ b := Finset.min'_le I b (Finset.max'_mem I hI)
    refine ⟨a, (b + 1 - a).toNat, fun x hx ↦ ?_⟩
    rw [intervalFinset, Finset.mem_Ico]
    have hxa : a ≤ x := Finset.min'_le I x hx
    have hxb : x ≤ b := Finset.le_max' I x hx
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hI
    subst hI
    exact ⟨0, 0, Finset.empty_subset _⟩

private lemma finCyl_eq_biUnion_intervalFinset {A : Type*} [Finite A]
    (I : Finset ℤ) (f : ℤ → A) :
    ∃ (i : ℤ) (k : ℕ) (W : Finset (Fin k → A)),
      (W : Set (Fin k → A)).PairwiseDisjoint (fun w ↦ finCyl (intervalFinset i k)
        (fun x ↦ if hx : ∃ j : Fin k, x = i + j.1 then w hx.choose else f x)) ∧
      finCyl I f = ⋃ w ∈ W, finCyl (intervalFinset i k)
        (fun x ↦ if hx : ∃ j : Fin k, x = i + j.1 then w hx.choose else f x) := by
  classical
  let _ := Fintype.ofFinite A
  obtain ⟨i, k, hsub⟩ := finCyl_subset_intervalFinset I
  let W : Finset (Fin k → A) :=
    Finset.univ.filter fun w ↦ ∀ j : Fin k, i + j.1 ∈ I → w j = f (i + j.1)
  refine ⟨i, k, W, ?_, ?_⟩
  · intro w₁ _ w₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro η h1 h2
    apply hne
    funext j
    have hj : i + (j : ℤ) ∈ intervalFinset i k := (mem_intervalFinset_iff i k _).2 ⟨j, rfl⟩
    have e1 := h1 (i + j.1) hj
    have e2 := h2 (i + j.1) hj
    have hex : ∃ j' : Fin k, i + (j : ℤ) = i + (j' : ℤ) := ⟨j, rfl⟩
    dsimp only at e1 e2
    rw [dite_eq_left hex] at e1 e2
    have hjeq : hex.choose = j := Fin.ext (by have := hex.choose_spec; omega)
    rw [hjeq] at e1 e2
    exact e1.symm.trans e2
  · ext η
    simp only [finCyl, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, W]
    constructor
    · intro hη
      refine ⟨fun j ↦ η (i + j.1), fun j hj ↦ hη _ hj, fun x hx ↦ ?_⟩
      obtain ⟨j, rfl⟩ := (mem_intervalFinset_iff i k x).1 hx
      have hex : ∃ j' : Fin k, i + (j : ℤ) = i + (j' : ℤ) := ⟨j, rfl⟩
      dsimp only
      rw [dite_eq_left hex]
      have hjeq : hex.choose = j := Fin.ext (by have := hex.choose_spec; omega)
      rw [hjeq]
    · rintro ⟨w, hw, hη⟩ x hx
      obtain ⟨j, rfl⟩ := (mem_intervalFinset_iff i k x).1 (hsub hx)
      have e := hη (i + j.1) (hsub hx)
      have hex : ∃ j' : Fin k, i + (j : ℤ) = i + (j' : ℤ) := ⟨j, rfl⟩
      rw [dite_eq_left hex] at e
      have hjeq : hex.choose = j := Fin.ext (by have := hex.choose_spec; omega)
      rw [hjeq] at e
      exact e.trans (hw j hx)

private lemma tendsto_probabilityMeasure_of_forall_finCyl {A : Type*} [Finite A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {ι : Type*} {L : Filter ι} [L.IsCountablyGenerated]
    (μs : ι → ProbabilityMeasure (ℤ → A)) (μ : ProbabilityMeasure (ℤ → A))
    (hcyl : ∀ (i : ℤ) (k : ℕ) (w : Fin k → A),
      Tendsto (fun n ↦ (μs n : Measure (ℤ → A))
        {η | ∀ j : Fin k, η (i + j.1) = w j})
        L (𝓝 ((μ : Measure (ℤ → A)) {η | ∀ j : Fin k, η (i + j.1) = w j}))) :
    Tendsto μs L (𝓝 μ) := by
  classical
  refine IsPiSystem.tendsto_probabilityMeasure_of_tendsto_of_mem isPiSystem_finCyl
    (fun s ⟨I, f, hs⟩ ↦ hs ▸ measurableSet_finCyl I f)
    exists_finCyl_subset_isOpen ?_
  rintro s ⟨I, f, rfl⟩
  obtain ⟨i, k, W, hdisj, hunion⟩ := finCyl_eq_biUnion_intervalFinset I f
  let g : (Fin k → A) → Set (ℤ → A) := fun w ↦
    finCyl (intervalFinset i k)
      (fun x ↦ if hx : ∃ j : Fin k, x = i + j.1 then w hx.choose else f x)
  have hg_meas : ∀ w ∈ W, MeasurableSet (g w) := fun _ _ ↦ measurableSet_finCyl _ _
  have hmeas_eq : ∀ ν : ProbabilityMeasure (ℤ → A),
      (ν : Measure (ℤ → A)) (finCyl I f) =
        ∑ w ∈ W, (ν : Measure (ℤ → A)) (g w) := by
    intro ν
    rw [hunion]
    exact measure_biUnion_finset hdisj hg_meas
  have hterm : ∀ w ∈ W, Tendsto (fun n ↦ (μs n : Measure (ℤ → A)) (g w))
      L (𝓝 ((μ : Measure (ℤ → A)) (g w))) := by
    intro w _
    have hset : g w = {η : ℤ → A | ∀ j : Fin k, η (i + j.1) = w j} := by
      ext η
      simp only [g, finCyl, Set.mem_ofPred_eq]
      constructor
      · intro h j
        have hex : ∃ j' : Fin k, i + (j : ℤ) = i + (j' : ℤ) := ⟨j, rfl⟩
        have e := h (i + j.1) ((mem_intervalFinset_iff i k _).2 hex)
        rw [dite_eq_left hex] at e
        have hjeq : hex.choose = j := Fin.ext (by have := hex.choose_spec; omega)
        rwa [hjeq] at e
      · intro h x hx
        obtain ⟨j, rfl⟩ := (mem_intervalFinset_iff i k x).1 hx
        have hex : ∃ j' : Fin k, i + (j : ℤ) = i + (j' : ℤ) := ⟨j, rfl⟩
        rw [dite_eq_left hex]
        have hjeq : hex.choose = j := Fin.ext (by have := hex.choose_spec; omega)
        rw [hjeq]
        exact h j
    rw [hset]
    exact hcyl i k w
  have hsum : Tendsto (fun n ↦ ∑ w ∈ W, (μs n : Measure (ℤ → A)) (g w))
      L (𝓝 (∑ w ∈ W, (μ : Measure (ℤ → A)) (g w))) :=
    tendsto_finsetSum W hterm
  simp_rw [← hmeas_eq] at hsum
  simpa [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.tendsto_coe] using hsum

/-- On `{0, ?, 1}^ℤ`, weak convergence along a countably generated filter is equivalent to
convergence of the probabilities of all contiguous finite cylinders. -/
theorem tendsto_envPM_iff_forall_cyl {ι : Type*} {L : Filter ι} [L.IsCountablyGenerated]
    (μs : ι → ProbabilityMeasure (ℤ → EnvSymbol)) (μ : ProbabilityMeasure (ℤ → EnvSymbol)) :
    Tendsto μs L (𝓝 μ) ↔
      ∀ (i : ℤ) (k : ℕ) (w : Fin k → EnvSymbol),
        Tendsto (fun n ↦ (μs n : Measure (ℤ → EnvSymbol)) (cyl i w))
          L (𝓝 ((μ : Measure (ℤ → EnvSymbol)) (cyl i w))) := by
  refine ⟨fun h i k w ↦ tendsto_measure_of_tendsto_probabilityMeasure_of_isClopen μs μ h
    ⟨isClosed_cyl i w, isOpen_cyl i w⟩, fun hcyl ↦ ?_⟩
  exact tendsto_probabilityMeasure_of_forall_finCyl μs μ hcyl

/-- On `{0, 1}^ℤ`, weak convergence along a countably generated filter is equivalent to
convergence of the probabilities of all contiguous finite cylinders. -/
theorem tendsto_gpcaPM_iff_forall_cyl {ι : Type*} {L : Filter ι} [L.IsCountablyGenerated]
    (μs : ι → ProbabilityMeasure (ℤ → Fin 2)) (μ : ProbabilityMeasure (ℤ → Fin 2)) :
    Tendsto μs L (𝓝 μ) ↔
      ∀ (i : ℤ) (k : ℕ) (w : Fin k → Fin 2),
        Tendsto (fun n ↦ (μs n : Measure (ℤ → Fin 2)) (gpcaCyl i w))
          L (𝓝 ((μ : Measure (ℤ → Fin 2)) (gpcaCyl i w))) := by
  refine ⟨fun h i k w ↦ tendsto_measure_of_tendsto_probabilityMeasure_of_isClopen μs μ h
    ⟨isClosed_gpcaCyl i w, isOpen_gpcaCyl i w⟩, fun hcyl ↦ ?_⟩
  exact tendsto_probabilityMeasure_of_forall_finCyl μs μ hcyl

private lemma envKernel_cyl_eq_prod {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (η : ℤ → EnvSymbol) (i : ℤ) {k : ℕ} (w : Fin k → EnvSymbol) :
    envKernel p q hp hq hpq η (cyl i w) =
      ∏ j : Fin k, ENNReal.ofReal
        (envRule p q (η (nbrPair (i + j.1)).1) (η (nbrPair (i + j.1)).2) (w j)) := by
  rw [cyl_eq_pi, envKernel_apply_pi]
  have heq : (∏ x ∈ intervalFinset i k,
      (envSitePMF p q hp hq hpq (η (nbrPair x).1) (η (nbrPair x).2)).toMeasure
        (if hx : ∃ j : Fin k, x = i + j.1 then {w hx.choose} else Set.univ)) =
      ∏ x ∈ intervalFinset i k,
        if hx : ∃ j : Fin k, x = i + j.1 then
          ENNReal.ofReal (envRule p q (η (nbrPair x).1) (η (nbrPair x).2) (w hx.choose))
        else 1 := by
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    split_ifs with hx
    · rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.of_discrete), envSitePMF_apply]
    · rw [measure_univ]
  rw [heq]
  refine (Finset.prod_bij (fun (j : Fin k) (_ : j ∈ Finset.univ) ↦ i + j.1)
    (fun (j : Fin k) _ ↦ (mem_intervalFinset_iff i k _).2 ⟨j, rfl⟩)
    (fun (j₁ : Fin k) _ (j₂ : Fin k) _ h ↦ Fin.ext (by omega))
    (fun x hx ↦ ?_)
    (fun (j : Fin k) _ ↦ ?_)).symm
  · obtain ⟨j, rfl⟩ := (mem_intervalFinset_iff i k x).1 hx
    exact ⟨j, Finset.mem_univ j, rfl⟩
  · have hex : ∃ j' : Fin k, i + (j.1 : ℤ) = i + (j'.1 : ℤ) := ⟨j, rfl⟩
    change _ = if hx : ∃ j' : Fin k, i + (j.1 : ℤ) = i + (j'.1 : ℤ) then
      ENNReal.ofReal (envRule p q (η (nbrPair (i + j.1)).1) (η (nbrPair (i + j.1)).2)
        (w hx.choose))
      else 1
    rw [dite_eq_left hex]
    have hjeq : hex.choose = j := Fin.ext (by have := hex.choose_spec; omega)
    rw [hjeq]

private lemma gpcaKernel_cyl_eq_prod {p q : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (η : ℤ → Fin 2) (i : ℤ) {k : ℕ} (w : Fin k → Fin 2) :
    gpcaKernel p q hp hp1 hq hq1 η (gpcaCyl i w) =
      ∏ j : Fin k, ENNReal.ofReal
        (gpcaRule p q (η (nbrPair (i + j.1)).1) (η (nbrPair (i + j.1)).2) (w j)) := by
  rw [gpcaCyl_eq_pi, gpcaKernel_apply_pi]
  have heq : (∏ x ∈ intervalFinset i k,
      (gpcaSitePMF p q hp hp1 hq hq1 (η (nbrPair x).1) (η (nbrPair x).2)).toMeasure
        (if hx : ∃ j : Fin k, x = i + j.1 then {w hx.choose} else Set.univ)) =
      ∏ x ∈ intervalFinset i k,
        if hx : ∃ j : Fin k, x = i + j.1 then
          ENNReal.ofReal (gpcaRule p q (η (nbrPair x).1) (η (nbrPair x).2) (w hx.choose))
        else 1 := by
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    split_ifs with hx
    · rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.of_discrete), gpcaSitePMF_apply]
    · rw [measure_univ]
  rw [heq]
  refine (Finset.prod_bij (fun (j : Fin k) (_ : j ∈ Finset.univ) ↦ i + j.1)
    (fun (j : Fin k) _ ↦ (mem_intervalFinset_iff i k _).2 ⟨j, rfl⟩)
    (fun (j₁ : Fin k) _ (j₂ : Fin k) _ h ↦ Fin.ext (by omega))
    (fun x hx ↦ ?_)
    (fun (j : Fin k) _ ↦ ?_)).symm
  · obtain ⟨j, rfl⟩ := (mem_intervalFinset_iff i k x).1 hx
    exact ⟨j, Finset.mem_univ j, rfl⟩
  · have hex : ∃ j' : Fin k, i + (j.1 : ℤ) = i + (j'.1 : ℤ) := ⟨j, rfl⟩
    change _ = if hx : ∃ j' : Fin k, i + (j.1 : ℤ) = i + (j'.1 : ℤ) then
      ENNReal.ofReal (gpcaRule p q (η (nbrPair (i + j.1)).1) (η (nbrPair (i + j.1)).2)
        (w hx.choose))
      else 1
    rw [dite_eq_left hex]
    have hjeq : hex.choose = j := Fin.ext (by have := hex.choose_spec; omega)
    rw [hjeq]

private lemma continuous_finset_prod_local {X M : Type*} [TopologicalSpace X]
    [CommMonoid M] [TopologicalSpace M] [ContinuousMul M] {ι : Type*} (s : Finset ι)
    (f : ι → X → M) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma prod_ofReal_nnreal_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) :
    (∏ i ∈ s, ENNReal.ofReal (f i)) =
      (((∏ i ∈ s, Real.toNNReal (f i) : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ENNReal.coe_mul, ih,
      ENNReal.ofReal_eq_coe_nnreal (hf a)]
    congr 2
    ext
    simp [Real.coe_toNNReal (f a) (hf a)]

private lemma continuous_of_two_coords {A B : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace B] (x₁ x₂ : ℤ) (g : A → A → B) :
    Continuous fun η : ℤ → A ↦ g (η x₁) (η x₂) := by
  rw [continuous_iff_continuousAt]
  intro η₀
  refine (continuousAt_const : ContinuousAt (fun _ ↦ g (η₀ x₁) (η₀ x₂)) η₀).congr ?_
  have h1 : {η : ℤ → A | η x₁ = η₀ x₁} ∈ 𝓝 η₀ :=
    ((isOpen_discrete ({η₀ x₁} : Set A)).preimage
      (continuous_apply x₁ (A := fun _ : ℤ ↦ A))).mem_nhds rfl
  have h2 : {η : ℤ → A | η x₂ = η₀ x₂} ∈ 𝓝 η₀ :=
    ((isOpen_discrete ({η₀ x₂} : Set A)).preimage
      (continuous_apply x₂ (A := fun _ : ℤ ↦ A))).mem_nhds rfl
  filter_upwards [h1, h2] with η hη₁ hη₂
  rw [hη₁, hη₂]

/-- Weak continuity of the one-step pushforward map `μ ↦ Ê_{p,q} μ` on
`ProbabilityMeasure (ℤ → EnvSymbol)`. -/
theorem continuous_envPush {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) :
    Continuous (kernelPush (envKernel p q hp hq hpq)) := by
  rw [continuous_iff_seqContinuous]
  intro μs μ hμ
  rw [tendsto_envPM_iff_forall_cyl]
  intro i k w
  let gFun : (ℤ → EnvSymbol) → ℝ≥0 := fun η ↦
    ∏ j : Fin k, Real.toNNReal
      (envRule p q (η (nbrPair (i + j.1)).1) (η (nbrPair (i + j.1)).2) (w j))
  have hgCont : Continuous gFun :=
    continuous_finset_prod_local Finset.univ
      (fun j (η : ℤ → EnvSymbol) ↦
        Real.toNNReal (envRule p q (η (nbrPair (i + j.1)).1) (η (nbrPair (i + j.1)).2) (w j)))
      fun j _ ↦ continuous_of_two_coords (nbrPair (i + j.1)).1 (nbrPair (i + j.1)).2
        fun a₀ a₁ ↦ Real.toNNReal (envRule p q a₀ a₁ (w j))
  let gMap : C(ℤ → EnvSymbol, ℝ≥0) := ⟨gFun, hgCont⟩
  have hlint : Tendsto (fun n ↦ ∫⁻ η, gMap η ∂(μs n : Measure (ℤ → EnvSymbol)))
      atTop (𝓝 (∫⁻ η, gMap η ∂(μ : Measure (ℤ → EnvSymbol)))) :=
    ((ProbabilityMeasure.continuous_lintegral_continuousMap gMap).tendsto μ).comp hμ
  have heval : ∀ ν : ProbabilityMeasure (ℤ → EnvSymbol),
      (kernelPush (envKernel p q hp hq hpq) ν : Measure (ℤ → EnvSymbol)) (cyl i w) =
        ∫⁻ η, gMap η ∂(ν : Measure (ℤ → EnvSymbol)) := by
    intro ν
    rw [coe_kernelPush, Measure.bind_apply (measurableSet_cyl i w) (Kernel.aemeasurable _)]
    refine lintegral_congr fun η ↦ ?_
    rw [envKernel_cyl_eq_prod hp hq hpq η i w]
    exact prod_ofReal_nnreal_eq Finset.univ _ fun _ ↦ envRule_nonneg hp hq hpq _ _ _
  change Tendsto (fun n ↦ (kernelPush (envKernel p q hp hq hpq) (μs n) :
      Measure (ℤ → EnvSymbol)) (cyl i w))
    atTop (𝓝 ((kernelPush (envKernel p q hp hq hpq) μ : Measure (ℤ → EnvSymbol)) (cyl i w)))
  simpa only [heval] using hlint

/-- Weak continuity of the one-step pushforward map `μ ↦ E_{p,q} μ` on
`ProbabilityMeasure (ℤ → Fin 2)`. -/
theorem continuous_gpcaPush {p q : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    Continuous (kernelPush (gpcaKernel p q hp hp1 hq hq1)) := by
  rw [continuous_iff_seqContinuous]
  intro μs μ hμ
  rw [tendsto_gpcaPM_iff_forall_cyl]
  intro i k w
  let gFun : (ℤ → Fin 2) → ℝ≥0 := fun η ↦
    ∏ j : Fin k, Real.toNNReal
      (gpcaRule p q (η (nbrPair (i + j.1)).1) (η (nbrPair (i + j.1)).2) (w j))
  have hgCont : Continuous gFun :=
    continuous_finset_prod_local Finset.univ
      (fun j (η : ℤ → Fin 2) ↦
        Real.toNNReal (gpcaRule p q (η (nbrPair (i + j.1)).1) (η (nbrPair (i + j.1)).2) (w j)))
      fun j _ ↦ continuous_of_two_coords (nbrPair (i + j.1)).1 (nbrPair (i + j.1)).2
        fun a₀ a₁ ↦ Real.toNNReal (gpcaRule p q a₀ a₁ (w j))
  let gMap : C(ℤ → Fin 2, ℝ≥0) := ⟨gFun, hgCont⟩
  have hlint : Tendsto (fun n ↦ ∫⁻ η, gMap η ∂(μs n : Measure (ℤ → Fin 2)))
      atTop (𝓝 (∫⁻ η, gMap η ∂(μ : Measure (ℤ → Fin 2)))) :=
    ((ProbabilityMeasure.continuous_lintegral_continuousMap gMap).tendsto μ).comp hμ
  have heval : ∀ ν : ProbabilityMeasure (ℤ → Fin 2),
      (kernelPush (gpcaKernel p q hp hp1 hq hq1) ν : Measure (ℤ → Fin 2)) (gpcaCyl i w) =
        ∫⁻ η, gMap η ∂(ν : Measure (ℤ → Fin 2)) := by
    intro ν
    rw [coe_kernelPush, Measure.bind_apply (measurableSet_gpcaCyl i w) (Kernel.aemeasurable _)]
    refine lintegral_congr fun η ↦ ?_
    rw [gpcaKernel_cyl_eq_prod hp hp1 hq hq1 η i w]
    exact prod_ofReal_nnreal_eq Finset.univ _ fun _ ↦ gpcaRule_nonneg hp hp1 hq hq1 _ _ _
  change Tendsto (fun n ↦ (kernelPush (gpcaKernel p q hp hp1 hq hq1) (μs n) :
      Measure (ℤ → Fin 2)) (gpcaCyl i w))
    atTop (𝓝 ((kernelPush (gpcaKernel p q hp hp1 hq hq1) μ : Measure (ℤ → Fin 2)) (gpcaCyl i w)))
  simpa only [heval] using hlint

end DynamicsAndCylinders

end Papers.arxiv_2212_01753
