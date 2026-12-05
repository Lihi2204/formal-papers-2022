module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Vandenbroucque, Ezequiel Ignacio
   Rodríguez Chiacchio, Ewan Munro, "The Houdayer Algorithm: Overview, Extensions, and
   Applications", arXiv:2211.11556 (v1), https://arxiv.org/abs/2211.11556. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_11556.McmcSampling
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi

import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases

/-!
# MCMC Observables and Gaussian Spin-Glass Thermalization

Formalization of empirical running averages, absolute magnetization, energy per spin, edge overlap,
and Gaussian spin-glass thermalization identities (with sign erratum and repair) from Section 6.1
of `arXiv:2211.11556v1`, proved in Lean with standard Lean axioms.

## Main declarations
- `mcmcRunningAvg`, `mcmcRunningAvg_zero`, `mcmcRunningAvg_const`
- `absMagnetization`, `absMagnetization_mem_Icc`, `absMagnetization_eq_one_iff`
- `energyPerSpin`, `edgeOverlap`, `eqEnergyPerSpin`, `eqEdgeOverlap`
- `eqThermalizationLiteral`, `eqThermalizationRepaired`, `erratum_eq16_thermalization_sign`,
  `integral_mul_gaussianReal_zero_one`, `integral_eqThermalizationRepaired_eq_zero`

## Source correspondence
In `numerical_experiments/improved_sampling_mcmc.tex` (Section 6.1,
`arXiv:2211.11556v1`): Eq. (15) `\label{equation:mcmc_approximation}` (`mcmcRunningAvg`),
`absMagnetization`, `energyPerSpin`, `edgeOverlap`, and Eq. (16)
`\label{equation:thermalization_equation}` (`eqThermalizationLiteral`, `eqThermalizationRepaired`,
`erratum_eq16_thermalization_sign`, `integral_eqThermalizationRepaired_eq_zero`).

## Formalization notes
In `numerical_experiments/improved_sampling_mcmc.tex` (`\label{equation:thermalization_equation}`,
`arXiv:2211.11556v1`), the spin-glass thermalization discrepancy is printed with a `-` sign
between $\overline{\mathcal{H}_n}/|V|$ and
$\beta \frac{|E|}{|V|} (1 - \overline{q^{\mathrm{edge}}_n})$.
Because $\mathcal{H}(\sigma) = -\sum_{(i,j)\in E} J_{ij} \sigma_i \sigma_j$ carries a leading minus
sign (`\label{equation:problem_statement}`), the literal equilibrium expression is strictly negative
pointwise and in Gaussian expectation on `completeGraph (Fin 2)` at $\beta = 1$
(`erratum_eq16_thermalization_sign`), whereas the `+` sign (`eqThermalizationRepaired`, matching
Katzgraber–Palassini–Young) has zero Gaussian expectation for all $\beta \in \mathbb{R}$
(`integral_eqThermalizationRepaired_eq_zero`).
-/

public section

namespace Papers.arxiv_2211_11556

open Finset SimpleGraph MeasureTheory ProbabilityTheory
open scoped NNReal

/-! ### Observables and Gaussian spin-glass thermalization (erratum and repair) -/

section ObservablesAndThermalization

variable {V : Type*} [Fintype V]

/-- Empirical running average $\overline{f_n} = \frac{1}{n} \sum_{t=0}^{n-1} f(\omega^{(t)})$. -/
noncomputable def mcmcRunningAvg {X : Type*} (f : X → ℝ) (traj : ℕ → X) (n : ℕ) : ℝ :=
  (∑ t ∈ Finset.range n, f (traj t)) / (n : ℝ)
/-- Definitional unfolding of `mcmcRunningAvg`. -/
theorem mcmcRunningAvg_def {X : Type*} (f : X → ℝ) (traj : ℕ → X) (n : ℕ) :
    mcmcRunningAvg f traj n = (∑ t ∈ Finset.range n, f (traj t)) / (n : ℝ) := by rfl
/-- Running average at step $0$ vanishes. -/
@[simp, grind =] theorem mcmcRunningAvg_zero {X : Type*} (f : X → ℝ) (traj : ℕ → X) :
    mcmcRunningAvg f traj 0 = 0 := by simp [mcmcRunningAvg_def]
/-- Running average of a constant observable equals the constant for `n ≠ 0`. -/
theorem mcmcRunningAvg_const {X : Type*} (c : ℝ) (traj : ℕ → X) {n : ℕ} (hn : n ≠ 0) :
    mcmcRunningAvg (fun _ ↦ c) traj n = c := by
  rw [mcmcRunningAvg_def, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_div_cancel_left₀ c (Nat.cast_ne_zero.mpr hn)]

/-- Absolute magnetization $m(\omega) = \bigl|\sum_{i \in V} \sigma_i\bigr| / |V|$. -/
noncomputable def absMagnetization (ω : V → Bool) : ℝ :=
  |∑ i : V, spinReal ω i| / (Fintype.card V : ℝ)
/-- Definitional unfolding of `absMagnetization`. -/
theorem absMagnetization_def (ω : V → Bool) :
    absMagnetization ω = |∑ i : V, spinReal ω i| / (Fintype.card V : ℝ) := by rfl
/-- `absMagnetization ω` always lies in `[0, 1]`. -/
theorem absMagnetization_mem_Icc (ω : V → Bool) : absMagnetization ω ∈ Set.Icc 0 1 := by
  rw [absMagnetization_def]; refine ⟨div_nonneg (abs_nonneg _) (Nat.cast_nonneg _), ?_⟩
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · rw [h0, Nat.cast_zero, div_zero]; exact zero_le_one
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]
    have habs : ∀ i : V, |spinReal ω i| = 1 := fun i ↦ by cases h : ω i <;> simp [h]
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp_rw [habs]; simp)
/-- On a nonempty vertex set, `absMagnetization ω = 1` iff all spins are aligned. -/
theorem absMagnetization_eq_one_iff [Nonempty V] (ω : V → Bool) :
    absMagnetization ω = 1 ↔ (∀ i, ω i = true) ∨ (∀ i, ω i = false) := by
  have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  rw [absMagnetization_def, div_eq_one_iff_eq hpos.ne', abs_eq hpos.le]
  refine ⟨fun h ↦ ?_, fun h ↦ by
    rcases h with ht | hf <;> [ (left; simp [ht]); (right; simp [hf]) ]⟩
  rcases h with hsum | hsum
  · left; intro i
    have h0 : ∑ j : V, (1 - spinReal ω j) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hsum,
        sub_self]
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by cases h : ω j <;> simp [h]).mp h0 i
      (Finset.mem_univ i)
    cases h : ω i <;> simp_all
  · right; intro i
    have h0 : ∑ j : V, (1 + spinReal ω j) = 0 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hsum,
        add_neg_cancel]
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by cases h : ω j <;> simp [h]).mp h0 i
      (Finset.mem_univ i)
    cases h : ω i <;> simp_all

/-- Energy per spin $\mathcal{H}^{\mathrm{ps}}(\omega) = \mathcal{H}(\sigma(\omega)) / |V|$. -/
noncomputable def energyPerSpin (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ)
    (ω : V → Bool) : ℝ := graphHamiltonian G J h (spinReal ω) / (Fintype.card V : ℝ)
/-- Definitional unfolding of `energyPerSpin`. -/
theorem energyPerSpin_def (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (ω : V → Bool) :
    energyPerSpin G J h ω = graphHamiltonian G J h (spinReal ω) / (Fintype.card V : ℝ) := by rfl

/-- Edge overlap $q^{\mathrm{edge}}(p) = \frac{1}{|E|} \sum_{e \in E(G)} \sigma_e^{(1)}
\sigma_e^{(2)}$. -/
noncomputable def edgeOverlap (G : SimpleGraph V) (p : (V → Bool) × (V → Bool)) : ℝ :=
  let _ := Classical.decRel G.Adj
  (∑ e ∈ G.edgeFinset, edgeSpinProd (spinReal p.1) e * edgeSpinProd (spinReal p.2) e) /
    (G.edgeFinset.card : ℝ)
/-- Definitional unfolding of `edgeOverlap`. -/
theorem edgeOverlap_def (G : SimpleGraph V) [Fintype G.edgeSet]
    (p : (V → Bool) × (V → Bool)) : edgeOverlap G p =
      (∑ e ∈ G.edgeFinset, edgeSpinProd (spinReal p.1) e * edgeSpinProd (spinReal p.2) e) /
        (G.edgeFinset.card : ℝ) := by
  dsimp only [edgeOverlap]
  exact congrArg (fun ef : Finset (Sym2 V) ↦
    (∑ e ∈ ef, edgeSpinProd (spinReal p.1) e * edgeSpinProd (spinReal p.2) e) / (ef.card : ℝ))
    (congrArg (@SimpleGraph.edgeFinset V G) (Subsingleton.elim _ _))

/-- Equilibrium Boltzmann expectation of `energyPerSpin`. -/
noncomputable def eqEnergyPerSpin (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (β : ℝ) : ℝ :=
  let _ := Classical.decEq V; ∑ ω : V → Bool, boltzmannDist G J h β ω * energyPerSpin G J h ω
/-- Definitional unfolding of `eqEnergyPerSpin`. -/
theorem eqEnergyPerSpin_def [DecidableEq V] (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ)
    (β : ℝ) : eqEnergyPerSpin G J h β =
      ∑ ω : V → Bool, boltzmannDist G J h β ω * energyPerSpin G J h ω := by
  dsimp only [eqEnergyPerSpin]
  exact congrArg (fun inst ↦ @Finset.sum (V → Bool) ℝ _ (@Finset.univ _ inst) _)
    (Subsingleton.elim _ _)

/-- Equilibrium pair-Boltzmann expectation of `edgeOverlap`. -/
noncomputable def eqEdgeOverlap (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (β : ℝ) : ℝ :=
  let _ := Classical.decEq V
  ∑ p : (V → Bool) × (V → Bool), pairBoltzmannDist G J h β p * edgeOverlap G p
/-- Definitional unfolding of `eqEdgeOverlap`. -/
theorem eqEdgeOverlap_def [DecidableEq V] (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ)
    (β : ℝ) : eqEdgeOverlap G J h β =
      ∑ p : (V → Bool) × (V → Bool), pairBoltzmannDist G J h β p * edgeOverlap G p := by
  dsimp only [eqEdgeOverlap]
  exact congrArg (fun inst ↦ @Finset.sum ((V → Bool) × (V → Bool)) ℝ _ (@Finset.univ _ inst) _)
    (Subsingleton.elim _ _)

/-- Literal equilibrium thermalization expression with `-`. -/
noncomputable def eqThermalizationLiteral (G : SimpleGraph V) (J : Sym2 V → ℝ) (β : ℝ) : ℝ :=
  let _ := Classical.decRel G.Adj
  eqEnergyPerSpin G J 0 β -
    β * ((G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) * (1 - eqEdgeOverlap G J 0 β)
/-- Definitional unfolding of `eqThermalizationLiteral`. -/
theorem eqThermalizationLiteral_def (G : SimpleGraph V) [Fintype G.edgeSet] (J : Sym2 V → ℝ)
    (β : ℝ) : eqThermalizationLiteral G J β = eqEnergyPerSpin G J 0 β -
      β * ((G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) * (1 - eqEdgeOverlap G J 0 β) := by
  dsimp only [eqThermalizationLiteral]
  exact congrArg (fun ef : Finset (Sym2 V) ↦ _ - β * ((ef.card : ℝ) / _) * _)
    (congrArg (@SimpleGraph.edgeFinset V G) (Subsingleton.elim _ _))

/-- Repaired Katzgraber–Palassini–Young equilibrium thermalization expression with `+`. -/
noncomputable def eqThermalizationRepaired (G : SimpleGraph V) (J : Sym2 V → ℝ) (β : ℝ) : ℝ :=
  let _ := Classical.decRel G.Adj
  eqEnergyPerSpin G J 0 β +
    β * ((G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) * (1 - eqEdgeOverlap G J 0 β)
/-- Definitional unfolding of `eqThermalizationRepaired`. -/
theorem eqThermalizationRepaired_def (G : SimpleGraph V) [Fintype G.edgeSet] (J : Sym2 V → ℝ)
    (β : ℝ) : eqThermalizationRepaired G J β = eqEnergyPerSpin G J 0 β +
      β * ((G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) * (1 - eqEdgeOverlap G J 0 β) := by
  dsimp only [eqThermalizationRepaired]
  exact congrArg (fun ef : Finset (Sym2 V) ↦ _ + β * ((ef.card : ℝ) / _) * _)
    (congrArg (@SimpleGraph.edgeFinset V G) (Subsingleton.elim _ _))

private noncomputable def edgeSpinExpect [DecidableEq V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (β : ℝ) (e : Sym2 V) : ℝ :=
  ∑ ω : V → Bool, boltzmannDist G J 0 β ω * edgeSpinProd (spinReal ω) e
omit [Fintype V] in
private lemma edgeSpinProd_spinReal_sq (ω : V → Bool) (e : Sym2 V) :
    (edgeSpinProd (spinReal ω) e) ^ 2 = 1 := by
  induction e using Sym2.ind with
  | _ i j => simp only [edgeSpinProd_mk, spinReal_apply]; cases ω i <;> cases ω j <;> simp
private lemma abs_edgeSpinExpect_le_one [DecidableEq V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (β : ℝ) (e : Sym2 V) : |edgeSpinExpect G J β e| ≤ 1 := by
  have habs : ∀ ω : V → Bool, |edgeSpinProd (spinReal ω) e| = 1 := fun ω ↦ by
    induction e using Sym2.ind with
    | _ i j => simp only [edgeSpinProd_mk, spinReal_apply]; cases ω i <;> cases ω j <;> norm_num
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ((Finset.sum_congr rfl fun ω _ ↦ ?_).trans
    (sum_boltzmannDist_eq_one G J 0 β))
  rw [abs_mul, abs_of_nonneg (boltzmannDist_nonneg G J 0 β ω), habs ω, mul_one]
private lemma eqEnergyPerSpin_zero_eq [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (J : Sym2 V → ℝ) (β : ℝ) : eqEnergyPerSpin G J 0 β =
      -(∑ e ∈ G.edgeFinset, J e * edgeSpinExpect G J β e) / (Fintype.card V : ℝ) := by
  rw [eqEnergyPerSpin_def]; simp_rw [energyPerSpin_def, mul_div_assoc', ← Finset.sum_div,
    graphHamiltonian_def, graphHamiltonianLin_zero_field, add_zero, graphHamiltonianQuad_def,
    mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]; congr 2; refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [edgeSpinExpect, Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ ↦ by ring
private lemma eqEdgeOverlap_zero_eq [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (J : Sym2 V → ℝ) (β : ℝ) : eqEdgeOverlap G J 0 β =
      (∑ e ∈ G.edgeFinset, (edgeSpinExpect G J β e) ^ 2) / (G.edgeFinset.card : ℝ) := by
  rw [eqEdgeOverlap_def]
  simp_rw [edgeOverlap_def, mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]; congr 1; refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp_rw [pairBoltzmannDist_def, mul_mul_mul_comm, Fintype.sum_prod_type, ← Finset.sum_mul_sum,
    ← sq, edgeSpinExpect]

/-- Sign-erratum counterexample on `completeGraph (Fin 2)` at $\beta = 1$: for every coupling
assignment `J`, `eqThermalizationLiteral` is strictly negative, and its expectation under a
standard Gaussian bond `gaussianReal 0 1` is strictly negative (hence nonzero). -/
theorem erratum_eq16_thermalization_sign :
    let G : SimpleGraph (Fin 2) := completeGraph (Fin 2)
    (∀ J : Sym2 (Fin 2) → ℝ, eqThermalizationLiteral G J 1 < 0) ∧
      ∫ x, eqThermalizationLiteral G (fun _ ↦ x) 1 ∂gaussianReal 0 1 < 0 := by
  classical
  intro G
  have hedge : G.edgeFinset = {s(0, 1)} := by decide
  have hformula : ∀ J : Sym2 (Fin 2) → ℝ, eqThermalizationLiteral G J 1 =
      -(J s(0, 1) * ((Real.exp (J s(0, 1)) - Real.exp (-J s(0, 1))) /
        (Real.exp (J s(0, 1)) + Real.exp (-J s(0, 1))))) / 2 -
        2 / (Real.exp (J s(0, 1)) + Real.exp (-J s(0, 1))) ^ 2 := fun J ↦ by
    set x := J s(0, 1)
    have hexp_eval : edgeSpinExpect G J 1 s(0, 1) =
        (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)) := by
      have huniv : (Finset.univ : Finset (Fin 2 → Bool)) =
          {![true, true], ![true, false], ![false, true], ![false, false]} := by
        ext ω; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        rcases h0 : ω 0 <;> rcases h1 : ω 1
        · right; right; right; ext i; fin_cases i <;> simp [h0, h1]
        · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
        · right; left; ext i; fin_cases i <;> simp [h0, h1]
        · left; ext i; fin_cases i <;> simp [h0, h1]
      have hH : ∀ b0 b1, graphHamiltonian G J 0 (spinReal ![b0, b1]) =
          -x * (ProbabilityTheory.isingSpin b0 * ProbabilityTheory.isingSpin b1) := fun b0 b1 ↦ by
        rw [graphHamiltonian_def, graphHamiltonianLin_zero_field, add_zero,
          graphHamiltonianQuad_def, hedge, Finset.sum_singleton, edgeSpinProd_mk]
        simp [spinReal_apply, x]
      dsimp only [edgeSpinExpect]
      simp_rw [boltzmannDist_def, div_mul_eq_mul_div, ← Finset.sum_div, partitionFunction_def,
        huniv]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [boltzmannWeight_def, hH, edgeSpinProd_mk, spinReal_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, ProbabilityTheory.isingSpin_true, ProbabilityTheory.isingSpin_false]
      have hpos : 0 < Real.exp x + Real.exp (-x) := by positivity
      have h1 : -1 * (-x * (1 * 1)) = x := by ring
      have h2 : -1 * (-x * (1 * -1)) = -x := by ring
      have h3 : -1 * (-x * (-1 * 1)) = -x := by ring
      have h4 : -1 * (-x * (-1 * -1)) = x := by ring
      rw [h1, h2, h3, h4]; field_simp [hpos.ne']; ring
    rw [eqThermalizationLiteral_def, eqEnergyPerSpin_zero_eq, eqEdgeOverlap_zero_eq]
    simp only [hedge, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, hexp_eval,
      Fintype.card_fin, Nat.cast_ofNat]
    have hpos : 0 < Real.exp x + Real.exp (-x) := by positivity
    have hprod : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    field_simp [hpos.ne']; nlinarith [hprod]
  have hneg : ∀ J : Sym2 (Fin 2) → ℝ, eqThermalizationLiteral G J 1 < 0 := fun J ↦ by
    rw [hformula J]; set x := J s(0, 1)
    have hpos : 0 < Real.exp x + Real.exp (-x) := by positivity
    have hnum : 0 ≤ x * (Real.exp x - Real.exp (-x)) := by
      rcases le_or_gt 0 x with hx | hx
      · exact mul_nonneg hx (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
      · exact mul_nonneg_of_nonpos_of_nonpos hx.le
          (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith)))
    have hq : 0 ≤ x * ((Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x))) := by
      rw [← mul_div_assoc]; exact div_nonneg hnum hpos.le
    have hterm2 : 0 < 2 / (Real.exp x + Real.exp (-x)) ^ 2 := by positivity
    linarith
  refine ⟨hneg, ?_⟩
  let g : ℝ → ℝ := fun x ↦ -eqThermalizationLiteral G (fun _ ↦ x) 1
  have hg_pos : ∀ x, 0 < g x := fun x ↦ neg_pos.mpr (hneg _)
  have hg_cont : Continuous g := by
    have heq : g = fun x ↦ (x * ((Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)))) / 2 +
        2 / (Real.exp x + Real.exp (-x)) ^ 2 := funext fun x ↦ by dsimp [g]; rw [hformula]; ring
    rw [heq]; fun_prop (disch := intro x; positivity)
  have hg_int : Integrable g (gaussianReal 0 1) := by
    have hid : Integrable (fun x : ℝ ↦ |x| + 2) (gaussianReal 0 1) :=
      ((ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl).norm.add (integrable_const 2)
    refine hid.mono' hg_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (hg_pos x)]; dsimp only [g]; rw [hformula]
    have hden : 0 < Real.exp x + Real.exp (-x) := by positivity
    have hprod : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hsum2 : 2 ≤ Real.exp x + Real.exp (-x) := by
      nlinarith [sq_nonneg (Real.exp x - Real.exp (-x)), Real.exp_pos x, Real.exp_pos (-x)]
    have hrat : |(Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x))| ≤ 1 := by
      rw [abs_div, abs_of_pos hden, div_le_one hden]
      exact (abs_sub _ _).trans_eq
        (by rw [abs_of_pos (Real.exp_pos x), abs_of_pos (Real.exp_pos (-x))])
    have hb1 : x * ((Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x))) ≤ |x| :=
      (le_abs_self _).trans ((abs_mul _ _).trans_le
        ((mul_le_mul_of_nonneg_left hrat (abs_nonneg x)).trans_eq (mul_one _)))
    have hb2 : 2 / (Real.exp x + Real.exp (-x)) ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos hden)]; nlinarith
    linarith [abs_nonneg x]
  have hint_pos : 0 < ∫ x, g x ∂gaussianReal 0 1 := by
    have hsupp : Function.support g = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun x ↦ (hg_pos x).ne'
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun x ↦ (hg_pos x).le) hg_int, hsupp, measure_univ]
    exact zero_lt_one
  dsimp only [g] at hint_pos; rw [integral_neg] at hint_pos; linarith

/-- Standard Gaussian integration by parts (Stein's identity) for bounded differentiable functions
with bounded derivative. -/
theorem integral_mul_gaussianReal_zero_one {f f' : ℝ → ℝ} {C C' : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hbdd : ∀ x, |f x| ≤ C) (hbdd' : ∀ x, |f' x| ≤ C') :
    ∫ x, x * f x ∂gaussianReal 0 1 = ∫ x, f' x ∂gaussianReal 0 1 := by
  let φ : ℝ → ℝ := ProbabilityTheory.gaussianPDFReal 0 1
  let φ' : ℝ → ℝ := fun x ↦ -x * φ x
  have hφ : ∀ x, HasDerivAt φ (φ' x) x := fun x ↦ by
    simpa [φ, φ', div_one, sub_zero, neg_mul] using
      TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (hf x).continuousAt
  have hf'_meas : Measurable f' := (funext fun x ↦ (hf x).deriv.symm) ▸ measurable_deriv f
  have hφ_int : Integrable φ := ProbabilityTheory.integrable_gaussianPDFReal 0 1
  have h1 : Integrable (f * φ') := by
    have hid_g : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
      (ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl
    refine (((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (by norm_num : (1 : ℝ≥0) ≠ 0)).mp hid_g).norm.const_mul |C|).mono'
      (hf_cont.aestronglyMeasurable.mul (continuous_neg.comp continuous_id |>.mul (by
        rw [show φ = _ from funext TauCeti.Probability.gaussianPDFReal_zero_one]
        fun_prop)).aestronglyMeasurable) (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.mul_apply, φ', φ, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_neg]
    rw [mul_comm |x|]
    exact mul_le_mul_of_nonneg_right ((hbdd x).trans (le_abs_self C))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have h2 : Integrable (f' * φ) := (hφ_int.norm.const_mul |C'|).mono'
    (hf'_meas.aestronglyMeasurable.mul hφ_int.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ by
      simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right ((hbdd' x).trans (le_abs_self C')) (abs_nonneg _))
  have h3 : Integrable (f * φ) := (hφ_int.norm.const_mul |C|).mono'
    (hf_cont.aestronglyMeasurable.mul hφ_int.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ by
      simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right ((hbdd x).trans (le_abs_self C)) (abs_nonneg _))
  have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ ↦ hf x) (fun x _ ↦ hφ x) h1 h2 h3
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0),
    ProbabilityTheory.integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  simp only [smul_eq_mul, φ'] at hibp ⊢
  have hlhs : (∫ x, f x * (-x * φ x)) = -∫ x, φ x * (x * f x) := by
    rw [← integral_neg]; congr 1; ext x; ring
  have hrhs : (∫ x, f' x * φ x) = ∫ x, φ x * f' x := by congr 1; ext x; ring
  linarith

private lemma hasDerivAt_edgeSpinExpect [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (J : Sym2 V → ℝ) (β : ℝ) {e : Sym2 V} (he : e ∈ G.edgeFinset) (x : ℝ) :
    HasDerivAt (fun t ↦ edgeSpinExpect G (Function.update J e t) β e)
      (β * (1 - (edgeSpinExpect G (Function.update J e x) β e) ^ 2)) x := by
  let s : (V → Bool) → ℝ := fun ω ↦ edgeSpinProd (spinReal ω) e
  let rem : (V → Bool) → ℝ := fun ω ↦
    ∑ e' ∈ G.edgeFinset.erase e, J e' * edgeSpinProd (spinReal ω) e'
  let w : ℝ → (V → Bool) → ℝ := fun t ω ↦ Real.exp (β * s ω * t + β * rem ω)
  have hw_eq : ∀ t ω, boltzmannWeight G (Function.update J e t) 0 β ω = w t ω := fun t ω ↦ by
    rw [boltzmannWeight_def, graphHamiltonian_def, graphHamiltonianLin_zero_field, add_zero,
      graphHamiltonianQuad_def, ← Finset.add_sum_erase G.edgeFinset _ he, Function.update_self,
      Finset.sum_congr rfl fun e' he' ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase he')]]
    dsimp only [w, s]; congr 1; ring
  have hw_deriv : ∀ ω, HasDerivAt (fun t ↦ w t ω) (β * s ω * w x ω) x := fun ω ↦ by
    simpa [w, mul_comm (Real.exp _)] using
      (((hasDerivAt_id x).const_mul (β * s ω)).add_const (β * rem ω)).exp
  have hN : HasDerivAt (fun t ↦ ∑ ω, w t ω * s ω) (β * ∑ ω, w x ω) x := by
    have hsum := HasDerivAt.fun_sum fun ω (_ : ω ∈ Finset.univ) ↦ (hw_deriv ω).mul_const (s ω)
    have hsimp : (∑ ω, β * s ω * w x ω * s ω) = β * ∑ ω, w x ω := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
      calc β * s ω * w x ω * s ω = β * w x ω * s ω ^ 2 := by ring
        _ = β * w x ω := by rw [edgeSpinProd_spinReal_sq ω e, mul_one]
    rwa [hsimp] at hsum
  have hZ : HasDerivAt (fun t ↦ ∑ ω, w t ω) (β * ∑ ω, w x ω * s ω) x := by
    have hsum := HasDerivAt.fun_sum fun ω (_ : ω ∈ Finset.univ) ↦ hw_deriv ω
    have hsimp : (∑ ω, β * s ω * w x ω) = β * ∑ ω, w x ω * s ω := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ ↦ by ring
    rwa [hsimp] at hsum
  have hZ_ne : (∑ ω, w x ω) ≠ 0 := by
    have hpos := partitionFunction_pos G (Function.update J e x) 0 β
    rw [partitionFunction_def] at hpos; simp_rw [hw_eq x] at hpos; exact hpos.ne'
  have hfun : (fun t ↦ edgeSpinExpect G (Function.update J e t) β e) =
      fun t ↦ (∑ ω, w t ω * s ω) / ∑ ω, w t ω := funext fun t ↦ by
    dsimp only [edgeSpinExpect, s]
    simp_rw [boltzmannDist_def, div_mul_eq_mul_div, ← Finset.sum_div, partitionFunction_def, hw_eq]
  rw [hfun, congrFun hfun x]; exact (hN.div hZ hZ_ne).congr_deriv (by field_simp [hZ_ne])

/-- **Repaired Gaussian spin-glass thermalization identity**: for every finite simple graph `G`
and every inverse temperature $\beta \in \mathbb{R}$, the expectation of `eqThermalizationRepaired`
under independent standard Gaussian couplings `Measure.pi (fun _ : Sym2 V ↦ gaussianReal 0 1)`
vanishes identically. -/
theorem integral_eqThermalizationRepaired_eq_zero (G : SimpleGraph V) (β : ℝ) :
    ∫ J : Sym2 V → ℝ, eqThermalizationRepaired G J β
      ∂(Measure.pi fun _ : Sym2 V ↦ gaussianReal 0 1) = 0 := by
  classical
  set μ : Measure (Sym2 V → ℝ) := Measure.pi fun _ : Sym2 V ↦ gaussianReal 0 1
  by_cases hE : G.edgeFinset.Nonempty
  · have hcardE : (G.edgeFinset.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hE).ne'
    have hdecomp : ∀ J, eqThermalizationRepaired G J β =
        (∑ e ∈ G.edgeFinset, (-J e * edgeSpinExpect G J β e +
          β * (1 - (edgeSpinExpect G J β e) ^ 2))) / (Fintype.card V : ℝ) := fun J ↦ by
      rw [eqThermalizationRepaired_def, eqEnergyPerSpin_zero_eq, eqEdgeOverlap_zero_eq]
      have h1 : (G.edgeFinset.card : ℝ) *
          (1 - (∑ e ∈ G.edgeFinset, (edgeSpinExpect G J β e) ^ 2) / (G.edgeFinset.card : ℝ)) =
          ∑ e ∈ G.edgeFinset, (1 - (edgeSpinExpect G J β e) ^ 2) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, mul_sub, mul_one,
          mul_div_cancel₀ _ hcardE]
      calc -(∑ e ∈ G.edgeFinset, J e * edgeSpinExpect G J β e) / (Fintype.card V : ℝ) +
            β * ((G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) *
              (1 - (∑ e ∈ G.edgeFinset, (edgeSpinExpect G J β e) ^ 2) / (G.edgeFinset.card : ℝ))
          = (-(∑ e ∈ G.edgeFinset, J e * edgeSpinExpect G J β e) + β * ((G.edgeFinset.card : ℝ) *
              (1 - (∑ e ∈ G.edgeFinset, (edgeSpinExpect G J β e) ^ 2) /
                (G.edgeFinset.card : ℝ)))) / (Fintype.card V : ℝ) := by ring
        _ = _ := by rw [h1, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
                    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have he_cont : ∀ e : Sym2 V, Continuous (fun J : Sym2 V → ℝ ↦ edgeSpinExpect G J β e) :=
      fun e ↦ by
        have hEq : (fun J ↦ edgeSpinExpect G J β e) = fun J : Sym2 V → ℝ ↦
            ∑ ω : V → Bool, (Real.exp (-β * -(∑ e' ∈ G.edgeFinset,
              J e' * edgeSpinProd (spinReal ω) e')) /
              ∑ η : V → Bool, Real.exp (-β * -(∑ e' ∈ G.edgeFinset,
                J e' * edgeSpinProd (spinReal η) e'))) * edgeSpinProd (spinReal ω) e := by
          ext J; dsimp only [edgeSpinExpect]; simp_rw [boltzmannDist_def, partitionFunction_def,
            boltzmannWeight_def, graphHamiltonian_def, graphHamiltonianLin_zero_field, add_zero,
            graphHamiltonianQuad_def]
        rw [hEq]; fun_prop (disch := intro J; exact (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _)
          Finset.univ_nonempty).ne')
    have hint1 : ∀ e ∈ G.edgeFinset,
        Integrable (fun J : Sym2 V → ℝ ↦ J e * edgeSpinExpect G J β e) μ := fun e _ ↦ by
      have hid : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
        (ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl
      have heval : Integrable (fun J : Sym2 V → ℝ ↦ J e) μ :=
        (MeasureTheory.measurePreserving_eval (fun _ : Sym2 V ↦ gaussianReal 0 1) e).integrable_comp
          hid.aestronglyMeasurable |>.mpr hid
      refine heval.norm.mono' (by have := he_cont e; fun_prop) (Filter.Eventually.of_forall
        fun J ↦ ?_)
      simp only [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_edgeSpinExpect_le_one G J β e)
    have hint2 : ∀ e ∈ G.edgeFinset,
        Integrable (fun J : Sym2 V → ℝ ↦ β * (1 - (edgeSpinExpect G J β e) ^ 2)) μ := fun e _ ↦ by
      refine (integrable_const |β|).mono' (by have := he_cont e; fun_prop)
        (Filter.Eventually.of_forall fun J ↦ ?_)
      have hb := abs_edgeSpinExpect_le_one G J β e
      have hle1 : (edgeSpinExpect G J β e) ^ 2 ≤ 1 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hle1)]
      exact mul_le_of_le_one_right (abs_nonneg β) (sub_le_self 1 (sq_nonneg _))
    have hedge_zero : ∀ e ∈ G.edgeFinset,
        ∫ J, (-J e * edgeSpinExpect G J β e + β * (1 - (edgeSpinExpect G J β e) ^ 2)) ∂μ = 0 := by
      intro e he
      have hmp := TauCeti.measurePreserving_update_prod_pi (fun _ : Sym2 V ↦ gaussianReal 0 1) e
      have hresamp : ∀ (g : (Sym2 V → ℝ) → ℝ), Continuous g → Integrable g μ →
          ∫ J, g J ∂μ = ∫ J, (∫ x, g (Function.update J e x) ∂gaussianReal 0 1) ∂μ := by
        intro g hg_cont hg_int
        have hmeas : AEStronglyMeasurable g
            (Measure.map (fun q : (Sym2 V → ℝ) × ℝ ↦ Function.update q.1 e q.2)
              (μ.prod (gaussianReal 0 1))) := by rw [hmp.map_eq]; exact hg_cont.aestronglyMeasurable
        conv_lhs =>
          dsimp only [μ]; rw [← hmp.map_eq, MeasureTheory.integral_map hmp.measurable.aemeasurable
            hmeas]
        exact MeasureTheory.integral_prod (fun q ↦ g (Function.update q.1 e q.2))
          ((hmp.integrable_comp hg_cont.aestronglyMeasurable).mpr hg_int)
      have hibp_coord : ∫ J, J e * edgeSpinExpect G J β e ∂μ =
          ∫ J, β * (1 - (edgeSpinExpect G J β e) ^ 2) ∂μ := by
        rw [hresamp (fun J ↦ J e * edgeSpinExpect G J β e) (by have := he_cont e; fun_prop)
            (hint1 e he),
          hresamp (fun J ↦ β * (1 - (edgeSpinExpect G J β e) ^ 2)) (by have := he_cont e; fun_prop)
            (hint2 e he)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun J ↦ ?_)
        simp_rw [Function.update_self]
        refine integral_mul_gaussianReal_zero_one (C' := |β|)
          (fun x ↦ hasDerivAt_edgeSpinExpect G J β he x)
          (fun x ↦ abs_edgeSpinExpect_le_one G _ β e) (fun x ↦ ?_)
        have hb := abs_edgeSpinExpect_le_one G (Function.update J e x) β e
        have hle1 : (edgeSpinExpect G (Function.update J e x) β e) ^ 2 ≤ 1 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hle1)]
        exact mul_le_of_le_one_right (abs_nonneg β) (sub_le_self 1 (sq_nonneg _))
      have hsub := integral_add (hint1 e he).neg (hint2 e he)
      simp only [Pi.neg_apply, neg_mul] at hsub ⊢
      rw [hsub, integral_neg, hibp_coord, neg_add_cancel]
    simp_rw [hdecomp]
    rw [integral_div, MeasureTheory.integral_finsetSum G.edgeFinset
      (f := fun e J ↦ -J e * edgeSpinExpect G J β e + β * (1 - (edgeSpinExpect G J β e) ^ 2))
      fun e he ↦ ((hint1 e he).neg.add (hint2 e he)).congr
        (Filter.Eventually.of_forall fun J ↦ by simp only [Pi.add_apply, Pi.neg_apply]; ring),
      Finset.sum_eq_zero hedge_zero, zero_div]
  · rw [Finset.not_nonempty_iff_eq_empty] at hE
    have hzero : ∀ J : Sym2 V → ℝ, eqThermalizationRepaired G J β = 0 := fun J ↦ by
      rw [eqThermalizationRepaired_def, eqEnergyPerSpin_zero_eq, hE, Finset.sum_empty,
        Finset.card_empty, Nat.cast_zero, zero_div, mul_zero, zero_mul, neg_zero, zero_div,
        add_zero]
    simp_rw [hzero, integral_zero]

end ObservablesAndThermalization

end Papers.arxiv_2211_11556
