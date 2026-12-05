module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro Gallo, Caio Pena, "Critical
   Parameter of the Frog Model on Homogeneous Trees with Geometric Lifetime", arXiv:2206.13695,
   https://arxiv.org/abs/2206.13695, DOI: https://doi.org/10.1007/s10955-022-03049-4. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2206_13695.ExplicitBounds

import PaperLib.Probability.Independence.BorelCantelli
import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.UniformOn
import TauCeti.Probability.Distributions.Uniform.Finite
import TauCeti.Probability.Process.PathLaw.Filtration

/-!
# Two-Type Galton–Watson Branching Process Domination

This module formalizes Subsection 2.1 of Sandro Gallo and Caio Pena,
*Critical Parameter of the Frog Model on Homogeneous Trees with Geometric Lifetime*
(`arXiv:2206.13695`):

1. **Offspring laws and first-moment matrix**: Type 1 and Type 2 offspring distributions
   $p_1(i, j)$ and $p_2(i, j)$ (`\eqref{eq:type1TT}`), first-moment matrix $M$, spectral radius
   $\rho_M = \frac{(\sqrt{4d^2+4d-3}+2d+1)p}{2(d+1)}$, and positive right Perron eigenvector
   $v = (2, \sqrt{4d^2+4d-3}-2d+1)^T$.
2. **Criticality threshold equivalence**: $\rho_M \le 1 \iff p \le \mathrm{theoremLowerBound}\,d$
   for every $d \ge 2$.
3. **Sequential dynamics and almost-sure extinction**: uniform-$[0, 1]$ driven sequential
   two-type branching process `ttbpStep` / `ttbpTraj`, nonnegative supermartingale potential
   $v_1 N_t^{TT,1} + v_2 N_t^{TT,2}$, and almost-sure finite extinction when
   $p \le \mathrm{theoremLowerBound}\,d$.

## Main declarations

- `Papers.arxiv_2206_13695.ttbpOffspring1`, `Papers.arxiv_2206_13695.ttbpOffspring2`:
  Type 1 and Type 2 offspring distributions (`\eqref{eq:type1TT}`).
- `Papers.arxiv_2206_13695.ttbpMeanMatrix`, `Papers.arxiv_2206_13695.ttbpSpectralRadius`,
  `Papers.arxiv_2206_13695.ttbpPerronVec1`, `Papers.arxiv_2206_13695.ttbpPerronVec2`,
  `Papers.arxiv_2206_13695.ttbpMeanMatrix_mulVec_perron`,
  `Papers.arxiv_2206_13695.ttbpSpectralRadius_le_one_iff`: Perron–Frobenius eigenpair and
  criticality characterization.
- `Papers.arxiv_2206_13695.ttbpStep`, `Papers.arxiv_2206_13695.ttbpTraj`,
  `Papers.arxiv_2206_13695.unif01Measure`, `Papers.arxiv_2206_13695.unifSeqMeasure`,
  `Papers.arxiv_2206_13695.ttbpTraj_ae_eventually_zero`: sequential TTBP construction and
  almost-sure finite extinction for $0 \le p \le \mathrm{theoremLowerBound}\,d$.

## Source correspondence

`arxiv.tex`:
- Subsection 2.1 (, `\eqref{eq:type1TT}`):
  `Papers.arxiv_2206_13695.ttbpOffspring1`, `Papers.arxiv_2206_13695.ttbpOffspring2`,
  `Papers.arxiv_2206_13695.ttbpMeanMatrix`, `Papers.arxiv_2206_13695.ttbpSpectralRadius`,
  `Papers.arxiv_2206_13695.ttbpMeanMatrix_mulVec_perron`,
  `Papers.arxiv_2206_13695.ttbpSpectralRadius_le_one_iff`,
  `Papers.arxiv_2206_13695.ttbpTraj_ae_eventually_zero`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Matrix

namespace Papers.arxiv_2206_13695

/-! ### Two-type branching process (, Subsection 2.1) -/

section TwoTypeBranching

/-- Type 1 offspring distribution $p_1(i, j)$ of the dominating two-type branching process
(`\eqref{eq:type1TT}`, Subsection 2.1). -/
def ttbpOffspring1 (d : ℕ) (p : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1 - p
  | 2, 0 => p * (d : ℝ) / ((d : ℝ) + 1)
  | 0, 1 => p / ((d : ℝ) + 1)
  | _, _ => 0

/-- Definitional unfolding of `ttbpOffspring1`. -/
theorem ttbpOffspring1_def (d : ℕ) (p : ℝ) :
    ttbpOffspring1 d p = fun i j ↦ match i, j with
      | 0, 0 => 1 - p
      | 2, 0 => p * (d : ℝ) / ((d : ℝ) + 1)
      | 0, 1 => p / ((d : ℝ) + 1)
      | _, _ => 0 := by
  funext i j; rcases i with _ | _ | _ | i <;> rcases j with _ | _ | j <;> rfl

/-- Type 2 offspring distribution $p_2(i, j)$ of the dominating two-type branching process
(Subsection 2.1). -/
def ttbpOffspring2 (d : ℕ) (p : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1 - p
  | 1, 0 => p / ((d : ℝ) + 1)
  | 2, 0 => p * ((d : ℝ) - 1) / ((d : ℝ) + 1)
  | 0, 1 => p / ((d : ℝ) + 1)
  | _, _ => 0

/-- Definitional unfolding of `ttbpOffspring2`. -/
theorem ttbpOffspring2_def (d : ℕ) (p : ℝ) :
    ttbpOffspring2 d p = fun i j ↦ match i, j with
      | 0, 0 => 1 - p
      | 1, 0 => p / ((d : ℝ) + 1)
      | 2, 0 => p * ((d : ℝ) - 1) / ((d : ℝ) + 1)
      | 0, 1 => p / ((d : ℝ) + 1)
      | _, _ => 0 := by
  funext i j; rcases i with _ | _ | _ | i <;> rcases j with _ | _ | j <;> rfl

/-- First-moment offspring matrix $M$ of the two-type branching process (Subsection 2.1). -/
def ttbpMeanMatrix (d : ℕ) (p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2 * (d : ℝ) * p / ((d : ℝ) + 1), p / ((d : ℝ) + 1);
     (2 * (d : ℝ) - 1) * p / ((d : ℝ) + 1), p / ((d : ℝ) + 1)]

/-- Largest eigenvalue $\rho_M = \frac{(\sqrt{4d^2 + 4d - 3} + 2d + 1) p}{2(d + 1)}$ of $M$. -/
def ttbpSpectralRadius (d : ℕ) (p : ℝ) : ℝ :=
  (Real.sqrt (4 * (d : ℝ) ^ 2 + 4 * (d : ℝ) - 3) + 2 * (d : ℝ) + 1) * p / (2 * ((d : ℝ) + 1))

/-- First coordinate $v_1 = 2$ of the right Perron eigenvector $v$ of $M$. -/
def ttbpPerronVec1 (_d : ℕ) : ℝ := 2

/-- Second coordinate $v_2 = \sqrt{4d^2 + 4d - 3} - 2d + 1$ of the right Perron eigenvector. -/
def ttbpPerronVec2 (d : ℕ) : ℝ :=
  Real.sqrt (4 * (d : ℝ) ^ 2 + 4 * (d : ℝ) - 3) - 2 * (d : ℝ) + 1

/-- For $d \ge 2$, the second Perron eigenvector coordinate $v_2$ is strictly positive. -/
theorem ttbpPerronVec2_pos {d : ℕ} (hd : 2 ≤ d) : 0 < ttbpPerronVec2 d := by
  have hd_ge : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlt : (2 * (d : ℝ) - 1) ^ 2 < 4 * (d : ℝ) ^ 2 + 4 * (d : ℝ) - 3 := by nlinarith
  have hsqrt : 2 * (d : ℝ) - 1 < Real.sqrt (4 * (d : ℝ) ^ 2 + 4 * (d : ℝ) - 3) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * (d : ℝ) - 1)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  unfold ttbpPerronVec2; linarith

/-- For $d \ge 2$, the right eigenvector relation $M v = \rho_M v$ holds exactly. -/
theorem ttbpMeanMatrix_mulVec_perron {d : ℕ} (hd : 2 ≤ d) (p : ℝ) :
    ttbpMeanMatrix d p *ᵥ ![ttbpPerronVec1 d, ttbpPerronVec2 d] =
      ttbpSpectralRadius d p • ![ttbpPerronVec1 d, ttbpPerronVec2 d] := by
  have hd_ge : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (d : ℝ) + 1 ≠ 0 := by linarith
  ext i; fin_cases i
  · simp [ttbpMeanMatrix, ttbpSpectralRadius, ttbpPerronVec1, ttbpPerronVec2,
      Matrix.mulVec, dotProduct]
    field_simp; ring
  · simp [ttbpMeanMatrix, ttbpSpectralRadius, ttbpPerronVec1, ttbpPerronVec2,
      Matrix.mulVec, dotProduct]
    field_simp
    have hsq : Real.sqrt ((d : ℝ) * ((d : ℝ) + 1) * 4 - 3) ^ 2 =
        (d : ℝ) * ((d : ℝ) + 1) * 4 - 3 := Real.sq_sqrt (by nlinarith)
    linear_combination -p * hsq

/-- Spectral criticality equivalence $\rho_M \le 1 \iff p \le \mathrm{theoremLowerBound}\,d$. -/
theorem ttbpSpectralRadius_le_one_iff {d : ℕ} (hd : 2 ≤ d) (p : ℝ) :
    ttbpSpectralRadius d p ≤ 1 ↔ p ≤ theoremLowerBound d := by
  have hd_ge : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hsqrt_nn : 0 ≤ Real.sqrt (4 * (d : ℝ) ^ 2 + 4 * (d : ℝ) - 3) := Real.sqrt_nonneg _
  have hnum_pos : 0 < Real.sqrt (4 * (d : ℝ) ^ 2 + 4 * (d : ℝ) - 3) + 2 * (d : ℝ) + 1 := by
    linarith
  have hden_pos : 0 < 2 * ((d : ℝ) + 1) := by linarith
  rw [ttbpSpectralRadius, theoremLowerBound_def, div_le_one hden_pos, le_div_iff₀ hnum_pos]
  constructor <;> intro h <;> linarith

/-- One-step transition of the sequential two-type branching process driven by a uniform
$[0, 1]$ variable $u$ (reproducing a Type 2 particle whenever `st.2 > 0`). -/
def ttbpStep (d : ℕ) (p : ℝ) (st : ℕ × ℕ) (u : ℝ) : ℕ × ℕ :=
  if 0 < st.2 then
    if u < p / ((d : ℝ) + 1) then (st.1, st.2)
    else if u < 2 * p / ((d : ℝ) + 1) then (st.1 + 1, st.2 - 1)
    else if u < p then (st.1 + 2, st.2 - 1)
    else (st.1, st.2 - 1)
  else if 0 < st.1 then
    if u < p / ((d : ℝ) + 1) then (st.1 - 1, st.2 + 1)
    else if u < p then (st.1 + 1, st.2)
    else (st.1 - 1, st.2)
  else (0, 0)

/-- Definitional unfolding of `ttbpStep`. -/
theorem ttbpStep_def (d : ℕ) (p : ℝ) (st : ℕ × ℕ) (u : ℝ) :
    ttbpStep d p st u =
      if 0 < st.2 then
        if u < p / ((d : ℝ) + 1) then (st.1, st.2)
        else if u < 2 * p / ((d : ℝ) + 1) then (st.1 + 1, st.2 - 1)
        else if u < p then (st.1 + 2, st.2 - 1)
        else (st.1, st.2 - 1)
      else if 0 < st.1 then
        if u < p / ((d : ℝ) + 1) then (st.1 - 1, st.2 + 1)
        else if u < p then (st.1 + 1, st.2)
        else (st.1 - 1, st.2)
      else (0, 0) :=
  rfl

/-- Sample-path trajectory $(N_t^{TT,1}, N_t^{TT,2})_{t \ge 0}$ of the sequential TTBP driven by
i.i.d. uniform variables $(U_{t+1})_{t \ge 0}$. -/
def ttbpTraj (d : ℕ) (p : ℝ) (st0 : ℕ × ℕ) (U : ℕ → ℝ) : ℕ → ℕ × ℕ
  | 0 => st0
  | n + 1 => ttbpStep d p (ttbpTraj d p st0 U n) (U (n + 1))

/-- Initial state of `ttbpTraj`. -/
@[simp]
theorem ttbpTraj_zero (d : ℕ) (p : ℝ) (st0 : ℕ × ℕ) (U : ℕ → ℝ) :
    ttbpTraj d p st0 U 0 = st0 := rfl

/-- Step recurrence of `ttbpTraj`. -/
@[simp]
theorem ttbpTraj_succ (d : ℕ) (p : ℝ) (st0 : ℕ × ℕ) (U : ℕ → ℝ) (n : ℕ) :
    ttbpTraj d p st0 U (n + 1) = ttbpStep d p (ttbpTraj d p st0 U n) (U (n + 1)) := rfl

/-- Uniform probability measure on $[0, 1]$. -/
def unif01Measure : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

/-- Definitional unfolding of `unif01Measure`. -/
theorem unif01Measure_def : unif01Measure = volume.restrict (Icc (0 : ℝ) 1) := rfl

instance instIsProbabilityMeasureUnif01 : IsProbabilityMeasure unif01Measure :=
  ⟨by rw [unif01Measure, Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩

/-- Product measure of an i.i.d. sequence of $\mathrm{Uniform}[0, 1]$ random variables. -/
def unifSeqMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ unif01Measure)

/-- Definitional unfolding of `unifSeqMeasure`. -/
theorem unifSeqMeasure_def :
    unifSeqMeasure = Measure.infinitePi (fun _ : ℕ ↦ unif01Measure) := rfl

instance instIsProbabilityMeasureUnifSeq : IsProbabilityMeasure unifSeqMeasure := by
  unfold unifSeqMeasure; infer_instance

/-- Measure of `[a, b) ⊆ [0, 1]` under `unif01Measure`. -/
theorem unif01Measure_real_Ico {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    unif01Measure.real (Ico a b) = b - a := by
  have hinter : Ico a b ∩ Icc (0 : ℝ) 1 = Ico a b :=
    inter_eq_left.mpr fun _ hx ↦ ⟨ha.trans hx.1, hx.2.le.trans hb⟩
  rw [unif01Measure, measureReal_def, Measure.restrict_apply measurableSet_Ico, hinter,
    Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- Measure of `[a, b] ⊆ [0, 1]` under `unif01Measure`. -/
theorem unif01Measure_real_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    unif01Measure.real (Icc a b) = b - a := by
  have hinter : Icc a b ∩ Icc (0 : ℝ) 1 = Icc a b :=
    inter_eq_left.mpr fun _ hx ↦ ⟨ha.trans hx.1, hx.2.trans hb⟩
  rw [unif01Measure, measureReal_def, Measure.restrict_apply measurableSet_Icc, hinter,
    Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- For $d \ge 2$, `theoremLowerBound d < 1`. -/
theorem theoremLowerBound_lt_one {d : ℕ} (hd : 2 ≤ d) : theoremLowerBound d < 1 := by
  have hd_ge : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 := theoremLowerBound_lt_theoremUpperBound hd
  have h2 := theoremUpperBound_lt_lmpUpperBound hd
  have h3 : ((d : ℝ) + 1) / (2 * (d : ℝ)) < 1 := by rw [div_lt_one (by linarith)]; linarith
  linarith

/-- Almost surely under `unifSeqMeasure`, infinitely many coordinates $U_{n+1}$ fall in
$[p, 1]$ whenever $0 \le p < 1$. -/
theorem ae_frequently_ge {p : ℝ} (hp0 : 0 ≤ p) (hlt1 : p < 1) :
    ∀ᵐ U ∂unifSeqMeasure, ∃ᶠ n in atTop, U (n + 1) ∈ Icc p 1 := by
  let E : ℕ → Set (ℕ → ℝ) := fun n ↦ (fun U : ℕ → ℝ ↦ U (n + 1)) ⁻¹' Icc p 1
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦
    measurableSet_Icc.preimage (measurable_pi_apply (n + 1))
  have hE_indep : Pairwise (fun i j ↦ IndepSet (E i) (E j) unifSeqMeasure) := fun i j hij ↦ by
    have hind := (iIndepFun_infinitePi (P := fun _ : ℕ ↦ unif01Measure)
      (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)).indepFun (by omega : i + 1 ≠ j + 1)
    change IndepSet (E i) (E j) unifSeqMeasure
    rw [@ProbabilityTheory.indepSet_iff_measure_inter_eq_mul _ _ (E i) (E j)
      (hE_meas i) (hE_meas j) unifSeqMeasure _]
    exact hind.measure_inter_preimage_eq_mul _ _ measurableSet_Icc measurableSet_Icc
  have hE_prob : ∀ n, unifSeqMeasure.real (E n) = 1 - p := fun n ↦ by
    have hmap : unifSeqMeasure.map (fun U : ℕ → ℝ ↦ U (n + 1)) = unif01Measure :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ unif01Measure) (n + 1)).map_eq
    rw [measureReal_def, ← Measure.map_apply (measurable_pi_apply (n + 1)) measurableSet_Icc,
      hmap, ← measureReal_def, unif01Measure_real_Icc (a := p) (b := 1) hp0 hlt1.le le_rfl]
  have hnot_sum : ¬ Summable (fun n ↦ unifSeqMeasure.real (E n)) := by
    simp only [hE_prob, summable_const_iff]; linarith
  have hlimsup_meas : MeasurableSet (limsup E atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun k ↦
      MeasurableSet.iUnion fun _ ↦ hE_meas k
  have hbc : ∀ᵐ U ∂unifSeqMeasure, U ∈ limsup E atTop := by
    have hcompl : {U : ℕ → ℝ | U ∉ limsup E atTop} = (limsup E atTop)ᶜ := rfl
    rw [ae_iff, hcompl, MeasureTheory.prob_compl_eq_zero_iff hlimsup_meas]
    exact measure_limsup_eq_one_of_pairwise_indepSet_of_not_summable hE_meas hE_indep hnot_sum
  filter_upwards [hbc] with U hfreq
  simp only [Filter.limsup_eq_iInf_iSup_of_nat, Set.iInf_eq_iInter, Set.iSup_eq_iUnion,
    Set.mem_iInter, Set.mem_iUnion] at hfreq
  rw [Filter.frequently_atTop]; intro n; obtain ⟨k, hk, hmem⟩ := hfreq n; exact ⟨k, hk, hmem⟩

private def ttbpPotential (d : ℕ) (st : ℕ × ℕ) : ℝ :=
  ttbpPerronVec1 d * (st.1 : ℝ) + ttbpPerronVec2 d * (st.2 : ℝ)

private lemma ttbpPotential_nonneg {d : ℕ} (hd : 2 ≤ d) (st : ℕ × ℕ) :
    0 ≤ ttbpPotential d st := by
  unfold ttbpPotential ttbpPerronVec1
  have hv2 := (ttbpPerronVec2_pos hd).le; positivity

private def ttbpDelta2 (d : ℕ) (p u : ℝ) : ℝ :=
  if u < p / ((d : ℝ) + 1) then 0
  else if u < 2 * p / ((d : ℝ) + 1) then ttbpPerronVec1 d - ttbpPerronVec2 d
  else if u < p then 2 * ttbpPerronVec1 d - ttbpPerronVec2 d
  else -ttbpPerronVec2 d

private def ttbpDelta1 (d : ℕ) (p u : ℝ) : ℝ :=
  if u < p / ((d : ℝ) + 1) then -ttbpPerronVec1 d + ttbpPerronVec2 d
  else if u < p then ttbpPerronVec1 d
  else -ttbpPerronVec1 d

private lemma integral_fourStep {a b c c0 c1 c2 c3 : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 1) :
    ∫ u, (if u < a then c0 else if u < b then c1 else if u < c then c2 else c3) ∂unif01Measure =
      a * c0 + (b - a) * c1 + (c - b) * c2 + (1 - c) * c3 := by
  let f0 : ℝ → ℝ := (Ico 0 a).indicator (fun _ ↦ c0)
  let f1 : ℝ → ℝ := (Ico a b).indicator (fun _ ↦ c1)
  let f2 : ℝ → ℝ := (Ico b c).indicator (fun _ ↦ c2)
  let f3 : ℝ → ℝ := (Icc c 1).indicator (fun _ ↦ c3)
  have hae : (fun u ↦ if u < a then c0 else if u < b then c1 else if u < c then c2 else c3)
      =ᵐ[unif01Measure] fun u ↦ ((f0 u + f1 u) + f2 u) + f3 u := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    simp only [f0, f1, f2, f3, Set.indicator_apply, Set.mem_Ico, Set.mem_Icc]
    by_cases h1 : u < a
    · simp [h1, not_le.mpr h1, not_le.mpr (h1.trans_le hab),
        not_le.mpr (h1.trans_le (hab.trans hbc)), hu.1]
    · by_cases h2 : u < b
      · simp [h1, h2, not_lt.mp h1, not_le.mpr h2, not_le.mpr (h2.trans_le hbc)]
      · by_cases h3 : u < c
        · simp [h1, h2, h3, not_lt.mp h1, not_lt.mp h2, not_le.mpr h3]
        · simp [h1, h2, h3, not_lt.mp h1, not_lt.mp h2, not_lt.mp h3, hu.2]
  have hi0 : Integrable f0 unif01Measure := (integrable_const _).indicator measurableSet_Ico
  have hi1 : Integrable f1 unif01Measure := (integrable_const _).indicator measurableSet_Ico
  have hi2 : Integrable f2 unif01Measure := (integrable_const _).indicator measurableSet_Ico
  have hi3 : Integrable f3 unif01Measure := (integrable_const _).indicator measurableSet_Icc
  have hi01 : Integrable (fun u ↦ f0 u + f1 u) unif01Measure := hi0.add hi1
  have hi012 : Integrable (fun u ↦ (f0 u + f1 u) + f2 u) unif01Measure := hi01.add hi2
  rw [integral_congr_ae hae, integral_add hi012 hi3, integral_add hi01 hi2, integral_add hi0 hi1]
  simp only [f0, f1, f2, f3, integral_indicator_const _ measurableSet_Ico,
    integral_indicator_const _ measurableSet_Icc,
    unif01Measure_real_Ico le_rfl ha (hab.trans (hbc.trans hc)),
    unif01Measure_real_Ico ha hab (hbc.trans hc),
    unif01Measure_real_Ico (ha.trans hab) hbc hc, smul_eq_mul, sub_zero]
  rw [unif01Measure_real_Icc (a := c) (b := 1) (ha.trans (hab.trans hbc)) hc le_rfl]

private lemma integral_ttbpDelta2_nonpos {d : ℕ} (hd : 2 ≤ d) {p : ℝ}
    (hp0 : 0 ≤ p) (hple : p ≤ theoremLowerBound d) :
    ∫ u, ttbpDelta2 d p u ∂unif01Measure ≤ 0 := by
  have hd_ge : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp1 : p ≤ 1 := hple.trans (theoremLowerBound_lt_one hd).le
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hd1_ne : (d : ℝ) + 1 ≠ 0 := hd1_pos.ne'
  unfold ttbpDelta2
  rw [integral_fourStep (div_nonneg hp0 hd1_pos.le)
    (by rw [div_le_div_iff₀ hd1_pos hd1_pos]; nlinarith)
    (by rw [div_le_iff₀ hd1_pos]; nlinarith) hp1]
  have heig := congrFun (ttbpMeanMatrix_mulVec_perron hd p) 1
  simp only [ttbpMeanMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_fin_one] at heig
  have hrho : ttbpSpectralRadius d p ≤ 1 := (ttbpSpectralRadius_le_one_iff hd p).mpr hple
  have hv2_pos := ttbpPerronVec2_pos hd
  have hsum :
      p / ((d : ℝ) + 1) * 0 +
        (2 * p / ((d : ℝ) + 1) - p / ((d : ℝ) + 1)) * (ttbpPerronVec1 d - ttbpPerronVec2 d) +
        (p - 2 * p / ((d : ℝ) + 1)) * (2 * ttbpPerronVec1 d - ttbpPerronVec2 d) +
        (1 - p) * -ttbpPerronVec2 d =
      ((2 * (d : ℝ) - 1) * p / ((d : ℝ) + 1) * ttbpPerronVec1 d +
        p / ((d : ℝ) + 1) * ttbpPerronVec2 d) - ttbpPerronVec2 d := by field_simp; ring
  rw [hsum, heig]; nlinarith

private lemma integral_ttbpDelta1_nonpos {d : ℕ} (hd : 2 ≤ d) {p : ℝ}
    (hp0 : 0 ≤ p) (hple : p ≤ theoremLowerBound d) :
    ∫ u, ttbpDelta1 d p u ∂unif01Measure ≤ 0 := by
  have hd_ge : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp1 : p ≤ 1 := hple.trans (theoremLowerBound_lt_one hd).le
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hd1_ne : (d : ℝ) + 1 ≠ 0 := hd1_pos.ne'
  have hrew : ttbpDelta1 d p = fun u ↦
      if u < p / ((d : ℝ) + 1) then -ttbpPerronVec1 d + ttbpPerronVec2 d
      else if u < p then ttbpPerronVec1 d
      else if u < p then ttbpPerronVec1 d else -ttbpPerronVec1 d := by
    ext u; unfold ttbpDelta1; split_ifs <;> rfl
  rw [hrew, integral_fourStep (div_nonneg hp0 hd1_pos.le)
    (by rw [div_le_iff₀ hd1_pos]; nlinarith) le_rfl hp1]
  have heig := congrFun (ttbpMeanMatrix_mulVec_perron hd p) 0
  simp only [ttbpMeanMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_fin_one] at heig
  have hrho : ttbpSpectralRadius d p ≤ 1 := (ttbpSpectralRadius_le_one_iff hd p).mpr hple
  have hv1_pos : (0 : ℝ) < ttbpPerronVec1 d := by norm_num [ttbpPerronVec1]
  have hsum :
      p / ((d : ℝ) + 1) * (-ttbpPerronVec1 d + ttbpPerronVec2 d) +
        (p - p / ((d : ℝ) + 1)) * ttbpPerronVec1 d +
        (p - p) * ttbpPerronVec1 d +
        (1 - p) * -ttbpPerronVec1 d =
      (2 * (d : ℝ) * p / ((d : ℝ) + 1) * ttbpPerronVec1 d +
        p / ((d : ℝ) + 1) * ttbpPerronVec2 d) - ttbpPerronVec1 d := by field_simp; ring
  rw [hsum, heig]; nlinarith

private lemma ttbpPotential_step_sub {d : ℕ} (p : ℝ) (st : ℕ × ℕ) (u : ℝ) :
    ttbpPotential d (ttbpStep d p st u) - ttbpPotential d st =
      if 0 < st.2 then ttbpDelta2 d p u
      else if 0 < st.1 then ttbpDelta1 d p u
      else 0 := by
  unfold ttbpPotential ttbpStep ttbpDelta2 ttbpDelta1
  split_ifs with h2 _ _ _ h1 _
  all_goals try {
    have hsub : ((st.2 - 1 : ℕ) : ℝ) = (st.2 : ℝ) - 1 := by
      exact_mod_cast Nat.cast_sub (R := ℝ) (Nat.succ_le_of_lt h2)
    push_cast [hsub]; ring }
  all_goals try {
    have hsub : ((st.1 - 1 : ℕ) : ℝ) = (st.1 : ℝ) - 1 := by
      exact_mod_cast Nat.cast_sub (R := ℝ) (Nat.succ_le_of_lt h1)
    push_cast [hsub]; ring }
  · have h1' : st.1 = 0 := by omega
    have h2' : st.2 = 0 := by omega
    simp [h1', h2']

private def extendPrefixReal (n : ℕ) (w : Fin (n + 1) → ℝ) : ℕ → ℝ :=
  fun j ↦ w ⟨min j n, Nat.lt_succ_iff.mpr (min_le_right j n)⟩

private lemma measurable_piLE_of_eqOn_le {n : ℕ} {α : Type*} [MeasurableSpace α]
    {f : (ℕ → ℝ) → α} (hf : Measurable f)
    (hdep : ∀ U₁ U₂ : ℕ → ℝ, (∀ i ≤ n, U₁ i = U₂ i) → f U₁ = f U₂) :
    Measurable[Filtration.piLE (X := fun _ : ℕ ↦ ℝ) n] f := by
  have hfac : f = (f ∘ extendPrefixReal n) ∘ fun U (j : Fin (n + 1)) ↦ U j.1 := by
    funext U
    exact (hdep (extendPrefixReal n (fun j : Fin (n + 1) ↦ U j.1)) U
      fun i hi ↦ by simp [extendPrefixReal, min_eq_left hi]).symm
  rw [hfac, Filtration.piLE_eq_comap_prefix]
  exact (hf.comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)).comp (comap_measurable _)

private lemma ttbpTraj_eqOn_le (d : ℕ) (p : ℝ) (st0 : ℕ × ℕ) (n : ℕ)
    {U₁ U₂ : ℕ → ℝ} (h : ∀ i ≤ n, U₁ i = U₂ i) :
    ttbpTraj d p st0 U₁ n = ttbpTraj d p st0 U₂ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ttbpTraj]
    rw [ih (fun i hi ↦ h i (Nat.le_succ_of_le hi)), h (n + 1) le_rfl]

private lemma measurable_ttbpTraj (d : ℕ) (p : ℝ) (st0 : ℕ × ℕ) (n : ℕ) :
    Measurable (fun U : ℕ → ℝ ↦ ttbpTraj d p st0 U n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hm_f1 : Measurable (fun q : (ℕ × ℕ) × ℝ ↦ q.1.1) := measurable_fst.comp measurable_fst
    have hm_f2 : Measurable (fun q : (ℕ × ℕ) × ℝ ↦ q.1.2) := measurable_snd.comp measurable_fst
    have hstep : Measurable (fun q : (ℕ × ℕ) × ℝ ↦ ttbpStep d p q.1 q.2) := by
      unfold ttbpStep
      refine Measurable.ite (measurableSet_preimage hm_f2 measurableSet_Ioi) ?_
        (Measurable.ite (measurableSet_preimage hm_f1 measurableSet_Ioi) ?_ measurable_const)
      · refine Measurable.ite (measurableSet_lt measurable_snd measurable_const) measurable_fst ?_
        refine Measurable.ite (measurableSet_lt measurable_snd measurable_const)
          (((measurable_of_countable (fun k : ℕ ↦ k + 1)).comp hm_f1).prodMk
            ((measurable_of_countable (fun k : ℕ ↦ k - 1)).comp hm_f2)) ?_
        exact Measurable.ite (measurableSet_lt measurable_snd measurable_const)
          (((measurable_of_countable (fun k : ℕ ↦ k + 2)).comp hm_f1).prodMk
            ((measurable_of_countable (fun k : ℕ ↦ k - 1)).comp hm_f2))
          (hm_f1.prodMk ((measurable_of_countable (fun k : ℕ ↦ k - 1)).comp hm_f2))
      · refine Measurable.ite (measurableSet_lt measurable_snd measurable_const)
          (((measurable_of_countable (fun k : ℕ ↦ k - 1)).comp hm_f1).prodMk
            ((measurable_of_countable (fun k : ℕ ↦ k + 1)).comp hm_f2)) ?_
        exact Measurable.ite (measurableSet_lt measurable_snd measurable_const)
          (((measurable_of_countable (fun k : ℕ ↦ k + 1)).comp hm_f1).prodMk hm_f2)
          (((measurable_of_countable (fun k : ℕ ↦ k - 1)).comp hm_f1).prodMk hm_f2)
    exact hstep.comp (ih.prodMk (measurable_pi_apply (n + 1)))

private lemma ttbpTraj_total_le (d : ℕ) (p : ℝ) (st0 : ℕ × ℕ) (U : ℕ → ℝ) (n : ℕ) :
    (ttbpTraj d p st0 U n).1 + (ttbpTraj d p st0 U n).2 ≤ st0.1 + st0.2 + n := by
  induction n with
  | zero => simp [ttbpTraj]
  | succ n ih => simp only [ttbpTraj, ttbpStep]; split_ifs <;> omega

private lemma integrable_ttbpPotential (d : ℕ) (p : ℝ) (st0 : ℕ × ℕ) (n : ℕ) :
    Integrable (fun U : ℕ → ℝ ↦ ttbpPotential d (ttbpTraj d p st0 U n)) unifSeqMeasure := by
  have hm : AEStronglyMeasurable (fun U : ℕ → ℝ ↦ ttbpPotential d (ttbpTraj d p st0 U n))
      unifSeqMeasure :=
    ((measurable_of_countable (ttbpPotential d)).comp
      (measurable_ttbpTraj d p st0 n)).aestronglyMeasurable
  let C : ℝ := (|ttbpPerronVec1 d| + |ttbpPerronVec2 d|) * ((st0.1 + st0.2 + n : ℕ) : ℝ)
  refine Integrable.of_bound hm C (ae_of_all _ fun U ↦ ?_)
  have htot : ((ttbpTraj d p st0 U n).1 : ℝ) + ((ttbpTraj d p st0 U n).2 : ℝ) ≤
      ((st0.1 + st0.2 + n : ℕ) : ℝ) := by exact_mod_cast ttbpTraj_total_le d p st0 U n
  have h1 : ((ttbpTraj d p st0 U n).1 : ℝ) ≤ ((st0.1 + st0.2 + n : ℕ) : ℝ) := by
    linarith [show (0 : ℝ) ≤ (ttbpTraj d p st0 U n).2 by positivity]
  have h2 : ((ttbpTraj d p st0 U n).2 : ℝ) ≤ ((st0.1 + st0.2 + n : ℕ) : ℝ) := by
    linarith [show (0 : ℝ) ≤ (ttbpTraj d p st0 U n).1 by positivity]
  rw [Real.norm_eq_abs, ttbpPotential]
  calc |ttbpPerronVec1 d * ((ttbpTraj d p st0 U n).1 : ℝ) +
          ttbpPerronVec2 d * ((ttbpTraj d p st0 U n).2 : ℝ)|
      ≤ |ttbpPerronVec1 d| * ((ttbpTraj d p st0 U n).1 : ℝ) +
          |ttbpPerronVec2 d| * ((ttbpTraj d p st0 U n).2 : ℝ) := by
        simpa [abs_mul] using abs_add_le
          (ttbpPerronVec1 d * ((ttbpTraj d p st0 U n).1 : ℝ))
          (ttbpPerronVec2 d * ((ttbpTraj d p st0 U n).2 : ℝ))
    _ ≤ C := by
        simp only [C]
        nlinarith [abs_nonneg (ttbpPerronVec1 d), abs_nonneg (ttbpPerronVec2 d)]

private lemma setIntegral_piLE_comp_eval_succ {n : ℕ} {B : Set (ℕ → ℝ)}
    (hB : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ ℝ) n] B)
    {g : ℝ → ℝ} (hg : Measurable g) (hg_int : Integrable g unif01Measure) :
    ∫ U in B, g (U (n + 1)) ∂unifSeqMeasure =
      unifSeqMeasure.real B * ∫ u, g u ∂unif01Measure := by
  rw [Filtration.piLE_eq_comap_prefix] at hB
  rcases hB with ⟨S, hS, rfl⟩
  let proj : (ℕ → ℝ) → Fin (n + 1) → ℝ := fun U j ↦ U j.1
  let f1 : (ℕ → ℝ) → ℝ := (S.indicator (1 : (Fin (n + 1) → ℝ) → ℝ)) ∘ proj
  let f2 : (ℕ → ℝ) → ℝ := g ∘ fun U ↦ U (n + 1)
  have hm_proj : Measurable proj := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hf1_m : Measurable f1 := (measurable_const.indicator hS).comp hm_proj
  have hf2_m : Measurable f2 := hg.comp (measurable_pi_apply (n + 1))
  have hind_raw := (iIndepFun_infinitePi (P := fun _ : ℕ ↦ unif01Measure)
    (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)).indepFun_finset
    (Finset.range (n + 1)) {n + 1} (Finset.disjoint_singleton_right.mpr (by simp))
    (fun i ↦ measurable_pi_apply i)
  have hind_base : ProbabilityTheory.IndepFun proj (fun U : ℕ → ℝ ↦ U (n + 1)) unifSeqMeasure :=
    hind_raw.comp
      (measurable_pi_iff.mpr fun j : Fin (n + 1) ↦ measurable_pi_apply
        (⟨j.1, Finset.mem_range.mpr j.2⟩ : Finset.range (n + 1)))
      (measurable_pi_apply (⟨n + 1, Finset.mem_singleton_self _⟩ : ({n + 1} : Finset ℕ)))
  have hind : ProbabilityTheory.IndepFun f1 f2 unifSeqMeasure :=
    hind_base.comp (measurable_const.indicator hS) hg
  have hmap_eval : unifSeqMeasure.map (fun U : ℕ → ℝ ↦ U (n + 1)) = unif01Measure :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ unif01Measure) (n + 1)).map_eq
  have hint_f2 : ∫ U, f2 U ∂unifSeqMeasure = ∫ u, g u ∂unif01Measure := by
    change ∫ U, g ((fun U : ℕ → ℝ ↦ U (n + 1)) U) ∂unifSeqMeasure = _
    rw [← integral_map (measurable_pi_apply (n + 1)).aemeasurable
      (hmap_eval ▸ hg_int.aestronglyMeasurable), hmap_eval]
  have hpre_meas : MeasurableSet (proj ⁻¹' S) := hS.preimage hm_proj
  have hpre_eq : (proj ⁻¹' S).indicator (1 : (ℕ → ℝ) → ℝ) = f1 := by
    ext U; by_cases h : proj U ∈ S <;> simp [f1, proj, h]
  calc ∫ U in (proj ⁻¹' S), g (U (n + 1)) ∂unifSeqMeasure
      = ∫ U, (proj ⁻¹' S).indicator (fun U ↦ g (U (n + 1))) U ∂unifSeqMeasure :=
        (integral_indicator hpre_meas).symm
    _ = ∫ U, f1 U * f2 U ∂unifSeqMeasure :=
        integral_congr_ae (ae_of_all _ fun U ↦ by
          by_cases h : proj U ∈ S <;> simp [f1, f2, proj, h])
    _ = (∫ U, f1 U ∂unifSeqMeasure) * (∫ U, f2 U ∂unifSeqMeasure) :=
        hind.integral_mul_eq_mul_integral hf1_m.aestronglyMeasurable hf2_m.aestronglyMeasurable
    _ = unifSeqMeasure.real (proj ⁻¹' S) * ∫ u, g u ∂unif01Measure := by
        rw [← hpre_eq, integral_indicator_one hpre_meas, hint_f2]

private lemma integrable_unif01_of_bound (f : ℝ → ℝ) (hm : Measurable f) (C : ℝ)
    (hb : ∀ u, |f u| ≤ C) : Integrable f unif01Measure :=
  Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun u ↦ by simpa using hb u)

private lemma supermartingale_ttbpPotential {d : ℕ} (hd : 2 ≤ d) {p : ℝ}
    (hp0 : 0 ≤ p) (hple : p ≤ theoremLowerBound d) (st0 : ℕ × ℕ) :
    Supermartingale (fun n (U : ℕ → ℝ) ↦ ttbpPotential d (ttbpTraj d p st0 U n))
      (Filtration.piLE (X := fun _ : ℕ ↦ ℝ)) unifSeqMeasure := by
  refine supermartingale_of_setIntegral_succ_le
    (fun n ↦ ((measurable_of_countable (ttbpPotential d)).comp
      (measurable_piLE_of_eqOn_le (measurable_ttbpTraj d p st0 n)
        (fun _ _ h ↦ ttbpTraj_eqOn_le d p st0 n h))).stronglyMeasurable)
    (fun n ↦ integrable_ttbpPotential d p st0 n)
    (fun n s hs ↦ ?_)
  have hint_n := integrable_ttbpPotential d p st0 n
  have hint_succ := integrable_ttbpPotential d p st0 (n + 1)
  suffices hdiff : ∫ U in s,
      (ttbpPotential d (ttbpTraj d p st0 U (n + 1)) -
        ttbpPotential d (ttbpTraj d p st0 U n)) ∂unifSeqMeasure ≤ 0 by
    rw [integral_sub hint_succ.integrableOn hint_n.integrableOn] at hdiff; linarith
  have hm_traj : Measurable[Filtration.piLE (X := fun _ : ℕ ↦ ℝ) n]
      (fun U : ℕ → ℝ ↦ ttbpTraj d p st0 U n) :=
    measurable_piLE_of_eqOn_le (measurable_ttbpTraj d p st0 n)
      (fun _ _ h ↦ ttbpTraj_eqOn_le d p st0 n h)
  let B₂ : Set (ℕ → ℝ) := (fun U ↦ ttbpTraj d p st0 U n) ⁻¹' {q : ℕ × ℕ | 0 < q.2}
  let B₁ : Set (ℕ → ℝ) := (fun U ↦ ttbpTraj d p st0 U n) ⁻¹' {q : ℕ × ℕ | q.2 = 0 ∧ 0 < q.1}
  let B₀ : Set (ℕ → ℝ) := (fun U ↦ ttbpTraj d p st0 U n) ⁻¹' {q : ℕ × ℕ | q.2 = 0 ∧ q.1 = 0}
  have hB₂ : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ ℝ) n] B₂ :=
    hm_traj (Set.to_countable _).measurableSet
  have hB₁ : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ ℝ) n] B₁ :=
    hm_traj (Set.to_countable _).measurableSet
  have hB₀ : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ ℝ) n] B₀ :=
    hm_traj (Set.to_countable _).measurableSet
  have hdisj21 : Disjoint (s ∩ B₂) (s ∩ B₁) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ absurd h2.2.1 (Nat.ne_of_gt h1.2)
  have hdisj210 : Disjoint (s ∩ B₂ ∪ s ∩ B₁) (s ∩ B₀) := by
    rw [Set.disjoint_left]; rintro _ (h1 | h1) h2
    · exact absurd h2.2.1 (Nat.ne_of_gt h1.2)
    · exact absurd h2.2.2 (Nat.ne_of_gt h1.2.2)
  have hunion : s = (s ∩ B₂ ∪ s ∩ B₁) ∪ s ∩ B₀ := by
    ext U; simp only [Set.mem_union, Set.mem_inter_iff, B₂, B₁, B₀, Set.mem_preimage,
      Set.mem_ofPred_eq]
    constructor
    · intro hUs
      by_cases h2 : 0 < (ttbpTraj d p st0 U n).2
      · exact Or.inl (Or.inl ⟨hUs, h2⟩)
      · by_cases h1 : 0 < (ttbpTraj d p st0 U n).1
        · exact Or.inl (Or.inr ⟨hUs, by omega, h1⟩)
        · exact Or.inr ⟨hUs, by omega, by omega⟩
    · rintro ((⟨hUs, _⟩ | ⟨hUs, _⟩) | ⟨hUs, _⟩) <;> exact hUs
  have hsub_int : Integrable (fun U ↦ ttbpPotential d (ttbpTraj d p st0 U (n + 1)) -
      ttbpPotential d (ttbpTraj d p st0 U n)) unifSeqMeasure := hint_succ.sub hint_n
  have hle_filt : ∀ {A : Set (ℕ → ℝ)}, MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ ℝ) n] A →
      MeasurableSet A := fun hA ↦ (Filtration.piLE (X := fun _ : ℕ ↦ ℝ)).le n _ hA
  rw [hunion, setIntegral_union hdisj210 (hle_filt (hs.inter hB₀))
    hsub_int.integrableOn hsub_int.integrableOn,
    setIntegral_union hdisj21 (hle_filt (hs.inter hB₁))
    hsub_int.integrableOn hsub_int.integrableOn]
  have hm_d2 : Measurable (ttbpDelta2 d p) :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
        (Measurable.ite (measurableSet_lt measurable_id measurable_const)
          measurable_const measurable_const))
  have hm_d1 : Measurable (ttbpDelta1 d p) :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_id measurable_const)
        measurable_const measurable_const)
  have hd2_int : Integrable (ttbpDelta2 d p) unif01Measure :=
    integrable_unif01_of_bound _ hm_d2 (2 * |ttbpPerronVec1 d| + |ttbpPerronVec2 d|) fun u ↦ by
      unfold ttbpDelta2; split_ifs
      · simp only [abs_zero]; positivity
      · exact (abs_sub _ _).trans (by linarith [abs_nonneg (ttbpPerronVec1 d)])
      · calc |2 * ttbpPerronVec1 d - ttbpPerronVec2 d|
            ≤ |2 * ttbpPerronVec1 d| + |ttbpPerronVec2 d| := abs_sub _ _
          _ = 2 * |ttbpPerronVec1 d| + |ttbpPerronVec2 d| := by
            rw [abs_mul, abs_of_pos (zero_lt_two' ℝ)]
      · rw [abs_neg]; linarith [abs_nonneg (ttbpPerronVec1 d)]
  have hd1_int : Integrable (ttbpDelta1 d p) unif01Measure :=
    integrable_unif01_of_bound _ hm_d1 (|ttbpPerronVec1 d| + |ttbpPerronVec2 d|) fun u ↦ by
      unfold ttbpDelta1; split_ifs
      · calc |-ttbpPerronVec1 d + ttbpPerronVec2 d|
            ≤ |-ttbpPerronVec1 d| + |ttbpPerronVec2 d| := abs_add_le _ _
          _ = |ttbpPerronVec1 d| + |ttbpPerronVec2 d| := by rw [abs_neg]
      · simp [abs_nonneg]
      · rw [abs_neg]; simp [abs_nonneg]
  have hI₂ : ∫ U in s ∩ B₂, (ttbpPotential d (ttbpTraj d p st0 U (n + 1)) -
      ttbpPotential d (ttbpTraj d p st0 U n)) ∂unifSeqMeasure ≤ 0 := by
    have hcongr : ∀ U ∈ s ∩ B₂, ttbpPotential d (ttbpTraj d p st0 U (n + 1)) -
        ttbpPotential d (ttbpTraj d p st0 U n) = ttbpDelta2 d p (U (n + 1)) := fun U hU ↦ by
      simp only [ttbpTraj, ttbpPotential_step_sub, B₂, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_ofPred_eq] at hU ⊢
      simp [hU.2]
    rw [setIntegral_congr_fun (hle_filt (hs.inter hB₂)) hcongr,
      setIntegral_piLE_comp_eval_succ (hs.inter hB₂) hm_d2 hd2_int]
    exact mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg (integral_ttbpDelta2_nonpos hd hp0 hple)
  have hI₁ : ∫ U in s ∩ B₁, (ttbpPotential d (ttbpTraj d p st0 U (n + 1)) -
      ttbpPotential d (ttbpTraj d p st0 U n)) ∂unifSeqMeasure ≤ 0 := by
    have hcongr : ∀ U ∈ s ∩ B₁, ttbpPotential d (ttbpTraj d p st0 U (n + 1)) -
        ttbpPotential d (ttbpTraj d p st0 U n) = ttbpDelta1 d p (U (n + 1)) := fun U hU ↦ by
      simp only [ttbpTraj, ttbpPotential_step_sub, B₁, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_ofPred_eq] at hU ⊢
      simp [hU.2.1, hU.2.2]
    rw [setIntegral_congr_fun (hle_filt (hs.inter hB₁)) hcongr,
      setIntegral_piLE_comp_eval_succ (hs.inter hB₁) hm_d1 hd1_int]
    exact mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg (integral_ttbpDelta1_nonpos hd hp0 hple)
  have hI₀ : ∫ U in s ∩ B₀, (ttbpPotential d (ttbpTraj d p st0 U (n + 1)) -
      ttbpPotential d (ttbpTraj d p st0 U n)) ∂unifSeqMeasure = 0 := by
    have hcongr : ∀ U ∈ s ∩ B₀, ttbpPotential d (ttbpTraj d p st0 U (n + 1)) -
        ttbpPotential d (ttbpTraj d p st0 U n) = 0 := fun U hU ↦ by
      simp only [ttbpTraj, ttbpPotential_step_sub, B₀, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_ofPred_eq] at hU ⊢
      simp [hU.2.1, hU.2.2]
    rw [setIntegral_congr_fun (hle_filt (hs.inter hB₀)) hcongr]; simp
  linarith

/-- Almost-sure finite extinction of the sequential two-type branching process for $d \ge 2$ and
$0 \le p \le \mathrm{theoremLowerBound}\,d$. -/
theorem ttbpTraj_ae_eventually_zero {d : ℕ} (hd : 2 ≤ d) {p : ℝ}
    (hp0 : 0 ≤ p) (hple : p ≤ theoremLowerBound d) (st0 : ℕ × ℕ) :
    ∀ᵐ U ∂unifSeqMeasure, ∃ t₀ : ℕ,
      (ttbpTraj d p st0 U t₀).1 + (ttbpTraj d p st0 U t₀).2 = 0 := by
  have hlt1 : p < 1 := lt_of_le_of_lt hple (theoremLowerBound_lt_one hd)
  have hsup := supermartingale_ttbpPotential hd hp0 hple st0
  have hconv := hsup.exists_nonneg_ae_tendsto
    (fun n ↦ ae_of_all _ fun _ ↦ ttbpPotential_nonneg hd _)
  filter_upwards [hconv, ae_frequently_ge hp0 hlt1] with U ⟨z, _, hz⟩ hfreq_ev
  by_contra hall; push Not at hall
  have hdiff_lim : Tendsto (fun n ↦
      ttbpPotential d (ttbpTraj d p st0 U (n + 1)) -
        ttbpPotential d (ttbpTraj d p st0 U n)) atTop (𝓝 0) := by
    simpa using (hz.comp (tendsto_add_atTop_nat 1)).sub hz
  have hv1_pos : (0 : ℝ) < ttbpPerronVec1 d := by norm_num [ttbpPerronVec1]
  have hv2_pos := ttbpPerronVec2_pos hd
  set δ : ℝ := min (ttbpPerronVec1 d) (ttbpPerronVec2 d)
  have hev_lt : ∀ᶠ n in atTop,
      |ttbpPotential d (ttbpTraj d p st0 U (n + 1)) -
        ttbpPotential d (ttbpTraj d p st0 U n)| < δ := by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hdiff_lim δ (lt_min hv1_pos hv2_pos)
  obtain ⟨n, hU_n, hlt_n⟩ := (hfreq_ev.and_eventually hev_lt).exists
  have hstep_sub : ttbpPotential d (ttbpTraj d p st0 U (n + 1)) -
      ttbpPotential d (ttbpTraj d p st0 U n) =
      if 0 < (ttbpTraj d p st0 U n).2 then -ttbpPerronVec2 d else -ttbpPerronVec1 d := by
    simp only [ttbpTraj, ttbpPotential_step_sub]
    have hd_ge : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hq1_le : p / ((d : ℝ) + 1) ≤ p := by rw [div_le_iff₀ (by linarith)]; nlinarith
    have hq2_le : 2 * p / ((d : ℝ) + 1) ≤ p := by rw [div_le_iff₀ (by linarith)]; nlinarith
    split_ifs with h2 h1
    · unfold ttbpDelta2
      rw [ite_eq_right (fun h ↦ not_lt.mpr (hq1_le.trans hU_n.1) h),
        ite_eq_right (fun h ↦ not_lt.mpr (hq2_le.trans hU_n.1) h),
        ite_eq_right (fun h ↦ not_lt.mpr hU_n.1 h)]
    · unfold ttbpDelta1
      rw [ite_eq_right (fun h ↦ not_lt.mpr (hq1_le.trans hU_n.1) h),
        ite_eq_right (fun h ↦ not_lt.mpr hU_n.1 h)]
    · exfalso; exact hall n (by omega)
  rw [hstep_sub] at hlt_n
  split_ifs at hlt_n with h2
  · rw [abs_neg, abs_of_pos hv2_pos] at hlt_n
    linarith [min_le_right (ttbpPerronVec1 d) (ttbpPerronVec2 d)]
  · rw [abs_neg, abs_of_pos hv1_pos] at hlt_n
    linarith [min_le_left (ttbpPerronVec1 d) (ttbpPerronVec2 d)]

end TwoTypeBranching

end Papers.arxiv_2206_13695
