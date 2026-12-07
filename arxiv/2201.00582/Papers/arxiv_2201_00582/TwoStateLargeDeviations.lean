module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgio Carugno, Pierpaolo Vivo, Francesco
   Coghi, "Graph-combinatorial approach for large deviations of Markov chains", arXiv:2201.00582
   (v1), https://arxiv.org/abs/2201.00582, DOI: https://doi.org/10.1088/1751-8121/ac79e6.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_00582.TwoStateSpectral
public import Papers.arxiv_2201_00582.SaddlePointSpectral

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Two-State Markov Chain Model: Large-Deviation Action, Minimizers, and Asymptotics

Formalizes the Section 4.3 large-deviation variational analysis of the two-state Markov chain:
splitting the graph entropy `λ₁` into state and link contributions (`λ_{1,states}`, `λ_{1,links}`),
the symmetric two-state action functional, explicit saddle-point minimizers `ν*_{11}`, `ν*_{12}`,
`ν*_{22}`, verification that the minimizer matrix solves `IsSaddlePoint` and evaluates `λ_N[ν*]`
to `twoStateSCGF`, `s → ±∞` localization and entropy asymptotics, and the finite negative maximizer
of `ν*_{22}` for `p = 1/2, q = 9/10`.

## Main declarations

* `Papers.arxiv_2201_00582.twoStateActionGraphStates`,
  `Papers.arxiv_2201_00582.twoStateActionGraphLinks`,
  `Papers.arxiv_2201_00582.actionGraphEntropy_eq_twoState_states_add_links`,
  `Papers.arxiv_2201_00582.twoState_actionFunctional_eq_of_symmetric`.
* `Papers.arxiv_2201_00582.twoStateMinimizer11`,
  `Papers.arxiv_2201_00582.twoStateMinimizer12`,
  `Papers.arxiv_2201_00582.twoStateMinimizer22`,
  `Papers.arxiv_2201_00582.twoStateMinimizerMatrix`,
  `Papers.arxiv_2201_00582.twoStateMinimizer_pos`,
  `Papers.arxiv_2201_00582.twoState_minimizers_sum_eq_one`,
  `Papers.arxiv_2201_00582.twoState_minimizer_symmetry_of_eq`,
  `Papers.arxiv_2201_00582.twoStateMinimizerMatrix_isSaddlePoint`,
  `Papers.arxiv_2201_00582.twoState_actionFunctional_at_minimizer_eq_scgf`.
* `Papers.arxiv_2201_00582.twoState_symm_half_entropy_eq`,
  `Papers.arxiv_2201_00582.tendsto_twoStateMinimizer12_atTop`,
  `Papers.arxiv_2201_00582.tendsto_twoStateMinimizer_diag_atTop`,
  `Papers.arxiv_2201_00582.tendsto_twoStateMinimizers_atBot_of_eq`,
  `Papers.arxiv_2201_00582.tendsto_twoStateMinimizers_atBot_of_lt`,
  `Papers.arxiv_2201_00582.tendsto_twoStateMinimizers_atBot_of_gt`,
  `Papers.arxiv_2201_00582.tendsto_twoState_actionEntropies_atTop`,
  `Papers.arxiv_2201_00582.tendsto_twoState_actionTilting_atBot`,
  `Papers.arxiv_2201_00582.twoStateMinimizer22_exists_max_neg_iff`,
  `Papers.arxiv_2201_00582.twoStateMinimizer22_half_nineTenths_max_neg`.

## Source correspondence

* `arXiv:2201.00582v2` (`Main_Combinatorial.tex`), Section 4.3: `eq:2stateSCGF`,
  `eq:action2states`, `eq:minimisernu11`–`eq:minimisernu22`, `eq:l1states`, `eq:l1links`, and Fig. 4
  (lines 557–632).

## Formalization Notes

* In `Main_Combinatorial.tex` `eq:action2states` (line 606), the logarithmic link entropy prints
  `-log ν_{11} - log ν_{22}`, omitting the linear weights `ν_{11}`, `ν_{22}` and the cross term
  `-2 ν_{12} log ν_{12}`; `twoState_actionFunctional_eq_of_symmetric` formalizes the exact weighted
  formula (see `ErrataWitnesses.lean`).
* In `Main_Combinatorial.tex` line 623, the prose asserts that for `p < q` the maximum of
  `ν*_{22}` occurs at a finite negative value of `s`; `twoStateMinimizer22_exists_max_neg_iff`
  proves the sharp equivalence `(q - p) * (1 - p) < 2 * p ^ 2` for `0 < p < q < 1` (specializing
  to `p = 1/2, q = 9/10` in `twoStateMinimizer22_half_nineTenths_max_neg`), while
  `ErrataWitnesses.lean` provides a counterexample for `p = 1/10, q = 9/10`.
-/

namespace Papers.arxiv_2201_00582

open Filter Finset Matrix Real Topology

public section

section LargeDeviationRegime

private lemma actionGraphEntropy_eq (ν : Matrix (Fin 2) (Fin 2) ℝ) :
    actionGraphEntropy ν =
      ∑ i : Fin 2, ∑ j : Fin 2, ν i j * (Real.log (∑ k : Fin 2, ν i k) - Real.log (ν i j)) :=
  rfl

private lemma actionDynamicsEntropy_eq (P ν : Matrix (Fin 2) (Fin 2) ℝ) :
    actionDynamicsEntropy P ν = ∑ i : Fin 2, ∑ j : Fin 2, Real.log (P i j) * ν i j :=
  rfl

private lemma actionTilting_eq (s ν : Matrix (Fin 2) (Fin 2) ℝ) :
    actionTilting s ν = ∑ i : Fin 2, ∑ j : Fin 2, s i j * ν i j :=
  rfl

private lemma actionConstraints_eq (ν : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) (η : Fin 2 → ℝ) :
    actionConstraints ν ε η =
      ε * ((∑ i : Fin 2, ∑ j : Fin 2, ν i j) - 1) +
        ∑ i : Fin 2, η i * ((∑ j : Fin 2, ν i j) - (∑ j : Fin 2, ν j i)) :=
  rfl

/-- State marginal graph entropy `λ_{1,\mathrm{states}}[ν] = ∑_{i,j} ν_{ij} log(∑_k ν_{ik})`. -/
@[expose] noncomputable def twoStateActionGraphStates (ν : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, ν i j * Real.log (∑ k : Fin 2, ν i k)

theorem twoStateActionGraphStates_def (ν : Matrix (Fin 2) (Fin 2) ℝ) :
    twoStateActionGraphStates ν =
      ∑ i : Fin 2, ∑ j : Fin 2, ν i j * Real.log (∑ k : Fin 2, ν i k) :=
  rfl

/-- Link graph entropy `λ_{1,\mathrm{links}}[ν] = - ∑_{i,j} ν_{ij} log(ν_{ij})`. -/
@[expose] noncomputable def twoStateActionGraphLinks (ν : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  - ∑ i : Fin 2, ∑ j : Fin 2, ν i j * Real.log (ν i j)

theorem twoStateActionGraphLinks_def (ν : Matrix (Fin 2) (Fin 2) ℝ) :
    twoStateActionGraphLinks ν =
      - ∑ i : Fin 2, ∑ j : Fin 2, ν i j * Real.log (ν i j) :=
  rfl

/-- Splitting `λ₁[ν] = λ_{1,\mathrm{states}}[ν] + λ_{1,\mathrm{links}}[ν]`. -/
theorem actionGraphEntropy_eq_twoState_states_add_links (ν : Matrix (Fin 2) (Fin 2) ℝ) :
    actionGraphEntropy ν = twoStateActionGraphStates ν + twoStateActionGraphLinks ν := by
  rw [actionGraphEntropy_eq, twoStateActionGraphStates_def, twoStateActionGraphLinks_def,
    ← sub_eq_add_neg]
  simp only [mul_sub, Finset.sum_sub_distrib]

/-- Two-state variational action functional on symmetric pair measures `ν_{0,1} = ν_{1,0}`,
with linear weights `ν_{11}`, `2 ν_{12}`, `ν_{22}` on the link entropies. -/
theorem twoState_actionFunctional_eq_of_symmetric (p q s : ℝ) (ν : Matrix (Fin 2) (Fin 2) ℝ)
    (hsymm : ν 0 1 = ν 1 0) (ε : ℝ) (η : Fin 2 → ℝ) :
    actionFunctional (twoStateMatrix p q) (twoStateTilt s) ν ε η =
      (ν 0 0 + ν 0 1) * Real.log (ν 0 0 + ν 0 1) +
        (ν 0 1 + ν 1 1) * Real.log (ν 0 1 + ν 1 1) -
        ν 0 0 * Real.log (ν 0 0) - 2 * ν 0 1 * Real.log (ν 0 1) -
        ν 1 1 * Real.log (ν 1 1) +
        ν 0 0 * Real.log (1 - p) + ν 0 1 * (Real.log p + Real.log q) +
        ν 1 1 * Real.log (1 - q) + s * ν 0 1 +
        ε * (ν 0 0 + 2 * ν 0 1 + ν 1 1 - 1) := by
  rw [actionFunctional_def, actionGraphEntropy_eq, actionDynamicsEntropy_eq,
    actionTilting_eq, actionConstraints_eq]
  simp only [Fin.sum_univ_two, twoStateMatrix_apply, twoStateTilt_apply, ↓reduceIte,
    one_ne_zero, zero_ne_one, and_true, and_false, hsymm]
  ring

/-- Explicit saddle-point minimizer component `ν*_{11}(p, q, s)` with `e^{-ε} = Λ_+`. -/
@[expose] noncomputable def twoStateMinimizer11 (p q s : ℝ) : ℝ :=
  let x := twoStateLambdaPlus p q s
  let a := (1 - q)⁻¹ * x - 1
  let b := (1 - p)⁻¹ * x - 1
  a / ((1 - q)⁻¹ * x + 2 * b * a + (1 - p)⁻¹ * x - 2)

theorem twoStateMinimizer11_def (p q s : ℝ) :
    twoStateMinimizer11 p q s =
      let x := twoStateLambdaPlus p q s
      let a := (1 - q)⁻¹ * x - 1
      let b := (1 - p)⁻¹ * x - 1
      a / ((1 - q)⁻¹ * x + 2 * b * a + (1 - p)⁻¹ * x - 2) :=
  rfl

/-- Explicit saddle-point minimizer component `ν*_{12}(p, q, s)` with `e^{-ε} = Λ_+`. -/
@[expose] noncomputable def twoStateMinimizer12 (p q s : ℝ) : ℝ :=
  let x := twoStateLambdaPlus p q s
  let a := (1 - q)⁻¹ * x - 1
  let b := (1 - p)⁻¹ * x - 1
  (b * a) / ((1 - q)⁻¹ * x + 2 * b * a + (1 - p)⁻¹ * x - 2)

theorem twoStateMinimizer12_def (p q s : ℝ) :
    twoStateMinimizer12 p q s =
      let x := twoStateLambdaPlus p q s
      let a := (1 - q)⁻¹ * x - 1
      let b := (1 - p)⁻¹ * x - 1
      (b * a) / ((1 - q)⁻¹ * x + 2 * b * a + (1 - p)⁻¹ * x - 2) :=
  rfl

/-- Explicit saddle-point minimizer component `ν*_{22}(p, q, s)` with `e^{-ε} = Λ_+`. -/
@[expose] noncomputable def twoStateMinimizer22 (p q s : ℝ) : ℝ :=
  let x := twoStateLambdaPlus p q s
  let a := (1 - q)⁻¹ * x - 1
  let b := (1 - p)⁻¹ * x - 1
  b / ((1 - q)⁻¹ * x + 2 * b * a + (1 - p)⁻¹ * x - 2)

theorem twoStateMinimizer22_def (p q s : ℝ) :
    twoStateMinimizer22 p q s =
      let x := twoStateLambdaPlus p q s
      let a := (1 - q)⁻¹ * x - 1
      let b := (1 - p)⁻¹ * x - 1
      b / ((1 - q)⁻¹ * x + 2 * b * a + (1 - p)⁻¹ * x - 2) :=
  rfl

/-- Symmetric `2 × 2` saddle-point minimizer matrix `ν*(p, q, s)` formed from
`twoStateMinimizer11`, `twoStateMinimizer12`, and `twoStateMinimizer22`. -/
@[expose] noncomputable def twoStateMinimizerMatrix (p q s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then twoStateMinimizer11 p q s
    else if i = 1 ∧ j = 1 then twoStateMinimizer22 p q s
    else twoStateMinimizer12 p q s

theorem twoStateMinimizerMatrix_def (p q s : ℝ) :
    twoStateMinimizerMatrix p q s =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then twoStateMinimizer11 p q s
        else if i = 1 ∧ j = 1 then twoStateMinimizer22 p q s
        else twoStateMinimizer12 p q s :=
  rfl

@[simp]
theorem twoStateMinimizerMatrix_apply (p q s : ℝ) (i j : Fin 2) :
    twoStateMinimizerMatrix p q s i j =
      if i = 0 ∧ j = 0 then twoStateMinimizer11 p q s
      else if i = 1 ∧ j = 1 then twoStateMinimizer22 p q s
      else twoStateMinimizer12 p q s :=
  rfl

private lemma abs_sub_lt_sqrt_discriminant {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (s : ℝ) :
    |p - q| < Real.sqrt (twoStateDiscriminant p q s) := by
  have hsq : |p - q| ^ 2 < twoStateDiscriminant p q s := by
    rw [sq_abs, twoStateDiscriminant_def]
    have hpos : 0 < 4 * p * q * Real.exp s := by positivity
    linarith
  exact Real.lt_sqrt_of_sq_lt hsq

private lemma twoStateLambdaPlus_gt_one_sub {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (s : ℝ) :
    1 - p < twoStateLambdaPlus p q s ∧ 1 - q < twoStateLambdaPlus p q s := by
  have habs := abs_sub_lt_sqrt_discriminant hp hq s
  rw [abs_lt] at habs
  rw [twoStateLambdaPlus_def]
  constructor <;> linarith

private lemma twoState_minimizer_factors_pos {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (s : ℝ) :
    0 < (1 - q)⁻¹ * twoStateLambdaPlus p q s - 1 ∧
      0 < (1 - p)⁻¹ * twoStateLambdaPlus p q s - 1 := by
  obtain ⟨h1, h2⟩ := twoStateLambdaPlus_gt_one_sub hp0 hq0 s
  have hq1' : 0 < 1 - q := sub_pos.mpr hq1
  have hp1' : 0 < 1 - p := sub_pos.mpr hp1
  constructor
  · have hmul : (1 : ℝ) < (1 - q)⁻¹ * twoStateLambdaPlus p q s := by
      calc (1 : ℝ) = (1 - q)⁻¹ * (1 - q) := (inv_mul_cancel₀ hq1'.ne').symm
        _ < (1 - q)⁻¹ * twoStateLambdaPlus p q s := mul_lt_mul_of_pos_left h2 (inv_pos.mpr hq1')
    linarith
  · have hmul : (1 : ℝ) < (1 - p)⁻¹ * twoStateLambdaPlus p q s := by
      calc (1 : ℝ) = (1 - p)⁻¹ * (1 - p) := (inv_mul_cancel₀ hp1'.ne').symm
        _ < (1 - p)⁻¹ * twoStateLambdaPlus p q s := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hp1')
    linarith

private lemma twoState_minimizer_denom_pos {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (s : ℝ) :
    0 < (1 - q)⁻¹ * twoStateLambdaPlus p q s +
      2 * ((1 - p)⁻¹ * twoStateLambdaPlus p q s - 1) *
        ((1 - q)⁻¹ * twoStateLambdaPlus p q s - 1) +
      (1 - p)⁻¹ * twoStateLambdaPlus p q s - 2 := by
  obtain ⟨ha, hb⟩ := twoState_minimizer_factors_pos hp0 hp1 hq0 hq1 s
  have hden_eq : (1 - q)⁻¹ * twoStateLambdaPlus p q s +
      2 * ((1 - p)⁻¹ * twoStateLambdaPlus p q s - 1) *
        ((1 - q)⁻¹ * twoStateLambdaPlus p q s - 1) +
      (1 - p)⁻¹ * twoStateLambdaPlus p q s - 2 =
      ((1 - q)⁻¹ * twoStateLambdaPlus p q s - 1) +
        2 * (((1 - p)⁻¹ * twoStateLambdaPlus p q s - 1) *
          ((1 - q)⁻¹ * twoStateLambdaPlus p q s - 1)) +
        ((1 - p)⁻¹ * twoStateLambdaPlus p q s - 1) := by ring
  rw [hden_eq]
  positivity

/-- Strict positivity of the saddle-point minimizer components `ν*_{11}`, `ν*_{12}`, `ν*_{22}`
for `0 < p < 1` and `0 < q < 1`. -/
theorem twoStateMinimizer_pos {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (s : ℝ) :
    0 < twoStateMinimizer11 p q s ∧ 0 < twoStateMinimizer12 p q s ∧
      0 < twoStateMinimizer22 p q s := by
  obtain ⟨ha, hb⟩ := twoState_minimizer_factors_pos hp0 hp1 hq0 hq1 s
  have hden := twoState_minimizer_denom_pos hp0 hp1 hq0 hq1 s
  rw [twoStateMinimizer11_def, twoStateMinimizer12_def, twoStateMinimizer22_def]
  exact ⟨div_pos ha hden, div_pos (mul_pos hb ha) hden, div_pos hb hden⟩

/-- Normalization identity `ν*_{11} + 2 ν*_{12} + ν*_{22} = 1` for `0 < p < 1` and `0 < q < 1`. -/
theorem twoState_minimizers_sum_eq_one {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (s : ℝ) :
    twoStateMinimizer11 p q s + 2 * twoStateMinimizer12 p q s + twoStateMinimizer22 p q s = 1 := by
  have hd0 := (twoState_minimizer_denom_pos hp0 hp1 hq0 hq1 s).ne'
  rw [twoStateMinimizer11_def, twoStateMinimizer12_def, twoStateMinimizer22_def,
    ← mul_div_assoc, ← add_div, ← add_div, div_eq_one_iff_eq hd0]
  ring

/-- Exchange symmetry: when `p = q`, `ν*_{11}(p, q, s) = ν*_{22}(p, q, s)` identically. -/
theorem twoState_minimizer_symmetry_of_eq {p q : ℝ} (hpq : p = q) (s : ℝ) :
    twoStateMinimizer11 p q s = twoStateMinimizer22 p q s := by
  subst hpq; rfl

/-- For `0 < p < 1` and `0 < q < 1`, the explicit minimizer matrix `twoStateMinimizerMatrix p q s`
together with `ε = -twoStateSCGF p q s` (`e^{-ε} = Λ_+`) and the Perron eigenvector log-potentials
`η` solves the Euler–Lagrange saddle-point equations `IsSaddlePoint`. -/
theorem twoStateMinimizerMatrix_isSaddlePoint {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (s : ℝ) :
    let x := twoStateLambdaPlus p q s
    let η : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else -Real.log ((x - (1 - p)) / (p * Real.exp s))
    IsSaddlePoint (twoStateMatrix p q) (twoStateTilt s) (twoStateMinimizerMatrix p q s)
      (-twoStateSCGF p q s) η := by
  intro x η
  have hΔ : 0 ≤ twoStateDiscriminant p q s := twoStateDiscriminant_nonneg hp0.le hq0.le s
  have hxp : 1 - p < x := (twoStateLambdaPlus_gt_one_sub hp0 hq0 s).1
  have hxq : 1 - q < x := (twoStateLambdaPlus_gt_one_sub hp0 hq0 s).2
  have hx_pos : 0 < x := twoStateLambdaPlus_pos hp0.le hp1.le hq0.le hq1.le s
  have hp1_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hq1_pos : 0 < 1 - q := sub_pos.mpr hq1
  have hpe_pos : 0 < p * Real.exp s := by positivity
  have hratio_pos : 0 < (x - (1 - p)) / (p * Real.exp s) := div_pos (sub_pos.mpr hxp) hpe_pos
  have hchar : (x - (1 - p)) * (x - (1 - q)) = p * q * Real.exp s := by
    have hsq := twoStateLambdaPlus_sq hΔ
    change x ^ 2 = (2 - p - q) * x - (1 - p - q + p * q - p * q * Real.exp s) at hsq
    linear_combination hsq
  obtain ⟨ha_pos, hb_pos⟩ := twoState_minimizer_factors_pos hp0 hp1 hq0 hq1 s
  obtain ⟨h11, h12, h22⟩ := twoStateMinimizer_pos hp0 hp1 hq0 hq1 s
  have hsum := twoState_minimizers_sum_eq_one hp0 hp1 hq0 hq1 s
  set a := (1 - q)⁻¹ * x - 1
  set b := (1 - p)⁻¹ * x - 1
  set D := (1 - q)⁻¹ * x + 2 * b * a + (1 - p)⁻¹ * x - 2
  have hD_pos : 0 < D := by
    have : D = a + 2 * (b * a) + b := by simp only [a, b, D]; ring
    rw [this]; positivity
  have hD0 : D ≠ 0 := hD_pos.ne'
  have heps : Real.exp (-(-twoStateSCGF p q s)) = x := by
    rw [neg_neg, twoStateSCGF_def, Real.exp_log hx_pos]
  have heta0 : Real.exp (-η 0) = 1 := by simp [η]
  have heta1 : Real.exp (-η 1) = (x - (1 - p)) / (p * Real.exp s) := by
    simp only [η, one_ne_zero, ↓reduceIte, neg_neg]
    exact Real.exp_log hratio_pos
  rw [isSaddlePoint_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Fin.sum_univ_two, twoStateMinimizerMatrix_apply, ↓reduceIte, zero_ne_one,
      one_ne_zero, and_true, and_false]
    linarith
  · intro i; fin_cases i <;> simp [Fin.sum_univ_two]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [h11, h12, h22]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.sum_univ_two, twoStateMinimizerMatrix_apply, twoState_tiltedMatrix_apply,
        Fin.zero_eta, Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero, and_true, and_false,
        heps, heta0, heta1, twoStateMinimizer11_def, twoStateMinimizer12_def,
        twoStateMinimizer22_def]
    · change a / D = (1 - p) * (1 / (x * 1)) * (a / D + (b * a) / D)
      have hb_eq : b = (x - (1 - p)) / (1 - p) := by
        simp only [b]; field_simp [hp1_pos.ne']
      field_simp [hD0, hx_pos.ne', hp1_pos.ne']
      rw [hb_eq]
      field_simp [hp1_pos.ne']
      ring
    · change (b * a) / D = p * Real.exp s * (((x - (1 - p)) / (p * Real.exp s)) / (x * 1)) *
        (a / D + (b * a) / D)
      have hb_eq : b = (x - (1 - p)) / (1 - p) := by
        simp only [b]; field_simp [hp1_pos.ne']
      rw [hb_eq]
      field_simp [hD0, hx_pos.ne', hpe_pos.ne', hp1_pos.ne']
      ring
    · change (b * a) / D = q * (1 / (x * ((x - (1 - p)) / (p * Real.exp s)))) *
        ((b * a) / D + b / D)
      have ha_eq : a = (x - (1 - q)) / (1 - q) := by
        simp only [a]; field_simp [hq1_pos.ne']
      rw [ha_eq]
      field_simp [hD0, hx_pos.ne', hq1_pos.ne', (sub_pos.mpr hxp).ne', hpe_pos.ne']
      linear_combination x * hchar
    · have ha_eq : a = (x - (1 - q)) / (1 - q) := by
        simp only [a]; field_simp [hq1_pos.ne']
      change b / D = (1 - q) *
        (((x - (1 - p)) / (p * Real.exp s)) / (x * ((x - (1 - p)) / (p * Real.exp s)))) *
        ((b * a) / D + b / D)
      rw [ha_eq]
      field_simp [hD0, hx_pos.ne', hq1_pos.ne', (sub_pos.mpr hxp).ne', hpe_pos.ne']
      ring

/-- At the explicit minimizer `twoStateMinimizerMatrix p q s`, the variational action functional
evaluates to `twoStateSCGF p q s = log Λ_+`. -/
theorem twoState_actionFunctional_at_minimizer_eq_scgf {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (s : ℝ) :
    let x := twoStateLambdaPlus p q s
    let η : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else -Real.log ((x - (1 - p)) / (p * Real.exp s))
    actionFunctional (twoStateMatrix p q) (twoStateTilt s) (twoStateMinimizerMatrix p q s)
      (-twoStateSCGF p q s) η = twoStateSCGF p q s := by
  intro x η
  have hsp := twoStateMinimizerMatrix_isSaddlePoint hp0 hp1 hq0 hq1 s
  have hP : ∀ i j : Fin 2, 0 < twoStateMatrix p q i j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp <;> linarith
  simpa using saddlePoint_action_eq_neg_eps hsp hP

private theorem twoStateLambdaPlus_swap (p q s : ℝ) :
    twoStateLambdaPlus q p s = twoStateLambdaPlus p q s := by
  rw [twoStateLambdaPlus_def, twoStateLambdaPlus_def, twoStateDiscriminant_def,
    twoStateDiscriminant_def]
  have h1 : 2 - q - p = 2 - p - q := by ring
  have h2 : (q - p) ^ 2 + 4 * q * p * Real.exp s = (p - q) ^ 2 + 4 * p * q * Real.exp s := by ring
  rw [h1, h2]

private theorem twoStateMinimizer11_swap (p q s : ℝ) :
    twoStateMinimizer11 q p s = twoStateMinimizer22 p q s := by
  rw [twoStateMinimizer11_def, twoStateMinimizer22_def]
  dsimp only; rw [twoStateLambdaPlus_swap]; congr 1; ring

private theorem twoStateMinimizer22_swap (p q s : ℝ) :
    twoStateMinimizer22 q p s = twoStateMinimizer11 p q s := by
  rw [twoStateMinimizer22_def, twoStateMinimizer11_def]
  dsimp only; rw [twoStateLambdaPlus_swap]; congr 1; ring

private theorem twoStateMinimizer12_swap (p q s : ℝ) :
    twoStateMinimizer12 q p s = twoStateMinimizer12 p q s := by
  rw [twoStateMinimizer12_def, twoStateMinimizer12_def]
  dsimp only; rw [twoStateLambdaPlus_swap]
  have hnum : ((1 - q)⁻¹ * twoStateLambdaPlus p q s - 1) *
      ((1 - p)⁻¹ * twoStateLambdaPlus p q s - 1) =
      ((1 - p)⁻¹ * twoStateLambdaPlus p q s - 1) *
      ((1 - q)⁻¹ * twoStateLambdaPlus p q s - 1) := mul_comm _ _
  have hden : (1 - p)⁻¹ * twoStateLambdaPlus p q s +
      2 * ((1 - q)⁻¹ * twoStateLambdaPlus p q s - 1) *
        ((1 - p)⁻¹ * twoStateLambdaPlus p q s - 1) +
      (1 - q)⁻¹ * twoStateLambdaPlus p q s - 2 =
      (1 - q)⁻¹ * twoStateLambdaPlus p q s +
        2 * ((1 - p)⁻¹ * twoStateLambdaPlus p q s - 1) *
          ((1 - q)⁻¹ * twoStateLambdaPlus p q s - 1) +
        (1 - p)⁻¹ * twoStateLambdaPlus p q s - 2 := by ring
  rw [hnum, hden]

/-- For symmetric parameters `p = q = 1/2`, `λ_{1,\mathrm{states}}` and `λ₂` evaluated at `ν*`
both equal `-log 2` independently of `s`. -/
theorem twoState_symm_half_entropy_eq (s : ℝ) :
    let ν := twoStateMinimizerMatrix (1 / 2) (1 / 2) s
    twoStateActionGraphStates ν = -Real.log 2 ∧
      actionDynamicsEntropy (twoStateMatrix (1 / 2) (1 / 2)) ν = -Real.log 2 := by
  intro ν
  have hsymm : twoStateMinimizer11 (1 / 2) (1 / 2) s = twoStateMinimizer22 (1 / 2) (1 / 2) s := rfl
  have hsum : twoStateMinimizer11 (1 / 2) (1 / 2) s +
      2 * twoStateMinimizer12 (1 / 2) (1 / 2) s +
      twoStateMinimizer22 (1 / 2) (1 / 2) s = 1 :=
    twoState_minimizers_sum_eq_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) s
  have hhalf : twoStateMinimizer11 (1 / 2) (1 / 2) s +
      twoStateMinimizer12 (1 / 2) (1 / 2) s = 1 / 2 := by linarith
  have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  constructor
  · rw [twoStateActionGraphStates_def]
    simp only [ν, Fin.sum_univ_two, twoStateMinimizerMatrix_apply, ↓reduceIte, zero_ne_one,
      one_ne_zero, and_true, and_false, ← hsymm]
    rw [add_comm (twoStateMinimizer12 (1 / 2) (1 / 2) s), hhalf, hlog_half]
    linear_combination -2 * Real.log 2 * hhalf
  · rw [actionDynamicsEntropy_eq]
    simp only [ν, Fin.sum_univ_two, twoStateMatrix_apply, twoStateMinimizerMatrix_apply,
      ↓reduceIte, zero_ne_one, one_ne_zero, and_true, and_false, ← hsymm]
    have h12 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rw [h12, hlog_half]
    linear_combination -2 * Real.log 2 * hhalf

private lemma tendsto_twoStateLambdaPlus_atTop {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Tendsto (fun s : ℝ ↦ twoStateLambdaPlus p q s) atTop atTop := by
  have hdisc : Tendsto (fun s : ℝ ↦ twoStateDiscriminant p q s) atTop atTop := by
    have hmul : Tendsto (fun s : ℝ ↦ (4 * p * q) * Real.exp s) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) Real.tendsto_exp_atTop
    exact tendsto_atTop_add_const_left atTop ((p - q) ^ 2) hmul
  have hsqrt : Tendsto (fun s : ℝ ↦ Real.sqrt (twoStateDiscriminant p q s)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hdisc
  have hshift : Tendsto (fun s : ℝ ↦ (2 - p - q) + Real.sqrt (twoStateDiscriminant p q s))
      atTop atTop :=
    tendsto_atTop_add_const_left atTop (2 - p - q) hsqrt
  have hdiv : Tendsto (fun s : ℝ ↦ (2 - p - q + Real.sqrt (twoStateDiscriminant p q s)) * (1 / 2))
      atTop atTop :=
    Tendsto.atTop_mul_const (by norm_num) hshift
  refine hdiv.congr fun s ↦ ?_
  rw [twoStateLambdaPlus_def]; ring

private lemma tendsto_twoStateLambdaPlus_atBot (p q : ℝ) :
    Tendsto (fun s : ℝ ↦ twoStateLambdaPlus p q s) atBot
      (nhds ((2 - p - q + |p - q|) / 2)) := by
  have hdisc : Tendsto (fun s : ℝ ↦ twoStateDiscriminant p q s) atBot (nhds ((p - q) ^ 2)) := by
    have hmul : Tendsto (fun s : ℝ ↦ (4 * p * q) * Real.exp s) atBot (nhds ((4 * p * q) * 0)) :=
      Real.tendsto_exp_atBot.const_mul (4 * p * q)
    have hadd : Tendsto (fun s : ℝ ↦ (p - q) ^ 2 + (4 * p * q) * Real.exp s) atBot
        (nhds ((p - q) ^ 2 + 0)) := by
      simpa using hmul.const_add ((p - q) ^ 2)
    simpa [twoStateDiscriminant_def] using hadd
  have hsqrt : Tendsto (fun s : ℝ ↦ Real.sqrt (twoStateDiscriminant p q s)) atBot
      (nhds (Real.sqrt ((p - q) ^ 2))) :=
    (Real.continuous_sqrt.tendsto _).comp hdisc
  rw [Real.sqrt_sq_eq_abs] at hsqrt
  exact (hsqrt.const_add (2 - p - q)).div_const 2

/-- High-tilt asymptotic (`s → +∞`): `ν*_{12}(p, q, s) → 1 / 2` for `0 < p < 1`, `0 < q < 1`. -/
theorem tendsto_twoStateMinimizer12_atTop {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (twoStateMinimizer12 p q) atTop (nhds (1 / 2)) := by
  have hΛ := tendsto_twoStateLambdaPlus_atTop hp0 hq0
  have ha : Tendsto (fun s : ℝ ↦ (1 - q)⁻¹ * twoStateLambdaPlus p q s - 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1)
      (Tendsto.const_mul_atTop (inv_pos.mpr (by linarith)) hΛ)
  have hb : Tendsto (fun s : ℝ ↦ (1 - p)⁻¹ * twoStateLambdaPlus p q s - 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1)
      (Tendsto.const_mul_atTop (inv_pos.mpr (by linarith)) hΛ)
  have hden : Tendsto (fun s : ℝ ↦
      ((1 - p)⁻¹ * twoStateLambdaPlus p q s - 1)⁻¹ + 2 +
        ((1 - q)⁻¹ * twoStateLambdaPlus p q s - 1)⁻¹) atTop (nhds (0 + 2 + 0)) :=
    ((tendsto_inv_atTop_zero.comp hb).add_const 2).add (tendsto_inv_atTop_zero.comp ha)
  rw [zero_add, add_zero] at hden
  have hinv : Tendsto (fun s : ℝ ↦
      1 / (((1 - p)⁻¹ * twoStateLambdaPlus p q s - 1)⁻¹ + 2 +
        ((1 - q)⁻¹ * twoStateLambdaPlus p q s - 1)⁻¹)) atTop (nhds (1 / 2)) :=
    tendsto_const_nhds.div hden (by norm_num)
  refine hinv.congr fun s ↦ ?_
  obtain ⟨ha_pos, hb_pos⟩ := twoState_minimizer_factors_pos hp0 hp1 hq0 hq1 s
  set a := (1 - q)⁻¹ * twoStateLambdaPlus p q s - 1
  set b := (1 - p)⁻¹ * twoStateLambdaPlus p q s - 1
  have hd1 : b⁻¹ + 2 + a⁻¹ ≠ 0 := by positivity
  have hd2 : (1 - q)⁻¹ * twoStateLambdaPlus p q s + 2 * b * a +
      (1 - p)⁻¹ * twoStateLambdaPlus p q s - 2 ≠ 0 := by
    have : (1 - q)⁻¹ * twoStateLambdaPlus p q s + 2 * b * a +
        (1 - p)⁻¹ * twoStateLambdaPlus p q s - 2 = a + 2 * (b * a) + b := by simp [a, b]; ring
    rw [this]; positivity
  rw [twoStateMinimizer12_def]
  dsimp only
  rw [div_eq_div_iff hd1 hd2]
  have hid : (b * a) * (b⁻¹ + 2 + a⁻¹) = a + 2 * (b * a) + b := by
    calc (b * a) * (b⁻¹ + 2 + a⁻¹)
        = (b * b⁻¹) * a + 2 * (b * a) + b * (a * a⁻¹) := by ring
      _ = 1 * a + 2 * (b * a) + b * 1 := by
          rw [mul_inv_cancel₀ hb_pos.ne', mul_inv_cancel₀ ha_pos.ne']
      _ = a + 2 * (b * a) + b := by ring
  rw [hid]
  simp only [a, b]; ring

/-- High-tilt asymptotic (`s → +∞`): `ν*_{11}(p, q, s) → 0` and `ν*_{22}(p, q, s) → 0` for
`0 < p < 1`, `0 < q < 1`. -/
theorem tendsto_twoStateMinimizer_diag_atTop {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (twoStateMinimizer11 p q) atTop (nhds 0) ∧
      Tendsto (twoStateMinimizer22 p q) atTop (nhds 0) := by
  have h12 := tendsto_twoStateMinimizer12_atTop hp0 hp1 hq0 hq1
  have hupper : Tendsto (fun s : ℝ ↦ 1 - 2 * twoStateMinimizer12 p q s) atTop
      (nhds (1 - 2 * (1 / 2))) :=
    (h12.const_mul 2).const_sub 1
  rw [show (1 : ℝ) - 2 * (1 / 2) = 0 by ring] at hupper
  have hsqueeze : ∀ f : ℝ → ℝ, (∀ s, 0 ≤ f s ∧ f s ≤ 1 - 2 * twoStateMinimizer12 p q s) →
      Tendsto f atTop (nhds 0) := fun f hf ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun s ↦ (hf s).1) (fun s ↦ (hf s).2)
  refine ⟨hsqueeze _ fun s ↦ ?_, hsqueeze _ fun s ↦ ?_⟩
  · obtain ⟨h1, _, _⟩ := twoStateMinimizer_pos hp0 hp1 hq0 hq1 s
    have hsum := twoState_minimizers_sum_eq_one hp0 hp1 hq0 hq1 s
    exact ⟨h1.le, by linarith⟩
  · obtain ⟨_, _, h3⟩ := twoStateMinimizer_pos hp0 hp1 hq0 hq1 s
    have hsum := twoState_minimizers_sum_eq_one hp0 hp1 hq0 hq1 s
    exact ⟨h3.le, by linarith⟩

/-- Low-tilt asymptotic (`s → -∞`) in the symmetric case `p = q`: both `ν*_{11}(p, q, s)` and
`ν*_{22}(p, q, s)` converge to `1 / 2`, while `ν*_{12}(p, q, s) → 0`. -/
theorem tendsto_twoStateMinimizers_atBot_of_eq {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hpq : p = q) :
    Tendsto (twoStateMinimizer11 p q) atBot (nhds (1 / 2)) ∧
      Tendsto (twoStateMinimizer22 p q) atBot (nhds (1 / 2)) ∧
      Tendsto (twoStateMinimizer12 p q) atBot (nhds 0) := by
  subst hpq
  have hΛ := tendsto_twoStateLambdaPlus_atBot p p
  rw [sub_self, abs_zero, add_zero, show (2 - p - p) / 2 = 1 - p by ring] at hΛ
  have hp1' : 1 - p ≠ 0 := by linarith
  have ha : Tendsto (fun s : ℝ ↦ (1 - p)⁻¹ * twoStateLambdaPlus p p s - 1) atBot (nhds 0) := by
    have hmul := hΛ.const_mul (1 - p)⁻¹
    rw [inv_mul_cancel₀ hp1'] at hmul
    simpa using hmul.sub_const 1
  have hden : Tendsto (fun s : ℝ ↦ 2 * (1 + ((1 - p)⁻¹ * twoStateLambdaPlus p p s - 1))) atBot
      (nhds (2 * (1 + 0))) :=
    (ha.const_add 1).const_mul 2
  rw [add_zero, mul_one] at hden
  have h11 : Tendsto (twoStateMinimizer11 p p) atBot (nhds (1 / 2)) := by
    have hinv : Tendsto (fun s : ℝ ↦ 1 / (2 * (1 + ((1 - p)⁻¹ * twoStateLambdaPlus p p s - 1))))
        atBot (nhds (1 / 2)) :=
      tendsto_const_nhds.div hden (by norm_num)
    refine hinv.congr fun s ↦ ?_
    obtain ⟨ha_pos, _⟩ := twoState_minimizer_factors_pos hp0 hp1 hp0 hp1 s
    set a := (1 - p)⁻¹ * twoStateLambdaPlus p p s - 1
    have hd1 : 2 * (1 + a) ≠ 0 := by positivity
    have hd2 : (1 - p)⁻¹ * twoStateLambdaPlus p p s + 2 * a * a +
        (1 - p)⁻¹ * twoStateLambdaPlus p p s - 2 ≠ 0 := by
      have : (1 - p)⁻¹ * twoStateLambdaPlus p p s + 2 * a * a +
          (1 - p)⁻¹ * twoStateLambdaPlus p p s - 2 = 2 * a * (1 + a) := by simp [a]; ring
      rw [this]; positivity
    rw [twoStateMinimizer11_def]; dsimp only; rw [div_eq_div_iff hd1 hd2]; simp only [a]; ring
  have h22 : Tendsto (twoStateMinimizer22 p p) atBot (nhds (1 / 2)) :=
    h11.congr fun s ↦ twoState_minimizer_symmetry_of_eq rfl s
  have h12 : Tendsto (twoStateMinimizer12 p p) atBot (nhds 0) := by
    have hsub : Tendsto (fun s : ℝ ↦
        (1 - twoStateMinimizer11 p p s - twoStateMinimizer22 p p s) / 2) atBot
        (nhds ((1 - (1 / 2) - (1 / 2)) / 2)) :=
      ((h11.const_sub 1).sub h22).div_const 2
    rw [show (1 - (1 / 2 : ℝ) - (1 / 2)) / 2 = 0 by ring] at hsub
    refine hsub.congr fun s ↦ ?_
    have hsum := twoState_minimizers_sum_eq_one hp0 hp1 hp0 hp1 s
    linarith
  exact ⟨h11, h22, h12⟩

/-- Low-tilt asymptotic (`s → -∞`) when `p < q`: the chain localizes on state `1` (`0` in `Fin 2`),
with `ν*_{11}(p, q, s) → 1`, `ν*_{12}(p, q, s) → 0`, and `ν*_{22}(p, q, s) → 0`. -/
theorem tendsto_twoStateMinimizers_atBot_of_lt {p q : ℝ} (hq1 : q < 1) (hlt : p < q) :
    Tendsto (twoStateMinimizer11 p q) atBot (nhds 1) ∧
      Tendsto (twoStateMinimizer12 p q) atBot (nhds 0) ∧
      Tendsto (twoStateMinimizer22 p q) atBot (nhds 0) := by
  have hΛ := tendsto_twoStateLambdaPlus_atBot p q
  rw [abs_of_neg (sub_neg.mpr hlt), show (2 - p - q + -(p - q)) / 2 = 1 - p by ring] at hΛ
  have hp1' : 1 - p ≠ 0 := by linarith
  have hq1' : 1 - q ≠ 0 := by linarith
  have ha : Tendsto (fun s : ℝ ↦ (1 - q)⁻¹ * twoStateLambdaPlus p q s - 1) atBot
      (nhds ((1 - q)⁻¹ * (1 - p) - 1)) :=
    (hΛ.const_mul (1 - q)⁻¹).sub_const 1
  have hb : Tendsto (fun s : ℝ ↦ (1 - p)⁻¹ * twoStateLambdaPlus p q s - 1) atBot (nhds 0) := by
    have hmul := hΛ.const_mul (1 - p)⁻¹
    rw [inv_mul_cancel₀ hp1'] at hmul
    simpa using hmul.sub_const 1
  have ha_lim : (1 - q)⁻¹ * (1 - p) - 1 ≠ 0 := by
    have hgt : (1 : ℝ) < (1 - q)⁻¹ * (1 - p) := by
      calc (1 : ℝ) = (1 - q)⁻¹ * (1 - q) := (inv_mul_cancel₀ hq1').symm
        _ < (1 - q)⁻¹ * (1 - p) :=
          mul_lt_mul_of_pos_left (sub_lt_sub_left hlt 1) (inv_pos.mpr (sub_pos.mpr hq1))
    exact (sub_pos.mpr hgt).ne'
  have hden : Tendsto (fun s : ℝ ↦
      (1 - q)⁻¹ * twoStateLambdaPlus p q s +
        2 * ((1 - p)⁻¹ * twoStateLambdaPlus p q s - 1) *
          ((1 - q)⁻¹ * twoStateLambdaPlus p q s - 1) +
        (1 - p)⁻¹ * twoStateLambdaPlus p q s - 2) atBot
      (nhds (((1 - q)⁻¹ * (1 - p) - 1) + 2 * (0 * ((1 - q)⁻¹ * (1 - p) - 1)) + 0)) := by
    have h1 : Tendsto (fun s : ℝ ↦
        ((1 - q)⁻¹ * twoStateLambdaPlus p q s - 1) +
          2 * (((1 - p)⁻¹ * twoStateLambdaPlus p q s - 1) *
            ((1 - q)⁻¹ * twoStateLambdaPlus p q s - 1)) +
          ((1 - p)⁻¹ * twoStateLambdaPlus p q s - 1)) atBot
        (nhds (((1 - q)⁻¹ * (1 - p) - 1) + 2 * (0 * ((1 - q)⁻¹ * (1 - p) - 1)) + 0)) :=
      (ha.add ((hb.mul ha).const_mul 2)).add hb
    refine h1.congr fun s ↦ by ring
  rw [zero_mul, mul_zero, add_zero, add_zero] at hden
  have h11 : Tendsto (twoStateMinimizer11 p q) atBot (nhds 1) := by
    have hdiv := ha.div hden ha_lim; rw [div_self ha_lim] at hdiv; exact hdiv
  have h12 : Tendsto (twoStateMinimizer12 p q) atBot (nhds 0) := by
    have hdiv := (hb.mul ha).div hden ha_lim; rw [zero_mul, zero_div] at hdiv; exact hdiv
  have h22 : Tendsto (twoStateMinimizer22 p q) atBot (nhds 0) := by
    have hdiv := hb.div hden ha_lim; rw [zero_div] at hdiv; exact hdiv
  exact ⟨h11, h12, h22⟩

/-- Low-tilt asymptotic (`s → -∞`) when `q < p`: the chain localizes on state `2` (`1` in `Fin 2`),
with `ν*_{22}(p, q, s) → 1`, `ν*_{11}(p, q, s) → 0`, and `ν*_{12}(p, q, s) → 0`. -/
theorem tendsto_twoStateMinimizers_atBot_of_gt {p q : ℝ} (hp1 : p < 1) (hgt : q < p) :
    Tendsto (twoStateMinimizer22 p q) atBot (nhds 1) ∧
      Tendsto (twoStateMinimizer11 p q) atBot (nhds 0) ∧
      Tendsto (twoStateMinimizer12 p q) atBot (nhds 0) := by
  obtain ⟨h11, h12, h22⟩ := tendsto_twoStateMinimizers_atBot_of_lt hp1 hgt
  refine ⟨h11.congr fun s ↦ twoStateMinimizer11_swap p q s,
    h22.congr fun s ↦ twoStateMinimizer22_swap p q s,
    h12.congr fun s ↦ twoStateMinimizer12_swap p q s⟩

private lemma twoStateActionGraphStates_formula (p q s : ℝ) :
    twoStateActionGraphStates (twoStateMinimizerMatrix p q s) =
      (twoStateMinimizer11 p q s + twoStateMinimizer12 p q s) *
          Real.log (twoStateMinimizer11 p q s + twoStateMinimizer12 p q s) +
        (twoStateMinimizer12 p q s + twoStateMinimizer22 p q s) *
          Real.log (twoStateMinimizer12 p q s + twoStateMinimizer22 p q s) := by
  rw [twoStateActionGraphStates_def]
  simp only [Fin.sum_univ_two, twoStateMinimizerMatrix_apply, ↓reduceIte, zero_ne_one,
    one_ne_zero, and_true, and_false]
  ring

private lemma twoStateActionGraphLinks_formula (p q s : ℝ) :
    twoStateActionGraphLinks (twoStateMinimizerMatrix p q s) =
      -(twoStateMinimizer11 p q s * Real.log (twoStateMinimizer11 p q s) +
        2 * (twoStateMinimizer12 p q s * Real.log (twoStateMinimizer12 p q s)) +
        twoStateMinimizer22 p q s * Real.log (twoStateMinimizer22 p q s)) := by
  rw [twoStateActionGraphLinks_def]
  simp only [Fin.sum_univ_two, twoStateMinimizerMatrix_apply, ↓reduceIte, zero_ne_one,
    one_ne_zero, and_true, and_false]
  ring

private lemma tendsto_mul_log_at {L : Filter ℝ} {f : ℝ → ℝ} {c : ℝ} (hf : Tendsto f L (nhds c)) :
    Tendsto (fun s ↦ f s * Real.log (f s)) L (nhds (c * Real.log c)) :=
  (Real.continuous_mul_log.tendsto c).comp hf

/-- High-tilt entropy and tilting asymptotics (`s → +∞`): `λ_{1,\mathrm{states}} → -log 2`,
`λ_{1,\mathrm{links}} → log 2`, so `λ₁ = λ_{1,\mathrm{states}} + λ_{1,\mathrm{links}} → 0`,
while the tilting term `λ₃ = s · ν*_{12} → +∞`. -/
theorem tendsto_twoState_actionEntropies_atTop {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun s ↦ twoStateActionGraphStates (twoStateMinimizerMatrix p q s)) atTop
        (nhds (-Real.log 2)) ∧
      Tendsto (fun s ↦ twoStateActionGraphLinks (twoStateMinimizerMatrix p q s)) atTop
        (nhds (Real.log 2)) ∧
      Tendsto (fun s ↦ actionGraphEntropy (twoStateMinimizerMatrix p q s)) atTop (nhds 0) ∧
      Tendsto (fun s ↦ actionTilting (twoStateTilt s) (twoStateMinimizerMatrix p q s)) atTop
        atTop := by
  have h12 := tendsto_twoStateMinimizer12_atTop hp0 hp1 hq0 hq1
  obtain ⟨h11, h22⟩ := tendsto_twoStateMinimizer_diag_atTop hp0 hp1 hq0 hq1
  have hlog2 : (1 / 2 : ℝ) * Real.log (1 / 2) + (1 / 2 : ℝ) * Real.log (1 / 2) = -Real.log 2 := by
    rw [one_div, Real.log_inv]; ring
  have hst : Tendsto (fun s ↦ twoStateActionGraphStates (twoStateMinimizerMatrix p q s)) atTop
      (nhds (-Real.log 2)) := by
    simp_rw [twoStateActionGraphStates_formula]
    rw [← hlog2]
    exact (tendsto_mul_log_at (by simpa using h11.add h12)).add
      (tendsto_mul_log_at (by simpa using h12.add h22))
  have hlk : Tendsto (fun s ↦ twoStateActionGraphLinks (twoStateMinimizerMatrix p q s)) atTop
      (nhds (Real.log 2)) := by
    simp_rw [twoStateActionGraphLinks_formula]
    have hlim : -(0 * Real.log 0 + 2 * ((1 / 2 : ℝ) * Real.log (1 / 2)) + 0 * Real.log 0) =
        Real.log 2 := by
      rw [one_div, Real.log_inv]; ring
    rw [← hlim]
    exact (((tendsto_mul_log_at h11).add ((tendsto_mul_log_at h12).const_mul 2)).add
      (tendsto_mul_log_at h22)).neg
  have hg : Tendsto (fun s ↦ actionGraphEntropy (twoStateMinimizerMatrix p q s)) atTop
      (nhds 0) := by
    simp_rw [actionGraphEntropy_eq_twoState_states_add_links]
    simpa using hst.add hlk
  have ht : Tendsto (fun s ↦ actionTilting (twoStateTilt s) (twoStateMinimizerMatrix p q s)) atTop
      atTop := by
    have heq : ∀ s : ℝ, actionTilting (twoStateTilt s) (twoStateMinimizerMatrix p q s) =
        s * twoStateMinimizer12 p q s := by
      intro s
      simp [actionTilting_eq, Fin.sum_univ_two, twoStateTilt_apply, twoStateMinimizerMatrix_apply]
    simp_rw [heq]
    exact Tendsto.atTop_mul_pos (by norm_num) tendsto_id h12
  exact ⟨hst, hlk, hg, ht⟩

/-- Low-tilt tilting asymptotics (`s → -∞`): `λ₃[ν*(s)] = s · ν*_{12} → 0` for all `0 < p < 1`,
`0 < q < 1`. -/
theorem tendsto_twoState_actionTilting_atBot {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun s ↦ actionTilting (twoStateTilt s) (twoStateMinimizerMatrix p q s)) atBot
      (nhds 0) := by
  have heq : ∀ s : ℝ, actionTilting (twoStateTilt s) (twoStateMinimizerMatrix p q s) =
      s * twoStateMinimizer12 p q s := fun s ↦ by
    simp [actionTilting_eq, Fin.sum_univ_two, twoStateTilt_apply, twoStateMinimizerMatrix_apply]
  simp_rw [heq]
  set m : ℝ := max (1 - p) (1 - q)
  have hm_pos : 0 < m := lt_max_of_lt_left (sub_pos.mpr hp1)
  set C : ℝ := m⁻¹ * Real.sqrt (p * q)
  have hC_nn : 0 ≤ C := by positivity
  have hbound : ∀ s : ℝ, twoStateMinimizer12 p q s ≤ C * Real.exp (s / 2) := by
    intro s
    obtain ⟨ha_pos, hb_pos⟩ := twoState_minimizer_factors_pos hp0 hp1 hq0 hq1 s
    set a := (1 - q)⁻¹ * twoStateLambdaPlus p q s - 1
    set b := (1 - p)⁻¹ * twoStateLambdaPlus p q s - 1
    have hD : 0 < a + 2 * (b * a) + b := by positivity
    have hle_a : twoStateMinimizer12 p q s ≤ a := by
      rw [twoStateMinimizer12_def]; dsimp only
      have hden_eq : (1 - q)⁻¹ * twoStateLambdaPlus p q s + 2 * b * a +
          (1 - p)⁻¹ * twoStateLambdaPlus p q s - 2 = a + 2 * (b * a) + b := by simp [a, b]; ring
      change (b * a) / ((1 - q)⁻¹ * twoStateLambdaPlus p q s + 2 * b * a +
          (1 - p)⁻¹ * twoStateLambdaPlus p q s - 2) ≤ a
      rw [hden_eq, div_le_iff₀ hD]
      nlinarith [mul_pos hb_pos ha_pos]
    have hle_b : twoStateMinimizer12 p q s ≤ b := by
      rw [twoStateMinimizer12_def]; dsimp only
      have hden_eq : (1 - q)⁻¹ * twoStateLambdaPlus p q s + 2 * b * a +
          (1 - p)⁻¹ * twoStateLambdaPlus p q s - 2 = a + 2 * (b * a) + b := by simp [a, b]; ring
      change (b * a) / ((1 - q)⁻¹ * twoStateLambdaPlus p q s + 2 * b * a +
          (1 - p)⁻¹ * twoStateLambdaPlus p q s - 2) ≤ b
      rw [hden_eq, div_le_iff₀ hD]
      nlinarith [mul_pos hb_pos ha_pos]
    have hdiff_le : twoStateLambdaPlus p q s - (2 - p - q + |p - q|) / 2 ≤
        Real.sqrt (p * q) * Real.exp (s / 2) := by
      have hsqrt_le : Real.sqrt (twoStateDiscriminant p q s) ≤
          |p - q| + Real.sqrt (4 * p * q * Real.exp s) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [twoStateDiscriminant_def]
        have hsq : (|p - q| + Real.sqrt (4 * p * q * Real.exp s)) ^ 2 =
            (p - q) ^ 2 + 2 * |p - q| * Real.sqrt (4 * p * q * Real.exp s) +
              (4 * p * q * Real.exp s) := by
          rw [add_sq, sq_abs, Real.sq_sqrt (by positivity)]
        have hcross : 0 ≤ 2 * |p - q| * Real.sqrt (4 * p * q * Real.exp s) := by positivity
        linarith
      have h4 : Real.sqrt (4 * p * q * Real.exp s) =
          2 * (Real.sqrt (p * q) * Real.exp (s / 2)) := by
        have hmul : 4 * p * q * Real.exp s = (2 * (Real.sqrt (p * q) * Real.exp (s / 2))) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
          norm_num; ring_nf
        rw [hmul, Real.sqrt_sq (by positivity)]
      rw [twoStateLambdaPlus_def]
      linarith
    have hm_eq : m = (2 - p - q + |p - q|) / 2 := by
      dsimp only [m]
      rcases le_total p q with hpq | hqp
      · rw [max_eq_left (by linarith), abs_of_nonpos (sub_nonpos.mpr hpq)]; ring
      · rw [max_eq_right (by linarith), abs_of_nonneg (sub_nonneg.mpr hqp)]; ring
    have hm_le : twoStateMinimizer12 p q s ≤ m⁻¹ * (twoStateLambdaPlus p q s - m) := by
      rcases le_total p q with hpq | hqp
      · have hm1 : m = 1 - p := max_eq_left (by linarith)
        rw [hm1]
        calc twoStateMinimizer12 p q s ≤ b := hle_b
          _ = (1 - p)⁻¹ * (twoStateLambdaPlus p q s - (1 - p)) := by
            simp only [b]; field_simp [(sub_pos.mpr hp1).ne']
      · have hm2 : m = 1 - q := max_eq_right (by linarith)
        rw [hm2]
        calc twoStateMinimizer12 p q s ≤ a := hle_a
          _ = (1 - q)⁻¹ * (twoStateLambdaPlus p q s - (1 - q)) := by
            simp only [a]; field_simp [(sub_pos.mpr hq1).ne']
    calc twoStateMinimizer12 p q s
        ≤ m⁻¹ * (twoStateLambdaPlus p q s - m) := hm_le
      _ ≤ m⁻¹ * (Real.sqrt (p * q) * Real.exp (s / 2)) :=
        mul_le_mul_of_nonneg_left (hm_eq ▸ hdiff_le) (inv_nonneg.mpr hm_pos.le)
      _ = C * Real.exp (s / 2) := by simp [C, mul_assoc]
  have hexp_half : Tendsto (fun s : ℝ ↦ s * Real.exp (s / 2)) atBot (nhds 0) := by
    have ht := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hcomp : Tendsto (fun s : ℝ ↦ (-s / 2) ^ 1 * Real.exp (-(-s / 2))) atBot (nhds 0) :=
      ht.comp ((tendsto_neg_atBot_atTop).atTop_div_const (by norm_num))
    have hmul : Tendsto (fun s : ℝ ↦ (-2 : ℝ) * ((-s / 2) ^ 1 * Real.exp (-(-s / 2)))) atBot
        (nhds ((-2 : ℝ) * 0)) := hcomp.const_mul (-2)
    rw [mul_zero] at hmul
    refine hmul.congr fun s ↦ ?_
    rw [pow_one, neg_div, neg_neg]
    ring
  have hlower : Tendsto (fun s : ℝ ↦ C * (s * Real.exp (s / 2))) atBot (nhds 0) := by
    simpa using hexp_half.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_le_atBot 0] with s hs
    calc C * (s * Real.exp (s / 2)) = s * (C * Real.exp (s / 2)) := by ring
      _ ≤ s * twoStateMinimizer12 p q s := mul_le_mul_of_nonpos_left (hbound s) hs
  · filter_upwards [eventually_le_atBot 0] with s hs
    exact mul_nonpos_of_nonpos_of_nonneg hs (twoStateMinimizer_pos hp0 hp1 hq0 hq1 s).2.1.le

/-- Low-tilt entropy asymptotics (`s → -∞`): for `p = q`, `λ_{1,\mathrm{states}} → -log 2`,
`λ_{1,\mathrm{links}} → log 2`, and `λ₂ → log(1 - p)`; for `p < q`,
`λ_{1,\mathrm{states}} → 0`, `λ_{1,\mathrm{links}} → 0`, and `λ₂ → log(1 - p)`; for `q < p`,
`λ_{1,\mathrm{states}} → 0`, `λ_{1,\mathrm{links}} → 0`, and `λ₂ → log(1 - q)`. -/
theorem tendsto_twoState_actionEntropies_atBot {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq1 : q < 1) :
    (p = q →
      Tendsto (fun s ↦ twoStateActionGraphStates (twoStateMinimizerMatrix p q s)) atBot
        (nhds (-Real.log 2)) ∧
      Tendsto (fun s ↦ twoStateActionGraphLinks (twoStateMinimizerMatrix p q s)) atBot
        (nhds (Real.log 2)) ∧
      Tendsto (fun s ↦ actionDynamicsEntropy (twoStateMatrix p q)
        (twoStateMinimizerMatrix p q s)) atBot (nhds (Real.log (1 - p)))) ∧
    (p < q →
      Tendsto (fun s ↦ twoStateActionGraphStates (twoStateMinimizerMatrix p q s)) atBot
        (nhds 0) ∧
      Tendsto (fun s ↦ twoStateActionGraphLinks (twoStateMinimizerMatrix p q s)) atBot
        (nhds 0) ∧
      Tendsto (fun s ↦ actionDynamicsEntropy (twoStateMatrix p q)
        (twoStateMinimizerMatrix p q s)) atBot (nhds (Real.log (1 - p)))) ∧
    (q < p →
      Tendsto (fun s ↦ twoStateActionGraphStates (twoStateMinimizerMatrix p q s)) atBot
        (nhds 0) ∧
      Tendsto (fun s ↦ twoStateActionGraphLinks (twoStateMinimizerMatrix p q s)) atBot
        (nhds 0) ∧
      Tendsto (fun s ↦ actionDynamicsEntropy (twoStateMatrix p q)
        (twoStateMinimizerMatrix p q s)) atBot (nhds (Real.log (1 - q)))) := by
  have hd_eq : ∀ s, actionDynamicsEntropy (twoStateMatrix p q) (twoStateMinimizerMatrix p q s) =
      Real.log (1 - p) * twoStateMinimizer11 p q s +
        (Real.log p + Real.log q) * twoStateMinimizer12 p q s +
        Real.log (1 - q) * twoStateMinimizer22 p q s := by
    intro s
    simp only [actionDynamicsEntropy_eq, Fin.sum_univ_two, twoStateMatrix_apply,
      twoStateMinimizerMatrix_apply, ↓reduceIte, zero_ne_one, one_ne_zero, and_true, and_false]
    ring
  refine ⟨fun hpq ↦ ?_, fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · obtain ⟨h11, h22, h12⟩ := tendsto_twoStateMinimizers_atBot_of_eq hp0 hp1 hpq
    have hlog2 : (1 / 2 : ℝ) * Real.log (1 / 2) + (1 / 2 : ℝ) * Real.log (1 / 2) = -Real.log 2 := by
      rw [one_div, Real.log_inv]; ring
    refine ⟨?_, ?_, ?_⟩
    · simp_rw [twoStateActionGraphStates_formula]; rw [← hlog2]
      exact (tendsto_mul_log_at (by simpa using h11.add h12)).add
        (tendsto_mul_log_at (by simpa using h12.add h22))
    · simp_rw [twoStateActionGraphLinks_formula]
      have hlim : -((1 / 2 : ℝ) * Real.log (1 / 2) + 2 * (0 * Real.log 0) +
          (1 / 2 : ℝ) * Real.log (1 / 2)) = Real.log 2 := by
        rw [one_div, Real.log_inv]; ring
      rw [← hlim]
      exact (((tendsto_mul_log_at h11).add ((tendsto_mul_log_at h12).const_mul 2)).add
        (tendsto_mul_log_at h22)).neg
    · simp_rw [hd_eq]
      have ht := ((h11.const_mul (Real.log (1 - p))).add
        (h12.const_mul (Real.log p + Real.log q))).add (h22.const_mul (Real.log (1 - q)))
      rwa [show Real.log (1 - p) * (1 / 2) + (Real.log p + Real.log q) * 0 +
          Real.log (1 - q) * (1 / 2) = Real.log (1 - p) from by rw [← hpq]; ring] at ht
  · obtain ⟨h11, h12, h22⟩ := tendsto_twoStateMinimizers_atBot_of_lt hq1 hlt
    refine ⟨?_, ?_, ?_⟩
    · simp_rw [twoStateActionGraphStates_formula]
      have hlim : (1 : ℝ) * Real.log 1 + 0 * Real.log 0 = 0 := by simp
      rw [← hlim]
      exact (tendsto_mul_log_at (by simpa using h11.add h12)).add
        (tendsto_mul_log_at (by simpa using h12.add h22))
    · simp_rw [twoStateActionGraphLinks_formula]
      have hlim : -((1 : ℝ) * Real.log 1 + 2 * (0 * Real.log 0) + 0 * Real.log 0) = 0 := by simp
      rw [← hlim]
      exact (((tendsto_mul_log_at h11).add ((tendsto_mul_log_at h12).const_mul 2)).add
        (tendsto_mul_log_at h22)).neg
    · simp_rw [hd_eq]
      simpa using ((h11.const_mul (Real.log (1 - p))).add
        (h12.const_mul (Real.log p + Real.log q))).add (h22.const_mul (Real.log (1 - q)))
  · obtain ⟨h22, h11, h12⟩ := tendsto_twoStateMinimizers_atBot_of_gt hp1 hgt
    refine ⟨?_, ?_, ?_⟩
    · simp_rw [twoStateActionGraphStates_formula]
      have hlim : (0 : ℝ) * Real.log 0 + (1 : ℝ) * Real.log 1 = 0 := by simp
      rw [← hlim]
      exact (tendsto_mul_log_at (by simpa using h11.add h12)).add
        (tendsto_mul_log_at (by simpa using h12.add h22))
    · simp_rw [twoStateActionGraphLinks_formula]
      have hlim : -((0 : ℝ) * Real.log 0 + 2 * (0 * Real.log 0) + (1 : ℝ) * Real.log 1) = 0 := by
        simp
      rw [← hlim]
      exact (((tendsto_mul_log_at h11).add ((tendsto_mul_log_at h12).const_mul 2)).add
        (tendsto_mul_log_at h22)).neg
    · simp_rw [hd_eq]
      simpa using ((h11.const_mul (Real.log (1 - p))).add
        (h12.const_mul (Real.log p + Real.log q))).add (h22.const_mul (Real.log (1 - q)))

/-- Exact threshold for `ν*_{22}(p, q, s)` to attain its global maximum at a finite negative
tilting parameter `s₀ < 0`: for `0 < p < q < 1`, such an `s₀ < 0` exists if and only if
`(q - p) * (1 - p) < 2 * p ^ 2` (equivalently `q * (1 - p) < p * (1 + p)`). -/
theorem twoStateMinimizer22_exists_max_neg_iff {p q : ℝ} (hp0 : 0 < p) (hpq : p < q)
    (hq1 : q < 1) :
    (∃ s₀ : ℝ, s₀ < 0 ∧ ∀ s : ℝ, twoStateMinimizer22 p q s ≤ twoStateMinimizer22 p q s₀) ↔
      (q - p) * (1 - p) < 2 * p ^ 2 := by
  have hp1 : p < 1 := hpq.trans hq1
  have hq0 : 0 < q := hp0.trans hpq
  have hp1_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hq1_pos : 0 < 1 - q := sub_pos.mpr hq1
  have hd_pos : 0 < q - p := sub_pos.mpr hpq
  have hB_pos : 0 < 2 - 3 * p + q := by linarith
  have hden_pos : ∀ {t : ℝ}, 0 < t →
      0 < (1 - p) * (q - p) + (2 - 3 * p + q) * t + 2 * t ^ 2 := fun ht ↦ by positivity
  have hmin_eq : ∀ s : ℝ,
      let t := twoStateLambdaPlus p q s - (1 - p)
      twoStateMinimizer22 p q s =
        ((1 - q) * t) / ((1 - p) * (q - p) + (2 - 3 * p + q) * t + 2 * t ^ 2) := by
    intro s t
    have ht_pos : 0 < t := sub_pos.mpr (twoStateLambdaPlus_gt_one_sub hp0 hq0 s).1
    have hD_pos := twoState_minimizer_denom_pos hp0 hp1 hq0 hq1 s
    rw [twoStateMinimizer22_def]
    dsimp only
    rw [div_eq_div_iff hD_pos.ne' (hden_pos ht_pos).ne']
    have hx : twoStateLambdaPlus p q s = t + (1 - p) := by dsimp only [t]; ring
    rw [hx]
    field_simp [hp1_pos.ne', hq1_pos.ne']
    ring
  let t₀ : ℝ := Real.sqrt ((1 - p) * (q - p) / 2)
  have ht₀_pos : 0 < t₀ := Real.sqrt_pos.mpr (by positivity)
  have ht₀_sq : t₀ ^ 2 = (1 - p) * (q - p) / 2 := Real.sq_sqrt (by positivity)
  have hA_eq : (1 - p) * (q - p) = 2 * t₀ ^ 2 := by linarith [ht₀_sq]
  let e₀ : ℝ := t₀ * (t₀ + (q - p)) / (p * q)
  have he₀_pos : 0 < e₀ := by dsimp [e₀]; positivity
  let s_star : ℝ := Real.log e₀
  have hdisc_star : twoStateDiscriminant p q s_star = (q - p + 2 * t₀) ^ 2 := by
    rw [twoStateDiscriminant_def, Real.exp_log he₀_pos]
    dsimp only [e₀]
    field_simp [hp0.ne', hq0.ne']
    ring
  have hsqrt_star : Real.sqrt (twoStateDiscriminant p q s_star) = q - p + 2 * t₀ := by
    rw [hdisc_star, Real.sqrt_sq (by positivity)]
  have ht_star : twoStateLambdaPlus p q s_star - (1 - p) = t₀ := by
    rw [twoStateLambdaPlus_def, hsqrt_star]; ring
  have hmax_all : ∀ s : ℝ, twoStateMinimizer22 p q s ≤ twoStateMinimizer22 p q s_star := by
    intro s
    set t := twoStateLambdaPlus p q s - (1 - p)
    have ht_pos : 0 < t := sub_pos.mpr (twoStateLambdaPlus_gt_one_sub hp0 hq0 s).1
    rw [hmin_eq s, hmin_eq s_star, ht_star, div_le_div_iff₀ (hden_pos ht_pos) (hden_pos ht₀_pos)]
    have hid : ((1 - q) * t) * ((1 - p) * (q - p) + (2 - 3 * p + q) * t₀ + 2 * t₀ ^ 2) +
        2 * (1 - q) * t₀ * (t - t₀) ^ 2 =
        ((1 - q) * t₀) * ((1 - p) * (q - p) + (2 - 3 * p + q) * t + 2 * t ^ 2) := by
      linear_combination (1 - q) * (t - t₀) * hA_eq
    have hrem : 0 ≤ 2 * (1 - q) * t₀ * (t - t₀) ^ 2 := by positivity
    linarith
  have hstrict : ∀ {s : ℝ}, twoStateLambdaPlus p q s - (1 - p) ≠ t₀ →
      twoStateMinimizer22 p q s < twoStateMinimizer22 p q s_star := by
    intro s hne
    set t := twoStateLambdaPlus p q s - (1 - p)
    have ht_pos : 0 < t := sub_pos.mpr (twoStateLambdaPlus_gt_one_sub hp0 hq0 s).1
    rw [hmin_eq s, hmin_eq s_star, ht_star, div_lt_div_iff₀ (hden_pos ht_pos) (hden_pos ht₀_pos)]
    have hid : ((1 - q) * t) * ((1 - p) * (q - p) + (2 - 3 * p + q) * t₀ + 2 * t₀ ^ 2) +
        2 * (1 - q) * t₀ * (t - t₀) ^ 2 =
        ((1 - q) * t₀) * ((1 - p) * (q - p) + (2 - 3 * p + q) * t + 2 * t ^ 2) := by
      linear_combination (1 - q) * (t - t₀) * hA_eq
    have hsq : 0 < (t - t₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hrem : 0 < 2 * (1 - q) * t₀ * (t - t₀) ^ 2 := by positivity
    linarith
  constructor
  · rintro ⟨s₀, hs₀, hmax⟩
    by_contra hcond
    have hle : 2 * p ^ 2 ≤ (q - p) * (1 - p) := le_of_not_gt hcond
    have hp_sq_le : p ^ 2 ≤ t₀ ^ 2 := by linarith [ht₀_sq]
    have hp_le_t₀ : p ≤ t₀ := by nlinarith [hp0, ht₀_pos]
    have hdisc_lt : twoStateDiscriminant p q s₀ < (p + q) ^ 2 := by
      rw [twoStateDiscriminant_def]
      have hexp_lt : Real.exp s₀ < 1 := Real.exp_lt_one_iff.mpr hs₀
      nlinarith [mul_pos hp0 hq0]
    have hsqrt_lt : Real.sqrt (twoStateDiscriminant p q s₀) < p + q :=
      (Real.sqrt_lt' (by positivity)).mpr hdisc_lt
    have hlam_lt : twoStateLambdaPlus p q s₀ < 1 := by
      rw [twoStateLambdaPlus_def]; linarith
    have ht₀_lt : twoStateLambdaPlus p q s₀ - (1 - p) < t₀ := by linarith
    exact (hstrict ht₀_lt.ne).not_ge (hmax s_star)
  · intro hcond
    have ht₀_sq_lt : t₀ ^ 2 < p ^ 2 := by linarith [ht₀_sq]
    have ht₀_lt_p : t₀ < p := by nlinarith [ht₀_pos, hp0]
    have hnum_lt : t₀ * (t₀ + (q - p)) < p * q := by nlinarith [ht₀_pos, hp0, hd_pos]
    have he₀_lt : e₀ < 1 := (div_lt_one (mul_pos hp0 hq0)).mpr hnum_lt
    exact ⟨s_star, Real.log_neg he₀_pos he₀_lt, hmax_all⟩

/-- For `p = 1/2, q = 9/10`, `ν*_{22}(1/2, 9/10, s)` attains its global maximum over `s : ℝ` at a
finite negative value `s₀ < 0`. -/
theorem twoStateMinimizer22_half_nineTenths_max_neg :
    ∃ s₀ : ℝ, s₀ < 0 ∧
      ∀ s : ℝ,
        twoStateMinimizer22 (1 / 2) (9 / 10) s ≤ twoStateMinimizer22 (1 / 2) (9 / 10) s₀ :=
  (twoStateMinimizer22_exists_max_neg_iff (by norm_num) (by norm_num) (by norm_num)).mpr
    (by norm_num)

end LargeDeviationRegime

end

end Papers.arxiv_2201_00582
