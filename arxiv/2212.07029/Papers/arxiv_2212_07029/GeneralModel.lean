module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy McLennan-Smith, Alexander
   Kalloniatis, Simon Watt, Zlatko Jovanoski, Harvinder Sidhu, Dale Roberts, Isaac Towers,
   "Mathematical modelling of decision cycles in a competitive environment with neutral
   parties", arXiv:2212.07029 (v1), https://arxiv.org/abs/2212.07029. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# General Hybrid Lanchester–Kuramoto Competition Model

This module formalizes the general multi-population hybrid Lanchester–Kuramoto dynamical
framework and its two-population synchronisation-feedback specialisation under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2212.07029».subsetMeanField`, `Papers.«arxiv-2212.07029».subsetOrderParam`,
  `Papers.«arxiv-2212.07029».finsetPhaseCentroid`: sub-population Kuramoto complex mean field,
  scalar order parameter $\mathcal{O}_S \in [0, 1]$, and phase centroid $\bar{\theta}_S$, with
  exact norm-equality synchronisation characterization (`subsetOrderParam_eq_one_iff`) and bridges
  (`subsetMeanField_univ_fin`, `subsetOrderParam_univ_fin`,
  `subsetOrderParam_eq_kuramotoOrderParam`) to `Dynamics.kuramotoMeanField` and
  `Dynamics.kuramotoOrderParam`.
* `Papers.«arxiv-2212.07029».generalLanchesterRHS`, `Papers.«arxiv-2212.07029».generalKuramotoRHS`,
  `Papers.«arxiv-2212.07029».IsNonCompetingPop`,
  `Papers.«arxiv-2212.07029».IsActivelyCompetingPop`: general $N$-population Lanchester–Kuramoto
  right-hand sides, active/non-competing dichotomy, vanishing of direct attrition from
  non-competing populations alongside indirect modulation, simple-graph neighborhood restriction,
  and intrinsic-speed evolution under stress saturation.
* `Papers.«arxiv-2212.07029».initiativeFn`, `Papers.«arxiv-2212.07029».twoPopStress`,
  `Papers.«arxiv-2212.07029».twoPopNodes`, `Papers.«arxiv-2212.07029».twoPopSyncPop₁RHS`,
  `Papers.«arxiv-2212.07029».twoPopSyncPop₂RHS`, `Papers.«arxiv-2212.07029».twoPopSyncPhaseRHS`:
  two-population synchronisation-feedback model, initiative bounds and decision-lead advantage,
  exact specialisation from the general hybrid system under
  $F_{ji} = (1 - \delta_{ij}) \beta_j P_i$, discrepancy witness
  `printed_twoPop_competition_index_discrepancy`, and reduction under full synchronisation.

## Source correspondence

* `main.tex` (arXiv:2212.07029v1):
  * Section 4.1, `\eqref{eq:combatmodel_L}`–`\eqref{eq:combatmodel_K}` and Eq. `(4.3)`:
    `subsetMeanField`, `subsetOrderParam`, `finsetPhaseCentroid`, `generalLanchesterRHS`,
    `generalKuramotoRHS`, `IsNonCompetingPop`, `IsActivelyCompetingPop`.
  * Section 4.2, `\eqref{eq:modelsimpleex1}`–`\eqref{eq:modelsimpleex3}`, Eq. `(4.7)`, and
    `\eqref{eq:feedbackforms}`: `initiativeFn`, `twoPopStress`, `twoPopNodes`,
    `twoPopSyncPop₁RHS`, `twoPopSyncPop₂RHS`, `twoPopSyncPhaseRHS`,
    `generalLanchesterRHS_twoPop_zero`, `generalLanchesterRHS_twoPop_one`,
    `generalKuramotoRHS_twoPop`, `twoPopSyncPop₁RHS_of_sync`, `twoPopSyncPop₂RHS_of_sync`.

## Formalization notes

* In `arXiv:2212.07029v1`, `main.tex` Section 4.2, display `(4.7)` (line 255), the competition rate
  specialising `\eqref{eq:combatmodel_L}` to `\eqref{eq:modelsimpleex1}`–`\eqref{eq:modelsimpleex2}`
  is printed as $F_{ji} = (1 - \delta_{ij}) \beta_i P_i$. Substituting this expression into
  $-\sum_j F_{ji} P_j I(\mathcal{O}_{T_j}, \bar{\theta}_i, \bar{\theta}_j)$ produces the
  coefficient $-\beta_1 P_1 P_2$ in the $\dot{P}_1$ equation and $-\beta_2 P_2 P_1$ in the
  $\dot{P}_2$ equation, whereas `\eqref{eq:modelsimpleex1}`–`\eqref{eq:modelsimpleex2}` have
  $-\beta_2 P_1 P_2$ and $-\beta_1 P_2 P_1$. The matching specialisation formula is
  $F_{ji} = (1 - \delta_{ij}) \beta_j P_i$ (`generalLanchesterRHS_twoPop_zero` and
  `generalLanchesterRHS_twoPop_one`), while `printed_twoPop_competition_index_discrepancy` and
  `generalLanchesterRHS_twoPop_printed_ne` exhibit the discrepancy for $\beta_1 \neq \beta_2$.
-/

public section

namespace Papers.arxiv_2212_07029

/-! ### Sub-population Kuramoto mean field, order parameter, and phase centroid -/

/-- The complex Kuramoto mean field $|S|^{-1} \sum_{j \in S} e^{i \theta_j}$ of a finite agent
sub-population $S \subseteq V$. For $S = \emptyset$, the totalized real inverse yields $0$. -/
noncomputable def subsetMeanField {V : Type*} (S : Finset V) (θ : V → ℝ) : ℂ :=
  ((S.card : ℝ)⁻¹ : ℂ) * ∑ j ∈ S, Complex.exp (Complex.I * (θ j : ℂ))

/-- The scalar Kuramoto order parameter $\mathcal{O}_S(\theta) = \left| |S|^{-1} \sum_{j \in S}
e^{i \theta_j} \right| \in [0, 1]$ measuring phase coherence across a sub-population $S$. -/
noncomputable def subsetOrderParam {V : Type*} (S : Finset V) (θ : V → ℝ) : ℝ :=
  ‖subsetMeanField S θ‖

/-- The arithmetic phase centroid $\bar{\theta}_S = |S|^{-1} \sum_{j \in S} \theta_j$ of a finite
agent sub-population $S \subseteq V$. -/
noncomputable def finsetPhaseCentroid {V : Type*} (S : Finset V) (θ : V → ℝ) : ℝ :=
  (S.card : ℝ)⁻¹ * ∑ j ∈ S, θ j

/-- Definitional unfolding of `subsetMeanField`. -/
theorem subsetMeanField_def {V : Type*} (S : Finset V) (θ : V → ℝ) :
    subsetMeanField S θ =
      ((S.card : ℝ)⁻¹ : ℂ) * ∑ j ∈ S, Complex.exp (Complex.I * (θ j : ℂ)) := by rfl

/-- Definitional unfolding of `subsetOrderParam`. -/
theorem subsetOrderParam_def {V : Type*} (S : Finset V) (θ : V → ℝ) :
    subsetOrderParam S θ = ‖subsetMeanField S θ‖ := by rfl

/-- Definitional unfolding of `finsetPhaseCentroid`. -/
theorem finsetPhaseCentroid_def {V : Type*} (S : Finset V) (θ : V → ℝ) :
    finsetPhaseCentroid S θ = (S.card : ℝ)⁻¹ * ∑ j ∈ S, θ j := by rfl

@[simp, grind =]
theorem subsetMeanField_empty {V : Type*} (θ : V → ℝ) :
    subsetMeanField (∅ : Finset V) θ = 0 := by
  simp [subsetMeanField]

@[simp, grind =]
theorem subsetOrderParam_empty {V : Type*} (θ : V → ℝ) :
    subsetOrderParam (∅ : Finset V) θ = 0 := by
  simp [subsetOrderParam]

@[simp, grind =]
theorem finsetPhaseCentroid_empty {V : Type*} (θ : V → ℝ) :
    finsetPhaseCentroid (∅ : Finset V) θ = 0 := by
  simp [finsetPhaseCentroid]

@[simp, grind =]
theorem subsetMeanField_singleton {V : Type*} (v : V) (θ : V → ℝ) :
    subsetMeanField {v} θ = Complex.exp (Complex.I * (θ v : ℂ)) := by
  simp [subsetMeanField]

@[simp, grind =]
theorem subsetOrderParam_singleton {V : Type*} (v : V) (θ : V → ℝ) :
    subsetOrderParam {v} θ = 1 := by
  simp [subsetOrderParam]

@[simp, grind =]
theorem finsetPhaseCentroid_singleton {V : Type*} (v : V) (θ : V → ℝ) :
    finsetPhaseCentroid {v} θ = θ v := by
  simp [finsetPhaseCentroid]

/-- Translating all phases on a nonempty sub-population $S$ by $\psi$ shifts the phase centroid by
$\psi$. -/
theorem finsetPhaseCentroid_add_const {V : Type*} {S : Finset V} (hS : S.Nonempty)
    (θ : V → ℝ) (ψ : ℝ) :
    finsetPhaseCentroid S (fun j ↦ θ j + ψ) = finsetPhaseCentroid S θ + ψ := by
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  simp only [finsetPhaseCentroid, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

/-- A constant phase configuration $\psi$ on a nonempty sub-population $S$ has centroid $\psi$. -/
@[simp]
theorem finsetPhaseCentroid_const {V : Type*} {S : Finset V} (hS : S.Nonempty) (ψ : ℝ) :
    finsetPhaseCentroid S (fun _ ↦ ψ) = ψ := by
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  simp only [finsetPhaseCentroid, Finset.sum_const, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

/-- If every agent in a nonempty sub-population $S$ has phase $\psi$, then the phase centroid of $S$
equals $\psi$. -/
theorem finsetPhaseCentroid_eq_of_eq_on {V : Type*} {S : Finset V} (hS : S.Nonempty)
    {θ : V → ℝ} {ψ : ℝ} (hθ : ∀ j ∈ S, θ j = ψ) :
    finsetPhaseCentroid S θ = ψ := by
  have hsum : ∑ j ∈ S, θ j = ∑ _j ∈ S, ψ := Finset.sum_congr rfl hθ
  rw [finsetPhaseCentroid, hsum, ← finsetPhaseCentroid_def, finsetPhaseCentroid_const hS]

/-- Differentiability of the sub-population phase centroid along a time-varying phase trajectory. -/
theorem hasDerivAt_finsetPhaseCentroid {V : Type*} {S : Finset V}
    {θ : ℝ → V → ℝ} {θ' : V → ℝ} {t : ℝ}
    (hderiv : ∀ j ∈ S, HasDerivAt (fun s ↦ θ s j) (θ' j) t) :
    HasDerivAt (fun s ↦ finsetPhaseCentroid S (θ s)) (finsetPhaseCentroid S θ') t := by
  unfold finsetPhaseCentroid
  exact (HasDerivAt.fun_sum hderiv).const_mul (S.card : ℝ)⁻¹

/-- The sub-population Kuramoto order parameter is nonnegative for every $S$ and $\theta$. -/
theorem subsetOrderParam_nonneg {V : Type*} (S : Finset V) (θ : V → ℝ) :
    0 ≤ subsetOrderParam S θ :=
  norm_nonneg _

/-- The sub-population Kuramoto order parameter is bounded above by $1$ for every $S$ and
$\theta$. -/
theorem subsetOrderParam_le_one {V : Type*} (S : Finset V) (θ : V → ℝ) :
    subsetOrderParam S θ ≤ 1 := by
  by_cases hS : S = ∅
  · subst hS
    simp
  · have hpos : (0 : ℝ) < S.card :=
      Nat.cast_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS).card_pos
    rw [subsetOrderParam, subsetMeanField, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hpos.le]
    calc
      (S.card : ℝ)⁻¹ * ‖∑ j ∈ S, Complex.exp (Complex.I * (θ j : ℂ))‖
          ≤ (S.card : ℝ)⁻¹ * ∑ j ∈ S, ‖Complex.exp (Complex.I * (θ j : ℂ))‖ := by
            gcongr
            exact norm_sum_le _ _
      _ = (S.card : ℝ)⁻¹ * ∑ _j ∈ S, (1 : ℝ) := by
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [mul_comm Complex.I]
      _ = 1 := by
            simp [hpos.ne']

/-- Every sub-population Kuramoto order parameter lies in $[0, 1]$. -/
theorem subsetOrderParam_mem_Icc {V : Type*} (S : Finset V) (θ : V → ℝ) :
    subsetOrderParam S θ ∈ Set.Icc 0 1 :=
  ⟨subsetOrderParam_nonneg S θ, subsetOrderParam_le_one S θ⟩

/-- Translating all oscillator phases by $\psi$ rotates the sub-population mean field by
$e^{i\psi}$. -/
theorem subsetMeanField_add_const {V : Type*} (S : Finset V) (θ : V → ℝ) (ψ : ℝ) :
    subsetMeanField S (fun j ↦ θ j + ψ) =
      Complex.exp (Complex.I * (ψ : ℂ)) * subsetMeanField S θ := by
  have hsum :
      (∑ j ∈ S, Complex.exp (Complex.I * ((θ j + ψ : ℝ) : ℂ))) =
        Complex.exp (Complex.I * (ψ : ℂ)) *
          ∑ j ∈ S, Complex.exp (Complex.I * (θ j : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.ofReal_add, mul_add, Complex.exp_add, mul_comm]
  rw [subsetMeanField, subsetMeanField, hsum, mul_left_comm]

/-- The sub-population Kuramoto order parameter is invariant under uniform phase shifts. -/
@[simp]
theorem subsetOrderParam_add_const {V : Type*} (S : Finset V) (θ : V → ℝ) (ψ : ℝ) :
    subsetOrderParam S (fun j ↦ θ j + ψ) = subsetOrderParam S θ := by
  rw [subsetOrderParam, subsetMeanField_add_const, norm_mul]
  have hunit : ‖Complex.exp (Complex.I * (ψ : ℂ))‖ = 1 := by
    simp [mul_comm Complex.I]
  rw [hunit, one_mul, ← subsetOrderParam]

/-- If every oscillator in a nonempty sub-population $S$ shares phase $\psi$, the mean field equals
$e^{i\psi}$. -/
theorem subsetMeanField_eq_of_eq_on {V : Type*} {S : Finset V} (hS : S.Nonempty)
    {θ : V → ℝ} {ψ : ℝ} (hθ : ∀ j ∈ S, θ j = ψ) :
    subsetMeanField S θ = Complex.exp (Complex.I * (ψ : ℂ)) := by
  have hcard : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  have hsum :
      ∑ j ∈ S, Complex.exp (Complex.I * (θ j : ℂ)) =
        ∑ _j ∈ S, Complex.exp (Complex.I * (ψ : ℂ)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hθ j hj]
  rw [subsetMeanField, hsum, Finset.sum_const, nsmul_eq_mul]
  push_cast
  rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

/-- A constant phase configuration $\psi$ on a nonempty sub-population $S$ has mean field
$e^{i\psi}$. -/
theorem subsetMeanField_const {V : Type*} {S : Finset V} (hS : S.Nonempty) (ψ : ℝ) :
    subsetMeanField S (fun _ ↦ ψ) = Complex.exp (Complex.I * (ψ : ℂ)) :=
  subsetMeanField_eq_of_eq_on hS fun _ _ ↦ rfl

/-- If every oscillator in a nonempty sub-population $S$ shares phase $\psi$, the order parameter
attains its maximum $1$. -/
theorem subsetOrderParam_eq_one_of_eq_on {V : Type*} {S : Finset V} (hS : S.Nonempty)
    {θ : V → ℝ} {ψ : ℝ} (hθ : ∀ j ∈ S, θ j = ψ) :
    subsetOrderParam S θ = 1 := by
  rw [subsetOrderParam, subsetMeanField_eq_of_eq_on hS hθ]
  simp [mul_comm Complex.I]

/-- A constant phase configuration on a nonempty sub-population $S$ achieves order parameter $1$. -/
@[simp]
theorem subsetOrderParam_const {V : Type*} {S : Finset V} (hS : S.Nonempty) (ψ : ℝ) :
    subsetOrderParam S (fun _ ↦ ψ) = 1 :=
  subsetOrderParam_eq_one_of_eq_on hS fun _ _ ↦ rfl

/-- Exact synchronisation characterization: the sub-population Kuramoto order parameter equals $1$
if and only if $S$ is nonempty and all unit phasors $e^{i\theta_j}$ on $S$ coincide. -/
theorem subsetOrderParam_eq_one_iff {V : Type*} {S : Finset V} {θ : V → ℝ} :
    subsetOrderParam S θ = 1 ↔
      S.Nonempty ∧
        ∀ j ∈ S, ∀ k ∈ S,
          Complex.exp (Complex.I * (θ j : ℂ)) = Complex.exp (Complex.I * (θ k : ℂ)) := by
  constructor
  · intro h1
    have hne : S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      simp at h1
    refine ⟨hne, ?_⟩
    let z : ℂ := subsetMeanField S θ
    let u : V → ℂ := fun j ↦ Complex.exp (Complex.I * (θ j : ℂ))
    have hz_norm : ‖z‖ = 1 := h1
    have hz_sq : Complex.normSq z = 1 := by
      rw [Complex.normSq_eq_norm_sq, hz_norm, one_pow]
    have hu_sq : ∀ j, Complex.normSq (u j) = 1 := by
      intro j
      rw [Complex.normSq_eq_norm_sq]
      simp [u, mul_comm Complex.I]
    have hsum_u : ∑ j ∈ S, u j = (S.card : ℂ) * z := by
      have hcard_c : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
      dsimp [z, subsetMeanField, u]
      rw [← mul_assoc, mul_inv_cancel₀ hcard_c, one_mul]
    have hre_sum : ∑ j ∈ S, ((u j * star z).re) = S.card := by
      have h1' : (∑ j ∈ S, u j * star z).re = ∑ j ∈ S, (u j * star z).re := Complex.re_sum _ _
      rw [← h1', ← Finset.sum_mul, hsum_u, mul_assoc]
      have hzz : z * star z = (Complex.normSq z : ℂ) := Complex.mul_conj z
      rw [hzz, hz_sq]
      simp
    have hsq_sum : ∑ j ∈ S, Complex.normSq (u j - z) = 0 := by
      have hterm : ∀ j ∈ S, Complex.normSq (u j - z) = 2 - 2 * (u j * star z).re := by
        intro j _
        have hexpand :
            Complex.normSq (u j - z) =
              Complex.normSq (u j) + Complex.normSq z - 2 * (u j * star z).re := by
          simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
            Complex.star_def, Complex.conj_re, Complex.conj_im]
          ring
        rw [hexpand, hu_sq j, hz_sq]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum, hre_sum]
      ring
    have hall_eq_z : ∀ j ∈ S, u j = z := by
      intro j hj
      have h0 : Complex.normSq (u j - z) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ Complex.normSq_nonneg _).mp hsq_sum j hj
      exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp h0)
    intro j hj k hk
    exact (hall_eq_z j hj).trans (hall_eq_z k hk).symm
  · rintro ⟨⟨j₀, hj₀⟩, hall⟩
    have hne : S.Nonempty := ⟨j₀, hj₀⟩
    have hcard : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
    have hsum :
        ∑ j ∈ S, Complex.exp (Complex.I * (θ j : ℂ)) =
          ∑ _j ∈ S, Complex.exp (Complex.I * (θ j₀ : ℂ)) :=
      Finset.sum_congr rfl fun j hj ↦ hall j hj j₀ hj₀
    rw [subsetOrderParam, subsetMeanField, hsum, Finset.sum_const, nsmul_eq_mul]
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
    simp [mul_comm Complex.I]

/-- Two distinct agents in antiphase ($\theta_v = \theta_u + \pi$) have vanishing complex mean
field. -/
theorem subsetMeanField_pair_add_pi {V : Type*} [DecidableEq V] {u v : V} (huv : u ≠ v)
    {θ : V → ℝ} (hθ : θ v = θ u + Real.pi) :
    subsetMeanField {u, v} θ = 0 := by
  rw [subsetMeanField, Finset.sum_pair huv, hθ, Complex.ofReal_add, mul_add Complex.I,
    Complex.exp_add]
  have hpi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    simp [mul_comm Complex.I]
  rw [hpi]
  ring

/-- Two distinct agents in antiphase ($\theta_v = \theta_u + \pi$) have Kuramoto order parameter
$0$. -/
theorem subsetOrderParam_pair_add_pi {V : Type*} [DecidableEq V] {u v : V} (huv : u ≠ v)
    {θ : V → ℝ} (hθ : θ v = θ u + Real.pi) :
    subsetOrderParam {u, v} θ = 0 := by
  rw [subsetOrderParam, subsetMeanField_pair_add_pi huv hθ, norm_zero]

/-- Incoherence witness on a two-element sub-population with phases $0$ and $\pi$. -/
theorem subsetOrderParam_pair_zero_pi {V : Type*} [DecidableEq V] {u v : V} (huv : u ≠ v)
    {θ : V → ℝ} (hu : θ u = 0) (hv : θ v = Real.pi) :
    subsetOrderParam {u, v} θ = 0 := by
  refine subsetOrderParam_pair_add_pi huv ?_
  rw [hu, hv, zero_add]

/-- On `Fin n`, the sub-population mean field over `Finset.univ` coincides with
`Dynamics.kuramotoMeanField`. -/
theorem subsetMeanField_univ_fin (n : ℕ) (θ : Fin n → ℝ) :
    subsetMeanField Finset.univ θ = Dynamics.kuramotoMeanField n θ := by
  rw [subsetMeanField_def, Dynamics.kuramotoMeanField_def, Finset.card_univ, Fintype.card_fin]

/-- On `Fin n`, the sub-population order parameter over `Finset.univ` coincides with
`Dynamics.kuramotoOrderParam`. -/
theorem subsetOrderParam_univ_fin (n : ℕ) (θ : Fin n → ℝ) :
    subsetOrderParam Finset.univ θ = Dynamics.kuramotoOrderParam n θ := by
  rw [subsetOrderParam_def, Dynamics.kuramotoOrderParam_def, subsetMeanField_univ_fin]

/-- Any enumeration `e : Fin m ≃ S` identifies `subsetMeanField S θ` with
`Dynamics.kuramotoMeanField m`. -/
theorem subsetMeanField_eq_kuramotoMeanField {V : Type*} {S : Finset V} {m : ℕ}
    (e : Fin m ≃ S) (θ : V → ℝ) :
    subsetMeanField S θ = Dynamics.kuramotoMeanField m (fun k ↦ θ (e k)) := by
  have hm : S.card = m := by
    rw [← Fintype.card_coe S, ← Fintype.card_congr e, Fintype.card_fin]
  have hsum :
      (∑ j ∈ S, Complex.exp (Complex.I * (θ j : ℂ))) =
        ∑ k : Fin m, Complex.exp (Complex.I * (θ (e k) : ℂ)) := by
    rw [← Finset.sum_coe_sort S]
    exact (Equiv.sum_comp e fun x : S ↦ Complex.exp (Complex.I * (θ x : ℂ))).symm
  rw [subsetMeanField_def, Dynamics.kuramotoMeanField_def, hm, hsum]

/-- Any enumeration `e : Fin m ≃ S` identifies `subsetOrderParam S θ` with
`Dynamics.kuramotoOrderParam m`. -/
theorem subsetOrderParam_eq_kuramotoOrderParam {V : Type*} {S : Finset V} {m : ℕ}
    (e : Fin m ≃ S) (θ : V → ℝ) :
    subsetOrderParam S θ = Dynamics.kuramotoOrderParam m (fun k ↦ θ (e k)) := by
  rw [subsetOrderParam_def, Dynamics.kuramotoOrderParam_def,
    subsetMeanField_eq_kuramotoMeanField e θ]

/-! ### General multi-population hybrid Lanchester–Kuramoto equations -/

/-- Right-hand side of the general multi-population Lanchester resource dynamics, combining
strategic-synchronisation-modulated logistic growth $L_i p(\mathcal{O}_{S_i})$, tactical-initiative
competition $-\sum_j F_{ji} P_j I(\mathcal{O}_{T_j}, \bar{\theta}_i, \bar{\theta}_j)$, and
withdrawal/fatigue $-X_i$. -/
noncomputable def generalLanchesterRHS {Pop V : Type*} [Fintype Pop]
    (L : (Pop → ℝ) → Pop → ℝ)
    (F : (Pop → ℝ) → Pop → Pop → ℝ)
    (X : (Pop → ℝ) → Pop → ℝ)
    (p : ℝ → ℝ)
    (I : ℝ → ℝ → ℝ → ℝ)
    (stratSubpop tactSubpop : Pop → Finset V)
    (popNodes : Pop → Finset V)
    (P : Pop → ℝ) (θ : V → ℝ) (i : Pop) : ℝ :=
  L P i * p (subsetOrderParam (stratSubpop i) θ) -
    (∑ j : Pop,
      F P j i * P j *
        I (subsetOrderParam (tactSubpop j) θ)
          (finsetPhaseCentroid (popNodes i) θ)
          (finsetPhaseCentroid (popNodes j) θ)) -
    X P i

/-- Right-hand side of the general networked Kuramoto–Sakaguchi decision dynamics with
resource-dependent coupling modulation $H_k(P)$, weighted adjacency matrix $W$, and phase
frustration matrix $\Phi$. -/
noncomputable def generalKuramotoRHS {Pop V : Type*} [Fintype V]
    (ω : V → ℝ)
    (H : (Pop → ℝ) → V → ℝ)
    (W Φ : Matrix V V ℝ)
    (P : Pop → ℝ) (θ : V → ℝ) (k : V) : ℝ :=
  ω k + H P k * ∑ l : V, W k l * Real.sin (θ l - θ k + Φ k l)

/-- Definitional unfolding of `generalLanchesterRHS`. -/
theorem generalLanchesterRHS_def {Pop V : Type*} [Fintype Pop]
    (L : (Pop → ℝ) → Pop → ℝ) (F : (Pop → ℝ) → Pop → Pop → ℝ) (X : (Pop → ℝ) → Pop → ℝ)
    (p : ℝ → ℝ) (I : ℝ → ℝ → ℝ → ℝ) (stratSubpop tactSubpop popNodes : Pop → Finset V)
    (P : Pop → ℝ) (θ : V → ℝ) (i : Pop) :
    generalLanchesterRHS L F X p I stratSubpop tactSubpop popNodes P θ i =
      L P i * p (subsetOrderParam (stratSubpop i) θ) -
        (∑ j : Pop,
          F P j i * P j *
            I (subsetOrderParam (tactSubpop j) θ)
              (finsetPhaseCentroid (popNodes i) θ)
              (finsetPhaseCentroid (popNodes j) θ)) -
        X P i := by rfl

/-- Definitional unfolding of `generalKuramotoRHS`. -/
theorem generalKuramotoRHS_def {Pop V : Type*} [Fintype V]
    (ω : V → ℝ) (H : (Pop → ℝ) → V → ℝ) (W Φ : Matrix V V ℝ)
    (P : Pop → ℝ) (θ : V → ℝ) (k : V) :
    generalKuramotoRHS ω H W Φ P θ k =
      ω k + H P k * ∑ l : V, W k l * Real.sin (θ l - θ k + Φ k l) := by rfl

/-- When the coupling weight matrix $W$ is supported on the edges of a simple graph $G$, the
Kuramoto interaction sum restricts to the graph neighborhood $G.\mathrm{neighborFinset}(k)$. -/
theorem generalKuramotoRHS_eq_sum_neighborFinset {Pop V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : V → ℝ) (H : (Pop → ℝ) → V → ℝ) (W Φ : Matrix V V ℝ)
    (hW : ∀ k l : V, ¬ G.Adj k l → W k l = 0)
    (P : Pop → ℝ) (θ : V → ℝ) (k : V) :
    generalKuramotoRHS ω H W Φ P θ k =
      ω k + H P k * ∑ l ∈ G.neighborFinset k, W k l * Real.sin (θ l - θ k + Φ k l) := by
  unfold generalKuramotoRHS
  congr 2
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ ?_
  have hadj : ¬ G.Adj k l := by
    simpa [SimpleGraph.mem_neighborFinset] using hl
  rw [hW k l hadj, zero_mul]

/-- Population $k$ is non-competing at resource state $P$ if all its direct reduction rates
$F_{ki}(P)$ vanish. -/
def IsNonCompetingPop {Pop : Type*} (F : (Pop → ℝ) → Pop → Pop → ℝ)
    (P : Pop → ℝ) (k : Pop) : Prop :=
  ∀ i : Pop, F P k i = 0

/-- Population $l$ is actively competing at resource state $P$ if it exerts a strictly positive
direct reduction rate $F_{li}(P) > 0$ on at least one population $i$. -/
def IsActivelyCompetingPop {Pop : Type*} (F : (Pop → ℝ) → Pop → Pop → ℝ)
    (P : Pop → ℝ) (l : Pop) : Prop :=
  ∃ i : Pop, 0 < F P l i

@[simp, grind =]
theorem isNonCompetingPop_iff {Pop : Type*} (F : (Pop → ℝ) → Pop → Pop → ℝ)
    (P : Pop → ℝ) (k : Pop) :
    IsNonCompetingPop F P k ↔ ∀ i : Pop, F P k i = 0 := by rfl

@[simp, grind =]
theorem isActivelyCompetingPop_iff {Pop : Type*} (F : (Pop → ℝ) → Pop → Pop → ℝ)
    (P : Pop → ℝ) (l : Pop) :
    IsActivelyCompetingPop F P l ↔ ∃ i : Pop, 0 < F P l i := by rfl

/-- Under nonnegative reduction rates $F_{ki}(P) \ge 0$, active competition and non-competition form
exact logical complements. -/
theorem isActivelyCompetingPop_iff_not_isNonCompetingPop {Pop : Type*}
    {F : (Pop → ℝ) → Pop → Pop → ℝ} {P : Pop → ℝ} {k : Pop}
    (hF : ∀ i : Pop, 0 ≤ F P k i) :
    IsActivelyCompetingPop F P k ↔ ¬ IsNonCompetingPop F P k := by
  simp only [IsActivelyCompetingPop, IsNonCompetingPop]
  push Not
  refine exists_congr fun i ↦ ?_
  exact ⟨ne_of_gt, fun hne ↦ lt_of_le_of_ne (hF i) hne.symm⟩

/-- Removing a non-competing population $k$ from the direct attrition sum leaves the Lanchester
right-hand side of every population $i$ unchanged. -/
theorem generalLanchesterRHS_erase_of_isNonCompetingPop {Pop V : Type*}
    [Fintype Pop] [DecidableEq Pop]
    {L : (Pop → ℝ) → Pop → ℝ} {F : (Pop → ℝ) → Pop → Pop → ℝ} {X : (Pop → ℝ) → Pop → ℝ}
    {p : ℝ → ℝ} {I : ℝ → ℝ → ℝ → ℝ} {stratSubpop tactSubpop popNodes : Pop → Finset V}
    {P : Pop → ℝ} {θ : V → ℝ} {k : Pop} (hk : IsNonCompetingPop F P k) (i : Pop) :
    generalLanchesterRHS L F X p I stratSubpop tactSubpop popNodes P θ i =
      L P i * p (subsetOrderParam (stratSubpop i) θ) -
        (∑ j ∈ Finset.univ.erase k,
          F P j i * P j *
            I (subsetOrderParam (tactSubpop j) θ)
              (finsetPhaseCentroid (popNodes i) θ)
              (finsetPhaseCentroid (popNodes j) θ)) -
        X P i := by
  unfold generalLanchesterRHS
  congr 2
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), hk i, zero_mul, zero_mul, zero_add]

/-- A non-competing population $k$ contributes zero direct attrition yet still modulates the
Lanchester growth/fatigue terms $L, X$ and Kuramoto stress $H$ whenever those functions depend on
$P_k$. -/
theorem generalLanchesterRHS_indirect_modulation_of_isNonCompetingPop {Pop V : Type*}
    [Fintype Pop]
    {L : (Pop → ℝ) → Pop → ℝ} {F : (Pop → ℝ) → Pop → Pop → ℝ} {X : (Pop → ℝ) → Pop → ℝ}
    {p : ℝ → ℝ} {I : ℝ → ℝ → ℝ → ℝ} {stratSubpop tactSubpop popNodes : Pop → Finset V}
    {P P' : Pop → ℝ} {θ : V → ℝ} {k i : Pop}
    (hk : IsNonCompetingPop F P k) (hk' : IsNonCompetingPop F P' k)
    (hP_other : ∀ j : Pop, j ≠ k → P' j = P j)
    (hF_other : ∀ j : Pop, j ≠ k → F P' j i = F P j i) :
    generalLanchesterRHS L F X p I stratSubpop tactSubpop popNodes P' θ i -
        generalLanchesterRHS L F X p I stratSubpop tactSubpop popNodes P θ i =
      (L P' i - L P i) * p (subsetOrderParam (stratSubpop i) θ) - (X P' i - X P i) := by
  have hsum :
      (∑ j : Pop,
          F P' j i * P' j *
            I (subsetOrderParam (tactSubpop j) θ)
              (finsetPhaseCentroid (popNodes i) θ)
              (finsetPhaseCentroid (popNodes j) θ)) =
        ∑ j : Pop,
          F P j i * P j *
            I (subsetOrderParam (tactSubpop j) θ)
              (finsetPhaseCentroid (popNodes i) θ)
              (finsetPhaseCentroid (popNodes j) θ) := by
    classical
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjk : j = k
    · subst hjk
      simp only [hk i, hk' i, zero_mul]
    · rw [hF_other j hjk, hP_other j hjk]
  unfold generalLanchesterRHS
  rw [hsum]
  ring

/-- At full stress saturation ($H_k(P) = 0$), agent $k$ decouples from network interactions and
reverts to its intrinsic decision speed $\omega_k$. -/
@[simp]
theorem generalKuramotoRHS_of_stress_zero {Pop V : Type*} [Fintype V]
    (ω : V → ℝ) (H : (Pop → ℝ) → V → ℝ) (W Φ : Matrix V V ℝ)
    {P : Pop → ℝ} (θ : V → ℝ) {k : V} (hH : H P k = 0) :
    generalKuramotoRHS ω H W Φ P θ k = ω k := by
  simp [generalKuramotoRHS, hH]

/-- Along any differentiable trajectory under persistent stress saturation ($H_k(P(t)) = 0$), agent
$k$'s phase advances linearly at its intrinsic decision speed $\omega_k$. -/
theorem phase_eq_add_mul_of_stress_zero {Pop V : Type*} [Fintype V]
    {ω : V → ℝ} {H : (Pop → ℝ) → V → ℝ} {W Φ : Matrix V V ℝ}
    {P : ℝ → Pop → ℝ} {θ : ℝ → V → ℝ} {k : V}
    (hODE : ∀ t : ℝ, HasDerivAt (fun s ↦ θ s k) (generalKuramotoRHS ω H W Φ (P t) (θ t) k) t)
    (hH : ∀ t : ℝ, H (P t) k = 0) (t : ℝ) :
    θ t k = θ 0 k + ω k * t := by
  have hdiff : ∀ s : ℝ, HasDerivAt (fun u ↦ θ u k - ω k * u) 0 s := by
    intro s
    have h1 := hODE s
    rw [generalKuramotoRHS_of_stress_zero ω H W Φ (θ s) (hH s)] at h1
    have h2 : HasDerivAt (fun u ↦ ω k * u) (ω k) s := by
      simpa [mul_one] using (hasDerivAt_id s).const_mul (ω k)
    simpa [sub_self] using h1.fun_sub h2
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hdiff s).differentiableAt)
    (fun s ↦ (hdiff s).deriv) t 0
  linarith [hconst]

/-! ### Two-population model with synchronisation feedback -/

/-- The tactical initiative feedback function $I(\mathcal{O}_T, \bar{\theta}_i, \bar{\theta}_j) =
\mathcal{O}_T (\sin(\bar{\theta}_j - \bar{\theta}_i) + 2) / 2$. -/
noncomputable def initiativeFn (O_T θ_i θ_j : ℝ) : ℝ :=
  O_T * (Real.sin (θ_j - θ_i) + 2) / 2

/-- Definitional unfolding of `initiativeFn`. -/
theorem initiativeFn_def (O_T θ_i θ_j : ℝ) :
    initiativeFn O_T θ_i θ_j = O_T * (Real.sin (θ_j - θ_i) + 2) / 2 := by rfl

@[simp, grind =]
theorem initiativeFn_zero_left (θ_i θ_j : ℝ) :
    initiativeFn 0 θ_i θ_j = 0 := by
  simp [initiativeFn]

@[simp, grind =]
theorem initiativeFn_self (O_T θ : ℝ) :
    initiativeFn O_T θ θ = O_T := by
  simp [initiativeFn]

/-- Complementary initiative values between two populations sum to $2 \mathcal{O}_T$ for equal
tactical coherence $\mathcal{O}_T$. -/
theorem initiativeFn_add_symm (O_T θ_i θ_j : ℝ) :
    initiativeFn O_T θ_i θ_j + initiativeFn O_T θ_j θ_i = 2 * O_T := by
  have hsin : Real.sin (θ_i - θ_j) = -Real.sin (θ_j - θ_i) := by
    rw [← neg_sub θ_j θ_i, Real.sin_neg]
  unfold initiativeFn
  rw [hsin]
  ring

/-- Lower bound $\mathcal{O}_T / 2 \le I(\mathcal{O}_T, \bar{\theta}_i, \bar{\theta}_j)$ for
nonnegative tactical order parameter $\mathcal{O}_T \ge 0$. -/
theorem div_two_le_initiativeFn {O_T : ℝ} (hO : 0 ≤ O_T) (θ_i θ_j : ℝ) :
    O_T / 2 ≤ initiativeFn O_T θ_i θ_j := by
  unfold initiativeFn
  have hsin : -1 ≤ Real.sin (θ_j - θ_i) := Real.neg_one_le_sin _
  nlinarith

/-- Upper bound $I(\mathcal{O}_T, \bar{\theta}_i, \bar{\theta}_j) \le \frac{3}{2} \mathcal{O}_T$
for nonnegative tactical order parameter $\mathcal{O}_T \ge 0$. -/
theorem initiativeFn_le_three_halves {O_T : ℝ} (hO : 0 ≤ O_T) (θ_i θ_j : ℝ) :
    initiativeFn O_T θ_i θ_j ≤ (3 / 2) * O_T := by
  unfold initiativeFn
  have hsin : Real.sin (θ_j - θ_i) ≤ 1 := Real.sin_le_one _
  nlinarith

/-- The initiative function is strictly positive whenever tactical coherence is strictly positive
($\mathcal{O}_T > 0$). -/
theorem initiativeFn_pos {O_T : ℝ} (hO : 0 < O_T) (θ_i θ_j : ℝ) :
    0 < initiativeFn O_T θ_i θ_j :=
  lt_of_lt_of_le (half_pos hO) (div_two_le_initiativeFn hO.le θ_i θ_j)

/-- Decision-lead advantage: when $\mathcal{O}_T > 0$ and
$\sin(\bar{\theta}_j - \bar{\theta}_i) > 0$, population $j$ enjoys strictly greater tactical
initiative against $i$ than $i$ against $j$. -/
theorem initiativeFn_lt_of_sin_pos {O_T θ_i θ_j : ℝ} (hO : 0 < O_T)
    (hsin : 0 < Real.sin (θ_j - θ_i)) :
    initiativeFn O_T θ_j θ_i < initiativeFn O_T θ_i θ_j := by
  have hneg : Real.sin (θ_i - θ_j) = -Real.sin (θ_j - θ_i) := by
    rw [← neg_sub θ_j θ_i, Real.sin_neg]
  unfold initiativeFn
  rw [hneg]
  nlinarith

/-- Decision-lead advantage when population $j$'s phase centroid leads population $i$'s by an angle
in $(0, \pi)$. -/
theorem initiativeFn_lt_of_sub_mem_Ioo {O_T θ_i θ_j : ℝ} (hO : 0 < O_T)
    (hlead : θ_j - θ_i ∈ Set.Ioo 0 Real.pi) :
    initiativeFn O_T θ_j θ_i < initiativeFn O_T θ_i θ_j :=
  initiativeFn_lt_of_sin_pos hO (Real.sin_pos_of_mem_Ioo hlead)

/-- Resource-induced decision stress $H_i(P_1, P_2)$ on the disjoint union of two agent networks
$V_1 \oplus V_2$, equal to $1 - P_2$ on $V_1$ and $1 - P_1$ on $V_2$. -/
def twoPopStress {V₁ V₂ : Type*} (P : Fin 2 → ℝ) : V₁ ⊕ V₂ → ℝ :=
  Sum.elim (fun _ ↦ 1 - P 1) (fun _ ↦ 1 - P 0)

/-- Definitional unfolding of `twoPopStress`. -/
theorem twoPopStress_def {V₁ V₂ : Type*} (P : Fin 2 → ℝ) :
    (twoPopStress P : V₁ ⊕ V₂ → ℝ) = Sum.elim (fun _ ↦ 1 - P 1) (fun _ ↦ 1 - P 0) := by rfl

@[simp, grind =]
theorem twoPopStress_inl {V₁ V₂ : Type*} (P : Fin 2 → ℝ) (u : V₁) :
    twoPopStress (V₁ := V₁) (V₂ := V₂) P (Sum.inl u) = 1 - P 1 := by rfl

@[simp, grind =]
theorem twoPopStress_inr {V₁ V₂ : Type*} (P : Fin 2 → ℝ) (v : V₂) :
    twoPopStress (V₁ := V₁) (V₂ := V₂) P (Sum.inr v) = 1 - P 0 := by rfl

/-- Canonical embedding of the two population node sets $V_1$ and $V_2$ as `Finset (V₁ ⊕ V₂)`. -/
def twoPopNodes (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂] : Fin 2 → Finset (V₁ ⊕ V₂) :=
  ![Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩,
    Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩]

@[simp]
theorem finsetPhaseCentroid_twoPopNodes_zero {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (θ : V₁ ⊕ V₂ → ℝ) :
    finsetPhaseCentroid (twoPopNodes V₁ V₂ 0) θ =
      (Fintype.card V₁ : ℝ)⁻¹ * ∑ u : V₁, θ (Sum.inl u) := by
  simp [twoPopNodes, finsetPhaseCentroid]

@[simp]
theorem finsetPhaseCentroid_twoPopNodes_one {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (θ : V₁ ⊕ V₂ → ℝ) :
    finsetPhaseCentroid (twoPopNodes V₁ V₂ 1) θ =
      (Fintype.card V₂ : ℝ)⁻¹ * ∑ v : V₂, θ (Sum.inr v) := by
  simp [twoPopNodes, finsetPhaseCentroid]

/-- Explicit right-hand side for population $1$ in the two-population model with synchronisation
feedback. -/
noncomputable def twoPopSyncPop₁RHS {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (r β : Fin 2 → ℝ) (S₁ T₂ : Finset (V₁ ⊕ V₂))
    (P : Fin 2 → ℝ) (θ : V₁ ⊕ V₂ → ℝ) : ℝ :=
  r 0 * P 0 * (1 - P 0) * subsetOrderParam S₁ θ -
    β 1 * P 0 * P 1 * subsetOrderParam T₂ θ *
      (Real.sin (finsetPhaseCentroid (twoPopNodes V₁ V₂ 1) θ -
        finsetPhaseCentroid (twoPopNodes V₁ V₂ 0) θ) + 2) / 2

/-- Explicit right-hand side for population $2$ in the two-population model with synchronisation
feedback. -/
noncomputable def twoPopSyncPop₂RHS {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (r β : Fin 2 → ℝ) (S₂ T₁ : Finset (V₁ ⊕ V₂))
    (P : Fin 2 → ℝ) (θ : V₁ ⊕ V₂ → ℝ) : ℝ :=
  r 1 * P 1 * (1 - P 1) * subsetOrderParam S₂ θ -
    β 0 * P 1 * P 0 * subsetOrderParam T₁ θ *
      (Real.sin (finsetPhaseCentroid (twoPopNodes V₁ V₂ 0) θ -
        finsetPhaseCentroid (twoPopNodes V₁ V₂ 1) θ) + 2) / 2

/-- Explicit phase right-hand side on $V_1 \oplus V_2$ in the two-population model with
synchronisation feedback. -/
noncomputable def twoPopSyncPhaseRHS {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (ω : V₁ ⊕ V₂ → ℝ) (W Φ : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ)
    (P : Fin 2 → ℝ) (θ : V₁ ⊕ V₂ → ℝ) (i : V₁ ⊕ V₂) : ℝ :=
  ω i + twoPopStress P i * ∑ j : V₁ ⊕ V₂, W i j * Real.sin (θ j - θ i + Φ i j)

/-- Definitional unfolding of `twoPopSyncPop₁RHS`. -/
theorem twoPopSyncPop₁RHS_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (r β : Fin 2 → ℝ) (S₁ T₂ : Finset (V₁ ⊕ V₂)) (P : Fin 2 → ℝ) (θ : V₁ ⊕ V₂ → ℝ) :
    twoPopSyncPop₁RHS r β S₁ T₂ P θ =
      r 0 * P 0 * (1 - P 0) * subsetOrderParam S₁ θ -
        β 1 * P 0 * P 1 * subsetOrderParam T₂ θ *
          (Real.sin (finsetPhaseCentroid (twoPopNodes V₁ V₂ 1) θ -
            finsetPhaseCentroid (twoPopNodes V₁ V₂ 0) θ) + 2) / 2 := by
  rfl

/-- Definitional unfolding of `twoPopSyncPop₂RHS`. -/
theorem twoPopSyncPop₂RHS_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (r β : Fin 2 → ℝ) (S₂ T₁ : Finset (V₁ ⊕ V₂)) (P : Fin 2 → ℝ) (θ : V₁ ⊕ V₂ → ℝ) :
    twoPopSyncPop₂RHS r β S₂ T₁ P θ =
      r 1 * P 1 * (1 - P 1) * subsetOrderParam S₂ θ -
        β 0 * P 1 * P 0 * subsetOrderParam T₁ θ *
          (Real.sin (finsetPhaseCentroid (twoPopNodes V₁ V₂ 0) θ -
            finsetPhaseCentroid (twoPopNodes V₁ V₂ 1) θ) + 2) / 2 := by
  rfl

/-- Definitional unfolding of `twoPopSyncPhaseRHS`. -/
theorem twoPopSyncPhaseRHS_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (ω : V₁ ⊕ V₂ → ℝ) (W Φ : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ)
    (P : Fin 2 → ℝ) (θ : V₁ ⊕ V₂ → ℝ) (i : V₁ ⊕ V₂) :
    twoPopSyncPhaseRHS ω W Φ P θ i =
      ω i + twoPopStress P i * ∑ j : V₁ ⊕ V₂, W i j * Real.sin (θ j - θ i + Φ i j) := by
  rfl

/-- Exact specialisation of `generalLanchesterRHS` at $i = 0$ to `twoPopSyncPop₁RHS` using the
competition rate $F_{ji} = (1 - \delta_{ij}) \beta_j P_i$. -/
theorem generalLanchesterRHS_twoPop_zero {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (r β : Fin 2 → ℝ) (S₁ S₂ T₁ T₂ : Finset (V₁ ⊕ V₂))
    (P : Fin 2 → ℝ) (θ : V₁ ⊕ V₂ → ℝ) :
    generalLanchesterRHS
        (fun P i ↦ r i * P i * (1 - P i))
        (fun P j i ↦ if j = i then 0 else β j * P i)
        (fun _ _ ↦ 0)
        (fun x ↦ x)
        initiativeFn
        ![S₁, S₂] ![T₁, T₂] (twoPopNodes V₁ V₂) P θ 0 =
      twoPopSyncPop₁RHS r β S₁ T₂ P θ := by
  unfold generalLanchesterRHS twoPopSyncPop₁RHS initiativeFn
  rw [Fin.sum_univ_two]
  simp only [Fin.isValue, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, one_ne_zero]
  ring

/-- Exact specialisation of `generalLanchesterRHS` at $i = 1$ to `twoPopSyncPop₂RHS` using the
competition rate $F_{ji} = (1 - \delta_{ij}) \beta_j P_i$. -/
theorem generalLanchesterRHS_twoPop_one {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (r β : Fin 2 → ℝ) (S₁ S₂ T₁ T₂ : Finset (V₁ ⊕ V₂))
    (P : Fin 2 → ℝ) (θ : V₁ ⊕ V₂ → ℝ) :
    generalLanchesterRHS
        (fun P i ↦ r i * P i * (1 - P i))
        (fun P j i ↦ if j = i then 0 else β j * P i)
        (fun _ _ ↦ 0)
        (fun x ↦ x)
        initiativeFn
        ![S₁, S₂] ![T₁, T₂] (twoPopNodes V₁ V₂) P θ 1 =
      twoPopSyncPop₂RHS r β S₂ T₁ P θ := by
  unfold generalLanchesterRHS twoPopSyncPop₂RHS initiativeFn
  rw [Fin.sum_univ_two]
  simp only [Fin.isValue, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, zero_ne_one]
  ring

/-- Exact specialisation of `generalKuramotoRHS` with `twoPopStress` to `twoPopSyncPhaseRHS`. -/
theorem generalKuramotoRHS_twoPop {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (ω : V₁ ⊕ V₂ → ℝ) (W Φ : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ)
    (P : Fin 2 → ℝ) (θ : V₁ ⊕ V₂ → ℝ) (i : V₁ ⊕ V₂) :
    generalKuramotoRHS ω twoPopStress W Φ P θ i = twoPopSyncPhaseRHS ω W Φ P θ i := by
  rfl

/-- With the literal competition formula $F_{ji} = (1 - \delta_{ij}) \beta_i P_i$, whenever
$\beta_1 \neq \beta_2$, $P_1 > 0$, $P_2 > 0$, and $\mathcal{O}_{T_2}(\theta) > 0$, the general
Lanchester right-hand side at $i = 0$ strictly disagrees with `twoPopSyncPop₁RHS`. -/
theorem generalLanchesterRHS_twoPop_printed_ne {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {r β : Fin 2 → ℝ} {S₁ S₂ T₁ T₂ : Finset (V₁ ⊕ V₂)}
    {P : Fin 2 → ℝ} {θ : V₁ ⊕ V₂ → ℝ}
    (hβ : β 0 ≠ β 1) (hP₀ : 0 < P 0) (hP₁ : 0 < P 1)
    (hO : 0 < subsetOrderParam T₂ θ) :
    generalLanchesterRHS
        (fun P i ↦ r i * P i * (1 - P i))
        (fun P j i ↦ if j = i then 0 else β i * P i)
        (fun _ _ ↦ 0)
        (fun x ↦ x)
        initiativeFn
        ![S₁, S₂] ![T₁, T₂] (twoPopNodes V₁ V₂) P θ 0 ≠
      twoPopSyncPop₁RHS r β S₁ T₂ P θ := by
  have hdiff :
      generalLanchesterRHS
          (fun P i ↦ r i * P i * (1 - P i))
          (fun P j i ↦ if j = i then 0 else β i * P i)
          (fun _ _ ↦ 0)
          (fun x ↦ x)
          initiativeFn
          ![S₁, S₂] ![T₁, T₂] (twoPopNodes V₁ V₂) P θ 0 -
        twoPopSyncPop₁RHS r β S₁ T₂ P θ =
      (β 1 - β 0) * P 0 * P 1 *
        initiativeFn (subsetOrderParam T₂ θ)
          (finsetPhaseCentroid (twoPopNodes V₁ V₂ 0) θ)
          (finsetPhaseCentroid (twoPopNodes V₁ V₂ 1) θ) := by
    unfold generalLanchesterRHS twoPopSyncPop₁RHS initiativeFn
    rw [Fin.sum_univ_two]
    simp only [Fin.isValue, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, one_ne_zero]
    ring
  intro heq
  have hzero :
      (β 1 - β 0) * P 0 * P 1 *
        initiativeFn (subsetOrderParam T₂ θ)
          (finsetPhaseCentroid (twoPopNodes V₁ V₂ 0) θ)
          (finsetPhaseCentroid (twoPopNodes V₁ V₂ 1) θ) = 0 := by
    rw [← hdiff, heq, sub_self]
  have hinit_pos :
      0 < initiativeFn (subsetOrderParam T₂ θ)
        (finsetPhaseCentroid (twoPopNodes V₁ V₂ 0) θ)
        (finsetPhaseCentroid (twoPopNodes V₁ V₂ 1) θ) :=
    initiativeFn_pos hO _ _
  have hne_prod :
      (β 1 - β 0) * P 0 * P 1 *
        initiativeFn (subsetOrderParam T₂ θ)
          (finsetPhaseCentroid (twoPopNodes V₁ V₂ 0) θ)
          (finsetPhaseCentroid (twoPopNodes V₁ V₂ 1) θ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hβ.symm) hP₀.ne') hP₁.ne')
      hinit_pos.ne'
  exact hne_prod hzero

/-- Concrete unconditional counterexample on `Fin 21 ⊕ Fin 21` with $r = (3, 5/2)$,
$\beta = (3, 2)$, $P = (1/2, 1/2)$, and synchronised phases $\theta \equiv 0$, witnessing that the
printed competition formula $F_{ji} = (1 - \delta_{ij}) \beta_i P_i$ disagrees with
`twoPopSyncPop₁RHS` and `twoPopSyncPop₂RHS`. -/
theorem printed_twoPop_competition_index_discrepancy :
    let V := Fin 21 ⊕ Fin 21
    let r : Fin 2 → ℝ := ![3, 5 / 2]
    let β : Fin 2 → ℝ := ![3, 2]
    let P : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let θ : V → ℝ := fun _ ↦ 0
    let nodes := twoPopNodes (Fin 21) (Fin 21)
    generalLanchesterRHS
        (fun P i ↦ r i * P i * (1 - P i))
        (fun P j i ↦ if j = i then 0 else β i * P i)
        (fun _ _ ↦ 0) (fun x ↦ x) initiativeFn
        nodes nodes nodes P θ 0 ≠
      twoPopSyncPop₁RHS r β (nodes 0) (nodes 1) P θ ∧
    generalLanchesterRHS
        (fun P i ↦ r i * P i * (1 - P i))
        (fun P j i ↦ if j = i then 0 else β i * P i)
        (fun _ _ ↦ 0) (fun x ↦ x) initiativeFn
        nodes nodes nodes P θ 1 ≠
      twoPopSyncPop₂RHS r β (nodes 1) (nodes 0) P θ := by
  dsimp only
  have hne0 : (twoPopNodes (Fin 21) (Fin 21) 0).Nonempty := by
    simp [twoPopNodes]
  have hne1 : (twoPopNodes (Fin 21) (Fin 21) 1).Nonempty := by
    simp [twoPopNodes]
  constructor
  · refine generalLanchesterRHS_twoPop_printed_ne (by norm_num) (by norm_num) (by norm_num) ?_
    have hO1 : subsetOrderParam (twoPopNodes (Fin 21) (Fin 21) 1) (fun _ ↦ (0 : ℝ)) = 1 :=
      subsetOrderParam_const hne1 0
    rw [show (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (Fin 21 ⊕ Fin 21)) =
      twoPopNodes (Fin 21) (Fin 21) 1 from rfl, hO1]
    exact one_pos
  · intro heq
    have hO0 : subsetOrderParam (twoPopNodes (Fin 21) (Fin 21) 0) (fun _ ↦ (0 : ℝ)) = 1 :=
      subsetOrderParam_const hne0 0
    have hO1 : subsetOrderParam (twoPopNodes (Fin 21) (Fin 21) 1) (fun _ ↦ (0 : ℝ)) = 1 :=
      subsetOrderParam_const hne1 0
    have hC0 : finsetPhaseCentroid (twoPopNodes (Fin 21) (Fin 21) 0) (fun _ ↦ (0 : ℝ)) = 0 :=
      finsetPhaseCentroid_const hne0 0
    have hC1 : finsetPhaseCentroid (twoPopNodes (Fin 21) (Fin 21) 1) (fun _ ↦ (0 : ℝ)) = 0 :=
      finsetPhaseCentroid_const hne1 0
    unfold generalLanchesterRHS twoPopSyncPop₂RHS initiativeFn at heq
    rw [Fin.sum_univ_two] at heq
    simp only [Fin.isValue, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, zero_ne_one,
      hO0, hO1, hC0, hC1, sub_self, Real.sin_zero] at heq
    norm_num at heq

/-- Under full strategic and tactical synchronisation ($\mathcal{O}_{S_1} = 1$,
$\mathcal{O}_{T_2} = 1$), `twoPopSyncPop₁RHS` reduces to the unmodulated two-population
Lotka–Volterra–Lanchester form. -/
theorem twoPopSyncPop₁RHS_of_sync {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (r β : Fin 2 → ℝ) {S₁ T₂ : Finset (V₁ ⊕ V₂)}
    (P : Fin 2 → ℝ) {θ : V₁ ⊕ V₂ → ℝ}
    (hS₁ : subsetOrderParam S₁ θ = 1) (hT₂ : subsetOrderParam T₂ θ = 1) :
    twoPopSyncPop₁RHS r β S₁ T₂ P θ =
      r 0 * P 0 * (1 - P 0) -
        β 1 * P 0 * P 1 *
          (Real.sin (finsetPhaseCentroid (twoPopNodes V₁ V₂ 1) θ -
            finsetPhaseCentroid (twoPopNodes V₁ V₂ 0) θ) + 2) / 2 := by
  unfold twoPopSyncPop₁RHS
  rw [hS₁, hT₂]
  ring

/-- Under full strategic and tactical synchronisation ($\mathcal{O}_{S_2} = 1$,
$\mathcal{O}_{T_1} = 1$), `twoPopSyncPop₂RHS` reduces to the unmodulated two-population
Lotka–Volterra–Lanchester form. -/
theorem twoPopSyncPop₂RHS_of_sync {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (r β : Fin 2 → ℝ) {S₂ T₁ : Finset (V₁ ⊕ V₂)}
    (P : Fin 2 → ℝ) {θ : V₁ ⊕ V₂ → ℝ}
    (hS₂ : subsetOrderParam S₂ θ = 1) (hT₁ : subsetOrderParam T₁ θ = 1) :
    twoPopSyncPop₂RHS r β S₂ T₁ P θ =
      r 1 * P 1 * (1 - P 1) -
        β 0 * P 1 * P 0 *
          (Real.sin (finsetPhaseCentroid (twoPopNodes V₁ V₂ 0) θ -
            finsetPhaseCentroid (twoPopNodes V₁ V₂ 1) θ) + 2) / 2 := by
  unfold twoPopSyncPop₂RHS
  rw [hS₂, hT₁]
  ring

end Papers.arxiv_2212_07029
