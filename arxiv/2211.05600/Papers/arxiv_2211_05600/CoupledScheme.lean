module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangyao Zhu, Juntao Huang, Yang Yang,
   "Bound-preserving discontinuous Galerkin methods with modified Patankar time integrations for
   chemical reacting flows", arXiv:2211.05600, https://arxiv.org/abs/2211.05600. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_05600.Multistep
public import Papers.arxiv_2211_05600.Limiter

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coupled Bound-Preserving DG + MPMS2/MPMS3 Scheme and Main Theorem

Formalization of Sections 3.3 and 3.5 of Zhu, Huang, and Yang (`arXiv:2211.05600`), building on
the four-step Zhang–Shu slope limiter (`boundPreservingLimiter`) and finite cell quadrature sets
(`cellGaussPointSet`, `cellQuadratureNodeSet`) from `Papers.arxiv_2211_05600.Limiter`:
* Assumption 2.1 (`ConvectionEulerPositivity`) and unconditional positivity preservation of the
  convection-coupled second- and third-order Modified Patankar multi-step schemes
  (`coupledMPMS2Step` under `Δt ≤ 1/2 Δt₀` and `coupledMPMS3Step` under `Δt ≤ 1/3 Δt₀`),
* Structural non-endothermic reaction condition (`ProdDestrSystem.IsNonEndothermic`), the discrete
  Patankar enthalpy-change identity (`sum_patankarSolve_mul_enthalpy_sub`), total density
  conservation (`eulerSpeciesPatankarUpdate_rho`), and admissibility of the local Modified Patankar
  reaction step (`eulerSpeciesPatankarUpdate_inAdmissibleSet`,
  `eulerSpeciesPatankarUpdate_inAdmissibleSet_of_energy_margin`),
* Concrete endothermic counterexample (`theorem33_endothermic_counterexample`) showing that
  Theorem 3.3 can fail without a thermodynamic enthalpy restriction when reactions are endothermic,
  and
* Main Theorem (`Theorem 3.3`, `coupledDGMPMS2_bound_preserving` and
  `coupledDGMPMS3_bound_preserving`) for non-endothermic balanced reaction systems, proving
  admissibility in `G`, total mass conservation across Steps 2–3, Step-4 cell-average preservation,
  and mass-fraction bounds `0 < z_i ≤ 1`.

## Main declarations

* `Papers.arxiv_2211_05600.ConvectionEulerPositivity`: Assumption 2.1 (`c + Δt F(c) ≥ 0` for
  `0 ≤ Δt ≤ Δt₀`).
* `Papers.arxiv_2211_05600.coupledMPMS2Step`,
  `Papers.arxiv_2211_05600.coupledMPMS2_pos_preserving`: coupled MPMS2 update and positivity under
  `Δt ≤ (1 / 2) * Δt₀`.
* `Papers.arxiv_2211_05600.coupledMPMS3Step`,
  `Papers.arxiv_2211_05600.coupledMPMS3_pos_preserving`: coupled MPMS3 update and positivity under
  `Δt ≤ (1 / 3) * Δt₀`.
* `Papers.arxiv_2211_05600.ProdDestrSystem.IsNonEndothermic`,
  `Papers.arxiv_2211_05600.sum_patankarSolve_mul_enthalpy_sub`,
  `Papers.arxiv_2211_05600.eulerSpeciesPatankarUpdate`,
  `Papers.arxiv_2211_05600.eulerSpeciesPatankarUpdate_rho`,
  `Papers.arxiv_2211_05600.eulerSpeciesPatankarUpdate_inAdmissibleSet`,
  `Papers.arxiv_2211_05600.eulerSpeciesPatankarUpdate_inAdmissibleSet_of_energy_margin`:
  local Modified Patankar reaction update, enthalpy-change identity, mass conservation, and
  admissibility in `G`.
* `Papers.arxiv_2211_05600.theorem33_endothermic_counterexample`: concrete two-species
  counterexample for endothermic reaction rates.
* `Papers.arxiv_2211_05600.coupledDGMPMS2Stage1`,
  `Papers.arxiv_2211_05600.coupledDGMPMS2Stage1_inAdmissibleSet`,
  `Papers.arxiv_2211_05600.coupledDGMPMS3Stage1`,
  `Papers.arxiv_2211_05600.coupledDGMPMS3Stage1_inAdmissibleSet`: Step 1 convection cell-average
  updates and admissibility.
* `Papers.arxiv_2211_05600.coupledDGMPMS2_bound_preserving`,
  `Papers.arxiv_2211_05600.coupledDGMPMS3_bound_preserving`: Main Theorem (`Theorem 3.3`).

## Source correspondence

* `paper.tex` (`\eqref{equation2.20}`, Assumption 2.1,
  `\eqref{MPMS2}`, `\eqref{MPMS3}`, Section 3.5 flow chart, Main Theorem): lines 446–482,
  513–557.

## Formalization Notes

* In `paper.tex` (Section 3.5, Theorem 3.3, lines 540–557), the
  bound-preserving statement for the coupled DG + MPMS2/MPMS3 scheme omits a thermodynamic
  condition on the species enthalpies `q_i` (such as non-endothermicity `p_{ij}(c)(q_i - q_j) ≤ 0`
  or an initial thermal energy margin `ρ q_i < E - K`). While Step 3 preserves total density
  `ρ = ∑_i c_i` and strict positivity `c_i > 0`, an endothermic transfer `p_{ij} > 0` with
  `q_i > q_j` increases `∑_i c_i q_i` at fixed total energy `E` and momentum `(m, n)`, which can
  drive the ideal-gas pressure `p = (γ - 1)(E - (m^2 + n^2)/(2ρ) - ∑_i c_i q_i)` strictly
  negative even under the CFL condition (`theorem33_endothermic_counterexample`). Under
  `sys.IsNonEndothermic q`, `sum_patankarSolve_mul_enthalpy_sub` implies
  `∑_i c_i^{n+1} q_i ≤ ∑_i c_i^{(2)} q_i`, guaranteeing `p(U^{n+1}) ≥ p(U^{(2)}) > 0`
  (`coupledDGMPMS2_bound_preserving`, `coupledDGMPMS3_bound_preserving`).
-/

@[expose] public section

namespace Papers.arxiv_2211_05600

open scoped BigOperators

/-! ### Section 3.3: Coupled Convection–Reaction MPMS2 and MPMS3 Schemes -/

/-- **Assumption 2.1**: the forward-Euler discretization `c + Δt F(c)` of the spatial convection
operator preserves nonnegativity for all `0 ≤ Δt ≤ Δt₀`. -/
def ConvectionEulerPositivity {κ ι : Type*} (F : (κ → ι → ℝ) → κ → ι → ℝ) (Δt₀ : ℝ) : Prop :=
  0 < Δt₀ ∧ ∀ (c : κ → ι → ℝ), (∀ k i, 0 ≤ c k i) →
    ∀ (dt : ℝ), 0 ≤ dt → dt ≤ Δt₀ → ∀ k i, 0 ≤ c k i + dt * F c k i

/-- Coupled second-order Modified Patankar multi-step scheme (`\eqref{MPMS2}`) with spatial
convection operator `F`:
`c_{k,i}^{n+1} = 1/4 c_{k,i}^{n-2} + 3/4 c_{k,i}^n + 3/2 Δt F_{k,i}(c^n) +`
`3/2 Δt (∑_j p_{k,i,j}^n c_{k,j}^{n+1}/σ_{k,j} - ∑_j d_{k,i,j}^n c_{k,i}^{n+1}/σ_{k,i})`. -/
noncomputable def coupledMPMS2Step {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (sys : κ → ProdDestrSystem ι) (F : (κ → ι → ℝ) → κ → ι → ℝ)
    (dt s r : ℝ) (cPrev2 cPrev1 cCurr : κ → ι → ℝ) (k : κ) : ι → ℝ :=
  patankarSolve ((3 / 2 : ℝ) * dt) ((sys k).p (cCurr k)) ((sys k).d (cCurr k))
    (mpms2Sigma s r (cPrev2 k) (cPrev1 k) (cCurr k))
    (fun i ↦ (1 / 4 : ℝ) * cPrev2 k i + (3 / 4 : ℝ) * cCurr k i +
      (3 / 2 : ℝ) * dt * F cCurr k i)

/-- Unfolding lemma for `coupledMPMS2Step`. -/
lemma coupledMPMS2Step_def {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (sys : κ → ProdDestrSystem ι) (F : (κ → ι → ℝ) → κ → ι → ℝ)
    (dt s r : ℝ) (cPrev2 cPrev1 cCurr : κ → ι → ℝ) (k : κ) :
    coupledMPMS2Step sys F dt s r cPrev2 cPrev1 cCurr k =
      patankarSolve ((3 / 2 : ℝ) * dt) ((sys k).p (cCurr k)) ((sys k).d (cCurr k))
        (mpms2Sigma s r (cPrev2 k) (cPrev1 k) (cCurr k))
        (fun i ↦ (1 / 4 : ℝ) * cPrev2 k i + (3 / 4 : ℝ) * cCurr k i +
          (3 / 2 : ℝ) * dt * F cCurr k i) :=
  rfl

/-- Total species sum identity for `coupledMPMS2Step`. -/
theorem sum_coupledMPMS2Step {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    {sys : κ → ProdDestrSystem ι} (hbal : ∀ k, (sys k).IsBalanced)
    (F : (κ → ι → ℝ) → κ → ι → ℝ) {dt : ℝ} (hdt : 0 ≤ dt) (s r : ℝ)
    {cPrev2 cPrev1 cCurr : κ → ι → ℝ}
    (h2 : ∀ k i, 0 < cPrev2 k i) (h1 : ∀ k i, 0 < cPrev1 k i) (h0 : ∀ k i, 0 < cCurr k i)
    (k : κ) :
    ∑ i, coupledMPMS2Step sys F dt s r cPrev2 cPrev1 cCurr k i =
      (1 / 4 : ℝ) * ∑ i, cPrev2 k i + (3 / 4 : ℝ) * ∑ i, cCurr k i +
        (3 / 2 : ℝ) * dt * ∑ i, F cCurr k i := by
  have hc0 : ∀ i, 0 ≤ cCurr k i := fun i ↦ (h0 k i).le
  rw [coupledMPMS2Step_def, sum_patankarSolve (by linarith)
    (fun i j ↦ (hbal k (cCurr k) hc0 i j).2) (fun i j ↦ (hbal k (cCurr k) hc0 i j).1)
    (mpms2Sigma_pos s r (h2 k) (h1 k) (h0 k))]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- **Positivity preservation of the coupled MPMS2 scheme (`\eqref{MPMS2}`)**: under
Assumption 2.1 and the time step restriction `0 ≤ Δt ≤ (1 / 2) * Δt₀`, positive history states
`c^{n-2}, c^{n-1}, c^n > 0` produce a strictly positive update `c^{n+1} > 0`. -/
theorem coupledMPMS2_pos_preserving {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    {sys : κ → ProdDestrSystem ι} (hbal : ∀ k, (sys k).IsBalanced)
    {F : (κ → ι → ℝ) → κ → ι → ℝ} {Δt₀ : ℝ} (hconv : ConvectionEulerPositivity F Δt₀)
    {dt : ℝ} (hdt0 : 0 ≤ dt) (hdt : dt ≤ (1 / 2 : ℝ) * Δt₀) (s r : ℝ)
    {cPrev2 cPrev1 cCurr : κ → ι → ℝ}
    (h2 : ∀ k i, 0 < cPrev2 k i) (h1 : ∀ k i, 0 < cPrev1 k i) (h0 : ∀ k i, 0 < cCurr k i)
    (k : κ) (i : ι) :
    0 < coupledMPMS2Step sys F dt s r cPrev2 cPrev1 cCurr k i := by
  have hc0 : ∀ j, 0 ≤ cCurr k j := fun j ↦ (h0 k j).le
  refine patankarSolve_pos (by linarith)
    (fun a b ↦ (hbal k (cCurr k) hc0 a b).2) (fun a b ↦ (hbal k (cCurr k) hc0 a b).1)
    (mpms2Sigma_pos s r (h2 k) (h1 k) (h0 k)) (fun j ↦ ?_) i
  have heuler := hconv.2 cCurr (fun m a ↦ (h0 m a).le) (2 * dt)
    (by linarith) (by linarith) k j
  have h2j := h2 k j
  linarith

/-- Coupled third-order Modified Patankar multi-step scheme (`\eqref{MPMS3}`) with spatial
convection operator `F`. -/
noncomputable def coupledMPMS3Step {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (sys : κ → ProdDestrSystem ι) (F : (κ → ι → ℝ) → κ → ι → ℝ)
    (dt s r pExp : ℝ) (cPrev3 cPrev2 cPrev1 cCurr : κ → ι → ℝ) (k : κ) : ι → ℝ :=
  patankarSolve dt
    (fun i j ↦ (4 / 9 : ℝ) * (sys k).p (cPrev3 k) i j + (16 / 9 : ℝ) * (sys k).p (cCurr k) i j)
    (fun i j ↦ (4 / 9 : ℝ) * (sys k).d (cPrev3 k) i j + (16 / 9 : ℝ) * (sys k).d (cCurr k) i j)
    (mpms3Sigma s r pExp (cPrev3 k) (cPrev2 k) (cPrev1 k) (cCurr k))
    (fun i ↦ (11 / 27 : ℝ) * cPrev3 k i + (16 / 27 : ℝ) * cCurr k i +
      dt * ((4 / 9 : ℝ) * F cPrev3 k i + (16 / 9 : ℝ) * F cCurr k i))

/-- Unfolding lemma for `coupledMPMS3Step`. -/
lemma coupledMPMS3Step_def {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (sys : κ → ProdDestrSystem ι) (F : (κ → ι → ℝ) → κ → ι → ℝ)
    (dt s r pExp : ℝ) (cPrev3 cPrev2 cPrev1 cCurr : κ → ι → ℝ) (k : κ) :
    coupledMPMS3Step sys F dt s r pExp cPrev3 cPrev2 cPrev1 cCurr k =
      patankarSolve dt
        (fun i j ↦ (4 / 9 : ℝ) * (sys k).p (cPrev3 k) i j +
          (16 / 9 : ℝ) * (sys k).p (cCurr k) i j)
        (fun i j ↦ (4 / 9 : ℝ) * (sys k).d (cPrev3 k) i j +
          (16 / 9 : ℝ) * (sys k).d (cCurr k) i j)
        (mpms3Sigma s r pExp (cPrev3 k) (cPrev2 k) (cPrev1 k) (cCurr k))
        (fun i ↦ (11 / 27 : ℝ) * cPrev3 k i + (16 / 27 : ℝ) * cCurr k i +
          dt * ((4 / 9 : ℝ) * F cPrev3 k i + (16 / 9 : ℝ) * F cCurr k i)) :=
  rfl

/-- Total species sum identity for `coupledMPMS3Step`. -/
theorem sum_coupledMPMS3Step {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    {sys : κ → ProdDestrSystem ι} (hbal : ∀ k, (sys k).IsBalanced)
    (F : (κ → ι → ℝ) → κ → ι → ℝ) {dt : ℝ} (hdt : 0 ≤ dt) (s r pExp : ℝ)
    {cPrev3 cPrev2 cPrev1 cCurr : κ → ι → ℝ}
    (h3 : ∀ k i, 0 < cPrev3 k i) (h2 : ∀ k i, 0 < cPrev2 k i)
    (h1 : ∀ k i, 0 < cPrev1 k i) (h0 : ∀ k i, 0 < cCurr k i) (k : κ) :
    ∑ i, coupledMPMS3Step sys F dt s r pExp cPrev3 cPrev2 cPrev1 cCurr k i =
      (11 / 27 : ℝ) * ∑ i, cPrev3 k i + (16 / 27 : ℝ) * ∑ i, cCurr k i +
        dt * ((4 / 9 : ℝ) * ∑ i, F cPrev3 k i + (16 / 9 : ℝ) * ∑ i, F cCurr k i) := by
  have hc30 : ∀ i, 0 ≤ cPrev3 k i := fun i ↦ (h3 k i).le
  have hc00 : ∀ i, 0 ≤ cCurr k i := fun i ↦ (h0 k i).le
  rw [coupledMPMS3Step_def, sum_patankarSolve hdt
    (fun i j ↦ by rw [(hbal k (cPrev3 k) hc30 i j).2, (hbal k (cCurr k) hc00 i j).2])
    (fun i j ↦ add_nonneg (mul_nonneg (by norm_num) (hbal k (cPrev3 k) hc30 i j).1)
      (mul_nonneg (by norm_num) (hbal k (cCurr k) hc00 i j).1))
    (mpms3Sigma_pos s r pExp (h3 k) (h2 k) (h1 k) (h0 k))]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- **Positivity preservation of the coupled MPMS3 scheme (`\eqref{MPMS3}`)**: under
Assumption 2.1 and the time step restriction `0 ≤ Δt ≤ (1 / 3) * Δt₀`, positive history states
`c^{n-3}, c^{n-2}, c^{n-1}, c^n > 0` produce a strictly positive update `c^{n+1} > 0`. -/
theorem coupledMPMS3_pos_preserving {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    {sys : κ → ProdDestrSystem ι} (hbal : ∀ k, (sys k).IsBalanced)
    {F : (κ → ι → ℝ) → κ → ι → ℝ} {Δt₀ : ℝ} (hconv : ConvectionEulerPositivity F Δt₀)
    {dt : ℝ} (hdt0 : 0 ≤ dt) (hdt : dt ≤ (1 / 3 : ℝ) * Δt₀) (s r pExp : ℝ)
    {cPrev3 cPrev2 cPrev1 cCurr : κ → ι → ℝ}
    (h3 : ∀ k i, 0 < cPrev3 k i) (h2 : ∀ k i, 0 < cPrev2 k i)
    (h1 : ∀ k i, 0 < cPrev1 k i) (h0 : ∀ k i, 0 < cCurr k i)
    (k : κ) (i : ι) :
    0 < coupledMPMS3Step sys F dt s r pExp cPrev3 cPrev2 cPrev1 cCurr k i := by
  have hc30 : ∀ j, 0 ≤ cPrev3 k j := fun j ↦ (h3 k j).le
  have hc00 : ∀ j, 0 ≤ cCurr k j := fun j ↦ (h0 k j).le
  refine patankarSolve_pos hdt0
    (fun a b ↦ by rw [(hbal k (cPrev3 k) hc30 a b).2, (hbal k (cCurr k) hc00 a b).2])
    (fun a b ↦ add_nonneg (mul_nonneg (by norm_num) (hbal k (cPrev3 k) hc30 a b).1)
      (mul_nonneg (by norm_num) (hbal k (cCurr k) hc00 a b).1))
    (mpms3Sigma_pos s r pExp (h3 k) (h2 k) (h1 k) (h0 k)) (fun j ↦ ?_) i
  have heuler3 := hconv.2 cPrev3 (fun m a ↦ (h3 m a).le) (3 * dt)
    (by linarith) (by linarith) k j
  have heuler0 := hconv.2 cCurr (fun m a ↦ (h0 m a).le) (3 * dt)
    (by linarith) (by linarith) k j
  have h3j := h3 k j
  linarith

/-! ### Section 3.5: Full Coupled DG + MPMS2/MPMS3 Algorithm and Main Theorem -/

/-- A production–destruction system is non-endothermic with respect to species enthalpies `q`
if every active transfer `j → i` (`p_{ij}(c) > 0`) satisfies `q_i ≤ q_j`, equivalently
`p_{ij}(c) * (q_i - q_j) ≤ 0` on nonnegative states. -/
def ProdDestrSystem.IsNonEndothermic {M : ℕ} (sys : ProdDestrSystem (Fin M))
    (q : Fin M → ℝ) : Prop :=
  ∀ c : Fin M → ℝ, (∀ i, 0 ≤ c i) → ∀ i j : Fin M, sys.p c i j * (q i - q j) ≤ 0

/-- Unfolding lemma for `ProdDestrSystem.IsNonEndothermic`. -/
theorem ProdDestrSystem.isNonEndothermic_def {M : ℕ} (sys : ProdDestrSystem (Fin M))
    (q : Fin M → ℝ) :
    sys.IsNonEndothermic q =
      ∀ c : Fin M → ℝ, (∀ i, 0 ≤ c i) → ∀ i j : Fin M, sys.p c i j * (q i - q j) ≤ 0 :=
  rfl

/-- Exact discrete enthalpy-change identity for any balanced Modified Patankar solve:
`∑_i c_i^{new} q_i - ∑_i c_i q_i = Δt_eff ∑_{i,j} p_{ij} (c_j^{new} / σ_j) (q_i - q_j)`. -/
theorem sum_patankarSolve_mul_enthalpy_sub {M : ℕ} {dt_eff : ℝ} (hdt : 0 ≤ dt_eff)
    {p d : Fin M → Fin M → ℝ} (hbal : ∀ i j, p i j = d j i) (hp : ∀ i j, 0 ≤ p i j)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (c q : Fin M → ℝ) :
    ∑ i : Fin M, patankarSolve dt_eff p d σ c i * q i - ∑ i : Fin M, c i * q i =
      dt_eff * ∑ i : Fin M, ∑ j : Fin M,
        p i j * (patankarSolve dt_eff p d σ c j / σ j) * (q i - q j) := by
  set cNew := patankarSolve dt_eff p d σ c
  have hterm : ∀ i : Fin M, cNew i * q i - c i * q i =
      dt_eff * ((∑ j : Fin M, p i j * (cNew j / σ j) * q i) -
        (∑ j : Fin M, d i j * (cNew i / σ i) * q i)) := by
    intro i
    have hspec := patankarSolve_spec hdt hbal hp hσ c i
    change cNew i = c i + dt_eff * (∑ j : Fin M, p i j * (cNew j / σ j) -
      ∑ j : Fin M, d i j * (cNew i / σ i)) at hspec
    have h1 : (∑ j : Fin M, p i j * (cNew j / σ j)) * q i =
        ∑ j : Fin M, p i j * (cNew j / σ j) * q i := Finset.sum_mul _ _ _
    have h2 : (∑ j : Fin M, d i j * (cNew i / σ i)) * q i =
        ∑ j : Fin M, d i j * (cNew i / σ i) * q i := Finset.sum_mul _ _ _
    rw [← h1, ← h2]
    conv_lhs => rw [hspec]
    ring
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum,
    Finset.sum_sub_distrib]
  have hswap : ∑ i : Fin M, ∑ j : Fin M, d i j * (cNew i / σ i) * q i =
      ∑ i : Fin M, ∑ j : Fin M, p i j * (cNew j / σ j) * q j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hbal j i]
  rw [hswap, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Local Modified Patankar reaction update at a quadrature point (`Step 3`, `paper.tex:524-527`
and `\eqref{ghost eqn}`, `paper.tex:551-555`): updates the species partial densities
`c = (c_1, …, c_M)` via `patankarSolve` while leaving momentum `(m, n)` and total energy `E`
unchanged, with updated total density `ρ^{n+1} = ∑ i, c_i^{n+1}`. -/
noncomputable def eulerSpeciesPatankarUpdate {M : ℕ}
    (dt_eff : ℝ) (p d : Fin M → Fin M → ℝ) (σ : Fin M → ℝ)
    (U : ReactiveEulerState M) : ReactiveEulerState M where
  rho := ∑ i : Fin M, patankarSolve dt_eff p d σ U.species i
  momX := U.momX
  momY := U.momY
  energy := U.energy
  species := patankarSolve dt_eff p d σ U.species
  sum_species := rfl

@[simp] theorem eulerSpeciesPatankarUpdate_momX {M : ℕ}
    (dt_eff : ℝ) (p d : Fin M → Fin M → ℝ) (σ : Fin M → ℝ)
    (U : ReactiveEulerState M) :
    (eulerSpeciesPatankarUpdate dt_eff p d σ U).momX = U.momX :=
  rfl

@[simp] theorem eulerSpeciesPatankarUpdate_momY {M : ℕ}
    (dt_eff : ℝ) (p d : Fin M → Fin M → ℝ) (σ : Fin M → ℝ)
    (U : ReactiveEulerState M) :
    (eulerSpeciesPatankarUpdate dt_eff p d σ U).momY = U.momY :=
  rfl

@[simp] theorem eulerSpeciesPatankarUpdate_energy {M : ℕ}
    (dt_eff : ℝ) (p d : Fin M → Fin M → ℝ) (σ : Fin M → ℝ)
    (U : ReactiveEulerState M) :
    (eulerSpeciesPatankarUpdate dt_eff p d σ U).energy = U.energy :=
  rfl

@[simp] theorem eulerSpeciesPatankarUpdate_species {M : ℕ}
    (dt_eff : ℝ) (p d : Fin M → Fin M → ℝ) (σ : Fin M → ℝ)
    (U : ReactiveEulerState M) :
    (eulerSpeciesPatankarUpdate dt_eff p d σ U).species =
      patankarSolve dt_eff p d σ U.species :=
  rfl

/-- Total mass density preservation `(eulerSpeciesPatankarUpdate dt_eff p d σ U).rho = U.rho`
under balanced production–destruction rate matrices `p, d`. -/
theorem eulerSpeciesPatankarUpdate_rho {M : ℕ} {dt_eff : ℝ} (hdt : 0 ≤ dt_eff)
    {p d : Fin M → Fin M → ℝ} (hbal : ∀ i j, p i j = d j i) (hp : ∀ i j, 0 ≤ p i j)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (U : ReactiveEulerState M) :
    (eulerSpeciesPatankarUpdate dt_eff p d σ U).rho = U.rho := by
  dsimp only [eulerSpeciesPatankarUpdate]
  rw [sum_patankarSolve hdt hbal hp hσ, U.sum_species]

/-- Total density preservation and admissibility of `eulerSpeciesPatankarUpdate` whenever the
reaction source is balanced (`p_{ij} = d_{ji} ≥ 0`) and non-endothermic
(`p_{ij} (q_i - q_j) ≤ 0`). -/
theorem eulerSpeciesPatankarUpdate_inAdmissibleSet {M : ℕ} {γ dt_eff : ℝ} (hγ : 1 < γ)
    {q : Fin M → ℝ} {p d : Fin M → Fin M → ℝ} {σ : Fin M → ℝ}
    {U : ReactiveEulerState M} (hU : InAdmissibleSet γ q U)
    (hdt : 0 ≤ dt_eff) (hp : ∀ i j, 0 ≤ p i j)
    (hbal : ∀ i j, p i j = d j i) (hσ : ∀ i, 0 < σ i)
    (hnonendo : ∀ i j, p i j * (q i - q j) ≤ 0) :
    InAdmissibleSet γ q (eulerSpeciesPatankarUpdate dt_eff p d σ U) := by
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hrho_eq : (eulerSpeciesPatankarUpdate dt_eff p d σ U).rho = U.rho :=
    eulerSpeciesPatankarUpdate_rho hdt hbal hp hσ U
  have hc_pos : ∀ i, 0 < (eulerSpeciesPatankarUpdate dt_eff p d σ U).species i :=
    fun i ↦ patankarSolve_pos hdt hbal hp hσ hU.species_pos i
  have hheat : ∑ i : Fin M, patankarSolve dt_eff p d σ U.species i * q i ≤
      ∑ i : Fin M, U.species i * q i := by
    rw [← sub_nonpos, sum_patankarSolve_mul_enthalpy_sub hdt hbal hp hσ U.species q]
    refine mul_nonpos_of_nonneg_of_nonpos hdt
      (Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ ?_)
    have hterm : p i j * (patankarSolve dt_eff p d σ U.species j / σ j) * (q i - q j) =
        (p i j * (q i - q j)) * (patankarSolve dt_eff p d σ U.species j / σ j) := by ring
    rw [hterm]
    exact mul_nonpos_of_nonpos_of_nonneg (hnonendo i j) (div_pos (hc_pos j) (hσ j)).le
  refine ⟨hrho_eq ▸ hU.rho_pos, ?_, hc_pos⟩
  have hp_ge : U.pressure γ q ≤
      (eulerSpeciesPatankarUpdate dt_eff p d σ U).pressure γ q := by
    rw [ReactiveEulerState.pressure_def, ReactiveEulerState.internalEnergy_def,
      ReactiveEulerState.kineticEnergy_def, ReactiveEulerState.pressure_def,
      ReactiveEulerState.internalEnergy_def, ReactiveEulerState.kineticEnergy_def]
    simp only [eulerSpeciesPatankarUpdate_energy, eulerSpeciesPatankarUpdate_momX,
      eulerSpeciesPatankarUpdate_momY, eulerSpeciesPatankarUpdate_species, hrho_eq]
    nlinarith
  exact lt_of_lt_of_le hU.pressure_pos hp_ge

/-- For an arbitrary (possibly endothermic) balanced production–destruction system,
`eulerSpeciesPatankarUpdate` preserves `G` whenever the initial thermal and chemical energy
exceeds every pure-species enthalpy (`∀ i, U.rho * q i < U.energy - U.kineticEnergy`). -/
theorem eulerSpeciesPatankarUpdate_inAdmissibleSet_of_energy_margin {M : ℕ} {γ dt_eff : ℝ}
    (hγ : 1 < γ) {q : Fin M → ℝ} {p d : Fin M → Fin M → ℝ} {σ : Fin M → ℝ}
    {U : ReactiveEulerState M} (hU : InAdmissibleSet γ q U)
    (hdt : 0 ≤ dt_eff) (hp : ∀ i j, 0 ≤ p i j)
    (hbal : ∀ i j, p i j = d j i) (hσ : ∀ i, 0 < σ i)
    (hmargin : ∀ i : Fin M, U.rho * q i < U.energy - U.kineticEnergy) :
    InAdmissibleSet γ q (eulerSpeciesPatankarUpdate dt_eff p d σ U) := by
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hrho_eq : (eulerSpeciesPatankarUpdate dt_eff p d σ U).rho = U.rho :=
    eulerSpeciesPatankarUpdate_rho hdt hbal hp hσ U
  have hc_pos : ∀ i, 0 < (eulerSpeciesPatankarUpdate dt_eff p d σ U).species i :=
    fun i ↦ patankarSolve_pos hdt hbal hp hσ hU.species_pos i
  have hM_ne : Nonempty (Fin M) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h0 := U.sum_species
    simp at h0
    linarith [hU.rho_pos]
  let U' := eulerSpeciesPatankarUpdate dt_eff p d σ U
  have hsum_c' : ∑ i : Fin M, U'.species i = U.rho := by
    rw [U'.sum_species, hrho_eq]
  have hlt_i : ∀ i : Fin M,
      U.rho * (U'.species i * q i) < U'.species i * (U.energy - U.kineticEnergy) := fun i ↦ by
    have hmul := mul_lt_mul_of_pos_left (hmargin i) (hc_pos i)
    linarith
  have hsum_lt : ∑ i : Fin M, U.rho * (U'.species i * q i) <
      ∑ i : Fin M, U'.species i * (U.energy - U.kineticEnergy) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hlt_i i
  rw [← Finset.mul_sum, ← Finset.sum_mul, hsum_c'] at hsum_lt
  have hheat_lt : ∑ i : Fin M, U'.species i * q i < U.energy - U.kineticEnergy :=
    lt_of_mul_lt_mul_left hsum_lt hU.rho_pos.le
  refine ⟨hrho_eq ▸ hU.rho_pos, ?_, hc_pos⟩
  have hkin_eq : U'.kineticEnergy = U.kineticEnergy := by
    rw [ReactiveEulerState.kineticEnergy_def, ReactiveEulerState.kineticEnergy_def]
    simp only [U', eulerSpeciesPatankarUpdate_momX, eulerSpeciesPatankarUpdate_momY, hrho_eq]
  rw [ReactiveEulerState.pressure_def, ReactiveEulerState.internalEnergy_def]
  rw [eulerSpeciesPatankarUpdate_energy, hkin_eq]
  exact mul_pos hγ1 (sub_pos.mpr hheat_lt)

/-- **Endothermic counterexample to Theorem 3.3**: for `M = 2`, `γ = 2`, species enthalpies
`q = ![0, 100]`, balanced endothermic production–destruction rates (`p₂₁ = d₁₂ = 1000`),
constant cell state `U₀` with `(ρ, u, v, E, c₁, c₂) = (1, 0, 0, 15, 9/10, 1/10) ∈ G`,
wave-speed bound `α = 4`, time step `Δt = 1/32` on `[0, 1] × [0, 1]`, and `M_lob = 1`, the
CFL and wave-speed conditions hold, yet the Step 3 Modified Patankar reaction update yields
strictly negative pressure (`p < 0`), leaving `G`. -/
theorem theorem33_endothermic_counterexample :
    let γ : ℝ := 2
    let q : Fin 2 → ℝ := ![0, 100]
    let α : ℝ := 4
    let Δt : ℝ := 1 / 32
    let xL : ℝ := 0
    let xR : ℝ := 1
    let yB : ℝ := 0
    let yT : ℝ := 1
    let M_lob : ℕ := 1
    ∃ (sys : ProdDestrSystem (Fin 2)) (U₀ : ReactiveEulerState 2),
      sys.IsBalanced ∧
      ¬ sys.IsNonEndothermic q ∧
      InAdmissibleSet γ q U₀ ∧
      (|U₀.velX| + U₀.soundSpeed γ q ≤ α ∧ |U₀.velY| + U₀.soundSpeed γ q ≤ α) ∧
      α * ((2 * Δt) / (xR - xL) + (2 * Δt) / (yT - yB)) ≤
        (Quadrature.gaussLobattoUnitRule M_lob).weights 0 ∧
      (let U_new := eulerSpeciesPatankarUpdate ((3 / 2 : ℝ) * Δt)
          (sys.p U₀.species) (sys.d U₀.species)
          (mpms2Sigma 1 1 U₀.species U₀.species U₀.species) U₀;
        U_new.pressure γ q < 0 ∧ ¬ InAdmissibleSet γ q U_new) := by
  let q : Fin 2 → ℝ := ![0, 100]
  let sys : ProdDestrSystem (Fin 2) :=
    { p := fun _ i j ↦ if i = 1 ∧ j = 0 then 1000 else 0
      d := fun _ i j ↦ if i = 0 ∧ j = 1 then 1000 else 0 }
  let U₀ : ReactiveEulerState 2 :=
    { rho := 1
      momX := 0
      momY := 0
      energy := 15
      species := ![(9 / 10 : ℝ), 1 / 10]
      sum_species := by simp [Fin.sum_univ_two]; norm_num }
  have hp0 : U₀.pressure 2 q = 5 := by
    rw [ReactiveEulerState.pressure_def, ReactiveEulerState.internalEnergy_def,
      ReactiveEulerState.kineticEnergy_def]
    simp [U₀, q, Fin.sum_univ_two]
    norm_num
  refine ⟨sys, U₀, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c _ i j
    fin_cases i <;> fin_cases j <;> simp [sys]
  · intro hne
    have h10 := hne U₀.species (fun i ↦ by fin_cases i <;> norm_num [U₀]) 1 0
    norm_num [sys, q] at h10
  · refine ⟨by norm_num [U₀], by rw [hp0]; norm_num, fun i ↦ ?_⟩
    fin_cases i <;> norm_num [U₀]
  · have hsound : U₀.soundSpeed 2 q ≤ 4 := by
      rw [ReactiveEulerState.soundSpeed_def, hp0]
      have hrho1 : U₀.rho = 1 := rfl
      rw [hrho1]
      calc Real.sqrt (2 * 5 / 1)
          ≤ Real.sqrt (4 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 4 := Real.sqrt_sq (by norm_num)
    have hvx : U₀.velX = 0 := by simp [ReactiveEulerState.velX_def, U₀]
    have hvy : U₀.velY = 0 := by simp [ReactiveEulerState.velY_def, U₀]
    rw [hvx, hvy, abs_zero, zero_add]
    exact ⟨hsound, hsound⟩
  · have hw_sum : ∑ i : Fin 2, (Quadrature.gaussLobattoUnitRule 1).weights i = 1 :=
      (Quadrature.isExactOfDegree_gaussLobattoUnitRule (M := 1) le_rfl).sum_weights
    have hw_symm : (Quadrature.gaussLobattoUnitRule 1).weights 1 =
        (Quadrature.gaussLobattoUnitRule 1).weights 0 :=
      gaussLobattoUnitRule_weights_last_eq_zero (M := 1) le_rfl
    have hw0 : (Quadrature.gaussLobattoUnitRule 1).weights 0 = 1 / 2 := by
      rw [Fin.sum_univ_two, hw_symm] at hw_sum
      linarith
    rw [hw0]
    norm_num
  · dsimp only
    set dt_eff : ℝ := (3 / 2 : ℝ) * (1 / 32)
    set σ := mpms2Sigma 1 1 U₀.species U₀.species U₀.species
    have hσ_eq : ∀ i : Fin 2, σ i = U₀.species i := fun i ↦ by
      have hpos : 0 < U₀.species i := by fin_cases i <;> norm_num [U₀]
      simp only [σ, mpms2Sigma_apply]
      have hexp : (1 : ℝ) - 1 - 1 = -1 := by norm_num
      rw [hexp, Real.rpow_one, Real.rpow_neg hpos.le, Real.rpow_one, mul_assoc,
        mul_inv_cancel₀ hpos.ne', mul_one]
    let c₁ : Fin 2 → ℝ := ![(54 / 3185 : ℝ), 3131 / 3185]
    have hc₁_eq : patankarSolve dt_eff (sys.p U₀.species) (sys.d U₀.species)
        σ U₀.species = c₁ := by
      symm
      refine patankarSolve_unique (by norm_num [dt_eff])
        (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [sys])
        (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [sys])
        (fun i ↦ by rw [hσ_eq i]; fin_cases i <;> norm_num [U₀])
        (fun i ↦ ?_)
      fin_cases i
      · simp only [Fin.sum_univ_two]
        simp_rw [hσ_eq]
        simp only [sys, U₀, c₁, dt_eff]
        norm_num
      · simp only [Fin.sum_univ_two]
        simp_rw [hσ_eq]
        simp only [sys, U₀, c₁, dt_eff]
        norm_num
    set U_new := eulerSpeciesPatankarUpdate dt_eff
      (sys.p U₀.species) (sys.d U₀.species) σ U₀
    have hp_new : U_new.pressure 2 q < 0 := by
      have hrho_new : U_new.rho = 1 := by
        rw [eulerSpeciesPatankarUpdate_rho (by norm_num [dt_eff])
          (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [sys])
          (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [sys])
          (fun i ↦ by rw [hσ_eq i]; fin_cases i <;> norm_num [U₀])]
      rw [ReactiveEulerState.pressure_def, ReactiveEulerState.internalEnergy_def,
        ReactiveEulerState.kineticEnergy_def]
      simp only [U_new, eulerSpeciesPatankarUpdate_energy, eulerSpeciesPatankarUpdate_momX,
        eulerSpeciesPatankarUpdate_momY, eulerSpeciesPatankarUpdate_species, hc₁_eq]
      rw [hrho_new]
      simp [U₀, c₁, q, Fin.sum_univ_two]
      norm_num
    exact ⟨hp_new, fun hadm ↦ by linarith [hadm.pressure_pos]⟩

/-- Step 1 convection cell-average update for the coupled DG + MPMS2 scheme (`paper.tex:518-520`):
`U_bar^{(1)} = 1/4 U_bar^{n-2} + 3/4 U_bar^n + 3/2 Δt F_conv(U^n)`. -/
noncomputable def coupledDGMPMS2Stage1 {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) (α : ℝ)
    (Δt xL xR yB yT : ℝ) (M_gauss : ℕ)
    (U_K_curr : ℝ × ℝ → ReactiveEulerState M)
    (U_bar_prev2 U_bar_curr : ReactiveEulerState M)
    (U_extL U_extR U_extB U_extT : Fin (M_gauss + 1) → ReactiveEulerState M) :
    ReactiveEulerState M :=
  (1 / 4 : ℝ) • U_bar_prev2 +
    (3 / 4 : ℝ) • convectionCellAverageUpdate γ q α (2 * Δt) xL xR yB yT M_gauss
      U_K_curr U_bar_curr U_extL U_extR U_extB U_extT

/-- Admissibility of the MPMS2 Step 1 convection cell average under `Δt ≤ (1 / 2) * Δt_CFL`. -/
theorem coupledDGMPMS2Stage1_inAdmissibleSet {M : ℕ} {γ α Δt xL xR yB yT : ℝ}
    (hγ : 1 < γ) {M_gauss M_lob : ℕ} (hM_lob : 1 ≤ M_lob)
    (hΔt : 0 < Δt) (hΔx : 0 < xR - xL) (hΔy : 0 < yT - yB)
    {q : Fin M → ℝ}
    {U_K_curr : ℝ × ℝ → ReactiveEulerState M}
    {U_bar_prev2 U_bar_curr : ReactiveEulerState M}
    {U_extL U_extR U_extB U_extT : Fin (M_gauss + 1) → ReactiveEulerState M}
    (hbar_prev2 : InAdmissibleSet γ q U_bar_prev2)
    (hbar_x : U_bar_curr = ∑ r : Fin (M_lob + 1), ∑ β : Fin (M_gauss + 1),
      ((Quadrature.gaussLobattoUnitRule M_lob).weights r *
        (Quadrature.gaussLegendreUnitRule M_gauss).weights β) •
      U_K_curr (cellLobattoNodes xL xR M_lob r, cellGaussNodes yB yT M_gauss β))
    (hbar_y : U_bar_curr = ∑ β : Fin (M_gauss + 1), ∑ s : Fin (M_lob + 1),
      ((Quadrature.gaussLegendreUnitRule M_gauss).weights β *
        (Quadrature.gaussLobattoUnitRule M_lob).weights s) •
      U_K_curr (cellGaussNodes xL xR M_gauss β, cellLobattoNodes yB yT M_lob s))
    (hU_S : ∀ p ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob,
      InAdmissibleSet γ q (U_K_curr p))
    (hU_extL : ∀ β, InAdmissibleSet γ q (U_extL β))
    (hU_extR : ∀ β, InAdmissibleSet γ q (U_extR β))
    (hU_extB : ∀ β, InAdmissibleSet γ q (U_extB β))
    (hU_extT : ∀ β, InAdmissibleSet γ q (U_extT β))
    (hwave_K : ∀ p ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob,
      |ReactiveEulerState.velX (U_K_curr p)| + ReactiveEulerState.soundSpeed γ q (U_K_curr p) ≤ α ∧
      |ReactiveEulerState.velY (U_K_curr p)| + ReactiveEulerState.soundSpeed γ q (U_K_curr p) ≤ α)
    (hwave_extL : ∀ β, |ReactiveEulerState.velX (U_extL β)| +
      ReactiveEulerState.soundSpeed γ q (U_extL β) ≤ α)
    (hwave_extR : ∀ β, |ReactiveEulerState.velX (U_extR β)| +
      ReactiveEulerState.soundSpeed γ q (U_extR β) ≤ α)
    (hwave_extB : ∀ β, |ReactiveEulerState.velY (U_extB β)| +
      ReactiveEulerState.soundSpeed γ q (U_extB β) ≤ α)
    (hwave_extT : ∀ β, |ReactiveEulerState.velY (U_extT β)| +
      ReactiveEulerState.soundSpeed γ q (U_extT β) ≤ α)
    (hcfl : α * ((2 * Δt) / (xR - xL) + (2 * Δt) / (yT - yB)) ≤
      (Quadrature.gaussLobattoUnitRule M_lob).weights 0) :
    InAdmissibleSet γ q
      (coupledDGMPMS2Stage1 γ q α Δt xL xR yB yT M_gauss
        U_K_curr U_bar_prev2 U_bar_curr U_extL U_extR U_extB U_extT) := by
  have heuler := convectionCellAverageUpdate_inAdmissibleSet hγ hM_lob (by linarith) hΔx hΔy
    hbar_x hbar_y hU_S hU_extL hU_extR hU_extB hU_extT hwave_K hwave_extL hwave_extR
    hwave_extB hwave_extT hcfl
  exact hbar_prev2.convex_comb hγ (by norm_num) (by norm_num) (by norm_num) heuler

/-- Step 1 convection cell-average update for the coupled DG + MPMS3 scheme (`\eqref{MPMS3}`,
`paper.tex:470-475`):
`U_bar^{(1)} = 4/27 (U_bar^{n-3} + 3Δt F_conv(U^{n-3})) + 16/27 (U_bar^n + 3Δt F_conv(U^n)) +`
`7/27 U_bar^{n-3}`. -/
noncomputable def coupledDGMPMS3Stage1 {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) (α : ℝ)
    (Δt xL xR yB yT : ℝ) (M_gauss : ℕ)
    (U_K_prev3 U_K_curr : ℝ × ℝ → ReactiveEulerState M)
    (U_bar_prev3 U_bar_curr : ReactiveEulerState M)
    (U_extL3 U_extR3 U_extB3 U_extT3 : Fin (M_gauss + 1) → ReactiveEulerState M)
    (U_extL0 U_extR0 U_extB0 U_extT0 : Fin (M_gauss + 1) → ReactiveEulerState M) :
    ReactiveEulerState M :=
  (4 / 27 : ℝ) • convectionCellAverageUpdate γ q α (3 * Δt) xL xR yB yT M_gauss
      U_K_prev3 U_bar_prev3 U_extL3 U_extR3 U_extB3 U_extT3 +
    (16 / 27 : ℝ) • convectionCellAverageUpdate γ q α (3 * Δt) xL xR yB yT M_gauss
      U_K_curr U_bar_curr U_extL0 U_extR0 U_extB0 U_extT0 +
    (7 / 27 : ℝ) • U_bar_prev3

/-- Admissibility of the MPMS3 Step 1 convection cell average under `Δt ≤ (1 / 3) * Δt_CFL`. -/
theorem coupledDGMPMS3Stage1_inAdmissibleSet {M : ℕ} {γ α Δt xL xR yB yT : ℝ}
    (hγ : 1 < γ) {M_gauss M_lob : ℕ} (hM_lob : 1 ≤ M_lob)
    (hΔt : 0 < Δt) (hΔx : 0 < xR - xL) (hΔy : 0 < yT - yB)
    {q : Fin M → ℝ}
    {U_K_prev3 U_K_curr : ℝ × ℝ → ReactiveEulerState M}
    {U_bar_prev3 U_bar_curr : ReactiveEulerState M}
    {U_extL3 U_extR3 U_extB3 U_extT3 : Fin (M_gauss + 1) → ReactiveEulerState M}
    {U_extL0 U_extR0 U_extB0 U_extT0 : Fin (M_gauss + 1) → ReactiveEulerState M}
    (hbar_prev3 : InAdmissibleSet γ q U_bar_prev3)
    (hbar_x3 : U_bar_prev3 = ∑ r : Fin (M_lob + 1), ∑ β : Fin (M_gauss + 1),
      ((Quadrature.gaussLobattoUnitRule M_lob).weights r *
        (Quadrature.gaussLegendreUnitRule M_gauss).weights β) •
      U_K_prev3 (cellLobattoNodes xL xR M_lob r, cellGaussNodes yB yT M_gauss β))
    (hbar_y3 : U_bar_prev3 = ∑ β : Fin (M_gauss + 1), ∑ s : Fin (M_lob + 1),
      ((Quadrature.gaussLegendreUnitRule M_gauss).weights β *
        (Quadrature.gaussLobattoUnitRule M_lob).weights s) •
      U_K_prev3 (cellGaussNodes xL xR M_gauss β, cellLobattoNodes yB yT M_lob s))
    (hbar_x0 : U_bar_curr = ∑ r : Fin (M_lob + 1), ∑ β : Fin (M_gauss + 1),
      ((Quadrature.gaussLobattoUnitRule M_lob).weights r *
        (Quadrature.gaussLegendreUnitRule M_gauss).weights β) •
      U_K_curr (cellLobattoNodes xL xR M_lob r, cellGaussNodes yB yT M_gauss β))
    (hbar_y0 : U_bar_curr = ∑ β : Fin (M_gauss + 1), ∑ s : Fin (M_lob + 1),
      ((Quadrature.gaussLegendreUnitRule M_gauss).weights β *
        (Quadrature.gaussLobattoUnitRule M_lob).weights s) •
      U_K_curr (cellGaussNodes xL xR M_gauss β, cellLobattoNodes yB yT M_lob s))
    (hU_S3 : ∀ p ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob,
      InAdmissibleSet γ q (U_K_prev3 p))
    (hU_S0 : ∀ p ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob,
      InAdmissibleSet γ q (U_K_curr p))
    (hU_extL3 : ∀ β, InAdmissibleSet γ q (U_extL3 β))
    (hU_extR3 : ∀ β, InAdmissibleSet γ q (U_extR3 β))
    (hU_extB3 : ∀ β, InAdmissibleSet γ q (U_extB3 β))
    (hU_extT3 : ∀ β, InAdmissibleSet γ q (U_extT3 β))
    (hU_extL0 : ∀ β, InAdmissibleSet γ q (U_extL0 β))
    (hU_extR0 : ∀ β, InAdmissibleSet γ q (U_extR0 β))
    (hU_extB0 : ∀ β, InAdmissibleSet γ q (U_extB0 β))
    (hU_extT0 : ∀ β, InAdmissibleSet γ q (U_extT0 β))
    (hwave_K3 : ∀ p ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob,
      |ReactiveEulerState.velX (U_K_prev3 p)| +
        ReactiveEulerState.soundSpeed γ q (U_K_prev3 p) ≤ α ∧
      |ReactiveEulerState.velY (U_K_prev3 p)| +
        ReactiveEulerState.soundSpeed γ q (U_K_prev3 p) ≤ α)
    (hwave_K0 : ∀ p ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob,
      |ReactiveEulerState.velX (U_K_curr p)| + ReactiveEulerState.soundSpeed γ q (U_K_curr p) ≤ α ∧
      |ReactiveEulerState.velY (U_K_curr p)| + ReactiveEulerState.soundSpeed γ q (U_K_curr p) ≤ α)
    (hwave_extL3 : ∀ β, |ReactiveEulerState.velX (U_extL3 β)| +
      ReactiveEulerState.soundSpeed γ q (U_extL3 β) ≤ α)
    (hwave_extR3 : ∀ β, |ReactiveEulerState.velX (U_extR3 β)| +
      ReactiveEulerState.soundSpeed γ q (U_extR3 β) ≤ α)
    (hwave_extB3 : ∀ β, |ReactiveEulerState.velY (U_extB3 β)| +
      ReactiveEulerState.soundSpeed γ q (U_extB3 β) ≤ α)
    (hwave_extT3 : ∀ β, |ReactiveEulerState.velY (U_extT3 β)| +
      ReactiveEulerState.soundSpeed γ q (U_extT3 β) ≤ α)
    (hwave_extL0 : ∀ β, |ReactiveEulerState.velX (U_extL0 β)| +
      ReactiveEulerState.soundSpeed γ q (U_extL0 β) ≤ α)
    (hwave_extR0 : ∀ β, |ReactiveEulerState.velX (U_extR0 β)| +
      ReactiveEulerState.soundSpeed γ q (U_extR0 β) ≤ α)
    (hwave_extB0 : ∀ β, |ReactiveEulerState.velY (U_extB0 β)| +
      ReactiveEulerState.soundSpeed γ q (U_extB0 β) ≤ α)
    (hwave_extT0 : ∀ β, |ReactiveEulerState.velY (U_extT0 β)| +
      ReactiveEulerState.soundSpeed γ q (U_extT0 β) ≤ α)
    (hcfl : α * ((3 * Δt) / (xR - xL) + (3 * Δt) / (yT - yB)) ≤
      (Quadrature.gaussLobattoUnitRule M_lob).weights 0) :
    InAdmissibleSet γ q
      (coupledDGMPMS3Stage1 γ q α Δt xL xR yB yT M_gauss
        U_K_prev3 U_K_curr U_bar_prev3 U_bar_curr
        U_extL3 U_extR3 U_extB3 U_extT3 U_extL0 U_extR0 U_extB0 U_extT0) := by
  have heuler3 := convectionCellAverageUpdate_inAdmissibleSet hγ hM_lob (by linarith) hΔx hΔy
    hbar_x3 hbar_y3 hU_S3 hU_extL3 hU_extR3 hU_extB3 hU_extT3 hwave_K3
    hwave_extL3 hwave_extR3 hwave_extB3 hwave_extT3 hcfl
  have heuler0 := convectionCellAverageUpdate_inAdmissibleSet hγ hM_lob (by linarith) hΔx hΔy
    hbar_x0 hbar_y0 hU_S0 hU_extL0 hU_extR0 hU_extB0 hU_extT0 hwave_K0
    hwave_extL0 hwave_extR0 hwave_extB0 hwave_extT0 hcfl
  exact ((heuler3.smul_pos (t := 4 / 27) (by norm_num)).add hγ
    (heuler0.smul_pos (t := 16 / 27) (by norm_num))).add hγ
    (hbar_prev3.smul_pos (t := 7 / 27) (by norm_num))

private lemma boundPreservingLimiter_gauss_avg {M : ℕ} (γ : ℝ) (q : Fin M → ℝ)
    (U_bar : ReactiveEulerState M) (ε : ℝ) (xL xR yB yT : ℝ) (M_gauss : ℕ)
    (S : Finset (ℝ × ℝ)) (hS : S.Nonempty) (U : ℝ × ℝ → ReactiveEulerState M)
    (havg : ∑ l : Fin (M_gauss + 1) × Fin (M_gauss + 1),
      ((Quadrature.gaussLegendreUnitRule M_gauss).weights l.1 *
        (Quadrature.gaussLegendreUnitRule M_gauss).weights l.2) •
      U (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2) = U_bar) :
    ∑ l : Fin (M_gauss + 1) × Fin (M_gauss + 1),
      ((Quadrature.gaussLegendreUnitRule M_gauss).weights l.1 *
        (Quadrature.gaussLegendreUnitRule M_gauss).weights l.2) •
      boundPreservingLimiter γ q U_bar ε S hS U
        (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2) = U_bar := by
  let e := finProdFinEquiv (m := M_gauss + 1) (n := M_gauss + 1)
  let w : Fin ((M_gauss + 1) * (M_gauss + 1)) → ℝ := fun k ↦
    (Quadrature.gaussLegendreUnitRule M_gauss).weights (e.symm k).1 *
      (Quadrature.gaussLegendreUnitRule M_gauss).weights (e.symm k).2
  let pts : Fin ((M_gauss + 1) * (M_gauss + 1)) → ℝ × ℝ := fun k ↦
    (cellGaussNodes xL xR M_gauss (e.symm k).1, cellGaussNodes yB yT M_gauss (e.symm k).2)
  have hw : ∑ k, w k = 1 := by
    rw [Equiv.sum_comp e.symm (fun l : Fin (M_gauss + 1) × Fin (M_gauss + 1) ↦
      (Quadrature.gaussLegendreUnitRule M_gauss).weights l.1 *
        (Quadrature.gaussLegendreUnitRule M_gauss).weights l.2)]
    exact sum_gaussLegendre_weights_eq_one M_gauss
  have havg' : ∑ k, w k • U (pts k) = U_bar := by
    rw [Equiv.sum_comp e.symm (fun l : Fin (M_gauss + 1) × Fin (M_gauss + 1) ↦
      ((Quadrature.gaussLegendreUnitRule M_gauss).weights l.1 *
        (Quadrature.gaussLegendreUnitRule M_gauss).weights l.2) •
      U (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2))]
    exact havg
  have hlim := boundPreservingLimiter_avg γ q U_bar ε S hS U w pts hw havg'
  rwa [Equiv.sum_comp e.symm (fun l : Fin (M_gauss + 1) × Fin (M_gauss + 1) ↦
    ((Quadrature.gaussLegendreUnitRule M_gauss).weights l.1 *
      (Quadrature.gaussLegendreUnitRule M_gauss).weights l.2) •
    boundPreservingLimiter γ q U_bar ε S hS U
      (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2))] at hlim

/-- **Main Theorem (`Theorem 3.3`, MPMS2 case, `paper.tex:540-557`)**:
In the full coupled DG + MPMS2 algorithm on a cell `K = [xL, xR] × [yB, yT]` with a balanced,
non-endothermic reaction system (`sys.IsBalanced`, `sys.IsNonEndothermic q`), under
`Δt ≤ (1 / 2) Δt_CFL`:
1. The updated cell average `U_bar^{n+1}` lies in the invariant domain `G`;
2. Total mass is conserved across the Step 2 limiter and Step 3 Patankar reaction update
   (`U_bar^{n+1}.rho = U_bar^{(1)}.rho`);
3. The final limited polynomial `U_final` belongs to `G` at every node in `S_{K_{ij}}`;
4. Step 4 preserves the Gauss–Legendre cell average `U_bar^{n+1}`; and
5. Every mass fraction `z_i` on `S_{K_{ij}}` satisfies `∑_i z_i = 1` and `0 < z_i ≤ 1`. -/
theorem coupledDGMPMS2_bound_preserving {M : ℕ} {γ α Δt xL xR yB yT ε : ℝ}
    (hγ : 1 < γ) {M_gauss M_lob : ℕ} (hM_lob : 1 ≤ M_lob)
    (hΔt : 0 < Δt) (hΔx : 0 < xR - xL) (hΔy : 0 < yT - yB) (hε : 0 < ε)
    {q : Fin M → ℝ}
    {U_K_prev2 U_K_prev1 U_K_curr : ℝ × ℝ → ReactiveEulerState M}
    {U_bar_prev2 U_bar_curr : ReactiveEulerState M}
    {U_extL U_extR U_extB U_extT : Fin (M_gauss + 1) → ReactiveEulerState M}
    (hbar_prev2 : InAdmissibleSet γ q U_bar_prev2)
    (hbar_x : U_bar_curr = ∑ r : Fin (M_lob + 1), ∑ β : Fin (M_gauss + 1),
      ((Quadrature.gaussLobattoUnitRule M_lob).weights r *
        (Quadrature.gaussLegendreUnitRule M_gauss).weights β) •
      U_K_curr (cellLobattoNodes xL xR M_lob r, cellGaussNodes yB yT M_gauss β))
    (hbar_y : U_bar_curr = ∑ β : Fin (M_gauss + 1), ∑ s : Fin (M_lob + 1),
      ((Quadrature.gaussLegendreUnitRule M_gauss).weights β *
        (Quadrature.gaussLobattoUnitRule M_lob).weights s) •
      U_K_curr (cellGaussNodes xL xR M_gauss β, cellLobattoNodes yB yT M_lob s))
    (hU_S2 : ∀ p ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob,
      InAdmissibleSet γ q (U_K_prev2 p))
    (hU_S1 : ∀ p ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob,
      InAdmissibleSet γ q (U_K_prev1 p))
    (hU_S0 : ∀ p ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob,
      InAdmissibleSet γ q (U_K_curr p))
    (hU_extL : ∀ β, InAdmissibleSet γ q (U_extL β))
    (hU_extR : ∀ β, InAdmissibleSet γ q (U_extR β))
    (hU_extB : ∀ β, InAdmissibleSet γ q (U_extB β))
    (hU_extT : ∀ β, InAdmissibleSet γ q (U_extT β))
    (hwave_K : ∀ p ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob,
      |ReactiveEulerState.velX (U_K_curr p)| + ReactiveEulerState.soundSpeed γ q (U_K_curr p) ≤ α ∧
      |ReactiveEulerState.velY (U_K_curr p)| + ReactiveEulerState.soundSpeed γ q (U_K_curr p) ≤ α)
    (hwave_extL : ∀ β, |ReactiveEulerState.velX (U_extL β)| +
      ReactiveEulerState.soundSpeed γ q (U_extL β) ≤ α)
    (hwave_extR : ∀ β, |ReactiveEulerState.velX (U_extR β)| +
      ReactiveEulerState.soundSpeed γ q (U_extR β) ≤ α)
    (hwave_extB : ∀ β, |ReactiveEulerState.velY (U_extB β)| +
      ReactiveEulerState.soundSpeed γ q (U_extB β) ≤ α)
    (hwave_extT : ∀ β, |ReactiveEulerState.velY (U_extT β)| +
      ReactiveEulerState.soundSpeed γ q (U_extT β) ≤ α)
    (hcfl : α * ((2 * Δt) / (xR - xL) + (2 * Δt) / (yT - yB)) ≤
      (Quadrature.gaussLobattoUnitRule M_lob).weights 0)
    (s r : ℝ) (sys : ProdDestrSystem (Fin M))
    (hbal : sys.IsBalanced) (hnonendo : sys.IsNonEndothermic q)
    (U_poly₁ U_poly₂ : ℝ × ℝ → ReactiveEulerState M)
    (havg₁ : ∑ l : Fin (M_gauss + 1) × Fin (M_gauss + 1),
      ((Quadrature.gaussLegendreUnitRule M_gauss).weights l.1 *
        (Quadrature.gaussLegendreUnitRule M_gauss).weights l.2) •
      U_poly₁ (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2) =
      coupledDGMPMS2Stage1 γ q α Δt xL xR yB yT M_gauss
        U_K_curr U_bar_prev2 U_bar_curr U_extL U_extR U_extB U_extT)
    (hinterp₂ : ∀ l : Fin (M_gauss + 1) × Fin (M_gauss + 1),
      let U_bar₁ := coupledDGMPMS2Stage1 γ q α Δt xL xR yB yT M_gauss
        U_K_curr U_bar_prev2 U_bar_curr U_extL U_extR U_extB U_extT
      let gaussPt := (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2)
      let U₂ := boundPreservingLimiter γ q U_bar₁ ε
        (cellGaussPointSet xL xR yB yT M_gauss)
        (cellGaussPointSet_nonempty xL xR yB yT M_gauss) U_poly₁ gaussPt
      let σ := mpms2Sigma s r (U_K_prev2 gaussPt).species
        (U_K_prev1 gaussPt).species (U_K_curr gaussPt).species
      U_poly₂ gaussPt = eulerSpeciesPatankarUpdate ((3 / 2 : ℝ) * Δt)
        (sys.p (U_K_curr gaussPt).species) (sys.d (U_K_curr gaussPt).species) σ U₂) :
    let S₁ := cellGaussPointSet xL xR yB yT M_gauss
    let S_K := cellQuadratureNodeSet xL xR yB yT M_gauss M_lob
    let U_bar₁ := coupledDGMPMS2Stage1 γ q α Δt xL xR yB yT M_gauss
      U_K_curr U_bar_prev2 U_bar_curr U_extL U_extR U_extB U_extT
    let U_gauss_new : Fin (M_gauss + 1) × Fin (M_gauss + 1) → ReactiveEulerState M := fun l ↦
      let gaussPt := (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2)
      let U₂ := boundPreservingLimiter γ q U_bar₁ ε S₁
        (cellGaussPointSet_nonempty xL xR yB yT M_gauss) U_poly₁ gaussPt
      let σ := mpms2Sigma s r (U_K_prev2 gaussPt).species
        (U_K_prev1 gaussPt).species (U_K_curr gaussPt).species
      eulerSpeciesPatankarUpdate ((3 / 2 : ℝ) * Δt)
        (sys.p (U_K_curr gaussPt).species) (sys.d (U_K_curr gaussPt).species) σ U₂
    let U_bar_new := ∑ l : Fin (M_gauss + 1) × Fin (M_gauss + 1),
      ((Quadrature.gaussLegendreUnitRule M_gauss).weights l.1 *
        (Quadrature.gaussLegendreUnitRule M_gauss).weights l.2) • U_gauss_new l
    let U_final := boundPreservingLimiter γ q U_bar_new ε S_K
      (cellQuadratureNodeSet_nonempty xL xR yB yT M_gauss M_lob) U_poly₂
    InAdmissibleSet γ q U_bar_new ∧
      U_bar_new.rho = U_bar₁.rho ∧
      (∀ p ∈ S_K, InAdmissibleSet γ q (U_final p)) ∧
      (∑ l : Fin (M_gauss + 1) × Fin (M_gauss + 1),
        ((Quadrature.gaussLegendreUnitRule M_gauss).weights l.1 *
          (Quadrature.gaussLegendreUnitRule M_gauss).weights l.2) •
        U_final (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2) =
        U_bar_new) ∧
      (∀ p ∈ S_K, (∑ i : Fin M, (U_final p).massFraction i = 1) ∧
        ∀ i : Fin M, 0 < (U_final p).massFraction i ∧ (U_final p).massFraction i ≤ 1) := by
  intro S₁ S_K U_bar₁ U_gauss_new U_bar_new U_final
  have hS₁ : S₁.Nonempty := cellGaussPointSet_nonempty xL xR yB yT M_gauss
  have hS_K : S_K.Nonempty := cellQuadratureNodeSet_nonempty xL xR yB yT M_gauss M_lob
  have hbar₁_adm : InAdmissibleSet γ q U_bar₁ :=
    coupledDGMPMS2Stage1_inAdmissibleSet hγ hM_lob hΔt hΔx hΔy hbar_prev2
      hbar_x hbar_y hU_S0 hU_extL hU_extR hU_extB hU_extT hwave_K
      hwave_extL hwave_extR hwave_extB hwave_extT hcfl
  have hgauss_adm : ∀ l, InAdmissibleSet γ q (U_gauss_new l) := by
    intro l
    let gaussPt := (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2)
    have hU₂_adm := boundPreservingLimiter_inAdmissibleSet hγ hbar₁_adm hε S₁ hS₁
      U_poly₁ (gaussPoint_mem_cellGaussPointSet xL xR yB yT M_gauss l.1 l.2)
    have hgauss_mem : gaussPt ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob :=
      Or.inr (Or.inr ⟨l.1, l.2, rfl⟩)
    have hc0 : ∀ i, 0 ≤ (U_K_curr gaussPt).species i :=
      fun i ↦ ((hU_S0 gaussPt hgauss_mem).species_pos i).le
    exact eulerSpeciesPatankarUpdate_inAdmissibleSet hγ hU₂_adm (by positivity)
      (fun i j ↦ (hbal _ hc0 i j).1) (fun i j ↦ (hbal _ hc0 i j).2)
      (mpms2Sigma_pos s r (hU_S2 gaussPt hgauss_mem).species_pos
        (hU_S1 gaussPt hgauss_mem).species_pos (hU_S0 gaussPt hgauss_mem).species_pos)
      (fun i j ↦ hnonendo _ hc0 i j)
  have hw_pos : ∀ l : Fin (M_gauss + 1) × Fin (M_gauss + 1),
      0 < (Quadrature.gaussLegendreUnitRule M_gauss).weights l.1 *
        (Quadrature.gaussLegendreUnitRule M_gauss).weights l.2 := fun l ↦
    mul_pos (Quadrature.isPositive_gaussLegendreUnitRule M_gauss l.1)
      (Quadrature.isPositive_gaussLegendreUnitRule M_gauss l.2)
  have hbar_new_adm : InAdmissibleSet γ q U_bar_new :=
    InAdmissibleSet.sum_smul Finset.univ hγ (fun l _ ↦ (hw_pos l).le)
      ⟨(0, 0), Finset.mem_univ _, hw_pos (0, 0)⟩ (fun l _ _ ↦ hgauss_adm l)
  have hrho_cons : U_bar_new.rho = U_bar₁.rho := by
    have hlim₁_avg := boundPreservingLimiter_gauss_avg γ q U_bar₁ ε xL xR yB yT M_gauss
      S₁ hS₁ U_poly₁ havg₁
    have hlim₁_rho : ∑ l : Fin (M_gauss + 1) × Fin (M_gauss + 1),
        ((Quadrature.gaussLegendreUnitRule M_gauss).weights l.1 *
          (Quadrature.gaussLegendreUnitRule M_gauss).weights l.2) *
        (boundPreservingLimiter γ q U_bar₁ ε S₁ hS₁ U_poly₁
          (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2)).rho =
        U_bar₁.rho := by
      simpa [sum_rho, smul_rho] using congrArg ReactiveEulerState.rho hlim₁_avg
    have hpt_rho : ∀ l : Fin (M_gauss + 1) × Fin (M_gauss + 1),
        (U_gauss_new l).rho = (boundPreservingLimiter γ q U_bar₁ ε S₁ hS₁ U_poly₁
          (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2)).rho := by
      intro l
      let gaussPt := (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2)
      have hgauss_mem : gaussPt ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob :=
        Or.inr (Or.inr ⟨l.1, l.2, rfl⟩)
      have hc0 : ∀ i, 0 ≤ (U_K_curr gaussPt).species i :=
        fun i ↦ ((hU_S0 gaussPt hgauss_mem).species_pos i).le
      exact eulerSpeciesPatankarUpdate_rho (by positivity)
        (fun i j ↦ (hbal _ hc0 i j).2) (fun i j ↦ (hbal _ hc0 i j).1)
        (mpms2Sigma_pos s r (hU_S2 gaussPt hgauss_mem).species_pos
          (hU_S1 gaussPt hgauss_mem).species_pos (hU_S0 gaussPt hgauss_mem).species_pos) _
    simp only [U_bar_new, sum_rho, smul_rho]
    rw [Finset.sum_congr rfl fun l _ ↦ congrArg _ (hpt_rho l), hlim₁_rho]
  have hlim₂_adm : ∀ p ∈ S_K, InAdmissibleSet γ q (U_final p) :=
    fun p hp ↦ boundPreservingLimiter_inAdmissibleSet hγ hbar_new_adm hε S_K hS_K U_poly₂ hp
  have hpoly₂_avg : ∑ l : Fin (M_gauss + 1) × Fin (M_gauss + 1),
      ((Quadrature.gaussLegendreUnitRule M_gauss).weights l.1 *
        (Quadrature.gaussLegendreUnitRule M_gauss).weights l.2) •
      U_poly₂ (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2) =
      U_bar_new :=
    Finset.sum_congr rfl fun l _ ↦ congrArg _ (hinterp₂ l)
  have hfinal_avg : ∑ l : Fin (M_gauss + 1) × Fin (M_gauss + 1),
      ((Quadrature.gaussLegendreUnitRule M_gauss).weights l.1 *
        (Quadrature.gaussLegendreUnitRule M_gauss).weights l.2) •
      U_final (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2) =
      U_bar_new :=
    boundPreservingLimiter_gauss_avg γ q U_bar_new ε xL xR yB yT M_gauss S_K hS_K U_poly₂
      hpoly₂_avg
  exact ⟨hbar_new_adm, hrho_cons, hlim₂_adm, hfinal_avg, fun p hp ↦
    ⟨(hlim₂_adm p hp).sum_massFraction_eq_one,
      fun i ↦ ⟨(hlim₂_adm p hp).massFraction_pos i, (hlim₂_adm p hp).massFraction_le_one i⟩⟩⟩

/-- **Main Theorem (`Theorem 3.3`, MPMS3 case, `paper.tex:540-557`)**:
In the full coupled DG + MPMS3 algorithm on a cell `K = [xL, xR] × [yB, yT]` with a balanced,
non-endothermic reaction system (`sys.IsBalanced`, `sys.IsNonEndothermic q`), under
`Δt ≤ (1 / 3) Δt_CFL`:
1. The updated cell average `U_bar^{n+1}` lies in the invariant domain `G`;
2. Total mass is conserved across the Step 2 limiter and Step 3 Patankar reaction update
   (`U_bar^{n+1}.rho = U_bar^{(1)}.rho`);
3. The final limited polynomial `U_final` belongs to `G` at every node in `S_{K_{ij}}`;
4. Step 4 preserves the Gauss–Legendre cell average `U_bar^{n+1}`; and
5. Every mass fraction `z_i` on `S_{K_{ij}}` satisfies `∑_i z_i = 1` and `0 < z_i ≤ 1`. -/
theorem coupledDGMPMS3_bound_preserving {M : ℕ} {γ α Δt xL xR yB yT ε : ℝ}
    (hγ : 1 < γ) {M_gauss M_lob : ℕ} (hM_lob : 1 ≤ M_lob)
    (hΔt : 0 < Δt) (hΔx : 0 < xR - xL) (hΔy : 0 < yT - yB) (hε : 0 < ε)
    {q : Fin M → ℝ}
    {U_K_prev3 U_K_prev2 U_K_prev1 U_K_curr : ℝ × ℝ → ReactiveEulerState M}
    {U_bar_prev3 U_bar_curr : ReactiveEulerState M}
    {U_extL3 U_extR3 U_extB3 U_extT3 : Fin (M_gauss + 1) → ReactiveEulerState M}
    {U_extL0 U_extR0 U_extB0 U_extT0 : Fin (M_gauss + 1) → ReactiveEulerState M}
    (hbar_prev3 : InAdmissibleSet γ q U_bar_prev3)
    (hbar_x3 : U_bar_prev3 = ∑ r : Fin (M_lob + 1), ∑ β : Fin (M_gauss + 1),
      ((Quadrature.gaussLobattoUnitRule M_lob).weights r *
        (Quadrature.gaussLegendreUnitRule M_gauss).weights β) •
      U_K_prev3 (cellLobattoNodes xL xR M_lob r, cellGaussNodes yB yT M_gauss β))
    (hbar_y3 : U_bar_prev3 = ∑ β : Fin (M_gauss + 1), ∑ s : Fin (M_lob + 1),
      ((Quadrature.gaussLegendreUnitRule M_gauss).weights β *
        (Quadrature.gaussLobattoUnitRule M_lob).weights s) •
      U_K_prev3 (cellGaussNodes xL xR M_gauss β, cellLobattoNodes yB yT M_lob s))
    (hbar_x0 : U_bar_curr = ∑ r : Fin (M_lob + 1), ∑ β : Fin (M_gauss + 1),
      ((Quadrature.gaussLobattoUnitRule M_lob).weights r *
        (Quadrature.gaussLegendreUnitRule M_gauss).weights β) •
      U_K_curr (cellLobattoNodes xL xR M_lob r, cellGaussNodes yB yT M_gauss β))
    (hbar_y0 : U_bar_curr = ∑ β : Fin (M_gauss + 1), ∑ s : Fin (M_lob + 1),
      ((Quadrature.gaussLegendreUnitRule M_gauss).weights β *
        (Quadrature.gaussLobattoUnitRule M_lob).weights s) •
      U_K_curr (cellGaussNodes xL xR M_gauss β, cellLobattoNodes yB yT M_lob s))
    (hU_S3 : ∀ p ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob,
      InAdmissibleSet γ q (U_K_prev3 p))
    (hU_S2 : ∀ p ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob,
      InAdmissibleSet γ q (U_K_prev2 p))
    (hU_S1 : ∀ p ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob,
      InAdmissibleSet γ q (U_K_prev1 p))
    (hU_S0 : ∀ p ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob,
      InAdmissibleSet γ q (U_K_curr p))
    (hU_extL3 : ∀ β, InAdmissibleSet γ q (U_extL3 β))
    (hU_extR3 : ∀ β, InAdmissibleSet γ q (U_extR3 β))
    (hU_extB3 : ∀ β, InAdmissibleSet γ q (U_extB3 β))
    (hU_extT3 : ∀ β, InAdmissibleSet γ q (U_extT3 β))
    (hU_extL0 : ∀ β, InAdmissibleSet γ q (U_extL0 β))
    (hU_extR0 : ∀ β, InAdmissibleSet γ q (U_extR0 β))
    (hU_extB0 : ∀ β, InAdmissibleSet γ q (U_extB0 β))
    (hU_extT0 : ∀ β, InAdmissibleSet γ q (U_extT0 β))
    (hwave_K3 : ∀ p ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob,
      |ReactiveEulerState.velX (U_K_prev3 p)| +
        ReactiveEulerState.soundSpeed γ q (U_K_prev3 p) ≤ α ∧
      |ReactiveEulerState.velY (U_K_prev3 p)| +
        ReactiveEulerState.soundSpeed γ q (U_K_prev3 p) ≤ α)
    (hwave_K0 : ∀ p ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob,
      |ReactiveEulerState.velX (U_K_curr p)| + ReactiveEulerState.soundSpeed γ q (U_K_curr p) ≤ α ∧
      |ReactiveEulerState.velY (U_K_curr p)| + ReactiveEulerState.soundSpeed γ q (U_K_curr p) ≤ α)
    (hwave_extL3 : ∀ β, |ReactiveEulerState.velX (U_extL3 β)| +
      ReactiveEulerState.soundSpeed γ q (U_extL3 β) ≤ α)
    (hwave_extR3 : ∀ β, |ReactiveEulerState.velX (U_extR3 β)| +
      ReactiveEulerState.soundSpeed γ q (U_extR3 β) ≤ α)
    (hwave_extB3 : ∀ β, |ReactiveEulerState.velY (U_extB3 β)| +
      ReactiveEulerState.soundSpeed γ q (U_extB3 β) ≤ α)
    (hwave_extT3 : ∀ β, |ReactiveEulerState.velY (U_extT3 β)| +
      ReactiveEulerState.soundSpeed γ q (U_extT3 β) ≤ α)
    (hwave_extL0 : ∀ β, |ReactiveEulerState.velX (U_extL0 β)| +
      ReactiveEulerState.soundSpeed γ q (U_extL0 β) ≤ α)
    (hwave_extR0 : ∀ β, |ReactiveEulerState.velX (U_extR0 β)| +
      ReactiveEulerState.soundSpeed γ q (U_extR0 β) ≤ α)
    (hwave_extB0 : ∀ β, |ReactiveEulerState.velY (U_extB0 β)| +
      ReactiveEulerState.soundSpeed γ q (U_extB0 β) ≤ α)
    (hwave_extT0 : ∀ β, |ReactiveEulerState.velY (U_extT0 β)| +
      ReactiveEulerState.soundSpeed γ q (U_extT0 β) ≤ α)
    (hcfl : α * ((3 * Δt) / (xR - xL) + (3 * Δt) / (yT - yB)) ≤
      (Quadrature.gaussLobattoUnitRule M_lob).weights 0)
    (s r pExp : ℝ) (sys : ProdDestrSystem (Fin M))
    (hbal : sys.IsBalanced) (hnonendo : sys.IsNonEndothermic q)
    (U_poly₁ U_poly₂ : ℝ × ℝ → ReactiveEulerState M)
    (havg₁ : ∑ l : Fin (M_gauss + 1) × Fin (M_gauss + 1),
      ((Quadrature.gaussLegendreUnitRule M_gauss).weights l.1 *
        (Quadrature.gaussLegendreUnitRule M_gauss).weights l.2) •
      U_poly₁ (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2) =
      coupledDGMPMS3Stage1 γ q α Δt xL xR yB yT M_gauss
        U_K_prev3 U_K_curr U_bar_prev3 U_bar_curr
        U_extL3 U_extR3 U_extB3 U_extT3 U_extL0 U_extR0 U_extB0 U_extT0)
    (hinterp₂ : ∀ l : Fin (M_gauss + 1) × Fin (M_gauss + 1),
      let U_bar₁ := coupledDGMPMS3Stage1 γ q α Δt xL xR yB yT M_gauss
        U_K_prev3 U_K_curr U_bar_prev3 U_bar_curr
        U_extL3 U_extR3 U_extB3 U_extT3 U_extL0 U_extR0 U_extB0 U_extT0
      let gaussPt := (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2)
      let U₂ := boundPreservingLimiter γ q U_bar₁ ε
        (cellGaussPointSet xL xR yB yT M_gauss)
        (cellGaussPointSet_nonempty xL xR yB yT M_gauss) U_poly₁ gaussPt
      let σ := mpms3Sigma s r pExp (U_K_prev3 gaussPt).species (U_K_prev2 gaussPt).species
        (U_K_prev1 gaussPt).species (U_K_curr gaussPt).species
      U_poly₂ gaussPt = eulerSpeciesPatankarUpdate Δt
        (fun a b ↦ (4 / 9 : ℝ) * sys.p (U_K_prev3 gaussPt).species a b +
          (16 / 9 : ℝ) * sys.p (U_K_curr gaussPt).species a b)
        (fun a b ↦ (4 / 9 : ℝ) * sys.d (U_K_prev3 gaussPt).species a b +
          (16 / 9 : ℝ) * sys.d (U_K_curr gaussPt).species a b)
        σ U₂) :
    let S₁ := cellGaussPointSet xL xR yB yT M_gauss
    let S_K := cellQuadratureNodeSet xL xR yB yT M_gauss M_lob
    let U_bar₁ := coupledDGMPMS3Stage1 γ q α Δt xL xR yB yT M_gauss
      U_K_prev3 U_K_curr U_bar_prev3 U_bar_curr
      U_extL3 U_extR3 U_extB3 U_extT3 U_extL0 U_extR0 U_extB0 U_extT0
    let U_gauss_new : Fin (M_gauss + 1) × Fin (M_gauss + 1) → ReactiveEulerState M := fun l ↦
      let gaussPt := (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2)
      let U₂ := boundPreservingLimiter γ q U_bar₁ ε S₁
        (cellGaussPointSet_nonempty xL xR yB yT M_gauss) U_poly₁ gaussPt
      let σ := mpms3Sigma s r pExp (U_K_prev3 gaussPt).species (U_K_prev2 gaussPt).species
        (U_K_prev1 gaussPt).species (U_K_curr gaussPt).species
      eulerSpeciesPatankarUpdate Δt
        (fun a b ↦ (4 / 9 : ℝ) * sys.p (U_K_prev3 gaussPt).species a b +
          (16 / 9 : ℝ) * sys.p (U_K_curr gaussPt).species a b)
        (fun a b ↦ (4 / 9 : ℝ) * sys.d (U_K_prev3 gaussPt).species a b +
          (16 / 9 : ℝ) * sys.d (U_K_curr gaussPt).species a b)
        σ U₂
    let U_bar_new := ∑ l : Fin (M_gauss + 1) × Fin (M_gauss + 1),
      ((Quadrature.gaussLegendreUnitRule M_gauss).weights l.1 *
        (Quadrature.gaussLegendreUnitRule M_gauss).weights l.2) • U_gauss_new l
    let U_final := boundPreservingLimiter γ q U_bar_new ε S_K
      (cellQuadratureNodeSet_nonempty xL xR yB yT M_gauss M_lob) U_poly₂
    InAdmissibleSet γ q U_bar_new ∧
      U_bar_new.rho = U_bar₁.rho ∧
      (∀ p ∈ S_K, InAdmissibleSet γ q (U_final p)) ∧
      (∑ l : Fin (M_gauss + 1) × Fin (M_gauss + 1),
        ((Quadrature.gaussLegendreUnitRule M_gauss).weights l.1 *
          (Quadrature.gaussLegendreUnitRule M_gauss).weights l.2) •
        U_final (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2) =
        U_bar_new) ∧
      (∀ p ∈ S_K, (∑ i : Fin M, (U_final p).massFraction i = 1) ∧
        ∀ i : Fin M, 0 < (U_final p).massFraction i ∧ (U_final p).massFraction i ≤ 1) := by
  intro S₁ S_K U_bar₁ U_gauss_new U_bar_new U_final
  have hS₁ : S₁.Nonempty := cellGaussPointSet_nonempty xL xR yB yT M_gauss
  have hS_K : S_K.Nonempty := cellQuadratureNodeSet_nonempty xL xR yB yT M_gauss M_lob
  have hbar₁_adm : InAdmissibleSet γ q U_bar₁ :=
    coupledDGMPMS3Stage1_inAdmissibleSet hγ hM_lob hΔt hΔx hΔy hbar_prev3
      hbar_x3 hbar_y3 hbar_x0 hbar_y0 hU_S3 hU_S0 hU_extL3 hU_extR3 hU_extB3 hU_extT3
      hU_extL0 hU_extR0 hU_extB0 hU_extT0 hwave_K3 hwave_K0 hwave_extL3 hwave_extR3
      hwave_extB3 hwave_extT3 hwave_extL0 hwave_extR0 hwave_extB0 hwave_extT0 hcfl
  have hgauss_adm : ∀ l, InAdmissibleSet γ q (U_gauss_new l) := by
    intro l
    let gaussPt := (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2)
    have hU₂_adm := boundPreservingLimiter_inAdmissibleSet hγ hbar₁_adm hε S₁ hS₁
      U_poly₁ (gaussPoint_mem_cellGaussPointSet xL xR yB yT M_gauss l.1 l.2)
    have hgauss_mem : gaussPt ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob :=
      Or.inr (Or.inr ⟨l.1, l.2, rfl⟩)
    have hc30 : ∀ i, 0 ≤ (U_K_prev3 gaussPt).species i :=
      fun i ↦ ((hU_S3 gaussPt hgauss_mem).species_pos i).le
    have hc00 : ∀ i, 0 ≤ (U_K_curr gaussPt).species i :=
      fun i ↦ ((hU_S0 gaussPt hgauss_mem).species_pos i).le
    exact eulerSpeciesPatankarUpdate_inAdmissibleSet hγ hU₂_adm hΔt.le
      (fun a b ↦ add_nonneg (mul_nonneg (by norm_num) (hbal _ hc30 a b).1)
        (mul_nonneg (by norm_num) (hbal _ hc00 a b).1))
      (fun a b ↦ by rw [(hbal _ hc30 a b).2, (hbal _ hc00 a b).2])
      (mpms3Sigma_pos s r pExp (hU_S3 gaussPt hgauss_mem).species_pos
        (hU_S2 gaussPt hgauss_mem).species_pos (hU_S1 gaussPt hgauss_mem).species_pos
        (hU_S0 gaussPt hgauss_mem).species_pos)
      (fun a b ↦ by
        have hid : ((4 / 9 : ℝ) * sys.p (U_K_prev3 gaussPt).species a b +
            (16 / 9 : ℝ) * sys.p (U_K_curr gaussPt).species a b) * (q a - q b) =
            (4 / 9 : ℝ) * (sys.p (U_K_prev3 gaussPt).species a b * (q a - q b)) +
            (16 / 9 : ℝ) * (sys.p (U_K_curr gaussPt).species a b * (q a - q b)) := by ring
        rw [hid]
        exact add_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hnonendo _ hc30 a b))
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hnonendo _ hc00 a b)))
  have hw_pos : ∀ l : Fin (M_gauss + 1) × Fin (M_gauss + 1),
      0 < (Quadrature.gaussLegendreUnitRule M_gauss).weights l.1 *
        (Quadrature.gaussLegendreUnitRule M_gauss).weights l.2 := fun l ↦
    mul_pos (Quadrature.isPositive_gaussLegendreUnitRule M_gauss l.1)
      (Quadrature.isPositive_gaussLegendreUnitRule M_gauss l.2)
  have hbar_new_adm : InAdmissibleSet γ q U_bar_new :=
    InAdmissibleSet.sum_smul Finset.univ hγ (fun l _ ↦ (hw_pos l).le)
      ⟨(0, 0), Finset.mem_univ _, hw_pos (0, 0)⟩ (fun l _ _ ↦ hgauss_adm l)
  have hrho_cons : U_bar_new.rho = U_bar₁.rho := by
    have hlim₁_avg := boundPreservingLimiter_gauss_avg γ q U_bar₁ ε xL xR yB yT M_gauss
      S₁ hS₁ U_poly₁ havg₁
    have hlim₁_rho : ∑ l : Fin (M_gauss + 1) × Fin (M_gauss + 1),
        ((Quadrature.gaussLegendreUnitRule M_gauss).weights l.1 *
          (Quadrature.gaussLegendreUnitRule M_gauss).weights l.2) *
        (boundPreservingLimiter γ q U_bar₁ ε S₁ hS₁ U_poly₁
          (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2)).rho =
        U_bar₁.rho := by
      simpa [sum_rho, smul_rho] using congrArg ReactiveEulerState.rho hlim₁_avg
    have hpt_rho : ∀ l : Fin (M_gauss + 1) × Fin (M_gauss + 1),
        (U_gauss_new l).rho = (boundPreservingLimiter γ q U_bar₁ ε S₁ hS₁ U_poly₁
          (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2)).rho := by
      intro l
      let gaussPt := (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2)
      have hgauss_mem : gaussPt ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob :=
        Or.inr (Or.inr ⟨l.1, l.2, rfl⟩)
      have hc30 : ∀ i, 0 ≤ (U_K_prev3 gaussPt).species i :=
        fun i ↦ ((hU_S3 gaussPt hgauss_mem).species_pos i).le
      have hc00 : ∀ i, 0 ≤ (U_K_curr gaussPt).species i :=
        fun i ↦ ((hU_S0 gaussPt hgauss_mem).species_pos i).le
      exact eulerSpeciesPatankarUpdate_rho hΔt.le
        (fun a b ↦ by rw [(hbal _ hc30 a b).2, (hbal _ hc00 a b).2])
        (fun a b ↦ add_nonneg (mul_nonneg (by norm_num) (hbal _ hc30 a b).1)
          (mul_nonneg (by norm_num) (hbal _ hc00 a b).1))
        (mpms3Sigma_pos s r pExp (hU_S3 gaussPt hgauss_mem).species_pos
          (hU_S2 gaussPt hgauss_mem).species_pos (hU_S1 gaussPt hgauss_mem).species_pos
          (hU_S0 gaussPt hgauss_mem).species_pos) _
    simp only [U_bar_new, sum_rho, smul_rho]
    rw [Finset.sum_congr rfl fun l _ ↦ congrArg _ (hpt_rho l), hlim₁_rho]
  have hlim₂_adm : ∀ p ∈ S_K, InAdmissibleSet γ q (U_final p) :=
    fun p hp ↦ boundPreservingLimiter_inAdmissibleSet hγ hbar_new_adm hε S_K hS_K U_poly₂ hp
  have hpoly₂_avg : ∑ l : Fin (M_gauss + 1) × Fin (M_gauss + 1),
      ((Quadrature.gaussLegendreUnitRule M_gauss).weights l.1 *
        (Quadrature.gaussLegendreUnitRule M_gauss).weights l.2) •
      U_poly₂ (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2) =
      U_bar_new :=
    Finset.sum_congr rfl fun l _ ↦ congrArg _ (hinterp₂ l)
  have hfinal_avg : ∑ l : Fin (M_gauss + 1) × Fin (M_gauss + 1),
      ((Quadrature.gaussLegendreUnitRule M_gauss).weights l.1 *
        (Quadrature.gaussLegendreUnitRule M_gauss).weights l.2) •
      U_final (cellGaussNodes xL xR M_gauss l.1, cellGaussNodes yB yT M_gauss l.2) =
      U_bar_new :=
    boundPreservingLimiter_gauss_avg γ q U_bar_new ε xL xR yB yT M_gauss S_K hS_K U_poly₂
      hpoly₂_avg
  exact ⟨hbar_new_adm, hrho_cons, hlim₂_adm, hfinal_avg, fun p hp ↦
    ⟨(hlim₂_adm p hp).sum_massFraction_eq_one,
      fun i ↦ ⟨(hlim₂_adm p hp).massFraction_pos i, (hlim₂_adm p hp).massFraction_le_one i⟩⟩⟩

end Papers.arxiv_2211_05600
