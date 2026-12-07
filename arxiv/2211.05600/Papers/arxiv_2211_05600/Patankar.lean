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

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Production–Destruction Systems and Modified Patankar Time Integrators

Formalization of Sections 1 and 2.1 of Zhu, Huang, and Yang (`arXiv:2211.05600v1`):
mass-action chemical reaction networks, conservative production–destruction ODE systems,
the implicit linear Modified Patankar solver, the first-order Modified Patankar scheme, and the
second- and third-order Modified Patankar Runge–Kutta (MPRK2 and MPRK3) schemes with their
unconditional conservation and positivity properties.

## Main declarations

* `Papers.arxiv_2211_05600.ProdDestrSystem`: production–destruction ODE system
  `dc_i/dt = ∑_j p_{ij}(c) - ∑_j d_{ij}(c)` with balance condition `IsBalanced`
  (`p_{ij} = d_{ji} ≥ 0`).
* `Papers.arxiv_2211_05600.MassActionNetwork`: mass-action chemical reaction network and
  stoichiometric total-mass conservation (`MassActionNetwork.sum_sourceRate_eq_zero`).
* `Papers.arxiv_2211_05600.patankarMatrix`, `Papers.arxiv_2211_05600.patankarSolve`:
  strictly column-diagonally-dominant linear Modified Patankar matrix and its unique inverse,
  satisfying `patankarSolve_spec`, `patankarSolve_unique`, `sum_patankarSolve`,
  `patankarSolve_pos`, and `patankarSolve_nonneg`.
* `Papers.arxiv_2211_05600.mp1Step`: first-order Modified Patankar scheme with conservation
  (`sum_mp1Step`) and positivity (`mp1Step_pos`).
* `Papers.arxiv_2211_05600.MPRK2Params`, `Papers.arxiv_2211_05600.mprk2Step`: second-order
  Modified Patankar Runge–Kutta scheme with parameter admissibility, conservation (`sum_mprk2Step`),
  and unconditional positivity (`mprk2Step_pos`).
* `Papers.arxiv_2211_05600.MPRK3Params`, `Papers.arxiv_2211_05600.mprk3Step`: third-order
  Modified Patankar Runge–Kutta scheme with conservation (`sum_mprk3Step`) and unconditional
  positivity (`mprk3Step_pos`).

## Source correspondence

* `paper.tex` (`Eq. (1.3)`, `Eq. (1.4)`, `Eq. (1.5)`, `Eq. (2.1)`, and the unlabelled
  MPRK2/MPRK3 systems on lines 154–191): lines 90–194.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_05600

open scoped BigOperators Matrix

/-! ### Production–Destruction Systems and Mass-Action Networks -/

/-- A production–destruction ODE system `dc_i/dt = ∑_j p_{ij}(c) - ∑_j d_{ij}(c)` on species
indexed by `ι`. -/
structure ProdDestrSystem (ι : Type*) where
  /-- Production rate `p_{ij}(c)` transferring mass from species `j` to species `i`. -/
  p : (ι → ℝ) → ι → ι → ℝ
  /-- Destruction rate `d_{ij}(c)` transferring mass from species `i` to species `j`. -/
  d : (ι → ℝ) → ι → ι → ℝ

/-- Balance and nonnegativity condition `0 ≤ p_{ij}(c)` and `p_{ij}(c) = d_{ji}(c)` for all
nonnegative state vectors `c`. -/
def ProdDestrSystem.IsBalanced {ι : Type*} (sys : ProdDestrSystem ι) : Prop :=
  ∀ c : ι → ℝ, (∀ i, 0 ≤ c i) → ∀ i j, 0 ≤ sys.p c i j ∧ sys.p c i j = sys.d c j i

/-- Unfolding lemma for `ProdDestrSystem.IsBalanced`. -/
lemma ProdDestrSystem.isBalanced_def {ι : Type*} (sys : ProdDestrSystem ι) :
    sys.IsBalanced =
      ∀ c : ι → ℝ, (∀ i, 0 ≤ c i) → ∀ i j, 0 ≤ sys.p c i j ∧ sys.p c i j = sys.d c j i := by
  unfold ProdDestrSystem.IsBalanced; rfl

/-- Total production rate `P_i(c) = ∑_j p_{ij}(c)` for species `i`. -/
def ProdDestrSystem.prodSum {ι : Type*} [Fintype ι]
    (sys : ProdDestrSystem ι) (c : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, sys.p c i j

/-- Total destruction rate `D_i(c) = ∑_j d_{ij}(c)` for species `i`. -/
def ProdDestrSystem.destrSum {ι : Type*} [Fintype ι]
    (sys : ProdDestrSystem ι) (c : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, sys.d c i j

/-- Right-hand side `P_i(c) - D_i(c)` of the production–destruction ODE for species `i`. -/
def ProdDestrSystem.rhs {ι : Type*} [Fintype ι]
    (sys : ProdDestrSystem ι) (c : ι → ℝ) (i : ι) : ℝ :=
  sys.prodSum c i - sys.destrSum c i

@[simp]
lemma ProdDestrSystem.prodSum_apply {ι : Type*} [Fintype ι]
    (sys : ProdDestrSystem ι) (c : ι → ℝ) (i : ι) :
    sys.prodSum c i = ∑ j, sys.p c i j := by
  unfold ProdDestrSystem.prodSum; rfl

@[simp]
lemma ProdDestrSystem.destrSum_apply {ι : Type*} [Fintype ι]
    (sys : ProdDestrSystem ι) (c : ι → ℝ) (i : ι) :
    sys.destrSum c i = ∑ j, sys.d c i j := by
  unfold ProdDestrSystem.destrSum; rfl

@[simp]
lemma ProdDestrSystem.rhs_apply {ι : Type*} [Fintype ι]
    (sys : ProdDestrSystem ι) (c : ι → ℝ) (i : ι) :
    sys.rhs c i = sys.prodSum c i - sys.destrSum c i := by
  unfold ProdDestrSystem.rhs; rfl

/-- Nonnegativity of `sys.d c i j` on nonnegative states for a balanced system. -/
lemma ProdDestrSystem.IsBalanced.destr_nonneg {ι : Type*} {sys : ProdDestrSystem ι}
    (hbal : sys.IsBalanced) {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (i j : ι) :
    0 ≤ sys.d c i j := by
  have h := hbal c hc j i
  linarith

/-- Total mass conservation `∑_i (P_i(c) - D_i(c)) = 0` for any balanced production–destruction
system on nonnegative states. -/
theorem ProdDestrSystem.IsBalanced.sum_rhs_eq_zero {ι : Type*} [Fintype ι]
    {sys : ProdDestrSystem ι} (hbal : sys.IsBalanced) {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) :
    ∑ i, sys.rhs c i = 0 := by
  simp only [rhs_apply, prodSum_apply, destrSum_apply, Finset.sum_sub_distrib]
  have hswap : ∑ i : ι, ∑ j : ι, sys.p c i j = ∑ i : ι, ∑ j : ι, sys.d c i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    exact (hbal c hc i j).2
  linarith

/-- A mass-action chemical reaction network with `M` species and `R` reversible reactions. -/
structure MassActionNetwork (M R : ℕ) where
  /-- Molar mass `M_i` of species `i`. -/
  molarMass : Fin M → ℝ
  /-- Reactant stoichiometric coefficient `ν'_{i,r}`. -/
  nuReact : Fin M → Fin R → ℕ
  /-- Product stoichiometric coefficient `ν''_{i,r}`. -/
  nuProd : Fin M → Fin R → ℕ
  /-- Forward reaction rate coefficient `k_{f,r}`. -/
  kf : Fin R → ℝ
  /-- Backward reaction rate coefficient `k_{b,r}`. -/
  kb : Fin R → ℝ

/-- Chemical production rate `s_i(c)` of species `i` in a mass-action network. -/
noncomputable def MassActionNetwork.sourceRate {M R : ℕ} (net : MassActionNetwork M R)
    (c : Fin M → ℝ) (i : Fin M) : ℝ :=
  net.molarMass i * ∑ r : Fin R, ((net.nuProd i r : ℝ) - (net.nuReact i r : ℝ)) *
    (net.kf r * ∏ s : Fin M, (c s / net.molarMass s) ^ net.nuReact s r -
      net.kb r * ∏ s : Fin M, (c s / net.molarMass s) ^ net.nuProd s r)

/-- Unfolding lemma for `MassActionNetwork.sourceRate`. -/
lemma MassActionNetwork.sourceRate_def {M R : ℕ} (net : MassActionNetwork M R)
    (c : Fin M → ℝ) (i : Fin M) :
    net.sourceRate c i =
      net.molarMass i * ∑ r : Fin R, ((net.nuProd i r : ℝ) - (net.nuReact i r : ℝ)) *
        (net.kf r * ∏ s : Fin M, (c s / net.molarMass s) ^ net.nuReact s r -
          net.kb r * ∏ s : Fin M, (c s / net.molarMass s) ^ net.nuProd s r) := by rfl

/-- Stoichiometric total-mass conservation: if `∑_i M_i (ν''_{i,r} - ν'_{i,r}) = 0` for every
reaction `r`, then `∑_i s_i(c) = 0`. -/
theorem MassActionNetwork.sum_sourceRate_eq_zero {M R : ℕ} (net : MassActionNetwork M R)
    (hstoich : ∀ r : Fin R,
      ∑ i : Fin M, net.molarMass i * ((net.nuProd i r : ℝ) - (net.nuReact i r : ℝ)) = 0)
    (c : Fin M → ℝ) :
    ∑ i : Fin M, net.sourceRate c i = 0 := by
  simp only [sourceRate_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have hfactor : ∀ i : Fin M,
      net.molarMass i * (((net.nuProd i r : ℝ) - (net.nuReact i r : ℝ)) *
        (net.kf r * ∏ s : Fin M, (c s / net.molarMass s) ^ net.nuReact s r -
          net.kb r * ∏ s : Fin M, (c s / net.molarMass s) ^ net.nuProd s r)) =
      (net.molarMass i * ((net.nuProd i r : ℝ) - (net.nuReact i r : ℝ))) *
        (net.kf r * ∏ s : Fin M, (c s / net.molarMass s) ^ net.nuReact s r -
          net.kb r * ∏ s : Fin M, (c s / net.molarMass s) ^ net.nuProd s r) := by
    intro i
    ring
  simp_rw [hfactor, ← Finset.sum_mul, hstoich r, zero_mul]

/-! ### Implicit Linear Modified Patankar Solver -/

/-- Coefficient matrix `M_{ij} = δ_{ij} (1 + Δt (∑_k d_{ik}) / σ_i) - Δt p_{ij} / σ_j` of the
implicit linear Modified Patankar system `M *ᵥ c = b`. -/
noncomputable def patankarMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dt : ℝ) (p d : ι → ι → ℝ) (σ : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    (if i = j then 1 + dt * (∑ k, d i k) / σ i else 0) - dt * p i j / σ j

@[simp]
lemma patankarMatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dt : ℝ) (p d : ι → ι → ℝ) (σ : ι → ℝ) (i j : ι) :
    patankarMatrix dt p d σ i j =
      (if i = j then 1 + dt * (∑ k, d i k) / σ i else 0) - dt * p i j / σ j := by
  unfold patankarMatrix
  rfl

/-- Every column of `patankarMatrix` sums to `1` whenever `p_{ij} = d_{ji}`. -/
theorem sum_patankarMatrix_col {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dt : ℝ) {p d : ι → ι → ℝ} (hpd : ∀ i j, p i j = d j i) (σ : ι → ℝ) (j : ι) :
    ∑ i, patankarMatrix dt p d σ i j = 1 := by
  simp only [patankarMatrix_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  have hsum : ∑ i, dt * p i j / σ j = dt * (∑ k, d j k) / σ j := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, hpd]
  rw [hsum]
  ring

/-- Off-diagonal entries of `patankarMatrix` are nonpositive when `0 ≤ dt`, `0 ≤ p_{ij}`, and
`0 < σ_j`. -/
lemma patankarMatrix_offDiag_nonpos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {dt : ℝ} (hdt : 0 ≤ dt) {p d : ι → ι → ℝ} (hp : ∀ i j, 0 ≤ p i j)
    {σ : ι → ℝ} (hσ : ∀ j, 0 < σ j) {i j : ι} (hij : i ≠ j) :
    patankarMatrix dt p d σ i j ≤ 0 := by
  simp only [patankarMatrix_apply, hij, ↓reduceIte, zero_sub, Left.neg_nonpos_iff]
  exact div_nonneg (mul_nonneg hdt (hp i j)) (hσ j).le

/-- Diagonal entries of `patankarMatrix` are at least `1` when `0 ≤ dt`, `0 ≤ d_{ij}`,
`p_{ij} = d_{ji}`, and `0 < σ_i`. -/
lemma patankarMatrix_diag_ge_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {dt : ℝ} (hdt : 0 ≤ dt) {p d : ι → ι → ℝ} (hpd : ∀ i j, p i j = d j i)
    (hp : ∀ i j, 0 ≤ p i j) {σ : ι → ℝ} (hσ : ∀ j, 0 < σ j) (j : ι) :
    1 ≤ patankarMatrix dt p d σ j j := by
  have hcol := sum_patankarMatrix_col dt hpd σ j
  have hoff : ∑ i ∈ Finset.univ.erase j, patankarMatrix dt p d σ i j ≤ 0 :=
    Finset.sum_nonpos fun i hi ↦
      patankarMatrix_offDiag_nonpos hdt hp hσ (Finset.ne_of_mem_erase hi)
  have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ patankarMatrix dt p d σ i j)
    (Finset.mem_univ j)
  linarith

private lemma eq_zero_of_transpose_patankarMatrix_mulVec_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {dt : ℝ} (hdt : 0 ≤ dt) {p d : ι → ι → ℝ} (hpd : ∀ i j, p i j = d j i)
    (hp : ∀ i j, 0 ≤ p i j) {σ : ι → ℝ} (hσ : ∀ j, 0 < σ j)
    {v : ι → ℝ} (hv : (patankarMatrix dt p d σ)ᵀ *ᵥ v = 0) :
    v = 0 := by
  by_cases hne : Nonempty ι
  · by_contra hv0
    have hex : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv0
    obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |v i|)
      Finset.univ_nonempty
    obtain ⟨k, hk⟩ := hex
    have hpos : 0 < |v j₀| := lt_of_lt_of_le (abs_pos.mpr hk) (hj₀_max k (Finset.mem_univ k))
    have hrow : ∑ i, patankarMatrix dt p d σ i j₀ * v i = 0 := by
      simpa [Matrix.mulVec, dotProduct] using congr_fun hv j₀
    have hsplit : patankarMatrix dt p d σ j₀ j₀ * v j₀ +
        ∑ i ∈ Finset.univ.erase j₀, patankarMatrix dt p d σ i j₀ * v i = 0 := by
      rw [← hrow]
      exact Finset.add_sum_erase Finset.univ (fun i ↦ patankarMatrix dt p d σ i j₀ * v i)
        (Finset.mem_univ j₀)
    have hdiag_ge : 1 ≤ patankarMatrix dt p d σ j₀ j₀ :=
      patankarMatrix_diag_ge_one hdt hpd hp hσ j₀
    have hdiag_pos : 0 < patankarMatrix dt p d σ j₀ j₀ := by linarith
    have hcol : patankarMatrix dt p d σ j₀ j₀ +
        ∑ i ∈ Finset.univ.erase j₀, patankarMatrix dt p d σ i j₀ = 1 := by
      rw [← sum_patankarMatrix_col dt hpd σ j₀]
      exact Finset.add_sum_erase Finset.univ (fun i ↦ patankarMatrix dt p d σ i j₀)
        (Finset.mem_univ j₀)
    have hbound : |patankarMatrix dt p d σ j₀ j₀ * v j₀| ≤
        ∑ i ∈ Finset.univ.erase j₀, |patankarMatrix dt p d σ i j₀ * v i| := by
      have heq : patankarMatrix dt p d σ j₀ j₀ * v j₀ =
          -(∑ i ∈ Finset.univ.erase j₀, patankarMatrix dt p d σ i j₀ * v i) := by linarith
      rw [heq, abs_neg]
      exact Finset.abs_sum_le_sum_abs _ _
    have hsum_le : ∑ i ∈ Finset.univ.erase j₀, |patankarMatrix dt p d σ i j₀ * v i| ≤
        (∑ i ∈ Finset.univ.erase j₀, (-patankarMatrix dt p d σ i j₀)) * |v j₀| := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hoff : patankarMatrix dt p d σ i j₀ ≤ 0 :=
        patankarMatrix_offDiag_nonpos hdt hp hσ (Finset.ne_of_mem_erase hi)
      rw [abs_mul, abs_of_nonpos hoff]
      exact mul_le_mul_of_nonneg_left (hj₀_max i (Finset.mem_univ i)) (neg_nonneg.mpr hoff)
    have hlhs : |patankarMatrix dt p d σ j₀ j₀ * v j₀| =
        patankarMatrix dt p d σ j₀ j₀ * |v j₀| := by
      rw [abs_mul, abs_of_pos hdiag_pos]
    have hrhs_eq : ∑ i ∈ Finset.univ.erase j₀, (-patankarMatrix dt p d σ i j₀) =
        patankarMatrix dt p d σ j₀ j₀ - 1 := by
      rw [Finset.sum_neg_distrib]
      linarith
    rw [hrhs_eq] at hsum_le
    nlinarith
  · ext i
    exact False.elim (hne ⟨i⟩)

/-- `patankarMatrix` is nonsingular (`det ≠ 0`) for any `0 ≤ dt`, balanced nonnegative `p, d`, and
strictly positive denominators `σ`. -/
theorem det_patankarMatrix_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {dt : ℝ} (hdt : 0 ≤ dt) {p d : ι → ι → ℝ} (hpd : ∀ i j, p i j = d j i)
    (hp : ∀ i j, 0 ≤ p i j) {σ : ι → ℝ} (hσ : ∀ j, 0 < σ j) :
    (patankarMatrix dt p d σ).det ≠ 0 := by
  intro hdet
  have hdetT : (patankarMatrix dt p d σ)ᵀ.det = 0 := by rw [Matrix.det_transpose, hdet]
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  exact hv_ne (eq_zero_of_transpose_patankarMatrix_mulVec_eq_zero hdt hpd hp hσ hv_eq)

/-- Unique solution `c = (patankarMatrix dt p d σ)⁻¹ *ᵥ b` to the implicit Modified Patankar
linear system `c_i = b_i + Δt (∑_j p_{ij} (c_j / σ_j) - ∑_j d_{ij} (c_i / σ_i))`. -/
noncomputable def patankarSolve {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dt : ℝ) (p d : ι → ι → ℝ) (σ b : ι → ℝ) : ι → ℝ :=
  (patankarMatrix dt p d σ)⁻¹ *ᵥ b

/-- Unfolding lemma for `patankarSolve`. -/
lemma patankarSolve_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dt : ℝ) (p d : ι → ι → ℝ) (σ b : ι → ℝ) :
    patankarSolve dt p d σ b = (patankarMatrix dt p d σ)⁻¹ *ᵥ b := by
  unfold patankarSolve
  rfl

/-- Matrix-vector equation `(patankarMatrix dt p d σ) *ᵥ patankarSolve dt p d σ b = b`. -/
theorem patankarMatrix_mulVec_patankarSolve {ι : Type*} [Fintype ι] [DecidableEq ι]
    {dt : ℝ} (hdt : 0 ≤ dt) {p d : ι → ι → ℝ} (hpd : ∀ i j, p i j = d j i)
    (hp : ∀ i j, 0 ≤ p i j) {σ : ι → ℝ} (hσ : ∀ j, 0 < σ j) (b : ι → ℝ) :
    patankarMatrix dt p d σ *ᵥ patankarSolve dt p d σ b = b := by
  have hunit : IsUnit (patankarMatrix dt p d σ).det :=
    isUnit_iff_ne_zero.mpr (det_patankarMatrix_ne_zero hdt hpd hp hσ)
  rw [patankarSolve_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]

/-- `patankarSolve` satisfies the componentwise Modified Patankar update equation. -/
theorem patankarSolve_spec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {dt : ℝ} (hdt : 0 ≤ dt) {p d : ι → ι → ℝ} (hpd : ∀ i j, p i j = d j i)
    (hp : ∀ i j, 0 ≤ p i j) {σ : ι → ℝ} (hσ : ∀ j, 0 < σ j) (b : ι → ℝ) (i : ι) :
    patankarSolve dt p d σ b i =
      b i + dt * (∑ j, p i j * (patankarSolve dt p d σ b j / σ j) -
        ∑ j, d i j * (patankarSolve dt p d σ b i / σ i)) := by
  have hrow := congr_fun (patankarMatrix_mulVec_patankarSolve hdt hpd hp hσ b) i
  simp only [Matrix.mulVec, dotProduct, patankarMatrix_apply, sub_mul,
    Finset.sum_sub_distrib] at hrow
  have hdiag : ∑ j, (if i = j then 1 + dt * (∑ k, d i k) / σ i else 0) *
      patankarSolve dt p d σ b j =
      (1 + dt * (∑ k, d i k) / σ i) * patankarSolve dt p d σ b i := by
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have hd : (∑ j, d i j) * (patankarSolve dt p d σ b i / σ i) =
      ∑ j, d i j * (patankarSolve dt p d σ b i / σ i) := Finset.sum_mul _ _ _
  have hp_term : ∀ j, dt * p i j / σ j * patankarSolve dt p d σ b j =
      dt * (p i j * (patankarSolve dt p d σ b j / σ j)) := fun j ↦ by ring
  rw [hdiag] at hrow
  simp_rw [hp_term, ← Finset.mul_sum] at hrow
  have hd_term : (1 + dt * (∑ k, d i k) / σ i) * patankarSolve dt p d σ b i =
      patankarSolve dt p d σ b i + dt * ((∑ j, d i j) * (patankarSolve dt p d σ b i / σ i)) := by
    ring
  rw [hd_term, hd] at hrow
  have hlin : ∀ a x y : ℝ, (a + dt * y) - dt * x = b i → a = b i + dt * (x - y) :=
    fun a x y h ↦ by linarith
  exact hlin _ _ _ hrow

/-- Any vector `c` solving the Modified Patankar update equations coincides with
`patankarSolve dt p d σ b`. -/
theorem patankarSolve_unique {ι : Type*} [Fintype ι] [DecidableEq ι]
    {dt : ℝ} (hdt : 0 ≤ dt) {p d : ι → ι → ℝ} (hpd : ∀ i j, p i j = d j i)
    (hp : ∀ i j, 0 ≤ p i j) {σ : ι → ℝ} (hσ : ∀ j, 0 < σ j) {b c : ι → ℝ}
    (hc : ∀ i, c i = b i + dt * (∑ j, p i j * (c j / σ j) - ∑ j, d i j * (c i / σ i))) :
    c = patankarSolve dt p d σ b := by
  set M := patankarMatrix dt p d σ
  have hunit : IsUnit M.det :=
    isUnit_iff_ne_zero.mpr (det_patankarMatrix_ne_zero hdt hpd hp hσ)
  have hMc : M *ᵥ c = b := by
    ext i
    simp only [M, Matrix.mulVec, dotProduct, patankarMatrix_apply, sub_mul, Finset.sum_sub_distrib]
    have hdiag : ∑ j, (if i = j then 1 + dt * (∑ k, d i k) / σ i else 0) * c j =
        (1 + dt * (∑ k, d i k) / σ i) * c i := by
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    have hd : (∑ j, d i j) * (c i / σ i) = ∑ j, d i j * (c i / σ i) := Finset.sum_mul _ _ _
    have hp_term : ∀ j, dt * p i j / σ j * c j = dt * (p i j * (c j / σ j)) := fun j ↦ by ring
    have hd_term : (1 + dt * (∑ k, d i k) / σ i) * c i =
        c i + dt * ((∑ j, d i j) * (c i / σ i)) := by ring
    rw [hdiag, hd_term, hd]
    simp_rw [hp_term, ← Finset.mul_sum]
    have hlin : ∀ a x y : ℝ, a = b i + dt * (x - y) → (a + dt * y) - dt * x = b i :=
      fun a x y h ↦ by linarith
    exact hlin _ _ _ (hc i)
  calc c = (1 : Matrix ι ι ℝ) *ᵥ c := (Matrix.one_mulVec c).symm
    _ = (M⁻¹ * M) *ᵥ c := by rw [Matrix.nonsing_inv_mul M hunit]
    _ = M⁻¹ *ᵥ (M *ᵥ c) := (Matrix.mulVec_mulVec c M⁻¹ M).symm
    _ = patankarSolve dt p d σ b := by rw [hMc, patankarSolve_def]

/-- Conservation of total mass: `∑_i patankarSolve dt p d σ b i = ∑_i b i`. -/
theorem sum_patankarSolve {ι : Type*} [Fintype ι] [DecidableEq ι]
    {dt : ℝ} (hdt : 0 ≤ dt) {p d : ι → ι → ℝ} (hpd : ∀ i j, p i j = d j i)
    (hp : ∀ i j, 0 ≤ p i j) {σ : ι → ℝ} (hσ : ∀ j, 0 < σ j) (b : ι → ℝ) :
    ∑ i, patankarSolve dt p d σ b i = ∑ i, b i := by
  have hMc := patankarMatrix_mulVec_patankarSolve hdt hpd hp hσ b
  calc ∑ i, patankarSolve dt p d σ b i
      = ∑ j, (∑ i, patankarMatrix dt p d σ i j) * patankarSolve dt p d σ b j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [sum_patankarMatrix_col dt hpd σ j, one_mul]
    _ = ∑ i, (patankarMatrix dt p d σ *ᵥ patankarSolve dt p d σ b) i := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
        rw [Finset.sum_comm]
    _ = ∑ i, b i := by rw [hMc]

private lemma inv_patankarMatrix_nonneg_and_diag_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {dt : ℝ} (hdt : 0 ≤ dt) {p d : ι → ι → ℝ} (hpd : ∀ i j, p i j = d j i)
    (hp : ∀ i j, 0 ≤ p i j) {σ : ι → ℝ} (hσ : ∀ j, 0 < σ j) (k : ι) :
    (∀ i, 0 ≤ (patankarMatrix dt p d σ)⁻¹ k i) ∧ 0 < (patankarMatrix dt p d σ)⁻¹ k k := by
  have hunit : IsUnit (patankarMatrix dt p d σ).det :=
    isUnit_iff_ne_zero.mpr (det_patankarMatrix_ne_zero hdt hpd hp hσ)
  let y : ι → ℝ := fun i ↦ (patankarMatrix dt p d σ)⁻¹ k i
  have hy_eq : (patankarMatrix dt p d σ)ᵀ *ᵥ y = Pi.single k 1 := by
    ext j
    have hmul := congr_fun (congr_fun (Matrix.nonsing_inv_mul (patankarMatrix dt p d σ) hunit) k) j
    simp only [Matrix.mul_apply, Matrix.one_apply] at hmul
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply, y]
    have hkj : (if j = k then (1 : ℝ) else 0) = if k = j then 1 else 0 := by simp [eq_comm]
    rw [hkj, ← hmul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hnonneg : ∀ i, 0 ≤ y i := by
    have hne : Nonempty ι := ⟨k⟩
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ y Finset.univ_nonempty
    have hrow := congr_fun hy_eq j₀
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hrow
    have hle : ∑ i, patankarMatrix dt p d σ i j₀ * y i ≤
        ∑ i, patankarMatrix dt p d σ i j₀ * y j₀ := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hij : i = j₀
      · subst hij; exact le_rfl
      · have hoff : patankarMatrix dt p d σ i j₀ ≤ 0 :=
          patankarMatrix_offDiag_nonpos hdt hp hσ hij
        exact mul_le_mul_of_nonpos_left (hj₀ i (Finset.mem_univ i)) hoff
    have hcol : ∑ i, patankarMatrix dt p d σ i j₀ * y j₀ = y j₀ := by
      rw [← Finset.sum_mul, sum_patankarMatrix_col dt hpd σ j₀, one_mul]
    have hsingle : 0 ≤ (Pi.single k (1 : ℝ) : ι → ℝ) j₀ := by
      simp only [Pi.single_apply]
      split_ifs <;> norm_num
    have hyj₀ : 0 ≤ y j₀ := by linarith
    exact fun i ↦ le_trans hyj₀ (hj₀ i (Finset.mem_univ i))
  refine ⟨hnonneg, ?_⟩
  have hrow_k := congr_fun hy_eq k
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply,
    ↓reduceIte] at hrow_k
  have hsplit : patankarMatrix dt p d σ k k * y k +
      ∑ i ∈ Finset.univ.erase k, patankarMatrix dt p d σ i k * y i = 1 := by
    rw [← hrow_k]
    exact Finset.add_sum_erase Finset.univ (fun i ↦ patankarMatrix dt p d σ i k * y i)
      (Finset.mem_univ k)
  have hoff_sum : ∑ i ∈ Finset.univ.erase k, patankarMatrix dt p d σ i k * y i ≤ 0 := by
    refine Finset.sum_nonpos fun i hi ↦ ?_
    exact mul_nonpos_of_nonpos_of_nonneg
      (patankarMatrix_offDiag_nonpos hdt hp hσ (Finset.ne_of_mem_erase hi)) (hnonneg i)
  have hdiag_pos : 0 < patankarMatrix dt p d σ k k := by
    have := patankarMatrix_diag_ge_one hdt hpd hp hσ k
    linarith
  nlinarith

/-- Unconditional nonnegativity: if `0 ≤ b i` for all `i`, then `0 ≤ patankarSolve dt p d σ b i`
for all `i`. -/
theorem patankarSolve_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {dt : ℝ} (hdt : 0 ≤ dt) {p d : ι → ι → ℝ} (hpd : ∀ i j, p i j = d j i)
    (hp : ∀ i j, 0 ≤ p i j) {σ : ι → ℝ} (hσ : ∀ j, 0 < σ j)
    {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i) (k : ι) :
    0 ≤ patankarSolve dt p d σ b k := by
  obtain ⟨hnonneg, _⟩ := inv_patankarMatrix_nonneg_and_diag_pos hdt hpd hp hσ k
  rw [patankarSolve_def, Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hnonneg i) (hb i)

/-- Unconditional strict positivity: if `0 < b i` for all `i`, then
`0 < patankarSolve dt p d σ b i` for all `i`. -/
theorem patankarSolve_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {dt : ℝ} (hdt : 0 ≤ dt) {p d : ι → ι → ℝ} (hpd : ∀ i j, p i j = d j i)
    (hp : ∀ i j, 0 ≤ p i j) {σ : ι → ℝ} (hσ : ∀ j, 0 < σ j)
    {b : ι → ℝ} (hb : ∀ i, 0 < b i) (k : ι) :
    0 < patankarSolve dt p d σ b k := by
  obtain ⟨hnonneg, hdiag⟩ := inv_patankarMatrix_nonneg_and_diag_pos hdt hpd hp hσ k
  rw [patankarSolve_def, Matrix.mulVec, dotProduct,
    ← Finset.add_sum_erase Finset.univ (fun i ↦ (patankarMatrix dt p d σ)⁻¹ k i * b i)
      (Finset.mem_univ k)]
  have hrest : 0 ≤ ∑ i ∈ Finset.univ.erase k, (patankarMatrix dt p d σ)⁻¹ k i * b i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hnonneg i) (hb i).le
  have hkk : 0 < (patankarMatrix dt p d σ)⁻¹ k k * b k := mul_pos hdiag (hb k)
  linarith

/-- Every column of `(patankarMatrix dt p d σ)⁻¹` sums to `1` whenever `0 ≤ dt`,
`p_{ij} = d_{ji} ≥ 0`, and `0 < σ_j`. -/
theorem sum_inv_patankarMatrix_col {ι : Type*} [Fintype ι] [DecidableEq ι]
    {dt : ℝ} (hdt : 0 ≤ dt) {p d : ι → ι → ℝ} (hpd : ∀ i j, p i j = d j i)
    (hp : ∀ i j, 0 ≤ p i j) {σ : ι → ℝ} (hσ : ∀ j, 0 < σ j) (j : ι) :
    ∑ k, (patankarMatrix dt p d σ)⁻¹ k j = 1 := by
  set M := patankarMatrix dt p d σ
  have hunit : IsUnit M.det :=
    isUnit_iff_ne_zero.mpr (det_patankarMatrix_ne_zero hdt hpd hp hσ)
  have hmul := Matrix.mul_nonsing_inv M hunit
  calc ∑ k, M⁻¹ k j
      = ∑ k, (∑ i, M i k) * M⁻¹ k j := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [sum_patankarMatrix_col dt hpd σ k, one_mul]
    _ = ∑ i, ∑ k, M i k * M⁻¹ k j := by
        simp only [Finset.sum_mul]
        exact Finset.sum_comm
    _ = ∑ i, (M * M⁻¹) i j := by
        simp only [Matrix.mul_apply]
    _ = ∑ i, (1 : Matrix ι ι ℝ) i j := by rw [hmul]
    _ = 1 := by
        simp only [Matrix.one_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Every entry of `(patankarMatrix dt p d σ)⁻¹` lies in `[0, 1]` whenever `0 ≤ dt`,
`p_{ij} = d_{ji} ≥ 0`, and `0 < σ_j`. -/
theorem inv_patankarMatrix_nonneg_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {dt : ℝ} (hdt : 0 ≤ dt) {p d : ι → ι → ℝ} (hpd : ∀ i j, p i j = d j i)
    (hp : ∀ i j, 0 ≤ p i j) {σ : ι → ℝ} (hσ : ∀ j, 0 < σ j) (i j : ι) :
    0 ≤ (patankarMatrix dt p d σ)⁻¹ i j ∧ (patankarMatrix dt p d σ)⁻¹ i j ≤ 1 := by
  have hnonneg : ∀ k, 0 ≤ (patankarMatrix dt p d σ)⁻¹ k j := fun k ↦
    (inv_patankarMatrix_nonneg_and_diag_pos hdt hpd hp hσ k).1 j
  refine ⟨hnonneg i, ?_⟩
  calc (patankarMatrix dt p d σ)⁻¹ i j
      ≤ ∑ k, (patankarMatrix dt p d σ)⁻¹ k j :=
        Finset.single_le_sum (fun k _ ↦ hnonneg k) (Finset.mem_univ i)
    _ = 1 := sum_inv_patankarMatrix_col hdt hpd hp hσ j

/-- Componentwise error of `patankarSolve dt p d σ b` against any vector `c` is bounded by the
`ℓ¹` sum of the componentwise discrete residuals of `c`. -/
theorem abs_patankarSolve_sub_le_sum_abs_residual {ι : Type*} [Fintype ι] [DecidableEq ι]
    {dt : ℝ} (hdt : 0 ≤ dt) {p d : ι → ι → ℝ} (hpd : ∀ i j, p i j = d j i)
    (hp : ∀ i j, 0 ≤ p i j) {σ : ι → ℝ} (hσ : ∀ j, 0 < σ j)
    (b c : ι → ℝ) (i : ι) :
    |patankarSolve dt p d σ b i - c i| ≤
      ∑ j, |c j - (b j + dt * (∑ k, p j k * (c k / σ k) - ∑ k, d j k * (c j / σ j)))| := by
  set M := patankarMatrix dt p d σ
  have hunit : IsUnit M.det :=
    isUnit_iff_ne_zero.mpr (det_patankarMatrix_ne_zero hdt hpd hp hσ)
  let r : ι → ℝ := fun j ↦ (M *ᵥ c) j - b j
  have hr_eq : ∀ j, r j =
      c j - (b j + dt * (∑ k, p j k * (c k / σ k) - ∑ k, d j k * (c j / σ j))) := by
    intro j
    dsimp only [r, M]
    simp only [Matrix.mulVec, dotProduct, patankarMatrix_apply, sub_mul, Finset.sum_sub_distrib]
    have hdiag : ∑ k, (if j = k then 1 + dt * (∑ l, d j l) / σ j else 0) * c k =
        (1 + dt * (∑ l, d j l) / σ j) * c j := by
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte]
      · intro k _ hkj; simp [Ne.symm hkj]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    have hd : (∑ l, d j l) * (c j / σ j) = ∑ k, d j k * (c j / σ j) := Finset.sum_mul _ _ _
    have hp_term : ∀ k, dt * p j k / σ k * c k = dt * (p j k * (c k / σ k)) := fun k ↦ by ring
    have hd_term : (1 + dt * (∑ l, d j l) / σ j) * c j =
        c j + dt * ((∑ l, d j l) * (c j / σ j)) := by ring
    rw [hdiag, hd_term, hd]
    simp_rw [hp_term, ← Finset.mul_sum]
    ring
  have hdiff : patankarSolve dt p d σ b i - c i = -(M⁻¹ *ᵥ r) i := by
    have hvec : M⁻¹ *ᵥ r = c - patankarSolve dt p d σ b := by
      have hr_vec : r = M *ᵥ c - b := rfl
      rw [hr_vec, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit,
        Matrix.one_mulVec, patankarSolve_def]
    have hi := congr_fun hvec i
    simp only [Pi.sub_apply] at hi
    linarith
  rw [hdiff, abs_neg, Matrix.mulVec, dotProduct]
  calc |∑ j, M⁻¹ i j * r j|
      ≤ ∑ j, |M⁻¹ i j * r j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, M⁻¹ i j * |r j| := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (inv_patankarMatrix_nonneg_le_one hdt hpd hp hσ i j).1]
    _ ≤ ∑ j, 1 * |r j| := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul_of_nonneg_right
          (inv_patankarMatrix_nonneg_le_one hdt hpd hp hσ i j).2 (abs_nonneg _)
    _ = ∑ j, |c j - (b j + dt * (∑ k, p j k * (c k / σ k) - ∑ k, d j k * (c j / σ j)))| := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [one_mul, hr_eq j]

/-! ### First-Order MP, Second-Order MPRK2, and Third-Order MPRK3 Schemes -/

/-- First-order Modified Patankar step `(1.5)` for a production–destruction system. -/
noncomputable def mp1Step {ι : Type*} [Fintype ι] [DecidableEq ι]
    (sys : ProdDestrSystem ι) (dt : ℝ) (c : ι → ℝ) : ι → ℝ :=
  patankarSolve dt (sys.p c) (sys.d c) c c

/-- Unfolding lemma for `mp1Step`. -/
lemma mp1Step_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (sys : ProdDestrSystem ι) (dt : ℝ) (c : ι → ℝ) :
    mp1Step sys dt c = patankarSolve dt (sys.p c) (sys.d c) c c := by
  unfold mp1Step
  rfl

/-- Total mass conservation of the first-order Modified Patankar scheme. -/
theorem sum_mp1Step {ι : Type*} [Fintype ι] [DecidableEq ι]
    {sys : ProdDestrSystem ι} (hbal : sys.IsBalanced) {dt : ℝ} (hdt : 0 ≤ dt)
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    ∑ i, mp1Step sys dt c i = ∑ i, c i := by
  have hc0 : ∀ i, 0 ≤ c i := fun i ↦ (hc i).le
  exact sum_patankarSolve hdt (fun i j ↦ (hbal c hc0 i j).2) (fun i j ↦ (hbal c hc0 i j).1) hc c

/-- Unconditional strict positivity of the first-order Modified Patankar scheme. -/
theorem mp1Step_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {sys : ProdDestrSystem ι} (hbal : sys.IsBalanced) {dt : ℝ} (hdt : 0 ≤ dt)
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) (i : ι) :
    0 < mp1Step sys dt c i := by
  have hc0 : ∀ j, 0 ≤ c j := fun j ↦ (hc j).le
  exact patankarSolve_pos hdt (fun k j ↦ (hbal c hc0 k j).2) (fun k j ↦ (hbal c hc0 k j).1) hc hc i

/-- Admissible parameter pair `(α, β)` for the second-order Modified Patankar Runge–Kutta
(MPRK2) scheme. -/
structure MPRK2Params where
  /-- Shu–Osher weight parameter `α ∈ [0, 1]`. -/
  alpha : ℝ
  /-- First-stage step fraction `β > 0`. -/
  beta : ℝ
  /-- Lower bound `0 ≤ α`. -/
  alpha_nonneg : 0 ≤ alpha
  /-- Upper bound `α ≤ 1`. -/
  alpha_le_one : alpha ≤ 1
  /-- Strict positivity `0 < β`. -/
  beta_pos : 0 < beta
  /-- Consistency/positivity bound `α * β + 1 / (2 * β) ≤ 1`. -/
  step_bound : alpha * beta + 1 / (2 * beta) ≤ 1

/-- Parameter `α₂₀ = 1 - α` in MPRK2. -/
def MPRK2Params.alpha20 (P : MPRK2Params) : ℝ := 1 - P.alpha

/-- Parameter `α₂₁ = α` in MPRK2. -/
def MPRK2Params.alpha21 (P : MPRK2Params) : ℝ := P.alpha

/-- Parameter `β₁₀ = β` in MPRK2. -/
def MPRK2Params.beta10 (P : MPRK2Params) : ℝ := P.beta

/-- Parameter `β₂₀ = 1 - 1 / (2 * β) - α * β` in MPRK2. -/
noncomputable def MPRK2Params.beta20 (P : MPRK2Params) : ℝ :=
  1 - 1 / (2 * P.beta) - P.alpha * P.beta

/-- Parameter `β₂₁ = 1 / (2 * β)` in MPRK2. -/
noncomputable def MPRK2Params.beta21 (P : MPRK2Params) : ℝ := 1 / (2 * P.beta)

/-- Exponent `s = (1 - α * β + α * β^2) / (β * (1 - α * β))` in MPRK2. -/
noncomputable def MPRK2Params.s (P : MPRK2Params) : ℝ :=
  (1 - P.alpha * P.beta + P.alpha * P.beta ^ 2) / (P.beta * (1 - P.alpha * P.beta))

/-- Strict positivity of the denominator `β * (1 - α * β)` in `MPRK2Params.s`. -/
theorem MPRK2Params.den_pos (P : MPRK2Params) : 0 < P.beta * (1 - P.alpha * P.beta) := by
  have h1 : 0 < 1 / (2 * P.beta) := one_div_pos.mpr (by linarith [P.beta_pos])
  have h2 : P.alpha * P.beta < 1 := by linarith [P.step_bound]
  exact mul_pos P.beta_pos (by linarith)

/-- Nonnegativity of all MPRK2 Shu–Osher coefficients `α₂₀, α₂₁, β₁₀, β₂₀, β₂₁`. -/
theorem MPRK2Params.coeffs_nonneg (P : MPRK2Params) :
    0 ≤ P.alpha20 ∧ 0 ≤ P.alpha21 ∧ 0 ≤ P.beta10 ∧ 0 ≤ P.beta20 ∧ 0 ≤ P.beta21 := by
  refine ⟨?_, P.alpha_nonneg, P.beta_pos.le, ?_, ?_⟩
  · unfold MPRK2Params.alpha20; linarith [P.alpha_le_one]
  · unfold MPRK2Params.beta20; linarith [P.step_bound]
  · unfold MPRK2Params.beta21; exact div_nonneg zero_le_one (by linarith [P.beta_pos])

/-- Second-order Shu–Osher algebraic identities `α₂₀ + α₂₁ = 1`, `α₂₁ * β₁₀ + β₂₀ + β₂₁ = 1`,
and `β₂₁ * β₁₀ = 1 / 2`. -/
theorem MPRK2Params.order_identities (P : MPRK2Params) :
    P.alpha20 + P.alpha21 = 1 ∧
      P.alpha21 * P.beta10 + P.beta20 + P.beta21 = 1 ∧ P.beta21 * P.beta10 = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold MPRK2Params.alpha20 MPRK2Params.alpha21; ring
  · unfold MPRK2Params.alpha21 MPRK2Params.beta10 MPRK2Params.beta20 MPRK2Params.beta21; ring
  · unfold MPRK2Params.beta21 MPRK2Params.beta10
    have hβ : P.beta ≠ 0 := P.beta_pos.ne'
    field_simp

/-- First stage `c^{(1)}` of the second-order MPRK2 scheme. -/
noncomputable def mprk2Stage1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : MPRK2Params) (sys : ProdDestrSystem ι) (dt : ℝ) (c : ι → ℝ) : ι → ℝ :=
  patankarSolve (dt * P.beta10) (sys.p c) (sys.d c) c c

/-- Full step `c^{n+1}` of the second-order MPRK2 scheme. -/
noncomputable def mprk2Step {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : MPRK2Params) (sys : ProdDestrSystem ι) (dt : ℝ) (c : ι → ℝ) : ι → ℝ :=
  let c1 := mprk2Stage1 P sys dt c
  let σ : ι → ℝ := fun i ↦ (c1 i) ^ P.s * (c i) ^ (1 - P.s)
  let b : ι → ℝ := fun i ↦ P.alpha20 * c i + P.alpha21 * c1 i
  let pBar : ι → ι → ℝ := fun i j ↦ P.beta20 * sys.p c i j + P.beta21 * sys.p c1 i j
  let dBar : ι → ι → ℝ := fun i j ↦ P.beta20 * sys.d c i j + P.beta21 * sys.d c1 i j
  patankarSolve dt pBar dBar σ b

/-- Unconditional strict positivity of the first MPRK2 stage `c^{(1)}`. -/
theorem mprk2Stage1_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : MPRK2Params) {sys : ProdDestrSystem ι} (hbal : sys.IsBalanced)
    {dt : ℝ} (hdt : 0 ≤ dt) {c : ι → ℝ} (hc : ∀ i, 0 < c i) (i : ι) :
    0 < mprk2Stage1 P sys dt c i := by
  have hc0 : ∀ j, 0 ≤ c j := fun j ↦ (hc j).le
  exact patankarSolve_pos (mul_nonneg hdt P.beta_pos.le)
    (fun k j ↦ (hbal c hc0 k j).2) (fun k j ↦ (hbal c hc0 k j).1) hc hc i

/-- Total mass conservation of the first MPRK2 stage `c^{(1)}`. -/
theorem sum_mprk2Stage1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : MPRK2Params) {sys : ProdDestrSystem ι} (hbal : sys.IsBalanced)
    {dt : ℝ} (hdt : 0 ≤ dt) {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    ∑ i, mprk2Stage1 P sys dt c i = ∑ i, c i := by
  have hc0 : ∀ j, 0 ≤ c j := fun j ↦ (hc j).le
  exact sum_patankarSolve (mul_nonneg hdt P.beta_pos.le)
    (fun k j ↦ (hbal c hc0 k j).2) (fun k j ↦ (hbal c hc0 k j).1) hc c

/-- Unconditional strict positivity of the second-order MPRK2 scheme. -/
theorem mprk2Step_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : MPRK2Params) {sys : ProdDestrSystem ι} (hbal : sys.IsBalanced)
    {dt : ℝ} (hdt : 0 ≤ dt) {c : ι → ℝ} (hc : ∀ i, 0 < c i) (i : ι) :
    0 < mprk2Step P sys dt c i := by
  have hc0 : ∀ j, 0 ≤ c j := fun j ↦ (hc j).le
  have hc1 : ∀ j, 0 < mprk2Stage1 P sys dt c j := mprk2Stage1_pos P hbal hdt hc
  have hc10 : ∀ j, 0 ≤ mprk2Stage1 P sys dt c j := fun j ↦ (hc1 j).le
  obtain ⟨hα20, hα21, _, hβ20, hβ21⟩ := P.coeffs_nonneg
  have hσ : ∀ j, 0 < (mprk2Stage1 P sys dt c j) ^ P.s * (c j) ^ (1 - P.s) := fun j ↦
    mul_pos (Real.rpow_pos_of_pos (hc1 j) _) (Real.rpow_pos_of_pos (hc j) _)
  have hb : ∀ j, 0 < P.alpha20 * c j + P.alpha21 * mprk2Stage1 P sys dt c j := by
    intro j
    have hsum : P.alpha20 + P.alpha21 = 1 := P.order_identities.1
    by_cases h0 : P.alpha20 = 0
    · have h1 : P.alpha21 = 1 := by linarith
      rw [h0, h1, zero_mul, one_mul, zero_add]
      exact hc1 j
    · have h0_pos : 0 < P.alpha20 := lt_of_le_of_ne hα20 (Ne.symm h0)
      have h1 : 0 < P.alpha20 * c j := mul_pos h0_pos (hc j)
      have h2 : 0 ≤ P.alpha21 * mprk2Stage1 P sys dt c j := mul_nonneg hα21 (hc10 j)
      linarith
  have hpd : ∀ k j, P.beta20 * sys.p c k j + P.beta21 * sys.p (mprk2Stage1 P sys dt c) k j =
      P.beta20 * sys.d c j k + P.beta21 * sys.d (mprk2Stage1 P sys dt c) j k := by
    intro k j
    rw [(hbal c hc0 k j).2, (hbal (mprk2Stage1 P sys dt c) hc10 k j).2]
  have hp : ∀ k j, 0 ≤ P.beta20 * sys.p c k j + P.beta21 * sys.p (mprk2Stage1 P sys dt c) k j :=
    fun k j ↦ add_nonneg (mul_nonneg hβ20 (hbal c hc0 k j).1)
      (mul_nonneg hβ21 (hbal (mprk2Stage1 P sys dt c) hc10 k j).1)
  exact patankarSolve_pos hdt hpd hp hσ hb i

/-- Total mass conservation of the second-order MPRK2 scheme. -/
theorem sum_mprk2Step {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : MPRK2Params) {sys : ProdDestrSystem ι} (hbal : sys.IsBalanced)
    {dt : ℝ} (hdt : 0 ≤ dt) {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    ∑ i, mprk2Step P sys dt c i = ∑ i, c i := by
  have hc0 : ∀ j, 0 ≤ c j := fun j ↦ (hc j).le
  have hc1 : ∀ j, 0 < mprk2Stage1 P sys dt c j := mprk2Stage1_pos P hbal hdt hc
  have hc10 : ∀ j, 0 ≤ mprk2Stage1 P sys dt c j := fun j ↦ (hc1 j).le
  obtain ⟨_, _, _, hβ20, hβ21⟩ := P.coeffs_nonneg
  have hσ : ∀ j, 0 < (mprk2Stage1 P sys dt c j) ^ P.s * (c j) ^ (1 - P.s) := fun j ↦
    mul_pos (Real.rpow_pos_of_pos (hc1 j) _) (Real.rpow_pos_of_pos (hc j) _)
  have hpd : ∀ k j, P.beta20 * sys.p c k j + P.beta21 * sys.p (mprk2Stage1 P sys dt c) k j =
      P.beta20 * sys.d c j k + P.beta21 * sys.d (mprk2Stage1 P sys dt c) j k := by
    intro k j
    rw [(hbal c hc0 k j).2, (hbal (mprk2Stage1 P sys dt c) hc10 k j).2]
  have hp : ∀ k j, 0 ≤ P.beta20 * sys.p c k j + P.beta21 * sys.p (mprk2Stage1 P sys dt c) k j :=
    fun k j ↦ add_nonneg (mul_nonneg hβ20 (hbal c hc0 k j).1)
      (mul_nonneg hβ21 (hbal (mprk2Stage1 P sys dt c) hc10 k j).1)
  rw [mprk2Step, sum_patankarSolve hdt hpd hp hσ]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_mprk2Stage1 P hbal hdt hc]
  rw [← add_mul, P.order_identities.1, one_mul]

/-- Parameter structure for the third-order Modified Patankar Runge–Kutta (MPRK3) scheme
(`(2.3a)`–`(2.3e)`). -/
structure MPRK3Params where
  /-- Stage-1 weight `α₁₀`. -/
  alpha10 : ℝ
  /-- Stage-2 weight `α₂₀`. -/
  alpha20 : ℝ
  /-- Stage-2 weight `α₂₁`. -/
  alpha21 : ℝ
  /-- Stage-3 weight `α₃₀`. -/
  alpha30 : ℝ
  /-- Stage-3 weight `α₃₁`. -/
  alpha31 : ℝ
  /-- Stage-3 weight `α₃₂`. -/
  alpha32 : ℝ
  /-- Stage-1 flux weight `β₁₀`. -/
  beta10 : ℝ
  /-- Stage-2 flux weight `β₂₀`. -/
  beta20 : ℝ
  /-- Stage-2 flux weight `β₂₁`. -/
  beta21 : ℝ
  /-- Stage-3 flux weight `β₃₀`. -/
  beta30 : ℝ
  /-- Stage-3 flux weight `β₃₁`. -/
  beta31 : ℝ
  /-- Stage-3 flux weight `β₃₂`. -/
  beta32 : ℝ
  /-- Auxiliary weight `n₁` in `ρ_i`. -/
  n1 : ℝ
  /-- Auxiliary weight `n₂` in `ρ_i`. -/
  n2 : ℝ
  /-- Auxiliary weight `η₁` in `a_i`. -/
  eta1 : ℝ
  /-- Auxiliary weight `η₂` in `a_i`. -/
  eta2 : ℝ
  /-- Auxiliary flux weight `η₃` in `a_i`. -/
  eta3 : ℝ
  /-- Auxiliary flux weight `η₄` in `a_i`. -/
  eta4 : ℝ
  /-- Exponent `s` in `μ_i = c_i^n (c_i^{(1)} / c_i^n)^s`. -/
  s : ℝ
  /-- Auxiliary weight `z` in `σ_i = a_i + z c_i^n (c_i^{(2)} / ρ_i)`. -/
  z : ℝ
  /-- Nonnegativity of all stage and auxiliary coefficients. -/
  coeffs_nonneg :
    0 ≤ alpha10 ∧ 0 ≤ alpha20 ∧ 0 ≤ alpha21 ∧
    0 ≤ alpha30 ∧ 0 ≤ alpha31 ∧ 0 ≤ alpha32 ∧
    0 ≤ beta10 ∧ 0 ≤ beta20 ∧ 0 ≤ beta21 ∧
    0 ≤ beta30 ∧ 0 ≤ beta31 ∧ 0 ≤ beta32 ∧
    0 ≤ n1 ∧ 0 ≤ n2 ∧ 0 ≤ eta1 ∧ 0 ≤ eta2 ∧ 0 ≤ eta3 ∧ 0 ≤ eta4 ∧ 0 ≤ z
  /-- Partition-of-unity consistency of stage weights and strict positivity of `n₁ + n₂` and
  `η₁ + η₂`. -/
  weights_consistent :
    alpha10 = 1 ∧ alpha20 + alpha21 = 1 ∧ alpha30 + alpha31 + alpha32 = 1 ∧
    0 < n1 + n2 ∧ 0 < eta1 + eta2

/-- Full step `c^{n+1}` of the third-order MPRK3 scheme `(2.3a)`–`(2.3e)`. -/
noncomputable def mprk3Step {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : MPRK3Params) (sys : ProdDestrSystem ι) (dt : ℝ) (c : ι → ℝ) : ι → ℝ :=
  let c1 := patankarSolve (dt * P.beta10) (sys.p c) (sys.d c) c (fun i ↦ P.alpha10 * c i)
  let rho : ι → ℝ := fun i ↦ P.n1 * c1 i + P.n2 * c i * (c1 i / c i) ^ 2
  let c2 := patankarSolve dt
    (fun i j ↦ P.beta20 * sys.p c i j + P.beta21 * sys.p c1 i j)
    (fun i j ↦ P.beta20 * sys.d c i j + P.beta21 * sys.d c1 i j)
    rho (fun i ↦ P.alpha20 * c i + P.alpha21 * c1 i)
  let mu : ι → ℝ := fun i ↦ c i * (c1 i / c i) ^ P.s
  let a := patankarSolve dt
    (fun i j ↦ P.eta3 * sys.p c i j + P.eta4 * sys.p c1 i j)
    (fun i j ↦ P.eta3 * sys.d c i j + P.eta4 * sys.d c1 i j)
    mu (fun i ↦ P.eta1 * c i + P.eta2 * c1 i)
  let sigma : ι → ℝ := fun i ↦ a i + P.z * c i * (c2 i / rho i)
  patankarSolve dt
    (fun i j ↦ P.beta30 * sys.p c i j + P.beta31 * sys.p c1 i j + P.beta32 * sys.p c2 i j)
    (fun i j ↦ P.beta30 * sys.d c i j + P.beta31 * sys.d c1 i j + P.beta32 * sys.d c2 i j)
    sigma (fun i ↦ P.alpha30 * c i + P.alpha31 * c1 i + P.alpha32 * c2 i)

/-- Unconditional strict positivity of the third-order MPRK3 scheme. -/
theorem mprk3Step_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : MPRK3Params) {sys : ProdDestrSystem ι} (hbal : sys.IsBalanced)
    {dt : ℝ} (hdt : 0 ≤ dt) {c : ι → ℝ} (hc : ∀ i, 0 < c i) (i : ι) :
    0 < mprk3Step P sys dt c i := by
  obtain ⟨ha10, ha20, ha21, ha30, ha31, ha32, hb10, hb20, hb21, hb30, hb31, hb32,
    hn1, hn2, he1, he2, he3, he4, hz⟩ := P.coeffs_nonneg
  obtain ⟨ha10_eq, ha2_sum, ha3_sum, hn_pos, he_pos⟩ := P.weights_consistent
  have hc0 : ∀ j, 0 ≤ c j := fun j ↦ (hc j).le
  set c1 := patankarSolve (dt * P.beta10) (sys.p c) (sys.d c) c (fun j ↦ P.alpha10 * c j)
  have hc1 : ∀ j, 0 < c1 j := fun j ↦
    patankarSolve_pos (mul_nonneg hdt hb10) (fun k l ↦ (hbal c hc0 k l).2)
      (fun k l ↦ (hbal c hc0 k l).1) hc (fun k ↦ by rw [ha10_eq, one_mul]; exact hc k) j
  have hc10 : ∀ j, 0 ≤ c1 j := fun j ↦ (hc1 j).le
  set rho : ι → ℝ := fun j ↦ P.n1 * c1 j + P.n2 * c j * (c1 j / c j) ^ 2
  have hrho : ∀ j, 0 < rho j := by
    intro j
    have hq : 0 < c j * (c1 j / c j) ^ 2 := mul_pos (hc j) (sq_pos_of_pos (div_pos (hc1 j) (hc j)))
    by_cases hn1_0 : P.n1 = 0
    · have hn2_pos : 0 < P.n2 := by linarith
      dsimp [rho]; rw [hn1_0, zero_mul, zero_add]
      exact mul_pos (mul_pos hn2_pos (hc j)) (sq_pos_of_pos (div_pos (hc1 j) (hc j)))
    · have hn1_pos : 0 < P.n1 := lt_of_le_of_ne hn1 (Ne.symm hn1_0)
      dsimp [rho]; linarith [mul_pos hn1_pos (hc1 j), mul_nonneg hn2 hq.le]
  set c2 := patankarSolve dt
    (fun k l ↦ P.beta20 * sys.p c k l + P.beta21 * sys.p c1 k l)
    (fun k l ↦ P.beta20 * sys.d c k l + P.beta21 * sys.d c1 k l)
    rho (fun j ↦ P.alpha20 * c j + P.alpha21 * c1 j)
  have hc2 : ∀ j, 0 < c2 j := by
    refine patankarSolve_pos hdt
      (fun k l ↦ by rw [(hbal c hc0 k l).2, (hbal c1 hc10 k l).2])
      (fun k l ↦ add_nonneg (mul_nonneg hb20 (hbal c hc0 k l).1)
        (mul_nonneg hb21 (hbal c1 hc10 k l).1))
      hrho ?_
    intro j
    by_cases h0 : P.alpha20 = 0
    · have h1 : P.alpha21 = 1 := by linarith
      rw [h0, h1, zero_mul, one_mul, zero_add]; exact hc1 j
    · have h0_pos : 0 < P.alpha20 := lt_of_le_of_ne ha20 (Ne.symm h0)
      linarith [mul_pos h0_pos (hc j), mul_nonneg ha21 (hc10 j)]
  have hc20 : ∀ j, 0 ≤ c2 j := fun j ↦ (hc2 j).le
  set mu : ι → ℝ := fun j ↦ c j * (c1 j / c j) ^ P.s
  have hmu : ∀ j, 0 < mu j := fun j ↦
    mul_pos (hc j) (Real.rpow_pos_of_pos (div_pos (hc1 j) (hc j)) _)
  set a := patankarSolve dt
    (fun k l ↦ P.eta3 * sys.p c k l + P.eta4 * sys.p c1 k l)
    (fun k l ↦ P.eta3 * sys.d c k l + P.eta4 * sys.d c1 k l)
    mu (fun j ↦ P.eta1 * c j + P.eta2 * c1 j)
  have ha : ∀ j, 0 < a j := by
    refine patankarSolve_pos hdt
      (fun k l ↦ by rw [(hbal c hc0 k l).2, (hbal c1 hc10 k l).2])
      (fun k l ↦ add_nonneg (mul_nonneg he3 (hbal c hc0 k l).1)
        (mul_nonneg he4 (hbal c1 hc10 k l).1))
      hmu ?_
    intro j
    by_cases h0 : P.eta1 = 0
    · have h1 : 0 < P.eta2 := by linarith
      rw [h0, zero_mul, zero_add]; exact mul_pos h1 (hc1 j)
    · have h0_pos : 0 < P.eta1 := lt_of_le_of_ne he1 (Ne.symm h0)
      linarith [mul_pos h0_pos (hc j), mul_nonneg he2 (hc10 j)]
  set sigma : ι → ℝ := fun j ↦ a j + P.z * c j * (c2 j / rho j)
  have hsigma : ∀ j, 0 < sigma j := fun j ↦ by
    dsimp [sigma]
    have hterm : 0 ≤ P.z * c j * (c2 j / rho j) :=
      mul_nonneg (mul_nonneg hz (hc0 j)) (div_nonneg (hc20 j) (hrho j).le)
    linarith [ha j]
  refine patankarSolve_pos hdt
    (fun k l ↦ by
      rw [(hbal c hc0 k l).2, (hbal c1 hc10 k l).2, (hbal c2 hc20 k l).2])
    (fun k l ↦ add_nonneg
      (add_nonneg (mul_nonneg hb30 (hbal c hc0 k l).1) (mul_nonneg hb31 (hbal c1 hc10 k l).1))
      (mul_nonneg hb32 (hbal c2 hc20 k l).1))
    hsigma ?_ i
  intro j
  by_cases h0 : P.alpha30 = 0
  · by_cases h1 : P.alpha31 = 0
    · have h2 : P.alpha32 = 1 := by linarith
      rw [h0, h1, h2, zero_mul, zero_mul, one_mul, zero_add, zero_add]; exact hc2 j
    · have h1_pos : 0 < P.alpha31 := lt_of_le_of_ne ha31 (Ne.symm h1)
      linarith [mul_nonneg ha30 (hc0 j), mul_pos h1_pos (hc1 j), mul_nonneg ha32 (hc20 j)]
  · have h0_pos : 0 < P.alpha30 := lt_of_le_of_ne ha30 (Ne.symm h0)
    linarith [mul_pos h0_pos (hc j), mul_nonneg ha31 (hc10 j), mul_nonneg ha32 (hc20 j)]

/-- Total mass conservation of the third-order MPRK3 scheme. -/
theorem sum_mprk3Step {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : MPRK3Params) {sys : ProdDestrSystem ι} (hbal : sys.IsBalanced)
    {dt : ℝ} (hdt : 0 ≤ dt) {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    ∑ i, mprk3Step P sys dt c i = ∑ i, c i := by
  obtain ⟨ha10, ha20, ha21, ha30, ha31, ha32, hb10, hb20, hb21, hb30, hb31, hb32,
    hn1, hn2, he1, he2, he3, he4, hz⟩ := P.coeffs_nonneg
  obtain ⟨ha10_eq, ha2_sum, ha3_sum, hn_pos, he_pos⟩ := P.weights_consistent
  have hc0 : ∀ j, 0 ≤ c j := fun j ↦ (hc j).le
  set c1 := patankarSolve (dt * P.beta10) (sys.p c) (sys.d c) c (fun j ↦ P.alpha10 * c j)
  have hc1 : ∀ j, 0 < c1 j := fun j ↦
    patankarSolve_pos (mul_nonneg hdt hb10) (fun k l ↦ (hbal c hc0 k l).2)
      (fun k l ↦ (hbal c hc0 k l).1) hc (fun k ↦ by rw [ha10_eq, one_mul]; exact hc k) j
  have hc10 : ∀ j, 0 ≤ c1 j := fun j ↦ (hc1 j).le
  have hsum1 : ∑ j, c1 j = ∑ j, c j := by
    rw [sum_patankarSolve (mul_nonneg hdt hb10) (fun k l ↦ (hbal c hc0 k l).2)
      (fun k l ↦ (hbal c hc0 k l).1) hc]
    simp [ha10_eq]
  set rho : ι → ℝ := fun j ↦ P.n1 * c1 j + P.n2 * c j * (c1 j / c j) ^ 2
  have hrho : ∀ j, 0 < rho j := by
    intro j
    have hq : 0 < c j * (c1 j / c j) ^ 2 := mul_pos (hc j) (sq_pos_of_pos (div_pos (hc1 j) (hc j)))
    by_cases hn1_0 : P.n1 = 0
    · have hn2_pos : 0 < P.n2 := by linarith
      dsimp [rho]; rw [hn1_0, zero_mul, zero_add]
      exact mul_pos (mul_pos hn2_pos (hc j)) (sq_pos_of_pos (div_pos (hc1 j) (hc j)))
    · have hn1_pos : 0 < P.n1 := lt_of_le_of_ne hn1 (Ne.symm hn1_0)
      dsimp [rho]; linarith [mul_pos hn1_pos (hc1 j), mul_nonneg hn2 hq.le]
  set c2 := patankarSolve dt
    (fun k l ↦ P.beta20 * sys.p c k l + P.beta21 * sys.p c1 k l)
    (fun k l ↦ P.beta20 * sys.d c k l + P.beta21 * sys.d c1 k l)
    rho (fun j ↦ P.alpha20 * c j + P.alpha21 * c1 j)
  have hc2 : ∀ j, 0 < c2 j := by
    refine patankarSolve_pos hdt
      (fun k l ↦ by rw [(hbal c hc0 k l).2, (hbal c1 hc10 k l).2])
      (fun k l ↦ add_nonneg (mul_nonneg hb20 (hbal c hc0 k l).1)
        (mul_nonneg hb21 (hbal c1 hc10 k l).1))
      hrho ?_
    intro j
    by_cases h0 : P.alpha20 = 0
    · have h1 : P.alpha21 = 1 := by linarith
      rw [h0, h1, zero_mul, one_mul, zero_add]; exact hc1 j
    · have h0_pos : 0 < P.alpha20 := lt_of_le_of_ne ha20 (Ne.symm h0)
      linarith [mul_pos h0_pos (hc j), mul_nonneg ha21 (hc10 j)]
  have hc20 : ∀ j, 0 ≤ c2 j := fun j ↦ (hc2 j).le
  have hsum2 : ∑ j, c2 j = ∑ j, c j := by
    rw [sum_patankarSolve hdt
      (fun k l ↦ by rw [(hbal c hc0 k l).2, (hbal c1 hc10 k l).2])
      (fun k l ↦ add_nonneg (mul_nonneg hb20 (hbal c hc0 k l).1)
        (mul_nonneg hb21 (hbal c1 hc10 k l).1))
      hrho]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum1]
    rw [← add_mul, ha2_sum, one_mul]
  set mu : ι → ℝ := fun j ↦ c j * (c1 j / c j) ^ P.s
  have hmu : ∀ j, 0 < mu j := fun j ↦
    mul_pos (hc j) (Real.rpow_pos_of_pos (div_pos (hc1 j) (hc j)) _)
  set a := patankarSolve dt
    (fun k l ↦ P.eta3 * sys.p c k l + P.eta4 * sys.p c1 k l)
    (fun k l ↦ P.eta3 * sys.d c k l + P.eta4 * sys.d c1 k l)
    mu (fun j ↦ P.eta1 * c j + P.eta2 * c1 j)
  have ha : ∀ j, 0 < a j := by
    refine patankarSolve_pos hdt
      (fun k l ↦ by rw [(hbal c hc0 k l).2, (hbal c1 hc10 k l).2])
      (fun k l ↦ add_nonneg (mul_nonneg he3 (hbal c hc0 k l).1)
        (mul_nonneg he4 (hbal c1 hc10 k l).1))
      hmu ?_
    intro j
    by_cases h0 : P.eta1 = 0
    · have h1 : 0 < P.eta2 := by linarith
      rw [h0, zero_mul, zero_add]; exact mul_pos h1 (hc1 j)
    · have h0_pos : 0 < P.eta1 := lt_of_le_of_ne he1 (Ne.symm h0)
      linarith [mul_pos h0_pos (hc j), mul_nonneg he2 (hc10 j)]
  set sigma : ι → ℝ := fun j ↦ a j + P.z * c j * (c2 j / rho j)
  have hsigma : ∀ j, 0 < sigma j := fun j ↦ by
    dsimp [sigma]
    have hterm : 0 ≤ P.z * c j * (c2 j / rho j) :=
      mul_nonneg (mul_nonneg hz (hc0 j)) (div_nonneg (hc20 j) (hrho j).le)
    linarith [ha j]
  dsimp [mprk3Step]
  rw [sum_patankarSolve hdt
    (fun k l ↦ by
      rw [(hbal c hc0 k l).2, (hbal c1 hc10 k l).2, (hbal c2 hc20 k l).2])
    (fun k l ↦ add_nonneg
      (add_nonneg (mul_nonneg hb30 (hbal c hc0 k l).1) (mul_nonneg hb31 (hbal c1 hc10 k l).1))
      (mul_nonneg hb32 (hbal c2 hc20 k l).1))
    hsigma]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  change P.alpha30 * ∑ i, c i + P.alpha31 * ∑ i, c1 i + P.alpha32 * ∑ i, c2 i = ∑ i, c i
  rw [hsum1, hsum2]
  have hlin : P.alpha30 * ∑ j, c j + P.alpha31 * ∑ j, c j + P.alpha32 * ∑ j, c j =
      (P.alpha30 + P.alpha31 + P.alpha32) * ∑ j, c j := by ring
  rw [hlin, ha3_sum, one_mul]

/-! ### Non-Degenerate Parameter and Scheme Witnesses -/

/-- Non-degenerate admissible parameter pair for MPRK2 (`α = 1/2`, `β = 1`). -/
theorem mprk2Params_witness :
    ∃ P : MPRK2Params, 0 < P.alpha ∧ P.alpha < 1 ∧ 0 < P.beta := by
  refine ⟨{
    alpha := 1 / 2
    beta := 1
    alpha_nonneg := by norm_num
    alpha_le_one := by norm_num
    beta_pos := by norm_num
    step_bound := by norm_num
  }, by norm_num, by norm_num, by norm_num⟩

/-- Non-degenerate admissible parameter tuple for MPRK3. -/
theorem mprk3Params_witness :
    ∃ P : MPRK3Params, 0 < P.alpha32 ∧ 0 < P.beta32 ∧ 0 < P.z := by
  refine ⟨{
    alpha10 := 1
    alpha20 := 3 / 4
    alpha21 := 1 / 4
    alpha30 := 1 / 3
    alpha31 := 0
    alpha32 := 2 / 3
    beta10 := 1
    beta20 := 0
    beta21 := 1 / 4
    beta30 := 0
    beta31 := 0
    beta32 := 2 / 3
    n1 := 1
    n2 := 0
    eta1 := 1
    eta2 := 0
    eta3 := 0
    eta4 := 1
    s := 1
    z := 1
    coeffs_nonneg := by norm_num
    weights_consistent := by norm_num
  }, by norm_num, by norm_num, by norm_num⟩

/-- Non-vacuity witness for `ProdDestrSystem.IsBalanced`, `mp1Step`, `mprk2Step`, and
`mprk3Step` on a concrete 2-species balanced linear exchange system with strictly positive
off-diagonal transfer rates at `dt = 1` and `c = ![2, 3]`. -/
theorem patankar_schemes_nonvacuous :
    ∃ (sys : ProdDestrSystem (Fin 2)) (P2 : MPRK2Params) (P3 : MPRK3Params),
      sys.IsBalanced ∧
      (∀ i j : Fin 2, i ≠ j → 0 < sys.p (![(2 : ℝ), 3]) i j) ∧
      (∀ i : Fin 2, 0 < mp1Step sys 1 (![(2 : ℝ), 3]) i) ∧
      (∀ i : Fin 2, 0 < mprk2Step P2 sys 1 (![(2 : ℝ), 3]) i) ∧
      (∀ i : Fin 2, 0 < mprk3Step P3 sys 1 (![(2 : ℝ), 3]) i) ∧
      ∑ i : Fin 2, mp1Step sys 1 (![(2 : ℝ), 3]) i = 5 ∧
      ∑ i : Fin 2, mprk2Step P2 sys 1 (![(2 : ℝ), 3]) i = 5 ∧
      ∑ i : Fin 2, mprk3Step P3 sys 1 (![(2 : ℝ), 3]) i = 5 := by
  obtain ⟨P2, _⟩ := mprk2Params_witness
  obtain ⟨P3, _⟩ := mprk3Params_witness
  let sys : ProdDestrSystem (Fin 2) :=
    { p := fun x i j ↦ if i ≠ j then x j else 0
      d := fun x i j ↦ if i ≠ j then x i else 0 }
  have hbal : sys.IsBalanced := by
    intro x hx i j
    dsimp [sys]
    by_cases hij : i = j
    · subst hij
      simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji, hx j]
  have hc : ∀ i : Fin 2, 0 < (![(2 : ℝ), 3]) i := by
    intro i
    fin_cases i <;> norm_num
  have hsum : ∑ i : Fin 2, (![(2 : ℝ), 3]) i = 5 := by
    norm_num [Fin.sum_univ_two]
  refine ⟨sys, P2, P3, hbal, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    simp [sys, hij, hc j]
  · exact mp1Step_pos hbal zero_le_one hc
  · exact mprk2Step_pos P2 hbal zero_le_one hc
  · exact mprk3Step_pos P3 hbal zero_le_one hc
  · rw [sum_mp1Step hbal zero_le_one hc, hsum]
  · rw [sum_mprk2Step P2 hbal zero_le_one hc, hsum]
  · rw [sum_mprk3Step P3 hbal zero_le_one hc, hsum]

end Papers.arxiv_2211_05600
