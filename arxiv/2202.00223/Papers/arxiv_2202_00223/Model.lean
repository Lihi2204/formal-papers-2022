module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pouria Ramazi, Mohammad Hossein Roohi,
   "Characterizing Oscillations in Heterogeneous Populations of Coordinators and
   Anticoordinators", arXiv:2202.00223, https://arxiv.org/abs/2202.00223. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Population Model, Asynchronous Best-Response Dynamics, and Benchmark Sets

This module formalizes the well-mixed heterogeneous population game model of Ramazi and Roohi
(`arXiv:2202.00223`, Section 2 and Appendix), together with the benchmark sets $\Omega$,
$\mathcal{X}_{p,q,q',p'}$, $\mathcal{I}_{p,q,q',p'}$, and extremal state benchmarks
$x^{\mathtt{a}}, x^{\mathtt{b}}, x^{\mathtt{c}}, x^{\mathtt{d}}$.

## Main declarations

* `Papers.arxiv_2202_00223.Strategy`, `Papers.arxiv_2202_00223.PayoffMatrix`: binary strategies
  $\mathtt{A}, \mathtt{B}$ and two-player payoff matrices with temper $\tau = (\gamma/\sigma)(n-1)$.
* `Papers.arxiv_2202_00223.Population`: heterogeneous well-mixed population of $b \ge 1$
  anticoordinator types and $b' \ge 1$ coordinator types with ordered tempers in $[0, n - 1]$.
* `Papers.arxiv_2202_00223.State`, `Papers.arxiv_2202_00223.State.numA`: population state
  space $\mathcal{X}$ and total $\mathtt{A}$-player count $A(\mathbf{x})$.
* `Papers.arxiv_2202_00223.IsStep`, `Papers.arxiv_2202_00223.IsTrajectory`,
  `Papers.arxiv_2202_00223.IsPosInvariant`, `Papers.arxiv_2202_00223.IsEquilibrium`:
  asynchronous best-response population dynamics and positive invariance.
* `Papers.arxiv_2202_00223.lem_updateRule`, `Papers.arxiv_2202_00223.lem_updateRule2`:
  Appendix update-rule characterizations.
* `Papers.arxiv_2202_00223.IsQuadruple`, `Papers.arxiv_2202_00223.XSet`,
  `Papers.arxiv_2202_00223.condL`, `Papers.arxiv_2202_00223.condR`,
  `Papers.arxiv_2202_00223.ISet`: benchmark sets $\Omega$, $\mathcal{X}_{p,q,q',p'}$,
  $(\mathfrak{L})$, $(\mathfrak{R})$, and $\mathcal{I}_{p,q,q',p'}$.
* `Papers.arxiv_2202_00223.benchA`, `Papers.arxiv_2202_00223.benchB`,
  `Papers.arxiv_2202_00223.benchC`, `Papers.arxiv_2202_00223.benchD`: state benchmarks
  $x^{\mathtt{a}}, x^{\mathtt{b}}, x^{\mathtt{c}}, x^{\mathtt{d}}$ and their argmin property.
-/

@[expose] public section

namespace Papers.arxiv_2202_00223

/-! ### Strategies and Payoff Matrices -/

/-- The two binary strategies `A` and `B`. -/
inductive Strategy : Type
  | A : Strategy
  | B : Strategy
  deriving DecidableEq, Repr

instance : Fintype Strategy where
  elems := {.A, .B}
  complete s := by cases s <;> simp

/-- A $2 \times 2$ symmetric-opponent payoff matrix for an agent playing against `A` or `B`. -/
@[ext]
structure PayoffMatrix : Type where
  /-- Payoff when playing `A` against `A`. -/
  a : ℝ
  /-- Payoff when playing `A` against `B`. -/
  b : ℝ
  /-- Payoff when playing `B` against `A`. -/
  c : ℝ
  /-- Payoff when playing `B` against `B`. -/
  d : ℝ

namespace PayoffMatrix

/-- Coordination/anticoordination discriminant $\sigma = a - c + d - b$. -/
def sigma (M : PayoffMatrix) : ℝ := M.a - M.c + M.d - M.b

/-- Threshold numerator $\gamma = d - b$. -/
def gamma (M : PayoffMatrix) : ℝ := M.d - M.b

/-- Agent temper $\tau = (\gamma / \sigma)(n - 1)$ for population size `n`. -/
noncomputable def temper (M : PayoffMatrix) (n : ℕ) : ℝ :=
  (M.gamma / M.sigma) * ((n : ℝ) - 1)

/-- Accumulated payoff of playing `A` against `numOtherA` `A`-players in a population of `n`. -/
def payoffA (M : PayoffMatrix) (n numOtherA : ℕ) : ℝ :=
  M.a * (numOtherA : ℝ) + M.b * ((n : ℝ) - 1 - (numOtherA : ℝ))

/-- Accumulated payoff of playing `B` against `numOtherA` `A`-players in a population of `n`. -/
def payoffB (M : PayoffMatrix) (n numOtherA : ℕ) : ℝ :=
  M.c * (numOtherA : ℝ) + M.d * ((n : ℝ) - 1 - (numOtherA : ℝ))

/-- Payoff comparison reduces to $\sigma A_j \ge \gamma (n - 1)$ (equation `(eq:model)`). -/
theorem payoffB_le_payoffA_iff (M : PayoffMatrix) (n numOtherA : ℕ) :
    M.payoffB n numOtherA ≤ M.payoffA n numOtherA ↔
      M.gamma * ((n : ℝ) - 1) ≤ M.sigma * (numOtherA : ℝ) := by
  simp only [payoffA, payoffB, sigma, gamma]
  constructor <;> intro h <;> linarith

/-- For a coordinator ($\sigma > 0$), playing `A` is best response iff $A_j \ge \tau$
(`eq:coor`). -/
theorem payoffB_le_payoffA_iff_of_sigma_pos {M : PayoffMatrix} (hσ : 0 < M.sigma)
    (n numOtherA : ℕ) :
    M.payoffB n numOtherA ≤ M.payoffA n numOtherA ↔ M.temper n ≤ (numOtherA : ℝ) := by
  rw [payoffB_le_payoffA_iff, temper]
  constructor
  · intro h
    have h1 : M.gamma * ((n : ℝ) - 1) / M.sigma ≤ (numOtherA : ℝ) :=
      (div_le_iff₀ hσ).mpr (by linarith)
    linarith [show M.gamma / M.sigma * ((n : ℝ) - 1) = M.gamma * ((n : ℝ) - 1) / M.sigma by ring]
  · intro h
    have h1 : M.gamma * ((n : ℝ) - 1) / M.sigma ≤ (numOtherA : ℝ) := by
      linarith [show M.gamma / M.sigma * ((n : ℝ) - 1) = M.gamma * ((n : ℝ) - 1) / M.sigma by ring]
    have h2 := (div_le_iff₀ hσ).mp h1
    linarith

/-- For an anticoordinator ($\sigma < 0$), playing `A` is best response iff $A_j \le \tau$
(`eq:anti`). -/
theorem payoffB_le_payoffA_iff_of_sigma_neg {M : PayoffMatrix} (hσ : M.sigma < 0)
    (n numOtherA : ℕ) :
    M.payoffB n numOtherA ≤ M.payoffA n numOtherA ↔ (numOtherA : ℝ) ≤ M.temper n := by
  rw [payoffB_le_payoffA_iff, temper]
  have hneg : 0 < -M.sigma := neg_pos.mpr hσ
  constructor
  · intro h
    have h1 : (-M.sigma) * (numOtherA : ℝ) ≤ (-M.gamma) * ((n : ℝ) - 1) := by linarith
    have h2 : (numOtherA : ℝ) ≤ (-M.gamma) * ((n : ℝ) - 1) / (-M.sigma) :=
      (le_div_iff₀' hneg).mpr (by linarith)
    have h3 : (-M.gamma) * ((n : ℝ) - 1) / (-M.sigma) = M.gamma / M.sigma * ((n : ℝ) - 1) := by
      have hne : M.sigma ≠ 0 := ne_of_lt hσ
      field_simp [hne]
    linarith
  · intro h
    have h3 : (-M.gamma) * ((n : ℝ) - 1) / (-M.sigma) = M.gamma / M.sigma * ((n : ℝ) - 1) := by
      have hne : M.sigma ≠ 0 := ne_of_lt hσ
      field_simp [hne]
    have h2 : (numOtherA : ℝ) ≤ (-M.gamma) * ((n : ℝ) - 1) / (-M.sigma) := by linarith
    have h1 := (le_div_iff₀' hneg).mp h2
    linarith

end PayoffMatrix

/-! ### Heterogeneous Population Structure -/

/-- A heterogeneous well-mixed population of $b \ge 1$ anticoordinator types (with strictly
decreasing tempers $\tau_1 > \dots > \tau_b$) and $b' \ge 1$ coordinator types (with strictly
increasing tempers $\tau'_1 < \dots < \tau'_{b'}$), all in $[0, n - 1]$. -/
@[ext]
structure Population : Type where
  /-- Number of anticoordinator types ($b \ge 1$). -/
  b : ℕ
  /-- Number of coordinator types ($b' \ge 1$). -/
  b' : ℕ
  /-- At least one anticoordinator type. -/
  hb : 0 < b
  /-- At least one coordinator type. -/
  hb' : 0 < b'
  /-- Agent counts $n_1, \dots, n_b$ per anticoordinator type (0-indexed on `Fin b`). -/
  nAnti : Fin b → ℕ
  /-- Agent counts $n'_1, \dots, n'_{b'}$ per coordinator type (0-indexed on `Fin b'`). -/
  nCoord : Fin b' → ℕ
  /-- Each anticoordinator type has at least one agent. -/
  hnAnti : ∀ i, 0 < nAnti i
  /-- Each coordinator type has at least one agent. -/
  hnCoord : ∀ j, 0 < nCoord j
  /-- Tempers $\tau_1 > \dots > \tau_b$ of anticoordinators (0-indexed on `Fin b`). -/
  tauAnti : Fin b → ℝ
  /-- Tempers $\tau'_1 < \dots < \tau'_{b'}$ of coordinators (0-indexed on `Fin b'`). -/
  tauCoord : Fin b' → ℝ
  /-- Anticoordinator tempers are strictly decreasing. -/
  tauAnti_strictAnti : StrictAnti tauAnti
  /-- Coordinator tempers are strictly increasing. -/
  tauCoord_strictMono : StrictMono tauCoord
  /-- Anticoordinator tempers lie in $[0, n - 1]$. -/
  tauAnti_mem_Icc : ∀ i,
    tauAnti i ∈ Set.Icc (0 : ℝ) ((((∑ k, nAnti k) + (∑ l, nCoord l)) : ℕ) - 1)
  /-- Coordinator tempers lie in $[0, n - 1]$. -/
  tauCoord_mem_Icc : ∀ j,
    tauCoord j ∈ Set.Icc (0 : ℝ) ((((∑ k, nAnti k) + (∑ l, nCoord l)) : ℕ) - 1)

namespace Population

/-- Total number of agents $n = \sum_{i=1}^b n_i + \sum_{j=1}^{b'} n'_j$. -/
def totalPop (P : Population) : ℕ :=
  (∑ i, P.nAnti i) + (∑ j, P.nCoord j)

theorem totalPop_def (P : Population) :
    P.totalPop = (∑ i, P.nAnti i) + (∑ j, P.nCoord j) :=
  rfl

/-- Every population has at least two agents ($n \ge 2$). -/
theorem two_le_totalPop (P : Population) : 2 ≤ P.totalPop := by
  have hi : 1 ≤ ∑ i, P.nAnti i := by
    let i0 : Fin P.b := ⟨0, P.hb⟩
    have hle :=
      Finset.single_le_sum (f := P.nAnti) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i0)
    exact Nat.le_trans (P.hnAnti i0) hle
  have hj : 1 ≤ ∑ j, P.nCoord j := by
    let j0 : Fin P.b' := ⟨0, P.hb'⟩
    have hle :=
      Finset.single_le_sum (f := P.nCoord) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j0)
    exact Nat.le_trans (P.hnCoord j0) hle
  rw [totalPop_def]
  omega

/-- Extended 1-based anticoordinator temper $\tau_k$, with $\tau_0 = n$ and
$\tau_{b+1} = -2$. -/
noncomputable def tauAntiExt (P : Population) (k : ℕ) : ℝ :=
  if h0 : k = 0 then (P.totalPop : ℝ)
  else if h : k ≤ P.b then P.tauAnti ⟨k - 1, by omega⟩
  else -2

/-- Extended 1-based coordinator temper $\tau'_k$, with $\tau'_0 = -2$ and
$\tau'_{b'+1} = n + 2$. -/
noncomputable def tauCoordExt (P : Population) (k : ℕ) : ℝ :=
  if h0 : k = 0 then -2
  else if h : k ≤ P.b' then P.tauCoord ⟨k - 1, by omega⟩
  else (P.totalPop : ℝ) + 2

@[simp]
theorem tauAntiExt_zero (P : Population) : P.tauAntiExt 0 = (P.totalPop : ℝ) := by
  simp [tauAntiExt]

@[simp]
theorem tauAntiExt_of_gt (P : Population) {k : ℕ} (hk : P.b < k) : P.tauAntiExt k = -2 := by
  have h0 : k ≠ 0 := by omega
  have hle : ¬ k ≤ P.b := by omega
  simp only [tauAntiExt, h0, ↓reduceDIte, hle]

theorem tauAntiExt_succ (P : Population) (i : Fin P.b) :
    P.tauAntiExt (i.val + 1) = P.tauAnti i := by
  have h0 : i.val + 1 ≠ 0 := Nat.succ_ne_zero _
  have hle : i.val + 1 ≤ P.b := i.isLt
  simp only [tauAntiExt, h0, ↓reduceDIte, hle]
  rfl

@[simp]
theorem tauCoordExt_zero (P : Population) : P.tauCoordExt 0 = -2 := by
  simp [tauCoordExt]

@[simp]
theorem tauCoordExt_of_gt (P : Population) {k : ℕ} (hk : P.b' < k) :
    P.tauCoordExt k = (P.totalPop : ℝ) + 2 := by
  have h0 : k ≠ 0 := by omega
  have hle : ¬ k ≤ P.b' := by omega
  simp only [tauCoordExt, h0, ↓reduceDIte, hle]

theorem tauCoordExt_succ (P : Population) (j : Fin P.b') :
    P.tauCoordExt (j.val + 1) = P.tauCoord j := by
  have h0 : j.val + 1 ≠ 0 := Nat.succ_ne_zero _
  have hle : j.val + 1 ≤ P.b' := j.isLt
  simp only [tauCoordExt, h0, ↓reduceDIte, hle]
  rfl

theorem tauAntiExt_strictAntiOn (P : Population) {k l : ℕ} (hk : k < l) (hl : l ≤ P.b + 1) :
    P.tauAntiExt l < P.tauAntiExt k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [tauAntiExt_zero]
    by_cases hlb : l ≤ P.b
    · have hl0 : l ≠ 0 := by omega
      simp only [tauAntiExt, hl0, ↓reduceDIte, hlb]
      have hmem := (P.tauAnti_mem_Icc ⟨l - 1, by omega⟩).2
      rw [← totalPop_def] at hmem
      linarith
    · have hgt : P.b < l := by omega
      rw [tauAntiExt_of_gt P hgt]
      have h2 : (2 : ℝ) ≤ (P.totalPop : ℝ) := by exact_mod_cast P.two_le_totalPop
      linarith
  · have hk_le : k ≤ P.b := by omega
    by_cases hlb : l ≤ P.b
    · have hl0 : l ≠ 0 := by omega
      simp only [tauAntiExt, hk0, ↓reduceDIte, hk_le, hl0, hlb]
      apply P.tauAnti_strictAnti
      exact Fin.mk_lt_mk.mpr (by omega)
    · have hgt : P.b < l := by omega
      rw [tauAntiExt_of_gt P hgt]
      simp only [tauAntiExt, hk0, ↓reduceDIte, hk_le]
      have hmem := (P.tauAnti_mem_Icc ⟨k - 1, by omega⟩).1
      linarith

theorem tauAntiExt_antiOn (P : Population) {k l : ℕ} (hk : k ≤ l) (hl : l ≤ P.b + 1) :
    P.tauAntiExt l ≤ P.tauAntiExt k := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · exact le_rfl
  · exact (P.tauAntiExt_strictAntiOn hlt hl).le

theorem tauCoordExt_strictMonoOn (P : Population) {k l : ℕ} (hk : k < l) (hl : l ≤ P.b' + 1) :
    P.tauCoordExt k < P.tauCoordExt l := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [tauCoordExt_zero]
    by_cases hlb : l ≤ P.b'
    · have hl0 : l ≠ 0 := by omega
      simp only [tauCoordExt, hl0, ↓reduceDIte, hlb]
      have hmem := (P.tauCoord_mem_Icc ⟨l - 1, by omega⟩).1
      linarith
    · have hgt : P.b' < l := by omega
      rw [tauCoordExt_of_gt P hgt]
      have h2 : (2 : ℝ) ≤ (P.totalPop : ℝ) := by exact_mod_cast P.two_le_totalPop
      linarith
  · have hk_le : k ≤ P.b' := by omega
    by_cases hlb : l ≤ P.b'
    · have hl0 : l ≠ 0 := by omega
      simp only [tauCoordExt, hk0, ↓reduceDIte, hk_le, hl0, hlb]
      apply P.tauCoord_strictMono
      exact Fin.mk_lt_mk.mpr (by omega)
    · have hgt : P.b' < l := by omega
      rw [tauCoordExt_of_gt P hgt]
      simp only [tauCoordExt, hk0, ↓reduceDIte, hk_le]
      have hmem := (P.tauCoord_mem_Icc ⟨k - 1, by omega⟩).2
      rw [← totalPop_def] at hmem
      linarith

theorem tauCoordExt_monoOn (P : Population) {k l : ℕ} (hk : k ≤ l) (hl : l ≤ P.b' + 1) :
    P.tauCoordExt k ≤ P.tauCoordExt l := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · exact le_rfl
  · exact (P.tauCoordExt_strictMonoOn hlt hl).le

/-- Sum of $n'_k$ for 1-based $k \le m$ (i.e. 0-based `j.val < m`). -/
def sumNCoordLt (P : Population) (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin P.b' ↦ j.val < m), P.nCoord j

/-- Sum of $n_k$ for 1-based $k \le m$ (i.e. 0-based `i.val < m`). -/
def sumNAntiLt (P : Population) (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin P.b ↦ i.val < m), P.nAnti i

/-- Sum of $n_k$ for 1-based $a \le k \le b$ (i.e. 0-based `a ≤ i.val + 1 ∧ i.val + 1 ≤ b`). -/
def sumNAntiIcc (P : Population) (a b : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin P.b ↦ a ≤ i.val + 1 ∧ i.val + 1 ≤ b), P.nAnti i

end Population

/-! ### Population State Space $\mathcal{X}$ -/

/-- A population state $\mathbf{x} \in \mathcal{X}$, recording the number of $\mathtt{A}$-playing
agents in each anticoordinator and coordinator type. -/
@[ext]
structure State (P : Population) : Type where
  /-- Number of $\mathtt{A}$-playing anticoordinators of each type. -/
  xAnti : Fin P.b → ℕ
  /-- Number of $\mathtt{A}$-playing coordinators of each type. -/
  xCoord : Fin P.b' → ℕ
  /-- Anticoordinator counts are bounded by $n_i$. -/
  hxAnti : ∀ i, xAnti i ≤ P.nAnti i
  /-- Coordinator counts are bounded by $n'_j$. -/
  hxCoord : ∀ j, xCoord j ≤ P.nCoord j
  deriving DecidableEq

namespace State

variable {P : Population}

/-- Equivalence between `State P` and the finite product of bounded intervals. -/
def stateEquivFin (P : Population) :
    State P ≃ (∀ i, Fin (P.nAnti i + 1)) × (∀ j, Fin (P.nCoord j + 1)) where
  toFun x := (fun i ↦ ⟨x.xAnti i, Nat.lt_succ_of_le (x.hxAnti i)⟩,
    fun j ↦ ⟨x.xCoord j, Nat.lt_succ_of_le (x.hxCoord j)⟩)
  invFun p :=
    { xAnti := fun i ↦ (p.1 i).val
      xCoord := fun j ↦ (p.2 j).val
      hxAnti := fun i ↦ Nat.lt_succ_iff.mp (p.1 i).isLt
      hxCoord := fun j ↦ Nat.lt_succ_iff.mp (p.2 j).isLt }
  left_inv x := by ext i <;> rfl
  right_inv p := by ext i <;> rfl

instance (P : Population) : Fintype (State P) :=
  Fintype.ofEquiv _ (stateEquivFin P).symm

/-- Total number of $\mathtt{A}$-players $A(\mathbf{x}) = \sum x_i + \sum x'_j$. -/
def numA (x : State P) : ℕ :=
  (∑ i, x.xAnti i) + (∑ j, x.xCoord j)

theorem numA_def (x : State P) :
    x.numA = (∑ i, x.xAnti i) + (∑ j, x.xCoord j) :=
  rfl

theorem numA_le_totalPop (x : State P) : x.numA ≤ P.totalPop := by
  rw [numA_def, Population.totalPop_def]
  exact Nat.add_le_add (Finset.sum_le_sum fun i _ ↦ x.hxAnti i)
    (Finset.sum_le_sum fun j _ ↦ x.hxCoord j)

/-- Increment the count of $\mathtt{A}$-playing anticoordinators of type `i`. -/
def addAnti (x : State P) (i : Fin P.b) (h : x.xAnti i < P.nAnti i) : State P where
  xAnti k := if k = i then x.xAnti i + 1 else x.xAnti k
  xCoord := x.xCoord
  hxAnti k := by
    by_cases hk : k = i
    · subst hk; simp [Nat.succ_le_of_lt h]
    · simp [hk, x.hxAnti k]
  hxCoord := x.hxCoord

/-- Decrement the count of $\mathtt{A}$-playing anticoordinators of type `i`. -/
def subAnti (x : State P) (i : Fin P.b) (h : 0 < x.xAnti i) : State P where
  xAnti k := if k = i then x.xAnti i - 1 else x.xAnti k
  xCoord := x.xCoord
  hxAnti k := by
    by_cases hk : k = i
    · subst hk; simp [Nat.le_trans (Nat.sub_le _ _) (x.hxAnti k)]
    · simp [hk, x.hxAnti k]
  hxCoord := x.hxCoord

/-- Increment the count of $\mathtt{A}$-playing coordinators of type `j`. -/
def addCoord (x : State P) (j : Fin P.b') (h : x.xCoord j < P.nCoord j) : State P where
  xAnti := x.xAnti
  xCoord l := if l = j then x.xCoord j + 1 else x.xCoord l
  hxAnti := x.hxAnti
  hxCoord l := by
    by_cases hl : l = j
    · subst hl; simp [Nat.succ_le_of_lt h]
    · simp [hl, x.hxCoord l]

/-- Decrement the count of $\mathtt{A}$-playing coordinators of type `j`. -/
def subCoord (x : State P) (j : Fin P.b') (h : 0 < x.xCoord j) : State P where
  xAnti := x.xAnti
  xCoord l := if l = j then x.xCoord j - 1 else x.xCoord l
  hxAnti := x.hxAnti
  hxCoord l := by
    by_cases hl : l = j
    · subst hl; simp [Nat.le_trans (Nat.sub_le _ _) (x.hxCoord l)]
    · simp [hl, x.hxCoord l]

@[simp]
theorem addAnti_xAnti_same (x : State P) (i : Fin P.b) (h : x.xAnti i < P.nAnti i) :
    (x.addAnti i h).xAnti i = x.xAnti i + 1 := by
  simp [addAnti]

@[simp]
theorem addAnti_xAnti_ne (x : State P) {i k : Fin P.b} (h : x.xAnti i < P.nAnti i) (hk : k ≠ i) :
    (x.addAnti i h).xAnti k = x.xAnti k := by
  simp [addAnti, hk]

@[simp]
theorem addAnti_xCoord (x : State P) (i : Fin P.b) (h : x.xAnti i < P.nAnti i) :
    (x.addAnti i h).xCoord = x.xCoord :=
  rfl

@[simp]
theorem subAnti_xAnti_same (x : State P) (i : Fin P.b) (h : 0 < x.xAnti i) :
    (x.subAnti i h).xAnti i = x.xAnti i - 1 := by
  simp [subAnti]

@[simp]
theorem subAnti_xAnti_ne (x : State P) {i k : Fin P.b} (h : 0 < x.xAnti i) (hk : k ≠ i) :
    (x.subAnti i h).xAnti k = x.xAnti k := by
  simp [subAnti, hk]

@[simp]
theorem subAnti_xCoord (x : State P) (i : Fin P.b) (h : 0 < x.xAnti i) :
    (x.subAnti i h).xCoord = x.xCoord :=
  rfl

@[simp]
theorem addCoord_xCoord_same (x : State P) (j : Fin P.b') (h : x.xCoord j < P.nCoord j) :
    (x.addCoord j h).xCoord j = x.xCoord j + 1 := by
  simp [addCoord]

@[simp]
theorem addCoord_xCoord_ne (x : State P) {j l : Fin P.b'} (h : x.xCoord j < P.nCoord j)
    (hl : l ≠ j) : (x.addCoord j h).xCoord l = x.xCoord l := by
  simp [addCoord, hl]

@[simp]
theorem addCoord_xAnti (x : State P) (j : Fin P.b') (h : x.xCoord j < P.nCoord j) :
    (x.addCoord j h).xAnti = x.xAnti :=
  rfl

@[simp]
theorem subCoord_xCoord_same (x : State P) (j : Fin P.b') (h : 0 < x.xCoord j) :
    (x.subCoord j h).xCoord j = x.xCoord j - 1 := by
  simp [subCoord]

@[simp]
theorem subCoord_xCoord_ne (x : State P) {j l : Fin P.b'} (h : 0 < x.xCoord j) (hl : l ≠ j) :
    (x.subCoord j h).xCoord l = x.xCoord l := by
  simp [subCoord, hl]

@[simp]
theorem subCoord_xAnti (x : State P) (j : Fin P.b') (h : 0 < x.xCoord j) :
    (x.subCoord j h).xAnti = x.xAnti :=
  rfl

@[simp]
theorem numA_addAnti (x : State P) (i : Fin P.b) (h : x.xAnti i < P.nAnti i) :
    (x.addAnti i h).numA = x.numA + 1 := by
  simp only [numA_def, addAnti]
  have hsum : ∑ k, (if k = i then x.xAnti i + 1 else x.xAnti k) = (∑ k, x.xAnti k) + 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ x.xAnti (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have hrest : ∑ k ∈ Finset.univ.erase i, (if k = i then x.xAnti i + 1 else x.xAnti k) =
        ∑ k ∈ Finset.univ.erase i, x.xAnti k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [Finset.ne_of_mem_erase hk]
    rw [hrest]
    omega
  rw [hsum]
  omega

@[simp]
theorem numA_subAnti (x : State P) (i : Fin P.b) (h : 0 < x.xAnti i) :
    (x.subAnti i h).numA = x.numA - 1 := by
  simp only [numA_def, subAnti]
  have hle : 1 ≤ ∑ k, x.xAnti k :=
    Nat.le_trans h (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
  have hsum : ∑ k, (if k = i then x.xAnti i - 1 else x.xAnti k) = (∑ k, x.xAnti k) - 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ x.xAnti (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have hrest : ∑ k ∈ Finset.univ.erase i, (if k = i then x.xAnti i - 1 else x.xAnti k) =
        ∑ k ∈ Finset.univ.erase i, x.xAnti k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [Finset.ne_of_mem_erase hk]
    rw [hrest]
    omega
  rw [hsum]
  omega

@[simp]
theorem numA_addCoord (x : State P) (j : Fin P.b') (h : x.xCoord j < P.nCoord j) :
    (x.addCoord j h).numA = x.numA + 1 := by
  simp only [numA_def, addCoord]
  have hsum : ∑ l, (if l = j then x.xCoord j + 1 else x.xCoord l) = (∑ l, x.xCoord l) + 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ x.xCoord (Finset.mem_univ j)]
    simp only [↓reduceIte]
    have hrest : ∑ l ∈ Finset.univ.erase j, (if l = j then x.xCoord j + 1 else x.xCoord l) =
        ∑ l ∈ Finset.univ.erase j, x.xCoord l := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      simp [Finset.ne_of_mem_erase hl]
    rw [hrest]
    omega
  rw [hsum]
  omega

@[simp]
theorem numA_subCoord (x : State P) (j : Fin P.b') (h : 0 < x.xCoord j) :
    (x.subCoord j h).numA = x.numA - 1 := by
  simp only [numA_def, subCoord]
  have hle : 1 ≤ ∑ l, x.xCoord l :=
    Nat.le_trans h (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
  have hsum : ∑ l, (if l = j then x.xCoord j - 1 else x.xCoord l) = (∑ l, x.xCoord l) - 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ x.xCoord (Finset.mem_univ j)]
    simp only [↓reduceIte]
    have hrest : ∑ l ∈ Finset.univ.erase j, (if l = j then x.xCoord j - 1 else x.xCoord l) =
        ∑ l ∈ Finset.univ.erase j, x.xCoord l := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      simp [Finset.ne_of_mem_erase hl]
    rw [hrest]
    omega
  rw [hsum]
  omega

end State

/-! ### Asynchronous Best-Response Dynamics and Appendix Lemmas -/

/-- Agent type (anticoordinator `i` or coordinator `j`). -/
inductive AgentKind (P : Population) : Type
  | anti : Fin P.b → AgentKind P
  | coord : Fin P.b' → AgentKind P
  deriving DecidableEq

/-- An active agent chosen for asynchronous updating, specified by its type and current
strategy. -/
structure Activation (P : Population) : Type where
  /-- Type of the active agent. -/
  kind : AgentKind P
  /-- Strategy currently played by the active agent. -/
  cur : Strategy
  deriving DecidableEq

namespace Activation

variable {P : Population}

/-- An activation is valid at state `x` when at least one agent of that type currently plays
`cur`. -/
def IsValid (x : State P) (a : Activation P) : Prop :=
  match a.kind, a.cur with
  | .anti i, .A => 0 < x.xAnti i
  | .anti i, .B => x.xAnti i < P.nAnti i
  | .coord j, .A => 0 < x.xCoord j
  | .coord j, .B => x.xCoord j < P.nCoord j

/-- Number of other $\mathtt{A}$-players seen by the active agent at state `x`. -/
def numOtherA (x : State P) (a : Activation P) : ℕ :=
  match a.cur with
  | .A => x.numA - 1
  | .B => x.numA

/-- Best-response updated strategy of the active agent at state `x` (equations `(eq:coor)` and
`(eq:anti)`). -/
noncomputable def nextStrategy (x : State P) (a : Activation P) : Strategy :=
  match a.kind with
  | .anti i => if (numOtherA x a : ℝ) ≤ P.tauAnti i then .A else .B
  | .coord j => if P.tauCoord j ≤ (numOtherA x a : ℝ) then .A else .B

private lemma ite_strategy_eq_A_iff (p : Prop) [Decidable p] :
    (if p then Strategy.A else Strategy.B) = Strategy.A ↔ p := by
  by_cases h : p <;> simp [h]

theorem nextStrategy_anti_A_iff (x : State P) (i : Fin P.b) (hx : 0 < x.xAnti i) :
    nextStrategy x ⟨.anti i, .A⟩ = .A ↔ (x.numA : ℝ) ≤ P.tauAnti i + 1 := by
  have h1 : 1 ≤ x.numA := by
    rw [State.numA_def]
    have hle := Finset.single_le_sum (f := x.xAnti) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega
  rw [nextStrategy, ite_strategy_eq_A_iff]
  simp only [numOtherA]
  rw [Nat.cast_sub h1, Nat.cast_one]
  constructor <;> intro h <;> linarith

theorem nextStrategy_anti_B_iff (x : State P) (i : Fin P.b) :
    nextStrategy x ⟨.anti i, .B⟩ = .A ↔ (x.numA : ℝ) ≤ P.tauAnti i := by
  rw [nextStrategy, ite_strategy_eq_A_iff]
  simp only [numOtherA]

theorem nextStrategy_coord_A_iff (x : State P) (j : Fin P.b') (hx : 0 < x.xCoord j) :
    nextStrategy x ⟨.coord j, .A⟩ = .A ↔ P.tauCoord j + 1 ≤ (x.numA : ℝ) := by
  have h1 : 1 ≤ x.numA := by
    rw [State.numA_def]
    have hle := Finset.single_le_sum (f := x.xCoord) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    omega
  rw [nextStrategy, ite_strategy_eq_A_iff]
  simp only [numOtherA]
  rw [Nat.cast_sub h1, Nat.cast_one]
  constructor <;> intro h <;> linarith

theorem nextStrategy_coord_B_iff (x : State P) (j : Fin P.b') :
    nextStrategy x ⟨.coord j, .B⟩ = .A ↔ P.tauCoord j ≤ (x.numA : ℝ) := by
  rw [nextStrategy, ite_strategy_eq_A_iff]
  simp only [numOtherA]

end Activation

/-- Appendix Lemma: characterization of best-response updates in
terms of $A(\mathbf{x})$ and type tempers. -/
theorem lem_updateRule {P : Population} (x : State P) :
    (∀ i, 0 < x.xAnti i →
      (Activation.nextStrategy x ⟨.anti i, .A⟩ = .A ↔ (x.numA : ℝ) ≤ P.tauAnti i + 1) ∧
      (Activation.nextStrategy x ⟨.anti i, .A⟩ = .B ↔ P.tauAnti i + 1 < (x.numA : ℝ))) ∧
    (∀ i,
      (Activation.nextStrategy x ⟨.anti i, .B⟩ = .B ↔ P.tauAnti i < (x.numA : ℝ)) ∧
      (Activation.nextStrategy x ⟨.anti i, .B⟩ = .A ↔ (x.numA : ℝ) ≤ P.tauAnti i)) ∧
    (∀ j, 0 < x.xCoord j →
      (Activation.nextStrategy x ⟨.coord j, .A⟩ = .A ↔ P.tauCoord j + 1 ≤ (x.numA : ℝ)) ∧
      (Activation.nextStrategy x ⟨.coord j, .A⟩ = .B ↔ (x.numA : ℝ) < P.tauCoord j + 1)) ∧
    (∀ j,
      (Activation.nextStrategy x ⟨.coord j, .B⟩ = .A ↔ P.tauCoord j ≤ (x.numA : ℝ)) ∧
      (Activation.nextStrategy x ⟨.coord j, .B⟩ = .B ↔ (x.numA : ℝ) < P.tauCoord j)) := by
  refine ⟨fun i hi ↦ ?_, fun i ↦ ?_, fun j hj ↦ ?_, fun j ↦ ?_⟩
  · have hA := Activation.nextStrategy_anti_A_iff x i hi
    refine ⟨hA, ?_⟩
    cases h : Activation.nextStrategy x ⟨.anti i, .A⟩
    · simp only [reduceCtorEq, false_iff, not_lt]
      exact hA.mp h
    · simp only [true_iff]
      by_contra hle
      rw [not_lt] at hle
      have h1 := hA.mpr hle
      rw [h] at h1
      cases h1
  · have hA := Activation.nextStrategy_anti_B_iff x i
    refine ⟨?_, hA⟩
    cases h : Activation.nextStrategy x ⟨.anti i, .B⟩
    · simp only [reduceCtorEq, false_iff, not_lt]
      exact hA.mp h
    · simp only [true_iff]
      by_contra hle
      rw [not_lt] at hle
      have h1 := hA.mpr hle
      rw [h] at h1
      cases h1
  · have hA := Activation.nextStrategy_coord_A_iff x j hj
    refine ⟨hA, ?_⟩
    cases h : Activation.nextStrategy x ⟨.coord j, .A⟩
    · simp only [reduceCtorEq, false_iff, not_lt]
      exact hA.mp h
    · simp only [true_iff]
      by_contra hle
      rw [not_lt] at hle
      have h1 := hA.mpr hle
      rw [h] at h1
      cases h1
  · have hA := Activation.nextStrategy_coord_B_iff x j
    refine ⟨hA, ?_⟩
    cases h : Activation.nextStrategy x ⟨.coord j, .B⟩
    · simp only [reduceCtorEq, false_iff, not_lt]
      exact hA.mp h
    · simp only [true_iff]
      by_contra hle
      rw [not_lt] at hle
      have h1 := hA.mpr hle
      rw [h] at h1
      cases h1

/-- Appendix Lemma: strategy-independent sufficient threshold
conditions for an active agent to choose $\mathtt{A}$ or $\mathtt{B}$. -/
theorem lem_updateRule2 {P : Population} (x : State P) :
    (∀ i (a : Activation P), a.kind = .anti i → a.IsValid x →
      ((x.numA : ℝ) ≤ P.tauAnti i → a.nextStrategy x = .A) ∧
      (P.tauAnti i + 1 < (x.numA : ℝ) → a.nextStrategy x = .B)) ∧
    (∀ j (a : Activation P), a.kind = .coord j → a.IsValid x →
      (P.tauCoord j + 1 ≤ (x.numA : ℝ) → a.nextStrategy x = .A) ∧
      ((x.numA : ℝ) < P.tauCoord j → a.nextStrategy x = .B)) := by
  refine ⟨fun i ⟨k, c⟩ hk hv ↦ ?_, fun j ⟨k, c⟩ hk hv ↦ ?_⟩
  · subst hk
    cases c
    · have hi : 0 < x.xAnti i := hv
      have h := (lem_updateRule x).1 i hi
      exact ⟨fun hle ↦ h.1.mpr (by linarith), fun hgt ↦ h.2.mpr hgt⟩
    · have h := (lem_updateRule x).2.1 i
      exact ⟨fun hle ↦ h.2.mpr hle, fun hgt ↦ h.1.mpr (by linarith)⟩
  · subst hk
    cases c
    · have hj : 0 < x.xCoord j := hv
      have h := (lem_updateRule x).2.2.1 j hj
      exact ⟨fun hle ↦ h.1.mpr hle, fun hlt ↦ h.2.mpr (by linarith)⟩
    · have h := (lem_updateRule x).2.2.2 j
      exact ⟨fun hle ↦ h.1.mpr (by linarith), fun hlt ↦ h.2.mpr hlt⟩

/-- Resulting state after one valid asynchronous activation step. -/
noncomputable def step {P : Population} (x : State P) (a : Activation P) (ha : a.IsValid x) :
    State P :=
  match hk : a.kind, hc : a.cur with
  | .anti i, .A =>
    if a.nextStrategy x = .B then
      x.subAnti i (by simpa [Activation.IsValid, hk, hc] using ha)
    else x
  | .anti i, .B =>
    if a.nextStrategy x = .A then
      x.addAnti i (by simpa [Activation.IsValid, hk, hc] using ha)
    else x
  | .coord j, .A =>
    if a.nextStrategy x = .B then
      x.subCoord j (by simpa [Activation.IsValid, hk, hc] using ha)
    else x
  | .coord j, .B =>
    if a.nextStrategy x = .A then
      x.addCoord j (by simpa [Activation.IsValid, hk, hc] using ha)
    else x

/-- One-step transition relation under asynchronous population dynamics. -/
def IsStep {P : Population} (x y : State P) : Prop :=
  ∃ (a : Activation P) (ha : a.IsValid x), step x a ha = y

/-- From every state `x`, there is at least one valid asynchronous step. -/
theorem exists_isStep {P : Population} (x : State P) : ∃ y, IsStep x y := by
  let i0 : Fin P.b := ⟨0, P.hb⟩
  by_cases h0 : 0 < x.xAnti i0
  · exact ⟨_, ⟨⟨.anti i0, .A⟩, h0, rfl⟩⟩
  · have hlt : x.xAnti i0 < P.nAnti i0 := by
      have hp := P.hnAnti i0
      omega
    exact ⟨_, ⟨⟨.anti i0, .B⟩, hlt, rfl⟩⟩

/-- An asynchronous solution trajectory `traj : ℕ → State P`. -/
def IsTrajectory {P : Population} (traj : ℕ → State P) : Prop :=
  ∀ t, IsStep (traj t) (traj (t + 1))

/-- A set $\mathcal{O} \subseteq \mathcal{X}$ is positively invariant if it is closed under all
asynchronous steps. -/
def IsPosInvariant {P : Population} (O : Set (State P)) : Prop :=
  ∀ ⦃x y⦄, x ∈ O → IsStep x y → y ∈ O

/-- Equivalently, `O` is positively invariant iff every trajectory starting in `O` stays in
`O`. -/
theorem isPosInvariant_iff_trajectory {P : Population} (O : Set (State P)) :
    IsPosInvariant O ↔ ∀ traj, IsTrajectory traj → traj 0 ∈ O → ∀ t, traj t ∈ O := by
  constructor
  · intro hO traj htraj h0 t
    induction t with
    | zero => exact h0
    | succ t ih => exact hO ih (htraj t)
  · intro h x y hx hxy
    classical
    have hex : ∀ z : State P, { w : State P // IsStep z w } := fun z ↦
      ⟨Classical.choose (exists_isStep z), Classical.choose_spec (exists_isStep z)⟩
    let tail : ℕ → State P := Nat.rec y (fun _ cur ↦ (hex cur).1)
    let traj : ℕ → State P := fun t ↦ match t with | 0 => x | k + 1 => tail k
    have htraj : IsTrajectory traj := by
      intro t
      cases t with
      | zero => exact hxy
      | succ k => exact (hex (tail k)).2
    exact h traj htraj hx 1

/-- A positively invariant set is minimal if it is nonempty and admits no nonempty proper
positively invariant subset. -/
def IsMinimalPosInvariant {P : Population} (O : Set (State P)) : Prop :=
  O.Nonempty ∧ IsPosInvariant O ∧ ∀ U ⊆ O, U.Nonempty → IsPosInvariant U → U = O

/-- An equilibrium state under the asynchronous dynamics. -/
def IsEquilibrium {P : Population} (x : State P) : Prop :=
  ∀ y, IsStep x y → y = x

theorem step_numA_diff_le_one {P : Population} (x : State P) (a : Activation P)
    (ha : a.IsValid x) :
    ((step x a ha).numA : ℤ) - (x.numA : ℤ) ∈ ({-1, 0, 1} : Set ℤ) := by
  rcases a with ⟨k, c⟩
  cases k with
  | anti i =>
    cases c
    · simp only [step]
      split_ifs
      · simp only [State.numA_subAnti]
        have h1 : 1 ≤ x.numA := by
          rw [State.numA_def]
          have hle := Finset.single_le_sum (f := x.xAnti) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ i)
          have ha' : 0 < x.xAnti i := ha
          omega
        left
        have : (((x.numA - 1 : ℕ) : ℤ) - (x.numA : ℤ)) = -1 := by omega
        exact this
      · right; left; omega
    · simp only [step]
      split_ifs
      · simp only [State.numA_addAnti, Set.mem_insert_iff, Set.mem_singleton_iff]
        right; right; push_cast; ring
      · right; left; omega
  | coord j =>
    cases c
    · simp only [step]
      split_ifs
      · simp only [State.numA_subCoord]
        have h1 : 1 ≤ x.numA := by
          rw [State.numA_def]
          have hle := Finset.single_le_sum (f := x.xCoord) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ j)
          have ha' : 0 < x.xCoord j := ha
          omega
        left
        have : (((x.numA - 1 : ℕ) : ℤ) - (x.numA : ℤ)) = -1 := by omega
        exact this
      · right; left; omega
    · simp only [step]
      split_ifs
      · simp only [State.numA_addCoord, Set.mem_insert_iff, Set.mem_singleton_iff]
        right; right; push_cast; ring
      · right; left; omega

theorem isStep_numA_le {P : Population} {x y : State P} (h : IsStep x y) :
    y.numA ≤ x.numA + 1 ∧ x.numA ≤ y.numA + 1 := by
  rcases h with ⟨a, ha, rfl⟩
  have hd := step_numA_diff_le_one x a ha
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
  rcases hd with h1 | h0 | h2 <;> omega

/-- Discrete intermediate value property for $A(\mathbf{x}(t))$ along a trajectory. -/
theorem exists_numA_eq_between_of_trajectory {P : Population} {traj : ℕ → State P}
    (htraj : IsTrajectory traj) {s t : ℕ} (hst : s ≤ t) {k : ℕ}
    (hs : (traj s).numA ≤ k) (ht : k ≤ (traj t).numA) :
    ∃ m, s ≤ m ∧ m ≤ t ∧ (traj m).numA = k := by
  induction t with
  | zero =>
    have h0 : s = 0 := by omega
    refine ⟨0, by omega, le_rfl, ?_⟩
    rw [h0] at hs
    omega
  | succ t ih =>
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact ⟨t + 1, le_rfl, le_rfl, by omega⟩
    · by_cases hk : k ≤ (traj t).numA
      · obtain ⟨m, hm1, hm2, hmk⟩ := ih (by omega) hk
        exact ⟨m, hm1, by omega, hmk⟩
      · have hstep := isStep_numA_le (htraj t)
        have heq : (traj (t + 1)).numA = k := by omega
        exact ⟨t + 1, by omega, le_rfl, heq⟩

/-! ### Benchmark Quadruples, $\mathcal{X}_{p,q,q',p'}$, Conditions ($\mathfrak{L}$),
($\mathfrak{R}$), and $\mathcal{I}_{p,q,q',p'}$ -/

/-- Valid benchmark quadruple $(p, q, q', p') \in \Omega$. -/
def IsQuadruple (P : Population) (p q q' p' : ℕ) : Prop :=
  p ≤ P.b ∧ p < q ∧ q ≤ P.b + 1 ∧ p' ≤ P.b' ∧ p' < q' ∧ q' ≤ P.b' + 1

/-- The benchmark-restricted state set $\mathcal{X}_{p,q,q',p'}$. -/
def XSet (P : Population) (p q q' p' : ℕ) : Set (State P) :=
  { x | (∀ i : Fin P.b, i.val < p → x.xAnti i = P.nAnti i) ∧
        (∀ i : Fin P.b, q ≤ i.val + 1 → x.xAnti i = 0) ∧
        (∀ j : Fin P.b', j.val < p' → x.xCoord j = P.nCoord j) ∧
        (∀ j : Fin P.b', q' ≤ j.val + 1 → x.xCoord j = 0) }

/-- Sum of $x_k$ for 1-based $a \le k \le b$ (i.e. 0-based `a ≤ i.val + 1 ∧ i.val + 1 ≤ b`). -/
def sumXAntiIcc {P : Population} (x : State P) (a b : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin P.b ↦ a ≤ i.val + 1 ∧ i.val + 1 ≤ b),
    x.xAnti i

/-- Condition $(\mathfrak{L})$ at 1-based wandering index `i` (eq. `\eqref{L}`). -/
def condL (P : Population) (p q p' : ℕ) (x : State P) (i : ℕ) : Prop :=
  ((P.sumNCoordLt p' + P.sumNAntiLt p + sumXAntiIcc x i (q - 1) : ℕ) : ℤ) ≤
    ⌊P.tauAntiExt i⌋ + 1

/-- Condition $(\mathfrak{R})$ at 1-based wandering index `i` (eq. `\eqref{R}`). -/
def condR (P : Population) (p q q' : ℕ) (x : State P) (i : ℕ) : Prop :=
  ⌊P.tauAntiExt i⌋ + 1 ≤
    ((P.sumNCoordLt (q' - 1) + P.sumNAntiLt p +
      sumXAntiIcc x (p + 1) i + P.sumNAntiIcc (i + 1) (q - 1) : ℕ) : ℤ)

/-- The set $\mathcal{I}_{p,q,q',p'}$ (Section 3). -/
def ISet (P : Population) (p q q' p' : ℕ) : Set (State P) :=
  { x ∈ XSet P p q q' p' |
    ∀ i : ℕ, p + 1 ≤ i → i ≤ q - 1 → condL P p q p' x i ∧ condR P p q q' x i }

theorem mem_ISet_iff (P : Population) (p q q' p' : ℕ) (x : State P) :
    x ∈ ISet P p q q' p' ↔
      x ∈ XSet P p q q' p' ∧
        ∀ i : ℕ, p + 1 ≤ i → i ≤ q - 1 → condL P p q p' x i ∧ condR P p q q' x i :=
  Iff.rfl

/-! ### Extremal State Benchmarks
$x^{\mathtt{a}}, x^{\mathtt{b}}, x^{\mathtt{c}}, x^{\mathtt{d}}$ -/

/-- Greatest $\mathtt{A}$-fixed anticoordinating benchmark $x^{\mathtt{a}} \in \{0,\dots,b\}$. -/
noncomputable def benchA {P : Population} (x : State P) : ℕ := by
  classical
  exact ((Finset.range (P.b + 1)).filter
    (fun p ↦ ∀ i : Fin P.b, i.val < p → x.xAnti i = P.nAnti i)).sup id

/-- Least $\mathtt{B}$-fixed anticoordinating benchmark
$x^{\mathtt{b}} \in \{x^{\mathtt{a}}+1,\dots,b+1\}$. -/
noncomputable def benchB {P : Population} (x : State P) : ℕ := by
  classical
  exact Nat.find (⟨P.b + 1, by
    refine ⟨by omega, Nat.le_refl _, fun i hi ↦ ?_⟩
    exfalso; have := i.isLt; omega⟩ :
    ∃ q, 1 ≤ q ∧ q ≤ P.b + 1 ∧
      (∀ i : Fin P.b, q ≤ i.val + 1 → x.xAnti i = 0))

/-- Greatest $\mathtt{A}$-fixed coordinating benchmark $x^{\mathtt{d}} \in \{0,\dots,b'\}$. -/
noncomputable def benchD {P : Population} (x : State P) : ℕ := by
  classical
  exact ((Finset.range (P.b' + 1)).filter
    (fun p' ↦ ∀ j : Fin P.b', j.val < p' → x.xCoord j = P.nCoord j)).sup id

/-- Least $\mathtt{B}$-fixed coordinating benchmark
$x^{\mathtt{c}} \in \{x^{\mathtt{d}}+1,\dots,b'+1\}$. -/
noncomputable def benchC {P : Population} (x : State P) : ℕ := by
  classical
  exact Nat.find (⟨P.b' + 1, by
    refine ⟨by omega, Nat.le_refl _, fun j hj ↦ ?_⟩
    exfalso; have := j.isLt; omega⟩ :
    ∃ q', 1 ≤ q' ∧ q' ≤ P.b' + 1 ∧
      (∀ j : Fin P.b', q' ≤ j.val + 1 → x.xCoord j = 0))

theorem benchA_le {P : Population} (x : State P) : benchA x ≤ P.b := by
  classical
  rw [benchA, Finset.sup_le_iff]
  intro q hq
  simp only [Finset.mem_filter, Finset.mem_range] at hq
  exact Nat.lt_succ_iff.mp hq.1

theorem benchA_spec {P : Population} (x : State P) :
    ∀ i : Fin P.b, i.val < benchA x → x.xAnti i = P.nAnti i := by
  classical
  intro i hi
  let S := (Finset.range (P.b + 1)).filter
    (fun q ↦ ∀ k : Fin P.b, k.val < q → x.xAnti k = P.nAnti k)
  have hne : S.Nonempty := ⟨0, by simp [S]⟩
  obtain ⟨m, hmS, hmeq⟩ := Finset.exists_mem_eq_sup S hne id
  have hm_eq : m = benchA x := hmeq.symm
  subst hm_eq
  exact (Finset.mem_filter.mp hmS).2 i hi

theorem le_benchA_iff {P : Population} (x : State P) {p : ℕ} (hp : p ≤ P.b) :
    p ≤ benchA x ↔ ∀ i : Fin P.b, i.val < p → x.xAnti i = P.nAnti i := by
  classical
  constructor
  · intro hle i hi
    exact benchA_spec x i (lt_of_lt_of_le hi hle)
  · intro h
    rw [benchA]
    have hmem : p ∈ (Finset.range (P.b + 1)).filter
        (fun q ↦ ∀ i : Fin P.b, i.val < q → x.xAnti i = P.nAnti i) := by
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le hp, h⟩
    exact Finset.le_sup (f := id) hmem

theorem benchB_spec {P : Population} (x : State P) :
    benchA x + 1 ≤ benchB x ∧ benchB x ≤ P.b + 1 ∧
      ∀ i : Fin P.b, benchB x ≤ i.val + 1 → x.xAnti i = 0 := by
  classical
  have hspec := Nat.find_spec (⟨P.b + 1, by
    refine ⟨by omega, Nat.le_refl _, fun i hi ↦ ?_⟩
    exfalso; have := i.isLt; omega⟩ :
    ∃ q, 1 ≤ q ∧ q ≤ P.b + 1 ∧ (∀ i : Fin P.b, q ≤ i.val + 1 → x.xAnti i = 0))
  change 1 ≤ benchB x ∧ benchB x ≤ P.b + 1 ∧
    ∀ i : Fin P.b, benchB x ≤ i.val + 1 → x.xAnti i = 0 at hspec
  have hge : 1 ≤ benchB x := hspec.1
  have hle : benchB x ≤ P.b + 1 := hspec.2.1
  have hzero : ∀ i : Fin P.b, benchB x ≤ i.val + 1 → x.xAnti i = 0 := hspec.2.2
  have ha_lt : benchA x < benchB x := by
    by_contra hnot
    rw [not_lt] at hnot
    have hba := benchA_le x
    have hsub_lt : benchB x - 1 < P.b := by omega
    let i : Fin P.b := ⟨benchB x - 1, hsub_lt⟩
    have hi1 : x.xAnti i = P.nAnti i := benchA_spec x i (by dsimp [i]; omega)
    have hi0 : x.xAnti i = 0 := hzero i (by dsimp [i]; omega)
    have hpos := P.hnAnti i
    omega
  exact ⟨ha_lt, hle, hzero⟩

theorem benchB_le_iff {P : Population} (x : State P) {q : ℕ}
    (hq1 : 1 ≤ q) (hq2 : q ≤ P.b + 1) :
    benchB x ≤ q ↔ ∀ i : Fin P.b, q ≤ i.val + 1 → x.xAnti i = 0 := by
  classical
  constructor
  · intro hle i hi
    exact (benchB_spec x).2.2 i (le_trans hle hi)
  · intro h
    exact Nat.find_le ⟨hq1, hq2, h⟩

theorem benchD_le {P : Population} (x : State P) : benchD x ≤ P.b' := by
  classical
  rw [benchD, Finset.sup_le_iff]
  intro q' hq'
  simp only [Finset.mem_filter, Finset.mem_range] at hq'
  exact Nat.lt_succ_iff.mp hq'.1

theorem benchD_spec {P : Population} (x : State P) :
    ∀ j : Fin P.b', j.val < benchD x → x.xCoord j = P.nCoord j := by
  classical
  intro j hj
  let S := (Finset.range (P.b' + 1)).filter
    (fun q' ↦ ∀ l : Fin P.b', l.val < q' → x.xCoord l = P.nCoord l)
  have hne : S.Nonempty := ⟨0, by simp [S]⟩
  obtain ⟨m, hmS, hmeq⟩ := Finset.exists_mem_eq_sup S hne id
  have hm_eq : m = benchD x := hmeq.symm
  subst hm_eq
  exact (Finset.mem_filter.mp hmS).2 j hj

theorem le_benchD_iff {P : Population} (x : State P) {p' : ℕ} (hp' : p' ≤ P.b') :
    p' ≤ benchD x ↔ ∀ j : Fin P.b', j.val < p' → x.xCoord j = P.nCoord j := by
  classical
  constructor
  · intro hle j hj
    exact benchD_spec x j (lt_of_lt_of_le hj hle)
  · intro h
    rw [benchD]
    have hmem : p' ∈ (Finset.range (P.b' + 1)).filter
        (fun q' ↦ ∀ j : Fin P.b', j.val < q' → x.xCoord j = P.nCoord j) := by
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le hp', h⟩
    exact Finset.le_sup (f := id) hmem

theorem benchC_spec {P : Population} (x : State P) :
    benchD x + 1 ≤ benchC x ∧ benchC x ≤ P.b' + 1 ∧
      ∀ j : Fin P.b', benchC x ≤ j.val + 1 → x.xCoord j = 0 := by
  classical
  have hspec := Nat.find_spec (⟨P.b' + 1, by
    refine ⟨by omega, Nat.le_refl _, fun j hj ↦ ?_⟩
    exfalso; have := j.isLt; omega⟩ :
    ∃ q', 1 ≤ q' ∧ q' ≤ P.b' + 1 ∧ (∀ j : Fin P.b', q' ≤ j.val + 1 → x.xCoord j = 0))
  change 1 ≤ benchC x ∧ benchC x ≤ P.b' + 1 ∧
    ∀ j : Fin P.b', benchC x ≤ j.val + 1 → x.xCoord j = 0 at hspec
  have hge : 1 ≤ benchC x := hspec.1
  have hle : benchC x ≤ P.b' + 1 := hspec.2.1
  have hzero : ∀ j : Fin P.b', benchC x ≤ j.val + 1 → x.xCoord j = 0 := hspec.2.2
  have hd_lt : benchD x < benchC x := by
    by_contra hnot
    rw [not_lt] at hnot
    have hdb := benchD_le x
    have hsub_lt : benchC x - 1 < P.b' := by omega
    let j : Fin P.b' := ⟨benchC x - 1, hsub_lt⟩
    have hj1 : x.xCoord j = P.nCoord j := benchD_spec x j (by dsimp [j]; omega)
    have hj0 : x.xCoord j = 0 := hzero j (by dsimp [j]; omega)
    have hpos := P.hnCoord j
    omega
  exact ⟨hd_lt, hle, hzero⟩

theorem benchC_le_iff {P : Population} (x : State P) {q' : ℕ}
    (hq1 : 1 ≤ q') (hq2 : q' ≤ P.b' + 1) :
    benchC x ≤ q' ↔ ∀ j : Fin P.b', q' ≤ j.val + 1 → x.xCoord j = 0 := by
  classical
  constructor
  · intro hle j hj
    exact (benchC_spec x).2.2 j (le_trans hle hj)
  · intro h
    exact Nat.find_le ⟨hq1, hq2, h⟩

theorem bench_isQuadruple {P : Population} (x : State P) :
    IsQuadruple P (benchA x) (benchB x) (benchC x) (benchD x) := by
  have hb := benchB_spec x
  have hc := benchC_spec x
  exact ⟨benchA_le x, by omega, hb.2.1, benchD_le x, by omega, hc.2.1⟩

theorem mem_XSet_bench {P : Population} (x : State P) :
    x ∈ XSet P (benchA x) (benchB x) (benchC x) (benchD x) :=
  ⟨benchA_spec x, (benchB_spec x).2.2, benchD_spec x, (benchC_spec x).2.2⟩

theorem mem_XSet_iff_bench {P : Population} (x : State P) {p q q' p' : ℕ}
    (hquad : IsQuadruple P p q q' p') :
    x ∈ XSet P p q q' p' ↔
      p ≤ benchA x ∧ benchB x ≤ q ∧ benchC x ≤ q' ∧ p' ≤ benchD x := by
  rcases hquad with ⟨hp, hpq, hq, hp', hp'q', hq'⟩
  have hq1 : 1 ≤ q := by omega
  have hq'1 : 1 ≤ q' := by omega
  constructor
  · intro hx
    rcases hx with ⟨h1, h2, h3, h4⟩
    have hpa : p ≤ benchA x := (le_benchA_iff x hp).mpr h1
    have hpd : p' ≤ benchD x := (le_benchD_iff x hp').mpr h3
    have hqb : benchB x ≤ q := (benchB_le_iff x hq1 hq).mpr h2
    have hqc : benchC x ≤ q' := (benchC_le_iff x hq'1 hq').mpr h4
    exact ⟨hpa, hqb, hqc, hpd⟩
  · rintro ⟨hpa, hqb, hqc, hpd⟩
    refine ⟨(le_benchA_iff x hp).mp hpa, (benchB_le_iff x hq1 hq).mp hqb,
      (le_benchD_iff x hp').mp hpd, (benchC_le_iff x hq'1 hq').mp hqc⟩

theorem bench_argmin {P : Population} (x : State P) {p q q' p' : ℕ}
    (hquad : IsQuadruple P p q q' p') (hx : x ∈ XSet P p q q' p') :
    (benchB x : ℤ) + benchC x - benchA x - benchD x ≤ (q : ℤ) + q' - p - p' := by
  have h := (mem_XSet_iff_bench x hquad).mp hx
  omega

end Papers.arxiv_2202_00223
