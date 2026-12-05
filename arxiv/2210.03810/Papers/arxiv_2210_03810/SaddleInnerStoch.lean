module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Kuruzov, Mohammad Alkousa, Fedor
   Stonyakin, Alexander Gasnikov, "Gradient-Type Methods For Decentralized Optimization Problems
   With Polyak-{\L}ojasiewicz Condition Over Time-Varying Networks", arXiv:2210.03810 (v2),
   https://arxiv.org/abs/2210.03810. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_03810.Consensus
public import Papers.arxiv_2210_03810.Defs
public import Papers.arxiv_2210_03810.MinimizationDet
public import Papers.arxiv_2210_03810.Oracles
public import Papers.arxiv_2210_03810.SaddleNoise
public import Papers.arxiv_2210_03810.SaddlePointDet

/-!
# Stochastic Decentralized MGDA Recurrence, Joint Independence, and `L²` Regularity

Formalizes the stochastic Multi-step Gradient Descent Ascent (MGDA) recurrence with multi-round
consensus (`mgdaInnerStoch`, `mgdaIterStoch`, `mgdaFinalDualStoch`), joint outer/inner noise-stream
indexing (`mgdaJointNoise`), measurability, stepwise independence (`indepFun_mgdaInnerStoch_at`,
`indepFun_mgdaOuterStoch`), and `L²` moment regularity (`memLp_mgdaInnerStoch`,
`memLp_mgdaIterStoch`, `memLp_mgdaFinalDualStoch`) under standard Lean axioms
(`arXiv:2210.03810v2`).

## Main declarations

* **Stochastic MGDA recurrence**: `mgdaInnerStoch`, `mgdaInnerStochPreStep`, `mgdaIterStoch`,
  `mgdaOuterStochPreStep`, `mgdaFinalDualStoch`, `mgdaInnerJointNoise`, `mgdaJointNoise`.
* **Measurability, independence, and `L²` moments**: `measurable_mgdaInnerStoch`,
  `indepFun_mgdaInnerStoch`, `memLp_mgdaInnerStoch`, `measurable_mgdaIterStoch`,
  `indepFun_mgdaInnerStoch_at`, `indepFun_mgdaOuterStoch`, `memLp_mgdaIterStoch`,
  `measurable_mgdaFinalDualStoch`, `memLp_mgdaFinalDualStoch`.

## Source correspondence

Read against `main.tex` (`arXiv:2210.03810v2`, §4):
* Algorithm 3 (`\label{alg:base_alg_sp}`): stochastic variant `mgdaInnerStoch`,
  `mgdaIterStoch`, `mgdaFinalDualStoch`, together with `mgdaJointNoise` encoding mutual
  independence across inner and outer oracle draws.
-/

public section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators Matrix RealInnerProductSpace

namespace Papers.arxiv_2210_03810

/-! ### 1. Stochastic MGDA Recurrence and Joint Noise Indexing -/

section StochMGDAAlgorithm

section InnerStepDefs
variable {n : ℕ} {Ex Ey Ξy Ω : Type*}
  [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey]

/-- Stochastic inner gradient ascent loop of MGDA starting from random outer state `X` and initial
dual state `Y₀` at global communication time `t₀`. -/
def mgdaInnerStoch (W : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (gyTil : NetSpace n Ex → NetSpace n Ey → Ξy → NetSpace n Ey)
    (γy : ℝ) (Ty : ℕ → ℕ) (t₀ : ℕ) (X : Ω → NetSpace n Ex) (Y₀ : Ω → NetSpace n Ey)
    (ξy : ℕ → Ω → Ξy) : ℕ → Ω → NetSpace n Ey
  | 0, ω => Y₀ ω
  | j + 1, ω =>
      let Yj := mgdaInnerStoch W gyTil γy Ty t₀ X Y₀ ξy j ω
      consensusRun W (t₀ + commClock Ty j) (Ty j) (Yj + γy • gyTil (X ω) Yj (ξy j ω))

@[simp, grind =] theorem mgdaInnerStoch_zero (W : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (gyTil : NetSpace n Ex → NetSpace n Ey → Ξy → NetSpace n Ey) (γy : ℝ) (Ty : ℕ → ℕ)
    (t₀ : ℕ) (X : Ω → NetSpace n Ex) (Y₀ : Ω → NetSpace n Ey) (ξy : ℕ → Ω → Ξy) (ω : Ω) :
    mgdaInnerStoch W gyTil γy Ty t₀ X Y₀ ξy 0 ω = Y₀ ω := by rfl

@[simp, grind =] theorem mgdaInnerStoch_succ (W : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (gyTil : NetSpace n Ex → NetSpace n Ey → Ξy → NetSpace n Ey) (γy : ℝ) (Ty : ℕ → ℕ)
    (t₀ : ℕ) (X : Ω → NetSpace n Ex) (Y₀ : Ω → NetSpace n Ey) (ξy : ℕ → Ω → Ξy)
    (j : ℕ) (ω : Ω) :
    mgdaInnerStoch W gyTil γy Ty t₀ X Y₀ ξy (j + 1) ω =
      consensusRun W (t₀ + commClock Ty j) (Ty j)
        (mgdaInnerStoch W gyTil γy Ty t₀ X Y₀ ξy j ω +
          γy • gyTil (X ω) (mgdaInnerStoch W gyTil γy Ty t₀ X Y₀ ξy j ω) (ξy j ω)) := by rfl

/-- Defining recurrence characterization of `mgdaInnerStoch`. -/
theorem mgdaInnerStoch_def (W : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (gyTil : NetSpace n Ex → NetSpace n Ey → Ξy → NetSpace n Ey) (γy : ℝ) (Ty : ℕ → ℕ)
    (t₀ : ℕ) (X : Ω → NetSpace n Ex) (Y₀ : Ω → NetSpace n Ey) (ξy : ℕ → Ω → Ξy)
    (j : ℕ) (ω : Ω) :
    mgdaInnerStoch W gyTil γy Ty t₀ X Y₀ ξy j ω = Nat.casesOn j (Y₀ ω) (fun m ↦
      consensusRun W (t₀ + commClock Ty m) (Ty m)
        (mgdaInnerStoch W gyTil γy Ty t₀ X Y₀ ξy m ω +
          γy • gyTil (X ω) (mgdaInnerStoch W gyTil γy Ty t₀ X Y₀ ξy m ω) (ξy m ω))) := by
  cases j <;> rfl

/-- Pre-consensus stochastic inner ascent step for `mgdaInnerStoch`. -/
def mgdaInnerStochPreStep (W : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (gyTil : NetSpace n Ex → NetSpace n Ey → Ξy → NetSpace n Ey)
    (γy : ℝ) (Ty : ℕ → ℕ) (t₀ : ℕ) (X : Ω → NetSpace n Ex) (Y₀ : Ω → NetSpace n Ey)
    (ξy : ℕ → Ω → Ξy) (j : ℕ) (ω : Ω) : NetSpace n Ey :=
  let Yj := mgdaInnerStoch W gyTil γy Ty t₀ X Y₀ ξy j ω
  Yj + γy • gyTil (X ω) Yj (ξy j ω)

/-- Defining formula for `mgdaInnerStochPreStep`. -/
theorem mgdaInnerStochPreStep_def (W : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (gyTil : NetSpace n Ex → NetSpace n Ey → Ξy → NetSpace n Ey) (γy : ℝ) (Ty : ℕ → ℕ)
    (t₀ : ℕ) (X : Ω → NetSpace n Ex) (Y₀ : Ω → NetSpace n Ey) (ξy : ℕ → Ω → Ξy) :
    mgdaInnerStochPreStep W gyTil γy Ty t₀ X Y₀ ξy = fun j ω ↦
      mgdaInnerStoch W gyTil γy Ty t₀ X Y₀ ξy j ω +
        γy • gyTil (X ω) (mgdaInnerStoch W gyTil γy Ty t₀ X Y₀ ξy j ω) (ξy j ω) := by rfl

@[simp, grind =] theorem mgdaInnerStochPreStep_apply (W : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (gyTil : NetSpace n Ex → NetSpace n Ey → Ξy → NetSpace n Ey) (γy : ℝ) (Ty : ℕ → ℕ)
    (t₀ : ℕ) (X : Ω → NetSpace n Ex) (Y₀ : Ω → NetSpace n Ey) (ξy : ℕ → Ω → Ξy)
    (j : ℕ) (ω : Ω) :
    mgdaInnerStochPreStep W gyTil γy Ty t₀ X Y₀ ξy j ω =
      mgdaInnerStoch W gyTil γy Ty t₀ X Y₀ ξy j ω +
        γy • gyTil (X ω) (mgdaInnerStoch W gyTil γy Ty t₀ X Y₀ ξy j ω) (ξy j ω) := by rfl

/-- Inner recurrence expressed via `mgdaInnerStochPreStep`. -/
theorem mgdaInnerStoch_preStep (W : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (gyTil : NetSpace n Ex → NetSpace n Ey → Ξy → NetSpace n Ey) (γy : ℝ) (Ty : ℕ → ℕ)
    (t₀ : ℕ) (X : Ω → NetSpace n Ex) (Y₀ : Ω → NetSpace n Ey) (ξy : ℕ → Ω → Ξy)
    (j : ℕ) (ω : Ω) :
    mgdaInnerStoch W gyTil γy Ty t₀ X Y₀ ξy (j + 1) ω =
      consensusRun W (t₀ + commClock Ty j) (Ty j)
        (mgdaInnerStochPreStep W gyTil γy Ty t₀ X Y₀ ξy j ω) := by rfl

/-- Under `∀ t, 1 ᵥ* W t = 1`, `netAvg` of `mgdaInnerStoch` advances by the averaged ascent
step. -/
theorem netAvg_mgdaInnerStoch_succ {W : ℕ → Matrix (Fin n) (Fin n) ℝ} (hcol : ∀ t, 1 ᵥ* W t = 1)
    (gyTil : NetSpace n Ex → NetSpace n Ey → Ξy → NetSpace n Ey) (γy : ℝ) (Ty : ℕ → ℕ)
    (t₀ : ℕ) (X : Ω → NetSpace n Ex) (Y₀ : Ω → NetSpace n Ey) (ξy : ℕ → Ω → Ξy)
    (j : ℕ) (ω : Ω) :
    netAvg (mgdaInnerStoch W gyTil γy Ty t₀ X Y₀ ξy (j + 1) ω) =
      netAvg (mgdaInnerStoch W gyTil γy Ty t₀ X Y₀ ξy j ω) +
        γy • netAvg (gyTil (X ω) (mgdaInnerStoch W gyTil γy Ty t₀ X Y₀ ξy j ω) (ξy j ω)) := by
  rw [mgdaInnerStoch_succ, netAvg_consensusRun hcol, netAvg_add, netAvg_smul]

end InnerStepDefs

section OuterStepDefs
variable {n : ℕ} {Ex Ey Ξx Ξy Ω : Type*}
  [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex]
  [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey]

/-- Outer stochastic MGDA recurrence generating random pairs `(X^k(ω), Y^k(ω))` with global
communication clock. -/
def mgdaIterStoch (W : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (gxTil : NetSpace n Ex → NetSpace n Ey → Ξx → NetSpace n Ex)
    (gyTil : NetSpace n Ex → NetSpace n Ey → Ξy → NetSpace n Ey)
    (γx γy : ℝ) (Ny : ℕ) (Tx : ℕ → ℕ) (Ty : ℕ → ℕ → ℕ)
    (X₀ : NetSpace n Ex) (Y₀ : NetSpace n Ey)
    (ξx : ℕ → Ω → Ξx) (ξy : ℕ → ℕ → Ω → Ξy) : ℕ → Ω → NetSpace n Ex × NetSpace n Ey
  | 0, _ => (X₀, Y₀)
  | k + 1, ω =>
      let Xk : Ω → NetSpace n Ex := fun ω' ↦
        (mgdaIterStoch W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy k ω').1
      let Yk : Ω → NetSpace n Ey := fun ω' ↦
        (mgdaIterStoch W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy k ω').2
      let t₀ := mgdaOuterClock Ny Tx Ty k
      let Y' := mgdaInnerStoch W gyTil γy (Ty k) t₀ Xk Yk (ξy k) Ny ω
      (consensusRun W (t₀ + commClock (Ty k) Ny) (Tx k) (Xk ω - γx • gxTil (Xk ω) Y' (ξx k ω)),
        Y')

@[simp, grind =] theorem mgdaIterStoch_zero (W : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (gxTil : NetSpace n Ex → NetSpace n Ey → Ξx → NetSpace n Ex)
    (gyTil : NetSpace n Ex → NetSpace n Ey → Ξy → NetSpace n Ey)
    (γx γy : ℝ) (Ny : ℕ) (Tx : ℕ → ℕ) (Ty : ℕ → ℕ → ℕ)
    (X₀ : NetSpace n Ex) (Y₀ : NetSpace n Ey) (ξx : ℕ → Ω → Ξx) (ξy : ℕ → ℕ → Ω → Ξy)
    (ω : Ω) : mgdaIterStoch W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy 0 ω = (X₀, Y₀) := by rfl

@[simp, grind =] theorem mgdaIterStoch_succ (W : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (gxTil : NetSpace n Ex → NetSpace n Ey → Ξx → NetSpace n Ex)
    (gyTil : NetSpace n Ex → NetSpace n Ey → Ξy → NetSpace n Ey)
    (γx γy : ℝ) (Ny : ℕ) (Tx : ℕ → ℕ) (Ty : ℕ → ℕ → ℕ)
    (X₀ : NetSpace n Ex) (Y₀ : NetSpace n Ey) (ξx : ℕ → Ω → Ξx) (ξy : ℕ → ℕ → Ω → Ξy)
    (k : ℕ) (ω : Ω) :
    mgdaIterStoch W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy (k + 1) ω =
      (let Xk : Ω → NetSpace n Ex := fun ω' ↦
         (mgdaIterStoch W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy k ω').1
       let Yk : Ω → NetSpace n Ey := fun ω' ↦
         (mgdaIterStoch W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy k ω').2
       let t₀ := mgdaOuterClock Ny Tx Ty k
       let Y' := mgdaInnerStoch W gyTil γy (Ty k) t₀ Xk Yk (ξy k) Ny ω
       (consensusRun W (t₀ + commClock (Ty k) Ny) (Tx k) (Xk ω - γx • gxTil (Xk ω) Y' (ξx k ω)),
         Y')) := by rfl

/-- Defining recurrence characterization of `mgdaIterStoch`. -/
theorem mgdaIterStoch_def (W : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (gxTil : NetSpace n Ex → NetSpace n Ey → Ξx → NetSpace n Ex)
    (gyTil : NetSpace n Ex → NetSpace n Ey → Ξy → NetSpace n Ey)
    (γx γy : ℝ) (Ny : ℕ) (Tx : ℕ → ℕ) (Ty : ℕ → ℕ → ℕ)
    (X₀ : NetSpace n Ex) (Y₀ : NetSpace n Ey) (ξx : ℕ → Ω → Ξx) (ξy : ℕ → ℕ → Ω → Ξy)
    (k : ℕ) (ω : Ω) :
    mgdaIterStoch W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy k ω = Nat.casesOn k (X₀, Y₀) (fun m ↦
      let Xm : Ω → NetSpace n Ex := fun ω' ↦
        (mgdaIterStoch W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy m ω').1
      let Ym : Ω → NetSpace n Ey := fun ω' ↦
        (mgdaIterStoch W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy m ω').2
      let t₀ := mgdaOuterClock Ny Tx Ty m
      let Y' := mgdaInnerStoch W gyTil γy (Ty m) t₀ Xm Ym (ξy m) Ny ω
      (consensusRun W (t₀ + commClock (Ty m) Ny) (Tx m) (Xm ω - γx • gxTil (Xm ω) Y' (ξx m ω)),
        Y')) := by cases k <;> rfl

/-- Pre-consensus outer primal step before the `Tx k` consensus subroutine at outer iteration `k`.
-/
def mgdaOuterStochPreStep (W : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (gxTil : NetSpace n Ex → NetSpace n Ey → Ξx → NetSpace n Ex)
    (gyTil : NetSpace n Ex → NetSpace n Ey → Ξy → NetSpace n Ey)
    (γx γy : ℝ) (Ny : ℕ) (Tx : ℕ → ℕ) (Ty : ℕ → ℕ → ℕ)
    (X₀ : NetSpace n Ex) (Y₀ : NetSpace n Ey)
    (ξx : ℕ → Ω → Ξx) (ξy : ℕ → ℕ → Ω → Ξy) (k : ℕ) (ω : Ω) : NetSpace n Ex :=
  let Xk : Ω → NetSpace n Ex := fun ω' ↦
    (mgdaIterStoch W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy k ω').1
  let Yk : Ω → NetSpace n Ey := fun ω' ↦
    (mgdaIterStoch W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy k ω').2
  let t₀ := mgdaOuterClock Ny Tx Ty k
  let Y' := mgdaInnerStoch W gyTil γy (Ty k) t₀ Xk Yk (ξy k) Ny ω
  Xk ω - γx • gxTil (Xk ω) Y' (ξx k ω)

/-- Defining formula for `mgdaOuterStochPreStep`. -/
theorem mgdaOuterStochPreStep_def (W : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (gxTil : NetSpace n Ex → NetSpace n Ey → Ξx → NetSpace n Ex)
    (gyTil : NetSpace n Ex → NetSpace n Ey → Ξy → NetSpace n Ey)
    (γx γy : ℝ) (Ny : ℕ) (Tx : ℕ → ℕ) (Ty : ℕ → ℕ → ℕ)
    (X₀ : NetSpace n Ex) (Y₀ : NetSpace n Ey)
    (ξx : ℕ → Ω → Ξx) (ξy : ℕ → ℕ → Ω → Ξy) :
    mgdaOuterStochPreStep W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy = fun k ω ↦
      let Xk : Ω → NetSpace n Ex := fun ω' ↦
        (mgdaIterStoch W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy k ω').1
      let Yk : Ω → NetSpace n Ey := fun ω' ↦
        (mgdaIterStoch W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy k ω').2
      let t₀ := mgdaOuterClock Ny Tx Ty k
      let Y' := mgdaInnerStoch W gyTil γy (Ty k) t₀ Xk Yk (ξy k) Ny ω
      Xk ω - γx • gxTil (Xk ω) Y' (ξx k ω) := by rfl

@[simp, grind =] theorem mgdaOuterStochPreStep_apply (W : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (gxTil : NetSpace n Ex → NetSpace n Ey → Ξx → NetSpace n Ex)
    (gyTil : NetSpace n Ex → NetSpace n Ey → Ξy → NetSpace n Ey)
    (γx γy : ℝ) (Ny : ℕ) (Tx : ℕ → ℕ) (Ty : ℕ → ℕ → ℕ)
    (X₀ : NetSpace n Ex) (Y₀ : NetSpace n Ey)
    (ξx : ℕ → Ω → Ξx) (ξy : ℕ → ℕ → Ω → Ξy) (k : ℕ) (ω : Ω) :
    mgdaOuterStochPreStep W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy k ω =
      (let Xk : Ω → NetSpace n Ex := fun ω' ↦
         (mgdaIterStoch W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy k ω').1
       let Yk : Ω → NetSpace n Ey := fun ω' ↦
         (mgdaIterStoch W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy k ω').2
       let t₀ := mgdaOuterClock Ny Tx Ty k
       let Y' := mgdaInnerStoch W gyTil γy (Ty k) t₀ Xk Yk (ξy k) Ny ω
       Xk ω - γx • gxTil (Xk ω) Y' (ξx k ω)) := by rfl

/-- Outer primal iterate `(mgdaIterStoch ... (k + 1) ω).1` equals `consensusRun` on
`mgdaOuterStochPreStep`. -/
theorem mgdaIterStoch_fst_succ_eq_preStep (W : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (gxTil : NetSpace n Ex → NetSpace n Ey → Ξx → NetSpace n Ex)
    (gyTil : NetSpace n Ex → NetSpace n Ey → Ξy → NetSpace n Ey)
    (γx γy : ℝ) (Ny : ℕ) (Tx : ℕ → ℕ) (Ty : ℕ → ℕ → ℕ)
    (X₀ : NetSpace n Ex) (Y₀ : NetSpace n Ey)
    (ξx : ℕ → Ω → Ξx) (ξy : ℕ → ℕ → Ω → Ξy) (k : ℕ) (ω : Ω) :
    (mgdaIterStoch W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy (k + 1) ω).1 =
      consensusRun W (mgdaOuterClock Ny Tx Ty k + commClock (Ty k) Ny) (Tx k)
        (mgdaOuterStochPreStep W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy k ω) := by rfl

/-- Under `∀ t, 1 ᵥ* W t = 1`, `netAvg` of the outer primal iterate evolves by the averaged outer
gradient step. -/
theorem netAvg_mgdaIterStoch_fst_succ {W : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hcol : ∀ t, 1 ᵥ* W t = 1)
    (gxTil : NetSpace n Ex → NetSpace n Ey → Ξx → NetSpace n Ex)
    (gyTil : NetSpace n Ex → NetSpace n Ey → Ξy → NetSpace n Ey)
    (γx γy : ℝ) (Ny : ℕ) (Tx : ℕ → ℕ) (Ty : ℕ → ℕ → ℕ)
    (X₀ : NetSpace n Ex) (Y₀ : NetSpace n Ey)
    (ξx : ℕ → Ω → Ξx) (ξy : ℕ → ℕ → Ω → Ξy) (k : ℕ) (ω : Ω) :
    netAvg (mgdaIterStoch W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy (k + 1) ω).1 =
      netAvg (mgdaIterStoch W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy k ω).1 -
        γx • netAvg (gxTil (mgdaIterStoch W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy k ω).1
          (mgdaIterStoch W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy (k + 1) ω).2 (ξx k ω)) := by
  rw [mgdaIterStoch_fst_succ_eq_preStep, netAvg_consensusRun hcol, mgdaOuterStochPreStep_apply,
    netAvg_sub, netAvg_smul]
  rfl

/-- Final stochastic inner-loop dual polish run at the terminal primal iterate `X^{Nx}`. -/
def mgdaFinalDualStoch (W : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (gxTil : NetSpace n Ex → NetSpace n Ey → Ξx → NetSpace n Ex)
    (gyTil : NetSpace n Ex → NetSpace n Ey → Ξy → NetSpace n Ey)
    (γx γy : ℝ) (Nx Ny : ℕ) (Tx : ℕ → ℕ) (Ty : ℕ → ℕ → ℕ)
    (X₀ : NetSpace n Ex) (Y₀ : NetSpace n Ey)
    (ξx : ℕ → Ω → Ξx) (ξy : ℕ → ℕ → Ω → Ξy) (ω : Ω) : NetSpace n Ey :=
  let XN : Ω → NetSpace n Ex := fun ω' ↦
    (mgdaIterStoch W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy Nx ω').1
  let YN : Ω → NetSpace n Ey := fun ω' ↦
    (mgdaIterStoch W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy Nx ω').2
  mgdaInnerStoch W gyTil γy (Ty Nx) (mgdaOuterClock Ny Tx Ty Nx) XN YN (ξy Nx) Ny ω

/-- Defining formula for `mgdaFinalDualStoch`. -/
theorem mgdaFinalDualStoch_def (W : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (gxTil : NetSpace n Ex → NetSpace n Ey → Ξx → NetSpace n Ex)
    (gyTil : NetSpace n Ex → NetSpace n Ey → Ξy → NetSpace n Ey)
    (γx γy : ℝ) (Nx Ny : ℕ) (Tx : ℕ → ℕ) (Ty : ℕ → ℕ → ℕ)
    (X₀ : NetSpace n Ex) (Y₀ : NetSpace n Ey)
    (ξx : ℕ → Ω → Ξx) (ξy : ℕ → ℕ → Ω → Ξy) :
    mgdaFinalDualStoch W gxTil gyTil γx γy Nx Ny Tx Ty X₀ Y₀ ξx ξy = fun ω ↦
      let XN : Ω → NetSpace n Ex := fun ω' ↦
        (mgdaIterStoch W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy Nx ω').1
      let YN : Ω → NetSpace n Ey := fun ω' ↦
        (mgdaIterStoch W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy Nx ω').2
      mgdaInnerStoch W gyTil γy (Ty Nx) (mgdaOuterClock Ny Tx Ty Nx) XN YN (ξy Nx) Ny ω := by rfl

end OuterStepDefs

/-- Joint disjoint-sum noise stream pairing initial random states `(X, Y₀)` with inner oracle
draws `ξy : ℕ → Ω → Ξy` indexed by `Option ℕ`. -/
def mgdaInnerJointNoise {n : ℕ} {Ex Ey Ξy Ω : Type*} (X : Ω → NetSpace n Ex)
    (Y₀ : Ω → NetSpace n Ey) (ξy : ℕ → Ω → Ξy) :
    Option ℕ → Ω → (NetSpace n Ex × NetSpace n Ey) ⊕ Ξy
  | none, ω => Sum.inl (X ω, Y₀ ω)
  | some j, ω => Sum.inr (ξy j ω)

/-- Defining formula for `mgdaInnerJointNoise`. -/
theorem mgdaInnerJointNoise_def {n : ℕ} {Ex Ey Ξy Ω : Type*} (X : Ω → NetSpace n Ex)
    (Y₀ : Ω → NetSpace n Ey) (ξy : ℕ → Ω → Ξy) :
    mgdaInnerJointNoise X Y₀ ξy = fun s ω ↦
      match s with
      | none => Sum.inl (X ω, Y₀ ω)
      | some j => Sum.inr (ξy j ω) := by
  ext s ω; cases s <;> rfl

@[simp, grind =] theorem mgdaInnerJointNoise_none {n : ℕ} {Ex Ey Ξy Ω : Type*}
    (X : Ω → NetSpace n Ex) (Y₀ : Ω → NetSpace n Ey) (ξy : ℕ → Ω → Ξy) (ω : Ω) :
    mgdaInnerJointNoise X Y₀ ξy none ω = Sum.inl (X ω, Y₀ ω) := by rfl

@[simp, grind =] theorem mgdaInnerJointNoise_some {n : ℕ} {Ex Ey Ξy Ω : Type*}
    (X : Ω → NetSpace n Ex) (Y₀ : Ω → NetSpace n Ey) (ξy : ℕ → Ω → Ξy) (j : ℕ) (ω : Ω) :
    mgdaInnerJointNoise X Y₀ ξy (some j) ω = Sum.inr (ξy j ω) := by rfl

/-- Joint disjoint-sum noise stream combining outer noise `ξx : ℕ → Ω → Ξx` and inner noise
`ξy : ℕ → ℕ → Ω → Ξy` indexed by `ℕ ⊕ (ℕ × ℕ)`. -/
def mgdaJointNoise {Ξx Ξy Ω : Type*} (ξx : ℕ → Ω → Ξx) (ξy : ℕ → ℕ → Ω → Ξy) :
    ℕ ⊕ (ℕ × ℕ) → Ω → Ξx ⊕ Ξy
  | Sum.inl k, ω => Sum.inl (ξx k ω)
  | Sum.inr p, ω => Sum.inr (ξy p.1 p.2 ω)

/-- Defining formula for `mgdaJointNoise`. -/
theorem mgdaJointNoise_def {Ξx Ξy Ω : Type*} (ξx : ℕ → Ω → Ξx) (ξy : ℕ → ℕ → Ω → Ξy) :
    mgdaJointNoise ξx ξy = fun s ω ↦
      match s with
      | Sum.inl k => Sum.inl (ξx k ω)
      | Sum.inr p => Sum.inr (ξy p.1 p.2 ω) := by
  ext s ω; cases s <;> rfl

@[simp, grind =] theorem mgdaJointNoise_inl {Ξx Ξy Ω : Type*}
    (ξx : ℕ → Ω → Ξx) (ξy : ℕ → ℕ → Ω → Ξy) (k : ℕ) (ω : Ω) :
    mgdaJointNoise ξx ξy (Sum.inl k) ω = Sum.inl (ξx k ω) := by rfl

@[simp, grind =] theorem mgdaJointNoise_inr {Ξx Ξy Ω : Type*}
    (ξx : ℕ → Ω → Ξx) (ξy : ℕ → ℕ → Ω → Ξy) (p : ℕ × ℕ) (ω : Ω) :
    mgdaJointNoise ξx ξy (Sum.inr p) ω = Sum.inr (ξy p.1 p.2 ω) := by rfl

end StochMGDAAlgorithm

/-! ### 2. Measurability, Joint Independence, and `L²` Moment Regularity -/

section RegularityAndMoments

private def innerPrefixMap {n : ℕ} {Ex Ey Ξy : Type*}
    [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey]
    (W : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (gyTil : NetSpace n Ex → NetSpace n Ey → Ξy → NetSpace n Ey)
    (γy : ℝ) (Ty : ℕ → ℕ) (t₀ : ℕ) :
    (j : ℕ) → (NetSpace n Ex × NetSpace n Ey × (Finset.range j → Ξy)) → NetSpace n Ey
  | 0, p => p.2.1
  | j + 1, p =>
      let Yj := innerPrefixMap W gyTil γy Ty t₀ j (p.1, p.2.1, fun i ↦
        p.2.2 ⟨i.1, Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 i.2))⟩)
      consensusRun W (t₀ + commClock Ty j) (Ty j)
        (Yj + γy • gyTil p.1 Yj (p.2.2 ⟨j, Finset.mem_range.2 (Nat.lt_succ_self j)⟩))

private lemma mgdaInnerStoch_eq_prefixMap {n : ℕ} {Ex Ey Ξy Ω : Type*}
    [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey]
    (W : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (gyTil : NetSpace n Ex → NetSpace n Ey → Ξy → NetSpace n Ey)
    (γy : ℝ) (Ty : ℕ → ℕ) (t₀ : ℕ) (X : Ω → NetSpace n Ex) (Y₀ : Ω → NetSpace n Ey)
    (ξy : ℕ → Ω → Ξy) (j : ℕ) (ω : Ω) :
    mgdaInnerStoch W gyTil γy Ty t₀ X Y₀ ξy j ω =
      innerPrefixMap W gyTil γy Ty t₀ j (X ω, Y₀ ω, fun i : Finset.range j ↦ ξy i.1 ω) := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [mgdaInnerStoch_succ, innerPrefixMap, ih]

private lemma measurable_innerPrefixMap {n : ℕ} {Ex Ey Ξy : Type*}
    [MeasurableSpace Ex]
    [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [MeasurableSpace Ey] [BorelSpace Ey]
    [SecondCountableTopology Ey] [MeasurableSpace Ξy]
    (W : ℕ → Matrix (Fin n) (Fin n) ℝ)
    {gyTil : NetSpace n Ex → NetSpace n Ey → Ξy → NetSpace n Ey}
    (γy : ℝ) (Ty : ℕ → ℕ) (t₀ : ℕ)
    (hgyTil : StronglyMeasurable (Function.uncurry (Function.uncurry gyTil))) (j : ℕ) :
    Measurable (innerPrefixMap W gyTil γy Ty t₀ j) := by
  induction j with
  | zero => exact measurable_fst.comp measurable_snd
  | succ j ih =>
    have hX : Measurable
        (fun p : NetSpace n Ex × NetSpace n Ey × (Finset.range (j + 1) → Ξy) ↦ p.1) :=
      measurable_fst
    have hY0 : Measurable
        (fun p : NetSpace n Ex × NetSpace n Ey × (Finset.range (j + 1) → Ξy) ↦ p.2.1) :=
      measurable_fst.comp measurable_snd
    have hrest : Measurable
        (fun (p : NetSpace n Ex × NetSpace n Ey × (Finset.range (j + 1) → Ξy))
          (i : Finset.range j) ↦
        p.2.2 ⟨i.1, Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 i.2))⟩) :=
      measurable_pi_iff.2 fun i ↦ (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
    have hYj : Measurable (fun p : NetSpace n Ex × NetSpace n Ey × (Finset.range (j + 1) → Ξy) ↦
        innerPrefixMap W gyTil γy Ty t₀ j (p.1, p.2.1, fun i ↦
          p.2.2 ⟨i.1, Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 i.2))⟩)) :=
      ih.comp (hX.prodMk (hY0.prodMk hrest))
    have hzj : Measurable (fun p : NetSpace n Ex × NetSpace n Ey × (Finset.range (j + 1) → Ξy) ↦
        p.2.2 ⟨j, Finset.mem_range.2 (Nat.lt_succ_self j)⟩) :=
      (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
    exact (continuous_consensusRun W (t₀ + commClock Ty j) (Ty j)).measurable.comp
      (hYj.add ((hgyTil.measurable.comp ((hX.prodMk hYj).prodMk hzj)).const_smul γy))

section InnerLoopRegularity
variable {n : ℕ} {Ex Ey Ξy Ω : Type*}
  [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex]
  [MeasurableSpace Ex] [BorelSpace Ex] [SecondCountableTopology Ex]
  [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey]
  [MeasurableSpace Ey] [BorelSpace Ey] [SecondCountableTopology Ey]
  [MeasurableSpace Ξy] [MeasurableSpace Ω] {P : Measure Ω} {Dy : Measure Ξy}
  (W : ℕ → Matrix (Fin n) (Fin n) ℝ)
  {gyTil : NetSpace n Ex → NetSpace n Ey → Ξy → NetSpace n Ey}
  (γy : ℝ) (Ty : ℕ → ℕ) (t₀ : ℕ)

omit [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex] [BorelSpace Ex]
  [SecondCountableTopology Ex] in
/-- Measurability of `mgdaInnerStoch` when `X`, `Y₀`, and `ξy` are measurable. -/
theorem measurable_mgdaInnerStoch
    (hgyTil : StronglyMeasurable (Function.uncurry (Function.uncurry gyTil)))
    {X : Ω → NetSpace n Ex} {Y₀ : Ω → NetSpace n Ey} {ξy : ℕ → Ω → Ξy}
    (hXm : Measurable X) (hYm : Measurable Y₀) (hξy_meas : ∀ j, Measurable (ξy j)) (j : ℕ) :
    Measurable (mgdaInnerStoch W gyTil γy Ty t₀ X Y₀ ξy j) := by
  rw [show mgdaInnerStoch W gyTil γy Ty t₀ X Y₀ ξy j =
      innerPrefixMap W gyTil γy Ty t₀ j ∘
        fun ω ↦ (X ω, Y₀ ω, fun i : Finset.range j ↦ ξy i.1 ω) from
    funext (mgdaInnerStoch_eq_prefixMap W gyTil γy Ty t₀ X Y₀ ξy j)]
  exact (measurable_innerPrefixMap W γy Ty t₀ hgyTil j).comp
    (hXm.prodMk (hYm.prodMk (measurable_pi_iff.2 fun i ↦ hξy_meas i.1)))

omit [InnerProductSpace ℝ Ex] [BorelSpace Ex] [SecondCountableTopology Ex] in
/-- Stepwise independence of `(X, mgdaInnerStoch ... j)` from `ξy j` when `(X, Y₀)` and all draws
`ξy` are mutually independent. -/
theorem indepFun_mgdaInnerStoch
    (hgyTil : StronglyMeasurable (Function.uncurry (Function.uncurry gyTil)))
    {X : Ω → NetSpace n Ex} {Y₀ : Ω → NetSpace n Ey} {ξy : ℕ → Ω → Ξy}
    (hXm : Measurable X) (hYm : Measurable Y₀) (hξy_meas : ∀ j, Measurable (ξy j))
    (h_indep : ProbabilityTheory.iIndepFun (mgdaInnerJointNoise X Y₀ ξy) P) (j : ℕ) :
    ProbabilityTheory.IndepFun (fun ω ↦ (X ω, mgdaInnerStoch W gyTil γy Ty t₀ X Y₀ ξy j ω))
      (ξy j) P := by
  by_cases hΩ : Nonempty Ω
  · obtain ⟨ω₀⟩ := hΩ
    let y₀ : Ξy := ξy 0 ω₀
    let S : Finset (Option ℕ) := insert none ((Finset.range j).image some)
    let T : Finset (Option ℕ) := {some j}
    have hdisj : Disjoint S T := by
      rw [Finset.disjoint_singleton_right]
      simp [S, Finset.mem_image, Option.some.injEq]
    have hmeas_opt : ∀ s : Option ℕ, Measurable (mgdaInnerJointNoise X Y₀ ξy s) := by
      rintro (_ | k)
      · exact measurable_inl.comp (hXm.prodMk hYm)
      · exact measurable_inr.comp (hξy_meas k)
    have hraw := h_indep.indepFun_finset S T hdisj hmeas_opt
    let outPair : (NetSpace n Ex × NetSpace n Ey) ⊕ Ξy → NetSpace n Ex × NetSpace n Ey :=
      Sum.elim id fun _ ↦ (0, 0)
    let outY : (NetSpace n Ex × NetSpace n Ey) ⊕ Ξy → Ξy := Sum.elim (fun _ ↦ y₀) id
    let φ_left : (S → (NetSpace n Ex × NetSpace n Ey) ⊕ Ξy) →
        NetSpace n Ex × NetSpace n Ey := fun z ↦
      let p0 := outPair (z ⟨none, Finset.mem_insert_self none _⟩)
      (p0.1, innerPrefixMap W gyTil γy Ty t₀ j
        (p0.1, p0.2, fun i : Finset.range j ↦
          outY (z ⟨some i.1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem some i.2)⟩)))
    have hφ_left : Measurable φ_left := by
      have hp0 : Measurable (fun z : S → (NetSpace n Ex × NetSpace n Ey) ⊕ Ξy ↦
          outPair (z ⟨none, Finset.mem_insert_self none _⟩)) :=
        (measurable_id.sumElim measurable_const).comp (measurable_pi_apply _)
      have hseq : Measurable (fun (z : S → (NetSpace n Ex × NetSpace n Ey) ⊕ Ξy)
          (i : Finset.range j) ↦
          outY (z ⟨some i.1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem some i.2)⟩)) :=
        measurable_pi_iff.2 fun i ↦
          (measurable_const.sumElim measurable_id).comp (measurable_pi_apply _)
      exact (measurable_fst.comp hp0).prodMk ((measurable_innerPrefixMap W γy Ty t₀ hgyTil j).comp
        ((measurable_fst.comp hp0).prodMk ((measurable_snd.comp hp0).prodMk hseq)))
    let φ_right : (T → (NetSpace n Ex × NetSpace n Ey) ⊕ Ξy) → Ξy :=
      fun z ↦ outY (z ⟨some j, Finset.mem_singleton_self (some j)⟩)
    have hφ_right : Measurable φ_right :=
      (measurable_const.sumElim measurable_id).comp (measurable_pi_apply _)
    have hcomp := hraw.comp hφ_left hφ_right
    have heq_l : (φ_left ∘ fun a (s : S) ↦ mgdaInnerJointNoise X Y₀ ξy s.1 a) =
        fun ω ↦ (X ω, mgdaInnerStoch W gyTil γy Ty t₀ X Y₀ ξy j ω) := by
      ext1 ω; dsimp only [Function.comp_def, φ_left, outPair, outY]
      rw [mgdaInnerStoch_eq_prefixMap W gyTil γy Ty t₀ X Y₀ ξy j ω]
      rfl
    have heq_r : (φ_right ∘ fun a (s : T) ↦ mgdaInnerJointNoise X Y₀ ξy s.1 a) = ξy j := rfl
    rwa [heq_l, heq_r] at hcomp
  · have : IsEmpty Ω := not_nonempty_iff.mp hΩ
    rw [Measure.eq_zero_of_isEmpty P, ProbabilityTheory.IndepFun_iff]
    intro _ _ _ _; simp

/-- `L²(P)` membership of `mgdaInnerStoch` and its pre-consensus step given stepwise
independence. -/
theorem memLp_mgdaInnerStoch [IsProbabilityMeasure P]
    {Lxx Lxy Lyx Lyy : Fin n → ℝ} {φ : Fin n → Ex → Ey → ℝ}
    {gx : Fin n → Ex → Ey → Ex} {gy : Fin n → Ex → Ey → Ey} {δ σ : ℝ}
    (hS : IsLocalBlockSmoothFamily Lxx Lxy Lyx Lyy φ gx gy)
    (hOracleY : IsBiasedGradOracle δ σ (Function.uncurry (stackedGradY gy)) Dy
      (Function.uncurry gyTil))
    (hgyTil : StronglyMeasurable (Function.uncurry (Function.uncurry gyTil)))
    {X : Ω → NetSpace n Ex} {Y₀ : Ω → NetSpace n Ey} {ξy : ℕ → Ω → Ξy}
    (hXm : Measurable X) (hYm : Measurable Y₀) (hX2 : MemLp X 2 P) (hY2 : MemLp Y₀ 2 P)
    (hξy_meas : ∀ j, Measurable (ξy j)) (hξy_law : ∀ j, Measure.map (ξy j) P = Dy)
    (h_indep : ∀ j : ℕ, ProbabilityTheory.IndepFun
      (fun ω ↦ (X ω, mgdaInnerStoch W gyTil γy Ty t₀ X Y₀ ξy j ω)) (ξy j) P) :
    (∀ j, MemLp (mgdaInnerStoch W gyTil γy Ty t₀ X Y₀ ξy j) 2 P) ∧
      (∀ j, MemLp (mgdaInnerStochPreStep W gyTil γy Ty t₀ X Y₀ ξy j) 2 P) := by
  have hY_all : ∀ j, MemLp (mgdaInnerStoch W gyTil γy Ty t₀ X Y₀ ξy j) 2 P := fun j ↦ by
    induction j with
    | zero => exact hY2
    | succ j ih =>
      have hgy_j := memLp_gyTil_comp hS hOracleY hgyTil hXm
        (measurable_mgdaInnerStoch W γy Ty t₀ hgyTil hXm hYm hξy_meas j) hX2 ih
        (hξy_meas j) (hξy_law j) (h_indep j)
      have hZ_j : MemLp (mgdaInnerStochPreStep W gyTil γy Ty t₀ X Y₀ ξy j) 2 P :=
        ih.add (hgy_j.const_smul γy)
      have hrun := (consensusRunCLM W (t₀ + commClock Ty j) (Ty j)).comp_memLp' hZ_j
      have heq : ⇑(consensusRunCLM W (t₀ + commClock Ty j) (Ty j)) ∘
          mgdaInnerStochPreStep W gyTil γy Ty t₀ X Y₀ ξy j =
          mgdaInnerStoch W gyTil γy Ty t₀ X Y₀ ξy (j + 1) :=
        funext fun ω ↦ (consensusRunCLM_apply W (t₀ + commClock Ty j) (Ty j) _).trans
          (mgdaInnerStoch_preStep W gyTil γy Ty t₀ X Y₀ ξy j ω).symm
      rwa [heq] at hrun
  refine ⟨hY_all, fun j ↦ ?_⟩
  have hgy_j := memLp_gyTil_comp hS hOracleY hgyTil hXm
    (measurable_mgdaInnerStoch W γy Ty t₀ hgyTil hXm hYm hξy_meas j) hX2 (hY_all j)
    (hξy_meas j) (hξy_law j) (h_indep j)
  exact (hY_all j).add (hgy_j.const_smul γy)

end InnerLoopRegularity

section OuterLoopRegularity
variable {n : ℕ} {Ex Ey Ξx Ξy Ω : Type*}
  [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex]
  [MeasurableSpace Ex] [BorelSpace Ex] [SecondCountableTopology Ex]
  [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey]
  [MeasurableSpace Ey] [BorelSpace Ey] [SecondCountableTopology Ey]
  [MeasurableSpace Ξx] [MeasurableSpace Ξy] [MeasurableSpace Ω]
  {P : Measure Ω} {Dx : Measure Ξx} {Dy : Measure Ξy}

private def outerPrefixS (Ny : ℕ) : ℕ → Finset (ℕ ⊕ (ℕ × ℕ))
  | 0 => ∅
  | k + 1 =>
      outerPrefixS Ny k ∪ insert (Sum.inl k) ((Finset.range Ny).image fun j ↦ Sum.inr (k, j))

private lemma mem_outerPrefixS_inl_iff {Ny k' k : ℕ} :
    Sum.inl k' ∈ outerPrefixS Ny k ↔ k' < k := by
  induction k with
  | zero => simp [outerPrefixS]
  | succ k ih =>
    simp only [outerPrefixS, Finset.mem_union, Finset.mem_insert, Finset.mem_image,
      Sum.inl.injEq, reduceCtorEq, and_false, exists_false, or_false, ih, Nat.lt_succ_iff]
    omega

private lemma mem_outerPrefixS_inr_iff {Ny k' j k : ℕ} :
    Sum.inr (k', j) ∈ outerPrefixS Ny k ↔ k' < k ∧ j < Ny := by
  induction k with
  | zero => simp [outerPrefixS]
  | succ k ih =>
    simp only [outerPrefixS, Finset.mem_union, Finset.mem_insert, Finset.mem_image,
      Finset.mem_range, Sum.inr.injEq, reduceCtorEq, false_or, Prod.mk.injEq, ih, Nat.lt_succ_iff]
    constructor
    · rintro (h | ⟨j', hj', rfl, rfl⟩)
      · exact ⟨Nat.le_of_lt h.1, h.2⟩
      · exact ⟨le_rfl, hj'⟩
    · rintro ⟨hk', hj'⟩
      rcases eq_or_lt_of_le hk' with rfl | hlt
      · exact Or.inr ⟨j, hj', rfl, rfl⟩
      · exact Or.inl ⟨hlt, hj'⟩

private def outerPrefixMap (W : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (gxTil : NetSpace n Ex → NetSpace n Ey → Ξx → NetSpace n Ex)
    (gyTil : NetSpace n Ex → NetSpace n Ey → Ξy → NetSpace n Ey)
    (γx γy : ℝ) (Ny : ℕ) (Tx : ℕ → ℕ) (Ty : ℕ → ℕ → ℕ) (X₀ : NetSpace n Ex) (Y₀ : NetSpace n Ey) :
    (k : ℕ) → ((Finset.range k → Ξx) × (Finset.range k → Finset.range Ny → Ξy)) →
      NetSpace n Ex × NetSpace n Ey
  | 0, _ => (X₀, Y₀)
  | k + 1, p =>
      let prev := outerPrefixMap W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ k
        (fun i ↦ p.1 ⟨i.1, Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 i.2))⟩,
          fun i j ↦ p.2 ⟨i.1, Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 i.2))⟩ j)
      let t₀ := mgdaOuterClock Ny Tx Ty k
      let Y' := innerPrefixMap W gyTil γy (Ty k) t₀ Ny
        (prev.1, prev.2, p.2 ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩)
      let xDraw : Ξx := p.1 ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩
      (consensusRun W (t₀ + commClock (Ty k) Ny) (Tx k) (prev.1 - γx • gxTil prev.1 Y' xDraw),
        Y')

omit [MeasurableSpace Ex] [BorelSpace Ex] [SecondCountableTopology Ex]
  [MeasurableSpace Ey] [BorelSpace Ey] [SecondCountableTopology Ey]
  [MeasurableSpace Ξx] [MeasurableSpace Ξy] [MeasurableSpace Ω] in
private lemma mgdaIterStoch_eq_outerPrefixMap (W : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (gxTil : NetSpace n Ex → NetSpace n Ey → Ξx → NetSpace n Ex)
    (gyTil : NetSpace n Ex → NetSpace n Ey → Ξy → NetSpace n Ey)
    (γx γy : ℝ) (Ny : ℕ) (Tx : ℕ → ℕ) (Ty : ℕ → ℕ → ℕ) (X₀ : NetSpace n Ex) (Y₀ : NetSpace n Ey)
    (ξx : ℕ → Ω → Ξx) (ξy : ℕ → ℕ → Ω → Ξy) (k : ℕ) (ω : Ω) :
    mgdaIterStoch W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy k ω =
      outerPrefixMap W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ k
        (fun i : Finset.range k ↦ ξx i.1 ω,
          fun (i : Finset.range k) (j : Finset.range Ny) ↦ ξy i.1 j.1 ω) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [mgdaIterStoch_succ, outerPrefixMap, ih, mgdaInnerStoch_eq_prefixMap]

private lemma measurable_outerPrefixMap (W : ℕ → Matrix (Fin n) (Fin n) ℝ)
    {gxTil : NetSpace n Ex → NetSpace n Ey → Ξx → NetSpace n Ex}
    {gyTil : NetSpace n Ex → NetSpace n Ey → Ξy → NetSpace n Ey}
    (γx γy : ℝ) (Ny : ℕ) (Tx : ℕ → ℕ) (Ty : ℕ → ℕ → ℕ) (X₀ : NetSpace n Ex) (Y₀ : NetSpace n Ey)
    (hgxTil : StronglyMeasurable (Function.uncurry (Function.uncurry gxTil)))
    (hgyTil : StronglyMeasurable (Function.uncurry (Function.uncurry gyTil))) (k : ℕ) :
    Measurable (outerPrefixMap W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    let P := (Finset.range (k + 1) → Ξx) × (Finset.range (k + 1) → Finset.range Ny → Ξy)
    have hxd_prev : Measurable (fun (p : P) (i : Finset.range k) ↦
        p.1 ⟨i.1, Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 i.2))⟩) :=
      measurable_pi_iff.2 fun i ↦ (measurable_pi_apply _).comp measurable_fst
    have hyd_prev : Measurable (fun (p : P) (i : Finset.range k) (j : Finset.range Ny) ↦
        p.2 ⟨i.1, Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 i.2))⟩ j) :=
      measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦
        (measurable_pi_apply j).comp ((measurable_pi_apply _).comp measurable_snd)
    have hprev := ih.comp (hxd_prev.prodMk hyd_prev)
    have hyDraws : Measurable (fun (p : P) ↦
        p.2 ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩) :=
      (measurable_pi_apply _).comp measurable_snd
    have hY' : Measurable (fun p : P ↦
        innerPrefixMap W gyTil γy (Ty k) (mgdaOuterClock Ny Tx Ty k) Ny
          ((outerPrefixMap W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ k
              (fun i ↦ p.1 ⟨i.1, Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 i.2))⟩,
               fun i j ↦ p.2 ⟨i.1, Finset.mem_range.2 (Nat.lt_succ_of_lt
                 (Finset.mem_range.1 i.2))⟩ j)).1,
           (outerPrefixMap W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ k
              (fun i ↦ p.1 ⟨i.1, Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 i.2))⟩,
               fun i j ↦ p.2 ⟨i.1, Finset.mem_range.2 (Nat.lt_succ_of_lt
                 (Finset.mem_range.1 i.2))⟩ j)).2,
           p.2 ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩)) :=
      (measurable_innerPrefixMap W γy (Ty k) (mgdaOuterClock Ny Tx Ty k) hgyTil Ny).comp
        ((measurable_fst.comp hprev).prodMk ((measurable_snd.comp hprev).prodMk hyDraws))
    have hxDraw : Measurable (fun p : P ↦
        p.1 ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k)⟩) :=
      (measurable_pi_apply _).comp measurable_fst
    have hXnext := (continuous_consensusRun W
        (mgdaOuterClock Ny Tx Ty k + commClock (Ty k) Ny) (Tx k)).measurable.comp
      ((measurable_fst.comp hprev).sub
        ((hgxTil.measurable.comp
          (((measurable_fst.comp hprev).prodMk hY').prodMk hxDraw)).const_smul γx))
    exact hXnext.prodMk hY'

variable (W : ℕ → Matrix (Fin n) (Fin n) ℝ)
  {gxTil : NetSpace n Ex → NetSpace n Ey → Ξx → NetSpace n Ex}
  {gyTil : NetSpace n Ex → NetSpace n Ey → Ξy → NetSpace n Ey}
  (γx γy : ℝ) (Ny : ℕ) (Tx : ℕ → ℕ) (Ty : ℕ → ℕ → ℕ) (X₀ : NetSpace n Ex) (Y₀ : NetSpace n Ey)

/-- Measurability of `mgdaIterStoch ... k` from measurable inner and outer noise draws. -/
theorem measurable_mgdaIterStoch
    (hgxTil : StronglyMeasurable (Function.uncurry (Function.uncurry gxTil)))
    (hgyTil : StronglyMeasurable (Function.uncurry (Function.uncurry gyTil)))
    {ξx : ℕ → Ω → Ξx} {ξy : ℕ → ℕ → Ω → Ξy}
    (hξx_meas : ∀ k, Measurable (ξx k)) (hξy_meas : ∀ k j, Measurable (ξy k j)) (k : ℕ) :
    Measurable (mgdaIterStoch W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy k) := by
  rw [show mgdaIterStoch W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy k =
      outerPrefixMap W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ k ∘
        fun ω ↦ (fun i : Finset.range k ↦ ξx i.1 ω,
          fun (i : Finset.range k) (j : Finset.range Ny) ↦ ξy i.1 j.1 ω) from
    funext (mgdaIterStoch_eq_outerPrefixMap W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy k)]
  refine (measurable_outerPrefixMap W γx γy Ny Tx Ty X₀ Y₀ hgxTil hgyTil k).comp ?_
  refine Measurable.prodMk (measurable_pi_iff.2 fun i ↦ hξx_meas i.1) ?_
  exact measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ hξy_meas i.1 j.1

/-- Independence of `(X^k, Y_{k, j})` from the inner oracle draw `ξy k j` at any inner step `j`.
-/
theorem indepFun_mgdaInnerStoch_at
    (hgxTil : StronglyMeasurable (Function.uncurry (Function.uncurry gxTil)))
    (hgyTil : StronglyMeasurable (Function.uncurry (Function.uncurry gyTil)))
    {ξx : ℕ → Ω → Ξx} {ξy : ℕ → ℕ → Ω → Ξy}
    (hξx_meas : ∀ k, Measurable (ξx k)) (hξy_meas : ∀ k j, Measurable (ξy k j))
    (h_indep : ProbabilityTheory.iIndepFun (mgdaJointNoise ξx ξy) P) (k j : ℕ) :
    let prev := mgdaIterStoch W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy k
    let Xk : Ω → NetSpace n Ex := fun ω ↦ (prev ω).1
    let Yk : Ω → NetSpace n Ey := fun ω ↦ (prev ω).2
    ProbabilityTheory.IndepFun
      (fun ω ↦ (Xk ω, mgdaInnerStoch W gyTil γy (Ty k) (mgdaOuterClock Ny Tx Ty k)
        Xk Yk (ξy k) j ω)) (ξy k j) P := by
  by_cases hΩ : Nonempty Ω
  · obtain ⟨ω₀⟩ := hΩ
    let x₀ : Ξx := ξx 0 ω₀
    let y₀ : Ξy := ξy 0 0 ω₀
    let S : Finset (ℕ ⊕ (ℕ × ℕ)) :=
      outerPrefixS Ny k ∪ (Finset.range j).image fun i ↦ Sum.inr (k, i)
    let T : Finset (ℕ ⊕ (ℕ × ℕ)) := {Sum.inr (k, j)}
    have hdisj : Disjoint S T := by
      rw [Finset.disjoint_singleton_right]
      simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_range, mem_outerPrefixS_inr_iff,
        Sum.inr.injEq, Prod.mk.injEq, not_or]
      exact ⟨fun ⟨hlt, _⟩ ↦ (Nat.lt_irrefl k hlt).elim, fun ⟨_, hj, _, heq⟩ ↦ by omega⟩
    have hmeas_joint : ∀ i : ℕ ⊕ (ℕ × ℕ), Measurable (mgdaJointNoise ξx ξy i) := by
      rintro (k' | ⟨k', j'⟩)
      · exact measurable_inl.comp (hξx_meas k')
      · exact measurable_inr.comp (hξy_meas k' j')
    have hraw := h_indep.indepFun_finset S T hdisj hmeas_joint
    let outX : Ξx ⊕ Ξy → Ξx := Sum.elim id (fun _ ↦ x₀)
    let outY : Ξx ⊕ Ξy → Ξy := Sum.elim (fun _ ↦ y₀) id
    have houtX : Measurable outX := measurable_id.sumElim measurable_const
    have houtY : Measurable outY := measurable_const.sumElim measurable_id
    let φ_left : (S → Ξx ⊕ Ξy) → NetSpace n Ex × NetSpace n Ey := fun z ↦
      let xd : Finset.range k → Ξx := fun i ↦
        outX (z ⟨Sum.inl i.1, Finset.mem_union_left _
          (mem_outerPrefixS_inl_iff.2 (Finset.mem_range.1 i.2))⟩)
      let yd : Finset.range k → Finset.range Ny → Ξy := fun i l ↦
        outY (z ⟨Sum.inr (i.1, l.1), Finset.mem_union_left _
          (mem_outerPrefixS_inr_iff.2 ⟨Finset.mem_range.1 i.2, Finset.mem_range.1 l.2⟩)⟩)
      let prev := outerPrefixMap W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ k (xd, yd)
      let yCur : Finset.range j → Ξy := fun i ↦
        outY (z ⟨Sum.inr (k, i.1), Finset.mem_union_right _ (Finset.mem_image_of_mem _ i.2)⟩)
      (prev.1, innerPrefixMap W gyTil γy (Ty k) (mgdaOuterClock Ny Tx Ty k) j
        (prev.1, prev.2, yCur))
    have hφ_left : Measurable φ_left := by
      have hxd : Measurable (fun (z : S → Ξx ⊕ Ξy) (i : Finset.range k) ↦
          outX (z ⟨Sum.inl i.1, Finset.mem_union_left _
            (mem_outerPrefixS_inl_iff.2 (Finset.mem_range.1 i.2))⟩)) :=
        measurable_pi_iff.2 fun i ↦ houtX.comp (measurable_pi_apply _)
      have hyd : Measurable (fun (z : S → Ξx ⊕ Ξy) (i : Finset.range k) (l : Finset.range Ny) ↦
          outY (z ⟨Sum.inr (i.1, l.1), Finset.mem_union_left _
            (mem_outerPrefixS_inr_iff.2 ⟨Finset.mem_range.1 i.2, Finset.mem_range.1 l.2⟩)⟩)) :=
        measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun l ↦
          houtY.comp (measurable_pi_apply _)
      have hprev := (measurable_outerPrefixMap W γx γy Ny Tx Ty X₀ Y₀ hgxTil hgyTil k).comp
        (hxd.prodMk hyd)
      have hyCur : Measurable (fun (z : S → Ξx ⊕ Ξy) (i : Finset.range j) ↦
          outY (z ⟨Sum.inr (k, i.1), Finset.mem_union_right _ (Finset.mem_image_of_mem _ i.2)⟩)) :=
        measurable_pi_iff.2 fun i ↦ houtY.comp (measurable_pi_apply _)
      exact (measurable_fst.comp hprev).prodMk
        ((measurable_innerPrefixMap W γy (Ty k) (mgdaOuterClock Ny Tx Ty k) hgyTil j).comp
          ((measurable_fst.comp hprev).prodMk ((measurable_snd.comp hprev).prodMk hyCur)))
    let φ_right : (T → Ξx ⊕ Ξy) → Ξy :=
      fun z ↦ outY (z ⟨Sum.inr (k, j), Finset.mem_singleton_self (Sum.inr (k, j))⟩)
    have hφ_right : Measurable φ_right := houtY.comp (measurable_pi_apply _)
    have hcomp := hraw.comp hφ_left hφ_right
    have heq_l : (φ_left ∘ fun ω (s : S) ↦ mgdaJointNoise ξx ξy s.1 ω) =
        fun ω ↦ ((mgdaIterStoch W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy k ω).1,
          mgdaInnerStoch W gyTil γy (Ty k) (mgdaOuterClock Ny Tx Ty k)
            (fun ω' ↦ (mgdaIterStoch W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy k ω').1)
            (fun ω' ↦ (mgdaIterStoch W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy k ω').2)
            (ξy k) j ω) := by
      ext1 ω; dsimp only [Function.comp_def, φ_left, outX, outY]
      simp only [mgdaJointNoise_inl, mgdaJointNoise_inr, Sum.elim_inl, Sum.elim_inr, id_eq]
      rw [← mgdaIterStoch_eq_outerPrefixMap W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy k ω,
        mgdaInnerStoch_eq_prefixMap W gyTil γy (Ty k) (mgdaOuterClock Ny Tx Ty k)]
    have heq_r : (φ_right ∘ fun ω (s : T) ↦ mgdaJointNoise ξx ξy s.1 ω) = ξy k j := rfl
    rwa [heq_l, heq_r] at hcomp
  · have : IsEmpty Ω := not_nonempty_iff.mp hΩ
    rw [Measure.eq_zero_of_isEmpty P, ProbabilityTheory.IndepFun_iff]
    intro _ _ _ _; simp

/-- Independence of `(X^k, Y_{k, Ny})` from the outer oracle draw `ξx k`. -/
theorem indepFun_mgdaOuterStoch
    (hgxTil : StronglyMeasurable (Function.uncurry (Function.uncurry gxTil)))
    (hgyTil : StronglyMeasurable (Function.uncurry (Function.uncurry gyTil)))
    {ξx : ℕ → Ω → Ξx} {ξy : ℕ → ℕ → Ω → Ξy}
    (hξx_meas : ∀ k, Measurable (ξx k)) (hξy_meas : ∀ k j, Measurable (ξy k j))
    (h_indep : ProbabilityTheory.iIndepFun (mgdaJointNoise ξx ξy) P) (k : ℕ) :
    let prev := mgdaIterStoch W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy k
    let Xk : Ω → NetSpace n Ex := fun ω ↦ (prev ω).1
    let Yk : Ω → NetSpace n Ey := fun ω ↦ (prev ω).2
    ProbabilityTheory.IndepFun
      (fun ω ↦ (Xk ω, mgdaInnerStoch W gyTil γy (Ty k) (mgdaOuterClock Ny Tx Ty k)
        Xk Yk (ξy k) Ny ω)) (ξx k) P := by
  by_cases hΩ : Nonempty Ω
  · obtain ⟨ω₀⟩ := hΩ
    let x₀ : Ξx := ξx 0 ω₀
    let y₀ : Ξy := ξy 0 0 ω₀
    let S : Finset (ℕ ⊕ (ℕ × ℕ)) :=
      outerPrefixS Ny k ∪ (Finset.range Ny).image fun j ↦ Sum.inr (k, j)
    let T : Finset (ℕ ⊕ (ℕ × ℕ)) := {Sum.inl k}
    have hdisj : Disjoint S T := by
      rw [Finset.disjoint_singleton_right]
      simp only [S, Finset.mem_union, Finset.mem_image, reduceCtorEq, and_false, exists_false,
        or_false, mem_outerPrefixS_inl_iff]; omega
    have hmeas_joint : ∀ i : ℕ ⊕ (ℕ × ℕ), Measurable (mgdaJointNoise ξx ξy i) := by
      rintro (k' | ⟨k', j'⟩)
      · exact measurable_inl.comp (hξx_meas k')
      · exact measurable_inr.comp (hξy_meas k' j')
    have hraw := h_indep.indepFun_finset S T hdisj hmeas_joint
    let outX : Ξx ⊕ Ξy → Ξx := Sum.elim id (fun _ ↦ x₀)
    let outY : Ξx ⊕ Ξy → Ξy := Sum.elim (fun _ ↦ y₀) id
    have houtX : Measurable outX := measurable_id.sumElim measurable_const
    have houtY : Measurable outY := measurable_const.sumElim measurable_id
    let φ_left : (S → Ξx ⊕ Ξy) → NetSpace n Ex × NetSpace n Ey := fun z ↦
      let xd : Finset.range k → Ξx := fun i ↦
        outX (z ⟨Sum.inl i.1, Finset.mem_union_left _
          (mem_outerPrefixS_inl_iff.2 (Finset.mem_range.1 i.2))⟩)
      let yd : Finset.range k → Finset.range Ny → Ξy := fun i l ↦
        outY (z ⟨Sum.inr (i.1, l.1), Finset.mem_union_left _
          (mem_outerPrefixS_inr_iff.2 ⟨Finset.mem_range.1 i.2, Finset.mem_range.1 l.2⟩)⟩)
      let prev := outerPrefixMap W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ k (xd, yd)
      let yCur : Finset.range Ny → Ξy := fun j ↦
        outY (z ⟨Sum.inr (k, j.1), Finset.mem_union_right _ (Finset.mem_image_of_mem _ j.2)⟩)
      (prev.1, innerPrefixMap W gyTil γy (Ty k) (mgdaOuterClock Ny Tx Ty k) Ny
        (prev.1, prev.2, yCur))
    have hφ_left : Measurable φ_left := by
      have hxd : Measurable (fun (z : S → Ξx ⊕ Ξy) (i : Finset.range k) ↦
          outX (z ⟨Sum.inl i.1, Finset.mem_union_left _
            (mem_outerPrefixS_inl_iff.2 (Finset.mem_range.1 i.2))⟩)) :=
        measurable_pi_iff.2 fun i ↦ houtX.comp (measurable_pi_apply _)
      have hyd : Measurable (fun (z : S → Ξx ⊕ Ξy) (i : Finset.range k) (l : Finset.range Ny) ↦
          outY (z ⟨Sum.inr (i.1, l.1), Finset.mem_union_left _
            (mem_outerPrefixS_inr_iff.2 ⟨Finset.mem_range.1 i.2, Finset.mem_range.1 l.2⟩)⟩)) :=
        measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun l ↦
          houtY.comp (measurable_pi_apply _)
      have hprev := (measurable_outerPrefixMap W γx γy Ny Tx Ty X₀ Y₀ hgxTil hgyTil k).comp
        (hxd.prodMk hyd)
      have hyCur : Measurable (fun (z : S → Ξx ⊕ Ξy) (j : Finset.range Ny) ↦
          outY (z ⟨Sum.inr (k, j.1), Finset.mem_union_right _ (Finset.mem_image_of_mem _ j.2)⟩)) :=
        measurable_pi_iff.2 fun j ↦ houtY.comp (measurable_pi_apply _)
      exact (measurable_fst.comp hprev).prodMk
        ((measurable_innerPrefixMap W γy (Ty k) (mgdaOuterClock Ny Tx Ty k) hgyTil Ny).comp
          ((measurable_fst.comp hprev).prodMk ((measurable_snd.comp hprev).prodMk hyCur)))
    let φ_right : (T → Ξx ⊕ Ξy) → Ξx :=
      fun z ↦ outX (z ⟨Sum.inl k, Finset.mem_singleton_self (Sum.inl k)⟩)
    have hφ_right : Measurable φ_right := houtX.comp (measurable_pi_apply _)
    have hcomp := hraw.comp hφ_left hφ_right
    have heq_l : (φ_left ∘ fun ω (s : S) ↦ mgdaJointNoise ξx ξy s.1 ω) =
        fun ω ↦ ((mgdaIterStoch W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy k ω).1,
          mgdaInnerStoch W gyTil γy (Ty k) (mgdaOuterClock Ny Tx Ty k)
            (fun ω' ↦ (mgdaIterStoch W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy k ω').1)
            (fun ω' ↦ (mgdaIterStoch W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy k ω').2)
            (ξy k) Ny ω) := by
      ext1 ω; dsimp only [Function.comp_def, φ_left, outX, outY]
      simp only [mgdaJointNoise_inl, mgdaJointNoise_inr, Sum.elim_inl, Sum.elim_inr, id_eq]
      rw [← mgdaIterStoch_eq_outerPrefixMap W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy k ω,
        mgdaInnerStoch_eq_prefixMap W gyTil γy (Ty k) (mgdaOuterClock Ny Tx Ty k)]
    have heq_r : (φ_right ∘ fun ω (s : T) ↦ mgdaJointNoise ξx ξy s.1 ω) = ξx k := rfl
    rwa [heq_l, heq_r] at hcomp
  · have : IsEmpty Ω := not_nonempty_iff.mp hΩ
    rw [Measure.eq_zero_of_isEmpty P, ProbabilityTheory.IndepFun_iff]
    intro _ _ _ _; simp

/-- `L²(P)` membership of all outer `(X^k, Y^k)` iterates and pre-consensus steps of
`mgdaIterStoch`. -/
theorem memLp_mgdaIterStoch [IsProbabilityMeasure P]
    {Lxx Lxy Lyx Lyy : Fin n → ℝ} {φ : Fin n → Ex → Ey → ℝ}
    {gx : Fin n → Ex → Ey → Ex} {gy : Fin n → Ex → Ey → Ey} {δ σ : ℝ}
    (hS : IsLocalBlockSmoothFamily Lxx Lxy Lyx Lyy φ gx gy)
    (hOracleX : IsBiasedGradOracle δ σ (Function.uncurry (stackedGradX gx)) Dx
      (Function.uncurry gxTil))
    (hOracleY : IsBiasedGradOracle δ σ (Function.uncurry (stackedGradY gy)) Dy
      (Function.uncurry gyTil))
    (hgxTil : StronglyMeasurable (Function.uncurry (Function.uncurry gxTil)))
    (hgyTil : StronglyMeasurable (Function.uncurry (Function.uncurry gyTil)))
    {ξx : ℕ → Ω → Ξx} {ξy : ℕ → ℕ → Ω → Ξy}
    (hξx_meas : ∀ k, Measurable (ξx k)) (hξy_meas : ∀ k j, Measurable (ξy k j))
    (hξx_law : ∀ k, Measure.map (ξx k) P = Dx) (hξy_law : ∀ k j, Measure.map (ξy k j) P = Dy)
    (h_indep : ProbabilityTheory.iIndepFun (mgdaJointNoise ξx ξy) P) :
    (∀ k, MemLp (fun ω ↦ (mgdaIterStoch W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy k ω).1) 2 P ∧
      MemLp (fun ω ↦ (mgdaIterStoch W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy k ω).2) 2 P) ∧
      (∀ k, MemLp (mgdaOuterStochPreStep W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy k) 2 P) := by
  have : IsProbabilityMeasure Dx :=
    hξx_law 0 ▸ (Measure.isProbabilityMeasure_map_iff (hξx_meas 0).aemeasurable).2 inferInstance
  have houter : ∀ k,
      MemLp (fun ω ↦ (mgdaIterStoch W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy k ω).1) 2 P ∧
        MemLp (fun ω ↦ (mgdaIterStoch W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy k ω).2) 2 P :=
      fun k ↦ by
    induction k with
    | zero => exact ⟨memLp_const X₀, memLp_const Y₀⟩
    | succ k ih =>
      set prev := mgdaIterStoch W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy
      set Xk : Ω → NetSpace n Ex := fun ω ↦ (prev k ω).1
      set Yk : Ω → NetSpace n Ey := fun ω ↦ (prev k ω).2
      have hXk_m : Measurable Xk := measurable_fst.comp
        (measurable_mgdaIterStoch W γx γy Ny Tx Ty X₀ Y₀ hgxTil hgyTil hξx_meas hξy_meas k)
      have hYk_m : Measurable Yk := measurable_snd.comp
        (measurable_mgdaIterStoch W γx γy Ny Tx Ty X₀ Y₀ hgxTil hgyTil hξx_meas hξy_meas k)
      have hY'_L2 : MemLp (mgdaInnerStoch W gyTil γy (Ty k) (mgdaOuterClock Ny Tx Ty k)
          Xk Yk (ξy k) Ny) 2 P :=
        (memLp_mgdaInnerStoch W γy (Ty k) (mgdaOuterClock Ny Tx Ty k) hS hOracleY hgyTil
          hXk_m hYk_m ih.1 ih.2 (hξy_meas k) (hξy_law k)
          (fun j ↦ indepFun_mgdaInnerStoch_at W γx γy Ny Tx Ty X₀ Y₀ hgxTil hgyTil hξx_meas
            hξy_meas h_indep k j)).1 Ny
      have hY'_m : Measurable (mgdaInnerStoch W gyTil γy (Ty k) (mgdaOuterClock Ny Tx Ty k)
          Xk Yk (ξy k) Ny) :=
        measurable_mgdaInnerStoch W γy (Ty k) (mgdaOuterClock Ny Tx Ty k) hgyTil hXk_m hYk_m
          (hξy_meas k) Ny
      have hgx_L2 := memLp_gxTil_comp hS hOracleX hgxTil hXk_m hY'_m ih.1 hY'_L2
        (hξx_meas k) (hξx_law k)
        (indepFun_mgdaOuterStoch W γx γy Ny Tx Ty X₀ Y₀ hgxTil hgyTil hξx_meas hξy_meas
          h_indep k)
      have hZ_L2 : MemLp (mgdaOuterStochPreStep W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy k) 2 P :=
        ih.1.sub (hgx_L2.const_smul γx)
      have hrun := (consensusRunCLM W (mgdaOuterClock Ny Tx Ty k + commClock (Ty k) Ny)
        (Tx k)).comp_memLp' hZ_L2
      have heq : ⇑(consensusRunCLM W (mgdaOuterClock Ny Tx Ty k + commClock (Ty k) Ny) (Tx k)) ∘
          mgdaOuterStochPreStep W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy k =
          fun ω ↦ (prev (k + 1) ω).1 :=
        funext fun ω ↦ (consensusRunCLM_apply W _ _ _).trans
          (mgdaIterStoch_fst_succ_eq_preStep W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy k ω).symm
      rw [heq] at hrun
      exact ⟨hrun, hY'_L2⟩
  refine ⟨houter, fun k ↦ ?_⟩
  set prev := mgdaIterStoch W gxTil gyTil γx γy Ny Tx Ty X₀ Y₀ ξx ξy
  set Xk : Ω → NetSpace n Ex := fun ω ↦ (prev k ω).1
  set Yk : Ω → NetSpace n Ey := fun ω ↦ (prev k ω).2
  have hXk_m : Measurable Xk := measurable_fst.comp
    (measurable_mgdaIterStoch W γx γy Ny Tx Ty X₀ Y₀ hgxTil hgyTil hξx_meas hξy_meas k)
  have hYk_m : Measurable Yk := measurable_snd.comp
    (measurable_mgdaIterStoch W γx γy Ny Tx Ty X₀ Y₀ hgxTil hgyTil hξx_meas hξy_meas k)
  have hY'_L2 := (houter (k + 1)).2
  have hY'_m : Measurable (mgdaInnerStoch W gyTil γy (Ty k) (mgdaOuterClock Ny Tx Ty k)
      Xk Yk (ξy k) Ny) :=
    measurable_mgdaInnerStoch W γy (Ty k) (mgdaOuterClock Ny Tx Ty k) hgyTil hXk_m hYk_m
      (hξy_meas k) Ny
  have hgx_L2 := memLp_gxTil_comp hS hOracleX hgxTil hXk_m hY'_m (houter k).1 hY'_L2
    (hξx_meas k) (hξx_law k)
    (indepFun_mgdaOuterStoch W γx γy Ny Tx Ty X₀ Y₀ hgxTil hgyTil hξx_meas hξy_meas h_indep k)
  exact (houter k).1.sub (hgx_L2.const_smul γx)

/-- Measurability of the final stochastic inner-loop dual polish `mgdaFinalDualStoch`. -/
theorem measurable_mgdaFinalDualStoch (Nx : ℕ)
    (hgxTil : StronglyMeasurable (Function.uncurry (Function.uncurry gxTil)))
    (hgyTil : StronglyMeasurable (Function.uncurry (Function.uncurry gyTil)))
    {ξx : ℕ → Ω → Ξx} {ξy : ℕ → ℕ → Ω → Ξy}
    (hξx_meas : ∀ k, Measurable (ξx k)) (hξy_meas : ∀ k j, Measurable (ξy k j)) :
    Measurable (mgdaFinalDualStoch W gxTil gyTil γx γy Nx Ny Tx Ty X₀ Y₀ ξx ξy) := by
  have hiter := measurable_mgdaIterStoch W γx γy Ny Tx Ty X₀ Y₀ hgxTil hgyTil hξx_meas hξy_meas Nx
  exact measurable_mgdaInnerStoch W γy (Ty Nx) (mgdaOuterClock Ny Tx Ty Nx) hgyTil
    (measurable_fst.comp hiter) (measurable_snd.comp hiter) (hξy_meas Nx) Ny

/-- `L²(P)` membership of `mgdaFinalDualStoch`. -/
theorem memLp_mgdaFinalDualStoch [IsProbabilityMeasure P] (Nx : ℕ)
    {Lxx Lxy Lyx Lyy : Fin n → ℝ} {φ : Fin n → Ex → Ey → ℝ}
    {gx : Fin n → Ex → Ey → Ex} {gy : Fin n → Ex → Ey → Ey} {δ σ : ℝ}
    (hS : IsLocalBlockSmoothFamily Lxx Lxy Lyx Lyy φ gx gy)
    (hOracleX : IsBiasedGradOracle δ σ (Function.uncurry (stackedGradX gx)) Dx
      (Function.uncurry gxTil))
    (hOracleY : IsBiasedGradOracle δ σ (Function.uncurry (stackedGradY gy)) Dy
      (Function.uncurry gyTil))
    (hgxTil : StronglyMeasurable (Function.uncurry (Function.uncurry gxTil)))
    (hgyTil : StronglyMeasurable (Function.uncurry (Function.uncurry gyTil)))
    {ξx : ℕ → Ω → Ξx} {ξy : ℕ → ℕ → Ω → Ξy}
    (hξx_meas : ∀ k, Measurable (ξx k)) (hξy_meas : ∀ k j, Measurable (ξy k j))
    (hξx_law : ∀ k, Measure.map (ξx k) P = Dx) (hξy_law : ∀ k j, Measure.map (ξy k j) P = Dy)
    (h_indep : ProbabilityTheory.iIndepFun (mgdaJointNoise ξx ξy) P) :
    MemLp (mgdaFinalDualStoch W gxTil gyTil γx γy Nx Ny Tx Ty X₀ Y₀ ξx ξy) 2 P := by
  have houter := (memLp_mgdaIterStoch W γx γy Ny Tx Ty X₀ Y₀ hS hOracleX hOracleY hgxTil hgyTil
    hξx_meas hξy_meas hξx_law hξy_law h_indep).1 Nx
  have hiter := measurable_mgdaIterStoch W γx γy Ny Tx Ty X₀ Y₀ hgxTil hgyTil hξx_meas hξy_meas Nx
  exact (memLp_mgdaInnerStoch W γy (Ty Nx) (mgdaOuterClock Ny Tx Ty Nx) hS hOracleY hgyTil
    (measurable_fst.comp hiter) (measurable_snd.comp hiter) houter.1 houter.2 (hξy_meas Nx)
    (hξy_law Nx) (fun j ↦ indepFun_mgdaInnerStoch_at W γx γy Ny Tx Ty X₀ Y₀ hgxTil hgyTil
      hξx_meas hξy_meas h_indep Nx j)).1 Ny

end OuterLoopRegularity
end RegularityAndMoments

end Papers.arxiv_2210_03810
