module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiao Wu, Seungnyun Kim, Byonghyo Shim,
   "Energy-Efficient Power Control and Beamforming for Reconfigurable Intelligent Surface-Aided
   Uplink IoT Networks", arXiv:2203.09090 (v1), https://arxiv.org/abs/2203.09090. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2203_09090.SystemModel

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Computational Complexity Analysis of RCG-JO and SDR Comparison

Formalizes Section IV-B (Eqs. (54)–(57), Table I setup) and Appendix E (Lemma 6, Eqs. (91)–(99))
of Wu–Kim–Shim (`arXiv:2203.09090v1`), giving explicit operation counts, non-asymptotic
polynomial domination bounds, multivariate and 1D asymptotic `IsBigO` / `IsLittleO` estimates,
and non-vacuity separation witnesses:

1. **Per-step flop counts (`FlopDefinitions`)**:
   - Algorithm 2 sub-steps: `gradThetaFlops`, `gradWFlops`, `riemannianProjFlops`, `c1Flops`
     ($\mathcal{C}_1$), `betaFlops` ($\mathcal{C}_2$), `dirUpdateFlops` ($\mathcal{C}_3$),
     `retractUpdateFlops` ($\mathcal{C}_5$), `lineSearchFlops`, `lineSearchStepFlops`
     ($\mathcal{C}_4$), and `alg2IterFlops` ($\mathcal{C}_{(\boldsymbol{\theta}, \mathbf{W})}$).
   - Outer RCG-JO and baseline SDR counts: `lambdaUpdateFlops`
     ($\mathcal{C}_{\boldsymbol{\lambda}}$), `powerLPFlops` ($\mathcal{C}_{\mathbf{p}}$),
     `rcgJoIterFlops` ($\mathcal{C}_{\text{RCG-JO}}$), and `sdrIterFlops`
     ($\mathcal{C}_{\text{SDR}}$).
2. **Non-asymptotic polynomial domination bounds (`PolynomialBounds`)**:
   - Concrete explicit constant upper bounds valid for all `1 ≤ K`, `1 ≤ M`, `1 ≤ N`.
3. **Asymptotic `IsBigO` and `IsLittleO` estimates (`AsymptoticComplexity`)**:
   - Product-filter (`Filter.atTop` on `ℕ × ℕ × ℕ`) `IsBigO` bounds for every step,
     `lemma_6_alg2_complexity`, `rcgJo_complexity_isBigO`, `sdr_complexity_isBigO`, and full 3D
     `rcgJo_isLittleO_sdr`, together with fixed-`(K, M)` (`N → ∞`) and diagonal `(n, n, n)`
     corollaries (`rcgJo_isLittleO_sdr_of_fixed_KM`, `rcgJo_isLittleO_sdr_diag`).
4. **Separation witnesses (`SeparationWitnesses`)**:
   - Strict inequality `rcgJoIterFlops 1 4 N < sdrIterFlops 1 4 N` for all `N : ℕ`, instantiated
     at `N = 4, 16, 32, 64`.

## Main declarations

- `gradThetaFlops`, `gradWFlops`, `riemannianProjFlops`, `c1Flops`, `betaFlops`, `dirUpdateFlops`,
  `retractUpdateFlops`, `lineSearchFlops`, `lineSearchStepFlops`, `alg2IterFlops`,
  `lambdaUpdateFlops`, `powerLPFlops`, `rcgJoIterFlops`, `sdrIterFlops`.
- `c1Flops_le`, `betaFlops_le`, `dirUpdateFlops_le`, `lineSearchStepFlops_le`,
  `retractUpdateFlops_le`, `alg2IterFlops_le`, `rcgJoIterFlops_le`, `sdrIterFlops_le`.
- `c1Flops_isBigO`, `betaFlops_isBigO`, `dirUpdateFlops_isBigO`, `lineSearchStepFlops_isBigO`,
  `retractUpdateFlops_isBigO`, `lemma_6_alg2_complexity`, `lambdaUpdateFlops_isBigO`,
  `powerLPFlops_isBigO`, `rcgJo_complexity_isBigO`, `sdr_complexity_isBigO`,
  `rcgJo_isLittleO_sdr_of_fixed_KM`, `rcgJo_isLittleO_sdr_diag`, `rcgJo_isLittleO_sdr`.
- `rcgJoIterFlops_lt_sdrIterFlops_of_K1_M4`, `rcgJoIterFlops_lt_sdrIterFlops_table_4`,
  `rcgJoIterFlops_lt_sdrIterFlops_table_16`, `rcgJoIterFlops_lt_sdrIterFlops_table_32`,
  `rcgJoIterFlops_lt_sdrIterFlops_table_64`.

## Source correspondence

- `bare_jrnl.tex`: Section IV-B (`L713–774`, Lemma 6 Eq. (54), Eqs. (55)–(57), Table I),
  Appendix E (`L1061–1098`, Eqs. (91)–(99)).
-/

public section

namespace Papers.arxiv_2203_09090

open Asymptotics Filter

/-! ### 1. Per-Step Flop Counts for Algorithm 2, RCG-JO, and SDR -/

section FlopDefinitions

/-- Flop count for computing the Euclidean gradient `∇_θ L(θ)` over `K` IoT devices,
`M` base-station antennas, and `N` RIS elements: `K^2 * N^2 * M + K^2 * N^3`. -/
def gradThetaFlops (K M N : ℕ) : ℕ :=
  K ^ 2 * N ^ 2 * M + K ^ 2 * N ^ 3

/-- Definition of `gradThetaFlops`. -/
theorem gradThetaFlops_def :
    gradThetaFlops = fun K M N ↦ K ^ 2 * N ^ 2 * M + K ^ 2 * N ^ 3 := by
  funext K M N; rw [gradThetaFlops]

/-- Evaluation of `gradThetaFlops`. -/
@[simp]
theorem gradThetaFlops_apply (K M N : ℕ) :
    gradThetaFlops K M N = K ^ 2 * N ^ 2 * M + K ^ 2 * N ^ 3 := by
  rw [gradThetaFlops_def]

/-- Flop count for computing the Euclidean gradient `∇_W L(W)`: `K^2 * N^2 * M + K^2 * M^2`. -/
def gradWFlops (K M N : ℕ) : ℕ :=
  K ^ 2 * N ^ 2 * M + K ^ 2 * M ^ 2

/-- Definition of `gradWFlops`. -/
theorem gradWFlops_def :
    gradWFlops = fun K M N ↦ K ^ 2 * N ^ 2 * M + K ^ 2 * M ^ 2 := by
  funext K M N; rw [gradWFlops]

/-- Evaluation of `gradWFlops`. -/
@[simp]
theorem gradWFlops_apply (K M N : ℕ) :
    gradWFlops K M N = K ^ 2 * N ^ 2 * M + K ^ 2 * M ^ 2 := by
  rw [gradWFlops_def]

/-- Flop count for the tangent-space projections `P_{T_θ}` (length-`N` vector operations) and
`P_{T_W}` (`K` column inner products and updates of length `M`): `3 * (K * M) + 3 * N`. -/
def riemannianProjFlops (K M N : ℕ) : ℕ :=
  3 * (K * M) + 3 * N

/-- Definition of `riemannianProjFlops`. -/
theorem riemannianProjFlops_def :
    riemannianProjFlops = fun K M N ↦ 3 * (K * M) + 3 * N := by
  funext K M N; rw [riemannianProjFlops]

/-- Evaluation of `riemannianProjFlops`. -/
@[simp]
theorem riemannianProjFlops_apply (K M N : ℕ) :
    riemannianProjFlops K M N = 3 * (K * M) + 3 * N := by
  rw [riemannianProjFlops_def]

/-- Total flop count `C₁` for computing the Riemannian gradient `grad_M L(Σ_i)`. -/
def c1Flops (K M N : ℕ) : ℕ :=
  gradThetaFlops K M N + gradWFlops K M N + riemannianProjFlops K M N

/-- Definition of `c1Flops`. -/
theorem c1Flops_def :
    c1Flops = fun K M N ↦
      gradThetaFlops K M N + gradWFlops K M N + riemannianProjFlops K M N := by
  funext K M N; rw [c1Flops]

/-- Evaluation of `c1Flops`. -/
@[simp]
theorem c1Flops_apply (K M N : ℕ) :
    c1Flops K M N = gradThetaFlops K M N + gradWFlops K M N + riemannianProjFlops K M N := by
  rw [c1Flops_def]

/-- Flop count `C₂` for the Fletcher–Reeves conjugate parameter
`β_i = ‖grad_M L(Σ_i)‖^2 / ‖grad_M L(Σ_{i-1})‖^2`: `2 * (N + K * M) + 1`. -/
def betaFlops (K M N : ℕ) : ℕ :=
  2 * (N + K * M) + 1

/-- Definition of `betaFlops`. -/
theorem betaFlops_def :
    betaFlops = fun K M N ↦ 2 * (N + K * M) + 1 := by
  funext K M N; rw [betaFlops]

/-- Evaluation of `betaFlops`. -/
@[simp]
theorem betaFlops_apply (K M N : ℕ) :
    betaFlops K M N = 2 * (N + K * M) + 1 := by
  rw [betaFlops_def]

/-- Flop count `C₃` for updating the Riemannian conjugate direction
`D_i = -grad_M L(Σ_i) + β_i P_{T_{Σ_i} M}(D_{i-1})`. -/
def dirUpdateFlops (K M N : ℕ) : ℕ :=
  riemannianProjFlops K M N + 2 * (N + K * M)

/-- Definition of `dirUpdateFlops`. -/
theorem dirUpdateFlops_def :
    dirUpdateFlops = fun K M N ↦ riemannianProjFlops K M N + 2 * (N + K * M) := by
  funext K M N; rw [dirUpdateFlops]

/-- Evaluation of `dirUpdateFlops`. -/
@[simp]
theorem dirUpdateFlops_apply (K M N : ℕ) :
    dirUpdateFlops K M N = riemannianProjFlops K M N + 2 * (N + K * M) := by
  rw [dirUpdateFlops_def]

/-- Flop count `C₅` for computing the retraction `R_{Σ_i}(α_i D_i)` and updating `Σ_i`:
`K^2 * M + N`. -/
def retractUpdateFlops (K M N : ℕ) : ℕ :=
  K ^ 2 * M + N

/-- Definition of `retractUpdateFlops`. -/
theorem retractUpdateFlops_def :
    retractUpdateFlops = fun K M N ↦ K ^ 2 * M + N := by
  funext K M N; rw [retractUpdateFlops]

/-- Evaluation of `retractUpdateFlops`. -/
@[simp]
theorem retractUpdateFlops_apply (K M N : ℕ) :
    retractUpdateFlops K M N = K ^ 2 * M + N := by
  rw [retractUpdateFlops_def]

/-- Flop count `C₄` for `L_ls` backtracking line-search trials, each evaluating the retraction,
the Riemannian gradient `grad_M L`, and the two Lagrangian objective evaluations. -/
def lineSearchFlops (L_ls K M N : ℕ) : ℕ :=
  L_ls * (retractUpdateFlops K M N + c1Flops K M N + 2 * (K ^ 2 * N ^ 2 * M))

/-- Definition of `lineSearchFlops`. -/
theorem lineSearchFlops_def :
    lineSearchFlops = fun L_ls K M N ↦
      L_ls * (retractUpdateFlops K M N + c1Flops K M N + 2 * (K ^ 2 * N ^ 2 * M)) := by
  funext L_ls K M N; rw [lineSearchFlops]

/-- Evaluation of `lineSearchFlops`. -/
@[simp]
theorem lineSearchFlops_apply (L_ls K M N : ℕ) :
    lineSearchFlops L_ls K M N =
      L_ls * (retractUpdateFlops K M N + c1Flops K M N + 2 * (K ^ 2 * N ^ 2 * M)) := by
  rw [lineSearchFlops_def]

/-- Single-trial line-search flop count (`L_ls = 1`). -/
def lineSearchStepFlops (K M N : ℕ) : ℕ :=
  lineSearchFlops 1 K M N

/-- Definition of `lineSearchStepFlops`. -/
theorem lineSearchStepFlops_def :
    lineSearchStepFlops = fun K M N ↦ lineSearchFlops 1 K M N := by
  funext K M N; rw [lineSearchStepFlops]

/-- Evaluation of `lineSearchStepFlops`. -/
@[simp]
theorem lineSearchStepFlops_apply (K M N : ℕ) :
    lineSearchStepFlops K M N = lineSearchFlops 1 K M N := by
  rw [lineSearchStepFlops_def]

/-- Total flop count `C_{(θ, W)}` of one inner iteration of the manifold optimization
algorithm. -/
def alg2IterFlops (K M N : ℕ) : ℕ :=
  c1Flops K M N + betaFlops K M N + dirUpdateFlops K M N + lineSearchStepFlops K M N +
    retractUpdateFlops K M N

/-- Definition of `alg2IterFlops`. -/
theorem alg2IterFlops_def :
    alg2IterFlops = fun K M N ↦
      c1Flops K M N + betaFlops K M N + dirUpdateFlops K M N + lineSearchStepFlops K M N +
        retractUpdateFlops K M N := by
  funext K M N; rw [alg2IterFlops]

/-- Evaluation of `alg2IterFlops`. -/
@[simp]
theorem alg2IterFlops_apply (K M N : ℕ) :
    alg2IterFlops K M N =
      c1Flops K M N + betaFlops K M N + dirUpdateFlops K M N + lineSearchStepFlops K M N +
        retractUpdateFlops K M N := by
  rw [alg2IterFlops_def]

/-- Flop count `C_λ` for the dual-subgradient multiplier update: `K^2 * N^2 * M + 3 * K`. -/
def lambdaUpdateFlops (K M N : ℕ) : ℕ :=
  K ^ 2 * N ^ 2 * M + 3 * K

/-- Definition of `lambdaUpdateFlops`. -/
theorem lambdaUpdateFlops_def :
    lambdaUpdateFlops = fun K M N ↦ K ^ 2 * N ^ 2 * M + 3 * K := by
  funext K M N; rw [lambdaUpdateFlops]

/-- Evaluation of `lambdaUpdateFlops`. -/
@[simp]
theorem lambdaUpdateFlops_apply (K M N : ℕ) :
    lambdaUpdateFlops K M N = K ^ 2 * N ^ 2 * M + 3 * K := by
  rw [lambdaUpdateFlops_def]

/-- Flop count `C_p` for evaluating the channel gains `A_{j,k}` and solving the `K`-variable
transmit-power linear program: `K^2 * N^2 * M + K^3`. -/
def powerLPFlops (K M N : ℕ) : ℕ :=
  K ^ 2 * N ^ 2 * M + K ^ 3

/-- Definition of `powerLPFlops`. -/
theorem powerLPFlops_def :
    powerLPFlops = fun K M N ↦ K ^ 2 * N ^ 2 * M + K ^ 3 := by
  funext K M N; rw [powerLPFlops]

/-- Evaluation of `powerLPFlops`. -/
@[simp]
theorem powerLPFlops_apply (K M N : ℕ) :
    powerLPFlops K M N = K ^ 2 * N ^ 2 * M + K ^ 3 := by
  rw [powerLPFlops_def]

/-- Overall per-iteration flop count `C_{RCG-JO}` combining manifold optimization, dual
multiplier update, and power LP solve. -/
def rcgJoIterFlops (K M N : ℕ) : ℕ :=
  alg2IterFlops K M N + lambdaUpdateFlops K M N + powerLPFlops K M N

/-- Definition of `rcgJoIterFlops`. -/
theorem rcgJoIterFlops_def :
    rcgJoIterFlops = fun K M N ↦
      alg2IterFlops K M N + lambdaUpdateFlops K M N + powerLPFlops K M N := by
  funext K M N; rw [rcgJoIterFlops]

/-- Evaluation of `rcgJoIterFlops`. -/
@[simp]
theorem rcgJoIterFlops_apply (K M N : ℕ) :
    rcgJoIterFlops K M N =
      alg2IterFlops K M N + lambdaUpdateFlops K M N + powerLPFlops K M N := by
  rw [rcgJoIterFlops_def]

/-- Overall per-iteration flop count `C_{SDR}` for the baseline SDR scheme: worst-case
semidefinite relaxation costs `N^6` and `K^6 * M^6` plus `powerLPFlops`. -/
def sdrIterFlops (K M N : ℕ) : ℕ :=
  N ^ 6 + K ^ 6 * M ^ 6 + powerLPFlops K M N

/-- Definition of `sdrIterFlops`. -/
theorem sdrIterFlops_def :
    sdrIterFlops = fun K M N ↦ N ^ 6 + K ^ 6 * M ^ 6 + powerLPFlops K M N := by
  funext K M N; rw [sdrIterFlops]

/-- Evaluation of `sdrIterFlops`. -/
@[simp]
theorem sdrIterFlops_apply (K M N : ℕ) :
    sdrIterFlops K M N = N ^ 6 + K ^ 6 * M ^ 6 + powerLPFlops K M N := by
  rw [sdrIterFlops_def]

end FlopDefinitions

/-! ### 2. Explicit Non-Asymptotic Polynomial Domination Bounds -/

section PolynomialBounds

private lemma mul_le_sq_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a * b ≤ a ^ 2 * b ^ 2 := by
  have h1 : a ≤ a ^ 2 := by nlinarith
  have h2 : b ≤ b ^ 2 := by nlinarith
  exact Nat.mul_le_mul h1 h2

private lemma le_sq_mul_cube {a b : ℕ} (ha : 1 ≤ a) :
    b ≤ a ^ 2 * b ^ 3 := by
  have ha2 : 1 ≤ a ^ 2 := Nat.one_le_pow 2 a ha
  have hb3 : b ≤ b ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) b
  calc
    b ≤ 1 * b ^ 3 := by simpa using hb3
    _ ≤ a ^ 2 * b ^ 3 := Nat.mul_le_mul_right _ ha2

/-- Exact bound for `riemannianProjFlops`: `3 * (K * M) + 3 * N ≤ 3 * (K * M + N)`. -/
theorem riemannianProjFlops_le (K M N : ℕ) :
    riemannianProjFlops K M N ≤ 3 * (K * M + N) := by
  simp only [riemannianProjFlops_apply]
  omega

/-- Non-asymptotic domination bound for `c1Flops` when `1 ≤ K`, `1 ≤ M`. -/
theorem c1Flops_le {K M N : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) :
    c1Flops K M N ≤ 4 * (K ^ 2 * N ^ 2 * M + K ^ 2 * N ^ 3 + K ^ 2 * M ^ 2) := by
  have hKM : K * M ≤ K ^ 2 * M ^ 2 := mul_le_sq_mul hK hM
  have hN3 : N ≤ K ^ 2 * N ^ 3 := le_sq_mul_cube hK
  simp only [c1Flops_apply, gradThetaFlops_apply, gradWFlops_apply, riemannianProjFlops_apply]
  omega

/-- Non-asymptotic domination bound for `betaFlops` when `1 ≤ K`, `1 ≤ N`. -/
theorem betaFlops_le {K M N : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) :
    betaFlops K M N ≤ 3 * (K ^ 2 * N + K ^ 2 * M) := by
  have hK2 : 1 ≤ K ^ 2 := Nat.one_le_pow 2 K hK
  have hN_le : N ≤ K ^ 2 * N := Nat.le_mul_of_pos_left N hK2
  have h1_le : 1 ≤ K ^ 2 * N := Nat.le_trans hN hN_le
  have hK_le : K ≤ K ^ 2 := by nlinarith
  have hKM_le : K * M ≤ K ^ 2 * M := Nat.mul_le_mul_right M hK_le
  simp only [betaFlops_apply]
  omega

/-- Non-asymptotic domination bound for `dirUpdateFlops` when `1 ≤ K`. -/
theorem dirUpdateFlops_le {K M N : ℕ} (hK : 1 ≤ K) :
    dirUpdateFlops K M N ≤ 5 * (K ^ 2 * M + K * N) := by
  have hK_le : K ≤ K ^ 2 := by nlinarith
  have hKM_le : K * M ≤ K ^ 2 * M := Nat.mul_le_mul_right M hK_le
  have hN_le : N ≤ K * N := Nat.le_mul_of_pos_left N hK
  simp only [dirUpdateFlops_apply, riemannianProjFlops_apply]
  omega

/-- Non-asymptotic domination bound for `retractUpdateFlops`. -/
theorem retractUpdateFlops_le (K M N : ℕ) :
    retractUpdateFlops K M N ≤ K ^ 2 * M + N := by
  simp only [retractUpdateFlops_apply, le_refl]

private lemma retractUpdateFlops_le_dom {K M : ℕ} (N : ℕ) (hK : 1 ≤ K) :
    retractUpdateFlops K M N ≤ K ^ 2 * M ^ 2 + K ^ 2 * N ^ 3 := by
  have hM_le : M ≤ M ^ 2 := by nlinarith
  have hKM_le : K ^ 2 * M ≤ K ^ 2 * M ^ 2 := Nat.mul_le_mul_left _ hM_le
  have hN3 : N ≤ K ^ 2 * N ^ 3 := le_sq_mul_cube hK
  simp only [retractUpdateFlops_apply]
  omega

/-- Non-asymptotic domination bound for `lineSearchFlops` with `L_ls` backtracking trials. -/
theorem lineSearchFlops_le (L_ls : ℕ) {K M N : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) :
    lineSearchFlops L_ls K M N ≤
      5 * L_ls * (K ^ 2 * N ^ 2 * M + K ^ 2 * N ^ 3 + K ^ 2 * M ^ 2) := by
  have hret := retractUpdateFlops_le_dom (M := M) N hK
  have hKM : K * M ≤ K ^ 2 * M ^ 2 := mul_le_sq_mul hK hM
  have hN3 : N ≤ K ^ 2 * N ^ 3 := le_sq_mul_cube hK
  have hstep : retractUpdateFlops K M N + c1Flops K M N + 2 * (K ^ 2 * N ^ 2 * M) ≤
      5 * (K ^ 2 * N ^ 2 * M + K ^ 2 * N ^ 3 + K ^ 2 * M ^ 2) := by
    simp only [c1Flops_apply, gradThetaFlops_apply, gradWFlops_apply, riemannianProjFlops_apply]
    omega
  simp only [lineSearchFlops_apply]
  calc
    L_ls * (retractUpdateFlops K M N + c1Flops K M N + 2 * (K ^ 2 * N ^ 2 * M))
      ≤ L_ls * (5 * (K ^ 2 * N ^ 2 * M + K ^ 2 * N ^ 3 + K ^ 2 * M ^ 2)) :=
        Nat.mul_le_mul_left L_ls hstep
    _ = 5 * L_ls * (K ^ 2 * N ^ 2 * M + K ^ 2 * N ^ 3 + K ^ 2 * M ^ 2) := by ring

/-- Non-asymptotic domination bound for `lineSearchStepFlops` when `1 ≤ K`, `1 ≤ M`. -/
theorem lineSearchStepFlops_le {K M N : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) :
    lineSearchStepFlops K M N ≤ 5 * (K ^ 2 * N ^ 2 * M + K ^ 2 * N ^ 3 + K ^ 2 * M ^ 2) := by
  simpa [lineSearchStepFlops_apply] using lineSearchFlops_le 1 hK hM

/-- Non-asymptotic domination bound for `alg2IterFlops` when `1 ≤ K`, `1 ≤ M`, `1 ≤ N`. -/
theorem alg2IterFlops_le {K M N : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) (hN : 1 ≤ N) :
    alg2IterFlops K M N ≤ 18 * (K ^ 2 * N ^ 2 * M + K ^ 2 * N ^ 3 + K ^ 2 * M ^ 2) := by
  have hc1 := c1Flops_le (N := N) hK hM
  have hls := lineSearchStepFlops_le (N := N) hK hM
  have hret := retractUpdateFlops_le_dom (M := M) N hK
  have hKM : K * M ≤ K ^ 2 * M ^ 2 := mul_le_sq_mul hK hM
  have hN3 : N ≤ K ^ 2 * N ^ 3 := le_sq_mul_cube hK
  have h1_le : 1 ≤ K ^ 2 * N ^ 3 := hN.trans hN3
  have hbeta : betaFlops K M N ≤ 2 * (K ^ 2 * M ^ 2) + 3 * (K ^ 2 * N ^ 3) := by
    simp only [betaFlops_apply]
    omega
  have hdir : dirUpdateFlops K M N ≤ 5 * (K ^ 2 * M ^ 2) + 5 * (K ^ 2 * N ^ 3) := by
    simp only [dirUpdateFlops_apply, riemannianProjFlops_apply]
    omega
  simp only [alg2IterFlops_apply]
  omega

/-- Non-asymptotic domination bound for `lambdaUpdateFlops` when `1 ≤ K`, `1 ≤ M`, `1 ≤ N`. -/
theorem lambdaUpdateFlops_le {K M N : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) (hN : 1 ≤ N) :
    lambdaUpdateFlops K M N ≤ 4 * (K ^ 2 * N ^ 2 * M) := by
  have hK2 : K ≤ K ^ 2 := by nlinarith
  have hN2 : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N hN
  have hK_le : K ≤ K ^ 2 * N ^ 2 * M := by
    calc
      K ≤ K ^ 2 := hK2
      _ ≤ K ^ 2 * (N ^ 2 * M) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hN2 hM)
      _ = K ^ 2 * N ^ 2 * M := by ring
  simp only [lambdaUpdateFlops_apply]
  omega

/-- Exact identity bound for `powerLPFlops`: `powerLPFlops K M N ≤ K^2 * N^2 * M + K^3`. -/
theorem powerLPFlops_le (K M N : ℕ) :
    powerLPFlops K M N ≤ K ^ 2 * N ^ 2 * M + K ^ 3 := by
  simp only [powerLPFlops_apply, le_refl]

/-- Non-asymptotic domination bound for `rcgJoIterFlops` when `1 ≤ K`, `1 ≤ M`, `1 ≤ N`. -/
theorem rcgJoIterFlops_le {K M N : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) (hN : 1 ≤ N) :
    rcgJoIterFlops K M N ≤
      23 * (K ^ 2 * N ^ 2 * M + K ^ 3 + K ^ 2 * N ^ 3 + K ^ 2 * M ^ 2) := by
  have halg2 := alg2IterFlops_le hK hM hN
  have hlam := lambdaUpdateFlops_le hK hM hN
  have hlp := powerLPFlops_le K M N
  simp only [rcgJoIterFlops_apply]
  omega

/-- Non-asymptotic domination bound for `sdrIterFlops` when `1 ≤ K`, `1 ≤ M`. -/
theorem sdrIterFlops_le {K M N : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) :
    sdrIterFlops K M N ≤ 2 * (K ^ 2 * N ^ 2 * M + N ^ 6 + K ^ 6 * M ^ 6) := by
  have hK36 : K ^ 3 ≤ K ^ 6 := Nat.pow_le_pow_right hK (by decide)
  have hM6 : 1 ≤ M ^ 6 := Nat.one_le_pow 6 M hM
  have hK3_le : K ^ 3 ≤ K ^ 6 * M ^ 6 := by
    calc
      K ^ 3 ≤ K ^ 6 := hK36
      _ ≤ K ^ 6 * M ^ 6 := Nat.le_mul_of_pos_right _ hM6
  simp only [sdrIterFlops_apply, powerLPFlops_apply]
  omega

/-- Fixed-`(K, M)` cubic domination in `N` for `alg2IterFlops` (`1 ≤ K`, `1 ≤ M`, `1 ≤ N`). -/
theorem alg2IterFlops_le_of_fixed_KM {K M N : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) (hN : 1 ≤ N) :
    alg2IterFlops K M N ≤ 18 * (K ^ 2 * M + K ^ 2 + K ^ 2 * M ^ 2) * N ^ 3 := by
  have halg2 := alg2IterFlops_le hK hM hN
  have hN23 : N ^ 2 ≤ N ^ 3 := by nlinarith
  have hN3 : 1 ≤ N ^ 3 := Nat.one_le_pow 3 N hN
  have h1 : K ^ 2 * N ^ 2 * M ≤ K ^ 2 * M * N ^ 3 := by
    calc
      K ^ 2 * N ^ 2 * M = K ^ 2 * M * N ^ 2 := by ring
      _ ≤ K ^ 2 * M * N ^ 3 := Nat.mul_le_mul_left _ hN23
  have h2 : K ^ 2 * M ^ 2 ≤ K ^ 2 * M ^ 2 * N ^ 3 := Nat.le_mul_of_pos_right _ hN3
  have hsum : K ^ 2 * N ^ 2 * M + K ^ 2 * N ^ 3 + K ^ 2 * M ^ 2 ≤
      (K ^ 2 * M + K ^ 2 + K ^ 2 * M ^ 2) * N ^ 3 := by
    calc
      K ^ 2 * N ^ 2 * M + K ^ 2 * N ^ 3 + K ^ 2 * M ^ 2
        ≤ K ^ 2 * M * N ^ 3 + K ^ 2 * N ^ 3 + K ^ 2 * M ^ 2 * N ^ 3 := by omega
      _ = (K ^ 2 * M + K ^ 2 + K ^ 2 * M ^ 2) * N ^ 3 := by ring
  calc
    alg2IterFlops K M N ≤ 18 * (K ^ 2 * N ^ 2 * M + K ^ 2 * N ^ 3 + K ^ 2 * M ^ 2) := halg2
    _ ≤ 18 * ((K ^ 2 * M + K ^ 2 + K ^ 2 * M ^ 2) * N ^ 3) := Nat.mul_le_mul_left 18 hsum
    _ = 18 * (K ^ 2 * M + K ^ 2 + K ^ 2 * M ^ 2) * N ^ 3 := by ring

/-- Fixed-`(K, M)` cubic domination in `N` for `rcgJoIterFlops` (`1 ≤ K`, `1 ≤ M`, `1 ≤ N`). -/
theorem rcgJoIterFlops_le_of_fixed_KM {K M N : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) (hN : 1 ≤ N) :
    rcgJoIterFlops K M N ≤ 23 * (K ^ 2 * M + K ^ 3 + K ^ 2 + K ^ 2 * M ^ 2) * N ^ 3 := by
  have hrcg := rcgJoIterFlops_le hK hM hN
  have hN23 : N ^ 2 ≤ N ^ 3 := by nlinarith
  have hN3 : 1 ≤ N ^ 3 := Nat.one_le_pow 3 N hN
  have h1 : K ^ 2 * N ^ 2 * M ≤ K ^ 2 * M * N ^ 3 := by
    calc
      K ^ 2 * N ^ 2 * M = K ^ 2 * M * N ^ 2 := by ring
      _ ≤ K ^ 2 * M * N ^ 3 := Nat.mul_le_mul_left _ hN23
  have h2 : K ^ 3 ≤ K ^ 3 * N ^ 3 := Nat.le_mul_of_pos_right _ hN3
  have h3 : K ^ 2 * M ^ 2 ≤ K ^ 2 * M ^ 2 * N ^ 3 := Nat.le_mul_of_pos_right _ hN3
  have hsum : K ^ 2 * N ^ 2 * M + K ^ 3 + K ^ 2 * N ^ 3 + K ^ 2 * M ^ 2 ≤
      (K ^ 2 * M + K ^ 3 + K ^ 2 + K ^ 2 * M ^ 2) * N ^ 3 := by
    calc
      K ^ 2 * N ^ 2 * M + K ^ 3 + K ^ 2 * N ^ 3 + K ^ 2 * M ^ 2
        ≤ K ^ 2 * M * N ^ 3 + K ^ 3 * N ^ 3 + K ^ 2 * N ^ 3 + K ^ 2 * M ^ 2 * N ^ 3 := by omega
      _ = (K ^ 2 * M + K ^ 3 + K ^ 2 + K ^ 2 * M ^ 2) * N ^ 3 := by ring
  calc
    rcgJoIterFlops K M N
      ≤ 23 * (K ^ 2 * N ^ 2 * M + K ^ 3 + K ^ 2 * N ^ 3 + K ^ 2 * M ^ 2) := hrcg
    _ ≤ 23 * ((K ^ 2 * M + K ^ 3 + K ^ 2 + K ^ 2 * M ^ 2) * N ^ 3) := Nat.mul_le_mul_left 23 hsum
    _ = 23 * (K ^ 2 * M + K ^ 3 + K ^ 2 + K ^ 2 * M ^ 2) * N ^ 3 := by ring

end PolynomialBounds

/-! ### 3. Asymptotic `IsBigO` and `IsLittleO` Theorems -/

section AsymptoticComplexity

private lemma isBigO_natCast_of_eventually_le {α : Type*} {l : Filter α}
    {f g : α → ℕ} (C : ℕ) (h : ∀ᶠ x in l, f x ≤ C * g x) :
    (fun x ↦ (f x : ℝ)) =O[l] (fun x ↦ (g x : ℝ)) := by
  refine IsBigO.of_bound (C : ℝ) (h.mono fun x hx ↦ ?_)
  rw [Real.norm_natCast, Real.norm_natCast]
  exact_mod_cast hx

private lemma eventually_one_le_prod3 :
    ∀ᶠ p : ℕ × ℕ × ℕ in atTop, 1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2 := by
  refine (eventually_ge_atTop ((1 : ℕ), (1 : ℕ), (1 : ℕ))).mono fun p hp ↦ ?_
  exact ⟨hp.1, hp.2.1, hp.2.2⟩

private lemma natCast_pow_isLittleO_pow {p q : ℕ} (hpq : p < q) :
    (fun n : ℕ ↦ ((n ^ p : ℕ) : ℝ)) =o[atTop] (fun n : ℕ ↦ ((n ^ q : ℕ) : ℝ)) := by
  refine isLittleO_iff.mpr fun c hc ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / c)
  refine (eventually_ge_atTop (max N 1)).mono fun n hn ↦ ?_
  rw [Real.norm_natCast, Real.norm_natCast]
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hcn : 1 ≤ c * (n : ℝ) := by
    have hdiv : 1 / c ≤ (n : ℝ) := le_trans hN.le (by exact_mod_cast (le_max_left N 1).trans hn)
    have h1 : 1 ≤ (n : ℝ) * c := (div_le_iff₀ hc).mp hdiv
    linarith
  have hnp_nonneg : (0 : ℝ) ≤ (n : ℝ) ^ p := pow_nonneg hn_pos.le p
  have hpow : ((n ^ (p + 1) : ℕ) : ℝ) ≤ ((n ^ q : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right hn1 hpq
  push_cast
  calc
    (n : ℝ) ^ p = (n : ℝ) ^ p * 1 := (mul_one _).symm
    _ ≤ (n : ℝ) ^ p * (c * (n : ℝ)) := mul_le_mul_of_nonneg_left hcn hnp_nonneg
    _ = c * (n : ℝ) ^ (p + 1) := by ring
    _ ≤ c * (n : ℝ) ^ q := mul_le_mul_of_nonneg_left (by exact_mod_cast hpow) hc.le

/-- `riemannianProjFlops` is `O(K * M + N)` on `ℕ × ℕ × ℕ`. -/
theorem riemannianProjFlops_isBigO :
    (fun p : ℕ × ℕ × ℕ ↦ (riemannianProjFlops p.1 p.2.1 p.2.2 : ℝ)) =O[atTop]
      (fun p ↦ ((p.1 * p.2.1 + p.2.2 : ℕ) : ℝ)) :=
  isBigO_natCast_of_eventually_le 3
    (Eventually.of_forall fun p ↦ riemannianProjFlops_le p.1 p.2.1 p.2.2)

/-- `c1Flops` is `O(K^2 * N^2 * M + K^2 * N^3 + K^2 * M^2)` on `ℕ × ℕ × ℕ`. -/
theorem c1Flops_isBigO :
    (fun p : ℕ × ℕ × ℕ ↦ (c1Flops p.1 p.2.1 p.2.2 : ℝ)) =O[atTop]
      (fun p ↦ ((p.1 ^ 2 * p.2.2 ^ 2 * p.2.1 + p.1 ^ 2 * p.2.2 ^ 3 +
        p.1 ^ 2 * p.2.1 ^ 2 : ℕ) : ℝ)) :=
  isBigO_natCast_of_eventually_le 4
    (eventually_one_le_prod3.mono fun _ ⟨hK, hM, _⟩ ↦ c1Flops_le hK hM)

/-- `betaFlops` is `O(K^2 * N + K^2 * M)` on `ℕ × ℕ × ℕ`. -/
theorem betaFlops_isBigO :
    (fun p : ℕ × ℕ × ℕ ↦ (betaFlops p.1 p.2.1 p.2.2 : ℝ)) =O[atTop]
      (fun p ↦ ((p.1 ^ 2 * p.2.2 + p.1 ^ 2 * p.2.1 : ℕ) : ℝ)) :=
  isBigO_natCast_of_eventually_le 3
    (eventually_one_le_prod3.mono fun _ ⟨hK, _, hN⟩ ↦ betaFlops_le hK hN)

/-- `dirUpdateFlops` is `O(K^2 * M + K * N)` on `ℕ × ℕ × ℕ`. -/
theorem dirUpdateFlops_isBigO :
    (fun p : ℕ × ℕ × ℕ ↦ (dirUpdateFlops p.1 p.2.1 p.2.2 : ℝ)) =O[atTop]
      (fun p ↦ ((p.1 ^ 2 * p.2.1 + p.1 * p.2.2 : ℕ) : ℝ)) :=
  isBigO_natCast_of_eventually_le 5
    (eventually_one_le_prod3.mono fun _ ⟨hK, _, _⟩ ↦ dirUpdateFlops_le hK)

/-- `lineSearchFlops` with `L_ls` trials is `O(L_ls * (K^2 * N^2 * M + K^2 * N^3 + K^2 * M^2))`
on `ℕ × ℕ × ℕ`. -/
theorem lineSearchFlops_isBigO (L_ls : ℕ) :
    (fun p : ℕ × ℕ × ℕ ↦ (lineSearchFlops L_ls p.1 p.2.1 p.2.2 : ℝ)) =O[atTop]
      (fun p ↦ ((L_ls * (p.1 ^ 2 * p.2.2 ^ 2 * p.2.1 + p.1 ^ 2 * p.2.2 ^ 3 +
        p.1 ^ 2 * p.2.1 ^ 2) : ℕ) : ℝ)) := by
  refine isBigO_natCast_of_eventually_le 5 (eventually_one_le_prod3.mono fun p ⟨hK, hM, _⟩ ↦ ?_)
  simpa [mul_assoc] using lineSearchFlops_le L_ls hK hM

/-- `lineSearchStepFlops` is `O(K^2 * N^2 * M + K^2 * N^3 + K^2 * M^2)` on `ℕ × ℕ × ℕ`. -/
theorem lineSearchStepFlops_isBigO :
    (fun p : ℕ × ℕ × ℕ ↦ (lineSearchStepFlops p.1 p.2.1 p.2.2 : ℝ)) =O[atTop]
      (fun p ↦ ((p.1 ^ 2 * p.2.2 ^ 2 * p.2.1 + p.1 ^ 2 * p.2.2 ^ 3 +
        p.1 ^ 2 * p.2.1 ^ 2 : ℕ) : ℝ)) :=
  isBigO_natCast_of_eventually_le 5
    (eventually_one_le_prod3.mono fun _ ⟨hK, hM, _⟩ ↦ lineSearchStepFlops_le hK hM)

/-- `retractUpdateFlops` is `O(K^2 * M + N)` on `ℕ × ℕ × ℕ`. -/
theorem retractUpdateFlops_isBigO :
    (fun p : ℕ × ℕ × ℕ ↦ (retractUpdateFlops p.1 p.2.1 p.2.2 : ℝ)) =O[atTop]
      (fun p ↦ ((p.1 ^ 2 * p.2.1 + p.2.2 : ℕ) : ℝ)) :=
  isBigO_natCast_of_eventually_le 1 (Eventually.of_forall fun _ ↦ by simp)

/-- Computational complexity of one iteration of manifold optimization:
`alg2IterFlops K M N = O(K^2 * N^2 * M + K^2 * N^3 + K^2 * M^2)` on `ℕ × ℕ × ℕ`. -/
theorem lemma_6_alg2_complexity :
    (fun p : ℕ × ℕ × ℕ ↦ (alg2IterFlops p.1 p.2.1 p.2.2 : ℝ)) =O[atTop]
      (fun p ↦ ((p.1 ^ 2 * p.2.2 ^ 2 * p.2.1 + p.1 ^ 2 * p.2.2 ^ 3 +
        p.1 ^ 2 * p.2.1 ^ 2 : ℕ) : ℝ)) :=
  isBigO_natCast_of_eventually_le 18
    (eventually_one_le_prod3.mono fun _ ⟨hK, hM, hN⟩ ↦ alg2IterFlops_le hK hM hN)

/-- `lambdaUpdateFlops` is `O(K^2 * N^2 * M)` on `ℕ × ℕ × ℕ`. -/
theorem lambdaUpdateFlops_isBigO :
    (fun p : ℕ × ℕ × ℕ ↦ (lambdaUpdateFlops p.1 p.2.1 p.2.2 : ℝ)) =O[atTop]
      (fun p ↦ ((p.1 ^ 2 * p.2.2 ^ 2 * p.2.1 : ℕ) : ℝ)) :=
  isBigO_natCast_of_eventually_le 4
    (eventually_one_le_prod3.mono fun _ ⟨hK, hM, hN⟩ ↦ lambdaUpdateFlops_le hK hM hN)

/-- `powerLPFlops` is `O(K^2 * N^2 * M + K^3)` on `ℕ × ℕ × ℕ`. -/
theorem powerLPFlops_isBigO :
    (fun p : ℕ × ℕ × ℕ ↦ (powerLPFlops p.1 p.2.1 p.2.2 : ℝ)) =O[atTop]
      (fun p ↦ ((p.1 ^ 2 * p.2.2 ^ 2 * p.2.1 + p.1 ^ 3 : ℕ) : ℝ)) :=
  isBigO_natCast_of_eventually_le 1 (Eventually.of_forall fun _ ↦ by simp)

/-- Overall RCG-JO per-iteration complexity:
`rcgJoIterFlops K M N = O(K^2 * N^2 * M + K^3 + K^2 * N^3 + K^2 * M^2)` on `ℕ × ℕ × ℕ`. -/
theorem rcgJo_complexity_isBigO :
    (fun p : ℕ × ℕ × ℕ ↦ (rcgJoIterFlops p.1 p.2.1 p.2.2 : ℝ)) =O[atTop]
      (fun p ↦ ((p.1 ^ 2 * p.2.2 ^ 2 * p.2.1 + p.1 ^ 3 + p.1 ^ 2 * p.2.2 ^ 3 +
        p.1 ^ 2 * p.2.1 ^ 2 : ℕ) : ℝ)) :=
  isBigO_natCast_of_eventually_le 23
    (eventually_one_le_prod3.mono fun _ ⟨hK, hM, hN⟩ ↦ rcgJoIterFlops_le hK hM hN)

/-- Baseline SDR per-iteration complexity:
`sdrIterFlops K M N = O(K^2 * N^2 * M + N^6 + K^6 * M^6)` on `ℕ × ℕ × ℕ`. -/
theorem sdr_complexity_isBigO :
    (fun p : ℕ × ℕ × ℕ ↦ (sdrIterFlops p.1 p.2.1 p.2.2 : ℝ)) =O[atTop]
      (fun p ↦ ((p.1 ^ 2 * p.2.2 ^ 2 * p.2.1 + p.2.2 ^ 6 +
        p.1 ^ 6 * p.2.1 ^ 6 : ℕ) : ℝ)) :=
  isBigO_natCast_of_eventually_le 2
    (eventually_one_le_prod3.mono fun _ ⟨hK, hM, _⟩ ↦ sdrIterFlops_le hK hM)

/-- Fixed-`(K, M)` cubic complexity bound for `alg2IterFlops` as `N → ∞`. -/
theorem lemma_6_alg2_complexity_of_fixed_KM {K M : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) :
    (fun N : ℕ ↦ (alg2IterFlops K M N : ℝ)) =O[atTop] (fun N : ℕ ↦ ((N ^ 3 : ℕ) : ℝ)) :=
  isBigO_natCast_of_eventually_le (18 * (K ^ 2 * M + K ^ 2 + K ^ 2 * M ^ 2))
    ((eventually_ge_atTop 1).mono fun _ hN ↦ alg2IterFlops_le_of_fixed_KM hK hM hN)

/-- Fixed-`(K, M)` cubic complexity bound for `rcgJoIterFlops` as `N → ∞`. -/
theorem rcgJo_complexity_isBigO_of_fixed_KM {K M : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) :
    (fun N : ℕ ↦ (rcgJoIterFlops K M N : ℝ)) =O[atTop] (fun N : ℕ ↦ ((N ^ 3 : ℕ) : ℝ)) :=
  isBigO_natCast_of_eventually_le (23 * (K ^ 2 * M + K ^ 3 + K ^ 2 + K ^ 2 * M ^ 2))
    ((eventually_ge_atTop 1).mono fun _ hN ↦ rcgJoIterFlops_le_of_fixed_KM hK hM hN)

/-- For fixed `K ≥ 1`, `M ≥ 1`, as `N → ∞`, `rcgJoIterFlops K M N = o(sdrIterFlops K M N)`
since `O(N^3)` is strictly smaller than `Ω(N^6)`. -/
theorem rcgJo_isLittleO_sdr_of_fixed_KM {K M : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) :
    (fun N : ℕ ↦ (rcgJoIterFlops K M N : ℝ)) =o[atTop]
      (fun N : ℕ ↦ (sdrIterFlops K M N : ℝ)) := by
  have h1 : (fun N : ℕ ↦ (rcgJoIterFlops K M N : ℝ)) =O[atTop] (fun N : ℕ ↦ ((N ^ 3 : ℕ) : ℝ)) :=
    rcgJo_complexity_isBigO_of_fixed_KM hK hM
  have h2 : (fun N : ℕ ↦ ((N ^ 3 : ℕ) : ℝ)) =o[atTop] (fun N : ℕ ↦ ((N ^ 6 : ℕ) : ℝ)) :=
    natCast_pow_isLittleO_pow (by decide : 3 < 6)
  have h3 : (fun N : ℕ ↦ ((N ^ 6 : ℕ) : ℝ)) =O[atTop] (fun N : ℕ ↦ (sdrIterFlops K M N : ℝ)) :=
    isBigO_natCast_of_eventually_le 1 (Eventually.of_forall fun N ↦ by
      simp only [sdrIterFlops_apply, one_mul]
      omega)
  exact (h1.trans_isLittleO h2).trans_isBigO h3

private lemma alg2IterFlops_diag_le (n : ℕ) (hn : 1 ≤ n) :
    alg2IterFlops n n n ≤ 54 * n ^ 5 := by
  have h := alg2IterFlops_le hn hn hn
  have h1 : n ^ 2 * n ^ 2 * n = n ^ 5 := by ring
  have h2 : n ^ 2 * n ^ 3 = n ^ 5 := by ring
  have h3 : n ^ 2 * n ^ 2 ≤ n ^ 5 := by nlinarith
  omega

private lemma rcgJoIterFlops_diag_le (n : ℕ) (hn : 1 ≤ n) :
    rcgJoIterFlops n n n ≤ 92 * n ^ 5 := by
  have h := rcgJoIterFlops_le hn hn hn
  have h1 : n ^ 2 * n ^ 2 * n = n ^ 5 := by ring
  have h2 : n ^ 2 * n ^ 3 = n ^ 5 := by ring
  have h3 : n ^ 3 ≤ n ^ 5 := by nlinarith
  have h4 : n ^ 2 * n ^ 2 ≤ n ^ 5 := by nlinarith
  omega

private lemma sdrIterFlops_diag_le (n : ℕ) (hn : 1 ≤ n) :
    sdrIterFlops n n n ≤ 6 * n ^ 12 := by
  have h := sdrIterFlops_le (N := n) hn hn
  have hn7 : 1 ≤ n ^ 7 := Nat.one_le_pow 7 n hn
  have h1 : n ^ 6 * n ^ 6 = n ^ 12 := by ring
  have h2 : n ^ 6 ≤ n ^ 12 := by nlinarith [Nat.one_le_pow 6 n hn]
  have h3 : n ^ 2 * n ^ 2 * n ≤ n ^ 12 := by
    calc
      n ^ 2 * n ^ 2 * n = n ^ 5 := by ring
      _ ≤ n ^ 5 * n ^ 7 := Nat.le_mul_of_pos_right _ hn7
      _ = n ^ 12 := by ring
  omega

/-- Along the diagonal `K = M = N = n`, `alg2IterFlops n n n = O(n^5)`. -/
theorem lemma_6_alg2_complexity_diag :
    (fun n : ℕ ↦ (alg2IterFlops n n n : ℝ)) =O[atTop] (fun n : ℕ ↦ ((n ^ 5 : ℕ) : ℝ)) :=
  isBigO_natCast_of_eventually_le 54 ((eventually_ge_atTop 1).mono alg2IterFlops_diag_le)

/-- Along the diagonal `K = M = N = n`, `rcgJoIterFlops n n n = O(n^5)`. -/
theorem rcgJo_complexity_isBigO_diag :
    (fun n : ℕ ↦ (rcgJoIterFlops n n n : ℝ)) =O[atTop] (fun n : ℕ ↦ ((n ^ 5 : ℕ) : ℝ)) :=
  isBigO_natCast_of_eventually_le 92 ((eventually_ge_atTop 1).mono rcgJoIterFlops_diag_le)

/-- Along the diagonal `K = M = N = n`, `sdrIterFlops n n n = O(n^12)`. -/
theorem sdr_complexity_isBigO_diag :
    (fun n : ℕ ↦ (sdrIterFlops n n n : ℝ)) =O[atTop] (fun n : ℕ ↦ ((n ^ 12 : ℕ) : ℝ)) :=
  isBigO_natCast_of_eventually_le 6 ((eventually_ge_atTop 1).mono sdrIterFlops_diag_le)

/-- Along the diagonal `K = M = N = n → ∞`, `rcgJoIterFlops n n n = o(sdrIterFlops n n n)`
since `O(n^5)` is strictly smaller than `Ω(n^12)`. -/
theorem rcgJo_isLittleO_sdr_diag :
    (fun n : ℕ ↦ (rcgJoIterFlops n n n : ℝ)) =o[atTop]
      (fun n : ℕ ↦ (sdrIterFlops n n n : ℝ)) := by
  have h1 : (fun n : ℕ ↦ (rcgJoIterFlops n n n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ ((n ^ 5 : ℕ) : ℝ)) := rcgJo_complexity_isBigO_diag
  have h2 : (fun n : ℕ ↦ ((n ^ 5 : ℕ) : ℝ)) =o[atTop] (fun n : ℕ ↦ ((n ^ 12 : ℕ) : ℝ)) :=
    natCast_pow_isLittleO_pow (by decide : 5 < 12)
  have h3 : (fun n : ℕ ↦ ((n ^ 12 : ℕ) : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (sdrIterFlops n n n : ℝ)) :=
    isBigO_natCast_of_eventually_le 1 (Eventually.of_forall fun n ↦ by
      have h12 : n ^ 6 * n ^ 6 = n ^ 12 := by ring
      simp only [sdrIterFlops_apply, one_mul]
      omega)
  exact (h1.trans_isLittleO h2).trans_isBigO h3

/-- Full multivariate asymptotic dominance on `ℕ × ℕ × ℕ`:
`rcgJoIterFlops K M N = o(sdrIterFlops K M N)` along `Filter.atTop`. -/
theorem rcgJo_isLittleO_sdr :
    (fun p : ℕ × ℕ × ℕ ↦ (rcgJoIterFlops p.1 p.2.1 p.2.2 : ℝ)) =o[atTop]
      (fun p : ℕ × ℕ × ℕ ↦ (sdrIterFlops p.1 p.2.1 p.2.2 : ℝ)) := by
  refine isLittleO_iff.mpr fun c hc ↦ ?_
  obtain ⟨B, hB⟩ := exists_nat_gt (92 / c)
  let b := max B 1
  refine (eventually_ge_atTop (b, b, b)).mono fun ⟨K, M, N⟩ hp ↦ ?_
  have hKb : b ≤ K := hp.1
  have hMb : b ≤ M := hp.2.1
  have hNb : b ≤ N := hp.2.2
  rw [Real.norm_natCast, Real.norm_natCast]
  have hK : 1 ≤ K := (le_max_right B 1).trans hKb
  have hM : 1 ≤ M := (le_max_right B 1).trans hMb
  have hN : 1 ≤ N := (le_max_right B 1).trans hNb
  have hb_pos : 0 < (b : ℝ) := by exact_mod_cast (le_max_right B 1 : 1 ≤ b)
  have h92_le : (92 : ℝ) ≤ c * (b : ℝ) := by
    have h1 : 92 / c ≤ (b : ℝ) := le_trans hB.le (by exact_mod_cast le_max_left B 1)
    linarith [(div_le_iff₀ hc).mp h1]
  have hprod_le : b * (K ^ 2 * N ^ 2 * M + K ^ 3 + K ^ 2 * N ^ 3 + K ^ 2 * M ^ 2) ≤
      4 * sdrIterFlops K M N := by
    have hK3M3 : 2 * (K ^ 3 * M ^ 3) * N ^ 3 ≤ K ^ 6 * M ^ 6 + N ^ 6 := by
      zify
      nlinarith [sq_nonneg ((K : ℤ) ^ 3 * (M : ℤ) ^ 3 - (N : ℤ) ^ 3)]
    have hterm1 : b * (K ^ 2 * N ^ 2 * M) ≤ N ^ 6 + K ^ 6 * M ^ 6 := by
      have hb_le : b ≤ K * M * N := by
        calc
          b ≤ K := hKb
          _ ≤ K * (M * N) := Nat.le_mul_of_pos_right K (Nat.mul_pos hM hN)
          _ = K * M * N := by ring
      have hM23 : M ^ 2 ≤ M ^ 3 := by nlinarith
      have hdbl : K ^ 3 * M ^ 3 * N ^ 3 ≤ 2 * (K ^ 3 * M ^ 3) * N ^ 3 := by
        have hpos : (K ^ 3 * M ^ 3) * N ^ 3 ≤ 2 * ((K ^ 3 * M ^ 3) * N ^ 3) := by omega
        linarith
      calc
        b * (K ^ 2 * N ^ 2 * M) ≤ (K * M * N) * (K ^ 2 * N ^ 2 * M) :=
          Nat.mul_le_mul_right _ hb_le
        _ = K ^ 3 * M ^ 2 * N ^ 3 := by ring
        _ ≤ K ^ 3 * M ^ 3 * N ^ 3 := by gcongr
        _ ≤ 2 * (K ^ 3 * M ^ 3) * N ^ 3 := hdbl
        _ ≤ K ^ 6 * M ^ 6 + N ^ 6 := hK3M3
        _ = N ^ 6 + K ^ 6 * M ^ 6 := by ring
    have hterm2 : b * K ^ 3 ≤ K ^ 6 * M ^ 6 := by
      have hM6 : 1 ≤ M ^ 6 := Nat.one_le_pow 6 M hM
      have hbK3 : b * K ^ 3 ≤ K ^ 4 := by
        calc
          b * K ^ 3 ≤ K * K ^ 3 := Nat.mul_le_mul_right _ hKb
          _ = K ^ 4 := by ring
      have hK46 : K ^ 4 ≤ K ^ 6 := Nat.pow_le_pow_right hK (by decide)
      calc
        b * K ^ 3 ≤ K ^ 6 := hbK3.trans hK46
        _ ≤ K ^ 6 * M ^ 6 := Nat.le_mul_of_pos_right _ hM6
    have hterm3 : b * (K ^ 2 * N ^ 3) ≤ N ^ 6 + K ^ 6 * M ^ 6 := by
      have hM6 : 1 ≤ M ^ 6 := Nat.one_le_pow 6 M hM
      rcases le_total K N with hKN | hNK
      · have hbN : b ≤ N := hKb.trans hKN
        have hK2N2 : K ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hKN 2
        calc
          b * (K ^ 2 * N ^ 3) ≤ N * (N ^ 2 * N ^ 3) :=
            Nat.mul_le_mul hbN (Nat.mul_le_mul_right _ hK2N2)
          _ = N ^ 6 := by ring
          _ ≤ N ^ 6 + K ^ 6 * M ^ 6 := Nat.le_add_right _ _
      · have hN3K3 : N ^ 3 ≤ K ^ 3 := Nat.pow_le_pow_left hNK 3
        calc
          b * (K ^ 2 * N ^ 3) ≤ K * (K ^ 2 * K ^ 3) :=
            Nat.mul_le_mul hKb (Nat.mul_le_mul_left _ hN3K3)
          _ = K ^ 6 := by ring
          _ ≤ K ^ 6 * M ^ 6 := Nat.le_mul_of_pos_right _ hM6
          _ ≤ N ^ 6 + K ^ 6 * M ^ 6 := Nat.le_add_left _ _
    have hterm4 : b * (K ^ 2 * M ^ 2) ≤ K ^ 6 * M ^ 6 := by
      have hM4 : 1 ≤ M ^ 4 := Nat.one_le_pow 4 M hM
      have hK14 : K ≤ K ^ 4 := by
        simpa using Nat.pow_le_pow_right hK (by decide : 1 ≤ 4)
      have hKM4 : b ≤ K ^ 4 * M ^ 4 :=
        hKb.trans (hK14.trans (Nat.le_mul_of_pos_right _ hM4))
      calc
        b * (K ^ 2 * M ^ 2) ≤ (K ^ 4 * M ^ 4) * (K ^ 2 * M ^ 2) := Nat.mul_le_mul_right _ hKM4
        _ = K ^ 6 * M ^ 6 := by ring
    have hsdr : N ^ 6 + K ^ 6 * M ^ 6 ≤ sdrIterFlops K M N := by
      simp only [sdrIterFlops_apply]
      omega
    calc
      b * (K ^ 2 * N ^ 2 * M + K ^ 3 + K ^ 2 * N ^ 3 + K ^ 2 * M ^ 2)
        = b * (K ^ 2 * N ^ 2 * M) + b * K ^ 3 + b * (K ^ 2 * N ^ 3) + b * (K ^ 2 * M ^ 2) := by
            ring
      _ ≤ 4 * (N ^ 6 + K ^ 6 * M ^ 6) := by omega
      _ ≤ 4 * sdrIterFlops K M N := Nat.mul_le_mul_left 4 hsdr
  have hrcg := rcgJoIterFlops_le hK hM hN
  have hnat : b * rcgJoIterFlops K M N ≤ 92 * sdrIterFlops K M N := by
    calc
      b * rcgJoIterFlops K M N
        ≤ b * (23 * (K ^ 2 * N ^ 2 * M + K ^ 3 + K ^ 2 * N ^ 3 + K ^ 2 * M ^ 2)) :=
          Nat.mul_le_mul_left b hrcg
      _ = 23 * (b * (K ^ 2 * N ^ 2 * M + K ^ 3 + K ^ 2 * N ^ 3 + K ^ 2 * M ^ 2)) := by ring
      _ ≤ 23 * (4 * sdrIterFlops K M N) := Nat.mul_le_mul_left 23 hprod_le
      _ = 92 * sdrIterFlops K M N := by ring
  have hreal : (b : ℝ) * (rcgJoIterFlops K M N : ℝ) ≤ 92 * (sdrIterFlops K M N : ℝ) := by
    exact_mod_cast hnat
  calc
    (rcgJoIterFlops K M N : ℝ)
      = ((b : ℝ)⁻¹ * (b : ℝ)) * (rcgJoIterFlops K M N : ℝ) := by
          rw [inv_mul_cancel₀ hb_pos.ne', one_mul]
    _ = (b : ℝ)⁻¹ * ((b : ℝ) * (rcgJoIterFlops K M N : ℝ)) := by ring
    _ ≤ (b : ℝ)⁻¹ * (92 * (sdrIterFlops K M N : ℝ)) :=
        mul_le_mul_of_nonneg_left hreal (inv_nonneg.mpr hb_pos.le)
    _ ≤ (b : ℝ)⁻¹ * ((c * (b : ℝ)) * (sdrIterFlops K M N : ℝ)) := by
        gcongr
    _ = c * (sdrIterFlops K M N : ℝ) := by
        have hb0 : (b : ℝ) ≠ 0 := hb_pos.ne'
        field_simp [hb0]

end AsymptoticComplexity

/-! ### 4. Separation and Non-Vacuity Witnesses -/

section SeparationWitnesses

/-- At the baseline antenna/user configuration `K = 1, M = 4`, RCG-JO requires strictly fewer
flops per iteration than SDR for every `N : ℕ`. -/
theorem rcgJoIterFlops_lt_sdrIterFlops_of_K1_M4 (N : ℕ) :
    rcgJoIterFlops 1 4 N < sdrIterFlops 1 4 N := by
  have hrcg : rcgJoIterFlops 1 4 N = 2 * N ^ 3 + 32 * N ^ 2 + 15 * N + 97 := by
    simp only [rcgJoIterFlops_apply, alg2IterFlops_apply, c1Flops_apply, gradThetaFlops_apply,
      gradWFlops_apply, riemannianProjFlops_apply, betaFlops_apply, dirUpdateFlops_apply,
      lineSearchStepFlops_apply, lineSearchFlops_apply, retractUpdateFlops_apply,
      lambdaUpdateFlops_apply, powerLPFlops_apply]
    ring
  have hsdr : sdrIterFlops 1 4 N = N ^ 6 + 4 * N ^ 2 + 4097 := by
    simp only [sdrIterFlops_apply, powerLPFlops_apply]
    ring
  rw [hrcg, hsdr]
  rcases le_or_gt N 3 with hle | hgt
  · have hN3 : N ^ 3 ≤ 27 := by nlinarith
    have hN2 : N ^ 2 ≤ 9 := by nlinarith
    omega
  · have hN4 : 4 ≤ N := hgt
    have hN2 : 16 ≤ N ^ 2 := by nlinarith
    have hN3 : 64 ≤ N ^ 3 := by nlinarith
    have h2N3 : 2 * N ^ 3 + 28 * N ^ 2 + 15 * N ≤ 10 * N ^ 3 := by nlinarith
    have h10N3 : 10 * N ^ 3 ≤ N ^ 6 := by nlinarith
    omega

/-- Concrete separation at `K = 1, M = 4, N = 4`. -/
theorem rcgJoIterFlops_lt_sdrIterFlops_table_4 :
    rcgJoIterFlops 1 4 4 < sdrIterFlops 1 4 4 :=
  rcgJoIterFlops_lt_sdrIterFlops_of_K1_M4 4

/-- Concrete separation at `K = 1, M = 4, N = 16`. -/
theorem rcgJoIterFlops_lt_sdrIterFlops_table_16 :
    rcgJoIterFlops 1 4 16 < sdrIterFlops 1 4 16 :=
  rcgJoIterFlops_lt_sdrIterFlops_of_K1_M4 16

/-- Concrete separation at `K = 1, M = 4, N = 32`. -/
theorem rcgJoIterFlops_lt_sdrIterFlops_table_32 :
    rcgJoIterFlops 1 4 32 < sdrIterFlops 1 4 32 :=
  rcgJoIterFlops_lt_sdrIterFlops_of_K1_M4 32

/-- Concrete separation at `K = 1, M = 4, N = 64`. -/
theorem rcgJoIterFlops_lt_sdrIterFlops_table_64 :
    rcgJoIterFlops 1 4 64 < sdrIterFlops 1 4 64 :=
  rcgJoIterFlops_lt_sdrIterFlops_of_K1_M4 64

/-- Non-vacuity: `alg2IterFlops` and `rcgJoIterFlops` are strictly positive at
`K = 1, M = 4, N = 4`. -/
theorem alg2_and_rcgJo_pos_witness :
    0 < alg2IterFlops 1 4 4 ∧ 0 < rcgJoIterFlops 1 4 4 := by
  simp only [alg2IterFlops_apply, rcgJoIterFlops_apply, c1Flops_apply, gradThetaFlops_apply,
    gradWFlops_apply, riemannianProjFlops_apply, betaFlops_apply, dirUpdateFlops_apply,
    lineSearchStepFlops_apply, lineSearchFlops_apply, retractUpdateFlops_apply,
    lambdaUpdateFlops_apply, powerLPFlops_apply]
  omega

end SeparationWitnesses

end Papers.arxiv_2203_09090
