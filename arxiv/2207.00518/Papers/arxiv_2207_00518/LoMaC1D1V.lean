module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Guo, Jing-Mei Qiu, "A Local Macroscopic
   Conservative (LoMaC) low rank tensor method for the Vlasov dynamics", arXiv:2207.00518,
   https://arxiv.org/abs/2207.00518. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2207_00518.ConservativeSVD1D1V

import Mathlib.Algebra.Polynomial.Coeff

/-!
# 1D1V LoMaC Low-Rank Tensor Algorithm, KFVS Fluxes, and Proposition 3.1

Formalizes Section 3.3 (including Algorithm 2 and Proposition 3.1) of Wei Guo and Jing-Mei Qiu,
*"A Local Macroscopic Conservative (LoMaC) low rank tensor method for the Vlasov dynamics"*
(`arXiv:2207.00518v1`):

1. **Kinetic Flux Vector Splitting (KFVS)**: split velocity moments `kfvsMomentBasisPlus` and
   `kfvsMomentBasisMinus`, low-rank evaluation `kfvsFluxPlus1D` and `kfvsFluxMinus1D`, and exact
   consistency `kfvsFlux_sum_eq_kineticFlux` proving
   $\mathbf{F}^{n,+} + \mathbf{F}^{n,-} = (\mathbf{J}, \boldsymbol{\sigma}, \mathbf{Q})^\top$.
2. **Fifth-order upwind interface reconstruction**: `upwind5FluxPlus` and `upwind5FluxMinus`
   (`algorithm.tex:335-336`), partition-of-unity consistency on constant states, and sharp
   polynomial derivative exactness up to degree $5$ (`upwind5_exact_on_degree_le_five`, with
   nonzero degree-$6$ leading truncation error `upwind5_sixth_power_truncation_ne_zero`).
3. **Second-order SSP multi-step macroscopic evolution**: `macroSSPUpdate1D`,
   sharp polynomial temporal exactness up to degree $2$ (`sspMultistep2_exact_on_degree_le_two`),
   SSP convex-combination decomposition (`sspMultistep2_convex_decomp`,
   `sspMultistep2_seminorm_le`), and electrostatic subtraction `kineticEnergyFromMacro`.
4. **LoMaC truncation $T_c^M$ and Proposition 3.1**: `lomacTruncate1D`, Algorithm 2 single-step
   operator `lomacStep1D1V`, local conservation of discrete mass,
   momentum, and total energy densities (`lomacStep1D1V_local_conservation`),
   unconditional global periodic conservation of total mass and total energy
   (`lomacStep1D1V_global_mass_energy_conservation`), and global periodic momentum conservation
   under skew-symmetric Poisson solvers (`lomacStep1D1V_global_momentum_conservation`,
   `skewSymmetric_poisson_zero_self_force`).

## Main declarations

* `Papers.arxiv_2207_00518.discreteSigma1D`, `Papers.arxiv_2207_00518.discreteQ1D`,
  `Papers.arxiv_2207_00518.discreteTotalEnergy1D`
* `Papers.arxiv_2207_00518.kfvsFluxPlus1D`, `Papers.arxiv_2207_00518.kfvsFluxMinus1D`,
  `Papers.arxiv_2207_00518.kfvsFlux_sum_eq_kineticFlux`
* `Papers.arxiv_2207_00518.upwind5FluxPlus`, `Papers.arxiv_2207_00518.upwind5FluxMinus`,
  `Papers.arxiv_2207_00518.kfvsInterfaceFlux1D`,
  `Papers.arxiv_2207_00518.upwind5_exact_on_degree_le_five`,
  `Papers.arxiv_2207_00518.upwind5_sixth_power_truncation_ne_zero`
* `Papers.arxiv_2207_00518.macroSource1D`, `Papers.arxiv_2207_00518.macroSSPUpdate1D`,
  `Papers.arxiv_2207_00518.sspMultistep2_exact_on_degree_le_two`,
  `Papers.arxiv_2207_00518.sspMultistep2_seminorm_le`,
  `Papers.arxiv_2207_00518.kineticEnergyFromMacro`
* `Papers.arxiv_2207_00518.lomacTruncate1D`, `Papers.arxiv_2207_00518.lomacStep1D1V`
* `Papers.arxiv_2207_00518.lomacTruncate1D_moments`,
  `Papers.arxiv_2207_00518.lomacStep1D1V_local_conservation`,
  `Papers.arxiv_2207_00518.lomacStep1D1V_global_mass_energy_conservation`,
  `Papers.arxiv_2207_00518.lomacStep1D1V_global_momentum_conservation`,
  `Papers.arxiv_2207_00518.skewSymmetric_poisson_zero_self_force`,
  `Papers.arxiv_2207_00518.lomacTruncate1D_rank_le`

## Source correspondence

* `algorithm.tex` (`arXiv:2207.00518v1`, Section 3.3,
  lines 274–395): `\label{sec: LoMac1D1V}`, and Proposition 3.1
  (`algorithm.tex:391-394`).

## Formalization Notes

None in Section 3.3 (uses the consistent velocity-quadrature inner product from Section 3.2 /
Section 4).
-/

public section

noncomputable section

namespace Papers.arxiv_2207_00518

open Polynomial
open scoped Matrix

/-! ### 1. Higher discrete kinetic moments and Kinetic Flux Vector Splitting (KFVS) -/

section KFVS

/-- Discrete second velocity moment (momentum flux)
$\sigma_i = \langle \mathbf{f}_{i,:}, \mathbf{v}^2 \rangle$. -/
def discreteSigma1D {ιx : Type*} {Nv : ℕ} (hv : ℝ) (v : Fin Nv → ℝ)
    (f : Matrix ιx (Fin Nv) ℝ) (i : ιx) : ℝ :=
  velInner hv (f i) (fun j ↦ v j ^ 2)

theorem discreteSigma1D_def {ιx : Type*} {Nv : ℕ} (hv : ℝ) (v : Fin Nv → ℝ)
    (f : Matrix ιx (Fin Nv) ℝ) (i : ιx) :
    discreteSigma1D hv v f i = velInner hv (f i) (fun j ↦ v j ^ 2) := by rfl

/-- Discrete third half-moment (kinetic energy flux)
$Q_i = \langle \mathbf{f}_{i,:}, \frac{1}{2}\mathbf{v}^3 \rangle$. -/
def discreteQ1D {ιx : Type*} {Nv : ℕ} (hv : ℝ) (v : Fin Nv → ℝ)
    (f : Matrix ιx (Fin Nv) ℝ) (i : ιx) : ℝ :=
  velInner hv (f i) (fun j ↦ (1 / 2 : ℝ) * v j ^ 3)

theorem discreteQ1D_def {ιx : Type*} {Nv : ℕ} (hv : ℝ) (v : Fin Nv → ℝ)
    (f : Matrix ιx (Fin Nv) ℝ) (i : ιx) :
    discreteQ1D hv v f i = velInner hv (f i) (fun j ↦ (1 / 2 : ℝ) * v j ^ 3) := by rfl

/-- Discrete total energy density $e_i = \kappa_i + \frac{1}{2} E_i^2$. -/
def discreteTotalEnergy1D {ιx : Type*} {Nv : ℕ} (hv : ℝ) (v : Fin Nv → ℝ)
    (f : Matrix ιx (Fin Nv) ℝ) (E : ιx → ℝ) (i : ιx) : ℝ :=
  discreteKappa1D hv v f i + (1 / 2 : ℝ) * E i ^ 2

theorem discreteTotalEnergy1D_def {ιx : Type*} {Nv : ℕ} (hv : ℝ) (v : Fin Nv → ℝ)
    (f : Matrix ιx (Fin Nv) ℝ) (E : ιx → ℝ) (i : ιx) :
    discreteTotalEnergy1D hv v f E i = discreteKappa1D hv v f i + (1 / 2 : ℝ) * E i ^ 2 := by rfl

/-- Positive upwind velocity flux basis $(\mathbf{v}^+, (\mathbf{v}^+)^2,
\frac{1}{2}(\mathbf{v}^+)^3)^\top$. -/
def kfvsMomentBasisPlus {Nv : ℕ} (v : Fin Nv → ℝ) : Fin 3 → Fin Nv → ℝ :=
  ![fun j ↦ max (v j) 0,
    fun j ↦ max (v j) 0 ^ 2,
    fun j ↦ (1 / 2 : ℝ) * max (v j) 0 ^ 3]

/-- Negative upwind velocity flux basis $(\mathbf{v}^-, (\mathbf{v}^-)^2,
\frac{1}{2}(\mathbf{v}^-)^3)^\top$. -/
def kfvsMomentBasisMinus {Nv : ℕ} (v : Fin Nv → ℝ) : Fin 3 → Fin Nv → ℝ :=
  ![fun j ↦ min (v j) 0,
    fun j ↦ min (v j) 0 ^ 2,
    fun j ↦ (1 / 2 : ℝ) * min (v j) 0 ^ 3]

/-- Low-rank positive kinetic split flux $\mathbf{F}^{n,+}$. -/
def kfvsFluxPlus1D {ιx : Type*} {Nv r : ℕ} (hv : ℝ) (v : Fin Nv → ℝ)
    (C : Fin r → ℝ) (U1 : Fin r → ιx → ℝ) (U2 : Fin r → Fin Nv → ℝ)
    (i : ιx) (comp : Fin 3) : ℝ :=
  ∑ l : Fin r, C l * velInner hv (U2 l) (kfvsMomentBasisPlus v comp) * U1 l i

/-- Low-rank negative kinetic split flux $\mathbf{F}^{n,-}$. -/
def kfvsFluxMinus1D {ιx : Type*} {Nv r : ℕ} (hv : ℝ) (v : Fin Nv → ℝ)
    (C : Fin r → ℝ) (U1 : Fin r → ιx → ℝ) (U2 : Fin r → Fin Nv → ℝ)
    (i : ιx) (comp : Fin 3) : ℝ :=
  ∑ l : Fin r, C l * velInner hv (U2 l) (kfvsMomentBasisMinus v comp) * U1 l i

/-- Exact KFVS flux-splitting consistency: $\mathbf{F}^{n,+} + \mathbf{F}^{n,-}$ equals the
discrete macroscopic flux vector $(J(\mathbf{f}^n), \sigma(\mathbf{f}^n), Q(\mathbf{f}^n))^\top$
of $\mathbf{f}^n = \sum_l C_l \mathbf{U}_l^{(1)} \otimes \mathbf{U}_l^{(2)}$. -/
theorem kfvsFlux_sum_eq_kineticFlux {ιx : Type*} {Nv r : ℕ} (hv : ℝ) (v : Fin Nv → ℝ)
    (C : Fin r → ℝ) (U1 : Fin r → ιx → ℝ) (U2 : Fin r → Fin Nv → ℝ) (i : ιx) :
    let f := lowRankMatrix1D1V C U1 U2
    kfvsFluxPlus1D hv v C U1 U2 i 0 + kfvsFluxMinus1D hv v C U1 U2 i 0 =
        discreteJ1D hv v f i ∧
      kfvsFluxPlus1D hv v C U1 U2 i 1 + kfvsFluxMinus1D hv v C U1 U2 i 1 =
        discreteSigma1D hv v f i ∧
      kfvsFluxPlus1D hv v C U1 U2 i 2 + kfvsFluxMinus1D hv v C U1 U2 i 2 =
        discreteQ1D hv v f i := by
  intro f
  let Bfull : Fin 3 → Fin Nv → ℝ := ![v, fun j' ↦ v j' ^ 2, fun j' ↦ (1 / 2 : ℝ) * v j' ^ 3]
  have hsplit : ∀ comp : Fin 3, ∀ j : Fin Nv,
      kfvsMomentBasisPlus v comp j + kfvsMomentBasisMinus v comp j = Bfull comp j := by
    intro comp j
    fin_cases comp
    · change max (v j) 0 + min (v j) 0 = v j
      exact (max_add_min (v j) 0).trans (add_zero _)
    · dsimp only [kfvsMomentBasisPlus, kfvsMomentBasisMinus, Bfull]
      rcases le_total 0 (v j) with hvj | hvj
      · simp [max_eq_left hvj, min_eq_right hvj]
      · simp [max_eq_right hvj, min_eq_left hvj]
    · dsimp only [kfvsMomentBasisPlus, kfvsMomentBasisMinus, Bfull]
      rcases le_total 0 (v j) with hvj | hvj
      · simp [max_eq_left hvj, min_eq_right hvj]
      · simp [max_eq_right hvj, min_eq_left hvj]
  have hgen : ∀ comp : Fin 3,
      kfvsFluxPlus1D hv v C U1 U2 i comp + kfvsFluxMinus1D hv v C U1 U2 i comp =
        velInner hv (f i) (Bfull comp) := by
    intro comp
    simp only [kfvsFluxPlus1D, kfvsFluxMinus1D, ← Finset.sum_add_distrib]
    have hlow : velInner hv (f i) (Bfull comp) =
        ∑ l : Fin r, C l * velInner hv (U2 l) (Bfull comp) * U1 l i := by
      simp only [f, velInner_def, lowRankMatrix1D1V_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hlow]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hinner : velInner hv (U2 l) (kfvsMomentBasisPlus v comp) +
        velInner hv (U2 l) (kfvsMomentBasisMinus v comp) =
        velInner hv (U2 l) (Bfull comp) := by
      rw [velInner_comm hv (U2 l), velInner_comm hv (U2 l), ← velInner_add_left, velInner_comm]
      congr 1
      ext j
      exact hsplit comp j
    calc C l * velInner hv (U2 l) (kfvsMomentBasisPlus v comp) * U1 l i +
          C l * velInner hv (U2 l) (kfvsMomentBasisMinus v comp) * U1 l i
        = C l * (velInner hv (U2 l) (kfvsMomentBasisPlus v comp) +
            velInner hv (U2 l) (kfvsMomentBasisMinus v comp)) * U1 l i := by ring
      _ = _ := by rw [hinner]
  refine ⟨?_, ?_, ?_⟩
  · rw [discreteJ1D_def]
    exact hgen 0
  · rw [discreteSigma1D_def]
    exact hgen 1
  · rw [discreteQ1D_def]
    exact hgen 2

end KFVS

/-! ### 2. Fifth-order upwind flux reconstruction and polynomial exactness -/

section Upwind5

/-- Fifth-order negative-velocity upwind interface reconstruction $\hat{F}_{j+1/2}^{n,-}$ on a
periodic grid `ZMod Nx` (`algorithm.tex:335`):
$-\frac{1}{20} F_{j-1}^- + \frac{9}{20} F_j^- + \frac{47}{60} F_{j+1}^- - \frac{13}{60} F_{j+2}^-
+ \frac{1}{30} F_{j+3}^-$. -/
def upwind5FluxMinus {Nx : ℕ} (Fm : ZMod Nx → ℝ) (j : ZMod Nx) : ℝ :=
  -(1 / 20 : ℝ) * Fm (j - 1) + (9 / 20 : ℝ) * Fm j + (47 / 60 : ℝ) * Fm (j + 1) -
    (13 / 60 : ℝ) * Fm (j + 2) + (1 / 30 : ℝ) * Fm (j + 3)

/-- Fifth-order positive-velocity upwind interface reconstruction $\hat{F}_{j+1/2}^{n,+}$ on a
periodic grid `ZMod Nx` (`algorithm.tex:336`):
$\frac{1}{30} F_{j-2}^+ - \frac{13}{60} F_{j-1}^+ + \frac{47}{60} F_j^+ + \frac{9}{20} F_{j+1}^+
- \frac{1}{20} F_{j+2}^+$. -/
def upwind5FluxPlus {Nx : ℕ} (Fp : ZMod Nx → ℝ) (j : ZMod Nx) : ℝ :=
  (1 / 30 : ℝ) * Fp (j - 2) - (13 / 60 : ℝ) * Fp (j - 1) + (47 / 60 : ℝ) * Fp j +
    (9 / 20 : ℝ) * Fp (j + 1) - (1 / 20 : ℝ) * Fp (j + 2)

/-- Combined KFVS numerical flux $\hat{F}_{j+1/2}^n = \hat{F}_{j+1/2}^{n,+} +
\hat{F}_{j+1/2}^{n,-}$ (`algorithm.tex:302`). -/
def kfvsInterfaceFlux1D {Nx : ℕ} (Fp Fm : ZMod Nx → Fin 3 → ℝ) (j : ZMod Nx)
    (comp : Fin 3) : ℝ :=
  upwind5FluxPlus (fun i ↦ Fp i comp) j + upwind5FluxMinus (fun i ↦ Fm i comp) j

/-- Consistency of `upwind5FluxPlus` and `upwind5FluxMinus` on spatially constant states. -/
@[simp]
theorem upwind5_const {Nx : ℕ} (c : ℝ) (j : ZMod Nx) :
    upwind5FluxPlus (fun _ : ZMod Nx ↦ c) j = c ∧
      upwind5FluxMinus (fun _ : ZMod Nx ↦ c) j = c := by
  simp only [upwind5FluxPlus, upwind5FluxMinus]
  constructor <;> ring

/-- Continuous-stencil counterpart of `upwind5FluxPlus` at interface $x + \frac{1}{2} h_x$. -/
def upwind5StencilPlus (hx : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 30 : ℝ) * F (x - 2 * hx) - (13 / 60 : ℝ) * F (x - hx) + (47 / 60 : ℝ) * F x +
    (9 / 20 : ℝ) * F (x + hx) - (1 / 20 : ℝ) * F (x + 2 * hx)

/-- Continuous-stencil counterpart of `upwind5FluxMinus` at interface $x + \frac{1}{2} h_x$. -/
def upwind5StencilMinus (hx : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(1 / 20 : ℝ) * F (x - hx) + (9 / 20 : ℝ) * F x + (47 / 60 : ℝ) * F (x + hx) -
    (13 / 60 : ℝ) * F (x + 2 * hx) + (1 / 30 : ℝ) * F (x + 3 * hx)

/-- **Sharp Fifth-Order Spatial Accuracy**: both 5-point upwind flux-difference operators reproduce
the exact derivative $P'(x)$ for every polynomial $P \in \mathbb{R}[X]$ of degree $\le 5$ and every
nonzero mesh size $h_x \neq 0$. -/
theorem upwind5_exact_on_degree_le_five {P : ℝ[X]} (hdeg : P.natDegree ≤ 5)
    {hx : ℝ} (hhx : hx ≠ 0) (x : ℝ) :
    (upwind5StencilPlus hx (fun y ↦ P.eval y) x -
        upwind5StencilPlus hx (fun y ↦ P.eval y) (x - hx)) / hx =
        (Polynomial.derivative P).eval x ∧
      (upwind5StencilMinus hx (fun y ↦ P.eval y) x -
        upwind5StencilMinus hx (fun y ↦ P.eval y) (x - hx)) / hx =
        (Polynomial.derivative P).eval x := by
  have hexp : P = ∑ k ∈ Finset.range 6, Polynomial.C (P.coeff k) * Polynomial.X ^ k :=
    Polynomial.as_sum_range_C_mul_X_pow P |>.trans <| by
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg)) fun k hk hnot ↦ ?_
      have hgt : P.natDegree < k := Nat.lt_of_succ_le (not_lt.mp (Finset.mem_range.not.mp hnot))
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  rw [hexp]
  have heval : ∀ y : ℝ, (∑ k ∈ Finset.range 6, Polynomial.C (P.coeff k) * Polynomial.X ^ k).eval y =
      ∑ k ∈ Finset.range 6, P.coeff k * y ^ k := by
    intro y
    simp [Finset.sum_range_succ, Polynomial.eval_add]
  have hderiv : (Polynomial.derivative
      (∑ k ∈ Finset.range 6, Polynomial.C (P.coeff k) * Polynomial.X ^ k)).eval x =
      P.coeff 1 + 2 * P.coeff 2 * x + 3 * P.coeff 3 * x ^ 2 +
        4 * P.coeff 4 * x ^ 3 + 5 * P.coeff 5 * x ^ 4 := by
    simp [Finset.sum_range_succ, Polynomial.derivative_add]
    ring
  simp_rw [heval, hderiv, upwind5StencilPlus, upwind5StencilMinus, Finset.sum_range_succ,
    Finset.sum_range_zero]
  constructor <;> · field_simp [hhx]; ring

/-- At degree $6$ ($P = X^6$), both 5-point upwind flux differences have nonzero leading error
($\mp 12$ at $x = 0, h_x = 1$), confirming that fifth-order spatial accuracy is sharp. -/
theorem upwind5_sixth_power_truncation_ne_zero :
    (upwind5StencilPlus 1 (fun y : ℝ ↦ y ^ 6) 0 -
        upwind5StencilPlus 1 (fun y : ℝ ↦ y ^ 6) (-1)) / 1 = -12 ∧
      (upwind5StencilMinus 1 (fun y : ℝ ↦ y ^ 6) 0 -
        upwind5StencilMinus 1 (fun y : ℝ ↦ y ^ 6) (-1)) / 1 = 12 := by
  simp only [upwind5StencilPlus, upwind5StencilMinus]
  constructor <;> norm_num

end Upwind5

/-! ### 3. Second-order SSP multi-step macroscopic update -/

section SSPMacroscopicUpdate

/-- Macroscopic source vector $S_j^n = (0, \rho_j^n E_j^n, 0)^\top$ (`algorithm.tex:296`). -/
def macroSource1D {ιx : Type*} (ρ E : ιx → ℝ) (j : ιx) : Fin 3 → ℝ :=
  ![0, ρ j * E j, 0]

@[simp]
theorem macroSource1D_mass {ιx : Type*} (ρ E : ιx → ℝ) (j : ιx) :
    macroSource1D ρ E j 0 = 0 := by rfl

@[simp]
theorem macroSource1D_mom {ιx : Type*} (ρ E : ιx → ℝ) (j : ιx) :
    macroSource1D ρ E j 1 = ρ j * E j := by rfl

@[simp]
theorem macroSource1D_energy {ιx : Type*} (ρ E : ιx → ℝ) (j : ιx) :
    macroSource1D ρ E j 2 = 0 := by rfl

/-- Second-order two-step SSP macroscopic flux-difference update (`\label{eq:Uupdate}`,
`algorithm.tex:294`):
$U_j^{n+1} = \frac{1}{4} U_j^{n-2} + \frac{3}{4} U_j^n +
\frac{3}{2}\Delta t\left(-\frac{1}{h_x}(\hat{F}_{j+1/2}^n - \hat{F}_{j-1/2}^n) + S_j^n\right)$,
where `Fhat j` stores the right cell-interface flux $\hat{F}_{j+1/2}^n$. -/
def macroSSPUpdate1D {Nx : ℕ} (dt hx : ℝ)
    (UPrev UCurr : ZMod Nx → Fin 3 → ℝ)
    (Fhat : ZMod Nx → Fin 3 → ℝ)
    (S : ZMod Nx → Fin 3 → ℝ)
    (j : ZMod Nx) (comp : Fin 3) : ℝ :=
  (1 / 4 : ℝ) * UPrev j comp + (3 / 4 : ℝ) * UCurr j comp +
    (3 / 2 : ℝ) * dt * (-(1 / hx) * (Fhat j comp - Fhat (j - 1) comp) + S j comp)

theorem macroSSPUpdate1D_def {Nx : ℕ} (dt hx : ℝ)
    (UPrev UCurr Fhat S : ZMod Nx → Fin 3 → ℝ) (j : ZMod Nx) (comp : Fin 3) :
    macroSSPUpdate1D dt hx UPrev UCurr Fhat S j comp =
      (1 / 4 : ℝ) * UPrev j comp + (3 / 4 : ℝ) * UCurr j comp +
        (3 / 2 : ℝ) * dt * (-(1 / hx) * (Fhat j comp - Fhat (j - 1) comp) + S j comp) := by rfl

/-- Abstract scalar 2nd-order SSP multi-step step $u^{n+1} = \frac{1}{4} u^{n-2} +
\frac{3}{4} u^n + \frac{3}{2}\Delta t\, L^n$ (`algorithm.tex:91, 294`). -/
def sspMultistep2 (dt uPrev uCurr rhsCurr : ℝ) : ℝ :=
  (1 / 4 : ℝ) * uPrev + (3 / 4 : ℝ) * uCurr + (3 / 2 : ℝ) * dt * rhsCurr

/-- **Sharp Second-Order Temporal Accuracy** of `sspMultistep2`: exact for every polynomial
$P \in \mathbb{R}[X]$ of degree $\le 2$, with nonzero cubic error at $P = X^3$. -/
theorem sspMultistep2_exact_on_degree_le_two {P : ℝ[X]} (hdeg : P.natDegree ≤ 2)
    (dt t : ℝ) :
    sspMultistep2 dt (P.eval (t - 2 * dt)) (P.eval t) ((Polynomial.derivative P).eval t) =
      P.eval (t + dt) ∧
      sspMultistep2 1 ((-2 : ℝ) ^ 3) ((0 : ℝ) ^ 3) (3 * (0 : ℝ) ^ 2) ≠ (1 : ℝ) ^ 3 := by
  have hexp : P = ∑ k ∈ Finset.range 3, Polynomial.C (P.coeff k) * Polynomial.X ^ k :=
    Polynomial.as_sum_range_C_mul_X_pow P |>.trans <| by
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg)) fun k _ hnot ↦ ?_
      have hgt : P.natDegree < k := Nat.lt_of_succ_le (not_lt.mp (Finset.mem_range.not.mp hnot))
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  refine ⟨?_, by norm_num [sspMultistep2]⟩
  rw [hexp]
  simp [sspMultistep2, Finset.sum_range_succ, Polynomial.eval_add, Polynomial.derivative_add]
  ring

/-- **Strong-Stability-Preserving (SSP) Convex Combination Decomposition**:
$\frac{1}{4} u^{n-2} + \frac{3}{4}(u^n + 2\Delta t\,L(u^n))$, so any convex functional / seminorm
preserved by the forward-Euler step $u^n + 2\Delta t\,L(u^n)$ is preserved by the two-step method
(SSP coefficient $c = \frac{1}{2}$). -/
theorem sspMultistep2_seminorm_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Φ : V → ℝ)
    (hconv : ∀ (a b : ℝ) (x y : V), 0 ≤ a → 0 ≤ b → a + b = 1 →
      Φ (a • x + b • y) ≤ a * Φ x + b * Φ y)
    {dt B : ℝ} {uPrev uCurr rhsCurr : V}
    (hPrev : Φ uPrev ≤ B) (hFE : Φ (uCurr + (2 * dt) • rhsCurr) ≤ B) :
    Φ ((1 / 4 : ℝ) • uPrev + (3 / 4 : ℝ) • uCurr + ((3 / 2 : ℝ) * dt) • rhsCurr) ≤ B := by
  have hdecomp : (1 / 4 : ℝ) • uPrev + (3 / 4 : ℝ) • uCurr + ((3 / 2 : ℝ) * dt) • rhsCurr =
      (1 / 4 : ℝ) • uPrev + (3 / 4 : ℝ) • (uCurr + (2 * dt) • rhsCurr) := by
    rw [smul_add, smul_smul, ← add_assoc]
    congr 2
    ring
  rw [hdecomp]
  calc Φ ((1 / 4 : ℝ) • uPrev + (3 / 4 : ℝ) • (uCurr + (2 * dt) • rhsCurr))
      ≤ (1 / 4 : ℝ) * Φ uPrev + (3 / 4 : ℝ) * Φ (uCurr + (2 * dt) • rhsCurr) :=
        hconv (1 / 4) (3 / 4) _ _ (by norm_num) (by norm_num) (by norm_num)
    _ ≤ (1 / 4 : ℝ) * B + (3 / 4 : ℝ) * B := by linarith
    _ = B := by ring

/-- Recovery of discrete macroscopic kinetic energy density from total energy and electrostatic
field (`\label{eq:kinetic_update}`, `algorithm.tex:348`):
$\kappa_j^{n+1,M} = e_j^{n+1,M} - \frac{1}{2}\lvert E_j^{n+1}\rvert^2$. -/
def kineticEnergyFromMacro {ιx : Type*} (eM E : ιx → ℝ) (j : ιx) : ℝ :=
  eM j - (1 / 2 : ℝ) * E j ^ 2

/-- Adding the discrete electrostatic energy density $\frac{1}{2} E_j^2$ to
`kineticEnergyFromMacro eM E j` recovers the macroscopic total energy density $e_j^M$. -/
theorem kineticEnergyFromMacro_add_electric {ιx : Type*} (eM E : ιx → ℝ) (j : ιx) :
    kineticEnergyFromMacro eM E j + (1 / 2 : ℝ) * E j ^ 2 = eM j := by
  simp [kineticEnergyFromMacro]

end SSPMacroscopicUpdate

/-! ### 4. LoMaC truncation $T_c^M$, Algorithm 2, and Proposition 3.1 -/

section LoMaC1D1VConservation

/-- LoMaC macroscopic-corrected conservative SVD truncation (`algorithm.tex:384`):
$T_c^M(\mathbf{f}) = \mathbf{f}_1^M(\boldsymbol{\rho}^M, \mathbf{J}^M, \boldsymbol{\kappa}^M) +
\sqrt{\mathbf{w}} \star \mathcal{T}_\varepsilon\!\left(\frac{1}{\sqrt{\mathbf{w}}} \star
(\mathbf{f} - \mathbf{f}_1(\mathbf{f}))\right)$. -/
def lomacTruncate1D {ιx : Type*} [Fintype ιx] {Nv : ℕ}
    (hv : ℝ) (w v : Fin Nv → ℝ) (ε : ℝ)
    (ρM JM κM : ιx → ℝ) (f : Matrix ιx (Fin Nv) ℝ) : Matrix ιx (Fin Nv) ℝ :=
  let f1 := f1RankThree1D hv w v (discreteRho1D hv f) (discreteJ1D hv v f) (discreteKappa1D hv v f)
  f1RankThree1D hv w v ρM JM κM + weightedSVDTruncate1D w ε (f - f1)

theorem lomacTruncate1D_def {ιx : Type*} [Fintype ιx] {Nv : ℕ}
    (hv : ℝ) (w v : Fin Nv → ℝ) (ε : ℝ)
    (ρM JM κM : ιx → ℝ) (f : Matrix ιx (Fin Nv) ℝ) :
    lomacTruncate1D hv w v ε ρM JM κM f =
      let f1 := f1RankThree1D hv w v
        (discreteRho1D hv f) (discreteJ1D hv v f) (discreteKappa1D hv v f)
      f1RankThree1D hv w v ρM JM κM + weightedSVDTruncate1D w ε (f - f1) := by rfl

/-- Exact moment-matching property of `lomacTruncate1D`: for all $\varepsilon \ge 0$, the updated
low-rank kinetic distribution $T_c^M(\mathbf{f})$ has discrete mass, momentum, and kinetic energy
densities identically equal to $(\boldsymbol{\rho}^M, \mathbf{J}^M, \boldsymbol{\kappa}^M)$ at
every spatial cell $i$. -/
theorem lomacTruncate1D_moments {ιx : Type*} [Fintype ιx] {Nv : ℕ}
    {hv : ℝ} {v w : Fin Nv → ℝ} (hG : IsSymmetricVelGrid hv v w)
    {ε : ℝ} (hε : 0 ≤ ε) (ρM JM κM : ιx → ℝ) (f : Matrix ιx (Fin Nv) ℝ) (i : ιx) :
    discreteRho1D hv (lomacTruncate1D hv w v ε ρM JM κM f) i = ρM i ∧
      discreteJ1D hv v (lomacTruncate1D hv w v ε ρM JM κM f) i = JM i ∧
      discreteKappa1D hv v (lomacTruncate1D hv w v ε ρM JM κM f) i = κM i := by
  set f1 := f1RankThree1D hv w v (discreteRho1D hv f) (discreteJ1D hv v f) (discreteKappa1D hv v f)
  have hf1_mom := f1RankThree1D_moments hG
    (discreteRho1D hv f) (discreteJ1D hv v f) (discreteKappa1D hv v f)
  have hf1M_mom := f1RankThree1D_moments hG ρM JM κM i
  have hf2_rho : ∀ i' : ιx, velInner hv ((f - f1) i') 1 = 0 := fun i' ↦ by
    change velInner hv (f i' - f1 i') 1 = 0
    rw [velInner_sub_left, ← discreteRho1D_def, ← discreteRho1D_def, (hf1_mom i').1, sub_self]
  have hf2_J : ∀ i' : ιx, velInner hv ((f - f1) i') v = 0 := fun i' ↦ by
    change velInner hv (f i' - f1 i') v = 0
    rw [velInner_sub_left, ← discreteJ1D_def, ← discreteJ1D_def, (hf1_mom i').2.1, sub_self]
  have hf2_kap : ∀ i' : ιx, velInner hv ((f - f1) i') (fun j ↦ (1 / 2 : ℝ) * v j ^ 2) = 0 :=
    fun i' ↦ by
      change velInner hv (f i' - f1 i') _ = 0
      rw [velInner_sub_left, ← discreteKappa1D_def, ← discreteKappa1D_def, (hf1_mom i').2.2,
        sub_self]
  have hadd : (f1RankThree1D hv w v ρM JM κM + weightedSVDTruncate1D w ε (f - f1)) i =
      f1RankThree1D hv w v ρM JM κM i + weightedSVDTruncate1D w ε (f - f1) i := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [lomacTruncate1D_def, discreteRho1D_def, hadd, velInner_add_left,
      weightedSVDTruncate1D_velInner_eq_zero hG.w_pos hε hf2_rho hG.hv_pos.ne' i, add_zero,
      ← discreteRho1D_def]
    exact hf1M_mom.1
  · rw [lomacTruncate1D_def, discreteJ1D_def, hadd, velInner_add_left,
      weightedSVDTruncate1D_velInner_eq_zero hG.w_pos hε hf2_J hG.hv_pos.ne' i, add_zero,
      ← discreteJ1D_def]
    exact hf1M_mom.2.1
  · rw [lomacTruncate1D_def, discreteKappa1D_def, hadd, velInner_add_left,
      weightedSVDTruncate1D_velInner_eq_zero hG.w_pos hε hf2_kap hG.hv_pos.ne' i, add_zero,
      ← discreteKappa1D_def]
    exact hf1M_mom.2.2

private theorem matrix_rank_add_le {m n : Type*} [Finite m] [Fintype n] (A B : Matrix m n ℝ) :
    (A + B).rank ≤ A.rank + B.rank := by
  have hle : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin + LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    change (A + B) *ᵥ x ∈ _
    rw [Matrix.add_mulVec]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  exact (Submodule.finrank_mono hle).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- Matrix rank bound of `lomacTruncate1D` on low-rank kinetic remainders:
$\mathrm{rank}(T_c^M(\mathbf{f})) \le 3 + \#\{k \mid \sigma_k > \varepsilon\}$. -/
theorem lomacTruncate1D_rank_le {ιx : Type*} [Fintype ιx] {Nv : ℕ}
    (hv : ℝ) (w v : Fin Nv → ℝ) (ε : ℝ) (ρM JM κM : ιx → ℝ) (f : Matrix ιx (Fin Nv) ℝ) :
    let f1 := f1RankThree1D hv w v
      (discreteRho1D hv f) (discreteJ1D hv v f) (discreteKappa1D hv v f)
    let M2 : Matrix ιx (Fin Nv) ℝ := Matrix.of fun i j ↦ (f - f1) i j / Real.sqrt (w j)
    (lomacTruncate1D hv w v ε ρM JM κM f).rank ≤
      3 + (Finset.univ.filter fun k : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin Nv))) ↦
        ε < (Matrix.toEuclideanLin M2).singularValues k).card := by
  intro f1 M2
  have hdiag : weightedSVDTruncate1D w ε (f - f1) =
      svdTruncate ε M2 * Matrix.diagonal (fun j ↦ Real.sqrt (w j)) := by
    ext i j
    simp [weightedSVDTruncate1D_def, M2, Matrix.mul_diagonal, mul_comm]
  calc (lomacTruncate1D hv w v ε ρM JM κM f).rank
      ≤ (f1RankThree1D hv w v ρM JM κM).rank + (weightedSVDTruncate1D w ε (f - f1)).rank :=
        matrix_rank_add_le _ _
    _ ≤ 3 + (svdTruncate ε M2).rank := by
        gcongr
        · exact f1RankThree1D_rank_le_three hv w v ρM JM κM
        · rw [hdiag]
          exact Matrix.rank_mul_le_left _ _
    _ ≤ 3 + _ := Nat.add_le_add_left (svdTruncate_rank_le_card_surviving ε M2) 3

/-- Full single-step 1D1V LoMaC update producing the compressed kinetic solution
$\mathbf{f}^{n+1}$ on `ZMod Nx × Fin Nv`. -/
def lomacStep1D1V {Nx Nv rPrev rCurr : ℕ} [NeZero Nx]
    (hv hx dt ε : ℝ) (w v : Fin Nv → ℝ)
    (DxPlus DxMinus : (ZMod Nx → ℝ) → (ZMod Nx → ℝ))
    (DvPlus DvMinus : (Fin Nv → ℝ) → (Fin Nv → ℝ))
    (UPrev UCurr : ZMod Nx → Fin 3 → ℝ)
    (ECurr : ZMod Nx → ℝ)
    (poissonSolve : (ZMod Nx → ℝ) → (ZMod Nx → ℝ))
    (CPrev : Fin rPrev → ℝ) (U1Prev : Fin rPrev → ZMod Nx → ℝ) (U2Prev : Fin rPrev → Fin Nv → ℝ)
    (CCurr : Fin rCurr → ℝ) (U1Curr : Fin rCurr → ZMod Nx → ℝ) (U2Curr : Fin rCurr → Fin Nv → ℝ) :
    Matrix (ZMod Nx) (Fin Nv) ℝ :=
  let fStar := sspUpwindPredictor1D1V dt DxPlus DxMinus DvPlus DvMinus v ECurr
    CPrev U1Prev U2Prev CCurr U1Curr U2Curr
  let Fp := kfvsFluxPlus1D hv v CCurr U1Curr U2Curr
  let Fm := kfvsFluxMinus1D hv v CCurr U1Curr U2Curr
  let Fhat := kfvsInterfaceFlux1D Fp Fm
  let ρCurr := discreteRho1D hv (lowRankMatrix1D1V CCurr U1Curr U2Curr)
  let UNext := macroSSPUpdate1D dt hx UPrev UCurr Fhat (macroSource1D ρCurr ECurr)
  let ρM : ZMod Nx → ℝ := fun j ↦ UNext j 0
  let JM : ZMod Nx → ℝ := fun j ↦ UNext j 1
  let eM : ZMod Nx → ℝ := fun j ↦ UNext j 2
  let ENext := poissonSolve ρM
  let κM := kineticEnergyFromMacro eM ENext
  lomacTruncate1D hv w v ε ρM JM κM fStar

/-- **Local Mass, Momentum, and Energy Conservation** (`algorithm.tex:391-394`):
at every spatial cell $j \in \mathrm{ZMod}\, N_x$, the updated low-rank kinetic distribution
$\mathbf{f}^{n+1}$ of `lomacStep1D1V` satisfies the exact discrete local flux-difference
conservation laws `\label{eq:Uupdate}` for mass density $\rho(\mathbf{f}^{n+1})_j$, momentum
density $J(\mathbf{f}^{n+1})_j$, and total energy density
$e(\mathbf{f}^{n+1}, E^{n+1})_j = \kappa(\mathbf{f}^{n+1})_j + \frac{1}{2}(E_j^{n+1})^2$. -/
theorem lomacStep1D1V_local_conservation {Nx Nv rPrev rCurr : ℕ} [NeZero Nx]
    {hv ε : ℝ} {v w : Fin Nv → ℝ} (hG : IsSymmetricVelGrid hv v w) (hε : 0 ≤ ε)
    (hx dt : ℝ)
    (DxPlus DxMinus : (ZMod Nx → ℝ) → (ZMod Nx → ℝ))
    (DvPlus DvMinus : (Fin Nv → ℝ) → (Fin Nv → ℝ))
    (UPrev UCurr : ZMod Nx → Fin 3 → ℝ)
    (ECurr : ZMod Nx → ℝ)
    (poissonSolve : (ZMod Nx → ℝ) → (ZMod Nx → ℝ))
    (CPrev : Fin rPrev → ℝ) (U1Prev : Fin rPrev → ZMod Nx → ℝ) (U2Prev : Fin rPrev → Fin Nv → ℝ)
    (CCurr : Fin rCurr → ℝ) (U1Curr : Fin rCurr → ZMod Nx → ℝ) (U2Curr : Fin rCurr → Fin Nv → ℝ)
    (j : ZMod Nx) :
    let fNext := lomacStep1D1V hv hx dt ε w v DxPlus DxMinus DvPlus DvMinus
      UPrev UCurr ECurr poissonSolve CPrev U1Prev U2Prev CCurr U1Curr U2Curr
    let Fhat := kfvsInterfaceFlux1D
      (kfvsFluxPlus1D hv v CCurr U1Curr U2Curr)
      (kfvsFluxMinus1D hv v CCurr U1Curr U2Curr)
    let ρCurr := discreteRho1D hv (lowRankMatrix1D1V CCurr U1Curr U2Curr)
    let UNext := macroSSPUpdate1D dt hx UPrev UCurr Fhat (macroSource1D ρCurr ECurr)
    let ENext := poissonSolve (fun i ↦ UNext i 0)
    discreteRho1D hv fNext j =
        (1 / 4 : ℝ) * UPrev j 0 + (3 / 4 : ℝ) * UCurr j 0 -
          ((3 / 2 : ℝ) * dt / hx) * (Fhat j 0 - Fhat (j - 1) 0) ∧
      discreteJ1D hv v fNext j =
        (1 / 4 : ℝ) * UPrev j 1 + (3 / 4 : ℝ) * UCurr j 1 +
          (3 / 2 : ℝ) * dt * (-(1 / hx) * (Fhat j 1 - Fhat (j - 1) 1) + ρCurr j * ECurr j) ∧
      discreteTotalEnergy1D hv v fNext ENext j =
        (1 / 4 : ℝ) * UPrev j 2 + (3 / 4 : ℝ) * UCurr j 2 -
          ((3 / 2 : ℝ) * dt / hx) * (Fhat j 2 - Fhat (j - 1) 2) := by
  intro fNext Fhat ρCurr UNext ENext
  have hmom := lomacTruncate1D_moments hG hε
    (fun i ↦ UNext i 0) (fun i ↦ UNext i 1)
    (kineticEnergyFromMacro (fun i ↦ UNext i 2) ENext)
    (sspUpwindPredictor1D1V dt DxPlus DxMinus DvPlus DvMinus v ECurr
      CPrev U1Prev U2Prev CCurr U1Curr U2Curr) j
  refine ⟨?_, ?_, ?_⟩
  · change discreteRho1D hv (lomacTruncate1D _ _ _ _ _ _ _ _) j = _
    rw [hmom.1]
    simp only [UNext, macroSSPUpdate1D_def, macroSource1D_mass]
    ring
  · change discreteJ1D hv v (lomacTruncate1D _ _ _ _ _ _ _ _) j = _
    rw [hmom.2.1]
    simp only [UNext, macroSSPUpdate1D_def, macroSource1D_mom]
  · rw [discreteTotalEnergy1D_def]
    change discreteKappa1D hv v (lomacTruncate1D _ _ _ _ _ _ _ _) j + _ = _
    rw [hmom.2.2, kineticEnergyFromMacro_add_electric]
    simp only [UNext, macroSSPUpdate1D_def, macroSource1D_energy]
    ring

/-- Periodic flux-difference telescoping on `ZMod Nx`:
$\sum_{j \in \mathrm{ZMod}\, N_x} (g_j - g_{j-1}) = 0$. -/
theorem sum_flux_diff_zmod_eq_zero {Nx : ℕ} [NeZero Nx] (g : ZMod Nx → ℝ) :
    ∑ j : ZMod Nx, (g j - g (j - 1)) = 0 := by
  rw [Finset.sum_sub_distrib]
  have hshift : (∑ j : ZMod Nx, g (j - 1)) = ∑ j : ZMod Nx, g j :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod Nx)) g
  rw [hshift, sub_self]

/-- **Global Periodic Mass and Total Energy Conservation**: summing over all periodic spatial cells
$j \in \mathrm{ZMod}\, N_x$, the total discrete mass and total discrete energy of $\mathbf{f}^{n+1}$
satisfy $M^{n+1} = \frac{1}{4} M^{n-2} + \frac{3}{4} M^n$ and
$\mathcal{E}^{n+1} = \frac{1}{4}\mathcal{E}^{n-2} + \frac{3}{4}\mathcal{E}^n$ identically. -/
theorem lomacStep1D1V_global_mass_energy_conservation {Nx Nv rPrev rCurr : ℕ} [NeZero Nx]
    {hv hx dt ε : ℝ} {v w : Fin Nv → ℝ} (hG : IsSymmetricVelGrid hv v w) (hε : 0 ≤ ε)
    (DxPlus DxMinus : (ZMod Nx → ℝ) → (ZMod Nx → ℝ))
    (DvPlus DvMinus : (Fin Nv → ℝ) → (Fin Nv → ℝ))
    (UPrev UCurr : ZMod Nx → Fin 3 → ℝ)
    (ECurr : ZMod Nx → ℝ)
    (poissonSolve : (ZMod Nx → ℝ) → (ZMod Nx → ℝ))
    (CPrev : Fin rPrev → ℝ) (U1Prev : Fin rPrev → ZMod Nx → ℝ) (U2Prev : Fin rPrev → Fin Nv → ℝ)
    (CCurr : Fin rCurr → ℝ) (U1Curr : Fin rCurr → ZMod Nx → ℝ) (U2Curr : Fin rCurr → Fin Nv → ℝ) :
    let fNext := lomacStep1D1V hv hx dt ε w v DxPlus DxMinus DvPlus DvMinus
      UPrev UCurr ECurr poissonSolve CPrev U1Prev U2Prev CCurr U1Curr U2Curr
    let Fhat := kfvsInterfaceFlux1D
      (kfvsFluxPlus1D hv v CCurr U1Curr U2Curr)
      (kfvsFluxMinus1D hv v CCurr U1Curr U2Curr)
    let ρCurr := discreteRho1D hv (lowRankMatrix1D1V CCurr U1Curr U2Curr)
    let UNext := macroSSPUpdate1D dt hx UPrev UCurr Fhat (macroSource1D ρCurr ECurr)
    let ENext := poissonSolve (fun i ↦ UNext i 0)
    hx * (∑ j : ZMod Nx, discreteRho1D hv fNext j) =
        (1 / 4 : ℝ) * (hx * ∑ j : ZMod Nx, UPrev j 0) +
          (3 / 4 : ℝ) * (hx * ∑ j : ZMod Nx, UCurr j 0) ∧
      hx * (∑ j : ZMod Nx, discreteTotalEnergy1D hv v fNext ENext j) =
        (1 / 4 : ℝ) * (hx * ∑ j : ZMod Nx, UPrev j 2) +
          (3 / 4 : ℝ) * (hx * ∑ j : ZMod Nx, UCurr j 2) := by
  intro fNext Fhat ρCurr UNext ENext
  have hloc := lomacStep1D1V_local_conservation hG hε hx dt DxPlus DxMinus DvPlus DvMinus
    UPrev UCurr ECurr poissonSolve CPrev U1Prev U2Prev CCurr U1Curr U2Curr
  refine ⟨?_, ?_⟩
  · have hsum : (∑ j : ZMod Nx, discreteRho1D hv fNext j) =
        (1 / 4 : ℝ) * (∑ j : ZMod Nx, UPrev j 0) +
          (3 / 4 : ℝ) * (∑ j : ZMod Nx, UCurr j 0) -
          ((3 / 2 : ℝ) * dt / hx) * ∑ j : ZMod Nx, (Fhat j 0 - Fhat (j - 1) 0) := by
      rw [Finset.sum_congr rfl fun j _ ↦ (hloc j).1]
      simp [Fhat, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum, sum_flux_diff_zmod_eq_zero, mul_zero, sub_zero]
    ring
  · have hsum : (∑ j : ZMod Nx, discreteTotalEnergy1D hv v fNext ENext j) =
        (1 / 4 : ℝ) * (∑ j : ZMod Nx, UPrev j 2) +
          (3 / 4 : ℝ) * (∑ j : ZMod Nx, UCurr j 2) -
          ((3 / 2 : ℝ) * dt / hx) * ∑ j : ZMod Nx, (Fhat j 2 - Fhat (j - 1) 2) := by
      rw [Finset.sum_congr rfl fun j _ ↦ (hloc j).2.2]
      simp [Fhat, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum, sum_flux_diff_zmod_eq_zero, mul_zero, sub_zero]
    ring

/-- Any skew-symmetric discrete derivative operator $D$ ($D^\top = -D$, as in Fourier spectral or
central-difference Poisson solvers) with zero-mean electric field $\sum_j E_j = 0$ satisfies zero
discrete electrostatic self-force $\sum_j \rho_j E_j = 0$ when $\rho_j - \rho_0 = (D E)_j$. -/
theorem skewSymmetric_poisson_zero_self_force {ιx : Type*} [Fintype ιx]
    {D : Matrix ιx ιx ℝ} (hskew : Dᵀ = -D) {ρ E : ιx → ℝ} {ρ₀ : ℝ}
    (hgauss : ∀ j, ρ j - ρ₀ = (D *ᵥ E) j) (hmean : ∑ j : ιx, E j = 0) :
    ∑ j : ιx, ρ j * E j = 0 := by
  have hrho : ∀ j, ρ j = ρ₀ + (D *ᵥ E) j := fun j ↦ eq_add_of_sub_eq' (hgauss j)
  have hquad : ∑ j : ιx, (D *ᵥ E) j * E j = 0 := by
    have hentry : ∀ i j : ιx, D j i = -D i j := fun i j ↦ by
      have h := congr_fun (congr_fun hskew i) j
      simpa [Matrix.transpose_apply] using h
    have hanti : (∑ j : ιx, ∑ i : ιx, D j i * (E i * E j)) =
        -(∑ j : ιx, ∑ i : ιx, D j i * (E i * E j)) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hentry i j]
      ring
    have hzero : (∑ j : ιx, ∑ i : ιx, D j i * (E i * E j)) = 0 := by linarith
    simpa [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc] using hzero
  simp_rw [hrho, add_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hmean, mul_zero, zero_add, hquad]

/-- **Global Periodic Momentum Balance and Conservation**: total discrete momentum satisfies
$P^{n+1} = \frac{1}{4} P^{n-2} + \frac{3}{4} P^n + \frac{3}{2}\Delta t\, h_x \sum_j \rho_j^n E_j^n$,
and is strictly conserved whenever $\sum_j \rho_j^n E_j^n = 0$. -/
theorem lomacStep1D1V_global_momentum_conservation {Nx Nv rPrev rCurr : ℕ} [NeZero Nx]
    {hv hx dt ε : ℝ} {v w : Fin Nv → ℝ} (hG : IsSymmetricVelGrid hv v w) (hε : 0 ≤ ε)
    (DxPlus DxMinus : (ZMod Nx → ℝ) → (ZMod Nx → ℝ))
    (DvPlus DvMinus : (Fin Nv → ℝ) → (Fin Nv → ℝ))
    (UPrev UCurr : ZMod Nx → Fin 3 → ℝ)
    (ECurr : ZMod Nx → ℝ)
    (poissonSolve : (ZMod Nx → ℝ) → (ZMod Nx → ℝ))
    (CPrev : Fin rPrev → ℝ) (U1Prev : Fin rPrev → ZMod Nx → ℝ) (U2Prev : Fin rPrev → Fin Nv → ℝ)
    (CCurr : Fin rCurr → ℝ) (U1Curr : Fin rCurr → ZMod Nx → ℝ) (U2Curr : Fin rCurr → Fin Nv → ℝ)
    (hzero_force : ∑ j : ZMod Nx,
      discreteRho1D hv (lowRankMatrix1D1V CCurr U1Curr U2Curr) j * ECurr j = 0) :
    let fNext := lomacStep1D1V hv hx dt ε w v DxPlus DxMinus DvPlus DvMinus
      UPrev UCurr ECurr poissonSolve CPrev U1Prev U2Prev CCurr U1Curr U2Curr
    hx * (∑ j : ZMod Nx, discreteJ1D hv v fNext j) =
      (1 / 4 : ℝ) * (hx * ∑ j : ZMod Nx, UPrev j 1) +
        (3 / 4 : ℝ) * (hx * ∑ j : ZMod Nx, UCurr j 1) := by
  intro fNext
  have hloc := lomacStep1D1V_local_conservation hG hε hx dt DxPlus DxMinus DvPlus DvMinus
    UPrev UCurr ECurr poissonSolve CPrev U1Prev U2Prev CCurr U1Curr U2Curr
  set Fhat := kfvsInterfaceFlux1D
    (kfvsFluxPlus1D hv v CCurr U1Curr U2Curr)
    (kfvsFluxMinus1D hv v CCurr U1Curr U2Curr)
  set ρCurr := discreteRho1D hv (lowRankMatrix1D1V CCurr U1Curr U2Curr)
  have hsum : (∑ j : ZMod Nx, discreteJ1D hv v fNext j) =
      (1 / 4 : ℝ) * (∑ j : ZMod Nx, UPrev j 1) +
        (3 / 4 : ℝ) * (∑ j : ZMod Nx, UCurr j 1) +
        (3 / 2 : ℝ) * dt * (-(1 / hx) * (∑ j : ZMod Nx, (Fhat j 1 - Fhat (j - 1) 1)) +
          ∑ j : ZMod Nx, ρCurr j * ECurr j) := by
    rw [Finset.sum_congr rfl fun j _ ↦ (hloc j).2.1]
    simp_rw [mul_add]
    simp [Fhat, ρCurr, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum, sum_flux_diff_zmod_eq_zero, hzero_force]
  ring

end LoMaC1D1VConservation

end Papers.arxiv_2207_00518

end
