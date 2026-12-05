module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhisheng Yin, Nan Cheng, Tom H. Luan,
   Yilong Hui, Wei Wang, "Green Interference Based Symbiotic Security in Integrated
   Satellite-terrestrial Communications", arXiv:2206.02407 (v1),
   https://arxiv.org/abs/2206.02407. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02407.Reformulation

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Power Minimization Duality, KKT Stationarity, and Repaired SDR Rank Analysis

This module formalizes the auxiliary transmit-power minimization problem $\mathcal{P}3$, the
optimality bridge from $\mathcal{P}3$ to the semidefinite-relaxation subproblem $\mathcal{P}2$
(Proposition 1), the Karush-Kuhn-Tucker (KKT) Lagrangian stationarity and complementary-slackness
system of Appendix A, sharp repaired KKT rank bounds for the satellite and base-station
beamforming covariance matrices, and explicit counterexamples refuting Theorem 1 as stated in the
source paper under standard Lean axioms.

## Main declarations

- `objP3`, `SatTerrSystem.FeasibleP3`, `convexOn_objP3`, `SatTerrSystem.convex_feasibleP3`:
  Total transmit-power objective and convex feasibility region of problem $\mathcal{P}3$.
- `SatTerrSystem.proposition1_feasibleP3_optimal_P2`: Every feasible solution of $\mathcal{P}3$ at
  the optimal value $\varphi^\circ$ of $\mathcal{P}2$ attains objective value $\varphi^\circ$ and
  is globally optimal for $\mathcal{P}2$.
- `KKTMultipliersP3`, `SatTerrSystem.kktThetaW`, `SatTerrSystem.kktThetaF`,
  `SatTerrSystem.kktThetaW_posDef`, `SatTerrSystem.kktThetaF_posDef`, `IsKKTPointP3`,
  `SatTerrSystem.kktThetaW_mul_W_eq`, `SatTerrSystem.kktThetaF_mul_F_eq`: Dual multipliers,
  strictly positive-definite KKT matrices $\mathbf{\Theta}_{W,k}, \mathbf{\Theta}_{F,k}$, KKT
  stationarity and complementary slackness, and post-multiplied matrix equations.
- `SatTerrSystem.kktMatD`, `SatTerrSystem.kktMatE`, `SatTerrSystem.kktMatA`,
  `SatTerrSystem.kktMatE_mul_W_rank_le_one`, `SatTerrSystem.card_le_kktMatD_rank_add_two`,
  `SatTerrSystem.card_le_kktMatA_rank_add_two`: Intermediate KKT matrices $\mathbf{D}_k$,
  $\mathbf{E}_k$, and $\mathbf{A}_k$ and their valid rank inequalities from Appendix A.
- `SatTerrSystem.kkt_rank_W_le_three`, `SatTerrSystem.kkt_rank_F_le_three`,
  `SatTerrSystem.kkt_rank_W_le_two_of_EW_zero`,
  `SatTerrSystem.kkt_rank_W_eq_one_of_single_active`,
  `SatTerrSystem.kkt_rank_F_eq_one_of_single_active`: Sharp repaired KKT rank bounds and
  single-active-channel rank-one tightness theorems.
- `counterexample_theorem1_feasible_rank_two`, `counterexample_theorem1_kkt_rank_two`: Explicit
  two-beam, two-antenna counterexamples demonstrating rank-two feasible and KKT solutions of
  $\mathcal{P}3$ at the true supremum $\varphi^\circ$ of $\mathcal{P}2$.

## Source correspondence

- `zsyin_Sub1.tex` (`arXiv:2206.02407v1`), Section IV-B
  (problem $\mathcal{P}3$ in eqs. (37a)–(37c), Proposition 1 and eq. (38), Theorem 1) and
  Appendix A (eqs. (56)–(73)).
-/

public section

namespace Papers.arxiv_2206_02407

open scoped BigOperators Matrix ComplexOrder

/-! ### Power Minimization Problem P3 and Proposition 1 (Section IV-B, eqs. (37a)–(38)) -/

/-- Total satellite and base-station transmit-power objective
$\sum_{i=1}^N (\mathrm{Re}\,\mathrm{Tr}(\mathbf{W}_i) + \mathrm{Re}\,\mathrm{Tr}(\mathbf{F}_i))$
of the auxiliary power-minimization subproblem. -/
def objP3 {N M : ℕ}
    (W : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F : Fin N → Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  ∑ i, ((W i).trace.re + (F i).trace.re)

/-- Explicit unfolding formula for `objP3`. -/
lemma objP3_def {N M : ℕ}
    (W : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F : Fin N → Matrix (Fin M) (Fin M) ℂ) :
    objP3 W F = ∑ i, ((W i).trace.re + (F i).trace.re) := by
  rfl

/-- Evaluating `objP3` at zero covariance matrices gives zero transmit power. -/
@[simp]
lemma objP3_zero {N M : ℕ} :
    objP3 (0 : Fin N → Matrix (Fin N) (Fin N) ℂ) (0 : Fin N → Matrix (Fin M) (Fin M) ℂ) = 0 := by
  simp [objP3_def]

/-- Additivity of `objP3` in the covariance matrix pairs $(\mathbf{W}, \mathbf{F})$. -/
lemma objP3_add {N M : ℕ}
    (W₁ W₂ : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F₁ F₂ : Fin N → Matrix (Fin M) (Fin M) ℂ) :
    objP3 (W₁ + W₂) (F₁ + F₂) = objP3 W₁ F₁ + objP3 W₂ F₂ := by
  simp only [objP3_def, Pi.add_apply, Matrix.trace_add, Complex.add_re, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Real scalar homogeneity of `objP3` in the covariance matrix pairs
$(\mathbf{W}, \mathbf{F})$. -/
lemma objP3_smul {N M : ℕ} (c : ℝ)
    (W : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F : Fin N → Matrix (Fin M) (Fin M) ℂ) :
    objP3 (c • W) (c • F) = c * objP3 W F := by
  simp only [objP3_def, Pi.smul_apply, Matrix.trace_smul, Complex.smul_re, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Nonnegativity of `objP3` for positive semidefinite covariance matrices. -/
lemma objP3_nonneg {N M : ℕ}
    {W : Fin N → Matrix (Fin N) (Fin N) ℂ}
    {F : Fin N → Matrix (Fin M) (Fin M) ℂ}
    (hW : ∀ i, (W i).PosSemidef) (hF : ∀ i, (F i).PosSemidef) :
    0 ≤ objP3 W F := by
  rw [objP3_def]
  refine Finset.sum_nonneg fun i _ ↦ add_nonneg ?_ ?_
  · exact (Complex.nonneg_iff.mp (hW i).trace_nonneg).1
  · exact (Complex.nonneg_iff.mp (hF i).trace_nonneg).1

/-- Joint convexity of the transmit-power minimization objective `objP3`. -/
theorem convexOn_objP3 {N M : ℕ} :
    ConvexOn ℝ Set.univ
      (fun x : (Fin N → Matrix (Fin N) (Fin N) ℂ) × (Fin N → Matrix (Fin M) (Fin M) ℂ) ↦
        objP3 x.1 x.2) := by
  refine ⟨convex_univ, ?_⟩
  rintro ⟨W₁, F₁⟩ _ ⟨W₂, F₂⟩ _ a b _ _ _
  change objP3 (a • W₁ + b • W₂) (a • F₁ + b • F₂) ≤ a • objP3 W₁ F₁ + b • objP3 W₂ F₂
  rw [objP3_add, objP3_smul, objP3_smul]
  simp only [smul_eq_mul]
  linarith

namespace SatTerrSystem

variable {N M : ℕ} (sys : SatTerrSystem N M)

/-- Feasibility predicate for the auxiliary power-minimization subproblem at Taylor expansion
point `tp` and target rate threshold `phiCirc`. -/
def FeasibleP3 (tp : TaylorPoint N) (phiCirc : ℝ)
    (W : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F : Fin N → Matrix (Fin M) (Fin M) ℂ)
    (vars : ExpVars N) : Prop :=
  sys.FeasibleP2 tp W F vars ∧ phiCirc ≤ objP2 vars

/-- Explicit unfolding equivalence for `SatTerrSystem.FeasibleP3`. -/
lemma feasibleP3_def (tp : TaylorPoint N) (phiCirc : ℝ)
    (W : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F : Fin N → Matrix (Fin M) (Fin M) ℂ)
    (vars : ExpVars N) :
    sys.FeasibleP3 tp phiCirc W F vars ↔
      sys.FeasibleP2 tp W F vars ∧ phiCirc ≤ objP2 vars := by
  rfl

/-- Convexity of the feasible region of `SatTerrSystem.FeasibleP3` jointly in $(\mathbf{W},
\mathbf{F}, \text{vars})$. -/
theorem convex_feasibleP3 (tp : TaylorPoint N) (phiCirc : ℝ) :
    Convex ℝ {x : (Fin N → Matrix (Fin N) (Fin N) ℂ) ×
        (Fin N → Matrix (Fin M) (Fin M) ℂ) × ExpVars N |
      sys.FeasibleP3 tp phiCirc x.1 x.2.1 x.2.2} := by
  rintro ⟨W₁, F₁, v₁⟩ h₁ ⟨W₂, F₂, v₂⟩ h₂ a b ha hb hab
  have h₁' : sys.FeasibleP3 tp phiCirc W₁ F₁ v₁ := h₁
  have h₂' : sys.FeasibleP3 tp phiCirc W₂ F₂ v₂ := h₂
  change sys.FeasibleP3 tp phiCirc (a • W₁ + b • W₂) (a • F₁ + b • F₂) (a • v₁ + b • v₂)
  rw [sys.feasibleP3_def] at h₁' h₂' ⊢
  have hP2₁ : (W₁, F₁, v₁) ∈ {x | sys.FeasibleP2 tp x.1 x.2.1 x.2.2} := h₁'.1
  have hP2₂ : (W₂, F₂, v₂) ∈ {x | sys.FeasibleP2 tp x.1 x.2.1 x.2.2} := h₂'.1
  refine ⟨sys.convex_feasibleP2 tp hP2₁ hP2₂ ha hb hab, ?_⟩
  rw [objP2_add, objP2_smul, objP2_smul]
  have hle₁ := mul_le_mul_of_nonneg_left h₁'.2 ha
  have hle₂ := mul_le_mul_of_nonneg_left h₂'.2 hb
  have hlhs : a * phiCirc + b * phiCirc = phiCirc := by
    linear_combination phiCirc * hab
  linarith

/-- Optimality transfer from the power-minimization subproblem to the rate-maximization
subproblem: whenever `phiCirc` upper-bounds `objP2` over all points satisfying
`SatTerrSystem.FeasibleP2`, every point satisfying `SatTerrSystem.FeasibleP3` at threshold
`phiCirc` attains `objP2 vars = phiCirc` and is globally optimal for
`SatTerrSystem.FeasibleP2`. -/
theorem proposition1_feasibleP3_optimal_P2 {tp : TaylorPoint N} {phiCirc : ℝ}
    {W : Fin N → Matrix (Fin N) (Fin N) ℂ}
    {F : Fin N → Matrix (Fin M) (Fin M) ℂ}
    {vars : ExpVars N}
    (hopt : ∀ W' F' vars', sys.FeasibleP2 tp W' F' vars' → objP2 vars' ≤ phiCirc)
    (hfeas : sys.FeasibleP3 tp phiCirc W F vars) :
    sys.FeasibleP2 tp W F vars ∧
      objP2 vars = phiCirc ∧
      ∀ W' F' vars', sys.FeasibleP2 tp W' F' vars' → objP2 vars' ≤ objP2 vars := by
  rw [sys.feasibleP3_def] at hfeas
  rcases hfeas with ⟨hP2, hge⟩
  have hle : objP2 vars ≤ phiCirc := hopt W F vars hP2
  have heq : objP2 vars = phiCirc := le_antisymm hle hge
  refine ⟨hP2, heq, fun W' F' vars' hP2' ↦ ?_⟩
  exact (hopt W' F' vars' hP2').trans_eq heq.symm

end SatTerrSystem

/-! ### KKT Multipliers, Positive-Definite Matrices, and Stationarity (Appendix A) -/

/-- Dual Lagrange multiplier bundle for the convex power-minimization subproblem, consisting of
nonnegative scalar multipliers for the rate and trace constraints together with positive
semidefinite matrix multipliers $\mathbf{U}_k \succeq 0$ and $\mathbf{L}_k \succeq 0$ for the
semidefinite cone constraints $\mathbf{W}_k \succeq 0$ and $\mathbf{F}_k \succeq 0$. -/
structure KKTMultipliersP3 (N M : ℕ) where
  /-- Scalar multipliers $\xi_k \ge 0$ associated with the target rate lower bound. -/
  ξ : Fin N → ℝ
  /-- Scalar multipliers $\lambda_k \ge 0$ for the satellite user signal-plus-noise
  constraints. -/
  lam : Fin N → ℝ
  /-- Scalar multipliers $\rho_k \ge 0$ for the satellite-eavesdropper denominator constraints. -/
  rho : Fin N → ℝ
  /-- Scalar multipliers $\tau_k \ge 0$ for the linearized satellite user denominator bounds. -/
  tau : Fin N → ℝ
  /-- Scalar multipliers $\zeta_k \ge 0$ for the linearized eavesdropper numerator bounds. -/
  zeta : Fin N → ℝ
  /-- Scalar multipliers $\upsilon_k \ge 0$ for the linearized terrestrial denominator bounds. -/
  upsilon : Fin N → ℝ
  /-- Scalar multipliers $\vartheta_k \ge 0$ for the terrestrial user numerator constraints. -/
  vartheta : Fin N → ℝ
  /-- Scalar multipliers $\phi_k \ge 0$ for the affine terrestrial secrecy threshold
  constraints. -/
  phi : Fin N → ℝ
  /-- Scalar multipliers $\beta_k \ge 0$ for the total satellite transmit-power budget. -/
  beta : Fin N → ℝ
  /-- Scalar multipliers $\varsigma_k \ge 0$ for the terrestrial-eavesdropper denominator
  bounds. -/
  varsigma : Fin N → ℝ
  /-- Scalar multipliers $\kappa_k \ge 0$ for the per-base-station transmit-power budgets. -/
  kappa : Fin N → ℝ
  /-- Dual positive semidefinite matrix multipliers $\mathbf{U}_k$ for
  $\mathbf{W}_k \succeq 0$. -/
  U : Fin N → Matrix (Fin N) (Fin N) ℂ
  /-- Dual positive semidefinite matrix multipliers $\mathbf{L}_k$ for
  $\mathbf{F}_k \succeq 0$. -/
  L : Fin N → Matrix (Fin M) (Fin M) ℂ
  /-- Dual nonnegativity $\xi_k \ge 0$. -/
  ξ_nonneg : ∀ k, 0 ≤ ξ k
  /-- Dual nonnegativity $\lambda_k \ge 0$. -/
  lam_nonneg : ∀ k, 0 ≤ lam k
  /-- Dual nonnegativity $\rho_k \ge 0$. -/
  rho_nonneg : ∀ k, 0 ≤ rho k
  /-- Dual nonnegativity $\tau_k \ge 0$. -/
  tau_nonneg : ∀ k, 0 ≤ tau k
  /-- Dual nonnegativity $\zeta_k \ge 0$. -/
  zeta_nonneg : ∀ k, 0 ≤ zeta k
  /-- Dual nonnegativity $\upsilon_k \ge 0$. -/
  upsilon_nonneg : ∀ k, 0 ≤ upsilon k
  /-- Dual nonnegativity $\vartheta_k \ge 0$. -/
  vartheta_nonneg : ∀ k, 0 ≤ vartheta k
  /-- Dual nonnegativity $\phi_k \ge 0$. -/
  phi_nonneg : ∀ k, 0 ≤ phi k
  /-- Dual nonnegativity $\beta_k \ge 0$. -/
  beta_nonneg : ∀ k, 0 ≤ beta k
  /-- Dual nonnegativity $\varsigma_k \ge 0$. -/
  varsigma_nonneg : ∀ k, 0 ≤ varsigma k
  /-- Dual nonnegativity $\kappa_k \ge 0$. -/
  kappa_nonneg : ∀ k, 0 ≤ kappa k
  /-- Dual positive semidefiniteness $\mathbf{U}_k \succeq 0$. -/
  U_posSemidef : ∀ k, (U k).PosSemidef
  /-- Dual positive semidefiniteness $\mathbf{L}_k \succeq 0$. -/
  L_posSemidef : ∀ k, (L k).PosSemidef

namespace SatTerrSystem

variable {N M : ℕ} (sys : SatTerrSystem N M)

/-- Positive-definite KKT matrix $\mathbf{\Theta}_{W,k} = (1 + \sum_i \beta_i)\mathbf{I}_N +
(\sum_i \zeta_i)\mathbf{H}_{e,k} + (\sum_{i \ne k} \tau_i)\mathbf{H}_{su,k} +
(\sum_i \upsilon_i)\mathbf{H}_{tu,k}$ collecting the positive-definite identity and nonnegative
interference-penalty terms in the Lagrangian derivative with respect to $\mathbf{W}_k$. -/
noncomputable def kktThetaW (mult : KKTMultipliersP3 N M) (k : Fin N) :
    Matrix (Fin N) (Fin N) ℂ :=
  (((1 + ∑ i, mult.beta i : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) +
    (((∑ i, mult.zeta i : ℝ) : ℂ) • sys.matHE k) +
    (((∑ i ∈ Finset.univ.erase k, mult.tau i : ℝ) : ℂ) • sys.matHSU k) +
    (((∑ i, mult.upsilon i : ℝ) : ℂ) • sys.matHTU k)

/-- Explicit unfolding formula for `SatTerrSystem.kktThetaW`. -/
lemma kktThetaW_def (mult : KKTMultipliersP3 N M) (k : Fin N) :
    sys.kktThetaW mult k =
      (((1 + ∑ i, mult.beta i : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) +
        (((∑ i, mult.zeta i : ℝ) : ℂ) • sys.matHE k) +
        (((∑ i ∈ Finset.univ.erase k, mult.tau i : ℝ) : ℂ) • sys.matHSU k) +
        (((∑ i, mult.upsilon i : ℝ) : ℂ) • sys.matHTU k) := by
  rfl

/-- Positive-definite KKT matrix $\mathbf{\Theta}_{F,k} = (1 + \sum_i \kappa_i)\mathbf{I}_M +
\tau_k \mathbf{G}_{su,k} + \zeta_k \mathbf{G}_{e,k}$ collecting the positive-definite identity and
nonnegative interference-penalty terms in the Lagrangian derivative with respect to
$\mathbf{F}_k$. -/
noncomputable def kktThetaF (mult : KKTMultipliersP3 N M) (k : Fin N) :
    Matrix (Fin M) (Fin M) ℂ :=
  (((1 + ∑ i, mult.kappa i : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) +
    ((mult.tau k : ℂ) • sys.matGSU k) +
    ((mult.zeta k : ℂ) • sys.matGE k)

/-- Explicit unfolding formula for `SatTerrSystem.kktThetaF`. -/
lemma kktThetaF_def (mult : KKTMultipliersP3 N M) (k : Fin N) :
    sys.kktThetaF mult k =
      (((1 + ∑ i, mult.kappa i : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) +
        ((mult.tau k : ℂ) • sys.matGSU k) +
        ((mult.zeta k : ℂ) • sys.matGE k) := by
  rfl

/-- Strict positive definiteness $\mathbf{\Theta}_{W,k} \succ 0$ of `SatTerrSystem.kktThetaW` for
every valid dual multiplier bundle `mult`. -/
theorem kktThetaW_posDef (mult : KKTMultipliersP3 N M) (k : Fin N) :
    (sys.kktThetaW mult k).PosDef := by
  rw [sys.kktThetaW_def]
  have hbeta : 0 < 1 + ∑ i, mult.beta i :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ ↦ mult.beta_nonneg i)
  have hzeta : 0 ≤ ∑ i, mult.zeta i := Finset.sum_nonneg fun i _ ↦ mult.zeta_nonneg i
  have htau : 0 ≤ ∑ i ∈ Finset.univ.erase k, mult.tau i :=
    Finset.sum_nonneg fun i _ ↦ mult.tau_nonneg i
  have hups : 0 ≤ ∑ i, mult.upsilon i := Finset.sum_nonneg fun i _ ↦ mult.upsilon_nonneg i
  have h1 : ((((1 + ∑ i, mult.beta i : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))).PosDef :=
    Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr hbeta)
  have h2 : ((((∑ i, mult.zeta i : ℝ) : ℂ) • sys.matHE k)).PosSemidef :=
    (sys.matHE_posSemidef k).smul (Complex.zero_le_real.mpr hzeta)
  have h3 : ((((∑ i ∈ Finset.univ.erase k, mult.tau i : ℝ) : ℂ) • sys.matHSU k)).PosSemidef :=
    (sys.matHSU_posSemidef k).smul (Complex.zero_le_real.mpr htau)
  have h4 : ((((∑ i, mult.upsilon i : ℝ) : ℂ) • sys.matHTU k)).PosSemidef :=
    (sys.matHTU_posSemidef k).smul (Complex.zero_le_real.mpr hups)
  exact ((h1.add_posSemidef h2).add_posSemidef h3).add_posSemidef h4

/-- Strict positive definiteness $\mathbf{\Theta}_{F,k} \succ 0$ of `SatTerrSystem.kktThetaF` for
every valid dual multiplier bundle `mult`. -/
theorem kktThetaF_posDef (mult : KKTMultipliersP3 N M) (k : Fin N) :
    (sys.kktThetaF mult k).PosDef := by
  rw [sys.kktThetaF_def]
  have hkappa : 0 < 1 + ∑ i, mult.kappa i :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ ↦ mult.kappa_nonneg i)
  have h1 : ((((1 + ∑ i, mult.kappa i : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))).PosDef :=
    Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr hkappa)
  have h2 : (((mult.tau k : ℂ) • sys.matGSU k)).PosSemidef :=
    (sys.matGSU_posSemidef k).smul (Complex.zero_le_real.mpr (mult.tau_nonneg k))
  have h3 : (((mult.zeta k : ℂ) • sys.matGE k)).PosSemidef :=
    (sys.matGE_posSemidef k).smul (Complex.zero_le_real.mpr (mult.zeta_nonneg k))
  exact (h1.add_posSemidef h2).add_posSemidef h3

/-- Nonsingularity (`IsUnit`) of `SatTerrSystem.kktThetaW` deduced from its positive
definiteness. -/
theorem kktThetaW_isUnit (mult : KKTMultipliersP3 N M) (k : Fin N) :
    IsUnit (sys.kktThetaW mult k) :=
  (sys.kktThetaW_posDef mult k).isUnit

/-- Nonsingularity (`IsUnit`) of `SatTerrSystem.kktThetaF` deduced from its positive
definiteness. -/
theorem kktThetaF_isUnit (mult : KKTMultipliersP3 N M) (k : Fin N) :
    IsUnit (sys.kktThetaF mult k) :=
  (sys.kktThetaF_posDef mult k).isUnit

end SatTerrSystem

/-- Karush-Kuhn-Tucker (KKT) primal feasibility, matrix stationarity, and complementary-slackness
conditions with respect to $(\mathbf{W}_k, \mathbf{F}_k)$ for the power-minimization
subproblem, formalizing Appendix A eqs. (57)–(59) and (70)–(72) (without imposing scalar
stationarity or scalar complementary slackness). -/
structure IsKKTPointP3 {N M : ℕ} (sys : SatTerrSystem N M)
    (tp : TaylorPoint N) (phiCirc : ℝ)
    (W : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F : Fin N → Matrix (Fin M) (Fin M) ℂ)
    (vars : ExpVars N)
    (mult : KKTMultipliersP3 N M) : Prop where
  /-- Primal feasibility of $(\mathbf{W}, \mathbf{F}, \text{vars})$ in
  `SatTerrSystem.FeasibleP3`. -/
  feasible : sys.FeasibleP3 tp phiCirc W F vars
  /-- Lagrangian matrix stationarity with respect to $\mathbf{W}_k$. -/
  stationarity_W : ∀ k,
    sys.kktThetaW mult k -
      ((((∑ i, mult.lam i : ℝ) : ℂ) • sys.matHSU k) +
        (((∑ i ∈ Finset.univ.erase k, mult.rho i + ∑ i, mult.varsigma i : ℝ) : ℂ) •
          sys.matHE k) +
        (((∑ i, mult.vartheta i : ℝ) : ℂ) • sys.matHTU k)) = mult.U k
  /-- Semidefinite complementary slackness $\mathbf{U}_k \mathbf{W}_k = 0$. -/
  compSlack_W : ∀ k, mult.U k * W k = 0
  /-- Lagrangian matrix stationarity with respect to $\mathbf{F}_k$. -/
  stationarity_F : ∀ k,
    sys.kktThetaF mult k -
      (((mult.lam k : ℂ) • sys.matGSU k) +
        ((mult.rho k : ℂ) • sys.matGE k) +
        ((mult.vartheta k : ℂ) • sys.matGTU k)) = mult.L k
  /-- Semidefinite complementary slackness $\mathbf{L}_k \mathbf{F}_k = 0$. -/
  compSlack_F : ∀ k, mult.L k * F k = 0

/-- Explicit logical characterization of `IsKKTPointP3`. -/
lemma isKKTPointP3_iff {N M : ℕ} (sys : SatTerrSystem N M)
    (tp : TaylorPoint N) (phiCirc : ℝ)
    (W : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F : Fin N → Matrix (Fin M) (Fin M) ℂ)
    (vars : ExpVars N)
    (mult : KKTMultipliersP3 N M) :
    IsKKTPointP3 sys tp phiCirc W F vars mult ↔
      sys.FeasibleP3 tp phiCirc W F vars ∧
      (∀ k, sys.kktThetaW mult k -
        ((((∑ i, mult.lam i : ℝ) : ℂ) • sys.matHSU k) +
          (((∑ i ∈ Finset.univ.erase k, mult.rho i + ∑ i, mult.varsigma i : ℝ) : ℂ) •
            sys.matHE k) +
          (((∑ i, mult.vartheta i : ℝ) : ℂ) • sys.matHTU k)) = mult.U k) ∧
      (∀ k, mult.U k * W k = 0) ∧
      (∀ k, sys.kktThetaF mult k -
        (((mult.lam k : ℂ) • sys.matGSU k) +
          ((mult.rho k : ℂ) • sys.matGE k) +
          ((mult.vartheta k : ℂ) • sys.matGTU k)) = mult.L k) ∧
      (∀ k, mult.L k * F k = 0) :=
  ⟨fun h ↦ ⟨h.feasible, h.stationarity_W, h.compSlack_W, h.stationarity_F, h.compSlack_F⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅⟩⟩

namespace SatTerrSystem

variable {N M : ℕ} (sys : SatTerrSystem N M)

/-- Post-multiplied KKT identity for $\mathbf{W}_k$: multiplying the $\mathbf{W}_k$-stationarity
equation on the right by $\mathbf{W}_k$ and applying $\mathbf{U}_k \mathbf{W}_k = 0$ expresses
$\mathbf{\Theta}_{W,k} \mathbf{W}_k$ as the product of at most three rank-one channel terms with
$\mathbf{W}_k$. -/
theorem kktThetaW_mul_W_eq {tp : TaylorPoint N} {phiCirc : ℝ}
    {W : Fin N → Matrix (Fin N) (Fin N) ℂ}
    {F : Fin N → Matrix (Fin M) (Fin M) ℂ}
    {vars : ExpVars N} {mult : KKTMultipliersP3 N M}
    (hkkt : IsKKTPointP3 sys tp phiCirc W F vars mult) (k : Fin N) :
    sys.kktThetaW mult k * W k =
      ((((∑ i, mult.lam i : ℝ) : ℂ) • sys.matHSU k) +
        (((∑ i ∈ Finset.univ.erase k, mult.rho i + ∑ i, mult.varsigma i : ℝ) : ℂ) •
          sys.matHE k) +
        (((∑ i, mult.vartheta i : ℝ) : ℂ) • sys.matHTU k)) * W k := by
  have hstat := congrArg (· * W k) (hkkt.stationarity_W k)
  rw [sub_mul, hkkt.compSlack_W k] at hstat
  exact sub_eq_zero.mp hstat

/-- Post-multiplied KKT identity for $\mathbf{F}_k$: multiplying the $\mathbf{F}_k$-stationarity
equation on the right by $\mathbf{F}_k$ and applying $\mathbf{L}_k \mathbf{F}_k = 0$ expresses
$\mathbf{\Theta}_{F,k} \mathbf{F}_k$ as the product of at most three rank-one channel terms with
$\mathbf{F}_k$. -/
theorem kktThetaF_mul_F_eq {tp : TaylorPoint N} {phiCirc : ℝ}
    {W : Fin N → Matrix (Fin N) (Fin N) ℂ}
    {F : Fin N → Matrix (Fin M) (Fin M) ℂ}
    {vars : ExpVars N} {mult : KKTMultipliersP3 N M}
    (hkkt : IsKKTPointP3 sys tp phiCirc W F vars mult) (k : Fin N) :
    sys.kktThetaF mult k * F k =
      (((mult.lam k : ℂ) • sys.matGSU k) +
        ((mult.rho k : ℂ) • sys.matGE k) +
        ((mult.vartheta k : ℂ) • sys.matGTU k)) * F k := by
  have hstat := congrArg (· * F k) (hkkt.stationarity_F k)
  rw [sub_mul, hkkt.compSlack_F k] at hstat
  exact sub_eq_zero.mp hstat

/-! ### Auxiliary KKT Matrices D, E, and A and Valid Rank Inequalities -/

private lemma rank_smul_le {m n : ℕ} (c : ℂ) (A : Matrix (Fin m) (Fin n) ℂ) :
    (c • A).rank ≤ A.rank := by
  have hmul : c • A = (c • (1 : Matrix (Fin m) (Fin m) ℂ)) * A := by
    rw [Matrix.smul_mul, Matrix.one_mul]
  rw [hmul]
  exact Matrix.rank_mul_le_right _ _

private lemma rank_smul_channelMat_le_one {n : ℕ} (c : ℂ) (h : Fin n → ℂ) :
    (c • channelMat h).rank ≤ 1 :=
  (rank_smul_le c (channelMat h)).trans (channelMat_rank_le_one h)

private lemma one_le_rank_of_ne_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ} (hA : A ≠ 0) :
    1 ≤ A.rank := by
  rw [Nat.one_le_iff_ne_zero]
  intro hzero
  rw [Matrix.rank_eq_finrank_span_cols, Submodule.finrank_eq_zero] at hzero
  apply hA
  ext i j
  have hmem : A.col j ∈ Submodule.span ℂ (Set.range A.col) := Submodule.subset_span ⟨j, rfl⟩
  rw [hzero, Submodule.mem_bot] at hmem
  exact congrFun hmem i

/-- Auxiliary KKT matrix $\mathbf{D}_k = \mathbf{\Theta}_{W,k} -
(\sum_{i \ne k} \rho_i + \sum_i \varsigma_i)\mathbf{H}_{e,k} -
(\sum_i \vartheta_i)\mathbf{H}_{tu,k}$ isolating the satellite user signal term and dual slack
$\mathbf{U}_k$. -/
noncomputable def kktMatD (mult : KKTMultipliersP3 N M) (k : Fin N) :
    Matrix (Fin N) (Fin N) ℂ :=
  sys.kktThetaW mult k -
    (((∑ i ∈ Finset.univ.erase k, mult.rho i + ∑ i, mult.varsigma i : ℝ) : ℂ) • sys.matHE k) -
    (((∑ i, mult.vartheta i : ℝ) : ℂ) • sys.matHTU k)

/-- Explicit unfolding formula for `SatTerrSystem.kktMatD`. -/
lemma kktMatD_def (mult : KKTMultipliersP3 N M) (k : Fin N) :
    sys.kktMatD mult k =
      sys.kktThetaW mult k -
        (((∑ i ∈ Finset.univ.erase k, mult.rho i + ∑ i, mult.varsigma i : ℝ) : ℂ) •
          sys.matHE k) -
        (((∑ i, mult.vartheta i : ℝ) : ℂ) • sys.matHTU k) := by
  rfl

/-- Auxiliary KKT matrix $\mathbf{E}_k = (\sum_i \lambda_i)\mathbf{H}_{su,k} + \mathbf{U}_k$. -/
noncomputable def kktMatE (mult : KKTMultipliersP3 N M) (k : Fin N) :
    Matrix (Fin N) (Fin N) ℂ :=
  (((∑ i, mult.lam i : ℝ) : ℂ) • sys.matHSU k) + mult.U k

/-- Explicit unfolding formula for `SatTerrSystem.kktMatE`. -/
lemma kktMatE_def (mult : KKTMultipliersP3 N M) (k : Fin N) :
    sys.kktMatE mult k = (((∑ i, mult.lam i : ℝ) : ℂ) • sys.matHSU k) + mult.U k := by
  rfl

/-- Auxiliary KKT matrix $\mathbf{A}_k = \mathbf{\Theta}_{F,k} - \lambda_k \mathbf{G}_{su,k} -
\rho_k \mathbf{G}_{e,k}$ isolating the terrestrial user signal term and dual slack
$\mathbf{L}_k$. -/
noncomputable def kktMatA (mult : KKTMultipliersP3 N M) (k : Fin N) :
    Matrix (Fin M) (Fin M) ℂ :=
  sys.kktThetaF mult k -
    ((mult.lam k : ℂ) • sys.matGSU k) -
    ((mult.rho k : ℂ) • sys.matGE k)

/-- Explicit unfolding formula for `SatTerrSystem.kktMatA`. -/
lemma kktMatA_def (mult : KKTMultipliersP3 N M) (k : Fin N) :
    sys.kktMatA mult k =
      sys.kktThetaF mult k -
        ((mult.lam k : ℂ) • sys.matGSU k) -
        ((mult.rho k : ℂ) • sys.matGE k) := by
  rfl

/-- At any KKT point, $\mathbf{D}_k = \mathbf{E}_k$. -/
theorem kktMatD_eq_kktMatE {tp : TaylorPoint N} {phiCirc : ℝ}
    {W : Fin N → Matrix (Fin N) (Fin N) ℂ}
    {F : Fin N → Matrix (Fin M) (Fin M) ℂ}
    {vars : ExpVars N} {mult : KKTMultipliersP3 N M}
    (hkkt : IsKKTPointP3 sys tp phiCirc W F vars mult) (k : Fin N) :
    sys.kktMatD mult k = sys.kktMatE mult k := by
  rw [sys.kktMatD_def, sys.kktMatE_def, ← hkkt.stationarity_W k]
  abel

/-- Post-multiplying $\mathbf{D}_k = \mathbf{E}_k$ by $\mathbf{W}_k$ yields
$\mathbf{D}_k \mathbf{W}_k = ((\sum_i \lambda_i)\mathbf{H}_{su,k})\mathbf{W}_k$. -/
theorem kktMatD_mul_W_eq {tp : TaylorPoint N} {phiCirc : ℝ}
    {W : Fin N → Matrix (Fin N) (Fin N) ℂ}
    {F : Fin N → Matrix (Fin M) (Fin M) ℂ}
    {vars : ExpVars N} {mult : KKTMultipliersP3 N M}
    (hkkt : IsKKTPointP3 sys tp phiCirc W F vars mult) (k : Fin N) :
    sys.kktMatD mult k * W k =
      ((((∑ i, mult.lam i : ℝ) : ℂ) • sys.matHSU k)) * W k := by
  rw [sys.kktMatD_eq_kktMatE hkkt k, sys.kktMatE_def, add_mul, hkkt.compSlack_W k, add_zero]

/-- At any KKT point, $\mathrm{rank}(\mathbf{E}_k \mathbf{W}_k) \le 1$. -/
theorem kktMatE_mul_W_rank_le_one {tp : TaylorPoint N} {phiCirc : ℝ}
    {W : Fin N → Matrix (Fin N) (Fin N) ℂ}
    {F : Fin N → Matrix (Fin M) (Fin M) ℂ}
    {vars : ExpVars N} {mult : KKTMultipliersP3 N M}
    (hkkt : IsKKTPointP3 sys tp phiCirc W F vars mult) (k : Fin N) :
    (sys.kktMatE mult k * W k).rank ≤ 1 := by
  rw [sys.kktMatE_def, add_mul, hkkt.compSlack_W k, add_zero, sys.matHSU_def]
  exact (Matrix.rank_mul_le_left _ _).trans (rank_smul_channelMat_le_one _ _)

/-- Sylvester rank inequality specialized to $\mathbf{E}_k$ and $\mathbf{W}_k$:
$\mathrm{rank}(\mathbf{E}_k) + \mathrm{rank}(\mathbf{W}_k) \le
\mathrm{rank}(\mathbf{E}_k \mathbf{W}_k) + N$. -/
theorem kktMatE_rank_add_W_rank_le (mult : KKTMultipliersP3 N M)
    (W : Fin N → Matrix (Fin N) (Fin N) ℂ) (k : Fin N) :
    (sys.kktMatE mult k).rank + (W k).rank ≤ (sys.kktMatE mult k * W k).rank + N := by
  simpa using Matrix.rank_mul_ge (sys.kktMatE mult k) (W k)

/-- Rank bounds $N \le \mathrm{rank}(\mathbf{D}_k) + 2$ and $\mathrm{rank}(\mathbf{D}_k) \le N$
for the auxiliary satellite KKT matrix $\mathbf{D}_k$. -/
theorem card_le_kktMatD_rank_add_two (mult : KKTMultipliersP3 N M) (k : Fin N) :
    N ≤ (sys.kktMatD mult k).rank + 2 ∧ (sys.kktMatD mult k).rank ≤ N := by
  refine ⟨?_, Matrix.rank_le_width _⟩
  have htheta_rank : (sys.kktThetaW mult k).rank = N := by
    simpa using Matrix.rank_of_isUnit (sys.kktThetaW mult k) (sys.kktThetaW_isUnit mult k)
  have hdecomp : sys.kktThetaW mult k = sys.kktMatD mult k +
      (((∑ i ∈ Finset.univ.erase k, mult.rho i + ∑ i, mult.varsigma i : ℝ) : ℂ) • sys.matHE k) +
      (((∑ i, mult.vartheta i : ℝ) : ℂ) • sys.matHTU k) := by
    rw [sys.kktMatD_def]
    abel
  have hle1 := Matrix.rank_add_le
    (sys.kktMatD mult k +
      (((∑ i ∈ Finset.univ.erase k, mult.rho i + ∑ i, mult.varsigma i : ℝ) : ℂ) • sys.matHE k))
    ((((∑ i, mult.vartheta i : ℝ) : ℂ) • sys.matHTU k))
  have hle2 := Matrix.rank_add_le (sys.kktMatD mult k)
    ((((∑ i ∈ Finset.univ.erase k, mult.rho i + ∑ i, mult.varsigma i : ℝ) : ℂ) • sys.matHE k))
  have hrHE : ((((∑ i ∈ Finset.univ.erase k, mult.rho i + ∑ i, mult.varsigma i : ℝ) : ℂ) •
      sys.matHE k)).rank ≤ 1 := by
    rw [sys.matHE_def]
    exact rank_smul_channelMat_le_one _ _
  have hrHTU : ((((∑ i, mult.vartheta i : ℝ) : ℂ) • sys.matHTU k)).rank ≤ 1 := by
    rw [sys.matHTU_def]
    exact rank_smul_channelMat_le_one _ _
  rw [← hdecomp, htheta_rank] at hle1
  omega

/-- Rank bounds $M \le \mathrm{rank}(\mathbf{A}_k) + 2$ and $\mathrm{rank}(\mathbf{A}_k) \le M$
for the auxiliary base-station KKT matrix $\mathbf{A}_k$. -/
theorem card_le_kktMatA_rank_add_two (mult : KKTMultipliersP3 N M) (k : Fin N) :
    M ≤ (sys.kktMatA mult k).rank + 2 ∧ (sys.kktMatA mult k).rank ≤ M := by
  refine ⟨?_, Matrix.rank_le_width _⟩
  have htheta_rank : (sys.kktThetaF mult k).rank = M := by
    simpa using Matrix.rank_of_isUnit (sys.kktThetaF mult k) (sys.kktThetaF_isUnit mult k)
  have hdecomp : sys.kktThetaF mult k = sys.kktMatA mult k +
      ((mult.lam k : ℂ) • sys.matGSU k) +
      ((mult.rho k : ℂ) • sys.matGE k) := by
    rw [sys.kktMatA_def]
    abel
  have hle1 := Matrix.rank_add_le
    (sys.kktMatA mult k + ((mult.lam k : ℂ) • sys.matGSU k))
    (((mult.rho k : ℂ) • sys.matGE k))
  have hle2 := Matrix.rank_add_le (sys.kktMatA mult k) (((mult.lam k : ℂ) • sys.matGSU k))
  have hrGSU : (((mult.lam k : ℂ) • sys.matGSU k)).rank ≤ 1 := by
    rw [sys.matGSU_def]
    exact rank_smul_channelMat_le_one _ _
  have hrGE : (((mult.rho k : ℂ) • sys.matGE k)).rank ≤ 1 := by
    rw [sys.matGE_def]
    exact rank_smul_channelMat_le_one _ _
  rw [← hdecomp, htheta_rank] at hle1
  omega

/-! ### Sharp Repaired KKT Rank Bounds and Single-Active-Channel Tightness -/

private lemma rank_kktThetaW_mul (mult : KKTMultipliersP3 N M) (k : Fin N)
    (B : Matrix (Fin N) (Fin N) ℂ) :
    (sys.kktThetaW mult k * B).rank = B.rank :=
  Matrix.rank_mul_eq_right_of_isUnit_det (sys.kktThetaW mult k) B
    ((Matrix.isUnit_iff_isUnit_det _).mp (sys.kktThetaW_isUnit mult k))

private lemma rank_kktThetaF_mul (mult : KKTMultipliersP3 N M) (k : Fin N)
    (B : Matrix (Fin M) (Fin M) ℂ) :
    (sys.kktThetaF mult k * B).rank = B.rank :=
  Matrix.rank_mul_eq_right_of_isUnit_det (sys.kktThetaF mult k) B
    ((Matrix.isUnit_iff_isUnit_det _).mp (sys.kktThetaF_isUnit mult k))

/-- Unconditional KKT rank bound for satellite beamforming covariance matrices: at every KKT point
of the power-minimization subproblem, $\mathrm{rank}(\mathbf{W}_k) \le 3$ for every beam $k$. -/
theorem kkt_rank_W_le_three {tp : TaylorPoint N} {phiCirc : ℝ}
    {W : Fin N → Matrix (Fin N) (Fin N) ℂ}
    {F : Fin N → Matrix (Fin M) (Fin M) ℂ}
    {vars : ExpVars N} {mult : KKTMultipliersP3 N M}
    (hkkt : IsKKTPointP3 sys tp phiCirc W F vars mult) (k : Fin N) :
    (W k).rank ≤ 3 := by
  rw [← sys.rank_kktThetaW_mul mult k (W k), sys.kktThetaW_mul_W_eq hkkt k]
  let M₁ := (((∑ i, mult.lam i : ℝ) : ℂ) • sys.matHSU k)
  let M₂ := (((∑ i ∈ Finset.univ.erase k, mult.rho i + ∑ i, mult.varsigma i : ℝ) : ℂ) •
    sys.matHE k)
  let M₃ := (((∑ i, mult.vartheta i : ℝ) : ℂ) • sys.matHTU k)
  change ((M₁ + M₂ + M₃) * W k).rank ≤ 3
  have hmul : ((M₁ + M₂ + M₃) * W k).rank ≤ (M₁ + M₂ + M₃).rank := Matrix.rank_mul_le_left _ _
  have hadd₁ : (M₁ + M₂ + M₃).rank ≤ (M₁ + M₂).rank + M₃.rank := Matrix.rank_add_le _ _
  have hadd₂ : (M₁ + M₂).rank ≤ M₁.rank + M₂.rank := Matrix.rank_add_le _ _
  have hr₁ : M₁.rank ≤ 1 := by
    dsimp only [M₁]
    rw [sys.matHSU_def]
    exact rank_smul_channelMat_le_one _ _
  have hr₂ : M₂.rank ≤ 1 := by
    dsimp only [M₂]
    rw [sys.matHE_def]
    exact rank_smul_channelMat_le_one _ _
  have hr₃ : M₃.rank ≤ 1 := by
    dsimp only [M₃]
    rw [sys.matHTU_def]
    exact rank_smul_channelMat_le_one _ _
  omega

/-- Unconditional KKT rank bound for base-station beamforming covariance matrices: at every KKT
point of the power-minimization subproblem, $\mathrm{rank}(\mathbf{F}_k) \le 3$ for every cell
$k$. -/
theorem kkt_rank_F_le_three {tp : TaylorPoint N} {phiCirc : ℝ}
    {W : Fin N → Matrix (Fin N) (Fin N) ℂ}
    {F : Fin N → Matrix (Fin M) (Fin M) ℂ}
    {vars : ExpVars N} {mult : KKTMultipliersP3 N M}
    (hkkt : IsKKTPointP3 sys tp phiCirc W F vars mult) (k : Fin N) :
    (F k).rank ≤ 3 := by
  rw [← sys.rank_kktThetaF_mul mult k (F k), sys.kktThetaF_mul_F_eq hkkt k]
  let G₁ := ((mult.lam k : ℂ) • sys.matGSU k)
  let G₂ := ((mult.rho k : ℂ) • sys.matGE k)
  let G₃ := ((mult.vartheta k : ℂ) • sys.matGTU k)
  change ((G₁ + G₂ + G₃) * F k).rank ≤ 3
  have hmul : ((G₁ + G₂ + G₃) * F k).rank ≤ (G₁ + G₂ + G₃).rank := Matrix.rank_mul_le_left _ _
  have hadd₁ : (G₁ + G₂ + G₃).rank ≤ (G₁ + G₂).rank + G₃.rank := Matrix.rank_add_le _ _
  have hadd₂ : (G₁ + G₂).rank ≤ G₁.rank + G₂.rank := Matrix.rank_add_le _ _
  have hr₁ : G₁.rank ≤ 1 := by
    dsimp only [G₁]
    rw [sys.matGSU_def]
    exact rank_smul_channelMat_le_one _ _
  have hr₂ : G₂.rank ≤ 1 := by
    dsimp only [G₂]
    rw [sys.matGE_def]
    exact rank_smul_channelMat_le_one _ _
  have hr₃ : G₃.rank ≤ 1 := by
    dsimp only [G₃]
    rw [sys.matGTU_def]
    exact rank_smul_channelMat_le_one _ _
  omega

/-- Reduced post-multiplied KKT equation when $\mathbf{E}_k \mathbf{W}_k = 0$: only the
eavesdropper and terrestrial-user channel terms remain on the right-hand side. -/
theorem kktThetaW_mul_W_eq_of_EW_zero {tp : TaylorPoint N} {phiCirc : ℝ}
    {W : Fin N → Matrix (Fin N) (Fin N) ℂ}
    {F : Fin N → Matrix (Fin M) (Fin M) ℂ}
    {vars : ExpVars N} {mult : KKTMultipliersP3 N M}
    (hkkt : IsKKTPointP3 sys tp phiCirc W F vars mult) {k : Fin N}
    (hEW : ((((∑ i, mult.lam i : ℝ) : ℂ) • sys.matHSU k) + mult.U k) * W k = 0) :
    sys.kktThetaW mult k * W k =
      ((((∑ i ∈ Finset.univ.erase k, mult.rho i + ∑ i, mult.varsigma i : ℝ) : ℂ) •
          sys.matHE k) +
        (((∑ i, mult.vartheta i : ℝ) : ℂ) • sys.matHTU k)) * W k := by
  have hHSU : ((((∑ i, mult.lam i : ℝ) : ℂ) • sys.matHSU k)) * W k = 0 := by
    rw [add_mul, hkkt.compSlack_W k, add_zero] at hEW
    exact hEW
  rw [sys.kktThetaW_mul_W_eq hkkt k, add_assoc, add_mul, hHSU, zero_add]

/-- Refined KKT rank-two bound for $\mathbf{W}_k$: whenever a KKT point satisfies the auxiliary
nullspace condition $((\sum_i \lambda_i)\mathbf{H}_{su,k} + \mathbf{U}_k)\mathbf{W}_k = 0$, the
covariance matrix satisfies $\mathrm{rank}(\mathbf{W}_k) \le 2$. -/
theorem kkt_rank_W_le_two_of_EW_zero {tp : TaylorPoint N} {phiCirc : ℝ}
    {W : Fin N → Matrix (Fin N) (Fin N) ℂ}
    {F : Fin N → Matrix (Fin M) (Fin M) ℂ}
    {vars : ExpVars N} {mult : KKTMultipliersP3 N M}
    (hkkt : IsKKTPointP3 sys tp phiCirc W F vars mult) {k : Fin N}
    (hEW : ((((∑ i, mult.lam i : ℝ) : ℂ) • sys.matHSU k) + mult.U k) * W k = 0) :
    (W k).rank ≤ 2 := by
  rw [← sys.rank_kktThetaW_mul mult k (W k), sys.kktThetaW_mul_W_eq_of_EW_zero hkkt hEW]
  let M₂ := (((∑ i ∈ Finset.univ.erase k, mult.rho i + ∑ i, mult.varsigma i : ℝ) : ℂ) •
    sys.matHE k)
  let M₃ := (((∑ i, mult.vartheta i : ℝ) : ℂ) • sys.matHTU k)
  change ((M₂ + M₃) * W k).rank ≤ 2
  have hmul : ((M₂ + M₃) * W k).rank ≤ (M₂ + M₃).rank := Matrix.rank_mul_le_left _ _
  have hadd : (M₂ + M₃).rank ≤ M₂.rank + M₃.rank := Matrix.rank_add_le _ _
  have hr₂ : M₂.rank ≤ 1 := by
    dsimp only [M₂]
    rw [sys.matHE_def]
    exact rank_smul_channelMat_le_one _ _
  have hr₃ : M₃.rank ≤ 1 := by
    dsimp only [M₃]
    rw [sys.matHTU_def]
    exact rank_smul_channelMat_le_one _ _
  omega

/-- Exact rank-one tightness for $\mathbf{W}_k$ in the single-active-channel regime: if
$\mathbf{W}_k \ne 0$, $((\sum_i \lambda_i)\mathbf{H}_{su,k} + \mathbf{U}_k)\mathbf{W}_k = 0$, and
either $\sum_{i \ne k} \rho_i + \sum_i \varsigma_i = 0$ or $\sum_i \vartheta_i = 0$, then
$\mathrm{rank}(\mathbf{W}_k) = 1$. -/
theorem kkt_rank_W_eq_one_of_single_active {tp : TaylorPoint N} {phiCirc : ℝ}
    {W : Fin N → Matrix (Fin N) (Fin N) ℂ}
    {F : Fin N → Matrix (Fin M) (Fin M) ℂ}
    {vars : ExpVars N} {mult : KKTMultipliersP3 N M}
    (hkkt : IsKKTPointP3 sys tp phiCirc W F vars mult) {k : Fin N}
    (hW : W k ≠ 0)
    (hEW : ((((∑ i, mult.lam i : ℝ) : ℂ) • sys.matHSU k) + mult.U k) * W k = 0)
    (hact : ∑ i ∈ Finset.univ.erase k, mult.rho i + ∑ i, mult.varsigma i = 0 ∨
      ∑ i, mult.vartheta i = 0) :
    (W k).rank = 1 := by
  refine le_antisymm ?_ (one_le_rank_of_ne_zero hW)
  rw [← sys.rank_kktThetaW_mul mult k (W k), sys.kktThetaW_mul_W_eq_of_EW_zero hkkt hEW]
  rcases hact with hzero₁ | hzero₂
  · rw [hzero₁, Complex.ofReal_zero, zero_smul, zero_add, sys.matHTU_def]
    exact (Matrix.rank_mul_le_left _ _).trans (rank_smul_channelMat_le_one _ _)
  · rw [hzero₂, Complex.ofReal_zero, zero_smul, add_zero, sys.matHE_def]
    exact (Matrix.rank_mul_le_left _ _).trans (rank_smul_channelMat_le_one _ _)

/-- Exact rank-one tightness for $\mathbf{F}_k$ in the single-active-channel regime: if
$\mathbf{F}_k \ne 0$ and $\lambda_k = 0 \land \rho_k = 0$, then
$\mathrm{rank}(\mathbf{F}_k) = 1$. -/
theorem kkt_rank_F_eq_one_of_single_active {tp : TaylorPoint N} {phiCirc : ℝ}
    {W : Fin N → Matrix (Fin N) (Fin N) ℂ}
    {F : Fin N → Matrix (Fin M) (Fin M) ℂ}
    {vars : ExpVars N} {mult : KKTMultipliersP3 N M}
    (hkkt : IsKKTPointP3 sys tp phiCirc W F vars mult) {k : Fin N}
    (hF : F k ≠ 0)
    (hact : mult.lam k = 0 ∧ mult.rho k = 0) :
    (F k).rank = 1 := by
  refine le_antisymm ?_ (one_le_rank_of_ne_zero hF)
  rw [← sys.rank_kktThetaF_mul mult k (F k), sys.kktThetaF_mul_F_eq hkkt k]
  simp only [hact.1, hact.2, Complex.ofReal_zero, zero_smul, zero_add, sys.matGTU_def]
  exact (Matrix.rank_mul_le_left _ _).trans (rank_smul_channelMat_le_one _ _)

end SatTerrSystem

/-! ### Explicit Two-Beam, Two-Antenna Counterexamples to Rank-One Claims -/

section Counterexamples

private def basisVec0 : Fin 2 → ℂ := ![1, 0]
private def basisVec1 : Fin 2 → ℂ := ![0, 1]

private lemma channelMat_basisVec_add :
    channelMat basisVec0 + channelMat basisVec1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [basisVec0, basisVec1, channelMat_apply]

private lemma one_sub_channelMat_basisVec0 :
    (1 : Matrix (Fin 2) (Fin 2) ℂ) - channelMat basisVec0 = channelMat basisVec1 :=
  sub_eq_of_eq_add' channelMat_basisVec_add.symm

private lemma one_sub_channelMat_basisVec1 :
    (1 : Matrix (Fin 2) (Fin 2) ℂ) - channelMat basisVec1 = channelMat basisVec0 :=
  sub_eq_of_eq_add channelMat_basisVec_add.symm

private lemma rank_one_fin2 : ((1 : Matrix (Fin 2) (Fin 2) ℂ)).rank = 2 := by
  simp

private def counterexampleSysFeasible : SatTerrSystem 2 2 where
  hSU := ![basisVec0, basisVec1]
  hTU := ![basisVec0, basisVec1]
  hE := ![basisVec0, basisVec1]
  gSU := ![basisVec0, basisVec1]
  gTU := ![basisVec0, basisVec1]
  gE := ![basisVec0, basisVec1]
  qTU := 0
  pSat := 4
  pBS := 2

private lemma counterexampleSysFeasible_sumRate_zero
    (W' : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (F' : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) :
    counterexampleSysFeasible.sumSecrecyRateSU_trace W' F' = 0 := by
  rw [counterexampleSysFeasible.sumSecrecyRateSU_trace_def]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [counterexampleSysFeasible.secrecyRateSU_trace_def]
  have hnum : counterexampleSysFeasible.suNumTrace W' F' k =
      counterexampleSysFeasible.seNumTrace W' F' k := rfl
  have hden : counterexampleSysFeasible.suDenTrace W' F' k =
      counterexampleSysFeasible.seDenTrace W' F' k := rfl
  rw [hnum, hden, sub_self]

/-- Explicit counterexample showing that feasibility in `SatTerrSystem.FeasibleP3` at the true
global supremum `phiCirc` of `SatTerrSystem.FeasibleP2` does not force rank one: on a two-beam,
two-antenna system with orthogonal unit channel vectors, `qTU = 0`, `pSat = 4`, and `pBS = 2`,
the full-rank covariance choice $\mathbf{W}_k = \mathbf{I}_2$, $\mathbf{F}_k = \mathbf{I}_2$ is
feasible at the true supremum `phiCirc = 0` while $\mathrm{rank}(\mathbf{W}_0) = 2 \ne 1$ and
$\mathrm{rank}(\mathbf{F}_0) = 2 \ne 1$. -/
theorem counterexample_theorem1_feasible_rank_two :
    ∃ (sys : SatTerrSystem 2 2) (tp : TaylorPoint 2) (phiCirc : ℝ)
      (W : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
      (F : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
      (vars : ExpVars 2),
      sys.qTU = 0 ∧ sys.pSat = 4 ∧ sys.pBS = 2 ∧
      (∀ W' F' vars', sys.FeasibleP2 tp W' F' vars' → objP2 vars' ≤ phiCirc) ∧
      sys.FeasibleP3 tp phiCirc W F vars ∧
      (W 0).rank = 2 ∧ (W 0).rank ≠ 1 ∧
      (F 0).rank = 2 ∧ (F 0).rank ≠ 1 := by
  let sys := counterexampleSysFeasible
  let W : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
  let F : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
  let tp := sys.exactTaylorPoint W F
  let vars := sys.exactExpVars W F
  refine ⟨sys, tp, 0, W, F, vars, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro W' F' vars' hfeas'
    have hsound := (sys.feasibleP2_sound_trace hfeas').1
    rw [counterexampleSysFeasible_sumRate_zero W' F', mul_zero] at hsound
    exact hsound
  · rw [sys.feasibleP3_def]
    have hWpsd : ∀ i, (W i).PosSemidef := fun _ ↦ Matrix.PosDef.one.posSemidef
    have hFpsd : ∀ k, (F k).PosSemidef := fun _ ↦ Matrix.PosDef.one.posSemidef
    have hpSat : ∑ k, (W k).trace.re ≤ sys.pSat := by
      simp only [W, sys, counterexampleSysFeasible, Matrix.trace_one, Fintype.card_fin]
      norm_num
    have hpBS : ∀ k, (F k).trace.re ≤ sys.pBS := by
      intro k
      simp only [F, sys, counterexampleSysFeasible, Matrix.trace_one, Fintype.card_fin]
      norm_num
    have hqTU : ∀ k, sys.qTU k ≤ sys.secrecyRateTU_trace W F k := by
      intro k
      rw [sys.secrecyRateTU_trace_def]
      have hnum : sys.tuNumTrace W F k = sys.teNumTrace W F k := rfl
      have hden : sys.tuDenTrace W = sys.teDenTrace W := rfl
      rw [hnum, hden, sub_self]
      rfl
    refine ⟨sys.exactExpVars_feasibleP2 hWpsd hFpsd hpSat hpBS hqTU, ?_⟩
    rw [show vars = sys.exactExpVars W F from rfl,
      sys.objP2_exactExpVars_eq hWpsd hFpsd,
      counterexampleSysFeasible_sumRate_zero W F, mul_zero]
  · exact rank_one_fin2
  · simp [W]
  · exact rank_one_fin2
  · simp [F]

private def counterexampleSysKKT : SatTerrSystem 2 2 where
  hSU := ![basisVec0, basisVec1]
  hTU := ![basisVec1, basisVec0]
  hE := ![basisVec0, basisVec1]
  gSU := ![basisVec0, basisVec1]
  gTU := ![basisVec0, basisVec1]
  gE := ![basisVec0, basisVec1]
  qTU := 0
  pSat := 4
  pBS := 2

private lemma counterexampleSysKKT_sumRate_zero
    (W' : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (F' : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) :
    counterexampleSysKKT.sumSecrecyRateSU_trace W' F' = 0 := by
  rw [counterexampleSysKKT.sumSecrecyRateSU_trace_def]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [counterexampleSysKKT.secrecyRateSU_trace_def]
  have hnum : counterexampleSysKKT.suNumTrace W' F' k =
      counterexampleSysKKT.seNumTrace W' F' k := rfl
  have hden : counterexampleSysKKT.suDenTrace W' F' k =
      counterexampleSysKKT.seDenTrace W' F' k := rfl
  rw [hnum, hden, sub_self]

private def counterexampleMultKKT : KKTMultipliersP3 2 2 where
  ξ := 0
  lam := 0
  rho := ![0, 1]
  tau := 0
  zeta := 0
  upsilon := 0
  vartheta := ![1, 0]
  phi := 0
  beta := 0
  varsigma := 0
  kappa := 0
  U := ![0, channelMat basisVec1]
  L := ![channelMat basisVec1, channelMat basisVec0]
  ξ_nonneg _ := le_rfl
  lam_nonneg _ := le_rfl
  rho_nonneg k := by fin_cases k <;> norm_num
  tau_nonneg _ := le_rfl
  zeta_nonneg _ := le_rfl
  upsilon_nonneg _ := le_rfl
  vartheta_nonneg k := by fin_cases k <;> norm_num
  phi_nonneg _ := le_rfl
  beta_nonneg _ := le_rfl
  varsigma_nonneg _ := le_rfl
  kappa_nonneg _ := le_rfl
  U_posSemidef k := by
    fin_cases k
    · exact Matrix.PosSemidef.zero
    · exact channelMat_posSemidef basisVec1
  L_posSemidef k := by
    fin_cases k
    · exact channelMat_posSemidef basisVec1
    · exact channelMat_posSemidef basisVec0

/-- Explicit counterexample showing that even a genuine KKT point (`IsKKTPointP3`) at the true
global supremum `phiCirc` of `SatTerrSystem.FeasibleP2` obeying
$((\sum_i \lambda_i)\mathbf{H}_{su,0} + \mathbf{U}_0)\mathbf{W}_0 = 0$ can have rank two when both
$\mathbf{H}_{e,0}$ and $\mathbf{H}_{tu,0}$ carry strictly positive active multipliers: with
$\mathbf{h}_{e,0} = (1, 0)$, $\mathbf{h}_{tu,0} = (0, 1)$, and $\mathbf{W}_0 = \mathbf{I}_2$, all
primal and KKT conditions hold while $\mathrm{rank}(\mathbf{W}_0) = 2 \ne 1$. -/
theorem counterexample_theorem1_kkt_rank_two :
    ∃ (sys : SatTerrSystem 2 2) (tp : TaylorPoint 2) (phiCirc : ℝ)
      (W : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
      (F : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
      (vars : ExpVars 2)
      (mult : KKTMultipliersP3 2 2),
      (∀ W' F' vars', sys.FeasibleP2 tp W' F' vars' → objP2 vars' ≤ phiCirc) ∧
      IsKKTPointP3 sys tp phiCirc W F vars mult ∧
      W 0 = 1 ∧
      ((((∑ i, mult.lam i : ℝ) : ℂ) • sys.matHSU 0) + mult.U 0) * W 0 = 0 ∧
      0 < ∑ i ∈ Finset.univ.erase 0, mult.rho i + ∑ i, mult.varsigma i ∧
      0 < ∑ i, mult.vartheta i ∧
      (W 0).rank = 2 ∧ (W 0).rank ≠ 1 := by
  let sys := counterexampleSysKKT
  let W : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![1, 0]
  let F : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := 0
  let tp := sys.exactTaylorPoint W F
  let vars := sys.exactExpVars W F
  let mult := counterexampleMultKKT
  have hfeas : sys.FeasibleP3 tp 0 W F vars := by
    rw [sys.feasibleP3_def]
    have hWpsd : ∀ i, (W i).PosSemidef := by
      intro i
      fin_cases i
      · exact Matrix.PosDef.one.posSemidef
      · exact Matrix.PosSemidef.zero
    have hFpsd : ∀ k, (F k).PosSemidef := fun _ ↦ Matrix.PosSemidef.zero
    have hpSat : ∑ k, (W k).trace.re ≤ sys.pSat := by
      simp only [W, sys, counterexampleSysKKT, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.trace_one, Matrix.trace_zero,
        Fintype.card_fin]
      norm_num
    have hpBS : ∀ k, (F k).trace.re ≤ sys.pBS := by
      intro k
      simp [F, sys, counterexampleSysKKT]
    have hqTU : ∀ k, sys.qTU k ≤ sys.secrecyRateTU_trace W F k := by
      intro k
      rw [sys.secrecyRateTU_trace_def, sys.tuNumTrace_def, sys.tuDenTrace_def,
        sys.teNumTrace_def, sys.teDenTrace_def]
      have htrGTU : traceRe (sys.matGTU k) (F k) = 0 := by simp [F, traceRe_def]
      have htrGE : traceRe (sys.matGE k) (F k) = 0 := by simp [F, traceRe_def]
      have htu_pos : 0 < (∑ i, traceRe (sys.matHTU i) (W i)) + 1 := by
        have hge := sys.tuDenTrace_ge_one hWpsd
        rw [sys.tuDenTrace_def] at hge
        linarith
      have hte_pos : 0 < (∑ i, traceRe (sys.matHE i) (W i)) + 1 := by
        have hge := sys.teDenTrace_ge_one hWpsd
        rw [sys.teDenTrace_def] at hge
        linarith
      rw [htrGTU, htrGE, zero_add, zero_add, div_self htu_pos.ne', div_self hte_pos.ne', sub_self]
      rfl
    refine ⟨sys.exactExpVars_feasibleP2 hWpsd hFpsd hpSat hpBS hqTU, ?_⟩
    rw [show vars = sys.exactExpVars W F from rfl,
      sys.objP2_exactExpVars_eq hWpsd hFpsd,
      counterexampleSysKKT_sumRate_zero W F, mul_zero]
  have hkkt : IsKKTPointP3 sys tp 0 W F vars mult := by
    refine ⟨hfeas, ?_, ?_, ?_, ?_⟩
    · intro k
      rw [sys.kktThetaW_def]
      fin_cases k
      · simp [mult, counterexampleMultKKT, sys, counterexampleSysKKT, Fin.sum_univ_two,
          SatTerrSystem.matHE_def, SatTerrSystem.matHTU_def, channelMat_basisVec_add]
      · simp [mult, counterexampleMultKKT, sys, counterexampleSysKKT, Fin.sum_univ_two,
          SatTerrSystem.matHTU_def, one_sub_channelMat_basisVec0]
    · intro k
      fin_cases k <;> simp [W, mult, counterexampleMultKKT]
    · intro k
      rw [sys.kktThetaF_def]
      fin_cases k
      · simp [mult, counterexampleMultKKT, sys, counterexampleSysKKT, SatTerrSystem.matGTU_def,
          one_sub_channelMat_basisVec0]
      · simp [mult, counterexampleMultKKT, sys, counterexampleSysKKT, SatTerrSystem.matGE_def,
          one_sub_channelMat_basisVec1]
    · intro k
      simp [F]
  refine ⟨sys, tp, 0, W, F, vars, mult, ?_, hkkt, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro W' F' vars' hfeas'
    have hsound := (sys.feasibleP2_sound_trace hfeas').1
    rw [counterexampleSysKKT_sumRate_zero W' F', mul_zero] at hsound
    exact hsound
  · simp [mult, counterexampleMultKKT, W]
  · simp [mult, counterexampleMultKKT, Fin.sum_univ_two]
  · simp [mult, counterexampleMultKKT, Fin.sum_univ_two]
  · simp [W]
  · simp [W]

end Counterexamples

end Papers.arxiv_2206_02407
