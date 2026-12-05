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

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2206_02407.SystemModel

/-!
# Taylor Expansion, SDR Reformulation, and Successive Convex Approximation

This module formalizes the exponential variable substitutions, first-order Taylor convex
approximations, semidefinite relaxation (SDR) subproblem $\mathcal{P}2$, conservative
inner-approximation soundness with respect to the primal beamforming problem $\mathcal{P}1$,
convexity of $\mathcal{P}2$, and successive convex approximation (SCA) iteration monotonicity
for integrated satellite-terrestrial symbiotic secure beamforming.

## Main declarations

- `exp_linear_le_exp`, `exp_linear_eq_exp_iff`: First-order Taylor supporting-hyperplane bound
  $e^{\tilde{x}}(x - \tilde{x} + 1) \le e^x$ and characterization of equality at $x = \tilde{x}$.
- `ExpVars`, `TaylorPoint`: Auxiliary logarithmic optimization variable bundle
  $(s, \mu, q, v, \tau, \eta, \alpha)$ and Taylor expansion point $(\tilde{\mu}, \tilde{q},
  \tilde{\eta})$.
- `SatTerrSystem.exactExpVars`, `SatTerrSystem.exactTaylorPoint`: Exact logarithmic mapping
  from positive semidefinite beamforming covariance matrices $(\mathbf{W}, \mathbf{F})$ to
  `ExpVars` and `TaylorPoint`, together with `exp_exactExpVars_*` identities.
- `objP2`, `SatTerrSystem.objP2_exactExpVars_eq`,
  `SatTerrSystem.tuConstraint_exactExpVars_iff`: Reformulated linear objective and affine
  terrestrial secrecy constraint, and their exact equivalence with the trace-form sum secrecy
  rate and terrestrial secrecy threshold constraints.
- `SatTerrSystem.FeasibleP2`, `SatTerrSystem.feasibleP2_sound_trace`,
  `SatTerrSystem.feasibleP2_rankOne_feasibleP1`: Feasibility predicate for convex subproblem
  $\mathcal{P}2$ and conservative inner-approximation theorems linking $\mathcal{P}2$ to the
  trace-form rates and to primal problem $\mathcal{P}1$ under rank-one covariance matrices.
- `convexOn_neg_objP2`, `SatTerrSystem.convex_feasibleP2`,
  `SatTerrSystem.sca_step_feasibleP2_and_monotone`: Convexity of subproblem $\mathcal{P}2$ and
  feasibility preservation and objective monotonicity across SCA updates under standard Lean
  axioms.

## Source correspondence

- `zsyin_Sub1.tex` (`arXiv:2206.02407v1`), Section IV-A
  (eqs. (17)–(35)), Section IV-B (subproblem $\mathcal{P}2$ in eqs. (36a)–(36e) and
  Algorithm 1).
-/

public section

namespace Papers.arxiv_2206_02407

open scoped BigOperators Matrix ComplexOrder

/-! ### First-Order Exponential Supporting-Hyperplane Inequality -/

/-- First-order Taylor lower bound for the real exponential function around any expansion point
$\tilde{x} \in \mathbb{R}$: $e^{\tilde{x}}(x - \tilde{x} + 1) \le e^x$. -/
theorem exp_linear_le_exp (x xTilde : ℝ) :
    Real.exp xTilde * (x - xTilde + 1) ≤ Real.exp x := by
  have h1 : x - xTilde + 1 ≤ Real.exp (x - xTilde) := Real.add_one_le_exp (x - xTilde)
  have hmul : Real.exp xTilde * (x - xTilde + 1) ≤
      Real.exp xTilde * Real.exp (x - xTilde) :=
    mul_le_mul_of_nonneg_left h1 (Real.exp_pos xTilde).le
  rwa [← Real.exp_add, add_sub_cancel] at hmul

/-- Equality holds in the first-order exponential Taylor bound
$e^{\tilde{x}}(x - \tilde{x} + 1) \le e^x$ if and only if $x = \tilde{x}$. -/
theorem exp_linear_eq_exp_iff (x xTilde : ℝ) :
    Real.exp xTilde * (x - xTilde + 1) = Real.exp x ↔ x = xTilde := by
  constructor
  · intro h
    set u := x - xTilde
    have hexp : Real.exp x = Real.exp xTilde * Real.exp u := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hu_eq : u + 1 = Real.exp u :=
      mul_left_cancel₀ (Real.exp_ne_zero xTilde) (h.trans hexp)
    have hu_pos : 0 < u + 1 := hu_eq.symm ▸ Real.exp_pos u
    have hhalf_nonneg : 0 ≤ u / 2 + 1 := by linarith
    have hhalf_le : u / 2 + 1 ≤ Real.exp (u / 2) := Real.add_one_le_exp (u / 2)
    have hsq : (u / 2 + 1) * (u / 2 + 1) ≤ Real.exp (u / 2) * Real.exp (u / 2) :=
      mul_self_le_mul_self hhalf_nonneg hhalf_le
    have hexp_half : Real.exp (u / 2) * Real.exp (u / 2) = u + 1 := by
      rw [← Real.exp_add, add_halves, ← hu_eq]
    rw [hexp_half] at hsq
    have hu_zero : u = 0 := by nlinarith [sq_nonneg u]
    linarith [show x - xTilde = u from rfl]
  · rintro rfl
    simp

private lemma exp_convex_combo {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (u v : ℝ) : Real.exp (a * u + b * v) ≤ a * Real.exp u + b * Real.exp v := by
  set m := a * u + b * v
  have h1 : a * (Real.exp m * (u - m + 1)) ≤ a * Real.exp u :=
    mul_le_mul_of_nonneg_left (exp_linear_le_exp u m) ha
  have h2 : b * (Real.exp m * (v - m + 1)) ≤ b * Real.exp v :=
    mul_le_mul_of_nonneg_left (exp_linear_le_exp v m) hb
  have hlhs : a * (Real.exp m * (u - m + 1)) + b * (Real.exp m * (v - m + 1)) =
      Real.exp m := by
    calc
      a * (Real.exp m * (u - m + 1)) + b * (Real.exp m * (v - m + 1))
        = Real.exp m * ((a * u + b * v) - (a + b) * m + (a + b)) := by ring
      _ = Real.exp m * (m - 1 * m + 1) := by rw [hab]
      _ = Real.exp m := by ring
  linarith

/-! ### Auxiliary Exponential Optimization Variables and Taylor Expansion Points -/

/-- Bundle of auxiliary logarithmic slack variables $(s, \mu, q, v, \tau, \eta, \alpha)$ indexed
over the $N$ satellite beams and terrestrial cells. -/
@[ext]
structure ExpVars (N : ℕ) where
  /-- Logarithmic lower-bound slack variables $s_k$ for the satellite user signal-plus-noise
  numerators. -/
  s : Fin N → ℝ
  /-- Logarithmic upper-bound slack variables $\mu_k$ for the satellite user
  interference-plus-noise denominators. -/
  μ : Fin N → ℝ
  /-- Logarithmic upper-bound slack variables $q_k$ for the eavesdropper signal-plus-noise
  numerators. -/
  q : Fin N → ℝ
  /-- Logarithmic lower-bound slack variables $v_k$ for the eavesdropper interference-plus-noise
  denominators on satellite links. -/
  v : Fin N → ℝ
  /-- Logarithmic lower-bound slack variables $\tau_k$ for the terrestrial user signal-plus-noise
  numerators. -/
  tau : Fin N → ℝ
  /-- Logarithmic upper-bound slack variables $\eta_k$ for the terrestrial user
  interference-plus-noise denominators. -/
  η : Fin N → ℝ
  /-- Logarithmic lower-bound slack variables $\alpha_k$ for the eavesdropper
  interference-plus-noise denominators on terrestrial links. -/
  alpha : Fin N → ℝ

namespace ExpVars

variable {N : ℕ}

instance instZero : Zero (ExpVars N) where
  zero := ⟨0, 0, 0, 0, 0, 0, 0⟩

instance instAdd : Add (ExpVars N) where
  add x y := ⟨x.s + y.s, x.μ + y.μ, x.q + y.q, x.v + y.v,
    x.tau + y.tau, x.η + y.η, x.alpha + y.alpha⟩

instance instNeg : Neg (ExpVars N) where
  neg x := ⟨-x.s, -x.μ, -x.q, -x.v, -x.tau, -x.η, -x.alpha⟩

instance instSub : Sub (ExpVars N) where
  sub x y := ⟨x.s - y.s, x.μ - y.μ, x.q - y.q, x.v - y.v,
    x.tau - y.tau, x.η - y.η, x.alpha - y.alpha⟩

instance instSMul (R : Type*) [SMul R ℝ] : SMul R (ExpVars N) where
  smul c x := ⟨c • x.s, c • x.μ, c • x.q, c • x.v, c • x.tau, c • x.η, c • x.alpha⟩

private lemma zero_s : (0 : ExpVars N).s = 0 := rfl
private lemma zero_μ : (0 : ExpVars N).μ = 0 := rfl
private lemma zero_q : (0 : ExpVars N).q = 0 := rfl
private lemma zero_v : (0 : ExpVars N).v = 0 := rfl
private lemma zero_tau : (0 : ExpVars N).tau = 0 := rfl
private lemma zero_η : (0 : ExpVars N).η = 0 := rfl
private lemma zero_alpha : (0 : ExpVars N).alpha = 0 := rfl

/-- Component `s` of a sum of `ExpVars` bundles. -/
@[simp] lemma add_s (x y : ExpVars N) : (x + y).s = x.s + y.s := rfl
/-- Component `μ` of a sum of `ExpVars` bundles. -/
@[simp] lemma add_μ (x y : ExpVars N) : (x + y).μ = x.μ + y.μ := rfl
/-- Component `q` of a sum of `ExpVars` bundles. -/
@[simp] lemma add_q (x y : ExpVars N) : (x + y).q = x.q + y.q := rfl
/-- Component `v` of a sum of `ExpVars` bundles. -/
@[simp] lemma add_v (x y : ExpVars N) : (x + y).v = x.v + y.v := rfl
/-- Component `tau` of a sum of `ExpVars` bundles. -/
@[simp] lemma add_tau (x y : ExpVars N) : (x + y).tau = x.tau + y.tau := rfl
/-- Component `η` of a sum of `ExpVars` bundles. -/
@[simp] lemma add_η (x y : ExpVars N) : (x + y).η = x.η + y.η := rfl
/-- Component `alpha` of a sum of `ExpVars` bundles. -/
@[simp] lemma add_alpha (x y : ExpVars N) : (x + y).alpha = x.alpha + y.alpha := rfl

/-- Component `s` of a scalar multiple of an `ExpVars` bundle. -/
@[simp] lemma smul_s {R : Type*} [SMul R ℝ] (c : R) (x : ExpVars N) : (c • x).s = c • x.s := rfl
/-- Component `μ` of a scalar multiple of an `ExpVars` bundle. -/
@[simp] lemma smul_μ {R : Type*} [SMul R ℝ] (c : R) (x : ExpVars N) : (c • x).μ = c • x.μ := rfl
/-- Component `q` of a scalar multiple of an `ExpVars` bundle. -/
@[simp] lemma smul_q {R : Type*} [SMul R ℝ] (c : R) (x : ExpVars N) : (c • x).q = c • x.q := rfl
/-- Component `v` of a scalar multiple of an `ExpVars` bundle. -/
@[simp] lemma smul_v {R : Type*} [SMul R ℝ] (c : R) (x : ExpVars N) : (c • x).v = c • x.v := rfl
/-- Component `tau` of a scalar multiple of an `ExpVars` bundle. -/
@[simp] lemma smul_tau {R : Type*} [SMul R ℝ] (c : R) (x : ExpVars N) :
    (c • x).tau = c • x.tau := rfl
/-- Component `η` of a scalar multiple of an `ExpVars` bundle. -/
@[simp] lemma smul_η {R : Type*} [SMul R ℝ] (c : R) (x : ExpVars N) : (c • x).η = c • x.η := rfl
/-- Component `alpha` of a scalar multiple of an `ExpVars` bundle. -/
@[simp] lemma smul_alpha {R : Type*} [SMul R ℝ] (c : R) (x : ExpVars N) :
    (c • x).alpha = c • x.alpha := rfl

instance instAddCommGroup : AddCommGroup (ExpVars N) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul n x := n • x
  nsmul_zero _ := by ext <;> exact zero_smul ℕ _
  nsmul_succ _ _ := by ext <;> exact succ_nsmul _ _
  zsmul z x := z • x
  zsmul_zero' _ := by ext <;> exact zero_smul ℤ _
  zsmul_succ' _ _ := by ext <;> exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext <;> exact SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  add_comm _ _ := by ext <;> exact add_comm _ _

instance instModuleReal : Module ℝ (ExpVars N) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp [zero_s, zero_μ, zero_q, zero_v, zero_tau, zero_η, zero_alpha]
  smul_add _ _ _ := by ext <;> simp [mul_add]
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp [zero_s, zero_μ, zero_q, zero_v, zero_tau, zero_η, zero_alpha]

end ExpVars

/-- First-order Taylor expansion point $(\tilde{\mu}, \tilde{q}, \tilde{\eta})$ at which the
reverse-convex exponential constraints are linearized in each SCA iteration. -/
@[ext]
structure TaylorPoint (N : ℕ) where
  /-- Linearization point $\tilde{\mu}_k$ for the satellite user denominator constraint. -/
  μTilde : Fin N → ℝ
  /-- Linearization point $\tilde{q}_k$ for the eavesdropper numerator constraint. -/
  qTilde : Fin N → ℝ
  /-- Linearization point $\tilde{\eta}_k$ for the terrestrial user denominator constraint. -/
  ηTilde : Fin N → ℝ

/-! ### Exact Logarithmic Variable Mapping and Reformulated Objective -/

/-- Linear objective $\sum_{k=1}^N (s_k - \mu_k - q_k + v_k)$ of the reformulated convex
subproblem in natural-logarithm units. -/
def objP2 {N : ℕ} (vars : ExpVars N) : ℝ :=
  ∑ k, (vars.s k - vars.μ k - vars.q k + vars.v k)

/-- Explicit unfolding formula for `objP2`. -/
lemma objP2_def {N : ℕ} (vars : ExpVars N) :
    objP2 vars = ∑ k, (vars.s k - vars.μ k - vars.q k + vars.v k) := by
  rfl

/-- Additivity of `objP2` on `ExpVars`. -/
lemma objP2_add {N : ℕ} (x y : ExpVars N) :
    objP2 (x + y) = objP2 x + objP2 y := by
  simp only [objP2_def, ExpVars.add_s, ExpVars.add_μ, ExpVars.add_q, ExpVars.add_v,
    Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Real scalar homogeneity of `objP2` on `ExpVars`. -/
lemma objP2_smul {N : ℕ} (c : ℝ) (x : ExpVars N) :
    objP2 (c • x) = c * objP2 x := by
  simp only [objP2_def, ExpVars.smul_s, ExpVars.smul_μ, ExpVars.smul_q, ExpVars.smul_v,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

namespace SatTerrSystem

variable {N M : ℕ} (sys : SatTerrSystem N M)

/-- Exact logarithmic variable assignment associated with covariance matrices $(\mathbf{W},
\mathbf{F})$, setting each component equal to the natural logarithm of the corresponding trace
numerator or denominator. -/
noncomputable def exactExpVars
    (W : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F : Fin N → Matrix (Fin M) (Fin M) ℂ) : ExpVars N where
  s k := Real.log (sys.suNumTrace W F k)
  μ k := Real.log (sys.suDenTrace W F k)
  q k := Real.log (sys.seNumTrace W F k)
  v k := Real.log (sys.seDenTrace W F k)
  tau k := Real.log (sys.tuNumTrace W F k)
  η _ := Real.log (sys.tuDenTrace W)
  alpha _ := Real.log (sys.teDenTrace W)

/-- Explicit unfolding formula for `SatTerrSystem.exactExpVars`. -/
lemma exactExpVars_def
    (W : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F : Fin N → Matrix (Fin M) (Fin M) ℂ) :
    sys.exactExpVars W F =
      { s := fun k ↦ Real.log (sys.suNumTrace W F k)
        μ := fun k ↦ Real.log (sys.suDenTrace W F k)
        q := fun k ↦ Real.log (sys.seNumTrace W F k)
        v := fun k ↦ Real.log (sys.seDenTrace W F k)
        tau := fun k ↦ Real.log (sys.tuNumTrace W F k)
        η := fun _ ↦ Real.log (sys.tuDenTrace W)
        alpha := fun _ ↦ Real.log (sys.teDenTrace W) } := by
  rfl

/-- Component `s` of `SatTerrSystem.exactExpVars`. -/
@[simp]
lemma exactExpVars_s (W : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) :
    (sys.exactExpVars W F).s k = Real.log (sys.suNumTrace W F k) := by
  rfl

/-- Component `μ` of `SatTerrSystem.exactExpVars`. -/
@[simp]
lemma exactExpVars_μ (W : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) :
    (sys.exactExpVars W F).μ k = Real.log (sys.suDenTrace W F k) := by
  rfl

/-- Component `q` of `SatTerrSystem.exactExpVars`. -/
@[simp]
lemma exactExpVars_q (W : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) :
    (sys.exactExpVars W F).q k = Real.log (sys.seNumTrace W F k) := by
  rfl

/-- Component `v` of `SatTerrSystem.exactExpVars`. -/
@[simp]
lemma exactExpVars_v (W : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) :
    (sys.exactExpVars W F).v k = Real.log (sys.seDenTrace W F k) := by
  rfl

/-- Component `tau` of `SatTerrSystem.exactExpVars`. -/
@[simp]
lemma exactExpVars_tau (W : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) :
    (sys.exactExpVars W F).tau k = Real.log (sys.tuNumTrace W F k) := by
  rfl

/-- Component `η` of `SatTerrSystem.exactExpVars`. -/
@[simp]
lemma exactExpVars_η (W : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) :
    (sys.exactExpVars W F).η k = Real.log (sys.tuDenTrace W) := by
  rfl

/-- Component `alpha` of `SatTerrSystem.exactExpVars`. -/
@[simp]
lemma exactExpVars_alpha (W : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) :
    (sys.exactExpVars W F).alpha k = Real.log (sys.teDenTrace W) := by
  rfl

/-- Exact Taylor linearization point induced by covariance matrices $(\mathbf{W}, \mathbf{F})$. -/
noncomputable def exactTaylorPoint
    (W : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F : Fin N → Matrix (Fin M) (Fin M) ℂ) : TaylorPoint N where
  μTilde k := Real.log (sys.suDenTrace W F k)
  qTilde k := Real.log (sys.seNumTrace W F k)
  ηTilde _ := Real.log (sys.tuDenTrace W)

/-- Explicit unfolding formula for `SatTerrSystem.exactTaylorPoint`. -/
lemma exactTaylorPoint_def
    (W : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F : Fin N → Matrix (Fin M) (Fin M) ℂ) :
    sys.exactTaylorPoint W F =
      { μTilde := fun k ↦ Real.log (sys.suDenTrace W F k)
        qTilde := fun k ↦ Real.log (sys.seNumTrace W F k)
        ηTilde := fun _ ↦ Real.log (sys.tuDenTrace W) } := by
  rfl

/-- Component `μTilde` of `SatTerrSystem.exactTaylorPoint`. -/
@[simp]
lemma exactTaylorPoint_μTilde (W : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) :
    (sys.exactTaylorPoint W F).μTilde k = Real.log (sys.suDenTrace W F k) := by
  rfl

/-- Component `qTilde` of `SatTerrSystem.exactTaylorPoint`. -/
@[simp]
lemma exactTaylorPoint_qTilde (W : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) :
    (sys.exactTaylorPoint W F).qTilde k = Real.log (sys.seNumTrace W F k) := by
  rfl

/-- Component `ηTilde` of `SatTerrSystem.exactTaylorPoint`. -/
@[simp]
lemma exactTaylorPoint_ηTilde (W : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) :
    (sys.exactTaylorPoint W F).ηTilde k = Real.log (sys.tuDenTrace W) := by
  rfl

/-! #### Exponential Identities for `exactExpVars` -/

section ExactExpIdentities

variable {W : Fin N → Matrix (Fin N) (Fin N) ℂ} {F : Fin N → Matrix (Fin M) (Fin M) ℂ}

/-- Exponential of `(sys.exactExpVars W F).s k` recovers `sys.suNumTrace W F k` for positive
semidefinite covariance matrices. -/
theorem exp_exactExpVars_s (hW : ∀ i, (W i).PosSemidef) (hF : ∀ j, (F j).PosSemidef)
    (k : Fin N) : Real.exp ((sys.exactExpVars W F).s k) = sys.suNumTrace W F k := by
  rw [exactExpVars_s]
  have hden := sys.suDenTrace_ge_one hW hF k
  have hnum := sys.suNumTrace_ge_suDenTrace hW (F := F) k
  exact Real.exp_log (by linarith)

/-- Exponential of `(sys.exactExpVars W F).μ k` recovers `sys.suDenTrace W F k` for positive
semidefinite covariance matrices. -/
theorem exp_exactExpVars_μ (hW : ∀ i, (W i).PosSemidef) (hF : ∀ j, (F j).PosSemidef)
    (k : Fin N) : Real.exp ((sys.exactExpVars W F).μ k) = sys.suDenTrace W F k := by
  rw [exactExpVars_μ]
  have hden := sys.suDenTrace_ge_one hW hF k
  exact Real.exp_log (by linarith)

/-- Exponential of `(sys.exactExpVars W F).q k` recovers `sys.seNumTrace W F k` for positive
semidefinite covariance matrices. -/
theorem exp_exactExpVars_q (hW : ∀ i, (W i).PosSemidef) (hF : ∀ j, (F j).PosSemidef)
    (k : Fin N) : Real.exp ((sys.exactExpVars W F).q k) = sys.seNumTrace W F k := by
  rw [exactExpVars_q]
  have hden := sys.seDenTrace_ge_one hW hF k
  have hnum := sys.seNumTrace_ge_seDenTrace hW (F := F) k
  exact Real.exp_log (by linarith)

/-- Exponential of `(sys.exactExpVars W F).v k` recovers `sys.seDenTrace W F k` for positive
semidefinite covariance matrices. -/
theorem exp_exactExpVars_v (hW : ∀ i, (W i).PosSemidef) (hF : ∀ j, (F j).PosSemidef)
    (k : Fin N) : Real.exp ((sys.exactExpVars W F).v k) = sys.seDenTrace W F k := by
  rw [exactExpVars_v]
  have hden := sys.seDenTrace_ge_one hW hF k
  exact Real.exp_log (by linarith)

/-- Exponential of `(sys.exactExpVars W F).tau k` recovers `sys.tuNumTrace W F k` for positive
semidefinite covariance matrices. -/
theorem exp_exactExpVars_tau (hW : ∀ i, (W i).PosSemidef) (hF : ∀ j, (F j).PosSemidef)
    (k : Fin N) : Real.exp ((sys.exactExpVars W F).tau k) = sys.tuNumTrace W F k := by
  rw [exactExpVars_tau]
  have hden := sys.tuDenTrace_ge_one hW
  have hnum := sys.tuNumTrace_ge_tuDenTrace (W := W) hF k
  exact Real.exp_log (by linarith)

/-- Exponential of `(sys.exactExpVars W F).η k` recovers `sys.tuDenTrace W` for positive
semidefinite satellite covariance matrices. -/
theorem exp_exactExpVars_η (hW : ∀ i, (W i).PosSemidef) (k : Fin N) :
    Real.exp ((sys.exactExpVars W F).η k) = sys.tuDenTrace W := by
  rw [exactExpVars_η]
  have hden := sys.tuDenTrace_ge_one hW
  exact Real.exp_log (by linarith)

/-- Exponential of `(sys.exactExpVars W F).alpha k` recovers `sys.teDenTrace W` for positive
semidefinite satellite covariance matrices. -/
theorem exp_exactExpVars_alpha (hW : ∀ i, (W i).PosSemidef) (k : Fin N) :
    Real.exp ((sys.exactExpVars W F).alpha k) = sys.teDenTrace W := by
  rw [exactExpVars_alpha]
  have hden := sys.teDenTrace_ge_one hW
  exact Real.exp_log (by linarith)

/-- Equality between the satellite-eavesdropper and terrestrial-eavesdropper trace numerators. -/
lemma seNumTrace_eq_teNumTrace (W : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) :
    sys.seNumTrace W F k = sys.teNumTrace W F k := by
  rw [sys.seNumTrace_def, sys.teNumTrace_def]
  ring

/-- Evaluating `objP2` on `sys.exactExpVars W F` equals $\ln 2$ times the trace-form sum secrecy
rate of the satellite users. -/
theorem objP2_exactExpVars_eq (hW : ∀ i, (W i).PosSemidef) (hF : ∀ j, (F j).PosSemidef) :
    objP2 (sys.exactExpVars W F) = Real.log 2 * sys.sumSecrecyRateSU_trace W F := by
  rw [objP2_def, sys.sumSecrecyRateSU_trace_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [exactExpVars_s, exactExpVars_μ, exactExpVars_q, exactExpVars_v,
    sys.secrecyRateSU_trace_def, Real.logb, Real.logb]
  have hsu_den : 0 < sys.suDenTrace W F k :=
    lt_of_lt_of_le zero_lt_one (sys.suDenTrace_ge_one hW hF k)
  have hsu_num : 0 < sys.suNumTrace W F k :=
    lt_of_lt_of_le hsu_den (sys.suNumTrace_ge_suDenTrace hW k)
  have hse_den : 0 < sys.seDenTrace W F k :=
    lt_of_lt_of_le zero_lt_one (sys.seDenTrace_ge_one hW hF k)
  have hse_num : 0 < sys.seNumTrace W F k :=
    lt_of_lt_of_le hse_den (sys.seNumTrace_ge_seDenTrace hW k)
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [Real.log_div hsu_num.ne' hsu_den.ne', Real.log_div hse_num.ne' hse_den.ne']
  field_simp [hlog2]
  ring

/-- At `sys.exactExpVars W F`, the affine terrestrial secrecy inequality is equivalent to the
trace-form terrestrial secrecy rate threshold constraint. -/
theorem tuConstraint_exactExpVars_iff (hW : ∀ i, (W i).PosSemidef)
    (hF : ∀ j, (F j).PosSemidef) (k : Fin N) :
    (sys.exactExpVars W F).η k + (sys.exactExpVars W F).q k -
        (sys.exactExpVars W F).tau k - (sys.exactExpVars W F).alpha k ≤
      -sys.qTU k / Real.logb 2 (Real.exp 1) ↔
      sys.qTU k ≤ sys.secrecyRateTU_trace W F k := by
  rw [exactExpVars_η, exactExpVars_q, exactExpVars_tau, exactExpVars_alpha,
    sys.seNumTrace_eq_teNumTrace, sys.secrecyRateTU_trace_def]
  have htu_den : 0 < sys.tuDenTrace W :=
    lt_of_lt_of_le zero_lt_one (sys.tuDenTrace_ge_one hW)
  have htu_num : 0 < sys.tuNumTrace W F k :=
    lt_of_lt_of_le htu_den (sys.tuNumTrace_ge_tuDenTrace hF k)
  have hte_den : 0 < sys.teDenTrace W :=
    lt_of_lt_of_le zero_lt_one (sys.teDenTrace_ge_one hW)
  have hte_num : 0 < sys.teNumTrace W F k :=
    lt_of_lt_of_le hte_den (sys.teNumTrace_ge_teDenTrace hF k)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_ne : Real.log 2 ≠ 0 := hlog2_pos.ne'
  have hlogbe : Real.logb 2 (Real.exp 1) = 1 / Real.log 2 := by
    rw [Real.logb, Real.log_exp]
  have hrhs : -sys.qTU k / Real.logb 2 (Real.exp 1) = -(Real.log 2 * sys.qTU k) := by
    rw [hlogbe]
    field_simp [hlog2_ne]
  have hlhs : Real.log (sys.tuDenTrace W) + Real.log (sys.teNumTrace W F k) -
      Real.log (sys.tuNumTrace W F k) - Real.log (sys.teDenTrace W) =
      -(Real.log 2 * (Real.logb 2 (sys.tuNumTrace W F k / sys.tuDenTrace W) -
        Real.logb 2 (sys.teNumTrace W F k / sys.teDenTrace W))) := by
    rw [Real.logb, Real.logb, Real.log_div htu_num.ne' htu_den.ne',
      Real.log_div hte_num.ne' hte_den.ne']
    field_simp [hlog2_ne]
    ring
  rw [hlhs, hrhs, neg_le_neg_iff, mul_le_mul_iff_right₀ hlog2_pos]

end ExactExpIdentities

/-! ### Convex SDR-SCA Subproblem and Conservative Inner Approximation -/

/-- Feasibility predicate for the convex semidefinite-relaxation and
successive-convex-approximation subproblem at expansion point `tp`. -/
def FeasibleP2 (tp : TaylorPoint N)
    (W : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F : Fin N → Matrix (Fin M) (Fin M) ℂ)
    (vars : ExpVars N) : Prop :=
  (∀ i, (W i).PosSemidef) ∧
  (∀ k, (F k).PosSemidef) ∧
  (∑ k, (W k).trace.re ≤ sys.pSat) ∧
  (∀ k, (F k).trace.re ≤ sys.pBS) ∧
  (∀ k, Real.exp (vars.s k) ≤ sys.suNumTrace W F k) ∧
  (∀ k, sys.suDenTrace W F k ≤ Real.exp (tp.μTilde k) * (vars.μ k - tp.μTilde k + 1)) ∧
  (∀ k, sys.seNumTrace W F k ≤ Real.exp (tp.qTilde k) * (vars.q k - tp.qTilde k + 1)) ∧
  (∀ k, Real.exp (vars.v k) ≤ sys.seDenTrace W F k) ∧
  (∀ k, vars.η k + vars.q k - vars.tau k - vars.alpha k ≤
    -sys.qTU k / Real.logb 2 (Real.exp 1)) ∧
  (∀ k, Real.exp (vars.tau k) ≤ sys.tuNumTrace W F k) ∧
  (∀ k, sys.tuDenTrace W ≤ Real.exp (tp.ηTilde k) * (vars.η k - tp.ηTilde k + 1)) ∧
  (∀ k, Real.exp (vars.alpha k) ≤ sys.teDenTrace W)

/-- Explicit unfolding equivalence for `SatTerrSystem.FeasibleP2`. -/
lemma feasibleP2_def (tp : TaylorPoint N)
    (W : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F : Fin N → Matrix (Fin M) (Fin M) ℂ)
    (vars : ExpVars N) :
    sys.FeasibleP2 tp W F vars ↔
      (∀ i, (W i).PosSemidef) ∧
      (∀ k, (F k).PosSemidef) ∧
      (∑ k, (W k).trace.re ≤ sys.pSat) ∧
      (∀ k, (F k).trace.re ≤ sys.pBS) ∧
      (∀ k, Real.exp (vars.s k) ≤ sys.suNumTrace W F k) ∧
      (∀ k, sys.suDenTrace W F k ≤ Real.exp (tp.μTilde k) * (vars.μ k - tp.μTilde k + 1)) ∧
      (∀ k, sys.seNumTrace W F k ≤ Real.exp (tp.qTilde k) * (vars.q k - tp.qTilde k + 1)) ∧
      (∀ k, Real.exp (vars.v k) ≤ sys.seDenTrace W F k) ∧
      (∀ k, vars.η k + vars.q k - vars.tau k - vars.alpha k ≤
        -sys.qTU k / Real.logb 2 (Real.exp 1)) ∧
      (∀ k, Real.exp (vars.tau k) ≤ sys.tuNumTrace W F k) ∧
      (∀ k, sys.tuDenTrace W ≤ Real.exp (tp.ηTilde k) * (vars.η k - tp.ηTilde k + 1)) ∧
      (∀ k, Real.exp (vars.alpha k) ≤ sys.teDenTrace W) := by
  rfl

/-- Conservative inner-approximation soundness in trace form: every feasible point of
`SatTerrSystem.FeasibleP2` yields an objective value bounded above by $\ln 2$ times the
trace-form sum secrecy rate and satisfies all trace-form terrestrial secrecy thresholds. -/
theorem feasibleP2_sound_trace {tp : TaylorPoint N}
    {W : Fin N → Matrix (Fin N) (Fin N) ℂ}
    {F : Fin N → Matrix (Fin M) (Fin M) ℂ}
    {vars : ExpVars N}
    (hfeas : sys.FeasibleP2 tp W F vars) :
    objP2 vars ≤ Real.log 2 * sys.sumSecrecyRateSU_trace W F ∧
      ∀ k, sys.qTU k ≤ sys.secrecyRateTU_trace W F k := by
  rcases hfeas with ⟨hW, hF, -, -, hs, hμ, hq, hv, htu, htau, hη, halpha⟩
  have hs_le : ∀ k, vars.s k ≤ (sys.exactExpVars W F).s k := fun k ↦ by
    rw [exactExpVars_s, ← Real.log_exp (vars.s k)]
    exact Real.log_le_log (Real.exp_pos _) (hs k)
  have hμ_ge : ∀ k, (sys.exactExpVars W F).μ k ≤ vars.μ k := fun k ↦ by
    rw [exactExpVars_μ, ← Real.log_exp (vars.μ k)]
    have hpos : 0 < sys.suDenTrace W F k :=
      lt_of_lt_of_le zero_lt_one (sys.suDenTrace_ge_one hW hF k)
    exact Real.log_le_log hpos ((hμ k).trans (exp_linear_le_exp (vars.μ k) (tp.μTilde k)))
  have hq_ge : ∀ k, (sys.exactExpVars W F).q k ≤ vars.q k := fun k ↦ by
    rw [exactExpVars_q, ← Real.log_exp (vars.q k)]
    have hse_den : 0 < sys.seDenTrace W F k :=
      lt_of_lt_of_le zero_lt_one (sys.seDenTrace_ge_one hW hF k)
    have hpos : 0 < sys.seNumTrace W F k :=
      lt_of_lt_of_le hse_den (sys.seNumTrace_ge_seDenTrace hW k)
    exact Real.log_le_log hpos ((hq k).trans (exp_linear_le_exp (vars.q k) (tp.qTilde k)))
  have hv_le : ∀ k, vars.v k ≤ (sys.exactExpVars W F).v k := fun k ↦ by
    rw [exactExpVars_v, ← Real.log_exp (vars.v k)]
    exact Real.log_le_log (Real.exp_pos _) (hv k)
  have htau_le : ∀ k, vars.tau k ≤ (sys.exactExpVars W F).tau k := fun k ↦ by
    rw [exactExpVars_tau, ← Real.log_exp (vars.tau k)]
    exact Real.log_le_log (Real.exp_pos _) (htau k)
  have hη_ge : ∀ k, (sys.exactExpVars W F).η k ≤ vars.η k := fun k ↦ by
    rw [exactExpVars_η, ← Real.log_exp (vars.η k)]
    have hpos : 0 < sys.tuDenTrace W :=
      lt_of_lt_of_le zero_lt_one (sys.tuDenTrace_ge_one hW)
    exact Real.log_le_log hpos ((hη k).trans (exp_linear_le_exp (vars.η k) (tp.ηTilde k)))
  have halpha_le : ∀ k, vars.alpha k ≤ (sys.exactExpVars W F).alpha k := fun k ↦ by
    rw [exactExpVars_alpha, ← Real.log_exp (vars.alpha k)]
    exact Real.log_le_log (Real.exp_pos _) (halpha k)
  constructor
  · rw [← sys.objP2_exactExpVars_eq hW hF, objP2_def, objP2_def]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    linarith [hs_le k, hμ_ge k, hq_ge k, hv_le k]
  · intro k
    rw [← sys.tuConstraint_exactExpVars_iff hW hF k]
    linarith [hη_ge k, hq_ge k, htau_le k, halpha_le k, htu k]

/-- Rank-one recovery soundness: whenever rank-one covariance matrices $\mathbf{W}_i =
\mathbf{w}_i \mathbf{w}_i^\dag$ and $\mathbf{F}_k = \mathbf{f}_k \mathbf{f}_k^\dag$ are feasible
for `SatTerrSystem.FeasibleP2`, the underlying beamformers $(\mathbf{w}, \mathbf{f})$ are
feasible for the primal beamforming problem `SatTerrSystem.FeasibleP1` and the reformulated
objective conservatively lower-bounds $\ln 2$ times `SatTerrSystem.objP1`. -/
theorem feasibleP2_rankOne_feasibleP1 {tp : TaylorPoint N}
    {w : Fin N → (Fin N → ℂ)} {f : Fin N → (Fin M → ℂ)}
    {W : Fin N → Matrix (Fin N) (Fin N) ℂ}
    {F : Fin N → Matrix (Fin M) (Fin M) ℂ}
    {vars : ExpVars N}
    (hW : ∀ i, W i = channelMat (w i))
    (hF : ∀ k, F k = channelMat (f k))
    (hfeas : sys.FeasibleP2 tp W F vars) :
    sys.FeasibleP1 w f ∧ objP2 vars ≤ Real.log 2 * sys.objP1 w f := by
  have hWeq : W = fun i ↦ channelMat (w i) := funext hW
  have hFeq : F = fun k ↦ channelMat (f k) := funext hF
  subst hWeq hFeq
  obtain ⟨hobj_tr, htu_tr⟩ := sys.feasibleP2_sound_trace hfeas
  rcases hfeas with ⟨-, -, hpSat, hpBS, -, -, -, -, -, -, -, -⟩
  constructor
  · rw [sys.feasibleP1_def]
    refine ⟨fun k ↦ (htu_tr k).trans (sys.secrecyRateTU_trace_le_posPart w f k), ?_, ?_⟩
    · simpa only [traceRe_channelMat_self] using hpSat
    · intro k
      simpa only [traceRe_channelMat_self] using hpBS k
  · refine hobj_tr.trans ?_
    rw [sys.sumSecrecyRateSU_trace_def, sys.objP1_def]
    refine mul_le_mul_of_nonneg_left ?_ (Real.log_pos one_lt_two).le
    exact Finset.sum_le_sum fun k _ ↦ sys.secrecyRateSU_trace_le_posPart w f k

/-! ### Convexity of Subproblem P2 and SCA Iteration Monotonicity -/

private lemma suNumTrace_combo {a b : ℝ} (hab : a + b = 1)
    (W₁ W₂ : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F₁ F₂ : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) :
    sys.suNumTrace (a • W₁ + b • W₂) (a • F₁ + b • F₂) k =
      a * sys.suNumTrace W₁ F₁ k + b * sys.suNumTrace W₂ F₂ k := by
  simp only [sys.suNumTrace_def, Pi.add_apply, Pi.smul_apply, traceRe_add_right,
    traceRe_smul_right, Finset.sum_add_distrib, ← Finset.mul_sum]
  linear_combination -hab

private lemma suDenTrace_combo {a b : ℝ} (hab : a + b = 1)
    (W₁ W₂ : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F₁ F₂ : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) :
    sys.suDenTrace (a • W₁ + b • W₂) (a • F₁ + b • F₂) k =
      a * sys.suDenTrace W₁ F₁ k + b * sys.suDenTrace W₂ F₂ k := by
  simp only [sys.suDenTrace_def, Pi.add_apply, Pi.smul_apply, traceRe_add_right,
    traceRe_smul_right, Finset.sum_add_distrib, ← Finset.mul_sum]
  linear_combination -hab

private lemma seNumTrace_combo {a b : ℝ} (hab : a + b = 1)
    (W₁ W₂ : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F₁ F₂ : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) :
    sys.seNumTrace (a • W₁ + b • W₂) (a • F₁ + b • F₂) k =
      a * sys.seNumTrace W₁ F₁ k + b * sys.seNumTrace W₂ F₂ k := by
  simp only [sys.seNumTrace_def, Pi.add_apply, Pi.smul_apply, traceRe_add_right,
    traceRe_smul_right, Finset.sum_add_distrib, ← Finset.mul_sum]
  linear_combination -hab

private lemma seDenTrace_combo {a b : ℝ} (hab : a + b = 1)
    (W₁ W₂ : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F₁ F₂ : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) :
    sys.seDenTrace (a • W₁ + b • W₂) (a • F₁ + b • F₂) k =
      a * sys.seDenTrace W₁ F₁ k + b * sys.seDenTrace W₂ F₂ k := by
  simp only [sys.seDenTrace_def, Pi.add_apply, Pi.smul_apply, traceRe_add_right,
    traceRe_smul_right, Finset.sum_add_distrib, ← Finset.mul_sum]
  linear_combination -hab

private lemma tuNumTrace_combo {a b : ℝ} (hab : a + b = 1)
    (W₁ W₂ : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (F₁ F₂ : Fin N → Matrix (Fin M) (Fin M) ℂ) (k : Fin N) :
    sys.tuNumTrace (a • W₁ + b • W₂) (a • F₁ + b • F₂) k =
      a * sys.tuNumTrace W₁ F₁ k + b * sys.tuNumTrace W₂ F₂ k := by
  simp only [sys.tuNumTrace_def, Pi.add_apply, Pi.smul_apply, traceRe_add_right,
    traceRe_smul_right, Finset.sum_add_distrib, ← Finset.mul_sum]
  linear_combination -hab

private lemma tuDenTrace_combo {a b : ℝ} (hab : a + b = 1)
    (W₁ W₂ : Fin N → Matrix (Fin N) (Fin N) ℂ) :
    sys.tuDenTrace (a • W₁ + b • W₂) =
      a * sys.tuDenTrace W₁ + b * sys.tuDenTrace W₂ := by
  simp only [sys.tuDenTrace_def, Pi.add_apply, Pi.smul_apply, traceRe_add_right,
    traceRe_smul_right, Finset.sum_add_distrib, ← Finset.mul_sum]
  linear_combination -hab

private lemma teDenTrace_combo {a b : ℝ} (hab : a + b = 1)
    (W₁ W₂ : Fin N → Matrix (Fin N) (Fin N) ℂ) :
    sys.teDenTrace (a • W₁ + b • W₂) =
      a * sys.teDenTrace W₁ + b * sys.teDenTrace W₂ := by
  simp only [sys.teDenTrace_def, Pi.add_apply, Pi.smul_apply, traceRe_add_right,
    traceRe_smul_right, Finset.sum_add_distrib, ← Finset.mul_sum]
  linear_combination -hab

private lemma posSemidef_combo {n : Type*}
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a • A + b • B).PosSemidef := by
  have haC : (0 : ℂ) ≤ (a : ℂ) := Complex.nonneg_iff.mpr ⟨ha, Complex.ofReal_im a⟩
  have hbC : (0 : ℂ) ≤ (b : ℂ) := Complex.nonneg_iff.mpr ⟨hb, Complex.ofReal_im b⟩
  have hsmulA : (a • A) = (a : ℂ) • A := by ext i j; simp [Complex.real_smul]
  have hsmulB : (b • B) = (b : ℂ) • B := by ext i j; simp [Complex.real_smul]
  rw [hsmulA, hsmulB]
  exact (hA.smul haC).add (hB.smul hbC)

/-- Convexity of the feasible region of `SatTerrSystem.FeasibleP2` jointly in the covariance
matrices $(\mathbf{W}, \mathbf{F})$ and exponential slack variables `vars`. -/
theorem convex_feasibleP2 (tp : TaylorPoint N) :
    Convex ℝ {x : (Fin N → Matrix (Fin N) (Fin N) ℂ) ×
        (Fin N → Matrix (Fin M) (Fin M) ℂ) × ExpVars N |
      sys.FeasibleP2 tp x.1 x.2.1 x.2.2} := by
  rintro ⟨W₁, F₁, v₁⟩ h₁ ⟨W₂, F₂, v₂⟩ h₂ a b ha hb hab
  change sys.FeasibleP2 tp (a • W₁ + b • W₂) (a • F₁ + b • F₂) (a • v₁ + b • v₂)
  rcases h₁ with ⟨hW₁, hF₁, hpS₁, hpB₁, hs₁, hμ₁, hq₁, hv₁, htu₁, htau₁, hη₁, halpha₁⟩
  rcases h₂ with ⟨hW₂, hF₂, hpS₂, hpB₂, hs₂, hμ₂, hq₂, hv₂, htu₂, htau₂, hη₂, halpha₂⟩
  dsimp only at hW₁ hF₁ hpS₁ hpB₁ hs₁ hμ₁ hq₁ hv₁ htu₁ htau₁ hη₁ halpha₁
  dsimp only at hW₂ hF₂ hpS₂ hpB₂ hs₂ hμ₂ hq₂ hv₂ htu₂ htau₂ hη₂ halpha₂
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact posSemidef_combo (hW₁ i) (hW₂ i) ha hb
  · intro k
    exact posSemidef_combo (hF₁ k) (hF₂ k) ha hb
  · have htr : ∑ k, ((a • W₁ + b • W₂) k).trace.re =
        a * (∑ k, (W₁ k).trace.re) + b * (∑ k, (W₂ k).trace.re) := by
      simp only [Pi.add_apply, Pi.smul_apply, Matrix.trace_add, Matrix.trace_smul,
        Complex.add_re, Complex.smul_re, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h₁ := mul_le_mul_of_nonneg_left hpS₁ ha
    have h₂ := mul_le_mul_of_nonneg_left hpS₂ hb
    have hrhs : a * sys.pSat + b * sys.pSat = sys.pSat := by
      linear_combination sys.pSat * hab
    linarith
  · intro k
    have htr : ((a • F₁ + b • F₂) k).trace.re =
        a * (F₁ k).trace.re + b * (F₂ k).trace.re := by
      simp [Matrix.trace_add, Matrix.trace_smul]
    have h₁ := mul_le_mul_of_nonneg_left (hpB₁ k) ha
    have h₂ := mul_le_mul_of_nonneg_left (hpB₂ k) hb
    have hrhs : a * sys.pBS + b * sys.pBS = sys.pBS := by
      linear_combination sys.pBS * hab
    linarith
  · intro k
    change Real.exp (a * v₁.s k + b * v₂.s k) ≤
      sys.suNumTrace (a • W₁ + b • W₂) (a • F₁ + b • F₂) k
    rw [sys.suNumTrace_combo hab]
    have hexp := exp_convex_combo ha hb hab (v₁.s k) (v₂.s k)
    nlinarith [hs₁ k, hs₂ k]
  · intro k
    change sys.suDenTrace (a • W₁ + b • W₂) (a • F₁ + b • F₂) k ≤
      Real.exp (tp.μTilde k) * ((a * v₁.μ k + b * v₂.μ k) - tp.μTilde k + 1)
    rw [sys.suDenTrace_combo hab]
    have hlin : Real.exp (tp.μTilde k) * ((a * v₁.μ k + b * v₂.μ k) - tp.μTilde k + 1) =
        a * (Real.exp (tp.μTilde k) * (v₁.μ k - tp.μTilde k + 1)) +
          b * (Real.exp (tp.μTilde k) * (v₂.μ k - tp.μTilde k + 1)) := by
      linear_combination Real.exp (tp.μTilde k) * (1 - tp.μTilde k) * hab.symm
    rw [hlin]
    nlinarith [hμ₁ k, hμ₂ k]
  · intro k
    change sys.seNumTrace (a • W₁ + b • W₂) (a • F₁ + b • F₂) k ≤
      Real.exp (tp.qTilde k) * ((a * v₁.q k + b * v₂.q k) - tp.qTilde k + 1)
    rw [sys.seNumTrace_combo hab]
    have hlin : Real.exp (tp.qTilde k) * ((a * v₁.q k + b * v₂.q k) - tp.qTilde k + 1) =
        a * (Real.exp (tp.qTilde k) * (v₁.q k - tp.qTilde k + 1)) +
          b * (Real.exp (tp.qTilde k) * (v₂.q k - tp.qTilde k + 1)) := by
      linear_combination Real.exp (tp.qTilde k) * (1 - tp.qTilde k) * hab.symm
    rw [hlin]
    nlinarith [hq₁ k, hq₂ k]
  · intro k
    change Real.exp (a * v₁.v k + b * v₂.v k) ≤
      sys.seDenTrace (a • W₁ + b • W₂) (a • F₁ + b • F₂) k
    rw [sys.seDenTrace_combo hab]
    have hexp := exp_convex_combo ha hb hab (v₁.v k) (v₂.v k)
    nlinarith [hv₁ k, hv₂ k]
  · intro k
    change (a * v₁.η k + b * v₂.η k) + (a * v₁.q k + b * v₂.q k) -
        (a * v₁.tau k + b * v₂.tau k) - (a * v₁.alpha k + b * v₂.alpha k) ≤
      -sys.qTU k / Real.logb 2 (Real.exp 1)
    have h₁k := mul_le_mul_of_nonneg_left (htu₁ k) ha
    have h₂k := mul_le_mul_of_nonneg_left (htu₂ k) hb
    have hrhs : a * (-sys.qTU k / Real.logb 2 (Real.exp 1)) +
        b * (-sys.qTU k / Real.logb 2 (Real.exp 1)) =
        -sys.qTU k / Real.logb 2 (Real.exp 1) := by
      linear_combination (-sys.qTU k / Real.logb 2 (Real.exp 1)) * hab
    linarith
  · intro k
    change Real.exp (a * v₁.tau k + b * v₂.tau k) ≤
      sys.tuNumTrace (a • W₁ + b • W₂) (a • F₁ + b • F₂) k
    rw [sys.tuNumTrace_combo hab]
    have hexp := exp_convex_combo ha hb hab (v₁.tau k) (v₂.tau k)
    nlinarith [htau₁ k, htau₂ k]
  · intro k
    change sys.tuDenTrace (a • W₁ + b • W₂) ≤
      Real.exp (tp.ηTilde k) * ((a * v₁.η k + b * v₂.η k) - tp.ηTilde k + 1)
    rw [sys.tuDenTrace_combo hab]
    have hlin : Real.exp (tp.ηTilde k) * ((a * v₁.η k + b * v₂.η k) - tp.ηTilde k + 1) =
        a * (Real.exp (tp.ηTilde k) * (v₁.η k - tp.ηTilde k + 1)) +
          b * (Real.exp (tp.ηTilde k) * (v₂.η k - tp.ηTilde k + 1)) := by
      linear_combination Real.exp (tp.ηTilde k) * (1 - tp.ηTilde k) * hab.symm
    rw [hlin]
    nlinarith [hη₁ k, hη₂ k]
  · intro k
    change Real.exp (a * v₁.alpha k + b * v₂.alpha k) ≤ sys.teDenTrace (a • W₁ + b • W₂)
    rw [sys.teDenTrace_combo hab]
    have hexp := exp_convex_combo ha hb hab (v₁.alpha k) (v₂.alpha k)
    nlinarith [halpha₁ k, halpha₂ k]

/-- Exact tightness at the expansion point: any positive semidefinite covariance pair
$(\mathbf{W}, \mathbf{F})$ obeying the transmit power budgets and trace-form terrestrial secrecy
thresholds is feasible for `SatTerrSystem.FeasibleP2` at its own exact Taylor point
`sys.exactTaylorPoint W F` with slack variables `sys.exactExpVars W F`. -/
theorem exactExpVars_feasibleP2
    {W : Fin N → Matrix (Fin N) (Fin N) ℂ}
    {F : Fin N → Matrix (Fin M) (Fin M) ℂ}
    (hW : ∀ i, (W i).PosSemidef)
    (hF : ∀ k, (F k).PosSemidef)
    (hpSat : ∑ k, (W k).trace.re ≤ sys.pSat)
    (hpBS : ∀ k, (F k).trace.re ≤ sys.pBS)
    (hqTU : ∀ k, sys.qTU k ≤ sys.secrecyRateTU_trace W F k) :
    sys.FeasibleP2 (sys.exactTaylorPoint W F) W F (sys.exactExpVars W F) := by
  refine ⟨hW, hF, hpSat, hpBS, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    exact (sys.exp_exactExpVars_s hW hF k).le
  · intro k
    have hexp := sys.exp_exactExpVars_μ hW hF k
    simp only [exactTaylorPoint_μTilde, exactExpVars_μ] at hexp ⊢
    linarith
  · intro k
    have hexp := sys.exp_exactExpVars_q hW hF k
    simp only [exactTaylorPoint_qTilde, exactExpVars_q] at hexp ⊢
    linarith
  · intro k
    exact (sys.exp_exactExpVars_v hW hF k).le
  · intro k
    exact (sys.tuConstraint_exactExpVars_iff hW hF k).mpr (hqTU k)
  · intro k
    exact (sys.exp_exactExpVars_tau hW hF k).le
  · intro k
    have hexp := sys.exp_exactExpVars_η (F := F) hW k
    simp only [exactTaylorPoint_ηTilde, exactExpVars_η] at hexp ⊢
    linarith
  · intro k
    exact (sys.exp_exactExpVars_alpha (F := F) hW k).le

/-- SCA step feasibility and monotonicity: if $(\mathbf{W}, \mathbf{F}, \text{vars})$ is feasible
for `SatTerrSystem.FeasibleP2` at expansion point `tp`, then $(\mathbf{W}, \mathbf{F},
\text{sys.exactExpVars } \mathbf{W}\ \mathbf{F})$ is feasible at the updated expansion point
`sys.exactTaylorPoint W F` with a nondecreasing objective value. -/
theorem sca_step_feasibleP2_and_monotone {tp : TaylorPoint N}
    {W : Fin N → Matrix (Fin N) (Fin N) ℂ}
    {F : Fin N → Matrix (Fin M) (Fin M) ℂ}
    {vars : ExpVars N}
    (hfeas : sys.FeasibleP2 tp W F vars) :
    sys.FeasibleP2 (sys.exactTaylorPoint W F) W F (sys.exactExpVars W F) ∧
      objP2 vars ≤ objP2 (sys.exactExpVars W F) := by
  obtain ⟨hobj, hqTU⟩ := sys.feasibleP2_sound_trace hfeas
  rcases hfeas with ⟨hW, hF, hpSat, hpBS, -, -, -, -, -, -, -, -⟩
  refine ⟨sys.exactExpVars_feasibleP2 hW hF hpSat hpBS hqTU, ?_⟩
  rwa [sys.objP2_exactExpVars_eq hW hF]

/-- Monotonicity across two consecutive SCA iterations: whenever $(\mathbf{W}', \mathbf{F}',
\text{vars}')$ solves or improves upon the previous iterate's exact image in the updated convex
subproblem at `sys.exactTaylorPoint W F`, both `objP2` and the true trace-form sum secrecy rate
bound are preserved monotonically. -/
theorem sca_iteration_monotone {tp : TaylorPoint N}
    {W W' : Fin N → Matrix (Fin N) (Fin N) ℂ}
    {F F' : Fin N → Matrix (Fin M) (Fin M) ℂ}
    {vars vars' : ExpVars N}
    (hfeas : sys.FeasibleP2 tp W F vars)
    (hfeas' : sys.FeasibleP2 (sys.exactTaylorPoint W F) W' F' vars')
    (hopt : ∀ W'' F'' vars'',
      sys.FeasibleP2 (sys.exactTaylorPoint W F) W'' F'' vars'' → objP2 vars'' ≤ objP2 vars') :
    objP2 vars ≤ objP2 vars' ∧
      Real.log 2 * sys.sumSecrecyRateSU_trace W F ≤
        Real.log 2 * sys.sumSecrecyRateSU_trace W' F' := by
  obtain ⟨hfeas_exact, hmono_vars⟩ := sys.sca_step_feasibleP2_and_monotone hfeas
  have hstep : objP2 (sys.exactExpVars W F) ≤ objP2 vars' := hopt _ _ _ hfeas_exact
  rcases hfeas with ⟨hW, hF, -, -, -, -, -, -, -, -, -, -⟩
  refine ⟨hmono_vars.trans hstep, ?_⟩
  rw [← sys.objP2_exactExpVars_eq hW hF]
  exact hstep.trans (sys.feasibleP2_sound_trace hfeas').1

@[simp]
private lemma traceRe_zero {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    traceRe A 0 = 0 := by
  rw [traceRe_def]
  simp

/-- Intended-domain inhabitation of `SatTerrSystem.FeasibleP2`: for any nonnegative transmit
power budgets and nonpositive terrestrial secrecy thresholds, the zero covariance pair is
feasible at its exact Taylor expansion point with zero reformulated objective value. -/
theorem zero_feasibleP2_of_qTU_nonpos
    (hpSat : 0 ≤ sys.pSat) (hpBS : 0 ≤ sys.pBS) (hqTU : ∀ k, sys.qTU k ≤ 0) :
    sys.FeasibleP2 (sys.exactTaylorPoint 0 0) 0 0 (sys.exactExpVars 0 0) ∧
      objP2 (sys.exactExpVars 0 0) = 0 := by
  have hfeas : sys.FeasibleP2 (sys.exactTaylorPoint 0 0) 0 0 (sys.exactExpVars 0 0) := by
    refine sys.exactExpVars_feasibleP2 (fun _ ↦ Matrix.PosSemidef.zero)
      (fun _ ↦ Matrix.PosSemidef.zero) ?_ ?_ ?_
    · simpa using hpSat
    · intro k
      simpa using hpBS
    · intro k
      rw [sys.secrecyRateTU_trace_def, sys.tuNumTrace_def, sys.tuDenTrace_def,
        sys.teNumTrace_def, sys.teDenTrace_def]
      simpa using hqTU k
  refine ⟨hfeas, ?_⟩
  rw [objP2_def]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [exactExpVars_s, exactExpVars_μ, exactExpVars_q, exactExpVars_v,
    sys.suNumTrace_def, sys.suDenTrace_def, sys.seNumTrace_def, sys.seDenTrace_def]
  simp

end SatTerrSystem

/-- Convexity of the negated maximization objective `-objP2`, showing that maximizing `objP2`
is equivalent to minimizing a convex (linear) functional on `ExpVars N`. -/
theorem convexOn_neg_objP2 {N : ℕ} :
    ConvexOn ℝ Set.univ (fun vars : ExpVars N ↦ -objP2 vars) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
  dsimp only
  rw [objP2_add, objP2_smul, objP2_smul]
  simp only [smul_eq_mul]
  linarith

end Papers.arxiv_2206_02407
