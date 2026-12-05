module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Amodio, L. Brugnano, F. Iavernaro, "A
   note on a stable algorithm for computing the fractional integrals of orthogonal polynomials",
   arXiv:2205.11182, https://arxiv.org/abs/2205.11182, DOI:
   https://doi.org/10.1016/j.aml.2022.108338. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11182.ChebyshevBasis
public import Papers.arxiv_2205_11182.Defs
public import Papers.arxiv_2205_11182.FractionalCalculus
public import Papers.arxiv_2205_11182.LegendreBasis
public import Papers.arxiv_2205_11182.RecurrenceAlgorithms
public import Papers.arxiv_2205_11182.VolterraFourier

/-!
# Quasi-Polynomial Ansatz and Spectral HBVM Discretizations

Formalizes the Section 1 quasi-polynomial Hamiltonian Boundary Value Method (HBVM) framework and
the Section 3 exact-arithmetic HBVM scheme comparison from P. Amodio, L. Brugnano, and
F. Iavernaro, *"A note on a stable algorithm for computing the fractional integrals of orthogonal
polynomials"* (`arXiv:2205.11182v1`, `threterm_new.tex`), proved
under standard Lean axioms.

## Main declarations

- `quasiPolyApprox_zero`, `quasiPolyApprox_mul_right`,
  `quasiPolyApprox_eq_riemannLiouvilleIntegral`, `caputoDerivExact_quasiPolyApprox_mul_right`,
  `caputoDerivExact_quasiPolyApprox`, `eq_quasiPolyApprox_of_caputoDerivExact`: basic evaluation,
  Volterra integral representation, exact Caputo differentiation, and $C^1([0, T])$ uniqueness for
  the degree-$(s - 1 + \alpha)$ quasi-polynomial ansatz.
- `isContinuousHBVMCoeff_iff_orthonormalFourierCoeff`, `quasiPolyApprox_solves_truncated_ivp`:
  fixed-point Fourier characterization of the continuous HBVM nonlinear system and solution of the
  truncated degree-$(s - 1)$ fractional initial value problem.
- `gaussNode_mem_Ioo_and_eval_eq_zero`, `isGaussHBVMCoeff_iff_isContinuousHBVMCoeff_of_poly`,
  `isGaussHBVMCoeff_iff_fracIntThreeVec`, `existsUnique_isGaussHBVMCoeff_of_timePoly`: interior
  root characterization of Gaussian quadrature nodes, exactness of order-$2s$ Gaussian quadrature on
  degree-$\le s$ vector fields, reduction to `fracIntThreeVec`, and unique solvability and exact
  IVP recovery for degree-$< s$ time-polynomial vector fields.
- `isGaussHBVMCoeff_legendre_threeVec_and_horner`,
  `isGaussHBVMCoeff_chebyshev_threeVec_and_horner`,
  `existsUnique_isGaussHBVMCoeff_legendre_witness`,
  `existsUnique_isGaussHBVMCoeff_chebyshev_witness`: exact-arithmetic equivalence of three-vector
  and generalized Horner HBVM schemes and concrete non-degenerate joint-hypothesis witnesses along
  both the shifted Legendre and orthonormal shifted Chebyshev bases.

## Source correspondence

* `threterm_new.tex` (`arXiv:2205.11182v1`, Section 1 & Section 3):
  - `\label{inifracs}`, `\label{sol}`, `\label{sist}`: `quasiPolyApprox_zero`,
    `quasiPolyApprox_mul_right`, `quasiPolyApprox_eq_riemannLiouvilleIntegral`,
    `caputoDerivExact_quasiPolyApprox_mul_right`, `caputoDerivExact_quasiPolyApprox`,
    `eq_quasiPolyApprox_of_caputoDerivExact`, `isContinuousHBVMCoeff_iff_orthonormalFourierCoeff`,
    `quasiPolyApprox_solves_truncated_ivp`.
  - `\label{sist1}`, `\label{Iaci}`, `\label{3vecs}`: `gaussNode_mem_Ioo_and_eval_eq_zero`,
    `isGaussHBVMCoeff_iff_isContinuousHBVMCoeff_of_poly`, `isGaussHBVMCoeff_iff_fracIntThreeVec`,
    `existsUnique_isGaussHBVMCoeff_of_timePoly`.
  - Section 3 comparison (`\label{sist1}`, `\label{Iaci}`, `\label{ceby}`, `\label{legen}`,
    `\label{it3}`, `\label{cebint}`, `\label{legint}`, `\label{horn}`):
    `isGaussHBVMCoeff_legendre_threeVec_and_horner`,
    `isGaussHBVMCoeff_chebyshev_threeVec_and_horner`,
    `existsUnique_isGaussHBVMCoeff_legendre_witness`,
    `existsUnique_isGaussHBVMCoeff_chebyshev_witness`.
-/

public section

namespace Papers.arxiv_2205_11182

open Filter MeasureTheory Polynomial Set
open scoped ContDiff ENNReal Polynomial Topology Papers.arxiv_2205_11182

/-! ### Quasi-Polynomial Ansatz and Continuous HBVM System -/

private lemma caputoDeriv_congr_Ioo {α t : ℝ} {f g : ℝ → ℝ}
    (heq : Set.EqOn f g (Set.Ioo 0 t)) :
    caputoDeriv α 0 f t = caputoDeriv α 0 g t := by
  rw [← caputoDerivOrder_one, ← caputoDerivOrder_one]
  exact caputoDerivOrder_congr heq

private lemma caputoDerivExact_congr_of_isOpen {α t : ℝ} {U : Set ℝ} {f g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hU : IsOpen U) (ht : t ∈ U)
    (hsub : Set.Ioo 0 t ⊆ U) (heq : Set.EqOn f g U) :
    caputoDerivExact α 0 f t = caputoDerivExact α 0 g t := by
  rcases hα1.lt_or_eq with hlt | rfl
  · rw [caputoDerivExact_eq_caputoDeriv hα0 hlt, caputoDerivExact_eq_caputoDeriv hα0 hlt]
    exact caputoDeriv_congr_Ioo (heq.mono hsub)
  · rw [caputoDerivExact_one_eq_deriv, caputoDerivExact_one_eq_deriv]
    exact (Filter.eventuallyEq_of_mem (hU.mem_nhds ht) heq).deriv_eq

private lemma caputoDerivExact_const_add {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (y₀ : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    caputoDerivExact α 0 (fun s ↦ y₀ + g s) t = caputoDerivExact α 0 g t := by
  rcases hα1.lt_or_eq with hlt | rfl
  · rw [caputoDerivExact_eq_caputoDeriv hα0 hlt, caputoDerivExact_eq_caputoDeriv hα0 hlt,
      caputoDeriv_def, caputoDeriv_def]
    exact riemannLiouvilleIntegral_congr fun s _ ↦ deriv_const_add y₀
  · rw [caputoDerivExact_one_eq_deriv, caputoDerivExact_one_eq_deriv]
    exact deriv_const_add y₀

private lemma riemannLiouvilleIntegrable_finset_sum {ι : Type*} (s : Finset ι) {α t : ℝ}
    {g : ι → ℝ → ℝ} (hg : ∀ i ∈ s, RiemannLiouvilleIntegrable α 0 (g i) t) :
    RiemannLiouvilleIntegrable α 0 (fun x ↦ ∑ i ∈ s, g i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact riemannLiouvilleIntegrable_zero α 0 t
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, g i x) = g a + fun x ↦ ∑ i ∈ s, g i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hfun]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma riemannLiouvilleIntegral_finset_sum {ι : Type*} (s : Finset ι) {α t : ℝ}
    {g : ι → ℝ → ℝ} (hg : ∀ i ∈ s, RiemannLiouvilleIntegrable α 0 (g i) t) :
    riemannLiouvilleIntegral α 0 (fun x ↦ ∑ i ∈ s, g i x) t =
      ∑ i ∈ s, riemannLiouvilleIntegral α 0 (g i) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact riemannLiouvilleIntegral_zero α 0 t
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, g i x) = g a + fun x ↦ ∑ i ∈ s, g i x := by
      ext x
      exact Finset.sum_insert ha
    have hs_int : RiemannLiouvilleIntegrable α 0 (fun x ↦ ∑ i ∈ s, g i x) t :=
      riemannLiouvilleIntegrable_finset_sum s fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [hfun, riemannLiouvilleIntegral_add (hg a (Finset.mem_insert_self a s)) hs_int,
      Finset.sum_insert ha, ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

/-- Evaluation of `quasiPolyApprox` at $t = 0$ recovers the initial value $y_0$. -/
@[simp, grind =]
theorem quasiPolyApprox_zero (α T y₀ : ℝ) (P : ℕ → ℝ[X]) (s : ℕ) (γ : Fin s → ℝ) :
    quasiPolyApprox α T y₀ P s γ 0 = y₀ := by
  rw [quasiPolyApprox_def, zero_div]
  simp

/-- Rescaled evaluation of `quasiPolyApprox` at $t = c T$ for $T > 0$:
$\sigma(c T) = y_0 + T^\alpha \sum_{j = 0}^{s - 1} \gamma_j (I_{0^+}^\alpha P_j)(c)$. -/
theorem quasiPolyApprox_mul_right {α T y₀ : ℝ} (hT : 0 < T) (P : ℕ → ℝ[X]) {s : ℕ}
    (γ : Fin s → ℝ) (c : ℝ) :
    quasiPolyApprox α T y₀ P s γ (c * T) =
      y₀ + T ^ α * ∑ j : Fin s, γ j * riemannLiouvilleIntegral α 0 (fun x ↦ (P j).eval x) c := by
  rw [quasiPolyApprox_def, mul_div_cancel_right₀ c hT.ne']

/-- Volterra integral representation of `quasiPolyApprox` on $[0, \infty)$: for $\alpha > 0$,
$T > 0$, and $t \ge 0$, $\sigma(t) = y_0 + I_{0^+}^\alpha\bigl(x \mapsto
\sum_{j = 0}^{s - 1} \gamma_j P_j(x / T)\bigr)(t)$. -/
theorem quasiPolyApprox_eq_riemannLiouvilleIntegral {α T y₀ t : ℝ}
    (hα : 0 < α) (hT : 0 < T) (ht : 0 ≤ t) (P : ℕ → ℝ[X]) {s : ℕ} (γ : Fin s → ℝ) :
    quasiPolyApprox α T y₀ P s γ t =
      y₀ + riemannLiouvilleIntegral α 0 (fun x ↦ ∑ j : Fin s, γ j * (P j).eval (x / T)) t := by
  have hc : 0 ≤ t / T := div_nonneg ht hT.le
  have hmul : (t / T) * T = t := div_mul_cancel₀ t hT.ne'
  have hsum_rl :
      riemannLiouvilleIntegral α 0 (fun x ↦ ∑ j : Fin s, γ j * (P j).eval (x / T)) t =
        ∑ j : Fin s, riemannLiouvilleIntegral α 0 (fun x ↦ γ j * (P j).eval (x / T)) t :=
    riemannLiouvilleIntegral_finset_sum (Finset.univ : Finset (Fin s)) fun j _ ↦
      ContinuousOn.riemannLiouvilleIntegrable hα
        ((continuous_const.mul ((P j).continuous.comp (continuous_id.div_const T))).continuousOn)
  rw [quasiPolyApprox_def, Finset.mul_sum, hsum_rl]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsmul : (fun x ↦ γ j * (P j).eval (x / T)) =
      γ j • fun x ↦ (P j).eval (x / T) := rfl
  have hcomp := riemannLiouvilleIntegral_comp_div (α := α) hT hc (fun x ↦ (P j).eval x)
  rw [hmul] at hcomp
  rw [hsmul, riemannLiouvilleIntegral_const_smul, smul_eq_mul, hcomp]
  ring

/-- **Exact Caputo fractional derivative of `quasiPolyApprox` at $c T$**: for $0 < \alpha \le 1$,
$T > 0$, and $c > 0$,
$(D^\alpha \sigma)(c T) = \sum_{j = 0}^{s - 1} \gamma_j P_j(c)$. -/
theorem caputoDerivExact_quasiPolyApprox_mul_right {α T y₀ c : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hT : 0 < T) (hc : 0 < c)
    (P : ℕ → ℝ[X]) {s : ℕ} (γ : Fin s → ℝ) :
    caputoDerivExact α 0 (quasiPolyApprox α T y₀ P s γ) (c * T) =
      ∑ j : Fin s, γ j * (P j).eval c := by
  let q : ℝ[X] := ∑ j : Fin s, C (γ j) * (P j).comp (C T⁻¹ * X)
  have hq_eval : ∀ x : ℝ, q.eval x = ∑ j : Fin s, γ j * (P j).eval (x / T) := fun x ↦ by
    dsimp only [q]
    rw [eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X, div_eq_inv_mul]
  have heq_Ioi : Set.EqOn (quasiPolyApprox α T y₀ P s γ)
      (fun t ↦ y₀ + riemannLiouvilleIntegral α 0 (fun x ↦ q.eval x) t) (Set.Ioi 0) := by
    intro t (ht : 0 < t)
    rw [quasiPolyApprox_eq_riemannLiouvilleIntegral hα0 hT ht.le]
    simp_rw [hq_eval]
  have hcT : 0 < c * T := mul_pos hc hT
  rw [caputoDerivExact_congr_of_isOpen hα0 hα1 isOpen_Ioi hcT (fun _ hu ↦ hu.1) heq_Ioi,
    caputoDerivExact_const_add hα0 hα1,
    caputoDerivExact_riemannLiouvilleIntegral_eval_poly hα0 hα1 q hcT, hq_eval]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_div_cancel_right₀ c hT.ne']

/-- Unscaled evaluation of `caputoDerivExact` on `quasiPolyApprox` for $t > 0$. -/
theorem caputoDerivExact_quasiPolyApprox {α T y₀ t : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hT : 0 < T) (ht : 0 < t)
    (P : ℕ → ℝ[X]) {s : ℕ} (γ : Fin s → ℝ) :
    caputoDerivExact α 0 (quasiPolyApprox α T y₀ P s γ) t =
      ∑ j : Fin s, γ j * (P j).eval (t / T) := by
  have hmul : (t / T) * T = t := div_mul_cancel₀ t hT.ne'
  rw [← hmul, caputoDerivExact_quasiPolyApprox_mul_right hα0 hα1 hT (div_pos ht hT), hmul]

/-- **Uniqueness of the quasi-polynomial solution**: if $0 < \alpha \le 1$, $T > 0$, and
$\sigma \in C^1([0, T])$ satisfies $\sigma(0) = y_0$ and
$(D^\alpha \sigma)(c T) = \sum_{j = 0}^{s - 1} \gamma_j P_j(c)$ for all $c \in (0, 1)$, then
$\sigma(c T) = \mathrm{quasiPolyApprox}(\alpha, T, y_0, P, s, \gamma, c T)$ for all
$c \in [0, 1]$. -/
theorem eq_quasiPolyApprox_of_caputoDerivExact {α T y₀ : ℝ} {P : ℕ → ℝ[X]} {s : ℕ}
    {γ : Fin s → ℝ} {σ : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hT : 0 < T)
    (hσ : ContDiffOn ℝ 1 σ (Set.Icc 0 T)) (hσ0 : σ 0 = y₀)
    (hode : ∀ c ∈ Set.Ioo 0 1,
      caputoDerivExact α 0 σ (c * T) = ∑ j : Fin s, γ j * (P j).eval c) :
    ∀ c ∈ Set.Icc 0 1, σ (c * T) = quasiPolyApprox α T y₀ P s γ (c * T) := by
  intro c hc
  have hcT_mem : c * T ∈ Set.Icc 0 T :=
    ⟨mul_nonneg hc.1 hT.le, mul_le_of_le_one_left hT.le hc.2⟩
  have hinv := riemannLiouvilleIntegral_caputoDerivExact hα0 hα1 hσ hcT_mem
  have hcongr : riemannLiouvilleIntegral α 0 (caputoDerivExact α 0 σ) (c * T) =
      riemannLiouvilleIntegral α 0 (fun x ↦ ∑ j : Fin s, γ j * (P j).eval (x / T)) (c * T) := by
    refine riemannLiouvilleIntegral_congr fun x hx ↦ ?_
    have hxT_mem : x / T ∈ Set.Ioo 0 1 :=
      ⟨div_pos hx.1 hT, (div_lt_one hT).mpr (hx.2.trans_le hcT_mem.2)⟩
    have hmul : (x / T) * T = x := div_mul_cancel₀ x hT.ne'
    conv_lhs => rw [← hmul]
    exact hode (x / T) hxT_mem
  rw [hcongr, hσ0] at hinv
  rw [quasiPolyApprox_eq_riemannLiouvilleIntegral hα0 hT hcT_mem.1]
  linarith

/-- For $T > 0$, `IsContinuousHBVMCoeff` is equivalent to the fixed-point Fourier equation
$\gamma_j = \gamma_j(\sigma)$ with
$\sigma = \mathrm{quasiPolyApprox}(\alpha, T, y_0, P, s, \gamma)$. -/
theorem isContinuousHBVMCoeff_iff_orthonormalFourierCoeff
    {μ : Measure ℝ} {P : ℕ → ℝ[X]} {α T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ → ℝ} {y₀ : ℝ} {s : ℕ} {γ : Fin s → ℝ} :
    IsContinuousHBVMCoeff μ P α T f y₀ s γ ↔
      ∀ j : Fin s,
        γ j = orthonormalFourierCoeff μ P T f (quasiPolyApprox α T y₀ P s γ) j := by
  rw [isContinuousHBVMCoeff_iff]
  refine forall_congr' fun j ↦ ?_
  rw [orthonormalFourierCoeff_def]
  simp_rw [quasiPolyApprox_mul_right hT]

/-- When $\gamma$ satisfies `IsContinuousHBVMCoeff`, the associated quasi-polynomial
$\sigma = \mathrm{quasiPolyApprox}(\alpha, T, y_0, P, s, \gamma)$ satisfies the truncated
degree-$(s - 1)$ fractional initial value problem
$\sigma(0) = y_0$ and $(D^\alpha \sigma)(c T) = \sum_{j = 0}^{s - 1} \gamma_j(\sigma) P_j(c)$ for
all $c \in (0, 1]$. -/
theorem quasiPolyApprox_solves_truncated_ivp
    {μ : Measure ℝ} {P : ℕ → ℝ[X]} {α T : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hT : 0 < T)
    {f : ℝ → ℝ → ℝ} {y₀ : ℝ} {s : ℕ} {γ : Fin s → ℝ}
    (hγ : IsContinuousHBVMCoeff μ P α T f y₀ s γ) :
    quasiPolyApprox α T y₀ P s γ 0 = y₀ ∧
      ∀ c ∈ Set.Ioc 0 1,
        caputoDerivExact α 0 (quasiPolyApprox α T y₀ P s γ) (c * T) =
          ∑ j : Fin s,
            orthonormalFourierCoeff μ P T f (quasiPolyApprox α T y₀ P s γ) j * (P j).eval c := by
  have hfour := (isContinuousHBVMCoeff_iff_orthonormalFourierCoeff hT).mp hγ
  refine ⟨quasiPolyApprox_zero α T y₀ P s γ, fun c hc ↦ ?_⟩
  rw [caputoDerivExact_quasiPolyApprox_mul_right hα0 hα1 hT hc.1]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← hfour j]

/-! ### Order-$2s$ Gaussian Quadrature Discretization and Three-Vector Fractional Integrals -/

/-- Every Gaussian quadrature node `gaussNode hs hs_pos i` lies strictly inside $(0, 1)$ and is
a root of the degree-$s$ orthogonal polynomial $P_s$. -/
theorem gaussNode_mem_Ioo_and_eval_eq_zero
    {μ : Measure ℝ} [IsFiniteMeasure μ] {P : ℕ → ℝ[X]} {α_jac β_jac : ℕ → ℝ}
    (hs : IsThreeTermOrthonormalSystem 0 1 μ P α_jac β_jac) {s : ℕ} (hs_pos : 1 ≤ s)
    (i : Fin s) :
    gaussNode hs hs_pos i ∈ Set.Ioo 0 1 ∧ (P s).eval (gaussNode hs hs_pos i) = 0 :=
  ⟨gaussNode_mem_Ioo hs hs_pos i, eval_gaussNode hs hs_pos i⟩

/-- **Exactness of the order-$2s$ Gaussian HBVM system on polynomial fields of degree $\le s$**:
whenever $c \mapsto f\bigl(c T, y_0 + T^\alpha \sum_{k = 0}^{s - 1} \gamma_k (I_{0^+}^\alpha
P_k)(c)\bigr)$ agrees on $[0, 1]$ with a polynomial $q$ of degree $\le s$, the discrete quadrature
equation `IsGaussHBVMCoeff` is equivalent to the exact integral equation
`IsContinuousHBVMCoeff`. -/
theorem isGaussHBVMCoeff_iff_isContinuousHBVMCoeff_of_poly
    {μ : Measure ℝ} [IsFiniteMeasure μ] {P : ℕ → ℝ[X]} {α_jac β_jac : ℕ → ℝ}
    (hs : IsThreeTermOrthonormalSystem 0 1 μ P α_jac β_jac) {s : ℕ} (hs_pos : 1 ≤ s)
    {α T : ℝ} {f : ℝ → ℝ → ℝ} {y₀ : ℝ} {γ : Fin s → ℝ} {q : ℝ[X]}
    (hq : q.natDegree ≤ s)
    (hfq : ∀ c ∈ Set.Icc 0 1,
      f (c * T)
        (y₀ + T ^ α * ∑ k : Fin s, γ k * riemannLiouvilleIntegral α 0 (fun x ↦ (P k).eval x) c) =
      q.eval c) :
    IsGaussHBVMCoeff hs hs_pos α T f y₀ γ ↔ IsContinuousHBVMCoeff μ P α T f y₀ s γ := by
  rw [isGaussHBVMCoeff_iff, isContinuousHBVMCoeff_iff]
  refine forall_congr' fun j ↦ ?_
  have hpq_deg : P j * q ∈ Polynomial.degreeLE ℝ (2 * s - 1 : ℕ) := by
    rw [Polynomial.mem_degreeLE]
    by_cases hq0 : q = 0
    · rw [hq0, mul_zero, degree_zero]
      exact bot_le
    · have hpq_ne : P j * q ≠ 0 := mul_ne_zero (hs.ne_zero j) hq0
      rw [degree_eq_natDegree hpq_ne, Nat.cast_le, natDegree_mul (hs.ne_zero j) hq0,
        hs.natDegree_eq j]
      have hj : (j : ℕ) < s := j.2
      omega
  have hint_eq :
      (∫ c, (P j).eval c *
        f (c * T) (y₀ + T ^ α *
          ∑ k : Fin s, γ k * riemannLiouvilleIntegral α 0 (fun x ↦ (P k).eval x) c) ∂μ) =
      ∫ c, (P j * q).eval c ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hs.ae_mem_Icc] with c hc
    rw [hfq c hc, eval_mul]
  have hsum_eq :
      (∑ i : Fin s,
        gaussWeight hs hs_pos i * (P j).eval (gaussNode hs hs_pos i) *
          f (gaussNode hs hs_pos i * T)
            (y₀ + T ^ α * ∑ k : Fin s,
              γ k * riemannLiouvilleIntegral α 0 (fun x ↦ (P k).eval x)
                (gaussNode hs hs_pos i))) =
      ∑ i : Fin s, gaussWeight hs hs_pos i * (P j * q).eval (gaussNode hs hs_pos i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hfq (gaussNode hs hs_pos i) (gaussNode_mem_Icc hs hs_pos i), eval_mul, mul_assoc]
  rw [hint_eq, hsum_eq, integral_eval_eq_sum_gaussWeight_mul hs hs_pos hpq_deg]

private lemma isGaussHBVMCoeff_iff_of_eval_eq
    {μ : Measure ℝ} [IsFiniteMeasure μ] {P : ℕ → ℝ[X]} {α_jac β_jac : ℕ → ℝ}
    (hs : IsThreeTermOrthonormalSystem 0 1 μ P α_jac β_jac) {s : ℕ} (hs_pos : 1 ≤ s)
    {α T : ℝ} {f : ℝ → ℝ → ℝ} {y₀ : ℝ} {γ : Fin s → ℝ} (I : ℝ → Fin s → ℝ)
    (hI : ∀ c : ℝ, 0 ≤ c → ∀ k : Fin s,
      I c k = riemannLiouvilleIntegral α 0 (fun x ↦ (P k).eval x) c) :
    IsGaussHBVMCoeff hs hs_pos α T f y₀ γ ↔
      ∀ j : Fin s, γ j = ∑ i : Fin s,
        gaussWeight hs hs_pos i * (P j).eval (gaussNode hs hs_pos i) *
          f (gaussNode hs hs_pos i * T)
            (y₀ + T ^ α * ∑ k : Fin s, γ k * I (gaussNode hs hs_pos i) k) := by
  rw [isGaussHBVMCoeff_iff]
  refine forall_congr' fun j ↦ eq_iff_eq_cancel_left.mpr (Finset.sum_congr rfl fun i _ ↦ ?_)
  have hsum : (∑ k : Fin s,
        γ k * riemannLiouvilleIntegral α 0 (fun x ↦ (P k).eval x) (gaussNode hs hs_pos i)) =
      ∑ k : Fin s, γ k * I (gaussNode hs hs_pos i) k :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hI _ (gaussNode_mem_Icc hs hs_pos i).1 k]
  rw [hsum]

/-- **Reduction of Gaussian HBVM nodal fractional integrals to the three-vector recurrence**:
for $\alpha > 0$ and unit total measure $\mu([0, 1]) = 1$, `IsGaussHBVMCoeff` is equivalent to
evaluating every nodal integral $I_{0^+}^\alpha P_k(c_i)$ ($0 \le k \le s - 1$, $0 \le i \le s - 1$)
via the three-vector sliding-window algorithm `fracIntThreeVec` with normalized Jacobi recurrence
coefficients. -/
theorem isGaussHBVMCoeff_iff_fracIntThreeVec
    {μ : Measure ℝ} [IsFiniteMeasure μ] {P : ℕ → ℝ[X]} {α_jac β_jac : ℕ → ℝ}
    (hs : IsThreeTermOrthonormalSystem 0 1 μ P α_jac β_jac) {s : ℕ} (hs_pos : 1 ≤ s)
    {α : ℝ} (hα : 0 < α) (hmass : μ.real (Set.Icc 0 1) = 1)
    (T : ℝ) (f : ℝ → ℝ → ℝ) (y₀ : ℝ) (γ : Fin s → ℝ) :
    IsGaussHBVMCoeff hs hs_pos α T f y₀ γ ↔
      ∀ j : Fin s,
        γ j = ∑ i : Fin s,
          gaussWeight hs hs_pos i * (P j).eval (gaussNode hs hs_pos i) *
            f (gaussNode hs hs_pos i * T)
              (y₀ + T ^ α * ∑ k : Fin s,
                γ k * fracIntThreeVec
                  (fun m ↦ (β_jac m)⁻¹)
                  (fun m ↦ α_jac (m - 1) / β_jac m)
                  (fun m ↦ if m ≤ 1 then 0 else β_jac (m - 1) / β_jac m)
                  (s - 1) α (gaussNode hs hs_pos i) ⟨k.1, by omega⟩) := by
  refine isGaussHBVMCoeff_iff_of_eval_eq hs hs_pos
    (fun c k ↦ fracIntThreeVec (fun m ↦ (β_jac m)⁻¹) (fun m ↦ α_jac (m - 1) / β_jac m)
      (fun m ↦ if m ≤ 1 then 0 else β_jac (m - 1) / β_jac m) (s - 1) α c ⟨k.1, by omega⟩)
    fun c hc k ↦ ?_
  rw [fracIntThreeVec_eq_riemannLiouvilleIntegral hα hc ⟨k.1, by omega⟩]
  dsimp only
  rw [← eq_threeTermPoly_of_isThreeTermOrthonormalSystem hs hmass k.1]

/-- **Unique solvability and exact IVP recovery for time-polynomial vector fields of degree $< s$**:
for $0 < \alpha \le 1$, $T > 0$, $1 \le s$, and any polynomial $q \in \mathbb{R}[X]$ with
`q.natDegree < s`, the time-dependent vector field $f(t, y) = q(t / T)$ admits a unique coefficient
vector $\gamma \in \mathbb{R}^s$ satisfying `IsGaussHBVMCoeff`, and this unique $\gamma$
simultaneously satisfies `IsContinuousHBVMCoeff` and yields an exact solution
`quasiPolyApprox α T y₀ P s γ` of the Caputo fractional initial value problem on $(0, T]$. -/
theorem existsUnique_isGaussHBVMCoeff_of_timePoly
    {μ : Measure ℝ} [IsFiniteMeasure μ] {P : ℕ → ℝ[X]} {α_jac β_jac : ℕ → ℝ}
    (hs : IsThreeTermOrthonormalSystem 0 1 μ P α_jac β_jac) {s : ℕ} (hs_pos : 1 ≤ s)
    {α T : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hT : 0 < T) (y₀ : ℝ)
    {q : ℝ[X]} (hq : q.natDegree < s) :
    (∃! γ : Fin s → ℝ,
        IsGaussHBVMCoeff hs hs_pos α T (fun t _ ↦ q.eval (t / T)) y₀ γ) ∧
      ∀ γ : Fin s → ℝ,
        IsGaussHBVMCoeff hs hs_pos α T (fun t _ ↦ q.eval (t / T)) y₀ γ →
          IsContinuousHBVMCoeff μ P α T (fun t _ ↦ q.eval (t / T)) y₀ s γ ∧
            IsCaputoIVPSolution α T (fun t _ ↦ q.eval (t / T)) y₀
              (quasiPolyApprox α T y₀ P s γ) := by
  let γ₀ : Fin s → ℝ := fun j ↦ ∫ c, (P j).eval c * q.eval c ∂μ
  have hfq : ∀ c : ℝ, q.eval (c * T / T) = q.eval c := fun c ↦ by
    rw [mul_div_cancel_right₀ c hT.ne']
  have hequiv : ∀ γ : Fin s → ℝ,
      IsGaussHBVMCoeff hs hs_pos α T (fun t _ ↦ q.eval (t / T)) y₀ γ ↔
        IsContinuousHBVMCoeff μ P α T (fun t _ ↦ q.eval (t / T)) y₀ s γ :=
    fun γ ↦ isGaussHBVMCoeff_iff_isContinuousHBVMCoeff_of_poly hs hs_pos hq.le
      fun c _ ↦ hfq c
  have hcont_iff : ∀ γ : Fin s → ℝ,
      IsContinuousHBVMCoeff μ P α T (fun t _ ↦ q.eval (t / T)) y₀ s γ ↔ γ = γ₀ := by
    intro γ
    rw [isContinuousHBVMCoeff_iff, funext_iff]
    refine forall_congr' fun j ↦ ?_
    simp_rw [hfq]
    rfl
  have hgauss_iff : ∀ γ : Fin s → ℝ,
      IsGaussHBVMCoeff hs hs_pos α T (fun t _ ↦ q.eval (t / T)) y₀ γ ↔ γ = γ₀ :=
    fun γ ↦ (hequiv γ).trans (hcont_iff γ)
  refine ⟨⟨γ₀, (hgauss_iff γ₀).mpr rfl, fun γ hγ ↦ (hgauss_iff γ).mp hγ⟩, fun γ hγ ↦ ?_⟩
  have hcont : IsContinuousHBVMCoeff μ P α T (fun t _ ↦ q.eval (t / T)) y₀ s γ :=
    (hequiv γ).mp hγ
  refine ⟨hcont, ?_⟩
  rw [isCaputoIVPSolution_iff]
  refine ⟨quasiPolyApprox_zero α T y₀ P s γ, fun t ht ↦ ?_⟩
  rw [caputoDerivExact_quasiPolyApprox hα0 hα1 hT ht.1]
  have hfour := (isContinuousHBVMCoeff_iff_orthonormalFourierCoeff hT).mp hcont
  have hsum_eq :
      ∑ j : Fin s, γ j * (P j).eval (t / T) =
      ∑ j ∈ Finset.range s,
        orthonormalFourierCoeff μ P T (fun t _ ↦ q.eval (t / T))
          (quasiPolyApprox α T y₀ P s γ) j * (P j).eval (t / T) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hfour j]
  rw [hsum_eq,
    sum_orthonormalFourierCoeff_mul_eval_eq hs hq (fun c _ ↦ hfq c) (t / T)]

/-! ### Shifted Legendre and Chebyshev Three-Vector vs. Horner HBVM Schemes -/

/-- **Exact-arithmetic equivalence of three-vector and Horner HBVM schemes along shifted Legendre
polynomials**: for $1 \le s$, $\alpha > 0$, $T \in \mathbb{R}$, $f : \mathbb{R} \to \mathbb{R} \to
\mathbb{R}$, $y_0 \in \mathbb{R}$, and $\gamma \in \mathbb{R}^s$, the order-$2s$ Gaussian HBVM
system along `shiftedScaledLegendre` is simultaneously equivalent to evaluating all nodal fractional
integrals via `fracIntThreeVec` with `legendreRecurrenceA`, `legendreRecurrenceB`, and
`legendreRecurrenceD` and via `fractionalHorner` with `legendreFracIntCoeff`. -/
theorem isGaussHBVMCoeff_legendre_threeVec_and_horner
    {s : ℕ} (hs_pos : 1 ≤ s) {α : ℝ} (hα : 0 < α) (T : ℝ) (f : ℝ → ℝ → ℝ) (y₀ : ℝ)
    (γ : Fin s → ℝ) :
    (IsGaussHBVMCoeff isThreeTermOrthonormalSystem_shiftedScaledLegendre hs_pos α T f y₀ γ ↔
      ∀ j : Fin s, γ j = ∑ i : Fin s,
        gaussWeight isThreeTermOrthonormalSystem_shiftedScaledLegendre hs_pos i *
          (shiftedScaledLegendre j).eval
            (gaussNode isThreeTermOrthonormalSystem_shiftedScaledLegendre hs_pos i) *
          f (gaussNode isThreeTermOrthonormalSystem_shiftedScaledLegendre hs_pos i * T)
            (y₀ + T ^ α * ∑ k : Fin s, γ k *
              fracIntThreeVec legendreRecurrenceA legendreRecurrenceB legendreRecurrenceD (s - 1) α
                (gaussNode isThreeTermOrthonormalSystem_shiftedScaledLegendre hs_pos i)
                ⟨k.1, by omega⟩)) ∧
    (IsGaussHBVMCoeff isThreeTermOrthonormalSystem_shiftedScaledLegendre hs_pos α T f y₀ γ ↔
      ∀ j : Fin s, γ j = ∑ i : Fin s,
        gaussWeight isThreeTermOrthonormalSystem_shiftedScaledLegendre hs_pos i *
          (shiftedScaledLegendre j).eval
            (gaussNode isThreeTermOrthonormalSystem_shiftedScaledLegendre hs_pos i) *
          f (gaussNode isThreeTermOrthonormalSystem_shiftedScaledLegendre hs_pos i * T)
            (y₀ + T ^ α * ∑ k : Fin s, γ k *
              fractionalHorner (legendreFracIntCoeff α k) k α
                (gaussNode isThreeTermOrthonormalSystem_shiftedScaledLegendre hs_pos i))) := by
  refine ⟨isGaussHBVMCoeff_iff_of_eval_eq isThreeTermOrthonormalSystem_shiftedScaledLegendre hs_pos
      (fun c k ↦ fracIntThreeVec legendreRecurrenceA legendreRecurrenceB legendreRecurrenceD
        (s - 1) α c ⟨k.1, by omega⟩) fun c hc k ↦ ?_,
    isGaussHBVMCoeff_iff_of_eval_eq isThreeTermOrthonormalSystem_shiftedScaledLegendre hs_pos
      (fun c k ↦ fractionalHorner (legendreFracIntCoeff α k) k α c) fun c hc k ↦ ?_⟩
  · exact (fracIntThreeVec_legendre_eq_fractionalHorner (s := s - 1) hα hc ⟨k.1, by omega⟩).1.trans
      (fracIntThreeVec_legendre_eq_fractionalHorner (s := s - 1) hα hc ⟨k.1, by omega⟩).2
  · exact (fracIntThreeVec_legendre_eq_fractionalHorner (s := s - 1) hα hc ⟨k.1, by omega⟩).2

/-- **Exact-arithmetic equivalence of three-vector and Horner HBVM schemes along orthonormal shifted
Chebyshev polynomials**: for $1 \le s$, $\alpha > 0$, $T \in \mathbb{R}$, $f : \mathbb{R} \to
\mathbb{R} \to \mathbb{R}$, $y_0 \in \mathbb{R}$, and $\gamma \in \mathbb{R}^s$, the order-$2s$
Gaussian HBVM system along `shiftedScaledChebyshev` is simultaneously equivalent to evaluating all
nodal fractional integrals via `fracIntThreeVec` with `chebyshevOrthonormalA`,
`chebyshevOrthonormalB`, and `chebyshevOrthonormalD` and via `fractionalHorner` with
`chebyshevFracIntCoeff`. -/
theorem isGaussHBVMCoeff_chebyshev_threeVec_and_horner
    {s : ℕ} (hs_pos : 1 ≤ s) {α : ℝ} (hα : 0 < α) (T : ℝ) (f : ℝ → ℝ → ℝ) (y₀ : ℝ)
    (γ : Fin s → ℝ) :
    (IsGaussHBVMCoeff isThreeTermOrthonormalSystem_shiftedScaledChebyshev hs_pos α T f y₀ γ ↔
      ∀ j : Fin s, γ j = ∑ i : Fin s,
        gaussWeight isThreeTermOrthonormalSystem_shiftedScaledChebyshev hs_pos i *
          (shiftedScaledChebyshev j).eval
            (gaussNode isThreeTermOrthonormalSystem_shiftedScaledChebyshev hs_pos i) *
          f (gaussNode isThreeTermOrthonormalSystem_shiftedScaledChebyshev hs_pos i * T)
            (y₀ + T ^ α * ∑ k : Fin s, γ k *
              fracIntThreeVec chebyshevOrthonormalA chebyshevOrthonormalB chebyshevOrthonormalD
                (s - 1) α
                (gaussNode isThreeTermOrthonormalSystem_shiftedScaledChebyshev hs_pos i)
                ⟨k.1, by omega⟩)) ∧
    (IsGaussHBVMCoeff isThreeTermOrthonormalSystem_shiftedScaledChebyshev hs_pos α T f y₀ γ ↔
      ∀ j : Fin s, γ j = ∑ i : Fin s,
        gaussWeight isThreeTermOrthonormalSystem_shiftedScaledChebyshev hs_pos i *
          (shiftedScaledChebyshev j).eval
            (gaussNode isThreeTermOrthonormalSystem_shiftedScaledChebyshev hs_pos i) *
          f (gaussNode isThreeTermOrthonormalSystem_shiftedScaledChebyshev hs_pos i * T)
            (y₀ + T ^ α * ∑ k : Fin s, γ k *
              fractionalHorner (chebyshevFracIntCoeff α k) k α
                (gaussNode isThreeTermOrthonormalSystem_shiftedScaledChebyshev hs_pos i))) := by
  refine ⟨isGaussHBVMCoeff_iff_of_eval_eq isThreeTermOrthonormalSystem_shiftedScaledChebyshev hs_pos
      (fun c k ↦ fracIntThreeVec chebyshevOrthonormalA chebyshevOrthonormalB chebyshevOrthonormalD
        (s - 1) α c ⟨k.1, by omega⟩) fun c hc k ↦ ?_,
    isGaussHBVMCoeff_iff_of_eval_eq isThreeTermOrthonormalSystem_shiftedScaledChebyshev hs_pos
      (fun c k ↦ fractionalHorner (chebyshevFracIntCoeff α k) k α c) fun c hc k ↦ ?_⟩
  · exact (fracIntThreeVec_chebyshevOrthonormal_eq_fractionalHorner (s := s - 1) hα hc
      ⟨k.1, by omega⟩).1.trans
      (fracIntThreeVec_chebyshevOrthonormal_eq_fractionalHorner (s := s - 1) hα hc
        ⟨k.1, by omega⟩).2
  · exact (fracIntThreeVec_chebyshevOrthonormal_eq_fractionalHorner (s := s - 1) hα hc
      ⟨k.1, by omega⟩).2

/-- Concrete non-degenerate joint-hypothesis witness instantiating
`existsUnique_isGaussHBVMCoeff_of_timePoly` on `isThreeTermOrthonormalSystem_shiftedScaledLegendre`
with $s = 2$, $\alpha = 1 / 2$, $T = 1$, $y_0 = 1$, and $q(X) = X$. -/
theorem existsUnique_isGaussHBVMCoeff_legendre_witness :
    (∃! γ : Fin 2 → ℝ,
        IsGaussHBVMCoeff isThreeTermOrthonormalSystem_shiftedScaledLegendre (Nat.le_succ 1)
          (1 / 2) 1 (fun t _ ↦ (X : ℝ[X]).eval (t / 1)) 1 γ) ∧
      ∀ γ : Fin 2 → ℝ,
        IsGaussHBVMCoeff isThreeTermOrthonormalSystem_shiftedScaledLegendre (Nat.le_succ 1)
          (1 / 2) 1 (fun t _ ↦ (X : ℝ[X]).eval (t / 1)) 1 γ →
          IsContinuousHBVMCoeff legendreUnitMeasure shiftedScaledLegendre (1 / 2) 1
            (fun t _ ↦ (X : ℝ[X]).eval (t / 1)) 1 2 γ ∧
            IsCaputoIVPSolution (1 / 2) 1 (fun t _ ↦ (X : ℝ[X]).eval (t / 1)) 1
              (quasiPolyApprox (1 / 2) 1 1 shiftedScaledLegendre 2 γ) :=
  existsUnique_isGaussHBVMCoeff_of_timePoly isThreeTermOrthonormalSystem_shiftedScaledLegendre
    (Nat.le_succ 1) (by norm_num) (by norm_num) zero_lt_one 1 (by simp)

/-- Concrete non-degenerate joint-hypothesis witness instantiating
`existsUnique_isGaussHBVMCoeff_of_timePoly` on `isThreeTermOrthonormalSystem_shiftedScaledChebyshev`
with $s = 2$, $\alpha = 1 / 2$, $T = 1$, $y_0 = 1$, and $q(X) = X$. -/
theorem existsUnique_isGaussHBVMCoeff_chebyshev_witness :
    (∃! γ : Fin 2 → ℝ,
        IsGaussHBVMCoeff isThreeTermOrthonormalSystem_shiftedScaledChebyshev (Nat.le_succ 1)
          (1 / 2) 1 (fun t _ ↦ (X : ℝ[X]).eval (t / 1)) 1 γ) ∧
      ∀ γ : Fin 2 → ℝ,
        IsGaussHBVMCoeff isThreeTermOrthonormalSystem_shiftedScaledChebyshev (Nat.le_succ 1)
          (1 / 2) 1 (fun t _ ↦ (X : ℝ[X]).eval (t / 1)) 1 γ →
          IsContinuousHBVMCoeff chebyshevUnitMeasure shiftedScaledChebyshev (1 / 2) 1
            (fun t _ ↦ (X : ℝ[X]).eval (t / 1)) 1 2 γ ∧
            IsCaputoIVPSolution (1 / 2) 1 (fun t _ ↦ (X : ℝ[X]).eval (t / 1)) 1
              (quasiPolyApprox (1 / 2) 1 1 shiftedScaledChebyshev 2 γ) :=
  existsUnique_isGaussHBVMCoeff_of_timePoly isThreeTermOrthonormalSystem_shiftedScaledChebyshev
    (Nat.le_succ 1) (by norm_num) (by norm_num) zero_lt_one 1 (by simp)

end Papers.arxiv_2205_11182

end
