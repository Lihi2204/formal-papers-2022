module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanxu Hou, Mario Blaum, "On MDS Condition
   and Erased Lines Recovery of Generalized Expanded-Blaum-Roth Codes and Generalized Blaum-Roth
   Codes", arXiv:2209.05640 (v1), https://arxiv.org/abs/2209.05640. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Papers.arxiv_2209_05640.Defs

/-!
# Linear Systems over $\mathcal{R}_{p\tau}$

Formalizes Section IV.A (`\label{sec:lines}`, lines 739–894) of Hanxu Hou and Mario Blaum,
*"On MDS Condition and Erased Lines Recovery of Generalized Expanded-Blaum-Roth Codes and
Generalized Blaum-Roth Codes"* (`arXiv:2209.05640v1`).

## Main Definitions and Results

- `IsLinearSysSolution`: The linear system $\mathbf{u} \mathbf{V}_{t \times t} \equiv \mathbf{v}
  \pmod{1 + x^{p\tau}}$ in Equation (4).
- `IsLinearSysModTauSolution`, `IsLinearSysModGeomSolution`: The reduced linear systems modulo
  $1 + x^\tau$ (Equation (5)) and modulo
  $1 + x^\tau + \cdots + x^{(p-1)\tau}$ (Equation (6)).
- `eval_one_eq_of_isLinearSysSolution_X_pow`: Necessary condition $v_{j_1}(1) = v_{j_2}(1)$ when
  every entry $a_{i,j}(x)$ of $\mathbf{V}_{t \times t}$ is a power of $x$ (lines 761–766).
- `oddStepGeomPoly`, `geomSumPoly_eq_one_add_X_pow_mul_oddStepGeomPoly_add_one`,
  `isCoprime_one_add_X_pow_geomSumPoly`: Explicit Bézout identity
  $1 + x^\tau + \cdots + x^{(p-1)\tau} = (1 + x^\tau)(x^\tau + x^{3\tau} + \cdots +
  x^{(p-2)\tau}) + 1$ and coprimality for odd $p$ (lines 777–780).
- `rmRingToProdQuot`, `crtReconstructPoly`: The Chinese Remainder Theorem ring isomorphism
  $\theta$ and explicit inverse reconstruction $\theta^{-1}$ (lines 781–793, 805–814).
- `linear_sys_solutions_congruent_mod_geomSumPoly`: **Theorem 5**,
  showing that when $\gcd(\det(\mathbf{V}_{t \times t}), 1 + x^\tau + \cdots + x^{(p-1)\tau}) = 1$,
  all solutions $\mathbf{u}$ to Equation (4) are congruent modulo
  $1 + x^\tau + \cdots + x^{(p-1)\tau}$.
- `linear_sys_unique_of_known_residue_coeffs`, `linear_sys_unique_of_degree_lt_pred_mul_tau`:
  **Lemma 6**, proving uniqueness of the solution $\mathbf{u}$
  of degree $< p\tau$ when $\tau$ coefficients covering the $\tau$ residue classes modulo $\tau$
  (in particular, the last $\tau$ coefficients) are known for each $u_i(x)$, together with a
  counterexample `lemma6_same_residue_class_counterexample` when the $\tau$ known coefficients fail
  to cover all residue classes modulo $\tau$.
- `example3V`, `example3Rhs`, `example3_verification`, `example3_crt_reconstruction`: Formal
  verification of Example 3 (`\label{exm:sys}`, Equations (7)–(9), lines 843–894).
-/

public section

namespace Papers.arxiv_2209_05640

open Polynomial BigOperators Matrix

variable {F : Type*}

/-! ## Section IV.A: Linear Systems over $\mathcal{R}_{p\tau}$ (Equations (4)–(6)) -/

/-- A vector of polynomials $\mathbf{u} = (u_0(x), \ldots, u_{t-1}(x))$ satisfies the linear
system $\mathbf{u} \mathbf{V}_{t \times t} \equiv \mathbf{v} \pmod{1 + x^{p\tau}}$ from
Equation (4) (`\label{eq:linear-sys}`, Section IV.A, lines 755–760). -/
def IsLinearSysSolution [CommRing F] (p τ t : ℕ) (V : Matrix (Fin t) (Fin t) F[X])
    (v u : Fin t → F[X]) : Prop :=
  ∀ j : Fin t, 1 + X ^ (p * τ) ∣ (∑ i : Fin t, u i * V i j) - v j

theorem isLinearSysSolution_def [CommRing F] (p τ t : ℕ) (V : Matrix (Fin t) (Fin t) F[X])
    (v u : Fin t → F[X]) :
    IsLinearSysSolution p τ t V v u =
      (∀ j : Fin t, 1 + X ^ (p * τ) ∣ (∑ i : Fin t, u i * V i j) - v j) := by
  rfl

@[simp]
theorem isLinearSysSolution_iff [CommRing F] {p τ t : ℕ} {V : Matrix (Fin t) (Fin t) F[X]}
    {v u : Fin t → F[X]} :
    IsLinearSysSolution p τ t V v u ↔
      ∀ j : Fin t, 1 + X ^ (p * τ) ∣ (∑ i : Fin t, u i * V i j) - v j := by
  rfl

/-- A vector of polynomials $\mathbf{u}$ satisfies the first reduced linear system
$\mathbf{u} \mathbf{V}_{t \times t} \equiv \mathbf{v} \pmod{1 + x^\tau}$ from Equation (5)
(`\label{eq:linear-sys1}`, Section IV.A, line 796). -/
def IsLinearSysModTauSolution [CommRing F] (τ t : ℕ) (V : Matrix (Fin t) (Fin t) F[X])
    (v u : Fin t → F[X]) : Prop :=
  ∀ j : Fin t, 1 + X ^ τ ∣ (∑ i : Fin t, u i * V i j) - v j

theorem isLinearSysModTauSolution_def [CommRing F] (τ t : ℕ) (V : Matrix (Fin t) (Fin t) F[X])
    (v u : Fin t → F[X]) :
    IsLinearSysModTauSolution τ t V v u =
      (∀ j : Fin t, 1 + X ^ τ ∣ (∑ i : Fin t, u i * V i j) - v j) := by
  rfl

@[simp]
theorem isLinearSysModTauSolution_iff [CommRing F] {τ t : ℕ} {V : Matrix (Fin t) (Fin t) F[X]}
    {v u : Fin t → F[X]} :
    IsLinearSysModTauSolution τ t V v u ↔
      ∀ j : Fin t, 1 + X ^ τ ∣ (∑ i : Fin t, u i * V i j) - v j := by
  rfl

/-- A vector of polynomials $\mathbf{u}$ satisfies the second reduced linear system
$\mathbf{u} \mathbf{V}_{t \times t} \equiv \mathbf{v} \pmod{1 + x^\tau + \cdots + x^{(p-1)\tau}}$
from Equation (6) (`\label{eq:linear-sys2}`, Section IV.A, line 797). -/
def IsLinearSysModGeomSolution [CommRing F] (p τ t : ℕ) (V : Matrix (Fin t) (Fin t) F[X])
    (v u : Fin t → F[X]) : Prop :=
  ∀ j : Fin t, geomSumPoly F p τ ∣ (∑ i : Fin t, u i * V i j) - v j

theorem isLinearSysModGeomSolution_def [CommRing F] (p τ t : ℕ) (V : Matrix (Fin t) (Fin t) F[X])
    (v u : Fin t → F[X]) :
    IsLinearSysModGeomSolution p τ t V v u =
      (∀ j : Fin t, geomSumPoly F p τ ∣ (∑ i : Fin t, u i * V i j) - v j) := by
  rfl

@[simp]
theorem isLinearSysModGeomSolution_iff [CommRing F] {p τ t : ℕ} {V : Matrix (Fin t) (Fin t) F[X]}
    {v u : Fin t → F[X]} :
    IsLinearSysModGeomSolution p τ t V v u ↔
      ∀ j : Fin t, geomSumPoly F p τ ∣ (∑ i : Fin t, u i * V i j) - v j := by
  rfl

/-- Any solution to Equation (4) in characteristic $2$ reduces to a solution of Equation (5)
modulo $1 + x^\tau$. -/
theorem IsLinearSysSolution.toModTau [CommRing F] [CharP F 2] {p τ t : ℕ}
    {V : Matrix (Fin t) (Fin t) F[X]} {v u : Fin t → F[X]}
    (h : IsLinearSysSolution p τ t V v u) :
    IsLinearSysModTauSolution τ t V v u := by
  intro j
  have hdvd : 1 + (X : F[X]) ^ τ ∣ 1 + X ^ (p * τ) := by
    refine ⟨geomSumPoly F p τ, ?_⟩
    exact (one_add_X_pow_mul_geomSumPoly (F := F) p τ).symm
  exact dvd_trans hdvd (h j)

/-- Any solution to Equation (4) in characteristic $2$ reduces to a solution of Equation (6)
modulo $1 + x^\tau + \cdots + x^{(p-1)\tau}$. -/
theorem IsLinearSysSolution.toModGeom [CommRing F] [CharP F 2] {p τ t : ℕ}
    {V : Matrix (Fin t) (Fin t) F[X]} {v u : Fin t → F[X]}
    (h : IsLinearSysSolution p τ t V v u) :
    IsLinearSysModGeomSolution p τ t V v u := by
  intro j
  have hdvd : geomSumPoly F p τ ∣ 1 + (X : F[X]) ^ (p * τ) := by
    refine ⟨1 + X ^ τ, ?_⟩
    rw [mul_comm (geomSumPoly F p τ)]
    exact (one_add_X_pow_mul_geomSumPoly (F := F) p τ).symm
  exact dvd_trans hdvd (h j)

private theorem eval_finset_sum_eq [Semiring F] {ι : Type*} (s : Finset ι) (f : ι → F[X])
    (x : F) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, eval_add, ih, Finset.sum_insert ha]

private theorem coeff_finset_sum_eq [Semiring F] {ι : Type*} (s : Finset ι) (f : ι → F[X])
    (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]

private theorem eq_zero_of_degree_lt_zero [Semiring F] {s : F[X]}
    (hs : s.degree < (0 : WithBot ℕ)) :
    s = 0 := by
  ext m
  rw [coeff_zero]
  exact coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hs (WithBot.coe_le_coe.mpr (Nat.zero_le m)))

/-- When every entry $a_{i,j}(x) = x^{e_{i,j}}$ of $\mathbf{V}_{t \times t}$ is a power of $x$
and Equation (4) holds over a characteristic-$2$ commutative ring, evaluating $v_j(x)$ at $x = 1$
yields $\sum_{i=0}^{t-1} u_i(1)$ (Section IV.A, lines 761–766). -/
theorem eval_one_eq_sum_of_isLinearSysSolution_X_pow [CommRing F] [CharP F 2]
    {p τ t : ℕ} {V : Matrix (Fin t) (Fin t) F[X]} {v u : Fin t → F[X]}
    (e : Fin t → Fin t → ℕ) (hV : ∀ i j, V i j = X ^ (e i j))
    (hu : IsLinearSysSolution p τ t V v u) (j : Fin t) :
    (v j).eval 1 = ∑ i : Fin t, (u i).eval 1 := by
  rcases hu j with ⟨q, hq⟩
  have heval_sub : ((∑ i : Fin t, u i * V i j) - v j).eval 1 = 0 := by
    rw [hq, eval_mul, eval_add, eval_one, eval_pow, eval_X, one_pow,
      CharTwo.add_self_eq_zero, zero_mul]
  rw [eval_sub, sub_eq_zero] at heval_sub
  rw [← heval_sub, eval_finset_sum_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hV i j, eval_mul, eval_pow, eval_X, one_pow, mul_one]

/-- **Necessary condition for Equation (4) with monomial matrix entries**
(Section IV.A, lines 761–766): If each entry $a_{i,j}(x)$ of $\mathbf{V}_{t \times t}$ is a power
of $x$ and $\mathbf{u} \mathbf{V}_{t \times t} \equiv \mathbf{v} \pmod{1 + x^{p\tau}}$ in
characteristic $2$, then $v_{j_1}(1) = v_{j_2}(1)$ for all $0 \le j_1, j_2 < t$. -/
theorem eval_one_eq_of_isLinearSysSolution_X_pow [CommRing F] [CharP F 2]
    {p τ t : ℕ} {V : Matrix (Fin t) (Fin t) F[X]} {v u : Fin t → F[X]}
    (e : Fin t → Fin t → ℕ) (hV : ∀ i j, V i j = X ^ (e i j))
    (hu : IsLinearSysSolution p τ t V v u) (j₁ j₂ : Fin t) :
    (v j₁).eval 1 = (v j₂).eval 1 := by
  rw [eval_one_eq_sum_of_isLinearSysSolution_X_pow e hV hu j₁,
    eval_one_eq_sum_of_isLinearSysSolution_X_pow e hV hu j₂]

/-! ## Section IV.A: Explicit Coprimality and Chinese Remainder Theorem Isomorphism $\theta$ -/

/-- The odd-step geometric-sum polynomial
$x^\tau + x^{3\tau} + \cdots + x^{(p-2)\tau} = \sum_{k=0}^{\lfloor p/2 \rfloor - 1} x^{(2k+1)\tau}$
appearing in the proof of Theorem 5 (Section IV.A, line 778). -/
noncomputable def oddStepGeomPoly (F : Type*) [Semiring F] (p τ : ℕ) : F[X] :=
  ∑ k ∈ Finset.range (p / 2), X ^ ((2 * k + 1) * τ)

theorem oddStepGeomPoly_def (F : Type*) [Semiring F] (p τ : ℕ) :
    oddStepGeomPoly F p τ = ∑ k ∈ Finset.range (p / 2), (X : F[X]) ^ ((2 * k + 1) * τ) := by
  rfl

/-- **Polynomial identity in the proof of Theorem 5** (Section IV.A, line 778): For any odd $p$,
$$1 + x^\tau + \cdots + x^{(p-1)\tau}
  = (1 + x^\tau)(x^\tau + x^{3\tau} + \cdots + x^{(p-2)\tau}) + 1.$$ -/
theorem geomSumPoly_eq_one_add_X_pow_mul_oddStepGeomPoly_add_one [Semiring F] {p : ℕ}
    (hp : Odd p) (τ : ℕ) :
    geomSumPoly F p τ = (1 + X ^ τ) * oddStepGeomPoly F p τ + 1 := by
  rcases hp with ⟨m, rfl⟩
  induction m with
  | zero =>
    simp [oddStepGeomPoly]
  | succ m ih =>
    have hdiv1 : (2 * m + 1) / 2 = m := by omega
    have hdiv2 : (2 * (m + 1) + 1) / 2 = m + 1 := by omega
    have hodd_step :
        oddStepGeomPoly F (2 * (m + 1) + 1) τ =
          oddStepGeomPoly F (2 * m + 1) τ + X ^ ((2 * m + 1) * τ) := by
      unfold oddStepGeomPoly
      rw [hdiv1, hdiv2, Finset.sum_range_succ]
    have hgeom_step :
        geomSumPoly F (2 * (m + 1) + 1) τ =
          geomSumPoly F (2 * m + 1) τ + X ^ ((2 * m + 1) * τ) + X ^ ((2 * m + 2) * τ) := by
      rw [geomSumPoly_def, geomSumPoly_def]
      have hlen : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by omega
      rw [hlen, Finset.sum_range_succ, Finset.sum_range_succ]
    have hmul :
        (1 + (X : F[X]) ^ τ) * (oddStepGeomPoly F (2 * m + 1) τ + X ^ ((2 * m + 1) * τ)) + 1 =
          ((1 + X ^ τ) * oddStepGeomPoly F (2 * m + 1) τ + 1) +
            X ^ ((2 * m + 1) * τ) + X ^ (τ + (2 * m + 1) * τ) := by
      rw [pow_add, mul_add, add_mul (1 : F[X]) (X ^ τ) (X ^ ((2 * m + 1) * τ)), one_mul]
      abel
    have hexp : τ + (2 * m + 1) * τ = (2 * m + 2) * τ := by ring
    rw [hgeom_step, hodd_step, hmul, ← ih, hexp]

/-- For any odd $p$, the polynomials $1 + x^\tau$ and $1 + x^\tau + \cdots + x^{(p-1)\tau}$ are
coprime in $F[x]$ (Section IV.A, lines 777–780). -/
theorem isCoprime_one_add_X_pow_geomSumPoly [CommRing F] {p : ℕ} (hp : Odd p) (τ : ℕ) :
    IsCoprime (1 + (X : F[X]) ^ τ) (geomSumPoly F p τ) := by
  refine ⟨-oddStepGeomPoly F p τ, 1, ?_⟩
  rw [geomSumPoly_eq_one_add_X_pow_mul_oddStepGeomPoly_add_one hp τ]
  ring

/-- The Chinese Remainder Theorem ring isomorphism
$\theta : \mathcal{R}_{p\tau}(q) \xrightarrow{\sim} \mathbb{F}_q[x]/(1 + x^\tau) \times
\mathbb{F}_q[x]/(1 + x^\tau + \cdots + x^{(p-1)\tau})$ for odd $p$ in characteristic $2$
(Section IV.A, lines 781–787). -/
noncomputable def rmRingToProdQuot [CommRing F] [CharP F 2] {p τ : ℕ} (hp : Odd p) :
    RmRing F (p * τ) ≃+* PolyQuot F (1 + X ^ τ) × PolyQuot F (geomSumPoly F p τ) := by
  have hcop : IsCoprime (1 + (X : F[X]) ^ τ) (geomSumPoly F p τ) :=
    isCoprime_one_add_X_pow_geomSumPoly hp τ
  have hideal_cop :
      IsCoprime (Ideal.span ({1 + (X : F[X]) ^ τ} : Set F[X]))
        (Ideal.span ({geomSumPoly F p τ} : Set F[X])) := by
    rcases hcop with ⟨u, v, huv⟩
    rw [Ideal.isCoprime_iff_codisjoint, codisjoint_iff_le_sup]
    intro x _
    have hx : x = u * (1 + X ^ τ) * x + v * geomSumPoly F p τ * x := by
      calc x = (u * (1 + X ^ τ) + v * geomSumPoly F p τ) * x := by rw [huv, one_mul]
        _ = u * (1 + X ^ τ) * x + v * geomSumPoly F p τ * x := by ring
    rw [hx]
    exact Submodule.add_mem_sup
      (Ideal.mem_span_singleton.mpr ⟨u * x, by ring⟩)
      (Ideal.mem_span_singleton.mpr ⟨v * x, by ring⟩)
  have hspan_eq :
      Ideal.span ({1 + (X : F[X]) ^ (p * τ)} : Set F[X]) =
        Ideal.span ({1 + (X : F[X]) ^ τ} : Set F[X]) ⊓
          Ideal.span ({geomSumPoly F p τ} : Set F[X]) := by
    rw [← Ideal.mul_eq_inf_of_isCoprime hideal_cop, Ideal.span_singleton_mul_span_singleton]
    congr 2
    exact (one_add_X_pow_mul_geomSumPoly (F := F) p τ).symm
  exact (Ideal.quotEquivOfEq hspan_eq).trans (Ideal.quotientInfEquivQuotientProd _ _ hideal_cop)

@[simp]
theorem rmRingToProdQuot_mk [CommRing F] [CharP F 2] {p τ : ℕ} (hp : Odd p) (b : F[X]) :
    rmRingToProdQuot hp (toPolyQuot (1 + X ^ (p * τ)) b) =
      (toPolyQuot (1 + X ^ τ) b, toPolyQuot (geomSumPoly F p τ) b) := by
  simp only [rmRingToProdQuot, toPolyQuot_def]
  rfl

/-- In characteristic $2$, $(1 + x^\tau + \cdots + x^{(p-1)\tau}) + 1 = x^\tau + x^{2\tau} + \cdots
+ x^{(p-1)\tau}$ for $p > 0$ (Section IV.A, line 791). -/
theorem geomSumPoly_add_one_eq_sum_Ico [CommRing F] [CharP F 2] {p : ℕ} (hp : 0 < p) (τ : ℕ) :
    geomSumPoly F p τ + 1 = ∑ ℓ ∈ Finset.Ico 1 p, (X : F[X]) ^ (ℓ * τ) := by
  rw [geomSumPoly_def, ← Finset.sum_range_add_sum_Ico _ hp]
  simp only [Finset.range_one, Finset.sum_singleton, zero_mul, pow_zero]
  rw [add_comm (1 : F[X]), add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- The explicit Chinese Remainder Theorem polynomial reconstruction operator $\theta^{-1}$ from
the proof of Theorem 5 (Section IV.A, lines 789–793 and 809–812):
$$\theta^{-1}(b_1(x), b_2(x)) = b_1(x) (1 + x^\tau + \cdots + x^{(p-1)\tau}) +
  b_2(x) (x^\tau + x^{2\tau} + \cdots + x^{(p-1)\tau}).$$ -/
noncomputable def crtReconstructPoly [CommRing F] (p τ : ℕ) (b₁ b₂ : F[X]) : F[X] :=
  b₁ * geomSumPoly F p τ + b₂ * (geomSumPoly F p τ + 1)

theorem crtReconstructPoly_def [CommRing F] (p τ : ℕ) (b₁ b₂ : F[X]) :
    crtReconstructPoly p τ b₁ b₂ = b₁ * geomSumPoly F p τ + b₂ * (geomSumPoly F p τ + 1) := by
  rfl

/-- For odd $p$ in characteristic $2$, $\theta^{-1}(b_1, b_2) \equiv b_1 \pmod{1 + x^\tau}$
(Section IV.A, lines 789–793). -/
theorem one_add_X_pow_dvd_crtReconstructPoly_sub_left [CommRing F] [CharP F 2]
    {p τ : ℕ} (hp : Odd p) (b₁ b₂ : F[X]) :
    1 + X ^ τ ∣ crtReconstructPoly p τ b₁ b₂ - b₁ := by
  refine ⟨(b₁ + b₂) * oddStepGeomPoly F p τ, ?_⟩
  unfold crtReconstructPoly
  rw [CharTwo.sub_eq_add, geomSumPoly_eq_one_add_X_pow_mul_oddStepGeomPoly_add_one hp τ]
  calc b₁ * ((1 + X ^ τ) * oddStepGeomPoly F p τ + 1) +
        b₂ * ((1 + X ^ τ) * oddStepGeomPoly F p τ + 1 + 1) + b₁
      = (1 + X ^ τ) * ((b₁ + b₂) * oddStepGeomPoly F p τ) +
          (b₁ + b₁) + b₂ * (1 + 1) := by ring
    _ = (1 + X ^ τ) * ((b₁ + b₂) * oddStepGeomPoly F p τ) := by
      rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, mul_zero, add_zero, add_zero]

/-- In characteristic $2$,
$\theta^{-1}(b_1, b_2) \equiv b_2 \pmod{1 + x^\tau + \cdots + x^{(p-1)\tau}}$
(Section IV.A, lines 789–793). -/
theorem geomSumPoly_dvd_crtReconstructPoly_sub_right [CommRing F] [CharP F 2]
    (p τ : ℕ) (b₁ b₂ : F[X]) :
    geomSumPoly F p τ ∣ crtReconstructPoly p τ b₁ b₂ - b₂ := by
  refine ⟨b₁ + b₂, ?_⟩
  unfold crtReconstructPoly
  rw [CharTwo.sub_eq_add]
  calc b₁ * geomSumPoly F p τ + b₂ * (geomSumPoly F p τ + 1) + b₂
      = geomSumPoly F p τ * (b₁ + b₂) + (b₂ + b₂) := by ring
    _ = geomSumPoly F p τ * (b₁ + b₂) := by
      rw [CharTwo.add_self_eq_zero, add_zero]

/-- The explicit formula `crtReconstructPoly` represents the inverse isomorphism $\theta^{-1}$ on
quotient rings (Section IV.A, lines 789–793). -/
theorem rmRingToProdQuot_symm_mk [CommRing F] [CharP F 2] {p τ : ℕ} (hp : Odd p)
    (b₁ b₂ : F[X]) :
    (rmRingToProdQuot hp).symm
        (toPolyQuot (1 + X ^ τ) b₁, toPolyQuot (geomSumPoly F p τ) b₂) =
      toPolyQuot (1 + X ^ (p * τ)) (crtReconstructPoly p τ b₁ b₂) := by
  apply (rmRingToProdQuot hp).injective
  rw [RingEquiv.apply_symm_apply, rmRingToProdQuot_mk, Prod.mk.injEq]
  exact ⟨(toPolyQuot_eq_iff.mpr
      (one_add_X_pow_dvd_crtReconstructPoly_sub_left hp b₁ b₂)).symm,
    (toPolyQuot_eq_iff.mpr
      (geomSumPoly_dvd_crtReconstructPoly_sub_right p τ b₁ b₂)).symm⟩

/-- **CRT combination of solutions to Equations (5) and (6)** (Section IV.A, lines 805–814):
If $\mathbf{u}'$ solves Equation (5) modulo $1 + x^\tau$ and $\mathbf{u}''$ solves Equation (6)
modulo $1 + x^\tau + \cdots + x^{(p-1)\tau}$ for odd $p$ in characteristic $2$, then
$u_i(x) = \theta^{-1}(u'_i(x), u''_i(x))$ solves Equation (4) modulo $1 + x^{p\tau}$. -/
theorem isLinearSysSolution_crtReconstructPoly [CommRing F] [CharP F 2]
    {p τ t : ℕ} (hp : Odd p) {V : Matrix (Fin t) (Fin t) F[X]} {v u₁ u₂ : Fin t → F[X]}
    (hu₁ : IsLinearSysModTauSolution τ t V v u₁)
    (hu₂ : IsLinearSysModGeomSolution p τ t V v u₂) :
    IsLinearSysSolution p τ t V v (fun i ↦ crtReconstructPoly p τ (u₁ i) (u₂ i)) := by
  intro j
  rw [← one_add_X_pow_mul_geomSumPoly p τ]
  refine (isCoprime_one_add_X_pow_geomSumPoly hp τ).mul_dvd ?_ ?_
  · have hdiff :
        1 + X ^ τ ∣
          ∑ i : Fin t, (crtReconstructPoly p τ (u₁ i) (u₂ i) - u₁ i) * V i j := by
      refine Finset.dvd_sum fun i _ ↦ ?_
      exact dvd_mul_of_dvd_left (one_add_X_pow_dvd_crtReconstructPoly_sub_left hp (u₁ i) (u₂ i)) _
    have hsum :
        (∑ i : Fin t, crtReconstructPoly p τ (u₁ i) (u₂ i) * V i j) - v j =
          (∑ i : Fin t, (crtReconstructPoly p τ (u₁ i) (u₂ i) - u₁ i) * V i j) +
            ((∑ i : Fin t, u₁ i * V i j) - v j) := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [hsum]
    exact dvd_add hdiff (hu₁ j)
  · have hdiff :
        geomSumPoly F p τ ∣
          ∑ i : Fin t, (crtReconstructPoly p τ (u₁ i) (u₂ i) - u₂ i) * V i j := by
      refine Finset.dvd_sum fun i _ ↦ ?_
      exact dvd_mul_of_dvd_left (geomSumPoly_dvd_crtReconstructPoly_sub_right p τ (u₁ i) (u₂ i)) _
    have hsum :
        (∑ i : Fin t, crtReconstructPoly p τ (u₁ i) (u₂ i) * V i j) - v j =
          (∑ i : Fin t, (crtReconstructPoly p τ (u₁ i) (u₂ i) - u₂ i) * V i j) +
            ((∑ i : Fin t, u₂ i * V i j) - v j) := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [hsum]
    exact dvd_add hdiff (hu₂ j)

/-! ## Section IV.A: Theorem 5 -/

/-- When $\gcd(\det(\mathbf{V}_{t \times t}), 1 + x^\tau + \cdots + x^{(p-1)\tau}) = 1$, Equation
(6) admits an explicit polynomial solution $\mathbf{u}''$ constructed via
the adjugate of $\mathbf{V}_{t \times t}$ (Section IV.A, lines 802–804). -/
theorem exists_isLinearSysModGeomSolution [CommRing F] {p τ t : ℕ}
    {V : Matrix (Fin t) (Fin t) F[X]} (v : Fin t → F[X])
    (hcop : IsCoprime V.det (geomSumPoly F p τ)) :
    ∃ u : Fin t → F[X], IsLinearSysModGeomSolution p τ t V v u := by
  rcases hcop with ⟨detInv, q, hbez⟩
  refine ⟨fun i ↦ ∑ k : Fin t, v k * detInv * V.adjugate k i, fun j ↦ ?_⟩
  have hmul :
      (∑ i : Fin t, (∑ k : Fin t, v k * detInv * V.adjugate k i) * V i j) =
        v j * (detInv * V.det) := by
    calc (∑ i : Fin t, (∑ k : Fin t, v k * detInv * V.adjugate k i) * V i j)
        = ∑ k : Fin t, v k * (detInv * (∑ i : Fin t, V.adjugate k i * V i j)) := by
          simp_rw [Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = ∑ k : Fin t, v k * (detInv * (V.adjugate * V) k j) := rfl
      _ = ∑ k : Fin t, v k * (detInv * (V.det • (1 : Matrix (Fin t) (Fin t) F[X])) k j) := by
          simp_rw [Matrix.adjugate_mul]
      _ = v j * (detInv * V.det) := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hne
            simp [hne]
          · intro habs
            exact False.elim (habs (Finset.mem_univ j))
  rw [hmul]
  refine ⟨-v j * q, ?_⟩
  have hdet : detInv * V.det - 1 = -q * geomSumPoly F p τ := by
    calc detInv * V.det - 1
        = (detInv * V.det + q * geomSumPoly F p τ) - 1 - q * geomSumPoly F p τ := by ring
      _ = 1 - 1 - q * geomSumPoly F p τ := by rw [hbez]
      _ = -q * geomSumPoly F p τ := by ring
  calc v j * (detInv * V.det) - v j = v j * (detInv * V.det - 1) := by ring
    _ = v j * (-q * geomSumPoly F p τ) := by rw [hdet]
    _ = geomSumPoly F p τ * (-v j * q) := by ring

/-- Any two solutions $\mathbf{u}_1, \mathbf{u}_2$ to the reduced system Equation (6) are
congruent modulo $1 + x^\tau + \cdots + x^{(p-1)\tau}$ whenever
$\gcd(\det(\mathbf{V}_{t \times t}), 1 + x^\tau + \cdots + x^{(p-1)\tau}) = 1$
(Section IV.A, lines 802–804). -/
theorem linear_sys_mod_geom_solutions_congruent [CommRing F] {p τ t : ℕ}
    {V : Matrix (Fin t) (Fin t) F[X]} {v u₁ u₂ : Fin t → F[X]}
    (hcop : IsCoprime V.det (geomSumPoly F p τ))
    (hu₁ : IsLinearSysModGeomSolution p τ t V v u₁)
    (hu₂ : IsLinearSysModGeomSolution p τ t V v u₂) (i : Fin t) :
    geomSumPoly F p τ ∣ u₁ i - u₂ i := by
  have hdvd_col : ∀ j : Fin t, geomSumPoly F p τ ∣ ∑ k : Fin t, (u₁ k - u₂ k) * V k j := by
    intro j
    have hsub := dvd_sub (hu₁ j) (hu₂ j)
    have heq :
        ((∑ k : Fin t, u₁ k * V k j) - v j) - ((∑ k : Fin t, u₂ k * V k j) - v j) =
          ∑ k : Fin t, (u₁ k - u₂ k) * V k j := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    rwa [heq] at hsub
  have hdvd_adj :
      geomSumPoly F p τ ∣
        ∑ j : Fin t, (∑ k : Fin t, (u₁ k - u₂ k) * V k j) * V.adjugate j i := by
    refine Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_left (hdvd_col j) _
  have hadj_eq :
      (∑ j : Fin t, (∑ k : Fin t, (u₁ k - u₂ k) * V k j) * V.adjugate j i) =
        (u₁ i - u₂ i) * V.det := by
    calc (∑ j : Fin t, (∑ k : Fin t, (u₁ k - u₂ k) * V k j) * V.adjugate j i)
        = ∑ k : Fin t, (u₁ k - u₂ k) * (∑ j : Fin t, V k j * V.adjugate j i) := by
          simp_rw [Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.mul_sum]
      _ = ∑ k : Fin t, (u₁ k - u₂ k) * (V * V.adjugate) k i := rfl
      _ = ∑ k : Fin t, (u₁ k - u₂ k) * (V.det • (1 : Matrix (Fin t) (Fin t) F[X])) k i := by
          simp_rw [Matrix.mul_adjugate]
      _ = (u₁ i - u₂ i) * V.det := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hne
            simp [hne]
          · intro habs
            exact False.elim (habs (Finset.mem_univ i))
  rw [hadj_eq] at hdvd_adj
  exact hcop.symm.dvd_of_dvd_mul_right hdvd_adj

/-- **Theorem 5** (`\label{thm:linear-sys-cong}`, Section IV.A, lines 768–774): Assume that
$\det(\mathbf{V}_{t \times t})$ and $1 + x^\tau + \cdots + x^{(p-1)\tau}$ are relatively prime.
Then all vectors $\mathbf{u}$ satisfying Equation (4) are congruent to
each other modulo $1 + x^\tau + \cdots + x^{(p-1)\tau}$. -/
theorem linear_sys_solutions_congruent_mod_geomSumPoly [CommRing F] [CharP F 2] {p τ t : ℕ}
    {V : Matrix (Fin t) (Fin t) F[X]} {v u₁ u₂ : Fin t → F[X]}
    (hcop : IsCoprime V.det (geomSumPoly F p τ))
    (hu₁ : IsLinearSysSolution p τ t V v u₁)
    (hu₂ : IsLinearSysSolution p τ t V v u₂) (i : Fin t) :
    geomSumPoly F p τ ∣ u₁ i - u₂ i :=
  linear_sys_mod_geom_solutions_congruent hcop hu₁.toModGeom hu₂.toModGeom i

/-- Quotient-ring formulation of Theorem 5: all solutions
$\mathbf{u}$ to Equation (4) have identical projections in
$\mathbb{F}_q[x]/(1 + x^\tau + \cdots + x^{(p-1)\tau})$. -/
theorem toPolyQuot_eq_of_isLinearSysSolution [CommRing F] [CharP F 2] {p τ t : ℕ}
    {V : Matrix (Fin t) (Fin t) F[X]} {v u₁ u₂ : Fin t → F[X]}
    (hcop : IsCoprime V.det (geomSumPoly F p τ))
    (hu₁ : IsLinearSysSolution p τ t V v u₁)
    (hu₂ : IsLinearSysSolution p τ t V v u₂) (i : Fin t) :
    toPolyQuot (geomSumPoly F p τ) (u₁ i) = toPolyQuot (geomSumPoly F p τ) (u₂ i) :=
  toPolyQuot_eq_iff.mpr (linear_sys_solutions_congruent_mod_geomSumPoly hcop hu₁ hu₂ i)

/-! ## Section IV.A: Lemma 6 and Known Coefficient Recovery -/

/-- For any polynomial $q(x)$ of degree strictly less than $\tau$, multiplying $q(x)$ by
$1 + x^\tau + \cdots + x^{(p-1)\tau}$ repeats the coefficients of $q(x)$ periodically in each
length-$\tau$ block: $(q(x) \Phi_{p,\tau}(x))_{\ell\tau + \mu} = q_\mu$ for all $0 \le \ell < p$
and $0 \le \mu < \tau$. -/
theorem coeff_mul_geomSumPoly_of_degree_lt [Semiring F] {p τ ℓ μ : ℕ} {q : F[X]}
    (hℓ : ℓ < p) (hμ : μ < τ) (hq : q.degree < ((τ : ℕ) : WithBot ℕ)) :
    (q * geomSumPoly F p τ).coeff (ℓ * τ + μ) = q.coeff μ := by
  rw [geomSumPoly_def, Finset.mul_sum, coeff_finset_sum_eq]
  rw [Finset.sum_eq_single ℓ]
  · rw [coeff_mul_X_pow']
    simp
  · intro k hk hne
    rw [coeff_mul_X_pow']
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : k * τ ≤ ℓ * τ + μ :=
        le_trans (Nat.mul_le_mul_right τ (le_of_lt hlt)) (Nat.le_add_right _ _)
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hle)]
      refine coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hq ?_)
      norm_cast
      have h1 : 1 * τ ≤ (ℓ - k) * τ := Nat.mul_le_mul_right τ (Nat.sub_pos_of_lt hlt)
      have h2 : k * τ ≤ ℓ * τ := Nat.mul_le_mul_right τ (le_of_lt hlt)
      have hsub : (ℓ - k) * τ = ℓ * τ - k * τ := Nat.sub_mul ℓ k τ
      omega
    · have hnot : ¬ k * τ ≤ ℓ * τ + μ := by
        have h1 : (ℓ + 1) * τ ≤ k * τ := Nat.mul_le_mul_right τ hgt
        have hadd : (ℓ + 1) * τ = ℓ * τ + τ := by ring
        omega
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)
  · intro hnotMem
    exact False.elim (hnotMem (Finset.mem_range.mpr hℓ))

/-- For any polynomial $q(x)$ and $p, \tau > 0$, the coefficient of
$q(x) (1 + x^\tau + \cdots + x^{(p-1)\tau})$ at degree $(p - 1)\tau + \mathrm{natDegree}(q)$ is
the leading coefficient of $q(x)$. -/
private theorem coeff_mul_geomSumPoly_top [Semiring F] {p τ : ℕ} (hp : 0 < p) (hτ : 0 < τ)
    (q : F[X]) :
    (q * geomSumPoly F p τ).coeff ((p - 1) * τ + q.natDegree) = q.leadingCoeff := by
  rw [geomSumPoly_def, Finset.mul_sum, coeff_finset_sum_eq]
  rw [Finset.sum_eq_single (p - 1)]
  · rw [coeff_mul_X_pow']
    simp
  · intro k hk hne
    rw [coeff_mul_X_pow']
    have hk_lt : k < p - 1 := by
      have hk_mem := Finset.mem_range.mp hk
      omega
    have hle : k * τ ≤ (p - 1) * τ + q.natDegree :=
      le_trans (Nat.mul_le_mul_right τ (le_of_lt hk_lt)) (Nat.le_add_right _ _)
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hle)]
    refine coeff_eq_zero_of_natDegree_lt ?_
    have h1 : 1 * τ ≤ (p - 1 - k) * τ := Nat.mul_le_mul_right τ (Nat.sub_pos_of_lt hk_lt)
    have h2 : k * τ ≤ (p - 1) * τ := Nat.mul_le_mul_right τ (le_of_lt hk_lt)
    have hsub : (p - 1 - k) * τ = (p - 1) * τ - k * τ := Nat.sub_mul (p - 1) k τ
    omega
  · intro hnotMem
    exact False.elim (hnotMem (Finset.mem_range.mpr (Nat.sub_lt hp Nat.one_pos)))

/-- If $q(x) (1 + x^\tau + \cdots + x^{(p-1)\tau})$ has degree strictly less than $p\tau$ with
$p, \tau > 0$, then $q(x)$ has degree strictly less than $\tau$ (Section IV.A, lines 799–800 and
821–825). -/
theorem degree_lt_tau_of_mul_geomSumPoly_degree_lt [Semiring F] {p τ : ℕ}
    (hp : 0 < p) (hτ : 0 < τ) {q : F[X]}
    (hdeg : (q * geomSumPoly F p τ).degree < ((p * τ : ℕ) : WithBot ℕ)) :
    q.degree < ((τ : ℕ) : WithBot ℕ) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [degree_zero]
    exact WithBot.bot_lt_coe τ
  · rw [degree_eq_natDegree hq0]
    norm_cast
    by_contra! hge
    have htop_deg :
        ((p * τ : ℕ) : WithBot ℕ) ≤ (((p - 1) * τ + q.natDegree : ℕ) : WithBot ℕ) := by
      norm_cast
      have : p * τ = (p - 1) * τ + τ := by
        calc p * τ = (p - 1 + 1) * τ := by congr 1; omega
          _ = (p - 1) * τ + τ := by ring
      omega
    have hzero : (q * geomSumPoly F p τ).coeff ((p - 1) * τ + q.natDegree) = 0 :=
      coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hdeg htop_deg)
    rw [coeff_mul_geomSumPoly_top hp hτ q] at hzero
    exact leadingCoeff_ne_zero.mpr hq0 hzero

/-- **Lemma 6** (`\label{lm:linear-sys-cong}`, Section IV.A, lines 826–832): Assume that
$\det(\mathbf{V}_{t \times t})$ and $1 + x^\tau + \cdots + x^{(p-1)\tau}$ are relatively prime.
If for each $i \in \{0, 1, \ldots, t - 1\}$, $\tau$ coefficients of $u_i(x)$ at positions covering
the $\tau$ residue classes modulo $\tau$ are known, then Equation (4) has
at most one solution $\mathbf{u}$ of degree strictly less than $p\tau$. -/
theorem linear_sys_unique_of_known_residue_coeffs [CommRing F] [CharP F 2] {p τ t : ℕ}
    {V : Matrix (Fin t) (Fin t) F[X]} {v u₁ u₂ : Fin t → F[X]}
    (hcop : IsCoprime V.det (geomSumPoly F p τ))
    (hu₁ : IsLinearSysSolution p τ t V v u₁)
    (hu₂ : IsLinearSysSolution p τ t V v u₂)
    (hdeg₁ : ∀ i : Fin t, (u₁ i).degree < ((p * τ : ℕ) : WithBot ℕ))
    (hdeg₂ : ∀ i : Fin t, (u₂ i).degree < ((p * τ : ℕ) : WithBot ℕ))
    (idx : Fin t → Fin τ → ℕ)
    (hidx : ∀ i : Fin t, ∀ μ : Fin τ, idx i μ < p * τ ∧ idx i μ % τ = μ.val)
    (hcoeff : ∀ i : Fin t, ∀ μ : Fin τ, (u₁ i).coeff (idx i μ) = (u₂ i).coeff (idx i μ)) :
    u₁ = u₂ := by
  funext i
  rcases eq_zero_or_pos p with rfl | hp
  · have h1 : u₁ i = 0 := eq_zero_of_degree_lt_zero (by simpa using hdeg₁ i)
    have h2 : u₂ i = 0 := eq_zero_of_degree_lt_zero (by simpa using hdeg₂ i)
    rw [h1, h2]
  rcases eq_zero_or_pos τ with rfl | hτ
  · have h1 : u₁ i = 0 := eq_zero_of_degree_lt_zero (by simpa using hdeg₁ i)
    have h2 : u₂ i = 0 := eq_zero_of_degree_lt_zero (by simpa using hdeg₂ i)
    rw [h1, h2]
  have hdvd := linear_sys_solutions_congruent_mod_geomSumPoly hcop hu₁ hu₂ i
  rcases hdvd with ⟨q, hq⟩
  rw [mul_comm] at hq
  have hdeg_sub : (q * geomSumPoly F p τ).degree < ((p * τ : ℕ) : WithBot ℕ) := by
    rw [← hq]
    exact lt_of_le_of_lt (degree_sub_le (u₁ i) (u₂ i)) (max_lt (hdeg₁ i) (hdeg₂ i))
  have hq_deg : q.degree < ((τ : ℕ) : WithBot ℕ) :=
    degree_lt_tau_of_mul_geomSumPoly_degree_lt hp hτ hdeg_sub
  have hq_zero : q = 0 := by
    ext m
    rw [coeff_zero]
    rcases lt_or_ge m τ with hm | hm
    · let μ : Fin τ := ⟨m, hm⟩
      have hdiv_lt : idx i μ / τ < p := Nat.div_lt_of_lt_mul (by
        rw [mul_comm]
        exact (hidx i μ).1)
      have hdecomp : (idx i μ / τ) * τ + μ.val = idx i μ := by
        rw [← (hidx i μ).2, mul_comm, Nat.div_add_mod]
      have hcm := coeff_mul_geomSumPoly_of_degree_lt hdiv_lt μ.isLt hq_deg
      rw [hdecomp, ← hq, coeff_sub, hcoeff i μ, sub_self] at hcm
      exact hcm.symm
    · exact coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hq_deg (WithBot.coe_le_coe.mpr hm))
  have hsub_zero : u₁ i - u₂ i = 0 := by
    rw [hq, hq_zero, zero_mul]
  exact sub_eq_zero.mp hsub_zero

/-- Specialization of Lemma 6 to solutions of degree strictly less
than $(p - 1)\tau$ (i.e., with their last $\tau$ coefficients all equal to $0$), as used in the
proofs of Theorems 7 and 8 (Section IV.B, line 1259). -/
theorem linear_sys_unique_of_degree_lt_pred_mul_tau [CommRing F] [CharP F 2] {p τ t : ℕ}
    {V : Matrix (Fin t) (Fin t) F[X]} {v u₁ u₂ : Fin t → F[X]}
    (hcop : IsCoprime V.det (geomSumPoly F p τ))
    (hu₁ : IsLinearSysSolution p τ t V v u₁)
    (hu₂ : IsLinearSysSolution p τ t V v u₂)
    (hdeg₁ : ∀ i : Fin t, (u₁ i).degree < (((p - 1) * τ : ℕ) : WithBot ℕ))
    (hdeg₂ : ∀ i : Fin t, (u₂ i).degree < (((p - 1) * τ : ℕ) : WithBot ℕ)) :
    u₁ = u₂ := by
  rcases eq_zero_or_pos p with rfl | hp
  · funext i
    have h1 : u₁ i = 0 := eq_zero_of_degree_lt_zero (by simpa using hdeg₁ i)
    have h2 : u₂ i = 0 := eq_zero_of_degree_lt_zero (by simpa using hdeg₂ i)
    rw [h1, h2]
  have hle : (((p - 1) * τ : ℕ) : WithBot ℕ) ≤ ((p * τ : ℕ) : WithBot ℕ) :=
    WithBot.coe_le_coe.mpr (Nat.mul_le_mul_right τ (Nat.sub_le p 1))
  refine linear_sys_unique_of_known_residue_coeffs hcop hu₁ hu₂
    (fun i ↦ lt_of_lt_of_le (hdeg₁ i) hle)
    (fun i ↦ lt_of_lt_of_le (hdeg₂ i) hle)
    (fun _ μ ↦ (p - 1) * τ + μ.val) ?_ ?_
  · intro _ μ
    refine ⟨?_, ?_⟩
    · have hpt : p * τ = (p - 1) * τ + τ := by
        calc p * τ = (p - 1 + 1) * τ := by congr 1; omega
          _ = (p - 1) * τ + τ := by ring
      rw [hpt]
      exact Nat.add_lt_add_left μ.isLt _
    · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt μ.isLt]
  · intro i μ
    have hle_idx :
        (((p - 1) * τ : ℕ) : WithBot ℕ) ≤ (((p - 1) * τ + μ.val : ℕ) : WithBot ℕ) :=
      WithBot.coe_le_coe.mpr (Nat.le_add_right _ _)
    rw [coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (hdeg₁ i) hle_idx),
      coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (hdeg₂ i) hle_idx)]

private theorem two_eq_zero_poly_lin : (2 : (ZMod 2)[X]) = 0 :=
  CharP.cast_eq_zero ((ZMod 2)[X]) 2

/-- Counterexample showing that the residue-class coverage condition in Lemma 6 cannot be
omitted: for $p = 3$, $\tau = 2$, $t = 2 \ge 2$, $q = 2$,
and $\mathbf{V}_{2 \times 2} = \begin{bmatrix} 1 & x^2 \\ x^2 & 1 \end{bmatrix}$ (every entry
of which is a power of $x$, and whose determinant $1 - x^4 = (1 + x^2)^2$ is coprime to
$\Phi_{3,2}(x) = 1 + x^2 + x^4$), the two distinct polynomial vectors
$\mathbf{u}_1(x) = (0, 0)$ and $\mathbf{u}_2(x) = (x + x^3 + x^5, x + x^3 + x^5)$ of degree
$< 6 = p\tau$ both satisfy $\mathbf{u} \mathbf{V}_{2 \times 2} \equiv \mathbf{0} \pmod{1 + x^6}$,
are congruent modulo $\Phi_{3,2}(x)$, and share the $\tau = 2$ coefficients at degrees $0$ and $2$
(which both lie in residue class $0 \bmod 2$). -/
theorem lemma6_same_residue_class_counterexample :
    let V : Matrix (Fin 2) (Fin 2) (ZMod 2)[X] := Matrix.of ![![1, X ^ 2], ![X ^ 2, 1]]
    let v : Fin 2 → (ZMod 2)[X] := 0
    let u₁ : Fin 2 → (ZMod 2)[X] := ![0, 0]
    let u₂ : Fin 2 → (ZMod 2)[X] := ![X + X ^ 3 + X ^ 5, X + X ^ 3 + X ^ 5]
    let idx : Fin 2 → ℕ := ![0, 2]
    IsCoprime V.det (geomSumPoly (ZMod 2) 3 2) ∧
      IsLinearSysSolution 3 2 2 V v u₁ ∧
      IsLinearSysSolution 3 2 2 V v u₂ ∧
      (∀ i : Fin 2, geomSumPoly (ZMod 2) 3 2 ∣ u₁ i - u₂ i) ∧
      (∀ i : Fin 2, (u₁ i).degree < (6 : WithBot ℕ) ∧ (u₂ i).degree < (6 : WithBot ℕ)) ∧
      Function.Injective idx ∧
      (∀ μ : Fin 2, idx μ < 6) ∧
      (∀ i : Fin 2, ∀ μ : Fin 2, (u₁ i).coeff (idx μ) = (u₂ i).coeff (idx μ)) ∧
      u₁ ≠ u₂ ∧
      (∀ a b : Fin 2, ∃ d : ℕ, V a b = X ^ d) := by
  have hodd3 : Odd 3 := ⟨1, rfl⟩
  have hcop1 : IsCoprime (1 + (X : (ZMod 2)[X]) ^ 2) (geomSumPoly (ZMod 2) 3 2) :=
    isCoprime_one_add_X_pow_geomSumPoly (F := ZMod 2) hodd3 2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two_of]
    have hdet :
        (1 : (ZMod 2)[X]) * 1 - X ^ 2 * X ^ 2 = (1 + X ^ 2) * (1 + X ^ 2) := by
      calc (1 : (ZMod 2)[X]) * 1 - X ^ 2 * X ^ 2
          = (1 + X ^ 2) * (1 + X ^ 2) - 2 * (X ^ 2 + X ^ 4) := by ring
        _ = (1 + X ^ 2) * (1 + X ^ 2) := by
          rw [two_eq_zero_poly_lin, zero_mul, sub_zero]
    rw [hdet]
    exact hcop1.mul_left hcop1
  · intro j
    fin_cases j <;> simp [Fin.sum_univ_two]
  · intro j
    rw [Fin.sum_univ_two]
    refine ⟨X, ?_⟩
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply, sub_zero]
      calc ((X : (ZMod 2)[X]) + X ^ 3 + X ^ 5) * 1 + (X + X ^ 3 + X ^ 5) * X ^ 2
          = (1 + X ^ (3 * 2)) * X + 2 * (X ^ 3 + X ^ 5) := by ring
        _ = (1 + X ^ (3 * 2)) * X := by rw [two_eq_zero_poly_lin, zero_mul, add_zero]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply, sub_zero]
      calc ((X : (ZMod 2)[X]) + X ^ 3 + X ^ 5) * X ^ 2 + (X + X ^ 3 + X ^ 5) * 1
          = (1 + X ^ (3 * 2)) * X + 2 * (X ^ 3 + X ^ 5) := by ring
        _ = (1 + X ^ (3 * 2)) * X := by rw [two_eq_zero_poly_lin, zero_mul, add_zero]
  · intro i
    refine ⟨-X, ?_⟩
    rw [geomSumPoly_def]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty, zero_add, zero_mul, pow_zero]
      ring
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, zero_mul, pow_zero]
      ring
  · intro i
    have h0 : (0 : (ZMod 2)[X]).degree < (6 : WithBot ℕ) := by
      rw [degree_zero]
      exact WithBot.bot_lt_coe 6
    have hdeg1 : ((X : (ZMod 2)[X])).degree < (6 : WithBot ℕ) := by
      rw [degree_X]
      decide
    have hdeg3 : ((X : (ZMod 2)[X]) ^ 3).degree < (6 : WithBot ℕ) := by
      rw [degree_X_pow]
      decide
    have hdeg5 : ((X : (ZMod 2)[X]) ^ 5).degree < (6 : WithBot ℕ) := by
      rw [degree_X_pow]
      decide
    have hu2 : ((X : (ZMod 2)[X]) + X ^ 3 + X ^ 5).degree < (6 : WithBot ℕ) :=
      lt_of_le_of_lt (degree_add_le _ _)
        (max_lt (lt_of_le_of_lt (degree_add_le _ _) (max_lt hdeg1 hdeg3)) hdeg5)
    fin_cases i <;> exact ⟨h0, hu2⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> revert hab <;> decide
  · intro μ
    fin_cases μ <;> decide
  · intro i μ
    fin_cases i <;> fin_cases μ <;> simp [coeff_X_pow, coeff_X]
  · intro heq
    have h0 := congrFun heq 0
    have hc := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 1) h0
    simp [coeff_X_pow, coeff_X] at hc
  · intro a b
    fin_cases a <;> fin_cases b
    · exact ⟨0, by simp⟩
    · exact ⟨2, by simp⟩
    · exact ⟨2, by simp⟩
    · exact ⟨0, by simp⟩

/-! ## Section IV.A: Example 3 (`\label{exm:sys}`, Equations (7)–(9)) -/

/-- The $2 \times 2$ matrix $\mathbf{V}_{2 \times 2} = \begin{bmatrix} 1 & 1 \\ 1 & x \end{bmatrix}$
in Example 3 (`\label{exm:sys}`, Section IV.A, lines 845–858). -/
noncomputable def example3V : Matrix (Fin 2) (Fin 2) (ZMod 2)[X] :=
  Matrix.of ![![1, 1], ![1, X]]

theorem example3V_def :
    example3V = Matrix.of ![![1, 1], ![1, X]] := by
  rfl

/-- The right-hand side vector $\mathbf{v} = [1 + x + x^2 + x^5,\, 1 + x^3 + x^7 + x^8]$ in
Example 3 (`\label{exm:sys}`, Section IV.A, line 845). -/
noncomputable def example3Rhs : Fin 2 → (ZMod 2)[X] :=
  ![1 + X + X ^ 2 + X ^ 5, 1 + X ^ 3 + X ^ 7 + X ^ 8]

/-- First solution $\mathbf{u}' = [0,\, 1 + x]$ to Equation (8) modulo
$1 + x^3$ in Example 3 (line 887). -/
noncomputable def example3ModTauSol1 : Fin 2 → (ZMod 2)[X] :=
  ![0, 1 + X]

/-- Second solution $\mathbf{u}' = [1 + x + x^2,\, x^2]$ to Equation (8) modulo
$1 + x^3$ in Example 3 (line 888). -/
noncomputable def example3ModTauSol2 : Fin 2 → (ZMod 2)[X] :=
  ![1 + X + X ^ 2, X ^ 2]

/-- The unique solution $\mathbf{u}'' = [1 + x + x^2 + x^3 + x^5,\, x^3]$ to Equation (9) modulo
$1 + x^3 + x^6$ in Example 3 (line 889). -/
noncomputable def example3ModGeomSol : Fin 2 → (ZMod 2)[X] :=
  ![1 + X + X ^ 2 + X ^ 3 + X ^ 5, X ^ 3]

/-- First solution $\mathbf{u} = [1 + x^2 + x^3 + x^4 + x^5 + x^7,\, x + x^3 + x^4 + x^7]$ to
Equation (7) modulo $1 + x^9$ in Example 3 (line 891). -/
noncomputable def example3Sol1 : Fin 2 → (ZMod 2)[X] :=
  ![1 + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 7, X + X ^ 3 + X ^ 4 + X ^ 7]

/-- Second solution $\mathbf{u} = [x + x^6 + x^8,\, 1 + x^2 + x^5 + x^6 + x^8]$ to Equation (7)
modulo $1 + x^9$ in Example 3 (line 891). -/
noncomputable def example3Sol2 : Fin 2 → (ZMod 2)[X] :=
  ![X + X ^ 6 + X ^ 8, 1 + X ^ 2 + X ^ 5 + X ^ 6 + X ^ 8]

/-- In Example 3, $\det(\mathbf{V}_{2 \times 2}) = 1 + x$ is coprime to
$1 + x^3 + x^6 = \Phi_{3,3}(x)$ over $\mathbb{F}_2$. -/
theorem isCoprime_example3V_det_geomSumPoly :
    IsCoprime example3V.det (geomSumPoly (ZMod 2) 3 3) := by
  refine ⟨(1 + X + X ^ 2) * X ^ 3, 1, ?_⟩
  rw [Matrix.det_fin_two, geomSumPoly_def, example3V_def]
  simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, zero_mul, pow_zero]
  calc (1 + (X : (ZMod 2)[X]) + X ^ 2) * X ^ 3 * (1 * X - 1 * 1) +
        1 * (1 + X ^ (1 * 3) + X ^ (2 * 3))
      = 1 + 2 * X ^ 6 := by ring
    _ = 1 := by rw [two_eq_zero_poly_lin, zero_mul, add_zero]

/-- Verification of the two solutions to Equation (8) modulo $1 + x^3$ in
Example 3 (lines 861–872, 887–888). -/
theorem example3_modTau_solutions :
    IsLinearSysModTauSolution 3 2 example3V example3Rhs example3ModTauSol1 ∧
      IsLinearSysModTauSolution 3 2 example3V example3Rhs example3ModTauSol2 := by
  constructor
  · intro j
    fin_cases j
    · refine ⟨X ^ 2, ?_⟩
      simp only [Fin.sum_univ_two, Fin.isValue, example3ModTauSol1, example3V, example3Rhs,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      calc (0 : (ZMod 2)[X]) * 1 + (1 + X) * 1 - (1 + X + X ^ 2 + X ^ 5)
          = (1 + X ^ 3) * X ^ 2 - 2 * (X ^ 2 + X ^ 5) := by ring
        _ = (1 + X ^ 3) * X ^ 2 := by rw [two_eq_zero_poly_lin, zero_mul, sub_zero]
    · refine ⟨-1 + X + X ^ 2 - X ^ 4 - X ^ 5, ?_⟩
      simp only [Fin.sum_univ_two, Fin.isValue, Fin.mk_one, example3ModTauSol1, example3V,
        example3Rhs, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  · intro j
    fin_cases j
    · refine ⟨X ^ 2, ?_⟩
      simp only [Fin.sum_univ_two, Fin.isValue, example3ModTauSol2, example3V, example3Rhs,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      calc (1 + (X : (ZMod 2)[X]) + X ^ 2) * 1 + X ^ 2 * 1 - (1 + X + X ^ 2 + X ^ 5)
          = (1 + X ^ 3) * X ^ 2 - 2 * X ^ 5 := by ring
        _ = (1 + X ^ 3) * X ^ 2 := by rw [two_eq_zero_poly_lin, zero_mul, sub_zero]
    · refine ⟨(X + X ^ 2) * (1 + X ^ 3), ?_⟩
      simp only [Fin.sum_univ_two, Fin.isValue, Fin.mk_one, example3ModTauSol2, example3V,
        example3Rhs, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      calc (1 + (X : (ZMod 2)[X]) + X ^ 2) * 1 + X ^ 2 * X - (1 + X ^ 3 + X ^ 7 + X ^ 8)
          = (1 + X ^ 3) * ((X + X ^ 2) * (1 + X ^ 3)) -
              2 * (X ^ 4 + X ^ 5 + X ^ 7 + X ^ 8) := by ring
        _ = (1 + X ^ 3) * ((X + X ^ 2) * (1 + X ^ 3)) := by
          rw [two_eq_zero_poly_lin, zero_mul, sub_zero]

/-- Verification of the solution to Equation (9) modulo $1 + x^3 + x^6$ in
Example 3 (lines 875–886, 889). -/
theorem example3_modGeom_solution :
    IsLinearSysModGeomSolution 3 3 2 example3V example3Rhs example3ModGeomSol := by
  intro j
  fin_cases j
  · refine ⟨0, ?_⟩
    rw [geomSumPoly_def]
    simp only [Fin.sum_univ_two, Fin.isValue, example3ModGeomSol, example3V, example3Rhs,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, zero_mul, pow_zero]
    calc (1 + (X : (ZMod 2)[X]) + X ^ 2 + X ^ 3 + X ^ 5) * 1 + X ^ 3 * 1 -
          (1 + X + X ^ 2 + X ^ 5)
        = (1 + X ^ (1 * 3) + X ^ (2 * 3)) * 0 + 2 * X ^ 3 := by ring
      _ = (1 + X ^ (1 * 3) + X ^ (2 * 3)) * 0 := by rw [two_eq_zero_poly_lin, zero_mul, add_zero]
  · refine ⟨X + X ^ 2, ?_⟩
    rw [geomSumPoly_def]
    simp only [Fin.sum_univ_two, Fin.isValue, Fin.mk_one, example3ModGeomSol, example3V,
      example3Rhs, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, zero_mul, pow_zero]
    calc (1 + (X : (ZMod 2)[X]) + X ^ 2 + X ^ 3 + X ^ 5) * 1 + X ^ 3 * X -
          (1 + X ^ 3 + X ^ 7 + X ^ 8)
        = (1 + X ^ (1 * 3) + X ^ (2 * 3)) * (X + X ^ 2) - 2 * (X ^ 7 + X ^ 8) := by ring
      _ = (1 + X ^ (1 * 3) + X ^ (2 * 3)) * (X + X ^ 2) := by
        rw [two_eq_zero_poly_lin, zero_mul, sub_zero]

/-- Verification of the two solutions to Equation (7) modulo $1 + x^9$ in
Example 3 (lines 847–858, 890–894). -/
theorem example3_verification :
    IsLinearSysSolution 3 3 2 example3V example3Rhs example3Sol1 ∧
      IsLinearSysSolution 3 3 2 example3V example3Rhs example3Sol2 := by
  constructor
  · intro j
    fin_cases j
    · refine ⟨0, ?_⟩
      simp only [Fin.sum_univ_two, Fin.isValue, example3Sol1, example3V, example3Rhs,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      calc (1 + (X : (ZMod 2)[X]) ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 7) * 1 +
            (X + X ^ 3 + X ^ 4 + X ^ 7) * 1 - (1 + X + X ^ 2 + X ^ 5)
          = (1 + X ^ (3 * 3)) * 0 + 2 * (X ^ 3 + X ^ 4 + X ^ 7) := by ring
        _ = (1 + X ^ (3 * 3)) * 0 := by rw [two_eq_zero_poly_lin, zero_mul, add_zero]
    · refine ⟨0, ?_⟩
      simp only [Fin.sum_univ_two, Fin.isValue, Fin.mk_one, example3Sol1, example3V, example3Rhs,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      calc (1 + (X : (ZMod 2)[X]) ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 7) * 1 +
            (X + X ^ 3 + X ^ 4 + X ^ 7) * X - (1 + X ^ 3 + X ^ 7 + X ^ 8)
          = (1 + X ^ (3 * 3)) * 0 + 2 * (X ^ 2 + X ^ 4 + X ^ 5) := by ring
        _ = (1 + X ^ (3 * 3)) * 0 := by rw [two_eq_zero_poly_lin, zero_mul, add_zero]
  · intro j
    fin_cases j
    · refine ⟨0, ?_⟩
      simp only [Fin.sum_univ_two, Fin.isValue, example3Sol2, example3V, example3Rhs,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      calc ((X : (ZMod 2)[X]) + X ^ 6 + X ^ 8) * 1 +
            (1 + X ^ 2 + X ^ 5 + X ^ 6 + X ^ 8) * 1 - (1 + X + X ^ 2 + X ^ 5)
          = (1 + X ^ (3 * 3)) * 0 + 2 * (X ^ 6 + X ^ 8) := by ring
        _ = (1 + X ^ (3 * 3)) * 0 := by rw [two_eq_zero_poly_lin, zero_mul, add_zero]
    · refine ⟨1, ?_⟩
      simp only [Fin.sum_univ_two, Fin.isValue, Fin.mk_one, example3Sol2, example3V, example3Rhs,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      calc ((X : (ZMod 2)[X]) + X ^ 6 + X ^ 8) * 1 +
            (1 + X ^ 2 + X ^ 5 + X ^ 6 + X ^ 8) * X - (1 + X ^ 3 + X ^ 7 + X ^ 8)
          = (1 + X ^ (3 * 3)) * 1 + 2 * (-1 + X + X ^ 6) := by ring
        _ = (1 + X ^ (3 * 3)) * 1 := by rw [two_eq_zero_poly_lin, zero_mul, add_zero]

/-- Verification of the Chinese Remainder Theorem reconstruction $\theta^{-1}$ in Example 3
(`\label{exm:sys}`, lines 887–894): reconstructing `example3ModGeomSol` together with
`example3ModTauSol1` and `example3ModTauSol2` yields `example3Sol1` and `example3Sol2` modulo
$1 + x^9$, respectively. -/
theorem example3_crt_reconstruction :
    (∀ i : Fin 2,
      1 + (X : (ZMod 2)[X]) ^ 9 ∣
        crtReconstructPoly 3 3 (example3ModTauSol1 i) (example3ModGeomSol i) -
          example3Sol1 i) ∧
      (∀ i : Fin 2,
        1 + (X : (ZMod 2)[X]) ^ 9 ∣
          crtReconstructPoly 3 3 (example3ModTauSol2 i) (example3ModGeomSol i) -
            example3Sol2 i) := by
  constructor
  · intro i
    fin_cases i
    · refine ⟨1 + X ^ 2, ?_⟩
      rw [crtReconstructPoly_def, geomSumPoly_def]
      simp only [example3ModTauSol1, example3ModGeomSol, example3Sol1,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, zero_mul, pow_zero]
      calc (0 : (ZMod 2)[X]) * (1 + X ^ (1 * 3) + X ^ (2 * 3)) +
            (1 + X + X ^ 2 + X ^ 3 + X ^ 5) * (1 + X ^ (1 * 3) + X ^ (2 * 3) + 1) -
              (1 + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 7)
          = (1 + X ^ 9) * (1 + X ^ 2) + 2 * (X + X ^ 3 + X ^ 5 + X ^ 6 + X ^ 8) := by ring
        _ = (1 + X ^ 9) * (1 + X ^ 2) := by
          rw [two_eq_zero_poly_lin, zero_mul, add_zero]
    · refine ⟨1, ?_⟩
      rw [crtReconstructPoly_def, geomSumPoly_def]
      simp only [Fin.mk_one, example3ModTauSol1, example3ModGeomSol, example3Sol1,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, zero_mul, pow_zero]
      calc (1 + (X : (ZMod 2)[X])) * (1 + X ^ (1 * 3) + X ^ (2 * 3)) +
            X ^ 3 * (1 + X ^ (1 * 3) + X ^ (2 * 3) + 1) - (X + X ^ 3 + X ^ 4 + X ^ 7)
          = (1 + X ^ 9) * 1 + 2 * (X ^ 3 + X ^ 6) := by ring
        _ = (1 + X ^ 9) * 1 := by
          rw [two_eq_zero_poly_lin, zero_mul, add_zero]
  · intro i
    fin_cases i
    · refine ⟨1 + X ^ 2, ?_⟩
      rw [crtReconstructPoly_def, geomSumPoly_def]
      simp only [example3ModTauSol2, example3ModGeomSol, example3Sol2,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, zero_mul, pow_zero]
      calc (1 + (X : (ZMod 2)[X]) + X ^ 2) * (1 + X ^ (1 * 3) + X ^ (2 * 3)) +
            (1 + X + X ^ 2 + X ^ 3 + X ^ 5) * (1 + X ^ (1 * 3) + X ^ (2 * 3) + 1) -
              (X + X ^ 6 + X ^ 8)
          = (1 + X ^ 9) * (1 + X ^ 2) +
              2 * (1 + X + X ^ 2 + 2 * X ^ 3 + X ^ 4 + 2 * X ^ 5 + X ^ 6 + X ^ 7 + X ^ 8) := by
            ring
        _ = (1 + X ^ 9) * (1 + X ^ 2) := by
          rw [two_eq_zero_poly_lin, zero_mul, add_zero]
    · refine ⟨1, ?_⟩
      rw [crtReconstructPoly_def, geomSumPoly_def]
      simp only [Fin.mk_one, example3ModTauSol2, example3ModGeomSol, example3Sol2,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, zero_mul, pow_zero]
      calc (X : (ZMod 2)[X]) ^ 2 * (1 + X ^ (1 * 3) + X ^ (2 * 3)) +
            X ^ 3 * (1 + X ^ (1 * 3) + X ^ (2 * 3) + 1) - (1 + X ^ 2 + X ^ 5 + X ^ 6 + X ^ 8)
          = (1 + X ^ 9) * 1 + 2 * (-1 + X ^ 3) := by ring
        _ = (1 + X ^ 9) * 1 := by
          rw [two_eq_zero_poly_lin, zero_mul, add_zero]

end Papers.arxiv_2209_05640

end
