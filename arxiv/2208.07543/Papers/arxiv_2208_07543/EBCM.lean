module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Zoltán Kiss, Péter L. Simon, "On
   parameter identifiability in network-based epidemic models", arXiv:2208.07543,
   https://arxiv.org/abs/2208.07543. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2208_07543.Defs
public import Papers.arxiv_2208_07543.PairwiseSIR
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Identifiability in the Edge-Based Compartmental Model

Formalizes Section 5 of Kiss and Simon (`arXiv:2208.07543`): the edge-based compartmental model
(EBCM) $\dot{\theta} = f(\theta)$, specialization to the Poisson degree probability generating
function $\psi(x) = \exp(n(x - 1))$, linearization around $\theta = 1$ yielding
$\lambda_L^{\mathrm{EBCM}} = \tau(n - 1) - \gamma$, the implicit final epidemic size relation
$\tau n \phi_S(0) s_\infty - (\tau + \gamma)\ln s_\infty - \tau n = 0$, linear solvability for
$(\tau, \gamma)$, reduction to $f_{\mathrm{EBCM}}(n) = (n - 1)/(n - q)$ with
$q = \ln s_\infty / (s_\infty - 1) > 1$, strict monotonicity and asymptotic convergence to $1$,
and weak unidentifiability of $n$.

## Main declarations

- `Papers.arxiv_2208_07543.ebcmField`: right-hand side $f(\theta)$ of the EBCM differential
  equation.
- `Papers.arxiv_2208_07543.poissonPgf`,
  `Papers.arxiv_2208_07543.deriv_ebcmField_one`,
  `Papers.arxiv_2208_07543.deriv_ebcmField_poissonPgf_one`: general and Poisson degree generating
  function linearization at $\theta = 1$.
- `Papers.arxiv_2208_07543.ebcmThetaEq`,
  `Papers.arxiv_2208_07543.ebcmField_eq_zero_iff_ebcmThetaEq`,
  `Papers.arxiv_2208_07543.ebcmFinalSizeRel_iff`: steady-state and final epidemic size equation
  in $\theta_\infty$ and $s_\infty$.
- `Papers.arxiv_2208_07543.ebcmSystem`,
  `Papers.arxiv_2208_07543.ebcmSystem_iff_affineLinearSystem`,
  `Papers.arxiv_2208_07543.ebcmSystem_iff_unique_tau_gamma`: linear identifiability of
  $(\tau, \gamma)$ for fixed $n$.
- `Papers.arxiv_2208_07543.ebcmQ`, `Papers.arxiv_2208_07543.one_lt_ebcmQ`,
  `Papers.arxiv_2208_07543.ebcmF`, `Papers.arxiv_2208_07543.strictAntiOn_ebcmF`,
  `Papers.arxiv_2208_07543.tendsto_ebcmF_atTop`,
  `Papers.arxiv_2208_07543.range_ebcmF`: reduced function $f_{\mathrm{EBCM}}(n) = (n-1)/(n-q)$
  and its range $(1, \infty)$ on $(q, \infty)$.
- `Papers.arxiv_2208_07543.ebcm_weaklyUnidentifiable_asymptotic`,
  `Papers.arxiv_2208_07543.ebcm_weaklyUnidentifiable_at`: infinite Lebesgue measure of
  $\varepsilon$-sublevel sets proving weak unidentifiability.

## Source correspondence

- `param_unindent_cikk_arxiv.tex`, Section 5, Eqs. (16)–(21).

## Formalization Notes

- While `param_unindent_cikk_arxiv.tex:377` mentions initial condition $\phi_S(0) = 1 - \varepsilon$
  and Eqs. (18), (19), and (21) (`param_unindent_cikk_arxiv.tex:389,395,402`) write $\psi_S(0)$ for
  $\phi_S(0)$, the DFE linearization Eq. (17) (`param_unindent_cikk_arxiv.tex:382`), the
  identification with the $\kappa = 1$ pairwise model (`param_unindent_cikk_arxiv.tex:367`), and
  the reduction to $q = \ln s_\infty / (s_\infty - 1) > 1$ and $f(n) = (n - 1)/(n - q)$
  (`param_unindent_cikk_arxiv.tex:424-429`) use the disease-free initial limit $\phi_S(0) = 1$.
  General definitions (`ebcmField`, `ebcmThetaEq`, `ebcmFinalSizeRel`, `ebcmTauFs`) retain
  arbitrary `φS0`, while `ebcmSystem` and the reduction to `ebcmF` specialize to `φS0 = 1` on the
  epidemic domain $s_\infty \in (0, 1)$ and $n > q$.
-/

public section

namespace Papers.arxiv_2208_07543

open Filter MeasureTheory Set Topology

section EbcmOdeAndFinalSize

/-- Right-hand side `f(θ)` of the edge-based compartmental model. -/
@[expose] noncomputable def ebcmField (τ γ : ℝ) (ψ : ℝ → ℝ) (φS0 φR0 θ : ℝ) : ℝ :=
  -τ * θ + τ * φS0 * (deriv ψ θ / deriv ψ 1) + γ * (1 - θ) + τ * φR0

theorem ebcmField_def (τ γ : ℝ) (ψ : ℝ → ℝ) (φS0 φR0 θ : ℝ) :
    ebcmField τ γ ψ φS0 φR0 θ =
      -τ * θ + τ * φS0 * (deriv ψ θ / deriv ψ 1) + γ * (1 - θ) + τ * φR0 := rfl

/-- Probability generating function `ψ(x) = exp(n * (x - 1))` of a Poisson degree distribution
with mean `n`. -/
@[expose] noncomputable def poissonPgf (n x : ℝ) : ℝ :=
  Real.exp (n * (x - 1))

theorem poissonPgf_def (n x : ℝ) :
    poissonPgf n x = Real.exp (n * (x - 1)) := rfl

/-- Derivative of `poissonPgf n` at any `x : ℝ`. -/
theorem deriv_poissonPgf (n x : ℝ) :
    deriv (poissonPgf n) x = n * Real.exp (n * (x - 1)) := by
  have hd : HasDerivAt (poissonPgf n) (Real.exp (n * (x - 1)) * (n * 1)) x := by
    rw [show poissonPgf n = fun y ↦ Real.exp (n * (y - 1)) from funext (poissonPgf_def n)]
    exact ((hasDerivAt_id x).sub_const 1 |>.const_mul n).exp
  rw [hd.deriv]
  ring

/-- Derivative of `poissonPgf n` at `x = 1` equals `n`. -/
@[simp]
theorem deriv_poissonPgf_one (n : ℝ) :
    deriv (poissonPgf n) 1 = n := by
  rw [deriv_poissonPgf]
  simp

/-- Linearization of `ebcmField` at `θ = 1` for a degree generating function `ψ` whose derivative
is differentiable at `1`, yielding `τ * φS0 * (ψ''(1) / ψ'(1)) - τ - γ`. -/
theorem deriv_ebcmField_one {τ γ φS0 φR0 d2 : ℝ} {ψ : ℝ → ℝ}
    (hψ'' : HasDerivAt (deriv ψ) d2 1) :
    deriv (ebcmField τ γ ψ φS0 φR0) 1 = τ * φS0 * (d2 / deriv ψ 1) - τ - γ := by
  have hfun : ebcmField τ γ ψ φS0 φR0 =
      fun θ ↦ -τ * θ + τ * φS0 * (deriv ψ θ / deriv ψ 1) + γ * (1 - θ) + τ * φR0 :=
    funext (ebcmField_def τ γ ψ φS0 φR0)
  rw [hfun]
  have hd_term : HasDerivAt (fun θ ↦ τ * φS0 * (deriv ψ θ / deriv ψ 1))
      (τ * φS0 * (d2 / deriv ψ 1)) 1 :=
    (hψ''.div_const (deriv ψ 1)).const_mul (τ * φS0)
  have hd : HasDerivAt
      (fun θ ↦ -τ * θ + τ * φS0 * (deriv ψ θ / deriv ψ 1) + γ * (1 - θ) + τ * φR0)
      (-τ * 1 + τ * φS0 * (d2 / deriv ψ 1) + γ * (0 - 1) + 0) 1 :=
    ((((hasDerivAt_id (1 : ℝ)).const_mul (-τ)).add hd_term).add
      (((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 1)).const_mul γ)).add
      (hasDerivAt_const 1 (τ * φR0))
  rw [hd.deriv]
  ring

/-- Derivative of `ebcmField τ γ (poissonPgf n) φS0 φR0` at `θ = 1` for `n ≠ 0`. -/
theorem deriv_ebcmField_poissonPgf_one {τ γ n φS0 φR0 : ℝ} (hn : n ≠ 0) :
    deriv (ebcmField τ γ (poissonPgf n) φS0 φR0) 1 = τ * φS0 * n - τ - γ := by
  have hfun : ebcmField τ γ (poissonPgf n) φS0 φR0 =
      fun θ ↦ -τ * θ + τ * φS0 * Real.exp (n * (θ - 1)) + γ * (1 - θ) + τ * φR0 := by
    ext θ
    rw [ebcmField_def, deriv_poissonPgf, deriv_poissonPgf_one, mul_div_cancel_left₀ _ hn]
  rw [hfun]
  have hd : HasDerivAt
      (fun θ ↦ -τ * θ + τ * φS0 * Real.exp (n * (θ - 1)) + γ * (1 - θ) + τ * φR0)
      (-τ * 1 + τ * φS0 * (Real.exp (n * ((1 : ℝ) - 1)) * (n * 1)) + γ * (0 - 1) + 0) 1 := by
    refine (((((hasDerivAt_id (1 : ℝ)).const_mul (-τ)).add
      ((((hasDerivAt_id (1 : ℝ)).sub_const 1 |>.const_mul n).exp).const_mul (τ * φS0)))).add
      (((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 1)).const_mul γ)).add
      (hasDerivAt_const 1 (τ * φR0))
  rw [hd.deriv]
  simp
  ring

/-- At the disease-free initial limit `φS0 = 1` (`n ≠ 0`), the linearization of `ebcmField` at
`θ = 1` yields `λ_L^{EBCM} = τ * (n - 1) - γ`. -/
theorem deriv_ebcmField_poissonPgf_one_dfe {τ γ n φR0 : ℝ} (hn : n ≠ 0) :
    deriv (ebcmField τ γ (poissonPgf n) 1 φR0) 1 = τ * (n - 1) - γ := by
  rw [deriv_ebcmField_poissonPgf_one hn]
  ring

/-- Steady-state final-size equation `(τ + γ) * θ_inf - γ - τ * φS0 * exp(n * (θ_inf - 1)) = 0`
for `θ_inf`. -/
@[expose] def ebcmThetaEq (τ γ n φS0 θ_inf : ℝ) : Prop :=
  (τ + γ) * θ_inf - γ - τ * φS0 * Real.exp (n * (θ_inf - 1)) = 0

theorem ebcmThetaEq_def (τ γ n φS0 θ_inf : ℝ) :
    ebcmThetaEq τ γ n φS0 θ_inf ↔
      (τ + γ) * θ_inf - γ - τ * φS0 * Real.exp (n * (θ_inf - 1)) = 0 :=
  Iff.rfl

/-- For the Poisson PGF with `n ≠ 0` and `φR0 = 0`, vanishing of `ebcmField` at `θ_inf` is
equivalent to `ebcmThetaEq`. -/
theorem ebcmField_eq_zero_iff_ebcmThetaEq {τ γ n φS0 θ_inf : ℝ} (hn : n ≠ 0) :
    ebcmField τ γ (poissonPgf n) φS0 0 θ_inf = 0 ↔ ebcmThetaEq τ γ n φS0 θ_inf := by
  rw [ebcmField_def, ebcmThetaEq_def, deriv_poissonPgf, deriv_poissonPgf_one,
    mul_div_cancel_left₀ _ hn]
  constructor <;> intro h <;> linarith

/-- Final epidemic size equation `τ * n * φS0 * s_inf - (τ + γ) * log s_inf - τ * n = 0` in
terms of `s_inf = exp(n * (θ_inf - 1))`. -/
@[expose] def ebcmFinalSizeRel (τ γ n φS0 s_inf : ℝ) : Prop :=
  τ * n * φS0 * s_inf - (τ + γ) * Real.log s_inf - τ * n = 0

theorem ebcmFinalSizeRel_def (τ γ n φS0 s_inf : ℝ) :
    ebcmFinalSizeRel τ γ n φS0 s_inf ↔
      τ * n * φS0 * s_inf - (τ + γ) * Real.log s_inf - τ * n = 0 :=
  Iff.rfl

/-- Substituting `s_inf = exp(n * (θ_inf - 1))` (`θ_inf = 1 + log s_inf / n`, `n ≠ 0`,
`s_inf > 0`) transforms `ebcmThetaEq` into `ebcmFinalSizeRel`. -/
theorem ebcmFinalSizeRel_iff {τ γ n φS0 s_inf : ℝ} (hn : n ≠ 0) (hs0 : 0 < s_inf) :
    ebcmThetaEq τ γ n φS0 (1 + Real.log s_inf / n) ↔ ebcmFinalSizeRel τ γ n φS0 s_inf := by
  rw [ebcmThetaEq_def, ebcmFinalSizeRel_def]
  have hexp : Real.exp (n * (1 + Real.log s_inf / n - 1)) = s_inf := by
    have harg : n * (1 + Real.log s_inf / n - 1) = Real.log s_inf := by
      field_simp [hn]
      ring
    rw [harg, Real.exp_log hs0]
  rw [hexp]
  constructor
  · intro h
    have hmul := congrArg (-n * ·) h
    simp only [mul_zero] at hmul
    field_simp [hn] at hmul
    linarith
  · intro h
    have hdiv : ((τ + γ) * (1 + Real.log s_inf / n) - γ - τ * φS0 * s_inf) * (-n) = 0 := by
      field_simp [hn]
      linarith
    exact (mul_eq_zero.mp hdiv).resolve_right (neg_ne_zero.mpr hn)

end EbcmOdeAndFinalSize

section EbcmIdentifiability

/-- Leading-eigenvalue curve `τ = (lam + γ) / (n - 1)` for the EBCM. -/
@[expose] noncomputable def ebcmTauEig (lam γ n : ℝ) : ℝ :=
  (lam + γ) / (n - 1)

theorem ebcmTauEig_def (lam γ n : ℝ) :
    ebcmTauEig lam γ n = (lam + γ) / (n - 1) := rfl

/-- Final-size curve `τ = γ * log s_inf / (n * φS0 * s_inf - log s_inf - n)` for the EBCM. -/
@[expose] noncomputable def ebcmTauFs (γ s_inf φS0 n : ℝ) : ℝ :=
  γ * Real.log s_inf / (n * φS0 * s_inf - Real.log s_inf - n)

theorem ebcmTauFs_def (γ s_inf φS0 n : ℝ) :
    ebcmTauFs γ s_inf φS0 n = γ * Real.log s_inf / (n * φS0 * s_inf - Real.log s_inf - n) := rfl

/-- At `φS0 = 1`, the EBCM final-size curve coincides identically with the `κ = 1` pairwise
final-size curve (`pairwiseKappaOneTauFs`). -/
theorem ebcmTauFs_one_eq_pairwiseKappaOne (γ s_inf n : ℝ) :
    ebcmTauFs γ s_inf 1 n = pairwiseKappaOneTauFs γ s_inf n := by
  rw [ebcmTauFs_def, pairwiseKappaOneTauFs_def]
  ring

/-- Coupled eigenvalue and final-size system for the EBCM at `φS0 = 1`. -/
@[expose] def ebcmSystem (lam s_inf τ γ n : ℝ) : Prop :=
  τ * (n - 1) - γ = lam ∧ τ * n * s_inf - (τ + γ) * Real.log s_inf - τ * n = 0

theorem ebcmSystem_def (lam s_inf τ γ n : ℝ) :
    ebcmSystem lam s_inf τ γ n ↔
      τ * (n - 1) - γ = lam ∧ τ * n * s_inf - (τ + γ) * Real.log s_inf - τ * n = 0 :=
  Iff.rfl

/-- Determinant `n * (s_inf - 1 - log s_inf)` of the linear `(τ, γ)` system in `ebcmSystem`
is strictly positive for `n > 0` and `s_inf ∈ (0, 1)`. -/
theorem ebcmDet_pos {s_inf n : ℝ} (hs0 : 0 < s_inf) (hs1 : s_inf < 1) (hn : 0 < n) :
    0 < n * (s_inf - 1 - Real.log s_inf) := by
  have hlog : Real.log s_inf < s_inf - 1 :=
    Real.log_lt_sub_one_of_pos hs0 (ne_of_lt hs1)
  exact mul_pos hn (by linarith)

/-- When `n > 0` and `s_inf ∈ (0, 1)`, `ebcmSystem` uniquely determines `(τ, γ)`. -/
theorem ebcmSystem_iff_unique_tau_gamma {lam s_inf n τ γ : ℝ}
    (hs0 : 0 < s_inf) (hs1 : s_inf < 1) (hn : 0 < n) :
    ebcmSystem lam s_inf τ γ n ↔
      τ = -lam * Real.log s_inf / (n * (s_inf - 1 - Real.log s_inf)) ∧
      γ = -lam * (n * (s_inf - 1) - Real.log s_inf) / (n * (s_inf - 1 - Real.log s_inf)) := by
  have hn_ne : n ≠ 0 := ne_of_gt hn
  have hfac_ne : s_inf - 1 - Real.log s_inf ≠ 0 := by
    have hlog := Real.log_lt_sub_one_of_pos hs0 (ne_of_lt hs1)
    linarith
  have hdet : n * (s_inf - 1 - Real.log s_inf) ≠ 0 :=
    ne_of_gt (ebcmDet_pos hs0 hs1 hn)
  rw [ebcmSystem_def]
  constructor
  · rintro ⟨h1, h2⟩
    have hτ_eq : τ * (n * (s_inf - 1 - Real.log s_inf)) = -lam * Real.log s_inf := by
      calc
        τ * (n * (s_inf - 1 - Real.log s_inf))
            = (τ * n * s_inf - (τ + γ) * Real.log s_inf - τ * n) -
              (τ * (n - 1) - γ - lam) * Real.log s_inf - lam * Real.log s_inf := by ring
        _ = -lam * Real.log s_inf := by rw [h2, h1]; ring
    have hτ := eq_div_of_mul_eq hdet hτ_eq
    have hγ_eq : γ * (n * (s_inf - 1 - Real.log s_inf)) =
        -lam * (n * (s_inf - 1) - Real.log s_inf) := by
      calc
        γ * (n * (s_inf - 1 - Real.log s_inf))
            = (n - 1) * (τ * n * s_inf - (τ + γ) * Real.log s_inf - τ * n) -
              (n * (s_inf - 1) - Real.log s_inf) * (τ * (n - 1) - γ - lam) -
              lam * (n * (s_inf - 1) - Real.log s_inf) := by ring
        _ = -lam * (n * (s_inf - 1) - Real.log s_inf) := by rw [h2, h1]; ring
    exact ⟨hτ, eq_div_of_mul_eq hdet hγ_eq⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · field_simp [hn_ne, hfac_ne]
      ring
    · field_simp [hn_ne, hfac_ne]
      ring

/-- Parameter `q = log s_inf / (s_inf - 1)` in the EBCM curve reduction. -/
@[expose] noncomputable def ebcmQ (s_inf : ℝ) : ℝ :=
  Real.log s_inf / (s_inf - 1)

theorem ebcmQ_def (s_inf : ℝ) :
    ebcmQ s_inf = Real.log s_inf / (s_inf - 1) := rfl

/-- For `s_inf ∈ (0, 1)`, `q = log s_inf / (s_inf - 1) > 1`. -/
theorem one_lt_ebcmQ {s_inf : ℝ} (hs0 : 0 < s_inf) (hs1 : s_inf < 1) :
    1 < ebcmQ s_inf := by
  have hs1_neg : s_inf - 1 < 0 := sub_neg.mpr hs1
  have hlog : Real.log s_inf < s_inf - 1 :=
    Real.log_lt_sub_one_of_pos hs0 (ne_of_lt hs1)
  rw [ebcmQ_def, one_lt_div_of_neg hs1_neg]
  exact hlog

/-- For `s_inf < 1` and `n > ebcmQ s_inf`, `ebcmSystem` is an instance of the general
affine-in-`τ` linear system `affineLinearSystem` with `l(n) = n - 1` and
`A(n) = log s_inf / (n * s_inf - log s_inf - n)`. -/
theorem ebcmSystem_iff_affineLinearSystem {lam s_inf τ γ n : ℝ}
    (hs1 : s_inf < 1) (hn : ebcmQ s_inf < n) :
    ebcmSystem lam s_inf τ γ n ↔
      affineLinearSystem (fun m ↦ m - 1)
        (fun m ↦ Real.log s_inf / (m * s_inf - Real.log s_inf - m)) lam n τ γ := by
  have hnq : n - ebcmQ s_inf ≠ 0 := by linarith
  have hs1_ne : s_inf - 1 ≠ 0 := by linarith
  have hden : n * s_inf - Real.log s_inf - n = (s_inf - 1) * (n - ebcmQ s_inf) := by
    rw [ebcmQ_def]
    field_simp [hs1_ne]
    ring
  have hden_ne : n * s_inf - Real.log s_inf - n ≠ 0 := by
    rw [hden]
    exact mul_ne_zero hs1_ne hnq
  rw [ebcmSystem_def, affineLinearSystem_def]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [sub_eq_zero]
    field_simp [hden_ne]
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [sub_eq_zero] at h2
    have hmul := congrArg ((n * s_inf - Real.log s_inf - n) * ·) h2
    field_simp [hden_ne] at hmul
    linarith

/-- Reduced single-variable function `f(n) = (n - 1) / (n - q)` for the EBCM. -/
@[expose] noncomputable def ebcmF (s_inf n : ℝ) : ℝ :=
  (n - 1) / (n - ebcmQ s_inf)

theorem ebcmF_def (s_inf n : ℝ) :
    ebcmF s_inf n = (n - 1) / (n - ebcmQ s_inf) := rfl

/-- Decomposition `ebcmF s_inf n = 1 + (q - 1) / (n - q)` for `n ≠ q`. -/
theorem ebcmF_eq_one_add {s_inf n : ℝ} (hnq : n - ebcmQ s_inf ≠ 0) :
    ebcmF s_inf n = 1 + (ebcmQ s_inf - 1) / (n - ebcmQ s_inf) := by
  rw [ebcmF_def]
  field_simp [hnq]
  ring

/-- Eliminating `τ` between `ebcmTauEig` and `ebcmTauFs` at `φS0 = 1` reduces the system to
`lam + γ = γ * q * f(n)` for `s_inf ∈ (0, 1)` and `n > q`. -/
theorem ebcmTauEig_eq_ebcmTauFs_iff {lam γ s_inf n : ℝ}
    (hs0 : 0 < s_inf) (hs1 : s_inf < 1) (hn : ebcmQ s_inf < n) :
    ebcmTauEig lam γ n = ebcmTauFs γ s_inf 1 n ↔
      lam + γ = γ * ebcmQ s_inf * ebcmF s_inf n := by
  have hq : 1 < ebcmQ s_inf := one_lt_ebcmQ hs0 hs1
  have hn1 : n - 1 ≠ 0 := by linarith
  have hnq : n - ebcmQ s_inf ≠ 0 := by linarith
  have hs1_ne : s_inf - 1 ≠ 0 := by linarith
  have hden : n * 1 * s_inf - Real.log s_inf - n = (s_inf - 1) * (n - ebcmQ s_inf) := by
    rw [ebcmQ_def]
    field_simp [hs1_ne]
    ring
  have hden_ne : n * 1 * s_inf - Real.log s_inf - n ≠ 0 := by
    rw [hden]
    exact mul_ne_zero hs1_ne hnq
  have hden2 : (s_inf - 1) * n - Real.log s_inf ≠ 0 := by
    have hEq : (s_inf - 1) * n - Real.log s_inf = (s_inf - 1) * (n - ebcmQ s_inf) := by
      rw [ebcmQ_def]
      field_simp [hs1_ne]
    rw [hEq]
    exact mul_ne_zero hs1_ne hnq
  rw [ebcmTauEig_def, ebcmTauFs_def, ebcmF_def]
  rw [div_eq_div_iff hn1 hden_ne, hden]
  constructor
  · intro h
    rw [ebcmQ_def]
    field_simp [hs1_ne, hnq, hden2]
    rw [ebcmQ_def] at h
    field_simp [hs1_ne, hden2] at h
    linarith
  · intro h
    rw [ebcmQ_def] at h ⊢
    field_simp [hs1_ne, hnq, hden2] at h ⊢
    linarith

/-- For `s_inf ∈ (0, 1)` and `n > q`, `ebcmF s_inf n > 1`. -/
theorem one_lt_ebcmF {s_inf n : ℝ} (hs0 : 0 < s_inf) (hs1 : s_inf < 1) (hn : ebcmQ s_inf < n) :
    1 < ebcmF s_inf n := by
  have hq : 1 < ebcmQ s_inf := one_lt_ebcmQ hs0 hs1
  have hnq : 0 < n - ebcmQ s_inf := sub_pos.mpr hn
  rw [ebcmF_eq_one_add (ne_of_gt hnq)]
  linarith [div_pos (sub_pos.mpr hq) hnq]

/-- Intended-domain non-vacuity: for any `γ > 0`, `s_inf ∈ (0, 1)`, and `n > ebcmQ s_inf`, there
exist `τ > 0` and `lam > 0` solving `ebcmSystem lam s_inf τ γ n`. -/
theorem ebcm_exists_positive_solution {γ s_inf n : ℝ}
    (hγ : 0 < γ) (hs0 : 0 < s_inf) (hs1 : s_inf < 1) (hn : ebcmQ s_inf < n) :
    let τ := ebcmTauFs γ s_inf 1 n
    let lam := τ * (n - 1) - γ
    0 < τ ∧ 0 < lam ∧ ebcmSystem lam s_inf τ γ n := by
  intro τ lam
  have hq : 1 < ebcmQ s_inf := one_lt_ebcmQ hs0 hs1
  have hnq : 0 < n - ebcmQ s_inf := sub_pos.mpr hn
  have hs1_neg : s_inf - 1 < 0 := sub_neg.mpr hs1
  have hlog_neg : Real.log s_inf < 0 := Real.log_neg hs0 hs1
  have hden : n * 1 * s_inf - Real.log s_inf - n = (s_inf - 1) * (n - ebcmQ s_inf) := by
    rw [ebcmQ_def]
    field_simp [ne_of_lt hs1_neg]
    ring
  have hden_neg : n * 1 * s_inf - Real.log s_inf - n < 0 := by
    rw [hden]
    exact mul_neg_of_neg_of_pos hs1_neg hnq
  have hτ_pos : 0 < τ := by
    dsimp [τ]
    rw [ebcmTauFs_def]
    exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hγ hlog_neg) hden_neg
  have hlam_eq : lam = γ * (ebcmQ s_inf * ebcmF s_inf n - 1) := by
    have hτ_eq : ebcmTauEig lam γ n = ebcmTauFs γ s_inf 1 n := by
      rw [ebcmTauEig_def]
      dsimp [lam, τ]
      have hn1 : n - 1 ≠ 0 := by linarith
      field_simp [hn1]
      ring
    have hred := (ebcmTauEig_eq_ebcmTauFs_iff hs0 hs1 hn).mp hτ_eq
    linarith
  have hqf : 1 < ebcmQ s_inf * ebcmF s_inf n :=
    one_lt_mul_of_lt_of_le hq (one_lt_ebcmF hs0 hs1 hn).le
  have hlam_pos : 0 < lam := by
    rw [hlam_eq]
    exact mul_pos hγ (sub_pos.mpr hqf)
  refine ⟨hτ_pos, hlam_pos, ?_⟩
  rw [ebcmSystem_def]
  refine ⟨rfl, ?_⟩
  dsimp [τ]
  rw [ebcmTauFs_def]
  have hden_ne : n * s_inf - Real.log s_inf - n ≠ 0 := by
    simpa [mul_one] using ne_of_lt hden_neg
  field_simp [hden_ne]
  ring

/-- `ebcmF s_inf` is strictly decreasing on `(q, ∞)` for `s_inf ∈ (0, 1)`. -/
theorem strictAntiOn_ebcmF {s_inf : ℝ} (hs0 : 0 < s_inf) (hs1 : s_inf < 1) :
    StrictAntiOn (ebcmF s_inf) (Ioi (ebcmQ s_inf)) := by
  have hq : 0 < ebcmQ s_inf - 1 := sub_pos.mpr (one_lt_ebcmQ hs0 hs1)
  intro n₁ hn₁ n₂ hn₂ hlt
  have h1 : 0 < n₁ - ebcmQ s_inf := sub_pos.mpr (mem_Ioi.mp hn₁)
  have h2 : 0 < n₂ - ebcmQ s_inf := sub_pos.mpr (mem_Ioi.mp hn₂)
  rw [ebcmF_eq_one_add (ne_of_gt h1), ebcmF_eq_one_add (ne_of_gt h2)]
  gcongr

/-- `lim_{n → ∞} ebcmF s_inf n = 1` for `s_inf ∈ (0, 1)`. -/
theorem tendsto_ebcmF_atTop {s_inf : ℝ} :
    Tendsto (ebcmF s_inf) atTop (nhds 1) := by
  have hsub : Tendsto (fun n : ℝ ↦ n - ebcmQ s_inf) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-ebcmQ s_inf) tendsto_id
  have hdiv : Tendsto (fun n : ℝ ↦ (ebcmQ s_inf - 1) / (n - ebcmQ s_inf)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsub
  have hlim : Tendsto (fun n : ℝ ↦ 1 + (ebcmQ s_inf - 1) / (n - ebcmQ s_inf)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add hdiv
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (ebcmQ s_inf)] with n hn
  exact (ebcmF_eq_one_add (ne_of_gt (sub_pos.mpr hn))).symm

/-- For `s_inf ∈ (0, 1)`, the image of `(q, ∞)` under `ebcmF s_inf` is `(1, ∞)`. -/
theorem range_ebcmF {s_inf : ℝ} (hs0 : 0 < s_inf) (hs1 : s_inf < 1) :
    Set.range (fun n : Ioi (ebcmQ s_inf) ↦ ebcmF s_inf n) = Ioi 1 := by
  ext y
  simp only [mem_range, Subtype.exists, mem_Ioi]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact one_lt_ebcmF hs0 hs1 hn
  · intro hy
    have hq : 0 < ebcmQ s_inf - 1 := sub_pos.mpr (one_lt_ebcmQ hs0 hs1)
    have hq_ne : ebcmQ s_inf - 1 ≠ 0 := ne_of_gt hq
    have hy1 : 0 < y - 1 := sub_pos.mpr hy
    refine ⟨ebcmQ s_inf + (ebcmQ s_inf - 1) / (y - 1), ?_, ?_⟩
    · linarith [div_pos hq hy1]
    · have hnq : (ebcmQ s_inf + (ebcmQ s_inf - 1) / (y - 1)) - ebcmQ s_inf ≠ 0 := by
        rw [add_sub_cancel_left]
        exact ne_of_gt (div_pos hq hy1)
      rw [ebcmF_eq_one_add hnq, add_sub_cancel_left]
      field_simp [ne_of_gt hy1, hq_ne]
      ring

/-- Asymptotic weak unidentifiability in the EBCM: for every `s_inf ∈ (0, 1)` and every `ε > 0`,
the set `{n > q | |ebcmF s_inf n - 1| < ε}` has infinite Lebesgue measure (`⊤`). -/
theorem ebcm_weaklyUnidentifiable_asymptotic {s_inf ε : ℝ} (hε : 0 < ε) :
    volume {n ∈ Ioi (ebcmQ s_inf) | |ebcmF s_inf n - 1| < ε} = ⊤ :=
  volume_sublevel_tendsto_eq_top tendsto_ebcmF_atTop (ebcmQ s_inf) hε

/-- Formulation of EBCM asymptotic weak unidentifiability via `WeaklyUnidentifiableOn`. -/
theorem ebcm_weaklyUnidentifiableOn_asymptotic (s_inf : ℝ) :
    WeaklyUnidentifiableOn volume (Ioi (ebcmQ s_inf)) (fun n ↦ ebcmF s_inf n - 1) := by
  rw [weaklyUnidentifiableOn_def]
  intro _ hε
  simpa [Real.norm_eq_abs] using ebcm_weaklyUnidentifiable_asymptotic hε

/-- Weak unidentifiability around a reference degree `nStar > q` in the EBCM: for every
`ε ≥ ebcmF s_inf nStar - 1`, `{n > q | |ebcmF s_inf n - ebcmF s_inf nStar| < ε}` contains
`(nStar, ∞)` and has infinite Lebesgue measure (`⊤`). -/
theorem ebcm_weaklyUnidentifiable_at {s_inf nStar ε : ℝ}
    (hs0 : 0 < s_inf) (hs1 : s_inf < 1) (hnStar : ebcmQ s_inf < nStar)
    (hε : ebcmF s_inf nStar - 1 ≤ ε) :
    volume {n ∈ Ioi (ebcmQ s_inf) | |ebcmF s_inf n - ebcmF s_inf nStar| < ε} = ⊤ :=
  volume_sublevel_strictAnti_eq_top (strictAntiOn_ebcmF hs0 hs1) tendsto_ebcmF_atTop hnStar hε

/-- Formulation of EBCM weak unidentifiability around `nStar` via `WeaklyUnidentifiableAt`. -/
theorem ebcm_weaklyUnidentifiableAt {s_inf nStar ε : ℝ}
    (hs0 : 0 < s_inf) (hs1 : s_inf < 1) (hnStar : ebcmQ s_inf < nStar)
    (hε : ebcmF s_inf nStar - 1 ≤ ε) :
    WeaklyUnidentifiableAt volume (Ioi (ebcmQ s_inf)) (ebcmF s_inf) nStar ε := by
  simpa [weaklyUnidentifiableAt_def, Real.norm_eq_abs] using
    ebcm_weaklyUnidentifiable_at hs0 hs1 hnStar hε

end EbcmIdentifiability

end Papers.arxiv_2208_07543
