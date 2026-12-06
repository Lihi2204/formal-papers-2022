module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Buhmann, Janin Jäger, Yuan Xu,
   "$$\ell ^1$$-summability and Fourier series of B-splines with respect to their knots",
   arXiv:2208.02167 (arXiv:2208.02167v1), https://arxiv.org/abs/2208.02167, DOI:
   https://doi.org/10.1007/s00209-024-03440-9. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_02167.GegenbauerDerivatives
public import Papers.arxiv_2208_02167.PeanoBSpline
public import Papers.arxiv_2208_02167.TorusFourier

import PaperLib.Analysis.Calculus.HermiteGenocchi.Regularity
import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerGenerating
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Torus B-Splines, Poisson Divided Differences, and Section 2 Identities

This module defines the torus B-spline function `torusBSpline`
($\theta \mapsto M_{d-1}(u \mid \cos\theta_1, \ldots, \cos\theta_d)$) and the one-dimensional
Poisson kernel `poissonKernel1D` ($P_r(t) = (1 - 2rt + r^2)^{-1}$), proves
Proposition 2.5 (the divided-difference and Peano B-spline integral formulas for $P_r$), and
derives Lemma 2.3 (the Peano integral and Hermite--Genocchi representations of the $\ell^1$-shell
sums $E_n$), the divided-difference representation of the $\ell^1$-Dirichlet kernel $D_{n,d}$,
and the sphere-cardinality evaluation $N_d(n) = h_{n,d}(1) / (d - 1)!$ together with its
Pochhammer expansion.

## Main declarations

* `torusBSpline`, `torusBSpline_succ`,
  `torusBSpline_nonneg`, `torusBSpline_comp_perm`,
  `torusBSpline_comp_neg`, `measurable_torusBSpline`,
  `intervalIntegral_torusBSpline_eq_inv_factorial`: torus B-spline and symmetry
  properties.
* `poissonKernel1D`, `dividedDiff_poissonKernel1D`,
  `iteratedDeriv_poissonKernel1D`, `hermiteGenocchi_poissonKernel1D`,
  `integral_poissonKernel_mul_torusBSpline`,
  `poissonProd_eq_integral_torusBSpline`: Proposition 2.5 for $P_r$.
* `eq_of_tsum_mul_pow_eq`: coefficient uniqueness for real power series on $(0, R)$.
* `l1ShellSum_eq_integral_hPoly_mul_torusBSpline`,
  `l1ShellSum_eq_hermiteGenocchi_HPoly`,
  `l1ShellSum_zero_eq_hermiteGenocchi_GPoly`,
  `l1ShellSum_eq_dividedDiff_HPoly`,
  `l1DirichletKernel_eq_hermiteGenocchi_GPoly`,
  `l1DirichletKernel_eq_dividedDiff_GPoly`,
  `l1SphereCard_eq_eval_hPoly_one_div_factorial`,
  `l1SphereCard_eq_sum_pochhammer`,
  `torusBSpline_zero_eq_zero`,
  `coalescing_knots_peano_integral_counterexample`: Lemma 2.3, $D_{n,d}$ representation, $N_d(n)$,
  and coalescing-knot witness.

## Source correspondence

* `main.tex` (`arXiv:2208.02167v1`, Section 2,
  lines 305–315 and 375–497):
  - Dirichlet kernel divided difference (line 308):
    `l1DirichletKernel_eq_hermiteGenocchi_GPoly`,
    `l1DirichletKernel_eq_dividedDiff_GPoly`.
  - Lemma 2.3 (Eq. (2.4), lines 375–392):
    `l1ShellSum_eq_integral_hPoly_mul_torusBSpline`,
    `l1ShellSum_eq_hermiteGenocchi_HPoly`,
    `l1ShellSum_zero_eq_hermiteGenocchi_GPoly`,
    `l1ShellSum_eq_dividedDiff_HPoly`.
  - $N_d(n) = E_n(0) = h_{n,d}(1) / (d - 1)!$ (line 426):
    `l1SphereCard_eq_eval_hPoly_one_div_factorial`,
    `l1SphereCard_eq_sum_pochhammer`.
  - Proposition 2.5 (Eqs. (2.9) and (2.10), lines 468–497):
    `poissonKernel1D`, `dividedDiff_poissonKernel1D`,
    `hermiteGenocchi_poissonKernel1D`,
    `integral_poissonKernel_mul_torusBSpline`,
    `poissonProd_eq_integral_torusBSpline`.

## Formalization notes

* For `n = 0`, Eq. (2.5) (`main.tex` lines 382–385) gives `HPoly d 0 = 0` for even `d ≥ 2` and
  `HPoly d 0 = 2 * GPoly d 0` for odd `d ≥ 3`, so `hermiteGenocchi (d - 1) (HPoly d 0).eval`
  evaluates to `0` (even `d`) or `2` (odd `d`) rather than `E_0 = 1`
  (`l1ShellSum_zero_ne_hermiteGenocchi_HPoly_even`,
  `l1ShellSum_zero_ne_hermiteGenocchi_HPoly_odd`). The identity
  `E_n = [cos θ] H_{n,d}` holds for all `n ≥ 1`, while `E_0 = [cos θ] G_{0,d} = 1`, and the Peano
  integral `E_n(θ) = ∫_{-1}^1 h_{n,d}(u) M_{d-1}(u | cos θ) du` holds for all `n ≥ 0` whenever at
  least two cosine knots are distinct.
* When all cosine knots coalesce (for example at `θ = 0 : Torus d`), `torusBSpline d u θ = 0`
  identically as a real-valued function (`torusBSpline_zero_eq_zero`), so the pointwise Peano
  integrals in Lemma 2.3 and Proposition 2.5 evaluate to `0` while `E_n(0) = N_d(n) ≠ 0` and
  `∏ (1 - 2r cos 0 + r^2)⁻¹ ≠ 0` (`coalescing_knots_peano_integral_counterexample`); accordingly,
  pointwise Peano B-spline integrals carry `∃ i j, cosCircle (θ i) ≠ cosCircle (θ j)`, whereas
  the Hermite--Genocchi divided-difference identities hold unconditionally for all `θ : Torus d`.
-/

public section

noncomputable section

open Finset Filter MeasureTheory Polynomial Set
open scoped Nat Topology

namespace Papers.arxiv_2208_02167

/-! ### 1. Torus B-spline function $\theta \mapsto M_{d-1}(u \mid \cos\theta)$ -/

/-- The Peano B-spline of order $d - 1$ evaluated at the cosine knots
$(\cos\theta_1, \ldots, \cos\theta_d)$ for $\theta \in \mathbb{T}^d$ (0 when $d = 0$). -/
@[expose]
def torusBSpline : (d : ℕ) → ℝ → Torus d → ℝ
  | 0, _, _ => 0
  | m + 1, u, θ => peanoBSpline m u (fun i ↦ cosCircle (θ i))

@[simp]
theorem torusBSpline_zero (u : ℝ) (θ : Torus 0) : torusBSpline 0 u θ = 0 := rfl

@[simp]
theorem torusBSpline_succ (m : ℕ) (u : ℝ) (θ : Torus (m + 1)) :
    torusBSpline (m + 1) u θ = peanoBSpline m u (fun i ↦ cosCircle (θ i)) := rfl

/-- Nonnegativity of `torusBSpline`. -/
theorem torusBSpline_nonneg (d : ℕ) (u : ℝ) (θ : Torus d) : 0 ≤ torusBSpline d u θ := by
  cases d with
  | zero => exact le_rfl
  | succ m => exact peanoBSpline_nonneg m u _

/-- `torusBSpline d u θ` vanishes outside `u ∈ [-1, 1]` for `2 ≤ d`. -/
theorem torusBSpline_eq_zero_of_notMem_Icc {d : ℕ} (hd : 2 ≤ d) {u : ℝ}
    (hu : u ∉ Set.Icc (-1 : ℝ) 1) (θ : Torus d) : torusBSpline d u θ = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hdisj : u < -1 ∨ 1 ≤ u := by
    rcases not_and_or.mp hu with h | h
    · exact Or.inl (lt_of_not_ge h)
    · exact Or.inr (lt_of_not_ge h).le
  exact peanoBSpline_eq_zero_of_notMem_Icc (by omega) (fun i ↦ cosCircle_mem_Icc (θ i)) hdisj

/-- `torusBSpline d u θ` vanishes outside `u ∈ (-1, 1)` for `3 ≤ d` when the cosine knots are
pairwise distinct. -/
theorem torusBSpline_eq_zero_of_notMem_Ioo {d : ℕ} (hd : 3 ≤ d) {u : ℝ}
    (hu : u ∉ Set.Ioo (-1 : ℝ) 1) {θ : Torus d}
    (hinj : Function.Injective (fun i ↦ cosCircle (θ i))) : torusBSpline d u θ = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  exact peanoBSpline_eq_zero_of_notMem_Ioo (by omega) (fun i ↦ cosCircle_mem_Icc (θ i)) hinj hu

/-- `torusBSpline d u θ` vanishes whenever `u < -1` or `1 ≤ u` (`2 ≤ d`). -/
theorem torusBSpline_eq_zero_of_lt_or_le {d : ℕ} (hd : 2 ≤ d) {u : ℝ}
    (hu : u < -1 ∨ 1 ≤ u) (θ : Torus d) : torusBSpline d u θ = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  exact peanoBSpline_eq_zero_of_notMem_Icc (by omega) (fun i ↦ cosCircle_mem_Icc (θ i)) hu

/-- Permutation invariance of `torusBSpline d u` under coordinate permutations on `Torus d`. -/
theorem torusBSpline_comp_perm {d : ℕ} (u : ℝ) (θ : Torus d) (σ : Equiv.Perm (Fin d)) :
    torusBSpline d u (θ ∘ σ) = torusBSpline d u θ := by
  cases d with
  | zero => rfl
  | succ m => exact peanoBSpline_comp_equiv m u (fun i ↦ cosCircle (θ i)) σ

/-- Coordinate sign-flip invariance of `torusBSpline d u` on `Torus d`. -/
theorem torusBSpline_comp_neg {d : ℕ} (u : ℝ) (θ : Torus d) (s : Fin d → Bool) :
    torusBSpline d u (fun i ↦ if s i then -θ i else θ i) = torusBSpline d u θ := by
  cases d with
  | zero => rfl
  | succ m =>
    simp only [torusBSpline_succ]
    congr 1; funext i
    cases s i <;> simp [cosCircle_neg]

/-- Joint measurability of `(u, θ) ↦ torusBSpline d u θ`. -/
theorem measurable_torusBSpline (d : ℕ) :
    Measurable (Function.uncurry (torusBSpline d)) := by
  cases d with
  | zero => exact measurable_const
  | succ m =>
    have hcont : Continuous fun p : ℝ × Torus (m + 1) ↦ (p.1, fun i ↦ cosCircle (p.2 i)) :=
      continuous_fst.prodMk (continuous_pi fun i ↦
        continuous_cosCircle.comp ((continuous_apply i).comp continuous_snd))
    exact (measurable_peanoBSpline m).comp hcont.measurable

/-- Integrability of `u ↦ torusBSpline d u θ` on `ℝ` for every `θ : Torus d`. -/
theorem integrable_torusBSpline_left (d : ℕ) (θ : Torus d) :
    Integrable (fun u : ℝ ↦ torusBSpline d u θ) volume := by
  cases d with
  | zero => exact integrable_zero _ _ _
  | succ m => exact integrable_peanoBSpline m (fun i ↦ cosCircle (θ i))

/-- Interval normalization of `torusBSpline d u θ` on `[-1, 1]` when at least two knots differ. -/
theorem intervalIntegral_torusBSpline_eq_inv_factorial {d : ℕ} (hd : 2 ≤ d) {θ : Torus d}
    (hne : ∃ i j, cosCircle (θ i) ≠ cosCircle (θ j)) :
    ∫ u in (-1 : ℝ)..1, torusBSpline d u θ = (((d - 1)! : ℕ) : ℝ)⁻¹ := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  simpa only [torusBSpline_succ, Nat.add_sub_cancel] using
    intervalIntegral_peanoBSpline_eq_inv_factorial (by omega) (by norm_num : (-1 : ℝ) ≤ 1)
      (fun i ↦ cosCircle_mem_Icc (θ i)) hne

/-! ### 2. Proposition 2.5: Divided difference and Peano integral of the Poisson kernel -/

/-- The one-dimensional Poisson kernel $P_r(t) = (1 - 2rt + r^2)^{-1}$. -/
@[expose]
def poissonKernel1D (r t : ℝ) : ℝ := (1 - 2 * r * t + r ^ 2)⁻¹

/-- Definitional unfolding of `poissonKernel1D`. -/
theorem poissonKernel1D_def (r t : ℝ) : poissonKernel1D r t = (1 - 2 * r * t + r ^ 2)⁻¹ := rfl

private lemma one_sub_two_mul_add_sq_pos {r t : ℝ} (hr : |r| < 1)
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) : 0 < 1 - 2 * r * t + r ^ 2 := by
  have hrt : r * t ≤ |r| := (le_abs_self _).trans <| by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr ht) (abs_nonneg r)).trans_eq (mul_one _)
  have hsq : (1 - |r|) ^ 2 = 1 - 2 * |r| + r ^ 2 := by rw [sub_sq, sq_abs]; ring
  nlinarith [sq_pos_of_pos (sub_pos.mpr hr)]

/-- **Algebraic divided difference of $P_r$:** for pairwise distinct knots
`x : Fin (m + 1) → ℝ` with `1 - 2 r x_i + r^2 ≠ 0`,
`Lagrange.dividedDiff x (poissonKernel1D r) = (2r)^m / ∏ i, (1 - 2 r x_i + r^2)`. -/
theorem dividedDiff_poissonKernel1D {m : ℕ} {r : ℝ} {x : Fin (m + 1) → ℝ}
    (hx_inj : Function.Injective x) (hden : ∀ i, 1 - 2 * r * x i + r ^ 2 ≠ 0) :
    Lagrange.dividedDiff x (poissonKernel1D r) =
      (2 * r) ^ m / ∏ i : Fin (m + 1), (1 - 2 * r * x i + r ^ 2) := by
  induction m with
  | zero =>
    rw [← Lagrange.dividedDiffVec_eq_dividedDiff, Lagrange.dividedDiffVec_fin_one,
      poissonKernel1D_def, pow_zero, Fin.prod_univ_one, one_div]
  | succ m ih =>
    have htail := ih (x := Fin.tail x) (hx_inj.comp (Fin.succ_injective _)) (fun i ↦ hden i.succ)
    have hinit := ih (x := Fin.init x) (hx_inj.comp (Fin.castSucc_injective _))
      (fun i ↦ hden i.castSucc)
    have hrec := Lagrange.sub_mul_dividedDiff_tail_init hx_inj (poissonKernel1D r)
    rw [htail, hinit] at hrec
    have hne : x (Fin.last (m + 1)) - x 0 ≠ 0 := sub_ne_zero.mpr (hx_inj.ne Fin.last_pos.ne')
    have hprod_tail : ∏ i : Fin (m + 2), (1 - 2 * r * x i + r ^ 2) =
        (1 - 2 * r * x 0 + r ^ 2) * ∏ i : Fin (m + 1), (1 - 2 * r * Fin.tail x i + r ^ 2) := by
      rw [Fin.prod_univ_succ]; rfl
    have hprod_init : ∏ i : Fin (m + 2), (1 - 2 * r * x i + r ^ 2) =
        (∏ i : Fin (m + 1), (1 - 2 * r * Fin.init x i + r ^ 2)) *
          (1 - 2 * r * x (Fin.last (m + 1)) + r ^ 2) := by
      rw [Fin.prod_univ_castSucc]; rfl
    have hp_tail_ne : ∏ i : Fin (m + 1), (1 - 2 * r * Fin.tail x i + r ^ 2) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ hden i.succ
    have hp_init_ne : ∏ i : Fin (m + 1), (1 - 2 * r * Fin.init x i + r ^ 2) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ hden i.castSucc
    have hp_all_ne : ∏ i : Fin (m + 2), (1 - 2 * r * x i + r ^ 2) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ hden i
    have hdiff_eq :
        (2 * r) ^ m / ∏ i : Fin (m + 1), (1 - 2 * r * Fin.tail x i + r ^ 2) -
          (2 * r) ^ m / ∏ i : Fin (m + 1), (1 - 2 * r * Fin.init x i + r ^ 2) =
        (x (Fin.last (m + 1)) - x 0) *
          ((2 * r) ^ (m + 1) / ∏ i : Fin (m + 2), (1 - 2 * r * x i + r ^ 2)) := by
      rw [div_sub_div _ _ hp_tail_ne hp_init_ne, mul_div_assoc',
        div_eq_div_iff (mul_ne_zero hp_tail_ne hp_init_ne) hp_all_ne]
      have h1 : (2 * r) ^ m * (∏ i : Fin (m + 1), (1 - 2 * r * Fin.init x i + r ^ 2)) *
            (∏ i : Fin (m + 2), (1 - 2 * r * x i + r ^ 2)) =
          (2 * r) ^ m * (1 - 2 * r * x 0 + r ^ 2) *
            ((∏ i : Fin (m + 1), (1 - 2 * r * Fin.tail x i + r ^ 2)) *
              (∏ i : Fin (m + 1), (1 - 2 * r * Fin.init x i + r ^ 2))) := by
        rw [hprod_tail]; ring
      have h2 : (∏ i : Fin (m + 1), (1 - 2 * r * Fin.tail x i + r ^ 2)) * (2 * r) ^ m *
            (∏ i : Fin (m + 2), (1 - 2 * r * x i + r ^ 2)) =
          (2 * r) ^ m * (1 - 2 * r * x (Fin.last (m + 1)) + r ^ 2) *
            ((∏ i : Fin (m + 1), (1 - 2 * r * Fin.tail x i + r ^ 2)) *
              (∏ i : Fin (m + 1), (1 - 2 * r * Fin.init x i + r ^ 2))) := by
        rw [hprod_init]; ring
      rw [sub_mul, h1, h2, pow_succ (2 * r) m]; ring
    exact mul_left_cancel₀ hne (hrec.trans hdiff_eq)

/-- Higher derivative formula for the one-dimensional Poisson kernel:
`iteratedDeriv m (poissonKernel1D r) u = m! * (2r)^m / (1 - 2ru + r^2)^(m + 1)`. -/
theorem iteratedDeriv_poissonKernel1D (m : ℕ) (r : ℝ) :
    ∀ u : ℝ, 1 - 2 * r * u + r ^ 2 ≠ 0 →
      iteratedDeriv m (poissonKernel1D r) u =
        (m ! : ℝ) * (2 * r) ^ m / (1 - 2 * r * u + r ^ 2) ^ (m + 1) := by
  let U : Set ℝ := {u : ℝ | 1 - 2 * r * u + r ^ 2 ≠ 0}
  have hU_open : IsOpen U :=
    isOpen_ne.preimage (by fun_prop : Continuous fun u : ℝ ↦ 1 - 2 * r * u + r ^ 2)
  induction m with
  | zero =>
    intro u _
    rw [iteratedDeriv_zero, poissonKernel1D_def, Nat.factorial_zero, Nat.cast_one, pow_zero,
      one_mul, pow_one, one_div]
  | succ m ih =>
    intro u hu
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv m (poissonKernel1D r) =ᶠ[𝓝 u]
        fun t ↦ (m ! : ℝ) * (2 * r) ^ m / (1 - 2 * r * t + r ^ 2) ^ (m + 1) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU_open.mem_nhds hu, fun t ht ↦ ih t ht⟩
    rw [hev.deriv_eq]
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 - 2 * r * t + r ^ 2) (-(2 * r)) u := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 2 * r * t) (2 * r) u := by
        simpa using (hasDerivAt_id u).const_mul (2 * r)
      have h2 : HasDerivAt (fun t : ℝ ↦ 1 - 2 * r * t) (-(2 * r)) u := h1.const_sub 1
      exact h2.add_const (r ^ 2)
    have hpow : HasDerivAt (fun t : ℝ ↦ (1 - 2 * r * t + r ^ 2) ^ (m + 1))
        (((m + 1 : ℕ) : ℝ) * (1 - 2 * r * u + r ^ 2) ^ m * (-(2 * r))) u := by
      convert (hasDerivAt_pow (m + 1) (1 - 2 * r * u + r ^ 2)).comp u hlin using 1
      · rfl
      · simp
    have hinv : HasDerivAt (fun t : ℝ ↦ ((1 - 2 * r * t + r ^ 2) ^ (m + 1))⁻¹)
        (-(((m + 1 : ℕ) : ℝ) * (1 - 2 * r * u + r ^ 2) ^ m * (-(2 * r))) /
          ((1 - 2 * r * u + r ^ 2) ^ (m + 1)) ^ 2) u :=
      hpow.inv (pow_ne_zero (m + 1) hu)
    have hfull : HasDerivAt
        (fun t : ℝ ↦ (m ! : ℝ) * (2 * r) ^ m / (1 - 2 * r * t + r ^ 2) ^ (m + 1))
        ((m ! : ℝ) * (2 * r) ^ m *
          (-(((m + 1 : ℕ) : ℝ) * (1 - 2 * r * u + r ^ 2) ^ m * (-(2 * r))) /
            ((1 - 2 * r * u + r ^ 2) ^ (m + 1)) ^ 2)) u := by
      simpa only [div_eq_mul_inv] using hinv.const_mul ((m ! : ℝ) * (2 * r) ^ m)
    rw [hfull.deriv, Nat.factorial_succ, Nat.cast_mul, pow_succ (2 * r) m]
    have hpow_ne : (1 - 2 * r * u + r ^ 2) ^ (m + 2) ≠ 0 := pow_ne_zero _ hu
    have hpow_sq : ((1 - 2 * r * u + r ^ 2) ^ (m + 1)) ^ 2 =
        (1 - 2 * r * u + r ^ 2) ^ m * (1 - 2 * r * u + r ^ 2) ^ (m + 2) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [hpow_sq]
    have hm_ne : (1 - 2 * r * u + r ^ 2) ^ m ≠ 0 := pow_ne_zero _ hu
    field_simp [hm_ne, hpow_ne]

/-- Smoothness of `poissonKernel1D r` on the open convex half-line `{t | 0 < 1 - 2rt + r^2}`. -/
theorem contDiffOn_poissonKernel1D (r : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (poissonKernel1D r) {t : ℝ | 0 < 1 - 2 * r * t + r ^ 2} := by
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ 1 - 2 * r * t + r ^ 2) := by fun_prop
  exact hlin.contDiffOn.inv fun t ht ↦ ne_of_gt ht

/-- **Hermite--Genocchi formula for the one-dimensional Poisson kernel (including coalescing
knots):** for `|r| < 1` and arbitrary knots `x : Fin (m + 1) → ℝ` in `[-1, 1]`,
`Lagrange.hermiteGenocchi m (poissonKernel1D r) x = (2r)^m / ∏ i, (1 - 2 r x_i + r^2)`. -/
theorem hermiteGenocchi_poissonKernel1D {m : ℕ} {r : ℝ} (hr : |r| < 1)
    {x : Fin (m + 1) → ℝ} (hx : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) :
    Lagrange.hermiteGenocchi m (poissonKernel1D r) x =
      (2 * r) ^ m / ∏ i : Fin (m + 1), (1 - 2 * r * x i + r ^ 2) := by
  let U : Set ℝ := {t : ℝ | 0 < 1 - 2 * r * t + r ^ 2}
  have hU_open : IsOpen U :=
    isOpen_lt continuous_const (by fun_prop : Continuous fun t : ℝ ↦ 1 - 2 * r * t + r ^ 2)
  have hU_conv : Convex ℝ U := by
    intro a ha b hb u v hu hv huv
    change 0 < 1 - 2 * r * (u * a + v * b) + r ^ 2
    have heq : 1 - 2 * r * (u * a + v * b) + r ^ 2 =
        u * (1 - 2 * r * a + r ^ 2) + v * (1 - 2 * r * b + r ^ 2) := by
      have : u + v = 1 := huv
      linear_combination -(1 + r ^ 2) * this
    rw [heq]
    rcases eq_or_lt_of_le hu with rfl | hu'
    · have hv1 : v = 1 := by linarith
      rw [zero_mul, zero_add, hv1, one_mul]; exact hb
    · exact add_pos_of_pos_of_nonneg (mul_pos hu' ha) (mul_nonneg hv hb.le)
  have hcd : ContDiffOn ℝ m (poissonKernel1D r) U :=
    (contDiffOn_poissonKernel1D r).of_le (by simp)
  have hcont_lhs : ContinuousOn (Lagrange.hermiteGenocchi m (poissonKernel1D r))
      {y : Fin (m + 1) → ℝ | ∀ i, y i ∈ U} := by
    have hcd0 := Lagrange.contDiffOn_hermiteGenocchi (m := m) (k := (0 : ℕ∞)) hU_open hU_conv
      ((contDiffOn_poissonKernel1D r).of_le (by simp))
    exact hcd0.continuousOn
  have hcont_rhs : ContinuousOn
      (fun y : Fin (m + 1) → ℝ ↦ (2 * r) ^ m / ∏ i : Fin (m + 1), (1 - 2 * r * y i + r ^ 2))
      {y : Fin (m + 1) → ℝ | ∀ i, y i ∈ U} := by
    refine continuousOn_const.div ?_ fun y hy ↦ Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hy i).ne'
    have hcont_prod : Continuous fun y : Fin (m + 1) → ℝ ↦
        ∏ i : Fin (m + 1), (1 - 2 * r * y i + r ^ 2) := by fun_prop
    exact hcont_prod.continuousOn
  have heq := Lagrange.eqOn_of_continuousOn_of_eq_on_injective hU_open hcont_lhs hcont_rhs
    fun y hy hy_inj ↦ by
      rw [← Lagrange.dividedDiff_eq_hermiteGenocchi hU_open hU_conv hcd hy hy_inj,
        dividedDiff_poissonKernel1D hy_inj (fun i ↦ (hy i).ne')]
  exact heq fun i ↦ one_sub_two_mul_add_sq_pos hr (hx i)

/-- **Peano B-spline integral formula for the Poisson kernel power:** for `1 ≤ m`,
`|r| < 1`, and knots `x : Fin (m + 1) → ℝ` in `[-1, 1]` with at least two distinct entries,
`m! * ∫ u in -1..1, (1 - 2ru + r^2)^{-(m+1)} * M_m(u | x) du = 1 / ∏ i, (1 - 2 r x_i + r^2)`. -/
theorem integral_poissonKernel_mul_peanoBSpline {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : |r| < 1)
    {x : Fin (m + 1) → ℝ} (hx : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) (hne : ∃ i j, x i ≠ x j) :
    (m ! : ℝ) *
        ∫ u in (-1 : ℝ)..1, (1 / (1 - 2 * r * u + r ^ 2) ^ (m + 1)) * peanoBSpline m u x =
      1 / ∏ i : Fin (m + 1), (1 - 2 * r * x i + r ^ 2) := by
  by_cases hr0 : r = 0
  · subst hr0
    simp only [mul_zero, zero_mul, sub_zero, zero_pow two_ne_zero, add_zero, one_pow, div_one,
      one_mul, Finset.prod_const_one]
    rw [intervalIntegral_peanoBSpline_eq_inv_factorial hm (by norm_num : (-1 : ℝ) ≤ 1) hx hne,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr m.factorial_ne_zero)]
  · have h2rm : (2 * r) ^ m ≠ 0 := pow_ne_zero m (mul_ne_zero two_ne_zero hr0)
    let U : Set ℝ := {t : ℝ | 0 < 1 - 2 * r * t + r ^ 2}
    have hU_open : IsOpen U :=
      isOpen_lt continuous_const (by fun_prop : Continuous fun t : ℝ ↦ 1 - 2 * r * t + r ^ 2)
    have hsub : Set.Icc (-1 : ℝ) 1 ⊆ U := fun t ht ↦ one_sub_two_mul_add_sq_pos hr ht
    have hhg := hermiteGenocchi_eq_intervalIntegral_peanoBSpline_of_contDiffOn hm
      (by norm_num : (-1 : ℝ) ≤ 1) hU_open hsub
      ((contDiffOn_poissonKernel1D r).of_le (by simp)) hx hne
    rw [hermiteGenocchi_poissonKernel1D hr hx] at hhg
    have hcongr : ∫ u in (-1 : ℝ)..1, peanoBSpline m u x • iteratedDeriv m (poissonKernel1D r) u =
        (2 * r) ^ m * ((m ! : ℝ) *
          ∫ u in (-1 : ℝ)..1, (1 / (1 - 2 * r * u + r ^ 2) ^ (m + 1)) * peanoBSpline m u x) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
      rw [smul_eq_mul, iteratedDeriv_poissonKernel1D m r u (one_sub_two_mul_add_sq_pos hr hu).ne']
      ring
    rw [hcongr] at hhg
    have hdiv_eq : (2 * r) ^ m / ∏ i : Fin (m + 1), (1 - 2 * r * x i + r ^ 2) =
        (2 * r) ^ m * (1 / ∏ i : Fin (m + 1), (1 - 2 * r * x i + r ^ 2)) := by ring
    exact mul_left_cancel₀ h2rm (hhg.symm.trans hdiv_eq)

/-- **Torus B-spline integral formula for the Poisson kernel power:** for `2 ≤ d`, `|r| < 1`, and
`θ : Torus d` with at least two distinct cosine knots,
`(d - 1)! * ∫ u in -1..1, (1 - 2ru + r^2)^{-d} * M_{d-1}(u | cos θ) du
  = 1 / ∏ i, (1 - 2 r cos θ_i + r^2)`. -/
theorem integral_poissonKernel_mul_torusBSpline {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr : |r| < 1)
    {θ : Torus d} (hne : ∃ i j, cosCircle (θ i) ≠ cosCircle (θ j)) :
    (((d - 1)! : ℕ) : ℝ) *
        ∫ u in (-1 : ℝ)..1, (1 / (1 - 2 * r * u + r ^ 2) ^ d) * torusBSpline d u θ =
      1 / ∏ i : Fin d, (1 - 2 * r * cosCircle (θ i) + r ^ 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  simpa only [torusBSpline_succ, Nat.add_sub_cancel] using
    integral_poissonKernel_mul_peanoBSpline (by omega : 1 ≤ m) hr
      (fun i ↦ cosCircle_mem_Icc (θ i)) hne

/-- Product Poisson kernel representation against `torusBSpline d`:
`poissonProd d r θ = (d - 1)! * ∫ u in -1..1, ((1 - r^2)^d / (1 - 2ru + r^2)^d) * M_{d-1}`. -/
theorem poissonProd_eq_integral_torusBSpline {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr : |r| < 1)
    {θ : Torus d} (hne : ∃ i j, cosCircle (θ i) ≠ cosCircle (θ j)) :
    poissonProd d r θ =
      (((d - 1)! : ℕ) : ℝ) *
        ∫ u in (-1 : ℝ)..1,
          ((1 - r ^ 2) ^ d / (1 - 2 * r * u + r ^ 2) ^ d) * torusBSpline d u θ := by
  have h := congrArg ((1 - r ^ 2) ^ d * ·) (integral_poissonKernel_mul_torusBSpline hd hr hne)
  rw [poissonProd_def, show (1 - r ^ 2) ^ d / ∏ i : Fin d, (1 - 2 * r * cosCircle (θ i) + r ^ 2) =
      (1 - r ^ 2) ^ d * (1 / ∏ i : Fin d, (1 - 2 * r * cosCircle (θ i) + r ^ 2)) by ring,
    ← h, mul_left_comm, ← intervalIntegral.integral_const_mul]
  congr 1; refine intervalIntegral.integral_congr fun u _ ↦ ?_; ring

/-! ### 3. Power-series coefficient uniqueness, Lemma 2.3, $D_{n,d}$, and $N_d(n)$ -/

/-- **Coefficient uniqueness for real power series:** if two sequences `a, b : ℕ → ℝ` have
absolutely convergent power series on `(0, R)` (`0 < R`) with equal sums for all `r ∈ (0, R)`,
then `a = b`. -/
theorem eq_of_tsum_mul_pow_eq {a b : ℕ → ℝ} {R : ℝ} (hR : 0 < R)
    (ha : ∀ r ∈ Set.Ioo (0 : ℝ) R, Summable fun n : ℕ ↦ |a n| * r ^ n)
    (hb : ∀ r ∈ Set.Ioo (0 : ℝ) R, Summable fun n : ℕ ↦ |b n| * r ^ n)
    (heq : ∀ r ∈ Set.Ioo (0 : ℝ) R, ∑' n : ℕ, a n * r ^ n = ∑' n : ℕ, b n * r ^ n) :
    a = b := by
  set r₀ : ℝ := R / 2
  have hr₀_pos : 0 < r₀ := half_pos hR
  have hr₀_mem : r₀ ∈ Set.Ioo (0 : ℝ) R := ⟨hr₀_pos, half_lt_self hR⟩
  have ha₀ : Summable fun n : ℕ ↦ |a n| * r₀ ^ n := ha r₀ hr₀_mem
  have hb₀ : Summable fun n : ℕ ↦ |b n| * r₀ ^ n := hb r₀ hr₀_mem
  set A : ℝ := ∑' n : ℕ, |a n| * r₀ ^ n
  set B : ℝ := ∑' n : ℕ, |b n| * r₀ ^ n
  have hA_nn : 0 ≤ A := tsum_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr₀_pos.le _)
  have hB_nn : 0 ≤ B := tsum_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr₀_pos.le _)
  have htail_bd : ∀ (c : ℕ → ℝ), Summable (fun n : ℕ ↦ |c n| * r₀ ^ n) →
      ∀ (n : ℕ) (r : ℝ), 0 < r → r ≤ r₀ →
        |∑' j : ℕ, c (j + (n + 1)) * r ^ (j + 1)| ≤
          r / r₀ ^ (n + 1) * (∑' k : ℕ, |c k| * r₀ ^ k) := by
    intro c hc₀ n r hr_pos hr_le
    have hshift : Summable fun j : ℕ ↦ |c (j + (n + 1))| * r₀ ^ (j + (n + 1)) :=
      (summable_nat_add_iff (n + 1)).mpr hc₀
    have hterm_le (j : ℕ) : |c (j + (n + 1)) * r ^ (j + 1)| ≤
        (r / r₀ ^ (n + 1)) * (|c (j + (n + 1))| * r₀ ^ (j + (n + 1))) := by
      have hpow_le : r ^ j ≤ r₀ ^ j := pow_le_pow_left₀ hr_pos.le hr_le j
      have hne : r₀ ^ (n + 1) ≠ 0 := pow_ne_zero _ hr₀_pos.ne'
      have hrhs : (r / r₀ ^ (n + 1)) * (|c (j + (n + 1))| * r₀ ^ (j + (n + 1))) =
          |c (j + (n + 1))| * (r * r₀ ^ j) := by
        rw [pow_add r₀ j (n + 1)]; field_simp [hne]
      rw [hrhs, abs_mul, abs_of_pos (pow_pos hr_pos _), pow_succ' r j]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le hr_pos.le) (abs_nonneg _)
    have hsum_abs : Summable fun j : ℕ ↦ |c (j + (n + 1)) * r ^ (j + 1)| :=
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm_le (hshift.mul_left _)
    have h1 : |∑' j : ℕ, c (j + (n + 1)) * r ^ (j + 1)| ≤
        ∑' j : ℕ, |c (j + (n + 1)) * r ^ (j + 1)| := by
      simpa only [Real.norm_eq_abs] using
        norm_tsum_le_tsum_norm (f := fun j ↦ c (j + (n + 1)) * r ^ (j + 1)) hsum_abs
    have h2 : ∑' j : ℕ, |c (j + (n + 1)) * r ^ (j + 1)| ≤
        (r / r₀ ^ (n + 1)) * ∑' j : ℕ, |c (j + (n + 1))| * r₀ ^ (j + (n + 1)) := by
      rw [← tsum_mul_left]
      exact hsum_abs.tsum_le_tsum hterm_le (hshift.mul_left _)
    have h3 : ∑' j : ℕ, |c (j + (n + 1))| * r₀ ^ (j + (n + 1)) ≤ ∑' k : ℕ, |c k| * r₀ ^ k := by
      rw [← hc₀.sum_add_tsum_nat_add (n + 1)]
      have hfin_nn : 0 ≤ ∑ k ∈ Finset.range (n + 1), |c k| * r₀ ^ k :=
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr₀_pos.le _)
      linarith
    exact (h1.trans h2).trans
      (mul_le_mul_of_nonneg_left h3 (div_nonneg hr_pos.le (pow_nonneg hr₀_pos.le _)))
  have hind : ∀ n : ℕ, a n = b n := fun n ↦ by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_contra hne
      have hd_pos : 0 < |a n - b n| := abs_pos.mpr (sub_ne_zero.mpr hne)
      let r : ℝ := min (r₀ / 2) (|a n - b n| * r₀ ^ (n + 1) / (2 * (A + B + 1)))
      have hr_pos : 0 < r := lt_min (half_pos hr₀_pos) (by positivity)
      have hr_le : r ≤ r₀ := (min_le_left _ _).trans (half_le_self hr₀_pos.le)
      have hr_mem : r ∈ Set.Ioo (0 : ℝ) R := ⟨hr_pos, hr_le.trans_lt (half_lt_self hR)⟩
      have ha_r : Summable fun k : ℕ ↦ a k * r ^ k :=
        (ha r hr_mem).of_norm_bounded fun k ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hr_pos _)]
      have hb_r : Summable fun k : ℕ ↦ b k * r ^ k :=
        (hb r hr_mem).of_norm_bounded fun k ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hr_pos _)]
      have heqr := heq r hr_mem
      rw [← ha_r.sum_add_tsum_nat_add n, ← hb_r.sum_add_tsum_nat_add n] at heqr
      have hfin : ∑ k ∈ Finset.range n, a k * r ^ k = ∑ k ∈ Finset.range n, b k * r ^ k :=
        Finset.sum_congr rfl fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk)]
      have htsum_eq : ∑' j : ℕ, a (j + n) * r ^ (j + n) = ∑' j : ℕ, b (j + n) * r ^ (j + n) := by
        linarith
      have hfac (c : ℕ → ℝ) :
          ∑' j : ℕ, c (j + n) * r ^ (j + n) = r ^ n * ∑' j : ℕ, c (j + n) * r ^ j := by
        rw [← tsum_mul_left]; refine tsum_congr fun j ↦ ?_; rw [pow_add r j n]; ring
      rw [hfac a, hfac b] at htsum_eq
      have hsh_eq : ∑' j : ℕ, a (j + n) * r ^ j = ∑' j : ℕ, b (j + n) * r ^ j :=
        mul_left_cancel₀ (pow_ne_zero n hr_pos.ne') htsum_eq
      have ha_sh : Summable fun j : ℕ ↦ a (j + n) * r ^ j := by
        have h := ((summable_nat_add_iff n).mpr ha_r).mul_left (r ^ n)⁻¹
        refine h.congr fun j ↦ ?_
        rw [pow_add r j n]; field_simp [pow_ne_zero n hr_pos.ne']
      have hb_sh : Summable fun j : ℕ ↦ b (j + n) * r ^ j := by
        have h := ((summable_nat_add_iff n).mpr hb_r).mul_left (r ^ n)⁻¹
        refine h.congr fun j ↦ ?_
        rw [pow_add r j n]; field_simp [pow_ne_zero n hr_pos.ne']
      rw [ha_sh.tsum_eq_zero_add, hb_sh.tsum_eq_zero_add] at hsh_eq
      simp only [zero_add, pow_zero, mul_one, show ∀ j, j + 1 + n = j + (n + 1) by intro j; omega]
        at hsh_eq
      have hdiff_ab : a n - b n =
          (∑' j : ℕ, b (j + (n + 1)) * r ^ (j + 1)) - ∑' j : ℕ, a (j + (n + 1)) * r ^ (j + 1) := by
        linarith
      have hbd1 := htail_bd a ha₀ n r hr_pos hr_le
      have hbd2 := htail_bd b hb₀ n r hr_pos hr_le
      have hle_sum : |a n - b n| ≤ r / r₀ ^ (n + 1) * (A + B) := by
        rw [hdiff_ab]
        calc |(∑' j : ℕ, b (j + (n + 1)) * r ^ (j + 1)) -
                ∑' j : ℕ, a (j + (n + 1)) * r ^ (j + 1)|
            ≤ |∑' j : ℕ, b (j + (n + 1)) * r ^ (j + 1)| +
                |∑' j : ℕ, a (j + (n + 1)) * r ^ (j + 1)| := abs_sub _ _
          _ ≤ r / r₀ ^ (n + 1) * B + r / r₀ ^ (n + 1) * A := add_le_add hbd2 hbd1
          _ = r / r₀ ^ (n + 1) * (A + B) := by ring
      have hr_le2 : r ≤ |a n - b n| * r₀ ^ (n + 1) / (2 * (A + B + 1)) := min_le_right _ _
      have hlt_half : r / r₀ ^ (n + 1) * (A + B) < |a n - b n| := by
        have h1 : r / r₀ ^ (n + 1) * (A + B) ≤
            (|a n - b n| * r₀ ^ (n + 1) / (2 * (A + B + 1))) / r₀ ^ (n + 1) * (A + B) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hr_le2 (pow_nonneg hr₀_pos.le _)) (add_nonneg hA_nn hB_nn)
        have h2 : (|a n - b n| * r₀ ^ (n + 1) / (2 * (A + B + 1))) / r₀ ^ (n + 1) * (A + B) =
            |a n - b n| * ((A + B) / (2 * (A + B + 1))) := by
          have hrp : r₀ ^ (n + 1) ≠ 0 := pow_ne_zero _ hr₀_pos.ne'
          have hAB : 2 * (A + B + 1) ≠ 0 := by positivity
          field_simp [hrp, hAB]
        have h3 : (A + B) / (2 * (A + B + 1)) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        linarith [mul_lt_mul_of_pos_left h3 hd_pos]
      linarith
  exact funext hind

/-- **Peano integral representation of the $\ell^1$-shell sum:** for `2 ≤ d`, `n : ℕ`, and
`θ : Torus d` with at least two distinct cosine knots,
`E_n(θ) = ∫ u in -1..1, h_{n,d}(u) * M_{d-1}(u | cos θ) du`. -/
theorem l1ShellSum_eq_integral_hPoly_mul_torusBSpline {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    {θ : Torus d} (hne : ∃ i j, cosCircle (θ i) ≠ cosCircle (θ j)) :
    l1ShellSum d n θ = ∫ u in (-1 : ℝ)..1, (hPoly d n).eval u * torusBSpline d u θ := by
  have h1d : 1 ≤ d := by omega
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hint_bs : IntegrableOn (fun u : ℝ ↦ torusBSpline d u θ) (Set.Ioc (-1 : ℝ) 1) volume :=
    (integrable_torusBSpline_left d θ).integrableOn
  have htsum_C (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
      Summable fun k : ℕ ↦ (Polynomial.gegenbauerPoly ℝ (d : ℝ) k).eval 1 * r ^ k := by
    have h := Polynomial.hasSum_gegenbauerPoly_mul_pow hdpos
      (show (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by norm_num) (by rw [abs_of_pos hr0]; exact hr1)
    exact h.summable
  have hcoeff_bd (k : ℕ) :
      |∫ u in (-1 : ℝ)..1, (hPoly d k).eval u * torusBSpline d u θ| ≤
        (2 : ℝ) ^ d * (Polynomial.gegenbauerPoly ℝ (d : ℝ) k).eval 1 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    calc |∫ u in Set.Ioc (-1 : ℝ) 1, (hPoly d k).eval u * torusBSpline d u θ|
        ≤ ∫ u in Set.Ioc (-1 : ℝ) 1, |(hPoly d k).eval u * torusBSpline d u θ| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ u in Set.Ioc (-1 : ℝ) 1,
            ((2 : ℝ) ^ d * (((d - 1)! : ℕ) : ℝ) *
              (Polynomial.gegenbauerPoly ℝ (d : ℝ) k).eval 1) * torusBSpline d u θ := by
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
            (hint_bs.const_mul _) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          rw [abs_mul, abs_of_nonneg (torusBSpline_nonneg d u θ)]
          exact mul_le_mul_of_nonneg_right
            (abs_eval_hPoly_le h1d k (Set.Ioc_subset_Icc_self hu)) (torusBSpline_nonneg d u θ)
      _ = ((2 : ℝ) ^ d * (((d - 1)! : ℕ) : ℝ) *
              (Polynomial.gegenbauerPoly ℝ (d : ℝ) k).eval 1) *
            ∫ u in (-1 : ℝ)..1, torusBSpline d u θ := by
          rw [integral_const_mul, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      _ = (2 : ℝ) ^ d * (Polynomial.gegenbauerPoly ℝ (d : ℝ) k).eval 1 := by
          rw [intervalIntegral_torusBSpline_eq_inv_factorial hd hne]
          have hfac : (((d - 1)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          field_simp [hfac]
  have hfun_eq : (fun k : ℕ ↦ l1ShellSum d k θ) =
      fun k : ℕ ↦ ∫ u in (-1 : ℝ)..1, (hPoly d k).eval u * torusBSpline d u θ := by
    refine eq_of_tsum_mul_pow_eq (R := 1) one_pos ?_ ?_ ?_
    · intro r hr
      have hcard : Summable fun k : ℕ ↦ (l1SphereCard d k : ℝ) * r ^ k := by
        simpa [l1ShellSum_zero_apply] using
          (hasSum_l1ShellSum_mul_pow d hr.1.le hr.2 0).summable
      exact Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr.1.le _))
        (fun k ↦ mul_le_mul_of_nonneg_right (abs_l1ShellSum_le d k θ) (pow_nonneg hr.1.le _))
        hcard
    · intro r hr
      have hsum_maj : Summable fun k : ℕ ↦
          (2 : ℝ) ^ d * (Polynomial.gegenbauerPoly ℝ (d : ℝ) k).eval 1 * r ^ k :=
        ((htsum_C r hr.1 hr.2).mul_left ((2 : ℝ) ^ d)).congr fun k ↦ by ring
      exact Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr.1.le _))
        (fun k ↦ mul_le_mul_of_nonneg_right (hcoeff_bd k) (pow_nonneg hr.1.le _))
        hsum_maj
    · intro r hr
      have hr_abs : |r| < 1 := by rw [abs_of_pos hr.1]; exact hr.2
      rw [(hasSum_l1ShellSum_mul_pow d hr.1.le hr.2 θ).tsum_eq,
        poissonProd_eq_integral_torusBSpline hd hr_abs hne,
        ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      have hpw : ∀ u ∈ Set.Ioc (-1 : ℝ) 1,
          (((d - 1)! : ℕ) : ℝ) *
            (((1 - r ^ 2) ^ d / (1 - 2 * r * u + r ^ 2) ^ d) * torusBSpline d u θ) =
          ∑' k : ℕ, ((hPoly d k).eval u * torusBSpline d u θ) * r ^ k := fun u hu ↦ by
        have hs := (hasSum_hPoly_mul_pow h1d (Set.Ioc_subset_Icc_self hu) hr_abs).mul_right
          (torusBSpline d u θ)
        have hlhs : (((d - 1)! : ℕ) : ℝ) *
              (((1 - r ^ 2) ^ d / (1 - 2 * r * u + r ^ 2) ^ d) * torusBSpline d u θ) =
            ((((d - 1)! : ℕ) : ℝ) * (1 - r ^ 2) ^ d / (1 - 2 * r * u + r ^ 2) ^ d) *
              torusBSpline d u θ := by ring
        rw [hlhs, ← hs.tsum_eq]
        exact tsum_congr fun k ↦ by ring
      rw [setIntegral_congr_fun measurableSet_Ioc hpw]
      have hpw_bd (k : ℕ) (u : ℝ) (hu : u ∈ Set.Ioc (-1 : ℝ) 1) :
          ‖((hPoly d k).eval u * torusBSpline d u θ) * r ^ k‖ ≤
            ((2 : ℝ) ^ d * (((d - 1)! : ℕ) : ℝ) *
              (Polynomial.gegenbauerPoly ℝ (d : ℝ) k).eval 1 * r ^ k) *
            torusBSpline d u θ := by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (torusBSpline_nonneg d u θ),
          abs_of_pos (pow_pos hr.1 k)]
        calc |(hPoly d k).eval u| * torusBSpline d u θ * r ^ k
            ≤ ((2 : ℝ) ^ d * (((d - 1)! : ℕ) : ℝ) *
                (Polynomial.gegenbauerPoly ℝ (d : ℝ) k).eval 1) *
              torusBSpline d u θ * r ^ k :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (abs_eval_hPoly_le h1d k (Set.Ioc_subset_Icc_self hu))
                  (torusBSpline_nonneg d u θ)) (pow_nonneg hr.1.le k)
          _ = ((2 : ℝ) ^ d * (((d - 1)! : ℕ) : ℝ) *
                (Polynomial.gegenbauerPoly ℝ (d : ℝ) k).eval 1 * r ^ k) *
              torusBSpline d u θ := by ring
      have hint_k (k : ℕ) : IntegrableOn
          (fun u : ℝ ↦ ((hPoly d k).eval u * torusBSpline d u θ) * r ^ k)
          (Set.Ioc (-1 : ℝ) 1) volume := by
        refine (hint_bs.const_mul ((2 : ℝ) ^ d * (((d - 1)! : ℕ) : ℝ) *
            (Polynomial.gegenbauerPoly ℝ (d : ℝ) k).eval 1 * r ^ k)).mono' ?_ ?_
        · exact (((hPoly d k).continuous.aestronglyMeasurable.mul
            hint_bs.aestronglyMeasurable).mul aestronglyMeasurable_const)
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          exact hpw_bd k u hu
      have hnorm_sum : Summable fun k : ℕ ↦
          ∫ u in Set.Ioc (-1 : ℝ) 1,
            ‖((hPoly d k).eval u * torusBSpline d u θ) * r ^ k‖ := by
        refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
          (fun k ↦ ?_) ((htsum_C r hr.1 hr.2).mul_left ((2 : ℝ) ^ d))
        calc ∫ u in Set.Ioc (-1 : ℝ) 1, ‖((hPoly d k).eval u * torusBSpline d u θ) * r ^ k‖
            ≤ ∫ u in Set.Ioc (-1 : ℝ) 1,
                ((2 : ℝ) ^ d * (((d - 1)! : ℕ) : ℝ) *
                  (Polynomial.gegenbauerPoly ℝ (d : ℝ) k).eval 1 * r ^ k) *
                torusBSpline d u θ := by
              refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
                (hint_bs.const_mul _) ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
              exact hpw_bd k u hu
          _ = (2 : ℝ) ^ d * ((Polynomial.gegenbauerPoly ℝ (d : ℝ) k).eval 1 * r ^ k) := by
              rw [integral_const_mul,
                ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
                intervalIntegral_torusBSpline_eq_inv_factorial hd hne]
              have hfac : (((d - 1)! : ℕ) : ℝ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
              field_simp [hfac]
      rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hint_k hnorm_sum]
      refine tsum_congr fun k ↦ ?_
      rw [integral_mul_const, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact congrFun hfun_eq n

private lemma eq_of_continuous_of_eq_on_nonconst_cos {m : ℕ} (hm : 1 ≤ m)
    {Φ Ψ : Torus (m + 1) → ℝ} (hΦ : Continuous Φ) (hΨ : Continuous Ψ)
    (heq : ∀ θ : Torus (m + 1), (∃ i j, cosCircle (θ i) ≠ cosCircle (θ j)) → Φ θ = Ψ θ)
    (θ : Torus (m + 1)) : Φ θ = Ψ θ := by
  by_cases hne : ∃ i j, cosCircle (θ i) ≠ cosCircle (θ j)
  · exact heq θ hne
  · push Not at hne
    let t0 : AddCircle (2 * Real.pi) := θ 0
    have hcos_ne : ∀ᶠ k : ℕ in atTop,
        cosCircle (t0 + ((((k : ℝ) + 1)⁻¹ : ℝ) : AddCircle (2 * Real.pi))) ≠ cosCircle t0 := by
      induction t0 using QuotientAddGroup.induction_on with
      | H s =>
        have hsin_ne : ∀ᶠ k : ℕ in atTop, Real.cos (s + ((k : ℝ) + 1)⁻¹) ≠ Real.cos s := by
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / Real.pi)
          let bad : ℝ → Prop := fun ε ↦ Real.cos (s + ε) = Real.cos s
          have hbad_sin (ε : ℝ) (hε0 : 0 < ε) (hεpi : ε < Real.pi) (hb : bad ε) :
              Real.sin (s + ε / 2) = 0 := by
            have hsub : Real.cos (s + ε) - Real.cos s =
                -2 * Real.sin (s + ε / 2) * Real.sin (ε / 2) := by
              have h1 := Real.cos_sub_cos (s + ε) s
              rw [show (s + ε + s) / 2 = s + ε / 2 by ring,
                show (s + ε - s) / 2 = ε / 2 by ring] at h1
              linarith
            have h0 : -2 * Real.sin (s + ε / 2) * Real.sin (ε / 2) = 0 := by linarith [hb]
            have hsin2 : Real.sin (ε / 2) ≠ 0 :=
              (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
            have hmul := (mul_eq_zero.mp h0).resolve_right hsin2
            exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
          have huniq : ∀ ε₁ ε₂ : ℝ, 0 < ε₁ → ε₁ < Real.pi → 0 < ε₂ → ε₂ < Real.pi →
              bad ε₁ → bad ε₂ → ε₁ = ε₂ := by
            intro ε₁ ε₂ h1p h1lt h2p h2lt hb1 hb2
            have hs1 := Real.sin_eq_zero_iff.mp (hbad_sin ε₁ h1p h1lt hb1)
            have hs2 := Real.sin_eq_zero_iff.mp (hbad_sin ε₂ h2p h2lt hb2)
            obtain ⟨k₁, hk₁⟩ := hs1
            obtain ⟨k₂, hk₂⟩ := hs2
            have hdiff : (ε₁ - ε₂) / 2 = ((k₁ - k₂ : ℤ) : ℝ) * Real.pi := by
              push_cast; linarith
            have habs : |(ε₁ - ε₂) / 2| < Real.pi / 2 := by
              rw [abs_lt]; constructor <;> linarith
            have hk_eq : k₁ = k₂ := by
              by_contra hne_k
              have hge1 : (1 : ℝ) ≤ |((k₁ - k₂ : ℤ) : ℝ)| := by
                exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne_k)
              have hge : Real.pi ≤ |(ε₁ - ε₂) / 2| := by
                rw [hdiff, abs_mul, abs_of_pos Real.pi_pos]
                nlinarith [Real.pi_pos]
              linarith [Real.pi_pos]
            subst hk_eq; linarith
          by_cases hex : ∃ k : ℕ, N ≤ k ∧ bad ((k : ℝ) + 1)⁻¹
          · obtain ⟨k₀, hk₀N, hk₀b⟩ := hex
            filter_upwards [Filter.eventually_ge_atTop (k₀ + 1)] with k hk
            intro hbad
            have hpi1 : ((k₀ : ℝ) + 1)⁻¹ < Real.pi := by
              have h1 : (1 : ℝ) / Real.pi < (k₀ : ℝ) + 1 := by
                have : (N : ℝ) ≤ (k₀ : ℝ) := Nat.cast_le.mpr hk₀N
                linarith
              rw [inv_lt_comm₀ (by positivity) Real.pi_pos]
              simpa [one_div] using h1
            have hpi2 : ((k : ℝ) + 1)⁻¹ < Real.pi := by
              have h1 : (1 : ℝ) / Real.pi < (k : ℝ) + 1 := by
                have : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by omega)
                linarith
              rw [inv_lt_comm₀ (by positivity) Real.pi_pos]
              simpa [one_div] using h1
            have heq_inv := huniq ((k₀ : ℝ) + 1)⁻¹ ((k : ℝ) + 1)⁻¹ (by positivity) hpi1
              (by positivity) hpi2 hk₀b hbad
            have hkk : (k₀ : ℝ) = (k : ℝ) := by
              have := inv_injective heq_inv; linarith
            exact absurd (Nat.cast_injective hkk) (by omega)
          · push Not at hex
            filter_upwards [Filter.eventually_ge_atTop N] with k hk
            exact hex k hk
        filter_upwards [hsin_ne] with k hk
        rw [← QuotientAddGroup.mk_add, cosCircle_coe, cosCircle_coe]
        exact hk
    let seq : ℕ → Torus (m + 1) := fun k i ↦
      if i = 0 then θ 0 + ((((k : ℝ) + 1)⁻¹ : ℝ) : AddCircle (2 * Real.pi)) else θ i
    have hseq_tend : Tendsto seq atTop (𝓝 θ) := by
      rw [tendsto_pi_nhds]
      intro i
      by_cases hi : i = 0
      · subst hi
        simp only [seq, ↓reduceIte]
        have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hq : Tendsto (fun k : ℕ ↦ ((((k : ℝ) + 1)⁻¹ : ℝ) : AddCircle (2 * Real.pi))) atTop
            (𝓝 (0 : AddCircle (2 * Real.pi))) := by
          have hc : Continuous (fun r : ℝ ↦ (r : AddCircle (2 * Real.pi))) := continuous_quot_mk
          have hcomp := (hc.tendsto 0).comp h0
          rw [QuotientAddGroup.mk_zero] at hcomp
          exact hcomp
        simpa using tendsto_const_nhds.add hq
      · simp only [seq, hi, ↓reduceIte]; exact tendsto_const_nhds
    have hseq_eq : ∀ᶠ k : ℕ in atTop, Φ (seq k) = Ψ (seq k) := by
      filter_upwards [hcos_ne] with k hk
      refine heq (seq k) ⟨0, Fin.last m, ?_⟩
      have hlast : (Fin.last m : Fin (m + 1)) ≠ 0 := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp only [seq, ↓reduceIte, hlast]
      rw [hne (Fin.last m) 0]
      exact hk
    exact tendsto_nhds_unique (hΦ.continuousAt.tendsto.comp hseq_tend)
      ((hΨ.continuousAt.tendsto.comp hseq_tend).congr' (hseq_eq.mono fun _ h ↦ h.symm))

/-- **Hermite--Genocchi representation of the $\ell^1$-shell sum for $n \ge 1$:**
`l1ShellSum (m + 1) n θ = Lagrange.hermiteGenocchi m (HPoly (m + 1) n).eval (cosCircle ∘ θ)`. -/
theorem l1ShellSum_eq_hermiteGenocchi_HPoly {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (θ : Torus (m + 1)) :
    l1ShellSum (m + 1) n θ =
      Lagrange.hermiteGenocchi m (fun u ↦ (HPoly (m + 1) n).eval u)
        (fun i ↦ cosCircle (θ i)) := by
  have hcont_rhs : Continuous fun ψ : Torus (m + 1) ↦
      Lagrange.hermiteGenocchi m (fun u ↦ (HPoly (m + 1) n).eval u)
        (fun i ↦ cosCircle (ψ i)) := by
    have hcd := Lagrange.contDiff_hermiteGenocchi (m := m) (k := (0 : ℕ∞))
      (f := fun u ↦ (HPoly (m + 1) n).eval u)
      (Lagrange.contDiff_polynomial_eval (HPoly (m + 1) n) _)
    exact hcd.continuous.comp (continuous_pi fun i ↦ continuous_cosCircle.comp (continuous_apply i))
  refine eq_of_continuous_of_eq_on_nonconst_cos hm (continuous_l1ShellSum (m + 1) n) hcont_rhs
    (fun ψ hne ↦ ?_) θ
  rw [l1ShellSum_eq_integral_hPoly_mul_torusBSpline (by omega) n hne,
    hermiteGenocchi_eq_intervalIntegral_peanoBSpline hm (by norm_num : (-1 : ℝ) ≤ 1)
      (Lagrange.contDiff_polynomial_eval (HPoly (m + 1) n) _)
      (fun i ↦ cosCircle_mem_Icc (ψ i)) hne]
  have hderiv : Polynomial.derivative^[m] (HPoly (m + 1) n) = hPoly (m + 1) n := by
    simpa only [Nat.add_sub_cancel] using iterate_derivative_HPoly (d := m + 1) (by omega) hn
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [smul_eq_mul, mul_comm, torusBSpline_succ, Lagrange.iteratedDeriv_polynomial_eval, hderiv]

/-- **Hermite--Genocchi representation of the $n = 0$ $\ell^1$-shell sum via `GPoly`:**
`l1ShellSum (m + 1) 0 θ = Lagrange.hermiteGenocchi m (GPoly (m + 1) 0).eval (cosCircle ∘ θ)`. -/
theorem l1ShellSum_zero_eq_hermiteGenocchi_GPoly {m : ℕ} (hm : 1 ≤ m) (θ : Torus (m + 1)) :
    l1ShellSum (m + 1) 0 θ =
      Lagrange.hermiteGenocchi m (fun u ↦ (GPoly (m + 1) 0).eval u)
        (fun i ↦ cosCircle (θ i)) := by
  have hcont_rhs : Continuous fun ψ : Torus (m + 1) ↦
      Lagrange.hermiteGenocchi m (fun u ↦ (GPoly (m + 1) 0).eval u)
        (fun i ↦ cosCircle (ψ i)) := by
    have hcd := Lagrange.contDiff_hermiteGenocchi (m := m) (k := (0 : ℕ∞))
      (f := fun u ↦ (GPoly (m + 1) 0).eval u)
      (Lagrange.contDiff_polynomial_eval (GPoly (m + 1) 0) _)
    exact hcd.continuous.comp (continuous_pi fun i ↦ continuous_cosCircle.comp (continuous_apply i))
  refine eq_of_continuous_of_eq_on_nonconst_cos hm (continuous_l1ShellSum (m + 1) 0) hcont_rhs
    (fun ψ hne ↦ ?_) θ
  rw [l1ShellSum_eq_integral_hPoly_mul_torusBSpline (by omega) 0 hne,
    hermiteGenocchi_eq_intervalIntegral_peanoBSpline hm (by norm_num : (-1 : ℝ) ≤ 1)
      (Lagrange.contDiff_polynomial_eval (GPoly (m + 1) 0) _)
      (fun i ↦ cosCircle_mem_Icc (ψ i)) hne]
  have hderiv : Polynomial.derivative^[m] (GPoly (m + 1) 0) = hPoly (m + 1) 0 := by
    simpa only [Nat.add_sub_cancel] using iterate_derivative_GPoly_zero (d := m + 1) (by omega)
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [smul_eq_mul, mul_comm, torusBSpline_succ, Lagrange.iteratedDeriv_polynomial_eval, hderiv]

/-- **Divided-difference representation of the $\ell^1$-shell sum for pairwise distinct cosine
knots and `1 ≤ n`:**
`l1ShellSum (m + 1) n θ = Lagrange.dividedDiff (fun i ↦ cosCircle (θ i)) (HPoly (m + 1) n).eval`. -/
theorem l1ShellSum_eq_dividedDiff_HPoly {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {θ : Torus (m + 1)} (hinj : Function.Injective (fun i ↦ cosCircle (θ i))) :
    l1ShellSum (m + 1) n θ =
      Lagrange.dividedDiff (fun i ↦ cosCircle (θ i)) (fun u ↦ (HPoly (m + 1) n).eval u) := by
  rw [l1ShellSum_eq_hermiteGenocchi_HPoly hm hn θ,
    Lagrange.dividedDiff_eq_hermiteGenocchi_of_contDiff
      (Lagrange.contDiff_polynomial_eval (HPoly (m + 1) n) _) hinj]

/-- **Counterexample for `HPoly` at `n = 0` in even dimension `d = 2`:** `HPoly 2 0 = 0`, so its
divided difference vanishes identically whereas `E_0(θ) = 1`. -/
theorem l1ShellSum_zero_ne_hermiteGenocchi_HPoly_even (θ : Torus 2) :
    Lagrange.hermiteGenocchi 1 (fun u ↦ (HPoly 2 0).eval u) (fun i ↦ cosCircle (θ i)) = 0 ∧
      l1ShellSum 2 0 θ = 1 := by
  refine ⟨?_, l1ShellSum_zero_index 2 θ⟩
  rw [HPoly_zero_even_eq_zero (by decide)]
  simp [Lagrange.hermiteGenocchi_apply, Lagrange.simplexAverage_apply, iteratedDeriv_one]

/-- **Counterexample for `HPoly` at `n = 0` in odd dimension `d = 3`:** `HPoly 3 0 = 2 * GPoly 3 0`,
so its divided difference equals `2` rather than `E_0(θ) = 1`. -/
theorem l1ShellSum_zero_ne_hermiteGenocchi_HPoly_odd (θ : Torus 3) :
    Lagrange.hermiteGenocchi 2 (fun u ↦ (HPoly 3 0).eval u) (fun i ↦ cosCircle (θ i)) = 2 ∧
      l1ShellSum 3 0 θ = 1 := by
  refine ⟨?_, l1ShellSum_zero_index 3 θ⟩
  rw [HPoly_zero_odd_eq_two_mul_GPoly_zero (by decide)]
  have h1 := l1ShellSum_zero_eq_hermiteGenocchi_GPoly (m := 2) (by omega) θ
  rw [l1ShellSum_zero_index 3 θ] at h1
  have h2 : (fun u : ℝ ↦ (Polynomial.C (2 : ℝ) * GPoly 3 0).eval u) =
      fun u ↦ (2 : ℝ) • (GPoly 3 0).eval u := by
    funext u; simp [smul_eq_mul]
  rw [h2, Lagrange.hermiteGenocchi_const_smul, ← h1]; norm_num

/-- **Hermite--Genocchi representation of the $\ell^1$-Dirichlet kernel:** for `1 ≤ m`,
`n : ℕ`, and all `θ : Torus (m + 1)`,
`D_{n, m+1}(θ) = Lagrange.hermiteGenocchi m (GPoly (m + 1) n).eval (cosCircle ∘ θ)`. -/
theorem l1DirichletKernel_eq_hermiteGenocchi_GPoly {m : ℕ} (hm : 1 ≤ m) (n : ℕ)
    (θ : Torus (m + 1)) :
    l1DirichletKernel (m + 1) n θ =
      Lagrange.hermiteGenocchi m (fun u ↦ (GPoly (m + 1) n).eval u)
        (fun i ↦ cosCircle (θ i)) := by
  induction n with
  | zero =>
    have h0 : l1DirichletKernel (m + 1) 0 θ = l1ShellSum (m + 1) 0 θ := by
      rw [l1DirichletKernel_def, Finset.range_one, Finset.sum_singleton]
    rw [h0, l1ShellSum_zero_eq_hermiteGenocchi_GPoly hm θ]
  | succ n ih =>
    have hstep := l1ShellSum_eq_dirichlet_sub (m + 1) (by omega : 1 ≤ n + 1) θ
    rw [Nat.add_sub_cancel] at hstep
    have hsplit : GPoly (m + 1) (n + 1) = GPoly (m + 1) n + HPoly (m + 1) (n + 1) := by
      have h := GPoly_sub_eq_HPoly (d := m + 1) (n := n + 1) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at h; linear_combination h
    have hcd1 : ContDiff ℝ m (fun u ↦ (GPoly (m + 1) n).eval u) :=
      Lagrange.contDiff_polynomial_eval _ _
    have hcd2 : ContDiff ℝ m (fun u ↦ (HPoly (m + 1) (n + 1)).eval u) :=
      Lagrange.contDiff_polynomial_eval _ _
    have hadd : Lagrange.hermiteGenocchi m (fun u ↦ (GPoly (m + 1) (n + 1)).eval u)
          (fun i ↦ cosCircle (θ i)) =
        Lagrange.hermiteGenocchi m (fun u ↦ (GPoly (m + 1) n).eval u) (fun i ↦ cosCircle (θ i)) +
          Lagrange.hermiteGenocchi m (fun u ↦ (HPoly (m + 1) (n + 1)).eval u)
            (fun i ↦ cosCircle (θ i)) := by
      have hf : (fun u : ℝ ↦ (GPoly (m + 1) (n + 1)).eval u) =
          (fun u ↦ (GPoly (m + 1) n).eval u) + (fun u ↦ (HPoly (m + 1) (n + 1)).eval u) := by
        funext u; rw [hsplit, Polynomial.eval_add]; rfl
      rw [hf]
      exact Lagrange.hermiteGenocchi_add isOpen_univ convex_univ hcd1.contDiffOn hcd2.contDiffOn
        (fun _ ↦ Set.mem_univ _)
    rw [hadd, ← ih, ← l1ShellSum_eq_hermiteGenocchi_HPoly hm (by omega : 1 ≤ n + 1) θ]
    linarith

/-- **Divided-difference representation of the $\ell^1$-Dirichlet kernel for pairwise distinct
cosine knots:**
`D_{n, m+1}(θ) = Lagrange.dividedDiff (fun i ↦ cosCircle (θ i)) (GPoly (m + 1) n).eval`. -/
theorem l1DirichletKernel_eq_dividedDiff_GPoly {m : ℕ} (hm : 1 ≤ m) (n : ℕ) {θ : Torus (m + 1)}
    (hinj : Function.Injective (fun i ↦ cosCircle (θ i))) :
    l1DirichletKernel (m + 1) n θ =
      Lagrange.dividedDiff (fun i ↦ cosCircle (θ i)) (fun u ↦ (GPoly (m + 1) n).eval u) := by
  rw [l1DirichletKernel_eq_hermiteGenocchi_GPoly hm n θ,
    Lagrange.dividedDiff_eq_hermiteGenocchi_of_contDiff
      (Lagrange.contDiff_polynomial_eval (GPoly (m + 1) n) _) hinj]

/-- **$\ell^1$-sphere cardinality evaluation at `u = 1`:** for `2 ≤ d` and `n : ℕ`,
`N_d(n) = h_{n,d}(1) / (d - 1)!`. -/
theorem l1SphereCard_eq_eval_hPoly_one_div_factorial {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    (l1SphereCard d n : ℝ) = (hPoly d n).eval 1 / (((d - 1)! : ℕ) : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  rw [← l1ShellSum_zero_apply (m + 1) n]
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [l1ShellSum_zero_eq_hermiteGenocchi_GPoly (by omega : 1 ≤ m) 0]
    have hderiv : Polynomial.derivative^[m] (GPoly (m + 1) 0) = hPoly (m + 1) 0 := by
      simpa only [Nat.add_sub_cancel] using iterate_derivative_GPoly_zero (d := m + 1) (by omega)
    simp only [Pi.zero_apply, cosCircle_zero, Nat.add_sub_cancel]
    rw [hermiteGenocchi_const_nodes_eq_inv_factorial_smul, smul_eq_mul,
      Lagrange.iteratedDeriv_polynomial_eval, hderiv, div_eq_inv_mul]
  · rw [l1ShellSum_eq_hermiteGenocchi_HPoly (by omega : 1 ≤ m) (Nat.pos_of_ne_zero hn0) 0]
    have hderiv : Polynomial.derivative^[m] (HPoly (m + 1) n) = hPoly (m + 1) n := by
      simpa only [Nat.add_sub_cancel] using
        iterate_derivative_HPoly (d := m + 1) (by omega) (Nat.pos_of_ne_zero hn0)
    simp only [Pi.zero_apply, cosCircle_zero, Nat.add_sub_cancel]
    rw [hermiteGenocchi_const_nodes_eq_inv_factorial_smul, smul_eq_mul,
      Lagrange.iteratedDeriv_polynomial_eval, hderiv, div_eq_inv_mul]

/-- **Pochhammer expansion of the $\ell^1$-sphere cardinality $N_d(n)$:** for `2 ≤ d` and `n : ℕ`,
`N_d(n) = ∑_{j=0, 2j ≤ n}^d ((-d)_j / j!) * ((2d)_{n - 2j} / (n - 2j)!)`. -/
theorem l1SphereCard_eq_sum_pochhammer {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    (l1SphereCard d n : ℝ) =
      ∑ j ∈ Finset.range (d + 1),
        if 2 * j ≤ n then
          (ascPochhammer ℝ j).eval (-(d : ℝ)) *
              (ascPochhammer ℝ (n - 2 * j)).eval (2 * (d : ℝ)) /
            ((j ! : ℝ) * (((n - 2 * j)! : ℕ) : ℝ))
        else 0 := by
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpoch_neg : ∀ j ≤ d,
      (-1 : ℝ) ^ j * (Nat.choose d j : ℝ) = (ascPochhammer ℝ j).eval (-(d : ℝ)) / (j ! : ℝ) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [ascPochhammer_succ_eval, Nat.factorial_succ, mul_comm (j + 1) j !, Nat.cast_mul,
        mul_div_mul_comm, ← ih (by omega), pow_succ]
      have hch : (Nat.choose d (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
          (Nat.choose d j : ℝ) * ((d - j : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq d j
      have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hdj : ((d - j : ℕ) : ℝ) = (d : ℝ) - (j : ℝ) := Nat.cast_sub (by omega)
      rw [hdj] at hch
      have : (Nat.choose d (j + 1) : ℝ) = ((d : ℝ) - (j : ℝ)) / ((j + 1 : ℕ) : ℝ) *
          (Nat.choose d j : ℝ) := by
        field_simp [hj1]; linarith
      rw [this]; push_cast; ring
  have hpoch_geg : ∀ k : ℕ,
      (Polynomial.gegenbauerPoly ℝ (d : ℝ) k).eval 1 =
        (ascPochhammer ℝ k).eval (2 * (d : ℝ)) / (k ! : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Polynomial.eval_one_gegenbauerPoly_eq_gamma hdpos (k + 1),
        show ((k + 1 : ℕ) : ℝ) + 2 * (d : ℝ) = ((k : ℝ) + 2 * (d : ℝ)) + 1 by push_cast; ring,
        Real.Gamma_add_one (by positivity), Nat.factorial_succ, Nat.cast_mul,
        ascPochhammer_succ_eval]
      have hprev := Polynomial.eval_one_gegenbauerPoly_eq_gamma hdpos k
      rw [ih] at hprev
      have hG : Real.Gamma (2 * (d : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
      have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hGk : Real.Gamma ((k : ℝ) + 2 * (d : ℝ)) =
          (ascPochhammer ℝ k).eval (2 * (d : ℝ)) * Real.Gamma (2 * (d : ℝ)) := by
        have := (div_eq_div_iff (mul_ne_zero hkf hG) hkf).mp hprev.symm
        exact mul_right_cancel₀ hkf (by linarith)
      rw [hGk]; field_simp [hG, hkf, hk1]; ring
  rw [l1SphereCard_eq_eval_hPoly_one_div_factorial hd n, hPoly_def]
  simp only [eval_mul, eval_C, eval_finsetSum]
  have hfac : (((d - 1)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [mul_div_cancel_left₀ _ hfac]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases hle : 2 * j ≤ n
  · simp only [hle, ↓reduceIte]
    have hnn : 0 ≤ (n : ℤ) - 2 * (j : ℤ) := by omega
    have hto : ((n : ℤ) - 2 * (j : ℤ)).toNat = n - 2 * j := by omega
    rw [gegenbauerZ_of_nonneg _ hnn, hto, hpoch_neg j hjd, hpoch_geg (n - 2 * j)]
    ring
  · simp only [hle, ↓reduceIte]
    rw [gegenbauerZ_of_neg _ (show (n : ℤ) - 2 * (j : ℤ) < 0 by omega), eval_zero, mul_zero]

/-- At `θ = 0 : Torus d` (all cosine knots coalesced to `1`), `torusBSpline d u 0` vanishes
identically for every `u : ℝ`. -/
theorem torusBSpline_zero_eq_zero (d : ℕ) (u : ℝ) :
    torusBSpline d u (0 : Torus d) = 0 := by
  cases d with
  | zero => rfl
  | succ m =>
    rw [torusBSpline_succ]
    have hx : (fun i : Fin (m + 1) ↦ cosCircle ((0 : Torus (m + 1)) i)) = fun _ ↦ (1 : ℝ) := by
      funext i; simp
    rw [hx, peanoBSpline_eq_sortedPeanoBSpline_of_monotone monotone_const]
    rcases m with _ | _ | m
    · exact sortedPeanoBSpline_zero u _
    · rw [sortedPeanoBSpline_one]
      have hnot : ¬ ((1 : ℝ) ≤ u ∧ u < 1) := fun h ↦ by linarith [h.1, h.2]
      simp [hnot]
    · rw [sortedPeanoBSpline_succ_succ]; simp

/-- **Coalescing-knot witness for the pointwise Peano B-spline integrals in Lemma 2.3 and
Proposition 2.5:** at `θ = 0 : Torus d` (`2 ≤ d`), all cosine knots equal `1`, so the pointwise
Peano B-spline integrals evaluate to `0` whereas `E_n(0) = N_d(n) ≠ 0` and
`1 / ∏ i, (1 - 2 r cos 0 + r^2) ≠ 0`. -/
theorem coalescing_knots_peano_integral_counterexample {d : ℕ} (hd : 2 ≤ d) (n : ℕ) {r : ℝ}
    (hr : |r| < 1) :
    (∫ u in (-1 : ℝ)..1, (hPoly d n).eval u * torusBSpline d u 0) = 0 ∧
      l1ShellSum d n 0 ≠ 0 ∧
      (((d - 1)! : ℕ) : ℝ) *
        ∫ u in (-1 : ℝ)..1, (1 / (1 - 2 * r * u + r ^ 2) ^ d) * torusBSpline d u 0 = 0 ∧
      1 / ∏ i : Fin d, (1 - 2 * r * cosCircle ((0 : Torus d) i) + r ^ 2) ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp_rw [torusBSpline_zero_eq_zero, mul_zero, intervalIntegral.integral_zero]
  · rw [l1ShellSum_zero_apply]
    exact Nat.cast_ne_zero.mpr (l1SphereCard_pos (by omega) n).ne'
  · simp_rw [torusBSpline_zero_eq_zero, mul_zero, intervalIntegral.integral_zero, mul_zero]
  · refine div_ne_zero one_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
    exact (one_sub_two_mul_add_sq_pos hr (cosCircle_mem_Icc ((0 : Torus d) i))).ne'

end Papers.arxiv_2208_02167

end
