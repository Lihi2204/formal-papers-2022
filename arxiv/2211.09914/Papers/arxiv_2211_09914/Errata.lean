module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. D. Mireles James, Francis Motta, Vincent
   Naudot, "State dependent delay maps: numerical algorithms and dynamics of projections",
   arXiv:2211.09914, https://arxiv.org/abs/2211.09914, DOI:
   https://doi.org/10.1080/10586458.2024.2337910. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.ChebyshevZeroLebesgue
public import PaperLib.NumericalAnalysis.Approximation.ChebyshevZeroRates
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2211_09914.Basic

import PaperLib.NumericalAnalysis.Approximation.ChebyshevZeroSharpness
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexamples for Source Discrepancies in State-Dependent Delay Maps

This module formalizes unconditionally proved counterexamples, under standard Lean axioms and on
the canonical function-space and Chebyshev-interpolation carriers, for the mathematical
discrepancies recorded in `README.md#formalization-notes` for Mireles James, Motta, and Naudot
(*State dependent delay maps: numerical algorithms and dynamics of projections*,
`arXiv:2211.09914v1`):

1. **Friction-case Lipschitz invariance threshold** (Section 3.2, Proposition 2 `\label{p2}`):
   with $a > 0$, $\tau > 0$, $M > 1$, $K_0 = \sup_{|\xi| \le M} |F(\xi)|$,
   $K_2 = M + \tau K_0 / 2$, and the paper's threshold $\ell = \tau K_0 + a \tau M$, smooth data
   $(F, z)$ and a constant test function $w \in \mathbf{C}^{0,\ell}_0([0, 1/2])$ cause the
   friction integral operator $\mathbb{J}_z(w)$ to violate $|\mathbb{J}_z(w)'(t)| \le \ell$ at an
   interior point $t \in (0, 1/2)$ for every $\varepsilon \in [0, 1/200000]$ (including
   $\varepsilon = 0$ and arbitrarily small $\varepsilon > 0$), so $\mathbb{J}_z(w)$ exits
   $\mathbf{C}^{0,\ell}([0, 1/2])$ unless $\ell \ge \tau K_0 + a \tau K_2$.
2. **Prefactor in the endpoint Chebyshev cotangent sum** (Section 4.1, Lemma 1 and Eq.
   `\eqref{mu}`): the sum $\frac{1}{\pi}\sum_{j=0}^{q-1}\cot\frac{(j+1/2)\pi}{2q}$ equals
   $\frac{q}{\pi} \Lambda_q(1)$ where $\Lambda_q(1)$ is the endpoint Chebyshev-zero Lebesgue value
   `Polynomial.Chebyshev.chebyshevZeroEndpoint q` (misprinting $\frac{1}{q}$ as $\frac{1}{\pi}$);
   it is strictly below $\Lambda_q(1)$ for $1 \le q \le 3$, strictly above $\Lambda_q(1)$ for
   $q \ge 4$, and diverges faster than $\frac{2}{\pi}\log q + 0.9625$ by an unbounded additive gap
   as $q \to \infty$.
3. **Omitted Jackson constant in the first-order Chebyshev error bound** (Section 4.1, Lemma 1):
   even with the true endpoint Lebesgue value $\mu_q = \Lambda_q(1)$, for every $L > 0$ there
   exist $q \ge 2$ and a smooth $g \in \mathbf{C}^{0,L}([0, 1/2])$ with $|g|_1 \le L$ whose
   uniform Chebyshev interpolation error strictly exceeds $\frac{1 + \mu_q}{4q} L$.
4. **Zero nonlinearity boundary case $K_0 = 0$** (Section 4.1, Corollary 1 `\label{1111}`): when
   $F \equiv 0$, one has $K_0 = 0$, yet for every $L > 0$ the smooth function
   $g(t) = \frac{L}{2} e^t \in \mathbf{C}^{0,L}([0, 1/2])$ has strictly positive Chebyshev
   interpolation error for every $q \ge 1$, refuting $|\mathcal{L}_q(g) - g|_0 \le K_0$ unless
   $K_0 > 0$.
5. **Negative-$\varepsilon$ sign and spurious prime in Lemma 2** (Section 4.2, Lemma 2): under
   all hypotheses of Lemma 2 with $0 < |\varepsilon| < 1/(2M)$:
   (a) when $-1/(2M) < \varepsilon < 0$, $|\mathbf{H} \circ W_1 - \mathbf{H} \circ W_2|_1 > 0$
   whereas the paper's unguarded RHS
   $\varepsilon\bigl(\frac{(1+\varepsilon L)k_2}{2} + k_1\bigr)\mathbf{d}(w_1, w_2)$ is
   strictly negative (missing $|\varepsilon|$); and
   (b) even for $\varepsilon > 0$, the literal LHS $|(\mathbf{H} \circ W_1 -
   \mathbf{H} \circ W_2)'|_1$ applies $|\cdot|_1$ to the first derivative (taking a second
   derivative) and violates the bound by an arbitrary factor $C > 0$ for smooth
   $w_1 \in C^\infty \cap \mathbf{C}^{0,L}_0([0, 1/2])$ with large second derivative.

## Main declarations

* `Papers.arxiv_2211_09914.erratum_prop2_friction_lipschitz_counterexample`
* `Papers.arxiv_2211_09914.erratum_muChebyshev_pi_factor`
* `Papers.arxiv_2211_09914.erratum_lemma1_jackson_constant_counterexample`
* `Papers.arxiv_2211_09914.erratum_cor1_zero_K0_counterexample`
* `Papers.arxiv_2211_09914.erratum_lemma2_neg_eps_counterexample`

## Source correspondence

`vn_fm_jmj_arch.tex`:
* Section 3.2, Proposition 2 (`\label{p2}`, lines 1009--1034):
  `erratum_prop2_friction_lipschitz_counterexample`.
* Section 4.1, Lemma 1 and Eq. `\eqref{mu}` (lines 1153--1255):
  `erratum_muChebyshev_pi_factor`, `erratum_lemma1_jackson_constant_counterexample`.
* Section 4.1, Corollary 1 (`\label{1111}`, lines 1296--1316):
  `erratum_cor1_zero_K0_counterexample`.
* Section 4.2, Lemma 2 (lines 1611--1647):
  `erratum_lemma2_neg_eps_counterexample`.
-/

public section

namespace Papers.arxiv_2211_09914

open Filter Set Topology
open scoped Polynomial

/-! ### Shared interval-projection helpers -/

private lemma projIcc_comp_eventuallyEq {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioo a b) :
    (fun s ↦ f (Set.projIcc a b hab s).1) =ᶠ[𝓝 t] f := by
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  rw [Set.projIcc_of_mem hab hs]

private lemma mem_C0LSet_of_hasDerivAt {a b ℓ : ℝ} (hab : a ≤ b) {g : C(Set.Icc a b, ℝ)}
    {G G' : ℝ → ℝ} (hG : ∀ u : Set.Icc a b, g u = G u.1)
    (hd : ∀ t ∈ Set.Ioo a b, HasDerivAt G (G' t) t) (hb : ∀ t ∈ Set.Ioo a b, |G' t| ≤ ℓ) :
    g ∈ C0LSet a b hab ℓ := by
  rw [mem_C0LSet_iff]
  intro t ht
  have hev : (fun s ↦ g (Set.projIcc a b hab s)) =ᶠ[𝓝 t] G := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    rw [hG, Set.projIcc_of_mem hab hs]
  have hdt := (hd t ht).congr_of_eventuallyEq hev
  exact ⟨hdt.differentiableAt, by rw [hdt.deriv]; exact hb t ht⟩

/-! ### Counterexample for the friction-case Lipschitz threshold -/

private noncomputable def frictionErrF (ξ : ℝ) : ℝ := 300 * ξ

private noncomputable def frictionErrZ (u : ℝ) : ℝ :=
  2 - 4 * Real.sin (2 * Real.pi * u) ^ 16

private lemma frictionErrF_supAbsOn : supAbsOn 2 frictionErrF = 600 := by
  rw [supAbsOn_def]
  have hcont : Continuous frictionErrF := by
    change Continuous (fun ξ : ℝ ↦ 300 * ξ); exact continuous_const.mul continuous_id
  refine le_antisymm (csSup_le ⟨|frictionErrF 2|, ⟨2, by norm_num, rfl⟩⟩ ?_)
    (le_csSup (isCompact_Icc.image hcont.abs).bddAbove
      ⟨2, by norm_num, by dsimp [frictionErrF]; norm_num⟩)
  rintro _ ⟨ξ, hξ, rfl⟩
  have habs : |ξ| ≤ 2 := abs_le.mpr (Set.mem_Icc.mp hξ)
  dsimp [frictionErrF]; rw [abs_mul, abs_of_nonneg (by norm_num)]; linarith

private lemma frictionErrZ_abs_le (u : ℝ) : |frictionErrZ u| ≤ 2 := by
  dsimp [frictionErrZ]
  have hsq : Real.sin (2 * Real.pi * u) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * u), sq_nonneg (Real.cos (2 * Real.pi * u))]
  have hpow : Real.sin (2 * Real.pi * u) ^ 16 ≤ 1 := by
    rw [show (16 : ℕ) = 2 * 8 by norm_num, pow_mul]; exact pow_le_one₀ (sq_nonneg _) hsq
  exact abs_le.mpr ⟨by linarith,
    by linarith [show 0 ≤ Real.sin (2 * Real.pi * u) ^ 16 by positivity]⟩

private lemma frictionErrZ_hasDerivAt (u : ℝ) :
    HasDerivAt frictionErrZ
      (-128 * Real.pi * Real.sin (2 * Real.pi * u) ^ 15 * Real.cos (2 * Real.pi * u)) u := by
  have hlin : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x) (2 * Real.pi) u := by
    simpa using (hasDerivAt_id u).const_mul (2 * Real.pi)
  have hsin := (Real.hasDerivAt_sin (2 * Real.pi * u)).comp u hlin
  exact ((hasDerivAt_const u (2 : ℝ)).sub ((hsin.pow 16).const_mul (4 : ℝ))).congr_deriv
    (by simp only [Function.comp_apply]; ring)

private lemma frictionErrZ_deriv_bound (u : ℝ) :
    |-128 * Real.pi * Real.sin (2 * Real.pi * u) ^ 15 * Real.cos (2 * Real.pi * u)| ≤ 512 := by
  have hprod : |Real.sin (2 * Real.pi * u)| ^ 15 * |Real.cos (2 * Real.pi * u)| ≤ 1 :=
    (mul_le_mul (pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _))
      (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans (by norm_num)
  have hrew : |-128 * Real.pi * Real.sin (2 * Real.pi * u) ^ 15 * Real.cos (2 * Real.pi * u)| =
      128 * Real.pi * (|Real.sin (2 * Real.pi * u)| ^ 15 * |Real.cos (2 * Real.pi * u)|) := by
    rw [abs_mul, abs_mul, abs_mul, abs_pow, show |(-128 : ℝ)| = 128 by norm_num,
      abs_of_pos Real.pi_pos]; ring
  rw [hrew]; nlinarith [Real.pi_lt_four, Real.pi_pos]

private lemma frictionErrZ_lipschitz (x y : ℝ) :
    |frictionErrZ x - frictionErrZ y| ≤ 512 * |x - y| := by
  simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun u _ ↦ (frictionErrZ_hasDerivAt u).differentiableAt)
    (fun u _ ↦ by
      simpa [Real.norm_eq_abs, (frictionErrZ_hasDerivAt u).deriv] using
        frictionErrZ_deriv_bound u)
    (Set.mem_univ y) (Set.mem_univ x)

private lemma frictionErrZ_sub_one (u : ℝ) : frictionErrZ (u - 1) = frictionErrZ u := by
  dsimp [frictionErrZ]
  rw [show 2 * Real.pi * (u - 1) = 2 * Real.pi * u - 2 * Real.pi by ring, Real.sin_sub_two_pi]

private lemma frictionErrZ_ge_on_Icc_sixth {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (1 / 6)) :
    (3 / 2 : ℝ) ≤ frictionErrZ (u - 1) := by
  rw [frictionErrZ_sub_one]; dsimp [frictionErrZ]
  have hsin_nn : 0 ≤ Real.sin (2 * Real.pi * u) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by nlinarith [hu.1, Real.pi_pos]) (by nlinarith [hu.2, Real.pi_pos])
  have hsin_le : Real.sin (2 * Real.pi * u) ≤ Real.sqrt 3 / 2 := by
    rw [← Real.sin_pi_div_three]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [hu.1, Real.pi_pos])
      (by linarith [Real.pi_pos]) (by nlinarith [hu.2, Real.pi_pos])
  have hsq : Real.sin (2 * Real.pi * u) ^ 2 ≤ 3 / 4 := by
    have := pow_le_pow_left₀ hsin_nn hsin_le 2
    rw [div_pow, Real.sq_sqrt (by norm_num)] at this; linarith
  have hpow16 : Real.sin (2 * Real.pi * u) ^ 16 ≤ 1 / 8 := by
    rw [show (16 : ℕ) = 2 * 8 by norm_num, pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) hsq 8).trans (by norm_num)
  linarith

/-- Smooth genuine-carrier counterexample showing that when $a > 0$, $M > 1$, $\tau > 0$,
$K_0 = \sup_{|\xi| \le M} |F(\xi)|$, $K_2 = M + \tau K_0 / 2$, and $\ell = \tau K_0 + a \tau M$,
there exist $C^\infty$ data $(F, z)$ with $|z| \le M$ and $z|_{[-3/2, 0]} \in
\mathbf{C}^{0,\ell}([-3/2, 0])$ and a constant function
$w \in \mathbf{C}^{0,\ell}_0([0, 1/2])$ such that for every
$\varepsilon \in [0, 1 / 200000]$ (covering both $\varepsilon = 0$ and arbitrarily small
$\varepsilon > 0$), the delayed argument stays in $[-3/2, 0]$ while the friction integral map
$\mathbb{J}_z(w)$ has derivative strictly larger than $\ell$ in absolute value at $t = 1/4$ and
fails to belong to $\mathbf{C}^{0,\ell}([0, 1/2])$. -/
theorem erratum_prop2_friction_lipschitz_counterexample :
    ∃ (τ a M : ℝ) (F z : ℝ → ℝ) (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
      (w : C0LZeroFun (z 0) (M + τ * supAbsOn M F / 2) (τ * supAbsOn M F + a * τ * M)),
      0 < τ ∧ 0 < a ∧ 1 < M ∧
      ContDiff ℝ (⊤ : ℕ∞) F ∧ ContDiff ℝ (⊤ : ℕ∞) z ∧
      (∀ t : Set.Icc (-3 / 2 : ℝ) 0, zIcc t = z t.1) ∧
      (∀ u : ℝ, |z u| ≤ M) ∧
      zIcc ∈ C0LSet (-3 / 2) 0 (by norm_num) (τ * supAbsOn M F + a * τ * M) ∧
      ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 200000),
        (∀ s : Set.Icc (0 : ℝ) (1 / 2), s.1 - 1 + ε * w s ∈ Set.Icc (-3 / 2 : ℝ) 0) ∧
        (∃ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
          τ * supAbsOn M F + a * τ * M <
            |deriv (fun s ↦ z 0 * Real.exp (-a * τ * s) +
              τ * ∫ u in (0 : ℝ)..s, Real.exp (a * τ * (u - s)) *
                F (z (u - 1 + ε * w (Set.projIcc 0 (1 / 2) (by norm_num) u)))) t|) ∧
        ∃ J : C(Set.Icc (0 : ℝ) (1 / 2), ℝ),
          (∀ t : Set.Icc (0 : ℝ) (1 / 2),
            J t = z 0 * Real.exp (-a * τ * t.1) +
              τ * ∫ u in (0 : ℝ)..t.1, Real.exp (a * τ * (u - t.1)) *
                F (z (u - 1 + ε * w (Set.projIcc 0 (1 / 2) (by norm_num) u)))) ∧
          J ∉ C0LSet 0 (1 / 2) (by norm_num) (τ * supAbsOn M F + a * τ * M) ∧
          J ∉ C0LZeroSet (z 0) (M + τ * supAbsOn M F / 2)
            (τ * supAbsOn M F + a * τ * M) := by
  have hF_cd : ContDiff ℝ (⊤ : ℕ∞) frictionErrF := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun ξ : ℝ ↦ 300 * ξ); fun_prop
  have hz_cd : ContDiff ℝ (⊤ : ℕ∞) frictionErrZ := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ 2 - 4 * Real.sin (2 * Real.pi * u) ^ 16); fun_prop
  let zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ) :=
    ⟨fun t ↦ frictionErrZ t.1, hz_cd.continuous.comp continuous_subtype_val⟩
  have hK0 : supAbsOn 2 frictionErrF = 600 := frictionErrF_supAbsOn
  have hz0 : frictionErrZ 0 = 2 := by simp [frictionErrZ]
  have hℓ_eq : (1 : ℝ) * supAbsOn 2 frictionErrF + 1 * 1 * 2 = 602 := by rw [hK0]; norm_num
  have hK2_eq : (2 : ℝ) + 1 * supAbsOn 2 frictionErrF / 2 = 302 := by rw [hK0]; norm_num
  have hzIcc_mem : zIcc ∈ C0LSet (-3 / 2) 0 (by norm_num)
      ((1 : ℝ) * supAbsOn 2 frictionErrF + 1 * 1 * 2) :=
    mem_C0LSet_of_hasDerivAt (by norm_num) (fun _ ↦ rfl) (fun t _ ↦ frictionErrZ_hasDerivAt t)
      fun t _ ↦ (frictionErrZ_deriv_bound t).trans (by rw [hℓ_eq]; norm_num)
  let w : C0LZeroFun (frictionErrZ 0) (2 + 1 * supAbsOn 2 frictionErrF / 2)
      (1 * supAbsOn 2 frictionErrF + 1 * 1 * 2) :=
    { toContinuousMap := ContinuousMap.const (Set.Icc (0 : ℝ) (1 / 2)) (frictionErrZ 0)
      mem_C0L := const_mem_C0LSet (by norm_num) (by linarith [hℓ_eq]) (frictionErrZ 0)
      map_zero' := rfl
      abs_le' := fun _ ↦ by simp only [ContinuousMap.const_apply, hz0, hK2_eq]; norm_num }
  refine ⟨1, 1, 2, frictionErrF, frictionErrZ, zIcc, w, by norm_num, by norm_num, by norm_num,
    hF_cd, hz_cd, fun _ ↦ rfl, frictionErrZ_abs_le, hzIcc_mem, ?_⟩
  intro ε hε
  rw [Set.mem_Icc] at hε
  have hw_val : ∀ u : ℝ, w (Set.projIcc 0 (1 / 2) (by norm_num) u) = 2 := fun _ ↦ hz0
  have hdelay : ∀ s : Set.Icc (0 : ℝ) (1 / 2),
      s.1 - 1 + ε * w s ∈ Set.Icc (-3 / 2 : ℝ) 0 := fun s ↦ by
    have hws : w s = 2 := hz0
    rw [hws, Set.mem_Icc]; exact ⟨by linarith [s.2.1, hε.1], by linarith [s.2.2, hε.2]⟩
  let G : ℝ → ℝ := fun u ↦
    frictionErrF (frictionErrZ (u - 1 + ε * w (Set.projIcc 0 (1 / 2) (by norm_num) u)))
  have hG_eq : ∀ u : ℝ, G u = 300 * frictionErrZ (u - 1 + 2 * ε) := fun u ↦ by
    dsimp [G, frictionErrF]; rw [hw_val u, mul_comm ε 2]
  have hG_cont : Continuous G := by
    rw [funext hG_eq]; exact continuous_const.mul (hz_cd.continuous.comp (by fun_prop))
  let Jraw : ℝ → ℝ := fun s ↦ frictionErrZ 0 * Real.exp (-1 * 1 * s) +
    1 * ∫ u in (0 : ℝ)..s, Real.exp (1 * 1 * (u - s)) * G u
  have hJraw_factor : ∀ s : ℝ,
      Jraw s = Real.exp (-s) * (2 + ∫ u in (0 : ℝ)..s, Real.exp u * G u) := fun s ↦ by
    dsimp [Jraw]
    rw [hz0, show (-1 : ℝ) * 1 * s = -s by ring, one_mul, mul_add, mul_comm 2 (Real.exp (-s))]
    congr 1
    have hint_eq : (fun u ↦ Real.exp (1 * 1 * (u - s)) * G u) =
        fun u ↦ Real.exp (-s) * (Real.exp u * G u) := by
      ext u; rw [show (1 : ℝ) * 1 * (u - s) = -s + u by ring, Real.exp_add, mul_assoc]
    rw [hint_eq, intervalIntegral.integral_const_mul]
  have hJraw_hasDeriv : ∀ t : ℝ, HasDerivAt Jraw (-Jraw t + G t) t := fun t ↦ by
    have hint_deriv := ((Real.continuous_exp.mul hG_cont).integral_hasStrictDerivAt
      0 t).hasDerivAt.const_add (2 : ℝ)
    change HasDerivAt (fun s ↦ 2 + ∫ u in (0 : ℝ)..s, Real.exp u * G u)
      (Real.exp t * G t) t at hint_deriv
    have hexp_deriv : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
      ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).congr_deriv (by ring)
    have hev : Jraw =ᶠ[𝓝 t]
        (fun s ↦ Real.exp (-s)) * fun s ↦ 2 + ∫ u in (0 : ℝ)..s, Real.exp u * G u :=
      Filter.Eventually.of_forall fun s ↦ by dsimp [Pi.mul_apply]; exact hJraw_factor s
    refine ((hexp_deriv.mul hint_deriv).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [hJraw_factor t]
    have hexp_cancel : Real.exp (-t) * (Real.exp t * G t) = G t := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    linarith [hexp_cancel]
  have hG_pert : ∀ u : ℝ, |G u - 300 * frictionErrZ (u - 1)| ≤ 2 := fun u ↦ by
    rw [hG_eq u, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num)]
    have hlip := frictionErrZ_lipschitz (u - 1 + 2 * ε) (u - 1)
    rw [show u - 1 + 2 * ε - (u - 1) = 2 * ε by ring,
      abs_of_nonneg (show (0 : ℝ) ≤ 2 * ε by linarith [hε.1])] at hlip
    linarith [hlip, hε.2]
  have hexp_quarter : (3 / 4 : ℝ) ≤ Real.exp (-1 / 4) := by
    linarith [Real.add_one_le_exp (-1 / 4 : ℝ)]
  let integrand : ℝ → ℝ := fun u ↦ Real.exp (1 * 1 * (u - 1 / 4)) * G u
  have hint_cont : Continuous integrand :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).mul
      hG_cont
  have hint1 : (56 : ℝ) ≤ ∫ u in (0 : ℝ)..(1 / 6), integrand u := by
    rw [show (56 : ℝ) = ∫ _ in (0 : ℝ)..(1 / 6), (336 : ℝ) by simp; norm_num]
    refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (hint_cont.intervalIntegrable _ _) fun u hu ↦ ?_
    have hGu_ge : 448 ≤ G u := by
      linarith [frictionErrZ_ge_on_Icc_sixth hu, (abs_le.mp (hG_pert u)).1]
    have hexp_ge : (3 / 4 : ℝ) ≤ Real.exp (1 * 1 * (u - 1 / 4)) :=
      hexp_quarter.trans (Real.exp_le_exp.mpr (by linarith [hu.1]))
    dsimp [integrand]; nlinarith [Real.exp_pos (1 * 1 * (u - 1 / 4))]
  have hint2 : (-50 : ℝ) ≤ ∫ u in (1 / 6 : ℝ)..(1 / 4), integrand u := by
    rw [show (-50 : ℝ) = ∫ _ in (1 / 6 : ℝ)..(1 / 4), (-600 : ℝ) by simp; norm_num]
    refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (hint_cont.intervalIntegrable _ _) fun u hu ↦ ?_
    have hGu_ge : -600 ≤ G u := by
      rw [hG_eq u]; linarith [(abs_le.mp (frictionErrZ_abs_le (u - 1 + 2 * ε))).1]
    have hexp_le : Real.exp (1 * 1 * (u - 1 / 4)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [hu.2])
    dsimp [integrand]; nlinarith [(Real.exp_pos (1 * 1 * (u - 1 / 4))).le]
  have hint_sum := intervalIntegral.integral_add_adjacent_intervals
    (hint_cont.intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) (1 / 6))
    (hint_cont.intervalIntegrable (μ := MeasureTheory.volume) (1 / 6 : ℝ) (1 / 4))
  have hJ_quarter : (15 / 2 : ℝ) ≤ Jraw (1 / 4) := by
    dsimp [Jraw]; rw [hz0, show (-1 : ℝ) * 1 * (1 / 4) = -1 / 4 by ring, one_mul]
    change (15 / 2 : ℝ) ≤ 2 * Real.exp (-1 / 4) + ∫ u in (0 : ℝ)..(1 / 4), integrand u
    rw [← hint_sum]; linarith [hexp_quarter, hint1, hint2]
  have hG_quarter : G (1 / 4) ≤ -598 := by
    have hz_q : frictionErrZ (1 / 4 - 1) = -2 := by
      rw [frictionErrZ_sub_one]; dsimp [frictionErrZ]
      rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]; norm_num
    linarith [(abs_le.mp (hG_pert (1 / 4))).2, hz_q]
  have hderiv_gt : (1 : ℝ) * supAbsOn 2 frictionErrF + 1 * 1 * 2 < |deriv Jraw (1 / 4)| := by
    rw [(hJraw_hasDeriv (1 / 4)).deriv, hℓ_eq]
    have hneg : -Jraw (1 / 4) + G (1 / 4) ≤ -605.5 := by linarith [hJ_quarter, hG_quarter]
    exact (by norm_num : (602 : ℝ) < 605.5).trans_le (le_abs.mpr (Or.inr (by linarith)))
  have hJraw_cont : Continuous Jraw :=
    Differentiable.continuous fun t ↦ (hJraw_hasDeriv t).differentiableAt
  let JIcc : C(Set.Icc (0 : ℝ) (1 / 2), ℝ) :=
    ⟨fun t ↦ Jraw t.1, hJraw_cont.comp continuous_subtype_val⟩
  have hJIcc_not_mem : JIcc ∉ C0LSet 0 (1 / 2) (by norm_num)
      ((1 : ℝ) * supAbsOn 2 frictionErrF + 1 * 1 * 2) := by
    rw [mem_C0LSet_iff]; intro hmem
    have ht_mem : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := by norm_num
    have hd_eq : deriv (fun s ↦ JIcc (Set.projIcc 0 (1 / 2) (by norm_num) s)) (1 / 4) =
        deriv Jraw (1 / 4) :=
      ((hJraw_hasDeriv (1 / 4)).congr_of_eventuallyEq
        (projIcc_comp_eventuallyEq (by norm_num) Jraw ht_mem)).deriv.trans
        (hJraw_hasDeriv (1 / 4)).deriv.symm
    have hbd := (hmem (1 / 4) ht_mem).2
    rw [hd_eq] at hbd
    linarith [hderiv_gt, hbd]
  refine ⟨hdelay, ⟨1 / 4, by norm_num, hderiv_gt⟩, JIcc, fun _ ↦ rfl, hJIcc_not_mem, ?_⟩
  intro hmem0; rw [mem_C0LZeroSet_iff] at hmem0; exact hJIcc_not_mem hmem0.1

/-! ### Endpoint Chebyshev cotangent prefactor and Jackson-constant sharpness -/

private lemma one_le_chebyshevZeroEndpoint {q : ℕ} (hq : 1 ≤ q) :
    1 ≤ Polynomial.Chebyshev.chebyshevZeroEndpoint q := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, q = n + 1 := ⟨q - 1, (Nat.sub_add_cancel hq).symm⟩
  rw [← Polynomial.Chebyshev.lebesgueFunction_chebyshevZero_one_eq_endpoint n,
    Lagrange.lebesgueFunction_apply]
  have hp_mem : (1 : ℝ[X]) ∈ Polynomial.degreeLE ℝ n :=
    Polynomial.mem_degreeLE.mpr (Polynomial.degree_one_le.trans (by simp))
  have heval := congr_arg (fun f : C(Set.Icc (-1 : ℝ) 1, ℝ) ↦ f ⟨1, by norm_num⟩)
    (Lagrange.nodalProjector_toContinuousMapOn (Polynomial.Chebyshev.chebyshevZeroNode_mem_Icc n)
      (Polynomial.Chebyshev.injective_chebyshevZeroNode n) hp_mem)
  rw [Lagrange.nodalProjector_apply] at heval
  simp only [Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply,
    Polynomial.eval_one, one_mul] at heval
  calc (1 : ℝ) = |∑ j : Fin (n + 1), (Lagrange.basis Finset.univ
        (Polynomial.Chebyshev.chebyshevZeroNode n) j).eval 1| := by rw [heval, abs_one]
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _

/-- Exact algebraic relation and asymptotic divergence for the cotangent sum with prefactor
$1 / \pi$: for every $q \in \mathbb{N}$,
$\frac{1}{\pi} \sum_{j=0}^{q-1} (\tan \frac{(j + 1/2)\pi}{2q})^{-1} =
\frac{q}{\pi} \Lambda_q(1)$ where $\Lambda_q(1)$ is
`Polynomial.Chebyshev.chebyshevZeroEndpoint q` (equal to the true right-endpoint Lebesgue value
`Lagrange.lebesgueFunction (-1) 1 (Polynomial.Chebyshev.chebyshevZeroNode (q - 1)) 1` for
$q \ge 1$). Consequently, this sum is strictly smaller than $\Lambda_q(1)$ for $1 \le q \le 3$,
strictly larger than $\Lambda_q(1)$ for $q \ge 4$, and exceeds $\frac{2}{\pi} \log q + 0.9625$ by
an unbounded gap as $q \to \infty$. -/
theorem erratum_muChebyshev_pi_factor :
    (∀ q : ℕ,
      (1 / Real.pi) * ∑ j : Fin q,
          (Real.tan (((j : ℝ) + 1 / 2) * Real.pi / (2 * (q : ℝ))))⁻¹ =
        ((q : ℝ) / Real.pi) * Polynomial.Chebyshev.chebyshevZeroEndpoint q) ∧
    (∀ q : ℕ, 1 ≤ q →
      Lagrange.lebesgueFunction (-1) 1 (Polynomial.Chebyshev.chebyshevZeroNode (q - 1))
        ⟨1, by norm_num⟩ = Polynomial.Chebyshev.chebyshevZeroEndpoint q) ∧
    (∀ q : ℕ, 1 ≤ q → q ≤ 3 →
      (1 / Real.pi) * ∑ j : Fin q,
          (Real.tan (((j : ℝ) + 1 / 2) * Real.pi / (2 * (q : ℝ))))⁻¹ <
        Polynomial.Chebyshev.chebyshevZeroEndpoint q) ∧
    (∀ q : ℕ, 4 ≤ q →
      Polynomial.Chebyshev.chebyshevZeroEndpoint q <
        (1 / Real.pi) * ∑ j : Fin q,
          (Real.tan (((j : ℝ) + 1 / 2) * Real.pi / (2 * (q : ℝ))))⁻¹) ∧
    Tendsto (fun q : ℕ ↦
      (1 / Real.pi) * (∑ j : Fin q,
          (Real.tan (((j : ℝ) + 1 / 2) * Real.pi / (2 * (q : ℝ))))⁻¹) -
        ((2 / Real.pi) * Real.log (q : ℝ) + (0.9625 : ℝ))) atTop atTop := by
  have hid : ∀ q : ℕ,
      (1 / Real.pi) * ∑ j : Fin q,
          (Real.tan (((j : ℝ) + 1 / 2) * Real.pi / (2 * (q : ℝ))))⁻¹ =
        ((q : ℝ) / Real.pi) * Polynomial.Chebyshev.chebyshevZeroEndpoint q := fun q ↦ by
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    · have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
      rw [Polynomial.Chebyshev.chebyshevZeroEndpoint_eq_sum_cot]
      have hsum : (∑ j : Fin q, (Real.tan (((j : ℝ) + 1 / 2) * Real.pi / (2 * (q : ℝ))))⁻¹) =
          ∑ j : Fin q, (Real.tan (((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (4 * (q : ℝ))))⁻¹ :=
        Finset.sum_congr rfl fun j _ ↦ by congr 2; field_simp [hqR]; ring
      rw [hsum]; field_simp [hqR, Real.pi_pos.ne']
  refine ⟨hid, ?_, ?_, ?_, ?_⟩
  · intro q hq
    simpa [Nat.sub_add_cancel hq] using
      Polynomial.Chebyshev.lebesgueFunction_chebyshevZero_one_eq_endpoint (q - 1)
  · intro q hq1 hq3; rw [hid q]
    have hmu := lt_of_lt_of_le one_pos (one_le_chebyshevZeroEndpoint hq1)
    have hq3' : (q : ℝ) ≤ 3 := by exact_mod_cast hq3
    have hratio : (q : ℝ) / Real.pi < 1 :=
      (div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
    nlinarith
  · intro q hq4; rw [hid q]
    have hmu := lt_of_lt_of_le one_pos (one_le_chebyshevZeroEndpoint (q := q) (by omega))
    have hq4' : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq4
    have hratio : 1 < (q : ℝ) / Real.pi :=
      (one_lt_div Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
    nlinarith
  · refine tendsto_atTop_mono' atTop ?_
      ((tendsto_natCast_atTop_atTop.atTop_div_const (by positivity)).atTop_add
        tendsto_const_nhds :
        Tendsto (fun q : ℕ ↦
          (q : ℝ) / (2 * Real.pi) - ((2 * Real.log 4) / Real.pi + (0.9625 : ℝ))) atTop atTop)
    filter_upwards [eventually_ge_atTop 1] with q hq
    rw [hid q]
    have hmu1 := one_le_chebyshevZeroEndpoint hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hlog : Real.log (q : ℝ) - Real.log 4 ≤ (q : ℝ) / 4 - 1 := by
      simpa [Real.log_div hq_pos.ne' (by norm_num : (4 : ℝ) ≠ 0)] using
        Real.log_le_sub_one_of_pos (by positivity : 0 < (q : ℝ) / 4)
    have hlog2 : (2 / Real.pi) * Real.log (q : ℝ) ≤
        (q : ℝ) / (2 * Real.pi) + (2 * Real.log 4) / Real.pi := by
      have hmul := mul_le_mul_of_nonneg_right
        (by linarith : 2 * Real.log (q : ℝ) ≤ (q : ℝ) * 2⁻¹ + 2 * Real.log 4)
        (inv_nonneg.mpr Real.pi_pos.le)
      have h1 : (2 / Real.pi) * Real.log (q : ℝ) = (2 * Real.log (q : ℝ)) * Real.pi⁻¹ := by ring
      have h2 : (q : ℝ) / (2 * Real.pi) + (2 * Real.log 4) / Real.pi =
          ((q : ℝ) * 2⁻¹ + 2 * Real.log 4) * Real.pi⁻¹ := by ring
      linarith
    have hq_le : (q : ℝ) / Real.pi ≤
        ((q : ℝ) / Real.pi) * Polynomial.Chebyshev.chebyshevZeroEndpoint q :=
      le_mul_of_one_le_right (by positivity) hmu1
    have hq_split : (q : ℝ) / Real.pi = 2 * ((q : ℝ) / (2 * Real.pi)) := by ring
    linarith

/-- Smooth genuine-carrier counterexample on $[0, 1/2]$ showing that even with the true endpoint
Chebyshev-zero Lebesgue value $\mu_q = \Lambda_q(1)$
(`Polynomial.Chebyshev.chebyshevZeroEndpoint`),
for every $L > 0$ there exist $q \ge 2$ and a $C^\infty$ function $G : \mathbb{R} \to \mathbb{R}$
whose restriction $g \in \mathbf{C}^{0,L}([0, 1/2])$ satisfies $|g|_1 \le L$, yet its uniform
Chebyshev-zero interpolation error on $[0, 1/2]$ strictly exceeds $\frac{1 + \mu_q}{4q} L$ (and
hence strictly exceeds $\frac{1 + \mu_q}{4q} |g|_1$), confirming the necessity of Jackson's
universal multiplicative constant. -/
theorem erratum_lemma1_jackson_constant_counterexample {L : ℝ} (hL : 0 < L) :
    ∃ (q : ℕ) (G : ℝ → ℝ) (g : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)),
      2 ≤ q ∧ ContDiff ℝ (⊤ : ℕ∞) G ∧
      (∀ t : Set.Icc (0 : ℝ) (1 / 2), g t = G t.1) ∧
      g ∈ C0LSet 0 (1 / 2) (by norm_num) L ∧
      derivSupNorm 0 (1 / 2) (by norm_num) g ≤ L ∧
      (1 + Polynomial.Chebyshev.chebyshevZeroEndpoint q) / (4 * (q : ℝ)) *
          derivSupNorm 0 (1 / 2) (by norm_num) g ≤
        (1 + Polynomial.Chebyshev.chebyshevZeroEndpoint q) / (4 * (q : ℝ)) * L ∧
      (1 + Polynomial.Chebyshev.chebyshevZeroEndpoint q) / (4 * (q : ℝ)) * L <
        ‖Polynomial.Chebyshev.affineChebyshevZeroProjector 0 (1 / 2) (by norm_num) (q - 1) g -
          g‖ := by
  obtain ⟨q, f, hf_cd, hq2, hf_deriv, hgap⟩ :=
    Polynomial.Chebyshev.exists_smooth_chebyshevZeroProjector_gap
  let G : ℝ → ℝ := fun t ↦ (L / 4) * f (4 * t - 1)
  have hG_cd : ContDiff ℝ (⊤ : ℕ∞) G := contDiff_const.mul (hf_cd.comp (by fun_prop))
  let g : C(Set.Icc (0 : ℝ) (1 / 2), ℝ) :=
    ⟨fun t ↦ G t.1, hG_cd.continuous.comp continuous_subtype_val⟩
  have hG_hasDeriv : ∀ t : ℝ, HasDerivAt G (L * deriv f (4 * t - 1)) t := fun t ↦ by
    have haff : HasDerivAt (fun s : ℝ ↦ 4 * s - 1) 4 t := by
      simpa using ((hasDerivAt_id t).const_mul (4 : ℝ)).sub_const 1
    have hf_at := ((hf_cd.differentiable (by simp)) (4 * t - 1)).hasDerivAt
    exact ((hf_at.comp t haff).const_mul (L / 4)).congr_deriv (by ring)
  have hg_mem : g ∈ C0LSet 0 (1 / 2) (by norm_num) L :=
    mem_C0LSet_of_hasDerivAt (by norm_num) (fun _ ↦ rfl) (fun t _ ↦ hG_hasDeriv t) fun t _ ↦ by
      rw [abs_mul, abs_of_pos hL]; nlinarith [hf_deriv (4 * t - 1)]
  have hg_sup_le : derivSupNorm 0 (1 / 2) (by norm_num) g ≤ L :=
    derivSupNorm_le (by norm_num) fun t ht ↦ ((mem_C0LSet_iff.mp hg_mem) t ht).2
  have hmu_pos : 0 ≤ (1 + Polynomial.Chebyshev.chebyshevZeroEndpoint q) / (4 * (q : ℝ)) := by
    have hq1 : 1 ≤ q := Nat.le_trans (by decide) hq2
    have := one_le_chebyshevZeroEndpoint hq1
    positivity
  let fc : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ f x.1, hf_cd.continuous.comp continuous_subtype_val⟩
  have hpull : Polynomial.Chebyshev.affinePullbackEquiv 0 (1 / 2) (by norm_num) g =
      (L / 4 : ℝ) • fc := by
    ext u; rw [Polynomial.Chebyshev.affinePullbackEquiv_apply]
    simp only [ContinuousMap.smul_apply, smul_eq_mul]; dsimp [g, G, fc]; congr 2; ring
  have hnorm_eq :
      ‖Polynomial.Chebyshev.affineChebyshevZeroProjector 0 (1 / 2) (by norm_num) (q - 1) g - g‖ =
        (L / 4) * ‖fc - Polynomial.Chebyshev.chebyshevZeroProjector (q - 1) fc‖ := by
    rw [norm_sub_rev,
      ← (Polynomial.Chebyshev.affinePullbackEquiv 0 (1 / 2) (by norm_num)).norm_map,
      map_sub, Polynomial.Chebyshev.affineChebyshevZeroProjector_pullback, hpull, map_smul,
      ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  refine ⟨q, G, g, hq2, hG_cd, fun _ ↦ rfl, hg_mem, hg_sup_le,
    mul_le_mul_of_nonneg_left hg_sup_le hmu_pos, ?_⟩
  rw [hnorm_eq]
  exact lt_of_eq_of_lt (by ring) (mul_lt_mul_of_pos_left hgap (by positivity : 0 < L / 4))

/-! ### Counterexample for the zero-nonlinearity boundary case $K_0 = 0$ -/

private lemma not_forall_eval_eq_mul_exp :
    ∀ (n : ℕ) (p : ℝ[X]), p.natDegree ≤ n → ∀ {c : ℝ}, c ≠ 0 →
      ¬ ∀ u ∈ Set.Ioo (-1 : ℝ) 1, p.eval u = c * Real.exp ((u + 1) / 4)
  | 0, p, hn, c, hc, h => by
      have hpC := Polynomial.eq_C_of_natDegree_le_zero hn
      have h0 := h 0 (by norm_num); have h1 := h (1 / 2) (by norm_num)
      rw [hpC, Polynomial.eval_C] at h0 h1
      have harg := Real.exp_injective (mul_left_cancel₀ hc (h0.symm.trans h1))
      norm_num at harg
  | n + 1, p, hn, c, hc, h => by
      have hdeg : p.derivative.natDegree ≤ n := by
        have := Polynomial.natDegree_derivative_le p; omega
      refine not_forall_eval_eq_mul_exp n p.derivative hdeg (c := c / 4)
        (div_ne_zero hc (by norm_num)) fun u hu ↦ ?_
      have hev : (fun x ↦ p.eval x) =ᶠ[𝓝 u] fun x ↦ c * Real.exp ((x + 1) / 4) := by
        filter_upwards [Ioo_mem_nhds hu.1 hu.2] with x hx; exact h x hx
      have hlin : HasDerivAt (fun x : ℝ ↦ (x + 1) / 4) (1 / 4) u :=
        ((hasDerivAt_id u).add_const 1).div_const 4
      have hdexp : HasDerivAt (fun x ↦ c * Real.exp ((x + 1) / 4))
          ((c / 4) * Real.exp ((u + 1) / 4)) u := by
        refine ((Real.hasDerivAt_exp ((u + 1) / 4)).comp u hlin |>.const_mul c).congr_deriv ?_
        ring
      exact (p.hasDerivAt u).unique (hdexp.congr_of_eventuallyEq hev)

/-- Smooth genuine-carrier counterexample showing that when $F \equiv 0$, so
$K_0 = \sup_{|\xi| \le M} |F(\xi)| = 0$, for every $M > 1$ and $L > 0$ the $C^\infty$ function
$G(t) = \frac{L}{2} e^t$ defines an element $g \in \mathbf{C}^{0,L}([0, 1/2])$ whose uniform
Chebyshev-zero interpolation error on $[0, 1/2]$ is strictly positive for every $q \ge 1$ (in
particular for all $q > 1$), refuting the existence of a threshold $q_0 > 1$ above which
$\|\mathcal{L}_q(g) - g\| \le K_0$ holds uniformly on $\mathbf{C}^{0,L}([0, 1/2])$. -/
theorem erratum_cor1_zero_K0_counterexample {M L : ℝ} (hM : 1 < M) (hL : 0 < L) :
    supAbsOn M (fun _ : ℝ ↦ (0 : ℝ)) = 0 ∧
    (∃ (G : ℝ → ℝ) (g : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)),
      ContDiff ℝ (⊤ : ℕ∞) G ∧
      (∀ t : Set.Icc (0 : ℝ) (1 / 2), g t = G t.1) ∧
      g ∈ C0LSet 0 (1 / 2) (by norm_num) L ∧
      ∀ q : ℕ, 1 ≤ q →
        supAbsOn M (fun _ : ℝ ↦ (0 : ℝ)) <
          ‖Polynomial.Chebyshev.affineChebyshevZeroProjector 0 (1 / 2) (by norm_num) (q - 1) g -
            g‖) ∧
    ¬ ∃ q₀ : ℕ, 1 < q₀ ∧ ∀ q ≥ q₀, ∀ g ∈ C0LSet 0 (1 / 2) (by norm_num) L,
      ‖Polynomial.Chebyshev.affineChebyshevZeroProjector 0 (1 / 2) (by norm_num) (q - 1) g - g‖ ≤
        supAbsOn M (fun _ : ℝ ↦ (0 : ℝ)) := by
  have hK0 : supAbsOn M (fun _ : ℝ ↦ (0 : ℝ)) = 0 := by
    refine le_antisymm ?_ (supAbsOn_nonneg (by linarith) _)
    rw [supAbsOn_def]
    refine csSup_le ⟨|(0 : ℝ)|, ⟨0, ⟨by linarith, by linarith⟩, rfl⟩⟩ ?_
    rintro _ ⟨_, _, rfl⟩; simp
  let G : ℝ → ℝ := fun t ↦ (L / 2) * Real.exp t
  have hG_cd : ContDiff ℝ (⊤ : ℕ∞) G := by dsimp [G]; fun_prop
  let g : C(Set.Icc (0 : ℝ) (1 / 2), ℝ) :=
    ⟨fun t ↦ G t.1, hG_cd.continuous.comp continuous_subtype_val⟩
  have hg_mem : g ∈ C0LSet 0 (1 / 2) (by norm_num) L :=
    mem_C0LSet_of_hasDerivAt (by norm_num) (fun _ ↦ rfl)
      (fun t _ ↦ (Real.hasDerivAt_exp t).const_mul (L / 2)) fun t ht ↦ by
        have hexp_inv : (1 / 2 : ℝ) ≤ Real.exp (-t) :=
          (by linarith [ht.2] : (1 / 2 : ℝ) ≤ -t + 1).trans (Real.add_one_le_exp (-t))
        have hexp_prod : Real.exp (-t) * Real.exp t = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        rw [abs_of_pos (mul_pos (by positivity) (Real.exp_pos t))]
        nlinarith [Real.exp_pos t, hexp_inv, hexp_prod]
  have hpos_err : ∀ q : ℕ, 1 ≤ q →
      0 < ‖Polynomial.Chebyshev.affineChebyshevZeroProjector 0 (1 / 2) (by norm_num) (q - 1) g -
            g‖ := by
    intro q _; by_contra hnot
    have hproj_eq :
        Polynomial.Chebyshev.affineChebyshevZeroProjector 0 (1 / 2) (by norm_num) (q - 1) g = g :=
      sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (not_lt.mp hnot) (norm_nonneg _)))
    let fhat := Polynomial.Chebyshev.affinePullbackEquiv 0 (1 / 2) (by norm_num) g
    have hpull_eq : Polynomial.Chebyshev.chebyshevZeroProjector (q - 1) fhat = fhat := by
      dsimp [fhat]; rw [← Polynomial.Chebyshev.affineChebyshevZeroProjector_pullback, hproj_eq]
    let p : ℝ[X] := Polynomial.Chebyshev.chebyshevZeroExpansion (q - 1) fhat
    have hp_deg : p.natDegree ≤ q - 1 := Polynomial.natDegree_le_of_degree_le
      (Polynomial.mem_degreeLE.mp (Polynomial.Chebyshev.chebyshevZeroExpansion_mem_degreeLE _ _))
    have hp_map : p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) = fhat :=
      (Polynomial.Chebyshev.chebyshevZeroExpansion_toContinuousMapOn_eq (q - 1) fhat).trans
        hpull_eq
    refine not_forall_eval_eq_mul_exp (q - 1) p hp_deg (c := L / 2) (by positivity) fun u hu ↦ ?_
    have hu_Icc : u ∈ Set.Icc (-1 : ℝ) 1 := ⟨hu.1.le, hu.2.le⟩
    have hev := congr_arg (fun h : C(Set.Icc (-1 : ℝ) 1, ℝ) ↦ h ⟨u, hu_Icc⟩) hp_map
    rw [Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply] at hev
    refine hev.trans ?_
    rw [show fhat = Polynomial.Chebyshev.affinePullbackEquiv 0 (1 / 2) (by norm_num) g from rfl,
      Polynomial.Chebyshev.affinePullbackEquiv_apply]
    dsimp [g, G]; congr 2; ring
  refine ⟨hK0, ⟨G, g, hG_cd, fun _ ↦ rfl, hg_mem, fun q hq ↦ by rw [hK0]; exact hpos_err q hq⟩,
    ?_⟩
  rintro ⟨q₀, hq₀, hbound⟩
  have hle := hbound q₀ le_rfl g hg_mem
  rw [hK0] at hle; linarith [hpos_err q₀ (by omega)]

/-! ### Counterexample for Section 4.2 Lemma 2 (negative $\varepsilon$ and spurious prime) -/

private noncomputable def lemma2Poly (m : ℕ) (t : ℝ) : ℝ :=
  (2 * t) ^ (m + 2) / (2 * ((m + 2 : ℕ) : ℝ))

private lemma lemma2Poly_contDiff (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (lemma2Poly m) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ (2 * t) ^ (m + 2) / (2 * ((m + 2 : ℕ) : ℝ)))
  fun_prop

private lemma lemma2Poly_hasDerivAt (m : ℕ) (t : ℝ) :
    HasDerivAt (lemma2Poly m) ((2 * t) ^ (m + 1)) t := by
  have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  refine ((hlin.pow (m + 2)).div_const (2 * ((m + 2 : ℕ) : ℝ))).congr_deriv ?_
  have hne : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  change ((m + 2 : ℕ) : ℝ) * (2 * t) ^ (m + 1) * 2 / (2 * ((m + 2 : ℕ) : ℝ)) =
    (2 * t) ^ (m + 1)
  field_simp [hne]

private noncomputable def lemma2Fun (m : ℕ) : C0LZeroFun 0 2 1 where
  toContinuousMap :=
    ⟨fun t ↦ lemma2Poly m t.1, (lemma2Poly_contDiff m).continuous.comp continuous_subtype_val⟩
  mem_C0L := mem_C0LSet_of_hasDerivAt (by norm_num) (fun _ ↦ rfl)
    (fun t _ ↦ lemma2Poly_hasDerivAt m t) fun t ht ↦ by
      rw [abs_of_nonneg (pow_nonneg (by linarith [ht.1]) _)]
      exact pow_le_one₀ (by linarith [ht.1]) (by linarith [ht.2])
  map_zero' := by dsimp [lemma2Poly]; simp
  abs_le' t := by
    change |lemma2Poly m t.1| ≤ 2; dsimp [lemma2Poly]
    have hpow : (2 * t.1) ^ (m + 2) ≤ 1 := pow_le_one₀ (by linarith [t.2.1]) (by linarith [t.2.2])
    have hm : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
    have hdiv_le : (2 * t.1) ^ (m + 2) / (2 * ((m + 2 : ℕ) : ℝ)) ≤ 2 :=
      (div_le_iff₀ (by positivity)).mpr
        (by nlinarith [pow_nonneg (by linarith [t.2.1] : 0 ≤ 2 * t.1) (m + 2)])
    have hdiv_nn : 0 ≤ (2 * t.1) ^ (m + 2) / (2 * ((m + 2 : ℕ) : ℝ)) :=
      div_nonneg (pow_nonneg (by linarith [t.2.1]) _) (by positivity)
    exact abs_le.mpr ⟨by linarith, hdiv_le⟩

private noncomputable def lemma2Zero : C0LZeroFun 0 2 1 where
  toContinuousMap := ContinuousMap.const (Set.Icc (0 : ℝ) (1 / 2)) 0
  mem_C0L := const_mem_C0LSet (by norm_num) (by norm_num) 0
  map_zero' := rfl
  abs_le' _ := by simp

private lemma lemma2Fun_deriv_sub {m : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    deriv (fun s ↦ ((lemma2Fun m).toContinuousMap - lemma2Zero.toContinuousMap)
      (Set.projIcc 0 (1 / 2) (by norm_num) s)) t = (2 * t) ^ (m + 1) := by
  rw [C0LZeroFun.deriv_sub (lemma2Fun m) lemma2Zero ht]
  have hd1 := (lemma2Poly_hasDerivAt m t).congr_of_eventuallyEq
    (projIcc_comp_eventuallyEq (by norm_num) (lemma2Poly m) ht)
  change deriv (fun s ↦ lemma2Poly m (Set.projIcc 0 (1 / 2) (by norm_num) s).1) t -
      deriv (fun s ↦ lemma2Zero.toContinuousMap (Set.projIcc 0 (1 / 2) (by norm_num) s)) t =
    (2 * t) ^ (m + 1)
  have h0 : (fun s ↦ lemma2Zero.toContinuousMap (Set.projIcc 0 (1 / 2) (by norm_num) s)) =
      fun _ ↦ (0 : ℝ) := rfl
  rw [hd1.deriv, h0, deriv_const, sub_zero]

private lemma lemma2Fun_dist_pos_le (m : ℕ) :
    0 < dist (lemma2Fun m) lemma2Zero ∧ dist (lemma2Fun m) lemma2Zero ≤ 1 := by
  have hle : dist (lemma2Fun m) lemma2Zero ≤ 1 := (C0LZeroFun.dist_le_iff _ _).mpr fun t ht ↦ by
    rw [lemma2Fun_deriv_sub ht, abs_of_nonneg (pow_nonneg (by linarith [ht.1]) _)]
    exact pow_le_one₀ (by linarith [ht.1]) (by linarith [ht.2])
  refine ⟨?_, hle⟩
  have hbdd : BddAbove (Set.range fun t : Set.Ioo (0 : ℝ) (1 / 2) ↦
      |deriv (fun s ↦ ((lemma2Fun m).toContinuousMap - lemma2Zero.toContinuousMap)
        (Set.projIcc 0 (1 / 2) (by norm_num) s)) t.1|) :=
    ⟨1, by rintro _ ⟨⟨t, ht⟩, rfl⟩; exact (C0LZeroFun.dist_le_iff _ _).mp hle t ht⟩
  have hpt := le_derivSupNorm (by norm_num) hbdd (by norm_num : (1 / 4 : ℝ) ∈ Set.Ioo 0 (1 / 2))
  rw [← C0LZeroFun.dist_def, lemma2Fun_deriv_sub (by norm_num)] at hpt
  exact (by positivity : (0 : ℝ) < |(2 * (1 / 4 : ℝ)) ^ (m + 1)|).trans_le hpt

private lemma lemma2_delay_mem_Icc (m : ℕ) {ε : ℝ} (hε : |ε| < 1 / 4)
    (s : Set.Icc (0 : ℝ) (1 / 2)) :
    s.1 - 1 + ε * lemma2Fun m s ∈ Set.Icc (-3 / 2 : ℝ) 0 ∧
      s.1 - 1 + ε * lemma2Zero s ∈ Set.Icc (-3 / 2 : ℝ) 0 := by
  have habs := abs_le.mp (show |ε * lemma2Fun m s| ≤ (1 / 2 : ℝ) by
    rw [abs_mul]
    nlinarith [hε.le, (lemma2Fun m).abs_le s, abs_nonneg ε, abs_nonneg (lemma2Fun m s)])
  have hzero : lemma2Zero s = 0 := rfl
  refine ⟨⟨by linarith [s.2.1, habs.1], by linarith [s.2.2, habs.2]⟩, ?_⟩
  rw [hzero, mul_zero, add_zero]; exact ⟨by linarith [s.2.1], by linarith [s.2.2]⟩

private noncomputable def lemma2DiffHW (m : ℕ) (ε : ℝ) : C(Set.Icc (0 : ℝ) (1 / 2), ℝ) :=
  ⟨fun t ↦ ε * lemma2Poly m t.1,
    (continuous_const.mul (lemma2Poly_contDiff m).continuous).comp continuous_subtype_val⟩

private lemma lemma2DiffHW_eq (m : ℕ) (ε : ℝ) (t : Set.Icc (0 : ℝ) (1 / 2)) :
    lemma2DiffHW m ε t = id (t.1 - 1 + ε * lemma2Fun m t) - id (t.1 - 1 + ε * lemma2Zero t) := by
  change ε * lemma2Poly m t.1 = (t.1 - 1 + ε * lemma2Poly m t.1) - (t.1 - 1 + ε * 0); ring

private lemma lemma2DiffHW_hasDerivAt (m : ℕ) (ε : ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    HasDerivAt (fun s ↦ lemma2DiffHW m ε (Set.projIcc 0 (1 / 2) (by norm_num) s))
      (ε * (2 * t) ^ (m + 1)) t :=
  ((lemma2Poly_hasDerivAt m t).const_mul ε).congr_of_eventuallyEq
    (projIcc_comp_eventuallyEq (by norm_num) (fun s ↦ ε * lemma2Poly m s) ht)

/-- Smooth genuine-carrier counterexample for Section 4.2 Lemma 2: with $H(u) = u \in
C^\infty(\mathbb{R}, \mathbb{R})$, $k_1 = 1$, $k_2 = 1$, $L = 1$, and $M = 2$:
1. For $w_1(t) = t^2$, $w_2(t) = 0$ in $\mathbf{C}^{0,L}_0([0, 1/2])$ with $|w_i|_0 \le M$ and
   any $\varepsilon \in (-1/(2M), 0)$ ($0 < |\varepsilon| < 1/(2M)$), delayed arguments stay in
   $[-3/2, 0]$ and $|H \circ W_1 - H \circ W_2|_1 > 0$, whereas the paper's unguarded RHS
   $\varepsilon ((1 + \varepsilon L) k_2 / 2 + k_1) \mathbf{d}(w_1, w_2)$ is strictly negative,
   refuting the missing $|\varepsilon|$ factor.
2. Even for positive $\varepsilon \in (0, 1/(2M))$, the literal LHS
   $|(H \circ W_1 - H \circ W_2)'|_1$ (taking `derivSupNorm` of the first derivative, i.e., a
   second derivative) exceeds $C \varepsilon ((1 + \varepsilon L) k_2 / 2 + k_1) \mathbf{d}(w_1,
   w_2)$ for every constant $C > 0$ when $w_1 \in C^\infty \cap \mathbf{C}^{0,L}_0([0, 1/2])$ has
   sufficiently large second derivative. -/
theorem erratum_lemma2_neg_eps_counterexample :
    ∃ (k₁ k₂ L M : ℝ) (H : ℝ → ℝ),
      0 < k₁ ∧ 0 < k₂ ∧ 0 < L ∧ 1 < M ∧
      ContDiff ℝ (⊤ : ℕ∞) H ∧
      (∀ u ∈ Set.Ioo (-3 / 2 : ℝ) 0, |deriv H u| ≤ k₁ ∧ |deriv (deriv H) u| ≤ k₂) ∧
      (∃ (w₁ w₂ : C0LZeroFun 0 M L),
        (∀ t : Set.Icc (0 : ℝ) (1 / 2), |w₁ t| ≤ M ∧ |w₂ t| ≤ M) ∧
        0 < dist w₁ w₂ ∧
        ∀ ε ∈ Set.Ioo (-1 / (2 * M)) 0,
          0 < |ε| ∧ |ε| < 1 / (2 * M) ∧
          (∀ s : Set.Icc (0 : ℝ) (1 / 2),
            s.1 - 1 + ε * w₁ s ∈ Set.Icc (-3 / 2 : ℝ) 0 ∧
            s.1 - 1 + ε * w₂ s ∈ Set.Icc (-3 / 2 : ℝ) 0) ∧
          ∃ diffHW : C(Set.Icc (0 : ℝ) (1 / 2), ℝ),
            (∀ t : Set.Icc (0 : ℝ) (1 / 2),
              diffHW t = H (t.1 - 1 + ε * w₁ t) - H (t.1 - 1 + ε * w₂ t)) ∧
            0 < derivSupNorm 0 (1 / 2) (by norm_num) diffHW ∧
            ε * ((1 + ε * L) * k₂ / 2 + k₁) * dist w₁ w₂ < 0) ∧
      (∀ C : ℝ, 0 < C →
        ∃ (w₁Raw w₂Raw : ℝ → ℝ) (w₁ w₂ : C0LZeroFun 0 M L),
          ContDiff ℝ (⊤ : ℕ∞) w₁Raw ∧ ContDiff ℝ (⊤ : ℕ∞) w₂Raw ∧
          (∀ t : Set.Icc (0 : ℝ) (1 / 2), w₁ t = w₁Raw t.1 ∧ w₂ t = w₂Raw t.1) ∧
          (∀ t : Set.Icc (0 : ℝ) (1 / 2), |w₁ t| ≤ M ∧ |w₂ t| ≤ M) ∧
          0 < dist w₁ w₂ ∧
          ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / (2 * M)),
            (∀ s : Set.Icc (0 : ℝ) (1 / 2),
              s.1 - 1 + ε * w₁ s ∈ Set.Icc (-3 / 2 : ℝ) 0 ∧
              s.1 - 1 + ε * w₂ s ∈ Set.Icc (-3 / 2 : ℝ) 0) ∧
            ∃ diffHW dDiffHW : C(Set.Icc (0 : ℝ) (1 / 2), ℝ),
              (∀ t : Set.Icc (0 : ℝ) (1 / 2),
                diffHW t = H (t.1 - 1 + ε * w₁ t) - H (t.1 - 1 + ε * w₂ t)) ∧
              (∀ t : Set.Icc (0 : ℝ) (1 / 2),
                dDiffHW t =
                  deriv (fun s ↦ H (s - 1 + ε * w₁Raw s) - H (s - 1 + ε * w₂Raw s)) t.1) ∧
              (∀ (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)),
                HasDerivAt (fun s ↦ diffHW (Set.projIcc 0 (1 / 2) (by norm_num) s))
                  (dDiffHW ⟨t, ht.1.le, ht.2.le⟩) t) ∧
              C * (ε * ((1 + ε * L) * k₂ / 2 + k₁) * dist w₁ w₂) <
                derivSupNorm 0 (1 / 2) (by norm_num) dDiffHW) := by
  refine ⟨1, 1, 1, 2, id, by norm_num, by norm_num, by norm_num, by norm_num, contDiff_id,
    ?_, ?_, ?_⟩
  · intro u _
    have hid : deriv (id : ℝ → ℝ) = fun _ ↦ (1 : ℝ) := deriv_id''
    rw [hid, deriv_const]; norm_num
  · refine ⟨lemma2Fun 0, lemma2Zero, fun t ↦ ⟨(lemma2Fun 0).abs_le t, lemma2Zero.abs_le t⟩,
      (lemma2Fun_dist_pos_le 0).1, fun ε hε ↦ ?_⟩
    rw [Set.mem_Ioo] at hε
    have hε_abs : |ε| < 1 / 4 := abs_lt.mpr ⟨by linarith [hε.1], by linarith [hε.2]⟩
    refine ⟨abs_pos.mpr hε.2.ne, by linarith [hε_abs], lemma2_delay_mem_Icc 0 hε_abs, ?_⟩
    have hbdd : BddAbove (Set.range fun t : Set.Ioo (0 : ℝ) (1 / 2) ↦
        |deriv (fun s ↦ lemma2DiffHW 0 ε (Set.projIcc 0 (1 / 2) (by norm_num) s)) t.1|) := by
      refine ⟨-ε, ?_⟩; rintro _ ⟨⟨t, ht⟩, rfl⟩; dsimp only
      rw [(lemma2DiffHW_hasDerivAt 0 ε ht).deriv, pow_one, abs_mul, abs_of_neg hε.2,
        abs_of_nonneg (by linarith [ht.1] : 0 ≤ 2 * t)]
      nlinarith [hε.2, ht.2]
    have hq : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := by norm_num
    have hpos : 0 < derivSupNorm 0 (1 / 2) (by norm_num) (lemma2DiffHW 0 ε) := by
      have hle := le_derivSupNorm (by norm_num) hbdd hq
      rw [(lemma2DiffHW_hasDerivAt 0 ε hq).deriv, pow_one, abs_mul, abs_of_neg hε.2] at hle
      exact (by linarith [hε.2] : (0 : ℝ) < -ε * |2 * (1 / 4 : ℝ)|).trans_le hle
    exact ⟨lemma2DiffHW 0 ε, lemma2DiffHW_eq 0 ε, hpos,
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hε.2 (by linarith [hε.1]))
        (lemma2Fun_dist_pos_le 0).1⟩
  · intro C hC
    let m : ℕ := Nat.ceil (2 * C)
    refine ⟨lemma2Poly m, fun _ ↦ 0, lemma2Fun m, lemma2Zero, lemma2Poly_contDiff m,
      contDiff_const, fun _ ↦ ⟨rfl, rfl⟩,
      fun t ↦ ⟨(lemma2Fun m).abs_le t, lemma2Zero.abs_le t⟩, (lemma2Fun_dist_pos_le m).1,
      fun ε hε ↦ ?_⟩
    rw [Set.mem_Ioo] at hε
    have hε_abs : |ε| < 1 / 4 := abs_lt.mpr ⟨by linarith [hε.1], by linarith [hε.2]⟩
    refine ⟨lemma2_delay_mem_Icc m hε_abs, ?_⟩
    let dDiffHW : C(Set.Icc (0 : ℝ) (1 / 2), ℝ) :=
      ⟨fun t ↦ ε * (2 * t.1) ^ (m + 1),
        (continuous_const.mul ((continuous_const.mul continuous_id).pow (m + 1))).comp
          continuous_subtype_val⟩
    have hdDiff_eq : ∀ t : Set.Icc (0 : ℝ) (1 / 2),
        dDiffHW t =
          deriv (fun s ↦ id (s - 1 + ε * lemma2Poly m s) - id (s - 1 + ε * 0)) t.1 := fun t ↦ by
      have hfn : (fun s : ℝ ↦ id (s - 1 + ε * lemma2Poly m s) - id (s - 1 + ε * 0)) =
          fun s ↦ ε * lemma2Poly m s := by
        ext s; change (s - 1 + ε * lemma2Poly m s) - (s - 1 + ε * 0) = ε * lemma2Poly m s; ring
      rw [hfn, ((lemma2Poly_hasDerivAt m t.1).const_mul ε).deriv]; rfl
    have hdDiff_hasDeriv : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
        HasDerivAt (fun s ↦ dDiffHW (Set.projIcc 0 (1 / 2) (by norm_num) s))
          (ε * (2 * ((m + 1 : ℕ) : ℝ) * (2 * t) ^ m)) t := fun t ht ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      refine (((hlin.pow (m + 1)).const_mul ε).congr_deriv ?_).congr_of_eventuallyEq
        (projIcc_comp_eventuallyEq (by norm_num) (fun s ↦ ε * (2 * s) ^ (m + 1)) ht)
      change ε * (((m + 1 : ℕ) : ℝ) * (2 * t) ^ m * 2) = ε * (2 * ((m + 1 : ℕ) : ℝ) * (2 * t) ^ m)
      ring
    have hbdd : BddAbove (Set.range fun t : Set.Ioo (0 : ℝ) (1 / 2) ↦
        |deriv (fun s ↦ dDiffHW (Set.projIcc 0 (1 / 2) (by norm_num) s)) t.1|) := by
      refine ⟨ε * (2 * ((m + 1 : ℕ) : ℝ)), ?_⟩; rintro _ ⟨⟨t, ht⟩, rfl⟩; dsimp only
      rw [(hdDiff_hasDeriv t ht).deriv,
        abs_of_nonneg (mul_nonneg hε.1.le (by have := ht.1; positivity))]
      have hpow : (2 * t) ^ m ≤ 1 := pow_le_one₀ (by linarith [ht.1]) (by linarith [ht.2])
      have hfac : 0 ≤ ε * (2 * ((m + 1 : ℕ) : ℝ)) := mul_nonneg hε.1.le (by positivity)
      nlinarith [hfac, hpow]
    let t₀ : ℝ := 1 / 2 - 1 / (4 * ((m + 2 : ℕ) : ℝ))
    have hm2_ge : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
    have ht₀_mem : t₀ ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
      have hfl : 1 / (4 * ((m + 2 : ℕ) : ℝ)) ≤ 1 / 8 :=
        (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
      exact ⟨by dsimp [t₀]; linarith,
        by dsimp [t₀]; linarith [show (0 : ℝ) < 1 / (4 * ((m + 2 : ℕ) : ℝ)) by positivity]⟩
    have hpow_ge : (1 / 2 : ℝ) ≤ (2 * t₀) ^ m := by
      have h2t₀ : 2 * t₀ = 1 + (-1 / (2 * ((m + 2 : ℕ) : ℝ))) := by
        dsimp [t₀]; field_simp [show ((m + 2 : ℕ) : ℝ) ≠ 0 by positivity]; ring
      have hge2 : (-2 : ℝ) ≤ -1 / (2 * ((m + 2 : ℕ) : ℝ)) := by
        rw [neg_div, neg_le_neg_iff]; exact (div_le_iff₀ (by positivity)).mpr (by linarith)
      have hbern := one_add_mul_le_pow hge2 m
      have hm_le : (m : ℝ) / (2 * ((m + 2 : ℕ) : ℝ)) ≤ 1 / 2 :=
        (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
          (by have : (m : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ m + 2)
              linarith)
      rw [h2t₀]
      linarith [show 1 - (m : ℝ) / (2 * ((m + 2 : ℕ) : ℝ)) =
        1 + (m : ℝ) * (-1 / (2 * ((m + 2 : ℕ) : ℝ))) by ring]
    have hnorm_ge : ((m + 1 : ℕ) : ℝ) * ε ≤ derivSupNorm 0 (1 / 2) (by norm_num) dDiffHW := by
      have hle := le_derivSupNorm (by norm_num) hbdd ht₀_mem
      rw [(hdDiff_hasDeriv t₀ ht₀_mem).deriv,
        abs_of_nonneg (mul_nonneg hε.1.le (by positivity))] at hle
      exact (by nlinarith [mul_pos hε.1 (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)), hpow_ge] :
        ((m + 1 : ℕ) : ℝ) * ε ≤ ε * (2 * ((m + 1 : ℕ) : ℝ) * (2 * t₀) ^ m)).trans hle
    have hrhs_lt : C * (ε * ((1 + ε * 1) * 1 / 2 + 1) * dist (lemma2Fun m) lemma2Zero) <
        ((m + 1 : ℕ) : ℝ) * ε := by
      have hm1_gt : 2 * C < ((m + 1 : ℕ) : ℝ) := by
        have := Nat.le_ceil (2 * C); push_cast [m]; linarith
      have h1 : ε * ((1 + ε * 1) * 1 / 2 + 1) * dist (lemma2Fun m) lemma2Zero ≤
          ε * ((1 + ε * 1) * 1 / 2 + 1) :=
        mul_le_of_le_one_right (mul_nonneg hε.1.le (by linarith [hε.1]))
          (lemma2Fun_dist_pos_le m).2
      have h2 : ε * ((1 + ε * 1) * 1 / 2 + 1) < 2 * ε := by nlinarith [hε.1, hε.2]
      have h3 : C * (ε * ((1 + ε * 1) * 1 / 2 + 1) * dist (lemma2Fun m) lemma2Zero) <
          C * (2 * ε) := mul_lt_mul_of_pos_left (h1.trans_lt h2) hC
      exact h3.trans (by nlinarith [hε.1])
    exact ⟨lemma2DiffHW m ε, dDiffHW, lemma2DiffHW_eq m ε, hdDiff_eq,
      fun t ht ↦ lemma2DiffHW_hasDerivAt m ε ht, hrhs_lt.trans_le hnorm_ge⟩

end Papers.arxiv_2211_09914

end
