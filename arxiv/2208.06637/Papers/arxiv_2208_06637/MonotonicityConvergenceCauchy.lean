module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuanyang Hu and Chengxia Lei, "Monotone methods for semilinear parabolic and elliptic equations on
graphs", arXiv:2208.06637 (2022-08-13), https://arxiv.org/abs/2208.06637. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2208_06637.ParabolicMonotoneCauchy
public import Papers.arxiv_2208_06637.EllipticMonotone

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Monotonicity and Long-Time Convergence for the Parabolic Cauchy Problem (`arxiv-2208.06637`)

Monotonicity and antitonicity in time for autonomous semilinear parabolic Cauchy problems
$u_t - \Delta_V u = f(x, u)$ on finite connected weighted graphs $G = (V, E)$, together with
uniform convergence of bounded monotone global solutions to steady-state solutions of
$-\Delta_V e = f(x, e)$, formalized under standard Lean axioms.

## Main declarations

- **Finite-horizon monotonicity and antitonicity**:
  `parabolic_cauchy_monotone_of_subsol_finite`,
  `parabolic_cauchy_antitone_of_supersol_finite`.
- **Global monotonicity and antitonicity**:
  `parabolic_cauchy_monotone_of_subsol`,
  `parabolic_cauchy_antitone_of_supersol`,
  `parabolic_cauchy_monotone_of_subsol_locallyLipschitz`,
  `parabolic_cauchy_antitone_of_supersol_locallyLipschitz`.
- **Convergence to equilibrium**:
  `parabolic_cauchy_tendsto_of_tendsto`,
  `parabolic_cauchy_tendsto_of_monotone`,
  `parabolic_cauchy_tendsto_of_antitone`.

## Source correspondence

Section 5.1.2 (unlabelled monotonicity theorem at L1585–1597 and Theorem `\label{45c}` at
L1601–1643) of `sx1f.tex`.

## Formalization Notes

In Theorem `\label{45c}` (`sx1f.tex`, L1601–1606), the hypotheses omit boundedness of the monotone
solution $u(x, t)$ and continuity of $f(x, \cdot)$, both of which are needed to guarantee a finite
limit $e(x) = \lim_{t \to +\infty} u(x, t)$ and to pass to the limit in $f(x, u(x, t))$; moreover,
the statements in Section 5.1.2 reference `\eqref{tc}` (which includes general drift and
zeroth-order terms $\vec{b}, c$), whereas the proofs operate on the pure-Laplacian steady state
$-\Delta_V e = f(x, e)$, formalized here via `IsEllipticCauchySol ω μ 0 0 f e` (and analogously
`IsEllipticCauchyLowerSol` / `IsEllipticCauchyUpperSol` with `b = 0`, `c = 0`).
-/

@[expose] public section

namespace Papers.arxiv_2208_06637

open SimpleGraph MeasureTheory
open scoped Topology

/-! ### Monotonicity and Antitonicity in Time -/

section Monotonicity

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {ω : V → V → ℝ} {μ : V → ℝ}

/-- If $\varphi$ is an elliptic lower solution ($-\Delta_V \varphi \le f(x, \varphi)$) and $u$
solves the autonomous parabolic Cauchy problem $u_t - \Delta_V u = f(x, u)$ with
$u(\cdot, 0) = \varphi$ on $V \times [0, T]$ with values in a compact interval $[\sigma, A]$ on
which $f(x, \cdot)$ is Lipschitz, then $t \mapsto u(x, t)$ is monotone nondecreasing on $[0, T]$
for every vertex $x$. -/
theorem parabolic_cauchy_monotone_of_subsol_finite
    (hG : IsWeightedGraph G ω μ) {T : ℝ} (hT : 0 < T)
    {f : V → ℝ → ℝ} {φ : V → ℝ} {u u' : V → ℝ → ℝ}
    (hsol : IsParabolicCauchySol ω μ T (fun x _ r ↦ f x r) φ u u')
    (hsub : IsEllipticCauchyLowerSol ω μ 0 0 f φ)
    {σ A : ℝ} (hbnd : ∀ x : V, ∀ t ∈ Set.Icc 0 T, u x t ∈ Set.Icc σ A)
    (hlip : ∃ M : ℝ, 0 < M ∧ ∀ x : V, ∀ r₁ ∈ Set.Icc σ A, ∀ r₂ ∈ Set.Icc σ A,
      |f x r₁ - f x r₂| ≤ M * |r₁ - r₂|) :
    ∀ x : V, MonotoneOn (u x) (Set.Icc 0 T) := by
  obtain ⟨M, hM, hM_lip⟩ := hlip
  have hphi_bnd : ∀ x : V, ∀ t ∈ Set.Icc 0 T, φ x ∈ Set.Icc σ A := fun x _ _ ↦ by
    rw [← hsol.2.2 x]
    exact hbnd x 0 ⟨le_rfl, hT.le⟩
  have hphi_low : IsParabolicCauchyLowerSol ω μ T (fun x _ r ↦ f x r) φ (fun x _ ↦ φ x) 0 := by
    refine ⟨isParabolicC1_const φ, fun x _ _ ↦ ?_, fun _ ↦ le_rfl⟩
    have hsubx := hsub x
    simp only [gradDot_zero_left, Pi.zero_apply, zero_mul, sub_zero, add_zero] at hsubx
    simpa [Pi.zero_apply] using hsubx
  have hge_phi : ∀ x : V, ∀ t ∈ Set.Icc 0 T, φ x ≤ u x t :=
    (parabolic_cauchy_ordering hG hT hsol.isUpperSol hphi_low hbnd hphi_bnd
      ⟨M, hM, fun x _ _ r₁ hr₁ r₂ hr₂ ↦ hM_lip x r₁ hr₁ r₂ hr₂⟩).1
  intro x s hs t ht hst
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  · rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · rw [hsol.2.2 x]
      exact hge_phi x t ht
    · let ε : ℝ := t - s
      have hε_pos : 0 < ε := sub_pos.mpr hlt
      let v : V → ℝ → ℝ := fun y τ ↦ u y (τ + ε)
      let v' : V → ℝ → ℝ := fun y τ ↦ u' y (τ + ε)
      have hmaps : Set.MapsTo (fun τ : ℝ ↦ τ + ε) (Set.Icc 0 s) (Set.Icc 0 T) := fun τ hτ ↦
        ⟨by linarith [hτ.1], by linarith [hτ.2, ht.2]⟩
      have hv_C1 : IsParabolicC1 Finset.univ (Set.Icc 0 s) v v' := by
        refine ⟨fun y _ τ hτ ↦ ?_, fun y _ ↦ ?_⟩
        · have hadd : HasDerivWithinAt (fun r : ℝ ↦ r + ε) 1 (Set.Icc 0 s) τ :=
            (hasDerivWithinAt_id τ (Set.Icc 0 s)).add_const ε
          have hd : HasDerivWithinAt (fun r : ℝ ↦ u y (r + ε)) (u' y (τ + ε) * 1)
              (Set.Icc 0 s) τ :=
            (hsol.1.hasDerivWithinAt (Finset.mem_univ y) (hmaps hτ)).comp τ hadd hmaps
          rw [mul_one] at hd
          exact hd
        · exact (hsol.1.continuousOn_deriv (Finset.mem_univ y)).comp
            (continuousOn_id.add continuousOn_const) hmaps
      have hv_up : IsParabolicCauchyUpperSol ω μ s (fun y _ r ↦ f y r) φ v v' := by
        refine ⟨hv_C1, fun y τ hτ ↦ ?_, fun y ↦ ?_⟩
        · have hτ_Ioc : τ + ε ∈ Set.Ioc 0 T := ⟨by linarith [hτ.1], by linarith [hτ.2, ht.2]⟩
          exact (hsol.2.1 y (τ + ε) hτ_Ioc).ge
        · have hε_Icc : ε ∈ Set.Icc 0 T := ⟨hε_pos.le, by linarith [hs.1, ht.2]⟩
          simpa [v] using hge_phi y ε hε_Icc
      have hu_low_s : IsParabolicCauchyLowerSol ω μ s (fun y _ r ↦ f y r) φ u u' :=
        ⟨hsol.1.mono Finset.Subset.rfl (Set.Icc_subset_Icc_right hs.2),
          fun y τ hτ ↦ (hsol.2.1 y τ ⟨hτ.1, hτ.2.trans hs.2⟩).le,
          fun y ↦ (hsol.2.2 y).le⟩
      have hv_bnd : ∀ y : V, ∀ τ ∈ Set.Icc 0 s, v y τ ∈ Set.Icc σ A :=
        fun y τ hτ ↦ hbnd y (τ + ε) (hmaps hτ)
      have hu_bnd_s : ∀ y : V, ∀ τ ∈ Set.Icc 0 s, u y τ ∈ Set.Icc σ A :=
        fun y τ hτ ↦ hbnd y τ (Set.Icc_subset_Icc_right hs.2 hτ)
      have hord := (parabolic_cauchy_ordering hG hs_pos hv_up hu_low_s hv_bnd hu_bnd_s
        ⟨M, hM, fun y _ _ r₁ hr₁ r₂ hr₂ ↦ hM_lip y r₁ hr₁ r₂ hr₂⟩).1 x s ⟨hs_pos.le, le_rfl⟩
      have hse : s + ε = t := by dsimp only [ε]; ring
      simpa [v, hse] using hord

/-- If $\varphi$ is an elliptic upper solution ($-\Delta_V \varphi \ge f(x, \varphi)$) and $u$
solves the autonomous parabolic Cauchy problem $u_t - \Delta_V u = f(x, u)$ with
$u(\cdot, 0) = \varphi$ on $V \times [0, T]$ with values in a compact interval $[\sigma, A]$ on
which $f(x, \cdot)$ is Lipschitz, then $t \mapsto u(x, t)$ is antitone (monotone nonincreasing) on
$[0, T]$ for every vertex $x$. -/
theorem parabolic_cauchy_antitone_of_supersol_finite
    (hG : IsWeightedGraph G ω μ) {T : ℝ} (hT : 0 < T)
    {f : V → ℝ → ℝ} {φ : V → ℝ} {u u' : V → ℝ → ℝ}
    (hsol : IsParabolicCauchySol ω μ T (fun x _ r ↦ f x r) φ u u')
    (hsup : IsEllipticCauchyUpperSol ω μ 0 0 f φ)
    {σ A : ℝ} (hbnd : ∀ x : V, ∀ t ∈ Set.Icc 0 T, u x t ∈ Set.Icc σ A)
    (hlip : ∃ M : ℝ, 0 < M ∧ ∀ x : V, ∀ r₁ ∈ Set.Icc σ A, ∀ r₂ ∈ Set.Icc σ A,
      |f x r₁ - f x r₂| ≤ M * |r₁ - r₂|) :
    ∀ x : V, AntitoneOn (u x) (Set.Icc 0 T) := by
  obtain ⟨M, hM, hM_lip⟩ := hlip
  let g : V → ℝ → ℝ := fun x r ↦ -f x (-r)
  have hsol_neg : IsParabolicCauchySol ω μ T (fun x _ r ↦ g x r) (-φ) (-u) (-u') := by
    refine ⟨hsol.1.neg, fun x t ht ↦ ?_, fun x ↦ by simp [Pi.neg_apply, hsol.2.2 x]⟩
    have hlap : laplacianV ω μ (fun y ↦ (-u) y t) x = -laplacianV ω μ (fun y ↦ u y t) x :=
      laplacianV_neg (fun y ↦ u y t) x
    have hpde := hsol.2.1 x t ht
    change (-u' x t) - laplacianV ω μ (fun y ↦ (-u) y t) x = -f x (-(-u x t))
    rw [hlap, neg_neg]
    linarith
  have hsub_neg : IsEllipticCauchyLowerSol ω μ 0 0 g (-φ) := by
    intro x
    have hsupx := hsup x
    simp only [gradDot_zero_left, Pi.zero_apply, zero_mul, sub_zero, add_zero] at hsupx ⊢
    rw [laplacianV_neg]
    simpa [g, Pi.neg_apply] using neg_le_neg hsupx
  have hbnd_neg : ∀ x : V, ∀ t ∈ Set.Icc 0 T, (-u) x t ∈ Set.Icc (-A) (-σ) := fun x t ht ↦
    ⟨neg_le_neg (hbnd x t ht).2, neg_le_neg (hbnd x t ht).1⟩
  have hlip_neg : ∃ M : ℝ, 0 < M ∧ ∀ x : V, ∀ r₁ ∈ Set.Icc (-A) (-σ), ∀ r₂ ∈ Set.Icc (-A) (-σ),
      |g x r₁ - g x r₂| ≤ M * |r₁ - r₂| := by
    refine ⟨M, hM, fun x r₁ hr₁ r₂ hr₂ ↦ ?_⟩
    have hr₁' : -r₁ ∈ Set.Icc σ A := ⟨by linarith [hr₁.2], by linarith [hr₁.1]⟩
    have hr₂' : -r₂ ∈ Set.Icc σ A := ⟨by linarith [hr₂.2], by linarith [hr₂.1]⟩
    have hstep := hM_lip x (-r₂) hr₂' (-r₁) hr₁'
    have h1 : g x r₁ - g x r₂ = f x (-r₂) - f x (-r₁) := by dsimp only [g]; ring
    have h2 : (-r₂) - (-r₁) = r₁ - r₂ := by ring
    rw [h1, ← h2]
    exact hstep
  have hmono_neg :=
    parabolic_cauchy_monotone_of_subsol_finite hG hT hsol_neg hsub_neg hbnd_neg hlip_neg
  intro x s hs t ht hst
  exact neg_le_neg_iff.mp (hmono_neg x hs ht hst)

/-- Global $[0, \infty)$ monotonicity in time: if $\varphi$ is an elliptic lower solution and $u$
is a global solution of $u_t - \Delta_V u = f(x, u)$ with $u(\cdot, 0) = \varphi$ valued in a
compact interval $[\sigma, A]$ on which $f(x, \cdot)$ is Lipschitz, then $t \mapsto u(x, t)$ is
monotone nondecreasing on $[0, \infty)$ for every vertex $x$. -/
theorem parabolic_cauchy_monotone_of_subsol
    (hG : IsWeightedGraph G ω μ)
    {f : V → ℝ → ℝ} {φ : V → ℝ} {u u' : V → ℝ → ℝ}
    (hsol : IsGlobalParabolicCauchySol ω μ (fun x _ r ↦ f x r) φ u u')
    (hsub : IsEllipticCauchyLowerSol ω μ 0 0 f φ)
    {σ A : ℝ} (hbnd : ∀ x : V, ∀ t : ℝ, 0 ≤ t → u x t ∈ Set.Icc σ A)
    (hlip : ∃ M : ℝ, 0 < M ∧ ∀ x : V, ∀ r₁ ∈ Set.Icc σ A, ∀ r₂ ∈ Set.Icc σ A,
      |f x r₁ - f x r₂| ≤ M * |r₁ - r₂|) :
    ∀ x : V, MonotoneOn (u x) (Set.Ici 0) := by
  intro x s hs t ht hst
  let T : ℝ := max t 1
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right t 1)
  have hmonoT := parabolic_cauchy_monotone_of_subsol_finite hG hT (hsol.toFinite T) hsub
    (fun y τ hτ ↦ hbnd y τ hτ.1) hlip
  exact hmonoT x ⟨hs, hst.trans (le_max_left t 1)⟩ ⟨ht, le_max_left t 1⟩ hst

/-- Global $[0, \infty)$ antitonicity in time: if $\varphi$ is an elliptic upper solution and $u$
is a global solution of $u_t - \Delta_V u = f(x, u)$ with $u(\cdot, 0) = \varphi$ valued in a
compact interval $[\sigma, A]$ on which $f(x, \cdot)$ is Lipschitz, then $t \mapsto u(x, t)$ is
antitone (monotone nonincreasing) on $[0, \infty)$ for every vertex $x$. -/
theorem parabolic_cauchy_antitone_of_supersol
    (hG : IsWeightedGraph G ω μ)
    {f : V → ℝ → ℝ} {φ : V → ℝ} {u u' : V → ℝ → ℝ}
    (hsol : IsGlobalParabolicCauchySol ω μ (fun x _ r ↦ f x r) φ u u')
    (hsup : IsEllipticCauchyUpperSol ω μ 0 0 f φ)
    {σ A : ℝ} (hbnd : ∀ x : V, ∀ t : ℝ, 0 ≤ t → u x t ∈ Set.Icc σ A)
    (hlip : ∃ M : ℝ, 0 < M ∧ ∀ x : V, ∀ r₁ ∈ Set.Icc σ A, ∀ r₂ ∈ Set.Icc σ A,
      |f x r₁ - f x r₂| ≤ M * |r₁ - r₂|) :
    ∀ x : V, AntitoneOn (u x) (Set.Ici 0) := by
  intro x s hs t ht hst
  let T : ℝ := max t 1
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right t 1)
  have hantiT := parabolic_cauchy_antitone_of_supersol_finite hG hT (hsol.toFinite T) hsup
    (fun y τ hτ ↦ hbnd y τ hτ.1) hlip
  exact hantiT x ⟨hs, hst.trans (le_max_left t 1)⟩ ⟨ht, le_max_left t 1⟩ hst

/-- Global $[0, \infty)$ monotonicity in time without a global range bound, assuming $f(x, \cdot)$
is Lipschitz on every compact interval $[\sigma, A]$. -/
theorem parabolic_cauchy_monotone_of_subsol_locallyLipschitz
    (hG : IsWeightedGraph G ω μ)
    {f : V → ℝ → ℝ} {φ : V → ℝ} {u u' : V → ℝ → ℝ}
    (hsol : IsGlobalParabolicCauchySol ω μ (fun x _ r ↦ f x r) φ u u')
    (hsub : IsEllipticCauchyLowerSol ω μ 0 0 f φ)
    (hlip : ∀ σ A : ℝ, ∃ M : ℝ, 0 < M ∧ ∀ x : V, ∀ r₁ ∈ Set.Icc σ A, ∀ r₂ ∈ Set.Icc σ A,
      |f x r₁ - f x r₂| ≤ M * |r₁ - r₂|) :
    ∀ x : V, MonotoneOn (u x) (Set.Ici 0) := by
  intro x s hs t ht hst
  let T : ℝ := max t 1
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right t 1)
  have hfin := hsol.toFinite T
  obtain ⟨σ, A, hbnd, _⟩ :=
    exists_parabolic_cauchy_bounds hfin.1.isParabolicC0 hfin.1.isParabolicC0
  have hmonoT := parabolic_cauchy_monotone_of_subsol_finite hG hT hfin hsub hbnd (hlip σ A)
  exact hmonoT x ⟨hs, hst.trans (le_max_left t 1)⟩ ⟨ht, le_max_left t 1⟩ hst

/-- Global $[0, \infty)$ antitonicity in time without a global range bound, assuming $f(x, \cdot)$
is Lipschitz on every compact interval $[\sigma, A]$. -/
theorem parabolic_cauchy_antitone_of_supersol_locallyLipschitz
    (hG : IsWeightedGraph G ω μ)
    {f : V → ℝ → ℝ} {φ : V → ℝ} {u u' : V → ℝ → ℝ}
    (hsol : IsGlobalParabolicCauchySol ω μ (fun x _ r ↦ f x r) φ u u')
    (hsup : IsEllipticCauchyUpperSol ω μ 0 0 f φ)
    (hlip : ∀ σ A : ℝ, ∃ M : ℝ, 0 < M ∧ ∀ x : V, ∀ r₁ ∈ Set.Icc σ A, ∀ r₂ ∈ Set.Icc σ A,
      |f x r₁ - f x r₂| ≤ M * |r₁ - r₂|) :
    ∀ x : V, AntitoneOn (u x) (Set.Ici 0) := by
  intro x s hs t ht hst
  let T : ℝ := max t 1
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right t 1)
  have hfin := hsol.toFinite T
  obtain ⟨σ, A, hbnd, _⟩ :=
    exists_parabolic_cauchy_bounds hfin.1.isParabolicC0 hfin.1.isParabolicC0
  have hantiT := parabolic_cauchy_antitone_of_supersol_finite hG hT hfin hsup hbnd (hlip σ A)
  exact hantiT x ⟨hs, hst.trans (le_max_left t 1)⟩ ⟨ht, le_max_left t 1⟩ hst

end Monotonicity

/-! ### Cesàro Integral Limit and Convergence to Equilibrium -/

section Convergence

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {ω : V → V → ℝ} {μ : V → ℝ}

private lemma tendsto_cesaro_intervalIntegral {g : ℝ → ℝ} {L : ℝ}
    (hg_cont : ContinuousOn g (Set.Ici 0))
    (hg_tend : Filter.Tendsto g Filter.atTop (nhds L)) :
    Filter.Tendsto (fun T : ℝ ↦ (1 / T) * ∫ t in (0 : ℝ)..T, g t) Filter.atTop (nhds L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hg_tend (ε / 2) (half_pos hε)
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hM_tail : ∀ t : ℝ, M ≤ t → |g t - L| ≤ ε / 2 := fun t ht ↦ by
    have hlt := hM₀ t ((le_max_left M₀ 0).trans ht)
    rw [Real.dist_eq] at hlt
    exact hlt.le
  let I₀ : ℝ := |∫ t in (0 : ℝ)..M, (g t - L)|
  refine ⟨max (M + 1) (2 * I₀ / ε + 1), fun T hT ↦ ?_⟩
  have hM1T : M + 1 ≤ T := (le_max_left (M + 1) (2 * I₀ / ε + 1)).trans hT
  have hMT : M ≤ T := by linarith
  have hT_pos : 0 < T := by linarith
  have hI₀_div : I₀ / T < ε / 2 := by
    have hgt : 2 * I₀ / ε < T := by linarith [le_max_right (M + 1) (2 * I₀ / ε + 1)]
    have hmul : 2 * I₀ < ε * T := by
      have := (div_lt_iff₀ hε).mp hgt
      linarith
    rw [div_lt_div_iff₀ hT_pos two_pos]
    linarith
  have hint_g : IntervalIntegrable g volume 0 T :=
    (Set.uIcc_of_le hT_pos.le ▸ hg_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable
  have hint_sub_0M : IntervalIntegrable (fun t ↦ g t - L) volume 0 M :=
    (Set.uIcc_of_le hM_nn ▸
      (hg_cont.sub continuousOn_const).mono Set.Icc_subset_Ici_self).intervalIntegrable
  have hsub_MT : Set.Icc M T ⊆ Set.Ici 0 := fun t ht ↦ hM_nn.trans ht.1
  have hint_sub_MT : IntervalIntegrable (fun t ↦ g t - L) volume M T :=
    (Set.uIcc_of_le hMT ▸ (hg_cont.sub continuousOn_const).mono hsub_MT).intervalIntegrable
  have hsub_eq : (1 / T) * (∫ t in (0 : ℝ)..T, g t) - L =
      (1 / T) * ∫ t in (0 : ℝ)..T, (g t - L) := by
    rw [intervalIntegral.integral_sub hint_g intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    have hTne : T ≠ 0 := hT_pos.ne'
    field_simp
    ring
  have hsplit : ∫ t in (0 : ℝ)..T, (g t - L) =
      (∫ t in (0 : ℝ)..M, (g t - L)) + ∫ t in M..T, (g t - L) :=
    (intervalIntegral.integral_add_adjacent_intervals hint_sub_0M hint_sub_MT).symm
  have htail : |∫ t in M..T, (g t - L)| ≤ (ε / 2) * T := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := M) (b := T)
      (f := fun t ↦ g t - L) (C := ε / 2) fun t ht ↦ by
        rw [Set.uIoc_of_le hMT] at ht
        rw [Real.norm_eq_abs]
        exact hM_tail t ht.1.le
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hMT)] at hnorm
    have hle : (ε / 2) * (T - M) ≤ (ε / 2) * T :=
      mul_le_mul_of_nonneg_left (by linarith) (half_pos hε).le
    exact hnorm.trans hle
  rw [Real.dist_eq, hsub_eq, abs_mul, abs_of_pos (one_div_pos.mpr hT_pos), hsplit]
  have habs : |(∫ t in (0 : ℝ)..M, (g t - L)) + ∫ t in M..T, (g t - L)| ≤
      I₀ + (ε / 2) * T :=
    (abs_add_le _ _).trans (add_le_add le_rfl htail)
  have hmul_le := mul_le_mul_of_nonneg_left habs (one_div_pos.mpr hT_pos).le
  have hsimp : (1 / T) * (I₀ + (ε / 2) * T) = I₀ / T + ε / 2 := by
    have hTne : T ≠ 0 := hT_pos.ne'
    field_simp
  linarith

private lemma continuousOn_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {I : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) I) : ContinuousOn (fun t ↦ ∑ i ∈ s, f i t) I := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    rw [show (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t from
      funext fun t ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- If a bounded global solution $u$ of the autonomous parabolic Cauchy problem
$u_t - \Delta_V u = f(x, u)$ converges pointwise as $t \to +\infty$ to a vertex function $e$, and
$f(x, \cdot)$ is continuous on a compact interval $[a, b]$ containing the values of $u$, then $e$
is an elliptic equilibrium ($-\Delta_V e = f(x, e)$) valued in $[a, b]$, and $u(\cdot, t) \to e$
uniformly on $V$ as $t \to +\infty$. -/
theorem parabolic_cauchy_tendsto_of_tendsto
    (hG : IsWeightedGraph G ω μ)
    {f : V → ℝ → ℝ} {φ : V → ℝ} {u u' : V → ℝ → ℝ} {e : V → ℝ} {a b : ℝ}
    (hsol : IsGlobalParabolicCauchySol ω μ (fun x _ r ↦ f x r) φ u u')
    (hbnd : ∀ x : V, ∀ t : ℝ, 0 ≤ t → u x t ∈ Set.Icc a b)
    (hf : ∀ x : V, ContinuousOn (f x) (Set.Icc a b))
    (htend : ∀ x : V, Filter.Tendsto (u x) Filter.atTop (nhds (e x))) :
    IsEllipticCauchySol ω μ 0 0 f e ∧
    (∀ x : V, e x ∈ Set.Icc a b) ∧
    Filter.Tendsto
      (fun t ↦ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hG.connected.nonempty)
        (fun x ↦ |u x t - e x|))
      Filter.atTop (nhds 0) := by
  have he_mem : ∀ x : V, e x ∈ Set.Icc a b := fun x ↦
    ⟨ge_of_tendsto (htend x) (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ (hbnd x t ht).1⟩),
      le_of_tendsto (htend x) (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ (hbnd x t ht).2⟩)⟩
  have hu_C0 : IsParabolicC0 Finset.univ (Set.Ici 0) u := hsol.1.isParabolicC0
  have he_sol : IsEllipticCauchySol ω μ 0 0 f e := by
    intro x
    simp only [gradDot_zero_left, Pi.zero_apply, zero_mul, sub_zero, add_zero]
    let g_lap : ℝ → ℝ := fun t ↦ laplacianV ω μ (fun y ↦ u y t) x
    let g_f : ℝ → ℝ := fun t ↦ f x (u x t)
    have hg_lap_cont : ContinuousOn g_lap (Set.Ici 0) := by
      simp only [g_lap, laplacianV_def]
      exact continuousOn_sum_real Finset.univ fun y _ ↦
        ((hu_C0 y (Finset.mem_univ y)).sub (hu_C0 x (Finset.mem_univ x))).mul continuousOn_const
    have hg_f_cont : ContinuousOn g_f (Set.Ici 0) :=
      (hf x).comp (hu_C0 x (Finset.mem_univ x)) (fun t ht ↦ hbnd x t ht)
    have hg_lap_tend : Filter.Tendsto g_lap Filter.atTop (nhds (laplacianV ω μ e x)) := by
      simp only [g_lap, laplacianV_def]
      exact tendsto_finsetSum Finset.univ fun y _ ↦
        ((htend y).sub (htend x)).mul_const (ω y x / μ x)
    have hg_f_tend : Filter.Tendsto g_f Filter.atTop (nhds (f x (e x))) :=
      ((hf x) (e x) (he_mem x)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (htend x)
          (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ hbnd x t ht⟩))
    have hces_lap := tendsto_cesaro_intervalIntegral hg_lap_cont hg_lap_tend
    have hces_f := tendsto_cesaro_intervalIntegral hg_f_cont hg_f_tend
    have hces_deriv :
        Filter.Tendsto (fun T : ℝ ↦ (1 / T) * (u x T - u x 0)) Filter.atTop (nhds 0) := by
      have hinv : Filter.Tendsto (fun T : ℝ ↦ 1 / T) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop Filter.tendsto_id
      have hdiff : Filter.Tendsto (fun T : ℝ ↦ u x T - u x 0) Filter.atTop
          (nhds (e x - u x 0)) :=
        (htend x).sub tendsto_const_nhds
      simpa using hinv.mul hdiff
    have hev_eq : (fun T : ℝ ↦ (1 / T) * (u x T - u x 0) -
          (1 / T) * ∫ t in (0 : ℝ)..T, g_lap t) =ᶠ[Filter.atTop]
        fun T : ℝ ↦ (1 / T) * ∫ t in (0 : ℝ)..T, g_f t := by
      filter_upwards [Filter.Ioi_mem_atTop (0 : ℝ)] with T hT
      have hcont_u : ContinuousOn (u x) (Set.Icc 0 T) :=
        (hu_C0 x (Finset.mem_univ x)).mono Set.Icc_subset_Ici_self
      have hderiv_u : ∀ t ∈ Set.Ioo 0 T, HasDerivAt (u x) (u' x t) t := fun t ht ↦
        (hsol.1.hasDerivWithinAt (Finset.mem_univ x) ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)
      have hint_u' : IntervalIntegrable (u' x) volume 0 T :=
        (Set.uIcc_of_le hT.le ▸
          (hsol.1.continuousOn_deriv (Finset.mem_univ x)).mono
            Set.Icc_subset_Ici_self).intervalIntegrable
      have hint_lap : IntervalIntegrable g_lap volume 0 T :=
        (Set.uIcc_of_le hT.le ▸ hg_lap_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable
      have hftc : ∫ t in (0 : ℝ)..T, u' x t = u x T - u x 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hcont_u hderiv_u hint_u'
      have hcongr : ∫ t in (0 : ℝ)..T, (u' x t - g_lap t) = ∫ t in (0 : ℝ)..T, g_f t :=
        intervalIntegral.integral_congr_ae <| Filter.Eventually.of_forall fun t ht ↦ by
          rw [Set.uIoc_of_le hT.le] at ht
          exact hsol.2.1 x t ht.1
      rw [← hftc, ← mul_sub, ← intervalIntegral.integral_sub hint_u' hint_lap, hcongr]
    have hlhs : Filter.Tendsto
        (fun T : ℝ ↦ (1 / T) * (u x T - u x 0) - (1 / T) * ∫ t in (0 : ℝ)..T, g_lap t)
        Filter.atTop (nhds (-laplacianV ω μ e x)) := by
      simpa using hces_deriv.sub hces_lap
    exact tendsto_nhds_unique hlhs (hces_f.congr' hev_eq.symm)
  have hunif : Filter.Tendsto
      (fun t ↦ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hG.connected.nonempty)
        (fun x ↦ |u x t - e x|))
      Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpt : ∀ x : V, ∃ Tx : ℝ, ∀ t : ℝ, Tx ≤ t → |u x t - e x| < ε := fun x ↦ by
      obtain ⟨Tx, hTx⟩ := Metric.tendsto_atTop.mp (htend x) ε hε
      exact ⟨Tx, fun t ht ↦ by simpa [Real.dist_eq] using hTx t ht⟩
    let hne := Finset.univ_nonempty_iff.mpr hG.connected.nonempty
    refine ⟨Finset.univ.sup' hne (fun x ↦ (hpt x).choose), fun t ht ↦ ?_⟩
    have hnn : 0 ≤ Finset.univ.sup' hne (fun x ↦ |u x t - e x|) := by
      obtain ⟨x₀, hx₀⟩ := hne
      exact (abs_nonneg _).trans (Finset.le_sup' (fun x ↦ |u x t - e x|) hx₀)
    have hlt : Finset.univ.sup' hne (fun x ↦ |u x t - e x|) < ε :=
      (Finset.sup'_lt_iff hne).mpr fun x hx ↦
        (hpt x).choose_spec t ((Finset.le_sup' (fun y ↦ (hpt y).choose) hx).trans ht)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact hlt
  exact ⟨he_sol, he_mem, hunif⟩

/-- Convergence of bounded monotone nondecreasing global solutions of the autonomous parabolic
Cauchy problem $u_t - \Delta_V u = f(x, u)$ to an elliptic equilibrium $e$ solving
$-\Delta_V e = f(x, e)$, with uniform convergence $\max_{x \in V} |u(x, t) - e(x)| \to 0$ as
$t \to +\infty$. -/
theorem parabolic_cauchy_tendsto_of_monotone
    (hG : IsWeightedGraph G ω μ)
    {f : V → ℝ → ℝ} {φ : V → ℝ} {u u' : V → ℝ → ℝ} {a b : ℝ}
    (hsol : IsGlobalParabolicCauchySol ω μ (fun x _ r ↦ f x r) φ u u')
    (hmono : ∀ x : V, MonotoneOn (u x) (Set.Ici 0))
    (hbnd : ∀ x : V, ∀ t : ℝ, 0 ≤ t → u x t ∈ Set.Icc a b)
    (hf : ∀ x : V, ContinuousOn (f x) (Set.Icc a b)) :
    ∃ e : V → ℝ,
      IsEllipticCauchySol ω μ 0 0 f e ∧
      (∀ x : V, e x ∈ Set.Icc a b) ∧
      (∀ x : V, Filter.Tendsto (u x) Filter.atTop (nhds (e x))) ∧
      Filter.Tendsto
        (fun t ↦ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hG.connected.nonempty)
          (fun x ↦ |u x t - e x|))
        Filter.atTop (nhds 0) := by
  let e : V → ℝ := fun x ↦ ⨆ t : ℝ, u x (max t 0)
  have htend : ∀ x : V, Filter.Tendsto (u x) Filter.atTop (nhds (e x)) := fun x ↦ by
    have hv_mono : Monotone (fun t : ℝ ↦ u x (max t 0)) := fun s t hst ↦
      hmono x (le_max_right s 0) (le_max_right t 0) (max_le_max_right 0 hst)
    have hv_bdd : BddAbove (Set.range fun t : ℝ ↦ u x (max t 0)) :=
      ⟨b, by rintro _ ⟨t, rfl⟩; exact (hbnd x (max t 0) (le_max_right t 0)).2⟩
    refine (tendsto_atTop_ciSup hv_mono hv_bdd).congr' ?_
    filter_upwards [Filter.Ici_mem_atTop (0 : ℝ)] with t ht
    rw [max_eq_left ht]
  obtain ⟨he_sol, he_mem, hunif⟩ := parabolic_cauchy_tendsto_of_tendsto hG hsol hbnd hf htend
  exact ⟨e, he_sol, he_mem, htend, hunif⟩

/-- Convergence of bounded antitone (monotone nonincreasing) global solutions of the autonomous
parabolic Cauchy problem $u_t - \Delta_V u = f(x, u)$ to an elliptic equilibrium $e$ solving
$-\Delta_V e = f(x, e)$, with uniform convergence $\max_{x \in V} |u(x, t) - e(x)| \to 0$ as
$t \to +\infty$. -/
theorem parabolic_cauchy_tendsto_of_antitone
    (hG : IsWeightedGraph G ω μ)
    {f : V → ℝ → ℝ} {φ : V → ℝ} {u u' : V → ℝ → ℝ} {a b : ℝ}
    (hsol : IsGlobalParabolicCauchySol ω μ (fun x _ r ↦ f x r) φ u u')
    (hanti : ∀ x : V, AntitoneOn (u x) (Set.Ici 0))
    (hbnd : ∀ x : V, ∀ t : ℝ, 0 ≤ t → u x t ∈ Set.Icc a b)
    (hf : ∀ x : V, ContinuousOn (f x) (Set.Icc a b)) :
    ∃ e : V → ℝ,
      IsEllipticCauchySol ω μ 0 0 f e ∧
      (∀ x : V, e x ∈ Set.Icc a b) ∧
      (∀ x : V, Filter.Tendsto (u x) Filter.atTop (nhds (e x))) ∧
      Filter.Tendsto
        (fun t ↦ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hG.connected.nonempty)
          (fun x ↦ |u x t - e x|))
        Filter.atTop (nhds 0) := by
  let e : V → ℝ := fun x ↦ ⨅ t : ℝ, u x (max t 0)
  have htend : ∀ x : V, Filter.Tendsto (u x) Filter.atTop (nhds (e x)) := fun x ↦ by
    have hv_anti : Antitone (fun t : ℝ ↦ u x (max t 0)) := fun s t hst ↦
      hanti x (le_max_right s 0) (le_max_right t 0) (max_le_max_right 0 hst)
    have hv_bdd : BddBelow (Set.range fun t : ℝ ↦ u x (max t 0)) :=
      ⟨a, by rintro _ ⟨t, rfl⟩; exact (hbnd x (max t 0) (le_max_right t 0)).1⟩
    refine (tendsto_atTop_ciInf hv_anti hv_bdd).congr' ?_
    filter_upwards [Filter.Ici_mem_atTop (0 : ℝ)] with t ht
    rw [max_eq_left ht]
  obtain ⟨he_sol, he_mem, hunif⟩ := parabolic_cauchy_tendsto_of_tendsto hG hsol hbnd hf htend
  exact ⟨e, he_sol, he_mem, htend, hunif⟩

end Convergence

end Papers.arxiv_2208_06637
