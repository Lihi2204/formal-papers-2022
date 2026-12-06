module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sirendaoreji, "Weierstrass type projective
   Riccati equation expansion method and solutions of KdV equation", arXiv:2205.05766 (v1),
   https://arxiv.org/abs/2205.05766. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Projective Riccati Equations and Weierstrass-Type Solutions

Formalization of Section 2 (Equations (2)–(12)) of Sirendaoreji,
*Weierstrass type projective Riccati equation expansion method and solutions of KdV equation*
(`arXiv:2205.05766v1`).

## Main declarations

- `Papers.arxiv_2205_05766.weierstrassG2`, `Papers.arxiv_2205_05766.weierstrassG3`:
  the Weierstrass invariants $g_2 = p^2 q^2 / 12$ and $g_3 = p^3 q^3 / 216$ (`eq2:12`).
- `Papers.arxiv_2205_05766.IsWeierstrassODE`: predicate expressing that $w(\xi)$ solves
  $(w'(\xi))^2 = 4 w(\xi)^3 - g_2 w(\xi) - g_3$ and $w''(\xi) = 6 w(\xi)^2 - g_2 / 2$ on
  $S \subseteq \mathbb{R}$, together with `periodPair_weierstrassP_re_isWeierstrassODE` linking it
  to Mathlib's `PeriodPair.weierstrassP`.
- `Papers.arxiv_2205_05766.IsProjectiveRiccatiSol`: predicate expressing that $(F, G)$ solves
  $F'(\xi) = p F(\xi) G(\xi)$, $G'(\xi) = q + p G(\xi)^2 - r F(\xi)$ (`eq2:3`).
- `Papers.arxiv_2205_05766.riccatiF1`..`riccatiG4` and theorems `riccatiSol1_sq`..
  `riccatiSol4_isProjectiveRiccatiSol`: all four Weierstrass-type solutions (`eq2:4`, `eq2:6`,
  `eq2:8`, `eq2:10`) and their quadratic relations (`eq2:5`, `eq2:7`, `eq2:9`, and repaired
  `eq2:11`).

## Source correspondence

- `SD39.tex` (`arXiv:2205.05766v1`), Section 2, Equations (`eq2:2`)–(`eq2:12`).

## Formalization Notes

- In `SD39.tex` Equation (`eq2:2`) (line 94), the Weierstrass ODE is printed without the square on
  the left-hand side as $dw/d\xi = 4w^3 - g_2 w - g_3$; here we formalize the standard squared
  equation $(dw/d\xi)^2 = 4w^3 - g_2 w - g_3$ together with its differentiated form
  $w''(\xi) = 6 w(\xi)^2 - g_2 / 2$ (which excludes spurious constant simple-root solutions such
  as $w \equiv pq/6$).
- In `SD39.tex` Equation (`eq2:11`) (line 140), the denominator of the quadratic term is printed as
  $q(p + 2)^2$; the exact algebraic relation satisfied by (`eq2:10`) (and used in Section 3(4),
  line 396) has denominator $q(p^2 + 2)^2$, which is formalized in `riccatiSol4_sq`.
-/

public noncomputable section

namespace Papers.arxiv_2205_05766

/-! ### Weierstrass invariants and differential equation -/

/-- The Weierstrass invariant $g_2 = p^2 q^2 / 12$ (`eq2:12`). -/
@[nolint defsWithUnderscore]
def weierstrassG2 (p q : ℝ) : ℝ := p ^ 2 * q ^ 2 / 12

/-- Definitional equation for `weierstrassG2`. -/
lemma weierstrassG2_def (p q : ℝ) : weierstrassG2 p q = p ^ 2 * q ^ 2 / 12 := by
  unfold weierstrassG2; rfl

/-- Evaluation lemma for `weierstrassG2`. -/
@[simp] lemma weierstrassG2_apply (p q : ℝ) : weierstrassG2 p q = p ^ 2 * q ^ 2 / 12 := by
  unfold weierstrassG2; rfl

/-- The Weierstrass invariant $g_3 = p^3 q^3 / 216$ (`eq2:12`). -/
@[nolint defsWithUnderscore]
def weierstrassG3 (p q : ℝ) : ℝ := p ^ 3 * q ^ 3 / 216

/-- Definitional equation for `weierstrassG3`. -/
lemma weierstrassG3_def (p q : ℝ) : weierstrassG3 p q = p ^ 3 * q ^ 3 / 216 := by
  unfold weierstrassG3; rfl

/-- Evaluation lemma for `weierstrassG3`. -/
@[simp] lemma weierstrassG3_apply (p q : ℝ) : weierstrassG3 p q = p ^ 3 * q ^ 3 / 216 := by
  unfold weierstrassG3; rfl

/-- Factorization of the Weierstrass cubic $4 w^3 - g_2 w - g_3$ when
$g_2 = p^2 q^2 / 12$ and $g_3 = p^3 q^3 / 216$. -/
theorem weierstrass_poly_factor (p q w : ℝ) :
    4 * w ^ 3 - weierstrassG2 p q * w - weierstrassG3 p q =
      (p * q + 12 * w) ^ 2 * (6 * w - p * q) / 216 := by
  simp only [weierstrassG2_apply, weierstrassG3_apply]
  ring

/-- Factorization of the second-derivative polynomial $6 w^2 - g_2 / 2$ when
$g_2 = p^2 q^2 / 12$. -/
theorem weierstrass_secondDeriv_factor (p q w : ℝ) :
    6 * w ^ 2 - weierstrassG2 p q / 2 =
      (12 * w + p * q) * (12 * w - p * q) / 24 := by
  simp only [weierstrassG2_apply]
  ring

/-- Predicate asserting that $w : \mathbb{R} \to \mathbb{R}$ solves the Weierstrass differential
equation $(w'(\xi))^2 = 4 w(\xi)^3 - g_2 w(\xi) - g_3$ (`eq2:2`, repaired) together with its
differentiated form $w''(\xi) = 6 w(\xi)^2 - g_2 / 2$ on $S \subseteq \mathbb{R}$. -/
@[nolint defsWithUnderscore]
def IsWeierstrassODE (g₂ g₃ : ℝ) (w : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ ξ ∈ S,
    DifferentiableAt ℝ w ξ ∧
    HasDerivAt (deriv w) (6 * (w ξ) ^ 2 - g₂ / 2) ξ ∧
    (deriv w ξ) ^ 2 = 4 * (w ξ) ^ 3 - g₂ * w ξ - g₃

/-- Unfolding lemma for `IsWeierstrassODE`. -/
@[simp] theorem isWeierstrassODE_iff {g₂ g₃ : ℝ} {w : ℝ → ℝ} {S : Set ℝ} :
    IsWeierstrassODE g₂ g₃ w S ↔
      ∀ ξ ∈ S,
        DifferentiableAt ℝ w ξ ∧
        HasDerivAt (deriv w) (6 * (w ξ) ^ 2 - g₂ / 2) ξ ∧
        (deriv w ξ) ^ 2 = 4 * (w ξ) ^ 3 - g₂ * w ξ - g₃ := by
  unfold IsWeierstrassODE; rfl

/-- Differentiating $(w')^2 = 4 w^3 - g_2 w - g_3$ on an open neighborhood yields
$w''(\xi) = 6 w(\xi)^2 - g_2 / 2$ at every point where $w'(\xi) \neq 0$. -/
theorem secondDeriv_eq_of_weierstrass_sq {g₂ g₃ : ℝ} {w w' w'' : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S)
    (hw : ∀ ξ ∈ S, HasDerivAt w (w' ξ) ξ)
    (hw' : ∀ ξ ∈ S, HasDerivAt w' (w'' ξ) ξ)
    (hsq : ∀ ξ ∈ S, (w' ξ) ^ 2 = 4 * (w ξ) ^ 3 - g₂ * w ξ - g₃)
    {ξ : ℝ} (hξ : ξ ∈ S) (hne : w' ξ ≠ 0) :
    w'' ξ = 6 * (w ξ) ^ 2 - g₂ / 2 := by
  have h1 : HasDerivAt (fun x ↦ (w' x) ^ 2) (2 * w' ξ * w'' ξ) ξ :=
    ((hw' ξ hξ).pow 2).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x ↦ 4 * (w x) ^ 3 - g₂ * w x - g₃)
      ((12 * (w ξ) ^ 2 - g₂) * w' ξ) ξ := by
    have hp : HasDerivAt (fun x ↦ 4 * (w x) ^ 3) (4 * (3 * (w ξ) ^ 2 * w' ξ)) ξ :=
      ((hw ξ hξ).pow 3).const_mul 4
    have hl : HasDerivAt (fun x ↦ g₂ * w x) (g₂ * w' ξ) ξ := (hw ξ hξ).const_mul g₂
    exact ((hp.sub hl).sub_const g₃).congr_deriv (by ring)
  have hev : (fun x ↦ (w' x) ^ 2) =ᶠ[nhds ξ] (fun x ↦ 4 * (w x) ^ 3 - g₂ * w x - g₃) :=
    Filter.eventuallyEq_of_mem (hS.mem_nhds hξ) fun x hx ↦ hsq x hx
  have heq : 2 * w' ξ * w'' ξ = (12 * (w ξ) ^ 2 - g₂) * w' ξ :=
    h1.unique (h2.congr_of_eventuallyEq hev)
  have hmul : w' ξ * (2 * w'' ξ - (12 * (w ξ) ^ 2 - g₂)) = 0 := by linear_combination heq
  rcases mul_eq_zero.mp hmul with h0 | h0
  · exact absurd h0 hne
  · linarith

/-- Helper to construct `IsWeierstrassODE` from explicit derivative functions `w'` and `w''`. -/
theorem isWeierstrassODE_of_hasDerivAt {g₂ g₃ : ℝ} {w w' w'' : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S)
    (hw : ∀ ξ ∈ S, HasDerivAt w (w' ξ) ξ)
    (hw' : ∀ ξ ∈ S, HasDerivAt w' (w'' ξ) ξ)
    (hw'' : ∀ ξ ∈ S, w'' ξ = 6 * (w ξ) ^ 2 - g₂ / 2)
    (hsq : ∀ ξ ∈ S, (w' ξ) ^ 2 = 4 * (w ξ) ^ 3 - g₂ * w ξ - g₃) :
    IsWeierstrassODE g₂ g₃ w S := by
  intro ξ hξ
  have hdiff : DifferentiableAt ℝ w ξ := (hw ξ hξ).differentiableAt
  have heq : deriv w =ᶠ[nhds ξ] w' :=
    Filter.eventuallyEq_of_mem (hS.mem_nhds hξ) fun x hx ↦ (hw x hx).deriv
  have hd : HasDerivAt (deriv w) (6 * (w ξ) ^ 2 - g₂ / 2) ξ := by
    rw [← hw'' ξ hξ]
    exact (hw' ξ hξ).congr_of_eventuallyEq heq
  have hsq' : (deriv w ξ) ^ 2 = 4 * (w ξ) ^ 3 - g₂ * w ξ - g₃ := by
    rw [(hw ξ hξ).deriv]
    exact hsq ξ hξ
  exact ⟨hdiff, hd, hsq'⟩

/-- Restriction of Mathlib's complex Weierstrass elliptic function `PeriodPair.weierstrassP` to an
open real domain $S \subseteq \mathbb{R}$ disjoint from the period lattice $L$ where the values and
first derivatives are real solves `IsWeierstrassODE`. -/
theorem periodPair_weierstrassP_re_isWeierstrassODE (L : PeriodPair) (g₂ g₃ : ℝ)
    (hg₂ : L.g₂ = (g₂ : ℂ)) (hg₃ : L.g₃ = (g₃ : ℂ))
    {S : Set ℝ} (hS : IsOpen S)
    (hlat : ∀ ξ ∈ S, (ξ : ℂ) ∉ L.lattice)
    (hreP : ∀ ξ ∈ S, (L.weierstrassP (ξ : ℂ)).im = 0)
    (hreP' : ∀ ξ ∈ S, (L.derivWeierstrassP (ξ : ℂ)).im = 0) :
    IsWeierstrassODE g₂ g₃ (fun ξ : ℝ ↦ (L.weierstrassP (ξ : ℂ)).re) S := by
  let w : ℝ → ℝ := fun ξ ↦ (L.weierstrassP (ξ : ℂ)).re
  let w' : ℝ → ℝ := fun ξ ↦ (L.derivWeierstrassP (ξ : ℂ)).re
  let w'' : ℝ → ℝ := fun ξ ↦ 6 * (w ξ) ^ 2 - g₂ / 2
  have hw : ∀ ξ ∈ S, HasDerivAt w (w' ξ) ξ := by
    intro ξ hξ
    have hdiffC : DifferentiableAt ℂ L.weierstrassP (ξ : ℂ) :=
      (L.differentiableOn_weierstrassP (ξ : ℂ) (hlat ξ hξ)).differentiableAt
        (L.isClosed_lattice.isOpen_compl.mem_nhds (hlat ξ hξ))
    have hdC : HasDerivAt L.weierstrassP (L.derivWeierstrassP (ξ : ℂ)) (ξ : ℂ) := by
      rw [← L.deriv_weierstrassP]
      exact hdiffC.hasDerivAt
    exact hdC.real_of_complex
  have hsq : ∀ ξ ∈ S, (w' ξ) ^ 2 = 4 * (w ξ) ^ 3 - g₂ * w ξ - g₃ := by
    intro ξ hξ
    have hC := L.derivWeierstrassP_sq (ξ : ℂ) (hlat ξ hξ)
    have hP : L.weierstrassP (ξ : ℂ) = (w ξ : ℂ) := Complex.ext rfl (hreP ξ hξ)
    have hP' : L.derivWeierstrassP (ξ : ℂ) = (w' ξ : ℂ) := Complex.ext rfl (hreP' ξ hξ)
    rw [hP, hP', hg₂, hg₃] at hC
    exact_mod_cast hC
  have hw' : ∀ ξ ∈ S, HasDerivAt w' (w'' ξ) ξ := by
    intro ξ hξ
    have hU : IsOpen (L.latticeᶜ : Set ℂ) := L.isClosed_lattice.isOpen_compl
    have hdiff'C : ∀ z ∈ (L.latticeᶜ : Set ℂ), DifferentiableAt ℂ L.derivWeierstrassP z :=
      fun z hz ↦
        (L.differentiableOn_derivWeierstrassP z hz).differentiableAt (hU.mem_nhds hz)
    have hderiv2C : ∀ z ∈ (L.latticeᶜ : Set ℂ),
        deriv L.derivWeierstrassP z = 6 * L.weierstrassP z ^ 2 - L.g₂ / 2 := by
      intro z hz
      have hdiffC : DifferentiableAt ℂ L.weierstrassP z :=
        (L.differentiableOn_weierstrassP z hz).differentiableAt (hU.mem_nhds hz)
      have hdC : HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z := by
        rw [← L.deriv_weierstrassP]
        exact hdiffC.hasDerivAt
      have hsqC : (fun u : ℂ ↦ L.derivWeierstrassP u ^ 2) =ᶠ[nhds z]
          (fun u : ℂ ↦ 4 * L.weierstrassP u ^ 3 - L.g₂ * L.weierstrassP u - L.g₃) :=
        Filter.eventuallyEq_of_mem (hU.mem_nhds hz) fun u hu ↦ L.derivWeierstrassP_sq u hu
      have hL : HasDerivAt (fun u : ℂ ↦ L.derivWeierstrassP u ^ 2)
          (2 * L.derivWeierstrassP z * deriv L.derivWeierstrassP z) z :=
        ((hdiff'C z hz).hasDerivAt.pow 2).congr_deriv (by ring)
      have hR : HasDerivAt (fun u : ℂ ↦ 4 * L.weierstrassP u ^ 3 - L.g₂ * L.weierstrassP u - L.g₃)
          ((12 * L.weierstrassP z ^ 2 - L.g₂) * L.derivWeierstrassP z) z := by
        have hp : HasDerivAt (fun u : ℂ ↦ 4 * L.weierstrassP u ^ 3)
            (4 * (3 * L.weierstrassP z ^ 2 * L.derivWeierstrassP z)) z := (hdC.pow 3).const_mul 4
        have hl : HasDerivAt (fun u : ℂ ↦ L.g₂ * L.weierstrassP u)
            (L.g₂ * L.derivWeierstrassP z) z :=
          hdC.const_mul L.g₂
        exact ((hp.sub hl).sub_const L.g₃).congr_deriv (by ring)
      have heqC : 2 * L.derivWeierstrassP z * deriv L.derivWeierstrassP z =
          (12 * L.weierstrassP z ^ 2 - L.g₂) * L.derivWeierstrassP z :=
        hL.unique (hR.congr_of_eventuallyEq hsqC)
      by_cases hp0 : L.derivWeierstrassP z = 0
      · have hpre : IsPreconnected (L.latticeᶜ : Set ℂ) :=
          (Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
            (countable_of_Lindelof_of_discrete (X := L.lattice))).2
        have hana : AnalyticOnNhd ℂ L.derivWeierstrassP (L.latticeᶜ : Set ℂ) :=
          L.analyticOnNhd_derivWeierstrassP
        have hnotzero : ∃ u ∈ (L.latticeᶜ : Set ℂ), L.derivWeierstrassP u ≠ 0 := by
          by_contra hall
          push Not at hall
          have hconst : Set.EqOn L.weierstrassP (fun _ ↦ L.weierstrassP (L.ω₁ / 2))
              (L.latticeᶜ : Set ℂ) :=
            hU.eqOn_of_deriv_eq (𝕜 := ℂ) hpre L.differentiableOn_weierstrassP
              (differentiableOn_const _)
              (fun v hv ↦ by rw [L.deriv_weierstrassP, hall v hv, deriv_const])
              L.ω₁_div_two_notMem_lattice rfl
          have hlim : Filter.Tendsto L.weierstrassP (nhdsWithin 0 {0}ᶜ)
              (nhds (L.weierstrassP (L.ω₁ / 2))) := by
            refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
            have hev : ∀ᶠ u in nhds (0 : ℂ), u ∈ ((L.lattice : Set ℂ) \ {0})ᶜ :=
              L.compl_lattice_sdiff_singleton_mem_nhds 0
            filter_upwards [eventually_nhdsWithin_of_eventually_nhds hev,
              self_mem_nhdsWithin] with u hu hu0
            have hul : u ∉ L.lattice := fun hmem ↦ hu ⟨hmem, hu0⟩
            exact (hconst hul).symm
          have h1z : ∀ z ∈ ({0}ᶜ : Set ℂ),
              z ^ 2 * L.weierstrassP z = z ^ 2 * L.weierstrassPExcept 0 z + 1 := by
            intro z hz0
            have hadd := L.weierstrassPExcept_add 0 z
            simp only [ZeroMemClass.coe_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
              not_false_eq_true, zero_pow, div_zero] at hadd
            rw [← hadd, mul_add]
            congr 1
            exact mul_one_div_cancel (pow_ne_zero 2 hz0)
          have ht0 : Filter.Tendsto (fun z : ℂ ↦ z ^ 2 * L.weierstrassP z)
              (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
            simpa using ((continuous_id.pow 2).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds).mul hlim
          have ht1 : Filter.Tendsto (fun z : ℂ ↦ z ^ 2 * L.weierstrassPExcept 0 z + 1)
              (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
            have hc : Filter.Tendsto (L.weierstrassPExcept 0)
                (nhdsWithin 0 {0}ᶜ) (nhds (L.weierstrassPExcept 0 0)) :=
              (L.analyticAt_weierstrassPExcept 0).continuousAt.tendsto.mono_left
                nhdsWithin_le_nhds
            simpa using (((continuous_id.pow 2).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds).mul hc).add tendsto_const_nhds
          have h01 : (0 : ℂ) = 1 :=
            tendsto_nhds_unique (ht0.congr' (eventuallyEq_nhdsWithin_of_eqOn h1z)) ht1
          exact zero_ne_one h01
        obtain ⟨u₀, hu₀, hne₀⟩ := hnotzero
        have hevne : ∀ᶠ u in nhdsWithin z {z}ᶜ, L.derivWeierstrassP u ≠ 0 := by
          rcases (hana z hz).eventually_eq_zero_or_eventually_ne_zero with hzero | hne
          · exfalso
            have := hana.eqOn_of_preconnected_of_frequently_eq
              (fun _ _ ↦ analyticAt_const) hpre hz
              (hzero.filter_mono nhdsWithin_le_nhds).frequently hu₀
            exact hne₀ this
          · exact hne
        have hev_eq : (fun u ↦ deriv L.derivWeierstrassP u) =ᶠ[nhdsWithin z {z}ᶜ]
            (fun u ↦ 6 * L.weierstrassP u ^ 2 - L.g₂ / 2) := by
          filter_upwards [hevne,
            eventually_nhdsWithin_of_eventually_nhds (hU.mem_nhds hz)] with u hpu huz
          have hdC' : HasDerivAt L.weierstrassP (L.derivWeierstrassP u) u := by
            rw [← L.deriv_weierstrassP]
            exact ((L.differentiableOn_weierstrassP u huz).differentiableAt
              (hU.mem_nhds huz)).hasDerivAt
          have hsqC' : (fun v : ℂ ↦ L.derivWeierstrassP v ^ 2) =ᶠ[nhds u]
              (fun v : ℂ ↦ 4 * L.weierstrassP v ^ 3 - L.g₂ * L.weierstrassP v - L.g₃) :=
            Filter.eventuallyEq_of_mem (hU.mem_nhds huz) fun v hv ↦ L.derivWeierstrassP_sq v hv
          have hL' : HasDerivAt (fun v : ℂ ↦ L.derivWeierstrassP v ^ 2)
              (2 * L.derivWeierstrassP u * deriv L.derivWeierstrassP u) u :=
            ((hdiff'C u huz).hasDerivAt.pow 2).congr_deriv (by ring)
          have hR' : HasDerivAt
              (fun v : ℂ ↦ 4 * L.weierstrassP v ^ 3 - L.g₂ * L.weierstrassP v - L.g₃)
              ((12 * L.weierstrassP u ^ 2 - L.g₂) * L.derivWeierstrassP u) u := by
            have hp : HasDerivAt (fun v : ℂ ↦ 4 * L.weierstrassP v ^ 3)
                (4 * (3 * L.weierstrassP u ^ 2 * L.derivWeierstrassP u)) u :=
              (hdC'.pow 3).const_mul 4
            have hl : HasDerivAt (fun v : ℂ ↦ L.g₂ * L.weierstrassP v)
                (L.g₂ * L.derivWeierstrassP u) u :=
              hdC'.const_mul L.g₂
            exact ((hp.sub hl).sub_const L.g₃).congr_deriv (by ring)
          have heqC' : 2 * L.derivWeierstrassP u * deriv L.derivWeierstrassP u =
              (12 * L.weierstrassP u ^ 2 - L.g₂) * L.derivWeierstrassP u :=
            hL'.unique (hR'.congr_of_eventuallyEq hsqC')
          have hmul : L.derivWeierstrassP u *
              (2 * deriv L.derivWeierstrassP u - (12 * L.weierstrassP u ^ 2 - L.g₂)) = 0 := by
            linear_combination heqC'
          rcases mul_eq_zero.mp hmul with h0 | h0
          · exact absurd h0 hpu
          · linear_combination (1 / 2 : ℂ) * h0
        have hc1 : ContinuousAt (deriv L.derivWeierstrassP) z :=
          ((hana z hz).deriv.differentiableAt).continuousAt
        have hc2 : ContinuousAt (fun u : ℂ ↦ 6 * L.weierstrassP u ^ 2 - L.g₂ / 2) z := by
          have hdC'' : DifferentiableAt ℂ L.weierstrassP z :=
            (L.differentiableOn_weierstrassP z hz).differentiableAt (hU.mem_nhds hz)
          exact ((hdC''.continuousAt.pow 2).const_mul 6).sub continuousAt_const
        exact tendsto_nhds_unique
          (hc1.continuousWithinAt.tendsto.congr' hev_eq)
          hc2.continuousWithinAt.tendsto
      · have hmul : L.derivWeierstrassP z *
            (2 * deriv L.derivWeierstrassP z - (12 * L.weierstrassP z ^ 2 - L.g₂)) = 0 := by
          linear_combination heqC
        rcases mul_eq_zero.mp hmul with h0 | h0
        · exact absurd h0 hp0
        · linear_combination (1 / 2 : ℂ) * h0
    have hd'R : HasDerivAt w' (deriv L.derivWeierstrassP (ξ : ℂ)).re ξ :=
      (hdiff'C (ξ : ℂ) (hlat ξ hξ)).hasDerivAt.real_of_complex
    have hre2 : (deriv L.derivWeierstrassP (ξ : ℂ)).re = w'' ξ := by
      rw [hderiv2C (ξ : ℂ) (hlat ξ hξ)]
      have hP : L.weierstrassP (ξ : ℂ) = (w ξ : ℂ) := Complex.ext rfl (hreP ξ hξ)
      rw [hP, hg₂]
      simp only [w'']
      norm_cast
    rwa [hre2] at hd'R
  exact isWeierstrassODE_of_hasDerivAt hS hw hw' (fun _ _ ↦ rfl) hsq

/-! ### Projective Riccati system -/

/-- The projective Riccati differential system (`eq2:3`):
$F'(\xi) = p F(\xi) G(\xi)$ and
$G'(\xi) = q + p G(\xi)^2 - r F(\xi)$ on $S \subseteq \mathbb{R}$. -/
@[nolint defsWithUnderscore]
def IsProjectiveRiccatiSol (p q r : ℝ) (F G : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ ξ ∈ S,
    HasDerivAt F (p * F ξ * G ξ) ξ ∧
    HasDerivAt G (q + p * G ξ ^ 2 - r * F ξ) ξ

/-- Unfolding lemma for `IsProjectiveRiccatiSol`. -/
@[simp] theorem isProjectiveRiccatiSol_iff {p q r : ℝ} {F G : ℝ → ℝ} {S : Set ℝ} :
    IsProjectiveRiccatiSol p q r F G S ↔
      ∀ ξ ∈ S,
        HasDerivAt F (p * F ξ * G ξ) ξ ∧
        HasDerivAt G (q + p * G ξ ^ 2 - r * F ξ) ξ := by
  unfold IsProjectiveRiccatiSol; rfl

/-! ### First Weierstrass-type solution (`eq2:4`, `eq2:5`) -/

/-- First Weierstrass-type $F$-component (`eq2:4`):
$F_1(\xi) = \frac{q}{6r} + \frac{2}{pr} w(\xi)$. -/
@[nolint defsWithUnderscore]
def riccatiF1 (p q r : ℝ) (w : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  q / (6 * r) + 2 / (p * r) * w ξ

/-- Definitional equation for `riccatiF1`. -/
lemma riccatiF1_def (p q r : ℝ) (w : ℝ → ℝ) :
    riccatiF1 p q r w = fun ξ ↦ q / (6 * r) + 2 / (p * r) * w ξ := by
  unfold riccatiF1; rfl

/-- Evaluation lemma for `riccatiF1`. -/
@[simp] lemma riccatiF1_apply (p q r : ℝ) (w : ℝ → ℝ) (ξ : ℝ) :
    riccatiF1 p q r w ξ = q / (6 * r) + 2 / (p * r) * w ξ := by
  unfold riccatiF1; rfl

/-- First Weierstrass-type $G$-component (`eq2:4`):
$G_1(\xi) = \frac{12 w'(\xi)}{p (p q + 12 w(\xi))}$. -/
@[nolint defsWithUnderscore]
def riccatiG1 (p q : ℝ) (w w' : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  12 * w' ξ / (p * (p * q + 12 * w ξ))

/-- Definitional equation for `riccatiG1`. -/
lemma riccatiG1_def (p q : ℝ) (w w' : ℝ → ℝ) :
    riccatiG1 p q w w' = fun ξ ↦ 12 * w' ξ / (p * (p * q + 12 * w ξ)) := by
  unfold riccatiG1; rfl

/-- Evaluation lemma for `riccatiG1`. -/
@[simp] lemma riccatiG1_apply (p q : ℝ) (w w' : ℝ → ℝ) (ξ : ℝ) :
    riccatiG1 p q w w' ξ = 12 * w' ξ / (p * (p * q + 12 * w ξ)) := by
  unfold riccatiG1; rfl

/-- Quadratic algebraic relation (`eq2:5`) for the first Weierstrass-type solution:
$G_1(\xi)^2 = -\frac{q}{p} + \frac{2r}{p} F_1(\xi)$. -/
theorem riccatiSol1_sq {p q r : ℝ} (hp : p ≠ 0) (hr : r ≠ 0) {w w' : ℝ → ℝ} {ξ : ℝ}
    (hden : p * q + 12 * w ξ ≠ 0)
    (hsq : (w' ξ) ^ 2 = 4 * (w ξ) ^ 3 - weierstrassG2 p q * w ξ - weierstrassG3 p q) :
    (riccatiG1 p q w w' ξ) ^ 2 = -q / p + 2 * r / p * riccatiF1 p q r w ξ := by
  simp only [riccatiG1_apply, riccatiF1_apply]
  have hpoly : (w' ξ) ^ 2 = (p * q + 12 * w ξ) ^ 2 * (6 * w ξ - p * q) / 216 :=
    hsq.trans (weierstrass_poly_factor p q (w ξ))
  have hden2 : p * (p * q + 12 * w ξ) ≠ 0 := mul_ne_zero hp hden
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hden2)]
  have hrhs : (-q / p + 2 * r / p * (q / (6 * r) + 2 / (p * r) * w ξ)) *
      (p * (p * q + 12 * w ξ)) ^ 2 =
      2 / 3 * ((p * q + 12 * w ξ) ^ 2 * (6 * w ξ - p * q)) := by
    field_simp
    ring
  rw [hrhs]
  linear_combination 144 * hpoly

/-- The first Weierstrass-type pair (`eq2:4`) solves the projective Riccati system (`eq2:3`). -/
theorem riccatiSol1_isProjectiveRiccatiSol {p q r : ℝ} (hp : p ≠ 0) (hr : r ≠ 0)
    {w : ℝ → ℝ} {S : Set ℝ}
    (hw : IsWeierstrassODE (weierstrassG2 p q) (weierstrassG3 p q) w S)
    (hden : ∀ ξ ∈ S, p * q + 12 * w ξ ≠ 0) :
    IsProjectiveRiccatiSol p q r (riccatiF1 p q r w) (riccatiG1 p q w (deriv w)) S := by
  intro ξ hξ
  obtain ⟨hdiff, hd2, hsq⟩ := hw ξ hξ
  have hd1 : HasDerivAt w (deriv w ξ) ξ := hdiff.hasDerivAt
  have hdenξ : p * q + 12 * w ξ ≠ 0 := hden ξ hξ
  have hden2 : p * (p * q + 12 * w ξ) ≠ 0 := mul_ne_zero hp hdenξ
  refine ⟨?_, ?_⟩
  · have hF : HasDerivAt (riccatiF1 p q r w) (2 / (p * r) * deriv w ξ) ξ :=
      (hd1.const_mul (2 / (p * r))).const_add (q / (6 * r))
    refine hF.congr_deriv ?_
    simp only [riccatiF1_apply, riccatiG1_apply]
    generalize hD_def : p * q + 12 * w ξ = D at hdenξ ⊢
    field_simp
    subst hD_def
    ring
  · have hnum : HasDerivAt (fun x ↦ 12 * deriv w x)
        (12 * (6 * (w ξ) ^ 2 - weierstrassG2 p q / 2)) ξ :=
      hd2.const_mul 12
    have hdenom : HasDerivAt (fun x ↦ p * (p * q + 12 * w x)) (p * (12 * deriv w ξ)) ξ :=
      ((hd1.const_mul 12).const_add (p * q)).const_mul p
    have hG : HasDerivAt (riccatiG1 p q w (deriv w))
        ((12 * (6 * (w ξ) ^ 2 - weierstrassG2 p q / 2) * (p * (p * q + 12 * w ξ)) -
          12 * deriv w ξ * (p * (12 * deriv w ξ))) /
          (p * (p * q + 12 * w ξ)) ^ 2) ξ :=
      hnum.div hdenom hden2
    refine hG.congr_deriv ?_
    have hpoly : (deriv w ξ) ^ 2 = (p * q + 12 * w ξ) ^ 2 * (6 * w ξ - p * q) / 216 :=
      hsq.trans (weierstrass_poly_factor p q (w ξ))
    simp only [riccatiF1_apply, riccatiG1_apply, weierstrassG2_apply]
    rw [div_eq_iff (pow_ne_zero 2 hden2)]
    have hrhs : (q + p * (12 * deriv w ξ / (p * (p * q + 12 * w ξ))) ^ 2 -
        r * (q / (6 * r) + 2 / (p * r) * w ξ)) * (p * (p * q + 12 * w ξ)) ^ 2 =
        144 * p * (deriv w ξ) ^ 2 +
          p * (p * q + 12 * w ξ) ^ 2 * (5 * p * q - 12 * w ξ) / 6 := by
      rw [div_pow]
      generalize hD_def : p * q + 12 * w ξ = D at hdenξ ⊢
      field_simp
      subst hD_def
      ring
    rw [hrhs]
    linear_combination -288 * p * hpoly

/-! ### Second Weierstrass-type solution (`eq2:6`, `eq2:7`) -/

/-- Second Weierstrass-type $F$-component (`eq2:6`):
$F_2(\xi) = \frac{5q}{6r} + \frac{5 q^2 p}{72 r w(\xi)}$. -/
@[nolint defsWithUnderscore]
def riccatiF2 (p q r : ℝ) (w : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  5 * q / (6 * r) + 5 * q ^ 2 * p / (72 * r * w ξ)

/-- Definitional equation for `riccatiF2`. -/
lemma riccatiF2_def (p q r : ℝ) (w : ℝ → ℝ) :
    riccatiF2 p q r w = fun ξ ↦ 5 * q / (6 * r) + 5 * q ^ 2 * p / (72 * r * w ξ) := by
  unfold riccatiF2; rfl

/-- Evaluation lemma for `riccatiF2`. -/
@[simp] lemma riccatiF2_apply (p q r : ℝ) (w : ℝ → ℝ) (ξ : ℝ) :
    riccatiF2 p q r w ξ = 5 * q / (6 * r) + 5 * q ^ 2 * p / (72 * r * w ξ) := by
  unfold riccatiF2; rfl

/-- Second Weierstrass-type $G$-component (`eq2:6`):
$G_2(\xi) = \frac{-q w'(\xi)}{(q p + 12 w(\xi)) w(\xi)}$. -/
@[nolint defsWithUnderscore]
def riccatiG2 (p q : ℝ) (w w' : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  -q * w' ξ / ((q * p + 12 * w ξ) * w ξ)

/-- Definitional equation for `riccatiG2`. -/
lemma riccatiG2_def (p q : ℝ) (w w' : ℝ → ℝ) :
    riccatiG2 p q w w' = fun ξ ↦ -q * w' ξ / ((q * p + 12 * w ξ) * w ξ) := by
  unfold riccatiG2; rfl

/-- Evaluation lemma for `riccatiG2`. -/
@[simp] lemma riccatiG2_apply (p q : ℝ) (w w' : ℝ → ℝ) (ξ : ℝ) :
    riccatiG2 p q w w' ξ = -q * w' ξ / ((q * p + 12 * w ξ) * w ξ) := by
  unfold riccatiG2; rfl

/-- Quadratic algebraic relation (`eq2:7`) for the second Weierstrass-type solution:
$G_2(\xi)^2 = -\frac{q}{p} + \frac{2r}{p} F_2(\xi) - \frac{24 r^2}{25 p q} F_2(\xi)^2$. -/
theorem riccatiSol2_sq {p q r : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    {w w' : ℝ → ℝ} {ξ : ℝ} (hw0 : w ξ ≠ 0) (hden : q * p + 12 * w ξ ≠ 0)
    (hsq : (w' ξ) ^ 2 = 4 * (w ξ) ^ 3 - weierstrassG2 p q * w ξ - weierstrassG3 p q) :
    (riccatiG2 p q w w' ξ) ^ 2 =
      -q / p + 2 * r / p * riccatiF2 p q r w ξ -
        24 * r ^ 2 / (25 * p * q) * (riccatiF2 p q r w ξ) ^ 2 := by
  simp only [riccatiG2_apply, riccatiF2_apply]
  have hpoly : (w' ξ) ^ 2 = (p * q + 12 * w ξ) ^ 2 * (6 * w ξ - p * q) / 216 :=
    hsq.trans (weierstrass_poly_factor p q (w ξ))
  have hden2 : (q * p + 12 * w ξ) * w ξ ≠ 0 := mul_ne_zero hden hw0
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hden2)]
  have hrhs : (-q / p + 2 * r / p * (5 * q / (6 * r) + 5 * q ^ 2 * p / (72 * r * w ξ)) -
      24 * r ^ 2 / (25 * p * q) * (5 * q / (6 * r) + 5 * q ^ 2 * p / (72 * r * w ξ)) ^ 2) *
      ((q * p + 12 * w ξ) * w ξ) ^ 2 =
      q ^ 2 * ((p * q + 12 * w ξ) ^ 2 * (6 * w ξ - p * q)) / 216 := by
    field_simp
    ring
  rw [hrhs]
  linear_combination q ^ 2 * hpoly

/-- The second Weierstrass-type pair (`eq2:6`) solves the projective Riccati system (`eq2:3`). -/
theorem riccatiSol2_isProjectiveRiccatiSol {p q r : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    {w : ℝ → ℝ} {S : Set ℝ}
    (hw : IsWeierstrassODE (weierstrassG2 p q) (weierstrassG3 p q) w S)
    (hw0 : ∀ ξ ∈ S, w ξ ≠ 0)
    (hden : ∀ ξ ∈ S, q * p + 12 * w ξ ≠ 0) :
    IsProjectiveRiccatiSol p q r (riccatiF2 p q r w) (riccatiG2 p q w (deriv w)) S := by
  intro ξ hξ
  obtain ⟨hdiff, hd2, hsq⟩ := hw ξ hξ
  have hd1 : HasDerivAt w (deriv w ξ) ξ := hdiff.hasDerivAt
  have hw0ξ : w ξ ≠ 0 := hw0 ξ hξ
  have hdenξ : q * p + 12 * w ξ ≠ 0 := hden ξ hξ
  have hden2 : (q * p + 12 * w ξ) * w ξ ≠ 0 := mul_ne_zero hdenξ hw0ξ
  refine ⟨?_, ?_⟩
  · have hinv : HasDerivAt (fun x ↦ 5 * q ^ 2 * p * (72 * r * w x)⁻¹)
        (5 * q ^ 2 * p * (-(72 * r * deriv w ξ) / (72 * r * w ξ) ^ 2)) ξ :=
      ((hd1.const_mul (72 * r)).inv (mul_ne_zero (by norm_num [hr]) hw0ξ)).const_mul
        (5 * q ^ 2 * p)
    have hF : HasDerivAt (riccatiF2 p q r w)
        (5 * q ^ 2 * p * (-(72 * r * deriv w ξ) / (72 * r * w ξ) ^ 2)) ξ := by
      simpa [riccatiF2_def, div_eq_mul_inv] using hinv.const_add (5 * q / (6 * r))
    refine hF.congr_deriv ?_
    simp only [riccatiF2_apply, riccatiG2_apply]
    generalize hD_def : q * p + 12 * w ξ = D at hdenξ ⊢
    field_simp
    subst hD_def
    ring
  · have hnum : HasDerivAt (fun x ↦ -q * deriv w x)
        (-q * (6 * (w ξ) ^ 2 - weierstrassG2 p q / 2)) ξ := hd2.const_mul (-q)
    have hdenom : HasDerivAt (fun x ↦ (q * p + 12 * w x) * w x)
        (12 * deriv w ξ * w ξ + (q * p + 12 * w ξ) * deriv w ξ) ξ :=
      ((hd1.const_mul 12).const_add (q * p)).mul hd1
    have hG : HasDerivAt (riccatiG2 p q w (deriv w))
        ((-q * (6 * (w ξ) ^ 2 - weierstrassG2 p q / 2) * ((q * p + 12 * w ξ) * w ξ) -
          -q * deriv w ξ * (12 * deriv w ξ * w ξ + (q * p + 12 * w ξ) * deriv w ξ)) /
          ((q * p + 12 * w ξ) * w ξ) ^ 2) ξ :=
      hnum.div hdenom hden2
    refine hG.congr_deriv ?_
    have hpoly : (deriv w ξ) ^ 2 = (p * q + 12 * w ξ) ^ 2 * (6 * w ξ - p * q) / 216 :=
      hsq.trans (weierstrass_poly_factor p q (w ξ))
    simp only [riccatiF2_apply, riccatiG2_apply, weierstrassG2_apply]
    rw [div_eq_iff (pow_ne_zero 2 hden2)]
    have hrhs : (q + p * (-q * deriv w ξ / ((q * p + 12 * w ξ) * w ξ)) ^ 2 -
        r * (5 * q / (6 * r) + 5 * q ^ 2 * p / (72 * r * w ξ))) *
        ((q * p + 12 * w ξ) * w ξ) ^ 2 =
        p * q ^ 2 * (deriv w ξ) ^ 2 +
          q * w ξ * (q * p + 12 * w ξ) ^ 2 * (12 * w ξ - 5 * p * q) / 72 := by
      rw [div_pow]
      generalize hD_def : q * p + 12 * w ξ = D at hdenξ ⊢
      field_simp
      subst hD_def
      ring
    rw [hrhs]
    linear_combination 24 * q * w ξ * hpoly

/-! ### Third Weierstrass-type solution (`eq2:8`, `eq2:9`) -/

/-- Third Weierstrass-type $F$-component (`eq2:8`):
$F_3(\xi) = \frac{(2 + q)(p q + 12 w(\xi))}{r (12 p + p q + 12 w(\xi))}$. -/
@[nolint defsWithUnderscore]
def riccatiF3 (p q r : ℝ) (w : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  (2 + q) * (p * q + 12 * w ξ) / (r * (12 * p + p * q + 12 * w ξ))

/-- Definitional equation for `riccatiF3`. -/
lemma riccatiF3_def (p q r : ℝ) (w : ℝ → ℝ) :
    riccatiF3 p q r w =
      fun ξ ↦ (2 + q) * (p * q + 12 * w ξ) / (r * (12 * p + p * q + 12 * w ξ)) := by
  unfold riccatiF3; rfl

/-- Evaluation lemma for `riccatiF3`. -/
@[simp] lemma riccatiF3_apply (p q r : ℝ) (w : ℝ → ℝ) (ξ : ℝ) :
    riccatiF3 p q r w ξ =
      (2 + q) * (p * q + 12 * w ξ) / (r * (12 * p + p * q + 12 * w ξ)) := by
  unfold riccatiF3; rfl

/-- Third Weierstrass-type $G$-component (`eq2:8`):
$G_3(\xi) = \frac{w'(\xi)}{(w(\xi) + p/2 + pq/12)^2 - p^2/4}$. -/
@[nolint defsWithUnderscore]
def riccatiG3 (p q : ℝ) (w w' : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  w' ξ / ((w ξ + p / 2 + p * q / 12) ^ 2 - p ^ 2 / 4)

/-- Definitional equation for `riccatiG3`. -/
lemma riccatiG3_def (p q : ℝ) (w w' : ℝ → ℝ) :
    riccatiG3 p q w w' = fun ξ ↦ w' ξ / ((w ξ + p / 2 + p * q / 12) ^ 2 - p ^ 2 / 4) := by
  unfold riccatiG3; rfl

/-- Evaluation lemma for `riccatiG3`. -/
@[simp] lemma riccatiG3_apply (p q : ℝ) (w w' : ℝ → ℝ) (ξ : ℝ) :
    riccatiG3 p q w w' ξ = w' ξ / ((w ξ + p / 2 + p * q / 12) ^ 2 - p ^ 2 / 4) := by
  unfold riccatiG3; rfl

/-- Factorization of the denominator of `riccatiG3`. -/
private lemma riccatiG3_denom_factor (p q w : ℝ) :
    (w + p / 2 + p * q / 12) ^ 2 - p ^ 2 / 4 =
      (p * q + 12 * w) * (12 * p + p * q + 12 * w) / 144 := by
  ring

/-- Quadratic algebraic relation (`eq2:9`) for the third Weierstrass-type solution:
$G_3(\xi)^2 = -\frac{q}{p} + \frac{2r}{p} F_3(\xi) - \frac{r^2 (q + 4)}{p (q + 2)^2} F_3(\xi)^2$. -/
theorem riccatiSol3_sq {p q r : ℝ} (hp : p ≠ 0) (hr : r ≠ 0) (hq2 : q + 2 ≠ 0)
    {w w' : ℝ → ℝ} {ξ : ℝ}
    (hdenA : p * q + 12 * w ξ ≠ 0)
    (hdenB : 12 * p + p * q + 12 * w ξ ≠ 0)
    (hsq : (w' ξ) ^ 2 = 4 * (w ξ) ^ 3 - weierstrassG2 p q * w ξ - weierstrassG3 p q) :
    (riccatiG3 p q w w' ξ) ^ 2 =
      -q / p + 2 * r / p * riccatiF3 p q r w ξ -
        r ^ 2 * (q + 4) / (p * (q + 2) ^ 2) * (riccatiF3 p q r w ξ) ^ 2 := by
  simp only [riccatiG3_apply, riccatiF3_apply]
  have hfac := riccatiG3_denom_factor p q (w ξ)
  rw [hfac]
  have hpoly : (w' ξ) ^ 2 = (p * q + 12 * w ξ) ^ 2 * (6 * w ξ - p * q) / 216 :=
    hsq.trans (weierstrass_poly_factor p q (w ξ))
  rw [div_pow, div_eq_iff (pow_ne_zero 2 (div_ne_zero (mul_ne_zero hdenA hdenB) (by norm_num)))]
  have hrhs : (-q / p + 2 * r / p *
      ((2 + q) * (p * q + 12 * w ξ) / (r * (12 * p + p * q + 12 * w ξ))) -
      r ^ 2 * (q + 4) / (p * (q + 2) ^ 2) *
        ((2 + q) * (p * q + 12 * w ξ) / (r * (12 * p + p * q + 12 * w ξ))) ^ 2) *
      ((p * q + 12 * w ξ) * (12 * p + p * q + 12 * w ξ) / 144) ^ 2 =
      (p * q + 12 * w ξ) ^ 2 * (6 * w ξ - p * q) / 216 := by
    rw [div_pow]
    generalize hB_def : 12 * p + p * q + 12 * w ξ = B at hdenB ⊢
    generalize hA_def : p * q + 12 * w ξ = A at hdenA ⊢
    field_simp
    subst hA_def hB_def
    ring
  rw [hrhs]
  exact hpoly

/-- The third Weierstrass-type pair (`eq2:8`) solves the projective Riccati system (`eq2:3`). -/
theorem riccatiSol3_isProjectiveRiccatiSol {p q r : ℝ} (hr : r ≠ 0)
    {w : ℝ → ℝ} {S : Set ℝ}
    (hw : IsWeierstrassODE (weierstrassG2 p q) (weierstrassG3 p q) w S)
    (hdenA : ∀ ξ ∈ S, p * q + 12 * w ξ ≠ 0)
    (hdenB : ∀ ξ ∈ S, 12 * p + p * q + 12 * w ξ ≠ 0) :
    IsProjectiveRiccatiSol p q r (riccatiF3 p q r w) (riccatiG3 p q w (deriv w)) S := by
  intro ξ hξ
  obtain ⟨hdiff, hd2, hsq⟩ := hw ξ hξ
  have hd1 : HasDerivAt w (deriv w ξ) ξ := hdiff.hasDerivAt
  have hA : p * q + 12 * w ξ ≠ 0 := hdenA ξ hξ
  have hB : 12 * p + p * q + 12 * w ξ ≠ 0 := hdenB ξ hξ
  have hfac := riccatiG3_denom_factor p q (w ξ)
  have hdenG : (w ξ + p / 2 + p * q / 12) ^ 2 - p ^ 2 / 4 ≠ 0 := by
    rw [hfac]
    exact div_ne_zero (mul_ne_zero hA hB) (by norm_num)
  have hpoly : (deriv w ξ) ^ 2 = (p * q + 12 * w ξ) ^ 2 * (6 * w ξ - p * q) / 216 :=
    hsq.trans (weierstrass_poly_factor p q (w ξ))
  refine ⟨?_, ?_⟩
  · have hnum : HasDerivAt (fun x ↦ (2 + q) * (p * q + 12 * w x))
        ((2 + q) * (12 * deriv w ξ)) ξ :=
      ((hd1.const_mul 12).const_add (p * q)).const_mul (2 + q)
    have hden : HasDerivAt (fun x ↦ r * (12 * p + p * q + 12 * w x))
        (r * (12 * deriv w ξ)) ξ :=
      ((hd1.const_mul 12).const_add (12 * p + p * q)).const_mul r
    have hF : HasDerivAt (riccatiF3 p q r w)
        (((2 + q) * (12 * deriv w ξ) * (r * (12 * p + p * q + 12 * w ξ)) -
          (2 + q) * (p * q + 12 * w ξ) * (r * (12 * deriv w ξ))) /
          (r * (12 * p + p * q + 12 * w ξ)) ^ 2) ξ :=
      hnum.div hden (mul_ne_zero hr hB)
    refine hF.congr_deriv ?_
    simp only [riccatiF3_apply, riccatiG3_apply, hfac]
    generalize hB_def : 12 * p + p * q + 12 * w ξ = B at hB ⊢
    generalize hA_def : p * q + 12 * w ξ = A at hA ⊢
    field_simp
    subst hA_def hB_def
    ring
  · have hden : HasDerivAt (fun x ↦ (w x + p / 2 + p * q / 12) ^ 2 - p ^ 2 / 4)
        (2 * (w ξ + p / 2 + p * q / 12) * deriv w ξ) ξ := by
      have hlin : HasDerivAt (fun x ↦ w x + p / 2 + p * q / 12) (deriv w ξ) ξ :=
        (hd1.add_const (p / 2)).add_const (p * q / 12)
      simpa [mul_assoc] using (hlin.pow 2).sub_const (p ^ 2 / 4)
    have hG : HasDerivAt (riccatiG3 p q w (deriv w))
        (((6 * (w ξ) ^ 2 - weierstrassG2 p q / 2) *
            ((w ξ + p / 2 + p * q / 12) ^ 2 - p ^ 2 / 4) -
          deriv w ξ * (2 * (w ξ + p / 2 + p * q / 12) * deriv w ξ)) /
          ((w ξ + p / 2 + p * q / 12) ^ 2 - p ^ 2 / 4) ^ 2) ξ :=
      hd2.div hden hdenG
    refine hG.congr_deriv ?_
    simp only [riccatiF3_apply, riccatiG3_apply, weierstrassG2_apply, hfac]
    rw [div_eq_iff (pow_ne_zero 2 (div_ne_zero (mul_ne_zero hA hB) (by norm_num)))]
    have hrhs : (q + p * (deriv w ξ /
        ((p * q + 12 * w ξ) * (12 * p + p * q + 12 * w ξ) / 144)) ^ 2 -
        r * ((2 + q) * (p * q + 12 * w ξ) / (r * (12 * p + p * q + 12 * w ξ)))) *
        ((p * q + 12 * w ξ) * (12 * p + p * q + 12 * w ξ) / 144) ^ 2 =
        p * (deriv w ξ) ^ 2 +
          (p * q + 12 * w ξ) ^ 2 * (12 * p + p * q + 12 * w ξ) *
            (q * (12 * p + p * q + 12 * w ξ) - (2 + q) * (p * q + 12 * w ξ)) / 20736 := by
      rw [div_pow]
      generalize hB_def : 12 * p + p * q + 12 * w ξ = B at hB ⊢
      generalize hA_def : p * q + 12 * w ξ = A at hA ⊢
      field_simp
      subst hA_def hB_def
      ring
    rw [hrhs]
    linear_combination -(12 * p + p * q + 12 * w ξ) / 6 * hpoly

/-! ### Fourth Weierstrass-type solution (`eq2:10`, repaired `eq2:11`) -/

/-- Fourth Weierstrass-type $F$-component (`eq2:10`):
$F_4(\xi) = \frac{q (p^2 + 2)(p q + 12 w(\xi))}{p r (12 q + p^2 q + 12 p w(\xi))}$. -/
@[nolint defsWithUnderscore]
def riccatiF4 (p q r : ℝ) (w : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  q * (p ^ 2 + 2) * (p * q + 12 * w ξ) / (p * r * (12 * q + p ^ 2 * q + 12 * p * w ξ))

/-- Definitional equation for `riccatiF4`. -/
lemma riccatiF4_def (p q r : ℝ) (w : ℝ → ℝ) :
    riccatiF4 p q r w = fun ξ ↦
      q * (p ^ 2 + 2) * (p * q + 12 * w ξ) / (p * r * (12 * q + p ^ 2 * q + 12 * p * w ξ)) := by
  unfold riccatiF4; rfl

/-- Evaluation lemma for `riccatiF4`. -/
@[simp] lemma riccatiF4_apply (p q r : ℝ) (w : ℝ → ℝ) (ξ : ℝ) :
    riccatiF4 p q r w ξ =
      q * (p ^ 2 + 2) * (p * q + 12 * w ξ) / (p * r * (12 * q + p ^ 2 * q + 12 * p * w ξ)) := by
  unfold riccatiF4; rfl

/-- Fourth Weierstrass-type $G$-component (`eq2:10`):
$G_4(\xi) = \frac{q w'(\xi)}{(p w(\xi) + q/2 + p^2 q/12)^2 - q^2/4}$. -/
@[nolint defsWithUnderscore]
def riccatiG4 (p q : ℝ) (w w' : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  q * w' ξ / ((p * w ξ + q / 2 + p ^ 2 * q / 12) ^ 2 - q ^ 2 / 4)

/-- Definitional equation for `riccatiG4`. -/
lemma riccatiG4_def (p q : ℝ) (w w' : ℝ → ℝ) :
    riccatiG4 p q w w' = fun ξ ↦
      q * w' ξ / ((p * w ξ + q / 2 + p ^ 2 * q / 12) ^ 2 - q ^ 2 / 4) := by
  unfold riccatiG4; rfl

/-- Evaluation lemma for `riccatiG4`. -/
@[simp] lemma riccatiG4_apply (p q : ℝ) (w w' : ℝ → ℝ) (ξ : ℝ) :
    riccatiG4 p q w w' ξ = q * w' ξ / ((p * w ξ + q / 2 + p ^ 2 * q / 12) ^ 2 - q ^ 2 / 4) := by
  unfold riccatiG4; rfl

/-- Factorization of the denominator of `riccatiG4`. -/
private lemma riccatiG4_denom_factor (p q w : ℝ) :
    (p * w + q / 2 + p ^ 2 * q / 12) ^ 2 - q ^ 2 / 4 =
      p * (p * q + 12 * w) * (12 * q + p ^ 2 * q + 12 * p * w) / 144 := by
  ring

/-- Repaired quadratic algebraic relation (`eq2:11`) for the fourth Weierstrass-type solution:
$G_4(\xi)^2 = -\frac{q}{p} + \frac{2r}{p} F_4(\xi)
  - \frac{p r^2 (p^2 + 4)}{q (p^2 + 2)^2} F_4(\xi)^2$.
(Note: `SD39.tex` line 140 prints `(p + 2)^2` in the denominator; the true identity uses
`(p^2 + 2)^2`, matching `SD39.tex` line 396.) -/
theorem riccatiSol4_sq {p q r : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    {w w' : ℝ → ℝ} {ξ : ℝ}
    (hdenA : p * q + 12 * w ξ ≠ 0)
    (hdenC : 12 * q + p ^ 2 * q + 12 * p * w ξ ≠ 0)
    (hsq : (w' ξ) ^ 2 = 4 * (w ξ) ^ 3 - weierstrassG2 p q * w ξ - weierstrassG3 p q) :
    (riccatiG4 p q w w' ξ) ^ 2 =
      -q / p + 2 * r / p * riccatiF4 p q r w ξ -
        p * r ^ 2 * (p ^ 2 + 4) / (q * (p ^ 2 + 2) ^ 2) * (riccatiF4 p q r w ξ) ^ 2 := by
  simp only [riccatiG4_apply, riccatiF4_apply]
  have hfac := riccatiG4_denom_factor p q (w ξ)
  have hp2 : p ^ 2 + 2 ≠ 0 := by positivity
  rw [hfac]
  have hpoly : (w' ξ) ^ 2 = (p * q + 12 * w ξ) ^ 2 * (6 * w ξ - p * q) / 216 :=
    hsq.trans (weierstrass_poly_factor p q (w ξ))
  rw [div_pow, div_eq_iff (pow_ne_zero 2
    (div_ne_zero (mul_ne_zero (mul_ne_zero hp hdenA) hdenC) (by norm_num)))]
  have hrhs : (-q / p + 2 * r / p *
      (q * (p ^ 2 + 2) * (p * q + 12 * w ξ) / (p * r * (12 * q + p ^ 2 * q + 12 * p * w ξ))) -
      p * r ^ 2 * (p ^ 2 + 4) / (q * (p ^ 2 + 2) ^ 2) *
        (q * (p ^ 2 + 2) * (p * q + 12 * w ξ) /
          (p * r * (12 * q + p ^ 2 * q + 12 * p * w ξ))) ^ 2) *
      (p * (p * q + 12 * w ξ) * (12 * q + p ^ 2 * q + 12 * p * w ξ) / 144) ^ 2 =
      q ^ 2 * ((p * q + 12 * w ξ) ^ 2 * (6 * w ξ - p * q)) / 216 := by
    rw [div_pow]
    generalize hC_def : 12 * q + p ^ 2 * q + 12 * p * w ξ = C at hdenC ⊢
    generalize hA_def : p * q + 12 * w ξ = A at hdenA ⊢
    generalize hP2_def : p ^ 2 + 2 = P2 at hp2 ⊢
    field_simp
    subst hA_def hC_def hP2_def
    ring
  rw [hrhs]
  linear_combination q ^ 2 * hpoly

/-- The fourth Weierstrass-type pair (`eq2:10`) solves the projective Riccati system (`eq2:3`). -/
theorem riccatiSol4_isProjectiveRiccatiSol {p q r : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    {w : ℝ → ℝ} {S : Set ℝ}
    (hw : IsWeierstrassODE (weierstrassG2 p q) (weierstrassG3 p q) w S)
    (hdenA : ∀ ξ ∈ S, p * q + 12 * w ξ ≠ 0)
    (hdenC : ∀ ξ ∈ S, 12 * q + p ^ 2 * q + 12 * p * w ξ ≠ 0) :
    IsProjectiveRiccatiSol p q r (riccatiF4 p q r w) (riccatiG4 p q w (deriv w)) S := by
  intro ξ hξ
  obtain ⟨hdiff, hd2, hsq⟩ := hw ξ hξ
  have hd1 : HasDerivAt w (deriv w ξ) ξ := hdiff.hasDerivAt
  have hA : p * q + 12 * w ξ ≠ 0 := hdenA ξ hξ
  have hC : 12 * q + p ^ 2 * q + 12 * p * w ξ ≠ 0 := hdenC ξ hξ
  have hfac := riccatiG4_denom_factor p q (w ξ)
  have hdenG : (p * w ξ + q / 2 + p ^ 2 * q / 12) ^ 2 - q ^ 2 / 4 ≠ 0 := by
    rw [hfac]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hp hA) hC) (by norm_num)
  have hpoly : (deriv w ξ) ^ 2 = (p * q + 12 * w ξ) ^ 2 * (6 * w ξ - p * q) / 216 :=
    hsq.trans (weierstrass_poly_factor p q (w ξ))
  refine ⟨?_, ?_⟩
  · have hnum : HasDerivAt (fun x ↦ q * (p ^ 2 + 2) * (p * q + 12 * w x))
        (q * (p ^ 2 + 2) * (12 * deriv w ξ)) ξ :=
      ((hd1.const_mul 12).const_add (p * q)).const_mul (q * (p ^ 2 + 2))
    have hden : HasDerivAt (fun x ↦ p * r * (12 * q + p ^ 2 * q + 12 * p * w x))
        (p * r * (12 * p * deriv w ξ)) ξ :=
      ((hd1.const_mul (12 * p)).const_add (12 * q + p ^ 2 * q)).const_mul (p * r)
    have hF : HasDerivAt (riccatiF4 p q r w)
        (((q * (p ^ 2 + 2) * (12 * deriv w ξ)) * (p * r * (12 * q + p ^ 2 * q + 12 * p * w ξ)) -
          (q * (p ^ 2 + 2) * (p * q + 12 * w ξ)) * (p * r * (12 * p * deriv w ξ))) /
          (p * r * (12 * q + p ^ 2 * q + 12 * p * w ξ)) ^ 2) ξ :=
      hnum.div hden (mul_ne_zero (mul_ne_zero hp hr) hC)
    refine hF.congr_deriv ?_
    simp only [riccatiF4_apply, riccatiG4_apply, hfac]
    generalize hC_def : 12 * q + p ^ 2 * q + 12 * p * w ξ = C at hC ⊢
    generalize hA_def : p * q + 12 * w ξ = A at hA ⊢
    field_simp
    subst hA_def hC_def
    ring
  · have hnum : HasDerivAt (fun x ↦ q * deriv w x)
        (q * (6 * (w ξ) ^ 2 - weierstrassG2 p q / 2)) ξ := hd2.const_mul q
    have hden : HasDerivAt (fun x ↦ (p * w x + q / 2 + p ^ 2 * q / 12) ^ 2 - q ^ 2 / 4)
        (2 * (p * w ξ + q / 2 + p ^ 2 * q / 12) * (p * deriv w ξ)) ξ := by
      have hlin : HasDerivAt (fun x ↦ p * w x + q / 2 + p ^ 2 * q / 12) (p * deriv w ξ) ξ :=
        ((hd1.const_mul p).add_const (q / 2)).add_const (p ^ 2 * q / 12)
      simpa [mul_assoc] using (hlin.pow 2).sub_const (q ^ 2 / 4)
    have hG : HasDerivAt (riccatiG4 p q w (deriv w))
        ((q * (6 * (w ξ) ^ 2 - weierstrassG2 p q / 2) *
            ((p * w ξ + q / 2 + p ^ 2 * q / 12) ^ 2 - q ^ 2 / 4) -
          q * deriv w ξ * (2 * (p * w ξ + q / 2 + p ^ 2 * q / 12) * (p * deriv w ξ))) /
          ((p * w ξ + q / 2 + p ^ 2 * q / 12) ^ 2 - q ^ 2 / 4) ^ 2) ξ :=
      hnum.div hden hdenG
    refine hG.congr_deriv ?_
    simp only [riccatiF4_apply, riccatiG4_apply, weierstrassG2_apply, hfac]
    rw [div_eq_iff (pow_ne_zero 2
      (div_ne_zero (mul_ne_zero (mul_ne_zero hp hA) hC) (by norm_num)))]
    have hrhs : (q + p * (q * deriv w ξ /
          (p * (p * q + 12 * w ξ) * (12 * q + p ^ 2 * q + 12 * p * w ξ) / 144)) ^ 2 -
        r * (q * (p ^ 2 + 2) * (p * q + 12 * w ξ) /
          (p * r * (12 * q + p ^ 2 * q + 12 * p * w ξ)))) *
        (p * (p * q + 12 * w ξ) * (12 * q + p ^ 2 * q + 12 * p * w ξ) / 144) ^ 2 =
        p * q ^ 2 * (deriv w ξ) ^ 2 +
          p * (p * q + 12 * w ξ) ^ 2 * (12 * q + p ^ 2 * q + 12 * p * w ξ) *
            (p * q * (12 * q + p ^ 2 * q + 12 * p * w ξ) -
              q * (p ^ 2 + 2) * (p * q + 12 * w ξ)) / 20736 := by
      rw [div_pow]
      generalize hC_def : 12 * q + p ^ 2 * q + 12 * p * w ξ = C at hC ⊢
      generalize hA_def : p * q + 12 * w ξ = A at hA ⊢
      field_simp
      subst hA_def hC_def
      ring
    rw [hrhs]
    linear_combination -p * q * (12 * q + p ^ 2 * q + 12 * p * w ξ) / 6 * hpoly

end Papers.arxiv_2205_05766
