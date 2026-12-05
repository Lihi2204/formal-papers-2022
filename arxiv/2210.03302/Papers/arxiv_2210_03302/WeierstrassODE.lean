module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Na Sirendaoreji, "A method for constructing
   Weierstrass elliptic function solutions and their degenerated solutions of the mKdV
   equation", arXiv:2210.03302 (v1), https://arxiv.org/abs/2210.03302. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Weierstrass Differential Equation and Projective Riccati Systems

This module formalizes the foundational differential equations of Section 2 of
`arXiv:2210.03302v1`:
- the real and complex Weierstrass ordinary differential equation together with
  its instantiation on Mathlib's lattice Weierstrass function `PeriodPair.weierstrassP` (`℘[L]`),
- the projective Riccati system, and
- the degenerate Weierstrass invariants `g₂ = p² q² / 12` and `g₃ = p³ q³ / 216`.

## Main declarations

- `IsWeierstrassODE` / `IsComplexWeierstrassODE`: first- and second-order Weierstrass ODE
  predicates.
- `periodPair_isComplexWeierstrassODE`: `PeriodPair.weierstrassP` satisfies
  `IsComplexWeierstrassODE L.g₂ L.g₃` away from `L.lattice`.
- `IsProjectiveRiccati`: the projective Riccati ODE system.
- `weierstrassG₂`, `weierstrassG₃`: degenerate invariants.

## Source correspondence

- : `IsWeierstrassODE`, `IsComplexWeierstrassODE`,
  `periodPair_isComplexWeierstrassODE`.
- : `IsProjectiveRiccati`.
- : `weierstrassG₂`, `weierstrassG₃`.

## Formalization notes

None in the definitions formalized in this module.
-/

public section

namespace Papers.arxiv_2210_03302

/-- Real Weierstrass differential equation `(w')² = 4 w³ - g₂ w - g₃` together
with its differentiated second-order form `w'' = 6 w² - g₂ / 2` on a domain `s ⊆ ℝ`. -/
structure IsWeierstrassODE (g₂ g₃ : ℝ) (w : ℝ → ℝ) (s : Set ℝ) : Prop where
  differentiableOn : DifferentiableOn ℝ w s
  differentiableOn_deriv : DifferentiableOn ℝ (deriv w) s
  ode_sq : ∀ ξ ∈ s, deriv w ξ ^ 2 = 4 * w ξ ^ 3 - g₂ * w ξ - g₃
  ode_second : ∀ ξ ∈ s, deriv (deriv w) ξ = 6 * w ξ ^ 2 - g₂ / 2

/-- Complex Weierstrass differential equation `(w')² = 4 w³ - g₂ w - g₃` and its
second-order form `w'' = 6 w² - g₂ / 2` on a domain `s ⊆ ℂ`. -/
structure IsComplexWeierstrassODE (g₂ g₃ : ℂ) (w : ℂ → ℂ) (s : Set ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ w s
  differentiableOn_deriv : DifferentiableOn ℂ (deriv w) s
  ode_sq : ∀ z ∈ s, deriv w z ^ 2 = 4 * w z ^ 3 - g₂ * w z - g₃
  ode_second : ∀ z ∈ s, deriv (deriv w) z = 6 * w z ^ 2 - g₂ / 2

private lemma periodPair_lattice_countable (L : PeriodPair) :
    (L.lattice : Set ℂ).Countable := by
  have h_eq :
      (L.lattice : Set ℂ) = Set.range fun p : ℤ × ℤ ↦ (L.latticeEquivProd.symm p : ℂ) := by
    ext z
    simp only [SetLike.mem_coe, Set.mem_range]
    constructor
    · intro hz
      refine ⟨L.latticeEquivProd ⟨z, hz⟩, ?_⟩
      simp
    · rintro ⟨p, rfl⟩
      exact (L.latticeEquivProd.symm p).2
  rw [h_eq]
  exact Set.countable_range _

private lemma periodPair_derivWeierstrassP_not_identically_zero (L : PeriodPair) :
    ∃ w ∈ (L.lattice : Set ℂ)ᶜ, deriv L.weierstrassP w ≠ 0 := by
  by_contra h_all
  push Not at h_all
  have h_eq : Set.EqOn L.derivWeierstrassP 0 (L.lattice : Set ℂ)ᶜ := by
    intro w hw
    rw [← L.deriv_weierstrassP]
    exact h_all w hw
  have h_lim : Filter.Tendsto L.derivWeierstrassP
      (nhdsWithin 0 ((L.lattice : Set ℂ)ᶜ)) (nhds 0) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with w hw using (h_eq hw).symm
  have h_sub : Filter.Tendsto (fun w : ℂ ↦ L.derivWeierstrassPExcept (0 : ℂ) w - 2 / w ^ 3)
      (nhdsWithin 0 ((L.lattice : Set ℂ)ᶜ)) (nhds 0) := by
    refine h_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hs := L.derivWeierstrassPExcept_sub (0 : L.lattice) w
    simpa using hs.symm
  have h_cont0 : ContinuousAt (L.derivWeierstrassPExcept (0 : ℂ)) 0 := by
    refine (L.differentiableOn_derivWeierstrassPExcept 0).continuousOn.continuousAt ?_
    exact L.compl_lattice_sdiff_singleton_mem_nhds 0
  have h_nhds_le : nhdsWithin (0 : ℂ) ((L.lattice : Set ℂ)ᶜ) ≤ nhdsWithin 0 {0}ᶜ :=
    nhdsWithin_mono 0 fun w hw h0 ↦ hw (h0 ▸ L.lattice.zero_mem)
  have h_lim0 : Filter.Tendsto (L.derivWeierstrassPExcept (0 : ℂ))
      (nhdsWithin 0 ((L.lattice : Set ℂ)ᶜ)) (nhds (L.derivWeierstrassPExcept (0 : ℂ) 0)) :=
    h_cont0.continuousWithinAt.mono_left h_nhds_le
  have h_pole : Filter.Tendsto (fun w : ℂ ↦ 2 / w ^ 3)
      (nhdsWithin 0 ((L.lattice : Set ℂ)ᶜ)) (nhds (L.derivWeierstrassPExcept (0 : ℂ) 0)) := by
    simpa using h_lim0.sub h_sub
  have h_nebot : Filter.NeBot (nhdsWithin (0 : ℂ) ((L.lattice : Set ℂ)ᶜ)) := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    exact (periodPair_lattice_countable L).dense_compl ℝ 0
  have h_mul : Filter.Tendsto (fun w : ℂ ↦ (2 / w ^ 3) * w ^ 3)
      (nhdsWithin 0 ((L.lattice : Set ℂ)ᶜ))
      (nhds (L.derivWeierstrassPExcept (0 : ℂ) 0 * 0 ^ 3)) :=
    h_pole.mul (continuous_id.pow 3).continuousWithinAt
  have h_two : Filter.Tendsto (fun _ : ℂ ↦ (2 : ℂ))
      (nhdsWithin 0 ((L.lattice : Set ℂ)ᶜ)) (nhds 0) := by
    have h_mul0 : Filter.Tendsto (fun w : ℂ ↦ (2 / w ^ 3) * w ^ 3)
        (nhdsWithin 0 ((L.lattice : Set ℂ)ᶜ)) (nhds 0) := by
      simpa using h_mul
    refine h_mul0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw0 : w ≠ 0 := fun h0 ↦ hw (h0 ▸ L.lattice.zero_mem)
    field_simp [hw0]
  have h_two_const : Filter.Tendsto (fun _ : ℂ ↦ (2 : ℂ))
      (nhdsWithin 0 ((L.lattice : Set ℂ)ᶜ)) (nhds 2) := tendsto_const_nhds
  have h20 : (0 : ℂ) = 2 := tendsto_nhds_unique h_two h_two_const
  norm_num at h20

private lemma periodPair_ode_second_at_ne {L : PeriodPair} {z : ℂ}
    (hz : z ∈ (L.lattice : Set ℂ)ᶜ) (hwp : deriv L.weierstrassP z ≠ 0) :
    deriv (deriv L.weierstrassP) z = 6 * L.weierstrassP z ^ 2 - L.g₂ / 2 := by
  have hU : IsOpen ((L.lattice : Set ℂ)ᶜ) := L.isClosed_lattice.isOpen_compl
  have h_eq : Set.EqOn (fun w ↦ deriv L.weierstrassP w ^ 2)
      (fun w ↦ 4 * L.weierstrassP w ^ 3 - L.g₂ * L.weierstrassP w - L.g₃)
      (L.lattice : Set ℂ)ᶜ := by
    intro w hw
    rw [L.deriv_weierstrassP]
    exact L.derivWeierstrassP_sq w hw
  have hderiv_eq : deriv (fun w ↦ deriv L.weierstrassP w ^ 2) z =
      deriv (fun w ↦ 4 * L.weierstrassP w ^ 3 - L.g₂ * L.weierstrassP w - L.g₃) z := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hU.mem_nhds hz] with w hw using h_eq hw
  have hd_l : HasDerivAt (fun w ↦ deriv L.weierstrassP w ^ 2)
      (2 * deriv L.weierstrassP z * deriv (deriv L.weierstrassP) z) z := by
    have hd : DifferentiableAt ℂ (deriv L.weierstrassP) z := by
      rw [L.deriv_weierstrassP]
      exact L.differentiableOn_derivWeierstrassP.differentiableAt (hU.mem_nhds hz)
    have hsq := HasDerivAt.fun_pow hd.hasDerivAt 2
    convert hsq using 1
    ring
  have hd_r : HasDerivAt (fun w ↦ 4 * L.weierstrassP w ^ 3 - L.g₂ * L.weierstrassP w - L.g₃)
      ((12 * L.weierstrassP z ^ 2 - L.g₂) * deriv L.weierstrassP z) z := by
    have hw : HasDerivAt L.weierstrassP (deriv L.weierstrassP z) z :=
      (L.differentiableOn_weierstrassP.differentiableAt (hU.mem_nhds hz)).hasDerivAt
    have hpow3 : HasDerivAt (fun w ↦ L.weierstrassP w ^ 3)
        (3 * L.weierstrassP z ^ 2 * deriv L.weierstrassP z) z := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hw.fun_pow 3
    have h1 := hpow3.const_mul 4
    have h2 := hw.const_mul L.g₂
    convert (h1.sub h2).sub_const L.g₃ using 1
    ring
  have hmul : 2 * deriv L.weierstrassP z * deriv (deriv L.weierstrassP) z =
      (12 * L.weierstrassP z ^ 2 - L.g₂) * deriv L.weierstrassP z := by
    rw [← hd_l.deriv, ← hd_r.deriv, hderiv_eq]
  have hcancel : 2 * deriv (deriv L.weierstrassP) z = 12 * L.weierstrassP z ^ 2 - L.g₂ := by
    apply mul_right_cancel₀ hwp
    calc
      2 * deriv (deriv L.weierstrassP) z * deriv L.weierstrassP z
          = 2 * deriv L.weierstrassP z * deriv (deriv L.weierstrassP) z := by ring
      _ = (12 * L.weierstrassP z ^ 2 - L.g₂) * deriv L.weierstrassP z := hmul
  linear_combination hcancel / 2

/-- Mathlib's lattice Weierstrass function `L.weierstrassP` satisfies
`IsComplexWeierstrassODE L.g₂ L.g₃` away from the period lattice `L.lattice`. -/
theorem periodPair_isComplexWeierstrassODE (L : PeriodPair) :
    IsComplexWeierstrassODE L.g₂ L.g₃ L.weierstrassP (L.lattice : Set ℂ)ᶜ where
  differentiableOn := L.differentiableOn_weierstrassP
  differentiableOn_deriv := by
    rw [L.deriv_weierstrassP]
    exact L.differentiableOn_derivWeierstrassP
  ode_sq z hz := by
    rw [L.deriv_weierstrassP]
    exact L.derivWeierstrassP_sq z hz
  ode_second z hz := by
    by_cases hwp : deriv L.weierstrassP z = 0
    · have hU : IsOpen ((L.lattice : Set ℂ)ᶜ) := L.isClosed_lattice.isOpen_compl
      have h_an : AnalyticOnNhd ℂ (deriv L.weierstrassP) (L.lattice : Set ℂ)ᶜ := by
        rw [L.deriv_weierstrassP]
        exact L.differentiableOn_derivWeierstrassP.analyticOnNhd hU
      have h_rank : 1 < Module.rank ℝ ℂ := by
        rw [Complex.rank_real_complex]
        norm_num
      have h_conn : IsPreconnected ((L.lattice : Set ℂ)ᶜ) :=
        ((periodPair_lattice_countable L).isConnected_compl_of_one_lt_rank h_rank).isPreconnected
      have h_not_zero : ¬ ∀ w ∈ (L.lattice : Set ℂ)ᶜ, deriv L.weierstrassP w = 0 := by
        intro hall
        obtain ⟨w₀, hw₀, hne⟩ := periodPair_derivWeierstrassP_not_identically_zero L
        exact hne (hall w₀ hw₀)
      have h_dense : Dense {w ∈ (L.lattice : Set ℂ)ᶜ | deriv L.weierstrassP w ≠ 0} := by
        rw [dense_iff_inter_open]
        intro V hV ⟨x, hxV⟩
        obtain ⟨y, hyV, hyU⟩ := dense_iff_inter_open.mp
          ((periodPair_lattice_countable L).dense_compl ℝ) V hV ⟨x, hxV⟩
        by_contra h_empty
        rw [Set.not_nonempty_iff_eq_empty] at h_empty
        have h_sub_zero : ∀ w ∈ V ∩ (L.lattice : Set ℂ)ᶜ, deriv L.weierstrassP w = 0 := by
          intro w ⟨hwV, hwU⟩
          by_contra hne
          have hmem : w ∈ V ∩ {w ∈ (L.lattice : Set ℂ)ᶜ | deriv L.weierstrassP w ≠ 0} :=
            ⟨hwV, hwU, hne⟩
          rw [h_empty] at hmem
          exact hmem
        have h_freq : ∃ᶠ w in nhdsWithin y {y}ᶜ, deriv L.weierstrassP w = 0 := by
          refine Filter.Eventually.frequently ?_
          filter_upwards [nhdsWithin_le_nhds ((hV.inter hU).mem_nhds ⟨hyV, hyU⟩)] with w hw
          exact h_sub_zero w hw
        have hall := h_an.eqOn_zero_of_preconnected_of_frequently_eq_zero h_conn hyU h_freq
        exact h_not_zero fun w hw ↦ hall hw
      have h_acc : z ∈ closure {w ∈ (L.lattice : Set ℂ)ᶜ | deriv L.weierstrassP w ≠ 0} :=
        h_dense z
      rw [mem_closure_iff_nhdsWithin_neBot] at h_acc
      have h_lhs_tendsto : Filter.Tendsto (fun w ↦ deriv (deriv L.weierstrassP) w)
          (nhdsWithin z {w ∈ (L.lattice : Set ℂ)ᶜ | deriv L.weierstrassP w ≠ 0})
          (nhds (deriv (deriv L.weierstrassP) z)) :=
        ((h_an z hz).deriv.differentiableAt).continuousAt.continuousWithinAt
      have h_rhs_tendsto : Filter.Tendsto (fun w ↦ 6 * L.weierstrassP w ^ 2 - L.g₂ / 2)
          (nhdsWithin z {w ∈ (L.lattice : Set ℂ)ᶜ | deriv L.weierstrassP w ≠ 0})
          (nhds (6 * L.weierstrassP z ^ 2 - L.g₂ / 2)) := by
        have hw_cont : ContinuousAt L.weierstrassP z :=
          (L.differentiableOn_weierstrassP.differentiableAt (hU.mem_nhds hz)).continuousAt
        have hsq_cont : ContinuousAt (fun w ↦ L.weierstrassP w ^ 2) z := hw_cont.fun_pow 2
        exact ((ContinuousAt.const_mul hsq_cont 6).sub_const
          (L.g₂ / 2)).mono_left nhdsWithin_le_nhds
      refine tendsto_nhds_unique h_lhs_tendsto (h_rhs_tendsto.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with w ⟨hwU, hw_ne⟩
      exact (periodPair_ode_second_at_ne hwU hw_ne).symm
    · exact periodPair_ode_second_at_ne hz hwp

/-- The projective Riccati ordinary differential equation system:
`F'(ξ) = p F(ξ) G(ξ)` and `G'(ξ) = q + p G(ξ)² - r F(ξ)` on a domain `s ⊆ ℝ`. -/
structure IsProjectiveRiccati (p q r : ℝ) (F G : ℝ → ℝ) (s : Set ℝ) : Prop where
  differentiableOn_F : DifferentiableOn ℝ F s
  differentiableOn_G : DifferentiableOn ℝ G s
  deriv_F : ∀ ξ ∈ s, deriv F ξ = p * F ξ * G ξ
  deriv_G : ∀ ξ ∈ s, deriv G ξ = q + p * G ξ ^ 2 - r * F ξ

/-- First degenerate Weierstrass invariant `g₂ = p² q² / 12`. -/
noncomputable def weierstrassG₂ (p q : ℝ) : ℝ := p ^ 2 * q ^ 2 / 12

/-- Second degenerate Weierstrass invariant `g₃ = p³ q³ / 216`. -/
noncomputable def weierstrassG₃ (p q : ℝ) : ℝ := p ^ 3 * q ^ 3 / 216

lemma weierstrassG₂_def (p q : ℝ) : weierstrassG₂ p q = p ^ 2 * q ^ 2 / 12 := by
  unfold weierstrassG₂; rfl

lemma weierstrassG₃_def (p q : ℝ) : weierstrassG₃ p q = p ^ 3 * q ^ 3 / 216 := by
  unfold weierstrassG₃; rfl

end Papers.arxiv_2210_03302
