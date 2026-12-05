module

public import Papers.arxiv_2203_08100.FixedPoint

import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval

/-!
# Spatial-Derivative Fixed Point and Equivalence to the Wave Equation (`arXiv:2203.08100`, §3)

Formalization of `Proposition \ref{pr-non}` (`\eqref{V-eq}`–`\eqref{W-eq}`) and
`Proposition \ref{last-pr}` (`\eqref{fs20}`–`\eqref{ux-rel}`) in Yuusuke Sugiyama,
*Local solvability for a quasilinear wave equation with the far field degeneracy: 1D case*
(`arXiv:2203.08100`, `main.tex` lines 745–854).

## Main declarations

* `Papers.arxiv_2203_08100.exists_linear_grad_fixed_point`: Banach contraction fixed point
  `(V, W)` for the linearized spatial-derivative integral system `\eqref{V-eq}`–`\eqref{W-eq}`.
* `Papers.arxiv_2203_08100.picard_grad_tendsto_slab`: uniform convergence of Picard spatial
  derivatives `(spaceDeriv R_n, spaceDeriv S_n)` to `(V, W)` on compact slabs `[0, T] × [-K, K]`,
  yielding `C¹` regularity of the Picard limits `(R, S)` under standard Lean axioms.
* `Papers.arxiv_2203_08100.pr_non`: `Proposition \ref{pr-non}` — existence, weighted `C¹`
  regularity `(u, R, S) ∈ X_α × Y_{β, 1} × Y_{β, 2}`, equations `\eqref{nfs2}`–`\eqref{int-xu}`,
  and uniqueness of the nonlinear integral system.
* `Papers.arxiv_2203_08100.last_pr`: `Proposition \ref{last-pr}` — under `(u₀, u₁) ∈ C² × C¹_b`
  and `\eqref{fs20}`, `u` is a `C²` classical solution to `\eqref{req}` with Riemann invariants
  `(R, S)`.

## Source correspondence

* `main.tex` (`arXiv:2203.08100`):
  * Lines 745–805 (`Proposition \ref{pr-non}`, `\eqref{V-eq}`, `\eqref{W-eq}`):
    `exists_linear_grad_fixed_point`, `picard_grad_tendsto_slab`, `pr_non`.
  * Lines 806–854 (`\eqref{fs20}`, `Proposition \ref{last-pr}`, `\eqref{u-bibun}`–`\eqref{ux-rel}`):
    `last_pr`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff

namespace Papers.arxiv_2203_08100

/-! ### 1. Linearized Spatial-Derivative Contraction (`\eqref{V-eq}`–`\eqref{W-eq}`) -/

section LinearizedSpatialSystem

private lemma exists_pos_rpow_one_add_le_two_grad {c p : ℝ} (hp : 0 ≤ p) :
    ∃ δ > 0, ∀ T ∈ Set.Ioc 0 δ, (1 + c * T) ^ p ≤ 2 := by
  have hcont : ContinuousAt (fun t : ℝ ↦ (1 + c * t) ^ p) 0 :=
    ((continuous_const.add (continuous_const.mul continuous_id)).rpow_const
      (fun _ ↦ Or.inr hp)).continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (1 : ℝ) zero_lt_one
  refine ⟨δ / 2, half_pos hδ, fun T hT ↦ ?_⟩
  have hdist : dist T 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hT.1]; linarith [hT.2]
  have hclose := hball hdist
  rw [Real.dist_eq, abs_lt] at hclose
  have h0 : (1 + c * (0 : ℝ)) ^ p = 1 := by simp
  linarith [hclose.2]

private lemma charCurve_weight_le_two_grad {T a α A₀ A₁ A₂ p δ : ℝ} {v : ℝ × ℝ → ℝ}
    (hT : 0 < T) (ha : 0 ≤ a)
    (hA₀ : 0 < A₀) (hA₂ : 0 ≤ A₂) (hp : 0 ≤ p)
    (hv_cd : ContDiffOn ℝ 1 v (Set.Icc 0 T ×ˢ Set.univ))
    (hv_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, A₀ * japaneseBracket x ^ (-α) ≤ v (t, x) ∧ v (t, x) ≤ A₁)
    (hv_grad : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      v (t, x) ^ a * |spaceDeriv v (t, x)| ≤ A₂ * japaneseBracket x ^ (-α))
    (hT_p : ∀ T' ∈ Set.Ioc 0 δ, (1 + A₁ ^ a * T') ^ p ≤ 2) (hT_δ : T ≤ δ)
    {sign s t : ℝ} (hsign : |sign| ≤ 1) (hs : s ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    japaneseBracket x ^ p ≤ 2 * japaneseBracket (charCurve T a sign v s t x) ^ p := by
  have hex := abs_charCurve_sub_le ha hA₀ hA₂ hv_cd hv_bnd hv_grad hs ht x (sign := sign)
  have hts : |t - s| ≤ T := abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
  have hA1_pos : 0 < A₁ := lt_of_lt_of_le (mul_pos hA₀ (japaneseBracket_rpow_pos x (-α)))
    ((hv_bnd t ht x).1.trans (hv_bnd t ht x).2)
  have hdiff : |charCurve T a sign v s t x - x| ≤ A₁ ^ a * T := by
    calc |charCurve T a sign v s t x - x| ≤ |sign| * A₁ ^ a * |t - s| := hex
      _ ≤ 1 * A₁ ^ a * T := mul_le_mul
          (mul_le_mul_of_nonneg_right hsign (Real.rpow_nonneg hA1_pos.le a))
          hts (abs_nonneg _) (mul_nonneg zero_le_one (Real.rpow_nonneg hA1_pos.le a))
      _ = A₁ ^ a * T := by ring
  have h1 : 1 + |x - charCurve T a sign v s t x| ≤ 1 + A₁ ^ a * T := by
    rw [abs_sub_comm]; linarith
  refine (japaneseBracket_rpow_le_two_mul hp ?_).1
  exact (Real.rpow_le_rpow (by positivity) h1 hp).trans (hT_p T ⟨hT, hT_δ⟩)

private lemma linSource_inhom_bound {a α β A₀ A₁ A₂ A₃ CF : ℝ} {F : ℝ → ℝ}
    {v Rbar Sbar : ℝ × ℝ → ℝ} {T : ℝ}
    (ha : 0 ≤ a) (hα : 0 ≤ α) (hαβ : α ≤ β) (haαβ : a * α ≤ β)
    (hA₀ : 0 < A₀) (hA₂ : 0 ≤ A₂) (hA₃ : 0 < A₃) (hCF : 0 < CF)
    (hv_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, A₀ * japaneseBracket x ^ (-α) ≤ v (t, x) ∧ v (t, x) ≤ A₁)
    (hv_grad : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      v (t, x) ^ a * |spaceDeriv v (t, x)| ≤ A₂ * japaneseBracket x ^ (-α))
    (hR_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, |Rbar (t, x)| ≤ A₃ * japaneseBracket x ^ (-β))
    (hS_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, |Sbar (t, x)| ≤ A₃ * japaneseBracket x ^ (-β))
    (hF_bnd : ∀ θ ∈ Set.Ioc 0 A₁, |F θ| ≤ CF * θ ^ a ∧ |deriv F θ| ≤ CF * θ ^ (a - 1))
    {s : ℝ} (hs : s ∈ Set.Icc 0 T) (y : ℝ) :
    japaneseBracket y ^ gammaExp a α * |linSource1 a F v Rbar Sbar (fun _ ↦ 0) (fun _ ↦ 0) (s, y)| ≤
      a * A₂ * A₃ ^ 2 / A₀ ^ (a + 2) + (1 + a) * CF * A₂ * A₃ / A₀ ^ (a + 1) ∧
    japaneseBracket y ^ gammaExp a α * |linSource2 a F v Rbar Sbar (fun _ ↦ 0) (fun _ ↦ 0) (s, y)| ≤
      a * A₂ * A₃ ^ 2 / A₀ ^ (a + 2) + (1 + a) * CF * A₂ * A₃ / A₀ ^ (a + 1) := by
  have hβ_nn : 0 ≤ β := hα.trans hαβ
  have hv_lo : A₀ * japaneseBracket y ^ (-α) ≤ v (s, y) := (hv_bnd s hs y).1
  have hv_hi : v (s, y) ≤ A₁ := (hv_bnd s hs y).2
  have hv_pos : 0 < v (s, y) := lt_of_lt_of_le (mul_pos hA₀ (japaneseBracket_rpow_pos y (-α))) hv_lo
  have hF_pt := hF_bnd (v (s, y)) ⟨hv_pos, hv_hi⟩
  have hR_pt := hR_bnd s hs y
  have hS_pt := hS_bnd s hs y
  have hux_pt := hv_grad s hs y
  have hjb_ge1 : 1 ≤ japaneseBracket y := one_le_japaneseBracket y
  have hux_abs : |spaceDeriv v (s, y)| ≤ (A₂ / A₀ ^ a) * japaneseBracket y ^ (a * α - α) := by
    have hpow_lo : A₀ ^ a * japaneseBracket y ^ (-a * α) ≤ v (s, y) ^ a := by
      calc A₀ ^ a * japaneseBracket y ^ (-a * α)
          = (A₀ * japaneseBracket y ^ (-α)) ^ a := by
            rw [Real.mul_rpow hA₀.le (japaneseBracket_rpow_nonneg y (-α)),
              ← Real.rpow_mul (japaneseBracket_pos y).le]; ring_nf
        _ ≤ v (s, y) ^ a := Real.rpow_le_rpow
            (mul_nonneg hA₀.le (japaneseBracket_rpow_nonneg y (-α))) hv_lo ha
    have hpow_pos : 0 < A₀ ^ a * japaneseBracket y ^ (-a * α) :=
      mul_pos (Real.rpow_pos_of_pos hA₀ a) (japaneseBracket_rpow_pos y (-a * α))
    have hmul : (A₀ ^ a * japaneseBracket y ^ (-a * α)) * |spaceDeriv v (s, y)| ≤
        A₂ * japaneseBracket y ^ (-α) :=
      (mul_le_mul_of_nonneg_right hpow_lo (abs_nonneg _)).trans hux_pt
    have hdiv := (le_div_iff₀' hpow_pos).mpr hmul
    refine hdiv.trans_eq ?_
    have hsub : japaneseBracket y ^ (-α) / japaneseBracket y ^ (-a * α) =
        japaneseBracket y ^ (a * α - α) := by
      rw [← Real.rpow_sub (japaneseBracket_pos y)]; congr 1; ring
    calc (A₂ * japaneseBracket y ^ (-α)) / (A₀ ^ a * japaneseBracket y ^ (-a * α))
        = (A₂ / A₀ ^ a) * (japaneseBracket y ^ (-α) / japaneseBracket y ^ (-a * α)) := by ring
      _ = (A₂ / A₀ ^ a) * japaneseBracket y ^ (a * α - α) := by rw [hsub]
  have h1_inv : 1 / v (s, y) ≤ (1 / A₀) * japaneseBracket y ^ α := by
    rw [div_le_iff₀ hv_pos]
    have hc : japaneseBracket y ^ (-α) * japaneseBracket y ^ α = 1 := by
      rw [← Real.rpow_add (japaneseBracket_pos y), neg_add_cancel, Real.rpow_zero]
    calc 1 = ((1 / A₀) * japaneseBracket y ^ α) * (A₀ * japaneseBracket y ^ (-α)) := by
          have ha1 : (1 / A₀) * A₀ = 1 := one_div_mul_cancel hA₀.ne'
          calc (1 : ℝ) = ((1 / A₀) * A₀) * (japaneseBracket y ^ (-α) * japaneseBracket y ^ α) := by
                rw [ha1, hc, mul_one]
            _ = ((1 / A₀) * japaneseBracket y ^ α) * (A₀ * japaneseBracket y ^ (-α)) := by ring
      _ ≤ ((1 / A₀) * japaneseBracket y ^ α) * v (s, y) :=
          mul_le_mul_of_nonneg_left hv_lo (by positivity)
  have h2_inv : 1 / v (s, y) ^ 2 ≤ (1 / A₀ ^ 2) * japaneseBracket y ^ (2 * α) := by
    calc 1 / v (s, y) ^ 2 = (1 / v (s, y)) ^ 2 := by ring
      _ ≤ ((1 / A₀) * japaneseBracket y ^ α) ^ 2 := pow_le_pow_left₀ (by positivity) h1_inv 2
      _ = (1 / A₀ ^ 2) * japaneseBracket y ^ (2 * α) := by
          rw [mul_pow, ← Real.rpow_natCast (japaneseBracket y ^ α) 2,
            ← Real.rpow_mul (japaneseBracket_pos y).le]; ring_nf
  have h_N1u : japaneseBracket y ^ gammaExp a α *
      |(a / (2 * v (s, y) ^ 2)) * (Rbar (s, y) ^ 2 - Rbar (s, y) * Sbar (s, y)) *
        spaceDeriv v (s, y)| ≤ a * A₂ * A₃ ^ 2 / A₀ ^ (a + 2) := by
    have hquad : |Rbar (s, y) ^ 2 - Rbar (s, y) * Sbar (s, y)| ≤
        2 * A₃ ^ 2 * japaneseBracket y ^ (-2 * β) := by
      have h1 : |Rbar (s, y) ^ 2| ≤ A₃ ^ 2 * japaneseBracket y ^ (-2 * β) := by
        rw [abs_pow]
        calc |Rbar (s, y)| ^ 2 ≤ (A₃ * japaneseBracket y ^ (-β)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hR_pt 2
          _ = A₃ ^ 2 * japaneseBracket y ^ (-2 * β) := by
              rw [mul_pow, ← Real.rpow_natCast (japaneseBracket y ^ (-β)) 2,
                ← Real.rpow_mul (japaneseBracket_pos y).le]; ring_nf
      have h2 : |Rbar (s, y) * Sbar (s, y)| ≤ A₃ ^ 2 * japaneseBracket y ^ (-2 * β) := by
        rw [abs_mul]
        calc |Rbar (s, y)| * |Sbar (s, y)| ≤
              (A₃ * japaneseBracket y ^ (-β)) * (A₃ * japaneseBracket y ^ (-β)) :=
              mul_le_mul hR_pt hS_pt (abs_nonneg _) (by positivity)
          _ = A₃ ^ 2 * japaneseBracket y ^ (-2 * β) := by
              rw [mul_mul_mul_comm, ← Real.rpow_add (japaneseBracket_pos y)]; ring_nf
      exact (abs_sub _ _).trans (by linarith)
    have hcoeff : |a / (2 * v (s, y) ^ 2)| ≤ (a / (2 * A₀ ^ 2)) * japaneseBracket y ^ (2 * α) := by
      rw [abs_div, abs_of_nonneg ha, abs_of_pos (by positivity : 0 < 2 * v (s, y) ^ 2)]
      calc a / (2 * v (s, y) ^ 2) = (a / 2) * (1 / v (s, y) ^ 2) := by ring
        _ ≤ (a / 2) * ((1 / A₀ ^ 2) * japaneseBracket y ^ (2 * α)) :=
            mul_le_mul_of_nonneg_left h2_inv (by positivity)
        _ = (a / (2 * A₀ ^ 2)) * japaneseBracket y ^ (2 * α) := by ring
    have hexp_le : gammaExp a α + 2 * α + (-2 * β) + (a * α - α) ≤ 0 := by
      rcases le_or_gt 1 a with ha1 | ha1
      · rw [gammaExp_of_one_le ha1]; linarith
      · rw [gammaExp_of_lt_one ha1]; linarith
    have hpow_le1 : japaneseBracket y ^ gammaExp a α * japaneseBracket y ^ (2 * α) *
        japaneseBracket y ^ (-2 * β) * japaneseBracket y ^ (a * α - α) ≤ 1 := by
      rw [← Real.rpow_add (japaneseBracket_pos y), ← Real.rpow_add (japaneseBracket_pos y),
        ← Real.rpow_add (japaneseBracket_pos y)]
      exact Real.rpow_le_one_of_one_le_of_nonpos hjb_ge1 hexp_le
    rw [abs_mul, abs_mul]
    calc japaneseBracket y ^ gammaExp a α *
          (|a / (2 * v (s, y) ^ 2)| * |Rbar (s, y) ^ 2 - Rbar (s, y) * Sbar (s, y)| *
            |spaceDeriv v (s, y)|)
        ≤ japaneseBracket y ^ gammaExp a α *
            (((a / (2 * A₀ ^ 2)) * japaneseBracket y ^ (2 * α)) *
              (2 * A₃ ^ 2 * japaneseBracket y ^ (-2 * β)) *
              ((A₂ / A₀ ^ a) * japaneseBracket y ^ (a * α - α))) := by gcongr
      _ = (a * A₂ * A₃ ^ 2 / (A₀ ^ a * A₀ ^ 2)) *
            (japaneseBracket y ^ gammaExp a α * japaneseBracket y ^ (2 * α) *
              japaneseBracket y ^ (-2 * β) * japaneseBracket y ^ (a * α - α)) := by ring
      _ ≤ (a * A₂ * A₃ ^ 2 / (A₀ ^ a * A₀ ^ 2)) * 1 :=
          mul_le_mul_of_nonneg_left hpow_le1 (by positivity)
      _ = a * A₂ * A₃ ^ 2 / A₀ ^ (a + 2) := by rw [mul_one, Real.rpow_add hA₀, Real.rpow_two]
  have h_N2u : japaneseBracket y ^ gammaExp a α *
      |(a / (2 * v (s, y) ^ 2)) * (Sbar (s, y) ^ 2 - Rbar (s, y) * Sbar (s, y)) *
        spaceDeriv v (s, y)| ≤ a * A₂ * A₃ ^ 2 / A₀ ^ (a + 2) := by
    have hquad : |Sbar (s, y) ^ 2 - Rbar (s, y) * Sbar (s, y)| ≤
        2 * A₃ ^ 2 * japaneseBracket y ^ (-2 * β) := by
      have h1 : |Sbar (s, y) ^ 2| ≤ A₃ ^ 2 * japaneseBracket y ^ (-2 * β) := by
        rw [abs_pow]
        calc |Sbar (s, y)| ^ 2 ≤ (A₃ * japaneseBracket y ^ (-β)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hS_pt 2
          _ = A₃ ^ 2 * japaneseBracket y ^ (-2 * β) := by
              rw [mul_pow, ← Real.rpow_natCast (japaneseBracket y ^ (-β)) 2,
                ← Real.rpow_mul (japaneseBracket_pos y).le]; ring_nf
      have h2 : |Rbar (s, y) * Sbar (s, y)| ≤ A₃ ^ 2 * japaneseBracket y ^ (-2 * β) := by
        rw [abs_mul]
        calc |Rbar (s, y)| * |Sbar (s, y)| ≤
              (A₃ * japaneseBracket y ^ (-β)) * (A₃ * japaneseBracket y ^ (-β)) :=
              mul_le_mul hR_pt hS_pt (abs_nonneg _) (by positivity)
          _ = A₃ ^ 2 * japaneseBracket y ^ (-2 * β) := by
              rw [mul_mul_mul_comm, ← Real.rpow_add (japaneseBracket_pos y)]; ring_nf
      exact (abs_sub _ _).trans (by linarith)
    have hcoeff : |a / (2 * v (s, y) ^ 2)| ≤ (a / (2 * A₀ ^ 2)) * japaneseBracket y ^ (2 * α) := by
      rw [abs_div, abs_of_nonneg ha, abs_of_pos (by positivity : 0 < 2 * v (s, y) ^ 2)]
      calc a / (2 * v (s, y) ^ 2) = (a / 2) * (1 / v (s, y) ^ 2) := by ring
        _ ≤ (a / 2) * ((1 / A₀ ^ 2) * japaneseBracket y ^ (2 * α)) :=
            mul_le_mul_of_nonneg_left h2_inv (by positivity)
        _ = (a / (2 * A₀ ^ 2)) * japaneseBracket y ^ (2 * α) := by ring
    have hexp_le : gammaExp a α + 2 * α + (-2 * β) + (a * α - α) ≤ 0 := by
      rcases le_or_gt 1 a with ha1 | ha1
      · rw [gammaExp_of_one_le ha1]; linarith
      · rw [gammaExp_of_lt_one ha1]; linarith
    have hpow_le1 : japaneseBracket y ^ gammaExp a α * japaneseBracket y ^ (2 * α) *
        japaneseBracket y ^ (-2 * β) * japaneseBracket y ^ (a * α - α) ≤ 1 := by
      rw [← Real.rpow_add (japaneseBracket_pos y), ← Real.rpow_add (japaneseBracket_pos y),
        ← Real.rpow_add (japaneseBracket_pos y)]
      exact Real.rpow_le_one_of_one_le_of_nonpos hjb_ge1 hexp_le
    rw [abs_mul, abs_mul]
    calc japaneseBracket y ^ gammaExp a α *
          (|a / (2 * v (s, y) ^ 2)| * |Sbar (s, y) ^ 2 - Rbar (s, y) * Sbar (s, y)| *
            |spaceDeriv v (s, y)|)
        ≤ japaneseBracket y ^ gammaExp a α *
            (((a / (2 * A₀ ^ 2)) * japaneseBracket y ^ (2 * α)) *
              (2 * A₃ ^ 2 * japaneseBracket y ^ (-2 * β)) *
              ((A₂ / A₀ ^ a) * japaneseBracket y ^ (a * α - α))) := by gcongr
      _ = (a * A₂ * A₃ ^ 2 / (A₀ ^ a * A₀ ^ 2)) *
            (japaneseBracket y ^ gammaExp a α * japaneseBracket y ^ (2 * α) *
              japaneseBracket y ^ (-2 * β) * japaneseBracket y ^ (a * α - α)) := by ring
      _ ≤ (a * A₂ * A₃ ^ 2 / (A₀ ^ a * A₀ ^ 2)) * 1 :=
          mul_le_mul_of_nonneg_left hpow_le1 (by positivity)
      _ = a * A₂ * A₃ ^ 2 / A₀ ^ (a + 2) := by rw [mul_one, Real.rpow_add hA₀, Real.rpow_two]
  have h_Lu : japaneseBracket y ^ gammaExp a α *
      |((deriv F (v (s, y)) * v (s, y) ^ a - a * F (v (s, y)) * v (s, y) ^ (a - 1)) /
        (2 * v (s, y) ^ (2 * a))) * (Rbar (s, y) - Sbar (s, y)) * spaceDeriv v (s, y)| ≤
      (1 + a) * CF * A₂ * A₃ / A₀ ^ (a + 1) := by
    have hpow_ne : v (s, y) ^ a ≠ 0 := (Real.rpow_pos_of_pos hv_pos a).ne'
    have hnum_split : (deriv F (v (s, y)) * v (s, y) ^ a -
        a * F (v (s, y)) * v (s, y) ^ (a - 1)) / (2 * v (s, y) ^ (2 * a)) =
        deriv F (v (s, y)) / (2 * v (s, y) ^ a) -
        a * F (v (s, y)) / (2 * v (s, y) ^ (a + 1)) := by
      have h2a : v (s, y) ^ (2 * a) = v (s, y) ^ a * v (s, y) ^ a := by
        rw [← Real.rpow_add hv_pos, two_mul]
      have ha1 : v (s, y) ^ (a + 1) = v (s, y) ^ a * v (s, y) := by
        rw [Real.rpow_add hv_pos, Real.rpow_one]
      have ham1 : v (s, y) ^ (a - 1) = v (s, y) ^ a / v (s, y) := by
        rw [Real.rpow_sub hv_pos, Real.rpow_one]
      rw [h2a, ha1, ham1]; field_simp [hv_pos.ne', hpow_ne]
    have hratio : |(deriv F (v (s, y)) * v (s, y) ^ a -
        a * F (v (s, y)) * v (s, y) ^ (a - 1)) / (2 * v (s, y) ^ (2 * a))| ≤
        ((1 + a) * CF / (2 * A₀)) * japaneseBracket y ^ α := by
      rw [hnum_split]
      have h1 : |deriv F (v (s, y)) / (2 * v (s, y) ^ a)| ≤
          (CF / (2 * A₀)) * japaneseBracket y ^ α := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 * v (s, y) ^ a)]
        calc |deriv F (v (s, y))| / (2 * v (s, y) ^ a)
            ≤ (CF * v (s, y) ^ (a - 1)) / (2 * v (s, y) ^ a) := by gcongr; exact hF_pt.2
          _ = (CF / 2) * (1 / v (s, y)) := by
              have : v (s, y) ^ (a - 1) = v (s, y) ^ a / v (s, y) := by
                rw [Real.rpow_sub hv_pos, Real.rpow_one]
              rw [this]; field_simp [hv_pos.ne', hpow_ne]
          _ ≤ (CF / 2) * ((1 / A₀) * japaneseBracket y ^ α) :=
              mul_le_mul_of_nonneg_left h1_inv (by positivity)
          _ = (CF / (2 * A₀)) * japaneseBracket y ^ α := by ring
      have h2 : |a * F (v (s, y)) / (2 * v (s, y) ^ (a + 1))| ≤
          (a * CF / (2 * A₀)) * japaneseBracket y ^ α := by
        rw [abs_div, abs_mul, abs_of_nonneg ha,
          abs_of_pos (by positivity : 0 < 2 * v (s, y) ^ (a + 1))]
        calc a * |F (v (s, y))| / (2 * v (s, y) ^ (a + 1))
            ≤ a * (CF * v (s, y) ^ a) / (2 * v (s, y) ^ (a + 1)) := by gcongr; exact hF_pt.1
          _ = (a * CF / 2) * (1 / v (s, y)) := by
              have : v (s, y) ^ (a + 1) = v (s, y) ^ a * v (s, y) := by
                rw [Real.rpow_add hv_pos, Real.rpow_one]
              rw [this]; field_simp [hv_pos.ne', hpow_ne]
          _ ≤ (a * CF / 2) * ((1 / A₀) * japaneseBracket y ^ α) :=
              mul_le_mul_of_nonneg_left h1_inv (by positivity)
          _ = (a * CF / (2 * A₀)) * japaneseBracket y ^ α := by ring
      calc |deriv F (v (s, y)) / (2 * v (s, y) ^ a) - a * F (v (s, y)) / (2 * v (s, y) ^ (a + 1))|
          ≤ |deriv F (v (s, y)) / (2 * v (s, y) ^ a)| +
              |a * F (v (s, y)) / (2 * v (s, y) ^ (a + 1))| := abs_sub _ _
        _ ≤ (CF / (2 * A₀)) * japaneseBracket y ^ α +
              (a * CF / (2 * A₀)) * japaneseBracket y ^ α := add_le_add h1 h2
        _ = ((1 + a) * CF / (2 * A₀)) * japaneseBracket y ^ α := by ring
    have hdiff : |Rbar (s, y) - Sbar (s, y)| ≤ 2 * A₃ * japaneseBracket y ^ (-β) :=
      (abs_sub _ _).trans (by linarith)
    have hexp_le : gammaExp a α + α + (-β) + (a * α - α) ≤ 0 := by
      rcases le_or_gt 1 a with ha1 | ha1
      · rw [gammaExp_of_one_le ha1]; linarith
      · rw [gammaExp_of_lt_one ha1]; linarith
    have hpow_le1 : japaneseBracket y ^ gammaExp a α * japaneseBracket y ^ α *
        japaneseBracket y ^ (-β) * japaneseBracket y ^ (a * α - α) ≤ 1 := by
      rw [← Real.rpow_add (japaneseBracket_pos y), ← Real.rpow_add (japaneseBracket_pos y),
        ← Real.rpow_add (japaneseBracket_pos y)]
      exact Real.rpow_le_one_of_one_le_of_nonpos hjb_ge1 hexp_le
    rw [abs_mul, abs_mul]
    calc japaneseBracket y ^ gammaExp a α *
          (|(deriv F (v (s, y)) * v (s, y) ^ a - a * F (v (s, y)) * v (s, y) ^ (a - 1)) /
            (2 * v (s, y) ^ (2 * a))| * |Rbar (s, y) - Sbar (s, y)| * |spaceDeriv v (s, y)|)
        ≤ japaneseBracket y ^ gammaExp a α *
            ((((1 + a) * CF / (2 * A₀)) * japaneseBracket y ^ α) *
              (2 * A₃ * japaneseBracket y ^ (-β)) *
              ((A₂ / A₀ ^ a) * japaneseBracket y ^ (a * α - α))) := by gcongr
      _ = ((1 + a) * CF * A₂ * A₃ / (A₀ ^ a * A₀)) *
            (japaneseBracket y ^ gammaExp a α * japaneseBracket y ^ α *
              japaneseBracket y ^ (-β) * japaneseBracket y ^ (a * α - α)) := by ring
      _ ≤ ((1 + a) * CF * A₂ * A₃ / (A₀ ^ a * A₀)) * 1 :=
          mul_le_mul_of_nonneg_left hpow_le1 (by positivity)
      _ = (1 + a) * CF * A₂ * A₃ / A₀ ^ (a + 1) := by rw [mul_one, Real.rpow_add hA₀, Real.rpow_one]
  refine ⟨?_, ?_⟩
  · rw [linSource1_def]; simp only [mul_zero, add_zero, add_mul]
    have hneg : |-a / (2 * v (s, y) ^ 2)| = |a / (2 * v (s, y) ^ 2)| := by rw [neg_div, abs_neg]
    have hsplit := abs_add_le
      ((-a / (2 * v (s, y) ^ 2)) * (Rbar (s, y) ^ 2 - Rbar (s, y) * Sbar (s, y)) *
        spaceDeriv v (s, y))
      (((deriv F (v (s, y)) * v (s, y) ^ a - a * F (v (s, y)) * v (s, y) ^ (a - 1)) /
        (2 * v (s, y) ^ (2 * a))) * (Rbar (s, y) - Sbar (s, y)) * spaceDeriv v (s, y))
    have habs_eq : |(-a / (2 * v (s, y) ^ 2)) * (Rbar (s, y) ^ 2 - Rbar (s, y) * Sbar (s, y)) *
        spaceDeriv v (s, y)| =
        |(a / (2 * v (s, y) ^ 2)) * (Rbar (s, y) ^ 2 - Rbar (s, y) * Sbar (s, y)) *
        spaceDeriv v (s, y)| := by rw [abs_mul, abs_mul, hneg, ← abs_mul, ← abs_mul]
    rw [habs_eq] at hsplit
    refine (mul_le_mul_of_nonneg_left hsplit (japaneseBracket_rpow_nonneg y _)).trans ?_
    rw [mul_add]; exact (add_le_add h_N1u h_Lu).trans_eq (by ring)
  · rw [linSource2_def]; simp only [mul_zero, add_zero, add_mul]
    have hneg : |-a / (2 * v (s, y) ^ 2)| = |a / (2 * v (s, y) ^ 2)| := by rw [neg_div, abs_neg]
    have hsplit := abs_add_le
      ((-a / (2 * v (s, y) ^ 2)) * (Sbar (s, y) ^ 2 - Rbar (s, y) * Sbar (s, y)) *
        spaceDeriv v (s, y))
      (((deriv F (v (s, y)) * v (s, y) ^ a - a * F (v (s, y)) * v (s, y) ^ (a - 1)) /
        (2 * v (s, y) ^ (2 * a))) * (Rbar (s, y) - Sbar (s, y)) * spaceDeriv v (s, y))
    have habs_eq : |(-a / (2 * v (s, y) ^ 2)) * (Sbar (s, y) ^ 2 - Rbar (s, y) * Sbar (s, y)) *
        spaceDeriv v (s, y)| =
        |(a / (2 * v (s, y) ^ 2)) * (Sbar (s, y) ^ 2 - Rbar (s, y) * Sbar (s, y)) *
        spaceDeriv v (s, y)| := by rw [abs_mul, abs_mul, hneg, ← abs_mul, ← abs_mul]
    rw [habs_eq] at hsplit
    refine (mul_le_mul_of_nonneg_left hsplit (japaneseBracket_rpow_nonneg y _)).trans ?_
    rw [mul_add]; exact (add_le_add h_N2u h_Lu).trans_eq (by ring)

private lemma linSource_diff_bound {a α β A₀ A₁ A₃ CF : ℝ} {F : ℝ → ℝ}
    {v Rbar Sbar V₁ W₁ V₂ W₂ : ℝ × ℝ → ℝ} {T : ℝ}
    (ha : 0 ≤ a) (_hα : 0 ≤ α) (hαβ : α ≤ β)
    (hA₀ : 0 < A₀) (hA₃ : 0 < A₃) (hCF : 0 < CF)
    (hv_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, A₀ * japaneseBracket x ^ (-α) ≤ v (t, x) ∧ v (t, x) ≤ A₁)
    (hR_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, |Rbar (t, x)| ≤ A₃ * japaneseBracket x ^ (-β))
    (hS_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, |Sbar (t, x)| ≤ A₃ * japaneseBracket x ^ (-β))
    (hF_bnd : ∀ θ ∈ Set.Ioc 0 A₁, |F θ| ≤ CF * θ ^ a ∧ |deriv F θ| ≤ CF * θ ^ (a - 1))
    {MV MW : ℝ} (_hMV_nn : 0 ≤ MV) (_hMW_nn : 0 ≤ MW)
    (hV_diff : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      |V₁ (t, x) - V₂ (t, x)| ≤ MV * japaneseBracket x ^ (-gammaExp a α))
    (hW_diff : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      |W₁ (t, x) - W₂ (t, x)| ≤ MW * japaneseBracket x ^ (-gammaExp a α))
    {s : ℝ} (hs : s ∈ Set.Icc 0 T) (y : ℝ) :
    japaneseBracket y ^ gammaExp a α *
        |linSource1 a F v Rbar Sbar V₁ W₁ (s, y) - linSource1 a F v Rbar Sbar V₂ W₂ (s, y)| ≤
      (2 * a * A₃ / A₀ + CF) * (MV + MW) ∧
    japaneseBracket y ^ gammaExp a α *
        |linSource2 a F v Rbar Sbar V₁ W₁ (s, y) - linSource2 a F v Rbar Sbar V₂ W₂ (s, y)| ≤
      (2 * a * A₃ / A₀ + CF) * (MV + MW) := by
  have hv_lo : A₀ * japaneseBracket y ^ (-α) ≤ v (s, y) := (hv_bnd s hs y).1
  have hv_hi : v (s, y) ≤ A₁ := (hv_bnd s hs y).2
  have hv_pos : 0 < v (s, y) := lt_of_lt_of_le (mul_pos hA₀ (japaneseBracket_rpow_pos y (-α))) hv_lo
  have hF_pt := hF_bnd (v (s, y)) ⟨hv_pos, hv_hi⟩
  have hR_pt := hR_bnd s hs y
  have hS_pt := hS_bnd s hs y
  have hjb_ge1 : 1 ≤ japaneseBracket y := one_le_japaneseBracket y
  have hpow_ne : v (s, y) ^ a ≠ 0 := (Real.rpow_pos_of_pos hv_pos a).ne'
  have hjb_cancel : japaneseBracket y ^ gammaExp a α * japaneseBracket y ^ (-gammaExp a α) = 1 := by
    rw [← Real.rpow_add (japaneseBracket_pos y), add_neg_cancel, Real.rpow_zero]
  have h1_inv : 1 / v (s, y) ≤ (1 / A₀) * japaneseBracket y ^ α := by
    rw [div_le_iff₀ hv_pos]
    have hc : japaneseBracket y ^ (-α) * japaneseBracket y ^ α = 1 := by
      rw [← Real.rpow_add (japaneseBracket_pos y), neg_add_cancel, Real.rpow_zero]
    calc 1 = ((1 / A₀) * japaneseBracket y ^ α) * (A₀ * japaneseBracket y ^ (-α)) := by
          have ha1 : (1 / A₀) * A₀ = 1 := one_div_mul_cancel hA₀.ne'
          calc (1 : ℝ) = ((1 / A₀) * A₀) * (japaneseBracket y ^ (-α) * japaneseBracket y ^ α) := by
                rw [ha1, hc, mul_one]
            _ = ((1 / A₀) * japaneseBracket y ^ α) * (A₀ * japaneseBracket y ^ (-α)) := by ring
      _ ≤ ((1 / A₀) * japaneseBracket y ^ α) * v (s, y) :=
          mul_le_mul_of_nonneg_left hv_lo (by positivity)
  have hjb_ab : japaneseBracket y ^ α * japaneseBracket y ^ (-β) ≤ 1 := by
    rw [← Real.rpow_add (japaneseBracket_pos y)]
    exact Real.rpow_le_one_of_one_le_of_nonpos hjb_ge1 (by linarith)
  have hL_bnd : |F (v (s, y)) / (2 * v (s, y) ^ a)| ≤ CF / 2 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * v (s, y) ^ a)]
    calc |F (v (s, y))| / (2 * v (s, y) ^ a)
        ≤ (CF * v (s, y) ^ a) / (2 * v (s, y) ^ a) := by gcongr; exact hF_pt.1
      _ = CF / 2 := by field_simp [hpow_ne]
  have hR_over_v : |(a / (2 * v (s, y))) * Rbar (s, y)| ≤ a * A₃ / (2 * A₀) := by
    rw [abs_mul, abs_div, abs_of_nonneg ha, abs_of_pos (by positivity : 0 < 2 * v (s, y))]
    calc (a / (2 * v (s, y))) * |Rbar (s, y)|
        = (a / 2) * (1 / v (s, y)) * |Rbar (s, y)| := by ring
      _ ≤ (a / 2) * ((1 / A₀) * japaneseBracket y ^ α) * (A₃ * japaneseBracket y ^ (-β)) := by
          gcongr
      _ = (a * A₃ / (2 * A₀)) * (japaneseBracket y ^ α * japaneseBracket y ^ (-β)) := by ring
      _ ≤ (a * A₃ / (2 * A₀)) * 1 := mul_le_mul_of_nonneg_left hjb_ab (by positivity)
      _ = a * A₃ / (2 * A₀) := mul_one _
  have hS_over_v : |(a / (2 * v (s, y))) * Sbar (s, y)| ≤ a * A₃ / (2 * A₀) := by
    rw [abs_mul, abs_div, abs_of_nonneg ha, abs_of_pos (by positivity : 0 < 2 * v (s, y))]
    calc (a / (2 * v (s, y))) * |Sbar (s, y)|
        = (a / 2) * (1 / v (s, y)) * |Sbar (s, y)| := by ring
      _ ≤ (a / 2) * ((1 / A₀) * japaneseBracket y ^ α) * (A₃ * japaneseBracket y ^ (-β)) := by
          gcongr
      _ = (a * A₃ / (2 * A₀)) * (japaneseBracket y ^ α * japaneseBracket y ^ (-β)) := by ring
      _ ≤ (a * A₃ / (2 * A₀)) * 1 := mul_le_mul_of_nonneg_left hjb_ab (by positivity)
      _ = a * A₃ / (2 * A₀) := mul_one _
  set X : ℝ := a * A₃ / (2 * A₀)
  have hX_nn : 0 ≤ X := by dsimp [X]; positivity
  have hdouble : a * A₃ / A₀ = 2 * X := by dsimp [X]; ring
  have hhalf_le : 3 * X + CF / 2 ≤ 2 * (2 * X) + CF := by linarith
  have hc1R : |(a / (2 * v (s, y))) * (2 * Rbar (s, y) - Sbar (s, y)) +
      F (v (s, y)) / (2 * v (s, y) ^ a)| ≤ 2 * (2 * X) + CF := by
    have h1 : |(a / (2 * v (s, y))) * (2 * Rbar (s, y) - Sbar (s, y))| ≤ 3 * X := by
      have heq : (a / (2 * v (s, y))) * (2 * Rbar (s, y) - Sbar (s, y)) =
          2 * ((a / (2 * v (s, y))) * Rbar (s, y)) - (a / (2 * v (s, y))) * Sbar (s, y) := by ring
      rw [heq]
      calc |2 * ((a / (2 * v (s, y))) * Rbar (s, y)) - (a / (2 * v (s, y))) * Sbar (s, y)|
          ≤ |2 * ((a / (2 * v (s, y))) * Rbar (s, y))| + |(a / (2 * v (s, y))) * Sbar (s, y)| :=
            abs_sub _ _
        _ = 2 * |(a / (2 * v (s, y))) * Rbar (s, y)| + |(a / (2 * v (s, y))) * Sbar (s, y)| := by
            rw [abs_mul, abs_of_pos two_pos]
        _ ≤ 2 * X + X := by linarith [hR_over_v, hS_over_v]
        _ = 3 * X := by ring
    exact (abs_add_le _ _).trans (by linarith [h1, hL_bnd, hhalf_le])
  have hc1S : |(-a / (2 * v (s, y))) * Rbar (s, y) - F (v (s, y)) / (2 * v (s, y) ^ a)| ≤
      2 * (2 * X) + CF := by
    have hneg : |(-a / (2 * v (s, y))) * Rbar (s, y)| = |(a / (2 * v (s, y))) * Rbar (s, y)| := by
      rw [neg_div, neg_mul, abs_neg]
    exact (abs_sub _ _).trans (by linarith [hneg, hR_over_v, hL_bnd, hhalf_le, hX_nn])
  have hc2R : |(-a / (2 * v (s, y))) * Sbar (s, y) + F (v (s, y)) / (2 * v (s, y) ^ a)| ≤
      2 * (2 * X) + CF := by
    have hneg : |(-a / (2 * v (s, y))) * Sbar (s, y)| = |(a / (2 * v (s, y))) * Sbar (s, y)| := by
      rw [neg_div, neg_mul, abs_neg]
    exact (abs_add_le _ _).trans (by linarith [hneg, hS_over_v, hL_bnd, hhalf_le, hX_nn])
  have hc2S : |(a / (2 * v (s, y))) * (2 * Sbar (s, y) - Rbar (s, y)) -
      F (v (s, y)) / (2 * v (s, y) ^ a)| ≤ 2 * (2 * X) + CF := by
    have h1 : |(a / (2 * v (s, y))) * (2 * Sbar (s, y) - Rbar (s, y))| ≤ 3 * X := by
      have heq : (a / (2 * v (s, y))) * (2 * Sbar (s, y) - Rbar (s, y)) =
          2 * ((a / (2 * v (s, y))) * Sbar (s, y)) - (a / (2 * v (s, y))) * Rbar (s, y) := by ring
      rw [heq]
      calc |2 * ((a / (2 * v (s, y))) * Sbar (s, y)) - (a / (2 * v (s, y))) * Rbar (s, y)|
          ≤ |2 * ((a / (2 * v (s, y))) * Sbar (s, y))| + |(a / (2 * v (s, y))) * Rbar (s, y)| :=
            abs_sub _ _
        _ = 2 * |(a / (2 * v (s, y))) * Sbar (s, y)| + |(a / (2 * v (s, y))) * Rbar (s, y)| := by
            rw [abs_mul, abs_of_pos two_pos]
        _ ≤ 2 * X + X := by linarith [hS_over_v, hR_over_v]
        _ = 3 * X := by ring
    exact (abs_sub _ _).trans (by linarith [h1, hL_bnd, hhalf_le])
  let K_c : ℝ := 2 * (2 * X) + CF
  have hKc_nn : 0 ≤ K_c := by positivity
  refine ⟨?_, ?_⟩
  · have hrew : linSource1 a F v Rbar Sbar V₁ W₁ (s, y) - linSource1 a F v Rbar Sbar V₂ W₂ (s, y) =
        ((a / (2 * v (s, y))) * (2 * Rbar (s, y) - Sbar (s, y)) +
          F (v (s, y)) / (2 * v (s, y) ^ a)) * (V₁ (s, y) - V₂ (s, y)) +
        ((-a / (2 * v (s, y))) * Rbar (s, y) -
          F (v (s, y)) / (2 * v (s, y) ^ a)) * (W₁ (s, y) - W₂ (s, y)) := by
      rw [linSource1_def, linSource1_def]; ring
    rw [hrew]
    have ht1 : |((a / (2 * v (s, y))) * (2 * Rbar (s, y) - Sbar (s, y)) +
        F (v (s, y)) / (2 * v (s, y) ^ a)) * (V₁ (s, y) - V₂ (s, y))| ≤
        K_c * (MV * japaneseBracket y ^ (-gammaExp a α)) := by
      rw [abs_mul]; exact mul_le_mul hc1R (hV_diff s hs y) (abs_nonneg _) hKc_nn
    have ht2 : |((-a / (2 * v (s, y))) * Rbar (s, y) -
        F (v (s, y)) / (2 * v (s, y) ^ a)) * (W₁ (s, y) - W₂ (s, y))| ≤
        K_c * (MW * japaneseBracket y ^ (-gammaExp a α)) := by
      rw [abs_mul]; exact mul_le_mul hc1S (hW_diff s hs y) (abs_nonneg _) hKc_nn
    have htri := (abs_add_le _ _).trans (add_le_add ht1 ht2)
    calc japaneseBracket y ^ gammaExp a α * _
        ≤ japaneseBracket y ^ gammaExp a α *
            (K_c * (MV * japaneseBracket y ^ (-gammaExp a α)) +
              K_c * (MW * japaneseBracket y ^ (-gammaExp a α))) :=
          mul_le_mul_of_nonneg_left htri (japaneseBracket_rpow_nonneg y _)
      _ = K_c * (MV + MW) *
            (japaneseBracket y ^ gammaExp a α * japaneseBracket y ^ (-gammaExp a α)) := by ring
      _ = (2 * a * A₃ / A₀ + CF) * (MV + MW) := by rw [hjb_cancel, mul_one]; dsimp [K_c, X]; ring
  · have hrew : linSource2 a F v Rbar Sbar V₁ W₁ (s, y) - linSource2 a F v Rbar Sbar V₂ W₂ (s, y) =
        ((-a / (2 * v (s, y))) * Sbar (s, y) +
          F (v (s, y)) / (2 * v (s, y) ^ a)) * (V₁ (s, y) - V₂ (s, y)) +
        ((a / (2 * v (s, y))) * (2 * Sbar (s, y) - Rbar (s, y)) -
          F (v (s, y)) / (2 * v (s, y) ^ a)) * (W₁ (s, y) - W₂ (s, y)) := by
      rw [linSource2_def, linSource2_def]; ring
    rw [hrew]
    have ht1 : |((-a / (2 * v (s, y))) * Sbar (s, y) +
        F (v (s, y)) / (2 * v (s, y) ^ a)) * (V₁ (s, y) - V₂ (s, y))| ≤
        K_c * (MV * japaneseBracket y ^ (-gammaExp a α)) := by
      rw [abs_mul]; exact mul_le_mul hc2R (hV_diff s hs y) (abs_nonneg _) hKc_nn
    have ht2 : |((a / (2 * v (s, y))) * (2 * Sbar (s, y) - Rbar (s, y)) -
        F (v (s, y)) / (2 * v (s, y) ^ a)) * (W₁ (s, y) - W₂ (s, y))| ≤
        K_c * (MW * japaneseBracket y ^ (-gammaExp a α)) := by
      rw [abs_mul]; exact mul_le_mul hc2S (hW_diff s hs y) (abs_nonneg _) hKc_nn
    have htri := (abs_add_le _ _).trans (add_le_add ht1 ht2)
    calc japaneseBracket y ^ gammaExp a α * _
        ≤ japaneseBracket y ^ gammaExp a α *
            (K_c * (MV * japaneseBracket y ^ (-gammaExp a α)) +
              K_c * (MW * japaneseBracket y ^ (-gammaExp a α))) :=
          mul_le_mul_of_nonneg_left htri (japaneseBracket_rpow_nonneg y _)
      _ = K_c * (MV + MW) *
            (japaneseBracket y ^ gammaExp a α * japaneseBracket y ^ (-gammaExp a α)) := by ring
      _ = (2 * a * A₃ / A₀ + CF) * (MV + MW) := by rw [hjb_cancel, mul_one]; dsimp [K_c, X]; ring

/-- Joint continuity of the linearized gradient source kernels `linSource1` and `linSource2` on
`[0, T] × ℝ`. -/
theorem continuousOn_linSource {T a α A₀ A₁ : ℝ} {F : ℝ → ℝ}
    {v R S V W : ℝ × ℝ → ℝ}
    (hT : 0 < T) (hA₀ : 0 < A₀)
    (hv_cd : ContDiffOn ℝ 1 v (Set.Icc 0 T ×ˢ Set.univ))
    (hv_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, A₀ * japaneseBracket x ^ (-α) ≤ v (t, x) ∧ v (t, x) ≤ A₁)
    (hR_c : ContinuousOn R (Set.Icc 0 T ×ˢ Set.univ))
    (hS_c : ContinuousOn S (Set.Icc 0 T ×ˢ Set.univ))
    (hV_c : ContinuousOn V (Set.Icc 0 T ×ˢ Set.univ))
    (hW_c : ContinuousOn W (Set.Icc 0 T ×ˢ Set.univ))
    (hF_cd : ContDiffOn ℝ 1 F (Set.Ioi 0)) :
    ContinuousOn (linSource1 a F v R S V W) (Set.Icc 0 T ×ˢ Set.univ) ∧
      ContinuousOn (linSource2 a F v R S V W) (Set.Icc 0 T ×ˢ Set.univ) := by
  have hv_pos : ∀ p ∈ Set.Icc 0 T ×ˢ Set.univ, 0 < v p := fun p hp ↦
    lt_of_lt_of_le (mul_pos hA₀ (japaneseBracket_rpow_pos p.2 (-α))) (hv_bnd p.1 hp.1 p.2).1
  have hvx_c : ContinuousOn (spaceDeriv v) (Set.Icc 0 T ×ˢ Set.univ) :=
    (ContDiffOn.spaceDeriv_contDiffOn hv_cd hT (m := 0)).continuousOn
  have hF_c : ContinuousOn F (Set.Ioi 0) := hF_cd.continuousOn
  have hdF_c : ContinuousOn (deriv F) (Set.Ioi 0) :=
    hF_cd.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  have h2_c : ContinuousOn (fun p : ℝ × ℝ ↦
      ((deriv F (v p) * v p ^ a - a * F (v p) * v p ^ (a - 1)) / (2 * v p ^ (2 * a))) *
        (R p - S p)) (Set.Icc 0 T ×ˢ Set.univ) :=
    ((((hdF_c.comp hv_cd.continuousOn hv_pos).mul
        (hv_cd.continuousOn.rpow_const fun p hp ↦ Or.inl (hv_pos p hp).ne')).sub
      ((continuousOn_const.mul (hF_c.comp hv_cd.continuousOn hv_pos)).mul
        (hv_cd.continuousOn.rpow_const fun p hp ↦ Or.inl (hv_pos p hp).ne'))).div
      (continuousOn_const.mul (hv_cd.continuousOn.rpow_const fun p hp ↦ Or.inl (hv_pos p hp).ne'))
      fun p hp ↦ mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos (hv_pos p hp) (2 * a)).ne').mul
      (hR_c.sub hS_c)
  have hL_coeff : ContinuousOn (fun p : ℝ × ℝ ↦ F (v p) / (2 * v p ^ a))
      (Set.Icc 0 T ×ˢ Set.univ) :=
    (hF_c.comp hv_cd.continuousOn hv_pos).div
      (continuousOn_const.mul (hv_cd.continuousOn.rpow_const fun p hp ↦ Or.inl (hv_pos p hp).ne'))
      fun p hp ↦ mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos (hv_pos p hp) a).ne'
  refine ⟨?_, ?_⟩
  · have h1 : ContinuousOn (fun p ↦ (-a / (2 * v p ^ 2)) * (R p ^ 2 - R p * S p))
        (Set.Icc 0 T ×ˢ Set.univ) :=
      ((continuousOn_const.div (continuousOn_const.mul (hv_cd.continuousOn.pow 2))
        fun p hp ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hv_pos p hp).ne')).mul
        ((hR_c.pow 2).sub (hR_c.mul hS_c)))
    have h3 : ContinuousOn (fun p ↦
        ((a / (2 * v p)) * (2 * R p - S p) + F (v p) / (2 * v p ^ a)) * V p)
        (Set.Icc 0 T ×ˢ Set.univ) :=
      ((((continuousOn_const.div (continuousOn_const.mul hv_cd.continuousOn)
          fun p hp ↦ mul_ne_zero two_ne_zero (hv_pos p hp).ne').mul
        ((continuousOn_const.mul hR_c).sub hS_c)).add hL_coeff).mul hV_c)
    have h4 : ContinuousOn (fun p ↦
        ((-a / (2 * v p)) * R p - F (v p) / (2 * v p ^ a)) * W p)
        (Set.Icc 0 T ×ˢ Set.univ) :=
      ((((continuousOn_const.div (continuousOn_const.mul hv_cd.continuousOn)
          fun p hp ↦ mul_ne_zero two_ne_zero (hv_pos p hp).ne').mul hR_c).sub hL_coeff).mul hW_c)
    exact ((((h1.add h2_c).mul hvx_c).add h3).add h4).congr fun p _ ↦ by
      simp only [Pi.add_apply, Pi.mul_apply]; exact linSource1_def a F v R S V W p
  · have h1 : ContinuousOn (fun p ↦ (-a / (2 * v p ^ 2)) * (S p ^ 2 - R p * S p))
        (Set.Icc 0 T ×ˢ Set.univ) :=
      ((continuousOn_const.div (continuousOn_const.mul (hv_cd.continuousOn.pow 2))
        fun p hp ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hv_pos p hp).ne')).mul
        ((hS_c.pow 2).sub (hR_c.mul hS_c)))
    have h3 : ContinuousOn (fun p ↦
        ((-a / (2 * v p)) * S p + F (v p) / (2 * v p ^ a)) * V p)
        (Set.Icc 0 T ×ˢ Set.univ) :=
      ((((continuousOn_const.div (continuousOn_const.mul hv_cd.continuousOn)
          fun p hp ↦ mul_ne_zero two_ne_zero (hv_pos p hp).ne').mul hS_c).add hL_coeff).mul hV_c)
    have h4 : ContinuousOn (fun p ↦
        ((a / (2 * v p)) * (2 * S p - R p) - F (v p) / (2 * v p ^ a)) * W p)
        (Set.Icc 0 T ×ˢ Set.univ) :=
      ((((continuousOn_const.div (continuousOn_const.mul hv_cd.continuousOn)
          fun p hp ↦ mul_ne_zero two_ne_zero (hv_pos p hp).ne').mul
        ((continuousOn_const.mul hS_c).sub hR_c)).sub hL_coeff).mul hW_c)
    exact ((((h1.add h2_c).mul hvx_c).add h3).add h4).congr fun p _ ↦ by
      simp only [Pi.add_apply, Pi.mul_apply]; exact linSource2_def a F v R S V W p

/-- Continuity of `psiV` and `psiW` on `[0, T] × ℝ` when `v` is `C¹` and `R, S, V, W` are
continuous on `[0, T] × ℝ`. -/
theorem continuousOn_psiVW {T a α A₀ A₁ A₂ : ℝ} {F R₀ S₀ : ℝ → ℝ}
    {v R S V W : ℝ × ℝ → ℝ}
    (hT : 0 < T) (ha : 0 ≤ a) (hA₀ : 0 < A₀) (hA₂ : 0 ≤ A₂)
    (hv_cd : ContDiffOn ℝ 1 v (Set.Icc 0 T ×ˢ Set.univ))
    (hv_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, A₀ * japaneseBracket x ^ (-α) ≤ v (t, x) ∧ v (t, x) ≤ A₁)
    (hv_grad : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      v (t, x) ^ a * |spaceDeriv v (t, x)| ≤ A₂ * japaneseBracket x ^ (-α))
    (hR_c : ContinuousOn R (Set.Icc 0 T ×ˢ Set.univ))
    (hS_c : ContinuousOn S (Set.Icc 0 T ×ˢ Set.univ))
    (hV_c : ContinuousOn V (Set.Icc 0 T ×ˢ Set.univ))
    (hW_c : ContinuousOn W (Set.Icc 0 T ×ˢ Set.univ))
    (hR₀_cd : ContDiff ℝ 1 R₀) (hS₀_cd : ContDiff ℝ 1 S₀)
    (hF_cd : ContDiffOn ℝ 1 F (Set.Ioi 0)) :
    ContinuousOn (psiV T a F R₀ v R S V W) (Set.Icc 0 T ×ˢ Set.univ) ∧
      ContinuousOn (psiW T a F S₀ v R S V W) (Set.Icc 0 T ×ˢ Set.univ) := by
  obtain ⟨hL1_c, hL2_c⟩ :=
    continuousOn_linSource hT hA₀ hv_cd hv_bnd hR_c hS_c hV_c hW_c hF_cd
  have mk_cont : ∀ (sign : ℝ) (g₀ : ℝ → ℝ) (H : ℝ × ℝ → ℝ),
      |sign| ≤ 1 → ContDiff ℝ 1 g₀ → ContinuousOn H (Set.Icc 0 T ×ˢ Set.univ) →
      ContinuousOn (fun p : ℝ × ℝ ↦
        deriv g₀ (charCurve T a sign v 0 p.1 p.2) *
            deriv (fun y ↦ charCurve T a sign v 0 p.1 y) p.2 +
          ∫ s in (0 : ℝ)..p.1,
            H (s, charCurve T a sign v s p.1 p.2) *
              deriv (fun y ↦ charCurve T a sign v s p.1 y) p.2)
        (Set.Icc 0 T ×ˢ Set.univ) := by
    intro sign g₀ H hsign hg₀ hH
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
    have hch_c := continuousOn_charCurve ha hA₀ hA₂ hv_cd hv_bnd hv_grad (sign := sign)
    have hdch_c := continuousOn_deriv_charCurve_space hT ha hA₀ hA₂ hv_cd hv_bnd hv_grad
      (sign := sign)
    have hch0 : ContinuousOn (fun p : ℝ × ℝ ↦ charCurve T a sign v 0 p.1 p.2)
        (Set.Icc 0 T ×ˢ Set.univ) :=
      hch_c.comp (continuousOn_const.prodMk (continuousOn_fst.prodMk continuousOn_snd))
        fun p hp ↦ ⟨h0_mem, hp.1, mem_univ _⟩
    have hdch0 : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ charCurve T a sign v 0 p.1 y) p.2)
        (Set.Icc 0 T ×ˢ Set.univ) :=
      hdch_c.comp (continuousOn_const.prodMk (continuousOn_fst.prodMk continuousOn_snd))
        fun p hp ↦ ⟨h0_mem, hp.1, mem_univ _⟩
    have hdg₀ : Continuous (deriv g₀) := hg₀.continuous_deriv le_rfl
    have hterm0 : ContinuousOn (fun p : ℝ × ℝ ↦
        deriv g₀ (charCurve T a sign v 0 p.1 p.2) *
          deriv (fun y ↦ charCurve T a sign v 0 p.1 y) p.2) (Set.Icc 0 T ×ˢ Set.univ) :=
      (hdg₀.comp_continuousOn hch0).mul hdch0
    have hint : ContinuousOn (fun p : ℝ × ℝ ↦
        ∫ s in (0 : ℝ)..p.1,
          H (s, charCurve T a sign v s p.1 p.2) *
            deriv (fun y ↦ charCurve T a sign v s p.1 y) p.2) (Set.Icc 0 T ×ˢ Set.univ) := by
      intro ⟨t₀, x₀⟩ ⟨ht₀, _⟩
      let J : Set (ℝ × ℝ) := Set.Icc 0 T ×ˢ Set.Icc (x₀ - 1) (x₀ + 1)
      let g : ℝ → ℝ × ℝ → ℝ := fun s q ↦
        H (s, charCurve T a sign v s q.1 q.2) *
          deriv (fun y ↦ charCurve T a sign v s q.1 y) q.2
      have hg_all : ContinuousOn (uncurry g) (Set.Icc 0 T ×ˢ (Set.Icc 0 T ×ˢ Set.univ)) :=
        (hH.comp (continuousOn_fst.prodMk hch_c) fun p hp ↦ ⟨hp.1, mem_univ _⟩).mul hdch_c
      have hg_K : ContinuousOn (uncurry g) (Set.Icc 0 T ×ˢ J) :=
        hg_all.mono (prod_mono_right (prod_mono_right (subset_univ _)))
      have hK_comp : IsCompact (Set.Icc 0 T ×ˢ J) :=
        isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
      have hmem0 : (0, (t₀, x₀)) ∈ Set.Icc 0 T ×ˢ J :=
        ⟨h0_mem, ht₀, ⟨by linarith, by linarith⟩⟩
      obtain ⟨p_max, _, hp_max⟩ := hK_comp.exists_isMaxOn ⟨(0, (t₀, x₀)), hmem0⟩
        (continuous_norm.comp_continuousOn hg_K)
      set M : ℝ := ‖uncurry g p_max‖
      have hg_le : ∀ s ∈ Set.Icc 0 T, ∀ q ∈ J, |g s q| ≤ M :=
        fun s hs q hq ↦ isMaxOn_iff.mp hp_max (s, q) ⟨hs, hq⟩
      have hM_nn : 0 ≤ M := norm_nonneg _
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨δ₁, hδ₁, hg_unif⟩ := Metric.uniformContinuousOn_iff.mp
        (hK_comp.uniformContinuousOn_of_continuous hg_K)
        (ε / (2 * (T + 1))) (div_pos hε (by positivity))
      set δ := min 1 (min δ₁ (ε / (2 * (M + 1))))
      refine ⟨δ, lt_min one_pos (lt_min hδ₁ (div_pos hε (by positivity))), ?_⟩
      rintro ⟨t, x⟩ ⟨ht, _⟩ hdist
      simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff] at hdist
      rcases hdist with ⟨hdt, hdx⟩
      have hq_mem : (t, x) ∈ J := by
        have h1 : |x - x₀| < 1 := hdx.trans_le (min_le_left _ _)
        rw [abs_lt] at h1; exact ⟨ht, by linarith [h1.1], by linarith [h1.2]⟩
      have hi (q : ℝ × ℝ) (hq : q ∈ J) (a' b' : ℝ)
          (ha' : a' ∈ Set.Icc 0 T) (hb' : b' ∈ Set.Icc 0 T) :
          IntervalIntegrable (fun s ↦ g s q) volume a' b' :=
        ((hg_K.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦
          ⟨hs, hq⟩).mono (Set.uIcc_subset_Icc ha' hb')).intervalIntegrable
      have hsplit : (∫ s in (0 : ℝ)..t, g s (t, x)) - (∫ s in (0 : ℝ)..t₀, g s (t₀, x₀)) =
          (∫ s in (0 : ℝ)..t, (g s (t, x) - g s (t₀, x₀))) + (∫ s in t₀..t, g s (t₀, x₀)) := by
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hi (t₀, x₀) hmem0.2 0 t₀ h0_mem ht₀) (hi (t₀, x₀) hmem0.2 t₀ t ht₀ ht)
        have hsub := intervalIntegral.integral_sub
          (hi (t, x) hq_mem 0 t h0_mem ht) (hi (t₀, x₀) hmem0.2 0 t h0_mem ht)
        linarith
      have hb1 : |∫ s in (0 : ℝ)..t, (g s (t, x) - g s (t₀, x₀))| < ε / 2 := by
        have hpt : ∀ s ∈ Set.uIoc 0 t, ‖g s (t, x) - g s (t₀, x₀)‖ ≤ ε / (2 * (T + 1)) :=
          fun s hs ↦ by
          have hs_mem : s ∈ Set.Icc 0 T := Set.uIcc_subset_Icc h0_mem ht (Set.uIoc_subset_uIcc hs)
          have hdp : dist (s, (t, x)) (s, (t₀, x₀)) < δ₁ := by
            rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Prod.dist_eq, Real.dist_eq,
              Real.dist_eq]
            exact max_lt (hdt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
              (hdx.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
          rw [Real.norm_eq_abs, ← Real.dist_eq]
          exact (hg_unif (s, (t, x)) ⟨hs_mem, hq_mem⟩ (s, (t₀, x₀)) ⟨hs_mem, hmem0.2⟩ hdp).le
        have hterm1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
        rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hterm1
        have hT1 : (0 : ℝ) < T + 1 := by linarith
        calc |∫ s in (0 : ℝ)..t, (g s (t, x) - g s (t₀, x₀))| ≤ (ε / (2 * (T + 1))) * t := hterm1
          _ ≤ (ε / (2 * (T + 1))) * T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
          _ < (ε / (2 * (T + 1))) * (T + 1) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
          _ = ε / 2 := by field_simp [hT1.ne']
      have hb2 : |∫ s in t₀..t, g s (t₀, x₀)| < ε / 2 := by
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₀) (b := t)
          (f := fun s ↦ g s (t₀, x₀)) fun s hs ↦ by
            rw [Real.norm_eq_abs]
            exact hg_le s (Set.uIcc_subset_Icc ht₀ ht (Set.uIoc_subset_uIcc hs)) (t₀, x₀) hmem0.2
        rw [Real.norm_eq_abs] at hle
        have hM1 : 0 < M + 1 := by positivity
        calc |∫ s in t₀..t, g s (t₀, x₀)| ≤ M * |t - t₀| := hle
          _ ≤ (M + 1) * |t - t₀| := by nlinarith [abs_nonneg (t - t₀)]
          _ < (M + 1) * (ε / (2 * (M + 1))) := mul_lt_mul_of_pos_left
              (hdt.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hM1
          _ = ε / 2 := by field_simp [hM1.ne']
      rw [Real.dist_eq, hsplit]
      exact (abs_add_le _ _).trans_lt (by linarith)
    exact hterm0.add hint
  refine ⟨?_, ?_⟩
  · refine (mk_cont (-1) R₀ (linSource1 a F v R S V W) (by norm_num) hR₀_cd hL1_c).congr ?_
    intro p _; simp_rw [psiV_def, charMinus_def]
  · refine (mk_cont 1 S₀ (linSource2 a F v R S V W) (by norm_num) hS₀_cd hL2_c).congr ?_
    intro p _; simp_rw [psiW_def, charPlus_def]

/-- **Existence of a weighted continuous fixed point `(V, W)` for `\eqref{V-eq}`–`\eqref{W-eq}`**
(`main.tex` lines 789–802): for sufficiently small `T > 0`, on the Picard limit `(u, R, S)`,
there exist continuous functions `V, W : ℝ × ℝ → ℝ` on `[0, T] × ℝ` satisfying
`⟨x⟩^γ |V(t, x)| ≤ A₄`, `⟨x⟩^γ |W(t, x)| ≤ A₄`, and `V = psiV T a F R₀ u R S V W`,
`W = psiW T a F S₀ u R S V W`. -/
theorem exists_linear_grad_fixed_point {a α β A₀ A₁ A₃ A₄ B₁ CF : ℝ} {u₀ R₀ S₀ F : ℝ → ℝ}
    (ha : 0 ≤ a) (hα : 0 ≤ α) (hαβ : α ≤ β) (haαβ : a * α ≤ β)
    (hA₀ : 0 < A₀) (hA₁ : 0 < A₁) (hA₃ : 0 < A₃) (hA₄ : 0 < A₄) (hB₁ : 0 ≤ B₁) (hCF : 0 < CF)
    (hu₀_cd : ContDiff ℝ 1 u₀) (hR₀_cd : ContDiff ℝ 1 R₀) (hS₀_cd : ContDiff ℝ 1 S₀)
    (hu₀_bnd : ∀ x : ℝ, 2 * A₀ * japaneseBracket x ^ (-α) ≤ u₀ x ∧ u₀ x ≤ A₁ / 2)
    (hRS₀_bnd : ∀ x : ℝ, japaneseBracket x ^ β * |R₀ x| + japaneseBracket x ^ β * |S₀ x| ≤ A₃ / 4)
    (hRS₀_deriv : ∀ x : ℝ,
      japaneseBracket x ^ gammaExp a α * |deriv R₀ x| +
        japaneseBracket x ^ gammaExp a α * |deriv S₀ x| ≤ A₄ / 8)
    (hu₀_grad : ∀ x : ℝ, japaneseBracket x ^ β * (u₀ x ^ a * |deriv u₀ x|) ≤ B₁)
    (hF_cd : ContDiffOn ℝ 1 F (Set.Ioi 0))
    (hF_bnd : ∀ θ ∈ Set.Ioc 0 A₁, |F θ| ≤ CF * θ ^ a ∧ |deriv F θ| ≤ CF * θ ^ (a - 1)) :
    ∃ T_g > 0, ∀ T ∈ Set.Ioc 0 T_g,
      let u := picardLimitU T a F u₀ R₀ S₀
      let R := picardLimitR T a F u₀ R₀ S₀
      let S := picardLimitS T a F u₀ R₀ S₀
      ∃ V W : ℝ × ℝ → ℝ,
        ContinuousOn V (Set.Icc 0 T ×ˢ Set.univ) ∧
        ContinuousOn W (Set.Icc 0 T ×ˢ Set.univ) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
          japaneseBracket x ^ gammaExp a α * |V (t, x)| ≤ A₄ ∧
          japaneseBracket x ^ gammaExp a α * |W (t, x)| ≤ A₄) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
          V (t, x) = psiV T a F R₀ u R S V W (t, x) ∧
          W (t, x) = psiW T a F S₀ u R S V W (t, x)) := by
  let A₂ : ℝ := chosenA2 a A₀ A₃ B₁
  have hA₂_pos : 0 < A₂ := chosenA2_pos ha hA₀ hA₃ hB₁
  have hγ_nn : 0 ≤ gammaExp a α := gammaExp_nonneg hα
  have hA1a_nn : 0 ≤ A₁ ^ a := Real.rpow_nonneg hA₁.le a
  obtain ⟨T_f, hTf, h_lim⟩ := picardIter_cauchy_and_limit ha hα hαβ haαβ hA₀ hA₁ hA₃ hA₄ hB₁ hCF
    hu₀_cd hR₀_cd hS₀_cd hu₀_bnd hRS₀_bnd hRS₀_deriv hu₀_grad hF_cd hF_bnd
  obtain ⟨δ₂, hδ₂, hT_γ⟩ := exists_pos_rpow_one_add_le_two_grad (c := A₁ ^ a) hγ_nn
  let C_inh : ℝ := a * A₂ * A₃ ^ 2 / A₀ ^ (a + 2) + (1 + a) * CF * A₂ * A₃ / A₀ ^ (a + 1)
  let C_con : ℝ := 2 * a * A₃ / A₀ + CF
  have hCinh_nn : 0 ≤ C_inh := by positivity
  have hCcon_nn : 0 ≤ C_con := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let T_g : ℝ := min T_f (min δ₂ (min (Real.log 2 / (a * A₂ / A₀ + 1))
    (min ((A₄ / 4) / (4 * C_inh + 1)) ((1 / 4) / (8 * C_con + 1)))))
  refine ⟨T_g, by positivity, fun T hT ↦ ?_⟩
  intro u R S
  have hT_pos : 0 < T := hT.1
  have hT_Tf : T ∈ Set.Ioc 0 T_f := ⟨hT_pos, hT.2.trans (min_le_left _ _)⟩
  have hT_δ₂ : T ≤ δ₂ := hT.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hT_log : a * A₂ / A₀ * T ≤ Real.log 2 := by
    have h1 : T ≤ Real.log 2 / (a * A₂ / A₀ + 1) :=
      hT.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hmul := (le_div_iff₀ (by positivity : 0 < a * A₂ / A₀ + 1)).mp h1
    nlinarith
  have hT_inh : 4 * C_inh * T ≤ A₄ / 4 := by
    have h1 : T ≤ (A₄ / 4) / (4 * C_inh + 1) :=
      hT.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    have hmul := (le_div_iff₀ (by positivity : 0 < 4 * C_inh + 1)).mp h1
    nlinarith
  have hT_con : 8 * C_con * T ≤ 1 / 4 := by
    have h1 : T ≤ (1 / 4) / (8 * C_con + 1) :=
      hT.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))
    have hmul := (le_div_iff₀ (by positivity : 0 < 8 * C_con + 1)).mp h1
    nlinarith
  obtain ⟨_, hR_c, hS_c, _, hbnd_lim, _, _, hu_inX⟩ := h_lim T hT_Tf
  have hu_prop := (inSetX_iff T a α β A₀ A₁ A₂ A₃ u₀ u).mp hu_inX
  have hu_grad : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      u (t, x) ^ a * |spaceDeriv u (t, x)| ≤ A₂ * japaneseBracket x ^ (-α) :=
    fun t ht x ↦ hu_inX.grad_alpha hA₂_pos.le hαβ ht x
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT_pos.le⟩
  have hdchar_le {sign : ℝ} (hsign : |sign| ≤ 1) {s t : ℝ} (hs : s ∈ Set.Icc 0 T)
      (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
      |deriv (fun y ↦ charCurve T a sign u s t y) x| ≤ 2 := by
    have hxd := (x_d_lm hT_pos ha hA₀ hA₂_pos.le hu_prop.1 hu_prop.2.2.1 hu_grad hs ht x
      (sign := sign)).2.2.2
    have hts : |t - s| ≤ T := abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
    have hexp : |sign| * a * A₂ / A₀ * |t - s| ≤ Real.log 2 := by
      calc |sign| * a * A₂ / A₀ * |t - s| ≤ 1 * a * A₂ / A₀ * T := by gcongr
        _ = a * A₂ / A₀ * T := by ring
        _ ≤ Real.log 2 := hT_log
    exact hxd.trans ((Real.exp_le_exp.mpr hexp).trans_eq (Real.exp_log two_pos))
  -- One-step contraction estimate for `(psiV, psiW)` on `(u, R, S)`
  have hstep_con : ∀ {V₁ W₁ V₂ W₂ : ℝ × ℝ → ℝ} {MV MW : ℝ},
      ContinuousOn V₁ (Set.Icc 0 T ×ˢ Set.univ) → ContinuousOn W₁ (Set.Icc 0 T ×ˢ Set.univ) →
      ContinuousOn V₂ (Set.Icc 0 T ×ˢ Set.univ) → ContinuousOn W₂ (Set.Icc 0 T ×ˢ Set.univ) →
      0 ≤ MV → 0 ≤ MW →
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
        |V₁ (t, x) - V₂ (t, x)| ≤ MV * japaneseBracket x ^ (-gammaExp a α)) →
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
        |W₁ (t, x) - W₂ (t, x)| ≤ MW * japaneseBracket x ^ (-gammaExp a α)) →
      ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
        |psiV T a F R₀ u R S V₁ W₁ (t, x) - psiV T a F R₀ u R S V₂ W₂ (t, x)| ≤
          ((1 / 8 : ℝ) * (MV + MW)) * japaneseBracket x ^ (-gammaExp a α) ∧
        |psiW T a F S₀ u R S V₁ W₁ (t, x) - psiW T a F S₀ u R S V₂ W₂ (t, x)| ≤
          ((1 / 8 : ℝ) * (MV + MW)) * japaneseBracket x ^ (-gammaExp a α) := by
    intro V₁ W₁ V₂ W₂ MV MW hV1_c hW1_c hV2_c hW2_c hMV hMW hVd hWd t ht x
    have hjb_cancel :
        japaneseBracket x ^ (-gammaExp a α) * japaneseBracket x ^ gammaExp a α = 1 := by
      rw [← Real.rpow_add (japaneseBracket_pos x), neg_add_cancel, Real.rpow_zero]
    have hsub := Set.uIcc_subset_Icc h0_mem ht
    have hch_m := continuousOn_charCurve ha hA₀ hA₂_pos.le hu_prop.1 hu_prop.2.2.1 hu_grad
      (sign := -1)
    have hdch_m := continuousOn_deriv_charCurve_space hT_pos ha hA₀ hA₂_pos.le hu_prop.1
      hu_prop.2.2.1 hu_grad (sign := -1)
    have hch_p := continuousOn_charCurve ha hA₀ hA₂_pos.le hu_prop.1 hu_prop.2.2.1 hu_grad
      (sign := 1)
    have hdch_p := continuousOn_deriv_charCurve_space hT_pos ha hA₀ hA₂_pos.le hu_prop.1
      hu_prop.2.2.1 hu_grad (sign := 1)
    have hpath_m : ContinuousOn (fun s ↦ (s, charCurve T a (-1) u s t x)) (Set.Icc 0 T) :=
      continuousOn_id.prodMk (hch_m.comp
        (continuousOn_id.prodMk (continuousOn_const.prodMk continuousOn_const))
        fun s hs ↦ ⟨hs, ht, mem_univ _⟩)
    have hd_m : ContinuousOn (fun s ↦ deriv (fun y ↦ charCurve T a (-1) u s t y) x)
        (Set.Icc 0 T) :=
      hdch_m.comp (continuousOn_id.prodMk (continuousOn_const.prodMk continuousOn_const))
        fun s hs ↦ ⟨hs, ht, mem_univ _⟩
    have hpath_p : ContinuousOn (fun s ↦ (s, charCurve T a 1 u s t x)) (Set.Icc 0 T) :=
      continuousOn_id.prodMk (hch_p.comp
        (continuousOn_id.prodMk (continuousOn_const.prodMk continuousOn_const))
        fun s hs ↦ ⟨hs, ht, mem_univ _⟩)
    have hd_p : ContinuousOn (fun s ↦ deriv (fun y ↦ charCurve T a 1 u s t y) x)
        (Set.Icc 0 T) :=
      hdch_p.comp (continuousOn_id.prodMk (continuousOn_const.prodMk continuousOn_const))
        fun s hs ↦ ⟨hs, ht, mem_univ _⟩
    obtain ⟨hL1_1, hL2_1⟩ :=
      continuousOn_linSource hT_pos hA₀ hu_prop.1 hu_prop.2.2.1 hR_c hS_c hV1_c hW1_c hF_cd
    obtain ⟨hL1_2, hL2_2⟩ :=
      continuousOn_linSource hT_pos hA₀ hu_prop.1 hu_prop.2.2.1 hR_c hS_c hV2_c hW2_c hF_cd
    have h4c : 4 * C_con * T ≤ 1 / 8 := by linarith
    refine ⟨?_, ?_⟩
    · have hi1 : IntervalIntegrable (fun s ↦
          linSource1 a F u R S V₁ W₁ (s, charMinus T a u s t x) *
            deriv (fun y ↦ charMinus T a u s t y) x) volume 0 t := by
        simp_rw [charMinus_def]
        exact (((hL1_1.comp hpath_m fun s hs ↦ ⟨hs, mem_univ _⟩).mul hd_m).mono
          hsub).intervalIntegrable
      have hi2 : IntervalIntegrable (fun s ↦
          linSource1 a F u R S V₂ W₂ (s, charMinus T a u s t x) *
            deriv (fun y ↦ charMinus T a u s t y) x) volume 0 t := by
        simp_rw [charMinus_def]
        exact (((hL1_2.comp hpath_m fun s hs ↦ ⟨hs, mem_univ _⟩).mul hd_m).mono
          hsub).intervalIntegrable
      rw [psiV_def, psiV_def, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hi1 hi2]
      have hpt : ∀ s ∈ Set.uIoc 0 t,
          ‖linSource1 a F u R S V₁ W₁ (s, charMinus T a u s t x) *
              deriv (fun y ↦ charMinus T a u s t y) x -
            linSource1 a F u R S V₂ W₂ (s, charMinus T a u s t x) *
              deriv (fun y ↦ charMinus T a u s t y) x‖ ≤
          (4 * C_con * (MV + MW)) * japaneseBracket x ^ (-gammaExp a α) := fun s hs ↦ by
        have hs_mem : s ∈ Set.Icc 0 T := hsub (Set.uIoc_subset_uIcc hs)
        have hc := charCurve_weight_le_two_grad hT_pos ha hA₀ hA₂_pos.le hγ_nn hu_prop.1
          hu_prop.2.2.1 hu_grad hT_γ hT_δ₂ (sign := -1) (by norm_num) hs_mem ht x
        have hd := hdchar_le (sign := -1) (by norm_num) hs_mem ht x
        simp_rw [charMinus_def]
        rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
        have hld := (linSource_diff_bound ha hα hαβ hA₀ hA₃ hCF hu_prop.2.2.1
          (fun τ hτ y ↦ (hbnd_lim τ hτ y).1) (fun τ hτ y ↦ (hbnd_lim τ hτ y).2)
          hF_bnd hMV hMW hVd hWd hs_mem (charCurve T a (-1) u s t x)).1
        have hmul : japaneseBracket x ^ gammaExp a α *
            |linSource1 a F u R S V₁ W₁ (s, charCurve T a (-1) u s t x) -
              linSource1 a F u R S V₂ W₂ (s, charCurve T a (-1) u s t x)| ≤
            2 * C_con * (MV + MW) := by
          calc japaneseBracket x ^ gammaExp a α * _
              ≤ (2 * japaneseBracket (charCurve T a (-1) u s t x) ^ gammaExp a α) * _ := by gcongr
            _ = 2 * (japaneseBracket (charCurve T a (-1) u s t x) ^ gammaExp a α * _) := by ring
            _ ≤ 2 * (C_con * (MV + MW)) := mul_le_mul_of_nonneg_left hld zero_le_two
            _ = 2 * C_con * (MV + MW) := by ring
        calc |linSource1 a F u R S V₁ W₁ (s, charCurve T a (-1) u s t x) -
              linSource1 a F u R S V₂ W₂ (s, charCurve T a (-1) u s t x)| *
              |deriv (fun y ↦ charCurve T a (-1) u s t y) x|
            ≤ |linSource1 a F u R S V₁ W₁ (s, charCurve T a (-1) u s t x) -
                linSource1 a F u R S V₂ W₂ (s, charCurve T a (-1) u s t x)| * 2 :=
              mul_le_mul_of_nonneg_left hd (abs_nonneg _)
          _ = 2 * ((japaneseBracket x ^ (-gammaExp a α) * japaneseBracket x ^ gammaExp a α) *
                |linSource1 a F u R S V₁ W₁ (s, charCurve T a (-1) u s t x) -
                  linSource1 a F u R S V₂ W₂ (s, charCurve T a (-1) u s t x)|) := by
              rw [hjb_cancel, one_mul]; ring
          _ = 2 * (japaneseBracket x ^ gammaExp a α *
                |linSource1 a F u R S V₁ W₁ (s, charCurve T a (-1) u s t x) -
                  linSource1 a F u R S V₂ W₂ (s, charCurve T a (-1) u s t x)|) *
                japaneseBracket x ^ (-gammaExp a α) := by ring
          _ ≤ 2 * (2 * C_con * (MV + MW)) * japaneseBracket x ^ (-gammaExp a α) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul zero_le_two)
                (japaneseBracket_rpow_nonneg x _)
          _ = (4 * C_con * (MV + MW)) * japaneseBracket x ^ (-gammaExp a α) := by ring
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hint
      calc |∫ s in (0 : ℝ)..t, _|
          ≤ (4 * C_con * (MV + MW)) * japaneseBracket x ^ (-gammaExp a α) * t := hint
        _ ≤ (4 * C_con * (MV + MW)) * japaneseBracket x ^ (-gammaExp a α) * T :=
            mul_le_mul_of_nonneg_left ht.2
              (mul_nonneg (by positivity) (japaneseBracket_rpow_nonneg x _))
        _ = (4 * C_con * T * (MV + MW)) * japaneseBracket x ^ (-gammaExp a α) := by ring
        _ ≤ ((1 / 8 : ℝ) * (MV + MW)) * japaneseBracket x ^ (-gammaExp a α) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4c (by positivity))
              (japaneseBracket_rpow_nonneg x _)
    · have hi1 : IntervalIntegrable (fun s ↦
          linSource2 a F u R S V₁ W₁ (s, charPlus T a u s t x) *
            deriv (fun y ↦ charPlus T a u s t y) x) volume 0 t := by
        simp_rw [charPlus_def]
        exact (((hL2_1.comp hpath_p fun s hs ↦ ⟨hs, mem_univ _⟩).mul hd_p).mono
          hsub).intervalIntegrable
      have hi2 : IntervalIntegrable (fun s ↦
          linSource2 a F u R S V₂ W₂ (s, charPlus T a u s t x) *
            deriv (fun y ↦ charPlus T a u s t y) x) volume 0 t := by
        simp_rw [charPlus_def]
        exact (((hL2_2.comp hpath_p fun s hs ↦ ⟨hs, mem_univ _⟩).mul hd_p).mono
          hsub).intervalIntegrable
      rw [psiW_def, psiW_def, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hi1 hi2]
      have hpt : ∀ s ∈ Set.uIoc 0 t,
          ‖linSource2 a F u R S V₁ W₁ (s, charPlus T a u s t x) *
              deriv (fun y ↦ charPlus T a u s t y) x -
            linSource2 a F u R S V₂ W₂ (s, charPlus T a u s t x) *
              deriv (fun y ↦ charPlus T a u s t y) x‖ ≤
          (4 * C_con * (MV + MW)) * japaneseBracket x ^ (-gammaExp a α) := fun s hs ↦ by
        have hs_mem : s ∈ Set.Icc 0 T := hsub (Set.uIoc_subset_uIcc hs)
        have hc := charCurve_weight_le_two_grad hT_pos ha hA₀ hA₂_pos.le hγ_nn hu_prop.1
          hu_prop.2.2.1 hu_grad hT_γ hT_δ₂ (sign := 1) (by norm_num) hs_mem ht x
        have hd := hdchar_le (sign := 1) (by norm_num) hs_mem ht x
        simp_rw [charPlus_def]
        rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
        have hld := (linSource_diff_bound ha hα hαβ hA₀ hA₃ hCF hu_prop.2.2.1
          (fun τ hτ y ↦ (hbnd_lim τ hτ y).1) (fun τ hτ y ↦ (hbnd_lim τ hτ y).2)
          hF_bnd hMV hMW hVd hWd hs_mem (charCurve T a 1 u s t x)).2
        have hmul : japaneseBracket x ^ gammaExp a α *
            |linSource2 a F u R S V₁ W₁ (s, charCurve T a 1 u s t x) -
              linSource2 a F u R S V₂ W₂ (s, charCurve T a 1 u s t x)| ≤
            2 * C_con * (MV + MW) := by
          calc japaneseBracket x ^ gammaExp a α * _
              ≤ (2 * japaneseBracket (charCurve T a 1 u s t x) ^ gammaExp a α) * _ := by gcongr
            _ = 2 * (japaneseBracket (charCurve T a 1 u s t x) ^ gammaExp a α * _) := by ring
            _ ≤ 2 * (C_con * (MV + MW)) := mul_le_mul_of_nonneg_left hld zero_le_two
            _ = 2 * C_con * (MV + MW) := by ring
        calc |linSource2 a F u R S V₁ W₁ (s, charCurve T a 1 u s t x) -
              linSource2 a F u R S V₂ W₂ (s, charCurve T a 1 u s t x)| *
              |deriv (fun y ↦ charCurve T a 1 u s t y) x|
            ≤ |linSource2 a F u R S V₁ W₁ (s, charCurve T a 1 u s t x) -
                linSource2 a F u R S V₂ W₂ (s, charCurve T a 1 u s t x)| * 2 :=
              mul_le_mul_of_nonneg_left hd (abs_nonneg _)
          _ = 2 * ((japaneseBracket x ^ (-gammaExp a α) * japaneseBracket x ^ gammaExp a α) *
                |linSource2 a F u R S V₁ W₁ (s, charCurve T a 1 u s t x) -
                  linSource2 a F u R S V₂ W₂ (s, charCurve T a 1 u s t x)|) := by
              rw [hjb_cancel, one_mul]; ring
          _ = 2 * (japaneseBracket x ^ gammaExp a α *
                |linSource2 a F u R S V₁ W₁ (s, charCurve T a 1 u s t x) -
                  linSource2 a F u R S V₂ W₂ (s, charCurve T a 1 u s t x)|) *
                japaneseBracket x ^ (-gammaExp a α) := by ring
          _ ≤ 2 * (2 * C_con * (MV + MW)) * japaneseBracket x ^ (-gammaExp a α) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul zero_le_two)
                (japaneseBracket_rpow_nonneg x _)
          _ = (4 * C_con * (MV + MW)) * japaneseBracket x ^ (-gammaExp a α) := by ring
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hint
      calc |∫ s in (0 : ℝ)..t, _|
          ≤ (4 * C_con * (MV + MW)) * japaneseBracket x ^ (-gammaExp a α) * t := hint
        _ ≤ (4 * C_con * (MV + MW)) * japaneseBracket x ^ (-gammaExp a α) * T :=
            mul_le_mul_of_nonneg_left ht.2
              (mul_nonneg (by positivity) (japaneseBracket_rpow_nonneg x _))
        _ = (4 * C_con * T * (MV + MW)) * japaneseBracket x ^ (-gammaExp a α) := by ring
        _ ≤ ((1 / 8 : ℝ) * (MV + MW)) * japaneseBracket x ^ (-gammaExp a α) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4c (by positivity))
              (japaneseBracket_rpow_nonneg x _)
  -- Picard sequence `(V_n, W_n)` for `(psiV, psiW)` starting from `(0, 0)`
  let iterVW : ℕ → (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) := fun n ↦
    Nat.rec (fun _ ↦ (0 : ℝ), fun _ ↦ (0 : ℝ))
      (fun _ prev ↦ (psiV T a F R₀ u R S prev.1 prev.2, psiW T a F S₀ u R S prev.1 prev.2)) n
  have hiter_cont : ∀ n : ℕ, ContinuousOn (iterVW n).1 (Set.Icc 0 T ×ˢ Set.univ) ∧
      ContinuousOn (iterVW n).2 (Set.Icc 0 T ×ˢ Set.univ) := by
    intro n
    induction n with
    | zero => exact ⟨continuousOn_const, continuousOn_const⟩
    | succ n ih =>
      exact continuousOn_psiVW hT_pos ha hA₀ hA₂_pos.le hu_prop.1 hu_prop.2.2.1 hu_grad
        hR_c hS_c ih.1 ih.2 hR₀_cd hS₀_cd hF_cd
  have hiter_step1 : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      japaneseBracket x ^ gammaExp a α * |(iterVW 1).1 (t, x)| ≤ (3 / 4 : ℝ) * A₄ ∧
      japaneseBracket x ^ gammaExp a α * |(iterVW 1).2 (t, x)| ≤ (3 / 4 : ℝ) * A₄ := by
    intro t ht x
    have hjb_cancel :
        japaneseBracket x ^ (-gammaExp a α) * japaneseBracket x ^ gammaExp a α = 1 := by
      rw [← Real.rpow_add (japaneseBracket_pos x), neg_add_cancel, Real.rpow_zero]
    have hsub := Set.uIcc_subset_Icc h0_mem ht
    have h0V : japaneseBracket x ^ gammaExp a α *
        |deriv R₀ (charMinus T a u 0 t x) * deriv (fun y ↦ charMinus T a u 0 t y) x| ≤ A₄ / 2 := by
      have hc := charCurve_weight_le_two_grad hT_pos ha hA₀ hA₂_pos.le hγ_nn hu_prop.1
        hu_prop.2.2.1 hu_grad hT_γ hT_δ₂ (sign := -1) (by norm_num) h0_mem ht x
      have hd := hdchar_le (sign := -1) (by norm_num) h0_mem ht x
      simp_rw [charMinus_def]
      rw [abs_mul]
      have hd0 : japaneseBracket (charCurve T a (-1) u 0 t x) ^ gammaExp a α *
          |deriv R₀ (charCurve T a (-1) u 0 t x)| ≤ A₄ / 8 := by
        linarith [hRS₀_deriv (charCurve T a (-1) u 0 t x),
          mul_nonneg (japaneseBracket_rpow_nonneg (charCurve T a (-1) u 0 t x) (gammaExp a α))
            (abs_nonneg (deriv S₀ (charCurve T a (-1) u 0 t x)))]
      calc japaneseBracket x ^ gammaExp a α *
            (|deriv R₀ (charCurve T a (-1) u 0 t x)| *
              |deriv (fun y ↦ charCurve T a (-1) u 0 t y) x|)
          ≤ (2 * japaneseBracket (charCurve T a (-1) u 0 t x) ^ gammaExp a α) *
              (|deriv R₀ (charCurve T a (-1) u 0 t x)| * 2) :=
            mul_le_mul hc (mul_le_mul_of_nonneg_left hd (abs_nonneg _))
              (by positivity)
              (mul_nonneg zero_le_two (japaneseBracket_rpow_nonneg _ _))
        _ = 4 * (japaneseBracket (charCurve T a (-1) u 0 t x) ^ gammaExp a α *
              |deriv R₀ (charCurve T a (-1) u 0 t x)|) := by ring
        _ ≤ 4 * (A₄ / 8) := mul_le_mul_of_nonneg_left hd0 (by norm_num)
        _ = A₄ / 2 := by ring
    have h0W : japaneseBracket x ^ gammaExp a α *
        |deriv S₀ (charPlus T a u 0 t x) * deriv (fun y ↦ charPlus T a u 0 t y) x| ≤ A₄ / 2 := by
      have hc := charCurve_weight_le_two_grad hT_pos ha hA₀ hA₂_pos.le hγ_nn hu_prop.1
        hu_prop.2.2.1 hu_grad hT_γ hT_δ₂ (sign := 1) (by norm_num) h0_mem ht x
      have hd := hdchar_le (sign := 1) (by norm_num) h0_mem ht x
      simp_rw [charPlus_def]
      rw [abs_mul]
      have hd0 : japaneseBracket (charCurve T a 1 u 0 t x) ^ gammaExp a α *
          |deriv S₀ (charCurve T a 1 u 0 t x)| ≤ A₄ / 8 := by
        linarith [hRS₀_deriv (charCurve T a 1 u 0 t x),
          mul_nonneg (japaneseBracket_rpow_nonneg (charCurve T a 1 u 0 t x) (gammaExp a α))
            (abs_nonneg (deriv R₀ (charCurve T a 1 u 0 t x)))]
      calc japaneseBracket x ^ gammaExp a α *
            (|deriv S₀ (charCurve T a 1 u 0 t x)| *
              |deriv (fun y ↦ charCurve T a 1 u 0 t y) x|)
          ≤ (2 * japaneseBracket (charCurve T a 1 u 0 t x) ^ gammaExp a α) *
              (|deriv S₀ (charCurve T a 1 u 0 t x)| * 2) :=
            mul_le_mul hc (mul_le_mul_of_nonneg_left hd (abs_nonneg _))
              (by positivity)
              (mul_nonneg zero_le_two (japaneseBracket_rpow_nonneg _ _))
        _ = 4 * (japaneseBracket (charCurve T a 1 u 0 t x) ^ gammaExp a α *
              |deriv S₀ (charCurve T a 1 u 0 t x)|) := by ring
        _ ≤ 4 * (A₄ / 8) := mul_le_mul_of_nonneg_left hd0 (by norm_num)
        _ = A₄ / 2 := by ring
    have hiV : japaneseBracket x ^ gammaExp a α *
        |∫ s in (0 : ℝ)..t,
          linSource1 a F u R S (fun _ ↦ 0) (fun _ ↦ 0) (s, charMinus T a u s t x) *
            deriv (fun y ↦ charMinus T a u s t y) x| ≤ 4 * C_inh * T := by
      have hpt : ∀ s ∈ Set.uIoc 0 t,
          ‖linSource1 a F u R S (fun _ ↦ 0) (fun _ ↦ 0) (s, charMinus T a u s t x) *
            deriv (fun y ↦ charMinus T a u s t y) x‖ ≤
          4 * C_inh * japaneseBracket x ^ (-gammaExp a α) := fun s hs ↦ by
        have hs_mem : s ∈ Set.Icc 0 T := hsub (Set.uIoc_subset_uIcc hs)
        have hc := charCurve_weight_le_two_grad hT_pos ha hA₀ hA₂_pos.le hγ_nn hu_prop.1
          hu_prop.2.2.1 hu_grad hT_γ hT_δ₂ (sign := -1) (by norm_num) hs_mem ht x
        have hd := hdchar_le (sign := -1) (by norm_num) hs_mem ht x
        simp_rw [charMinus_def]
        rw [Real.norm_eq_abs, abs_mul]
        have hli := (linSource_inhom_bound ha hα hαβ haαβ hA₀ hA₂_pos.le hA₃ hCF
          hu_prop.2.2.1 hu_grad
          (fun τ hτ y ↦ (hbnd_lim τ hτ y).1) (fun τ hτ y ↦ (hbnd_lim τ hτ y).2)
          hF_bnd hs_mem (charCurve T a (-1) u s t x)).1
        have hmul : japaneseBracket x ^ gammaExp a α *
            |linSource1 a F u R S (fun _ ↦ 0) (fun _ ↦ 0) (s, charCurve T a (-1) u s t x)| ≤
            2 * C_inh := by
          calc japaneseBracket x ^ gammaExp a α * _
              ≤ (2 * japaneseBracket (charCurve T a (-1) u s t x) ^ gammaExp a α) * _ := by gcongr
            _ = 2 * (japaneseBracket (charCurve T a (-1) u s t x) ^ gammaExp a α * _) := by ring
            _ ≤ 2 * C_inh := mul_le_mul_of_nonneg_left hli zero_le_two
        calc |linSource1 a F u R S (fun _ ↦ 0) (fun _ ↦ 0) (s, charCurve T a (-1) u s t x)| *
              |deriv (fun y ↦ charCurve T a (-1) u s t y) x|
            ≤ |linSource1 a F u R S (fun _ ↦ 0) (fun _ ↦ 0) (s, charCurve T a (-1) u s t x)| * 2 :=
              mul_le_mul_of_nonneg_left hd (abs_nonneg _)
          _ = 2 * ((japaneseBracket x ^ (-gammaExp a α) * japaneseBracket x ^ gammaExp a α) *
                |linSource1 a F u R S (fun _ ↦ 0) (fun _ ↦ 0)
                  (s, charCurve T a (-1) u s t x)|) := by
              rw [hjb_cancel, one_mul]; ring
          _ = 2 * (japaneseBracket x ^ gammaExp a α *
                |linSource1 a F u R S (fun _ ↦ 0) (fun _ ↦ 0)
                  (s, charCurve T a (-1) u s t x)|) *
                japaneseBracket x ^ (-gammaExp a α) := by ring
          _ ≤ 2 * (2 * C_inh) * japaneseBracket x ^ (-gammaExp a α) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul zero_le_two)
                (japaneseBracket_rpow_nonneg x _)
          _ = 4 * C_inh * japaneseBracket x ^ (-gammaExp a α) := by ring
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hint
      calc japaneseBracket x ^ gammaExp a α * |∫ s in (0 : ℝ)..t, _|
          ≤ japaneseBracket x ^ gammaExp a α *
              (4 * C_inh * japaneseBracket x ^ (-gammaExp a α) * t) :=
            mul_le_mul_of_nonneg_left hint (japaneseBracket_rpow_nonneg x _)
        _ = 4 * C_inh * t *
              (japaneseBracket x ^ (-gammaExp a α) * japaneseBracket x ^ gammaExp a α) := by ring
        _ = 4 * C_inh * t := by rw [hjb_cancel, mul_one]
        _ ≤ 4 * C_inh * T := by gcongr; exact ht.2
    have hiW : japaneseBracket x ^ gammaExp a α *
        |∫ s in (0 : ℝ)..t,
          linSource2 a F u R S (fun _ ↦ 0) (fun _ ↦ 0) (s, charPlus T a u s t x) *
            deriv (fun y ↦ charPlus T a u s t y) x| ≤ 4 * C_inh * T := by
      have hpt : ∀ s ∈ Set.uIoc 0 t,
          ‖linSource2 a F u R S (fun _ ↦ 0) (fun _ ↦ 0) (s, charPlus T a u s t x) *
            deriv (fun y ↦ charPlus T a u s t y) x‖ ≤
          4 * C_inh * japaneseBracket x ^ (-gammaExp a α) := fun s hs ↦ by
        have hs_mem : s ∈ Set.Icc 0 T := hsub (Set.uIoc_subset_uIcc hs)
        have hc := charCurve_weight_le_two_grad hT_pos ha hA₀ hA₂_pos.le hγ_nn hu_prop.1
          hu_prop.2.2.1 hu_grad hT_γ hT_δ₂ (sign := 1) (by norm_num) hs_mem ht x
        have hd := hdchar_le (sign := 1) (by norm_num) hs_mem ht x
        simp_rw [charPlus_def]
        rw [Real.norm_eq_abs, abs_mul]
        have hli := (linSource_inhom_bound ha hα hαβ haαβ hA₀ hA₂_pos.le hA₃ hCF
          hu_prop.2.2.1 hu_grad
          (fun τ hτ y ↦ (hbnd_lim τ hτ y).1) (fun τ hτ y ↦ (hbnd_lim τ hτ y).2)
          hF_bnd hs_mem (charCurve T a 1 u s t x)).2
        have hmul : japaneseBracket x ^ gammaExp a α *
            |linSource2 a F u R S (fun _ ↦ 0) (fun _ ↦ 0) (s, charCurve T a 1 u s t x)| ≤
            2 * C_inh := by
          calc japaneseBracket x ^ gammaExp a α * _
              ≤ (2 * japaneseBracket (charCurve T a 1 u s t x) ^ gammaExp a α) * _ := by gcongr
            _ = 2 * (japaneseBracket (charCurve T a 1 u s t x) ^ gammaExp a α * _) := by ring
            _ ≤ 2 * C_inh := mul_le_mul_of_nonneg_left hli zero_le_two
        calc |linSource2 a F u R S (fun _ ↦ 0) (fun _ ↦ 0) (s, charCurve T a 1 u s t x)| *
              |deriv (fun y ↦ charCurve T a 1 u s t y) x|
            ≤ |linSource2 a F u R S (fun _ ↦ 0) (fun _ ↦ 0) (s, charCurve T a 1 u s t x)| * 2 :=
              mul_le_mul_of_nonneg_left hd (abs_nonneg _)
          _ = 2 * ((japaneseBracket x ^ (-gammaExp a α) * japaneseBracket x ^ gammaExp a α) *
                |linSource2 a F u R S (fun _ ↦ 0) (fun _ ↦ 0)
                  (s, charCurve T a 1 u s t x)|) := by
              rw [hjb_cancel, one_mul]; ring
          _ = 2 * (japaneseBracket x ^ gammaExp a α *
                |linSource2 a F u R S (fun _ ↦ 0) (fun _ ↦ 0)
                  (s, charCurve T a 1 u s t x)|) *
                japaneseBracket x ^ (-gammaExp a α) := by ring
          _ ≤ 2 * (2 * C_inh) * japaneseBracket x ^ (-gammaExp a α) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul zero_le_two)
                (japaneseBracket_rpow_nonneg x _)
          _ = 4 * C_inh * japaneseBracket x ^ (-gammaExp a α) := by ring
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hint
      calc japaneseBracket x ^ gammaExp a α * |∫ s in (0 : ℝ)..t, _|
          ≤ japaneseBracket x ^ gammaExp a α *
              (4 * C_inh * japaneseBracket x ^ (-gammaExp a α) * t) :=
            mul_le_mul_of_nonneg_left hint (japaneseBracket_rpow_nonneg x _)
        _ = 4 * C_inh * t *
              (japaneseBracket x ^ (-gammaExp a α) * japaneseBracket x ^ gammaExp a α) := by ring
        _ = 4 * C_inh * t := by rw [hjb_cancel, mul_one]
        _ ≤ 4 * C_inh * T := by gcongr; exact ht.2
    refine ⟨?_, ?_⟩
    · dsimp [iterVW]; rw [psiV_def]
      calc japaneseBracket x ^ gammaExp a α * |_|
          ≤ japaneseBracket x ^ gammaExp a α *
              (|deriv R₀ (charMinus T a u 0 t x) * deriv (fun y ↦ charMinus T a u 0 t y) x| +
                |∫ s in (0 : ℝ)..t, _|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) (japaneseBracket_rpow_nonneg x _)
        _ = japaneseBracket x ^ gammaExp a α *
              |deriv R₀ (charMinus T a u 0 t x) * deriv (fun y ↦ charMinus T a u 0 t y) x| +
            japaneseBracket x ^ gammaExp a α * |∫ s in (0 : ℝ)..t, _| := by ring
        _ ≤ A₄ / 2 + 4 * C_inh * T := add_le_add h0V hiV
        _ ≤ (3 / 4 : ℝ) * A₄ := by linarith
    · dsimp [iterVW]; rw [psiW_def]
      calc japaneseBracket x ^ gammaExp a α * |_|
          ≤ japaneseBracket x ^ gammaExp a α *
              (|deriv S₀ (charPlus T a u 0 t x) * deriv (fun y ↦ charPlus T a u 0 t y) x| +
                |∫ s in (0 : ℝ)..t, _|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) (japaneseBracket_rpow_nonneg x _)
        _ = japaneseBracket x ^ gammaExp a α *
              |deriv S₀ (charPlus T a u 0 t x) * deriv (fun y ↦ charPlus T a u 0 t y) x| +
            japaneseBracket x ^ gammaExp a α * |∫ s in (0 : ℝ)..t, _| := by ring
        _ ≤ A₄ / 2 + 4 * C_inh * T := add_le_add h0W hiW
        _ ≤ (3 / 4 : ℝ) * A₄ := by linarith
  have hiter_diff : ∀ n : ℕ, ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      |(iterVW (n + 1)).1 (t, x) - (iterVW n).1 (t, x)| ≤
        ((1 / 4 : ℝ) ^ n * ((3 / 4 : ℝ) * A₄)) * japaneseBracket x ^ (-gammaExp a α) ∧
      |(iterVW (n + 1)).2 (t, x) - (iterVW n).2 (t, x)| ≤
        ((1 / 4 : ℝ) ^ n * ((3 / 4 : ℝ) * A₄)) * japaneseBracket x ^ (-gammaExp a α) := by
    intro n
    induction n with
    | zero =>
      intro t ht x
      have hjb_cancel :
          japaneseBracket x ^ gammaExp a α * japaneseBracket x ^ (-gammaExp a α) = 1 := by
        rw [← Real.rpow_add (japaneseBracket_pos x), add_neg_cancel, Real.rpow_zero]
      obtain ⟨hV1, hW1⟩ := hiter_step1 t ht x
      rw [show (iterVW 0).1 (t, x) = 0 from rfl, show (iterVW 0).2 (t, x) = 0 from rfl,
        sub_zero, sub_zero, pow_zero, one_mul]
      refine ⟨?_, ?_⟩
      · calc |(iterVW 1).1 (t, x)|
            = (japaneseBracket x ^ gammaExp a α * |(iterVW 1).1 (t, x)|) *
                japaneseBracket x ^ (-gammaExp a α) := by
              rw [mul_comm (japaneseBracket x ^ gammaExp a α), mul_assoc, hjb_cancel, mul_one]
          _ ≤ ((3 / 4 : ℝ) * A₄) * japaneseBracket x ^ (-gammaExp a α) :=
              mul_le_mul_of_nonneg_right hV1 (japaneseBracket_rpow_nonneg x _)
      · calc |(iterVW 1).2 (t, x)|
            = (japaneseBracket x ^ gammaExp a α * |(iterVW 1).2 (t, x)|) *
                japaneseBracket x ^ (-gammaExp a α) := by
              rw [mul_comm (japaneseBracket x ^ gammaExp a α), mul_assoc, hjb_cancel, mul_one]
          _ ≤ ((3 / 4 : ℝ) * A₄) * japaneseBracket x ^ (-gammaExp a α) :=
              mul_le_mul_of_nonneg_right hW1 (japaneseBracket_rpow_nonneg x _)
    | succ n ih =>
      intro t ht x
      have hM : 0 ≤ (1 / 4 : ℝ) ^ n * ((3 / 4 : ℝ) * A₄) := by positivity
      have hs := hstep_con (hiter_cont (n + 1)).1 (hiter_cont (n + 1)).2
        (hiter_cont n).1 (hiter_cont n).2 hM hM
        (fun τ hτ y ↦ (ih τ hτ y).1) (fun τ hτ y ↦ (ih τ hτ y).2) t ht x
      have hring : (1 / 8 : ℝ) *
          ((1 / 4 : ℝ) ^ n * ((3 / 4 : ℝ) * A₄) + (1 / 4 : ℝ) ^ n * ((3 / 4 : ℝ) * A₄)) =
          (1 / 4 : ℝ) ^ (n + 1) * ((3 / 4 : ℝ) * A₄) := by rw [pow_succ]; ring
      rw [hring] at hs
      exact hs
  have hiter_bnd : ∀ n : ℕ, ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      japaneseBracket x ^ gammaExp a α * |(iterVW n).1 (t, x)| ≤ A₄ ∧
      japaneseBracket x ^ gammaExp a α * |(iterVW n).2 (t, x)| ≤ A₄ := by
    intro n t ht x
    have hjb_cancel :
        japaneseBracket x ^ gammaExp a α * japaneseBracket x ^ (-gammaExp a α) = 1 := by
      rw [← Real.rpow_add (japaneseBracket_pos x), add_neg_cancel, Real.rpow_zero]
    have hsum_V : ∀ m : ℕ, |(iterVW m).1 (t, x)| ≤
        (A₄ - (1 / 4 : ℝ) ^ m * A₄) * japaneseBracket x ^ (-gammaExp a α) := by
      intro m
      induction m with
      | zero => simp [iterVW]
      | succ m ihm =>
        have hd := (hiter_diff m t ht x).1
        have htri : |(iterVW (m + 1)).1 (t, x)| ≤
            |(iterVW m).1 (t, x)| + |(iterVW (m + 1)).1 (t, x) - (iterVW m).1 (t, x)| := by
          simpa only [add_sub_cancel] using
            abs_add_le ((iterVW m).1 (t, x)) ((iterVW (m + 1)).1 (t, x) - (iterVW m).1 (t, x))
        calc |(iterVW (m + 1)).1 (t, x)|
            ≤ (A₄ - (1 / 4 : ℝ) ^ m * A₄) * japaneseBracket x ^ (-gammaExp a α) +
                ((1 / 4 : ℝ) ^ m * ((3 / 4 : ℝ) * A₄)) * japaneseBracket x ^ (-gammaExp a α) :=
              htri.trans (add_le_add ihm hd)
          _ = (A₄ - (1 / 4 : ℝ) ^ (m + 1) * A₄) * japaneseBracket x ^ (-gammaExp a α) := by
              rw [pow_succ]; ring
    have hsum_W : ∀ m : ℕ, |(iterVW m).2 (t, x)| ≤
        (A₄ - (1 / 4 : ℝ) ^ m * A₄) * japaneseBracket x ^ (-gammaExp a α) := by
      intro m
      induction m with
      | zero => simp [iterVW]
      | succ m ihm =>
        have hd := (hiter_diff m t ht x).2
        have htri : |(iterVW (m + 1)).2 (t, x)| ≤
            |(iterVW m).2 (t, x)| + |(iterVW (m + 1)).2 (t, x) - (iterVW m).2 (t, x)| := by
          simpa only [add_sub_cancel] using
            abs_add_le ((iterVW m).2 (t, x)) ((iterVW (m + 1)).2 (t, x) - (iterVW m).2 (t, x))
        calc |(iterVW (m + 1)).2 (t, x)|
            ≤ (A₄ - (1 / 4 : ℝ) ^ m * A₄) * japaneseBracket x ^ (-gammaExp a α) +
                ((1 / 4 : ℝ) ^ m * ((3 / 4 : ℝ) * A₄)) * japaneseBracket x ^ (-gammaExp a α) :=
              htri.trans (add_le_add ihm hd)
          _ = (A₄ - (1 / 4 : ℝ) ^ (m + 1) * A₄) * japaneseBracket x ^ (-gammaExp a α) := by
              rw [pow_succ]; ring
    have hleA4 : A₄ - (1 / 4 : ℝ) ^ n * A₄ ≤ A₄ := by
      have : 0 ≤ (1 / 4 : ℝ) ^ n * A₄ := by positivity
      linarith
    refine ⟨?_, ?_⟩
    · calc japaneseBracket x ^ gammaExp a α * |(iterVW n).1 (t, x)|
          ≤ japaneseBracket x ^ gammaExp a α *
              ((A₄ - (1 / 4 : ℝ) ^ n * A₄) * japaneseBracket x ^ (-gammaExp a α)) :=
            mul_le_mul_of_nonneg_left (hsum_V n) (japaneseBracket_rpow_nonneg x _)
        _ = (A₄ - (1 / 4 : ℝ) ^ n * A₄) *
              (japaneseBracket x ^ gammaExp a α * japaneseBracket x ^ (-gammaExp a α)) := by ring
        _ = A₄ - (1 / 4 : ℝ) ^ n * A₄ := by rw [hjb_cancel, mul_one]
        _ ≤ A₄ := hleA4
    · calc japaneseBracket x ^ gammaExp a α * |(iterVW n).2 (t, x)|
          ≤ japaneseBracket x ^ gammaExp a α *
              ((A₄ - (1 / 4 : ℝ) ^ n * A₄) * japaneseBracket x ^ (-gammaExp a α)) :=
            mul_le_mul_of_nonneg_left (hsum_W n) (japaneseBracket_rpow_nonneg x _)
        _ = (A₄ - (1 / 4 : ℝ) ^ n * A₄) *
              (japaneseBracket x ^ gammaExp a α * japaneseBracket x ^ (-gammaExp a α)) := by ring
        _ = A₄ - (1 / 4 : ℝ) ^ n * A₄ := by rw [hjb_cancel, mul_one]
        _ ≤ A₄ := hleA4
  -- Telescoping geometric tail and uniform convergence of `iterVW n` on `[0, T] × ℝ`
  have hgeom : ∀ (n m : ℕ) {t : ℝ}, t ∈ Set.Icc 0 T → ∀ x : ℝ,
      |(iterVW (n + m)).1 (t, x) - (iterVW n).1 (t, x)| ≤
        ((1 - (1 / 4 : ℝ) ^ m) * (1 / 4 : ℝ) ^ n * A₄) * japaneseBracket x ^ (-gammaExp a α) ∧
      |(iterVW (n + m)).2 (t, x) - (iterVW n).2 (t, x)| ≤
        ((1 - (1 / 4 : ℝ) ^ m) * (1 / 4 : ℝ) ^ n * A₄) * japaneseBracket x ^ (-gammaExp a α) := by
    intro n m
    induction m with
    | zero => intro t _ x; simp
    | succ m ihm =>
      intro t ht x
      obtain ⟨hV_ih, hW_ih⟩ := ihm ht x
      obtain ⟨hV_st, hW_st⟩ := hiter_diff (n + m) t ht x
      have halg : (1 / 4 : ℝ) ^ (n + m) * ((3 / 4 : ℝ) * A₄) +
          (1 - (1 / 4 : ℝ) ^ m) * (1 / 4 : ℝ) ^ n * A₄ =
          (1 - (1 / 4 : ℝ) ^ (m + 1)) * (1 / 4 : ℝ) ^ n * A₄ := by
        rw [pow_add, pow_succ]; ring
      have htri (a₁ a₂ a₃ : ℝ) : |a₁ - a₃| ≤ |a₁ - a₂| + |a₂ - a₃| := by
        simpa only [sub_add_sub_cancel] using abs_add_le (a₁ - a₂) (a₂ - a₃)
      have hjb_nn := japaneseBracket_rpow_nonneg x (-gammaExp a α)
      refine ⟨?_, ?_⟩
      · rw [Nat.add_succ]
        refine (htri _ _ _).trans ((add_le_add hV_st hV_ih).trans_eq ?_)
        rw [← add_mul, halg]
      · rw [Nat.add_succ]
        refine (htri _ _ _).trans ((add_le_add hW_st hW_ih).trans_eq ?_)
        rw [← add_mul, halg]
  have htail : ∀ (n m : ℕ), n ≤ m → ∀ {t : ℝ}, t ∈ Set.Icc 0 T → ∀ x : ℝ,
      |(iterVW m).1 (t, x) - (iterVW n).1 (t, x)| ≤
        ((1 / 4 : ℝ) ^ n * A₄) * japaneseBracket x ^ (-gammaExp a α) ∧
      |(iterVW m).2 (t, x) - (iterVW n).2 (t, x)| ≤
        ((1 / 4 : ℝ) ^ n * A₄) * japaneseBracket x ^ (-gammaExp a α) := by
    intro n m hnm t ht x
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    obtain ⟨h1, h2⟩ := hgeom n k ht x
    have hle : (1 - (1 / 4 : ℝ) ^ k) * (1 / 4 : ℝ) ^ n * A₄ ≤ (1 / 4 : ℝ) ^ n * A₄ := by
      have hnn : 0 ≤ (1 / 4 : ℝ) ^ k * (1 / 4 : ℝ) ^ n * A₄ := by positivity
      linarith
    have hjb_nn := japaneseBracket_rpow_nonneg x (-gammaExp a α)
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right hle hjb_nn),
      h2.trans (mul_le_mul_of_nonneg_right hle hjb_nn)⟩
  have hex_eps : ∀ ε > 0, ∃ N : ℕ, (1 / 4 : ℝ) ^ N * A₄ < ε := by
    intro ε hε
    have ht0 : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n * A₄) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ))
        (by norm_num) (by norm_num)).mul_const A₄
    exact ((tendsto_order.mp ht0).2 ε hε).exists
  have hcauchy_pt : ∀ {t : ℝ}, t ∈ Set.Icc 0 T → ∀ x : ℝ,
      CauchySeq (fun n ↦ (iterVW n).1 (t, x)) ∧ CauchySeq (fun n ↦ (iterVW n).2 (t, x)) := by
    intro t ht x
    have hjb : japaneseBracket x ^ (-gammaExp a α) ≤ 1 :=
      japaneseBracket_rpow_neg_le_one x hγ_nn
    refine ⟨Metric.cauchySeq_iff.mpr ?_, Metric.cauchySeq_iff.mpr ?_⟩
    · intro ε hε
      obtain ⟨N, hN⟩ := hex_eps ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [Real.dist_eq]
      rcases le_total n m with hnm | hmn
      · have h1 : (1 / 4 : ℝ) ^ n * A₄ ≤ (1 / 4 : ℝ) ^ N * A₄ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) hA₄.le
        exact ((htail n m hnm ht x).1).trans_lt
          ((mul_le_of_le_one_right (by positivity) hjb).trans_lt (h1.trans_lt hN))
      · rw [abs_sub_comm]
        have h1 : (1 / 4 : ℝ) ^ m * A₄ ≤ (1 / 4 : ℝ) ^ N * A₄ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm) hA₄.le
        exact ((htail m n hmn ht x).1).trans_lt
          ((mul_le_of_le_one_right (by positivity) hjb).trans_lt (h1.trans_lt hN))
    · intro ε hε
      obtain ⟨N, hN⟩ := hex_eps ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [Real.dist_eq]
      rcases le_total n m with hnm | hmn
      · have h1 : (1 / 4 : ℝ) ^ n * A₄ ≤ (1 / 4 : ℝ) ^ N * A₄ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) hA₄.le
        exact ((htail n m hnm ht x).2).trans_lt
          ((mul_le_of_le_one_right (by positivity) hjb).trans_lt (h1.trans_lt hN))
      · rw [abs_sub_comm]
        have h1 : (1 / 4 : ℝ) ^ m * A₄ ≤ (1 / 4 : ℝ) ^ N * A₄ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm) hA₄.le
        exact ((htail m n hmn ht x).2).trans_lt
          ((mul_le_of_le_one_right (by positivity) hjb).trans_lt (h1.trans_lt hN))
  let V : ℝ × ℝ → ℝ := fun p ↦ limUnder atTop (fun n ↦ (iterVW n).1 p)
  let W : ℝ × ℝ → ℝ := fun p ↦ limUnder atTop (fun n ↦ (iterVW n).2 p)
  have hrate_VW : ∀ n : ℕ, ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      |(iterVW n).1 (t, x) - V (t, x)| ≤
        ((1 / 4 : ℝ) ^ n * A₄) * japaneseBracket x ^ (-gammaExp a α) ∧
      |(iterVW n).2 (t, x) - W (t, x)| ≤
        ((1 / 4 : ℝ) ^ n * A₄) * japaneseBracket x ^ (-gammaExp a α) := by
    intro n t ht x
    have htV : Tendsto (fun m ↦ (iterVW m).1 (t, x)) atTop (𝓝 (V (t, x))) :=
      (hcauchy_pt ht x).1.tendsto_limUnder
    have htW : Tendsto (fun m ↦ (iterVW m).2 (t, x)) atTop (𝓝 (W (t, x))) :=
      (hcauchy_pt ht x).2.tendsto_limUnder
    refine ⟨?_, ?_⟩
    · have h_ev : ∀ᶠ m in atTop, |(iterVW n).1 (t, x) - (iterVW m).1 (t, x)| ≤
          ((1 / 4 : ℝ) ^ n * A₄) * japaneseBracket x ^ (-gammaExp a α) :=
        Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ by
          rw [abs_sub_comm]; exact (htail n m hm ht x).1⟩
      exact le_of_tendsto ((continuous_const.sub continuous_id).abs.tendsto _ |>.comp htV) h_ev
    · have h_ev : ∀ᶠ m in atTop, |(iterVW n).2 (t, x) - (iterVW m).2 (t, x)| ≤
          ((1 / 4 : ℝ) ^ n * A₄) * japaneseBracket x ^ (-gammaExp a α) :=
        Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ by
          rw [abs_sub_comm]; exact (htail n m hm ht x).2⟩
      exact le_of_tendsto ((continuous_const.sub continuous_id).abs.tendsto _ |>.comp htW) h_ev
  have htend_V : TendstoUniformlyOn (fun n ↦ (iterVW n).1) V atTop (Set.Icc 0 T ×ˢ Set.univ) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hex_eps ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn p hp ↦ ?_⟩
    have hjb : japaneseBracket p.2 ^ (-gammaExp a α) ≤ 1 :=
      japaneseBracket_rpow_neg_le_one p.2 hγ_nn
    have h1 : (1 / 4 : ℝ) ^ n * A₄ ≤ (1 / 4 : ℝ) ^ N * A₄ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) hA₄.le
    rw [Real.dist_eq, abs_sub_comm]
    exact ((hrate_VW n p.1 hp.1 p.2).1).trans_lt
      ((mul_le_of_le_one_right (by positivity) hjb).trans_lt (h1.trans_lt hN))
  have htend_W : TendstoUniformlyOn (fun n ↦ (iterVW n).2) W atTop (Set.Icc 0 T ×ˢ Set.univ) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hex_eps ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn p hp ↦ ?_⟩
    have hjb : japaneseBracket p.2 ^ (-gammaExp a α) ≤ 1 :=
      japaneseBracket_rpow_neg_le_one p.2 hγ_nn
    have h1 : (1 / 4 : ℝ) ^ n * A₄ ≤ (1 / 4 : ℝ) ^ N * A₄ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) hA₄.le
    rw [Real.dist_eq, abs_sub_comm]
    exact ((hrate_VW n p.1 hp.1 p.2).2).trans_lt
      ((mul_le_of_le_one_right (by positivity) hjb).trans_lt (h1.trans_lt hN))
  have hV_c : ContinuousOn V (Set.Icc 0 T ×ˢ Set.univ) :=
    htend_V.continuousOn (Frequently.of_forall fun n ↦ (hiter_cont n).1)
  have hW_c : ContinuousOn W (Set.Icc 0 T ×ˢ Set.univ) :=
    htend_W.continuousOn (Frequently.of_forall fun n ↦ (hiter_cont n).2)
  have hVW_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      japaneseBracket x ^ gammaExp a α * |V (t, x)| ≤ A₄ ∧
      japaneseBracket x ^ gammaExp a α * |W (t, x)| ≤ A₄ := by
    intro t ht x
    have hp : (t, x) ∈ Set.Icc 0 T ×ˢ Set.univ := ⟨ht, mem_univ _⟩
    have htV := htend_V.tendsto_at hp
    have htW := htend_W.tendsto_at hp
    refine ⟨?_, ?_⟩
    · exact le_of_tendsto_of_tendsto'
        ((continuous_const.mul continuous_abs).tendsto _ |>.comp htV) tendsto_const_nhds
        fun n ↦ (hiter_bnd n t ht x).1
    · exact le_of_tendsto_of_tendsto'
        ((continuous_const.mul continuous_abs).tendsto _ |>.comp htW) tendsto_const_nhds
        fun n ↦ (hiter_bnd n t ht x).2
  refine ⟨V, W, hV_c, hW_c, hVW_bnd, fun t ht x ↦ ?_⟩
  have hp : (t, x) ∈ Set.Icc 0 T ×ˢ Set.univ := ⟨ht, mem_univ _⟩
  have hM (n : ℕ) : 0 ≤ (1 / 4 : ℝ) ^ n * A₄ := by positivity
  have hV_lim1 := (htend_V.tendsto_at hp).comp (tendsto_add_atTop_nat 1)
  have hW_lim1 := (htend_W.tendsto_at hp).comp (tendsto_add_atTop_nat 1)
  have hV_lim2 : Tendsto (fun n : ℕ ↦ (iterVW (n + 1)).1 (t, x)) atTop
      (𝓝 (psiV T a F R₀ u R S V W (t, x))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hjb : japaneseBracket x ^ (-gammaExp a α) ≤ 1 :=
      japaneseBracket_rpow_neg_le_one x hγ_nn
    have ht0 : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ n * A₄)) atTop (𝓝 0) := by
      simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ))
        (by norm_num) (by norm_num)).mul_const A₄).const_mul (1 / 4 : ℝ))
    obtain ⟨N, hN⟩ := ((tendsto_order.mp ht0).2 ε hε).exists
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have hs := (hstep_con (hiter_cont n).1 (hiter_cont n).2 hV_c hW_c (hM n) (hM n)
      (fun τ hτ y ↦ (hrate_VW n τ hτ y).1) (fun τ hτ y ↦ (hrate_VW n τ hτ y).2) t ht x).1
    have hpow : (1 / 4 : ℝ) ^ n ≤ (1 / 4 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    have hmono : (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ n * A₄) ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ N * A₄) := by
      gcongr
    have h1 : |psiV T a F R₀ u R S (iterVW n).1 (iterVW n).2 (t, x) -
        psiV T a F R₀ u R S V W (t, x)| ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ n * A₄) := by
      calc _ ≤ ((1 / 8 : ℝ) * ((1 / 4 : ℝ) ^ n * A₄ + (1 / 4 : ℝ) ^ n * A₄)) *
                japaneseBracket x ^ (-gammaExp a α) := hs
        _ = ((1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ n * A₄)) * japaneseBracket x ^ (-gammaExp a α) := by ring
        _ ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ n * A₄) := mul_le_of_le_one_right (by positivity) hjb
    exact h1.trans_lt (hmono.trans_lt hN)
  have hW_lim2 : Tendsto (fun n : ℕ ↦ (iterVW (n + 1)).2 (t, x)) atTop
      (𝓝 (psiW T a F S₀ u R S V W (t, x))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hjb : japaneseBracket x ^ (-gammaExp a α) ≤ 1 :=
      japaneseBracket_rpow_neg_le_one x hγ_nn
    have ht0 : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ n * A₄)) atTop (𝓝 0) := by
      simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ))
        (by norm_num) (by norm_num)).mul_const A₄).const_mul (1 / 4 : ℝ))
    obtain ⟨N, hN⟩ := ((tendsto_order.mp ht0).2 ε hε).exists
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have hs := (hstep_con (hiter_cont n).1 (hiter_cont n).2 hV_c hW_c (hM n) (hM n)
      (fun τ hτ y ↦ (hrate_VW n τ hτ y).1) (fun τ hτ y ↦ (hrate_VW n τ hτ y).2) t ht x).2
    have hpow : (1 / 4 : ℝ) ^ n ≤ (1 / 4 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    have hmono : (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ n * A₄) ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ N * A₄) := by
      gcongr
    have h1 : |psiW T a F S₀ u R S (iterVW n).1 (iterVW n).2 (t, x) -
        psiW T a F S₀ u R S V W (t, x)| ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ n * A₄) := by
      calc _ ≤ ((1 / 8 : ℝ) * ((1 / 4 : ℝ) ^ n * A₄ + (1 / 4 : ℝ) ^ n * A₄)) *
                japaneseBracket x ^ (-gammaExp a α) := hs
        _ = ((1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ n * A₄)) * japaneseBracket x ^ (-gammaExp a α) := by ring
        _ ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ n * A₄) := mul_le_of_le_one_right (by positivity) hjb
    exact h1.trans_lt (hmono.trans_lt hN)
  exact ⟨tendsto_nhds_unique hV_lim1 hV_lim2, tendsto_nhds_unique hW_lim1 hW_lim2⟩

end LinearizedSpatialSystem

end Papers.arxiv_2203_08100
