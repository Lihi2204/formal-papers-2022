module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iasson Karafyllis, Dionysis Theodosis,
   Markos Papageorgiou, "Constructing Artificial Traffic Fluids by Designing Cruise
   Controllers", arXiv:2203.02788 (v1), https://arxiv.org/abs/2203.02788. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2203_02788.MacroscopicLine

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Interval.Set.UnorderedInterval

/-!
# Exact Macroscopic Interpolation Identities (`arXiv:2203.02788`)

Formalizes the exact chain-rule and Fundamental-Theorem-of-Calculus integral remainder identities
for smooth macroscopic density and speed profiles interpolating solutions of the one-dimensional
longitudinal PRCC and NCC microscopic ODE systems, together with the repaired auxiliary viscosity
function $\varphi(s) = s K(s)$ and a genuine admissible counterexample refuting the literal formula
$\varphi(s) := K(s)$ in the Appendix of `arXiv:2203.02788v1`, all under standard Lean axioms.

## Main declarations

In `namespace Papers.arxiv_2203_02788`:
* `interp_density_mem_Ioo`, `interp_density_time_deriv_gap`, `interp_density_chain_rule`,
  `interp_continuity_integral_identity`: density range $(0, m/L)$, time-derivative formula, chain
  rule, and exact double-integral continuity identity.
* `interp_prcc_convective_identity`, `interp_ncc_convective_identity`: convective speed identities
  along vehicle trajectories for PRCC and NCC.
* `interp_spacing_diff_identity`, `interp_pressure_diff_identity`, `viscAuxPhi`, `viscAuxTheta`,
  `interp_viscosity_diff_identity`, `interp_ncc_force_identity`: exact integral-remainder formulas
  for spacing, pressure, viscosity, and NCC interaction force differences.
* `erratum_A_14_counterexample`: genuine admissible counterexample refuting $\varphi(s) := K(s)$.

## Source correspondence

From `2-D_ACC_SCL.tex` (`arXiv:2203.02788v1`, 2022), Appendix:
* `\eqref{A.6}`–`\eqref{A.17}` and `\eqref{A.29}`–`\eqref{A.30}`: `interp_density_mem_Ioo`,
  `interp_density_time_deriv_gap`, `interp_density_chain_rule`,
  `interp_continuity_integral_identity`, `interp_prcc_convective_identity`,
  `interp_spacing_diff_identity`, `interp_pressure_diff_identity`, `viscAuxPhi`, `viscAuxTheta`,
  `interp_viscosity_diff_identity`, `interp_ncc_convective_identity`, `interp_ncc_force_identity`.

## Formalization Notes

* Appendix `\eqref{A.14}` and line 1165 of `\eqref{A.17}` (and line 1247 of `\eqref{A.30}`):
  `arXiv:2203.02788v1` writes $\varphi(s) := K(s)$ in `\eqref{A.14}` and $\varphi'(r)$ inside the
  double integral $\int_{n s_{i+1}}^{n s_i} \int_{n s_i}^l \cdots \, dr \, dl$. Factoring
  $n^2 K(n s_i) s_i - n^2 K(n s_{i+1}) s_{i+1} = n (\varphi(n s_i) - \varphi(n s_{i+1}))$ and
  matching `\eqref{A.21}` with `\eqref{GrindEQ__4_4_}` via $\mu(\rho) = m \varphi(m / \rho)$
  requires $\varphi(s) := s K(s)$ (`viscAuxPhi`) and $\varphi''(r)$ in the double integral.
-/

public section

noncomputable section

namespace Papers.arxiv_2203_02788

open Filter MeasureTheory Set Topology

/-! ### 1. Chain-Rule and Fundamental-Theorem-of-Calculus Remainder Helpers -/

section CalculusHelpers

private lemma hasDerivAt_comp_time_space {u : ℝ → ℝ → ℝ} {ξ : ℝ → ℝ} {t ξ' : ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry u) (t, ξ t)) (hξ : HasDerivAt ξ ξ' t) :
    HasDerivAt (fun τ ↦ u τ (ξ τ))
      (deriv (fun τ ↦ u τ (ξ t)) t + deriv (u t) (ξ t) * ξ') t := by
  let L := fderiv ℝ (Function.uncurry u) (t, ξ t)
  have hL1 : HasDerivAt (fun τ ↦ u τ (ξ t)) (L (1, 0)) t :=
    HasFDerivAt.comp_hasDerivAt (l := Function.uncurry u) t hu.hasFDerivAt
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (ξ t)))
  have hL2 : HasDerivAt (u t) (L (0, 1)) (ξ t) :=
    HasFDerivAt.comp_hasDerivAt (l := Function.uncurry u) (ξ t) hu.hasFDerivAt
      ((hasDerivAt_const (ξ t) t).prodMk (hasDerivAt_id' (ξ t)))
  have hcomp : HasDerivAt (fun τ ↦ u τ (ξ τ)) (L (1, ξ')) t :=
    HasFDerivAt.comp_hasDerivAt (l := Function.uncurry u) t hu.hasFDerivAt
      ((hasDerivAt_id' t).prodMk hξ)
  have hsplit : ((1 : ℝ), ξ') = (1, 0) + ξ' • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hlin : L (1, ξ') = L (1, 0) + L (0, 1) * ξ' := by
    rw [hsplit, L.map_add, L.map_smul, smul_eq_mul, mul_comm]
  exact hcomp.congr_deriv (by rw [hlin, hL1.deriv, hL2.deriv])

private lemma ftc_sub {ψ : ℝ → ℝ} {a b : ℝ} (h : ∀ x ∈ uIcc a b, ContDiffAt ℝ 1 ψ x) :
    ∫ x in a..b, deriv ψ x = ψ b - ψ a :=
  intervalIntegral.integral_deriv_eq_sub' ψ rfl
    (fun x hx ↦ (h x hx).differentiableAt (by norm_num))
    (fun x hx ↦ ((h x hx).derivWithin (m := 0) (by norm_num)).continuousAt.continuousWithinAt)

private lemma taylor2_sub {ψ : ℝ → ℝ} {a b : ℝ} (h : ∀ x ∈ uIcc a b, ContDiffAt ℝ 2 ψ x) :
    ψ b - ψ a = deriv ψ a * (b - a) + ∫ l in a..b, ∫ r in a..l, deriv (deriv ψ) r := by
  have h1 : ∀ x ∈ uIcc a b, ContDiffAt ℝ 1 ψ x := fun x hx ↦ (h x hx).of_le (by norm_num)
  have hd1 : ∀ x ∈ uIcc a b, ContDiffAt ℝ 1 (deriv ψ) x :=
    fun x hx ↦ (h x hx).derivWithin (m := 1) (by norm_num)
  have hinner : ∀ l ∈ uIcc a b, ∫ r in a..l, deriv (deriv ψ) r = deriv ψ l - deriv ψ a :=
    fun l hl ↦ ftc_sub fun r hr ↦ hd1 r (Set.uIcc_subset_uIcc_left hl hr)
  have hcont : ContinuousOn (deriv ψ) (uIcc a b) :=
    fun x hx ↦ (hd1 x hx).continuousAt.continuousWithinAt
  rw [intervalIntegral.integral_congr hinner,
    intervalIntegral.integral_sub hcont.intervalIntegrable intervalIntegrable_const,
    ftc_sub h1, intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma taylor2_sub_rev {ψ : ℝ → ℝ} {a b : ℝ} (h : ∀ x ∈ uIcc a b, ContDiffAt ℝ 2 ψ x) :
    ψ a - ψ b = deriv ψ a * (a - b) + ∫ l in b..a, ∫ r in a..l, deriv (deriv ψ) r := by
  have := taylor2_sub h; rw [intervalIntegral.integral_symm a b]; linarith

private lemma taylor3_sub {ψ : ℝ → ℝ} {a b : ℝ} (h : ∀ x ∈ uIcc a b, ContDiffAt ℝ 3 ψ x) :
    ψ b - ψ a = deriv ψ a * (b - a) + (1 / 2) * deriv (deriv ψ) a * (b - a) ^ 2 +
      ∫ l in a..b, ∫ r in a..l, ∫ ξ in a..r, deriv (deriv (deriv ψ)) ξ := by
  have h1 : ∀ x ∈ uIcc a b, ContDiffAt ℝ 1 ψ x := fun x hx ↦ (h x hx).of_le (by norm_num)
  have hd2 : ∀ x ∈ uIcc a b, ContDiffAt ℝ 2 (deriv ψ) x :=
    fun x hx ↦ (h x hx).derivWithin (m := 2) (by norm_num)
  have hinner : ∀ l ∈ uIcc a b, ∫ r in a..l, ∫ ξ in a..r, deriv (deriv (deriv ψ)) ξ =
      (deriv ψ l - deriv ψ a) - deriv (deriv ψ) a * (l - a) := fun l hl ↦ by
    have := taylor2_sub (ψ := deriv ψ) fun r hr ↦ hd2 r (Set.uIcc_subset_uIcc_left hl hr)
    linarith
  have hcont0 : ContinuousOn (deriv ψ) (uIcc a b) :=
    fun x hx ↦ (hd2 x hx).continuousAt.continuousWithinAt
  have hcont1 : ContinuousOn (fun l ↦ deriv ψ l - deriv ψ a) (uIcc a b) :=
    hcont0.sub continuousOn_const
  have hcont2 : ContinuousOn (fun l ↦ deriv (deriv ψ) a * (l - a)) (uIcc a b) :=
    continuousOn_const.mul (continuousOn_id.sub continuousOn_const)
  have hquad : ∫ l in a..b, deriv (deriv ψ) a * (l - a) =
      deriv (deriv ψ) a * ((1 / 2) * (b - a) ^ 2) := by
    have hd : ∀ l ∈ uIcc a b, HasDerivAt (fun x ↦ deriv (deriv ψ) a * ((1 / 2) * (x - a) ^ 2))
        (deriv (deriv ψ) a * (l - a)) l := fun l _ ↦
      (((((hasDerivAt_id' l).sub_const a).pow 2).const_mul (1 / 2)).const_mul
        (deriv (deriv ψ) a)).congr_deriv (by push_cast; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont2.intervalIntegrable]; ring
  rw [intervalIntegral.integral_congr hinner,
    intervalIntegral.integral_sub hcont1.intervalIntegrable hcont2.intervalIntegrable,
    intervalIntegral.integral_sub hcont0.intervalIntegrable intervalIntegrable_const,
    ftc_sub h1, intervalIntegral.integral_const, smul_eq_mul, hquad]; ring

end CalculusHelpers

/-! ### 2. Exact Interpolating-Profile Identities -/

section InterpolatingIdentities

/-- Under `ρ t (x t i) = m / (n * s_i(t))` on `lineDomain n L vMax` with `0 < m` and `0 < L`,
the interpolated density strictly lies in `(0, m / L)`. -/
theorem interp_density_mem_Ioo {n : ℕ} {m L vMax t : ℝ} (hm : 0 < m) (hL : 0 < L)
    {x v_vec : ℝ → Fin n → ℝ} {ρ : ℝ → ℝ → ℝ} (hdom : (x t, v_vec t) ∈ lineDomain n L vMax)
    (i : Fin n) (hi : 0 < i.val)
    (hρ_eq : ρ t (x t i) = m / ((n : ℝ) * interSpacing (x t) i hi)) :
    ρ t (x t i) ∈ Ioo 0 (m / L) := by
  have hns : L < (n : ℝ) * interSpacing (x t) i hi := (mem_lineDomain_iff.mp hdom).2 i hi
  rw [hρ_eq]; exact ⟨div_pos hm (hL.trans hns), div_lt_div_of_pos_left hm hL hns⟩

/-- Time derivative of `τ ↦ ρ τ (x τ i)` computed from `ρ τ (x τ i) = m / (n * s_i(τ))` and
`\dot{x}_k = v_k`. -/
theorem interp_density_time_deriv_gap {n : ℕ} {m L vMax t : ℝ} (hL : 0 ≤ L)
    {x v_vec : ℝ → Fin n → ℝ} {ρ : ℝ → ℝ → ℝ} (ht : 0 < t)
    (hdom : (x t, v_vec t) ∈ lineDomain n L vMax) (i : Fin n) (hi : 0 < i.val)
    (hx_prev : HasDerivAt (fun τ ↦ x τ ⟨i.val - 1, by have := i.isLt; omega⟩)
      (v_vec t ⟨i.val - 1, by have := i.isLt; omega⟩) t)
    (hx_cur : HasDerivAt (fun τ ↦ x τ i) (v_vec t i) t)
    (hρ_interp : ∀ τ > 0, ρ τ (x τ i) = m / ((n : ℝ) * interSpacing (x τ) i hi)) :
    HasDerivAt (fun τ ↦ ρ τ (x τ i))
      (-ρ t (x t i) * (v_vec t ⟨i.val - 1, by have := i.isLt; omega⟩ - v_vec t i) /
        interSpacing (x t) i hi) t := by
  have hs_pos : 0 < interSpacing (x t) i hi := interSpacing_pos_of_mem_lineDomain hL hdom i hi
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_trans hi i.isLt)
  have hs_der : HasDerivAt (fun τ ↦ (n : ℝ) * interSpacing (x τ) i hi)
      ((n : ℝ) * (v_vec t ⟨i.val - 1, by have := i.isLt; omega⟩ - v_vec t i)) t := by
    simp only [interSpacing_apply]; exact (hx_prev.sub hx_cur).const_mul (n : ℝ)
  have hquot := (hasDerivAt_const t m).div hs_der (mul_pos hn_pos hs_pos).ne'
  have hev : (fun τ ↦ ρ τ (x τ i)) =ᶠ[𝓝 t] fun τ ↦ m / ((n : ℝ) * interSpacing (x τ) i hi) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) fun τ hτ ↦ hρ_interp τ hτ
  refine (hquot.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hρ_interp t ht]; field_simp [hs_pos.ne', hn_pos.ne']; ring

/-- Chain-rule identity along vehicle trajectories. -/
theorem interp_density_chain_rule {n : ℕ} {t : ℝ} {x v_vec : ℝ → Fin n → ℝ} {ρ v : ℝ → ℝ → ℝ}
    (i : Fin n) (hρ_diff : DifferentiableAt ℝ (Function.uncurry ρ) (t, x t i))
    (hx_der : HasDerivAt (fun τ ↦ x τ i) (v_vec t i) t) (hv_eq : v t (x t i) = v_vec t i) :
    HasDerivAt (fun τ ↦ ρ τ (x τ i))
      (deriv (fun τ ↦ ρ τ (x t i)) t + deriv (ρ t) (x t i) * v t (x t i)) t := by
  rw [hv_eq]; exact hasDerivAt_comp_time_space hρ_diff hx_der

/-- Exact interpolating continuity identity with double-integral Taylor remainder. -/
theorem interp_continuity_integral_identity {n : ℕ} {m L vMax t : ℝ} (hL : 0 ≤ L)
    {x v_vec : ℝ → Fin n → ℝ} {ρ v : ℝ → ℝ → ℝ} {U : Set ℝ} (ht : 0 < t)
    (hdom : (x t, v_vec t) ∈ lineDomain n L vMax) (i : Fin n) (hi : 0 < i.val)
    (hx_prev : HasDerivAt (fun τ ↦ x τ ⟨i.val - 1, by have := i.isLt; omega⟩)
      (v_vec t ⟨i.val - 1, by have := i.isLt; omega⟩) t)
    (hx_cur : HasDerivAt (fun τ ↦ x τ i) (v_vec t i) t)
    (hρ_diff : DifferentiableAt ℝ (Function.uncurry ρ) (t, x t i))
    (hρ_interp : ∀ τ > 0, ρ τ (x τ i) = m / ((n : ℝ) * interSpacing (x τ) i hi))
    (hv_prev : v t (x t ⟨i.val - 1, by have := i.isLt; omega⟩) =
      v_vec t ⟨i.val - 1, by have := i.isLt; omega⟩)
    (hv_cur : v t (x t i) = v_vec t i)
    (hU : IsOpen U) (hsub : uIcc (x t i) (x t i + interSpacing (x t) i hi) ⊆ U)
    (hv_reg : ContDiffOn ℝ 2 (v t) U) :
    deriv (fun τ ↦ ρ τ (x t i)) t + deriv (ρ t) (x t i) * v t (x t i) =
      -ρ t (x t i) * (v t (x t ⟨i.val - 1, by have := i.isLt; omega⟩) - v t (x t i)) /
        interSpacing (x t) i hi ∧
    -ρ t (x t i) * (v t (x t ⟨i.val - 1, by have := i.isLt; omega⟩) - v t (x t i)) /
        interSpacing (x t) i hi =
      -ρ t (x t i) * (deriv (v t) (x t i) + (1 / interSpacing (x t) i hi) *
        ∫ l in (x t i)..(x t i + interSpacing (x t) i hi),
          ∫ r in (x t i)..l, deriv (deriv (v t)) r) := by
  have heq_raw := (interp_density_chain_rule i hρ_diff hx_cur hv_cur).unique
    (interp_density_time_deriv_gap hL ht hdom i hi hx_prev hx_cur hρ_interp)
  rw [← hv_prev, ← hv_cur] at heq_raw; refine ⟨heq_raw, ?_⟩
  set s := interSpacing (x t) i hi
  have hs_pos : 0 < s := interSpacing_pos_of_mem_lineDomain hL hdom i hi
  have hx_add : x t i + s = x t ⟨i.val - 1, by have := i.isLt; omega⟩ := by simp [s]
  have htay := taylor2_sub (ψ := v t) (a := x t i) (b := x t i + s) fun r hr ↦
    hv_reg.contDiffAt (hU.mem_nhds (hsub hr))
  rw [← hx_add, htay, add_sub_cancel_left]; field_simp [hs_pos.ne']

/-- Convective speed identity along interior vehicle trajectories for the 1D PRCC model. -/
theorem interp_prcc_convective_identity {n : ℕ} {L vMax vStar t : ℝ} {Φ K f g : ℝ → ℝ}
    {x v_vec : ℝ → Fin n → ℝ} {v : ℝ → ℝ → ℝ}
    (hsol : IsMicroLinePRCCSol L vMax vStar Φ K f g x v_vec) (ht : 0 < t)
    (i : Fin n) (hL : 0 < i.val) (hR : i.val + 1 < n)
    (hv_diff : DifferentiableAt ℝ (Function.uncurry v) (t, x t i))
    (hv_interp : ∀ τ > 0, v τ (x τ i) = v_vec τ i) :
    macroQ vMax vStar (v t (x t i)) * deriv (fun τ ↦ v τ (x t i)) t +
      macroQ vMax vStar (v t (x t i)) * v t (x t i) * deriv (v t) (x t i) =
      -f (v t (x t i) - vStar) +
        (n : ℝ) * deriv Φ ((n : ℝ) * interSpacing (x t) i hL) -
        (n : ℝ) * deriv Φ ((n : ℝ) *
          interSpacing (x t) ⟨i.val + 1, hR⟩ (Nat.zero_lt_succ i.val)) +
        (n : ℝ) ^ 2 * K ((n : ℝ) * interSpacing (x t) i hL) *
          (g (v_vec t ⟨i.val - 1, by have := i.isLt; omega⟩) - g (v_vec t i)) +
        (n : ℝ) ^ 2 * K ((n : ℝ) *
          interSpacing (x t) ⟨i.val + 1, hR⟩ (Nat.zero_lt_succ i.val)) *
          (g (v_vec t ⟨i.val + 1, hR⟩) - g (v_vec t i)) := by
  have hsol' := isMicroLinePRCCSol_iff L vMax vStar Φ K f g x v_vec |>.mp hsol
  have hchain := hasDerivAt_comp_time_space hv_diff (hsol'.2.1 t ht i)
  have hev : (fun τ ↦ v_vec τ i) =ᶠ[𝓝 t] fun τ ↦ v τ (x τ i) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) fun τ hτ ↦ (hv_interp τ hτ).symm
  have hder_eq := (hchain.congr_of_eventuallyEq hev).deriv
  rw [hv_interp t ht]
  calc macroQ vMax vStar (v_vec t i) * deriv (fun τ ↦ v τ (x t i)) t +
        macroQ vMax vStar (v_vec t i) * v_vec t i * deriv (v t) (x t i)
      = macroQ vMax vStar (v_vec t i) * deriv (fun τ ↦ v_vec τ i) t := by rw [hder_eq]; ring
    _ = -f (v_vec t i - vStar) + microLineForce Φ K g (x t) (v_vec t) i := (hsol'.2.2 t ht i).2
    _ = _ := by rw [microLineForce_interior Φ K g (x t) (v_vec t) i hL hR]; ring

/-- Convective speed identity along vehicle trajectories for the 1D NCC model. -/
theorem interp_ncc_convective_identity {n : ℕ} {L vMax vStar γ t : ℝ} {Φ K r g : ℝ → ℝ}
    {x v_vec : ℝ → Fin n → ℝ} {v : ℝ → ℝ → ℝ}
    (hsol : IsMicroLineNCCSol L vMax vStar γ Φ K r g x v_vec) (ht : 0 < t)
    (i : Fin n) (hv_diff : DifferentiableAt ℝ (Function.uncurry v) (t, x t i))
    (hv_interp : ∀ τ > 0, v τ (x τ i) = v_vec τ i) :
    let G_i := microLineForce Φ K g (x t) (v_vec t) i
    deriv (fun τ ↦ v τ (x t i)) t + v t (x t i) * deriv (v t) (x t i) =
      G_i - (γ + macroRelaxGain vMax vStar r G_i) * (v t (x t i) - vStar) := by
  intro G_i
  have hsol' := isMicroLineNCCSol_iff L vMax vStar γ Φ K r g x v_vec |>.mp hsol
  have hchain := hasDerivAt_comp_time_space hv_diff (hsol'.2.1 t ht i)
  have hev : (fun τ ↦ v_vec τ i) =ᶠ[𝓝 t] fun τ ↦ v τ (x τ i) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) fun τ hτ ↦ (hv_interp τ hτ).symm
  have heq := (hchain.congr_of_eventuallyEq hev).unique (hsol'.2.2 t ht i)
  rw [hv_interp t ht]; dsimp [G_i] at heq ⊢; linarith

/-- Exact double-integral Taylor identity for adjacent spacing differences `s_i - s_{i+1}` in terms
of `ρ`. -/
theorem interp_spacing_diff_identity {n : ℕ} {m L vMax t : ℝ} (hm : 0 < m) (hL : 0 ≤ L)
    {x v_vec : ℝ → Fin n → ℝ} {ρ : ℝ → ℝ → ℝ} {U : Set ℝ}
    (hdom : (x t, v_vec t) ∈ lineDomain n L vMax)
    (i : Fin n) (hL_idx : 0 < i.val) (hR_idx : i.val + 1 < n)
    (hρ_cur : ρ t (x t i) = m / ((n : ℝ) * interSpacing (x t) i hL_idx))
    (hρ_next : ρ t (x t ⟨i.val + 1, hR_idx⟩) =
      m / ((n : ℝ) * interSpacing (x t) ⟨i.val + 1, hR_idx⟩ (Nat.zero_lt_succ i.val)))
    (hU : IsOpen U)
    (hsub : uIcc (x t i)
      (x t i - interSpacing (x t) ⟨i.val + 1, hR_idx⟩ (Nat.zero_lt_succ i.val)) ⊆ U)
    (hρ_reg : ContDiffOn ℝ 2 (ρ t) U) (hρ_ne : ∀ r ∈ U, ρ t r ≠ 0) :
    let s_i := interSpacing (x t) i hL_idx
    let s_next := interSpacing (x t) ⟨i.val + 1, hR_idx⟩ (Nat.zero_lt_succ i.val)
    s_i - s_next = (m / (n : ℝ)) * (1 / ρ t (x t i) - 1 / ρ t (x t ⟨i.val + 1, hR_idx⟩)) ∧
    s_i - s_next =
      -(m ^ 2 / ((n : ℝ) ^ 2 * ρ t (x t ⟨i.val + 1, hR_idx⟩) * ρ t (x t i) ^ 2)) *
        deriv (ρ t) (x t i) +
      (m / (n : ℝ)) * (∫ l in (x t i)..(x t i - s_next),
        ∫ r in (x t i)..l, (1 / ρ t r ^ 2) * deriv (deriv (ρ t)) r) -
      (2 * m / (n : ℝ)) * (∫ l in (x t i)..(x t i - s_next),
        ∫ r in (x t i)..l, (1 / ρ t r ^ 3) * deriv (ρ t) r ^ 2) := by
  intro s_i s_next
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_trans hL_idx i.isLt)
  have hsi_pos : 0 < s_i := interSpacing_pos_of_mem_lineDomain hL hdom i hL_idx
  have hsnext_pos : 0 < s_next :=
    interSpacing_pos_of_mem_lineDomain hL hdom ⟨i.val + 1, hR_idx⟩ (Nat.zero_lt_succ i.val)
  have hρi_ne : ρ t (x t i) ≠ 0 := by
    rw [hρ_cur]; exact div_ne_zero hm.ne' (mul_pos hn_pos hsi_pos).ne'
  have hρnext_ne : ρ t (x t ⟨i.val + 1, hR_idx⟩) ≠ 0 := by
    rw [hρ_next]; exact div_ne_zero hm.ne' (mul_pos hn_pos hsnext_pos).ne'
  have hsi_eq : s_i = m / ((n : ℝ) * ρ t (x t i)) := by
    rw [hρ_cur]; dsimp [s_i]; field_simp [hm.ne', hn_pos.ne', hsi_pos.ne']
  have hsnext_eq : s_next = m / ((n : ℝ) * ρ t (x t ⟨i.val + 1, hR_idx⟩)) := by
    rw [hρ_next]; dsimp [s_next]; field_simp [hm.ne', hn_pos.ne', hsnext_pos.ne']
  have heq1 : s_i - s_next =
      (m / (n : ℝ)) * (1 / ρ t (x t i) - 1 / ρ t (x t ⟨i.val + 1, hR_idx⟩)) := by
    rw [hsi_eq, hsnext_eq]; field_simp [hn_pos.ne', hρi_ne, hρnext_ne]
  refine ⟨heq1, ?_⟩
  let q : ℝ → ℝ := fun r ↦ (ρ t r)⁻¹
  have hq_reg : ContDiffOn ℝ 2 q U := hρ_reg.inv hρ_ne
  have hq_der1 : ∀ r ∈ U, deriv q r = -deriv (ρ t) r / ρ t r ^ 2 := fun r hr ↦
    (((hρ_reg.contDiffAt (hU.mem_nhds hr)).differentiableAt (by norm_num)).hasDerivAt.inv
      (hρ_ne r hr)).deriv
  have hq_der2 : ∀ r ∈ U, deriv (deriv q) r =
      -(1 / ρ t r ^ 2) * deriv (deriv (ρ t)) r +
        2 * ((1 / ρ t r ^ 3) * deriv (ρ t) r ^ 2) := fun r hr ↦ by
    have hc2 := hρ_reg.contDiffAt (hU.mem_nhds hr)
    have hd1 := (hc2.differentiableAt (by norm_num)).hasDerivAt
    have hd2 := ((hc2.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
    have hnr := hρ_ne r hr
    have hquot : HasDerivAt (fun ξ ↦ -deriv (ρ t) ξ / ρ t ξ ^ 2)
        (((-deriv (deriv (ρ t)) r) * ρ t r ^ 2 -
          (-deriv (ρ t) r) * ((2 : ℕ) * ρ t r ^ 1 * deriv (ρ t) r)) / (ρ t r ^ 2) ^ 2) r :=
      (hd2.neg).div (hd1.pow 2) (pow_ne_zero 2 hnr)
    have hev : deriv q =ᶠ[𝓝 r] fun ξ ↦ -deriv (ρ t) ξ / ρ t ξ ^ 2 :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hr) fun ξ hξ ↦ hq_der1 ξ hξ
    rw [(hquot.congr_of_eventuallyEq hev).deriv]; push_cast; field_simp [hnr]; ring
  set a := x t i; set b := x t i - s_next
  have hb_eq : b = x t ⟨i.val + 1, hR_idx⟩ := by simp [b, s_next]
  have htay := taylor2_sub (ψ := q) (a := a) (b := b) fun r hr ↦
    hq_reg.contDiffAt (hU.mem_nhds (hsub hr))
  let f1 : ℝ → ℝ := fun r ↦ (1 / ρ t r ^ 2) * deriv (deriv (ρ t)) r
  let f2 : ℝ → ℝ := fun r ↦ (1 / ρ t r ^ 3) * deriv (ρ t) r ^ 2
  have hd1_reg : ContDiffOn ℝ 1 (deriv (ρ t)) U := hρ_reg.deriv_of_isOpen hU (by norm_num)
  have hd2_reg : ContDiffOn ℝ 0 (deriv (deriv (ρ t))) U := hd1_reg.deriv_of_isOpen hU (by norm_num)
  have hc_f1 : ContinuousOn f1 (uIcc a b) :=
    (continuousOn_const.div ((hρ_reg.continuousOn.pow 2).mono hsub)
      fun r hr ↦ pow_ne_zero 2 (hρ_ne r (hsub hr))).mul (hd2_reg.continuousOn.mono hsub)
  have hc_f2 : ContinuousOn f2 (uIcc a b) :=
    (continuousOn_const.div ((hρ_reg.continuousOn.pow 3).mono hsub)
      fun r hr ↦ pow_ne_zero 3 (hρ_ne r (hsub hr))).mul ((hd1_reg.continuousOn.pow 2).mono hsub)
  have hsplit_int : ∫ l in a..b, ∫ r in a..l, deriv (deriv q) r =
      -(∫ l in a..b, ∫ r in a..l, f1 r) + 2 * ∫ l in a..b, ∫ r in a..l, f2 r := by
    have h_in : EqOn (fun l ↦ ∫ r in a..l, deriv (deriv q) r)
        (fun l ↦ -(∫ r in a..l, f1 r) + 2 * ∫ r in a..l, f2 r) (uIcc a b) := fun l hl ↦ by
      have hsub_l := Set.uIcc_subset_uIcc_left hl
      have heq_r : EqOn (deriv (deriv q)) (fun r ↦ -f1 r + 2 * f2 r) (uIcc a l) :=
        fun r hr ↦ by rw [hq_der2 r (hsub (hsub_l hr))]; dsimp [f1, f2]; ring
      have hc1 : ContinuousOn (fun r ↦ -f1 r) (uIcc a l) := (hc_f1.mono hsub_l).neg
      have hc2 : ContinuousOn (fun r ↦ 2 * f2 r) (uIcc a l) := (hc_f2.mono hsub_l).const_mul 2
      dsimp; rw [intervalIntegral.integral_congr heq_r,
        intervalIntegral.integral_add hc1.intervalIntegrable hc2.intervalIntegrable,
        intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
    have hI1 : ContinuousOn (fun l ↦ -∫ r in a..l, f1 r) (uIcc a b) :=
      (intervalIntegral.continuousOn_primitive_interval
        (hc_f1.integrableOn_compact (μ := volume) isCompact_uIcc)).neg
    have hI2 : ContinuousOn (fun l ↦ 2 * ∫ r in a..l, f2 r) (uIcc a b) :=
      (intervalIntegral.continuousOn_primitive_interval
        (hc_f2.integrableOn_compact (μ := volume) isCompact_uIcc)).const_mul 2
    rw [intervalIntegral.integral_congr h_in,
      intervalIntegral.integral_add hI1.intervalIntegrable hI2.intervalIntegrable,
      intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
  have hqa_sub_qb : 1 / ρ t a - 1 / ρ t (x t ⟨i.val + 1, hR_idx⟩) = -(q b - q a) := by
    simp [q, hb_eq, one_div]
  rw [heq1, hqa_sub_qb, htay, hq_der1 a (hsub Set.left_mem_uIcc),
    hsplit_int, show b - a = -s_next by simp [a, b], hsnext_eq]
  dsimp [f1, f2]; field_simp [hn_pos.ne', hρi_ne, hρnext_ne]; ring

/-- Exact double-integral Taylor identity for discrete pressure differences
`n * Φ'(n s_i) - n * Φ'(n s_{i+1})`. -/
theorem interp_pressure_diff_identity {n : ℕ} {s_i s_next : ℝ} {Φ : ℝ → ℝ}
    {U : Set ℝ} (hU : IsOpen U) (hsub : uIcc ((n : ℝ) * s_next) ((n : ℝ) * s_i) ⊆ U)
    (hΦ_reg : ContDiffOn ℝ 3 Φ U) :
    (n : ℝ) * deriv Φ ((n : ℝ) * s_i) - (n : ℝ) * deriv Φ ((n : ℝ) * s_next) =
      (n : ℝ) ^ 2 * deriv (deriv Φ) ((n : ℝ) * s_i) * (s_i - s_next) -
        (n : ℝ) ^ 3 * ∫ l in s_next..s_i,
          ∫ r in l..s_i, deriv (deriv (deriv Φ)) ((n : ℝ) * r) := by
  have hd_reg : ContDiffOn ℝ 2 (deriv Φ) U := hΦ_reg.deriv_of_isOpen hU (by norm_num)
  have htay := taylor2_sub_rev (ψ := deriv Φ) (a := (n : ℝ) * s_i) (b := (n : ℝ) * s_next)
    fun u hu ↦ hd_reg.contDiffAt (hU.mem_nhds (hsub (by rwa [Set.uIcc_comm])))
  have hin : ∀ l : ℝ, (n : ℝ) * ∫ r in l..s_i, deriv (deriv (deriv Φ)) ((n : ℝ) * r) =
      -∫ v in ((n : ℝ) * s_i)..((n : ℝ) * l), deriv (deriv (deriv Φ)) v := fun l ↦ by
    have h1 := intervalIntegral.smul_integral_comp_mul_left (f := deriv (deriv (deriv Φ)))
      (a := l) (b := s_i) (n : ℝ)
    rw [smul_eq_mul] at h1; rw [h1, intervalIntegral.integral_symm ((n : ℝ) * s_i) ((n : ℝ) * l)]
  have hout := intervalIntegral.smul_integral_comp_mul_left
    (f := fun u ↦ -∫ v in ((n : ℝ) * s_i)..u, deriv (deriv (deriv Φ)) v)
    (a := s_next) (b := s_i) (n : ℝ)
  rw [smul_eq_mul] at hout
  have hchg : (n : ℝ) ^ 2 * ∫ l in s_next..s_i,
        ∫ r in l..s_i, deriv (deriv (deriv Φ)) ((n : ℝ) * r) =
      -∫ u in ((n : ℝ) * s_next)..((n : ℝ) * s_i),
        ∫ v in ((n : ℝ) * s_i)..u, deriv (deriv (deriv Φ)) v := by
    calc (n : ℝ) ^ 2 * ∫ l in s_next..s_i, ∫ r in l..s_i, deriv (deriv (deriv Φ)) ((n : ℝ) * r)
        = (n : ℝ) * ((n : ℝ) *
            ∫ l in s_next..s_i, ∫ r in l..s_i, deriv (deriv (deriv Φ)) ((n : ℝ) * r)) := by ring
      _ = (n : ℝ) * ∫ l in s_next..s_i, (n : ℝ) *
            ∫ r in l..s_i, deriv (deriv (deriv Φ)) ((n : ℝ) * r) := by
            rw [← intervalIntegral.integral_const_mul]
      _ = (n : ℝ) * ∫ l in s_next..s_i,
            (-∫ v in ((n : ℝ) * s_i)..((n : ℝ) * l), deriv (deriv (deriv Φ)) v) := by simp_rw [hin]
      _ = -∫ u in ((n : ℝ) * s_next)..((n : ℝ) * s_i),
            ∫ v in ((n : ℝ) * s_i)..u, deriv (deriv (deriv Φ)) v := by
            rw [hout, intervalIntegral.integral_neg]
  linear_combination (n : ℝ) * htay + (n : ℝ) * hchg

/-- Repaired first auxiliary viscosity function `φ(s) = s * K(s)` satisfying
`μ(ρ) = m * φ(m / ρ)`. -/
def viscAuxPhi (K : ℝ → ℝ) (s : ℝ) : ℝ := s * K s

theorem viscAuxPhi_def (K : ℝ → ℝ) : viscAuxPhi K = fun s ↦ s * K s := by rfl

@[simp, grind =] theorem viscAuxPhi_apply (K : ℝ → ℝ) (s : ℝ) : viscAuxPhi K s = s * K s := by rfl

/-- Second auxiliary viscosity function `θ(s) = s^2 * K(s)`. -/
def viscAuxTheta (K : ℝ → ℝ) (s : ℝ) : ℝ := s ^ 2 * K s

theorem viscAuxTheta_def (K : ℝ → ℝ) : viscAuxTheta K = fun s ↦ s ^ 2 * K s := by rfl

@[simp, grind =] theorem viscAuxTheta_apply (K : ℝ → ℝ) (s : ℝ) :
    viscAuxTheta K s = s ^ 2 * K s := by rfl

/-- Exact Taylor and FTC remainder decomposition for the discrete viscosity difference using
`viscAuxPhi K` (`φ(s) = s K(s)`) and `deriv (deriv (viscAuxPhi K))`. -/
theorem interp_viscosity_diff_identity {n : ℕ} {t : ℝ} {K : ℝ → ℝ} {x : ℝ → Fin n → ℝ}
    {w : ℝ → ℝ → ℝ} {Uw UK : Set ℝ} (i : Fin n) (hL : 0 < i.val) (hR : i.val + 1 < n)
    (hUw : IsOpen Uw)
    (hsub_prev : uIcc (x t i) (x t i + interSpacing (x t) i hL) ⊆ Uw)
    (hsub_next : uIcc (x t i)
      (x t i - interSpacing (x t) ⟨i.val + 1, hR⟩ (Nat.zero_lt_succ i.val)) ⊆ Uw)
    (hw_reg : ContDiffOn ℝ 3 (w t) Uw) (hUK : IsOpen UK)
    (hsub_K : uIcc ((n : ℝ) * interSpacing (x t) ⟨i.val + 1, hR⟩ (Nat.zero_lt_succ i.val))
      ((n : ℝ) * interSpacing (x t) i hL) ⊆ UK)
    (hK_reg : ContDiffOn ℝ 2 K UK) :
    let s_i := interSpacing (x t) i hL
    let s_next := interSpacing (x t) ⟨i.val + 1, hR⟩ (Nat.zero_lt_succ i.val)
    let lhs := (n : ℝ) ^ 2 * K ((n : ℝ) * s_i) *
        (w t (x t ⟨i.val - 1, by have := i.isLt; omega⟩) - w t (x t i)) +
      (n : ℝ) ^ 2 * K ((n : ℝ) * s_next) * (w t (x t ⟨i.val + 1, hR⟩) - w t (x t i))
    lhs =
      (n : ℝ) ^ 2 * K ((n : ℝ) * s_i) *
        (deriv (w t) (x t i) * s_i + (1 / 2) * deriv (deriv (w t)) (x t i) * s_i ^ 2 +
          ∫ l in (x t i)..(x t i + s_i),
            ∫ r in (x t i)..l, ∫ ξ in (x t i)..r, deriv (deriv (deriv (w t))) ξ) +
      (n : ℝ) ^ 2 * K ((n : ℝ) * s_next) *
        (-deriv (w t) (x t i) * s_next + (1 / 2) * deriv (deriv (w t)) (x t i) * s_next ^ 2 +
          ∫ l in (x t i)..(x t i - s_next),
            ∫ r in (x t i)..l, ∫ ξ in (x t i)..r, deriv (deriv (deriv (w t))) ξ) ∧
    lhs =
      (n : ℝ) ^ 2 * deriv (w t) (x t i) * deriv (viscAuxPhi K) ((n : ℝ) * s_i) * (s_i - s_next) +
      viscAuxTheta K ((n : ℝ) * s_i) * deriv (deriv (w t)) (x t i) +
      (n : ℝ) ^ 2 * K ((n : ℝ) * s_i) *
        (∫ l in (x t i)..(x t i + s_i),
          ∫ r in (x t i)..l, ∫ ξ in (x t i)..r, deriv (deriv (deriv (w t))) ξ) +
      (n : ℝ) ^ 2 * K ((n : ℝ) * s_next) *
        (∫ l in (x t i)..(x t i - s_next),
          ∫ r in (x t i)..l, ∫ ξ in (x t i)..r, deriv (deriv (deriv (w t))) ξ) +
      (n : ℝ) * deriv (w t) (x t i) *
        (∫ l in ((n : ℝ) * s_next)..((n : ℝ) * s_i),
          ∫ r in ((n : ℝ) * s_i)..l, deriv (deriv (viscAuxPhi K)) r) +
      (1 / 2) * deriv (deriv (w t)) (x t i) *
        ∫ l in ((n : ℝ) * s_i)..((n : ℝ) * s_next), deriv (viscAuxTheta K) l := by
  intro s_i s_next lhs
  have hx_prev : x t ⟨i.val - 1, by have := i.isLt; omega⟩ = x t i + s_i := by simp [s_i]
  have hx_next : x t ⟨i.val + 1, hR⟩ = x t i - s_next := by simp [s_next]
  have htay_prev := taylor3_sub (ψ := w t) (a := x t i) (b := x t i + s_i) fun r hr ↦
    hw_reg.contDiffAt (hUw.mem_nhds (hsub_prev hr))
  have htay_next := taylor3_sub (ψ := w t) (a := x t i) (b := x t i - s_next) fun r hr ↦
    hw_reg.contDiffAt (hUw.mem_nhds (hsub_next hr))
  refine ⟨by dsimp [lhs]; rw [hx_prev, hx_next, htay_prev, htay_next]; ring, ?_⟩
  have hphi_reg : ContDiffOn ℝ 2 (viscAuxPhi K) UK := by
    rw [viscAuxPhi_def]; exact contDiffOn_id.mul hK_reg
  have htheta_reg : ContDiffOn ℝ 2 (viscAuxTheta K) UK := by
    rw [viscAuxTheta_def]; exact (contDiffOn_id.pow 2).mul hK_reg
  have htay_phi := taylor2_sub_rev (ψ := viscAuxPhi K)
    (a := (n : ℝ) * s_i) (b := (n : ℝ) * s_next) fun u hu ↦
      hphi_reg.contDiffAt (hUK.mem_nhds (hsub_K (by rwa [Set.uIcc_comm])))
  have hftc_theta := ftc_sub (ψ := viscAuxTheta K)
    (a := (n : ℝ) * s_i) (b := (n : ℝ) * s_next) fun u hu ↦
      (htheta_reg.contDiffAt (hUK.mem_nhds (hsub_K (by rwa [Set.uIcc_comm])))).of_le (by norm_num)
  have hphi_diff : (n : ℝ) ^ 2 * K ((n : ℝ) * s_i) * s_i -
      (n : ℝ) ^ 2 * K ((n : ℝ) * s_next) * s_next =
      (n : ℝ) * (viscAuxPhi K ((n : ℝ) * s_i) - viscAuxPhi K ((n : ℝ) * s_next)) := by
    simp only [viscAuxPhi_apply]; ring
  have htheta_sum : (n : ℝ) ^ 2 * K ((n : ℝ) * s_i) * s_i ^ 2 +
      (n : ℝ) ^ 2 * K ((n : ℝ) * s_next) * s_next ^ 2 =
      2 * viscAuxTheta K ((n : ℝ) * s_i) +
        (viscAuxTheta K ((n : ℝ) * s_next) - viscAuxTheta K ((n : ℝ) * s_i)) := by
    simp only [viscAuxTheta_apply]; ring
  dsimp [lhs]; rw [hx_prev, hx_next, htay_prev, htay_next, hftc_theta]
  linear_combination deriv (w t) (x t i) * hphi_diff +
    deriv (w t) (x t i) * (n : ℝ) * htay_phi + (1 / 2) * deriv (deriv (w t)) (x t i) * htheta_sum

/-- Exact combined pressure-and-viscosity integral-remainder decomposition for the NCC interior
vehicle interaction force `G_i(t)`. -/
theorem interp_ncc_force_identity {n : ℕ} {t : ℝ} {Φ K g : ℝ → ℝ}
    {x v_vec : ℝ → Fin n → ℝ} {v : ℝ → ℝ → ℝ} {Uw UK : Set ℝ}
    (i : Fin n) (hL : 0 < i.val) (hR : i.val + 1 < n)
    (hv_prev : v t (x t ⟨i.val - 1, by have := i.isLt; omega⟩) =
      v_vec t ⟨i.val - 1, by have := i.isLt; omega⟩)
    (hv_cur : v t (x t i) = v_vec t i)
    (hv_next : v t (x t ⟨i.val + 1, hR⟩) = v_vec t ⟨i.val + 1, hR⟩)
    (hUw : IsOpen Uw)
    (hsub_prev : uIcc (x t i) (x t i + interSpacing (x t) i hL) ⊆ Uw)
    (hsub_next : uIcc (x t i)
      (x t i - interSpacing (x t) ⟨i.val + 1, hR⟩ (Nat.zero_lt_succ i.val)) ⊆ Uw)
    (hw_reg : ContDiffOn ℝ 3 (fun ξ ↦ g (v t ξ)) Uw) (hUK : IsOpen UK)
    (hsub_K : uIcc ((n : ℝ) * interSpacing (x t) ⟨i.val + 1, hR⟩ (Nat.zero_lt_succ i.val))
      ((n : ℝ) * interSpacing (x t) i hL) ⊆ UK)
    (hΦ_reg : ContDiffOn ℝ 3 Φ UK) (hK_reg : ContDiffOn ℝ 2 K UK) :
    let s_i := interSpacing (x t) i hL
    let s_next := interSpacing (x t) ⟨i.val + 1, hR⟩ (Nat.zero_lt_succ i.val)
    let w : ℝ → ℝ → ℝ := fun τ ξ ↦ g (v τ ξ)
    microLineForce Φ K g (x t) (v_vec t) i =
      (n : ℝ) ^ 2 * deriv (deriv Φ) ((n : ℝ) * s_i) * (s_i - s_next) -
      (n : ℝ) ^ 3 * (∫ l in s_next..s_i, ∫ r in l..s_i, deriv (deriv (deriv Φ)) ((n : ℝ) * r)) +
      (n : ℝ) ^ 2 * deriv (w t) (x t i) * deriv (viscAuxPhi K) ((n : ℝ) * s_i) * (s_i - s_next) +
      viscAuxTheta K ((n : ℝ) * s_i) * deriv (deriv (w t)) (x t i) +
      (n : ℝ) ^ 2 * K ((n : ℝ) * s_i) *
        (∫ l in (x t i)..(x t i + s_i),
          ∫ r in (x t i)..l, ∫ ξ in (x t i)..r, deriv (deriv (deriv (w t))) ξ) +
      (n : ℝ) ^ 2 * K ((n : ℝ) * s_next) *
        (∫ l in (x t i)..(x t i - s_next),
          ∫ r in (x t i)..l, ∫ ξ in (x t i)..r, deriv (deriv (deriv (w t))) ξ) +
      (n : ℝ) * deriv (w t) (x t i) *
        (∫ l in ((n : ℝ) * s_next)..((n : ℝ) * s_i),
          ∫ r in ((n : ℝ) * s_i)..l, deriv (deriv (viscAuxPhi K)) r) +
      (1 / 2) * deriv (deriv (w t)) (x t i) *
        ∫ l in ((n : ℝ) * s_i)..((n : ℝ) * s_next), deriv (viscAuxTheta K) l := by
  intro s_i s_next w
  have hp := interp_pressure_diff_identity hUK hsub_K hΦ_reg
  have hv := (interp_viscosity_diff_identity (w := w) i hL hR hUw hsub_prev hsub_next hw_reg
    hUK hsub_K hK_reg).2
  rw [microLineForce_interior Φ K g (x t) (v_vec t) i hL hR, ← hv_prev, ← hv_cur, ← hv_next]
  linear_combination hp + hv

end InterpolatingIdentities

/-! ### 3. Counterexample to the Unrepaired Auxiliary Function `φ(s) := K(s)` -/

section ErratumCounterexample

/-- Genuine admissible counterexample (`L = 2`, `lam = 3 < 2 * L`,
`Φ = artificialFluidPotential 2 3`, `K = artificialFluidKernel 2 3`,
`(x, v_vec) ∈ lineDomain 3 2 4`) showing that the literal formula `φ(s) := K(s)` falsifies both
the discrete viscosity expansion (whether the double integral contains `K'` or `K''`) and the
viscosity PDE identity between the continuum limit and the macroscopic momentum equation. -/
theorem erratum_A_14_counterexample :
    let L : ℝ := 2; let lam : ℝ := 3
    let Φ := artificialFluidPotential L lam; let K := artificialFluidKernel L lam
    let x : Fin 3 → ℝ := ![2 + 8 / 9, 2, 2 - 5 / 6]; let v_vec : Fin 3 → ℝ := x; let w : ℝ → ℝ := id
    let s₁ := interSpacing x ⟨1, by decide⟩ (by decide)
    let s₂ := interSpacing x ⟨2, by decide⟩ (by decide)
    let m : ℝ := 8 / 3; let ρ : ℝ → ℝ := fun ξ ↦ 1 + ξ / 10; let v : ℝ → ℝ := fun ξ ↦ 2 + ξ / 10
    SatisfiesAssumptionHKernels L lam Φ K ∧
    ContDiffOn ℝ 3 Φ (Ioi L) ∧ ContDiffOn ℝ 2 K (Ioi L) ∧
    (x, v_vec) ∈ lineDomain 3 L 4 ∧ ρ 0 ∈ Ioo 0 (m / L) ∧ v 0 ∈ Ioo 0 4 ∧
    ((3 : ℝ) ^ 2 * K (3 * s₁) * (w (x 0) - w (x 1)) +
      (3 : ℝ) ^ 2 * K (3 * s₂) * (w (x 2) - w (x 1)) ≠
      (3 : ℝ) ^ 2 * deriv w (x 1) * deriv K (3 * s₁) * (s₁ - s₂) +
      viscAuxTheta K (3 * s₁) * deriv (deriv w) (x 1) +
      (3 : ℝ) * deriv w (x 1) * (∫ l in (3 * s₂)..(3 * s₁), ∫ r in (3 * s₁)..l, deriv K r)) ∧
    ((3 : ℝ) ^ 2 * K (3 * s₁) * (w (x 0) - w (x 1)) +
      (3 : ℝ) ^ 2 * K (3 * s₂) * (w (x 2) - w (x 1)) ≠
      (3 : ℝ) ^ 2 * deriv w (x 1) * deriv K (3 * s₁) * (s₁ - s₂) +
      viscAuxTheta K (3 * s₁) * deriv (deriv w) (x 1) +
      (3 : ℝ) * deriv w (x 1) *
        (∫ l in (3 * s₂)..(3 * s₁), ∫ r in (3 * s₁)..l, deriv (deriv K) r)) ∧
    (-deriv K (m / ρ 0) * (m ^ 2 / ρ 0 ^ 3) * deriv (id ∘ v) 0 * deriv ρ 0 +
      viscAuxTheta K (m / ρ 0) * deriv (deriv (id ∘ v)) 0 ≠
      (1 / ρ 0) * deriv (fun ξ ↦ deriv v ξ * deriv id (v ξ) * inducedViscosity m K (ρ ξ)) 0) := by
  intro L lam Φ K x v_vec w s₁ s₂ m ρ v
  have hadm := artificialFluid_microscopic_admissible (L := L) (lam := lam) (by norm_num)
  have hHK := satisfiesAssumptionHKernels_artificialFluid (L := L) (lam := lam)
    (by norm_num) (by norm_num) (by norm_num)
  have hs₁ : s₁ = 8 / 9 := by simp [s₁, interSpacing_apply, x]
  have hs₂ : s₂ = 5 / 6 := by simp [s₂, interSpacing_apply, x]
  have hdom : (x, v_vec) ∈ lineDomain 3 L 4 := by
    rw [mem_lineDomain_iff]; refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
    · fin_cases i <;> simp [v_vec, x] <;> norm_num
    · fin_cases i
      · simp at hi
      · simp [interSpacing_apply, L, x]; norm_num
      · simp [interSpacing_apply, L, x]; norm_num
  have hK_poly : ∀ d < (3 : ℝ), K d = (3 - d) ^ 4 * (d - 5 / 2) ^ 2 := fun d hd ↦ by
    dsimp [K, L, lam]; rw [artificialFluidKernel_def]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : (0 : ℝ) ≤ 3 - d) h]; norm_num
  have hK_hasDeriv : ∀ d < (3 : ℝ),
      HasDerivAt K (2 * (3 - d) ^ 3 * (d - 5 / 2) * (8 - 3 * d)) d := fun d hd ↦ by
    have hp1 : HasDerivAt (fun u : ℝ ↦ (3 - u) ^ 4) ((4 : ℕ) * (3 - d) ^ 3 * (-1)) d :=
      (((hasDerivAt_const d (3 : ℝ)).sub (hasDerivAt_id' d)).congr_deriv (by ring)).pow 4
    have hp2 : HasDerivAt (fun u : ℝ ↦ (u - 5 / 2) ^ 2) ((2 : ℕ) * (d - 5 / 2) ^ 1 * 1) d :=
      ((hasDerivAt_id' d).sub_const (5 / 2 : ℝ)).pow 2
    have hmul : HasDerivAt (fun u : ℝ ↦ (3 - u) ^ 4 * (u - 5 / 2) ^ 2)
        (2 * (3 - d) ^ 3 * (d - 5 / 2) * (8 - 3 * d)) d :=
      (hp1.mul hp2).congr_deriv (by push_cast; ring)
    exact hmul.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hd) fun u hu ↦ hK_poly u hu)
  have hK_83 : K (8 / 3) = 1 / 2916 := by rw [hK_poly (8 / 3) (by norm_num)]; norm_num
  have hK_52 : K (5 / 2) = 0 := by rw [hK_poly (5 / 2) (by norm_num)]; norm_num
  have hdK_83 : deriv K (8 / 3) = 0 := by rw [(hK_hasDeriv (8 / 3) (by norm_num)).deriv]; norm_num
  have h3s₁ : 3 * s₁ = 8 / 3 := by rw [hs₁]; norm_num
  have h3s₂ : 3 * s₂ = 5 / 2 := by rw [hs₂]; norm_num
  have hlhs : (3 : ℝ) ^ 2 * K (3 * s₁) * (w (x 0) - w (x 1)) +
      (3 : ℝ) ^ 2 * K (3 * s₂) * (w (x 2) - w (x 1)) = 2 / 729 := by
    have hx01 : w (x 0) - w (x 1) = 8 / 9 := by simp [w, x]
    have hx21 : w (x 2) - w (x 1) = -5 / 6 := by simp [w, x]; norm_num
    rw [h3s₁, h3s₂, hK_83, hK_52, hx01, hx21]; norm_num
  have hdw : deriv w = fun _ ↦ 1 := funext deriv_id
  have hddw : deriv (deriv w) = fun _ ↦ 0 := by rw [hdw]; ext ξ; exact deriv_const ξ 1
  have hK_c2_Ioo : ∀ u ∈ uIcc (5 / 2 : ℝ) (8 / 3), ContDiffAt ℝ 2 K u := fun u hu ↦ by
    rw [Set.uIcc_of_le (by norm_num)] at hu
    exact hadm.2.2.2.2.2.1.contDiffAt (isOpen_Ioi.mem_nhds (by change (2 : ℝ) < u; linarith [hu.1]))
  refine ⟨hHK, hadm.1, hadm.2.2.2.2.2.1, hdom, by simp [ρ, m, L]; norm_num,
    by simp [v]; norm_num, ?_, ?_, ?_⟩
  · rw [hlhs, hddw, hdw, h3s₁, h3s₂, hdK_83]
    have hint_nonpos : (∫ l in (5 / 2 : ℝ)..(8 / 3), ∫ r in (8 / 3 : ℝ)..l, deriv K r) ≤ 0 := by
      have hin : ∀ l ∈ Icc (5 / 2 : ℝ) (8 / 3),
          (∫ r in (8 / 3 : ℝ)..l, deriv K r) = K l - K (8 / 3) := fun l hl ↦ by
        have hsub : uIcc (8 / 3 : ℝ) l ⊆ uIcc (5 / 2 : ℝ) (8 / 3) :=
          Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le (by norm_num)]; constructor <;> norm_num)
            (by rwa [Set.uIcc_of_le (by norm_num)])
        exact ftc_sub fun r hr ↦ (hK_c2_Ioo r (hsub hr)).of_le (by norm_num)
      have hcont_K : ContinuousOn K (uIcc (5 / 2 : ℝ) (8 / 3)) :=
        fun u hu ↦ (hK_c2_Ioo u hu).continuousAt.continuousWithinAt
      have hK_le : ∀ l ∈ Icc (5 / 2 : ℝ) (8 / 3), K l - K (8 / 3) ≤ 0 := fun l hl ↦ by
        have hmono : MonotoneOn K (Icc (5 / 2 : ℝ) (8 / 3)) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
            (by rwa [Set.uIcc_of_le (by norm_num)] at hcont_K)
            (fun u hu ↦ by
              rw [interior_Icc] at hu
              exact ((hK_hasDeriv u (by linarith [hu.2])).differentiableAt).differentiableWithinAt)
            fun u hu ↦ ?_
          rw [interior_Icc] at hu; rw [(hK_hasDeriv u (by linarith [hu.2])).deriv]
          have h1 : 0 ≤ 3 - u := by linarith [hu.2]
          have h2 : 0 ≤ u - 5 / 2 := by linarith [hu.1]
          have h3 : 0 ≤ 8 - 3 * u := by linarith [hu.2]
          positivity
        exact sub_nonpos.mpr (hmono hl ⟨by norm_num, le_rfl⟩ hl.2)
      rw [intervalIntegral.integral_congr (by rw [Set.uIcc_of_le (by norm_num)]; exact hin)]
      simpa using intervalIntegral.integral_mono_on (a := (5 / 2 : ℝ)) (b := (8 / 3 : ℝ))
        (by norm_num) (hcont_K.sub continuousOn_const).intervalIntegrable
        intervalIntegrable_const hK_le
    dsimp; intro heq; linarith
  · rw [hlhs, hddw, hdw, h3s₁, h3s₂]
    have htay := taylor2_sub_rev (ψ := K) (a := (8 / 3 : ℝ)) (b := (5 / 2 : ℝ)) fun u hu ↦
      hK_c2_Ioo u (by rwa [Set.uIcc_comm])
    have hint_eq : (∫ l in (5 / 2 : ℝ)..(8 / 3), ∫ r in (8 / 3 : ℝ)..l, deriv (deriv K) r) =
        1 / 2916 := by rw [hdK_83, hK_83, hK_52] at htay; linarith
    rw [hdK_83, hint_eq]; dsimp; norm_num
  · have hρ0 : ρ 0 = 1 := by simp [ρ]
    have hmρ0 : m / ρ 0 = 8 / 3 := by rw [hρ0]; dsimp [m]; norm_num
    have hd_v : ∀ ξ, deriv v ξ = 1 / 10 := fun ξ ↦
      (((hasDerivAt_const ξ (2 : ℝ)).add
        ((hasDerivAt_id' ξ).div_const 10)).congr_deriv (by ring)).deriv
    have hd_idv : deriv (id ∘ v) = fun _ ↦ 1 / 10 := funext hd_v
    have hdd_idv : deriv (deriv (id ∘ v)) 0 = 0 := by rw [hd_idv]; exact deriv_const 0 (1 / 10)
    have hlhs_visc : -deriv K (m / ρ 0) * (m ^ 2 / ρ 0 ^ 3) * deriv (id ∘ v) 0 * deriv ρ 0 +
        viscAuxTheta K (m / ρ 0) * deriv (deriv (id ∘ v)) 0 = 0 := by
      rw [hmρ0, hdK_83, hdd_idv]; ring
    have hrhs_visc : (1 / ρ 0) *
        deriv (fun ξ ↦ deriv v ξ * deriv id (v ξ) * inducedViscosity m K (ρ ξ)) 0 =
        -(16 / 656100) := by
      have hloc : (fun ξ ↦ deriv v ξ * deriv id (v ξ) * inducedViscosity m K (ρ ξ)) =
          fun ξ ↦ (1 / 10) * ((m ^ 2 / ρ ξ) * K (m / ρ ξ)) := by
        ext ξ; rw [hd_v ξ, deriv_id (v ξ), inducedViscosity_def]; ring
      have hρ_der : HasDerivAt ρ (1 / 10) 0 :=
        ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
          ((hasDerivAt_id' (0 : ℝ)).div_const 10)).congr_deriv (by ring)
      have hm_div_der : HasDerivAt (fun ξ ↦ m / ρ ξ) (-m * (1 / 10) / ρ 0 ^ 2) 0 :=
        ((hasDerivAt_const (0 : ℝ) m).div hρ_der (by rw [hρ0]; norm_num)).congr_deriv (by ring)
      have hK_comp : HasDerivAt (fun ξ ↦ K (m / ρ ξ)) 0 0 :=
        ((hK_hasDeriv (m / ρ 0) (by rw [hmρ0]; norm_num)).comp 0 hm_div_der).congr_deriv
          (by rw [hmρ0]; norm_num)
      have hcoeff_der : HasDerivAt (fun ξ ↦ m ^ 2 / ρ ξ) (-m ^ 2 * (1 / 10) / ρ 0 ^ 2) 0 :=
        ((hasDerivAt_const (0 : ℝ) (m ^ 2)).div hρ_der (by rw [hρ0]; norm_num)).congr_deriv
          (by ring)
      have hprod : HasDerivAt (fun ξ ↦ (1 / 10) * ((m ^ 2 / ρ ξ) * K (m / ρ ξ)))
          ((1 / 10) * ((-m ^ 2 * (1 / 10) / ρ 0 ^ 2) * K (m / ρ 0) + (m ^ 2 / ρ 0) * 0)) 0 :=
        (hcoeff_der.mul hK_comp).const_mul (1 / 10 : ℝ)
      rw [hloc, hρ0, hprod.deriv, hmρ0, hK_83, hρ0]; dsimp [m]; norm_num
    rw [hlhs_visc, hrhs_visc]; norm_num

end ErratumCounterexample

end Papers.arxiv_2203_02788
