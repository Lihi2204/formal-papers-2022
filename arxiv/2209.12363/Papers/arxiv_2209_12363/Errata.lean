module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristram de Piro, "Equilibria in
   Electrochemistry and Maximal Rates of Reaction", arXiv:2209.12363,
   https://arxiv.org/abs/2209.12363. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2209_12363.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Explicit Counterexamples for Source Discrepancies (`arXiv:2209.12363`)

Machine-checked counterexamples on canonical `Mathlib`, `PaperLib`, and
`Papers.arxiv_2209_12363` carriers witnessing discrepancies in `arXiv:2209.12363` (`2022-09-25`,
`main.tex`) under
standard Lean axioms.

## Main declarations

* `feasible_counterexample_collinear`, `exists_counterexample_all_pos`,
  `standardpressure2_hp0_counterexample`, `standardpressure2_injOn_counterexample`:
  `\label{feasible}` (`main.tex:1077`), `\label{exists}` (`main.tex:1006`), and
  `\label{standardpressure2}` (`main.tex:1099`).
* `vantHoff_levelSetD_log_ne_counterexample`: `\label{van't Hoff,Gibbs-Helmholtz2}`
  (`main.tex:1358, 1364`).
* `eqlines2_exponent_counterexample`, `eqlines2_quasichem_eps_zero_counterexample`:
  `\label{eqlines2}` (`main.tex:1515, 1537`).
* `rates_implicit_sign_counterexample`: `\label{rates}` (`main.tex:1702`) sign along a
  Picard–Lindelöf integral curve of $\nabla Q$.
* `diluteNoInteract_equivalences_counterexample`, `diluteNoInteract_eqlines_counterexample`,
  `zero_remark_nonpos_counterexample`: `\label{proofs}` (`main.tex:2102, 2140`),
  `\label{henrys4}` (`main.tex:3010`), `\label{fugacity4}` (`main.tex:3170`), and
  `\label{zero}` (`main.tex:2893`).
* `henrys9_grad_spurious_P0_counterexample`: `\label{henrys9}` (`main.tex:2567, 2575`).
* `loop_vanishing_counterexample`: Section `\label{path}` loop lemma (`main.tex:3424`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2209_12363

section PathErrata

/-- Counterexample to Lemma `\label{feasible}` (`main.tex:1077`): for $\nu = (1, 1)$, constant
$Q \equiv 1/4$, and $\gamma(t) = (300, 1, (1+t, 1+t))$, $\gamma$ is feasible and lies on $C_{1/4}$
with $dQ/dt = 0$, yet $n_i'(t) = 1 \neq 0$ so $\gamma$ is not a dynamic equilibrium path. -/
theorem feasible_counterexample_collinear :
    let ν : Fin 2 → ℝ := fun _ ↦ 1
    let Q : ℝ → ℝ → ℝ := fun _ _ ↦ 1 / 4
    let γ : ℝ → ℝ × ℝ × (Fin 2 → ℝ) := fun t ↦ (300, 1, fun _ ↦ 1 + t)
    IsFeasiblePath ν Q γ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ((γ t).1, (γ t).2.1) ∈ levelSetC Q (1 / 4)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, derivWithin (fun s ↦ Q (γ s).1 (γ s).2.1) (Set.Icc 0 1) t = 0) ∧
      ¬ IsDynamicEquilibriumPath ν Q γ := by
  let ν : Fin 2 → ℝ := fun _ ↦ 1
  let Q : ℝ → ℝ → ℝ := fun _ _ ↦ 1 / 4
  let γ : ℝ → ℝ × ℝ × (Fin 2 → ℝ) := fun t ↦ (300, 1, fun _ ↦ 1 + t)
  have hγ_diff : DifferentiableOn ℝ γ (Set.Icc 0 1) :=
    ((differentiable_const (300 : ℝ)).prodMk ((differentiable_const (1 : ℝ)).prodMk
      (differentiable_pi.mpr fun _ ↦ (differentiable_const (1 : ℝ)).add differentiable_id)))
      |>.differentiableOn
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin 2,
      derivWithin (fun s ↦ (γ s).2.2 i) (Set.Icc 0 1) t = 1 := fun t ht _ ↦
    ((hasDerivAt_id t).const_add 1).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
  have hfeas : IsFeasiblePath ν Q γ := by
    rw [isFeasiblePath_def]
    refine ⟨hγ_diff, fun t ht ↦ ⟨by norm_num, by norm_num, fun _ ↦ by linarith [ht.1]⟩,
      fun t ht ↦ ⟨1, fun i ↦ by simpa [ν] using hderiv t ht i⟩, fun t ht ↦ ?_⟩
    have hpos : (0 : ℝ) < 1 + t := by linarith [ht.1]
    have hcnt : moleCount (γ t).2.2 = 2 * (1 + t) := by simp [moleCount_def, γ]; ring
    have hfrac : ∀ i : Fin 2, moleFraction (γ t).2.2 i = 1 / 2 := fun i ↦ by
      rw [moleFraction_def, hcnt]; dsimp [γ]; field_simp [hpos.ne']
    simp [Q, activityQuotient_def, hfrac, ν]; norm_num
  refine ⟨hfeas, fun t _ ↦ by simp [mem_levelSetC], fun t ht ↦
    (hasDerivAt_const t (1 / 4 : ℝ)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one t ht), fun hdyn ↦ ?_⟩
  rw [isDynamicEquilibriumPath_def] at hdyn
  have h0 := hdyn.2 0 (left_mem_Icc.mpr zero_le_one) 0
  rw [hderiv 0 (left_mem_Icc.mpr zero_le_one) 0] at h0; norm_num at h0

/-- Counterexample to Lemma `\label{exists}` (`main.tex:1006`): with two species, $\nu = (1, 1)$,
and smooth positive quotient $Q \equiv 1$, every positive composition satisfies
$x_0 x_1 \le 1/4 < 1$, so no feasible path exists at all. -/
theorem exists_counterexample_all_pos :
    let ν : Fin 2 → ℝ := fun _ ↦ 1
    let Q : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    (∀ n : Fin 2 → ℝ, (∀ i, 0 < n i) → activityQuotient (moleFraction n) ν ≤ 1 / 4) ∧
      ¬ ∃ γ : ℝ → ℝ × ℝ × (Fin 2 → ℝ), IsFeasiblePath ν Q γ := by
  let ν : Fin 2 → ℝ := fun _ ↦ 1
  have hbound : ∀ n : Fin 2 → ℝ, (∀ i, 0 < n i) →
      activityQuotient (moleFraction n) ν ≤ 1 / 4 := by
    intro n hn
    have hsum : moleCount n = n 0 + n 1 := by simp [moleCount_def, Fin.sum_univ_two]
    have hden : 0 < n 0 + n 1 := add_pos (hn 0) (hn 1)
    rw [activityQuotient_def, Fin.prod_univ_two]
    simp only [ν, Real.rpow_one, moleFraction_def, hsum]
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hden hden) (by norm_num)]
    nlinarith [sq_nonneg (n 0 - n 1)]
  refine ⟨hbound, ?_⟩
  rintro ⟨γ, hγ⟩
  rw [isFeasiblePath_def] at hγ
  have h0 := left_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)
  have hle := hbound (γ 0).2.2 (hγ.2.1 0 h0).2.2
  have heq := hγ.2.2.2 0 h0
  linarith

end PathErrata

section IdealErrorErrata

/-- Counterexample to `ln(Q(T₂)/Q(T₁)) = ln(Q(T₂))` along $D_c$ in Lemma
`\label{van't Hoff,Gibbs-Helmholtz2}` (`main.tex:1358, 1364`) when $\epsilon(P^\circ) \neq 0$. -/
theorem vantHoff_levelSetD_log_ne_counterexample :
    let R : ℝ := 1
    let T₁ : ℝ := 1
    let T₂ : ℝ := 2
    let P₀ : ℝ := 1
    let P : ℝ := 1
    let ε : ℝ → ℝ := fun _ ↦ 1
    let dG₀ : ℝ → ℝ := fun _ ↦ 0
    let dH₀ : ℝ := 0
    let c : ℝ := 0
    let Q : ℝ → ℝ → ℝ := fun T P' ↦ Real.exp (-ε P' / (R * T))
    let dGdξ : ℝ → ℝ → ℝ := fun T P' ↦ dG₀ T + R * T * Real.log (Q T P') + ε P'
    (T₁, P₀) ∈ levelSetD dGdξ c ∧ (T₂, P) ∈ levelSetD dGdξ c ∧ c = dG₀ T₁ ∧
      (∀ T > 0, HasDerivAt (fun t ↦ dG₀ t / t) (-dH₀ / T ^ 2) T) ∧
      Q T₁ P₀ = Real.exp (-ε P₀ / (R * T₁)) ∧
      Real.log (Q T₂ P / Q T₁ P₀) =
        (1 / R) * (∫ t in T₁..T₂, (dH₀ - c) / t ^ 2) - (ε P / (R * T₂) - ε P₀ / (R * T₁)) ∧
      Real.log (Q T₂ P / Q T₁ P₀) ≠ Real.log (Q T₂ P) ∧
      Real.log (Q T₂ P) ≠
        (1 / R) * (∫ t in T₁..T₂, (dH₀ - c) / t ^ 2) - (ε P / (R * T₂) - ε P₀ / (R * T₁)) := by
  dsimp only
  have hmem : ∀ T > 0, ∀ P' : ℝ,
      (T, P') ∈ levelSetD (fun t _ ↦ (0 : ℝ) + 1 * t * Real.log (Real.exp (-1 / (1 * t))) + 1) 0 :=
    fun T hT _ ↦ by
      rw [mem_levelSetD]; simp only [zero_add, one_mul, Real.log_exp]
      field_simp [hT.ne']; ring
  have hderiv : ∀ T > 0, HasDerivAt (fun t : ℝ ↦ (0 : ℝ) / t) (-0 / T ^ 2) T := fun T _ ↦ by
    simpa using hasDerivAt_const T (0 : ℝ)
  have hlog : Real.log (Real.exp (-1 / ((1 : ℝ) * 2)) / Real.exp (-1 / ((1 : ℝ) * 1))) =
      1 / 2 := by
    rw [Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
    norm_num
  have hlog2 : Real.log (Real.exp (-1 / ((1 : ℝ) * 2))) = -1 / 2 := by rw [Real.log_exp]; norm_num
  have hint : (1 / (1 : ℝ)) * (∫ t in (1 : ℝ)..2, ((0 : ℝ) - 0) / t ^ 2) -
      (1 / ((1 : ℝ) * 2) - 1 / ((1 : ℝ) * 1)) = 1 / 2 := by simp; norm_num
  refine ⟨hmem 1 one_pos 1, hmem 2 two_pos 1, rfl, hderiv, rfl, ?_, ?_, ?_⟩
  · rw [hlog, hint]
  · rw [hlog, hlog2]; norm_num
  · rw [hlog2, hint]; norm_num

/-- Counterexample to `(P' / P'₀)^(ε/(RT₁)) = c * exp(ε(P'))` in Lemma `\label{eqlines2}`
(`main.tex:1515`), which omits `1 / (R * T₁)` in the exponent of `exp(ε(P'))`. -/
theorem eqlines2_exponent_counterexample :
    let R : ℝ := 1
    let T₁ : ℝ := 2
    let eps : ℝ := 1
    let P'₀ : ℝ := 1
    let P' : ℝ := Real.exp 2
    let ε_err : ℝ → ℝ := fun _ ↦ 2
    let c : ℝ := 1
    let Q : ℝ → ℝ → ℝ :=
      fun T P'' ↦ Real.exp ((eps * Real.log (P'' / P'₀) - ε_err P'') / (R * T))
    Q T₁ P' = (P' / P'₀) ^ (eps / (R * T₁)) * Real.exp (-ε_err P' / (R * T₁)) ∧
      Q T₁ P' = c ∧
      (P' / P'₀) ^ (eps / (R * T₁)) = c * Real.exp (ε_err P' / (R * T₁)) ∧
      (P' / P'₀) ^ (eps / (R * T₁)) ≠ c * Real.exp (ε_err P') := by
  dsimp only
  have hrpow : (Real.exp 2 / (1 : ℝ)) ^ ((1 : ℝ) / (1 * 2)) = Real.exp 1 := by
    rw [Real.rpow_def_of_pos (by simp [Real.exp_pos])]; simp
  refine ⟨?_, by simp, ?_, ?_⟩
  · rw [hrpow, ← Real.exp_add]; simp
  · rw [hrpow]; simp
  · rw [hrpow, one_mul, ne_eq, Real.exp_eq_exp]; norm_num

/-- Counterexample to the `ε = 0` quasi-chemical path equation `lam + eps * ln P' + β * T₁ = c`
in Lemma `\label{eqlines2}` (`main.tex:1537`), which drops `sig * ln T₁`. -/
theorem eqlines2_quasichem_eps_zero_counterexample :
    let eps : ℝ := 0
    let lam : ℝ := 0
    let β : ℝ := 1
    let sig : ℝ := 1
    let T₁ : ℝ := Real.exp 1
    let P' : ℝ := 1
    let dGdξ : ℝ → ℝ → ℝ := fun T P'' ↦ lam + eps * Real.log P'' + β * T + sig * Real.log T
    let c : ℝ := lam + β * T₁ + sig * Real.log T₁
    (∀ T P'' : ℝ, dGdξ T P'' = lam + β * T + sig * Real.log T) ∧
      (T₁, P') ∈ levelSetD dGdξ c ∧
      lam + β * T₁ + sig * Real.log T₁ ≠ lam + eps * Real.log P' + β * T₁ := by
  refine ⟨fun T P'' ↦ by simp, ?_, ?_⟩
  · rw [mem_levelSetD]; simp
  · simp

/-- Counterexample to the sign `-T^2/2 + c` in the separated implicit ODE solution of Lemma
`\label{rates}` (`main.tex:1702`): along an actual $C^1$ integral curve $\gamma(t) = (T(t), P(t))$
of $\nabla Q$ through $(1, e)$ in $Q > 0$, $|\nabla Q| > 1$ (for $R = \epsilon = P^\circ = 1$,
$\epsilon_{\mathrm{err}} \equiv 0$), $\int^P (-p \ln p)\,dp + T^2/2$ has derivative $-2e \neq 0$
at $0$ and is non-constant on every neighborhood of $0$, whereas $\int^P (-p \ln p)\,dp - T^2/2$
is constant on a neighborhood of $0$. -/
theorem rates_implicit_sign_counterexample :
    let R : ℝ := 1
    let eps : ℝ := 1
    let P₀ : ℝ := 1
    let ε_err : ℝ → ℝ := fun _ ↦ 0
    let Q : ℝ × ℝ → ℝ :=
      fun q ↦ (q.2 / P₀) ^ (eps / (R * q.1)) * Real.exp (-ε_err q.2 / (R * q.1))
    let T_pt : ℝ := 1
    let P_pt : ℝ := Real.exp 1
    0 < Q (T_pt, P_pt) ∧
      1 < partialFst Q (T_pt, P_pt) ^ 2 + partialSnd Q (T_pt, P_pt) ^ 2 ∧
      partialFst Q (T_pt, P_pt) = -Q (T_pt, P_pt) ∧
      partialSnd Q (T_pt, P_pt) = Q (T_pt, P_pt) / P_pt ∧
      ((-P_pt * Real.log (P_pt / P₀)) * partialSnd Q (T_pt, P_pt) +
        T_pt * partialFst Q (T_pt, P_pt)) ≠ 0 ∧
      ((-P_pt * Real.log (P_pt / P₀)) * partialSnd Q (T_pt, P_pt) -
        T_pt * partialFst Q (T_pt, P_pt)) = 0 ∧
      ∃ γ : ℝ → ℝ × ℝ, γ 0 = (T_pt, P_pt) ∧ ∃ δ > 0,
        (∀ t ∈ Set.Ioo (-δ) δ, 0 < (γ t).1 ∧ 0 < (γ t).2 ∧
          HasDerivAt γ (partialFst Q (γ t), partialSnd Q (γ t)) t) ∧
        (¬ ∃ δ₁ > 0, ∃ c : ℝ, ∀ t ∈ Set.Ioo (-δ₁) δ₁,
          (∫ p in (1 : ℝ)..(γ t).2, -p * Real.log p) = -(γ t).1 ^ 2 / 2 + c) ∧
        (∃ c : ℝ, ∀ t ∈ Set.Ioo (-δ) δ,
          (∫ p in (1 : ℝ)..(γ t).2, -p * Real.log p) = (γ t).1 ^ 2 / 2 + c) := by
  let Q : ℝ × ℝ → ℝ :=
    fun q ↦ (q.2 / 1) ^ ((1 : ℝ) / (1 * q.1)) * Real.exp (-(fun _ : ℝ ↦ (0 : ℝ)) q.2 / (1 * q.1))
  let gradQ : ℝ × ℝ → ℝ × ℝ := fun q ↦
    (-Real.log q.2 / q.1 ^ 2 * Real.exp (Real.log q.2 / q.1),
     Real.exp (Real.log q.2 / q.1) / (q.1 * q.2))
  have hQ_eq : ∀ {T P : ℝ}, 0 < T → 0 < P → Q (T, P) = Real.exp (Real.log P / T) := by
    intro T P _ hP
    simp only [Q, div_one, neg_zero, zero_div, Real.exp_zero, mul_one, one_mul]
    rw [Real.rpow_def_of_pos hP, mul_one_div]
  have hgrad_eq : ∀ q ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
      (partialFst Q q, partialSnd Q q) = gradQ q := by
    rintro ⟨T, P⟩ ⟨hT, hP⟩
    have hfst : partialFst Q (T, P) = -Real.log P / T ^ 2 * Real.exp (Real.log P / T) := by
      have hev : (fun x : ℝ ↦ Q (x, P)) =ᶠ[𝓝 T] fun x ↦ Real.exp (Real.log P / x) := by
        filter_upwards [Ioi_mem_nhds hT] with x hx; exact hQ_eq hx hP
      have hd_inv : HasDerivAt (fun x : ℝ ↦ Real.log P / x) (-Real.log P / T ^ 2) T := by
        simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv hT.ne').const_mul (Real.log P)
      have hd_exp : HasDerivAt (fun x : ℝ ↦ Real.exp (Real.log P / x))
          (-Real.log P / T ^ 2 * Real.exp (Real.log P / T)) T := by
        simpa [mul_comm] using hd_inv.exp
      rw [partialFst_congr_of_eventuallyEq (G := fun q : ℝ × ℝ ↦ Real.exp (Real.log q.2 / q.1)) hev,
        partialFst_def, hd_exp.deriv]
    have hsnd : partialSnd Q (T, P) = Real.exp (Real.log P / T) / (T * P) := by
      have hev : (fun y : ℝ ↦ Q (T, y)) =ᶠ[𝓝 P] fun y ↦ Real.exp (Real.log y / T) := by
        filter_upwards [Ioi_mem_nhds hP] with y hy; exact hQ_eq hT hy
      have hd_exp : HasDerivAt (fun y : ℝ ↦ Real.exp (Real.log y / T))
          (Real.exp (Real.log P / T) * (P⁻¹ / T)) P :=
        ((Real.hasDerivAt_log hP.ne').div_const T).exp
      have hsimp : Real.exp (Real.log P / T) * (P⁻¹ / T) =
          Real.exp (Real.log P / T) / (T * P) := by field_simp [hT.ne', hP.ne']
      rw [partialSnd_congr_of_eventuallyEq (G := fun q : ℝ × ℝ ↦ Real.exp (Real.log q.2 / q.1)) hev,
        partialSnd_def, hd_exp.deriv, hsimp]
    exact Prod.ext hfst hsnd
  have hpt_mem : (1, Real.exp 1) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := ⟨one_pos, Real.exp_pos 1⟩
  have hQ_pt : Q (1, Real.exp 1) = Real.exp 1 := by rw [hQ_eq one_pos (Real.exp_pos 1)]; simp
  have hfst_pt : partialFst Q (1, Real.exp 1) = -Q (1, Real.exp 1) := by
    simpa [gradQ, hQ_pt] using congrArg Prod.fst (hgrad_eq (1, Real.exp 1) hpt_mem)
  have hsnd_pt : partialSnd Q (1, Real.exp 1) = Q (1, Real.exp 1) / Real.exp 1 := by
    simpa [gradQ, hQ_pt] using congrArg Prod.snd (hgrad_eq (1, Real.exp 1) hpt_mem)
  have hnorm_gt : 1 < partialFst Q (1, Real.exp 1) ^ 2 + partialSnd Q (1, Real.exp 1) ^ 2 := by
    rw [hfst_pt, hsnd_pt, hQ_pt]; simp only [div_self (Real.exp_pos 1).ne', neg_sq]
    have hexp : (1 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    nlinarith
  have halg_ne : ((-Real.exp 1 * Real.log (Real.exp 1 / 1)) * partialSnd Q (1, Real.exp 1) +
      1 * partialFst Q (1, Real.exp 1)) ≠ 0 := by
    rw [hfst_pt, hsnd_pt, hQ_pt]
    simp only [div_one, Real.log_exp, one_mul, div_self (Real.exp_pos 1).ne']
    linarith [Real.exp_pos 1]
  have halg_eq : ((-Real.exp 1 * Real.log (Real.exp 1 / 1)) * partialSnd Q (1, Real.exp 1) -
      1 * partialFst Q (1, Real.exp 1)) = 0 := by
    rw [hfst_pt, hsnd_pt, hQ_pt]
    simp only [div_one, Real.log_exp, one_mul, div_self (Real.exp_pos 1).ne']; ring
  have hcd_grad : ContDiffAt ℝ 1 gradQ (1, Real.exp 1) := by
    have hlog : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ Real.log q.2) (1, Real.exp 1) :=
      (Real.contDiffAt_log.mpr (Real.exp_pos 1).ne').comp (1, Real.exp 1) contDiffAt_snd
    have hexp : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ Real.exp (Real.log q.2 / q.1)) (1, Real.exp 1) :=
      (hlog.div contDiffAt_fst one_ne_zero).exp
    have hc1 := ((hlog.neg.div (contDiffAt_fst.pow 2) (by norm_num)).mul hexp)
    have hc2 := hexp.div (contDiffAt_fst.mul contDiffAt_snd)
      (mul_ne_zero one_ne_zero (Real.exp_pos 1).ne')
    exact hc1.prodMk hc2
  obtain ⟨γ, hγ0, ε, hεpos, hγ_ode⟩ :=
    hcd_grad.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hopen : IsOpen (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := isOpen_Ioi.prod isOpen_Ioi
  have hγ_cont0 : ContinuousAt γ 0 :=
    (hγ_ode 0 ⟨by linarith, by linarith⟩).continuousAt
  obtain ⟨δ₀, hδ₀pos, hball⟩ := Metric.mem_nhds_iff.mp
    (hγ_cont0.preimage_mem_nhds (hopen.mem_nhds (hγ0.symm ▸ hpt_mem)))
  set δ : ℝ := min ε δ₀
  have hδpos : 0 < δ := lt_min hεpos hδ₀pos
  have hγ_in : ∀ t ∈ Set.Ioo (-δ) δ, γ t ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := fun t ht ↦ by
    refine hball ?_; rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
    have hle : δ ≤ δ₀ := min_le_right _ _; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hγ_ode_sub : ∀ t ∈ Set.Ioo (-δ) δ,
      HasDerivAt γ (partialFst Q (γ t), partialSnd Q (γ t)) t := fun t ht ↦ by
    have hd := hγ_ode t ⟨by linarith [ht.1, min_le_left ε δ₀], by linarith [ht.2, min_le_left ε δ₀]⟩
    rwa [← hgrad_eq (γ t) (hγ_in t ht)] at hd
  have hcont_int : ContinuousOn (fun p : ℝ ↦ -p * Real.log p) (Set.Ioi 0) :=
    (continuous_id.neg.continuousOn).mul (Real.continuousOn_log.mono fun _ hx ↦ hx.ne')
  have hint_deriv : ∀ {t : ℝ}, t ∈ Set.Ioo (-δ) δ →
      HasDerivAt (fun s ↦ ∫ p in (1 : ℝ)..(γ s).2, -p * Real.log p)
        (-(γ t).2 * Real.log (γ t).2 * partialSnd Q (γ t)) t := fun {t} ht ↦ by
    have hPpos : (γ t).2 ∈ Set.Ioi (0 : ℝ) := (hγ_in t ht).2
    have hci : ContinuousOn (fun p : ℝ ↦ -p * Real.log p) (Set.uIcc 1 (γ t).2) :=
      hcont_int.mono ((convex_Ioi (0 : ℝ)).ordConnected.uIcc_subset one_pos hPpos)
    have hF_deriv := intervalIntegral.integral_hasDerivAt_right hci.intervalIntegrable
      (hcont_int.stronglyMeasurableAtFilter isOpen_Ioi (γ t).2 hPpos)
      (hcont_int.continuousAt (isOpen_Ioi.mem_nhds hPpos))
    have hP_deriv : HasDerivAt (fun s ↦ (γ s).2) (partialSnd Q (γ t)) t := by
      simpa [Function.comp_def] using (hasFDerivAt_snd (𝕜 := ℝ)).comp_hasDerivAt t (hγ_ode_sub t ht)
    simpa [Function.comp_def] using hF_deriv.comp t hP_deriv
  have hT2_deriv : ∀ {t : ℝ}, t ∈ Set.Ioo (-δ) δ →
      HasDerivAt (fun s ↦ (γ s).1 ^ 2 / 2) ((γ t).1 * partialFst Q (γ t)) t := fun {t} ht ↦ by
    have hT_deriv : HasDerivAt (fun s ↦ (γ s).1) (partialFst Q (γ t)) t := by
      simpa [Function.comp_def] using (hasFDerivAt_fst (𝕜 := ℝ)).comp_hasDerivAt t (hγ_ode_sub t ht)
    convert (hT_deriv.pow 2).div_const 2 using 1; ring
  refine ⟨show 0 < Q (1, Real.exp 1) by rw [hQ_pt]; exact Real.exp_pos 1, hnorm_gt, hfst_pt,
    hsnd_pt, halg_ne, halg_eq, γ, hγ0, δ, hδpos,
    fun t ht ↦ ⟨(hγ_in t ht).1, (hγ_in t ht).2, hγ_ode_sub t ht⟩, ?_, ?_⟩
  · rintro ⟨δ₁, hδ₁pos, c, hc⟩
    have hd_sum := (hint_deriv ⟨neg_lt_zero.mpr hδpos, hδpos⟩).add
      (hT2_deriv ⟨neg_lt_zero.mpr hδpos, hδpos⟩)
    have hev : (fun _ : ℝ ↦ c) =ᶠ[𝓝 0]
        fun s ↦ (∫ p in (1 : ℝ)..(γ s).2, -p * Real.log p) + (γ s).1 ^ 2 / 2 := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ₁pos) hδ₁pos] with s hs; linarith [hc s hs]
    have heq := (hd_sum.congr_of_eventuallyEq hev).unique (hasDerivAt_const 0 c)
    have hval : -(γ 0).2 * Real.log (γ 0).2 * partialSnd Q (γ 0) +
        (γ 0).1 * partialFst Q (γ 0) = -2 * Real.exp 1 := by
      rw [hγ0, hfst_pt, hsnd_pt, hQ_pt]
      simp only [Real.log_exp, div_self (Real.exp_pos 1).ne']; ring
    rw [hval] at heq; linarith [Real.exp_pos 1]
  · have hd_diff : ∀ t ∈ Set.Ioo (-δ) δ,
        HasDerivAt (fun s ↦ (∫ p in (1 : ℝ)..(γ s).2, -p * Real.log p) - (γ s).1 ^ 2 / 2) 0 t :=
      fun t ht ↦ by
        have hd := (hint_deriv ht).sub (hT2_deriv ht)
        have h1 := congrArg Prod.fst (hgrad_eq (γ t) (hγ_in t ht))
        have h2 := congrArg Prod.snd (hgrad_eq (γ t) (hγ_in t ht))
        dsimp [gradQ] at h1 h2
        have hzero : -(γ t).2 * Real.log (γ t).2 * partialSnd Q (γ t) -
            (γ t).1 * partialFst Q (γ t) = 0 := by
          rw [h1, h2]; field_simp [(hγ_in t ht).1.ne', (hγ_in t ht).2.ne']; ring
        rwa [hzero] at hd
    have hconst : ∀ t ∈ Set.Ioo (-δ) δ,
        (∫ p in (1 : ℝ)..(γ t).2, -p * Real.log p) - (γ t).1 ^ 2 / 2 =
          (∫ p in (1 : ℝ)..(γ 0).2, -p * Real.log p) - (γ 0).1 ^ 2 / 2 := fun t ht ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-δ) δ).isPreconnected
        (fun s hs ↦ (hd_diff s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ (hd_diff s hs).deriv) ht ⟨neg_lt_zero.mpr hδpos, hδpos⟩
    refine ⟨(∫ p in (1 : ℝ)..(γ 0).2, -p * Real.log p) - (γ 0).1 ^ 2 / 2, fun t ht ↦ ?_⟩
    linarith [hconst t ht]

end IdealErrorErrata

section DiluteAndLoopErrata

/-- Counterexample to the spurious `P₀` factor in `∂Q/∂P` and `dP/dT` of Lemma `\label{henrys9}`
(`main.tex:2567, 2575`). -/
theorem henrys9_grad_spurious_P0_counterexample :
    let P₀ : ℝ := 2
    let eps : ℝ := 1
    let R : ℝ := 1
    let T : ℝ := 1
    let P : ℝ := 1
    let ε_err : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let Q : ℝ × ℝ → ℝ :=
      fun q ↦ Real.exp ((eps * Real.log (q.2 / P₀) - ε_err q.1 q.2) / (R * q.1))
    Q (T, P) = 1 / 2 ∧
      partialSnd Q (T, P) = 1 / 2 ∧
      partialSnd Q (T, P) = (eps / (R * T * P) -
        partialSnd (Function.uncurry ε_err) (T, P) / (R * T)) * Q (T, P) ∧
      partialSnd Q (T, P) ≠ (eps * P₀ / (R * T * P) -
        partialSnd (Function.uncurry ε_err) (T, P) / (R * T)) * Q (T, P) ∧
      partialSnd Q (T, P) / partialFst Q (T, P) ≠
        (eps * T * P₀ - P * T * partialSnd (Function.uncurry ε_err) (T, P)) /
          (-eps * P * Real.log (P / P₀) + P * ε_err T P -
            P * T * partialFst (Function.uncurry ε_err) (T, P)) := by
  let Q : ℝ × ℝ → ℝ := fun q ↦ Real.exp ((1 * Real.log (q.2 / 2) - 0) / (1 * q.1))
  have hQ_pt : Q (1, 1) = 1 / 2 := by
    simp only [Q, one_mul, sub_zero, div_one]; exact Real.exp_log (by norm_num)
  have hsnd_pt : partialSnd Q (1, 1) = 1 / 2 := by
    have hev : (fun y : ℝ ↦ Q (1, y)) =ᶠ[𝓝 1] fun y ↦ y / 2 := by
      filter_upwards [Ioi_mem_nhds zero_lt_one] with y hy
      simp only [Q, one_mul, sub_zero, div_one]; exact Real.exp_log (div_pos hy two_pos)
    have hd : HasDerivAt (fun y : ℝ ↦ y / 2) (1 / 2) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).div_const 2
    rw [partialSnd_congr_of_eventuallyEq (G := fun q : ℝ × ℝ ↦ q.2 / 2) hev,
      partialSnd_def, hd.deriv]
  have hfst_pt : partialFst Q (1, 1) = Real.log 2 / 2 := by
    have hev : (fun x : ℝ ↦ Q (x, 1)) =ᶠ[𝓝 1] fun x ↦ Real.exp (Real.log (1 / 2) / x) := by
      filter_upwards with x; simp [Q]
    have hd_inv : HasDerivAt (fun x : ℝ ↦ Real.log (1 / 2) / x) (-Real.log (1 / 2)) 1 := by
      simpa [div_eq_mul_inv] using (hasDerivAt_inv one_ne_zero).const_mul (Real.log (1 / 2))
    have hd_exp : HasDerivAt (fun x : ℝ ↦ Real.exp (Real.log (1 / 2) / x))
        (Real.exp (Real.log (1 / 2) / 1) * -Real.log (1 / 2)) 1 := hd_inv.exp
    rw [partialFst_congr_of_eventuallyEq
        (G := fun q : ℝ × ℝ ↦ Real.exp (Real.log (1 / 2) / q.1)) hev,
      partialFst_def, hd_exp.deriv, div_one, Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2),
      one_div, Real.log_inv, neg_neg]; ring
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  refine ⟨hQ_pt, hsnd_pt, ?_, ?_, ?_⟩
  · dsimp only
    rw [hsnd_pt, show Function.uncurry (fun _ _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 from rfl,
      partialSnd_const]; simp [Real.exp_neg, Real.exp_log two_pos]
  · dsimp only
    rw [hsnd_pt, show Function.uncurry (fun _ _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 from rfl,
      partialSnd_const]; simp [Real.exp_neg, Real.exp_log two_pos]
  · dsimp only
    rw [hsnd_pt, hfst_pt, show Function.uncurry (fun _ _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 from rfl,
      partialSnd_const, partialFst_const, one_div, Real.log_inv]
    intro h
    have heq : (1 / 2 : ℝ) / (Real.log 2 / 2) = 2 / Real.log 2 := by simpa using h
    have hl : (1 / 2 : ℝ) / (Real.log 2 / 2) = 1 / Real.log 2 := by field_simp [hlog2]
    rw [hl, div_eq_div_iff hlog2 hlog2] at heq; nlinarith [Real.log_pos one_lt_two]

/-- Counterexample to the Section `\label{path}` loop lemma (`main.tex:3424`): for $\lambda = 1$,
$\beta = 1$, $\epsilon = \sigma = 0$ ($F(T, P) = 1 + T$), along the positive loop $T(t) = 2 +
\cos(2\pi t)$, $P(t) = 2 + \sin(2\pi t)$ with $\xi(t) = t - \frac{3}{\pi}\sin(2\pi t)$,
$\int_0^1 F(T(t), P(t))\,\xi'(t)\,dt = 0$ yet $\xi(1) - \xi(0) = 1 \neq 0$. -/
theorem loop_vanishing_counterexample :
    let T : ℝ → ℝ := fun t ↦ 2 + Real.cos (2 * Real.pi * t)
    let P : ℝ → ℝ := fun t ↦ 2 + Real.sin (2 * Real.pi * t)
    let ξ : ℝ → ℝ := fun t ↦ t - (3 / Real.pi) * Real.sin (2 * Real.pi * t)
    let F : ℝ × ℝ → ℝ := fun q ↦ 1 + q.1
    T 1 = T 0 ∧ P 1 = P 0 ∧ (∀ t : ℝ, 0 < T t ∧ 0 < P t) ∧
      (∫ t in (0 : ℝ)..1, F (T t, P t) * deriv ξ t) = 0 ∧
      ξ 1 - ξ 0 = 1 ∧ ξ 1 - ξ 0 ≠ 0 := by
  let T : ℝ → ℝ := fun t ↦ 2 + Real.cos (2 * Real.pi * t)
  let ξ : ℝ → ℝ := fun t ↦ t - (3 / Real.pi) * Real.sin (2 * Real.pi * t)
  let F : ℝ × ℝ → ℝ := fun q ↦ 1 + q.1
  have hderiv_ξ : ∀ t : ℝ, deriv ξ t = 1 - 6 * Real.cos (2 * Real.pi * t) := fun t ↦ by
    have hmul : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have hsub : HasDerivAt ξ (1 - (3 / Real.pi) * (Real.cos (2 * Real.pi * t) * (2 * Real.pi))) t :=
      (hasDerivAt_id t).sub (hmul.sin.const_mul (3 / Real.pi))
    have hval : 1 - (3 / Real.pi) * (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) =
        1 - 6 * Real.cos (2 * Real.pi * t) := by field_simp; ring
    rw [hsub.deriv, hval]
  let H : ℝ → ℝ := fun t ↦
    -(17 / (2 * Real.pi)) * Real.sin (2 * Real.pi * t) -
      (3 / (4 * Real.pi)) * Real.sin (4 * Real.pi * t)
  have hH : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt H (F (T t, 2 + Real.sin (2 * Real.pi * t)) * deriv ξ t) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have h2 : HasDerivAt (fun s : ℝ ↦ 4 * Real.pi * s) (4 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (4 * Real.pi)
    have hcomb := (h1.sin.const_mul (-(17 / (2 * Real.pi)))).sub
      (h2.sin.const_mul (3 / (4 * Real.pi)))
    have hcos4 : Real.cos (4 * Real.pi * t) = 2 * Real.cos (2 * Real.pi * t) ^ 2 - 1 := by
      rw [show 4 * Real.pi * t = 2 * (2 * Real.pi * t) by ring, Real.cos_two_mul]
    have hred : -(17 / (2 * Real.pi)) * (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) -
        (3 / (4 * Real.pi)) * (Real.cos (4 * Real.pi * t) * (4 * Real.pi)) =
        -17 * Real.cos (2 * Real.pi * t) - 3 * Real.cos (4 * Real.pi * t) := by field_simp
    have hval : -(17 / (2 * Real.pi)) * (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) -
        (3 / (4 * Real.pi)) * (Real.cos (4 * Real.pi * t) * (4 * Real.pi)) =
        F (T t, 2 + Real.sin (2 * Real.pi * t)) * deriv ξ t := by
      rw [hred, hderiv_ξ t, hcos4]; simp only [F, T]; ring
    rwa [hval] at hcomb
  have hint_cont :
      Continuous (fun t : ℝ ↦ F (T t, 2 + Real.sin (2 * Real.pi * t)) * deriv ξ t) := by
    have heq : (fun t : ℝ ↦ F (T t, 2 + Real.sin (2 * Real.pi * t)) * deriv ξ t) =
        fun t ↦ (3 + Real.cos (2 * Real.pi * t)) * (1 - 6 * Real.cos (2 * Real.pi * t)) := by
      ext t; rw [hderiv_ξ t]; simp only [F, T]; ring
    rw [heq]
    have hc : Continuous (fun t : ℝ ↦ Real.cos (2 * Real.pi * t)) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_id)
    exact (continuous_const.add hc).mul (continuous_const.sub (continuous_const.mul hc))
  have hint : (∫ t in (0 : ℝ)..1, F (T t, 2 + Real.sin (2 * Real.pi * t)) * deriv ξ t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH (hint_cont.intervalIntegrable 0 1)]
    have hs4 : Real.sin (4 * Real.pi) = 0 := by
      rw [show (4 : ℝ) * Real.pi = 2 * Real.pi + 2 * Real.pi by ring, Real.sin_add,
        Real.sin_two_pi]; simp
    simp [H, hs4]
  refine ⟨by simp, by simp, fun t ↦ ⟨by linarith [Real.neg_one_le_cos (2 * Real.pi * t)],
    by linarith [Real.neg_one_le_sin (2 * Real.pi * t)]⟩, hint, by simp, by simp⟩

/-- Counterexample showing `←` in `\label{standardpressure2}` (`main.tex:1099`) fails on a
vertical component `{3} ×ˢ Ioi 0` of `levelSetC Q (1 / 3)` without assuming at least one point is
in chemical equilibrium (`hp₀`). -/
theorem standardpressure2_hp0_counterexample :
    let Q : ℝ → ℝ → ℝ := fun T _ ↦ 1 / T
    let dG₀ : ℝ → ℝ := fun T ↦ T ^ 2
    let R : ℝ := 1
    let dGdξ : ℝ → ℝ → ℝ := fun T P ↦ dG₀ T + R * T * Real.log (Q T P)
    let C' : Set (ℝ × ℝ) := {3} ×ˢ Set.Ioi 0
    C' ⊆ levelSetC Q (1 / 3) ∧ Set.InjOn (fun T ↦ dG₀ T / T) (Set.Ioi 0) ∧
      (∃ T₀ : ℝ, ∀ p ∈ C', p.1 = T₀) ∧ ¬ ∀ p ∈ C', IsChemicalEquilibrium dGdξ p.1 p.2 := by
  intro Q dG₀ R dGdξ C'
  refine ⟨fun p hp ↦ by rw [mem_levelSetC]; simp only [C', Set.mem_prod,
      Set.mem_singleton_iff] at hp; simp [Q, hp.1],
    fun T₁ hT₁ T₂ hT₂ h ↦ by
      dsimp only [dG₀] at h
      have h1 : T₁ ^ 2 / T₁ = T₁ := by field_simp [hT₁.ne']
      have h2 : T₂ ^ 2 / T₂ = T₂ := by field_simp [hT₂.ne']
      linarith,
    ⟨3, fun p hp ↦ (Set.mem_prod.mp hp).1⟩, fun hchem ↦ ?_⟩
  have hmem : (3, (1 : ℝ)) ∈ C' := ⟨rfl, one_pos⟩
  have h0 := (isChemicalEquilibrium_def dGdξ 3 1).mp (hchem (3, 1) hmem)
  have hlog : Real.log 3 ≤ 2 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  have heq : dGdξ 3 1 = 9 - 3 * Real.log 3 := by
    simp only [dGdξ, dG₀, R, Q, one_div, Real.log_inv]; ring
  linarith

/-- Counterexample showing global non-constancy of `ΔG°(T) / T` (without injectivity `InjOn`) is
insufficient in `\label{standardpressure2}` (`main.tex:1099`): along the connected segment
`D' = Ioo 1 2 ×ˢ {1} ⊆ chemEqLocus dGdξ`, `Q ≡ 1` is constant yet `T` varies over `(1, 2)`. -/
theorem standardpressure2_injOn_counterexample :
    let dG₀ : ℝ → ℝ := fun T ↦ T * max 0 (T - 2)
    let Q : ℝ → ℝ → ℝ := fun T _ ↦ Real.exp (-max 0 (T - 2))
    let R : ℝ := 1
    let dGdξ : ℝ → ℝ → ℝ := fun T P ↦ dG₀ T + R * T * Real.log (Q T P)
    let D' : Set (ℝ × ℝ) := Set.Ioo (1 : ℝ) 2 ×ˢ {1}
    D' ⊆ chemEqLocus dGdξ ∧ (∀ p ∈ D', 0 < p.1 ∧ 0 < Q p.1 p.2) ∧
      (∃ T₁ > 0, ∃ T₂ > 0, dG₀ T₁ / T₁ ≠ dG₀ T₂ / T₂) ∧ (∀ p ∈ D', Q p.1 p.2 = 1) ∧
      ¬ ∃ T₀ : ℝ, ∀ p ∈ D', p.1 = T₀ := by
  intro dG₀ Q R dGdξ D'
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ⟨by linarith [hp.1.1], Real.exp_pos _⟩,
    ⟨1, one_pos, 3, by norm_num, by norm_num [dG₀]⟩, fun p hp ↦ ?_, ?_⟩
  · have hm : max 0 (p.1 - 2) = 0 := max_eq_left (by linarith [hp.1.2])
    rw [mem_chemEqLocus, isChemicalEquilibrium_def]
    simp [dGdξ, dG₀, Q, hm]
  · have hm : max 0 (p.1 - 2) = 0 := max_eq_left (by linarith [hp.1.2])
    simp [Q, hm]
  · rintro ⟨T₀, hT₀⟩
    have h1 := hT₀ (5 / 4, 1) ⟨⟨by norm_num, by norm_num⟩, rfl⟩
    have h2 := hT₀ (7 / 4, 1) ⟨⟨by norm_num, by norm_num⟩, rfl⟩
    dsimp at h1 h2; linarith

/-- Counterexample refuting `Q(T, P) = a₀(T, P)` and `E - E° = -RT ln(a₀(T, P°))/(2F)` in
`\label{proofs}` [`equivalences`] (`main.tex:2102`), `\label{henrys4}` (`main.tex:3010`), and
`\label{fugacity4}` (`main.tex:3170`) when `a₀(T, P°) ≠ 1`. -/
theorem diluteNoInteract_equivalences_counterexample :
    let dG_chem : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let Q : ℝ → ℝ → ℝ := fun _ P' ↦ Real.exp (1 - P')
    let a₀ : ℝ → ℝ → ℝ := fun _ P' ↦ Real.exp (-P')
    let dG₀ : ℝ → ℝ := fun _ ↦ -1
    let E : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let E₀ : ℝ → ℝ := fun _ ↦ 0
    let R : ℝ := 1
    let F : ℝ := 1
    let T : ℝ := 1
    let P₀ : ℝ := 1
    let P : ℝ := 2
    Q T P₀ = 1 ∧ 0 < Q T P ∧ 0 < a₀ T P ∧ 0 < a₀ T P₀ ∧
      (∀ P' : ℝ, dG_chem T P' = dG₀ T + R * T * Real.log (Q T P' / a₀ T P')) ∧
      dG_chem T P + 2 * E T P * F = 0 ∧ dG_chem T P₀ + 2 * E₀ T * F = 0 ∧
      IsChemicalEquilibrium dG_chem T P₀ ∧ IsChemicalEquilibrium dG_chem T P ∧
      Q T P ≠ a₀ T P ∧ E T P - E₀ T ≠ -(R * T * Real.log (a₀ T P₀)) / (2 * F) := by
  refine ⟨by norm_num, Real.exp_pos _, Real.exp_pos _, Real.exp_pos _, fun P' ↦ ?_,
    by norm_num, by norm_num, by simp [isChemicalEquilibrium_def],
    by simp [isChemicalEquilibrium_def], ?_, ?_⟩
  · rw [← Real.exp_sub, Real.log_exp]; ring
  · rw [ne_eq, Real.exp_eq_exp]; norm_num
  · simp [Real.log_exp]

/-- Counterexample refuting `Q(T₂, P') = exp(ε ln(P'/P°)/(R T₂)) a₀(T₂, P')` and
`β = (ΔG°(T₁) - ΔH°)/T₁` in `\label{proofs}` [`eqlines`, `ε ≠ 0`] (`main.tex:2140`),
`\label{henrys4}` (`main.tex:3010`), and `\label{fugacity4}` (`main.tex:3170`) when
`a₀(T, P°) ≠ 1`. -/
theorem diluteNoInteract_eqlines_counterexample :
    let dGdξ : ℝ → ℝ → ℝ := fun _ P' ↦ Real.log P'
    let Q : ℝ → ℝ → ℝ := fun T P' ↦ P' ^ (1 / T)
    let a₀ : ℝ → ℝ → ℝ := fun _ _ ↦ 1 / 2
    let dG₀ : ℝ → ℝ := fun T ↦ -(T * Real.log 2)
    let dS₀ : ℝ → ℝ := fun _ ↦ Real.log 2
    let lam : ℝ := 0
    let eps : ℝ := 1
    let β : ℝ := 0
    let sig : ℝ := 0
    let dH₀ : ℝ := 0
    let R : ℝ := 1
    let P₀ : ℝ := 1
    let T₁ : ℝ := 1
    let T₂ : ℝ := 1
    let P' : ℝ := 2
    (∀ T > 0, ∀ P'' > 0, dGdξ T P'' = lam + eps * Real.log P'' + β * T + sig * Real.log T) ∧
      (∀ T > 0, Q T P₀ = 1) ∧ (∀ T > 0, ∀ P'' > 0, 0 < Q T P'') ∧
      (∀ T > 0, ∀ P'' > 0, 0 < a₀ T P'') ∧
      (∀ T > 0, ∀ P'' > 0, dGdξ T P'' = dG₀ T + R * T * Real.log (Q T P'' / a₀ T P'')) ∧
      (∀ T > 0, HasDerivAt dG₀ (-dS₀ T) T) ∧ (∀ T > 0, dH₀ = dG₀ T + T * dS₀ T) ∧
      Q T₂ P' ≠ Real.exp (eps * Real.log (P' / P₀) / (R * T₂)) * a₀ T₂ P' ∧
      β ≠ (dG₀ T₁ - dH₀) / T₁ := by
  intro dGdξ Q a₀ dG₀ dS₀ lam eps β sig dH₀ R P₀ T₁ T₂ P'
  refine ⟨fun T _ P'' _ ↦ by simp [dGdξ, lam, eps, β, sig],
    fun T _ ↦ by simp [Q, P₀], fun T _ P'' hP'' ↦ Real.rpow_pos_of_pos hP'' _,
    fun T _ P'' _ ↦ by norm_num [a₀], fun T hT P'' hP'' ↦ ?_, fun T _ ↦ ?_,
    fun T _ ↦ by dsimp [dH₀, dG₀, dS₀]; ring, ?_, ?_⟩
  · dsimp only [dGdξ, Q, a₀, dG₀, R]
    rw [Real.log_div (Real.rpow_pos_of_pos hP'' _).ne' (by norm_num),
      Real.log_rpow hP'', one_div, Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub]
    field_simp [hT.ne']; ring
  · have hd := ((hasDerivAt_id' T).mul_const (Real.log 2)).neg
    exact hd.congr_deriv (by simp [dS₀])
  · simp only [Q, T₂, P', P₀, eps, R, a₀, div_one, Real.rpow_one, mul_one, one_mul,
      Real.exp_log two_pos]
    norm_num
  · simp [β, dG₀, T₁, dH₀, (Real.log_pos one_lt_two).ne']

/-- Counterexample showing `Remark \label{zero}` (`main.tex:2893`) for `W = ∏ x_i^{ν_i}`
(`includeSolvent = false`) requires mixed-sign stoichiometry rather than `∃ q, ν q < 0` alone:
with `ν = (-1, -1)` and `n₀ = 1`, every positive composition satisfies `1 < W`, so no
`IsSolventFeasiblePath false` over `W ≡ 1` exists. -/
theorem zero_remark_nonpos_counterexample :
    let ν : Fin 2 → ℝ := fun _ ↦ -1
    let W : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    (∃ q : Fin 2, ν q < 0) ∧
      (∀ (n₀ : ℝ) (m : Fin 2 → ℝ), 0 < n₀ → (∀ i, 0 < m i) →
        1 < activityQuotient (solventMoleFraction n₀ m) ν) ∧
      ¬ ∃ γ : ℝ → ℝ × ℝ × ℝ × (Fin 2 → ℝ), IsSolventFeasiblePath false ν W γ := by
  intro ν W
  have hgt : ∀ (n₀ : ℝ) (m : Fin 2 → ℝ), 0 < n₀ → (∀ i, 0 < m i) →
      1 < activityQuotient (solventMoleFraction n₀ m) ν := fun n₀ m hn₀ hm ↦ by
    have hmc : moleCount m = m 0 + m 1 := by simp [moleCount_def, Fin.sum_univ_two]
    have hN : 0 < n₀ + moleCount m := by rw [hmc]; linarith [hm 0, hm 1]
    have hx (i : Fin 2) : solventMoleFraction n₀ m i < 1 := by
      rw [solventMoleFraction_def, div_lt_one hN, hmc]
      fin_cases i <;> simp <;> linarith [hm 0, hm 1]
    have h0 := solventMoleFraction_pos hn₀ hm 0
    have h1 := solventMoleFraction_pos hn₀ hm 1
    rw [activityQuotient_def, Fin.prod_univ_two]
    simp only [ν, Real.rpow_neg_one]
    have hi0 : 1 < (solventMoleFraction n₀ m 0)⁻¹ := (one_lt_inv₀ h0).mpr (hx 0)
    have hi1 : 1 < (solventMoleFraction n₀ m 1)⁻¹ := (one_lt_inv₀ h1).mpr (hx 1)
    nlinarith
  refine ⟨⟨0, by norm_num [ν]⟩, hgt, fun ⟨γ, hγ⟩ ↦ ?_⟩
  rw [isSolventFeasiblePath_def] at hγ
  have h0 := left_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)
  have hpos := hγ.2.1 0 h0
  have heq := hγ.2.2.2.2 0 h0
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul, W] at heq
  linarith [hgt (γ 0).2.2.1 (γ 0).2.2.2 hpos.2.2.1 hpos.2.2.2]

end DiluteAndLoopErrata

end Papers.arxiv_2209_12363
