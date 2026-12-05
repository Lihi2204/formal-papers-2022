module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Nikolaev, "Borel Summability for
   Nonlinear Differential Systems on Characteristic Domains", arXiv:2201.04526 (v4),
   https://arxiv.org/abs/2201.04526. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import PaperLib.Analysis.Asymptotics.GevreyBorel.BorelDisc
public import Papers.arxiv_2201_04526.BorelResummation
public import Papers.arxiv_2201_04526.CharacteristicFlow
public import Papers.arxiv_2201_04526.FormalComposition
public import Papers.arxiv_2201_04526.GevreyResummation
public import Papers.arxiv_2201_04526.LocalGevreyEstimate
public import Papers.arxiv_2201_04526.NormalForm
public import Papers.arxiv_2201_04526.NormalisedSystemDefs

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FinCases
import Papers.arxiv_2201_04526.AnalyticCriterion
import Papers.arxiv_2201_04526.CharacteristicResummation

/-!
# Worked Examples for Characteristic Borel Resummation (Examples 1, 2, and 3)

Formalizes the worked examples of `arXiv:2201.04526v4` (`project.tex`, Sections 2.3, 2.4, and 3.1):

- **Example 1** (, `project.tex:802-830`, *A triangular nonlinear system*):
  the coupled `N = 2` system `ℏ ∂_x g_1 = g_1 + ℏ (e^{i x} + g_2)`,
  `i ℏ ∂_x g_2 = g_2 + ℏ (e^{-x} + g_2^2)` on `ℂ`, with strictly nested adapted domains
  `U_1 ⊂ U_2`, local uniform Borel summability and holomorphic resummation via Theorem 3
  (`exact_domains_adapted_to_coupling`) and Theorem 2
  (`exact_common_forward_invariant_existence_and_uniqueness`), and unboundedness of `G_1` on `U_2`.
- **Example 2** (, `project.tex:908-941`, *Analytic righthand side*):
  the normal-form `N = 2` system on `ℂ × borelDisc 0 r` (`0 < r < 1`) with `Λ = diag (1, -i)`,
  `H_1 = f_1 + e^{-x}(e^{f_2} - 1 - f_2) + ℏ e^{-x} / (1 - ℏ)`,
  `H_2 = f_2 + e^{-x}(e^{f_1} - 1 - f_1) + ℏ e^{-x} / (1 + ℏ)`, verifying the analytic
  criterion hypotheses and concluding local uniform Borel summability, exact holomorphic Borel
  resummation, uniform Gevrey-1 asymptotics, and Nevanlinna uniqueness on `U` via Proposition 2
  (`proposition2_analytic_criterion`).
- **Example 3** (, `project.tex:952-987`, *A characteristic singularity*):
  the scalar equation `ℏ ∂_x g = g + ℏ / (1 - x)` on `ℂ \ {1}`, its explicit formal perturbative
  solution `-(n - 1)! / (1 - x)^n`, explicit Borel transform `-(1 - x - t)^{-1}`, failure of
  uniform and locally uniform Borel summability on any domain containing `0`, absence of a
  forward trajectory or common forward-invariant domain containing `0`, and failure of
  forward-invariance of the disc `{|x| < 1 / 2}`.
-/

public section

open Asymptotics Filter Metric Set Topology
open scoped BigOperators Complex

namespace Papers.arxiv_2201_04526

open Finset (range)

/-! ### Section 1: Example 1 — A Triangular Nonlinear System -/

section Example1

/-- Characteristic eigenvalues `λ = ![1, -i]` for Example 1 (`project.tex:807-820`), so that
`V_1 = ∂_x` and `V_2 = i ∂_x`. -/
@[expose] noncomputable def ex1Lam : Fin 2 → ℂ → ℂ :=
  ![fun _ ↦ (1 : ℂ), fun _ ↦ -Complex.I]

/-- Formal `ℏ`-power-series right-hand side `G_ser` for Example 1 (`project.tex:807-810`):
`G_0(x, y) = ![e^{i x} + y_2, e^{-x} + y_2^2]` and `G_{k+1} = 0`. -/
@[expose] noncomputable def ex1GSer : ℕ → ℂ × (Fin 2 → ℂ) → (Fin 2 → ℂ)
  | 0 => fun p ↦ ![Complex.exp (Complex.I * p.1) + p.2 1, Complex.exp (-p.1) + p.2 1 ^ 2]
  | _ + 1 => fun _ ↦ 0

@[simp]
theorem ex1GSer_zero (p : ℂ × (Fin 2 → ℂ)) :
    ex1GSer 0 p = ![Complex.exp (Complex.I * p.1) + p.2 1, Complex.exp (-p.1) + p.2 1 ^ 2] :=
  rfl

@[simp]
theorem ex1GSer_succ (k : ℕ) (p : ℂ × (Fin 2 → ℂ)) :
    ex1GSer (k + 1) p = 0 :=
  rfl

/-- Analytic right-hand side `G_an` for Example 1 (`project.tex:807-810, 823`), independent of
`ℏ`. -/
@[expose] noncomputable def ex1GAn : ℂ × ℂ × (Fin 2 → ℂ) → (Fin 2 → ℂ) :=
  fun p ↦ ex1GSer 0 (p.1, p.2.2)

@[simp]
theorem ex1GAn_apply (p : ℂ × ℂ × (Fin 2 → ℂ)) :
    ex1GAn p = ex1GSer 0 (p.1, p.2.2) :=
  rfl

/-- Coupling sets `E_1 = E_2 = {2}` (0-indexed `{1}`) for Example 1 (`project.tex:812`). -/
@[expose] def ex1E : Fin 2 → Finset (Fin 2) :=
  ![{1}, {1}]

/-- First adapted domain `U_1 = {x ∈ ℂ | d < Re x ∧ d < Im x}` for Example 1
(`project.tex:815`). -/
@[expose] def ex1U1 (d : ℝ) : Set ℂ :=
  {x : ℂ | d < x.re ∧ d < x.im}

/-- Second adapted domain `U_2 = {x ∈ ℂ | d < Re x}` for Example 1 (`project.tex:817`). -/
@[expose] def ex1U2 (d : ℝ) : Set ℂ :=
  {x : ℂ | d < x.re}

/-- Indexed family of adapted domains `![U_1, U_2]` for Example 1 (`project.tex:815-818`). -/
@[expose] def ex1U (d : ℝ) : Fin 2 → Set ℂ :=
  ![ex1U1 d, ex1U2 d]

private lemma isOpen_ex1U1 (d : ℝ) : IsOpen (ex1U1 d) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const Complex.continuous_im)

private lemma isOpen_ex1U2 (d : ℝ) : IsOpen (ex1U2 d) :=
  isOpen_lt continuous_const Complex.continuous_re

/-- Domain inclusion `U_1 ⊆ U_2` for Example 1 (`project.tex:822`). -/
theorem ex1U1_subset_ex1U2 (d : ℝ) : ex1U1 d ⊆ ex1U2 d :=
  fun _ hx ↦ hx.1

/-- Strict inclusion `U_1 ⊂ U_2` for Example 1 (`project.tex:799, 815-818`). -/
theorem ex1U1_ssubset_ex1U2 (d : ℝ) : ex1U1 d ⊂ ex1U2 d := by
  refine ⟨ex1U1_subset_ex1U2 d, fun hsub ↦ ?_⟩
  have hmem : ((d + 1 : ℂ) + ((d - 1 : ℝ) : ℂ) * Complex.I) ∈ ex1U2 d := by
    change d < ((d + 1 : ℂ) + ((d - 1 : ℝ) : ℂ) * Complex.I).re
    simp
  have h1 := hsub hmem
  have him : d < ((d + 1 : ℂ) + ((d - 1 : ℝ) : ℂ) * Complex.I).im := h1.2
  simp only [Complex.add_im, Complex.ofReal_im, Complex.one_im, add_zero, Complex.mul_im,
    Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, zero_add] at him
  linarith

/-- Forward-invariance of `U_1` under `V_1 = ∂_x` and of `U_2` under `V_2 = i ∂_x`
(`project.tex:820-821`). -/
theorem ex1U_forwardInvariant (d : ℝ) (i : Fin 2) :
    IsForwardInvariantDomain Set.univ (ex1Lam i) (ex1U d i) := by
  fin_cases i
  · change IsForwardInvariantDomain Set.univ (fun _ ↦ (1 : ℂ)) (ex1U1 d)
    rw [isForwardInvariantDomain_const_iff (isOpen_ex1U1 d) (subset_univ _)]
    intro x hx t ht
    refine ⟨?_, ?_⟩ <;> simp <;> linarith [hx.1, hx.2]
  · change IsForwardInvariantDomain Set.univ (fun _ ↦ -Complex.I) (ex1U2 d)
    rw [isForwardInvariantDomain_const_iff (isOpen_ex1U2 d) (subset_univ _)]
    intro x hx t _
    have hinvI : (-Complex.I)⁻¹ = Complex.I := by rw [inv_neg, Complex.inv_I, neg_neg]
    rw [hinvI]
    change d < (x + (t : ℂ) * Complex.I).re
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
    exact hx

/-- `U_1` is a common forward-invariant domain for both `V_1 = ∂_x` and `V_2 = i ∂_x`
(`project.tex:828`). -/
theorem ex1U1_isCommonForwardInvariant (d : ℝ) :
    IsCommonForwardInvariantDomain Set.univ ex1Lam (ex1U1 d) := by
  refine ⟨isOpen_ex1U1 d, subset_univ _, fun i ↦ ?_⟩
  fin_cases i
  · exact ex1U_forwardInvariant d 0
  · change IsForwardInvariantDomain Set.univ (fun _ ↦ -Complex.I) (ex1U1 d)
    rw [isForwardInvariantDomain_const_iff (isOpen_ex1U1 d) (subset_univ _)]
    intro x hx t ht
    have hinvI : (-Complex.I)⁻¹ = Complex.I := by rw [inv_neg, Complex.inv_I, neg_neg]
    rw [hinvI]
    refine ⟨?_, ?_⟩ <;> simp <;> linarith [hx.1, hx.2]

private lemma ex1_norm_exp_I_mul_le {d : ℝ} {x : ℂ} (hx : x ∈ ex1U1 d) :
    ‖Complex.exp (Complex.I * x)‖ ≤ Real.exp (-d) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have him : d < x.im := hx.2
  have hre : (Complex.I * x).re = -x.im := by simp
  linarith

private lemma ex1_norm_exp_neg_le {d : ℝ} {x : ℂ} (hx : x ∈ ex1U2 d) :
    ‖Complex.exp (-x)‖ ≤ Real.exp (-d) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hre : d < x.re := hx
  simp only [Complex.neg_re]
  linarith

private lemma ex1G_gev_bound (d : ℝ) (i : Fin 2) (m : ℕ) {x : ℂ} (hx : x ∈ ex1U d i)
    {ℏ : ℂ} {y : Fin 2 → ℂ} (hy : y ∈ Metric.ball (0 : Fin 2 → ℂ) 1) :
    ‖ex1GAn (x, ℏ, y) i - ∑ k ∈ range m, ℏ ^ k * ex1GSer k (x, y) i‖ ≤
      (Real.exp (-d) + 1) * (1 : ℝ) ^ m * (m.factorial : ℝ) * ‖ℏ‖ ^ m := by
  have hy_lt : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
  have hy1 : ‖y 1‖ < 1 := (norm_le_pi_norm y 1).trans_lt hy_lt
  have hbd0 : ‖ex1GSer 0 (x, y) i‖ ≤ Real.exp (-d) + 1 := by
    fin_cases i
    · change ‖Complex.exp (Complex.I * x) + y 1‖ ≤ Real.exp (-d) + 1
      exact (norm_add_le _ _).trans (add_le_add (ex1_norm_exp_I_mul_le hx) hy1.le)
    · change ‖Complex.exp (-x) + y 1 ^ 2‖ ≤ Real.exp (-d) + 1
      have hsq : ‖y 1 ^ 2‖ ≤ 1 := by
        rw [norm_pow]
        nlinarith [norm_nonneg (y 1)]
      exact (norm_add_le _ _).trans (add_le_add (ex1_norm_exp_neg_le hx) hsq)
  cases m with
  | zero =>
    simpa [ex1GAn] using hbd0
  | succ m =>
    have hsum_eq : ∑ k ∈ range (m + 1), ℏ ^ k * ex1GSer k (x, y) i = ex1GAn (x, ℏ, y) i := by
      rw [Finset.sum_range_succ']
      have htail : ∑ k ∈ range m, ℏ ^ (k + 1) * ex1GSer (k + 1) (x, y) i = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp
      rw [htail, zero_add, pow_zero, one_mul, ex1GAn_apply]
    rw [hsum_eq, sub_self, norm_zero]
    positivity

/-- Application of Theorem 3 (`exact_domains_adapted_to_coupling`) and Theorem 2
(`exact_common_forward_invariant_existence_and_uniqueness`) to Example 1 (`project.tex:822-828`):
for any `d > 0` and `r > 0`, the formal solution `g_ser` has locally uniformly Borel summable
components `g_ser · · 0` on `U_1` and `g_ser · · 1` on `U_2`, admits bounded holomorphic
resummations `g_comp 0` on `U_1 × borelDisc 0 r₀` and `g_comp 1` on `U_2 × borelDisc 0 r₀` solving
the coupled system, and satisfies the common-domain Theorem 2 conclusions on `U_1`. -/
theorem ex1_domains_adapted_resummation {d r : ℝ} (_hd : 0 < d) (hr : 0 < r) :
    let g_ser := normalisedFormalCoeff ex1GSer ex1Lam
    (∀ i : Fin 2, IsLocallyUniformlyBorelSummable (ex1U d i) (fun n x ↦ g_ser n x i)) ∧
    IsLocallyUniformlyBorelSummable (ex1U1 d) g_ser ∧
    ∃ r₀ > (0 : ℝ), r₀ < r ∧ ∃ ρ > (0 : ℝ), ρ < 1 ∧
      ∃ g_comp : Fin 2 → ℂ → ℂ → ℂ,
        (∀ i : Fin 2,
          DifferentiableOn ℂ (Function.uncurry (g_comp i)) (ex1U d i ×ˢ borelDisc 0 r₀)) ∧
        (∀ i : Fin 2, ∀ x ∈ ex1U d i, ∀ ℏ ∈ borelDisc 0 r₀, ‖g_comp i x ℏ‖ ≤ ρ) ∧
        (∀ i : Fin 2, ∀ x ∈ ex1U d i, ∀ ℏ ∈ borelDisc 0 r₀,
          ℏ * (ex1Lam i x)⁻¹ * deriv (fun u ↦ g_comp i u ℏ) x =
            g_comp i x ℏ +
              ℏ * ex1GAn (x, ℏ, fun j ↦ if j ∈ ex1E i then g_comp j x ℏ else 0) i) ∧
        (∀ i : Fin 2, ∀ U₀ : Set ℂ, IsOpen U₀ → IsCompact (closure U₀) →
          closure U₀ ⊆ ex1U d i →
          (∀ x ∈ U₀, ∀ ℏ ∈ borelDisc 0 r₀,
            g_comp i x ℏ = borelResummation U₀ (fun n x ↦ g_ser n x i) x ℏ) ∧
          HasUniformGevrey1Param U₀ (borelDisc 0 r₀) (g_comp i) (fun n x ↦ g_ser n x i)) ∧
        let g : ℂ → ℂ → Fin 2 → ℂ := fun x ℏ i ↦ g_comp i x ℏ
        DifferentiableOn ℂ (Function.uncurry g) (ex1U1 d ×ˢ borelDisc 0 r₀) ∧
        (∀ x ∈ ex1U1 d, ∀ ℏ ∈ borelDisc 0 r₀, ‖g x ℏ‖ ≤ ρ) ∧
        (∀ x ∈ ex1U1 d, ∀ ℏ ∈ borelDisc 0 r₀, ∀ i : Fin 2,
          ℏ * (ex1Lam i x)⁻¹ * deriv (fun u ↦ g u ℏ i) x = g x ℏ i + ℏ * ex1GAn (x, ℏ, g x ℏ) i) ∧
        (∀ U₀ : Set ℂ, IsOpen U₀ → IsCompact (closure U₀) → closure U₀ ⊆ ex1U1 d →
          (∀ x ∈ U₀, ∀ ℏ ∈ borelDisc 0 r₀, g x ℏ = borelResummation U₀ g_ser x ℏ) ∧
          HasUniformGevrey1Param U₀ (borelDisc 0 r₀) g g_ser ∧
          ∀ g' : ℂ → ℂ → Fin 2 → ℂ,
            DifferentiableOn ℂ (Function.uncurry g') (U₀ ×ˢ borelDisc 0 r₀) →
            HasUniformGevrey1Param U₀ (borelDisc 0 r₀) g' g_ser →
            ∀ x ∈ U₀, ∀ ℏ ∈ borelDisc 0 r₀, g' x ℏ = g x ℏ) := by
  intro g_ser
  have hlam_diff : ∀ i : Fin 2, DifferentiableOn ℂ (ex1Lam i) Set.univ := fun i ↦ by
    fin_cases i <;> exact differentiableOn_const _
  have hlam_ne : ∀ i : Fin 2, ∀ x ∈ (Set.univ : Set ℂ), ex1Lam i x ≠ 0 := fun i _ _ ↦ by
    fin_cases i
    · exact one_ne_zero
    · exact neg_ne_zero.mpr Complex.I_ne_zero
  have hG_ser_diff : ∀ k : ℕ,
      DifferentiableOn ℂ (ex1GSer k) ((Set.univ : Set ℂ) ×ˢ (Set.univ : Set (Fin 2 → ℂ))) := by
    intro k
    cases k with
    | zero =>
      refine differentiableOn_pi.mpr fun i ↦ ?_
      have hx_diff : Differentiable ℂ (fun p : ℂ × (Fin 2 → ℂ) ↦ p.1) := differentiable_fst
      have hy1_diff : Differentiable ℂ (fun p : ℂ × (Fin 2 → ℂ) ↦ p.2 1) :=
        (differentiable_pi.mp differentiable_snd) 1
      fin_cases i
      · exact (((differentiable_const Complex.I).mul hx_diff).cexp.add hy1_diff).differentiableOn
      · exact (hx_diff.neg.cexp.add (hy1_diff.pow 2)).differentiableOn
    | succ k =>
      exact differentiableOn_const _
  have hG_an_diff : DifferentiableOn ℂ ex1GAn
      ((Set.univ : Set ℂ) ×ˢ (borelDisc 0 r ×ˢ (Set.univ : Set (Fin 2 → ℂ)))) := by
    let projXY : ℂ × ℂ × (Fin 2 → ℂ) → ℂ × (Fin 2 → ℂ) := fun p ↦ (p.1, p.2.2)
    have hprojXY : DifferentiableOn ℂ projXY
        ((Set.univ : Set ℂ) ×ˢ (borelDisc 0 r ×ˢ (Set.univ : Set (Fin 2 → ℂ)))) :=
      differentiableOn_fst.prodMk (differentiableOn_snd.comp differentiableOn_snd fun _ hp ↦ hp.2)
    exact (hG_ser_diff 0).comp hprojXY fun _ _ ↦ ⟨trivial, trivial⟩
  have hU_sub : ∀ i : Fin 2, ∀ j ∈ ex1E i, ex1U d i ⊆ ex1U d j := fun i j hj ↦ by
    fin_cases i
    · simp only [ex1E] at hj
      obtain rfl := Finset.mem_singleton.mp hj
      exact ex1U1_subset_ex1U2 d
    · simp only [ex1E] at hj
      obtain rfl := Finset.mem_singleton.mp hj
      exact Subset.rfl
  have hG_dep : ∀ i : Fin 2, ∀ x ∈ ex1U d i, ∀ ℏ ∈ borelDisc 0 r,
      ∀ y y' : Fin 2 → ℂ, y ∈ Metric.ball 0 1 → y' ∈ Metric.ball 0 1 →
        (∀ j ∈ ex1E i, y j = y' j) → ex1GAn (x, ℏ, y) i = ex1GAn (x, ℏ, y') i := by
    intro i x _ ℏ _ y y' _ _ hdep
    have hy1 : y 1 = y' 1 := by
      fin_cases i <;> exact hdep 1 (by simp [ex1E])
    fin_cases i <;> simp [ex1GAn, ex1GSer, hy1]
  have hG_gev : ∀ i : Fin 2, ∃ C > (0 : ℝ), ∃ M > (0 : ℝ), ∀ m : ℕ, ∀ x ∈ ex1U d i,
      ∀ ℏ ∈ borelDisc 0 r, ∀ y ∈ Metric.ball (0 : Fin 2 → ℂ) 1,
        ‖ex1GAn (x, ℏ, y) i - ∑ k ∈ range m, ℏ ^ k * ex1GSer k (x, y) i‖ ≤
          C * M ^ m * (m.factorial : ℝ) * ‖ℏ‖ ^ m := fun i ↦
    ⟨Real.exp (-d) + 1, by positivity, 1, one_pos, fun m x hx _ _ y hy ↦
      ex1G_gev_bound d i m hx hy⟩
  obtain ⟨hloc_i, r₀, hr₀, hr₀_r, ρ, hρ, hρR, g_comp, hg_diff, hg_bd, hg_pde, hg_res,
      hg_all_diff, hg_all_bd, hg_all_pde, hg_all_res⟩ :=
    exact_domains_adapted_to_coupling isOpen_univ isOpen_univ zero_lt_one (subset_univ _) hr
      hlam_diff hlam_ne hG_an_diff hG_ser_diff (ex1U_forwardInvariant d) hU_sub hG_dep hG_gev
  have hG_gev_vec : ∃ C > (0 : ℝ), ∃ M > (0 : ℝ), ∀ m : ℕ, ∀ x ∈ ex1U1 d,
      ∀ ℏ ∈ borelDisc 0 r, ∀ y ∈ Metric.ball (0 : Fin 2 → ℂ) 1,
        ‖ex1GAn (x, ℏ, y) - ∑ k ∈ range m, ℏ ^ k • ex1GSer k (x, y)‖ ≤
          C * M ^ m * (m.factorial : ℝ) * ‖ℏ‖ ^ m :=
    ⟨Real.exp (-d) + 1, by positivity, 1, one_pos, fun m x hx ℏ _ y hy ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
        simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hxi : x ∈ ex1U d i := by
          fin_cases i
          · exact hx
          · exact ex1U1_subset_ex1U2 d hx
        exact ex1G_gev_bound d i m hxi hy⟩
  obtain ⟨hloc_common, _⟩ := exact_common_forward_invariant_existence_and_uniqueness
    isOpen_univ isOpen_univ zero_lt_one (subset_univ _) hr hlam_diff hlam_ne
    hG_an_diff hG_ser_diff (ex1U1_isCommonForwardInvariant d) hG_gev_vec
  have hU_inter : (⋂ i : Fin 2, ex1U d i) = ex1U1 d := by
    ext x
    simp only [mem_iInter, Fin.forall_fin_two, ex1U, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, ex1U1_subset_ex1U2 d hx⟩⟩
  rw [hU_inter] at hg_all_diff hg_all_bd hg_all_pde hg_all_res
  exact ⟨hloc_i, hloc_common, r₀, hr₀, hr₀_r, ρ, hρ, hρR, g_comp,
    hg_diff, hg_bd, hg_pde, hg_res, hg_all_diff, hg_all_bd, hg_all_pde, hg_all_res⟩

/-- Unboundedness of `G_1` on `U_2` (`project.tex:829`): for any `d > 0`, `u ≥ 0`, and `ℏ : ℂ`,
`d + 1 - i u ∈ U_2` and `‖G_an (d + 1 - i u, ℏ, 0) 0‖ = exp u`; hence `G_1(·, ℏ, 0)` is
unbounded on `U_2`. -/
theorem ex1_G1_unbounded_on_U2 {d : ℝ} (_hd : 0 < d) (ℏ : ℂ) :
    (∀ u : ℝ, 0 ≤ u → ((d + 1 : ℂ) - (u : ℂ) * Complex.I) ∈ ex1U2 d ∧
      ‖ex1GAn (((d + 1 : ℂ) - (u : ℂ) * Complex.I), ℏ, 0) 0‖ = Real.exp u) ∧
    ∀ M : ℝ, ∃ x ∈ ex1U2 d, M < ‖ex1GAn (x, ℏ, 0) 0‖ := by
  have hpt : ∀ u : ℝ, ((d + 1 : ℂ) - (u : ℂ) * Complex.I) ∈ ex1U2 d ∧
      ‖ex1GAn (((d + 1 : ℂ) - (u : ℂ) * Complex.I), ℏ, 0) 0‖ = Real.exp u := by
    intro u
    refine ⟨?_, ?_⟩
    · change d < ((d + 1 : ℂ) - (u : ℂ) * Complex.I).re
      simp
    · change ‖Complex.exp (Complex.I * ((d + 1 : ℂ) - (u : ℂ) * Complex.I)) + (0 : ℂ)‖ =
        Real.exp u
      rw [add_zero, Complex.norm_exp]
      congr 1
      simp only [Complex.mul_re, Complex.I_re, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
        Complex.one_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero,
        Complex.sub_im, Complex.add_im, Complex.one_im, add_zero, Complex.mul_im, mul_one,
        zero_sub]
      ring
  refine ⟨fun u _ ↦ hpt u, fun M ↦ ?_⟩
  let u : ℝ := max (Real.log (max M 1) + 1) 0
  refine ⟨(d + 1 : ℂ) - (u : ℂ) * Complex.I, (hpt u).1, ?_⟩
  rw [(hpt u).2]
  have hM1 : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hlog : Real.log (max M 1) < u :=
    lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
  calc M ≤ max M 1 := le_max_left _ _
    _ = Real.exp (Real.log (max M 1)) := (Real.exp_log hM1).symm
    _ < Real.exp u := Real.exp_lt_exp.mpr hlog

end Example1

/-! ### Section 2: Example 2 — Analytic Righthand Side -/

section Example2

/-- Characteristic eigenvalues `λ = ![1, -i]` for Example 2 (`project.tex:923`), equal to
`ex1Lam`. -/
@[expose] noncomputable def ex2Lam : Fin 2 → ℂ → ℂ :=
  ex1Lam

/-- Common forward-invariant domain `U = {x ∈ ℂ | d < Re x ∧ d < Im x}` for Example 2
(`project.tex:925-927`), equal to `ex1U1 d`. -/
@[expose] def ex2U (d : ℝ) : Set ℂ :=
  ex1U1 d

/-- Scaled analytic right-hand side `H(x, ℏ, y) = Λ⁻¹ F(x, ℏ, y)` for Example 2
(`project.tex:930-936`). -/
@[expose] noncomputable def ex2H (p : ℂ × ℂ × (Fin 2 → ℂ)) : Fin 2 → ℂ :=
  ![p.2.2 0 + Complex.exp (-p.1) * (Complex.exp (p.2.2 1) - 1 - p.2.2 1) +
      p.2.1 * Complex.exp (-p.1) / (1 - p.2.1),
    p.2.2 1 + Complex.exp (-p.1) * (Complex.exp (p.2.2 0) - 1 - p.2.2 0) +
      p.2.1 * Complex.exp (-p.1) / (1 + p.2.1)]

@[simp]
theorem ex2H_apply (p : ℂ × ℂ × (Fin 2 → ℂ)) :
    ex2H p =
      ![p.2.2 0 + Complex.exp (-p.1) * (Complex.exp (p.2.2 1) - 1 - p.2.2 1) +
          p.2.1 * Complex.exp (-p.1) / (1 - p.2.1),
        p.2.2 1 + Complex.exp (-p.1) * (Complex.exp (p.2.2 0) - 1 - p.2.2 0) +
          p.2.1 * Complex.exp (-p.1) / (1 + p.2.1)] :=
  rfl

/-- Analytic right-hand side `F_an = Λ H` for Example 2 (`project.tex:913-922, 930`). -/
@[expose] noncomputable def ex2FAn (p : ℂ × ℂ × (Fin 2 → ℂ)) : Fin 2 → ℂ :=
  fun i ↦ ex2Lam i p.1 * ex2H p i

@[simp]
theorem ex2FAn_apply (p : ℂ × ℂ × (Fin 2 → ℂ)) (i : Fin 2) :
    ex2FAn p i = ex2Lam i p.1 * ex2H p i :=
  rfl

/-- Formal `ℏ`-power-series coefficients `F_ser` of `ex2FAn` for Example 2 (`project.tex:913-922`):
`F_0(x, y) = Λ (y + e^{-x}(e^{y_{3-i}} - 1 - y_{3-i}))` and
`F_{k+1}(x, y) = ![e^{-x}, -i (-1)^k e^{-x}]`. -/
@[expose] noncomputable def ex2FSer : ℕ → ℂ × (Fin 2 → ℂ) → Fin 2 → ℂ
  | 0 => fun p ↦
      ![p.2 0 + Complex.exp (-p.1) * (Complex.exp (p.2 1) - 1 - p.2 1),
        -Complex.I * (p.2 1 + Complex.exp (-p.1) * (Complex.exp (p.2 0) - 1 - p.2 0))]
  | k + 1 => fun p ↦
      ![Complex.exp (-p.1), -Complex.I * ((-1 : ℂ) ^ k * Complex.exp (-p.1))]

@[simp]
theorem ex2FSer_zero (p : ℂ × (Fin 2 → ℂ)) :
    ex2FSer 0 p =
      ![p.2 0 + Complex.exp (-p.1) * (Complex.exp (p.2 1) - 1 - p.2 1),
        -Complex.I * (p.2 1 + Complex.exp (-p.1) * (Complex.exp (p.2 0) - 1 - p.2 0))] :=
  rfl

@[simp]
theorem ex2FSer_succ (k : ℕ) (p : ℂ × (Fin 2 → ℂ)) :
    ex2FSer (k + 1) p = ![Complex.exp (-p.1), -Complex.I * ((-1 : ℂ) ^ k * Complex.exp (-p.1))] :=
  rfl

private lemma ex2_one_sub_ne_zero {ρ : ℝ} (hρ : ρ < 1) {h : ℂ} (hh : ‖h‖ < ρ) :
    (1 : ℂ) - h ≠ 0 ∧ (1 - ρ) ≤ ‖1 - h‖ := by
  have h1 : 1 - ρ ≤ ‖(1 : ℂ)‖ - ‖h‖ := by rw [norm_one]; linarith
  have hle : 1 - ρ ≤ ‖1 - h‖ := h1.trans (norm_sub_norm_le 1 h)
  have hpos : 0 < ‖1 - h‖ := lt_of_lt_of_le (sub_pos.mpr hρ) hle
  exact ⟨norm_pos_iff.mp hpos, hle⟩

private lemma ex2_one_add_ne_zero {ρ : ℝ} (hρ : ρ < 1) {h : ℂ} (hh : ‖h‖ < ρ) :
    (1 : ℂ) + h ≠ 0 ∧ (1 - ρ) ≤ ‖1 + h‖ := by
  have hneg : ‖-h‖ < ρ := by simpa [norm_neg] using hh
  simpa [sub_neg_eq_add] using ex2_one_sub_ne_zero hρ hneg

private lemma ex2_inv_one_sub_sub_geom {h : ℂ} (h1 : (1 : ℂ) - h ≠ 0) (m : ℕ) :
    (1 - h)⁻¹ - ∑ k ∈ range m, h ^ k = h ^ m * (1 - h)⁻¹ := by
  have hgeom : (1 - h) * ∑ k ∈ range m, h ^ k = 1 - h ^ m := by
    rw [← neg_sub h 1, neg_mul, mul_comm, geom_sum_mul]
    ring
  calc (1 - h)⁻¹ - ∑ k ∈ range m, h ^ k
      = (1 - (1 - h) * ∑ k ∈ range m, h ^ k) * (1 - h)⁻¹ := by field_simp [h1]
    _ = h ^ m * (1 - h)⁻¹ := by rw [hgeom]; ring

private lemma ex2_differentiableOn_H_core {X₀ : Set ℂ} {ρ : ℝ} (hρ1 : ρ < 1)
    {Y₀ : Set (Fin 2 → ℂ)} :
    DifferentiableOn ℂ ex2H (X₀ ×ˢ (Metric.ball (0 : ℂ) ρ ×ˢ Y₀)) := by
  let dom : Set (ℂ × ℂ × (Fin 2 → ℂ)) := X₀ ×ˢ (Metric.ball (0 : ℂ) ρ ×ˢ Y₀)
  have hx_d : Differentiable ℂ (fun p : ℂ × ℂ × (Fin 2 → ℂ) ↦ p.1) := differentiable_fst
  have h_snd : Differentiable ℂ (fun p : ℂ × ℂ × (Fin 2 → ℂ) ↦ p.2) := differentiable_snd
  have hℏ_d : Differentiable ℂ (fun p : ℂ × ℂ × (Fin 2 → ℂ) ↦ p.2.1) :=
    differentiable_fst.comp h_snd
  have hY_d : Differentiable ℂ (fun p : ℂ × ℂ × (Fin 2 → ℂ) ↦ p.2.2) :=
    differentiable_snd.comp h_snd
  have hy0_d : Differentiable ℂ (fun p : ℂ × ℂ × (Fin 2 → ℂ) ↦ p.2.2 0) :=
    (differentiable_pi.mp hY_d) 0
  have hy1_d : Differentiable ℂ (fun p : ℂ × ℂ × (Fin 2 → ℂ) ↦ p.2.2 1) :=
    (differentiable_pi.mp hY_d) 1
  have hexp_x : Differentiable ℂ (fun p : ℂ × ℂ × (Fin 2 → ℂ) ↦ Complex.exp (-p.1)) :=
    hx_d.neg.cexp
  have h1m : DifferentiableOn ℂ
      (fun p : ℂ × ℂ × (Fin 2 → ℂ) ↦ p.2.1 * Complex.exp (-p.1) / (1 - p.2.1)) dom :=
    ((hℏ_d.mul hexp_x).differentiableOn.mul
      (((differentiableOn_const (1 : ℂ)).sub hℏ_d.differentiableOn).inv
        fun (p : ℂ × ℂ × (Fin 2 → ℂ)) hp ↦
          (ex2_one_sub_ne_zero hρ1 (by simpa [Metric.mem_ball,
            dist_zero_right] using hp.2.1)).1)).congr
      fun _ _ ↦ by simp [div_eq_mul_inv]
  have h1p : DifferentiableOn ℂ
      (fun p : ℂ × ℂ × (Fin 2 → ℂ) ↦ p.2.1 * Complex.exp (-p.1) / (1 + p.2.1)) dom :=
    ((hℏ_d.mul hexp_x).differentiableOn.mul
      (((differentiableOn_const (1 : ℂ)).add hℏ_d.differentiableOn).inv
        fun (p : ℂ × ℂ × (Fin 2 → ℂ)) hp ↦
          (ex2_one_add_ne_zero hρ1 (by simpa [Metric.mem_ball,
            dist_zero_right] using hp.2.1)).1)).congr
      fun _ _ ↦ by simp [div_eq_mul_inv]
  refine differentiableOn_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact ((hy0_d.add (hexp_x.mul ((hy1_d.cexp.sub (differentiable_const 1)).sub
      hy1_d))).differentiableOn.add h1m).congr fun _ _ ↦ rfl
  · exact ((hy1_d.add (hexp_x.mul ((hy0_d.cexp.sub (differentiable_const 1)).sub
      hy0_d))).differentiableOn.add h1p).congr fun _ _ ↦ rfl

/-- Holomorphy and uniform boundedness of `ex2H` on `ex2U d ×ˢ ball 0 ρ ×ˢ ball 0 R` for any
`d > 0`, `0 < ρ < 1`, and `R > 0` (`project.tex:938`). -/
theorem ex2H_differentiableOn_and_bounded {d ρ R : ℝ} (_hd : 0 < d) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (hR : 0 < R) :
    DifferentiableOn ℂ ex2H
        (ex2U d ×ˢ (Metric.ball (0 : ℂ) ρ ×ˢ Metric.ball (0 : Fin 2 → ℂ) R)) ∧
      ∃ M_H > (0 : ℝ), ∀ p ∈ ex2U d ×ˢ (Metric.ball (0 : ℂ) ρ ×ˢ Metric.ball (0 : Fin 2 → ℂ) R),
        ‖ex2H p‖ ≤ M_H := by
  refine ⟨ex2_differentiableOn_H_core hρ1, ?_⟩
  let M_H : ℝ := R + Real.exp (-d) * (Real.exp R + 1 + R) + ρ * Real.exp (-d) / (1 - ρ) + 1
  have hM_H : 0 < M_H := by
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
    positivity
  refine ⟨M_H, hM_H, fun p hp ↦ ?_⟩
  rcases hp with ⟨hxU, hℏ, hy⟩
  have hx_bd : ‖Complex.exp (-p.1)‖ ≤ Real.exp (-d) := ex1_norm_exp_neg_le hxU.1
  have hℏ_lt : ‖p.2.1‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hℏ
  have hy_lt : ‖p.2.2‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hy
  have hy0_le : ‖p.2.2 0‖ ≤ R := ((norm_le_pi_norm p.2.2 0).trans_lt hy_lt).le
  have hy1_le : ‖p.2.2 1‖ ≤ R := ((norm_le_pi_norm p.2.2 1).trans_lt hy_lt).le
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have h1m_le : ‖(1 - p.2.1)⁻¹‖ ≤ (1 - ρ)⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ h1ρ (ex2_one_sub_ne_zero hρ1 hℏ_lt).2
  have h1p_le : ‖(1 + p.2.1)⁻¹‖ ≤ (1 - ρ)⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ h1ρ (ex2_one_add_ne_zero hρ1 hℏ_lt).2
  have hexp_bd : ∀ z : ℂ, ‖z‖ ≤ R → ‖Complex.exp z - 1 - z‖ ≤ Real.exp R + 1 + R := fun z hz ↦ by
    have hexp_z : ‖Complex.exp z‖ ≤ Real.exp R := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((Complex.re_le_norm z).trans hz)
    calc ‖Complex.exp z - 1 - z‖ ≤ ‖Complex.exp z - 1‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ (‖Complex.exp z‖ + ‖(1 : ℂ)‖) + ‖z‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ Real.exp R + 1 + R := by rw [norm_one]; linarith
  refine (pi_norm_le_iff_of_nonneg hM_H.le).mpr fun i ↦ ?_
  fin_cases i
  · have h0 : ex2H p 0 = p.2.2 0 + Complex.exp (-p.1) * (Complex.exp (p.2.2 1) - 1 - p.2.2 1) +
        p.2.1 * Complex.exp (-p.1) * (1 - p.2.1)⁻¹ := by
      simp [ex2H, div_eq_mul_inv]
    rw [show ex2H p ((fun j ↦ j) ⟨0, by decide⟩) = ex2H p 0 from rfl, h0]
    have htri :
        ‖p.2.2 0 + Complex.exp (-p.1) * (Complex.exp (p.2.2 1) - 1 - p.2.2 1) +
            p.2.1 * Complex.exp (-p.1) * (1 - p.2.1)⁻¹‖ ≤
          ‖p.2.2 0‖ + ‖Complex.exp (-p.1)‖ * ‖Complex.exp (p.2.2 1) - 1 - p.2.2 1‖ +
            ‖p.2.1‖ * ‖Complex.exp (-p.1)‖ * ‖(1 - p.2.1)⁻¹‖ := by
      calc ‖p.2.2 0 + Complex.exp (-p.1) * (Complex.exp (p.2.2 1) - 1 - p.2.2 1) +
              p.2.1 * Complex.exp (-p.1) * (1 - p.2.1)⁻¹‖
          ≤ ‖p.2.2 0 + Complex.exp (-p.1) * (Complex.exp (p.2.2 1) - 1 - p.2.2 1)‖ +
              ‖p.2.1 * Complex.exp (-p.1) * (1 - p.2.1)⁻¹‖ := norm_add_le _ _
        _ ≤ (‖p.2.2 0‖ + ‖Complex.exp (-p.1) * (Complex.exp (p.2.2 1) - 1 - p.2.2 1)‖) +
              ‖p.2.1‖ * ‖Complex.exp (-p.1)‖ * ‖(1 - p.2.1)⁻¹‖ := by
            gcongr; · exact norm_add_le _ _
            · rw [norm_mul, norm_mul]
        _ = ‖p.2.2 0‖ + ‖Complex.exp (-p.1)‖ * ‖Complex.exp (p.2.2 1) - 1 - p.2.2 1‖ +
              ‖p.2.1‖ * ‖Complex.exp (-p.1)‖ * ‖(1 - p.2.1)⁻¹‖ := by rw [norm_mul]
    have hterm2 := hexp_bd (p.2.2 1) hy1_le
    calc _ ≤ ‖p.2.2 0‖ + ‖Complex.exp (-p.1)‖ * ‖Complex.exp (p.2.2 1) - 1 - p.2.2 1‖ +
            ‖p.2.1‖ * ‖Complex.exp (-p.1)‖ * ‖(1 - p.2.1)⁻¹‖ := htri
      _ ≤ R + Real.exp (-d) * (Real.exp R + 1 + R) + ρ * Real.exp (-d) * (1 - ρ)⁻¹ := by
          gcongr
      _ ≤ M_H := by dsimp [M_H]; rw [div_eq_mul_inv]; linarith
  · have h1 : ex2H p 1 = p.2.2 1 + Complex.exp (-p.1) * (Complex.exp (p.2.2 0) - 1 - p.2.2 0) +
        p.2.1 * Complex.exp (-p.1) * (1 + p.2.1)⁻¹ := by
      simp [ex2H, div_eq_mul_inv]
    rw [show ex2H p ((fun j ↦ j) ⟨1, by decide⟩) = ex2H p 1 from rfl, h1]
    have htri :
        ‖p.2.2 1 + Complex.exp (-p.1) * (Complex.exp (p.2.2 0) - 1 - p.2.2 0) +
            p.2.1 * Complex.exp (-p.1) * (1 + p.2.1)⁻¹‖ ≤
          ‖p.2.2 1‖ + ‖Complex.exp (-p.1)‖ * ‖Complex.exp (p.2.2 0) - 1 - p.2.2 0‖ +
            ‖p.2.1‖ * ‖Complex.exp (-p.1)‖ * ‖(1 + p.2.1)⁻¹‖ := by
      calc ‖p.2.2 1 + Complex.exp (-p.1) * (Complex.exp (p.2.2 0) - 1 - p.2.2 0) +
              p.2.1 * Complex.exp (-p.1) * (1 + p.2.1)⁻¹‖
          ≤ ‖p.2.2 1 + Complex.exp (-p.1) * (Complex.exp (p.2.2 0) - 1 - p.2.2 0)‖ +
              ‖p.2.1 * Complex.exp (-p.1) * (1 + p.2.1)⁻¹‖ := norm_add_le _ _
        _ ≤ (‖p.2.2 1‖ + ‖Complex.exp (-p.1) * (Complex.exp (p.2.2 0) - 1 - p.2.2 0)‖) +
              ‖p.2.1‖ * ‖Complex.exp (-p.1)‖ * ‖(1 + p.2.1)⁻¹‖ := by
            gcongr; · exact norm_add_le _ _
            · rw [norm_mul, norm_mul]
        _ = ‖p.2.2 1‖ + ‖Complex.exp (-p.1)‖ * ‖Complex.exp (p.2.2 0) - 1 - p.2.2 0‖ +
              ‖p.2.1‖ * ‖Complex.exp (-p.1)‖ * ‖(1 + p.2.1)⁻¹‖ := by rw [norm_mul]
    have hterm2 := hexp_bd (p.2.2 0) hy0_le
    calc _ ≤ ‖p.2.2 1‖ + ‖Complex.exp (-p.1)‖ * ‖Complex.exp (p.2.2 0) - 1 - p.2.2 0‖ +
            ‖p.2.1‖ * ‖Complex.exp (-p.1)‖ * ‖(1 + p.2.1)⁻¹‖ := htri
      _ ≤ R + Real.exp (-d) * (Real.exp R + 1 + R) + ρ * Real.exp (-d) * (1 - ρ)⁻¹ := by
          gcongr
      _ ≤ M_H := by dsimp [M_H]; rw [div_eq_mul_inv]; linarith

/-- Verification of `IsSingularlyPerturbedSystem` for Example 2 on `ℂ × borelDisc 0 r × ℂ²`
when `0 < r < 1` (`project.tex:910-922`). -/
theorem ex2_isSingularlyPerturbedSystem {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    IsSingularlyPerturbedSystem Set.univ (borelDisc 0 r) Set.univ ex2FAn ex2FSer := by
  have hsdiff : (borelDisc 0 r : Set ℂ) \ {0} = borelDisc 0 r :=
    Set.sdiff_singleton_eq_self fun h0 ↦ (mem_borelDisc_iff.mp h0).1 rfl
  have hS_cl : (0 : ℂ) ∈ closure (borelDisc 0 r \ {0}) :=
    hsdiff.symm ▸ zero_mem_closure_borelDisc hr0
  have hH_diff : DifferentiableOn ℂ ex2H
      ((Set.univ : Set ℂ) ×ˢ (borelDisc 0 r ×ˢ (Set.univ : Set (Fin 2 → ℂ)))) :=
    (ex2_differentiableOn_H_core hr1).mono
      (prod_mono Subset.rfl (prod_mono (borelDisc_subset_ball hr0) Subset.rfl))
  have hFan_diff : DifferentiableOn ℂ ex2FAn
      ((Set.univ : Set ℂ) ×ˢ (borelDisc 0 r ×ˢ (Set.univ : Set (Fin 2 → ℂ)))) := by
    refine differentiableOn_pi.mpr fun i ↦ ?_
    have hlam_p : DifferentiableOn ℂ (fun p : ℂ × ℂ × (Fin 2 → ℂ) ↦ ex2Lam i p.1)
        ((Set.univ : Set ℂ) ×ˢ (borelDisc 0 r ×ˢ (Set.univ : Set (Fin 2 → ℂ)))) := by
      fin_cases i <;> exact differentiableOn_const _
    exact hlam_p.mul ((differentiableOn_pi.mp hH_diff) i)
  have hFser_diff : ∀ k : ℕ,
      DifferentiableOn ℂ (ex2FSer k) ((Set.univ : Set ℂ) ×ˢ (Set.univ : Set (Fin 2 → ℂ))) := by
    intro k
    have hx_d : Differentiable ℂ (fun p : ℂ × (Fin 2 → ℂ) ↦ p.1) := differentiable_fst
    have hy0_d : Differentiable ℂ (fun p : ℂ × (Fin 2 → ℂ) ↦ p.2 0) :=
      (differentiable_pi.mp differentiable_snd) 0
    have hy1_d : Differentiable ℂ (fun p : ℂ × (Fin 2 → ℂ) ↦ p.2 1) :=
      (differentiable_pi.mp differentiable_snd) 1
    have hexp_x : Differentiable ℂ (fun p : ℂ × (Fin 2 → ℂ) ↦ Complex.exp (-p.1)) :=
      hx_d.neg.cexp
    refine differentiableOn_pi.mpr fun i ↦ ?_
    cases k with
    | zero =>
      fin_cases i
      · exact (hy0_d.add (hexp_x.mul ((hy1_d.cexp.sub (differentiable_const 1)).sub
          hy1_d))).differentiableOn
      · exact ((differentiable_const (-Complex.I)).mul
          (hy1_d.add (hexp_x.mul ((hy0_d.cexp.sub (differentiable_const 1)).sub
            hy0_d)))).differentiableOn
    | succ k =>
      fin_cases i
      · exact hexp_x.differentiableOn
      · exact ((differentiable_const (-Complex.I)).mul
          ((differentiable_const ((-1 : ℂ) ^ k)).mul hexp_x)).differentiableOn
  refine ⟨isOpen_univ, isOpen_univ, isOpen_borelDisc 0 r, hS_cl, hFan_diff, hFser_diff, ?_⟩
  intro x₀ _ y₀ _
  let Wx : Set ℂ := Metric.ball x₀ 1
  let Wy : Set (Fin 2 → ℂ) := Metric.ball y₀ 1
  refine ⟨Wx, Wy, Metric.isOpen_ball, Metric.isOpen_ball, subset_univ _, subset_univ _,
    Metric.mem_ball_self one_pos, Metric.mem_ball_self one_pos, fun n ↦ ?_⟩
  let Mx : ℝ := ‖x₀‖ + 1
  let My : ℝ := ‖y₀‖ + 1
  let Ex : ℝ := Real.exp Mx
  have hEx : ∀ x ∈ Wx, ‖Complex.exp (-x)‖ ≤ Ex := fun x hx ↦ by
    have hdx : ‖x - x₀‖ < 1 := by simpa [Wx, Metric.mem_ball, dist_eq_norm] using hx
    have hx_le : ‖x‖ ≤ Mx := by have := norm_sub_norm_le x x₀; dsimp [Mx]; linarith
    have hre : (-x).re ≤ Mx := by
      rw [Complex.neg_re]
      exact (neg_le_abs _).trans ((Complex.abs_re_le_norm x).trans hx_le)
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr hre
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h1m_bd : ∀ h ∈ borelDisc 0 r, ‖(1 - h)⁻¹‖ ≤ (1 - r)⁻¹ := fun h hh ↦ by
    rw [norm_inv]
    exact inv_anti₀ h1r (ex2_one_sub_ne_zero hr1 (norm_lt_of_mem_borelDisc hr0 hh)).2
  have h1p_bd : ∀ h ∈ borelDisc 0 r, ‖(1 + h)⁻¹‖ ≤ (1 - r)⁻¹ := fun h hh ↦ by
    rw [norm_inv]
    exact inv_anti₀ h1r (ex2_one_add_ne_zero hr1 (norm_lt_of_mem_borelDisc hr0 hh)).2
  cases n with
  | zero =>
    let C₀ : ℝ := My + Ex * (Real.exp My + 1 + My) + Ex * (1 - r)⁻¹ + 1
    refine ⟨C₀, by positivity, r, hr0, fun x hx y hy h hh _ ↦ ?_⟩
    have hh_lt : ‖h‖ < r := norm_lt_of_mem_borelDisc hr0 hh.1
    have hy_le : ‖y‖ ≤ My := by
      have hdy : ‖y - y₀‖ < 1 := by simpa [Wy, Metric.mem_ball, dist_eq_norm] using hy
      have := norm_sub_norm_le y y₀; dsimp [My]; linarith
    have hy0_le : ‖y 0‖ ≤ My := (norm_le_pi_norm y 0).trans hy_le
    have hy1_le : ‖y 1‖ ≤ My := (norm_le_pi_norm y 1).trans hy_le
    have hexp_bd : ∀ z : ℂ, ‖z‖ ≤ My → ‖Complex.exp z - 1 - z‖ ≤ Real.exp My + 1 + My :=
      fun z hz ↦ by
        have hexp_z : ‖Complex.exp z‖ ≤ Real.exp My := by
          rw [Complex.norm_exp]
          exact Real.exp_le_exp.mpr ((Complex.re_le_norm z).trans hz)
        calc ‖Complex.exp z - 1 - z‖ ≤ ‖Complex.exp z - 1‖ + ‖z‖ := norm_sub_le _ _
          _ ≤ (‖Complex.exp z‖ + ‖(1 : ℂ)‖) + ‖z‖ := add_le_add (norm_sub_le _ _) le_rfl
          _ ≤ Real.exp My + 1 + My := by rw [norm_one]; linarith
    have hx_bd := hEx x hx
    have h1m := h1m_bd h hh.1
    have h1p := h1p_bd h hh.1
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    fin_cases i
    · have h0 : ex2FAn (x, h, y) 0 =
          y 0 + Complex.exp (-x) * (Complex.exp (y 1) - 1 - y 1) +
            h * Complex.exp (-x) * (1 - h)⁻¹ := by
        simp [ex2FAn, ex2Lam, ex1Lam, ex2H, div_eq_mul_inv]
      rw [show ex2FAn (x, h, y) ((fun j ↦ j) ⟨0, by decide⟩) = ex2FAn (x, h, y) 0 from rfl, h0]
      have hterm2 := hexp_bd (y 1) hy1_le
      have htri :
          ‖y 0 + Complex.exp (-x) * (Complex.exp (y 1) - 1 - y 1) +
              h * Complex.exp (-x) * (1 - h)⁻¹‖ ≤
            ‖y 0‖ + ‖Complex.exp (-x)‖ * ‖Complex.exp (y 1) - 1 - y 1‖ +
              ‖h‖ * ‖Complex.exp (-x)‖ * ‖(1 - h)⁻¹‖ := by
        calc _ ≤ ‖y 0 + Complex.exp (-x) * (Complex.exp (y 1) - 1 - y 1)‖ +
                ‖h * Complex.exp (-x) * (1 - h)⁻¹‖ := norm_add_le _ _
          _ ≤ (‖y 0‖ + ‖Complex.exp (-x) * (Complex.exp (y 1) - 1 - y 1)‖) +
                ‖h‖ * ‖Complex.exp (-x)‖ * ‖(1 - h)⁻¹‖ := by
              gcongr; · exact norm_add_le _ _
              · rw [norm_mul, norm_mul]
          _ = _ := by rw [norm_mul]
      calc _ ≤ ‖y 0‖ + ‖Complex.exp (-x)‖ * ‖Complex.exp (y 1) - 1 - y 1‖ +
              ‖h‖ * ‖Complex.exp (-x)‖ * ‖(1 - h)⁻¹‖ := htri
        _ ≤ My + Ex * (Real.exp My + 1 + My) + 1 * Ex * (1 - r)⁻¹ := by
            gcongr; exact hh_lt.le.trans hr1.le
        _ ≤ C₀ := by dsimp [C₀]; linarith
    · have h1 : ex2FAn (x, h, y) 1 =
          -Complex.I * (y 1 + Complex.exp (-x) * (Complex.exp (y 0) - 1 - y 0) +
            h * Complex.exp (-x) * (1 + h)⁻¹) := by
        simp [ex2FAn, ex2Lam, ex1Lam, ex2H, div_eq_mul_inv]
      rw [show ex2FAn (x, h, y) ((fun j ↦ j) ⟨1, by decide⟩) = ex2FAn (x, h, y) 1 from rfl, h1,
        norm_mul, norm_neg, Complex.norm_I, one_mul]
      have hterm2 := hexp_bd (y 0) hy0_le
      have htri :
          ‖y 1 + Complex.exp (-x) * (Complex.exp (y 0) - 1 - y 0) +
              h * Complex.exp (-x) * (1 + h)⁻¹‖ ≤
            ‖y 1‖ + ‖Complex.exp (-x)‖ * ‖Complex.exp (y 0) - 1 - y 0‖ +
              ‖h‖ * ‖Complex.exp (-x)‖ * ‖(1 + h)⁻¹‖ := by
        calc _ ≤ ‖y 1 + Complex.exp (-x) * (Complex.exp (y 0) - 1 - y 0)‖ +
                ‖h * Complex.exp (-x) * (1 + h)⁻¹‖ := norm_add_le _ _
          _ ≤ (‖y 1‖ + ‖Complex.exp (-x) * (Complex.exp (y 0) - 1 - y 0)‖) +
                ‖h‖ * ‖Complex.exp (-x)‖ * ‖(1 + h)⁻¹‖ := by
              gcongr; · exact norm_add_le _ _
              · rw [norm_mul, norm_mul]
          _ = _ := by rw [norm_mul]
      calc _ ≤ ‖y 1‖ + ‖Complex.exp (-x)‖ * ‖Complex.exp (y 0) - 1 - y 0‖ +
              ‖h‖ * ‖Complex.exp (-x)‖ * ‖(1 + h)⁻¹‖ := htri
        _ ≤ My + Ex * (Real.exp My + 1 + My) + 1 * Ex * (1 - r)⁻¹ := by
            gcongr; exact hh_lt.le.trans hr1.le
        _ ≤ C₀ := by dsimp [C₀]; linarith
  | succ m =>
    refine ⟨Ex * (1 - r)⁻¹ + 1, by positivity, r, hr0, fun x hx y _ h hh _ ↦ ?_⟩
    have hh_lt : ‖h‖ < r := norm_lt_of_mem_borelDisc hr0 hh.1
    have hx_bd := hEx x hx
    have h1m_ne := (ex2_one_sub_ne_zero hr1 hh_lt).1
    have h1p_ne := (ex2_one_add_ne_zero hr1 hh_lt).1
    have h1m := h1m_bd h hh.1
    have h1p := h1p_bd h hh.1
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_range_succ']
    fin_cases i
    · have hrew :
          ex2FAn (x, h, y) 0 -
              ((∑ k ∈ range m, (h ^ (k + 1) • ex2FSer (k + 1) (x, y)) 0) +
                (h ^ 0 • ex2FSer 0 (x, y)) 0) =
            Complex.exp (-x) * h * ((1 - h)⁻¹ - ∑ k ∈ range m, h ^ k) := by
        simp only [ex2FAn, ex2Lam, ex1Lam, ex2H, ex2FSer, Matrix.cons_val_zero, Pi.smul_apply,
          smul_eq_mul, pow_zero, one_mul, div_eq_mul_inv]
        have hs : ∑ k ∈ range m, h ^ (k + 1) * Complex.exp (-x) =
            Complex.exp (-x) * h * ∑ k ∈ range m, h ^ k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']; ring
        rw [hs]; ring
      rw [show ex2FAn (x, h, y) ((fun j ↦ j) ⟨0, by decide⟩) = ex2FAn (x, h, y) 0 from rfl,
        show (∑ k ∈ range m, (h ^ (k + 1) • ex2FSer (k + 1) (x, y)) ((fun j ↦ j) ⟨0, by decide⟩)) =
          ∑ k ∈ range m, (h ^ (k + 1) • ex2FSer (k + 1) (x, y)) 0 from rfl,
        show (h ^ 0 • ex2FSer 0 (x, y)) ((fun j ↦ j) ⟨0, by decide⟩) =
          (h ^ 0 • ex2FSer 0 (x, y)) 0 from rfl, hrew, ex2_inv_one_sub_sub_geom h1m_ne m,
        norm_mul, norm_mul, norm_mul, norm_pow]
      calc ‖Complex.exp (-x)‖ * ‖h‖ * (‖h‖ ^ m * ‖(1 - h)⁻¹‖)
          ≤ Ex * ‖h‖ * (‖h‖ ^ m * (1 - r)⁻¹) := by gcongr
        _ = Ex * (1 - r)⁻¹ * ‖h‖ ^ (m + 1) := by rw [pow_succ']; ring
        _ ≤ (Ex * (1 - r)⁻¹ + 1) * ‖h‖ ^ (m + 1) := by gcongr; linarith
    · have hrew :
          ex2FAn (x, h, y) 1 -
              ((∑ k ∈ range m, (h ^ (k + 1) • ex2FSer (k + 1) (x, y)) 1) +
                (h ^ 0 • ex2FSer 0 (x, y)) 1) =
            -Complex.I * (Complex.exp (-x) * h * ((1 + h)⁻¹ - ∑ k ∈ range m, (-h) ^ k)) := by
        simp only [ex2FAn, ex2Lam, ex1Lam, ex2H, ex2FSer, Matrix.cons_val_one, Matrix.cons_val_zero,
          Pi.smul_apply, smul_eq_mul, pow_zero, one_mul, div_eq_mul_inv]
        have hs : ∑ k ∈ range m, h ^ (k + 1) * (-Complex.I * ((-1 : ℂ) ^ k * Complex.exp (-x))) =
            -Complex.I * (Complex.exp (-x) * h * ∑ k ∈ range m, (-h) ^ k) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [pow_succ', neg_eq_neg_one_mul h, mul_pow]
          ring
        rw [hs]; ring
      have hgeom := ex2_inv_one_sub_sub_geom (h := -h) (by simpa [sub_neg_eq_add] using h1p_ne) m
      rw [sub_neg_eq_add] at hgeom
      rw [show ex2FAn (x, h, y) ((fun j ↦ j) ⟨1, by decide⟩) = ex2FAn (x, h, y) 1 from rfl,
        show (∑ k ∈ range m, (h ^ (k + 1) • ex2FSer (k + 1) (x, y)) ((fun j ↦ j) ⟨1, by decide⟩)) =
          ∑ k ∈ range m, (h ^ (k + 1) • ex2FSer (k + 1) (x, y)) 1 from rfl,
        show (h ^ 0 • ex2FSer 0 (x, y)) ((fun j ↦ j) ⟨1, by decide⟩) =
          (h ^ 0 • ex2FSer 0 (x, y)) 1 from rfl, hrew, hgeom, norm_mul, norm_neg, Complex.norm_I,
        one_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg]
      calc ‖Complex.exp (-x)‖ * ‖h‖ * (‖h‖ ^ m * ‖(1 + h)⁻¹‖)
          ≤ Ex * ‖h‖ * (‖h‖ ^ m * (1 - r)⁻¹) := by gcongr
        _ = Ex * (1 - r)⁻¹ * ‖h‖ ^ (m + 1) := by rw [pow_succ']; ring
        _ ≤ (Ex * (1 - r)⁻¹ + 1) * ‖h‖ ^ (m + 1) := by gcongr; linarith

/-- Verification of `IsNormalForm` for Example 2 (`project.tex:923`). -/
theorem ex2_isNormalForm : IsNormalForm Set.univ Set.univ ex2FSer ex2Lam := by
  refine ⟨trivial, fun i ↦ ⟨?_, ?_⟩, fun x _ ↦ ?_, fun x _ v i ↦ ?_⟩
  · fin_cases i <;> exact differentiableOn_const _
  · intro x _
    fin_cases i
    · exact one_ne_zero
    · exact neg_ne_zero.mpr Complex.I_ne_zero
  · ext j
    fin_cases j <;> simp [ex2FSer]
  · let p0 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0
    let p1 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1
    let L : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
      ContinuousLinearMap.pi ![p0, (-Complex.I) • p1]
    have hfd_nl : ∀ k : Fin 2,
        HasFDerivAt (fun y : Fin 2 → ℂ ↦ Complex.exp (y k) - 1 - y k) (0 : (Fin 2 → ℂ) →L[ℂ] ℂ)
          0 := by
      intro k
      let pk : (Fin 2 → ℂ) →L[ℂ] ℂ :=
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) k
      have hexp : HasFDerivAt (fun y : Fin 2 → ℂ ↦ Complex.exp (y k)) pk 0 :=
        (((Complex.hasDerivAt_exp ((0 : Fin 2 → ℂ) k)).comp_hasFDerivAt
          (0 : Fin 2 → ℂ) pk.hasFDerivAt).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv (by simp)
      have hsub1 : HasFDerivAt (fun y : Fin 2 → ℂ ↦ Complex.exp (y k) - 1) pk 0 := by
        simpa using hexp.fun_sub (hasFDerivAt_const (1 : ℂ) (0 : Fin 2 → ℂ))
      exact ((hsub1.fun_sub pk.hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv (by simp)
    have hfd : HasFDerivAt (fun y : Fin 2 → ℂ ↦ ex2FSer 0 (x, y)) L 0 := by
      rw [hasFDerivAt_pi]
      intro j
      fin_cases j
      · have h0 : HasFDerivAt
            (fun y : Fin 2 → ℂ ↦ y 0 + Complex.exp (-x) * (Complex.exp (y 1) - 1 - y 1))
            (p0 + Complex.exp (-x) • (0 : (Fin 2 → ℂ) →L[ℂ] ℂ)) 0 :=
          (p0.hasFDerivAt.fun_add ((hfd_nl 1).const_mul (Complex.exp (-x)))).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl)
        simpa [L, p0] using h0
      · have h1 : HasFDerivAt
            (fun y : Fin 2 → ℂ ↦
              -Complex.I * (y 1 + Complex.exp (-x) * (Complex.exp (y 0) - 1 - y 0)))
            ((-Complex.I) • (p1 + Complex.exp (-x) • (0 : (Fin 2 → ℂ) →L[ℂ] ℂ))) 0 :=
          ((p1.hasFDerivAt.fun_add ((hfd_nl 0).const_mul (Complex.exp (-x)))).const_mul
            (-Complex.I)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
        simpa [L, p1] using h1
    rw [hfd.fderiv]
    fin_cases i <;> simp [L, p0, p1, ex2Lam, ex1Lam]

/-- First-order correction `a(x) = (-e^{-x}, -e^{-x})` for Example 2 (`project.tex:939`). -/
theorem ex2_normalFormOrderOneCoeff (x : ℂ) :
    normalFormOrderOneCoeff ex2FSer ex2Lam x = ![-Complex.exp (-x), -Complex.exp (-x)] := by
  ext i
  fin_cases i
  · simp [normalFormOrderOneCoeff_apply, ex2Lam, ex1Lam]
  · simp [normalFormOrderOneCoeff_apply, ex2Lam, ex1Lam, ← mul_assoc, Complex.I_mul_I]

/-- Uniform bound on `V_i a_i` over `ex2U d` for Example 2 (`project.tex:939`). -/
theorem ex2_va_bound {d : ℝ} (_hd : 0 < d) :
    ∃ B_va > (0 : ℝ), ∀ x ∈ ex2U d, ∀ i : Fin 2,
      ‖(ex2Lam i x)⁻¹ * deriv (fun u ↦ normalFormOrderOneCoeff ex2FSer ex2Lam u i) x‖ ≤ B_va := by
  refine ⟨Real.exp (-d), Real.exp_pos (-d), fun x hx i ↦ ?_⟩
  have ha_eq : (fun u ↦ normalFormOrderOneCoeff ex2FSer ex2Lam u i) =
      fun u ↦ -Complex.exp (-u) := by
    ext u
    rw [ex2_normalFormOrderOneCoeff]
    fin_cases i <;> rfl
  have hderiv : deriv (fun u : ℂ ↦ -Complex.exp (-u)) x = Complex.exp (-x) := by
    have hd1 : HasDerivAt (fun u : ℂ ↦ -u) (-1) x := (hasDerivAt_id x).neg
    have hd2 : HasDerivAt (fun u : ℂ ↦ Complex.exp (-u)) (Complex.exp (-x) * (-1)) x := by
      simpa [Function.comp_def] using (Complex.hasDerivAt_exp (-x)).comp x hd1
    simpa using hd2.neg.deriv
  rw [ha_eq, hderiv, norm_mul]
  have hlam_norm : ‖(ex2Lam i x)⁻¹‖ = 1 := by
    fin_cases i
    · simp [ex2Lam, ex1Lam]
    · simp [ex2Lam, ex1Lam]
  rw [hlam_norm, one_mul]
  exact ex1_norm_exp_neg_le hx.1

/-- Application of Proposition 2 (`proposition2_analytic_criterion`, ) to
Example 2 (`project.tex:908-941`): for any `d > 0` and `0 < r < 1`, the unique formal solution
`f_hat` with `f_hat 0 = 0` is locally uniformly Borel summable on `ex2U d`, and its Borel
resummation `f` is an exact holomorphic solution on `ex2U d × borelDisc 0 r₀` (`0 < r₀ < r`)
agreeing with `borelResummation U₀ f_hat` and uniquely determined by its uniform Gevrey-1 expansion
on every `U₀ ⋐ ex2U d`. -/
theorem ex2_analytic_resummation {d r : ℝ} (hd : 0 < d) (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ f_hat : ℕ → ℂ → Fin 2 → ℂ,
      IsFormalSolution (ex2U d) Set.univ ex2FSer f_hat ∧
      (∀ x ∈ ex2U d, f_hat 0 x = 0) ∧
      (∀ g_hat : ℕ → ℂ → Fin 2 → ℂ,
        IsFormalSolution (ex2U d) Set.univ ex2FSer g_hat → (∀ x ∈ ex2U d, g_hat 0 x = 0) →
          ∀ n : ℕ, Set.EqOn (g_hat n) (f_hat n) (ex2U d)) ∧
      IsLocallyUniformlyBorelSummable (ex2U d) f_hat ∧
      ∃ r₀ > (0 : ℝ), r₀ < r ∧ ∃ f : ℂ → ℂ → Fin 2 → ℂ,
        DifferentiableOn ℂ (Function.uncurry f) (ex2U d ×ˢ borelDisc 0 r₀) ∧
        (∀ x ∈ ex2U d, ∀ ℏ ∈ borelDisc 0 r₀,
          ℏ • deriv (fun u ↦ f u ℏ) x = ex2FAn (x, ℏ, f x ℏ)) ∧
        (∀ U₀ : Set ℂ, IsOpen U₀ → IsCompact (closure U₀) → closure U₀ ⊆ ex2U d →
          (∀ x ∈ U₀, ∀ ℏ ∈ borelDisc 0 r₀, f x ℏ = borelResummation U₀ f_hat x ℏ) ∧
          HasUniformGevrey1Param U₀ (borelDisc 0 r₀) f f_hat ∧
          ∀ f' : ℂ → ℂ → Fin 2 → ℂ,
            DifferentiableOn ℂ (Function.uncurry f') (U₀ ×ˢ borelDisc 0 r₀) →
            HasUniformGevrey1Param U₀ (borelDisc 0 r₀) f' f_hat →
            ∀ x ∈ U₀, ∀ ℏ ∈ borelDisc 0 r₀, f' x ℏ = f x ℏ) := by
  obtain ⟨hH_diff, M_H, hMH, hH_bd⟩ := ex2H_differentiableOn_and_bounded hd hr0 hr1 one_pos
  have hH_eq : Set.EqOn ex2H (normalisedHAn ex2FAn ex2Lam)
      (ex2U d ×ˢ ((borelDisc 0 r ∩ Metric.ball (0 : ℂ) r) ×ˢ Metric.ball (0 : Fin 2 → ℂ) 1)) := by
    intro p _
    ext i
    rw [normalisedHAn_apply, ex2FAn_apply, ← mul_assoc, inv_mul_cancel₀, one_mul]
    fin_cases i
    · exact one_ne_zero
    · exact neg_ne_zero.mpr Complex.I_ne_zero
  obtain ⟨f_hat, hf_sol, hf0, hf_uniq, hf_borel, r₀, hr₀, hr₀_r, f, hf_diff, _, hf_ode,
      hf_res⟩ :=
    proposition2_analytic_criterion isOpen_univ isOpen_univ hr0 hr0 one_pos (subset_univ _)
      (ex2_isSingularlyPerturbedSystem hr0 hr1) ex2_isNormalForm
      (ex1U1_isCommonForwardInvariant d) (ex2_va_bound hd) hMH hH_diff hH_bd hH_eq
  exact ⟨f_hat, hf_sol, hf0, hf_uniq, hf_borel, r₀, hr₀, hr₀_r, f, hf_diff, hf_ode, hf_res⟩

end Example2

/-! ### Section 3: Example 3 — A Characteristic Singularity -/

section Example3

/-- Spatial domain `X = ℂ \ {1}` for Example 3 (`project.tex:954`). -/
@[expose] def ex3X : Set ℂ :=
  ({1} : Set ℂ)ᶜ

/-- Characteristic eigenvalue `λ_1 = 1` for Example 3 (`project.tex:957`), so `V_1 = ∂_x`. -/
@[expose] noncomputable def ex3Lam : Fin 1 → ℂ → ℂ :=
  ![fun _ ↦ (1 : ℂ)]

/-- Formal `ℏ`-power-series right-hand side `G_ser` for Example 3 (`project.tex:957`):
`G_0(x, y) = (1 - x)⁻¹` and `G_{k+1} = 0`. -/
@[expose] noncomputable def ex3GSer : ℕ → ℂ × (Fin 1 → ℂ) → (Fin 1 → ℂ)
  | 0 => fun p _ ↦ (1 - p.1)⁻¹
  | _ + 1 => fun _ ↦ 0

@[simp]
theorem ex3GSer_zero (p : ℂ × (Fin 1 → ℂ)) :
    ex3GSer 0 p = fun _ ↦ (1 - p.1)⁻¹ :=
  rfl

@[simp]
theorem ex3GSer_succ (k : ℕ) (p : ℂ × (Fin 1 → ℂ)) :
    ex3GSer (k + 1) p = 0 :=
  rfl

/-- Analytic right-hand side `G_an(x, ℏ, y) = (1 - x)⁻¹` for Example 3 (`project.tex:957`). -/
@[expose] noncomputable def ex3GAn : ℂ × ℂ × (Fin 1 → ℂ) → (Fin 1 → ℂ) :=
  fun p _ ↦ (1 - p.1)⁻¹

@[simp]
theorem ex3GAn_apply (p : ℂ × ℂ × (Fin 1 → ℂ)) :
    ex3GAn p = fun _ ↦ (1 - p.1)⁻¹ :=
  rfl

/-- Explicit formal perturbative solution `ĝ(x, ℏ) = - ∑_{n ≥ 1} (n - 1)! / (1 - x)^n ℏ^n`
for Example 3 (`project.tex:963-966`). -/
@[expose] noncomputable def ex3FormalSol : ℕ → ℂ → Fin 1 → ℂ
  | 0 => fun _ _ ↦ 0
  | n + 1 => fun x _ ↦ -((n.factorial : ℂ) / (1 - x) ^ (n + 1))

@[simp]
theorem ex3FormalSol_zero (x : ℂ) : ex3FormalSol 0 x = 0 :=
  rfl

@[simp]
theorem ex3FormalSol_succ (n : ℕ) (x : ℂ) :
    ex3FormalSol (n + 1) x = fun _ ↦ -((n.factorial : ℂ) / (1 - x) ^ (n + 1)) :=
  rfl

private lemma one_sub_ne_zero_of_mem_ex3X {x : ℂ} (hx : x ∈ ex3X) : (1 : ℂ) - x ≠ 0 :=
  sub_ne_zero.mpr (fun h ↦ hx (by simp [h]))

private lemma isOpen_ex3X : IsOpen ex3X :=
  isClosed_singleton.isOpen_compl

private lemma ex3_formalComposeCoeff_succ (f : ℕ → ℂ → Fin 1 → ℂ) (m : ℕ) (x : ℂ) :
    formalComposeCoeff ex3GSer f (m + 1) x 0 = 0 := by
  rw [formalComposeCoeff_def, Finset.sum_apply, Finset.sum_range_succ']
  have htail :
      ∑ k ∈ range (m + 1),
        (((m + 1 - (k + 1)).factorial : ℂ)⁻¹ •
          iteratedDeriv (m + 1 - (k + 1))
            (fun h : ℂ ↦ ex3GSer (k + 1)
              (x, ∑ j ∈ range (m + 1 - (k + 1) + 1), h ^ j • f j x)) 0) 0 = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      simp only [ex3GSer_succ, iteratedDeriv_fun_const_zero, smul_zero, Pi.zero_apply]
  have hhead :
      (((m + 1).factorial : ℂ)⁻¹ •
        iteratedDeriv (m + 1)
          (fun h : ℂ ↦ ex3GSer 0 (x, ∑ j ∈ range (m + 1 + 1), h ^ j • f j x)) 0) 0 = 0 := by
    have hconst :
        (fun h : ℂ ↦ ex3GSer 0 (x, ∑ j ∈ range (m + 1 + 1), h ^ j • f j x)) =
          fun _ : ℂ ↦ (fun _ : Fin 1 ↦ (1 - x)⁻¹) := by
      ext h i; rfl
    rw [hconst, iteratedDeriv_const]
    simp
  simp only [Nat.sub_zero]
  rw [htail, zero_add, hhead]

private lemma ex3_deriv_formalSol_succ (n : ℕ) {x : ℂ} (hx : x ∈ ex3X) :
    deriv (fun u ↦ ex3FormalSol (n + 1) u 0) x =
      -((n + 1).factorial : ℂ) / (1 - x) ^ (n + 2) := by
  have hne : (1 : ℂ) - x ≠ 0 := one_sub_ne_zero_of_mem_ex3X hx
  have hsub : HasDerivAt (fun u : ℂ ↦ 1 - u) (-1) x :=
    (((hasDerivAt_const x (1 : ℂ)).sub (hasDerivAt_id x)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hpow : HasDerivAt (fun u : ℂ ↦ (1 - u) ^ (n + 1))
      (((n + 1 : ℕ) : ℂ) * (1 - x) ^ n * (-1)) x :=
    (((hasDerivAt_pow (n + 1) (1 - x)).comp x hsub).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
  have hpow_ne : (1 - x) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hne
  have hinv := hpow.inv hpow_ne
  have hconst := hinv.const_mul (-(n.factorial : ℂ))
  have hderiv : HasDerivAt (fun u ↦ ex3FormalSol (n + 1) u 0)
      (-(((n + 1).factorial : ℂ) / (1 - x) ^ (n + 2))) x := by
    refine (hconst.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
    · dsimp only [ex3FormalSol_succ, Pi.inv_apply]
      rw [div_eq_mul_inv, neg_mul]
    · rw [Nat.factorial_succ, Nat.cast_mul, show (1 - x) ^ (n + 2) = (1 - x) ^ n * (1 - x) ^ 2
        from by ring, show ((1 - x) ^ (n + 1)) ^ 2 = (1 - x) ^ (2 * n + 2) from by ring]
      field_simp [hne]
      ring
  simpa [neg_div] using hderiv.deriv

private lemma ex3_differentiableOn_GSer (k : ℕ) :
    DifferentiableOn ℂ (ex3GSer k) (ex3X ×ˢ Metric.ball (0 : Fin 1 → ℂ) 1) := by
  cases k with
  | zero =>
    refine differentiableOn_pi.mpr fun _ ↦ ?_
    exact ((differentiableOn_const (1 : ℂ)).sub differentiableOn_fst).inv fun p hp ↦
      one_sub_ne_zero_of_mem_ex3X hp.1
  | succ k => exact differentiableOn_const _

private lemma ex3_lam_ne_zero (i : Fin 1) {x : ℂ} (_hx : x ∈ ex3X) : ex3Lam i x ≠ 0 := by
  obtain rfl := Fin.eq_zero i
  exact one_ne_zero

/-- `ex3FormalSol` is a formal perturbative solution of the Example 3 normalised system on
`ex3X = ℂ \ {1}` (`project.tex:962-968`). -/
theorem ex3FormalSol_isFormalSolution :
    IsFormalSolution ex3X Set.univ (normalisedFormalSystem ex3GSer ex3Lam) ex3FormalSol := by
  have hdiff : ∀ n : ℕ, DifferentiableOn ℂ (ex3FormalSol n) ex3X := by
    intro n
    cases n with
    | zero => exact differentiableOn_const _
    | succ m =>
      refine differentiableOn_pi.mpr fun _ ↦ ?_
      have hden : DifferentiableOn ℂ (fun x : ℂ ↦ (1 - x) ^ (m + 1)) ex3X :=
        ((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).pow (m + 1)
      exact ((differentiableOn_const (m.factorial : ℂ)).div hden fun x hx ↦
        pow_ne_zero (m + 1) (one_sub_ne_zero_of_mem_ex3X hx)).neg.congr fun x _ ↦ by
        simp [ex3FormalSol_succ]
  have hsol_ball :
      IsFormalSolution ex3X (Metric.ball (0 : Fin 1 → ℂ) 1)
        (normalisedFormalSystem ex3GSer ex3Lam) ex3FormalSol := by
    refine (isFormalSolution_normalisedFormalSystem_iff isOpen_ex3X one_pos
      ex3_differentiableOn_GSer (fun i x hx ↦ ex3_lam_ne_zero i hx)).mpr
      ⟨hdiff, fun _ _ ↦ rfl, fun n x hx i ↦ ?_⟩
    obtain rfl := Fin.eq_zero i
    have hlam_inv : (ex3Lam 0 x)⁻¹ = 1 := by simp [ex3Lam]
    rw [hlam_inv, one_mul]
    cases n with
    | zero =>
      have hderiv0 : deriv (fun u ↦ ex3FormalSol 0 u 0) x = 0 := by simp
      have hcomp0 : formalComposeCoeff ex3GSer ex3FormalSol 0 x 0 = (1 - x)⁻¹ := by
        rw [formalComposeCoeff_zero]; rfl
      rw [hderiv0, hcomp0, zero_sub, ex3FormalSol_succ]; simp
    | succ m =>
      rw [ex3_deriv_formalSol_succ m hx, ex3_formalComposeCoeff_succ, sub_zero, ex3FormalSol_succ]
      simp [neg_div]
  exact hsol_ball.mono_Y isOpen_univ (subset_univ _)

/-- `ex3FormalSol` agrees with the canonical recursive formal solution
`normalisedFormalCoeff ex3GSer ex3Lam` on `ex3X = ℂ \ {1}` (`project.tex:962-968`). -/
theorem ex3FormalSol_eq_normalisedFormalCoeff (n : ℕ) :
    Set.EqOn (ex3FormalSol n) (normalisedFormalCoeff ex3GSer ex3Lam n) ex3X := by
  have hsol_ball :
      IsFormalSolution ex3X (Metric.ball (0 : Fin 1 → ℂ) 1)
        (normalisedFormalSystem ex3GSer ex3Lam) ex3FormalSol := by
    obtain ⟨_, _, hdiff, _, hrec⟩ :=
      (isFormalSolution_iff (X₀ := ex3X) (Y := Set.univ)
        (F := normalisedFormalSystem ex3GSer ex3Lam) (f := ex3FormalSol)).mp
        ex3FormalSol_isFormalSolution
    exact ⟨isOpen_ex3X, Metric.isOpen_ball, hdiff, fun _ _ ↦ by simp, hrec⟩
  exact eqOn_normalisedFormalCoeff_of_isFormalSolution isOpen_ex3X one_pos
    ex3_differentiableOn_GSer (fun i x hx ↦ ex3_lam_ne_zero i hx) hsol_ball n

/-- Explicit formal Borel transform of `ex3FormalSol` (`project.tex:969-976`): for every
`x ∈ ℂ \ {1}` and `t ∈ Metric.ball 0 ‖1 - x‖`,
`∑_{n ≥ 0} (t^n / n!) ex3FormalSol (n + 1) x = -(1 - x - t)⁻¹`. -/
theorem ex3_borelTransform_hasSum {x : ℂ} (hx : x ∈ ex3X) {t : ℂ}
    (ht : t ∈ Metric.ball (0 : ℂ) ‖1 - x‖) :
    HasSum (fun n : ℕ ↦ (t ^ n / (n.factorial : ℂ)) • ex3FormalSol (n + 1) x)
      (fun _ ↦ -(1 - x - t)⁻¹) := by
  have hne : (1 : ℂ) - x ≠ 0 := one_sub_ne_zero_of_mem_ex3X hx
  have ht_lt : ‖t‖ < ‖1 - x‖ := by simpa [Metric.mem_ball, dist_zero_right] using ht
  have hq : ‖t / (1 - x)‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hne)]
    exact ht_lt
  have hgeom := (hasSum_geometric_of_norm_lt_one hq).mul_left (-(1 - x)⁻¹)
  have hval : -(1 - x)⁻¹ * (1 - t / (1 - x))⁻¹ = -(1 - x - t)⁻¹ := by
    rw [neg_mul, ← mul_inv, neg_inj, inv_inj]
    field_simp [hne]
  rw [hval] at hgeom
  refine Pi.hasSum.mpr fun _ ↦ hgeom.congr_fun fun n ↦ ?_
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [Pi.smul_apply, smul_eq_mul, ex3FormalSol_succ]
  dsimp only
  rw [div_pow, pow_succ (1 - x) n]
  field_simp [hfac, hne]

/-- Failure of uniform Borel summability on any `U ⊆ ℂ \ {1}` containing `0` (`project.tex:977`):
the Borel transform at `x = 0` has a pole at `t = 1` on the positive real ray, contradicting any
exponential bound on `rayTube 0 ε`. -/
theorem ex3_not_uniformlyBorelSummable {U : Set ℂ} (hU : U ⊆ ex3X) (h0 : (0 : ℂ) ∈ U) :
    ¬ IsUniformlyBorelSummable U ex3FormalSol := by
  intro hsum
  have h0X : (0 : ℂ) ∈ ex3X := hU h0
  rw [isUniformlyBorelSummable_iff, isUniformlyBorelSummableDir_iff] at hsum
  obtain ⟨ε, hε, D, hD, K, hK, φ, hφ_diff, hφ_exp, r, hr, _, hφ_lim⟩ := hsum
  let S : Set ℂ := rayTube 0 ε ∩ Metric.ball (0 : ℂ) 1
  have hS_open : IsOpen S := (isOpen_rayTube 0 ε).inter Metric.isOpen_ball
  have hS_pre : IsPreconnected S :=
    ((convex_rayTube 0 ε).inter (convex_ball (0 : ℂ) 1)).isPreconnected
  have h0S : (0 : ℂ) ∈ S := ⟨zero_mem_rayTube hε, Metric.mem_ball_self one_pos⟩
  let f₁ : ℂ → ℂ := fun t ↦ φ (0, t) 0
  let f₂ : ℂ → ℂ := fun t ↦ -(1 - t)⁻¹
  have hf₁_diff : DifferentiableOn ℂ f₁ S := by
    have hslice : DifferentiableOn ℂ (fun t ↦ φ (0, t)) (rayTube 0 ε) :=
      hφ_diff.comp ((differentiable_const (0 : ℂ)).prodMk differentiable_id).differentiableOn
        fun _ ht ↦ ⟨h0, ht⟩
    exact ((differentiableOn_pi.mp hslice) 0).mono inter_subset_left
  have hf₂_diff : DifferentiableOn ℂ f₂ S := by
    have hball : DifferentiableOn ℂ f₂ (Metric.ball (0 : ℂ) 1) := by
      refine DifferentiableOn.neg ?_
      refine ((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).inv fun t ht h0t ↦ ?_
      have ht_lt : ‖t‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using ht
      have ht1 : t = 1 := (sub_eq_zero.mp h0t).symm
      rw [ht1, norm_one] at ht_lt
      linarith
    exact hball.mono inter_subset_right
  have hf₁_an : AnalyticOnNhd ℂ f₁ S := hf₁_diff.analyticOnNhd hS_open
  have hf₂_an : AnalyticOnNhd ℂ f₂ S := hf₂_diff.analyticOnNhd hS_open
  let ρ : ℝ := min ε (min r 1)
  have hρ : 0 < ρ := lt_min hε (lt_min hr one_pos)
  have hev : f₁ =ᶠ[𝓝 (0 : ℂ)] f₂ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ)] with t ht
    have ht_norm : ‖t‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using ht
    have htr : t ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right]
      exact ht_norm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have ht1 : t ∈ Metric.ball (0 : ℂ) ‖(1 : ℂ) - 0‖ := by
      rw [sub_zero, norm_one, Metric.mem_ball, dist_zero_right]
      exact ht_norm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hlim1 :
        Tendsto (fun N ↦ ∑ n ∈ range N, (t ^ n / (n.factorial : ℂ)) • ex3FormalSol (n + 1) 0 0)
          atTop (𝓝 (f₁ t)) := by
      have hcoord := ((continuous_apply (0 : Fin 1)).continuousAt.tendsto).comp
        (hφ_lim.tendsto_at (x := (0, t)) ⟨h0, htr⟩)
      refine hcoord.congr fun N ↦ ?_
      simp
    have hlim2 :
        Tendsto (fun N ↦ ∑ n ∈ range N, (t ^ n / (n.factorial : ℂ)) • ex3FormalSol (n + 1) 0 0)
          atTop (𝓝 (f₂ t)) := by
      have hhas := (Pi.hasSum.mp (ex3_borelTransform_hasSum h0X ht1)) 0
      simpa [f₂] using hhas.tendsto_sum_nat
    exact tendsto_nhds_unique hlim1 hlim2
  have heqOn : Set.EqOn f₁ f₂ S :=
    hf₁_an.eqOn_of_preconnected_of_eventuallyEq hf₂_an hS_pre h0S hev
  let δ : ℝ := min (1 / 2 : ℝ) (1 / (2 * D * Real.exp K + 1))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_lt_one : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let t₀ : ℂ := ((1 - δ : ℝ) : ℂ)
  have ht₀_nonneg : 0 ≤ 1 - δ := by linarith
  have ht₀_norm : ‖t₀‖ = 1 - δ := by
    simp only [t₀, Complex.norm_real, Real.norm_of_nonneg ht₀_nonneg]
  have ht₀_ray : t₀ ∈ rayTube 0 ε := by
    simpa [t₀] using ray_mem_rayTube (θ := 0) hε ht₀_nonneg
  have ht₀_ball : t₀ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, ht₀_norm]
    linarith
  have ht₀_S : t₀ ∈ S := ⟨ht₀_ray, ht₀_ball⟩
  have hlow : δ⁻¹ ≤ ‖φ (0, t₀)‖ := by
    have hval : f₁ t₀ = f₂ t₀ := heqOn ht₀_S
    have hf₂_norm : ‖f₂ t₀‖ = δ⁻¹ := by
      have h1t : (1 : ℂ) - t₀ = (δ : ℂ) := by
        simp only [t₀, Complex.ofReal_sub, Complex.ofReal_one]
        ring
      rw [show f₂ t₀ = -(1 - t₀)⁻¹ from rfl, h1t, norm_neg, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hδ_pos.le]
    calc δ⁻¹ = ‖f₁ t₀‖ := by rw [hval, hf₂_norm]
      _ ≤ ‖φ (0, t₀)‖ := norm_le_pi_norm (φ (0, t₀)) 0
  have hup : ‖φ (0, t₀)‖ ≤ D * Real.exp K := by
    have hexp := hφ_exp 0 h0 t₀ ht₀_ray
    have hKt : K * ‖t₀‖ ≤ K := by
      rw [ht₀_norm]
      nlinarith [hK.le]
    exact hexp.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hKt) hD.le)
  have hinv_le : 2 * D * Real.exp K + 1 ≤ δ⁻¹ := by
    have hδ_le : δ ≤ (2 * D * Real.exp K + 1)⁻¹ := by
      simp [δ, one_div]
    have hpos : 0 < 2 * D * Real.exp K + 1 := by positivity
    exact (le_inv_comm₀ hδ_pos hpos).mp hδ_le
  have hDexp_pos : 0 < D * Real.exp K := mul_pos hD (Real.exp_pos K)
  linarith

/-- On any open `U ⊆ ℂ \ {1}` containing `0`, `ex3FormalSol` is not locally uniformly Borel
summable (`project.tex:977`). -/
theorem ex3_not_locallyUniformlyBorelSummable {U : Set ℂ} (hU_open : IsOpen U) (hU : U ⊆ ex3X)
    (h0 : (0 : ℂ) ∈ U) :
    ¬ IsLocallyUniformlyBorelSummable U ex3FormalSol := by
  intro hloc
  rw [isLocallyUniformlyBorelSummable_iff, isLocallyUniformlyBorelSummableDir_iff] at hloc
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open 0 h0
  let U₀ : Set ℂ := Metric.ball (0 : ℂ) (r / 2)
  have hU₀_cl : closure U₀ = Metric.closedBall (0 : ℂ) (r / 2) :=
    closure_ball 0 (half_pos hr).ne'
  have hcb_sub : closure U₀ ⊆ U := by
    rw [hU₀_cl]
    exact (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  have hsum := hloc U₀ Metric.isOpen_ball
    (by rw [hU₀_cl]; exact isCompact_closedBall 0 (r / 2)) hcb_sub
  rw [← isUniformlyBorelSummable_iff] at hsum
  exact ex3_not_uniformlyBorelSummable ((Metric.ball_subset_ball (half_lt_self hr).le).trans
    (hball.trans hU)) (Metric.mem_ball_self (half_pos hr)) hsum

/-- Any curve `γ` starting at `0` with `γ'(t) = 1` on `[0, 1]` hits `1` at `t = 1`
(`project.tex:978`). -/
theorem ex3_trajectory_hits_one {γ : ℝ → ℂ} (hγ0 : γ 0 = 0)
    (hγ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt γ 1 (Set.Icc 0 1) t) :
    γ 1 = 1 := by
  let h : ℝ → ℂ := fun t ↦ γ t - (t : ℂ)
  have hh_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt h 0 (Set.Icc 0 1) t := by
    intro t ht
    have hlin : HasDerivWithinAt (fun u : ℝ ↦ (u : ℂ)) 1 (Set.Icc 0 1) t :=
      (Complex.ofRealCLM.hasFDerivAt.hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) rfl).congr_deriv (by simp)
    convert (hγ_deriv t ht).sub hlin using 1
    ring
  have hbd := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    hh_deriv (fun _ _ ↦ by simp) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hbd
  have h0 : h 0 = 0 := by simp [h, hγ0]
  rw [h0] at hbd
  exact sub_eq_zero.mp hbd

/-- No forward trajectory of `V_1 = ∂_x` in `ex3X = ℂ \ {1}` starts at `0` (`project.tex:978-979`).
-/
theorem ex3_no_forwardTrajectory_from_zero :
    ¬ ∃ γ : ℝ → ℂ, IsForwardTrajectory ex3X (fun _ ↦ (1 : ℂ)) 0 γ := by
  rintro ⟨γ, hγ0, hγ_mem, hγ_deriv⟩
  have h1 : γ 1 = 1 := ex3_trajectory_hits_one hγ0 fun t ht ↦ by
    have hd := (hγ_deriv t ht.1).mono (fun _ h ↦ h.1 : Set.Icc (0 : ℝ) 1 ⊆ Set.Ici 0)
    simpa only [inv_one] using hd
  have hmem : γ 1 ∈ ex3X := hγ_mem 1 zero_le_one
  rw [h1] at hmem
  exact hmem (Set.mem_singleton 1)

/-- No common forward-invariant domain in `ex3X = ℂ \ {1}` contains `0` (`project.tex:980`). -/
theorem ex3_no_commonForwardInvariantDomain {U : Set ℂ} (h0 : (0 : ℂ) ∈ U) :
    ¬ IsCommonForwardInvariantDomain ex3X ex3Lam U := by
  intro hU
  have hinv0 : IsForwardInvariantDomain ex3X (fun _ ↦ (1 : ℂ)) U := hU.2.2 0
  obtain ⟨γ, hγ⟩ := hinv0.2.2 0 h0
  exact ex3_no_forwardTrajectory_from_zero ⟨γ, hγ.mono hinv0.2.1⟩

/-- The open disc `U₁ = Metric.ball 0 (1 / 2)` is contained in `ex3X = ℂ \ {1}` and `ex3GAn` is
uniformly bounded by `2` on `U₁`, yet `U₁` is not forward-invariant under `V_1 = ∂_x`
(`project.tex:982-986`). -/
theorem ex3_ball_half_not_forwardInvariant :
    let U₁ : Set ℂ := Metric.ball (0 : ℂ) (1 / 2)
    U₁ ⊆ ex3X ∧
      (∀ x ∈ U₁, ∀ ℏ : ℂ, ∀ y : Fin 1 → ℂ, ‖ex3GAn (x, ℏ, y)‖ ≤ 2) ∧
      ¬ IsForwardInvariantDomain ex3X (fun _ ↦ (1 : ℂ)) U₁ := by
  intro U₁
  have hU₁_sub : U₁ ⊆ ex3X := by
    intro x hx h1
    rw [Set.mem_singleton_iff] at h1
    subst h1
    have hlt : ‖(1 : ℂ)‖ < 1 / 2 := by simpa [U₁, Metric.mem_ball, dist_zero_right] using hx
    rw [norm_one] at hlt
    linarith
  have hbd : ∀ x ∈ U₁, ∀ ℏ : ℂ, ∀ y : Fin 1 → ℂ, ‖ex3GAn (x, ℏ, y)‖ ≤ 2 := by
    intro x hx _ _
    have hx_lt : ‖x‖ < 1 / 2 := by simpa [U₁, Metric.mem_ball, dist_zero_right] using hx
    have hnorm : (1 / 2 : ℝ) < ‖1 - x‖ := by
      have htri : ‖(1 : ℂ)‖ - ‖x‖ ≤ ‖1 - x‖ := norm_sub_norm_le 1 x
      rw [norm_one] at htri
      linarith
    change ‖fun _ : Fin 1 ↦ (1 - x)⁻¹‖ ≤ 2
    rw [pi_norm_const, norm_inv]
    exact (inv_anti₀ (by norm_num) hnorm.le).trans_eq (by norm_num)
  have hnot : ¬ IsForwardInvariantDomain ex3X (fun _ ↦ (1 : ℂ)) U₁ := by
    intro hinv
    rw [isForwardInvariantDomain_const_iff Metric.isOpen_ball hU₁_sub] at hinv
    have hmem1 := hinv 0 (Metric.mem_ball_self (by norm_num)) 1 zero_le_one
    have hlt : ‖(1 : ℂ)‖ < 1 / 2 := by
      simpa [U₁, Metric.mem_ball, dist_zero_right] using hmem1
    rw [norm_one] at hlt
    linarith
  exact ⟨hU₁_sub, hbd, hnot⟩

end Example3

end Papers.arxiv_2201_04526
