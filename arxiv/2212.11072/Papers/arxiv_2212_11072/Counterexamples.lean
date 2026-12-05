module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuusuke Sugiyama, "Global existence and
   Blow-up for the 1D damped compressible Euler equations with time and space dependent
   perturbation", arXiv:2212.11072v2, https://arxiv.org/abs/2212.11072, DOI:
   https://doi.org/10.1016/j.na.2024.113658. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_11072.CauchyProblem
public import Papers.arxiv_2212_11072.RiccatiBlowUp

/-!
# Theorem 1.2 and Remark 1.3 Lifespan Counterexamples (`arXiv:2212.11072v2`)

Genuine-carrier counterexamples on the canonical maximal solution `(eulerMaxSolU, eulerMaxSolV)`
disproving the uncentered literal smallness inequality for $u$ and $p'(u)$ in Theorem 1.2
(`\label{main5g}`, `main.tex` `v2` lines 176–185) and the literal inequality sign in Remark 1.3
(`main.tex` `v2` lines 191–200) of `arXiv:2212.11072v2` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2212_11072.not_theorem_main5g_literal_u_and_pressure_smallness`: global
  stationary counterexample at $\gamma = 2$, $\mu_0 = 1$,
  $a = \mathrm{constAddCanonicalDamping}\,1$, and $(\varphi, \psi) = (0, 0)$ showing $u^* \equiv 1$,
  $v^* \equiv 0$, $T^* = \infty$, and
  $|u^*(0, 0)| + |p'(u^*(0, 0))| = 2 > C \varepsilon$ for arbitrarily small $\varepsilon > 0$
  and any constant $C > 0$ independent of $\varepsilon$.
- `Papers.arxiv_2212_11072.not_remark_small_riemann_literal_sign_lifespan`: maximal-lifespan
  disproof of the literal `>` / $C / (\cdot - K^*)$ sign in Remark 1.3 on $(u_0, v_0) = (1, 0)$
  with `canonicalDamping` ($\gamma = 2$, $T^* = \infty$).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.11072v2`):
- Lines 176–185 (Theorem 1.2 `\label{main5g}`, literal smallness inequality at lines 181–182):
  `not_theorem_main5g_literal_u_and_pressure_smallness`.
- Lines 187–203 (Remark 1.3 literal inequality direction at lines 191–200):
  `not_remark_small_riemann_literal_sign_lifespan`.

## Formalization notes

- Theorem 1.2 (`main.tex`, `v2`, lines 181–182): the displayed
  inequality prints `\|(u, v)\|_{L^\infty([0,\infty)\times\mathbb{R})} + ... +`
  `\|p'(u)\|_{L^\infty([0,\infty)\times\mathbb{R})} \le C\varepsilon` instead of centering $u - 1$
  and $p'(u) - p'(1)$ around the constant equilibrium $(1, 0)$. For $\gamma = 2$, $\mu_0 = 1$,
  `constAddCanonicalDamping 1`, and $(\varphi, \psi) = (0, 0)$, the unique global maximal solution
  $(u^*, v^*) \equiv (1, 0)$ satisfies $|u^*(0, 0)| + |p'(u^*(0, 0))| = 2 > C\varepsilon$ for small
  $\varepsilon \in (0, \varepsilon_1]$ and any $C > 0$ independent of $\varepsilon$.
- Remark 1.3 (`main.tex`, `v2`, lines 191–200): the literal
  condition $r_x(0, 0) > -K^*$ or $s_x(0, 0) > -K^*$ with $C / (r_x(0, 0) - K^*)$ or
  $C / (s_x(0, 0) - K^*)$ fails on the global stationary solution $(u_0, v_0) = (1, 0)$ with
  `canonicalDamping` ($T^* = \infty$).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_11072

open Set
open scoped ENNReal

/-! ### 1. Shared Constant-Profile Helpers -/

section ConstantProfileHelpers

private lemma isBoundedC1Real_const (c : ℝ) : IsBoundedC1Real (fun _ : ℝ ↦ c) :=
  isBoundedC1Real_iff.mpr ⟨contDiff_const, |c|, abs_nonneg c, fun _ ↦
    ⟨le_rfl, by rw [deriv_const, abs_zero]; exact abs_nonneg c⟩⟩

private lemma isBoundedC1Real_zero : IsBoundedC1Real (0 : ℝ → ℝ) :=
  isBoundedC1Real_const (0 : ℝ)

private lemma linfRealNorm_zero : linfRealNorm (0 : ℝ → ℝ) = 0 := by
  rw [linfRealNorm_def]
  simp

end ConstantProfileHelpers

/-! ### 2. Disproof of the Literal Uncentered Smallness Inequality in Theorem 1.2 -/

section TheoremMain5gCounterexample

/-- Genuine-carrier counterexample to the literal uncentered smallness inequality
$\|(u, v)\|_{L^\infty} + \|(u_t, v_t)\|_{L^\infty} + \|(u_x, v_x)\|_{L^\infty} +
\|p'(u)\|_{L^\infty} \le C \varepsilon$ in Theorem 1.2 (`main.tex`,
`v2`, lines 181–182): for $\gamma = 2$, $\mu_0 = 1$, $a = \mathrm{constAddCanonicalDamping}\,1$,
$C_a = 3 + 2\pi$, and $(\varphi, \psi) = (0, 0)$, all hypotheses of Theorem 1.2 hold; for every
$\varepsilon_1 > 0$ and every $C > 0$ independent of $\varepsilon$, taking
$\varepsilon = \min(\varepsilon_1, 1/C) \in (0, \varepsilon_1]$ yields the global maximal
equilibrium $(u^*, v^*) \equiv (1, 0)$ ($T^* = \infty$) satisfying
$|u^*(0, 0)| + |p'(u^*(0, 0))| = 2 > C \varepsilon$. -/
theorem not_theorem_main5g_literal_u_and_pressure_smallness :
    ∃ (γ μ₀ : ℝ) (a : ℝ → ℝ → ℝ) (a₁ a₂ : ℝ → ℝ) (Ca : ℝ) (φ ψ : ℝ → ℝ),
      1 < γ ∧ 0 < μ₀ ∧ IsPerturbedDampingBound μ₀ a a₁ a₂ Ca ∧
      (∀ t ≥ 0, ∀ x : ℝ, 0 ≤ a t x) ∧
      IsBoundedC1Real φ ∧ IsBoundedC1Real ψ ∧
      ∀ ε₁ > 0, ∀ C > 0, ∃ ε ∈ Ioc 0 ε₁,
        (∃ δ₀ > 0, ∀ x : ℝ, δ₀ ≤ perturbedInitU ε φ x) ∧
        eulerMaxLifespan γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) = ⊤ ∧
        (∀ t ≥ 0, ∀ x : ℝ,
          eulerMaxSolU γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) t x = 1 ∧
          eulerMaxSolV γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) t x = 0) ∧
        |eulerMaxSolU γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) 0 0| +
            |deriv (lagrangianPressure γ)
              (eulerMaxSolU γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) 0 0)| = 2 ∧
        C * ε < 2 ∧
        ¬ (|eulerMaxSolU γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) 0 0| +
            |eulerMaxSolV γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) 0 0| +
            |deriv (lagrangianPressure γ)
              (eulerMaxSolU γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) 0 0)| ≤ C * ε) ∧
        ¬ ((⨆ t ∈ Ici (0 : ℝ), pairLinfENNNormOn univ
              (eulerMaxSolU γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) t)
              (eulerMaxSolV γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) t)) +
            (⨆ t ∈ Ici (0 : ℝ), pairLinfENNNormOn univ
              (fun x ↦ derivWithin (fun τ ↦
                eulerMaxSolU γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) τ x) (Ici 0) t)
              (fun x ↦ derivWithin (fun τ ↦
                eulerMaxSolV γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) τ x) (Ici 0) t)) +
            (⨆ t ∈ Ici (0 : ℝ), pairLinfENNNormOn univ
              (fun x ↦ deriv (fun y ↦
                eulerMaxSolU γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) t y) x)
              (fun x ↦ deriv (fun y ↦
                eulerMaxSolV γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) t y) x)) +
            (⨆ t ∈ Ici (0 : ℝ), linfENNNormOn univ fun x ↦ deriv (lagrangianPressure γ)
              (eulerMaxSolU γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) t x)) ≤
          ENNReal.ofReal (C * ε)) := by
  have hdamp := isPerturbedDampingBound_constAddCanonicalDamping zero_le_one
  have ha_c1 := hdamp.boundedC1HalfSpace
  refine ⟨2, 1, constAddCanonicalDamping 1, canonicalDampingTime, canonicalDampingSpace,
    3 + 2 * Real.pi, 0, 0, by norm_num, one_pos, hdamp,
    constAddCanonicalDamping_nonneg zero_le_one, isBoundedC1Real_zero, isBoundedC1Real_zero,
    fun ε₁ hε₁ C hC ↦ ?_⟩
  let ε : ℝ := min ε₁ (1 / C)
  have hε_pos : 0 < ε := lt_min hε₁ (one_div_pos.mpr hC)
  have hu₀ : perturbedInitU ε (0 : ℝ → ℝ) = fun _ ↦ 1 := funext fun _ ↦ by simp
  have hv₀ : perturbedInitV ε (0 : ℝ → ℝ) = 0 := funext fun _ ↦ by simp
  have htop : eulerMaxLifespan 2 (constAddCanonicalDamping 1)
      (perturbedInitU ε 0) (perturbedInitV ε 0) = ⊤ := by
    rw [hu₀, hv₀]
    by_contra hne
    set T : ℝ := (eulerMaxLifespan 2 (constAddCanonicalDamping 1) (fun _ ↦ 1) 0).toReal
    have hsol := isSeparatedVacuumEulerSolOn_const 2 (constAddCanonicalDamping 1) one_pos
      (ENNReal.toReal_nonneg : 0 ≤ T)
    have hlt := (eq_eulerMaxSol_of_isSeparatedVacuumEulerSolOn (by norm_num : (1 : ℝ) < 2)
      ha_c1 hsol).1
    rw [ENNReal.ofReal_toReal hne] at hlt
    exact hlt.false
  have hconst : ∀ t ≥ 0, ∀ x : ℝ,
      eulerMaxSolU 2 (constAddCanonicalDamping 1) (perturbedInitU ε 0)
        (perturbedInitV ε 0) t x = 1 ∧
      eulerMaxSolV 2 (constAddCanonicalDamping 1) (perturbedInitU ε 0)
        (perturbedInitV ε 0) t x = 0 := by
    intro t ht x
    rw [hu₀, hv₀]
    have hsol := isSeparatedVacuumEulerSolOn_const 2 (constAddCanonicalDamping 1) one_pos ht
    have heq := (eq_eulerMaxSol_of_isSeparatedVacuumEulerSolOn (by norm_num : (1 : ℝ) < 2)
      ha_c1 hsol).2 t ⟨ht, le_rfl⟩ x
    exact ⟨heq.1.symm, heq.2.symm⟩
  obtain ⟨hu00, hv00⟩ := hconst 0 le_rfl 0
  have hp00 : deriv (lagrangianPressure 2)
      (eulerMaxSolU 2 (constAddCanonicalDamping 1)
        (perturbedInitU ε 0) (perturbedInitV ε 0) 0 0) = -1 := by
    rw [hu00, deriv_lagrangianPressure (by norm_num) one_pos, Real.one_rpow]
  have hsum2 : |eulerMaxSolU 2 (constAddCanonicalDamping 1)
        (perturbedInitU ε 0) (perturbedInitV ε 0) 0 0| +
      |deriv (lagrangianPressure 2)
        (eulerMaxSolU 2 (constAddCanonicalDamping 1)
          (perturbedInitU ε 0) (perturbedInitV ε 0) 0 0)| = 2 := by
    rw [hp00, hu00]; norm_num
  have hCε_le : C * ε ≤ 1 := by
    calc C * ε ≤ C * (1 / C) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
      _ = 1 := mul_one_div_cancel hC.ne'
  have hCε_lt : C * ε < 2 := by linarith
  have hnot_pt : ¬ (|eulerMaxSolU 2 (constAddCanonicalDamping 1)
        (perturbedInitU ε 0) (perturbedInitV ε 0) 0 0| +
      |eulerMaxSolV 2 (constAddCanonicalDamping 1)
        (perturbedInitU ε 0) (perturbedInitV ε 0) 0 0| +
      |deriv (lagrangianPressure 2)
        (eulerMaxSolU 2 (constAddCanonicalDamping 1)
          (perturbedInitU ε 0) (perturbedInitV ε 0) 0 0)| ≤ C * ε) := by
    rw [hv00, abs_zero, add_zero, hsum2]
    exact not_le_of_gt hCε_lt
  have hnot_linf :
      ¬ ((⨆ t ∈ Ici (0 : ℝ), pairLinfENNNormOn univ
            (eulerMaxSolU 2 (constAddCanonicalDamping 1) (perturbedInitU ε 0)
              (perturbedInitV ε 0) t)
            (eulerMaxSolV 2 (constAddCanonicalDamping 1) (perturbedInitU ε 0)
              (perturbedInitV ε 0) t)) +
          (⨆ t ∈ Ici (0 : ℝ), pairLinfENNNormOn univ
            (fun x ↦ derivWithin (fun τ ↦
              eulerMaxSolU 2 (constAddCanonicalDamping 1) (perturbedInitU ε 0)
                (perturbedInitV ε 0) τ x) (Ici 0) t)
            (fun x ↦ derivWithin (fun τ ↦
              eulerMaxSolV 2 (constAddCanonicalDamping 1) (perturbedInitU ε 0)
                (perturbedInitV ε 0) τ x) (Ici 0) t)) +
          (⨆ t ∈ Ici (0 : ℝ), pairLinfENNNormOn univ
            (fun x ↦ deriv (fun y ↦
              eulerMaxSolU 2 (constAddCanonicalDamping 1) (perturbedInitU ε 0)
                (perturbedInitV ε 0) t y) x)
            (fun x ↦ deriv (fun y ↦
              eulerMaxSolV 2 (constAddCanonicalDamping 1) (perturbedInitU ε 0)
                (perturbedInitV ε 0) t y) x)) +
          (⨆ t ∈ Ici (0 : ℝ), linfENNNormOn univ fun x ↦ deriv (lagrangianPressure 2)
            (eulerMaxSolU 2 (constAddCanonicalDamping 1) (perturbedInitU ε 0)
              (perturbedInitV ε 0) t x)) ≤
        ENNReal.ofReal (C * ε)) := by
    have hu_enn : ENNReal.ofReal 1 ≤
        ⨆ t ∈ Ici (0 : ℝ), pairLinfENNNormOn univ
          (eulerMaxSolU 2 (constAddCanonicalDamping 1) (perturbedInitU ε 0)
            (perturbedInitV ε 0) t)
          (eulerMaxSolV 2 (constAddCanonicalDamping 1) (perturbedInitU ε 0)
            (perturbedInitV ε 0) t) := by
      refine le_trans ?_ (le_iSup₂ (0 : ℝ) (mem_Ici.mpr le_rfl))
      refine le_trans ?_ (le_pairLinfENNNormOn _ _ (mem_univ (0 : ℝ)))
      simp [hu00, hv00]
    have hp_enn : ENNReal.ofReal 1 ≤
        ⨆ t ∈ Ici (0 : ℝ), linfENNNormOn univ fun x ↦ deriv (lagrangianPressure 2)
          (eulerMaxSolU 2 (constAddCanonicalDamping 1) (perturbedInitU ε 0)
            (perturbedInitV ε 0) t x) := by
      refine le_trans ?_ (le_iSup₂ (0 : ℝ) (mem_Ici.mpr le_rfl))
      refine le_trans ?_ (le_linfENNNormOn _ (mem_univ (0 : ℝ)))
      rw [hp00, abs_neg, abs_one]
    have h2_le : ENNReal.ofReal 2 ≤
        (⨆ t ∈ Ici (0 : ℝ), pairLinfENNNormOn univ
            (eulerMaxSolU 2 (constAddCanonicalDamping 1) (perturbedInitU ε 0)
              (perturbedInitV ε 0) t)
            (eulerMaxSolV 2 (constAddCanonicalDamping 1) (perturbedInitU ε 0)
              (perturbedInitV ε 0) t)) +
          (⨆ t ∈ Ici (0 : ℝ), pairLinfENNNormOn univ
            (fun x ↦ derivWithin (fun τ ↦
              eulerMaxSolU 2 (constAddCanonicalDamping 1) (perturbedInitU ε 0)
                (perturbedInitV ε 0) τ x) (Ici 0) t)
            (fun x ↦ derivWithin (fun τ ↦
              eulerMaxSolV 2 (constAddCanonicalDamping 1) (perturbedInitU ε 0)
                (perturbedInitV ε 0) τ x) (Ici 0) t)) +
          (⨆ t ∈ Ici (0 : ℝ), pairLinfENNNormOn univ
            (fun x ↦ deriv (fun y ↦
              eulerMaxSolU 2 (constAddCanonicalDamping 1) (perturbedInitU ε 0)
                (perturbedInitV ε 0) t y) x)
            (fun x ↦ deriv (fun y ↦
              eulerMaxSolV 2 (constAddCanonicalDamping 1) (perturbedInitU ε 0)
                (perturbedInitV ε 0) t y) x)) +
          (⨆ t ∈ Ici (0 : ℝ), linfENNNormOn univ fun x ↦ deriv (lagrangianPressure 2)
            (eulerMaxSolU 2 (constAddCanonicalDamping 1) (perturbedInitU ε 0)
              (perturbedInitV ε 0) t x)) := by
      conv_lhs => rw [show (2 : ℝ) = 1 + 1 by norm_num, ENNReal.ofReal_add zero_le_one zero_le_one]
      exact add_le_add ((hu_enn.trans le_self_add).trans le_self_add) hp_enn
    have hlt_enn : ENNReal.ofReal (C * ε) < ENNReal.ofReal 2 :=
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hCε_lt
    exact not_le_of_gt (hlt_enn.trans_le h2_le)
  exact ⟨ε, ⟨hε_pos, min_le_left _ _⟩, ⟨1, one_pos, fun _ ↦ by rw [hu₀]⟩, htop, hconst,
    hsum2, hCε_lt, hnot_pt, hnot_linf⟩

end TheoremMain5gCounterexample

/-! ### 3. Lifespan-Level Disproof of the Literal Remark 1.3 Sign -/

section RemarkSmallRiemannCounterexample

/-- Lifespan-level counterexample to the literal inequality direction in Remark 1.3
(`main.tex`, `v2`, lines 191–200): on the stationary Cauchy datum
$(u_0, v_0) = (1, 0)$ with `canonicalDamping` and $\gamma = 2$, the maximal lifespan is
`eulerMaxLifespan = ⊤` (global existence) while $r_x(0, 0) = 0 > -K^*$ and
$s_x(0, 0) = 0 > -K^*$ for every $K^* > 0$, violating both finite-time blow-up and the literal
bound $T^* \le C / (r_x(0, 0) - K^*)$ or $T^* \le C / (s_x(0, 0) - K^*)$. -/
theorem not_remark_small_riemann_literal_sign_lifespan :
    ∃ (γ : ℝ) (a : ℝ → ℝ → ℝ) (a₁ a₂ : ℝ → ℝ) (Ca : ℝ) (u₀ v₀ : ℝ → ℝ),
      1 < γ ∧ IsSeparatedDampingBound a a₁ a₂ Ca ∧
      IsBoundedC1Real u₀ ∧ IsBoundedC1Real v₀ ∧
      (∃ δ₀ > 0, ∀ x : ℝ, δ₀ ≤ u₀ x) ∧
      riemannPhi γ (eulerMaxSolU γ a u₀ v₀) (eulerMaxSolV γ a u₀ v₀) 0 ≤
        smallInitRiemannDelta γ Ca ∧
      eulerMaxLifespan γ a u₀ v₀ = ⊤ ∧
      ∀ Kstar > 0, ∀ C > 0,
        (deriv (fun x ↦ riemannR γ (u₀ x) (v₀ x)) 0 = 0 ∧
          deriv (fun x ↦ riemannS γ (u₀ x) (v₀ x)) 0 = 0) ∧
        (deriv (fun x ↦ riemannR γ (u₀ x) (v₀ x)) 0 > -Kstar ∧
          deriv (fun x ↦ riemannS γ (u₀ x) (v₀ x)) 0 > -Kstar) ∧
        ¬ (eulerMaxLifespan γ a u₀ v₀ ≤
            ENNReal.ofReal (C / (deriv (fun x ↦ riemannR γ (u₀ x) (v₀ x)) 0 - Kstar)) ∨
          eulerMaxLifespan γ a u₀ v₀ ≤
            ENNReal.ofReal (C / (deriv (fun x ↦ riemannS γ (u₀ x) (v₀ x)) 0 - Kstar))) := by
  let u₀ : ℝ → ℝ := fun _ ↦ 1
  let v₀ : ℝ → ℝ := 0
  have htop : eulerMaxLifespan 2 canonicalDamping u₀ v₀ = ⊤ := by
    by_contra hne
    set T : ℝ := (eulerMaxLifespan 2 canonicalDamping u₀ v₀).toReal
    have hsol := isSeparatedVacuumEulerSolOn_const 2 canonicalDamping one_pos
      (ENNReal.toReal_nonneg : 0 ≤ T)
    have hlt := (eq_eulerMaxSol_of_isSeparatedVacuumEulerSolOn (by norm_num : (1 : ℝ) < 2)
      isSeparatedDampingBound_canonicalDamping.boundedC1HalfSpace hsol).1
    rw [ENNReal.ofReal_toReal hne] at hlt
    exact hlt.false
  refine ⟨2, canonicalDamping, canonicalDampingTime, canonicalDampingSpace, 3 + 2 * Real.pi,
    u₀, v₀, by norm_num, isSeparatedDampingBound_canonicalDamping, isBoundedC1Real_const 1,
    isBoundedC1Real_zero, ⟨1, one_pos, fun _ ↦ le_rfl⟩, ?_, htop, ?_⟩
  · have hΦ0 : riemannPhi 2 (eulerMaxSolU 2 canonicalDamping u₀ v₀)
        (eulerMaxSolV 2 canonicalDamping u₀ v₀) 0 = 0 := by
      have hu_init : ∀ x : ℝ, eulerMaxSolU 2 canonicalDamping u₀ v₀ 0 x = 1 := fun x ↦
        eulerMaxSolU_init (by norm_num : (1 : ℝ) < 2) canonicalDamping (u₀ := u₀) (v₀ := v₀)
          (hu₀ := one_pos)
      have hv_init : ∀ x : ℝ, eulerMaxSolV 2 canonicalDamping u₀ v₀ 0 x = 0 := fun x ↦
        eulerMaxSolV_init (by norm_num : (1 : ℝ) < 2) canonicalDamping (u₀ := u₀) (v₀ := v₀)
          (hu₀ := one_pos)
      rw [riemannPhi_zero]
      simp_rw [hu_init, hv_init, riemannR_one_zero, riemannS_one_zero]
      have h0 : linfRealNorm (fun _ : ℝ ↦ (0 : ℝ)) = 0 := linfRealNorm_zero
      rw [h0, add_zero]
    rw [hΦ0]
    exact (smallInitRiemannDelta_pos (by norm_num : (1 : ℝ) < 2) (3 + 2 * Real.pi)).le
  · intro Kstar hKstar C _
    have hdr : deriv (fun x ↦ riemannR 2 (u₀ x) (v₀ x)) 0 = 0 := by
      simp [u₀, v₀, deriv_const]
    have hds : deriv (fun x ↦ riemannS 2 (u₀ x) (v₀ x)) 0 = 0 := by
      simp [u₀, v₀, deriv_const]
    rw [hdr, hds, htop]
    exact ⟨⟨rfl, rfl⟩, ⟨by linarith, by linarith⟩, by simp⟩

end RemarkSmallRiemannCounterexample

end Papers.arxiv_2212_11072
