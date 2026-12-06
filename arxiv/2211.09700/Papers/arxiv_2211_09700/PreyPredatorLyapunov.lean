module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abha Tripathi, S. P. Tiwari, J. Kavikumar,
   "Granular F-transform and its application", arXiv:2211.09700 (v1),
   https://arxiv.org/abs/2211.09700. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09700.PreyPredatorStability
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Goh–Volterra Analysis and Parameterized Local Lyapunov Repair for $E_7$

Theorem 4.2 (`abb.tex:754-790`) of `arXiv:2211.09700v1`
(*Granular $F$-transform and its application* by Abha Tripathi, S. P. Tiwari, and J. Kavikumar),
formalized under standard Lean axioms.

## Main declarations

- **Goh–Volterra Lyapunov function and exact orbital derivative**:
  `gohVolterraLyapunov`, `gohVolterraLyapunov_def`, `gohVolterraLyapunov_self`,
  `gohVolterraLyapunov_pos`, `gohVolterra_orbitalDeriv_eq`, `hasDerivAt_gohVolterraLyapunov_comp`.
- **Global stability and orbital-derivative counterexamples (`abb.tex:754-790`)**:
  `erratum_thm4_2_coexistence_equilibrium_blocks_global`,
  `erratum_thm4_2_gohVolterra_deriv_vanishes_and_pos`,
  `erratum_thm4_2_not_global_parameterizedLyapunovStable`,
  `erratum_thm4_2_not_global_decoupledParameterizedLyapunovStable`.
- **Repaired local quadratic Lyapunov and exponential decay theorems (crisp and fuzzy)**:
  `preyPredatorQuadraticLyapunov`, `exists_ball_lyapunov_and_expDecay_eqE7`,
  `exists_ball_isParameterizedLyapunovStableOn_eqE7`,
  `exists_ball_isDecoupledParameterizedLyapunovStableOn_eqE7`,
  `stableEqE7Coeff_parameterizedLyapunovStable_and_not_global`,
  `decoupledStableEqE7Coeff_decoupledParameterizedLyapunovStable_and_not_global`.

## Source correspondence

From Section 4.2 of `abb.tex` (`arXiv:2211.09700v1`, lines
754–790):
- Theorem 4.2 Goh–Volterra function and orbital derivative:
  `gohVolterraLyapunov`, `gohVolterraLyapunov_self`, `gohVolterraLyapunov_pos`,
  `gohVolterra_orbitalDeriv_eq`, `hasDerivAt_gohVolterraLyapunov_comp`.
- Counterexamples to global asymptotic stability and negative orbital definiteness:
  `erratum_thm4_2_coexistence_equilibrium_blocks_global`,
  `erratum_thm4_2_gohVolterra_deriv_vanishes_and_pos`,
  `erratum_thm4_2_not_global_parameterizedLyapunovStable`,
  `erratum_thm4_2_not_global_decoupledParameterizedLyapunovStable`.
- Repaired local quadratic Lyapunov stability and exponential decay (crisp and fuzzy-parameterized
  on positive-orthant balls): `preyPredatorQuadraticLyapunov`,
  `exists_ball_lyapunov_and_expDecay_eqE7`, `exists_ball_isParameterizedLyapunovStableOn_eqE7`,
  `exists_ball_isDecoupledParameterizedLyapunovStableOn_eqE7`,
  `stableEqE7Coeff_parameterizedLyapunovStable_and_not_global`,
  `decoupledStableEqE7Coeff_decoupledParameterizedLyapunovStable_and_not_global`.

## Formalization Notes

Theorem 4.2 (`abb.tex:754-790`) omits the mutualism cross terms
`+ 2 * r * (p - p_e) * (q - q_e) + q_e * (p - p_e) * (r - r_e) + p_e * (q - q_e) * (r - r_e)` in
the expanded orbital derivative (`abb.tex:783-787`):
- Whenever `a₃ * √(a₁ * a₂) ≠ a₄ + a₅`, the positive coexistence equilibrium $E_6 \in (0, \infty)^3$
  blocks global convergence to $E_7$ (`erratum_thm4_2_coexistence_equilibrium_blocks_global`) and
  global parameterized HMF Lyapunov stability on `(0, ∞)³`
  (`erratum_thm4_2_not_global_parameterizedLyapunovStable`).
- Near any positive $E_7$, $\dot{V}$ vanishes along `(p_e + ε √a₂, q_e + ε √a₁, r_e) ≠ E_7` and
  attains `+180 > 0` at `(10, 10, 2)` under all hypotheses of `abb.tex:789`
  (`erratum_thm4_2_gohVolterra_deriv_vanishes_and_pos`).
- Repaired crisp and fuzzy-parameterized local quadratic Lyapunov stability, positive-orthant ball
  invariance, and cut-wise exponential decay are proved in `exists_ball_lyapunov_and_expDecay_eqE7`
  and `exists_ball_isParameterizedLyapunovStableOn_eqE7`, and instantiated on the non-crisp
  positive fuzzy tuple `stableEqE7Coeff` in
  `stableEqE7Coeff_parameterizedLyapunovStable_and_not_global`. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2211_09700

open NumericalAnalysis Polynomial

private lemma forall_fin_three_lyap {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

/-! ### Goh–Volterra function, orbital derivative, and global-stability counterexamples -/

/-- Goh–Volterra logarithmic candidate function (`abb.tex:757`) centered at `xe : Fin 3 → ℝ`. -/
noncomputable def gohVolterraLyapunov (xe x : Fin 3 → ℝ) : ℝ :=
  ∑ c : Fin 3, (x c - xe c - xe c * Real.log (x c / xe c))

theorem gohVolterraLyapunov_def (xe x : Fin 3 → ℝ) :
    gohVolterraLyapunov xe x =
      ∑ c : Fin 3, (x c - xe c - xe c * Real.log (x c / xe c)) := by rfl

/-- `gohVolterraLyapunov xe xe = 0` for any positive `xe`. -/
theorem gohVolterraLyapunov_self {xe : Fin 3 → ℝ} (hxe : ∀ c, 0 < xe c) :
    gohVolterraLyapunov xe xe = 0 := by
  rw [gohVolterraLyapunov_def]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  rw [div_self (hxe c).ne', Real.log_one]; ring

/-- Strict positivity `0 < gohVolterraLyapunov xe x` on `(0, ∞)³ \ {xe}`. -/
theorem gohVolterraLyapunov_pos {xe x : Fin 3 → ℝ}
    (hxe : ∀ c, 0 < xe c) (hx : ∀ c, 0 < x c) (hne : x ≠ xe) :
    0 < gohVolterraLyapunov xe x := by
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hne
  rw [gohVolterraLyapunov_def]
  refine Finset.sum_pos' (fun c _ ↦ ?_) ⟨c₀, Finset.mem_univ c₀, ?_⟩
  · have hle := Real.log_le_sub_one_of_pos (div_pos (hx c) (hxe c))
    have hm := mul_le_mul_of_nonneg_left hle (hxe c).le
    have hid : xe c * (x c / xe c - 1) = x c - xe c := by
      have hne_c : xe c ≠ 0 := (hxe c).ne'; field_simp
    linarith
  · have hdiv_ne : x c₀ / xe c₀ ≠ 1 := fun h1 ↦ hc₀ ((div_eq_one_iff_eq (hxe c₀).ne').mp h1)
    have hlt := Real.log_lt_sub_one_of_pos (div_pos (hx c₀) (hxe c₀)) hdiv_ne
    have hm := mul_lt_mul_of_pos_left hlt (hxe c₀)
    have hid : xe c₀ * (x c₀ / xe c₀ - 1) = x c₀ - xe c₀ := by
      have hne_c : xe c₀ ≠ 0 := (hxe c₀).ne'; field_simp
    linarith

/-- Repaired exact orbital derivative identity for `gohVolterraLyapunov` (`abb.tex:760-787` with
the omitted mutualism terms `+ 2 * x 2 * dx * dy + xe 1 * dx * dz + xe 0 * dy * dz` restored). -/
theorem gohVolterra_orbitalDeriv_eq {a₁ a₂ a₃ a₄ a₅ : ℝ} {xe x : Fin 3 → ℝ}
    (heq : IsPreyPredatorEquilibrium a₁ a₂ a₃ a₄ a₅ xe)
    (hxe : ∀ c, 0 < xe c) (hx : ∀ c, 0 < x c) :
    let dx := x 0 - xe 0
    let dy := x 1 - xe 1
    let dz := x 2 - xe 2
    ∑ c : Fin 3, ((x c - xe c) / x c) * preyPredatorField a₁ a₂ a₃ a₄ a₅ x c =
      -a₁ * dx ^ 2 - a₂ * dy ^ 2 - a₃ * dz ^ 2 +
        2 * x 2 * dx * dy + (a₄ - 1 + xe 1) * dx * dz + (a₅ - 1 + xe 0) * dy * dz := by
  intro dx dy dz
  obtain ⟨he0, he1, he2⟩ := (isPreyPredatorEquilibrium_iff a₁ a₂ a₃ a₄ a₅ xe).mp heq
  have hf0 : a₁ * (1 - xe 0) - xe 2 + xe 1 * xe 2 = 0 :=
    (mul_eq_zero.mp
      (show xe 0 * (a₁ * (1 - xe 0) - xe 2 + xe 1 * xe 2) = 0 by linarith)).resolve_left
      (hxe 0).ne'
  have hf1 : a₂ * (1 - xe 1) - xe 2 + xe 0 * xe 2 = 0 :=
    (mul_eq_zero.mp
      (show xe 1 * (a₂ * (1 - xe 1) - xe 2 + xe 0 * xe 2) = 0 by linarith)).resolve_left
      (hxe 1).ne'
  have hf2 : -a₃ * xe 2 + a₄ * xe 0 + a₅ * xe 1 = 0 :=
    (mul_eq_zero.mp (show xe 2 * (-a₃ * xe 2 + a₄ * xe 0 + a₅ * xe 1) = 0 by linarith)).resolve_left
      (hxe 2).ne'
  have hx0 : x 0 ≠ 0 := (hx 0).ne'
  have hx1 : x 1 ≠ 0 := (hx 1).ne'
  have hx2 : x 2 ≠ 0 := (hx 2).ne'
  rw [Fin.sum_univ_three, preyPredatorField_zero, preyPredatorField_one, preyPredatorField_two]
  have hc0 : (x 0 - xe 0) / x 0 * (a₁ * x 0 * (1 - x 0) - x 0 * x 2 + x 0 * x 1 * x 2) =
      dx * (a₁ * (1 - x 0) - x 2 + x 1 * x 2) := by dsimp only [dx]; field_simp
  have hc1 : (x 1 - xe 1) / x 1 * (a₂ * x 1 * (1 - x 1) - x 1 * x 2 + x 0 * x 1 * x 2) =
      dy * (a₂ * (1 - x 1) - x 2 + x 0 * x 2) := by dsimp only [dy]; field_simp
  have hc2 : (x 2 - xe 2) / x 2 * (-a₃ * x 2 ^ 2 + a₄ * x 0 * x 2 + a₅ * x 1 * x 2) =
      dz * (-a₃ * x 2 + a₄ * x 0 + a₅ * x 1) := by dsimp only [dz]; field_simp
  rw [hc0, hc1, hc2]; dsimp only [dx, dy, dz]
  linear_combination (x 0 - xe 0) * hf0 + (x 1 - xe 1) * hf1 + (x 2 - xe 2) * hf2

/-- Chain-rule time derivative of `gohVolterraLyapunov xe` along any differentiable positive
solution of `preyPredatorField` (`abb.tex:760`, Theorem 4.2). -/
theorem hasDerivAt_gohVolterraLyapunov_comp {a₁ a₂ a₃ a₄ a₅ : ℝ} {xe : Fin 3 → ℝ}
    (hxe : ∀ c, 0 < xe c) {γ : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hpos : ∀ c, 0 < γ t c)
    (hγ : HasDerivAt γ (preyPredatorField a₁ a₂ a₃ a₄ a₅ (γ t)) t) :
    HasDerivAt (fun τ ↦ gohVolterraLyapunov xe (γ τ))
      (∑ c : Fin 3, ((γ t c - xe c) / γ t c) * preyPredatorField a₁ a₂ a₃ a₄ a₅ (γ t) c) t := by
  simp only [gohVolterraLyapunov_def]
  refine (HasDerivAt.sum fun c _ ↦ ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦
      (Finset.sum_apply τ Finset.univ
        (fun c τ' ↦ γ τ' c - xe c - xe c * Real.log (γ τ' c / xe c))).symm)
  have hγc : HasDerivAt (fun τ ↦ γ τ c) (preyPredatorField a₁ a₂ a₃ a₄ a₅ (γ t) c) t :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) c).hasFDerivAt.comp_hasDerivAt
      t hγ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hlog : HasDerivAt (fun τ ↦ Real.log (γ τ c / xe c))
      ((preyPredatorField a₁ a₂ a₃ a₄ a₅ (γ t) c / xe c) / (γ t c / xe c)) t :=
    (hγc.div_const (xe c)).log (div_pos (hpos c) (hxe c)).ne'
  refine ((hγc.sub_const (xe c)).sub (hlog.const_mul (xe c))).congr_deriv ?_
  have hxe_ne : xe c ≠ 0 := (hxe c).ne'
  have hγ_ne : γ t c ≠ 0 := (hpos c).ne'
  field_simp

/-- Counterexample 1 to Theorem 4.2 (`abb.tex:754-756`): whenever `a₃ * √(a₁ * a₂) ≠ a₄ + a₅`,
the constant positive trajectory `t ↦ eqE6 a₃ a₄ a₅` in `(0, ∞)³` solves the ODE and never
converges to `eqE7`. -/
theorem erratum_thm4_2_coexistence_equilibrium_blocks_global {a₁ a₂ a₃ a₄ a₅ : ℝ}
    (_ha₁ : 0 < a₁) (_ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (ha₄ : 0 < a₄) (ha₅ : 0 < a₅)
    (hne : a₃ * Real.sqrt (a₁ * a₂) ≠ a₄ + a₅) :
    let γ : ℝ → Fin 3 → ℝ := fun _ ↦ eqE6 a₃ a₄ a₅
    (∀ t c, 0 < γ t c) ∧
      (∀ t, HasDerivAt γ (preyPredatorField a₁ a₂ a₃ a₄ a₅ (γ t)) t) ∧
      eqE6 a₃ a₄ a₅ ≠ eqE7 a₁ a₂ a₃ a₄ a₅ ∧
      ¬ Filter.Tendsto γ Filter.atTop (nhds (eqE7 a₁ a₂ a₃ a₄ a₅)) := by
  have heq6 := isPreyPredatorEquilibrium_eqE6 a₁ a₂ a₄ a₅ ha₃
  have hne_pt : eqE6 a₃ a₄ a₅ ≠ eqE7 a₁ a₂ a₃ a₄ a₅ := fun h ↦ by
    have h2 := congr_fun h 2
    rw [eqE6_two, eqE7_two] at h2
    exact hne (by linarith [(div_eq_iff ha₃.ne').mp h2])
  refine ⟨fun _ ↦ eqE6_pos ha₃ ha₄ ha₅, fun t ↦ ?_, hne_pt, fun htend ↦ ?_⟩
  · rw [(isPreyPredatorEquilibrium_def a₁ a₂ a₃ a₄ a₅ (eqE6 a₃ a₄ a₅)).mp heq6]
    exact hasDerivAt_const t (eqE6 a₃ a₄ a₅)
  · exact hne_pt (tendsto_nhds_unique tendsto_const_nhds htend)

/-- Counterexample 2 to Theorem 4.2 (`abb.tex:783-789`):
(a) near any positive $E_7$, for every `ε > 0`, the orbital derivative of `gohVolterraLyapunov`
vanishes at `![p + ε√a₂, q + ε√a₁, r] ≠ E_7`; and
(b) for `(a₁, a₂, a₃, a₄, a₅) = (1, 1, 1/2, 1/2, 1/2)` (where $E_7 = (1/2, 1/2, 1)$ is Hurwitz
stable and satisfies all assumptions of `abb.tex:789`), at `x = ![10, 10, 2]` with all coordinate
displacements strictly positive, the true orbital derivative equals `180 > 0`. -/
theorem erratum_thm4_2_gohVolterra_deriv_vanishes_and_pos :
    (∀ {a₁ a₂ a₃ a₄ a₅ ε : ℝ}, 0 < a₁ → 0 < a₂ → 0 < a₃ → 0 < a₄ → 0 < a₅ →
      (∀ c, 0 < eqE7 a₁ a₂ a₃ a₄ a₅ c) → 0 < ε →
      let xe := eqE7 a₁ a₂ a₃ a₄ a₅
      let x : Fin 3 → ℝ := ![xe 0 + ε * Real.sqrt a₂, xe 1 + ε * Real.sqrt a₁, xe 2]
      (∀ c, 0 < x c) ∧ x ≠ xe ∧
        ∑ c : Fin 3, ((x c - xe c) / x c) * preyPredatorField a₁ a₂ a₃ a₄ a₅ x c = 0) ∧
    (let xe := eqE7 1 1 (1 / 2) (1 / 2) (1 / 2)
     let x : Fin 3 → ℝ := ![10, 10, 2]
     (preyPredatorJacobian 1 1 (1 / 2) (1 / 2) (1 / 2) xe).IsHurwitzStable ∧
       (1 / 2 : ℝ) < 1 ∧
       (1 / 2) * xe 2 / xe 1 < (1 / 2) * xe 0 / xe 1 + 1 ∧
       (∀ c, 0 < x c ∧ 0 < x c - xe c) ∧
       ∑ c : Fin 3, ((x c - xe c) / x c) *
         preyPredatorField 1 1 (1 / 2) (1 / 2) (1 / 2) x c = 180) := by
  refine ⟨?_, ?_⟩
  · intro a₁ a₂ a₃ a₄ a₅ ε ha₁ ha₂ _ ha₄ ha₅ hxe hε xe x
    have hx_pos : ∀ c, 0 < x c := by
      rw [forall_fin_three_lyap]; dsimp only [x]
      exact ⟨add_pos (hxe 0) (mul_pos hε (Real.sqrt_pos.mpr ha₂)),
        add_pos (hxe 1) (mul_pos hε (Real.sqrt_pos.mpr ha₁)), hxe 2⟩
    have hx_ne : x ≠ xe := fun h ↦ by
      have h0 : x 0 = xe 0 := congr_fun h 0
      simp only [x, Matrix.cons_val_zero] at h0
      linarith [mul_pos hε (Real.sqrt_pos.mpr ha₂)]
    refine ⟨hx_pos, hx_ne, ?_⟩
    rw [gohVolterra_orbitalDeriv_eq (isPreyPredatorEquilibrium_eqE7 a₃ ha₁ ha₂ ha₄ ha₅) hxe hx_pos]
    dsimp only [x, xe]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_sub_cancel_left,
      sub_self, eqE7_two, Real.sqrt_mul ha₁.le]
    have hsq1 : (Real.sqrt a₁) ^ 2 = a₁ := Real.sq_sqrt ha₁.le
    have hsq2 : (Real.sqrt a₂) ^ 2 = a₂ := Real.sq_sqrt ha₂.le
    calc -a₁ * (ε * Real.sqrt a₂) ^ 2 - a₂ * (ε * Real.sqrt a₁) ^ 2 - a₃ * 0 ^ 2 +
          2 * (Real.sqrt a₁ * Real.sqrt a₂) * (ε * Real.sqrt a₂) * (ε * Real.sqrt a₁) +
          (a₄ - 1 + eqE7 a₁ a₂ a₃ a₄ a₅ 1) * (ε * Real.sqrt a₂) * 0 +
          (a₅ - 1 + eqE7 a₁ a₂ a₃ a₄ a₅ 0) * (ε * Real.sqrt a₁) * 0
        = (-a₁ + 2 * (Real.sqrt a₁) ^ 2) * ε ^ 2 * (Real.sqrt a₂) ^ 2 -
            a₂ * ε ^ 2 * (Real.sqrt a₁) ^ 2 := by ring
      _ = 0 := by rw [hsq1, hsq2]; ring
  · dsimp only
    rw [Matrix.isHurwitzStable_fin_three_iff_minimal, Matrix.trace_fin_three,
      Matrix.principalMinorSum_two_fin_three, Matrix.det_fin_three, forall_fin_three_lyap,
      Fin.sum_univ_three]
    simp only [preyPredatorJacobian_00, preyPredatorJacobian_01, preyPredatorJacobian_02,
      preyPredatorJacobian_10, preyPredatorJacobian_11, preyPredatorJacobian_12,
      preyPredatorJacobian_20, preyPredatorJacobian_21, preyPredatorJacobian_22,
      preyPredatorField_zero, preyPredatorField_one, preyPredatorField_two,
      eqE7_zero, eqE7_one, eqE7_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num

/-- Counterexample 3 to Theorem 4.2 (`abb.tex:754-790`): for any positive fuzzy parameter tuple
`a : Fin 5 → FuzzyNumber`, if `a₃ * √(a₁ * a₂) ≠ a₄ + a₅` at some `(α₀, μ₀) ∈ [0, 1]²`, then the
fuzzy equilibrium family `eqE7` is not globally `IsParameterizedLyapunovStableOn` on the positive
orthant `(0, ∞)³`, because `eqE6 ∈ (0, ∞)³` is another equilibrium at `(α₀, μ₀)`. -/
theorem erratum_thm4_2_not_global_parameterizedLyapunovStable {a : Fin 5 → FuzzyNumber}
    (ha : ∀ k, (a k).IsPositive) {α₀ μ₀ : ℝ}
    (hα₀ : α₀ ∈ Set.Icc (0 : ℝ) 1) (hμ₀ : μ₀ ∈ Set.Icc (0 : ℝ) 1)
    (hne : (a 2).hmf α₀ μ₀ * Real.sqrt ((a 0).hmf α₀ μ₀ * (a 1).hmf α₀ μ₀) ≠
      (a 3).hmf α₀ μ₀ + (a 4).hmf α₀ μ₀) :
    ¬ IsParameterizedLyapunovStableOn a (fun _ _ ↦ {x | ∀ c, 0 < x c})
      (fun α μ ↦ eqE7 ((a 0).hmf α μ) ((a 1).hmf α μ) ((a 2).hmf α μ)
        ((a 3).hmf α μ) ((a 4).hmf α μ)) := by
  intro hpar
  obtain ⟨V, hV⟩ := (isParameterizedLyapunovStableOn_def _ _ _).mp hpar
  have hL := hV α₀ hα₀ μ₀ hμ₀
  rw [isLyapunovFunctionOn_def] at hL
  set a₁ := (a 0).hmf α₀ μ₀
  set a₂ := (a 1).hmf α₀ μ₀
  set a₃ := (a 2).hmf α₀ μ₀
  set a₄ := (a 3).hmf α₀ μ₀
  set a₅ := (a 4).hmf α₀ μ₀
  have hp : ∀ k, 0 < (a k).hmf α₀ μ₀ := fun k ↦ (ha k).hmf_pos α₀ hμ₀
  have heq6_pos : eqE6 a₃ a₄ a₅ ∈ {x : Fin 3 → ℝ | ∀ c, 0 < x c} :=
    eqE6_pos (hp 2) (hp 3) (hp 4)
  have heq6_ne : eqE6 a₃ a₄ a₅ ≠ eqE7 a₁ a₂ a₃ a₄ a₅ := fun h ↦ by
    have h2 := congr_fun h 2
    rw [eqE6_two, eqE7_two] at h2
    exact hne (by linarith [(div_eq_iff (hp 2).ne').mp h2])
  have hdec := hL.2.2.2.2.2.2 (eqE6 a₃ a₄ a₅) heq6_pos heq6_ne
  have heq6_zero : hmfPreyPredatorField a α₀ (fun _ ↦ μ₀) (eqE6 a₃ a₄ a₅) = 0 := by
    rw [hmfPreyPredatorField_def, ← isPreyPredatorEquilibrium_def]
    exact isPreyPredatorEquilibrium_eqE6 a₁ a₂ a₄ a₅ (hp 2)
  rw [heq6_zero, map_zero] at hdec
  exact lt_irrefl (0 : ℝ) hdec

/-! ### Repaired local quadratic Lyapunov and exponential decay theorems (crisp and fuzzy) -/

private noncomputable def euclidEquiv3 : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv

private noncomputable def euclidJacOp (a₁ a₂ a₃ a₄ a₅ : ℝ) (xe : Fin 3 → ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (euclidEquiv3 : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
    ((LinearMap.toContinuousLinearMap
      (preyPredatorJacobian a₁ a₂ a₃ a₄ a₅ xe).mulVecLin).comp
      (euclidEquiv3.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℝ)))

/-- Quadratic Lyapunov function centered at `xe` constructed from `preyPredatorJacobian` on
`EuclideanSpace ℝ (Fin 3)` via `ContinuousLinearMap.lyapunovQuadratic`. -/
noncomputable def preyPredatorQuadraticLyapunov (a₁ a₂ a₃ a₄ a₅ : ℝ)
    (xe x : Fin 3 → ℝ) : ℝ :=
  (euclidJacOp a₁ a₂ a₃ a₄ a₅ xe).lyapunovQuadratic (euclidEquiv3 (x - xe))

/-- Repaired asymptotic Lyapunov and exponential decay theorem for a Hurwitz-stable positive
equilibrium $E_7$: `preyPredatorQuadraticLyapunov` is globally coercive and radially unbounded on
`Fin 3 → ℝ`, strictly decreases (`IsLyapunovFunctionOn`) on a positive-orthant ball
`Metric.ball xe δ₁ ⊆ (0, ∞)³`, and every trajectory starting in `Metric.ball xe δ₂` stays in
`(0, ∞)³` and converges exponentially to $E_7$. -/
theorem exists_ball_lyapunov_and_expDecay_eqE7 {a₁ a₂ a₃ a₄ a₅ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (_ha₃ : 0 < a₃) (ha₄ : 0 < a₄) (ha₅ : 0 < a₅)
    (hpos : ∀ c, 0 < eqE7 a₁ a₂ a₃ a₄ a₅ c)
    (hJ : (preyPredatorJacobian a₁ a₂ a₃ a₄ a₅ (eqE7 a₁ a₂ a₃ a₄ a₅)).IsHurwitzStable) :
    let xe := eqE7 a₁ a₂ a₃ a₄ a₅
    let V := preyPredatorQuadraticLyapunov a₁ a₂ a₃ a₄ a₅ xe
    (∃ c₁ > (0 : ℝ), ∀ x, c₁ * ‖x - xe‖ ^ 2 ≤ V x) ∧
    (∃ δ₁ > (0 : ℝ), Metric.ball xe δ₁ ⊆ {x | ∀ c, 0 < x c} ∧
      IsLyapunovFunctionOn (preyPredatorField a₁ a₂ a₃ a₄ a₅) (Metric.ball xe δ₁) xe V) ∧
    (∃ δ₂ > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∃ γ > (0 : ℝ),
      ∀ x : ℝ → Fin 3 → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x (preyPredatorField a₁ a₂ a₃ a₄ a₅ (x t)) (Set.Ici 0) t) →
        ‖x 0 - xe‖ < δ₂ →
        ∀ t ≥ (0 : ℝ), (∀ c, 0 < x t c) ∧
          ‖x t - xe‖ ≤ K * Real.exp (-γ * t) * ‖x 0 - xe‖) := by
  set xe := eqE7 a₁ a₂ a₃ a₄ a₅
  set f := preyPredatorField a₁ a₂ a₃ a₄ a₅
  set J := preyPredatorJacobian a₁ a₂ a₃ a₄ a₅ xe
  set A : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := LinearMap.toContinuousLinearMap J.mulVecLin
  set B := euclidJacOp a₁ a₂ a₃ a₄ a₅ xe
  have hf0 : f xe = 0 :=
    (isPreyPredatorEquilibrium_def a₁ a₂ a₃ a₄ a₅ xe).mp
      (isPreyPredatorEquilibrium_eqE7 a₃ ha₁ ha₂ ha₄ ha₅)
  have hfderiv : HasFDerivAt f A xe := hasFDerivAt_preyPredatorField a₁ a₂ a₃ a₄ a₅ xe
  set r₀ : ℝ := min (min (xe 0) (xe 1)) (xe 2)
  have hr₀ : 0 < r₀ := lt_min (lt_min (hpos 0) (hpos 1)) (hpos 2)
  have hball_pos : ∀ {x : Fin 3 → ℝ}, ‖x - xe‖ < r₀ → ∀ c, 0 < x c := fun {x} hx c ↦ by
    have hlt : |x c - xe c| < r₀ := lt_of_le_of_lt (norm_le_pi_norm (x - xe) c) hx
    have hmin : r₀ ≤ xe c := by
      fin_cases c
      · exact le_trans (min_le_left _ _) (min_le_left _ _)
      · exact le_trans (min_le_left _ _) (min_le_right _ _)
      · exact min_le_right _ _
    linarith [(abs_lt.mp hlt).1]
  have hB : B.IsHurwitzStable :=
    (ContinuousLinearMap.isHurwitzStable_conj_iff euclidEquiv3 A).mpr
      ((Matrix.isHurwitzStable_toContinuousLinearMap_mulVecLin_iff J).mpr hJ)
  have hnorm_le_e : ∀ v : Fin 3 → ℝ, ‖v‖ ≤ ‖euclidEquiv3 v‖ := fun v ↦ by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg (euclidEquiv3 v))]; intro c
    have hsq : ‖v c‖ ^ 2 ≤ ‖euclidEquiv3 v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖(euclidEquiv3 v) i‖) (Finset.mem_univ c)
    exact (abs_le_of_sq_le_sq' hsq (norm_nonneg (euclidEquiv3 v))).2
  set cB : ℝ := 1 / (2 * (‖B‖ + 1))
  have hcB : 0 < cB := by positivity
  have hcoerc : ∀ x, cB * ‖x - xe‖ ^ 2 ≤ preyPredatorQuadraticLyapunov a₁ a₂ a₃ a₄ a₅ xe x :=
    fun x ↦ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hnorm_le_e _) 2) hcB.le).trans
      (hB.le_lyapunovQuadratic (euclidEquiv3 (x - xe)))
  obtain ⟨c₂, hc₂, hbilin⟩ := hB.exists_abs_lyapunovBilinForm_le
  set Ce : ℝ := ‖(euclidEquiv3 : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3))‖ + 1
  have hCe : 0 < Ce := by positivity
  set ε : ℝ := 1 / (4 * c₂ * Ce)
  have hε : 0 < ε := by positivity
  have hrem := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hfderiv).bound hε
  rw [Metric.eventually_nhds_iff] at hrem
  obtain ⟨δ_r, hδ_r, hrem_ball⟩ := hrem
  set δ₁ : ℝ := min r₀ δ_r
  have hδ₁ : 0 < δ₁ := lt_min hr₀ hδ_r
  have hV_deriv : ∀ x, ∃ L : (Fin 3 → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (preyPredatorQuadraticLyapunov a₁ a₂ a₃ a₄ a₅ xe) L x ∧
      ∀ v, L v = 2 * B.lyapunovBilinForm (euclidEquiv3 (x - xe)) (euclidEquiv3 v) := fun x ↦ by
    obtain ⟨LB, hLB, hLB_eq⟩ := hB.exists_hasFDerivAt_lyapunovQuadratic (euclidEquiv3 (x - xe))
    have htrans : HasFDerivAt (fun y ↦ euclidEquiv3 (y - xe))
        (euclidEquiv3 : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)) x :=
      ((euclidEquiv3 : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const xe)).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
    exact ⟨LB.comp (euclidEquiv3 : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
      hLB.comp x htrans, fun v ↦ hLB_eq (euclidEquiv3 v)⟩
  refine ⟨⟨cB, hcB, hcoerc⟩, ⟨δ₁, hδ₁, fun x hx ↦ hball_pos ?_, ?_⟩, ?_⟩
  · exact lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_left _ _)
  · rw [isLyapunovFunctionOn_def]
    refine ⟨Metric.mem_ball_self hδ₁, hf0, by simp [preyPredatorQuadraticLyapunov], ?_, ?_, ?_, ?_⟩
    · intro x _ hne
      have hnpos : 0 < ‖x - xe‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      exact lt_of_lt_of_le (by positivity) (hcoerc x)
    · intro M
      set R : ℝ := max 1 (Real.sqrt (max 0 M / cB))
      refine ⟨R, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x _ hR ↦ ?_⟩
      have hsq : max 0 M / cB ≤ R ^ 2 := by
        have h := pow_le_pow_left₀ (Real.sqrt_nonneg (max 0 M / cB))
          (le_max_right 1 (Real.sqrt (max 0 M / cB))) 2
        rwa [Real.sq_sqrt (div_nonneg (le_max_left 0 M) hcB.le)] at h
      have hM : M ≤ cB * R ^ 2 := by linarith [(div_le_iff₀ hcB).mp hsq, le_max_right 0 M]
      have hR2 : cB * R ^ 2 ≤ cB * ‖x - xe‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hR 2) hcB.le
      exact hM.trans (hR2.trans (hcoerc x))
    · intro x _; exact (hV_deriv x).choose_spec.1.differentiableAt
    · intro x hx hne
      obtain ⟨L, hL, hL_eq⟩ := hV_deriv x
      rw [hL.fderiv, hL_eq (f x)]
      set h := x - xe
      have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have heh_pos : 0 < ‖euclidEquiv3 h‖ := lt_of_lt_of_le hh_pos (hnorm_le_e h)
      have hh_lt : dist h 0 < δ_r := by
        rw [dist_zero_right]; exact lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_right _ _)
      have hrem_x : ‖f x - A h‖ ≤ ε * ‖h‖ := by
        have hr1 := hrem_ball hh_lt
        have hx_eq : xe + h = x := add_sub_cancel xe x
        rw [hx_eq, hf0, sub_zero] at hr1
        exact hr1
      have he_split : euclidEquiv3 (f x) = B (euclidEquiv3 h) + euclidEquiv3 (f x - A h) := by
        simp [B, euclidJacOp, A, J, ContinuousLinearMap.comp_apply]
      rw [he_split, hB.lyapunovBilinForm_add_right, mul_add,
        hB.two_mul_lyapunovBilinForm_apply (euclidEquiv3 h)]
      have hb1 := hbilin (euclidEquiv3 h) (euclidEquiv3 (f x - A h))
      have hb2 : ‖euclidEquiv3 (f x - A h)‖ ≤ Ce * (ε * ‖euclidEquiv3 h‖) := by
        calc ‖euclidEquiv3 (f x - A h)‖
            ≤ ‖(euclidEquiv3 : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3))‖ * ‖f x - A h‖ :=
              ContinuousLinearMap.le_opNorm
                (euclidEquiv3 : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (f x - A h)
          _ ≤ Ce * (ε * ‖h‖) := mul_le_mul (by dsimp only [Ce]; linarith) hrem_x
              (norm_nonneg _) hCe.le
          _ ≤ Ce * (ε * ‖euclidEquiv3 h‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hnorm_le_e h) hε.le) hCe.le
      have hprod : 2 * (c₂ * ‖euclidEquiv3 h‖ * (Ce * (ε * ‖euclidEquiv3 h‖))) =
          (1 / 2) * ‖euclidEquiv3 h‖ ^ 2 := by dsimp only [ε]; field_simp; ring
      have hle := le_abs_self (B.lyapunovBilinForm (euclidEquiv3 h) (euclidEquiv3 (f x - A h)))
      have hm : c₂ * ‖euclidEquiv3 h‖ * ‖euclidEquiv3 (f x - A h)‖ ≤
          c₂ * ‖euclidEquiv3 h‖ * (Ce * (ε * ‖euclidEquiv3 h‖)) :=
        mul_le_mul_of_nonneg_left hb2 (by positivity)
      nlinarith [sq_pos_of_pos heh_pos]
  · obtain ⟨δ₂, hδ₂, K, hK, γ, hγ, hdec⟩ :=
      ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr₀ hf0 hfderiv hJ
    refine ⟨δ₂, hδ₂.1, K, hK, γ, hγ, fun x hx_cont hx_deriv hx0 t ht ↦ ?_⟩
    obtain ⟨hball, hexp⟩ := hdec x hx_cont hx_deriv hx0 t ht
    exact ⟨hball_pos hball, hexp⟩

/-- Repaired fuzzy-parameterized local Theorem 4.2 (`abb.tex:754-790`): for any positive fuzzy
parameter tuple `a : Fin 5 → FuzzyNumber` such that `xe α μ = eqE7 (a_k.hmf α μ)` is pointwise
strictly positive and locally asymptotically fuzzy stable (`IsLocallyAsymptoticallyFuzzyStable`),
there exist positive-orthant ball neighborhoods `D α μ = Metric.ball (xe α μ) (δ₁ α μ)` on which
`IsParameterizedLyapunovStableOn a D xe` holds (explicitly witnessed by
`preyPredatorQuadraticLyapunov`), together with cut-wise positive-orthant invariance, dynamical
local asymptotic stability (`IsDynamicallyLocallyAsymptoticallyStable`), and local exponential
decay at every `(α, μ) ∈ [0, 1]²`. -/
theorem exists_ball_isParameterizedLyapunovStableOn_eqE7 {a : Fin 5 → FuzzyNumber}
    (ha : ∀ k, (a k).IsPositive)
    (hpos : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ c,
      0 < eqE7 ((a 0).hmf α μ) ((a 1).hmf α μ) ((a 2).hmf α μ)
        ((a 3).hmf α μ) ((a 4).hmf α μ) c)
    (hstab : IsLocallyAsymptoticallyFuzzyStable a
      (fun α μ ↦ eqE7 ((a 0).hmf α μ) ((a 1).hmf α μ) ((a 2).hmf α μ)
        ((a 3).hmf α μ) ((a 4).hmf α μ))) :
    let xe : ℝ → ℝ → Fin 3 → ℝ := fun α μ ↦
      eqE7 ((a 0).hmf α μ) ((a 1).hmf α μ) ((a 2).hmf α μ) ((a 3).hmf α μ) ((a 4).hmf α μ)
    ∃ δ₁ : ℝ → ℝ → ℝ,
      (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
        0 < δ₁ α μ ∧ Metric.ball (xe α μ) (δ₁ α μ) ⊆ {x | ∀ c, 0 < x c}) ∧
      IsParameterizedLyapunovStableOn a (fun α μ ↦ Metric.ball (xe α μ) (δ₁ α μ)) xe ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
        IsDynamicallyLocallyAsymptoticallyStable
          (hmfPreyPredatorField a α (fun _ ↦ μ)) (xe α μ) ∧
        ∃ δ₂ > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∃ γ > (0 : ℝ),
          ∀ x : ℝ → Fin 3 → ℝ, ContinuousOn x (Set.Ici 0) →
            (∀ t ∈ Set.Ici (0 : ℝ),
              HasDerivWithinAt x (hmfPreyPredatorField a α (fun _ ↦ μ) (x t))
                (Set.Ici 0) t) →
            ‖x 0 - xe α μ‖ < δ₂ →
            ∀ t ≥ (0 : ℝ), (∀ c, 0 < x t c) ∧
              ‖x t - xe α μ‖ ≤ K * Real.exp (-γ * t) * ‖x 0 - xe α μ‖) := by
  classical
  intro xe
  have hcrisp : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
      (∃ δ₁ > (0 : ℝ), Metric.ball (xe α μ) δ₁ ⊆ {x | ∀ c, 0 < x c} ∧
        IsLyapunovFunctionOn (hmfPreyPredatorField a α (fun _ ↦ μ))
          (Metric.ball (xe α μ) δ₁) (xe α μ)
          (preyPredatorQuadraticLyapunov
            ((a 0).hmf α μ) ((a 1).hmf α μ) ((a 2).hmf α μ) ((a 3).hmf α μ) ((a 4).hmf α μ)
            (xe α μ))) ∧
      (∃ δ₂ > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∃ γ > (0 : ℝ),
        ∀ x : ℝ → Fin 3 → ℝ, ContinuousOn x (Set.Ici 0) →
          (∀ t ∈ Set.Ici (0 : ℝ),
            HasDerivWithinAt x (hmfPreyPredatorField a α (fun _ ↦ μ) (x t)) (Set.Ici 0) t) →
          ‖x 0 - xe α μ‖ < δ₂ →
          ∀ t ≥ (0 : ℝ), (∀ c, 0 < x t c) ∧
            ‖x t - xe α μ‖ ≤ K * Real.exp (-γ * t) * ‖x 0 - xe α μ‖) := fun α hα μ hμ ↦ by
    have hp : ∀ k, 0 < (a k).hmf α μ := fun k ↦ (ha k).hmf_pos α hμ
    have hJ : (preyPredatorJacobian
        ((a 0).hmf α μ) ((a 1).hmf α μ) ((a 2).hmf α μ) ((a 3).hmf α μ) ((a 4).hmf α μ)
        (xe α μ)).IsHurwitzStable := by
      have hpt := (isLocallyAsymptoticallyFuzzyStable_def a xe).mp hstab α hα μ hμ
      simpa only [hmfPreyPredatorJacobian_def] using hpt.2
    have hex := exists_ball_lyapunov_and_expDecay_eqE7
      (hp 0) (hp 1) (hp 2) (hp 3) (hp 4) (hpos α hα μ hμ) hJ
    refine ⟨?_, ?_⟩
    · simpa only [hmfPreyPredatorField_def] using hex.2.1
    · simpa only [hmfPreyPredatorField_def] using hex.2.2
  let δ₁ : ℝ → ℝ → ℝ := fun α μ ↦
    if h : α ∈ Set.Icc (0 : ℝ) 1 ∧ μ ∈ Set.Icc (0 : ℝ) 1 then
      (hcrisp α h.1 μ h.2).1.choose
    else 1
  let V : ℝ → ℝ → (Fin 3 → ℝ) → ℝ := fun α μ ↦
    preyPredatorQuadraticLyapunov
      ((a 0).hmf α μ) ((a 1).hmf α μ) ((a 2).hmf α μ) ((a 3).hmf α μ) ((a 4).hmf α μ)
      (xe α μ)
  have hδ_eq : ∀ {α μ : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hμ : μ ∈ Set.Icc (0 : ℝ) 1),
      δ₁ α μ = (hcrisp α hα μ hμ).1.choose := fun hα hμ ↦ by
    dsimp only [δ₁]
    exact dite_eq_left_of_eq_true (eq_true ⟨hα, hμ⟩)
  have hdlas := hstab.isDynamicallyLocallyAsymptoticallyStable
  refine ⟨δ₁, fun α hα μ hμ ↦ ?_, ?_, fun α hα μ hμ ↦ ?_⟩
  · rw [hδ_eq hα hμ]
    exact ⟨(hcrisp α hα μ hμ).1.choose_spec.1, (hcrisp α hα μ hμ).1.choose_spec.2.1⟩
  · rw [isParameterizedLyapunovStableOn_def]
    refine ⟨V, fun α hα μ hμ ↦ ?_⟩
    rw [hδ_eq hα hμ]
    exact (hcrisp α hα μ hμ).1.choose_spec.2.2
  · exact ⟨hdlas α hα μ hμ, (hcrisp α hα μ hμ).2⟩

/-- Joint intended-domain non-crisp positive fuzzy witness for the repaired Theorem 4.2:
on `stableEqE7Coeff`, `eqE7` fails global parameterized Lyapunov stability on the entire positive
orthant `(0, ∞)³`, while satisfying local `IsParameterizedLyapunovStableOn`, positive-orthant
invariance, dynamical local asymptotic stability, and exponential decay on positive-orthant balls
across all `(α, μ) ∈ [0, 1]²`. -/
theorem stableEqE7Coeff_parameterizedLyapunovStable_and_not_global :
    let xe : ℝ → ℝ → Fin 3 → ℝ := fun α μ ↦
      eqE7 ((stableEqE7Coeff 0).hmf α μ) ((stableEqE7Coeff 1).hmf α μ)
        ((stableEqE7Coeff 2).hmf α μ) ((stableEqE7Coeff 3).hmf α μ)
        ((stableEqE7Coeff 4).hmf α μ)
    (∀ k, (stableEqE7Coeff k).IsPositive ∧
      (stableEqE7Coeff k).lower 0 < (stableEqE7Coeff k).upper 0) ∧
    (¬ IsParameterizedLyapunovStableOn stableEqE7Coeff (fun _ _ ↦ {x | ∀ c, 0 < x c}) xe) ∧
    ∃ δ₁ : ℝ → ℝ → ℝ,
      (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
        0 < δ₁ α μ ∧ Metric.ball (xe α μ) (δ₁ α μ) ⊆ {x | ∀ c, 0 < x c}) ∧
      IsParameterizedLyapunovStableOn stableEqE7Coeff
        (fun α μ ↦ Metric.ball (xe α μ) (δ₁ α μ)) xe ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
        IsDynamicallyLocallyAsymptoticallyStable
          (hmfPreyPredatorField stableEqE7Coeff α (fun _ ↦ μ)) (xe α μ) ∧
        ∃ δ₂ > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∃ γ > (0 : ℝ),
          ∀ x : ℝ → Fin 3 → ℝ, ContinuousOn x (Set.Ici 0) →
            (∀ t ∈ Set.Ici (0 : ℝ),
              HasDerivWithinAt x (hmfPreyPredatorField stableEqE7Coeff α (fun _ ↦ μ) (x t))
                (Set.Ici 0) t) →
            ‖x 0 - xe α μ‖ < δ₂ →
            ∀ t ≥ (0 : ℝ), (∀ c, 0 < x t c) ∧
              ‖x t - xe α μ‖ ≤ K * Real.exp (-γ * t) * ‖x 0 - xe α μ‖) := by
  intro xe
  obtain ⟨hk, hpos, hstab⟩ := stableEqE7Coeff_isPositive_and_fuzzyStable
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hne : (stableEqE7Coeff 2).hmf 1 1 *
      Real.sqrt ((stableEqE7Coeff 0).hmf 1 1 * (stableEqE7Coeff 1).hmf 1 1) ≠
      (stableEqE7Coeff 3).hmf 1 1 + (stableEqE7Coeff 4).hmf 1 1 := by
    obtain ⟨hv0, hv1, hv2, hv3, hv4⟩ := stableEqE7Coeff_hmf_one 1
    rw [hv0, hv1, hv2, hv3, hv4]
    have h8 : Real.sqrt (2 * 4) < 3 := by
      rw [show (3 : ℝ) = Real.sqrt 9 by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  exact ⟨hk, erratum_thm4_2_not_global_parameterizedLyapunovStable (fun k ↦ (hk k).1) h1 h1 hne,
    exists_ball_isParameterizedLyapunovStableOn_eqE7 (fun k ↦ (hk k).1) hpos hstab⟩

/-! ### Decoupled-RDM Theorem 4.2 global counterexample and local quadratic Lyapunov repair -/

/-- Decoupled-RDM global-stability counterexample to Theorem 4.2: if
`a₃ * √(a₁ * a₂) ≠ a₄ + a₅` at some `α₀ ∈ [0, 1]` and `μa₀ : Fin 5 → [0, 1]`, then `eqE7` is
not globally `IsDecoupledParameterizedLyapunovStableOn` on `(0, ∞)³`. -/
theorem erratum_thm4_2_not_global_decoupledParameterizedLyapunovStable
    {a : Fin 5 → FuzzyNumber} (ha : ∀ k, (a k).IsPositive) {α₀ : ℝ}
    (hα₀ : α₀ ∈ Set.Icc (0 : ℝ) 1) {μa₀ : Fin 5 → ℝ}
    (hμa₀ : ∀ k, μa₀ k ∈ Set.Icc (0 : ℝ) 1)
    (hne : (a 2).hmf α₀ (μa₀ 2) * Real.sqrt ((a 0).hmf α₀ (μa₀ 0) * (a 1).hmf α₀ (μa₀ 1)) ≠
      (a 3).hmf α₀ (μa₀ 3) + (a 4).hmf α₀ (μa₀ 4)) :
    ¬ IsDecoupledParameterizedLyapunovStableOn a (fun _ _ ↦ {x | ∀ c, 0 < x c})
      (fun α μa ↦ eqE7 ((a 0).hmf α (μa 0)) ((a 1).hmf α (μa 1)) ((a 2).hmf α (μa 2))
        ((a 3).hmf α (μa 3)) ((a 4).hmf α (μa 4))) := by
  rw [isDecoupledParameterizedLyapunovStableOn_def]
  rintro ⟨V, hV⟩
  have hlyap := hV α₀ hα₀ μa₀ hμa₀
  rw [isLyapunovFunctionOn_def] at hlyap
  have hp : ∀ k, 0 < (a k).hmf α₀ (μa₀ k) := fun k ↦ (ha k).hmf_pos α₀ (hμa₀ k)
  let x₆ : Fin 3 → ℝ :=
    eqE6 ((a 2).hmf α₀ (μa₀ 2)) ((a 3).hmf α₀ (μa₀ 3)) ((a 4).hmf α₀ (μa₀ 4))
  let x₇ : Fin 3 → ℝ :=
    eqE7 ((a 0).hmf α₀ (μa₀ 0)) ((a 1).hmf α₀ (μa₀ 1)) ((a 2).hmf α₀ (μa₀ 2))
      ((a 3).hmf α₀ (μa₀ 3)) ((a 4).hmf α₀ (μa₀ 4))
  have hx₆_pos : x₆ ∈ {x : Fin 3 → ℝ | ∀ c, 0 < x c} := eqE6_pos (hp 2) (hp 3) (hp 4)
  have hx₆_ne : x₆ ≠ x₇ := by
    intro h
    have hc := congr_fun h 2
    dsimp only [x₆, x₇] at hc
    rw [eqE6_two, eqE7_two, div_eq_iff (hp 2).ne'] at hc
    exact hne (by linarith)
  have hdec := hlyap.2.2.2.2.2.2 x₆ hx₆_pos hx₆_ne
  have hfield : hmfPreyPredatorField a α₀ μa₀ x₆ = 0 := by
    rw [hmfPreyPredatorField_def, ← isPreyPredatorEquilibrium_def]
    exact isPreyPredatorEquilibrium_eqE6 _ _ _ _ (hp 2)
  rw [hfield, map_zero] at hdec
  linarith

/-- Decoupled-RDM repaired local Theorem 4.2 (`abb.tex:379-386, 754-790`): for any positive fuzzy
parameter tuple `a : Fin 5 → FuzzyNumber` such that `xe α μa = eqE7 (a_k.hmf α (μa k))` is
pointwise strictly positive and `IsDecoupledLocallyAsymptoticallyFuzzyStable`, there exist
positive-orthant ball neighborhoods `D α μa = Metric.ball (xe α μa) (δ₁ α μa)` on which
`IsDecoupledParameterizedLyapunovStableOn a D xe` holds, together with cut-wise positive-orthant
invariance, dynamical local asymptotic stability, and local exponential decay at every `α ∈ [0, 1]`
and independent `μa : Fin 5 → [0, 1]`. -/
theorem exists_ball_isDecoupledParameterizedLyapunovStableOn_eqE7 {a : Fin 5 → FuzzyNumber}
    (ha : ∀ k, (a k).IsPositive)
    (hpos : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μa : Fin 5 → ℝ, (∀ k, μa k ∈ Set.Icc (0 : ℝ) 1) → ∀ c,
      0 < eqE7 ((a 0).hmf α (μa 0)) ((a 1).hmf α (μa 1)) ((a 2).hmf α (μa 2))
        ((a 3).hmf α (μa 3)) ((a 4).hmf α (μa 4)) c)
    (hstab : IsDecoupledLocallyAsymptoticallyFuzzyStable a
      (fun α μa ↦ eqE7 ((a 0).hmf α (μa 0)) ((a 1).hmf α (μa 1)) ((a 2).hmf α (μa 2))
        ((a 3).hmf α (μa 3)) ((a 4).hmf α (μa 4)))) :
    let xe : ℝ → (Fin 5 → ℝ) → Fin 3 → ℝ := fun α μa ↦
      eqE7 ((a 0).hmf α (μa 0)) ((a 1).hmf α (μa 1)) ((a 2).hmf α (μa 2))
        ((a 3).hmf α (μa 3)) ((a 4).hmf α (μa 4))
    ∃ δ₁ : ℝ → (Fin 5 → ℝ) → ℝ,
      (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μa : Fin 5 → ℝ, (∀ k, μa k ∈ Set.Icc (0 : ℝ) 1) →
        0 < δ₁ α μa ∧ Metric.ball (xe α μa) (δ₁ α μa) ⊆ {x | ∀ c, 0 < x c}) ∧
      IsDecoupledParameterizedLyapunovStableOn a
        (fun α μa ↦ Metric.ball (xe α μa) (δ₁ α μa)) xe ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μa : Fin 5 → ℝ, (∀ k, μa k ∈ Set.Icc (0 : ℝ) 1) →
        IsDynamicallyLocallyAsymptoticallyStable (hmfPreyPredatorField a α μa) (xe α μa) ∧
        ∃ δ₂ > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∃ γ > (0 : ℝ),
          ∀ x : ℝ → Fin 3 → ℝ, ContinuousOn x (Set.Ici 0) →
            (∀ t ∈ Set.Ici (0 : ℝ),
              HasDerivWithinAt x (hmfPreyPredatorField a α μa (x t)) (Set.Ici 0) t) →
            ‖x 0 - xe α μa‖ < δ₂ →
            ∀ t ≥ (0 : ℝ), (∀ c, 0 < x t c) ∧
              ‖x t - xe α μa‖ ≤ K * Real.exp (-γ * t) * ‖x 0 - xe α μa‖) := by
  classical
  intro xe
  have hcrisp : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μa : Fin 5 → ℝ, (∀ k, μa k ∈ Set.Icc (0 : ℝ) 1) →
      (∃ δ₁ > (0 : ℝ), Metric.ball (xe α μa) δ₁ ⊆ {x | ∀ c, 0 < x c} ∧
        IsLyapunovFunctionOn (hmfPreyPredatorField a α μa)
          (Metric.ball (xe α μa) δ₁) (xe α μa)
          (preyPredatorQuadraticLyapunov
            ((a 0).hmf α (μa 0)) ((a 1).hmf α (μa 1)) ((a 2).hmf α (μa 2))
            ((a 3).hmf α (μa 3)) ((a 4).hmf α (μa 4)) (xe α μa))) ∧
      (∃ δ₂ > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∃ γ > (0 : ℝ),
        ∀ x : ℝ → Fin 3 → ℝ, ContinuousOn x (Set.Ici 0) →
          (∀ t ∈ Set.Ici (0 : ℝ),
            HasDerivWithinAt x (hmfPreyPredatorField a α μa (x t)) (Set.Ici 0) t) →
          ‖x 0 - xe α μa‖ < δ₂ →
          ∀ t ≥ (0 : ℝ), (∀ c, 0 < x t c) ∧
            ‖x t - xe α μa‖ ≤ K * Real.exp (-γ * t) * ‖x 0 - xe α μa‖) := fun α hα μa hμa ↦ by
    have hp : ∀ k, 0 < (a k).hmf α (μa k) := fun k ↦ (ha k).hmf_pos α (hμa k)
    have hJ : (preyPredatorJacobian
        ((a 0).hmf α (μa 0)) ((a 1).hmf α (μa 1)) ((a 2).hmf α (μa 2))
        ((a 3).hmf α (μa 3)) ((a 4).hmf α (μa 4)) (xe α μa)).IsHurwitzStable := by
      have hpt := (isDecoupledLocallyAsymptoticallyFuzzyStable_def a xe).mp hstab α hα μa hμa
      simpa only [hmfPreyPredatorJacobian_def] using hpt.2
    have hex := exists_ball_lyapunov_and_expDecay_eqE7
      (hp 0) (hp 1) (hp 2) (hp 3) (hp 4) (hpos α hα μa hμa) hJ
    refine ⟨?_, ?_⟩
    · simpa only [hmfPreyPredatorField_def] using hex.2.1
    · simpa only [hmfPreyPredatorField_def] using hex.2.2
  let δ₁ : ℝ → (Fin 5 → ℝ) → ℝ := fun α μa ↦
    if h : α ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ k, μa k ∈ Set.Icc (0 : ℝ) 1 then
      (hcrisp α h.1 μa h.2).1.choose
    else 1
  let V : ℝ → (Fin 5 → ℝ) → (Fin 3 → ℝ) → ℝ := fun α μa ↦
    preyPredatorQuadraticLyapunov
      ((a 0).hmf α (μa 0)) ((a 1).hmf α (μa 1)) ((a 2).hmf α (μa 2))
      ((a 3).hmf α (μa 3)) ((a 4).hmf α (μa 4)) (xe α μa)
  have hδ_eq : ∀ {α : ℝ} {μa : Fin 5 → ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
      (hμa : ∀ k, μa k ∈ Set.Icc (0 : ℝ) 1),
      δ₁ α μa = (hcrisp α hα μa hμa).1.choose := fun hα hμa ↦ by
    dsimp only [δ₁]
    exact dite_eq_left_of_eq_true (eq_true ⟨hα, hμa⟩)
  have hdlas := hstab.isDynamicallyLocallyAsymptoticallyStable
  refine ⟨δ₁, fun α hα μa hμa ↦ ?_, ?_, fun α hα μa hμa ↦ ?_⟩
  · rw [hδ_eq hα hμa]
    exact ⟨(hcrisp α hα μa hμa).1.choose_spec.1, (hcrisp α hα μa hμa).1.choose_spec.2.1⟩
  · rw [isDecoupledParameterizedLyapunovStableOn_def]
    refine ⟨V, fun α hα μa hμa ↦ ?_⟩
    rw [hδ_eq hα hμa]
    exact (hcrisp α hα μa hμa).1.choose_spec.2.2
  · exact ⟨hdlas α hα μa hμa, (hcrisp α hα μa hμa).2⟩

/-- Joint intended-domain decoupled non-crisp positive fuzzy witness for repaired Theorem 4.2: on
`decoupledStableEqE7Coeff`, `eqE7` fails global `IsDecoupledParameterizedLyapunovStableOn` on
`(0, ∞)³`, while satisfying local `IsDecoupledParameterizedLyapunovStableOn`, positive-orthant
invariance, dynamical local asymptotic stability, and exponential decay on positive-orthant balls
across all `α ∈ [0, 1]` and independent `μa : Fin 5 → [0, 1]`. -/
theorem decoupledStableEqE7Coeff_decoupledParameterizedLyapunovStable_and_not_global :
    let xe : ℝ → (Fin 5 → ℝ) → Fin 3 → ℝ := fun α μa ↦
      eqE7 ((decoupledStableEqE7Coeff 0).hmf α (μa 0))
        ((decoupledStableEqE7Coeff 1).hmf α (μa 1))
        ((decoupledStableEqE7Coeff 2).hmf α (μa 2))
        ((decoupledStableEqE7Coeff 3).hmf α (μa 3))
        ((decoupledStableEqE7Coeff 4).hmf α (μa 4))
    (∀ k, (decoupledStableEqE7Coeff k).IsPositive ∧
      (decoupledStableEqE7Coeff k).lower 0 < (decoupledStableEqE7Coeff k).upper 0) ∧
    (¬ IsDecoupledParameterizedLyapunovStableOn decoupledStableEqE7Coeff
      (fun _ _ ↦ {x | ∀ c, 0 < x c}) xe) ∧
    ∃ δ₁ : ℝ → (Fin 5 → ℝ) → ℝ,
      (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μa : Fin 5 → ℝ, (∀ k, μa k ∈ Set.Icc (0 : ℝ) 1) →
        0 < δ₁ α μa ∧ Metric.ball (xe α μa) (δ₁ α μa) ⊆ {x | ∀ c, 0 < x c}) ∧
      IsDecoupledParameterizedLyapunovStableOn decoupledStableEqE7Coeff
        (fun α μa ↦ Metric.ball (xe α μa) (δ₁ α μa)) xe ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μa : Fin 5 → ℝ, (∀ k, μa k ∈ Set.Icc (0 : ℝ) 1) →
        IsDynamicallyLocallyAsymptoticallyStable
          (hmfPreyPredatorField decoupledStableEqE7Coeff α μa) (xe α μa) ∧
        ∃ δ₂ > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∃ γ > (0 : ℝ),
          ∀ x : ℝ → Fin 3 → ℝ, ContinuousOn x (Set.Ici 0) →
            (∀ t ∈ Set.Ici (0 : ℝ),
              HasDerivWithinAt x
                (hmfPreyPredatorField decoupledStableEqE7Coeff α μa (x t)) (Set.Ici 0) t) →
            ‖x 0 - xe α μa‖ < δ₂ →
            ∀ t ≥ (0 : ℝ), (∀ c, 0 < x t c) ∧
              ‖x t - xe α μa‖ ≤ K * Real.exp (-γ * t) * ‖x 0 - xe α μa‖) := by
  intro xe
  obtain ⟨hk, hpos, hstab⟩ := decoupledStableEqE7Coeff_isPositive_and_decoupledFuzzyStable
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hne : (decoupledStableEqE7Coeff 2).hmf 1 1 *
      Real.sqrt ((decoupledStableEqE7Coeff 0).hmf 1 1 *
        (decoupledStableEqE7Coeff 1).hmf 1 1) ≠
      (decoupledStableEqE7Coeff 3).hmf 1 1 + (decoupledStableEqE7Coeff 4).hmf 1 1 := by
    obtain ⟨hv0, hv1, hv2, hv3, hv4⟩ := decoupledStableEqE7Coeff_hmf_one 1
    rw [hv0, hv1, hv2, hv3, hv4, show (2 : ℝ) * 5 = 10 by norm_num]
    have h10 : Real.sqrt 10 < 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  exact ⟨hk, erratum_thm4_2_not_global_decoupledParameterizedLyapunovStable
      (fun k ↦ (hk k).1) h1 (fun _ ↦ h1) hne,
    exists_ball_isDecoupledParameterizedLyapunovStableOn_eqE7 (fun k ↦ (hk k).1) hpos hstab⟩

end Papers.arxiv_2211_09700
