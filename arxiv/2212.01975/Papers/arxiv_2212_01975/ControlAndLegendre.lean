module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. A. Pechersky, E. L. Presman, A. A.
   Yambartsev, "Sojourn times of Markov symmetric processes in continuous time",
   arXiv:2212.01975, https://arxiv.org/abs/2212.01975. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01975.Defs
public import Mathlib.Analysis.Convex.Function

import PaperLib.Analysis.ODE.PeanoDissipative
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Legendre Duality, Nisio Semigroups, and Control Conditions (`arXiv:2212.01975`)

Section 5.4 and Appendix 2 of Pechersky, Presman, and Yambartsev
(*"Sojourn times of Markov symmetric processes in continuous time"*, `arXiv:2212.01975`).

* **Section 1 (`LegendreDuality`)**: exact Fenchel--Young duality (`\reff{Hxp}`, `\reff{Lxu}`,
  `\reff{RF}`), convexity of `hamiltonian`, and superlinear velocity coercivity.
* **Section 2 (`NisioAndAppendix2`)**: deterministic and relaxed Nisio semigroups (`\reff{Nisio1}`,
  `\reff{Nisio2}`), Def 8.1 (`literal_def8_1_abs_typo_counterexample`), Conditions 8.9 (1)--(5),
  and Condition 8.11 (`cond8_11`).

## Formalization Notes

Appendix 2 Def 8.1 item 2 prints `|A(f)(x(s), u)|` over `U × [0, 1]` instead of
`A(f)(x(s), u)` over `U × [0, t]`; the Section 5.4 Legendre duality formulas swap `\gamma` and
`\kappa`.
-/

public section
noncomputable section
namespace Papers.arxiv_2212_01975
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal

/-! ### 1. Exact Legendre--Fenchel duality -/
section LegendreDuality

private lemma arsinh_vel_eq {lam gamma v : ℝ} (ha : 0 < 2 * lam * gamma) :
    v = lam * gamma * (Real.exp (Real.arsinh (v / (2 * lam * gamma))) -
      Real.exp (-Real.arsinh (v / (2 * lam * gamma)))) := by
  have h1 := Real.sinh_arsinh (v / (2 * lam * gamma)); rw [Real.sinh_eq] at h1
  have h2 : Real.exp (Real.arsinh (v / (2 * lam * gamma))) -
      Real.exp (-Real.arsinh (v / (2 * lam * gamma))) = 2 * (v / (2 * lam * gamma)) := by linarith
  have hlam0 : lam ≠ 0 := fun h ↦ by simp [h] at ha
  have hgam0 : gamma ≠ 0 := fun h ↦ by simp [h] at ha
  rw [h2]; field_simp [hlam0, hgam0]

private lemma hamiltonian_add_lagrangianReal_sub_mul {lam gamma v kappa : ℝ}
    (hlam : 0 < lam) (hgamma : 0 < gamma) :
    let kS : ℝ := Real.arsinh (v / (2 * lam * gamma))
    hamiltonian lam gamma kappa + lagrangianReal lam gamma v - kappa * v =
      lam * gamma * (Real.exp kS * (Real.exp (kappa - kS) - 1 - (kappa - kS)) +
        Real.exp (-kS) * (Real.exp (-(kappa - kS)) - 1 + (kappa - kS))) := by
  intro kS; have ha : 0 < 2 * lam * gamma := by positivity
  have hch : Real.exp kS + Real.exp (-kS) = 2 * Real.sqrt (1 + (v / (2 * lam * gamma)) ^ 2) := by
    have h1 := Real.cosh_arsinh (v / (2 * lam * gamma)); rw [Real.cosh_eq] at h1
    change (Real.exp kS + Real.exp (-kS)) / 2 = _ at h1; linarith
  have hrt : Real.sqrt (v ^ 2 + (2 * lam * gamma) ^ 2) =
      lam * gamma * (Real.exp kS + Real.exp (-kS)) := by
    rw [hch, show v ^ 2 + (2 * lam * gamma) ^ 2 = (2 * lam * gamma) ^ 2 *
        (1 + (v / (2 * lam * gamma)) ^ 2) by field_simp [ha.ne']; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha.le]; ring
  rw [hamiltonian_def, lagrangianReal_def, hrt]
  change _ + (v * kS - _ + _) - kappa * v = _
  rw [arsinh_vel_eq (v := v) ha,
    show Real.exp kappa = Real.exp kS * Real.exp (kappa - kS) by
      rw [← Real.exp_add, add_sub_cancel],
    show Real.exp (-kappa) = Real.exp (-kS) * Real.exp (-(kappa - kS)) by
      rw [← Real.exp_add]; congr 1; ring]
  ring

/-- Exact Fenchel--Young inequality for `hamiltonian` and `lagrangianReal` (`0 < lam, gamma`). -/
theorem fenchel_young_lagrangian {lam gamma : ℝ} (hlam : 0 < lam) (hgamma : 0 < gamma)
    (kappa v : ℝ) : kappa * v ≤ hamiltonian lam gamma kappa + lagrangianReal lam gamma v := by
  set d := kappa - Real.arsinh (v / (2 * lam * gamma))
  have h1 : 0 ≤ Real.exp d - 1 - d := by linarith [Real.add_one_le_exp d]
  have h2 : 0 ≤ Real.exp (-d) - 1 + d := by linarith [Real.add_one_le_exp (-d)]
  have hp : 0 ≤ hamiltonian lam gamma kappa + lagrangianReal lam gamma v - kappa * v := by
    rw [hamiltonian_add_lagrangianReal_sub_mul hlam hgamma]; positivity
  linarith

/-- Exact equality characterization in Fenchel--Young: equality holds iff
`v = λ γ (e^κ - e^{-κ})`. -/
theorem fenchel_young_lagrangian_eq_iff {lam gamma : ℝ} (hlam : 0 < lam) (hgamma : 0 < gamma)
    (kappa v : ℝ) :
    kappa * v = hamiltonian lam gamma kappa + lagrangianReal lam gamma v ↔
      v = lam * gamma * (Real.exp kappa - Real.exp (-kappa)) := by
  set a : ℝ := 2 * lam * gamma; have ha : 0 < a := by positivity
  set kS : ℝ := Real.arsinh (v / a)
  have hid := hamiltonian_add_lagrangianReal_sub_mul hlam hgamma (v := v) (kappa := kappa)
  have h2 : 0 ≤ Real.exp (-(kappa - kS)) - 1 + (kappa - kS) := by
    linarith [Real.add_one_le_exp (-(kappa - kS))]
  have hs : v = lam * gamma * (Real.exp kappa - Real.exp (-kappa)) ↔ v / a = Real.sinh kappa := by
    rw [Real.sinh_eq]; exact ⟨fun h ↦ by rw [h]; field_simp [ha.ne']; ring,
      fun h ↦ by rw [(div_eq_iff ha.ne').mp h]; dsimp [a]; ring⟩
  rw [hs, show v / a = Real.sinh kappa ↔ kappa = kS from
    ⟨fun h ↦ by dsimp [kS]; rw [h, Real.arsinh_sinh], fun h ↦ h ▸ (Real.sinh_arsinh _).symm⟩]
  refine ⟨fun heq ↦ ?_, fun hk ↦ by subst hk; have hz := hid; simp [kS, a] at hz; linarith⟩
  by_contra hne
  have hlt1 : 0 < Real.exp (kappa - kS) - 1 - (kappa - kS) := by
    linarith [Real.add_one_lt_exp (sub_ne_zero.mpr hne)]
  have hpos : 0 < hamiltonian lam gamma kappa + lagrangianReal lam gamma v - kappa * v := by
    rw [hid]; exact mul_pos (mul_pos hlam hgamma)
      (add_pos_of_pos_of_nonneg (mul_pos (Real.exp_pos _) hlt1) (by positivity))
  linarith

/-- Nonnegativity of `lagrangianReal` when `0 < lam` and `0 < gamma`. -/
theorem lagrangianReal_nonneg {lam gamma : ℝ} (hlam : 0 < lam) (hgamma : 0 < gamma) (v : ℝ) :
    0 ≤ lagrangianReal lam gamma v := by simpa using fenchel_young_lagrangian hlam hgamma 0 v

/-- `lagrangianReal` vanishes at `v` iff `v = 0` when `0 < lam` and `0 < gamma`. -/
theorem lagrangianReal_eq_zero_iff {lam gamma : ℝ} (hlam : 0 < lam) (hgamma : 0 < gamma)
    (v : ℝ) : lagrangianReal lam gamma v = 0 ↔ v = 0 := by
  have h := fenchel_young_lagrangian_eq_iff hlam hgamma 0 v
  simp only [zero_mul, hamiltonian_zero_right, zero_add, Real.exp_zero, neg_zero, sub_self,
    mul_zero] at h
  exact eq_comm.trans h

/-- Velocity symmetry `L(\gamma, -v) = L(\gamma, v)` of `lagrangianReal`. -/
theorem lagrangianReal_neg_vel (lam gamma v : ℝ) :
    lagrangianReal lam gamma (-v) = lagrangianReal lam gamma v := by
  rw [lagrangianReal_def, lagrangianReal_def, neg_div, Real.arsinh_neg, neg_sq]; ring

/-- Exact identification `lagrangian lam gamma v = ENNReal.ofReal (lagrangianReal lam gamma v)`
for `0 < lam` and `0 < gamma` (`\reff{Lxu}`, `\reff{RF}`). -/
theorem lagrangian_eq_ofReal_lagrangianReal {lam gamma : ℝ} (hlam : 0 < lam)
    (hgamma : 0 < gamma) (v : ℝ) :
    lagrangian lam gamma v = ENNReal.ofReal (lagrangianReal lam gamma v) := by
  rw [lagrangian_def]; refine le_antisymm (iSup_le fun k ↦ ENNReal.ofReal_le_ofReal
    (by linarith [fenchel_young_lagrangian hlam hgamma k v])) ?_
  set kS : ℝ := Real.arsinh (v / (2 * lam * gamma))
  have heq := (fenchel_young_lagrangian_eq_iff hlam hgamma kS v).mpr (arsinh_vel_eq (by positivity))
  rw [show lagrangianReal lam gamma v = kS * v - hamiltonian lam gamma kS by linarith]
  exact le_iSup (fun k ↦ ENNReal.ofReal (k * v - hamiltonian lam gamma k)) kS

/-- At `γ = 0` and `v = 0`, `lagrangian lam 0 0 = 0`. -/
@[simp] theorem lagrangian_zero_zero (lam : ℝ) : lagrangian lam 0 0 = 0 := by simp [lagrangian_def]

/-- At `γ = 0` and `v ≠ 0`, `lagrangian lam 0 v = ∞`. -/
theorem lagrangian_zero_ne_zero (lam : ℝ) {v : ℝ} (hv : v ≠ 0) : lagrangian lam 0 v = ∞ := by
  rw [lagrangian_def]; simp only [hamiltonian_zero_left, sub_zero, eq_top_iff, le_iSup_iff]
  intro b hb; rcases eq_or_ne b ∞ with rfl | hbtop; · exact le_rfl
  exfalso; obtain ⟨n, hn⟩ := exists_nat_gt ((b.toReal + 1) / |v|)
  have hn1 : b.toReal < (n : ℝ) * |v| := by linarith [(div_lt_iff₀ (abs_pos.mpr hv)).mp hn]
  have hk := hb (if 0 ≤ v then (n : ℝ) else -(n : ℝ))
  have hm : (if 0 ≤ v then (n : ℝ) else -(n : ℝ)) * v = (n : ℝ) * |v| := by
    split_ifs with h <;> [rw [abs_of_nonneg h]; (rw [abs_of_neg (not_le.mp h)]; ring)]
  rw [hm, ← ENNReal.ofReal_toReal hbtop, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hk
  linarith

/-- Velocity symmetry `L(\gamma, -v) = L(\gamma, v)` of `lagrangian`. -/
theorem lagrangian_neg_vel (lam gamma v : ℝ) :
    lagrangian lam gamma (-v) = lagrangian lam gamma v := by
  have hle : ∀ u : ℝ, lagrangian lam gamma (-u) ≤ lagrangian lam gamma u := fun u ↦ by
    rw [lagrangian_def, lagrangian_def]; refine iSup_le fun k ↦ ?_
    rw [show k * (-u) - hamiltonian lam gamma k = (-k) * u - hamiltonian lam gamma (-k) by
      rw [hamiltonian_def, hamiltonian_def, neg_neg]; ring]
    exact le_iSup (fun k' : ℝ ↦ ENNReal.ofReal (k' * u - hamiltonian lam gamma k')) (-k)
  exact le_antisymm (hle v) (by simpa using hle (-v))

/-- Real Legendre biconjugate `H(\gamma, \kappa) = \sup_v (\kappa v - L(\gamma, v))`
for `0 < lam` and `0 < gamma` (`\reff{Hxp}`). -/
theorem hamiltonian_eq_legendre_lagrangianReal {lam gamma : ℝ} (hlam : 0 < lam)
    (hgamma : 0 < gamma) (kappa : ℝ) :
    hamiltonian lam gamma kappa =
      sSup (Set.range fun v : ℝ ↦ kappa * v - lagrangianReal lam gamma v) := by
  set vS := lam * gamma * (Real.exp kappa - Real.exp (-kappa))
  have hmem : hamiltonian lam gamma kappa ∈
      Set.range fun v : ℝ ↦ kappa * v - lagrangianReal lam gamma v :=
    ⟨vS, by linarith [(fenchel_young_lagrangian_eq_iff hlam hgamma kappa vS).mpr rfl]⟩
  have hbd : ∀ v, kappa * v - lagrangianReal lam gamma v ≤ hamiltonian lam gamma kappa :=
    fun v ↦ by linarith [fenchel_young_lagrangian hlam hgamma kappa v]
  exact le_antisymm (le_csSup ⟨_, Set.forall_mem_range.mpr hbd⟩ hmem)
    (csSup_le ⟨_, hmem⟩ (Set.forall_mem_range.mpr hbd))

/-- Extended-real Legendre biconjugate `ENNReal.ofReal (H(\gamma, \kappa)) = \sup_v (\kappa v - L)`
valid for all `0 ≤ lam` and `0 ≤ gamma` including `γ = 0` (`\reff{Hxp}`). -/
theorem hamiltonian_eq_legendre_lagrangian {lam gamma : ℝ} (hlam : 0 ≤ lam)
    (hgamma : 0 ≤ gamma) (kappa : ℝ) :
    ENNReal.ofReal (hamiltonian lam gamma kappa) =
      ⨆ v : ℝ, ENNReal.ofReal (kappa * v) - lagrangian lam gamma v := by
  rcases eq_or_lt_of_le hlam with rfl | hl
  · simp only [hamiltonian_def, zero_mul, ENNReal.ofReal_zero]
    exact le_antisymm bot_le (iSup_le fun v ↦ (tsub_eq_zero_iff_le.mpr <| by
      rw [lagrangian_def]; exact le_iSup_of_le kappa (by simp [hamiltonian_def])).le)
  rcases eq_or_lt_of_le hgamma with rfl | hg
  · simp only [hamiltonian_zero_left, ENNReal.ofReal_zero]
    exact le_antisymm bot_le
      (iSup_le fun v ↦ by by_cases hv : v = 0 <;> simp [*, lagrangian_zero_ne_zero])
  · set vS := lam * gamma * (Real.exp kappa - Real.exp (-kappa))
    refine le_antisymm (le_iSup_of_le vS ?_) (iSup_le fun v ↦ ?_)
    · rw [lagrangian_eq_ofReal_lagrangianReal hl hg,
        ← ENNReal.ofReal_sub _ (lagrangianReal_nonneg hl hg vS),
        show kappa * vS - lagrangianReal lam gamma vS = hamiltonian lam gamma kappa by
          linarith [(fenchel_young_lagrangian_eq_iff hl hg kappa vS).mpr rfl]]
    · rw [lagrangian_eq_ofReal_lagrangianReal hl hg,
        ← ENNReal.ofReal_sub _ (lagrangianReal_nonneg hl hg v)]
      exact ENNReal.ofReal_le_ofReal (by linarith [fenchel_young_lagrangian hl hg kappa v])

/-- Convexity of `κ ↦ H(λ, γ, κ)` on `ℝ` for `0 ≤ lam`, `0 ≤ gamma` (Section 5.4). -/
theorem convexOn_hamiltonian {lam gamma : ℝ} (hlam : 0 ≤ lam) (hgamma : 0 ≤ gamma) :
    ConvexOn ℝ Set.univ (hamiltonian lam gamma) := by
  have h3 := (convexOn_exp.add (convexOn_exp.comp_linearMap (-LinearMap.id))).sub
    (concaveOn_const 2 convex_univ)
  rw [show hamiltonian lam gamma = fun k ↦ (lam * gamma) • (Real.exp k + Real.exp (-k) - 2) by
    ext k; rw [hamiltonian_def, smul_eq_mul]]
  exact h3.smul (mul_nonneg hlam hgamma)

/-- Weighted superlinear velocity bound `κ |v| ≤ L(λ, x, v) + M H(λ, 1, κ)` for `x ≤ M`. -/
theorem abs_mul_le_lagrangian_add_of_le {lam x M : ℝ} (hlam : 0 ≤ lam) (hxM : x ≤ M)
    (kappa v : ℝ) :
    ENNReal.ofReal (kappa * |v|) ≤
      lagrangian lam x v + ENNReal.ofReal (M * hamiltonian lam 1 kappa) := by
  set kS : ℝ := if 0 ≤ v then kappa else -kappa
  have hkv : kS * v = kappa * |v| := by
    dsimp [kS]; split_ifs with hv
    · rw [abs_of_nonneg hv]
    · rw [abs_of_neg (not_le.mp hv)]; ring
  have hH : hamiltonian lam x kS ≤ M * hamiltonian lam 1 kappa := by
    rw [hamiltonian_def, hamiltonian_def, mul_one, show Real.exp kS + Real.exp (-kS) - 2 =
      Real.exp kappa + Real.exp (-kappa) - 2 by dsimp [kS]; split_ifs <;> simp [add_comm]]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxM hlam) (by
      simpa [hamiltonian_def] using hamiltonian_nonneg zero_le_one zero_le_one kappa)).trans_eq
      (by ring)
  calc ENNReal.ofReal (kappa * |v|)
      ≤ ENNReal.ofReal ((kS * v - hamiltonian lam x kS) + M * hamiltonian lam 1 kappa) :=
        ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ ENNReal.ofReal (kS * v - hamiltonian lam x kS) +
          ENNReal.ofReal (M * hamiltonian lam 1 kappa) := ENNReal.ofReal_add_le
    _ ≤ lagrangian lam x v + ENNReal.ofReal (M * hamiltonian lam 1 kappa) := by
        gcongr; rw [lagrangian_def]
        exact le_iSup (fun k : ℝ ↦ ENNReal.ofReal (k * v - hamiltonian lam x k)) kS

/-- Superlinear coercivity bound: for `x ∈ [0, 1]`, `0 ≤ lam`, and `0 ≤ kappa`,
`κ |v| ≤ L(λ, x, v) + H(λ, 1, κ)`. -/
theorem abs_mul_le_lagrangian_add {lam x : ℝ} (hlam : 0 ≤ lam)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) {kappa : ℝ} (_hk : 0 ≤ kappa) (v : ℝ) :
    ENNReal.ofReal (kappa * |v|) ≤
      lagrangian lam x v + ENNReal.ofReal (hamiltonian lam 1 kappa) := by
  simpa using abs_mul_le_lagrangian_add_of_le hlam hx.2 kappa v

end LegendreDuality

/-! ### 2. Nisio semigroups, relaxed controls, and Appendix 2 conditions -/
section NisioAndAppendix2

/-- Deterministic Nisio semigroup `\mathbf{W}(t)f(x)` over `[0, 1]`-valued AC paths
(`\reff{Nisio1}`). -/
def nisioSemigroup (lam t : ℝ) (f : ℝ → ℝ) (x : ℝ) : EReal :=
  sSup { r : EReal | ∃ γ : ℝ → ℝ, AbsolutelyContinuousOnInterval γ 0 t ∧
    (∀ s ∈ Set.Icc 0 t, γ s ∈ Set.Icc (0 : ℝ) 1) ∧ γ 0 = x ∧ r = (f (γ t) : EReal) -
      ((∫⁻ s in Set.Ioc 0 t, lagrangian lam (γ s) (deriv γ s) : ℝ≥0∞) : EReal) }
/-- Definitional expansion of `nisioSemigroup`. -/
theorem nisioSemigroup_def (lam t : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    nisioSemigroup lam t f x = sSup { r : EReal | ∃ γ : ℝ → ℝ,
      AbsolutelyContinuousOnInterval γ 0 t ∧ (∀ s ∈ Set.Icc 0 t, γ s ∈ Set.Icc (0 : ℝ) 1) ∧
      γ 0 = x ∧ r = (f (γ t) : EReal) -
        ((∫⁻ s in Set.Ioc 0 t, lagrangian lam (γ s) (deriv γ s) : ℝ≥0∞) : EReal) } := by rfl

/-- Equivalent expression of `nisioSemigroup` using `rateFunctional`. -/
theorem nisioSemigroup_eq_sSup_rateFunctional (lam t : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    nisioSemigroup lam t f x = sSup { r : EReal | ∃ γ : ℝ → ℝ, γ 0 = x ∧
      r = (f (γ t) : EReal) - (rateFunctional lam t γ : EReal) } := by
  classical
  rw [nisioSemigroup_def]; refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro r ⟨γ, hAC, hm, h0, rfl⟩
    exact le_sSup ⟨γ, h0, by rw [rateFunctional_def, ite_eq_left ⟨hAC, hm⟩]⟩
  · rintro r ⟨γ, h0, rfl⟩
    by_cases h : AbsolutelyContinuousOnInterval γ 0 t ∧ ∀ s ∈ Set.Icc 0 t, γ s ∈ Set.Icc (0 : ℝ) 1
    · exact le_sSup ⟨γ, h.1, h.2, h0, by rw [rateFunctional_def, ite_eq_left h]⟩
    · rw [rateFunctional_def, ite_eq_right h]; simp

/-- Deterministic control operator `A(f)(x, u) = f'(x) u` (`\reff{det.control}`). -/
def relaxedControlOp (f : ℝ → ℝ) (x u : ℝ) : ℝ := deriv f x * u
/-- Definitional expansion of `relaxedControlOp`. -/
theorem relaxedControlOp_def (f : ℝ → ℝ) (x u : ℝ) :
    relaxedControlOp f x u = deriv f x * u := by rfl
/-- Evaluation of `relaxedControlOp`. -/
@[simp] theorem relaxedControlOp_apply (f : ℝ → ℝ) (x u : ℝ) :
    relaxedControlOp f x u = deriv f x * u := by rfl

/-- Relaxed control measure `Λ` on `ℝ × ℝ` supported on `ℝ × [0, T]` with time marginal
`Λ (ℝ × [0, t]) = t` for `t ∈ [0, T]` (Appendix 2 Def 8.1). -/
def IsRelaxedControl (T : ℝ) (Λ : Measure (ℝ × ℝ)) : Prop :=
  Λ (Set.univ ×ˢ Set.Icc 0 T)ᶜ = 0 ∧
    ∀ t ∈ Set.Icc 0 T, Λ (Set.univ ×ˢ Set.Icc 0 t) = ENNReal.ofReal t
/-- Definitional expansion of `IsRelaxedControl`. -/
theorem isRelaxedControl_def (T : ℝ) (Λ : Measure (ℝ × ℝ)) :
    IsRelaxedControl T Λ ↔ Λ (Set.univ ×ˢ Set.Icc 0 T)ᶜ = 0 ∧
      ∀ t ∈ Set.Icc 0 T, Λ (Set.univ ×ˢ Set.Icc 0 t) = ENNReal.ofReal t := by rfl
/-- Membership characterization of `IsRelaxedControl`. -/
@[simp] theorem isRelaxedControl_iff (T : ℝ) (Λ : Measure (ℝ × ℝ)) :
    IsRelaxedControl T Λ ↔ Λ (Set.univ ×ˢ Set.Icc 0 T)ᶜ = 0 ∧
      ∀ t ∈ Set.Icc 0 T, Λ (Set.univ ×ˢ Set.Icc 0 t) = ENNReal.ofReal t := Iff.rfl

/-- Relaxed control equation for `(x, Λ)` on `[0, T]` and `DomA` (Appendix 2 Def 8.1). -/
def SatisfiesRelaxedControlEq (T : ℝ) (DomA : Set (ℝ → ℝ)) (x : ℝ → ℝ)
    (Λ : Measure (ℝ × ℝ)) : Prop :=
  IsRelaxedControl T Λ ∧ (∀ t ∈ Set.Icc 0 T, x t ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ f ∈ DomA, ∀ t ∈ Set.Icc 0 T,
      IntegrableOn (fun p : ℝ × ℝ ↦ |relaxedControlOp f (x p.2) p.1|)
        (Set.univ ×ˢ Set.Icc 0 t) Λ ∧
      f (x t) - f (x 0) =
        ∫ p in Set.univ ×ˢ Set.Icc 0 t, relaxedControlOp f (x p.2) p.1 ∂Λ
/-- Definitional expansion of `SatisfiesRelaxedControlEq`. -/
theorem satisfiesRelaxedControlEq_def (T : ℝ) (DomA : Set (ℝ → ℝ)) (x : ℝ → ℝ)
    (Λ : Measure (ℝ × ℝ)) :
    SatisfiesRelaxedControlEq T DomA x Λ ↔
      IsRelaxedControl T Λ ∧ (∀ t ∈ Set.Icc 0 T, x t ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ f ∈ DomA, ∀ t ∈ Set.Icc 0 T,
          IntegrableOn (fun p : ℝ × ℝ ↦ |relaxedControlOp f (x p.2) p.1|)
            (Set.univ ×ˢ Set.Icc 0 t) Λ ∧
          f (x t) - f (x 0) =
            ∫ p in Set.univ ×ˢ Set.Icc 0 t, relaxedControlOp f (x p.2) p.1 ∂Λ := by rfl

private lemma isRelaxedControl_dirac_prod (u T : ℝ) :
    IsRelaxedControl T ((Measure.dirac u).prod (volume.restrict (Set.Icc 0 T))) := by
  refine ⟨?_, fun t ht ↦ ?_⟩
  · rw [show ((Set.univ : Set ℝ) ×ˢ Set.Icc (0 : ℝ) T)ᶜ =
      (Set.univ : Set ℝ) ×ˢ (Set.Icc (0 : ℝ) T)ᶜ by ext p; simp, Measure.prod_prod]; simp
  · rw [Measure.prod_prod, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, one_mul, Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_left.mpr (Set.Icc_subset_Icc_right ht.2), Real.volume_Icc, sub_zero]

/-- Counterexample refuting the literal `|A(f)(x(s), u)|` typo in Appendix 2 Def 8.1 item 2:
for `x(s) = 1 - s`, `u = -1`, and `f = id`, `f(x(1)) - f(x(0)) = -1` while `∬ |A f| dΛ = 1`. -/
theorem literal_def8_1_abs_typo_counterexample :
    let x : ℝ → ℝ := fun s ↦ 1 - s
    let Λ : Measure (ℝ × ℝ) := (Measure.dirac (-1)).prod (volume.restrict (Set.Icc 0 1))
    IsRelaxedControl 1 Λ ∧ (id (x 1) - id (x 0) = -1 ∧
        ∫ p in Set.univ ×ˢ Set.Icc 0 1, |relaxedControlOp id (x p.2) p.1| ∂Λ = 1) := by
  intro x Λ; refine ⟨isRelaxedControl_dirac_prod (-1) 1, ⟨by simp [x], ?_⟩⟩
  rw [setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc)
      (fun p _ ↦ by simp : EqOn (fun p : ℝ × ℝ ↦ |relaxedControlOp id (x p.2) p.1|)
        (fun p : ℝ × ℝ ↦ |p.1| * (1 : ℝ)) _),
    MeasureTheory.setIntegral_prod_mul (fun u : ℝ ↦ |u|) (fun _ : ℝ ↦ (1 : ℝ)) Set.univ
      (Set.Icc 0 1), Measure.restrict_univ, integral_dirac, abs_neg, abs_one, one_mul,
    setIntegral_const, Measure.real, Measure.restrict_apply measurableSet_Icc, Set.inter_self,
    Real.volume_Icc]
  norm_num

/-- Relaxed Nisio semigroup `\mathbf{\bar{W}}(t)f(x)` (`\reff{Nisio2}`). -/
def relaxedNisioSemigroup (lam T t : ℝ) (DomA : Set (ℝ → ℝ)) (f : ℝ → ℝ) (x₀ : ℝ) : EReal :=
  sSup { r : EReal | ∃ (x : ℝ → ℝ) (Λ : Measure (ℝ × ℝ)),
    SatisfiesRelaxedControlEq T DomA x Λ ∧ x 0 = x₀ ∧ r = (f (x t) : EReal) -
      ((∫⁻ p in Set.univ ×ˢ Set.Icc 0 t, lagrangian lam (x p.2) p.1 ∂Λ : ℝ≥0∞) : EReal) }
/-- Definitional expansion of `relaxedNisioSemigroup`. -/
theorem relaxedNisioSemigroup_def (lam T t : ℝ) (DomA : Set (ℝ → ℝ)) (f : ℝ → ℝ) (x₀ : ℝ) :
    relaxedNisioSemigroup lam T t DomA f x₀ =
      sSup { r : EReal | ∃ (x : ℝ → ℝ) (Λ : Measure (ℝ × ℝ)),
        SatisfiesRelaxedControlEq T DomA x Λ ∧ x 0 = x₀ ∧ r = (f (x t) : EReal) -
          ((∫⁻ p in Set.univ ×ˢ Set.Icc 0 t,
            lagrangian lam (x p.2) p.1 ∂Λ : ℝ≥0∞) : EReal) } := by rfl

/-- Core generator domain `Dom(A) = {f ∈ C¹(ℝ) : f'(1) = 0} ⊆ \mathbf{C}_1^0[0, 1]`. -/
def generatorDomain : Set (ℝ → ℝ) := { f : ℝ → ℝ | ContDiff ℝ 1 f ∧ deriv f 1 = 0 }
/-- Definitional expansion of `generatorDomain`. -/
theorem generatorDomain_def :
    generatorDomain = { f : ℝ → ℝ | ContDiff ℝ 1 f ∧ deriv f 1 = 0 } := by rfl
/-- Membership characterization of `generatorDomain`. -/
@[simp] theorem mem_generatorDomain_iff {f : ℝ → ℝ} :
    f ∈ generatorDomain ↔ ContDiff ℝ 1 f ∧ deriv f 1 = 0 := Iff.rfl

/-- Every function in `generatorDomain` lies in `C1Zero`. -/
theorem generatorDomain_subset_C1Zero {f : ℝ → ℝ} (hf : f ∈ generatorDomain) : C1Zero f :=
  C1Zero_of_deriv_eq_zero hf.1.contDiffOn (hf.1.differentiable one_ne_zero 1) hf.2

/-- **Feng--Kurtz Condition 8.9 (1)**: continuity of `f` and `A(f)` and point separation. -/
theorem cond8_9_1 :
    (∀ f ∈ generatorDomain, ContinuousOn f (Set.Icc 0 1) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ relaxedControlOp f p.1 p.2)
        (Set.Icc 0 1 ×ˢ Set.univ)) ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, x ≠ y →
      ∃ f ∈ generatorDomain, f x ≠ f y := by
  refine ⟨fun f hf ↦ ⟨hf.1.continuous.continuousOn,
      (((hf.1.continuous_deriv le_rfl).comp continuous_fst).mul continuous_snd).continuousOn⟩,
    fun x hx y hy hxy ↦ ⟨fun z ↦ (z - 1) ^ 2, ⟨by fun_prop, by simp⟩, fun heq ↦ ?_⟩⟩
  rcases mul_eq_zero.mp (show (x - y) * (x + y - 2) = 0 by linarith [sub_eq_zero.mpr heq]) with
    h0 | h0 <;> exact hxy (by linarith [hx.2, hy.2])

/-- **Feng--Kurtz Condition 8.9 (2)**: `Γ = [0, 1] × ℝ` is closed and admits constant controls. -/
theorem cond8_9_2 {T : ℝ} (_hT : 0 ≤ T) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1) :
    IsClosed (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set ℝ)) ∧
    ∃ (x : ℝ → ℝ) (Λ : Measure (ℝ × ℝ)),
      SatisfiesRelaxedControlEq T generatorDomain x Λ ∧ x 0 = x₀ ∧
      ∀ t ∈ Set.Icc 0 T,
        ∫⁻ p in Set.univ ×ˢ Set.Icc 0 t,
          (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set ℝ)).indicator (fun _ ↦ (1 : ℝ≥0∞))
            (x p.2, p.1) ∂Λ = ENNReal.ofReal t := by
  let Λ : Measure (ℝ × ℝ) := (Measure.dirac (0 : ℝ)).prod (volume.restrict (Set.Icc 0 T))
  have hrc : IsRelaxedControl T Λ := isRelaxedControl_dirac_prod 0 T
  have hpae : ∀ᵐ p : ℝ × ℝ ∂Λ, p.1 = 0 := by
    rw [MeasureTheory.ae_iff, show {p : ℝ × ℝ | ¬p.1 = 0} =
      ({(0 : ℝ)}ᶜ) ×ˢ (Set.univ : Set ℝ) by ext p; simp, Measure.prod_prod]; simp
  refine ⟨isClosed_Icc.prod isClosed_univ, fun _ ↦ x₀, Λ,
    ⟨hrc, fun _ _ ↦ hx₀, fun f _ t _ ↦ ?_⟩, rfl, fun t ht ↦ ?_⟩
  · have hae : (fun p : ℝ × ℝ ↦ relaxedControlOp f x₀ p.1) =ᵐ[Λ.restrict (Set.univ ×ˢ Set.Icc 0 t)]
        0 := by filter_upwards [ae_restrict_of_ae hpae] with p hp; simp [hp]
    exact ⟨integrableOn_zero.congr_fun_ae (hae.symm.mono fun _ h ↦ by simpa using congrArg abs h),
      by rw [sub_self, integral_eq_zero_of_ae hae]⟩
  · rw [setLIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc) fun p _ ↦
      Set.indicator_of_mem (Set.mk_mem_prod hx₀ (Set.mem_univ p.1)) _]
    simp [hrc.2 t ht]

/-- Lower semicontinuity of `(x, v) ↦ lagrangian lam x v` on `ℝ × ℝ` for every `lam : ℝ`. -/
theorem lowerSemicontinuous_lagrangian (lam : ℝ) :
    LowerSemicontinuous (fun p : ℝ × ℝ ↦ lagrangian lam p.1 p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ lagrangian lam p.1 p.2) =
    fun p ↦ ⨆ k : ℝ, ENNReal.ofReal (k * p.2 - hamiltonian lam p.1 k) by ext p; rw [lagrangian_def]]
  refine lowerSemicontinuous_iSup fun k ↦ Continuous.lowerSemicontinuous
    (ENNReal.continuous_ofReal.comp ((continuous_const.mul continuous_snd).sub ?_))
  rw [show (fun p : ℝ × ℝ ↦ hamiltonian lam p.1 k) =
    fun p ↦ lam * p.1 * (Real.exp k + Real.exp (-k) - 2) by ext p; rw [hamiltonian_def]]; fun_prop

/-- **Feng--Kurtz Condition 8.9 (3)**: `L` is LSC with compact sublevel sets on `K × ℝ`. -/
theorem cond8_9_3 {lam : ℝ} (hlam : 0 ≤ lam) {K : Set ℝ} (hK : IsCompact K)
    (hKsub : K ⊆ Set.Icc (0 : ℝ) 1) (c : ℝ≥0) :
    LowerSemicontinuous (fun p : ℝ × ℝ ↦ lagrangian lam p.1 p.2) ∧
    IsCompact { p : ℝ × ℝ | p.1 ∈ K ∧ lagrangian lam p.1 p.2 ≤ (c : ℝ≥0∞) } := by
  refine ⟨lowerSemicontinuous_lagrangian lam, (hK.prod (isCompact_Icc
    (a := -((c : ℝ) + hamiltonian lam 1 1))
    (b := (c : ℝ) + hamiltonian lam 1 1))).of_isClosed_subset
    ((hK.isClosed.preimage continuous_fst).inter
      ((lowerSemicontinuous_lagrangian lam).isClosed_preimage (c : ℝ≥0∞))) fun p hp ↦ ⟨hp.1, ?_⟩⟩
  have hb := (abs_mul_le_lagrangian_add hlam (hKsub hp.1) zero_le_one p.2).trans
    (add_le_add hp.2 le_rfl)
  have hH := hamiltonian_nonneg hlam zero_le_one 1
  rw [one_mul, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add c.coe_nonneg hH,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg c.coe_nonneg hH)] at hb
  exact abs_le.mp hb

/-- **Feng--Kurtz Condition 8.9 (4)**: every relaxed control trajectory stays in `[0, 1]`. -/
theorem cond8_9_4 (lam T : ℝ) (K : Set ℝ) (_hK : IsCompact K) (M : ℝ≥0) :
    ∃ K_hat : Set ℝ, IsCompact K_hat ∧
      ∀ (x : ℝ → ℝ) (Λ : Measure (ℝ × ℝ)),
        SatisfiesRelaxedControlEq T generatorDomain x Λ → x 0 ∈ K →
        (∫⁻ p in Set.univ ×ˢ Set.Icc 0 T, lagrangian lam (x p.2) p.1 ∂Λ ≤ (M : ℝ≥0∞)) →
        ∀ t ∈ Set.Icc 0 T, x t ∈ K_hat :=
  ⟨Set.Icc 0 1, isCompact_Icc, fun _ _ hsat _ _ t ht ↦ hsat.2.1 t ht⟩

/-- **Feng--Kurtz Condition 8.9 (5)**: superlinear control growth bound for `f ∈ generatorDomain`
and compact `K ⊆ [0, 1]`. -/
theorem cond8_9_5 {lam : ℝ} (hlam : 0 ≤ lam) {f : ℝ → ℝ} (hf : f ∈ generatorDomain)
    {K : Set ℝ} (hK : IsCompact K) (hKsub : K ⊆ Set.Icc (0 : ℝ) 1) :
    ∃ ψ : ℝ → ℝ, ContinuousOn ψ (Set.Ici 0) ∧ MonotoneOn ψ (Set.Ici 0) ∧
      (∀ r ≥ 0, 0 ≤ ψ r) ∧ Tendsto (fun r ↦ ψ r / r) atTop (𝓝 0) ∧
      ∀ x ∈ K, ∀ u : ℝ, lagrangian lam x u ≠ ∞ →
        |relaxedControlOp f x u| ≤ ψ (lagrangian lam x u).toReal := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hf.1.continuous_deriv le_rfl).continuousOn
  set M₀ : ℝ := max M 0; have hM₀ : 0 ≤ M₀ := le_max_right _ _
  let g : ℝ → ℝ := fun r ↦ r / Real.log (Real.exp 2 + r)
  let ψ : ℝ → ℝ := fun r ↦ M₀ * (2 * g r + lam * (Real.exp 1 + Real.sqrt r))
  have hadd : ∀ r ≥ (0 : ℝ), 0 < Real.exp 2 + r := fun r hr ↦ by linarith [Real.exp_pos 2]
  have hlog2 : ∀ r ≥ (0 : ℝ), 2 ≤ Real.log (Real.exp 2 + r) := fun r hr ↦
    (Real.log_exp 2).symm.trans_le (Real.log_le_log (Real.exp_pos 2) (by linarith))
  have hlp : ∀ r ≥ (0 : ℝ), 0 < Real.log (Real.exp 2 + r) := fun r hr ↦ by linarith [hlog2 r hr]
  have hgc : ContinuousOn g (Set.Ici 0) := continuousOn_id.div
    (Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn fun r hr ↦
      (hadd r (Set.mem_Ici.mp hr)).ne') fun r hr ↦ (hlp r (Set.mem_Ici.mp hr)).ne'
  have hgm : MonotoneOn g (Set.Ici 0) := by
    have hd : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt g ((1 * Real.log (Real.exp 2 + r) -
        r * (1 / (Real.exp 2 + r))) / Real.log (Real.exp 2 + r) ^ 2) r := fun r hr ↦
      (hasDerivAt_id r).div (((hasDerivAt_id r).const_add (Real.exp 2)).log
        (hadd r (Set.mem_Ioi.mp hr).le).ne') (hlp r (Set.mem_Ioi.mp hr).le).ne'
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hgc
      (fun r hr ↦ (hd r (by simpa using hr)).differentiableAt.differentiableWithinAt)
      fun r hr ↦ ?_
    rw [interior_Ici] at hr; have hr0 := Set.mem_Ioi.mp hr; rw [(hd r hr0).deriv]
    have hlt1 : r * (1 / (Real.exp 2 + r)) < 1 := by
      rw [mul_one_div, div_lt_one (hadd r hr0.le)]; linarith [Real.exp_pos 2]
    exact div_nonneg (by nlinarith [hlog2 r hr0.le]) (sq_nonneg _)
  refine ⟨ψ, continuousOn_const.mul ((continuousOn_const.mul hgc).add
    (continuousOn_const.mul (continuousOn_const.add Real.continuous_sqrt.continuousOn))),
    fun r₁ hr₁ r₂ hr₂ hle ↦ mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (hgm hr₁ hr₂ hle) (by norm_num))
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (Real.sqrt_le_sqrt hle)) hlam)) hM₀,
    fun r hr ↦ mul_nonneg hM₀ (add_nonneg (mul_nonneg (by norm_num)
      (div_nonneg hr (hlp r hr).le)) (by positivity)), ?_, fun x hxK u hfin ↦ ?_⟩
  · have h_ev : (fun r ↦ ψ r / r) =ᶠ[atTop] fun r ↦ M₀ * (2 / Real.log (Real.exp 2 + r) +
        lam * Real.exp 1 / r + lam / Real.sqrt r) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      have hsq : Real.sqrt r / r = 1 / Real.sqrt r := by
        rw [div_eq_div_iff hr.ne' (Real.sqrt_pos.mpr hr).ne', one_mul, Real.mul_self_sqrt hr.le]
      dsimp [ψ, g]; field_simp [hr.ne', (hlp r hr.le).ne', (Real.sqrt_pos.mpr hr).ne']
      ring_nf; rw [Real.sq_sqrt hr.le]
    have hsq : Tendsto Real.sqrt atTop atTop := tendsto_atTop_atTop.mpr fun b ↦
      ⟨max b 0 ^ 2, fun r hr ↦ (le_max_left b 0).trans <| by simpa using Real.sqrt_le_sqrt hr⟩
    rw [tendsto_congr' h_ev]
    simpa using (tendsto_const_nhds (x := M₀)).mul (((tendsto_const_nhds.div_atTop
      (Real.tendsto_log_atTop.comp (tendsto_const_nhds.add_atTop tendsto_id))).add
      (tendsto_const_nhds.div_atTop tendsto_id)).add (tendsto_const_nhds.div_atTop hsq))
  · set r : ℝ := (lagrangian lam x u).toReal; have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
    set k : ℝ := (1 / 2 : ℝ) * Real.log (Real.exp 2 + r)
    have hk1 : 1 ≤ k := by dsimp [k]; linarith [hlog2 r hr0]
    have hk_pos : 0 < k := by linarith
    have hexp_k : Real.exp k = Real.sqrt (Real.exp 2 + r) := by
      rw [Real.sqrt_eq_rpow, ← Real.exp_log (hadd r hr0), ← Real.exp_mul]; dsimp [k]; ring_nf
    have hH_le : hamiltonian lam 1 k ≤ lam * (Real.exp 1 + Real.sqrt r) := by
      rw [hamiltonian_def, mul_one, hexp_k]
      have hinv : Real.exp (-k) ≤ 2 := (Real.exp_neg k).symm ▸
        (inv_le_one_of_one_le₀ (Real.one_le_exp hk_pos.le)).trans (by norm_num)
      have hexp2 : Real.exp 2 = Real.exp 1 ^ 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, sq]
      have hrt : Real.sqrt (Real.exp 2 + r) ≤ Real.exp 1 + Real.sqrt r := Real.sqrt_le_iff.mpr
        ⟨by positivity, by nlinarith [Real.exp_pos 1, Real.sqrt_nonneg r, hexp2, Real.sq_sqrt hr0]⟩
      nlinarith [hlam, hinv, hrt]
    have hbd := abs_mul_le_lagrangian_add hlam (hKsub hxK) hk_pos.le u
    rw [← ENNReal.ofReal_toReal hfin,
      ← ENNReal.ofReal_add hr0 (hamiltonian_nonneg hlam zero_le_one k),
      ENNReal.ofReal_le_ofReal_iff (add_nonneg hr0 (hamiltonian_nonneg hlam zero_le_one k))] at hbd
    have hu_le : |u| ≤ 2 * g r + lam * (Real.exp 1 + Real.sqrt r) := by
      have h1 : r / k = 2 * g r := by dsimp [g, k]; field_simp [hk_pos.ne', (hlp r hr0).ne']
      have h2 : hamiltonian lam 1 k / k ≤ lam * (Real.exp 1 + Real.sqrt r) :=
        (div_le_iff₀ hk_pos).mpr (hH_le.trans (le_mul_of_one_le_right (by positivity) hk1))
      linarith [(le_div_iff₀ hk_pos).mpr (mul_comm k |u| ▸ hbd) |>.trans_eq (add_div _ _ _)]
    calc |relaxedControlOp f x u| = |deriv f x| * |u| := by rw [relaxedControlOp_apply, abs_mul]
      _ ≤ M₀ * |u| := mul_le_mul_of_nonneg_right ((hM x hxK).trans (le_max_left _ _)) (abs_nonneg u)
      _ ≤ ψ r := mul_le_mul_of_nonneg_left hu_le hM₀

private lemma ode_mem_Ici_of_vanish_le {x v : ℝ → ℝ} {T : ℝ} (hx_cont : Continuous x)
    (hx_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x (v (x t)) (Set.Icc 0 T) t)
    (hx0 : 0 ≤ x 0) (hv : ∀ y ≤ 0, v y = 0) : ∀ t ∈ Set.Icc 0 T, 0 ≤ x t := by
  intro t ht; by_contra hlt; push Not at hlt
  let S : Set ℝ := { s ∈ Set.Icc 0 t | 0 ≤ x s }; have hSb : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
  set s₀ : ℝ := sSup S
  have hs₀ : s₀ ∈ S := (isClosed_Icc.inter (isClosed_Ici.preimage hx_cont)).csSup_mem
    ⟨0, ⟨le_rfl, ht.1⟩, hx0⟩ hSb
  have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀.1.2 fun heq ↦ by linarith [hs₀.2, heq ▸ hlt]
  have hs₀_eq : x s₀ = 0 := by
    rcases eq_or_lt_of_le hs₀.2 with h0 | hpos; · exact h0.symm
    exfalso; obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.mp (hx_cont.continuousAt (x := s₀))
      (x s₀ / 2) (half_pos hpos)
    set s₁ := min t (s₀ + δ / 2); have hs₁_ge : s₀ ≤ s₁ := le_min hs₀_lt.le (by linarith)
    have hs₁ : s₁ ∈ S := ⟨⟨hs₀.1.1.trans hs₁_ge, min_le_left _ _⟩, by
      have h := hb (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs₁_ge)]
                       linarith [min_le_right t (s₀ + δ / 2)])
      rw [Real.dist_eq] at h; linarith [abs_lt.mp h]⟩
    exact absurd (le_csSup hSb hs₁) (not_le_of_gt (lt_min hs₀_lt (by linarith)))
  have hmono : MonotoneOn x (Set.Icc s₀ t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s₀ t) hx_cont.continuousOn ?_
      fun _ _ ↦ le_rfl
    intro s hs; rw [interior_Icc] at hs
    have hxs : x s < 0 := by
      by_contra hge; push Not at hge
      exact absurd (le_csSup hSb ⟨⟨hs₀.1.1.trans hs.1.le, hs.2.le⟩, hge⟩) (not_le_of_gt hs.1)
    have hsI : s ∈ Set.Ioo 0 T := ⟨hs₀.1.1.trans_lt hs.1, hs.2.trans_le ht.2⟩
    have hd := (hx_deriv s (Set.Ioo_subset_Icc_self hsI)).hasDerivAt (Icc_mem_nhds hsI.1 hsI.2)
    rw [hv (x s) hxs.le] at hd; exact hd.hasDerivWithinAt
  linarith [hs₀_eq, hmono ⟨le_rfl, hs₀_lt.le⟩ ⟨hs₀_lt.le, le_rfl⟩ hs₀_lt.le]

private lemma cond8_11_ode_traj {lam T x₀ : ℝ} (hT : 0 < T) (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1)
    {f : ℝ → ℝ} (hf : f ∈ generatorDomain) :
    let v : ℝ → ℝ := fun y ↦ let c := max 0 (min 1 y)
      lam * c * (Real.exp (deriv f c) - Real.exp (-deriv f c))
    ∃ x : ℝ → ℝ, Continuous x ∧ x 0 = x₀ ∧ (∀ t ∈ Set.Icc 0 T, x t ∈ Set.Icc (0 : ℝ) 1) ∧
      ContDiffOn ℝ 1 x (Set.Icc 0 T) ∧ Continuous (fun s ↦ v (x s)) ∧
      ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x (v (x t)) (Set.Icc 0 T) t := by
  let c : ℝ → ℝ := fun y ↦ max 0 (min 1 y)
  let v : ℝ → ℝ := fun y ↦ lam * c y * (Real.exp (deriv f (c y)) - Real.exp (-deriv f (c y)))
  have hcc : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  have hcm : ∀ y, c y ∈ Set.Icc (0 : ℝ) 1 :=
    fun _ ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hce : ∀ y ∈ Set.Icc (0 : ℝ) 1, c y = y := fun y hy ↦ by
    dsimp [c]; rw [min_eq_right hy.2, max_eq_right hy.1]
  have hf_der := hf.1.continuous_deriv le_rfl
  have hv_cont : Continuous v := (continuous_const.mul hcc).mul
    ((Real.continuous_exp.comp (hf_der.comp hcc)).sub
      (Real.continuous_exp.comp (hf_der.comp hcc).neg))
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hv_cont.continuousOn (s := Set.Icc 0 1))
  set L : ℝ := max K 0; have hL : 0 ≤ L := le_max_right _ _
  obtain ⟨x, hx_cont, hx0_eq, _, hx_deriv⟩ :=
    ODE.exists_eq_forall_mem_Icc_hasDerivWithinAt_of_continuousOn (f := fun _ y ↦ v y)
      (tmin := 0) (tmax := T) (t₀ := 0) (x₀ := x₀) (a := L * T) (L := L)
      ⟨le_rfl, hT.le⟩ (mul_nonneg hL hT.le) hL (by simp [hT.le])
      (hv_cont.comp continuous_snd).continuousOn fun _ _ y _ ↦ by
        rw [show v y = v (c y) by dsimp [v]; rw [hce (c y) (hcm y)], Real.norm_eq_abs]
        exact (hK _ (hcm y)).trans (le_max_left _ _)
  have hx_mem : ∀ t ∈ Set.Icc 0 T, x t ∈ Set.Icc (0 : ℝ) 1 := fun t ht ↦
    ⟨ode_mem_Ici_of_vanish_le hx_cont hx_deriv (hx0_eq ▸ hx₀.1) (fun y hy ↦ by
      have h0 : c y = 0 := max_eq_left (min_le_of_right_le hy)
      dsimp [v]; rw [h0]; ring) t ht,
      by have hge := ode_mem_Ici_of_vanish_le (x := fun s ↦ 1 - x s) (v := fun y ↦ -v (1 - y))
           (continuous_const.sub hx_cont) (fun s hs ↦ by
             simpa [sub_sub_cancel] using (hx_deriv s hs).const_sub (1 : ℝ))
           (by linarith [hx0_eq, hx₀.2]) (fun y hy ↦ by
             have h1 : c (1 - y) = 1 := by dsimp [c]; rw [min_eq_left (by linarith)]; norm_num
             dsimp [v]; rw [h1, hf.2, neg_zero, Real.exp_zero, sub_self, mul_zero, neg_zero]) t ht
         linarith⟩
  exact ⟨x, hx_cont, hx0_eq, hx_mem, (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hT)).mpr
    ⟨fun s hs ↦ (hx_deriv s hs).differentiableWithinAt, (hv_cont.comp hx_cont).continuousOn.congr
      fun s hs ↦ (hx_deriv s hs).derivWithin (uniqueDiffOn_Icc hT s hs)⟩, hv_cont.comp hx_cont,
    hx_deriv⟩

/-- **Feng--Kurtz Condition 8.11**: optimal-control trajectory achieving equality in
`H = sup (A - L)`. -/
theorem cond8_11 {lam T : ℝ} (hlam : 0 < lam) (hT : 0 < T) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1) {f : ℝ → ℝ} (hf : f ∈ generatorDomain) :
    ∃ (x : ℝ → ℝ) (Λ : Measure (ℝ × ℝ)),
      SatisfiesRelaxedControlEq T generatorDomain x Λ ∧ x 0 = x₀ ∧
      (∀ t ∈ Set.Icc 0 T,
        ∫⁻ p in Set.univ ×ˢ Set.Icc 0 t,
          (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set ℝ)).indicator (fun _ ↦ (1 : ℝ≥0∞))
            (x p.2, p.1) ∂Λ = ENNReal.ofReal t) ∧
      ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T →
        (∀ᵐ p ∂Λ.restrict (Set.univ ×ˢ Set.Ioc t₁ t₂), lagrangian lam (x p.2) p.1 ≠ ∞) ∧
        IntegrableOn (fun p : ℝ × ℝ ↦ relaxedControlOp f (x p.2) p.1 -
          (lagrangian lam (x p.2) p.1).toReal) (Set.univ ×ˢ Set.Ioc t₁ t₂) Λ ∧
        ∫ s in t₁..t₂, limitingOp lam f (x s) ≤
          ∫ p in Set.univ ×ˢ Set.Ioc t₁ t₂, (relaxedControlOp f (x p.2) p.1 -
            (lagrangian lam (x p.2) p.1).toReal) ∂Λ := by
  obtain ⟨x, hx_cont, hx0_eq, hx_mem, hx_c1, hu_cont, hx_deriv⟩ := cond8_11_ode_traj hT hx₀ hf
  let u : ℝ → ℝ := fun s ↦ lam * max 0 (min 1 (x s)) *
    (Real.exp (deriv f (max 0 (min 1 (x s)))) - Real.exp (-deriv f (max 0 (min 1 (x s)))))
  let φ : ℝ → ℝ × ℝ := fun s ↦ (u s, s)
  have hφ_cont : Continuous φ := hu_cont.prodMk continuous_id
  let Λ : Measure (ℝ × ℝ) := (volume.restrict (Set.Ioc 0 T)).map φ
  have hIoc_eq : ∀ {t : ℝ}, t ≤ T → Set.Icc 0 t ∩ Set.Ioc 0 T = Set.Ioc 0 t := fun ht ↦ by
    ext s; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.1, h1.2⟩, fun h ↦ ⟨⟨h.1.le, h.2⟩, ⟨h.1, h.2.trans ht⟩⟩⟩
  have hrc : IsRelaxedControl T Λ := ⟨by
      rw [Measure.map_apply hφ_cont.measurable (MeasurableSet.univ.prod measurableSet_Icc).compl,
        show φ ⁻¹' ((Set.univ : Set ℝ) ×ˢ Set.Icc 0 T)ᶜ = (Set.Icc 0 T)ᶜ by ext s; simp [φ],
        Measure.restrict_apply measurableSet_Icc.compl,
        show (Set.Icc (0 : ℝ) T)ᶜ ∩ Set.Ioc 0 T = ∅ from
          Set.eq_empty_iff_forall_notMem.mpr fun s hs ↦ hs.1 ⟨hs.2.1.le, hs.2.2⟩, measure_empty],
    fun t ht ↦ by
      rw [Measure.map_apply hφ_cont.measurable (MeasurableSet.univ.prod measurableSet_Icc),
        show φ ⁻¹' ((Set.univ : Set ℝ) ×ˢ Set.Icc 0 t) = Set.Icc 0 t by ext s; simp [φ],
        Measure.restrict_apply measurableSet_Icc, hIoc_eq ht.2, Real.volume_Ioc, sub_zero]⟩
  have hsat : SatisfiesRelaxedControlEq T generatorDomain x Λ := by
    refine ⟨hrc, hx_mem, fun h hh t ht ↦ ?_⟩
    have hpre : φ ⁻¹' ((Set.univ : Set ℝ) ×ˢ Set.Icc 0 t) = Set.Icc 0 t := by ext s; simp [φ]
    have hco : Continuous (fun p : ℝ × ℝ ↦ relaxedControlOp h (x p.2) p.1) :=
      ((hh.1.continuous_deriv le_rfl).comp (hx_cont.comp continuous_snd)).mul continuous_fst
    refine ⟨?_, ?_⟩
    · rw [IntegrableOn, Measure.restrict_map hφ_cont.measurable
          (MeasurableSet.univ.prod measurableSet_Icc),
        integrable_map_measure hco.abs.aestronglyMeasurable hφ_cont.measurable.aemeasurable,
        hpre, Measure.restrict_restrict measurableSet_Icc]
      exact (hco.abs.comp hφ_cont).continuousOn.integrableOn_Icc.mono_set Set.inter_subset_left
    · rw [MeasureTheory.setIntegral_map (MeasurableSet.univ.prod measurableSet_Icc)
          hco.aestronglyMeasurable hφ_cont.measurable.aemeasurable, hpre,
        Measure.restrict_restrict measurableSet_Icc, hIoc_eq ht.2,
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      have hc1 : ContDiffOn ℝ 1 (h ∘ x) (uIcc 0 t) := by
        rw [uIcc_of_le ht.1]
        exact hh.1.comp_contDiffOn (hx_c1.mono (Set.Icc_subset_Icc_right ht.2))
      change (h ∘ x) t - (h ∘ x) 0 = _
      rw [← hc1.absolutelyContinuousOnInterval.integral_deriv_eq_sub,
        intervalIntegral.integral_of_le ht.1, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hd_x : HasDerivAt x (u s) s := by
        simpa [u] using (hx_deriv s (Set.Ioo_subset_Icc_self
          ⟨hs.1, hs.2.trans_le ht.2⟩)).hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
      dsimp only [φ]; rw [relaxedControlOp_apply,
        ((hh.1.differentiable one_ne_zero (x s)).hasDerivAt.comp s hd_x).deriv]
  refine ⟨x, Λ, hsat, hx0_eq, fun t ht ↦ ?_, fun t₁ t₂ ht₁ ht₁₂ ht₂ ↦ ?_⟩
  · rw [setLIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc) fun p hp ↦
      Set.indicator_of_mem (Set.mk_mem_prod (hx_mem p.2 ⟨hp.2.1, hp.2.2.trans ht.2⟩) trivial) _]
    simp [hrc.2 t ht]
  · have hmeasL : Measurable (fun p : ℝ × ℝ ↦ lagrangian lam (x p.2) p.1) :=
      (lowerSemicontinuous_lagrangian lam).measurable.comp
        ((hx_cont.comp continuous_snd).measurable.prodMk measurable_fst)
    have hΛ_res : Λ.restrict (Set.univ ×ˢ Set.Ioc t₁ t₂) =
        (volume.restrict (Set.Ioc t₁ t₂)).map φ := by
      rw [Measure.restrict_map hφ_cont.measurable (MeasurableSet.univ.prod measurableSet_Ioc),
        show φ ⁻¹' ((Set.univ : Set ℝ) ×ˢ Set.Ioc t₁ t₂) = Set.Ioc t₁ t₂ by ext s; simp [φ],
        Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc ht₁ ht₂)]
    have hd_within : ∀ y ∈ Set.Icc (0 : ℝ) 1,
        derivWithin f (Set.Icc 0 1) y = deriv f y := fun y hy ↦
      (hf.1.differentiable one_ne_zero y).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one y hy)
    have hpt : ∀ s ∈ Set.Icc 0 T, lagrangian lam (x s) (u s) ≠ ∞ ∧
        relaxedControlOp f (x s) (u s) - (lagrangian lam (x s) (u s)).toReal =
          limitingOp lam f (x s) ∧
        limitingOp lam f (x s) = hamiltonian lam (x s) (deriv f (x s)) := fun s hs ↦ by
      have hce : max 0 (min 1 (x s)) = x s := by
        rw [min_eq_right (hx_mem s hs).2, max_eq_right (hx_mem s hs).1]
      have hus : u s = lam * x s * (Real.exp (deriv f (x s)) - Real.exp (-deriv f (x s))) := by
        dsimp [u]; rw [hce]
      have hlim_eq : limitingOp lam f (x s) = hamiltonian lam (x s) (deriv f (x s)) := by
        rw [limitingOp_apply, hd_within (x s) (hx_mem s hs)]
      rcases eq_or_lt_of_le (hx_mem s hs).1 with h0 | hpos
      · have hus0 : u s = 0 := by rw [hus, ← h0]; ring
        rw [← h0, hus0, lagrangian_zero_zero, ENNReal.toReal_zero, relaxedControlOp_apply]
        simp [limitingOp_apply, hamiltonian_zero_left]
      · rw [lagrangian_eq_ofReal_lagrangianReal hlam hpos,
          ENNReal.toReal_ofReal (lagrangianReal_nonneg hlam hpos _)]
        have heq := (fenchel_young_lagrangian_eq_iff hlam hpos (deriv f (x s)) (u s)).mpr hus
        exact ⟨ENNReal.ofReal_ne_top, by rw [relaxedControlOp_apply, hlim_eq]; linarith, hlim_eq⟩
    have hf_der := hf.1.continuous_deriv le_rfl
    have hL_meas : Measurable (fun p : ℝ × ℝ ↦ relaxedControlOp f (x p.2) p.1 -
        (lagrangian lam (x p.2) p.1).toReal) :=
      ((hf_der.comp (hx_cont.comp continuous_snd)).mul continuous_fst).measurable.sub
        hmeasL.ennreal_toReal
    have hlim_cont : Continuous (fun s ↦ hamiltonian lam (x s) (deriv f (x s))) := by
      rw [show (fun s ↦ hamiltonian lam (x s) (deriv f (x s))) = fun s ↦
        lam * x s * (Real.exp (deriv f (x s)) + Real.exp (-deriv f (x s)) - 2) by
        ext s; rw [hamiltonian_def]]; fun_prop
    refine ⟨?_, ?_, ?_⟩
    · change ∀ᵐ p : ℝ × ℝ ∂Λ.restrict (Set.univ ×ˢ Set.Ioc t₁ t₂),
        (fun q : ℝ × ℝ ↦ lagrangian lam (x q.2) q.1) p ∈ ({∞}ᶜ : Set ℝ≥0∞)
      rw [hΛ_res, MeasureTheory.ae_map_iff hφ_cont.measurable.aemeasurable
        ((measurableSet_singleton ∞).compl.preimage hmeasL)]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact (hpt s ⟨ht₁.trans hs.1.le, hs.2.trans ht₂⟩).1
    · rw [IntegrableOn, hΛ_res, integrable_map_measure hL_meas.aestronglyMeasurable
          hφ_cont.measurable.aemeasurable]
      exact (hlim_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun
        (fun s hs ↦ by
          have hp := hpt s ⟨ht₁.trans hs.1.le, hs.2.trans ht₂⟩
          exact (hp.2.1.trans hp.2.2).symm) measurableSet_Ioc
    · rw [hΛ_res, MeasureTheory.integral_map hφ_cont.measurable.aemeasurable
        hL_meas.aestronglyMeasurable, intervalIntegral.integral_of_le ht₁₂]
      exact le_of_eq (setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
        (hpt s ⟨ht₁.trans hs.1.le, hs.2.trans ht₂⟩).2.1.symm)

end NisioAndAppendix2

end Papers.arxiv_2212_01975

end
