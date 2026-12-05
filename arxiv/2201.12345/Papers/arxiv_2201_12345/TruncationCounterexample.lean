/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jemal Rogava, Mikheil Tsiklauri, Zurab
   Vashakidze, "On stability and convergence of a three-layer semi-discrete scheme for an
   abstract analogue of the Ball integro-differential equation", arXiv:2201.12345 (v1),
   https://arxiv.org/abs/2201.12345, DOI: https://doi.org/10.1016/j.jmaa.2022.126664. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_12345.TruncationError

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.IteratedDeriv.Within

/-!
# Infinite-Dimensional `ℓ²(ℕ, ℝ)` Counterexamples Under Mere `ψ₂ ∈ C²([0, ∞))`

Genuine infinite-dimensional $\ell^2(\mathbb{N}, \mathbb{R})$ Ball-beam counterexamples with
unbounded coercive self-adjoint operators $A = \mathrm{diag}(n+1)$ and
$B = \mathrm{diag}((n+1)^2)$ and $\psi_2 = \mathtt{lacunaryPsi2} \in C^2([0, \infty))$ for
Rogava, Tsiklauri, and Vashakidze (`arXiv:2201.12345v1`,
`Rogava_Tsiklauri_Vashakidze_-_Article_Ball_Eq._2022-Updt.tex`).

## Main declarations

* `lacunaryBeamTrajectory`, `lacunaryBeamTrajectory_def`, `lacunaryBeamTrajectory_mem_domain_B`:
  smooth ground-mode trajectory $u(t) = \sqrt{1 + t}\,e_0$ with $\|A^{1/2} u(t)\|^2 = 1 + t$ on
  $[0, 1]$.
* `lacunaryBeamForcing`, `lacunaryBeamForcing_def`: exact continuous forcing making
  `lacunaryBeamTrajectory` solve the Cauchy problem.
* `isBallCauchySolution_lacunaryBeam`: full continuous regularity and Cauchy-solution witness.
* `exists_isBallDiscreteSolution_lacunaryBeam`: existence of exact discrete solutions with Taylor
  starting step for every $n > 1$.
* `not_truncation_residual_order_two_of_contDiffOn_two`: disproof of the uniform $O(\tau^2)$
  truncation-residual bound under mere $\psi_2 \in C^2([0, \infty))$.
* `not_convergence_order_two_of_contDiffOn_two`: full PDE-level disproof of the headline
  $O(\tau^2)$ convergence estimate under mere $\psi_2 \in C^2([0, \infty))$.

## Source correspondence

* Section 1 (`E1.1`, `E1.2`, `eq1`) & Section 6 (`eq1_1`, `eq_R`, `theorem6.1`, `Th`):
  `isBallCauchySolution_lacunaryBeam`, `exists_isBallDiscreteSolution_lacunaryBeam`,
  `not_truncation_residual_order_two_of_contDiffOn_two`,
  `not_convergence_order_two_of_contDiffOn_two`.

## Formalization Notes

* **Erratum 4 (`theorem6.1`, `eq_R`, `Th`):** Section 1 assumes only
  $\psi_1, \psi_2, \psi_3 \in C^2([0, \infty))$ with $\psi_2$ nonnegative and increasing, and
  Theorem 6.1 claims $\|r_\tau(t_k)\| \le c\tau^2$ (`eq_R`) and $O(\tau^2)$ convergence (`Th`)
  without requiring $\psi_2''$ to be locally Lipschitz. Both `eq_R` and `Th` fail at rate
  $\Omega(\tau^{3/2})$ on $\ell^2(\mathbb{N}, \mathbb{R})$ under standard Lean axioms, as proved
  by `not_truncation_residual_order_two_of_contDiffOn_two` and
  `not_convergence_order_two_of_contDiffOn_two`.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_12345

open Filter LinearPMap MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace LinearPMap NNReal ENNReal

section LacunaryCounterexample

private abbrev H₀ := lp (fun _ : ℕ ↦ ℝ) 2
private noncomputable def e₀ : H₀ := lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1

/-- Smooth ground-mode trajectory $u(t) = \sqrt{1 + t}\, e_0$ in $\ell^2(\mathbb{N}, \mathbb{R})$
with squared fractional energy $\|A^{1/2} u(t)\|^2 = 1 + t$ on $[0, 1]$. -/
def lacunaryBeamTrajectory (t : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  Real.sqrt (1 + t) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1

/-- Explicit unfolding of `lacunaryBeamTrajectory`. -/
theorem lacunaryBeamTrajectory_def (t : ℝ) :
    lacunaryBeamTrajectory t = Real.sqrt (1 + t) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1 := by rfl

/-- Domain membership `lacunaryBeamTrajectory t ∈ natSqShiftDiag.domain` for every
$t \in \mathbb{R}$. -/
theorem lacunaryBeamTrajectory_mem_domain_B (t : ℝ) :
    lacunaryBeamTrajectory t ∈ natSqShiftDiag.domain := by
  rw [lacunaryBeamTrajectory_def]
  exact natSqShiftDiag.domain.smul_mem _ (single_mem_natSqShiftDiag_domain 0)

/-- Exact continuous forcing on $\ell^2(\mathbb{N}, \mathbb{R})$ making `lacunaryBeamTrajectory`
solve the Ball Cauchy problem with $\psi_2 = \mathtt{lacunaryPsi2}$, $A = \mathrm{diag}(n+1)$,
$B = \mathrm{diag}((n+1)^2)$, $C = I$, $N = 0$, $M = 0$, $\psi_1 = \psi_3 = 0$, $a_1 = a_2 = 1$. -/
def lacunaryBeamForcing (t : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  (-(4 * (1 + t) * Real.sqrt (1 + t))⁻¹ + (2 * Real.sqrt (1 + t))⁻¹ +
    (2 + deriv lacunaryPsi2 (1 + t)) * Real.sqrt (1 + t)) •
    lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1

/-- Explicit unfolding of `lacunaryBeamForcing`. -/
theorem lacunaryBeamForcing_def (t : ℝ) :
    lacunaryBeamForcing t =
      (-(4 * (1 + t) * Real.sqrt (1 + t))⁻¹ + (2 * Real.sqrt (1 + t))⁻¹ +
        (2 + deriv lacunaryPsi2 (1 + t)) * Real.sqrt (1 + t)) •
        lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1 := by rfl

private lemma norm_e₀ : ‖e₀‖ = 1 := by simp [e₀, lp.norm_single]
private lemma inner_e₀_smul (c : ℝ) : ⟪e₀, c • e₀⟫_ℝ = c := by
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_e₀, one_pow, mul_one]
private lemma e₀_mem_B : e₀ ∈ natSqShiftDiag.domain := single_mem_natSqShiftDiag_domain 0
private lemma e₀_mem_A : e₀ ∈ natLinShiftDiag.domain :=
  natSqShiftDiag_domain_lt_natLinShiftDiag_domain.le e₀_mem_B
private lemma smul_e₀_mem_B (c : ℝ) : c • e₀ ∈ natSqShiftDiag.domain :=
  natSqShiftDiag.domain.smul_mem c e₀_mem_B
private lemma smul_e₀_mem_A (c : ℝ) : c • e₀ ∈ natLinShiftDiag.domain :=
  natSqShiftDiag_domain_lt_natLinShiftDiag_domain.le (smul_e₀_mem_B c)
private lemma B_e₀ : natSqShiftDiag ⟨e₀, e₀_mem_B⟩ = e₀ := by
  simpa [e₀] using natSqShiftDiag_single 0
private lemma A_e₀ : natLinShiftDiag ⟨e₀, e₀_mem_A⟩ = e₀ := by
  ext n; rw [natLinShiftDiag_apply]; by_cases hn : n = 0 <;> simp [e₀, lp.single_apply, hn]
private lemma B_smul_e₀ (c : ℝ) {h : c • e₀ ∈ natSqShiftDiag.domain} :
    natSqShiftDiag ⟨c • e₀, h⟩ = c • e₀ := by
  have hsub : (⟨c • e₀, h⟩ : natSqShiftDiag.domain) = c • ⟨e₀, e₀_mem_B⟩ := Subtype.ext rfl
  rw [hsub, natSqShiftDiag.map_smul, B_e₀]
private lemma A_smul_e₀ (c : ℝ) {h : c • e₀ ∈ natLinShiftDiag.domain} :
    natLinShiftDiag ⟨c • e₀, h⟩ = c • e₀ := by
  have hsub : (⟨c • e₀, h⟩ : natLinShiftDiag.domain) = c • ⟨e₀, e₀_mem_A⟩ := Subtype.ext rfl
  rw [hsub, natLinShiftDiag.map_smul, A_e₀]
private lemma inner_e₀_B (w : natSqShiftDiag.domain) :
    ⟪e₀, natSqShiftDiag w⟫_ℝ = ⟪e₀, (w : H₀)⟫_ℝ := by
  rw [← isSelfAdjoint_natSqShiftDiag.isFormalAdjoint ⟨e₀, e₀_mem_B⟩ w, B_e₀]
private lemma inner_e₀_A (w : natLinShiftDiag.domain) :
    ⟪e₀, natLinShiftDiag w⟫_ℝ = ⟪e₀, (w : H₀)⟫_ℝ := by
  rw [← isSelfAdjoint_natLinShiftDiag.isFormalAdjoint ⟨e₀, e₀_mem_A⟩ w, A_e₀]
private lemma norm_sq_Ahalf_eq_sq {v : H₀} {c : ℝ} (hv : v = c • e₀)
    {h : v ∈ (natLinShiftDiag.posRpow (1 / 2)).domain} :
    ‖natLinShiftDiag.posRpow (1 / 2) ⟨v, h⟩‖ ^ 2 = c ^ 2 := by
  have heq : (⟨v, h⟩ : (natLinShiftDiag.posRpow (1 / 2)).domain) =
      ⟨c • e₀, natLinShiftDiag.domain_le_posRpow_half isSelfAdjoint_natLinShiftDiag zero_lt_one
        hasLowerBound_natLinShiftDiag (smul_e₀_mem_A c)⟩ := Subtype.ext hv
  rw [heq, natLinShiftDiag.norm_sq_posRpow_half isSelfAdjoint_natLinShiftDiag zero_lt_one
    hasLowerBound_natLinShiftDiag ⟨c • e₀, smul_e₀_mem_A c⟩, A_smul_e₀ c, real_inner_smul_left,
    inner_e₀_smul, sq]

private lemma exists_lip_iteratedDerivWithin {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {t_bar : ℝ} (ht_bar : 0 < t_bar) {m : ℕ}
    (hf : ContDiffOn ℝ (m + 1 : ℕ) f (Icc 0 t_bar)) :
    ∃ L : ℝ≥0, LipschitzOnWith L (iteratedDerivWithin m f (Icc 0 t_bar)) (Icc 0 t_bar) := by
  have hud := uniqueDiffOn_Icc ht_bar
  obtain ⟨s₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht_bar.le)
    (hf.continuousOn_iteratedDerivWithin (m := m + 1) le_rfl hud).norm
  refine ⟨⟨‖iteratedDerivWithin (m + 1) f (Icc 0 t_bar) s₀‖, norm_nonneg _⟩,
    (convex_Icc (0 : ℝ) t_bar).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := iteratedDerivWithin (m + 1) f (Icc 0 t_bar)) (fun s hs ↦ ?_)
      (fun s hs ↦ by exact_mod_cast hmax hs)⟩
  have hd := (hf.differentiableOn_iteratedDerivWithin (m := m) (by norm_cast; omega) hud s
    hs).hasDerivWithinAt
  rwa [← iteratedDerivWithin_succ] at hd

private lemma exists_lip_of_contDiffOn_one {R : ℝ} (hR : 0 < R) {η : ℝ → ℝ}
    (hη : ContDiffOn ℝ 1 η (Icc 0 R)) :
    ∃ L ≥ 0, ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R, |η x - η y| ≤ L * |x - y| := by
  obtain ⟨s₁, _, hmax₁⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hR.le)
    (continuous_abs.comp_continuousOn (hη.continuousOn_derivWithin (uniqueDiffOn_Icc hR) le_rfl))
  refine ⟨|derivWithin η (Icc 0 R) s₁|, abs_nonneg _, fun x hx y hy ↦ ?_⟩
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (0 : ℝ) R).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hη.differentiableOn one_ne_zero s hs).hasDerivWithinAt)
      (fun s hs ↦ by rw [Real.norm_eq_abs]; exact hmax₁ hs) hy hx

private lemma beam_profile_derivs :
    ContDiffOn ℝ 4 lacunaryBeamTrajectory (Icc 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1,
      derivWithin lacunaryBeamTrajectory (Icc 0 1) t = (2 * Real.sqrt (1 + t))⁻¹ • e₀) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, iteratedDerivWithin 2 lacunaryBeamTrajectory (Icc 0 1) t =
      (-(4 * (1 + t) * Real.sqrt (1 + t))⁻¹) • e₀) ∧
    (∀ t ∈ Icc (0 : ℝ) 1,
      ballEnergyTrajectory natLinShiftDiag 1 lacunaryBeamTrajectory t = 1 + t) := by
  let L : ℝ →L[ℝ] H₀ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e₀
  have hu_cd4 : ContDiffOn ℝ 4 lacunaryBeamTrajectory (Icc 0 1) :=
    L.contDiff.comp_contDiffOn ((contDiffOn_const.add contDiffOn_id).sqrt
      (fun t ht ↦ by dsimp; linarith [ht.1]))
  have hud := uniqueDiffOn_Icc (zero_lt_one' ℝ)
  have hd_g : ∀ t : ℝ, 0 < 1 + t →
      HasDerivAt (fun s ↦ Real.sqrt (1 + s)) ((2 * Real.sqrt (1 + t))⁻¹) t := fun t hpos ↦
    ((Real.hasDerivAt_sqrt hpos.ne').comp t ((hasDerivAt_id' t).const_add 1)).congr_deriv (by ring)
  have hd_u1 : ∀ t ∈ Icc (0 : ℝ) 1,
      derivWithin lacunaryBeamTrajectory (Icc 0 1) t = (2 * Real.sqrt (1 + t))⁻¹ • e₀ :=
    fun t ht ↦ ((L.hasFDerivAt.comp_hasDerivAt t
      (hd_g t (by linarith [ht.1]))).hasDerivWithinAt).derivWithin (hud t ht)
  have hd_u2 : ∀ t ∈ Icc (0 : ℝ) 1, iteratedDerivWithin 2 lacunaryBeamTrajectory (Icc 0 1) t =
      (-(4 * (1 + t) * Real.sqrt (1 + t))⁻¹) • e₀ := fun t ht ↦ by
    have hpos : 0 < 1 + t := by linarith [ht.1]
    have hr : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.mpr hpos
    have hd_g1 : HasDerivAt (fun s ↦ (2 * Real.sqrt (1 + s))⁻¹)
        (-(4 * (1 + t) * Real.sqrt (1 + t))⁻¹) t :=
      (((hd_g t hpos).const_mul 2).inv (by positivity)).congr_deriv (by
        have hsq : Real.sqrt (1 + t) ^ 2 = 1 + t := Real.sq_sqrt hpos.le
        field_simp [hr.ne', hpos.ne']; nlinarith)
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_congr hd_u1 (hd_u1 t ht)]
    exact ((L.hasFDerivAt.comp_hasDerivAt t hd_g1).hasDerivWithinAt).derivWithin (hud t ht)
  have hζ : ∀ t ∈ Icc (0 : ℝ) 1,
      ballEnergyTrajectory natLinShiftDiag 1 lacunaryBeamTrajectory t = 1 + t := fun t ht ↦ by
    rw [ballEnergyTrajectory_apply_of_mem ht (natLinShiftDiag.domain_le_posRpow_half
        isSelfAdjoint_natLinShiftDiag zero_lt_one hasLowerBound_natLinShiftDiag
        (smul_e₀_mem_A (Real.sqrt (1 + t)))),
      norm_sq_Ahalf_eq_sq (lacunaryBeamTrajectory_def t), Real.sq_sqrt (by linarith [ht.1])]
  exact ⟨hu_cd4, hd_u1, hd_u2, hζ⟩

/-- `lacunaryBeamTrajectory` is a smooth Cauchy solution on $\ell^2(\mathbb{N}, \mathbb{R})$ with
continuous forcing `lacunaryBeamForcing`, Lipschitz third derivative, and Lipschitz $B u''$. -/
theorem isBallCauchySolution_lacunaryBeam :
    let C : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ.[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := LinearMap.id.toPMap ⊤
    let φ₀ := lacunaryBeamTrajectory 0
    let φ₁ := derivWithin lacunaryBeamTrajectory (Icc 0 1) 0
    IsBallCauchySolution natLinShiftDiag natSqShiftDiag C 0 0 0 lacunaryPsi2 0 1 1 1 φ₀ φ₁
        lacunaryBeamForcing lacunaryBeamTrajectory ∧
      ContinuousOn lacunaryBeamForcing (Icc 0 1) ∧
      ContDiffOn ℝ 3 lacunaryBeamTrajectory (Icc 0 1) ∧
      (∃ L_u3 : ℝ≥0, LipschitzOnWith L_u3
        (iteratedDerivWithin 3 lacunaryBeamTrajectory (Icc 0 1)) (Icc 0 1)) ∧
      ∃ (hu''B : ∀ t ∈ Icc 0 1,
          iteratedDerivWithin 2 lacunaryBeamTrajectory (Icc 0 1) t ∈ natSqShiftDiag.domain)
        (L_Bu2 : ℝ≥0),
        LipschitzOnWith L_Bu2 (fun t ↦ if ht : t ∈ Icc 0 1 then
          natSqShiftDiag ⟨iteratedDerivWithin 2 lacunaryBeamTrajectory (Icc 0 1) t, hu''B t ht⟩
          else 0) (Icc 0 1) := by
  intro C φ₀ φ₁; obtain ⟨hu_cd4, hd_u1, hd_u2, _⟩ := beam_profile_derivs
  have hu_cd3 : ContDiffOn ℝ 3 lacunaryBeamTrajectory (Icc 0 1) := hu_cd4.of_le (by norm_num)
  have hud := uniqueDiffOn_Icc (zero_lt_one' ℝ)
  have huB : ∀ t ∈ Icc 0 1, lacunaryBeamTrajectory t ∈ natSqShiftDiag.domain :=
    fun _ _ ↦ smul_e₀_mem_B _
  have hu'B : ∀ t ∈ Icc 0 1, derivWithin lacunaryBeamTrajectory (Icc 0 1) t ∈
      natSqShiftDiag.domain := fun t ht ↦ by rw [hd_u1 t ht]; exact smul_e₀_mem_B _
  have hu''B : ∀ t ∈ Icc 0 1, iteratedDerivWithin 2 lacunaryBeamTrajectory (Icc 0 1) t ∈
      natSqShiftDiag.domain := fun t ht ↦ by rw [hd_u2 t ht]; exact smul_e₀_mem_B _
  have hB_eq_id : ∀ {v : H₀} {c : ℝ} (hv : v = c • e₀) (h : v ∈ natSqShiftDiag.domain),
      natSqShiftDiag ⟨v, h⟩ = v := fun {v c} hv h ↦ by
    have heq : (⟨v, h⟩ : natSqShiftDiag.domain) = ⟨c • e₀, smul_e₀_mem_B c⟩ := Subtype.ext hv
    rw [heq, B_smul_e₀, ← hv]
  have hsol : IsBallCauchySolution natLinShiftDiag natSqShiftDiag C 0 0 0 lacunaryPsi2 0 1 1 1
      φ₀ φ₁ lacunaryBeamForcing lacunaryBeamTrajectory := by
    refine IsBallCauchySolution.of_mem_domain_B
      natSqShiftDiag_domain_lt_natLinShiftDiag_domain.le le_top isSelfAdjoint_natLinShiftDiag
      zero_lt_one hasLowerBound_natLinShiftDiag (hu_cd3.of_le (by norm_num)) huB hu'B
      (hu_cd3.continuousOn.congr (fun t ht ↦ by
        simp only [ht, ↓reduceDIte]; exact hB_eq_id (lacunaryBeamTrajectory_def t) _))
      ((hu_cd3.continuousOn_derivWithin hud (by norm_num)).congr (fun t ht ↦ by
        simp only [ht, ↓reduceDIte]; exact hB_eq_id (hd_u1 t ht) _)) rfl rfl ?_
    intro ζ t ht
    have hζ_on : EqOn (lacunaryPsi2 ∘ ζ) (fun s ↦ lacunaryPsi2 (1 + s)) (Icc 0 1) := fun s hs ↦ by
      simp only [Function.comp_apply, ζ, hs, ↓reduceDIte]
      rw [norm_sq_Ahalf_eq_sq (lacunaryBeamTrajectory_def s), Real.sq_sqrt (by linarith [hs.1])]
    have hd_ψζ : derivWithin (lacunaryPsi2 ∘ ζ) (Icc 0 1) t = deriv lacunaryPsi2 (1 + t) := by
      rw [derivWithin_congr hζ_on (hζ_on ht)]
      exact (((contDiff_lacunaryPsi2.differentiable (by norm_num) (1 + t)).hasDerivAt.comp t
        ((hasDerivAt_id' t).const_add 1)).congr_deriv (mul_one _)).hasDerivWithinAt.derivWithin
        (hud t ht)
    have hA_u : natLinShiftDiag ⟨lacunaryBeamTrajectory t,
        natSqShiftDiag_domain_lt_natLinShiftDiag_domain.le (huB t ht)⟩ =
        Real.sqrt (1 + t) • e₀ := A_smul_e₀ _ (h := _)
    have hC_u : C ⟨lacunaryBeamTrajectory t,
        (le_top : natLinShiftDiag.domain ≤ C.domain)
          (natSqShiftDiag_domain_lt_natLinShiftDiag_domain.le (huB t ht))⟩ =
        Real.sqrt (1 + t) • e₀ := rfl
    rw [hB_eq_id (hd_u1 t ht) _, hB_eq_id (lacunaryBeamTrajectory_def t) _, hd_u2 t ht,
      hd_u1 t ht, hd_ψζ, hA_u, hC_u, lacunaryBeamForcing_def]
    simp only [Pi.zero_apply, zero_smul, _root_.zero_apply, add_zero]
    rw [lacunaryBeamTrajectory_def]; dsimp only [e₀]; module
  have hcont_f : ContinuousOn lacunaryBeamForcing (Icc 0 1) := by
    have hc_sqrt : ContinuousOn (fun t : ℝ ↦ Real.sqrt (1 + t)) (Icc 0 1) :=
      (continuousOn_const.add continuousOn_id).sqrt
    have hc_inv1 : ContinuousOn (fun t : ℝ ↦ (2 * Real.sqrt (1 + t))⁻¹) (Icc 0 1) :=
      (continuousOn_const.mul hc_sqrt).inv₀ (fun t ht ↦
        (mul_pos two_pos (Real.sqrt_pos.mpr (by linarith [ht.1]))).ne')
    have hc_inv2 : ContinuousOn (fun t : ℝ ↦ -(4 * (1 + t) * Real.sqrt (1 + t))⁻¹) (Icc 0 1) :=
      (((continuousOn_const.mul (continuousOn_const.add continuousOn_id)).mul hc_sqrt).inv₀
        (fun t ht ↦ by
          change 4 * (1 + t) * Real.sqrt (1 + t) ≠ 0
          exact (mul_pos (mul_pos (by norm_num) (by linarith [ht.1]))
            (Real.sqrt_pos.mpr (by linarith [ht.1]))).ne')).neg
    have hc_dψ : ContinuousOn (fun t : ℝ ↦ deriv lacunaryPsi2 (1 + t)) (Icc 0 1) :=
      ((contDiff_lacunaryPsi2.continuous_deriv one_le_two).comp
        (continuous_const.add continuous_id)).continuousOn
    exact ((hc_inv2.add hc_inv1).add ((continuousOn_const.add hc_dψ).mul hc_sqrt)).smul
      continuousOn_const
  obtain ⟨L_u3, hlip_u3⟩ := exists_lip_iteratedDerivWithin zero_lt_one (m := 3) hu_cd4
  obtain ⟨L₃, hlip_u2⟩ := exists_lip_iteratedDerivWithin zero_lt_one (m := 2) hu_cd3
  have hlip_Bu2 : LipschitzOnWith L₃ (fun t ↦ if ht : t ∈ Icc 0 1 then
      natSqShiftDiag ⟨iteratedDerivWithin 2 lacunaryBeamTrajectory (Icc 0 1) t, hu''B t ht⟩ else 0)
      (Icc 0 1) :=
    lipschitzOnWith_iff_dist_le_mul.mpr (fun x hx y hy ↦ by
      simp only [hx, hy, ↓reduceDIte, hB_eq_id (hd_u2 x hx) _, hB_eq_id (hd_u2 y hy) _]
      exact lipschitzOnWith_iff_dist_le_mul.mp hlip_u2 x hx y hy)
  exact ⟨hsol, hcont_f, hu_cd3, ⟨L_u3, hlip_u3⟩, hu''B, L₃, hlip_Bu2⟩

private lemma exists_scalar_step {τ : ℝ} (hτ : 0 < τ) (a rhs : ℝ) :
    ∃ x : ℝ, (2 + τ + τ ^ 2) * x +
      (τ / 2) * (lacunaryPsi2 (x ^ 2) - lacunaryPsi2 (a ^ 2)) * (x + a) = rhs := by
  let G : ℝ → ℝ := fun x ↦ (2 + τ + τ ^ 2) * x +
    (τ / 2) * (lacunaryPsi2 (x ^ 2) - lacunaryPsi2 (a ^ 2)) * (x + a)
  let R : ℝ := |a| + |rhs| + 1
  have hψ_ge : 0 ≤ lacunaryPsi2 (R ^ 2) - lacunaryPsi2 (a ^ 2) := by
    refine sub_nonneg.mpr (strictMono_lacunaryPsi2.monotone ?_)
    rw [← sq_abs a]
    exact pow_le_pow_left₀ (abs_nonneg a) (by dsimp [R]; linarith [abs_nonneg rhs]) 2
  have hG_cont : ContinuousOn G (Icc (-R) R) :=
    ((continuous_const.mul continuous_id).add
      ((continuous_const.mul ((contDiff_lacunaryPsi2.continuous.comp (continuous_id.pow 2)).sub
        continuous_const)).mul (continuous_id.add continuous_const))).continuousOn
  have ha_abs := abs_le.mp (le_rfl : |a| ≤ |a|)
  have hrhs_abs := abs_le.mp (le_rfl : |rhs| ≤ |rhs|)
  have h_lo : G (-R) ≤ rhs := by
    dsimp [G]; rw [neg_sq]
    have h1 : (τ / 2) * (lacunaryPsi2 (R ^ 2) - lacunaryPsi2 (a ^ 2)) * (-R + a) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) hψ_ge)
        (by dsimp [R]; linarith [ha_abs.2, abs_nonneg rhs])
    nlinarith [sq_nonneg τ, hrhs_abs.1, abs_nonneg a]
  have h_hi : rhs ≤ G R := by
    dsimp [G]
    have h2 : 0 ≤ (τ / 2) * (lacunaryPsi2 (R ^ 2) - lacunaryPsi2 (a ^ 2)) * (R + a) :=
      mul_nonneg (mul_nonneg (by positivity) hψ_ge)
        (by dsimp [R]; linarith [ha_abs.1, abs_nonneg rhs])
    nlinarith [sq_nonneg τ, hrhs_abs.2, abs_nonneg a]
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc
    (by dsimp [R]; linarith [abs_nonneg a, abs_nonneg rhs]) hG_cont ⟨h_lo, h_hi⟩
  exact ⟨x, hx⟩

/-- For every step count $n > 1$, the three-layer discrete scheme on
$\ell^2(\mathbb{N}, \mathbb{R})$ with $\psi_2 = \mathtt{lacunaryPsi2}$ and Taylor starting step
admits an exact discrete solution. -/
theorem exists_isBallDiscreteSolution_lacunaryBeam {n : ℕ} (hn : 1 < n) :
    let C : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ.[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := LinearMap.id.toPMap ⊤
    let τ := (1 : ℝ) / (n : ℝ)
    let φ₀ := lacunaryBeamTrajectory 0
    let φ₁ := derivWithin lacunaryBeamTrajectory (Icc 0 1) 0
    let φ₂ := iteratedDerivWithin 2 lacunaryBeamTrajectory (Icc 0 1) 0
    ∃ v : ℕ → lp (fun _ : ℕ ↦ ℝ) 2,
      v 0 = φ₀ ∧ v 1 = taylorStepOne τ φ₀ φ₁ φ₂ ∧
        IsBallDiscreteSolution natLinShiftDiag natSqShiftDiag C 0 0 0 lacunaryPsi2 0 1 1 τ n v
          (fun k ↦ lacunaryBeamForcing (gridPoint τ k)) := by
  intro C τ φ₀ φ₁ φ₂; have hτ_pos : 0 < τ := div_pos zero_lt_one (Nat.cast_pos.mpr (by omega))
  obtain ⟨_, hd_u1, hd_u2, _⟩ := beam_profile_derivs
  let fs : ℝ → ℝ := fun t ↦ -(4 * (1 + t) * Real.sqrt (1 + t))⁻¹ + (2 * Real.sqrt (1 + t))⁻¹ +
    (2 + deriv lacunaryPsi2 (1 + t)) * Real.sqrt (1 + t)
  let rhsFn : ℝ → ℝ → ℕ → ℝ := fun a b k ↦
    2 * τ ^ 2 * fs (gridPoint τ k) + (4 - 2 * τ ^ 2) * b + (-2 + τ - τ ^ 2) * a
  let stepNext : ℝ → ℝ → ℕ → ℝ := fun a b k ↦
    Classical.choose (exists_scalar_step hτ_pos a (rhsFn a b k))
  let pairSeq : ℕ → ℝ × ℝ := fun j ↦
    Nat.rec (1, 1 + τ * (1 / 2) + (τ ^ 2 / 2) * (-1 / 4))
      (fun m p ↦ (p.2, stepNext p.1 p.2 (m + 1))) j
  let α : ℕ → ℝ := fun j ↦ (pairSeq j).1
  refine ⟨fun j ↦ α j • e₀, ?_, ?_, ?_⟩
  · change (1 : ℝ) • e₀ = Real.sqrt (1 + 0) • e₀; simp
  · have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    dsimp only [φ₀, φ₁, φ₂]
    rw [taylorStepOne_def, lacunaryBeamTrajectory_def, hd_u1 0 h0_mem, hd_u2 0 h0_mem]
    change (1 + τ * (1 / 2) + (τ ^ 2 / 2) * (-1 / 4)) • e₀ = _
    simp only [add_zero, Real.sqrt_one, mul_one]; dsimp only [e₀]; module
  · refine IsBallDiscreteSolution.of_mem_domain_B
      natSqShiftDiag_domain_lt_natLinShiftDiag_domain.le le_top isSelfAdjoint_natLinShiftDiag
      zero_lt_one hasLowerBound_natLinShiftDiag (fun j _ ↦ smul_e₀_mem_B (α j)) ?_
    intro k hk₁ _
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk₁).symm⟩
    have hspec : (2 + τ + τ ^ 2) * α (m + 2) + (τ / 2) *
        (lacunaryPsi2 (α (m + 2) ^ 2) - lacunaryPsi2 (α m ^ 2)) * (α (m + 2) + α m) =
        rhsFn (α m) (α (m + 1)) (m + 1) :=
      Classical.choose_spec
        (exists_scalar_step hτ_pos (pairSeq m).1 (rhsFn (pairSeq m).1 (pairSeq m).2 (m + 1)))
    have hγ_eq : ∀ (c : ℝ) (h : c • e₀ ∈ (natLinShiftDiag.posRpow (1 / 2)).domain),
        ‖natLinShiftDiag.posRpow (1 / 2) ⟨c • e₀, h⟩‖ ^ 2 = c ^ 2 :=
      fun _ h ↦ norm_sq_Ahalf_eq_sq rfl (h := h)
    have him0 : ∀ a b : ℝ, integralMean (0 : ℝ → ℝ) a b = 0 := fun a b ↦ integralMean_const 0 a b
    have hcd : centralDiff τ (fun j ↦ α j • e₀) (m + 1) =
        ((α (m + 2) - α m) / (2 * τ)) • e₀ := by
      rw [centralDiff_def, Nat.add_sub_cancel, div_eq_inv_mul]; module
    have havg : symAvg (fun j ↦ α j • e₀) (m + 1) = ((α (m + 2) + α m) / 2) • e₀ := by
      rw [symAvg_def, Nat.add_sub_cancel, div_eq_inv_mul, mul_comm]; module
    have hsd : secondDiff τ (fun j ↦ α j • e₀) (m + 1) =
        ((α (m + 2) - 2 * α (m + 1) + α m) / τ ^ 2) • e₀ := by
      rw [secondDiff_def, Nat.add_sub_cancel, two_nsmul, div_eq_inv_mul]; module
    have hB1 : ∀ h, natSqShiftDiag ⟨centralDiff τ (fun j ↦ α j • e₀) (m + 1), h⟩ =
        ((α (m + 2) - α m) / (2 * τ)) • e₀ := fun h ↦ by
      have heq : (⟨centralDiff τ (fun j ↦ α j • e₀) (m + 1), h⟩ : natSqShiftDiag.domain) =
          ⟨_, smul_e₀_mem_B _⟩ := Subtype.ext hcd
      rw [heq, B_smul_e₀]
    have hB2 : ∀ h, natSqShiftDiag ⟨symAvg (fun j ↦ α j • e₀) (m + 1), h⟩ =
        ((α (m + 2) + α m) / 2) • e₀ := fun h ↦ by
      have heq : (⟨symAvg (fun j ↦ α j • e₀) (m + 1), h⟩ : natSqShiftDiag.domain) =
          ⟨_, smul_e₀_mem_B _⟩ := Subtype.ext havg
      rw [heq, B_smul_e₀]
    have hA2 : ∀ h, natLinShiftDiag ⟨symAvg (fun j ↦ α j • e₀) (m + 1), h⟩ =
        ((α (m + 2) + α m) / 2) • e₀ := fun h ↦ by
      have heq : (⟨symAvg (fun j ↦ α j • e₀) (m + 1), h⟩ : natLinShiftDiag.domain) =
          ⟨_, smul_e₀_mem_A _⟩ := Subtype.ext havg
      rw [heq, A_smul_e₀]
    dsimp only
    simp only [Nat.add_sub_cancel, hγ_eq, him0, Pi.zero_apply, zero_smul, _root_.zero_apply,
      add_zero, one_smul]
    rw [hsd, hB1, hB2, hA2, lacunaryBeamForcing_def]
    change _ + α (m + 1) • e₀ = fs (gridPoint τ (m + 1)) • e₀
    have hscalar : (α (m + 2) - 2 * α (m + 1) + α m) / τ ^ 2 +
        (α (m + 2) - α m) / (2 * τ) + (α (m + 2) + α m) / 2 +
        ((lacunaryPsi2 (α (m + 2) ^ 2) - lacunaryPsi2 (α m ^ 2)) / (2 * τ)) *
          ((α (m + 2) + α m) / 2) + α (m + 1) = fs (gridPoint τ (m + 1)) := by
      apply mul_left_cancel₀ (by positivity : 2 * τ ^ 2 ≠ 0)
      calc
        2 * τ ^ 2 * ((α (m + 2) - 2 * α (m + 1) + α m) / τ ^ 2 +
            (α (m + 2) - α m) / (2 * τ) + (α (m + 2) + α m) / 2 +
            ((lacunaryPsi2 (α (m + 2) ^ 2) - lacunaryPsi2 (α m ^ 2)) / (2 * τ)) *
              ((α (m + 2) + α m) / 2) + α (m + 1)) =
            (2 + τ + τ ^ 2) * α (m + 2) + (τ / 2) *
              (lacunaryPsi2 (α (m + 2) ^ 2) - lacunaryPsi2 (α m ^ 2)) * (α (m + 2) + α m) -
              ((4 - 2 * τ ^ 2) * α (m + 1) + (-2 + τ - τ ^ 2) * α m) := by
          field_simp [hτ_pos.ne']; ring
        _ = 2 * τ ^ 2 * fs (gridPoint τ (m + 1)) := by rw [hspec]; dsimp [rhsFn]; ring
    rw [← hscalar]; module

private lemma exists_inner_truncationResidual_lacunary_le :
    ∃ C_rem > 0, ∀ {M k : ℕ}, 1 ≤ M → 1 ≤ k → k ≤ 400 ^ M - 1 →
      let n : ℕ := 400 ^ M; let τ : ℝ := (1 : ℝ) / (n : ℝ)
      ⟪e₀, truncationResidual natLinShiftDiag natSqShiftDiag 0 0 lacunaryPsi2 0 1 1 1
        lacunaryBeamTrajectory n k⟫_ℝ ≤ -4 * ((8000 : ℝ) ^ M)⁻¹ + C_rem * τ ^ 2 := by
  obtain ⟨_, _, _, ⟨L_u3, hlip_u3⟩, hu''B, L_Bu2, hlip_Bu2⟩ := isBallCauchySolution_lacunaryBeam
  obtain ⟨hu_cd4, _, _, hζ_val⟩ := beam_profile_derivs
  have hbound : ∀ v : natSqShiftDiag.domain,
      ‖natLinShiftDiag ⟨(v : H₀), natSqShiftDiag_domain_lt_natLinShiftDiag_domain.le v.2⟩‖ ^ 2 ≤
        1 ^ 2 * ⟪(v : H₀), natSqShiftDiag v⟫_ℝ := fun v ↦ by
    rw [one_pow, one_mul, norm_sq_natLinShiftDiag_eq_inner_natSqShiftDiag v]
  obtain ⟨C₀, hC₀_pos, hr₀⟩ := exists_norm_truncationResidual_le (0 : H₀ →L[ℝ] H₀)
    (ψ₁ := 0) (ψ₂ := 0) (ψ₃ := 0) 1 1 zero_lt_one isSelfAdjoint_natLinShiftDiag zero_lt_one
    hasLowerBound_natLinShiftDiag isSelfAdjoint_natSqShiftDiag
    natSqShiftDiag_domain_lt_natLinShiftDiag_domain.le hbound contDiffOn_const contDiffOn_const
    (fun _ hR ↦ lipschitzOnWith_iteratedDerivWithin_two_of_contDiffOn_three contDiffOn_const hR)
    contDiffOn_const (hu_cd4.of_le (by norm_num)) hlip_u3 (fun _ _ ↦ smul_e₀_mem_B _)
    (fun t ht ↦ by rw [beam_profile_derivs.2.1 t ht]; exact smul_e₀_mem_B _) hu''B hlip_Bu2
  obtain ⟨C_dψ, hC_dψ, hdψ⟩ := abs_div_two_mul_sub_le contDiffOn_lacunaryPsi2
    (by norm_num : (0 : ℝ) ≤ 2)
  obtain ⟨C_u2, hC_u2, hu2⟩ := norm_secondDiff_le_of_contDiffOn_two zero_lt_one
    (hu_cd4.of_le (by norm_num))
  refine ⟨C₀ + C_dψ * (1 / 2) * C_u2, by positivity, fun {M k} hM hk₁ hk₂ ↦ ?_⟩
  intro n τ
  have hn_gt : 1 < n := lt_of_lt_of_le (by norm_num : 1 < 400 ^ 1)
    (Nat.pow_le_pow_right (by norm_num) hM)
  have hn_pos : 0 < n := by omega
  have hτ_pos : 0 < τ := div_pos zero_lt_one (Nat.cast_pos.mpr hn_pos)
  have htk : gridPoint τ k ∈ Icc 0 1 := gridPoint_mem_Icc zero_le_one hn_pos (by omega)
  have htp : gridPoint τ (k + 1) ∈ Icc 0 1 := gridPoint_mem_Icc zero_le_one hn_pos (by omega)
  have htm : gridPoint τ (k - 1) ∈ Icc 0 1 := gridPoint_mem_Icc zero_le_one hn_pos (by omega)
  have htp_eq : gridPoint τ (k + 1) = gridPoint τ k + τ := gridPoint_succ τ k
  have htm_eq : gridPoint τ (k - 1) = gridPoint τ k - τ := gridPoint_pred τ hk₁
  have huAk : lacunaryBeamTrajectory (gridPoint τ k) ∈ natLinShiftDiag.domain := smul_e₀_mem_A _
  have hd2A : lacunaryBeamTrajectory (gridPoint τ (k + 1)) -
      2 • lacunaryBeamTrajectory (gridPoint τ k) +
      lacunaryBeamTrajectory (gridPoint τ (k - 1)) ∈ natLinShiftDiag.domain :=
    natLinShiftDiag.domain.add_mem (natLinShiftDiag.domain.sub_mem (smul_e₀_mem_A _)
      (natLinShiftDiag.domain.nsmul_mem huAk 2)) (smul_e₀_mem_A _)
  have ht4_zero : truncationTerm4 natLinShiftDiag 0 1 lacunaryBeamTrajectory n k = 0 := by
    rw [truncationTerm4_of_mem hd2A huAk]
    have h0 : derivWithin ((0 : ℝ → ℝ) ∘ ballEnergyTrajectory natLinShiftDiag 1
        lacunaryBeamTrajectory) (Icc 0 1) (gridPoint (1 / (n : ℝ)) k) = 0 := by
      change derivWithin (fun _ ↦ (0 : ℝ)) (Icc 0 1) (gridPoint (1 / (n : ℝ)) k) = 0
      exact (hasDerivWithinAt_const _ _ (0 : ℝ)).derivWithin (uniqueDiffOn_Icc zero_lt_one _ htk)
    rw [h0]; simp
  have hsplit : truncationResidual natLinShiftDiag natSqShiftDiag 0 0 lacunaryPsi2 0 1 1 1
      lacunaryBeamTrajectory n k =
      truncationResidual natLinShiftDiag natSqShiftDiag 0 0 0 0 1 1 1 lacunaryBeamTrajectory n k +
        truncationTerm4 natLinShiftDiag lacunaryPsi2 1 lacunaryBeamTrajectory n k := by
    rw [truncationResidual_def, truncationResidual_def, ht4_zero]; abel
  have h_r0_bd : ⟪e₀, truncationResidual natLinShiftDiag natSqShiftDiag 0 0 0 0 1 1 1
      lacunaryBeamTrajectory n k⟫_ℝ ≤ C₀ * τ ^ 2 :=
    (real_inner_le_norm _ _).trans (by rw [norm_e₀, one_mul]; exact hr₀ hn_gt hk₁ hk₂)
  rw [hsplit, inner_add_right, truncationTerm4_of_mem hd2A huAk]
  dsimp only [τ] at htp htm htk htp_eq htm_eq ⊢
  rw [inner_add_right, hζ_val _ htp, hζ_val _ htm]
  have hd_ψζ : derivWithin (lacunaryPsi2 ∘
      ballEnergyTrajectory natLinShiftDiag 1 lacunaryBeamTrajectory) (Icc 0 1)
      (gridPoint (1 / (n : ℝ)) k) = deriv lacunaryPsi2 (1 + gridPoint (1 / (n : ℝ)) k) := by
    have hcongr_ζ : EqOn (lacunaryPsi2 ∘ ballEnergyTrajectory natLinShiftDiag 1
        lacunaryBeamTrajectory) (fun s ↦ lacunaryPsi2 (1 + s)) (Icc 0 1) :=
      fun s hs ↦ congrArg lacunaryPsi2 (hζ_val s hs)
    rw [derivWithin_congr hcongr_ζ (hcongr_ζ htk)]
    exact (((contDiff_lacunaryPsi2.differentiable (by norm_num) _).hasDerivAt.comp _
      ((hasDerivAt_id' _).const_add 1)).congr_deriv (mul_one _)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one _ htk)
  rw [hd_ψζ]
  have hAd2 : natLinShiftDiag ⟨lacunaryBeamTrajectory (gridPoint (1 / (n : ℝ)) (k + 1)) -
      2 • lacunaryBeamTrajectory (gridPoint (1 / (n : ℝ)) k) +
      lacunaryBeamTrajectory (gridPoint (1 / (n : ℝ)) (k - 1)), hd2A⟩ =
      lacunaryBeamTrajectory (gridPoint (1 / (n : ℝ)) (k + 1)) -
        2 • lacunaryBeamTrajectory (gridPoint (1 / (n : ℝ)) k) +
        lacunaryBeamTrajectory (gridPoint (1 / (n : ℝ)) (k - 1)) := by
    have hsub : (⟨lacunaryBeamTrajectory (gridPoint (1 / (n : ℝ)) (k + 1)) -
        2 • lacunaryBeamTrajectory (gridPoint (1 / (n : ℝ)) k) +
        lacunaryBeamTrajectory (gridPoint (1 / (n : ℝ)) (k - 1)), hd2A⟩ :
        natLinShiftDiag.domain) =
        ⟨(Real.sqrt (1 + gridPoint (1 / (n : ℝ)) (k + 1)) -
          2 * Real.sqrt (1 + gridPoint (1 / (n : ℝ)) k) +
          Real.sqrt (1 + gridPoint (1 / (n : ℝ)) (k - 1))) • e₀, smul_e₀_mem_A _⟩ :=
      Subtype.ext (by simp only [lacunaryBeamTrajectory_def]; dsimp [e₀]; rw [two_nsmul]; module)
    rw [hsub, A_smul_e₀]; simp only [lacunaryBeamTrajectory_def]; dsimp [e₀]
    rw [two_nsmul]; module
  have hAut : natLinShiftDiag ⟨lacunaryBeamTrajectory (gridPoint (1 / (n : ℝ)) k), huAk⟩ =
      Real.sqrt (1 + gridPoint (1 / (n : ℝ)) k) • e₀ := A_smul_e₀ _ (h := huAk)
  rw [hAd2, hAut]
  have hdk_bd : |(lacunaryPsi2 (1 + gridPoint (1 / (n : ℝ)) (k + 1)) -
      lacunaryPsi2 (1 + gridPoint (1 / (n : ℝ)) (k - 1))) / (2 * (1 / (n : ℝ)))| ≤ C_dψ := by
    have hm_mem : 1 + gridPoint (1 / (n : ℝ)) (k - 1) ∈ Icc (0 : ℝ) 2 :=
      ⟨by linarith [htm.1], by linarith [htm.2]⟩
    have hp_mem : 1 + gridPoint (1 / (n : ℝ)) (k + 1) ∈ Icc (0 : ℝ) 2 :=
      ⟨by linarith [htp.1], by linarith [htp.2]⟩
    have h1 := hdψ hτ_pos hm_mem hp_mem
    have hq : |((1 + gridPoint (1 / (n : ℝ)) (k + 1)) -
        (1 + gridPoint (1 / (n : ℝ)) (k - 1))) / (2 * (1 / (n : ℝ)))| = 1 := by
      rw [htp_eq, htm_eq, show (1 + (gridPoint (1 / (n : ℝ)) k + 1 / (n : ℝ))) -
        (1 + (gridPoint (1 / (n : ℝ)) k - 1 / (n : ℝ))) = 2 * (1 / (n : ℝ)) by ring,
        div_self (mul_pos two_pos hτ_pos).ne', abs_one]
    rwa [hq, mul_one] at h1
  have hp1_bd : ⟪e₀, (((lacunaryPsi2 (1 + gridPoint (1 / (n : ℝ)) (k + 1)) -
      lacunaryPsi2 (1 + gridPoint (1 / (n : ℝ)) (k - 1))) / (2 * (1 / (n : ℝ)))) * (1 / 2)) •
      (lacunaryBeamTrajectory (gridPoint (1 / (n : ℝ)) (k + 1)) -
        2 • lacunaryBeamTrajectory (gridPoint (1 / (n : ℝ)) k) +
        lacunaryBeamTrajectory (gridPoint (1 / (n : ℝ)) (k - 1)))⟫_ℝ ≤
      (C_dψ * (1 / 2) * C_u2) * τ ^ 2 := by
    refine (real_inner_le_norm _ _).trans ?_
    rw [norm_e₀, one_mul, norm_smul, Real.norm_eq_abs, abs_mul,
      show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    have hnorm_d2 : ‖lacunaryBeamTrajectory (gridPoint (1 / (n : ℝ)) (k + 1)) -
        2 • lacunaryBeamTrajectory (gridPoint (1 / (n : ℝ)) k) +
        lacunaryBeamTrajectory (gridPoint (1 / (n : ℝ)) (k - 1))‖ ≤ C_u2 * (1 / (n : ℝ)) ^ 2 := by
      rw [htp_eq, htm_eq]; exact hu2 hτ_pos (htm_eq ▸ htm) (htp_eq ▸ htp)
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hdk_bd (by norm_num : (0 : ℝ) ≤ 1 / 2))
      hnorm_d2 (norm_nonneg _) (mul_nonneg hC_dψ (by norm_num))).trans_eq (by dsimp [τ]; ring)
  have halias : ⟪e₀, ((lacunaryPsi2 (1 + gridPoint (1 / (n : ℝ)) (k + 1)) -
      lacunaryPsi2 (1 + gridPoint (1 / (n : ℝ)) (k - 1))) / (2 * (1 / (n : ℝ))) -
      deriv lacunaryPsi2 (1 + gridPoint (1 / (n : ℝ)) k)) •
      (Real.sqrt (1 + gridPoint (1 / (n : ℝ)) k) • e₀)⟫_ℝ ≤ -4 * ((8000 : ℝ) ^ M)⁻¹ := by
    rw [smul_smul, inner_e₀_smul]
    have hlac := lacunaryPsi2_centralDiff_sub_deriv_le hM hk₁
    simp only [gridPoint_def, one_div] at htk ⊢
    have hsqrt_ge : 1 ≤ Real.sqrt (1 + (k : ℝ) * (n : ℝ)⁻¹) := by
      have h1 : (1 : ℝ) ≤ 1 + (k : ℝ) * (n : ℝ)⁻¹ := by linarith [htk.1]
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h1
    have hlac' : (lacunaryPsi2 (1 + ((k + 1 : ℕ) : ℝ) * (n : ℝ)⁻¹) -
        lacunaryPsi2 (1 + ((k - 1 : ℕ) : ℝ) * (n : ℝ)⁻¹)) / (2 * (n : ℝ)⁻¹) -
        deriv lacunaryPsi2 (1 + (k : ℝ) * (n : ℝ)⁻¹) ≤ -4 * ((8000 : ℝ) ^ M)⁻¹ := hlac
    nlinarith [show 0 ≤ ((8000 : ℝ) ^ M)⁻¹ by positivity]
  dsimp only [τ] at h_r0_bd hp1_bd ⊢
  linarith

private lemma pow_identities (M : ℕ) :
    let σ : ℝ := ((20 : ℝ) ^ M)⁻¹
    (1 : ℝ) / ((400 ^ M : ℕ) : ℝ) = σ ^ 2 ∧ ((8000 : ℝ) ^ M)⁻¹ = σ ^ 3 := by
  intro σ
  have h400 : ((400 ^ M : ℕ) : ℝ) = ((20 : ℝ) ^ M) ^ 2 := by
    push_cast; rw [← pow_mul, mul_comm M 2, pow_mul]; norm_num
  have h8000 : (8000 : ℝ) ^ M = ((20 : ℝ) ^ M) ^ 3 := by
    rw [← pow_mul, mul_comm M 3, pow_mul]; norm_num
  exact ⟨by rw [one_div, h400, inv_pow], by rw [h8000, inv_pow]⟩

/-- **Disproof of $O(\tau^2)$ truncation residual under mere $\psi_2 \in C^2([0, \infty))$:**
for `lacunaryBeamTrajectory` and $\psi_2 = \mathtt{lacunaryPsi2}$ on
$\ell^2(\mathbb{N}, \mathbb{R})$, there is no constant $c > 0$ such that
$\|r_\tau(t_k)\| \le c (1/n)^2$ for all $n > 1$ and $1 \le k \le n - 1$. -/
theorem not_truncation_residual_order_two_of_contDiffOn_two :
    ¬ ∃ c > 0, ∀ {n k : ℕ}, 1 < n → 1 ≤ k → k ≤ n - 1 →
      ‖truncationResidual natLinShiftDiag natSqShiftDiag 0 0 lacunaryPsi2 0 1 1 1
        lacunaryBeamTrajectory n k‖ ≤ c * ((1 : ℝ) / (n : ℝ)) ^ 2 := by
  rintro ⟨c, hc_pos, hbd⟩
  obtain ⟨C_rem, hC_rem, hinner⟩ := exists_inner_truncationResidual_lacunary_le
  obtain ⟨M₀, hM₀⟩ := pow_unbounded_of_one_lt (c + C_rem) (by norm_num : (1 : ℝ) < 20)
  let M := max M₀ 1; have hM : 1 ≤ M := le_max_right _ _
  have h20M : c + C_rem < (20 : ℝ) ^ M :=
    hM₀.trans_le (pow_le_pow_right₀ (by norm_num) (le_max_left _ _))
  let n : ℕ := 400 ^ M
  have hn_gt : 1 < n := lt_of_lt_of_le (by norm_num : 1 < 400 ^ 1)
    (Nat.pow_le_pow_right (by norm_num) hM)
  have hin := hinner hM (le_refl 1) (by omega)
  have hnorm := hbd hn_gt (le_refl 1) (by omega)
  have hcs : -‖truncationResidual natLinShiftDiag natSqShiftDiag 0 0 lacunaryPsi2 0 1 1 1
      lacunaryBeamTrajectory n 1‖ ≤ ⟪e₀, truncationResidual natLinShiftDiag natSqShiftDiag 0 0
      lacunaryPsi2 0 1 1 1 lacunaryBeamTrajectory n 1⟫_ℝ := by
    have h2 := abs_real_inner_le_norm e₀ (truncationResidual natLinShiftDiag natSqShiftDiag 0 0
      lacunaryPsi2 0 1 1 1 lacunaryBeamTrajectory n 1)
    rw [norm_e₀, one_mul] at h2; linarith [neg_abs_le ⟪e₀, truncationResidual natLinShiftDiag
      natSqShiftDiag 0 0 lacunaryPsi2 0 1 1 1 lacunaryBeamTrajectory n 1⟫_ℝ]
  let σ : ℝ := ((20 : ℝ) ^ M)⁻¹; have hσ_pos : 0 < σ := by dsimp [σ]; positivity
  obtain ⟨hτ_σ, h8_σ⟩ := pow_identities M
  have hineq : 4 * σ ^ 3 ≤ (c + C_rem) * σ ^ 4 := by
    have h1 : -(c * ((1 : ℝ) / (n : ℝ)) ^ 2) ≤
        -4 * ((8000 : ℝ) ^ M)⁻¹ + C_rem * ((1 : ℝ) / (n : ℝ)) ^ 2 := by linarith
    dsimp only [n] at h1; rw [hτ_σ, h8_σ, show (σ ^ 2) ^ 2 = σ ^ 4 by ring] at h1; linarith
  have hσ_lt : (c + C_rem) * σ < 1 := by
    dsimp [σ]; rw [← div_eq_mul_inv, div_lt_one (by positivity)]; exact h20M
  nlinarith [pow_pos hσ_pos 3]

private lemma sum_range_sub (F : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range m, (F (j + 1) - F j) = F m - F 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

private lemma abs_sum_twoStep_abel_le (δ g : ℕ → ℝ) {m : ℕ} (hm : 2 ≤ m) {D G L : ℝ}
    (hD : ∀ j ≤ m + 1, |δ j| ≤ D) (hG : ∀ j ≤ m, |g j| ≤ G)
    (hL : ∀ j, 2 ≤ j → j ≤ m - 1 → |g (j - 1) - g (j + 1)| ≤ L) (hD_nn : 0 ≤ D)
    (hL_nn : 0 ≤ L) :
    |∑ j ∈ Finset.range m, (δ (j + 2) - δ j) * g (j + 1)| ≤
      4 * D * G + (m : ℝ) * D * L := by
  have hid : ∑ j ∈ Finset.range m, (δ (j + 2) - δ j) * g (j + 1) =
      (δ (m + 1) * g m + δ m * g (m - 1) - δ 0 * g 1 - δ 1 * g 2) +
        ∑ j ∈ Finset.range (m - 2), δ (j + 2) * (g (j + 1) - g (j + 3)) := by
    clear hD hG hL hD_nn hL_nn
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, (Nat.sub_add_cancel hm).symm⟩
    induction r with
    | zero => simp [Finset.sum_range_succ]; ring
    | succ r ih =>
      rw [show r + 1 + 2 = (r + 2) + 1 by omega, Finset.sum_range_succ, ih (by omega),
        show r + 2 + 1 - 2 = r + 1 by omega, show r + 2 - 2 = r by omega,
        show r + 2 + 1 - 1 = r + 2 by omega, show r + 2 - 1 = r + 1 by omega,
        Finset.sum_range_succ]; ring
  rw [hid]
  have hbd1 : |δ (m + 1) * g m + δ m * g (m - 1) - δ 0 * g 1 - δ 1 * g 2| ≤ 4 * D * G := by
    have hmul : ∀ i j, i ≤ m + 1 → j ≤ m → |δ i * g j| ≤ D * G := fun i j hi hj ↦ by
      rw [abs_mul]; exact mul_le_mul (hD i hi) (hG j hj) (abs_nonneg _) hD_nn
    have h1 := hmul (m + 1) m le_rfl le_rfl; have h2 := hmul m (m - 1) (by omega) (by omega)
    have h3 := hmul 0 1 (by omega) (by omega); have h4 := hmul 1 2 (by omega) hm
    have ht1 := abs_sub (δ (m + 1) * g m + δ m * g (m - 1) - δ 0 * g 1) (δ 1 * g 2)
    have ht2 := abs_sub (δ (m + 1) * g m + δ m * g (m - 1)) (δ 0 * g 1)
    have ht3 := abs_add_le (δ (m + 1) * g m) (δ m * g (m - 1))
    linarith
  have hbd2 : |∑ j ∈ Finset.range (m - 2), δ (j + 2) * (g (j + 1) - g (j + 3))| ≤
      (m : ℝ) * D * L := by
    have hterm : ∀ j ∈ Finset.range (m - 2), |δ (j + 2) * (g (j + 1) - g (j + 3))| ≤ D * L := by
      intro j hj; have hj_lt : j < m - 2 := Finset.mem_range.mp hj
      rw [abs_mul]
      have hsub := hL (j + 2) (by omega) (by omega)
      rw [show j + 2 - 1 = j + 1 by omega, show j + 2 + 1 = j + 3 by omega] at hsub
      exact mul_le_mul (hD (j + 2) (by omega)) hsub (abs_nonneg _) hD_nn
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hle_m : ((m - 2 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega)
    nlinarith [mul_nonneg hD_nn hL_nn]
  exact (abs_add_le _ _).trans (add_le_add hbd1 hbd2)

private lemma abs_sqrt_one_add_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.sqrt (1 + x) - Real.sqrt (1 + y)| ≤ |x - y| := by
  have h1 : 1 ≤ Real.sqrt (1 + x) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ 1 + x)
  have h2 : 1 ≤ Real.sqrt (1 + y) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ 1 + y)
  have hprod : (Real.sqrt (1 + x) - Real.sqrt (1 + y)) *
      (Real.sqrt (1 + x) + Real.sqrt (1 + y)) = x - y := by
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1 + x), Real.sq_sqrt (by linarith : 0 ≤ 1 + y)]
  have habs := congrArg abs hprod
  rw [abs_mul, abs_of_pos (by linarith : 0 < Real.sqrt (1 + x) + Real.sqrt (1 + y))] at habs
  nlinarith [abs_nonneg (Real.sqrt (1 + x) - Real.sqrt (1 + y))]

private lemma inner_truncationResidual_sub_discrete {n : ℕ} (hn_gt : 1 < n)
    {v : ℕ → H₀}
    (hv : IsBallDiscreteSolution natLinShiftDiag natSqShiftDiag (LinearMap.id.toPMap ⊤)
      0 0 0 lacunaryPsi2 0 1 1 ((1 : ℝ) / (n : ℝ)) n v
      (fun k ↦ lacunaryBeamForcing (gridPoint ((1 : ℝ) / (n : ℝ)) k)))
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ n - 1) :
    let τ : ℝ := (1 : ℝ) / (n : ℝ)
    let ξ : ℕ → ℝ := fun j ↦ ⟪e₀, lacunaryBeamTrajectory (gridPoint τ j) - v j⟫_ℝ
    let γ : ℕ → ℝ := fun j ↦
      if hj : j ≤ n then ‖natLinShiftDiag.posRpow (1 / 2) ⟨v j, hv.mem_posRpow_half_A hj⟩‖ ^ 2
      else 0
    let δ : ℕ → ℝ := fun j ↦ lacunaryPsi2 (1 + (j : ℝ) * τ) - lacunaryPsi2 (γ j)
    let g : ℕ → ℝ := fun j ↦
      (Real.sqrt (1 + ((j + 1 : ℕ) : ℝ) * τ) + Real.sqrt (1 + ((j - 1 : ℕ) : ℝ) * τ)) / 2
    ⟪e₀, truncationResidual natLinShiftDiag natSqShiftDiag 0 0 lacunaryPsi2 0 1 1 1
      lacunaryBeamTrajectory n k⟫_ℝ =
      secondDiff τ ξ k + centralDiff τ ξ k + symAvg ξ k +
        (((δ (k + 1) - δ (k - 1)) / (2 * τ)) * g k +
          ((lacunaryPsi2 (γ (k + 1)) - lacunaryPsi2 (γ (k - 1))) / (2 * τ)) *
            symAvg ξ k) + ξ k := by
  intro τ ξ γ δ g
  have hn_pos : 0 < n := by omega
  have hτ_pos : 0 < τ := div_pos zero_lt_one (Nat.cast_pos.mpr hn_pos)
  have hu_ex := isBallDiscreteSolution_grid_of_cauchy zero_le_one hn_gt
    isBallCauchySolution_lacunaryBeam.1
  have heq_ex := hu_ex.step_eq (fun _ hj ↦ hu_ex.mem_domain_B hj)
    (fun _ hj ↦ hu_ex.mem_domain_A hj) (fun _ hj ↦ hu_ex.mem_posRpow_half_A hj)
    (fun _ hj ↦ hu_ex.mem_domain_C hj) hk₁ hk₂
  have heq_v := hv.step_eq (fun _ hj ↦ hv.mem_domain_B hj) (fun _ hj ↦ hv.mem_domain_A hj)
    (fun _ hj ↦ hv.mem_posRpow_half_A hj) (fun _ hj ↦ hv.mem_domain_C hj) hk₁ hk₂
  dsimp only [τ] at heq_ex heq_v
  have hin_ex := congrArg (fun w ↦ ⟪e₀, w⟫_ℝ) heq_ex
  have hin_v := congrArg (fun w ↦ ⟪e₀, w⟫_ℝ) heq_v
  have him0 : ∀ a b : ℝ, integralMean (0 : ℝ → ℝ) a b = 0 := fun a b ↦ integralMean_const 0 a b
  simp only [him0, Pi.zero_apply, zero_smul, _root_.zero_apply, add_zero, one_smul,
    inner_add_right, real_inner_smul_right, inner_e₀_B, inner_e₀_A] at hin_ex hin_v
  have hζ_p : ‖natLinShiftDiag.posRpow (1 / 2) ⟨lacunaryBeamTrajectory (gridPoint τ (k + 1)),
      hu_ex.mem_posRpow_half_A (by omega)⟩‖ ^ 2 = 1 + ((k + 1 : ℕ) : ℝ) * τ := by
    rw [norm_sq_Ahalf_eq_sq (lacunaryBeamTrajectory_def _), gridPoint_def,
      Real.sq_sqrt (by positivity)]
  have hζ_m : ‖natLinShiftDiag.posRpow (1 / 2) ⟨lacunaryBeamTrajectory (gridPoint τ (k - 1)),
      hu_ex.mem_posRpow_half_A (by omega)⟩‖ ^ 2 = 1 + ((k - 1 : ℕ) : ℝ) * τ := by
    rw [norm_sq_Ahalf_eq_sq (lacunaryBeamTrajectory_def _), gridPoint_def,
      Real.sq_sqrt (by positivity)]
  have hγ_p : ‖natLinShiftDiag.posRpow (1 / 2) ⟨v (k + 1),
      hv.mem_posRpow_half_A (by omega)⟩‖ ^ 2 = γ (k + 1) := by
    simp [γ, show k + 1 ≤ n by omega]
  have hγ_m : ‖natLinShiftDiag.posRpow (1 / 2) ⟨v (k - 1),
      hv.mem_posRpow_half_A (by omega)⟩‖ ^ 2 = γ (k - 1) := by
    simp [γ, show k - 1 ≤ n by omega]
  have hC_id : ∀ x : (LinearMap.id.toPMap (⊤ : Submodule ℝ H₀)).domain,
      (LinearMap.id.toPMap (⊤ : Submodule ℝ H₀)) x = (x : H₀) := fun _ ↦ rfl
  have hgk : ⟪e₀, symAvg (fun j ↦ lacunaryBeamTrajectory (gridPoint τ j)) k⟫_ℝ = g k := by
    rw [symAvg_def, real_inner_smul_right, inner_add_right, lacunaryBeamTrajectory_def,
      lacunaryBeamTrajectory_def, gridPoint_def, gridPoint_def]
    change (2 : ℝ)⁻¹ * (⟪e₀, Real.sqrt (1 + ((k + 1 : ℕ) : ℝ) * τ) • e₀⟫_ℝ +
      ⟪e₀, Real.sqrt (1 + ((k - 1 : ℕ) : ℝ) * τ) • e₀⟫_ℝ) = g k
    rw [inner_e₀_smul, inner_e₀_smul]; dsimp [g]; ring
  have hsd_sub : ⟪e₀, secondDiff τ (fun j ↦ lacunaryBeamTrajectory (gridPoint τ j)) k⟫_ℝ -
      ⟪e₀, secondDiff τ v k⟫_ℝ = secondDiff τ ξ k := by
    rw [secondDiff_def, secondDiff_def, secondDiff_def, two_nsmul, two_nsmul, two_nsmul]
    simp only [ξ, real_inner_smul_right, inner_add_right, inner_sub_right, smul_eq_mul]; ring
  have hcd_sub : ⟪e₀, centralDiff τ (fun j ↦ lacunaryBeamTrajectory (gridPoint τ j)) k⟫_ℝ -
      ⟪e₀, centralDiff τ v k⟫_ℝ = centralDiff τ ξ k := by
    rw [centralDiff_def, centralDiff_def, centralDiff_def]
    simp only [ξ, real_inner_smul_right, inner_sub_right, smul_eq_mul]; ring
  have havg_sub : ⟪e₀, symAvg (fun j ↦ lacunaryBeamTrajectory (gridPoint τ j)) k⟫_ℝ -
      ⟪e₀, symAvg v k⟫_ℝ = symAvg ξ k := by
    rw [symAvg_def, symAvg_def, symAvg_def]
    simp only [ξ, real_inner_smul_right, inner_add_right, inner_sub_right, smul_eq_mul]; ring
  have hξk : ⟪e₀, lacunaryBeamTrajectory (gridPoint τ k)⟫_ℝ - ⟪e₀, v k⟫_ℝ = ξ k := by
    simp [ξ, inner_sub_right]
  dsimp only [τ] at hζ_p hζ_m hγ_p hγ_m hgk hsd_sub hcd_sub havg_sub hξk ⊢
  rw [hζ_p, hζ_m, hC_id] at hin_ex; rw [hγ_p, hγ_m, hC_id] at hin_v
  have hsub := congrArg₂ (· - ·) hin_ex hin_v
  dsimp only [δ] at hsub ⊢
  have hv_avg : ⟪e₀, symAvg v k⟫_ℝ = g k - symAvg ξ k := by linarith
  rw [hgk, hv_avg] at hsub
  have hkey : ⟪e₀, truncationResidual natLinShiftDiag natSqShiftDiag 0 0 lacunaryPsi2 0 1 1 1
      lacunaryBeamTrajectory n k⟫_ℝ =
      (⟪e₀, secondDiff (1 / (n : ℝ)) (fun j ↦ lacunaryBeamTrajectory (gridPoint (1 / (n : ℝ)) j))
          k⟫_ℝ - ⟪e₀, secondDiff (1 / (n : ℝ)) v k⟫_ℝ) +
      (⟪e₀, centralDiff (1 / (n : ℝ)) (fun j ↦ lacunaryBeamTrajectory (gridPoint (1 / (n : ℝ)) j))
          k⟫_ℝ - ⟪e₀, centralDiff (1 / (n : ℝ)) v k⟫_ℝ) +
      (g k - (g k - symAvg ξ k)) +
      (((lacunaryPsi2 (1 + ((k + 1 : ℕ) : ℝ) * (1 / (n : ℝ))) -
          lacunaryPsi2 (1 + ((k - 1 : ℕ) : ℝ) * (1 / (n : ℝ)))) / (2 * (1 / (n : ℝ)))) * g k -
        ((lacunaryPsi2 (γ (k + 1)) - lacunaryPsi2 (γ (k - 1))) / (2 * (1 / (n : ℝ)))) *
          (g k - symAvg ξ k)) +
      (⟪e₀, lacunaryBeamTrajectory (gridPoint (1 / (n : ℝ)) k)⟫_ℝ - ⟪e₀, v k⟫_ℝ) := by linarith
  rw [hkey, hsd_sub, hcd_sub, hξk]; ring

private lemma neg_bound_sum_of_step_diff {n : ℕ} (hn_ge3 : 3 ≤ n)
    {K RK Lψ : ℝ} (hK_pos : 0 < K) (hLψ : 0 ≤ Lψ)
    (hlip_ψ : ∀ x ∈ Icc 0 RK, ∀ y ∈ Icc 0 RK, |lacunaryPsi2 x - lacunaryPsi2 y| ≤ Lψ * |x - y|)
    {ξ γ r : ℕ → ℝ}
    (hξ_bd : ∀ j ≤ n, |ξ j| ≤ K * ((1 : ℝ) / (n : ℝ)) ^ 2)
    (hfd_bd : ∀ k ≤ n - 1, |forwardDiff ((1 : ℝ) / (n : ℝ)) ξ k| ≤ K * ((1 : ℝ) / (n : ℝ)) ^ 2)
    (hζγ : ∀ j ≤ n,
      let τ : ℝ := (1 : ℝ) / (n : ℝ)
      1 + (j : ℝ) * τ ∈ Icc 0 RK ∧ γ j ∈ Icc 0 RK ∧
      |(1 + (j : ℝ) * τ) - γ j| ≤ K * (4 + K) * τ ^ 2 ∧
      |lacunaryPsi2 (1 + (j : ℝ) * τ) - lacunaryPsi2 (γ j)| ≤ Lψ * (K * (4 + K)) * τ ^ 2)
    (hr : ∀ k, 1 ≤ k → k ≤ n - 1 →
      let τ : ℝ := (1 : ℝ) / (n : ℝ)
      let δ : ℕ → ℝ := fun j ↦ lacunaryPsi2 (1 + (j : ℝ) * τ) - lacunaryPsi2 (γ j)
      let g : ℕ → ℝ := fun j ↦
        (Real.sqrt (1 + ((j + 1 : ℕ) : ℝ) * τ) + Real.sqrt (1 + ((j - 1 : ℕ) : ℝ) * τ)) / 2
      r k = secondDiff τ ξ k + centralDiff τ ξ k + symAvg ξ k +
        (((δ (k + 1) - δ (k - 1)) / (2 * τ)) * g k +
          ((lacunaryPsi2 (γ (k + 1)) - lacunaryPsi2 (γ (k - 1))) / (2 * τ)) *
            symAvg ξ k) + ξ k) :
    let τ : ℝ := (1 : ℝ) / (n : ℝ)
    let C_δ : ℝ := Lψ * (K * (4 + K))
    let C_tot : ℝ := 5 * K + 5 * C_δ + Lψ * (1 + K * (4 + K)) * K
    (-((C_tot + K) * τ ^ 2)) ≤ τ * ∑ j ∈ Finset.range (n - 1), r (j + 1) := by
  intro τ C_δ C_tot
  let m : ℕ := n - 1
  let ζ : ℕ → ℝ := fun j ↦ 1 + (j : ℝ) * τ
  let δ : ℕ → ℝ := fun j ↦ lacunaryPsi2 (ζ j) - lacunaryPsi2 (γ j)
  let g : ℕ → ℝ := fun j ↦
    (Real.sqrt (1 + ((j + 1 : ℕ) : ℝ) * τ) + Real.sqrt (1 + ((j - 1 : ℕ) : ℝ) * τ)) / 2
  have hn_pos : 0 < n := by omega
  have hτ_pos : 0 < τ := div_pos zero_lt_one (Nat.cast_pos.mpr hn_pos)
  have hτ_le1 : τ ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn_pos) (by positivity)
  have h_nτ : (n : ℝ) * τ = 1 := mul_one_div_cancel (Nat.cast_ne_zero.mpr hn_pos.ne')
  have hm_ge2 : 2 ≤ m := by omega
  have hmτ_le : τ * (m : ℝ) ≤ 1 := by
    have hm_le : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
    calc τ * (m : ℝ) ≤ τ * (n : ℝ) := mul_le_mul_of_nonneg_left hm_le hτ_pos.le
      _ = 1 := by rw [mul_comm, h_nτ]
  have havg_ξ : ∀ j < m, |symAvg ξ (j + 1)| ≤ K * τ ^ 2 := fun j hj ↦ by
    rw [symAvg_def, Nat.add_sub_cancel, smul_eq_mul, abs_mul, show |(2 : ℝ)⁻¹| = 1 / 2 by norm_num]
    linarith [abs_add_le (ξ (j + 2)) (ξ j), hξ_bd (j + 2) (by omega), hξ_bd j (by omega)]
  have hS1 : |τ * ∑ j ∈ Finset.range m, secondDiff τ ξ (j + 1)| ≤ 2 * K * τ ^ 2 := by
    have hterm : ∀ j, τ * secondDiff τ ξ (j + 1) = forwardDiff τ ξ (j + 1) - forwardDiff τ ξ j :=
      fun j ↦ by
        rw [secondDiff_def, forwardDiff_def, forwardDiff_def, Nat.add_sub_cancel, two_nsmul]
        simp only [smul_eq_mul]; field_simp [hτ_pos.ne']; ring
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun j _ ↦ hterm j), sum_range_sub]
    exact (abs_sub _ _).trans (by linarith [hfd_bd m (by omega), hfd_bd 0 (by omega)])
  have hS2 : |τ * ∑ j ∈ Finset.range m, centralDiff τ ξ (j + 1)| ≤ 2 * K * τ ^ 2 := by
    have hterm : ∀ j, τ * centralDiff τ ξ (j + 1) =
        ((ξ (j + 2) + ξ (j + 1)) / 2) - ((ξ (j + 1) + ξ j) / 2) := fun j ↦ by
      rw [centralDiff_def, Nat.add_sub_cancel]; simp only [smul_eq_mul]
      field_simp [hτ_pos.ne']; ring
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun j _ ↦ hterm j),
      sum_range_sub (fun j ↦ (ξ (j + 1) + ξ j) / 2) m]
    have htri1 : |(ξ (m + 1) + ξ m) / 2| ≤ (|ξ (m + 1)| + |ξ m|) / 2 := by
      rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
      exact div_le_div_of_nonneg_right (abs_add_le _ _) zero_le_two
    have htri2 : |(ξ 1 + ξ 0) / 2| ≤ (|ξ 1| + |ξ 0|) / 2 := by
      rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
      exact div_le_div_of_nonneg_right (abs_add_le _ _) zero_le_two
    have htri := abs_sub ((ξ (m + 1) + ξ m) / 2) ((ξ 1 + ξ 0) / 2)
    linarith [hξ_bd (m + 1) (by omega), hξ_bd m (by omega), hξ_bd 1 (by omega), hξ_bd 0 (by omega)]
  have hS3 : |τ * ∑ j ∈ Finset.range m, (symAvg ξ (j + 1) + ξ (j + 1))| ≤ 2 * K * τ ^ 2 := by
    rw [abs_mul, abs_of_pos hτ_pos]
    have hterm : ∀ j ∈ Finset.range m, |symAvg ξ (j + 1) + ξ (j + 1)| ≤ 2 * K * τ ^ 2 := by
      intro j hj; have hj_lt : j < m := Finset.mem_range.mp hj
      exact (abs_add_le _ _).trans (by linarith [havg_ξ j hj_lt, hξ_bd (j + 1) (by omega)])
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum hterm)) hτ_pos.le).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hmτ_le (by positivity)).trans_eq (one_mul _)
  have hS4a : |τ * ∑ j ∈ Finset.range m, ((δ (j + 2) - δ j) / (2 * τ)) * g (j + 1)| ≤
      5 * C_δ * τ ^ 2 := by
    have hsimp : τ * ∑ j ∈ Finset.range m, ((δ (j + 2) - δ j) / (2 * τ)) * g (j + 1) =
        (1 / 2) * ∑ j ∈ Finset.range m, (δ (j + 2) - δ j) * g (j + 1) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hτ_pos.ne']
    rw [hsimp, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    have hG_bd : ∀ j ≤ m, |g j| ≤ 2 := fun j hj ↦ by
      dsimp [g]
      have hs : ∀ i ≤ n, Real.sqrt (1 + (i : ℝ) * τ) ≤ 2 := fun i hi ↦ by
        have hle : (i : ℝ) * τ ≤ 1 := by
          dsimp [τ]; rw [mul_one_div, div_le_one (Nat.cast_pos.mpr hn_pos)]; exact_mod_cast hi
        exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
      rw [abs_of_nonneg (by positivity)]; linarith [hs (j + 1) (by omega), hs (j - 1) (by omega)]
    have hL_bd : ∀ j, 2 ≤ j → j ≤ m - 1 → |g (j - 1) - g (j + 1)| ≤ 2 * τ := fun j hj₁ hj₂ ↦ by
      dsimp [g]
      rw [show j - 1 + 1 = j by omega, show j - 1 - 1 = j - 2 by omega,
        show j + 1 + 1 = j + 2 by omega]
      have hrew : (Real.sqrt (1 + (j : ℝ) * τ) + Real.sqrt (1 + ((j - 2 : ℕ) : ℝ) * τ)) / 2 -
          (Real.sqrt (1 + ((j + 2 : ℕ) : ℝ) * τ) + Real.sqrt (1 + (j : ℝ) * τ)) / 2 =
          (Real.sqrt (1 + ((j - 2 : ℕ) : ℝ) * τ) - Real.sqrt (1 + ((j + 2 : ℕ) : ℝ) * τ)) / 2 := by
        ring
      rw [hrew, abs_div, show |(2 : ℝ)| = 2 by norm_num]
      have ha := abs_sqrt_one_add_sub_le (x := ((j - 2 : ℕ) : ℝ) * τ)
        (y := ((j + 2 : ℕ) : ℝ) * τ) (by positivity) (by positivity)
      have h3 : ((j - 2 : ℕ) : ℝ) = (j : ℝ) - 2 := by simpa using Nat.cast_sub (R := ℝ) hj₁
      have hd : |((j - 2 : ℕ) : ℝ) * τ - ((j + 2 : ℕ) : ℝ) * τ| = 4 * τ := by
        rw [← sub_mul, h3]; push_cast
        rw [show (j : ℝ) - 2 - ((j : ℝ) + 2) = -4 by ring, abs_mul, abs_of_pos hτ_pos]; norm_num
      linarith
    have habel := abs_sum_twoStep_abel_le δ g hm_ge2 (D := C_δ * τ ^ 2) (G := 2) (L := 2 * τ)
      (fun j hj ↦ (hζγ j (by omega)).2.2.2) hG_bd hL_bd
      (by dsimp [C_δ]; positivity) (by positivity)
    have hCδ_nn : 0 ≤ C_δ := by dsimp [C_δ]; positivity
    have hterm_m : (m : ℝ) * (C_δ * τ ^ 2) * (2 * τ) ≤ 2 * C_δ * τ ^ 2 := by
      rw [show (m : ℝ) * (C_δ * τ ^ 2) * (2 * τ) = (τ * (m : ℝ)) * (2 * C_δ * τ ^ 2) by ring]
      exact (mul_le_mul_of_nonneg_right hmτ_le (by positivity)).trans_eq (one_mul _)
    linarith
  have hS4b : |τ * ∑ j ∈ Finset.range m,
      ((lacunaryPsi2 (γ (j + 2)) - lacunaryPsi2 (γ j)) / (2 * τ)) * symAvg ξ (j + 1)| ≤
      Lψ * (1 + K * (4 + K)) * K * τ ^ 2 := by
    rw [abs_mul, abs_of_pos hτ_pos]
    have hterm : ∀ j ∈ Finset.range m,
        |((lacunaryPsi2 (γ (j + 2)) - lacunaryPsi2 (γ j)) / (2 * τ)) *
          symAvg ξ (j + 1)| ≤ Lψ * (1 + K * (4 + K)) * K * τ ^ 2 := by
      intro j hj; have hj_lt : j < m := Finset.mem_range.mp hj
      obtain ⟨_, hγp_m, hdp, _⟩ := hζγ (j + 2) (by omega)
      obtain ⟨_, hγm_m, hdm, _⟩ := hζγ j (by omega)
      have hγ_inc : |γ (j + 2) - γ j| ≤ 2 * τ * (1 + K * (4 + K)) := by
        have hζ_inc : ζ (j + 2) - ζ j = 2 * τ := by dsimp [ζ]; push_cast; ring
        rw [show γ (j + 2) - γ j = (ζ (j + 2) - ζ j) - (ζ (j + 2) - γ (j + 2)) + (ζ j - γ j) by
          ring, hζ_inc]
        have htri : |2 * τ - (ζ (j + 2) - γ (j + 2)) + (ζ j - γ j)| ≤
            |2 * τ| + |ζ (j + 2) - γ (j + 2)| + |ζ j - γ j| :=
          (abs_add_le (2 * τ - (ζ (j + 2) - γ (j + 2))) (ζ j - γ j)).trans
            (add_le_add (abs_sub (2 * τ) (ζ (j + 2) - γ (j + 2))) le_rfl)
        rw [abs_of_pos (mul_pos two_pos hτ_pos)] at htri
        have hτ2_le : τ ^ 2 ≤ τ := by nlinarith
        have hprod : 2 * (K * (4 + K) * τ ^ 2) ≤ 2 * τ * (K * (4 + K)) := by
          nlinarith [show 0 ≤ K * (4 + K) by positivity]
        dsimp only [ζ] at htri; linarith
      have hquot : |(lacunaryPsi2 (γ (j + 2)) - lacunaryPsi2 (γ j)) / (2 * τ)| ≤
          Lψ * (1 + K * (4 + K)) := by
        rw [abs_div, abs_of_pos (mul_pos two_pos hτ_pos), div_le_iff₀ (mul_pos two_pos hτ_pos)]
        exact (hlip_ψ _ hγp_m _ hγm_m).trans
          ((mul_le_mul_of_nonneg_left hγ_inc hLψ).trans_eq (by ring))
      rw [abs_mul]
      exact (mul_le_mul hquot (havg_ξ j hj_lt) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum hterm)) hτ_pos.le).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hmτ_le (by positivity)).trans_eq (one_mul _)
  have hsum_eq : τ * ∑ j ∈ Finset.range m, r (j + 1) =
      (τ * ∑ j ∈ Finset.range m, secondDiff τ ξ (j + 1)) +
      (τ * ∑ j ∈ Finset.range m, centralDiff τ ξ (j + 1)) +
      (τ * ∑ j ∈ Finset.range m, (symAvg ξ (j + 1) + ξ (j + 1))) +
      (τ * ∑ j ∈ Finset.range m, ((δ (j + 2) - δ j) / (2 * τ)) * g (j + 1)) +
      (τ * ∑ j ∈ Finset.range m,
        ((lacunaryPsi2 (γ (j + 2)) - lacunaryPsi2 (γ j)) / (2 * τ)) * symAvg ξ (j + 1)) := by
    have hcongr : ∀ j ∈ Finset.range m,
        r (j + 1) = secondDiff τ ξ (j + 1) + centralDiff τ ξ (j + 1) +
          (symAvg ξ (j + 1) + ξ (j + 1)) + ((δ (j + 2) - δ j) / (2 * τ)) * g (j + 1) +
          ((lacunaryPsi2 (γ (j + 2)) - lacunaryPsi2 (γ j)) / (2 * τ)) * symAvg ξ (j + 1) := by
      intro j hj; have hj_lt : j < m := Finset.mem_range.mp hj
      have hs := hr (j + 1) (by omega) (by omega)
      dsimp only [δ, g, ζ, τ]; simp only [Nat.add_sub_cancel] at hs ⊢; linarith
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib]; ring
  rw [hsum_eq]; dsimp [C_tot]
  linarith [(abs_le.mp hS1).1, (abs_le.mp hS2).1, (abs_le.mp hS3).1, (abs_le.mp hS4a).1,
    (abs_le.mp hS4b).1]

/-- **Full PDE-level disproof of $O(\tau^2)$ convergence under mere $\psi_2 \in C^2([0, \infty))$:**
on $H = \ell^2(\mathbb{N}, \mathbb{R})$ with unbounded coercive self-adjoint operators
$A = \mathrm{diag}(n+1)$ and $B = \mathrm{diag}((n+1)^2)$ ($D(B) \subsetneq D(A) \subsetneq D(C)$),
$C^2$ nonnegative strictly increasing $\psi_2 = \mathtt{lacunaryPsi2}$, and smooth Cauchy solution
`lacunaryBeamTrajectory`, exact discrete solutions exist for every $n > 1$, yet the $O(\tau^2)$
convergence estimate fails for every constant $c > 0$. -/
theorem not_convergence_order_two_of_contDiffOn_two :
    let C : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ.[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := LinearMap.id.toPMap ⊤
    let φ₀ := lacunaryBeamTrajectory 0
    let φ₁ := derivWithin lacunaryBeamTrajectory (Icc 0 1) 0
    let φ₂ := iteratedDerivWithin 2 lacunaryBeamTrajectory (Icc 0 1) 0
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      natSqShiftDiag.domain < natLinShiftDiag.domain ∧ natLinShiftDiag.domain < C.domain ∧
      ContDiffOn ℝ 2 lacunaryPsi2 (Ici 0) ∧ (∀ s ≥ 0, 0 ≤ lacunaryPsi2 s) ∧
      StrictMono lacunaryPsi2 ∧
      IsBallCauchySolution natLinShiftDiag natSqShiftDiag C 0 0 0 lacunaryPsi2 0 1 1 1 φ₀ φ₁
        lacunaryBeamForcing lacunaryBeamTrajectory ∧
      (∀ (n : ℕ), 1 < n → ∃ v : ℕ → lp (fun _ : ℕ ↦ ℝ) 2,
        v 0 = φ₀ ∧ v 1 = taylorStepOne ((1 : ℝ) / (n : ℝ)) φ₀ φ₁ φ₂ ∧
          IsBallDiscreteSolution natLinShiftDiag natSqShiftDiag C 0 0 0 lacunaryPsi2 0 1 1
            ((1 : ℝ) / (n : ℝ)) n v
            (fun k ↦ lacunaryBeamForcing (gridPoint ((1 : ℝ) / (n : ℝ)) k))) ∧
      ¬ ∃ c > 0, ∀ {n : ℕ}, 1 < n →
        ∃ (v : ℕ → lp (fun _ : ℕ ↦ ℝ) 2)
          (hv : IsBallDiscreteSolution natLinShiftDiag natSqShiftDiag C 0 0 0 lacunaryPsi2 0 1 1
            ((1 : ℝ) / (n : ℝ)) n v
            (fun k ↦ lacunaryBeamForcing (gridPoint ((1 : ℝ) / (n : ℝ)) k))),
          v 0 = φ₀ ∧ v 1 = taylorStepOne ((1 : ℝ) / (n : ℝ)) φ₀ φ₁ φ₂ ∧
            ∀ (k : ℕ) (hk : k ∈ Icc 1 (n - 1)),
              let τ := (1 : ℝ) / (n : ℝ)
              let z : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 :=
                fun j ↦ lacunaryBeamTrajectory (gridPoint τ j) - v j
              let hzBh : z (k + 1) ∈ (natSqShiftDiag.posRpow (1 / 2)).domain :=
                (natSqShiftDiag.posRpow (1 / 2)).domain.sub_mem
                  (natSqShiftDiag.domain_le_posRpow_half isSelfAdjoint_natSqShiftDiag zero_lt_one
                    hasLowerBound_natSqShiftDiag (lacunaryBeamTrajectory_mem_domain_B _))
                  (hv.mem_posRpow_half_B isSelfAdjoint_natSqShiftDiag zero_lt_one
                    hasLowerBound_natSqShiftDiag (by have := mem_Icc.mp hk; omega))
              ‖natSqShiftDiag.posRpow (1 / 2) ⟨z (k + 1), hzBh⟩‖ +
                ‖forwardDiff τ z k‖ ≤ c * τ ^ 2 := by
  intro C φ₀ φ₁ φ₂
  obtain ⟨hsol, _, hu_cd3, _, hu''B, L_Bu2, hlip_Bu2⟩ := isBallCauchySolution_lacunaryBeam
  refine ⟨not_finiteDimensional_lp_two_real, natSqShiftDiag_domain_lt_natLinShiftDiag_domain,
    lt_top_iff_ne_top.mpr natLinShiftDiag_domain_ne_top, contDiffOn_lacunaryPsi2,
    fun _ hs ↦ lacunaryPsi2_nonneg hs, strictMono_lacunaryPsi2, hsol,
    fun _ hn ↦ exists_isBallDiscreteSolution_lacunaryBeam hn, ?_⟩
  rintro ⟨c, hc_pos, hconv⟩
  obtain ⟨C_init, hC_init, hinit⟩ := exists_taylorStepOne_error_le isSelfAdjoint_natSqShiftDiag
    zero_lt_one hasLowerBound_natSqShiftDiag zero_lt_one hu_cd3 (fun _ _ ↦ smul_e₀_mem_B _)
    (fun t ht ↦ by rw [beam_profile_derivs.2.1 t ht]; exact smul_e₀_mem_B _) hu''B hlip_Bu2
  obtain ⟨C_rem, hC_rem, hinner_res⟩ := exists_inner_truncationResidual_lacunary_le
  let K : ℝ := max c C_init; have hK_pos : 0 < K := lt_max_of_lt_left hc_pos
  let RK : ℝ := max 2 ((2 + K) ^ 2); have hRK_pos : 0 < RK := by dsimp [RK]; positivity
  obtain ⟨Lψ, hLψ, hlip_ψ⟩ := exists_lip_of_contDiffOn_one hRK_pos
    ((contDiffOn_lacunaryPsi2.of_le one_le_two).mono (fun _ hs ↦ hs.1))
  let C_δ : ℝ := Lψ * (K * (4 + K))
  let C_tot : ℝ := 5 * K + 5 * C_δ + Lψ * (1 + K * (4 + K)) * K
  obtain ⟨M₀, hM₀⟩ := pow_unbounded_of_one_lt (max C_rem (2 * C_tot)) (by norm_num : (1 : ℝ) < 20)
  let M := max M₀ 1; have hM : 1 ≤ M := le_max_right _ _
  have h20M : max C_rem (2 * C_tot) < (20 : ℝ) ^ M :=
    hM₀.trans_le (pow_le_pow_right₀ (by norm_num) (le_max_left _ _))
  let n : ℕ := 400 ^ M; let τ : ℝ := (1 : ℝ) / (n : ℝ)
  have hn_ge400 : 400 ≤ n := le_trans (by norm_num : 400 ≤ 400 ^ 1)
    (Nat.pow_le_pow_right (by norm_num) hM)
  have hn_gt : 1 < n := by omega
  have hn_pos : 0 < n := by omega
  have hτ_pos : 0 < τ := div_pos zero_lt_one (Nat.cast_pos.mpr hn_pos)
  have hτ_le1 : τ ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn_pos) (by positivity)
  have h_nτ : (n : ℝ) * τ = 1 := mul_one_div_cancel (Nat.cast_ne_zero.mpr hn_pos.ne')
  obtain ⟨v, hv, hv0, hv1, hth⟩ := hconv hn_gt
  have hu_ex := isBallDiscreteSolution_grid_of_cauchy zero_le_one hn_gt hsol
  let z : ℕ → H₀ := fun j ↦ lacunaryBeamTrajectory (gridPoint τ j) - v j
  let ξ : ℕ → ℝ := fun j ↦ ⟪e₀, z j⟫_ℝ
  have hz0 : z 0 = 0 := by simp [z, gridPoint_zero, hv0, φ₀]
  have hz1_eq : z 1 = lacunaryBeamTrajectory τ - taylorStepOne τ φ₀ φ₁ φ₂ := by
    simp [z, gridPoint_def, hv1, τ]
  obtain ⟨_, _, hz1_Bh, hz1_fd, _⟩ := hinit hτ_pos hτ_le1
  have hz_Ah_le : ∀ j (hj : j ≤ n),
      let hzj : z j ∈ (natLinShiftDiag.posRpow (1 / 2)).domain :=
        (natLinShiftDiag.posRpow (1 / 2)).domain.sub_mem
          (hu_ex.mem_posRpow_half_A hj) (hv.mem_posRpow_half_A hj)
      ‖z j‖ ≤ K * τ ^ 2 ∧ ‖natLinShiftDiag.posRpow (1 / 2) ⟨z j, hzj⟩‖ ≤ K * τ ^ 2 := by
    intro j hj hzj
    have hzj_B : z j ∈ natSqShiftDiag.domain :=
      natSqShiftDiag.domain.sub_mem (smul_e₀_mem_B _) (hv.mem_domain_B hj)
    have hzj_A : z j ∈ natLinShiftDiag.domain :=
      natSqShiftDiag_domain_lt_natLinShiftDiag_domain.le hzj_B
    have hBh_bd : ‖natSqShiftDiag.posRpow (1 / 2) ⟨z j,
        natSqShiftDiag.domain_le_posRpow_half isSelfAdjoint_natSqShiftDiag zero_lt_one
          hasLowerBound_natSqShiftDiag hzj_B⟩‖ ≤ K * τ ^ 2 := by
      rcases j with _ | _ | j'
      · have h0 : (⟨z 0, natSqShiftDiag.domain_le_posRpow_half isSelfAdjoint_natSqShiftDiag
            zero_lt_one hasLowerBound_natSqShiftDiag hzj_B⟩ :
            (natSqShiftDiag.posRpow (1 / 2)).domain) = 0 := Subtype.ext hz0
        rw [h0, (natSqShiftDiag.posRpow (1 / 2)).map_zero, norm_zero]; positivity
      · convert hz1_Bh.trans (by
          calc C_init * τ ^ 3 ≤ C_init * τ ^ 2 :=
                mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg τ]) hC_init.le
            _ ≤ K * τ ^ 2 := mul_le_mul_of_nonneg_right (le_max_right c C_init) (sq_nonneg τ))
          using 2
        exact congrArg (natSqShiftDiag.posRpow (1 / 2)) (Subtype.ext hz1_eq)
      · exact (le_add_of_nonneg_right (norm_nonneg (forwardDiff τ z (j' + 1)))).trans
          ((hth (j' + 1) ⟨by omega, by omega⟩).trans
            (mul_le_mul_of_nonneg_right (le_max_left c C_init) (sq_nonneg τ)))
    have hnorm_z : ‖z j‖ ≤ K * τ ^ 2 := by
      have h1 := natSqShiftDiag.norm_le_inv_rpow_mul_norm_posRpow isSelfAdjoint_natSqShiftDiag
        zero_lt_one hasLowerBound_natSqShiftDiag (by norm_num : (0 : ℝ) ≤ 1 / 2) ⟨z j,
        natSqShiftDiag.domain_le_posRpow_half isSelfAdjoint_natSqShiftDiag zero_lt_one
          hasLowerBound_natSqShiftDiag hzj_B⟩
      rw [Real.one_rpow, one_mul] at h1; exact h1.trans hBh_bd
    have hA_eq_Bh : ‖natLinShiftDiag ⟨z j, hzj_A⟩‖ ≤ K * τ ^ 2 := by
      rw [(LinearPMap.ext_iff.mp natLinShiftDiag_eq_posRpow_half).2]; exact hBh_bd
    have hAh_le : ‖natLinShiftDiag.posRpow (1 / 2) ⟨z j, hzj⟩‖ ≤ K * τ ^ 2 := by
      have h2 := norm_posRpow_half_le_one_div_sqrt_mul_norm isSelfAdjoint_natLinShiftDiag
        zero_lt_one hasLowerBound_natLinShiftDiag ⟨z j, hzj_A⟩
      rw [Real.sqrt_one, div_one, one_mul] at h2; exact h2.trans hA_eq_Bh
    exact ⟨hnorm_z, hAh_le⟩
  have hξ_bd : ∀ j ≤ n, |ξ j| ≤ K * τ ^ 2 := fun j hj ↦
    (abs_real_inner_le_norm e₀ (z j)).trans (by rw [norm_e₀, one_mul]; exact (hz_Ah_le j hj).1)
  have hfd_bd : ∀ k ≤ n - 1, |forwardDiff τ ξ k| ≤ K * τ ^ 2 := fun k hk ↦ by
    have hlin : forwardDiff τ ξ k = ⟪e₀, forwardDiff τ z k⟫_ℝ := by
      rw [forwardDiff_def, forwardDiff_def, real_inner_smul_right, inner_sub_right]
      simp only [ξ, smul_eq_mul]
    rw [hlin]
    refine (abs_real_inner_le_norm e₀ _).trans (by
      rw [norm_e₀, one_mul]
      rcases k with _ | k'
      · rw [forwardDiff_def, hz0, sub_zero, hz1_eq]
        exact hz1_fd.trans (mul_le_mul_of_nonneg_right (le_max_right c C_init) (sq_nonneg τ))
      · exact (le_add_of_nonneg_left (norm_nonneg _)).trans
          ((hth (k' + 1) ⟨by omega, hk⟩).trans
            (mul_le_mul_of_nonneg_right (le_max_left c C_init) (sq_nonneg τ))))
  let γ_grid : ℕ → ℝ := fun j ↦
    if hj : j ≤ n then ‖natLinShiftDiag.posRpow (1 / 2) ⟨v j, hv.mem_posRpow_half_A hj⟩‖ ^ 2 else 0
  have hζγ : ∀ j ≤ n,
      1 + (j : ℝ) * τ ∈ Icc 0 RK ∧ γ_grid j ∈ Icc 0 RK ∧
      |(1 + (j : ℝ) * τ) - γ_grid j| ≤ K * (4 + K) * τ ^ 2 ∧
      |lacunaryPsi2 (1 + (j : ℝ) * τ) - lacunaryPsi2 (γ_grid j)| ≤ Lψ * (K * (4 + K)) * τ ^ 2 := by
    intro j hj
    have hj_t : (j : ℝ) * τ ≤ 1 := by
      rw [← gridPoint_def]; exact (gridPoint_mem_Icc zero_le_one hn_pos hj).2
    have hζ_mem : 1 + (j : ℝ) * τ ∈ Icc 0 RK :=
      ⟨by positivity, (by linarith : 1 + (j : ℝ) * τ ≤ 2).trans (le_max_left 2 _)⟩
    let hu_j := hu_ex.mem_posRpow_half_A hj
    let hv_j := hv.mem_posRpow_half_A hj
    let a_norm := ‖natLinShiftDiag.posRpow (1 / 2) ⟨lacunaryBeamTrajectory (gridPoint τ j), hu_j⟩‖
    let b_norm := ‖natLinShiftDiag.posRpow (1 / 2) ⟨v j, hv_j⟩‖
    have ha_sq : a_norm ^ 2 = 1 + (j : ℝ) * τ := by
      dsimp [a_norm]
      rw [norm_sq_Ahalf_eq_sq (lacunaryBeamTrajectory_def (gridPoint τ j)), gridPoint_def,
        Real.sq_sqrt (by positivity)]
    have ha_le2 : a_norm ≤ 2 := by
      nlinarith [norm_nonneg (natLinShiftDiag.posRpow (1 / 2)
        ⟨lacunaryBeamTrajectory (gridPoint τ j), hu_j⟩)]
    have hab_diff : |a_norm - b_norm| ≤ K * τ ^ 2 := by
      have hsub_op :
          natLinShiftDiag.posRpow (1 / 2) ⟨lacunaryBeamTrajectory (gridPoint τ j), hu_j⟩ -
            natLinShiftDiag.posRpow (1 / 2) ⟨v j, hv_j⟩ =
            natLinShiftDiag.posRpow (1 / 2)
              ⟨z j, (natLinShiftDiag.posRpow (1 / 2)).domain.sub_mem hu_j hv_j⟩ := by
        rw [← (natLinShiftDiag.posRpow (1 / 2)).map_sub]; rfl
      exact (abs_norm_sub_norm_le _ _).trans (hsub_op ▸ (hz_Ah_le j hj).2)
    have hb_le : b_norm ≤ 2 + K := by
      have hτ2_le1 : τ ^ 2 ≤ 1 := by nlinarith
      have hKτ2 : K * τ ^ 2 ≤ K := by nlinarith
      linarith [(abs_le.mp hab_diff).1]
    have hγ_eq : γ_grid j = b_norm ^ 2 := by simp [γ_grid, hj, b_norm]
    have hγ_mem : γ_grid j ∈ Icc 0 RK := ⟨by rw [hγ_eq]; positivity,
      (hγ_eq ▸ pow_le_pow_left₀ (norm_nonneg _) hb_le 2).trans (le_max_right 2 _)⟩
    have hdiff_sq : |(1 + (j : ℝ) * τ) - γ_grid j| ≤ K * (4 + K) * τ ^ 2 := by
      rw [← ha_sq, hγ_eq, show a_norm ^ 2 - b_norm ^ 2 = (a_norm - b_norm) * (a_norm + b_norm) by
          ring, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact (mul_le_mul hab_diff (by linarith : a_norm + b_norm ≤ 4 + K) (by positivity)
        (by positivity)).trans_eq (by ring)
    exact ⟨hζ_mem, hγ_mem, hdiff_sq, (hlip_ψ _ hζ_mem _ hγ_mem).trans
      ((mul_le_mul_of_nonneg_left hdiff_sq hLψ).trans_eq (by ring))⟩
  let m : ℕ := n - 1
  have hmτ_le : τ * (m : ℝ) ≤ 1 := by
    have hm_le : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
    calc τ * (m : ℝ) ≤ τ * (n : ℝ) := mul_le_mul_of_nonneg_left hm_le hτ_pos.le
      _ = 1 := by rw [mul_comm, h_nτ]
  have hsum_lower : τ * ∑ j ∈ Finset.range m,
      ⟪e₀, truncationResidual natLinShiftDiag natSqShiftDiag 0 0 lacunaryPsi2 0 1 1 1
        lacunaryBeamTrajectory n (j + 1)⟫_ℝ ≤ -3 * ((8000 : ℝ) ^ M)⁻¹ + C_rem * τ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.range m) fun j hj ↦
        hinner_res (M := M) (k := j + 1) hM (by omega)
          (by have := Finset.mem_range.mp hj; dsimp only [m, n] at this; omega)) hτ_pos.le
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc] at h1
    have hmτ_ge : 3 / 4 ≤ τ * (m : ℝ) := by
      have hm_eq : (m : ℝ) = (n : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ n)
      have hn4 : (400 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge400
      have hτ400 : τ ≤ 1 / 400 := by
        dsimp [τ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      rw [hm_eq, mul_sub, mul_one, mul_comm τ (n : ℝ), h_nτ]; linarith
    have hterm1 : τ * (m : ℝ) * (-4 * ((8000 : ℝ) ^ M)⁻¹) ≤ -3 * ((8000 : ℝ) ^ M)⁻¹ := by
      nlinarith [show 0 ≤ ((8000 : ℝ) ^ M)⁻¹ by positivity]
    have hterm2 : τ * (m : ℝ) * (C_rem * τ ^ 2) ≤ C_rem * τ ^ 2 :=
      (mul_le_mul_of_nonneg_right hmτ_le (by positivity)).trans_eq (one_mul _)
    linarith [h1.trans_eq (mul_add (τ * (m : ℝ)) _ _)]
  have htotal_upper : -(C_tot + K) * τ ^ 2 ≤ τ * ∑ j ∈ Finset.range m,
      ⟪e₀, truncationResidual natLinShiftDiag natSqShiftDiag 0 0 lacunaryPsi2 0 1 1 1
        lacunaryBeamTrajectory n (j + 1)⟫_ℝ := by
    rw [neg_mul]; dsimp only [C_tot, C_δ, τ, m]
    exact neg_bound_sum_of_step_diff (n := n) (by omega) hK_pos hLψ hlip_ψ hξ_bd hfd_bd hζγ
      (fun k hk₁ hk₂ ↦ inner_truncationResidual_sub_discrete hn_gt hv hk₁ hk₂)
  let σ : ℝ := ((20 : ℝ) ^ M)⁻¹; have hσ_pos : 0 < σ := by dsimp [σ]; positivity
  obtain ⟨hτ_σ, h8_σ⟩ := pow_identities M
  have hcomb : 3 * σ ^ 3 ≤ (C_rem + C_tot + K) * σ ^ 4 := by
    have h1 : -(C_tot + K) * τ ^ 2 ≤ -3 * ((8000 : ℝ) ^ M)⁻¹ + C_rem * τ ^ 2 :=
      htotal_upper.trans hsum_lower
    dsimp only [τ, n] at h1; rw [hτ_σ, h8_σ, show (σ ^ 2) ^ 2 = σ ^ 4 by ring] at h1; linarith
  have hK_le : K ≤ C_tot := by
    have h1 : 0 ≤ C_δ := by dsimp [C_δ]; positivity
    have h2 : 0 ≤ Lψ * (1 + K * (4 + K)) * K := by positivity
    dsimp only [C_tot]; linarith
  have hσ_lt : (C_rem + C_tot + K) * σ < 3 := by
    have hsum_lt : C_rem + C_tot + K < 3 * (20 : ℝ) ^ M := by
      linarith [(le_max_left _ _).trans_lt h20M, (le_max_right _ _).trans_lt h20M]
    dsimp [σ]; rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]; exact hsum_lt
  have hcontra : (C_rem + C_tot + K) * σ ^ 4 < 3 * σ ^ 3 := by
    rw [show (C_rem + C_tot + K) * σ ^ 4 = ((C_rem + C_tot + K) * σ) * σ ^ 3 by ring]
    exact mul_lt_mul_of_pos_right hσ_lt (pow_pos hσ_pos 3)
  linarith

end LacunaryCounterexample

end Papers.arxiv_2201_12345

end
