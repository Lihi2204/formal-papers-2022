module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eloy Garcia, Isaac Weintraub, David W.
   Casbeer, Meir Pachter, "Optimal Strategies for the Game of Protecting a Plane in 3-D",
   arXiv:2202.01826v1, https://arxiv.org/abs/2202.01826. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_01826.Defs
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Order of Preference and Straight-Line Optimal Trajectories

Formalizes Section II of `arXiv:2202.01826v1`: the Type $E$ order of
preference, the control Hamiltonian saddle-point characterization on the
unit velocity sphere, and Theorem 1 proving that optimal headings are
constant and optimal trajectories are straight lines.

## Main declarations

- `prefersE_chain_of_lt`, `prefersP_chain_of_lt`, `prefersP_iff_prefersE_swap`,
  `isStrictOrder_prefersE`, `isStrictOrder_prefersP`: Type $E$ preference order properties.
- `hamiltonian_eq_coord_sum`, `hamiltonian_fderiv_state_zero`: coordinate expansion of
  `ℋ` and vanishing state gradient `∂ℋ/∂x = 0`.
- `evader_hamiltonian_min_iff`, `pursuer_hamiltonian_max_iff`,
  `optimal_control_unique_of_nonzero_costate`: pointwise Pontryagin saddle-point control laws
  on `𝒰 = {u ∈ ℝ³ | ‖u‖₂ = 1}`.
- `optimal_headings_const_and_straight_lines`: Theorem 1, proving constant
  co-states, constant optimal headings `u_E(t) = u_E(t_0)` and `u_i(t) = u_i(t_0)`, and
  straight-line trajectories `x_E(t) = x_E(t_0) + (t - t_0) u_E(t_0)` and
  `x_i(t) = x_i(t_0) + (t - t_0) u_i(t_0)`.

## Source correspondence

- `GPlane3D.tex`: Section II (Definition 1, Theorem 1, lines 173–204).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_01826

/-! ### Type E Order of Preference -/

/-- For terminating payoffs `ζ_a < ζ_b`, the evader strictly prefers `ζ_a` to `ζ_b` and
prefers every terminating outcome to non-termination `Υ`. -/
theorem prefersE_chain_of_lt {ζa ζb : ℝ} (h : ζa < ζb) :
    PrefersE (.terminating ζa) (.terminating ζb) ∧
      PrefersE (.terminating ζb) .nonTerminating :=
  ⟨(prefersE_terminating_terminating ζa ζb).mpr h, prefersE_terminating_nonTerminating ζb⟩

/-- For terminating payoffs `ζ_a < ζ_b`, the pursuers strictly prefer non-termination `Υ` to
every terminating outcome and prefer larger terminal separation `ζ_b` to `ζ_a`. -/
theorem prefersP_chain_of_lt {ζa ζb : ℝ} (h : ζa < ζb) :
    PrefersP .nonTerminating (.terminating ζb) ∧
      PrefersP (.terminating ζb) (.terminating ζa) :=
  ⟨prefersP_nonTerminating_terminating ζb, (prefersP_terminating_terminating ζb ζa).mpr h⟩

/-- The pursuers' strict preference relation is the exact dual of the evader's strict preference
relation in a Type `E` game. -/
theorem prefersP_iff_prefersE_swap (o₁ o₂ : GameOutcome) :
    PrefersP o₁ o₂ ↔ PrefersE o₂ o₁ := by
  cases o₁ <;> cases o₂ <;> simp

/-- `PrefersE` is a strict partial order on `GameOutcome`. -/
theorem isStrictOrder_prefersE : IsStrictOrder GameOutcome PrefersE where
  irrefl o := by
    cases o <;> simp
  trans o₁ o₂ o₃ h₁₂ h₂₃ := by
    cases o₁ <;> cases o₂ <;> cases o₃ <;> simp_all
    linarith

/-- `PrefersP` is a strict partial order on `GameOutcome`. -/
theorem isStrictOrder_prefersP : IsStrictOrder GameOutcome PrefersP where
  irrefl o := by
    cases o <;> simp
  trans o₁ o₂ o₃ h₁₂ h₂₃ := by
    cases o₁ <;> cases o₂ <;> cases o₃ <;> simp_all
    linarith

private example :
    ∃ x : State, x ∈ terminationSet ∧ ¬ (∃ i : Fin 3, x.2 i = x.1) ∧ x.1 2 = 0 := by
  refine ⟨(!₂[0, 0, 0], fun _ ↦ !₂[1, 0, 1]), ?_, ?_, by simp⟩
  · rw [mem_terminationSet_iff]; right; simp
  · rintro ⟨i, hi⟩
    have h0 := congrArg (fun p : Point3 ↦ p 0) hi
    simp at h0

private example :
    ∃ x : State, x ∈ terminationSet ∧ (∃ i : Fin 3, x.2 i = x.1) ∧ x.1 2 ≠ 0 := by
  refine ⟨(!₂[0, 0, 1], fun _ ↦ !₂[0, 0, 1]), ?_, ⟨0, rfl⟩, by simp⟩
  rw [mem_terminationSet_iff]; left; exact ⟨0, rfl⟩

/-! ### Hamiltonian Saddle-Point Characterization and Straight-Line Trajectories -/

/-- Cartesian coordinate expansion of the control Hamiltonian. -/
theorem hamiltonian_eq_coord_sum (lam : State) (uE : Point3) (uP : Fin 3 → Point3) :
    hamiltonian lam uE uP =
      lam.1 0 * uE 0 + lam.1 1 * uE 1 + lam.1 2 * uE 2 +
      ∑ i : Fin 3, (lam.2 i 0 * uP i 0 + lam.2 i 1 * uP i 1 + lam.2 i 2 * uP i 2) := by
  simp only [hamiltonian_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fin.sum_univ_three]
  ring

/-- Because `ℋ` does not depend on the state `x`, its Fréchet derivative with respect to `x`
vanishes identically: `∂ℋ/∂x = 0`. -/
theorem hamiltonian_fderiv_state_zero (lam : State) (uE : Point3) (uP : Fin 3 → Point3)
    (x : State) :
    HasFDerivAt (fun _ : State ↦ hamiltonian lam uE uP) (0 : State →L[ℝ] ℝ) x :=
  hasFDerivAt_const _ x

private lemma eq_const_of_hasDerivAt_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t₀ tf : ℝ} (ht : t₀ ≤ tf) {f : ℝ → E}
    (hf : ∀ t ∈ Set.Icc t₀ tf, HasDerivAt f 0 t) :
    ∀ t ∈ Set.Icc t₀ tf, f t = f t₀ := by
  by_cases hsingle : t₀ = tf
  · subst hsingle
    simp
  · have hlt : t₀ < tf := lt_of_le_of_ne ht hsingle
    have hdiff : DifferentiableOn ℝ f (Set.Icc t₀ tf) := fun t ht' ↦
      (hf t ht').differentiableAt.differentiableWithinAt
    have hzero : ∀ t ∈ Set.Icc t₀ tf, fderivWithin ℝ f (Set.Icc t₀ tf) t = 0 := by
      intro t ht'
      rw [(hf t ht').hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hlt t ht')]
      simp
    exact fun t ht' ↦ Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (convex_Icc t₀ tf)
      hdiff hzero ht' (Set.left_mem_Icc.mpr ht)

/-- Any co-state trajectory solving `dλ/dt = -∂ℋ/∂x = 0` on a connected time interval `[t₀, t_f]`
is constant: `λ(t) = λ(t₀)`. -/
theorem costate_const_of_deriv_eq_zero {t₀ tf : ℝ} (ht : t₀ ≤ tf)
    {lam : ℝ → State} (hlam : ∀ t ∈ Set.Icc t₀ tf, HasDerivAt lam 0 t) :
    ∀ t ∈ Set.Icc t₀ tf, lam t = lam t₀ :=
  eq_const_of_hasDerivAt_Icc ht hlam

private lemma neg_inv_norm_smul_mem_controlSet {v : Point3} (hv : v ≠ 0) :
    (-(‖v‖)⁻¹ • v) ∈ controlSet := by
  rw [mem_controlSet_iff, norm_smul, norm_neg, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

private lemma inv_norm_smul_mem_controlSet {v : Point3} (hv : v ≠ 0) :
    ((‖v‖)⁻¹ • v) ∈ controlSet := by
  rw [mem_controlSet_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- Over the unit sphere `𝒰 = {u ∈ ℝ³ | ‖u‖₂ = 1}`, for nonzero `λ_E`, the linear functional
`u_E ↦ ⟨λ_E, u_E⟩` is uniquely minimized at `u_E^* = -λ_E / ‖λ_E‖₂`. -/
theorem evader_hamiltonian_min_iff {lamE uE : Point3} (hlam : lamE ≠ 0) (hu : uE ∈ controlSet) :
    (∀ uE' ∈ controlSet, inner ℝ lamE uE ≤ inner ℝ lamE uE') ↔
      uE = -(‖lamE‖)⁻¹ • lamE := by
  have hnorm : ‖lamE‖ ≠ 0 := norm_ne_zero_iff.mpr hlam
  have hopt_mem : (-(‖lamE‖)⁻¹ • lamE) ∈ controlSet := neg_inv_norm_smul_mem_controlSet hlam
  have hopt_val : inner ℝ lamE (-(‖lamE‖)⁻¹ • lamE) = -‖lamE‖ := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  constructor
  · intro hmin
    have hle : inner ℝ lamE uE ≤ -‖lamE‖ := by
      have h := hmin (-(‖lamE‖)⁻¹ • lamE) hopt_mem
      rw [hopt_val] at h
      exact h
    have hdist_sq : ‖uE - (-(‖lamE‖)⁻¹ • lamE)‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, (mem_controlSet_iff uE).mp hu, (mem_controlSet_iff _).mp hopt_mem,
        inner_smul_right, real_inner_comm]
      have hscaled : (-(‖lamE‖)⁻¹) * inner ℝ lamE uE ≥ (-(‖lamE‖)⁻¹) * (-‖lamE‖) :=
        mul_le_mul_of_nonpos_left hle (neg_nonpos.mpr (inv_nonneg.mpr (norm_nonneg _)))
      have hsimp : (-(‖lamE‖)⁻¹) * (-‖lamE‖) = 1 := by field_simp
      linarith
    have hdist_zero : ‖uE - (-(‖lamE‖)⁻¹ • lamE)‖ = 0 :=
      le_antisymm (by nlinarith [norm_nonneg (uE - (-(‖lamE‖)⁻¹ • lamE))]) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hdist_zero)
  · rintro rfl uE' hu'
    rw [hopt_val]
    have hcs : |inner ℝ lamE uE'| ≤ ‖lamE‖ * ‖uE'‖ := abs_real_inner_le_norm lamE uE'
    rw [(mem_controlSet_iff uE').mp hu', mul_one] at hcs
    linarith [(abs_le.mp hcs).1]

/-- Over the unit sphere `𝒰 = {u ∈ ℝ³ | ‖u‖₂ = 1}`, for nonzero `λ_i`, the linear functional
`u_i ↦ ⟨λ_i, u_i⟩` is uniquely maximized at `u_i^* = λ_i / ‖λ_i‖₂`. -/
theorem pursuer_hamiltonian_max_iff {lamP uP : Point3} (hlam : lamP ≠ 0) (hu : uP ∈ controlSet) :
    (∀ uP' ∈ controlSet, inner ℝ lamP uP' ≤ inner ℝ lamP uP) ↔
      uP = (‖lamP‖)⁻¹ • lamP := by
  have hnorm : ‖lamP‖ ≠ 0 := norm_ne_zero_iff.mpr hlam
  have hopt_mem : ((‖lamP‖)⁻¹ • lamP) ∈ controlSet := inv_norm_smul_mem_controlSet hlam
  have hopt_val : inner ℝ lamP ((‖lamP‖)⁻¹ • lamP) = ‖lamP‖ := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  constructor
  · intro hmax
    have hge : ‖lamP‖ ≤ inner ℝ lamP uP := by
      have h := hmax ((‖lamP‖)⁻¹ • lamP) hopt_mem
      rw [hopt_val] at h
      exact h
    have hdist_sq : ‖uP - ((‖lamP‖)⁻¹ • lamP)‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, (mem_controlSet_iff uP).mp hu, (mem_controlSet_iff _).mp hopt_mem,
        inner_smul_right, real_inner_comm]
      have hscaled : (‖lamP‖)⁻¹ * ‖lamP‖ ≤ (‖lamP‖)⁻¹ * inner ℝ lamP uP :=
        mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr (norm_nonneg _))
      have hsimp : (‖lamP‖)⁻¹ * ‖lamP‖ = 1 := by field_simp
      linarith
    have hdist_zero : ‖uP - ((‖lamP‖)⁻¹ • lamP)‖ = 0 :=
      le_antisymm (by nlinarith [norm_nonneg (uP - ((‖lamP‖)⁻¹ • lamP))]) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hdist_zero)
  · rintro rfl uP' hu'
    rw [hopt_val]
    have hcs : |inner ℝ lamP uP'| ≤ ‖lamP‖ * ‖uP'‖ := abs_real_inner_le_norm lamP uP'
    rw [(mem_controlSet_iff uP').mp hu', mul_one] at hcs
    exact (abs_le.mp hcs).2

/-- When all co-state vectors `λ_E` and `λ_i` (`i = 1, 2, 3`) are nonzero, the Hamiltonian
saddle-point condition uniquely determines `(u_E, u_1, u_2, u_3)` as unit vectors aligned
with `-λ_E` and `+λ_i`. -/
theorem optimal_control_unique_of_nonzero_costate {lam : State}
    (hlamE : lam.1 ≠ 0) (hlamP : ∀ i : Fin 3, lam.2 i ≠ 0)
    (uE : Point3) (uP : Fin 3 → Point3) :
    IsHamiltonianOptimalControl lam uE uP ↔
      uE = -(‖lam.1‖)⁻¹ • lam.1 ∧ ∀ i : Fin 3, uP i = (‖lam.2 i‖)⁻¹ • lam.2 i := by
  rw [isHamiltonianOptimalControl_def]
  constructor
  · rintro ⟨huE, huP, hmin, hmax⟩
    refine ⟨?_, ?_⟩
    · refine (evader_hamiltonian_min_iff hlamE huE).mp fun uE' huE' ↦ ?_
      have h := hmin uE' huE'
      simp only [hamiltonian_def] at h
      linarith
    · intro i
      refine (pursuer_hamiltonian_max_iff (hlamP i) (huP i)).mp fun uP_i' huP_i' ↦ ?_
      classical
      let uP' : Fin 3 → Point3 := Function.update uP i uP_i'
      have huP' : ∀ j : Fin 3, uP' j ∈ controlSet := fun j ↦ by
        by_cases hj : j = i
        · subst hj; simpa [uP'] using huP_i'
        · simp [uP', hj, huP j]
      have h := hmax uP' huP'
      simp only [hamiltonian_def, uP', Fin.sum_univ_three] at h
      fin_cases i <;> dsimp at h ⊢ <;> simp at h <;> linarith
  · rintro ⟨rfl, huP_eq⟩
    have huE_mem : (-(‖lam.1‖)⁻¹ • lam.1) ∈ controlSet := neg_inv_norm_smul_mem_controlSet hlamE
    have huP_mem : ∀ i : Fin 3, uP i ∈ controlSet := fun i ↦ by
      rw [huP_eq i]
      exact inv_norm_smul_mem_controlSet (hlamP i)
    refine ⟨huE_mem, huP_mem, ?_, ?_⟩
    · intro uE' huE'
      simp only [hamiltonian_def]
      have h := (evader_hamiltonian_min_iff hlamE huE_mem).mpr rfl uE' huE'
      linarith
    · intro uP' huP'
      simp only [hamiltonian_def]
      gcongr with i _
      exact (pursuer_hamiltonian_max_iff (hlamP i) (huP_mem i)).mpr (huP_eq i) (uP' i) (huP' i)

/-- **Theorem 1**: Along any admissible trajectory on `[t₀, t_f]` equipped
with a co-state solution of `dλ/dt = -∂ℋ/∂x = 0` whose initial co-state vectors `λ_E(t₀)` and
`λ_i(t₀)` (`i = 1, 2, 3`) are nonzero and which satisfies pointwise Hamiltonian saddle-point
optimality, the optimal headings `u_E(t)` and `u_i(t)` are constant and the players'
trajectories are straight lines. -/
theorem optimal_headings_const_and_straight_lines {t₀ tf : ℝ} (ht : t₀ ≤ tf)
    {x lam : ℝ → State} {uE : ℝ → Point3} {uP : ℝ → Fin 3 → Point3}
    (hadm : IsAdmissibleTrajectory (Set.Icc t₀ tf) x uE uP)
    (hcostate : ∀ t ∈ Set.Icc t₀ tf, HasDerivAt lam 0 t)
    (hlamE₀ : (lam t₀).1 ≠ 0)
    (hlamP₀ : ∀ i : Fin 3, (lam t₀).2 i ≠ 0)
    (hopt : ∀ t ∈ Set.Icc t₀ tf, IsHamiltonianOptimalControl (lam t) (uE t) (uP t)) :
    (∀ t ∈ Set.Icc t₀ tf, uE t = uE t₀ ∧ ∀ i : Fin 3, uP t i = uP t₀ i) ∧
    (∀ t ∈ Set.Icc t₀ tf,
      (x t).1 = (x t₀).1 + (t - t₀) • uE t₀ ∧
      ∀ i : Fin 3, (x t).2 i = (x t₀).2 i + (t - t₀) • uP t₀ i) := by
  rw [isAdmissibleTrajectory_def] at hadm
  have hlam_const := costate_const_of_deriv_eq_zero ht hcostate
  have ht₀ : t₀ ∈ Set.Icc t₀ tf := Set.left_mem_Icc.mpr ht
  have hu₀ := (optimal_control_unique_of_nonzero_costate hlamE₀ hlamP₀ (uE t₀) (uP t₀)).mp
    (hopt t₀ ht₀)
  have hu_const : ∀ t ∈ Set.Icc t₀ tf, uE t = uE t₀ ∧ ∀ i : Fin 3, uP t i = uP t₀ i := by
    intro t ht'
    have hlam_t := hlam_const t ht'
    have hlamE_t : (lam t).1 ≠ 0 := by simpa [hlam_t] using hlamE₀
    have hlamP_t : ∀ i : Fin 3, (lam t).2 i ≠ 0 := fun i ↦ by simpa [hlam_t] using hlamP₀ i
    have hu_t := (optimal_control_unique_of_nonzero_costate hlamE_t hlamP_t (uE t) (uP t)).mp
      (hopt t ht')
    refine ⟨?_, ?_⟩
    · rw [hu_t.1, hlam_t, ← hu₀.1]
    · intro i
      rw [hu_t.2 i, hlam_t, ← hu₀.2 i]
  refine ⟨hu_const, ?_⟩
  intro t ht'
  refine ⟨?_, ?_⟩
  · have hzero : ∀ s ∈ Set.Icc t₀ tf,
        HasDerivAt (fun r ↦ (x r).1 - (r - t₀) • uE t₀) 0 s := by
      intro s hs
      have h1 : HasDerivAt (fun r ↦ (x r).1) (uE s) s := (hadm s hs).2.2.1
      have h2 : HasDerivAt (fun r : ℝ ↦ (r - t₀) • uE t₀) (uE t₀) s := by
        simpa using ((hasDerivAt_id s).sub_const t₀).smul_const (uE t₀)
      rw [← sub_self (uE s), (hu_const s hs).1]
      rw [← (hu_const s hs).1] at h2 ⊢
      exact h1.sub h2
    have hconst := eq_const_of_hasDerivAt_Icc ht hzero t ht'
    simp only [sub_self, zero_smul, sub_zero] at hconst
    exact sub_eq_iff_eq_add.mp hconst
  · intro i
    have hzero : ∀ s ∈ Set.Icc t₀ tf,
        HasDerivAt (fun r ↦ (x r).2 i - (r - t₀) • uP t₀ i) 0 s := by
      intro s hs
      have h1 : HasDerivAt (fun r ↦ (x r).2 i) (uP s i) s := (hadm s hs).2.2.2 i
      have h2 : HasDerivAt (fun r : ℝ ↦ (r - t₀) • uP t₀ i) (uP t₀ i) s := by
        simpa using ((hasDerivAt_id s).sub_const t₀).smul_const (uP t₀ i)
      rw [← sub_self (uP s i), (hu_const s hs).2 i]
      rw [← (hu_const s hs).2 i] at h2 ⊢
      exact h1.sub h2
    have hconst := eq_const_of_hasDerivAt_Icc ht hzero t ht'
    simp only [sub_self, zero_smul, sub_zero] at hconst
    exact sub_eq_iff_eq_add.mp hconst

end Papers.arxiv_2202_01826
