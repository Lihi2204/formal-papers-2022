module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nataliya A. Balabanova, "A Hamiltonian approach for point vortices on non-orientable surfaces II:
the Klein bottle", arXiv:2202.06175v1, https://arxiv.org/abs/2202.06175.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Papers.arxiv_2202_06175.TwoVortexRegionIII

/-!
# Global Region III ODE Solutions via Strip Energy Barriers (Section 5)

Formalization of energy-barrier trapping and the equal-strength global Region III witness for
Section 5 of `main.tex` (`arXiv:2202.06175v1`, Theorem 5.3,
lines 1027–1044):

- `global_regionIII_of_strip_barrier`: any strip $[\delta_L, \pi - \delta_R] \subset (0, \pi)$
  whose boundary level sets exclude the initial energy $\mathcal{H}_{\mathrm{red}}(\xi_0, 0)$
  produces a global forward `TwoVortexODESolution` on `Set.Ici 0` satisfying all Region III
  dynamical conclusions of `twoVortex_regionIII_ode_dynamics`.
- `twoVortex_regionIII_global_witness`: unconditional global Region III witness at
  $(\Gamma_1, \Gamma_2, C) = (1, 1, 0)$ trapped in $[\pi/4, \pi - \delta_R] \subset (0, \pi)$.

## Main declarations

- `global_regionIII_of_strip_barrier`
- `thetaOneQ_period`, `twoVortex_regionIII_global_witness`

## Source correspondence

- `main.tex` (`arXiv:2202.06175v1`), Section 5, Theorem 5.3
  (lines 1027–1044).

## Source discrepancies

None beyond those documented in `TwoVortexClassification.lean` and `README.md`.
-/

public section

noncomputable section

open Complex Filter Real Topology
open scoped ComplexConjugate Real UpperHalfPlane

namespace Papers.arxiv_2202_06175

private lemma int_shift_add_const' (f : ℝ → ℝ) (c : ℝ) (hstep : ∀ u : ℝ, f (u + c) = f u)
    (v : ℝ) (m : ℤ) : f (v + (m : ℝ) * c) = f v := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show v + ((k + 1 : ℤ) : ℝ) * c = (v + (k : ℕ) * c) + c by push_cast; ring, hstep]
    simpa using ih
  | pred k ih =>
    have hs := hstep (v + ((-(k : ℤ) - 1 : ℤ) : ℝ) * c)
    rw [show v + ((-(k : ℤ) - 1 : ℤ) : ℝ) * c + c = v + ((-(k : ℤ) : ℤ) : ℝ) * c by
      push_cast; ring] at hs
    rw [← hs, ih]

private lemma mod_period_mem_Icc' (v c : ℝ) (hc : 0 < c) :
    v - (⌊v / c⌋ : ℝ) * c ∈ Set.Icc 0 c := by
  have hle : (⌊v / c⌋ : ℝ) * c ≤ v := (le_div_iff₀ hc).mp (Int.floor_le (v / c))
  have hlt : v < ((⌊v / c⌋ : ℝ) + 1) * c := (div_lt_iff₀ hc).mp (Int.lt_floor_add_one (v / c))
  exact ⟨by linarith, by linarith⟩

private lemma re_logDeriv_thetaOne_add_I_mul_half_pi' {u : ℝ} (hu0 : 0 < u) (huπ : u < π)
    (v : ℝ) :
    (logDeriv tauHalf.thetaOne ((u : ℂ) + Complex.I * ((v + π / 2 : ℝ) : ℂ))).re =
      (logDeriv tauHalf.thetaOne ((u : ℂ) + Complex.I * (v : ℂ))).re := by
  have hhalf : UpperHalfPlane.imagAxis (1 / 2) (by norm_num) = tauHalf := rfl
  have hne : tauHalf.thetaOne ((u : ℂ) + Complex.I * (v : ℂ)) ≠ 0 := by
    rw [← hhalf]
    exact UpperHalfPlane.thetaOne_imagAxis_ne_zero_of_mem_Ioo (by norm_num) hu0 huπ
  have harg : (u : ℂ) + Complex.I * ((v + π / 2 : ℝ) : ℂ) =
      ((u : ℂ) + Complex.I * (v : ℂ)) + (π : ℂ) * (tauHalf : ℂ) := by
    rw [coe_tauHalf]; push_cast; ring
  rw [harg, UpperHalfPlane.logDeriv_thetaOne_add_pi_mul_tau tauHalf hne, Complex.add_re]
  simp

private lemma re_logDeriv_thetaOne_add_I_mul_int_half_pi' {u : ℝ} (hu0 : 0 < u) (huπ : u < π)
    (v : ℝ) (k : ℤ) :
    (logDeriv tauHalf.thetaOne
        ((u : ℂ) + Complex.I * ((v + (k : ℝ) * (π / 2) : ℝ) : ℂ))).re =
      (logDeriv tauHalf.thetaOne ((u : ℂ) + Complex.I * (v : ℂ))).re :=
  int_shift_add_const'
    (fun r ↦ (logDeriv tauHalf.thetaOne ((u : ℂ) + Complex.I * (r : ℂ))).re)
    (π / 2) (re_logDeriv_thetaOne_add_I_mul_half_pi' hu0 huπ) v k

private lemma continuousOn_logDeriv_thetaOne_strip' {a' b' : ℝ} (ha' : 0 < a') (hb' : b' < π) :
    ContinuousOn (fun p : ℝ × ℝ ↦
        (logDeriv tauHalf.thetaOne ((p.1 : ℂ) + Complex.I * (p.2 : ℂ))).re)
      (Set.Icc a' b' ×ˢ Set.Icc (0 : ℝ) (π / 2)) := by
  have hhalf : UpperHalfPlane.imagAxis (1 / 2) (by norm_num) = tauHalf := rfl
  have hmap : Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + Complex.I * (p.2 : ℂ)) :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))
  have hd : Continuous (deriv tauHalf.thetaOne) :=
    continuous_iff_continuousAt.mpr fun z ↦
      ((UpperHalfPlane.differentiable_thetaOne tauHalf).analyticAt z).deriv.continuousAt
  have hld : ContinuousOn (fun p : ℝ × ℝ ↦
      logDeriv tauHalf.thetaOne ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)))
      (Set.Icc a' b' ×ˢ Set.Icc (0 : ℝ) (π / 2)) := by
    have hfun : (fun p : ℝ × ℝ ↦
        logDeriv tauHalf.thetaOne ((p.1 : ℂ) + Complex.I * (p.2 : ℂ))) =
        fun p : ℝ × ℝ ↦ deriv tauHalf.thetaOne ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) /
          tauHalf.thetaOne ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) :=
      funext fun p ↦ logDeriv_apply _ _
    rw [hfun]
    refine ((hd.comp hmap).continuousOn.div
      ((UpperHalfPlane.differentiable_thetaOne tauHalf).continuous.comp hmap).continuousOn ?_)
    intro p hp
    rw [← hhalf]
    exact UpperHalfPlane.thetaOne_imagAxis_ne_zero_of_mem_Ioo (by norm_num)
      (lt_of_lt_of_le ha' hp.1.1) (lt_of_le_of_lt hp.1.2 hb')
  exact Complex.continuous_re.comp_continuousOn hld

private lemma re_logDeriv_thetaTwo_eq_neg_thetaOne' (u v : ℝ) :
    (logDeriv tauHalf.thetaTwo ((u : ℂ) + Complex.I * (v : ℂ))).re =
      -(logDeriv tauHalf.thetaOne
          (((π / 2 - u : ℝ) : ℂ) + Complex.I * ((-v : ℝ) : ℂ))).re := by
  have hshift : logDeriv tauHalf.thetaOne
      (((u : ℂ) + Complex.I * (v : ℂ)) + (π : ℂ) / 2) =
      logDeriv tauHalf.thetaTwo ((u : ℂ) + Complex.I * (v : ℂ)) := by
    have hfun : (tauHalf.thetaOne ∘ fun z : ℂ ↦ z + (π : ℂ) / 2) = tauHalf.thetaTwo :=
      funext fun z ↦ (UpperHalfPlane.thetaTwo_def tauHalf z).symm
    have hcomp :=
      (UpperHalfPlane.differentiable_thetaOne tauHalf
        (((u : ℂ) + Complex.I * (v : ℂ)) + π / 2)).hasDerivAt.scomp
        ((u : ℂ) + Complex.I * (v : ℂ)) ((hasDerivAt_id' _).add_const ((π : ℂ) / 2))
    rw [hfun, one_smul] at hcomp
    have hderiv := hcomp.unique (UpperHalfPlane.differentiable_thetaTwo tauHalf _).hasDerivAt
    rw [logDeriv_apply, logDeriv_apply, hderiv, UpperHalfPlane.thetaTwo_def]
  have hpi : logDeriv tauHalf.thetaOne
      (-(((π / 2 - u : ℝ) : ℂ) + Complex.I * ((-v : ℝ) : ℂ)) + (π : ℂ)) =
      logDeriv tauHalf.thetaOne
        (-(((π / 2 - u : ℝ) : ℂ) + Complex.I * ((-v : ℝ) : ℂ))) :=
    UpperHalfPlane.logDeriv_thetaOne_add_pi tauHalf _
  have harg : ((u : ℂ) + Complex.I * (v : ℂ)) + (π : ℂ) / 2 =
      -(((π / 2 - u : ℝ) : ℂ) + Complex.I * ((-v : ℝ) : ℂ)) + (π : ℂ) := by
    push_cast; ring
  rw [← hshift, harg, hpi, UpperHalfPlane.logDeriv_thetaOne_neg, Complex.neg_re]

private lemma logDeriv_thetaTwo_add_pi_mul_tau' {w : ℂ} (hw : tauHalf.thetaTwo w ≠ 0) :
    logDeriv tauHalf.thetaTwo (w + (π : ℂ) * (tauHalf : ℂ)) =
      -2 * Complex.I + logDeriv tauHalf.thetaTwo w := by
  have hfun : (tauHalf.thetaOne ∘ fun u : ℂ ↦ u + (π : ℂ) / 2) = tauHalf.thetaTwo :=
    funext fun u ↦ (UpperHalfPlane.thetaTwo_def tauHalf u).symm
  have hshift : ∀ z : ℂ, logDeriv tauHalf.thetaOne (z + (π : ℂ) / 2) =
      logDeriv tauHalf.thetaTwo z := fun z ↦ by
    have hcomp := (UpperHalfPlane.differentiable_thetaOne tauHalf (z + π / 2)).hasDerivAt.scomp z
      ((hasDerivAt_id' z).add_const ((π : ℂ) / 2))
    rw [hfun, one_smul] at hcomp
    have hderiv := hcomp.unique (UpperHalfPlane.differentiable_thetaTwo tauHalf z).hasDerivAt
    rw [logDeriv_apply, logDeriv_apply, hderiv, UpperHalfPlane.thetaTwo_def]
  have hw1 : tauHalf.thetaOne (w + (π : ℂ) / 2) ≠ 0 := by rwa [← UpperHalfPlane.thetaTwo_def]
  rw [← hshift, ← hshift,
    show w + (π : ℂ) * (tauHalf : ℂ) + (π : ℂ) / 2 =
      (w + (π : ℂ) / 2) + (π : ℂ) * (tauHalf : ℂ) by ring,
    UpperHalfPlane.logDeriv_thetaOne_add_pi_mul_tau tauHalf hw1]

private lemma reducedField_norm_bdd_on_strip {Γ₁ Γ₂ C δ_L δ_R : ℝ} (hΓ₂ : Γ₂ ≠ 0)
    (hL : 0 < δ_L) (hLR : δ_L ≤ π - δ_R) (hR : 0 < δ_R) :
    ∃ M_v ≥ 0, ∀ w : ℂ, w.re ∈ Set.Icc δ_L (π - δ_R) → ‖reducedField Γ₁ Γ₂ C w‖ ≤ M_v := by
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hpi2 : (0 : ℝ) < π / 2 := by positivity
  have hhalf : UpperHalfPlane.imagAxis (1 / 2) (by norm_num) = tauHalf := rfl
  let per₁ : ℝ → ℝ → ℝ := fun u v ↦
    (logDeriv tauHalf.thetaOne ((u : ℂ) + Complex.I * (v : ℂ))).im + 4 * v / π
  let per₂ : ℝ → ℝ → ℝ := fun u v ↦
    (logDeriv tauHalf.thetaTwo ((u : ℂ) + Complex.I * (v : ℂ))).im + 4 * v / π
  have hper₁_shift : ∀ {u : ℝ}, 0 < u → u < π → ∀ v : ℝ, per₁ u (v + π / 2) = per₁ u v := by
    intro u hu0 huπ v
    have hne : tauHalf.thetaOne ((u : ℂ) + Complex.I * (v : ℂ)) ≠ 0 := by
      rw [← hhalf]
      exact UpperHalfPlane.thetaOne_imagAxis_ne_zero_of_mem_Ioo (by norm_num) hu0 huπ
    have harg : (u : ℂ) + Complex.I * ((v + π / 2 : ℝ) : ℂ) =
        ((u : ℂ) + Complex.I * (v : ℂ)) + (π : ℂ) * (tauHalf : ℂ) := by
      rw [coe_tauHalf]; push_cast; ring
    dsimp only [per₁]
    rw [harg, UpperHalfPlane.logDeriv_thetaOne_add_pi_mul_tau tauHalf hne, Complex.add_im]
    have him : (-2 * Complex.I).im = -2 := by simp
    rw [him]
    field_simp [hpi.ne']
    ring
  have hper₂_shift : ∀ {u : ℝ}, 0 < u → u < π / 2 → ∀ v : ℝ, per₂ u (v + π / 2) = per₂ u v := by
    intro u hu0 huπ v
    have hne : tauHalf.thetaTwo ((u : ℂ) + Complex.I * (v : ℂ)) ≠ 0 := by
      have harg : ((u : ℂ) + Complex.I * (v : ℂ)) + (π : ℂ) / 2 =
          ((u + π / 2 : ℝ) : ℂ) + Complex.I * (v : ℂ) := by push_cast; ring
      rw [UpperHalfPlane.thetaTwo_def, harg, ← hhalf]
      exact UpperHalfPlane.thetaOne_imagAxis_ne_zero_of_mem_Ioo (by norm_num)
        (by linarith) (by linarith)
    have harg : (u : ℂ) + Complex.I * ((v + π / 2 : ℝ) : ℂ) =
        ((u : ℂ) + Complex.I * (v : ℂ)) + (π : ℂ) * (tauHalf : ℂ) := by
      rw [coe_tauHalf]; push_cast; ring
    dsimp only [per₂]
    rw [harg, logDeriv_thetaTwo_add_pi_mul_tau' hne, Complex.add_im]
    have him : (-2 * Complex.I).im = -2 := by simp
    rw [him]
    field_simp [hpi.ne']
    ring
  have hper₁_bd : ∀ a' b' : ℝ, 0 < a' → a' ≤ b' → b' < π →
      ∃ M₁ ≥ 0, ∀ u ∈ Set.Icc a' b', ∀ v : ℝ, |per₁ u v| ≤ M₁ := by
    intro a' b' ha' hab' hb'
    let K : Set (ℝ × ℝ) := Set.Icc a' b' ×ˢ Set.Icc (0 : ℝ) (π / 2)
    have hK_c : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hmap : Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + Complex.I * (p.2 : ℂ)) :=
      (Complex.continuous_ofReal.comp continuous_fst).add
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))
    have hd : Continuous (deriv tauHalf.thetaOne) :=
      continuous_iff_continuousAt.mpr fun z ↦
        ((UpperHalfPlane.differentiable_thetaOne tauHalf).analyticAt z).deriv.continuousAt
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ per₁ p.1 p.2) K := by
      have hld : ContinuousOn (fun p : ℝ × ℝ ↦
          logDeriv tauHalf.thetaOne ((p.1 : ℂ) + Complex.I * (p.2 : ℂ))) K := by
        have hfun : (fun p : ℝ × ℝ ↦
            logDeriv tauHalf.thetaOne ((p.1 : ℂ) + Complex.I * (p.2 : ℂ))) =
            fun p : ℝ × ℝ ↦ deriv tauHalf.thetaOne ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) /
              tauHalf.thetaOne ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) :=
          funext fun p ↦ logDeriv_apply _ _
        rw [hfun]
        refine ((hd.comp hmap).continuousOn.div
          ((UpperHalfPlane.differentiable_thetaOne tauHalf).continuous.comp hmap).continuousOn
          fun p hp ↦ ?_)
        rw [← hhalf]
        exact UpperHalfPlane.thetaOne_imagAxis_ne_zero_of_mem_Ioo (by norm_num)
          (lt_of_lt_of_le ha' hp.1.1) (lt_of_le_of_lt hp.1.2 hb')
      exact (Complex.continuous_im.comp_continuousOn hld).add
        ((continuous_const.mul continuous_snd).div_const π).continuousOn
    obtain ⟨M₀, hM₀⟩ := hK_c.exists_bound_of_continuousOn hcont
    refine ⟨max M₀ 0, le_max_right _ _, fun u hu v ↦ ?_⟩
    let k : ℤ := ⌊v / (π / 2)⌋
    let v₀ : ℝ := v - (k : ℝ) * (π / 2)
    have hv₀ : v₀ ∈ Set.Icc (0 : ℝ) (π / 2) := mod_period_mem_Icc' v (π / 2) hpi2
    have heq : per₁ u v = per₁ u v₀ := by
      have hper := int_shift_add_const' (per₁ u) (π / 2)
        (fun w ↦ hper₁_shift (lt_of_lt_of_le ha' hu.1) (lt_of_le_of_lt hu.2 hb') w) v₀ k
      rw [show v = v₀ + (k : ℝ) * (π / 2) by dsimp only [v₀]; ring, hper]
    rw [heq]
    have h_abs : |per₁ u v₀| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ (u, v₀) ⟨hu, hv₀⟩
    exact h_abs.trans (le_max_left _ _)
  have hper₂_bd : ∀ a' b' : ℝ, 0 < a' → a' ≤ b' → b' < π / 2 →
      ∃ M₂ ≥ 0, ∀ u ∈ Set.Icc a' b', ∀ v : ℝ, |per₂ u v| ≤ M₂ := by
    intro a' b' ha' hab' hb'
    let K : Set (ℝ × ℝ) := Set.Icc a' b' ×ˢ Set.Icc (0 : ℝ) (π / 2)
    have hK_c : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hmap : Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + Complex.I * (p.2 : ℂ)) :=
      (Complex.continuous_ofReal.comp continuous_fst).add
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))
    have hd : Continuous (deriv tauHalf.thetaTwo) :=
      continuous_iff_continuousAt.mpr fun z ↦
        ((UpperHalfPlane.differentiable_thetaTwo tauHalf).analyticAt z).deriv.continuousAt
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ per₂ p.1 p.2) K := by
      have hld : ContinuousOn (fun p : ℝ × ℝ ↦
          logDeriv tauHalf.thetaTwo ((p.1 : ℂ) + Complex.I * (p.2 : ℂ))) K := by
        have hfun : (fun p : ℝ × ℝ ↦
            logDeriv tauHalf.thetaTwo ((p.1 : ℂ) + Complex.I * (p.2 : ℂ))) =
            fun p : ℝ × ℝ ↦ deriv tauHalf.thetaTwo ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) /
              tauHalf.thetaTwo ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) :=
          funext fun p ↦ logDeriv_apply _ _
        rw [hfun]
        refine ((hd.comp hmap).continuousOn.div
          ((UpperHalfPlane.differentiable_thetaTwo tauHalf).continuous.comp hmap).continuousOn
          fun p hp ↦ ?_)
        have harg : ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) + (π : ℂ) / 2 =
            ((p.1 + π / 2 : ℝ) : ℂ) + Complex.I * (p.2 : ℂ) := by push_cast; ring
        rw [UpperHalfPlane.thetaTwo_def, harg, ← hhalf]
        exact UpperHalfPlane.thetaOne_imagAxis_ne_zero_of_mem_Ioo (by norm_num)
          (by linarith [hp.1.1]) (by linarith [hp.1.2])
      exact (Complex.continuous_im.comp_continuousOn hld).add
        ((continuous_const.mul continuous_snd).div_const π).continuousOn
    obtain ⟨M₀, hM₀⟩ := hK_c.exists_bound_of_continuousOn hcont
    refine ⟨max M₀ 0, le_max_right _ _, fun u hu v ↦ ?_⟩
    let k : ℤ := ⌊v / (π / 2)⌋
    let v₀ : ℝ := v - (k : ℝ) * (π / 2)
    have hv₀ : v₀ ∈ Set.Icc (0 : ℝ) (π / 2) := mod_period_mem_Icc' v (π / 2) hpi2
    have heq : per₂ u v = per₂ u v₀ := by
      have hper := int_shift_add_const' (per₂ u) (π / 2)
        (fun w ↦ hper₂_shift (lt_of_lt_of_le ha' hu.1) (lt_of_le_of_lt hu.2 hb') w) v₀ k
      rw [show v = v₀ + (k : ℝ) * (π / 2) by dsimp only [v₀]; ring, hper]
    rw [heq]
    have h_abs : |per₂ u v₀| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ (u, v₀) ⟨hu, hv₀⟩
    exact h_abs.trans (le_max_left _ _)
  obtain ⟨M₁, _, hM₁⟩ := hper₁_bd (δ_L / 2) ((π - δ_R) / 2)
    (half_pos hL) (div_le_div_of_nonneg_right hLR (by norm_num)) (by linarith)
  obtain ⟨M₂, _, hM₂⟩ := hper₂_bd (δ_L / 2) ((π - δ_R) / 2)
    (half_pos hL) (div_le_div_of_nonneg_right hLR (by norm_num)) (by linarith)
  obtain ⟨M_r₁, hMr₁⟩ := (isCompact_Icc (a := 0) (b := π / 2)).exists_bound_of_continuousOn
    ((continuous_oneVortexVelX' Γ₁).continuousOn)
  obtain ⟨M_r₂, hMr₂⟩ := (isCompact_Icc (a := 0) (b := π / 2)).exists_bound_of_continuousOn
    ((continuous_oneVortexVelX' Γ₂).continuousOn)
  let B₁ : ℝ := max M_r₁ 0
  let B₂ : ℝ := max M_r₂ 0
  have h1V_bd : ∀ (Γ M_r : ℝ),
      (∀ y ∈ Set.Icc 0 (π / 2), ‖oneVortexVelX Γ y‖ ≤ M_r) →
      ∀ y : ℝ, |oneVortexVelX Γ y| ≤ max M_r 0 := fun Γ M_r hM y ↦ by
    let k : ℤ := ⌊y / (π / 2)⌋
    let y₀ : ℝ := y - (k : ℝ) * (π / 2)
    have hy₀ : y₀ ∈ Set.Icc (0 : ℝ) (π / 2) := mod_period_mem_Icc' y (π / 2) hpi2
    have hper := int_shift_add_const' (oneVortexVelX Γ) (π / 2) (oneVortexVelX_periodic Γ) y₀ k
    rw [show y = y₀ + (k : ℝ) * (π / 2) by dsimp only [y₀]; ring, hper]
    have h_abs : |oneVortexVelX Γ y₀| ≤ M_r := by simpa [Real.norm_eq_abs] using hM y₀ hy₀
    exact h_abs.trans (le_max_left _ _)
  let K_re : Set (ℝ × ℝ) := Set.Icc (δ_L / 2) ((π - δ_R) / 2) ×ˢ Set.Icc (0 : ℝ) (π / 2)
  have hK_re_c : IsCompact K_re := isCompact_Icc.prod isCompact_Icc
  have hre1_c : ContinuousOn (fun p : ℝ × ℝ ↦
      (logDeriv tauHalf.thetaOne ((p.1 : ℂ) + Complex.I * (p.2 : ℂ))).re) K_re :=
    continuousOn_logDeriv_thetaOne_strip' (half_pos hL) (by linarith)
  have hre2_c : ContinuousOn (fun p : ℝ × ℝ ↦
      (logDeriv tauHalf.thetaTwo ((p.1 : ℂ) + Complex.I * (p.2 : ℂ))).re) K_re := by
    have ha' : 0 < π / 2 - (π - δ_R) / 2 := by linarith
    have hb' : π / 2 - δ_L / 2 < π := by linarith
    have hmap : Continuous (fun p : ℝ × ℝ ↦ (π / 2 - p.1, π / 2 - p.2)) :=
      (continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)
    refine ((continuousOn_logDeriv_thetaOne_strip' ha' hb').comp hmap.continuousOn
      fun p hp ↦ ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩,
        ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩⟩).neg.congr fun p hp ↦ ?_
    rw [re_logDeriv_thetaTwo_eq_neg_thetaOne' p.1 p.2]
    simp only [Function.comp_apply, Pi.neg_apply]
    have hp1a : 0 < π / 2 - p.1 := by linarith [hp.1.2, hR]
    have hp1b : π / 2 - p.1 < π := by linarith [hp.1.1, hL]
    rw [show π / 2 - p.2 = -p.2 + π / 2 by ring,
      re_logDeriv_thetaOne_add_I_mul_half_pi' hp1a hp1b (-p.2)]
  obtain ⟨M_re1, hMre1⟩ := hK_re_c.exists_bound_of_continuousOn hre1_c
  obtain ⟨M_re2, hMre2⟩ := hK_re_c.exists_bound_of_continuousOn hre2_c
  let M_y : ℝ := (1 / (4 * π)) * |Γ₂| * (max M_re1 0 + max M_re2 0)
  let M_x : ℝ := (1 / (4 * π)) * (|Γ₁| + |Γ₂|) * (M₁ + M₂) + (B₁ + B₂)
  refine ⟨M_x + M_y, by positivity, fun w hw ↦ ?_⟩
  let u : ℝ := w.re / 2
  let y₁ : ℝ := w.im
  let y₂ : ℝ := (C - Γ₁ * y₁) / Γ₂
  let v₁ : ℝ := (y₁ - y₂) / 2
  let v₂ : ℝ := (y₁ + y₂) / 2
  have hu : u ∈ Set.Icc (δ_L / 2) ((π - δ_R) / 2) := by
    dsimp only [u]
    exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hv₁_per := hM₁ u hu v₁
  have hv₂_per := hM₂ u hu v₂
  have hre_z₂ : reducedZ₂ Γ₁ Γ₂ C w = Complex.I * (y₂ : ℂ) := by
    rw [reducedZ₂_def]
  have h1 : (w - reducedZ₂ Γ₁ Γ₂ C w) / 2 = (u : ℂ) + Complex.I * (v₁ : ℂ) := by
    rw [hre_z₂]; apply Complex.ext <;> simp [u, v₁]; ring
  have h2 : (w - star (reducedZ₂ Γ₁ Γ₂ C w)) / 2 = (u : ℂ) + Complex.I * (v₂ : ℂ) := by
    rw [hre_z₂]; apply Complex.ext <;> simp [u, v₂]; ring
  have h1' : (reducedZ₂ Γ₁ Γ₂ C w - w) / 2 = -((u : ℂ) + Complex.I * (v₁ : ℂ)) := by
    rw [← h1]; ring
  have h2' : (reducedZ₂ Γ₁ Γ₂ C w - star w) / 2 = -star ((u : ℂ) + Complex.I * (v₂ : ℂ)) := by
    have hs : star ((u : ℂ) + Complex.I * (v₂ : ℂ)) = (w.re / 2 : ℂ) - Complex.I * (v₂ : ℂ) := by
      apply Complex.ext <;> simp [u]
    rw [hre_z₂, hs]
    apply Complex.ext <;> simp [v₂] <;> ring
  have him_x₁ : |twoVortexVelX₁ Γ₁ Γ₂ w (reducedZ₂ Γ₁ Γ₂ C w)| ≤
      (1 / (4 * π)) * |Γ₂| * (M₁ + M₂) + B₁ := by
    rw [twoVortexVelX₁_def, h1, h2, hre_z₂]
    have him2 : (Complex.I * (y₂ : ℂ)).im = y₂ := by simp
    have him1 : w.im = y₁ := rfl
    rw [him2, him1]
    have hid : (1 / (4 * π)) * Γ₂ *
        ((logDeriv tauHalf.thetaOne ((u : ℂ) + Complex.I * (v₁ : ℂ))).im -
          (logDeriv tauHalf.thetaTwo ((u : ℂ) + Complex.I * (v₂ : ℂ))).im) -
        (1 / π ^ 2) * Γ₂ * y₂ + oneVortexVelX Γ₁ y₁ =
        (1 / (4 * π)) * Γ₂ * (per₁ u v₁ - per₂ u v₂) + oneVortexVelX Γ₁ y₁ := by
      dsimp only [per₁, per₂, v₁, v₂]
      field_simp [hpi.ne']
      ring
    rw [hid]
    calc |(1 / (4 * π)) * Γ₂ * (per₁ u v₁ - per₂ u v₂) + oneVortexVelX Γ₁ y₁|
        ≤ |(1 / (4 * π)) * Γ₂ * (per₁ u v₁ - per₂ u v₂)| + |oneVortexVelX Γ₁ y₁| :=
          abs_add_le _ _
      _ ≤ (1 / (4 * π)) * |Γ₂| * (|per₁ u v₁| + |per₂ u v₂|) + B₁ := by
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * π))]
          exact add_le_add (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity))
            (h1V_bd Γ₁ M_r₁ hMr₁ y₁)
      _ ≤ (1 / (4 * π)) * |Γ₂| * (M₁ + M₂) + B₁ := by
          gcongr
  have him_x₂ : |twoVortexVelX₂ Γ₁ Γ₂ w (reducedZ₂ Γ₁ Γ₂ C w)| ≤
      (1 / (4 * π)) * |Γ₁| * (M₁ + M₂) + B₂ := by
    rw [twoVortexVelX₂_def, h1', h2', hre_z₂]
    have him2 : (Complex.I * (y₂ : ℂ)).im = y₂ := by simp
    have him1 : w.im = y₁ := rfl
    rw [him2, him1]
    have hid1 : (logDeriv tauHalf.thetaOne (-((u : ℂ) + Complex.I * (v₁ : ℂ)))).im =
        -(logDeriv tauHalf.thetaOne ((u : ℂ) + Complex.I * (v₁ : ℂ))).im := by
      rw [UpperHalfPlane.logDeriv_thetaOne_neg, Complex.neg_im]
    have hid2 : (logDeriv tauHalf.thetaTwo (-star ((u : ℂ) + Complex.I * (v₂ : ℂ)))).im =
        (logDeriv tauHalf.thetaTwo ((u : ℂ) + Complex.I * (v₂ : ℂ))).im := by
      have hc := logDeriv_thetaTwo_conj_of_re_eq_zero re_tauHalf ((u : ℂ) + Complex.I * (v₂ : ℂ))
      have hodd : logDeriv tauHalf.thetaTwo (-star ((u : ℂ) + Complex.I * (v₂ : ℂ))) =
          -logDeriv tauHalf.thetaTwo (star ((u : ℂ) + Complex.I * (v₂ : ℂ))) := by
        have hcomp := (UpperHalfPlane.differentiable_thetaTwo tauHalf
          (-star ((u : ℂ) + Complex.I * (v₂ : ℂ)))).hasDerivAt.comp
            (star ((u : ℂ) + Complex.I * (v₂ : ℂ))) (hasDerivAt_neg _)
        have hfun : (tauHalf.thetaTwo ∘ Neg.neg) = tauHalf.thetaTwo :=
          funext fun z ↦ UpperHalfPlane.thetaTwo_neg tauHalf z
        rw [hfun] at hcomp
        have hd := hcomp.unique (UpperHalfPlane.differentiable_thetaTwo tauHalf _).hasDerivAt
        rw [logDeriv_apply, logDeriv_apply, show deriv tauHalf.thetaTwo
          (-star ((u : ℂ) + Complex.I * (v₂ : ℂ))) =
          -deriv tauHalf.thetaTwo (star ((u : ℂ) + Complex.I * (v₂ : ℂ))) by
            linear_combination -hd, UpperHalfPlane.thetaTwo_neg, neg_div]
      rw [hodd, hc]
      simp
    rw [hid1, hid2]
    have hid : (1 / (4 * π)) * Γ₁ *
        (-(logDeriv tauHalf.thetaOne ((u : ℂ) + Complex.I * (v₁ : ℂ))).im -
          (logDeriv tauHalf.thetaTwo ((u : ℂ) + Complex.I * (v₂ : ℂ))).im) -
        (1 / π ^ 2) * Γ₁ * y₁ + oneVortexVelX Γ₂ y₂ =
        -(1 / (4 * π)) * Γ₁ * (per₁ u v₁ + per₂ u v₂) + oneVortexVelX Γ₂ y₂ := by
      dsimp only [per₁, per₂, v₁, v₂]
      field_simp [hpi.ne']
      ring
    rw [hid]
    calc |-(1 / (4 * π)) * Γ₁ * (per₁ u v₁ + per₂ u v₂) + oneVortexVelX Γ₂ y₂|
        ≤ |-(1 / (4 * π)) * Γ₁ * (per₁ u v₁ + per₂ u v₂)| + |oneVortexVelX Γ₂ y₂| :=
          abs_add_le _ _
      _ ≤ (1 / (4 * π)) * |Γ₁| * (|per₁ u v₁| + |per₂ u v₂|) + B₂ := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * π))]
          exact add_le_add (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity))
            (h1V_bd Γ₂ M_r₂ hMr₂ y₂)
      _ ≤ (1 / (4 * π)) * |Γ₁| * (M₁ + M₂) + B₂ := by gcongr
  have hre_norm_y : |(reducedField Γ₁ Γ₂ C w).im| ≤ M_y := by
    rw [reducedField_im, twoVortexVelY₁_def, h1, h2]
    have hbd1 : |(logDeriv tauHalf.thetaOne ((u : ℂ) + Complex.I * (v₁ : ℂ))).re| ≤
        max M_re1 0 := by
      let k : ℤ := ⌊v₁ / (π / 2)⌋
      let v₀ : ℝ := v₁ - (k : ℝ) * (π / 2)
      have hv₀ : v₀ ∈ Set.Icc (0 : ℝ) (π / 2) := mod_period_mem_Icc' v₁ (π / 2) hpi2
      have hu1 : 0 < u := lt_of_lt_of_le (half_pos hL) hu.1
      have hu2 : u < π := by dsimp only [u]; linarith [hw.2, hR]
      rw [show v₁ = v₀ + (k : ℝ) * (π / 2) by dsimp only [v₀]; ring,
        re_logDeriv_thetaOne_add_I_mul_int_half_pi' hu1 hu2 v₀ k]
      have h_abs : |(logDeriv tauHalf.thetaOne ((u : ℂ) + Complex.I * (v₀ : ℂ))).re| ≤ M_re1 := by
        simpa [Real.norm_eq_abs] using hMre1 (u, v₀) ⟨hu, hv₀⟩
      exact h_abs.trans (le_max_left _ _)
    have hbd2 : |(logDeriv tauHalf.thetaTwo ((u : ℂ) + Complex.I * (v₂ : ℂ))).re| ≤
        max M_re2 0 := by
      let k : ℤ := ⌊v₂ / (π / 2)⌋
      let v₀ : ℝ := v₂ - (k : ℝ) * (π / 2)
      have hv₀ : v₀ ∈ Set.Icc (0 : ℝ) (π / 2) := mod_period_mem_Icc' v₂ (π / 2) hpi2
      have hshift : (logDeriv tauHalf.thetaTwo ((u : ℂ) + Complex.I * (v₂ : ℂ))).re =
          (logDeriv tauHalf.thetaTwo ((u : ℂ) + Complex.I * (v₀ : ℂ))).re := by
        rw [re_logDeriv_thetaTwo_eq_neg_thetaOne', re_logDeriv_thetaTwo_eq_neg_thetaOne']
        congr 1
        have h1' : -v₂ = -v₀ + ((-k : ℤ) : ℝ) * (π / 2) := by
          dsimp only [v₀]; push_cast; ring
        rw [h1']
        have ha' : 0 < π / 2 - u := by dsimp only [u]; linarith [hw.2, hR]
        have hb' : π / 2 - u < π := by dsimp only [u]; linarith [hw.1, hL]
        exact re_logDeriv_thetaOne_add_I_mul_int_half_pi' ha' hb' (-v₀) (-k)
      rw [hshift]
      have h_abs : |(logDeriv tauHalf.thetaTwo ((u : ℂ) + Complex.I * (v₀ : ℂ))).re| ≤ M_re2 := by
        simpa [Real.norm_eq_abs] using hMre2 (u, v₀) ⟨hu, hv₀⟩
      exact h_abs.trans (le_max_left _ _)
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * π))]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hbd1 hbd2)) (by positivity)
  have hnorm_x : |(reducedField Γ₁ Γ₂ C w).re| ≤ M_x := by
    rw [reducedField_re]
    calc |twoVortexVelX₁ Γ₁ Γ₂ w (reducedZ₂ Γ₁ Γ₂ C w) -
            twoVortexVelX₂ Γ₁ Γ₂ w (reducedZ₂ Γ₁ Γ₂ C w)|
        ≤ |twoVortexVelX₁ Γ₁ Γ₂ w (reducedZ₂ Γ₁ Γ₂ C w)| +
          |twoVortexVelX₂ Γ₁ Γ₂ w (reducedZ₂ Γ₁ Γ₂ C w)| := abs_sub _ _
      _ ≤ ((1 / (4 * π)) * |Γ₂| * (M₁ + M₂) + B₁) +
          ((1 / (4 * π)) * |Γ₁| * (M₁ + M₂) + B₂) := add_le_add him_x₁ him_x₂
      _ = M_x := by dsimp only [M_x]; ring
  calc ‖reducedField Γ₁ Γ₂ C w‖
      ≤ |(reducedField Γ₁ Γ₂ C w).re| + |(reducedField Γ₁ Γ₂ C w).im| := by
        simpa [Real.norm_eq_abs] using Complex.norm_le_abs_re_add_abs_im (reducedField Γ₁ Γ₂ C w)
    _ ≤ M_x + M_y := add_le_add hnorm_x hre_norm_y

private lemma reducedPhaseDomain_of_strip {Γ₁ Γ₂ C : ℝ} {w : ℂ} (hw0 : 0 < w.re) (hwπ : w.re < π) :
    w ∈ reducedPhaseDomain Γ₁ Γ₂ C := by
  rw [reducedPhaseDomain_iff_theta]
  have hhalf : UpperHalfPlane.imagAxis (1 / 2) (by norm_num) = tauHalf := rfl
  have hre : (w - reducedZ₂ Γ₁ Γ₂ C w) / 2 =
      ((w.re / 2 : ℝ) : ℂ) + Complex.I * (((w.im - (reducedZ₂ Γ₁ Γ₂ C w).im) / 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [reducedZ₂_re, reducedZ₂_im]
  have hre2 : (w - star (reducedZ₂ Γ₁ Γ₂ C w)) / 2 + (π : ℂ) / 2 =
      (((w.re / 2 + π / 2 : ℝ) : ℂ) +
        Complex.I * (((w.im + (reducedZ₂ Γ₁ Γ₂ C w).im) / 2 : ℝ) : ℂ)) := by
    apply Complex.ext <;> simp [reducedZ₂_re, reducedZ₂_im]
  refine ⟨?_, ?_⟩
  · rw [hre, ← hhalf]
    exact UpperHalfPlane.thetaOne_imagAxis_ne_zero_of_mem_Ioo (by norm_num) (half_pos hw0)
      (by linarith)
  · rw [UpperHalfPlane.thetaTwo_def, hre2, ← hhalf]
    exact UpperHalfPlane.thetaOne_imagAxis_ne_zero_of_mem_Ioo (by norm_num) (by linarith)
      (by linarith)

/-- Global forward Region III ODE trapping theorem via energy strip barriers: if the reduced
Hamiltonian level set at $(\xi_0, 0) \in (\delta_L, \pi - \delta_R) \times \{0\}$ avoids the
boundary lines $\xi = \delta_L$ and $\xi = \pi - \delta_R$, then the maximal forward reduced ODE
solution exists globally on `Set.Ici 0`, stays in $[\delta_L, \pi - \delta_R]$, and lifts to a
global `TwoVortexODESolution` exhibiting all Region III properties. -/
theorem global_regionIII_of_strip_barrier {Γ₁ Γ₂ C δ_L ξ₀ δ_R : ℝ}
    (hΓ₁ : Γ₁ ≠ 0) (hΓ₂ : Γ₂ ≠ 0)
    (hL0 : 0 < δ_L) (hLξ : δ_L < ξ₀) (hξR : ξ₀ < π - δ_R) (hR0 : 0 < δ_R)
    (hbarL : ∀ y₁ : ℝ, kleinTwoVortexReducedHamiltonian Γ₁ Γ₂ C δ_L y₁ ≠
      kleinTwoVortexReducedHamiltonian Γ₁ Γ₂ C ξ₀ 0)
    (hbarR : ∀ y₁ : ℝ, kleinTwoVortexReducedHamiltonian Γ₁ Γ₂ C (π - δ_R) y₁ ≠
      kleinTwoVortexReducedHamiltonian Γ₁ Γ₂ C ξ₀ 0) :
    ∃ S : TwoVortexODESolution Γ₁ Γ₂ (Set.Ici 0),
      S.xi 0 = ξ₀ ∧ S.y₁ 0 = 0 ∧ S.y₂ 0 = C / Γ₂ ∧
      (∀ t ∈ Set.Ici (0 : ℝ), S.xi t ∈ Set.Icc δ_L (π - δ_R)) ∧
      (StrictMonoOn S.y₁ (Set.Ici 0) ∨ StrictAntiOn S.y₁ (Set.Ici 0)) ∧
      (StrictMonoOn S.y₂ (Set.Ici 0) ∨ StrictAntiOn S.y₂ (Set.Ici 0)) ∧
      Filter.Tendsto (fun t ↦ |S.y₁ t|) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun t ↦ |S.y₂ t|) Filter.atTop Filter.atTop ∧
      (∀ T₀ : ℝ, ∃ t_pos ≥ T₀, ∃ t_neg ≥ T₀,
        0 < kleinFundamentalY (S.y₁ t_pos) ∧ kleinFundamentalY (S.y₁ t_neg) < 0) := by
  let U : Set ℂ := {w : ℂ | 0 < w.re ∧ w.re < π}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hU_sub : U ⊆ reducedPhaseDomain Γ₁ Γ₂ C := fun w hw ↦
    reducedPhaseDomain_of_strip hw.1 hw.2
  have hv_cd : ContDiffOn ℝ 1 (reducedField Γ₁ Γ₂ C) U :=
    (contDiffOn_reducedField Γ₁ Γ₂ C hΓ₂).mono hU_sub
  let w₀ : ℂ := (ξ₀ : ℂ)
  have hw₀_U : w₀ ∈ U := ⟨lt_trans hL0 hLξ, lt_trans hξR (by linarith)⟩
  obtain ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, _, _, hescape⟩ :=
    ODE.exists_maximalSolutionOn_open hU_open hv_cd hw₀_U
  let H : ℂ → ℝ := fun w ↦ kleinTwoVortexReducedHamiltonian Γ₁ Γ₂ C w.re w.im
  have hH_const : ∀ t ∈ J, H (γ t) = H w₀ := fun t ht ↦ by
    have hsub : Set.uIcc 0 t ⊆ J := hJ_ord.uIcc_subset h0J ht
    have hderiv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt (fun r ↦ H (γ r)) 0 s := fun s hs ↦ by
      have hsJ := hsub hs
      have hγs := (hγ_sol s hsJ).2
      have hdom := hU_sub (hγ_sol s hsJ).1
      have hnc : NonCollidingKleinComplex
          ![(((γ s).re : ℂ) + Complex.I * (γ s).im),
            Complex.I * ((C - Γ₁ * (γ s).im) / Γ₂)] := by
        have harr : ![γ s, reducedZ₂ Γ₁ Γ₂ C (γ s)] =
            ![(((γ s).re : ℂ) + Complex.I * (γ s).im),
              Complex.I * ((C - Γ₁ * (γ s).im) / Γ₂)] := by
          ext i; fin_cases i
          · apply Complex.ext <;> simp
          · rw [reducedZ₂_def]; push_cast; rfl
        rw [← harr]
        exact reducedPhaseDomain_iff.mp hdom
      have hd_xi := hasDerivAt_kleinTwoVortexReducedHamiltonian_xi Γ₁ hΓ₂ C (γ s).re (γ s).im hnc
      have hd_y₁ := hasDerivAt_kleinTwoVortexReducedHamiltonian_y₁ Γ₁ hΓ₂ C (γ s).re (γ s).im hnc
      have hdiff_H : DifferentiableAt ℝ H (γ s) := by
        have hcomp : H = fun u : ℂ ↦
            -(1 / (2 * π)) * (Γ₁ * Γ₂) *
                Real.log ‖tauHalf.thetaOne ((u - reducedZ₂ Γ₁ Γ₂ C u) / 2)‖ +
              (1 / (2 * π)) * (Γ₁ * Γ₂) *
                Real.log ‖tauHalf.thetaTwo ((u - star (reducedZ₂ Γ₁ Γ₂ C u)) / 2)‖ -
              (1 / π ^ 2) * (Γ₁ * Γ₂) * (u.im * (reducedZ₂ Γ₁ Γ₂ C u).im) +
              (1 / (4 * π)) * Γ₁ ^ 2 *
                (Real.log ‖tauHalf.thetaOne (Complex.I * u.im - π / 2)‖ - 2 * u.im ^ 2 / π) +
              (1 / (4 * π)) * Γ₂ ^ 2 *
                (Real.log ‖tauHalf.thetaOne (Complex.I * (reducedZ₂ Γ₁ Γ₂ C u).im - π / 2)‖ -
                  2 * (reducedZ₂ Γ₁ Γ₂ C u).im ^ 2 / π) := by
          ext u
          dsimp only [H]
          rw [kleinTwoVortexReducedHamiltonian_def, kleinTwoVortexHamiltonian_def]
          have h1 : (((u.re : ℝ) : ℂ) + Complex.I * (u.im : ℂ)) = u := by
            apply Complex.ext <;> simp
          have hrz1 : Complex.I * (((C : ℂ) - (Γ₁ : ℂ) * (u.im : ℂ)) / (Γ₂ : ℂ)) =
              reducedZ₂ Γ₁ Γ₂ C u := by
            rw [reducedZ₂_def]; push_cast; rfl
          rw [h1, hrz1]
        have hnc_th := reducedPhaseDomain_iff_theta.mp hdom
        have hdz2 : DifferentiableAt ℝ (reducedZ₂ Γ₁ Γ₂ C) (γ s) := by
          have heq : reducedZ₂ Γ₁ Γ₂ C =
              fun u : ℂ ↦ Complex.I * (((C - Γ₁ * u.im) * Γ₂⁻¹ : ℝ) : ℂ) :=
            funext fun u ↦ by rw [reducedZ₂_def, div_eq_mul_inv]
          rw [heq]
          exact (Complex.ofRealCLM.differentiableAt.comp (γ s)
            (((differentiableAt_const (𝕜 := ℝ) (E := ℂ) C).sub
              ((differentiableAt_const (𝕜 := ℝ) (E := ℂ) Γ₁).mul
                Complex.imCLM.differentiableAt)).mul
              (differentiableAt_const (𝕜 := ℝ) (E := ℂ) Γ₂⁻¹))).const_mul Complex.I
        have hnorm1 : (tauHalf.thetaOne ((γ s - reducedZ₂ Γ₁ Γ₂ C (γ s)) / 2)) ≠ 0 := hnc_th.1
        have hnorm2 : (tauHalf.thetaTwo ((γ s - star (reducedZ₂ Γ₁ Γ₂ C (γ s))) / 2)) ≠ 0 :=
          hnc_th.2
        have hnorm3 : (tauHalf.thetaOne (Complex.I * (γ s).im - π / 2)) ≠ 0 :=
          UpperHalfPlane.thetaOne_imag_sub_pi_div_two_ne_zero re_tauHalf _
        have hnorm4 : (tauHalf.thetaOne (Complex.I * (reducedZ₂ Γ₁ Γ₂ C (γ s)).im - π / 2)) ≠ 0 :=
          UpperHalfPlane.thetaOne_imag_sub_pi_div_two_ne_zero re_tauHalf _
        have hd_t1 : DifferentiableAt ℝ (fun u : ℂ ↦
            tauHalf.thetaOne ((u - reducedZ₂ Γ₁ Γ₂ C u) / 2)) (γ s) := by
          have heq : (fun u : ℂ ↦ (u - reducedZ₂ Γ₁ Γ₂ C u) / 2) =
              fun u : ℂ ↦ (u - reducedZ₂ Γ₁ Γ₂ C u) * (2 : ℂ)⁻¹ :=
            funext fun u ↦ div_eq_mul_inv _ _
          have hd_in : DifferentiableAt ℝ (fun u : ℂ ↦ (u - reducedZ₂ Γ₁ Γ₂ C u) / 2) (γ s) := by
            rw [heq]
            exact ((differentiableAt_id (𝕜 := ℝ) (E := ℂ)).sub hdz2).mul
              (differentiableAt_const (𝕜 := ℝ) (E := ℂ) (2 : ℂ)⁻¹)
          exact ((UpperHalfPlane.differentiable_thetaOne tauHalf _).restrictScalars ℝ).comp
            (γ s) hd_in
        have hd_t2 : DifferentiableAt ℝ (fun u : ℂ ↦
            tauHalf.thetaTwo ((u - star (reducedZ₂ Γ₁ Γ₂ C u)) / 2)) (γ s) := by
          have heq : (fun u : ℂ ↦ (u - star (reducedZ₂ Γ₁ Γ₂ C u)) / 2) =
              fun u : ℂ ↦ (u - star (reducedZ₂ Γ₁ Γ₂ C u)) * (2 : ℂ)⁻¹ :=
            funext fun u ↦ div_eq_mul_inv _ _
          have hd_in : DifferentiableAt ℝ
              (fun u : ℂ ↦ (u - star (reducedZ₂ Γ₁ Γ₂ C u)) / 2) (γ s) := by
            rw [heq]
            exact ((differentiableAt_id (𝕜 := ℝ) (E := ℂ)).sub
              ((Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp (γ s) hdz2)).mul
              (differentiableAt_const (𝕜 := ℝ) (E := ℂ) (2 : ℂ)⁻¹)
          exact ((UpperHalfPlane.differentiable_thetaTwo tauHalf _).restrictScalars ℝ).comp
            (γ s) hd_in
        have hd_t3 : DifferentiableAt ℝ (fun u : ℂ ↦
            tauHalf.thetaOne (Complex.I * u.im - π / 2)) (γ s) :=
          ((UpperHalfPlane.differentiable_thetaOne tauHalf _).restrictScalars ℝ).comp (γ s)
            (((Complex.ofRealCLM.differentiableAt.comp (γ s)
              Complex.imCLM.differentiableAt).const_mul Complex.I).sub_const _)
        have hd_t4 : DifferentiableAt ℝ (fun u : ℂ ↦
            tauHalf.thetaOne (Complex.I * (reducedZ₂ Γ₁ Γ₂ C u).im - π / 2)) (γ s) :=
          ((UpperHalfPlane.differentiable_thetaOne tauHalf _).restrictScalars ℝ).comp (γ s)
            (((Complex.ofRealCLM.differentiableAt.comp (γ s)
              (Complex.imCLM.differentiableAt.comp (γ s) hdz2)).const_mul Complex.I).sub_const _)
        have hlog_fn : ∀ {g : ℂ → ℂ}, DifferentiableAt ℝ g (γ s) → g (γ s) ≠ 0 →
            DifferentiableAt ℝ (fun u : ℂ ↦ Real.log ‖g u‖) (γ s) := fun {g} hg hg0 ↦ by
          have hnsq : (fun u : ℂ ↦ Real.log ‖g u‖) =
              fun u : ℂ ↦ (1 / 2 : ℝ) * Real.log ((g u).re * (g u).re + (g u).im * (g u).im) := by
            ext u; rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Real.log_pow]; ring
          rw [hnsq]
          have hsq : DifferentiableAt ℝ
              (fun u : ℂ ↦ (g u).re * (g u).re + (g u).im * (g u).im) (γ s) :=
            ((Complex.reCLM.differentiableAt.comp (γ s) hg).mul
              (Complex.reCLM.differentiableAt.comp (γ s) hg)).add
              ((Complex.imCLM.differentiableAt.comp (γ s) hg).mul
                (Complex.imCLM.differentiableAt.comp (γ s) hg))
          have hpos : (g (γ s)).re * (g (γ s)).re + (g (γ s)).im * (g (γ s)).im ≠ 0 := by
            rw [← Complex.normSq_apply]; exact (Complex.normSq_pos.mpr hg0).ne'
          exact (hsq.log hpos).const_mul (1 / 2 : ℝ)
        rw [hcomp]
        have h3_poly : DifferentiableAt ℝ
            (fun u : ℂ ↦ (2 : ℝ) * u.im ^ 2 * π⁻¹) (γ s) :=
          ((Complex.imCLM.differentiableAt.pow 2).const_mul (2 : ℝ)).mul
            (differentiableAt_const (𝕜 := ℝ) (E := ℂ) π⁻¹)
        have h4_poly : DifferentiableAt ℝ
            (fun u : ℂ ↦ (2 : ℝ) * (reducedZ₂ Γ₁ Γ₂ C u).im ^ 2 * π⁻¹) (γ s) :=
          (((Complex.imCLM.differentiableAt.comp (γ s) hdz2).pow 2).const_mul (2 : ℝ)).mul
            (differentiableAt_const (𝕜 := ℝ) (E := ℂ) π⁻¹)
        simp only [div_eq_mul_inv (2 * _ ^ 2) π]
        exact ((((((hlog_fn hd_t1 hnorm1).const_mul _).add
          ((hlog_fn hd_t2 hnorm2).const_mul _)).sub
          ((Complex.imCLM.differentiableAt.mul
            (Complex.imCLM.differentiableAt.comp (γ s) hdz2)).const_mul _)).add
          (((hlog_fn hd_t3 hnorm3).sub h3_poly).const_mul _)).add
          (((hlog_fn hd_t4 hnorm4).sub h4_poly).const_mul _))
      have hf1 : fderiv ℝ H (γ s) 1 =
          -Γ₁ * twoVortexVelY₁ Γ₂ (((γ s).re : ℂ) + Complex.I * (γ s).im)
            (Complex.I * ((C - Γ₁ * (γ s).im) / Γ₂)) := by
        have hdir : HasDerivAt (fun x : ℝ ↦ γ s + (x : ℂ)) 1 (0 : ℝ) := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add (γ s)
        have hfd1 : HasFDerivAt H (fderiv ℝ H (γ s)) (γ s + ((0 : ℝ) : ℂ)) := by
          simpa using hdiff_H.hasFDerivAt
        have hc := hfd1.comp_hasDerivAt (0 : ℝ) hdir
        have hfn : (H ∘ fun x : ℝ ↦ γ s + (x : ℂ)) =
            fun x : ℝ ↦ kleinTwoVortexReducedHamiltonian Γ₁ Γ₂ C ((γ s).re + x) (γ s).im := by
          ext x; simp [H]
        rw [hfn] at hc
        have hd_xi0 : HasDerivAt
            (fun s_1 : ℝ ↦ kleinTwoVortexReducedHamiltonian Γ₁ Γ₂ C s_1 (γ s).im)
            (-Γ₁ * twoVortexVelY₁ Γ₂ (((γ s).re : ℂ) + Complex.I * (γ s).im)
              (Complex.I * ((C - Γ₁ * (γ s).im) / Γ₂))) ((γ s).re + 0) := by
          rwa [add_zero]
        have hd_shift := hd_xi0.comp (0 : ℝ)
          (by simpa using (hasDerivAt_id (0 : ℝ)).const_add (γ s).re)
        simpa [one_mul] using hc.unique hd_shift
      have hfI : fderiv ℝ H (γ s) Complex.I =
          Γ₁ * (twoVortexVelX₁ Γ₁ Γ₂ (((γ s).re : ℂ) + Complex.I * (γ s).im)
              (Complex.I * ((C - Γ₁ * (γ s).im) / Γ₂)) -
            twoVortexVelX₂ Γ₁ Γ₂ (((γ s).re : ℂ) + Complex.I * (γ s).im)
              (Complex.I * ((C - Γ₁ * (γ s).im) / Γ₂))) := by
        have hdir : HasDerivAt (fun y : ℝ ↦ γ s + Complex.I * (y : ℂ)) Complex.I (0 : ℝ) := by
          simpa using
            ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add (γ s)
        have hfdI : HasFDerivAt H (fderiv ℝ H (γ s)) (γ s + Complex.I * ((0 : ℝ) : ℂ)) := by
          simpa using hdiff_H.hasFDerivAt
        have hc := hfdI.comp_hasDerivAt (0 : ℝ) hdir
        have hfn : (H ∘ fun y : ℝ ↦ γ s + Complex.I * (y : ℂ)) =
            fun y : ℝ ↦ kleinTwoVortexReducedHamiltonian Γ₁ Γ₂ C (γ s).re ((γ s).im + y) := by
          ext y; simp [H]
        rw [hfn] at hc
        have hd_y10 : HasDerivAt
            (fun s_1 : ℝ ↦ kleinTwoVortexReducedHamiltonian Γ₁ Γ₂ C (γ s).re s_1)
            (Γ₁ * (twoVortexVelX₁ Γ₁ Γ₂ (((γ s).re : ℂ) + Complex.I * (γ s).im)
                (Complex.I * ((C - Γ₁ * (γ s).im) / Γ₂)) -
              twoVortexVelX₂ Γ₁ Γ₂ (((γ s).re : ℂ) + Complex.I * (γ s).im)
                (Complex.I * ((C - Γ₁ * (γ s).im) / Γ₂)))) ((γ s).im + 0) := by
          rwa [add_zero]
        have hd_shift := hd_y10.comp (0 : ℝ)
          (by simpa using (hasDerivAt_id (0 : ℝ)).const_add (γ s).im)
        simpa [one_mul] using hc.unique hd_shift
      have hcomp := hdiff_H.hasFDerivAt.comp_hasDerivAt s hγs
      refine hcomp.congr_deriv ?_
      have hv_eq : reducedField Γ₁ Γ₂ C (γ s) =
          (reducedField Γ₁ Γ₂ C (γ s)).re • (1 : ℂ) +
            (reducedField Γ₁ Γ₂ C (γ s)).im • Complex.I := by
        apply Complex.ext <;> simp [Complex.real_smul]
      conv_lhs => rw [hv_eq]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hf1, hfI]
      have hgs_eq : ((γ s).re : ℂ) + Complex.I * (γ s).im = γ s := by
        apply Complex.ext <;> simp
      have hrz_eq : reducedZ₂ Γ₁ Γ₂ C (γ s) =
          Complex.I * (((C : ℂ) - (Γ₁ : ℂ) * ((γ s).im : ℂ)) / (Γ₂ : ℂ)) := by
        rw [reducedZ₂_def]; push_cast; rfl
      rw [reducedField_re, reducedField_im, hgs_eq, hrz_eq]
      ring
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (ContinuousOn.intervalIntegrable continuousOn_const)
    rw [intervalIntegral.integral_zero, hγ0] at hint
    linarith
  have hγ_strip : ∀ t ∈ J, (γ t).re ∈ Set.Icc δ_L (π - δ_R) := fun t ht ↦ by
    have hsub : Set.uIcc 0 t ⊆ J := hJ_ord.uIcc_subset h0J ht
    have hcont_re : ContinuousOn (fun s ↦ (γ s).re) (Set.uIcc 0 t) := fun s hs ↦
      (Complex.continuous_re.continuousAt.comp
        (hγ_sol s (hsub hs)).2.continuousAt).continuousWithinAt
    have hne_L : ∀ s ∈ J, (γ s).re ≠ δ_L := fun s hs heq ↦ by
      have h1 := hH_const s hs
      dsimp only [H] at h1
      rw [heq, show w₀.re = ξ₀ by simp [w₀], show w₀.im = 0 by simp [w₀]] at h1
      exact hbarL (γ s).im h1
    have hne_R : ∀ s ∈ J, (γ s).re ≠ π - δ_R := fun s hs heq ↦ by
      have h1 := hH_const s hs
      dsimp only [H] at h1
      rw [heq, show w₀.re = ξ₀ by simp [w₀], show w₀.im = 0 by simp [w₀]] at h1
      exact hbarR (γ s).im h1
    have hgt_L : δ_L < (γ t).re := by
      by_contra hle
      rw [not_lt] at hle
      have hmem : δ_L ∈ Set.uIcc (γ 0).re (γ t).re :=
        ⟨min_le_iff.mpr (Or.inr hle),
          le_max_iff.mpr (Or.inl (by rw [hγ0]; simpa [w₀] using hLξ.le))⟩
      obtain ⟨s, hs, hs_eq⟩ := intermediate_value_uIcc hcont_re hmem
      exact hne_L s (hsub hs) hs_eq
    have hlt_R : (γ t).re < π - δ_R := by
      by_contra hge
      rw [not_lt] at hge
      have hmem : π - δ_R ∈ Set.uIcc (γ 0).re (γ t).re :=
        ⟨min_le_iff.mpr (Or.inl (by rw [hγ0]; simpa [w₀] using hξR.le)),
          le_max_iff.mpr (Or.inr hge)⟩
      obtain ⟨s, hs, hs_eq⟩ := intermediate_value_uIcc hcont_re hmem
      exact hne_R s (hsub hs) hs_eq
    exact ⟨hgt_L.le, hlt_R.le⟩
  obtain ⟨M_v, hMv_nn, hMv⟩ := reducedField_norm_bdd_on_strip hΓ₂ hL0 (le_trans hLξ.le hξR.le) hR0
  have hnot_bdd : ¬ BddAbove J := by
    intro hbdd
    let T_top : ℝ := sSup J
    have hT_pos : 0 < T_top := by
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
      have hr2 : r / 2 ∈ J :=
        hr_ball (by simp [Metric.mem_ball, abs_of_pos hr_pos, half_lt_self hr_pos])
      exact lt_of_lt_of_le (half_pos hr_pos) (le_csSup hbdd hr2)
    have hIco_sub : Set.Ico 0 T_top ⊆ J := fun t ht ↦ by
      obtain ⟨s, hsJ, hts⟩ := exists_lt_of_lt_csSup ⟨0, h0J⟩ ht.2
      exact hJ_ord.out h0J hsJ ⟨ht.1, hts.le⟩
    let M_im : ℝ := M_v * T_top
    let K : Set ℂ := {w : ℂ | w.re ∈ Set.Icc δ_L (π - δ_R) ∧ w.im ∈ Set.Icc (-M_im) M_im}
    have hK_compact : IsCompact K := by
      have himg : K = Complex.equivRealProdCLM.symm ''
          (Set.Icc δ_L (π - δ_R) ×ˢ Set.Icc (-M_im) M_im) := by
        ext w
        simp only [K, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod,
          Complex.equivRealProdCLM_symm_apply]
        constructor
        · intro ⟨h1, h2⟩
          exact ⟨(w.re, w.im), ⟨h1, h2⟩, Complex.re_add_im w⟩
        · rintro ⟨⟨a, b⟩, ⟨h1, h2⟩, rfl⟩
          exact ⟨by simpa using h1, by simpa using h2⟩
      rw [himg]
      exact (isCompact_Icc.prod isCompact_Icc).image
        Complex.equivRealProdCLM.symm.continuous
    have hKU : K ⊆ U := fun w ⟨h1, _⟩ ↦
      ⟨lt_of_lt_of_le hL0 h1.1, lt_of_le_of_lt h1.2 (by linarith)⟩
    have htrap : ∀ t ∈ Set.Ico 0 T_top, γ t ∈ K := fun t ht ↦ by
      have htJ := hIco_sub ht
      refine ⟨hγ_strip t htJ, ?_⟩
      have hIcc_sub : Set.Icc 0 t ⊆ J := fun s hs ↦ hJ_ord.out h0J htJ hs
      have hbd_deriv : ∀ s ∈ Set.Ico 0 t, ‖reducedField Γ₁ Γ₂ C (γ s)‖ ≤ M_v :=
        fun s hs ↦ hMv (γ s) (hγ_strip s (hIcc_sub ⟨hs.1, hs.2.le⟩))
      have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := γ) (a := 0) (b := t)
        (fun s hs ↦ (hγ_sol s (hIcc_sub hs)).2.hasDerivWithinAt)
        (fun s hs ↦ by simpa using hbd_deriv s hs) t ⟨ht.1, le_rfl⟩
      have him_t : |(γ t).im| ≤ M_im := by
        have h0_im : (γ 0).im = 0 := by rw [hγ0]; simp [w₀]
        calc |(γ t).im| = |(γ t - γ 0).im| := by simp [h0_im]
          _ ≤ ‖γ t - γ 0‖ := Complex.abs_im_le_norm _
          _ ≤ M_v * (t - 0) := hmv
          _ ≤ M_v * T_top := by
              rw [sub_zero]
              exact mul_le_mul_of_nonneg_left ht.2.le hMv_nn
      exact abs_le.mp him_t
    have hev := hescape hbdd K hK_compact hKU
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨r, hr_pos, hr_ball⟩ := hev
    let t₁ : ℝ := max 0 (T_top - min (r / 2) (T_top / 2))
    have ht₁_mem : t₁ ∈ Set.Ico 0 T_top :=
      ⟨le_max_left _ _,
        max_lt hT_pos (sub_lt_self T_top (lt_min (half_pos hr_pos) (half_pos hT_pos)))⟩
    have ht₁_dist : dist t₁ T_top < r := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      have h1 : t₁ < T_top := ht₁_mem.2
      have h2 : T_top - r < t₁ := by
        have hmin : min (r / 2) (T_top / 2) < r :=
          lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
        exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
      exact ⟨by linarith, by linarith⟩
    exact hr_ball ht₁_dist ht₁_mem.2 (htrap t₁ ht₁_mem)
  have hIci_sub : Set.Ici (0 : ℝ) ⊆ J := fun t ht ↦ by
    obtain ⟨s, hsJ, hts⟩ := not_bddAbove_iff.mp hnot_bdd t
    exact hJ_ord.out h0J hsJ ⟨ht, hts.le⟩
  obtain ⟨S, hS_eq, -⟩ := twoVortexODESolution_of_reduced hΓ₂
    (fun t ht ↦ ⟨hU_sub (hγ_sol t (hIci_sub ht)).1, (hγ_sol t (hIci_sub ht)).2⟩) 0
  have hS_xi0 : S.xi 0 = ξ₀ := by
    rw [(hS_eq 0 le_rfl).2.2, hγ0]; simp [w₀]
  have hS_y₁0 : S.y₁ 0 = 0 := by
    rw [(hS_eq 0 le_rfl).1, hγ0]; simp [w₀]
  have hS_y₂0 : S.y₂ 0 = C / Γ₂ := by
    rw [(hS_eq 0 le_rfl).2.1, hγ0]; simp [w₀]
  have hS_strip : ∀ t ∈ Set.Ici (0 : ℝ), S.xi t ∈ Set.Icc δ_L (π - δ_R) := fun t ht ↦ by
    rw [(hS_eq t ht).2.2]
    exact hγ_strip t (hIci_sub ht)
  have hdyn := twoVortex_regionIII_ode_dynamics hΓ₁ hΓ₂ (Or.inl ⟨hL0, le_trans hLξ.le hξR.le,
    by linarith⟩) S hS_strip
  exact ⟨S, hS_xi0, hS_y₁0, hS_y₂0, hS_strip, hdyn⟩

/-- $\pi/2$-periodicity of the regularized vertical theta factor
$\log|\theta_1(\xi/2 + iv, i/2)| - 2v^2/\pi$ away from theta zeros. -/
theorem thetaOneQ_period {ξ v : ℝ}
    (h0 : tauHalf.thetaOne ((ξ / 2 : ℂ) + Complex.I * (v : ℂ)) ≠ 0) :
    Real.log ‖tauHalf.thetaOne ((ξ / 2 : ℂ) + Complex.I * ((v + π / 2 : ℝ) : ℂ))‖ -
        2 * (v + π / 2) ^ 2 / π =
      Real.log ‖tauHalf.thetaOne ((ξ / 2 : ℂ) + Complex.I * (v : ℂ))‖ - 2 * v ^ 2 / π := by
  have harg : (ξ / 2 : ℂ) + Complex.I * ((v + π / 2 : ℝ) : ℂ) =
      ((ξ / 2 : ℂ) + Complex.I * (v : ℂ)) + (π : ℂ) * (tauHalf : ℂ) := by
    rw [coe_tauHalf]; push_cast; ring
  rw [harg, UpperHalfPlane.thetaOne_add_pi_mul_tau]
  have hre : (-2 * Complex.I * ((ξ / 2 : ℂ) + Complex.I * (v : ℂ)) -
      (π : ℂ) * Complex.I * (tauHalf : ℂ)).re = 2 * v + π / 2 := by
    rw [coe_tauHalf]
    simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.re_ofNat, Complex.I_re,
      Complex.I_im, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im]
    norm_num
    ring
  rw [norm_mul, norm_neg, Complex.norm_exp, hre,
    Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.mpr h0), Real.log_exp]
  field_simp [Real.pi_ne_zero]; ring

private lemma kleinTwoVortexReducedHamiltonian_110_eq (ξ y₁ : ℝ) :
    kleinTwoVortexReducedHamiltonian 1 1 0 ξ y₁ =
      -(1 / (2 * π)) * (Real.log ‖tauHalf.thetaOne ((ξ / 2 : ℂ) + Complex.I * (y₁ : ℂ))‖ -
          2 * y₁ ^ 2 / π) +
        (1 / (2 * π)) * Real.log ‖tauHalf.thetaTwo ((ξ / 2 : ℂ))‖ +
        (1 / (2 * π)) * kleinRobinTerm y₁ := by
  rw [kleinTwoVortexReducedHamiltonian_def, kleinTwoVortexHamiltonian_def]
  simp only [Complex.ofReal_zero, Complex.ofReal_one, one_mul, mul_one, one_pow]
  have hsub1 : ((((ξ : ℂ) + Complex.I * (y₁ : ℂ)) -
      Complex.I * ((0 - (y₁ : ℂ)) / 1)) / 2) =
      ((ξ / 2 : ℂ) + Complex.I * (y₁ : ℂ)) := by ring
  have hsub2 : ((((ξ : ℂ) + Complex.I * (y₁ : ℂ)) -
      star (Complex.I * ((0 - (y₁ : ℂ)) / 1))) / 2) = (ξ / 2 : ℂ) := by
    simp only [Complex.star_def, map_div₀, map_sub, map_zero, map_one, map_mul,
      Complex.conj_I, Complex.conj_ofReal]
    ring
  have him1 : ((ξ : ℂ) + Complex.I * (y₁ : ℂ)).im = y₁ := by simp
  have him2 : (Complex.I * ((0 - (y₁ : ℂ)) / 1)).im = -y₁ := by simp
  rw [hsub1, hsub2, him1, him2]
  simp only [Complex.ofReal_neg]
  rw [← kleinRobinTerm_def y₁, show Real.log ‖tauHalf.thetaOne (Complex.I * -(y₁ : ℂ) - π / 2)‖ -
    2 * (-y₁) ^ 2 / π = kleinRobinTerm (-y₁) by
      rw [kleinRobinTerm_def]; simp, kleinRobinTerm_even y₁]
  field_simp [Real.pi_ne_zero]; ring

/-- Global unconditional Region III ODE witness (Theorem 5.3, lines 1038–1044): at
$(\Gamma_1, \Gamma_2, C) = (1, 1, 0)$, energy conservation traps $\xi(t) \in
[\pi/4, \pi - \delta_R]$ inside $(0, \pi)$ for all $t \ge 0$, producing a global forward
`TwoVortexODESolution` on `Set.Ici 0` with strictly increasing $y_1(t) \to +\infty$, strictly
decreasing $y_2(t) = -y_1(t) \to -\infty$, and infinite sign alternation of
`kleinFundamentalY (S.y₁ t)`. -/
theorem twoVortex_regionIII_global_witness :
    ∃ (δ_R : ℝ) (S : TwoVortexODESolution 1 1 (Set.Ici 0)),
      0 < δ_R ∧ δ_R < π / 4 ∧
      (∀ t ∈ Set.Ici (0 : ℝ), S.xi t ∈ Set.Icc (π / 4) (π - δ_R)) ∧
      StrictMonoOn S.y₁ (Set.Ici 0) ∧ StrictAntiOn S.y₂ (Set.Ici 0) ∧
      Filter.Tendsto (fun t ↦ |S.y₁ t|) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun t ↦ |S.y₂ t|) Filter.atTop Filter.atTop ∧
      (∀ T₀ : ℝ, ∃ t_pos ≥ T₀, ∃ t_neg ≥ T₀,
        0 < kleinFundamentalY (S.y₁ t_pos) ∧ kleinFundamentalY (S.y₁ t_neg) < 0) := by
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hpi2 : (0 : ℝ) < π / 2 := by positivity
  have hhalf : UpperHalfPlane.imagAxis (1 / 2) (by norm_num) = tauHalf := rfl
  let Q₁ : ℝ → ℝ → ℝ := fun ξ y₁ ↦
    Real.log ‖tauHalf.thetaOne ((ξ / 2 : ℂ) + Complex.I * (y₁ : ℂ))‖ - 2 * y₁ ^ 2 / π
  let G : ℝ → ℝ → ℝ := fun ξ y₁ ↦ -(1 / (2 * π)) * Q₁ ξ y₁ + (1 / (2 * π)) * kleinRobinTerm y₁
  have hG_per : ∀ {ξ : ℝ}, 0 < ξ → ξ < 2 * π → ∀ y₁ : ℝ, G ξ (y₁ + π / 2) = G ξ y₁ :=
    fun {ξ} hξ0 hξπ y₁ ↦ by
      have hne : tauHalf.thetaOne ((ξ / 2 : ℂ) + Complex.I * (y₁ : ℂ)) ≠ 0 := by
        rw [← hhalf, show (ξ / 2 : ℂ) + Complex.I * (y₁ : ℂ) =
          ((ξ / 2 : ℝ) : ℂ) + Complex.I * (y₁ : ℂ) by push_cast; rfl]
        exact UpperHalfPlane.thetaOne_imagAxis_ne_zero_of_mem_Ioo (by norm_num)
          (half_pos hξ0) (by linarith)
      dsimp only [G, Q₁]
      rw [thetaOneQ_period hne, kleinRobinTerm_periodic]
  have hG_int_per : ∀ {ξ : ℝ}, 0 < ξ → ξ < 2 * π → ∀ y₁ : ℝ, ∀ k : ℤ,
      G ξ (y₁ + (k : ℝ) * (π / 2)) = G ξ y₁ := fun {ξ} hξ0 hξπ y₁ k ↦
    int_shift_add_const' (G ξ) (π / 2) (hG_per hξ0 hξπ) y₁ k
  have hG_cont : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2)
      (Set.Icc (π / 4) π ×ˢ Set.Icc (0 : ℝ) (π / 2)) := by
    have hmap : Continuous (fun p : ℝ × ℝ ↦ (p.1 / 2 : ℂ) + Complex.I * (p.2 : ℂ)) :=
      ((Complex.continuous_ofReal.comp continuous_fst).div_const 2).add
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))
    have hθ_ne : ∀ p ∈ Set.Icc (π / 4) π ×ˢ Set.Icc (0 : ℝ) (π / 2),
        tauHalf.thetaOne ((p.1 / 2 : ℂ) + Complex.I * (p.2 : ℂ)) ≠ 0 := fun p hp ↦ by
      rw [← hhalf]
      have h1 : (p.1 / 2 : ℂ) + Complex.I * (p.2 : ℂ) =
          ((p.1 / 2 : ℝ) : ℂ) + Complex.I * (p.2 : ℂ) := by
        push_cast; rfl
      rw [h1]
      exact UpperHalfPlane.thetaOne_imagAxis_ne_zero_of_mem_Ioo (by norm_num)
        (by linarith [hp.1.1]) (by linarith [hp.1.2])
    have hlog : ContinuousOn (fun p : ℝ × ℝ ↦
        Real.log ‖tauHalf.thetaOne ((p.1 / 2 : ℂ) + Complex.I * (p.2 : ℂ))‖)
        (Set.Icc (π / 4) π ×ˢ Set.Icc (0 : ℝ) (π / 2)) :=
      ContinuousOn.log
        ((UpperHalfPlane.differentiable_thetaOne tauHalf).continuous.comp hmap).norm.continuousOn
        fun p hp ↦ norm_ne_zero_iff.mpr (hθ_ne p hp)
    have hquad : ContinuousOn (fun p : ℝ × ℝ ↦ 2 * p.2 ^ 2 / π)
        (Set.Icc (π / 4) π ×ˢ Set.Icc (0 : ℝ) (π / 2)) :=
      ((continuous_const.mul (continuous_snd.pow 2)).div_const π).continuousOn
    have hrob_c : Continuous kleinRobinTerm :=
      continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_kleinRobinTerm_thetaFour y).continuousAt
    have hrob : ContinuousOn (fun p : ℝ × ℝ ↦ kleinRobinTerm p.2)
        (Set.Icc (π / 4) π ×ˢ Set.Icc (0 : ℝ) (π / 2)) :=
      (hrob_c.comp continuous_snd).continuousOn
    exact (continuousOn_const.mul (hlog.sub hquad)).add (continuousOn_const.mul hrob)
  let K_G : Set (ℝ × ℝ) := Set.Icc (π / 4) π ×ˢ Set.Icc (0 : ℝ) (π / 2)
  have hK_G_c : IsCompact K_G := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M_G, hMG⟩ := hK_G_c.exists_bound_of_continuousOn hG_cont
  have hG_bd : ∀ ξ ∈ Set.Icc (π / 4) π, ∀ y₁ : ℝ, |G ξ y₁| ≤ max M_G 0 := fun ξ hξ y₁ ↦ by
    let k : ℤ := ⌊y₁ / (π / 2)⌋
    let y₀ : ℝ := y₁ - (k : ℝ) * (π / 2)
    have hy₀ : y₀ ∈ Set.Icc (0 : ℝ) (π / 2) := mod_period_mem_Icc' y₁ (π / 2) hpi2
    rw [show y₁ = y₀ + (k : ℝ) * (π / 2) by dsimp only [y₀]; ring,
      hG_int_per (by linarith [hξ.1]) (by linarith [hξ.2]) y₀ k]
    have h_abs : |G ξ y₀| ≤ M_G := by simpa [Real.norm_eq_abs] using hMG (ξ, y₀) ⟨hξ, hy₀⟩
    exact h_abs.trans (le_max_left _ _)
  let K_L : Set ℝ := Set.Icc 0 (π / 2)
  have hH_L_cont : ContinuousOn (fun y₁ : ℝ ↦ kleinTwoVortexReducedHamiltonian 1 1 0 (π / 4) y₁)
      K_L := by
    have hfun : (fun y₁ : ℝ ↦ kleinTwoVortexReducedHamiltonian 1 1 0 (π / 4) y₁) =
        fun y₁ : ℝ ↦ G (π / 4) y₁ +
          (1 / (2 * π)) * Real.log ‖tauHalf.thetaTwo ((π / 4 : ℝ) / 2 : ℂ)‖ := by
      ext y₁; dsimp only [G, Q₁]; rw [kleinTwoVortexReducedHamiltonian_110_eq]; push_cast; ring
    rw [hfun]
    exact (hG_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y₁ hy₁ ↦ ⟨⟨le_rfl, by linarith⟩, hy₁⟩).add continuousOn_const
  obtain ⟨y_min, _, hy_min⟩ :=
    (isCompact_Icc (a := 0) (b := π / 2)).exists_isMinOn ⟨0, le_rfl, hpi2.le⟩ hH_L_cont
  let m_L : ℝ := kleinTwoVortexReducedHamiltonian 1 1 0 (π / 4) y_min
  have hm_L : ∀ y₁ : ℝ, m_L ≤ kleinTwoVortexReducedHamiltonian 1 1 0 (π / 4) y₁ := fun y₁ ↦ by
    let k : ℤ := ⌊y₁ / (π / 2)⌋
    let y₀ : ℝ := y₁ - (k : ℝ) * (π / 2)
    have hy₀ : y₀ ∈ Set.Icc (0 : ℝ) (π / 2) := mod_period_mem_Icc' y₁ (π / 2) hpi2
    have hper_H : kleinTwoVortexReducedHamiltonian 1 1 0 (π / 4) y₁ =
        kleinTwoVortexReducedHamiltonian 1 1 0 (π / 4) y₀ := by
      rw [kleinTwoVortexReducedHamiltonian_110_eq, kleinTwoVortexReducedHamiltonian_110_eq]
      have hg1 : G (π / 4) y₁ = G (π / 4) y₀ := by
        rw [show y₁ = y₀ + (k : ℝ) * (π / 2) by dsimp only [y₀]; ring,
          hG_int_per (by positivity) (by linarith)]
      dsimp only [G, Q₁] at hg1
      push_cast at hg1 ⊢
      linarith
    rw [hper_H]
    exact hy_min hy₀
  have hθ2_zero : tauHalf.thetaTwo ((π / 2 : ℝ) : ℂ) = 0 := by
    rw [UpperHalfPlane.thetaTwo_def]
    push_cast
    rw [show (π / 2 : ℂ) + (π : ℂ) / 2 = (π : ℂ) by ring, ← zero_add (π : ℂ),
      UpperHalfPlane.thetaOne_add_pi, UpperHalfPlane.thetaOne_zero, neg_zero]
  have hθ2_tend : Filter.Tendsto
      (fun ξ : ℝ ↦ (1 / (2 * π)) * Real.log ‖tauHalf.thetaTwo ((ξ / 2 : ℝ) : ℂ)‖)
      (𝓝[<] π) Filter.atBot := by
    have ht_norm : Filter.Tendsto (fun ξ : ℝ ↦ ‖tauHalf.thetaTwo ((ξ / 2 : ℝ) : ℂ)‖)
        (𝓝[<] π) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Continuous (fun ξ : ℝ ↦ ‖tauHalf.thetaTwo ((ξ / 2 : ℝ) : ℂ)‖) :=
          ((UpperHalfPlane.differentiable_thetaTwo tauHalf).continuous.comp
            (Complex.continuous_ofReal.comp (continuous_id.div_const 2))).norm
        have h0 : ‖tauHalf.thetaTwo ((π : ℂ) / 2)‖ = 0 := by
          have hp : ((π : ℂ) / 2) = ((π / 2 : ℝ) : ℂ) := by push_cast; rfl
          rw [hp, hθ2_zero, norm_zero]
        have hlim := (hc.continuousAt (x := π)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Iio π))
        simpa [h0] using hlim
      · filter_upwards [Ioo_mem_nhdsLT hpi] with ξ hξ
        rw [Set.mem_Ioi, norm_pos_iff, UpperHalfPlane.thetaTwo_def, ← hhalf]
        have harg : (((ξ / 2 : ℝ) : ℂ) + (π : ℂ) / 2) =
            ((ξ / 2 + π / 2 : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ) := by push_cast; ring
        rw [harg]
        exact UpperHalfPlane.thetaOne_imagAxis_ne_zero_of_mem_Ioo (by norm_num)
          (by linarith [hξ.1]) (by linarith [hξ.2])
    exact (Real.tendsto_log_nhdsGT_zero.comp ht_norm).const_mul_atBot (by positivity)
  have hev1 : ∀ᶠ ξ in 𝓝[<] π,
      (1 / (2 * π)) * Real.log ‖tauHalf.thetaTwo ((ξ / 2 : ℝ) : ℂ)‖ < m_L - 1 - max M_G 0 := by
    have hev' := Filter.tendsto_atBot.mp hθ2_tend (m_L - 2 - max M_G 0)
    filter_upwards [hev'] with ξ hξ
    linarith
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev1
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := hev1
  let δ_R0 : ℝ := min (r₁ / 2) (π / 8)
  have hδR0_pos : 0 < δ_R0 := lt_min (half_pos hr₁_pos) (by positivity)
  have hδR0_lt : δ_R0 < π / 4 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let ξ₀ : ℝ := π - δ_R0
  have hξ₀_mem : ξ₀ ∈ Set.Icc (π / 4) π := ⟨by linarith, by linarith⟩
  let E₀ : ℝ := kleinTwoVortexReducedHamiltonian 1 1 0 ξ₀ 0
  have hE₀_lt : E₀ < m_L - 1 := by
    have hdist : dist ξ₀ π < r₁ := by
      rw [Real.dist_eq, show ξ₀ - π = -δ_R0 by ring, abs_neg, abs_of_pos hδR0_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁_pos)
    have hlog := hr₁ hdist (Set.mem_Iio.mpr (show ξ₀ < π from by dsimp only [ξ₀]; linarith))
    have hG0 : |G ξ₀ 0| ≤ max M_G 0 := hG_bd ξ₀ hξ₀_mem 0
    have hE : E₀ = G ξ₀ 0 + (1 / (2 * π)) * Real.log ‖tauHalf.thetaTwo ((ξ₀ / 2 : ℝ) : ℂ)‖ := by
      dsimp only [E₀, G, Q₁]; rw [kleinTwoVortexReducedHamiltonian_110_eq]; push_cast; ring
    linarith [(abs_le.mp hG0).2]
  have hev2 : ∀ᶠ ξ in 𝓝[<] π,
      (1 / (2 * π)) * Real.log ‖tauHalf.thetaTwo ((ξ / 2 : ℝ) : ℂ)‖ < E₀ - 1 - max M_G 0 := by
    have hev' := Filter.tendsto_atBot.mp hθ2_tend (E₀ - 2 - max M_G 0)
    filter_upwards [hev'] with ξ hξ
    linarith
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev2
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := hev2
  let δ_R : ℝ := min (r₂ / 2) (δ_R0 / 2)
  have hδR_pos : 0 < δ_R := lt_min (half_pos hr₂_pos) (half_pos hδR0_pos)
  have hδR_lt : δ_R < δ_R0 := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδR0_pos)
  have hbarL : ∀ y₁ : ℝ, kleinTwoVortexReducedHamiltonian 1 1 0 (π / 4) y₁ ≠ E₀ :=
    fun y₁ heq ↦ by linarith [hm_L y₁, hE₀_lt]
  have hbarR : ∀ y₁ : ℝ, kleinTwoVortexReducedHamiltonian 1 1 0 (π - δ_R) y₁ ≠ E₀ :=
    fun y₁ heq ↦ by
      have hdist : dist (π - δ_R) π < r₂ := by
        rw [Real.dist_eq, show (π - δ_R) - π = -δ_R by ring, abs_neg, abs_of_pos hδR_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₂_pos)
      have hlog := hr₂ hdist (Set.mem_Iio.mpr (by linarith))
      have hG1 : |G (π - δ_R) y₁| ≤ max M_G 0 :=
        hG_bd (π - δ_R) ⟨by linarith, by linarith⟩ y₁
      have hH : kleinTwoVortexReducedHamiltonian 1 1 0 (π - δ_R) y₁ =
          G (π - δ_R) y₁ +
            (1 / (2 * π)) * Real.log ‖tauHalf.thetaTwo (((π - δ_R) / 2 : ℝ) : ℂ)‖ := by
        dsimp only [G, Q₁]; rw [kleinTwoVortexReducedHamiltonian_110_eq]; push_cast; ring
      linarith [(abs_le.mp hG1).2]
  obtain ⟨S, _, _, _, hstrip, hy₁_m, hy₂_m, hy₁_abs, hy₂_abs, halt⟩ :=
    global_regionIII_of_strip_barrier (Γ₁ := 1) (Γ₂ := 1) (C := 0)
      one_ne_zero one_ne_zero (by positivity) (by dsimp only [ξ₀]; linarith)
      (by dsimp only [ξ₀]; linarith) hδR_pos hbarL hbarR
  have hy₁_mono : StrictMonoOn S.y₁ (Set.Ici 0) := by
    rcases hy₁_m with hm | ha
    · exact hm
    · exfalso
      have h1 := ha le_rfl (by norm_num : (1 : ℝ) ∈ Set.Ici 0) zero_lt_one
      have hpos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < twoVortexVelY₁ 1 (S.z₁ t) (S.z₂ t) := fun t ht ↦ by
        rw [S.z₁_def, S.z₂_def, twoVortexVelY₁_eq_kernel_general, ← S.xi_def]
        have hk := singleVortexVerticalFlowKernel_pos_of_mem_Ioo
          (lt_of_lt_of_le (by positivity) (hstrip t ht).1)
          (lt_of_le_of_lt (hstrip t ht).2 (by linarith)) (S.y₁ t) (S.y₂ t)
        positivity
      have hinc := strictMonoOn_of_deriv_pos (convex_Ici 0)
        (fun t ht ↦ (S.hasDerivAt_y₁ t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ by
          rw [interior_Ici] at ht
          rw [(S.hasDerivAt_y₁ t ht.le).deriv]
          exact hpos t ht.le)
      have h2 := hinc le_rfl (by norm_num : (1 : ℝ) ∈ Set.Ici 0) zero_lt_one
      linarith
  have hy₂_anti : StrictAntiOn S.y₂ (Set.Ici 0) := by
    intro a ha b hb hab'
    have hC_a := S.kleinMomentum_const (convex_Ici 0) le_rfl ha
    have hC_b := S.kleinMomentum_const (convex_Ici 0) le_rfl hb
    have h1 := hy₁_mono ha hb hab'
    linarith
  exact ⟨δ_R, S, hδR_pos, lt_trans hδR_lt hδR0_lt, hstrip, hy₁_mono, hy₂_anti, hy₁_abs,
    hy₂_abs, halt⟩

end Papers.arxiv_2202_06175

end
