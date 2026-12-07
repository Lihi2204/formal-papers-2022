module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Ju, Xiao Li, Zhonghua Qiao,
   "Stabilized Exponential-SAV Schemes Preserving Energy Dissipation Law and Maximum Bound
   Principle for The Allen–Cahn Type Equations", arXiv:2203.06829 (arXiv:2203.06829v1),
   https://arxiv.org/abs/2203.06829, DOI: https://doi.org/10.1007/s10915-022-01921-9. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_06829.ClassicSchemes
public import Papers.arxiv_2203_06829.FirstOrderStability

/-!
# Truncation Error and Nonlinear Lipschitz Bounds for `sESAV1`

Step-level and rollout-level truncation residual definitions, uniform $O(\tau + h^2)$ bounds, and
nonlinear exponential-SAV Lipschitz bounds for the first-order
stabilized exponential scalar auxiliary variable (`sESAV1`) scheme on $\Omega = (0, L)^2$,
following Section 3.1.2 of Ju–Li–Qiao (`arXiv:2203.06829v1`).

Both convex open-domain formulations (`U ⊆ ℝ` open with `uExact t p ∈ U`, covering singular
potentials such as the Flory–Huggins logarithmic potential on `(-1, 1)`) and global `C^2`
formulations are proved directly from smoothness and regularity hypotheses under standard Lean
axioms.

## Main declarations

* **Truncation residuals and bounds**:
  `firstOrderStepTruncU`, `firstOrderStepTruncS`,
  `firstOrderStep_exact_eqU`, `firstOrderStep_exact_eqS`,
  `sESAV1TruncU`, `sESAV1TruncS`,
  `exists_firstOrderStep_truncation_bound_on_open`,
  `exists_firstOrderStep_truncation_bound`,
  `exists_sESAV1_truncation_bound_on_open`,
  `exists_sESAV1_truncation_bound`.
* **Nonlinear weight and reaction Lipschitz bounds**:
  `savNonlinearLipschitzConst`,
  `savWeight_and_reaction_lipschitz_grid`,
  `savWeight_and_reaction_lipschitz_of_bounds`,
  `sESAV1_nonlinear_lipschitz_on_open`,
  `sESAV1_nonlinear_lipschitz`.
* **Non-degenerate double-well joint witness**:
  `exists_doubleWell_sESAV1_lipschitz_witness`.

## Source correspondence

* `sESAV_MBP_rev1.tex`:
  * Section 3.1.2 truncation residuals (lines 928–957).
  * Lemma 4 (lines 960–1007).

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2203_06829

section FirstOrderTruncation

/-- General single-step state truncation residual $R_{1u}$ of the first-order stabilized
exponential-SAV discretization over $[t_0, t_0 + \delta]$:
$$R_{1u} = \frac{I_h u_e(t_0 + \delta) - I_h u_e(t_0)}{\delta}
  - \varepsilon^2 \Delta_h I_h u_e(t_0 + \delta)
  - g_e f(I_h u_e(t_0)) + \kappa g_e \bigl(I_h u_e(t_0 + \delta) - I_h u_e(t_0)\bigr),$$
where $s_e(t) = E_1(u_e(t))$ and $g_e = g(I_h u_e(t_0), s_e(t_0))$. -/
@[expose]
noncomputable def firstOrderStepTruncU (L ε κ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (uExact : ℝ → ℝ × ℝ → ℝ) (t0 δ : ℝ) : ZMod M × ZMod M → ℝ :=
  discreteTimeDiff δ (gridRestrict L M (uExact (t0 + δ))) (gridRestrict L M (uExact t0)) -
    (ε ^ 2 • discreteLaplacian L M (gridRestrict L M (uExact (t0 + δ))) +
      savWeight L M F (gridRestrict L M (uExact t0))
        (allenCahnPotentialEnergy L F (uExact t0)) •
        (fun p ↦ f (uExact t0 (gridPoint L M p))) -
      (κ * savWeight L M F (gridRestrict L M (uExact t0))
        (allenCahnPotentialEnergy L F (uExact t0))) •
        (gridRestrict L M (uExact (t0 + δ)) - gridRestrict L M (uExact t0)))

/-- Definitional unfolding of `firstOrderStepTruncU`. -/
theorem firstOrderStepTruncU_def (L ε κ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (uExact : ℝ → ℝ × ℝ → ℝ) (t0 δ : ℝ) :
    firstOrderStepTruncU L ε κ M F f uExact t0 δ =
      discreteTimeDiff δ (gridRestrict L M (uExact (t0 + δ))) (gridRestrict L M (uExact t0)) -
        (ε ^ 2 • discreteLaplacian L M (gridRestrict L M (uExact (t0 + δ))) +
          savWeight L M F (gridRestrict L M (uExact t0))
            (allenCahnPotentialEnergy L F (uExact t0)) •
            (fun p ↦ f (uExact t0 (gridPoint L M p))) -
          (κ * savWeight L M F (gridRestrict L M (uExact t0))
            (allenCahnPotentialEnergy L F (uExact t0))) •
            (gridRestrict L M (uExact (t0 + δ)) - gridRestrict L M (uExact t0))) := rfl

@[simp, grind =]
theorem firstOrderStepTruncU_apply (L ε κ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (uExact : ℝ → ℝ × ℝ → ℝ) (t0 δ : ℝ) (p : ZMod M × ZMod M) :
    firstOrderStepTruncU L ε κ M F f uExact t0 δ p =
      (uExact (t0 + δ) (gridPoint L M p) - uExact t0 (gridPoint L M p)) / δ -
        (ε ^ 2 * discreteLaplacian L M (gridRestrict L M (uExact (t0 + δ))) p +
          savWeight L M F (gridRestrict L M (uExact t0))
            (allenCahnPotentialEnergy L F (uExact t0)) * f (uExact t0 (gridPoint L M p)) -
          (κ * savWeight L M F (gridRestrict L M (uExact t0))
            (allenCahnPotentialEnergy L F (uExact t0))) *
            (uExact (t0 + δ) (gridPoint L M p) - uExact t0 (gridPoint L M p))) := by
  simp only [firstOrderStepTruncU_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    discreteTimeDiff_apply, gridRestrict_apply, smul_eq_mul]

/-- Exact consistency equation for the nodal state trajectory over $[t_0, t_0 + \delta]$. -/
theorem firstOrderStep_exact_eqU (L ε κ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (uExact : ℝ → ℝ × ℝ → ℝ) (t0 δ : ℝ) :
    discreteTimeDiff δ (gridRestrict L M (uExact (t0 + δ))) (gridRestrict L M (uExact t0)) =
      ε ^ 2 • discreteLaplacian L M (gridRestrict L M (uExact (t0 + δ))) +
        savWeight L M F (gridRestrict L M (uExact t0))
          (allenCahnPotentialEnergy L F (uExact t0)) •
          (fun p ↦ f (uExact t0 (gridPoint L M p))) -
        (κ * savWeight L M F (gridRestrict L M (uExact t0))
          (allenCahnPotentialEnergy L F (uExact t0))) •
          (gridRestrict L M (uExact (t0 + δ)) - gridRestrict L M (uExact t0)) +
        firstOrderStepTruncU L ε κ M F f uExact t0 δ := by
  rw [firstOrderStepTruncU_def, add_sub_cancel]

/-- General single-step auxiliary-variable truncation residual $R_{1s}$ of the first-order
stabilized exponential-SAV discretization over $[t_0, t_0 + \delta]$:
$$R_{1s} = \frac{s_e(t_0 + \delta) - s_e(t_0)}{\delta}
  + g_e \Bigl\langle f(I_h u_e(t_0)),
    \frac{I_h u_e(t_0 + \delta) - I_h u_e(t_0)}{\delta} \Bigr\rangle.$$ -/
@[expose]
noncomputable def firstOrderStepTruncS (L : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (uExact : ℝ → ℝ × ℝ → ℝ) (t0 δ : ℝ) : ℝ :=
  (allenCahnPotentialEnergy L F (uExact (t0 + δ)) -
      allenCahnPotentialEnergy L F (uExact t0)) / δ +
    savWeight L M F (gridRestrict L M (uExact t0))
      (allenCahnPotentialEnergy L F (uExact t0)) *
      discreteInner L M (fun p ↦ f (uExact t0 (gridPoint L M p)))
        (discreteTimeDiff δ (gridRestrict L M (uExact (t0 + δ))) (gridRestrict L M (uExact t0)))

/-- Definitional unfolding of `firstOrderStepTruncS`. -/
theorem firstOrderStepTruncS_def (L : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (uExact : ℝ → ℝ × ℝ → ℝ) (t0 δ : ℝ) :
    firstOrderStepTruncS L M F f uExact t0 δ =
      (allenCahnPotentialEnergy L F (uExact (t0 + δ)) -
          allenCahnPotentialEnergy L F (uExact t0)) / δ +
        savWeight L M F (gridRestrict L M (uExact t0))
          (allenCahnPotentialEnergy L F (uExact t0)) *
          discreteInner L M (fun p ↦ f (uExact t0 (gridPoint L M p)))
            (discreteTimeDiff δ (gridRestrict L M (uExact (t0 + δ)))
              (gridRestrict L M (uExact t0))) := rfl

/-- Exact consistency equation for the continuous potential energy $s_e(t) = E_1(u_e(t))$ over
$[t_0, t_0 + \delta]$. -/
theorem firstOrderStep_exact_eqS (L : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (uExact : ℝ → ℝ × ℝ → ℝ) (t0 δ : ℝ) :
    (allenCahnPotentialEnergy L F (uExact (t0 + δ)) -
        allenCahnPotentialEnergy L F (uExact t0)) / δ =
      -savWeight L M F (gridRestrict L M (uExact t0))
          (allenCahnPotentialEnergy L F (uExact t0)) *
        discreteInner L M (fun p ↦ f (uExact t0 (gridPoint L M p)))
          (discreteTimeDiff δ (gridRestrict L M (uExact (t0 + δ)))
            (gridRestrict L M (uExact t0))) +
        firstOrderStepTruncS L M F f uExact t0 δ := by
  rw [firstOrderStepTruncS_def]; ring

/-- State truncation residual $R_{1u}^n$ of `sESAV1` over the $n$-th step $[n \tau, (n + 1)\tau]$.
-/
@[expose]
noncomputable def sESAV1TruncU (L ε κ τ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (uExact : ℝ → ℝ × ℝ → ℝ) (n : ℕ) : ZMod M × ZMod M → ℝ :=
  firstOrderStepTruncU L ε κ M F f uExact ((n : ℝ) * τ) τ

/-- Definitional unfolding of `sESAV1TruncU`. -/
theorem sESAV1TruncU_def (L ε κ τ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (uExact : ℝ → ℝ × ℝ → ℝ) (n : ℕ) :
    sESAV1TruncU L ε κ τ M F f uExact n =
      firstOrderStepTruncU L ε κ M F f uExact ((n : ℝ) * τ) τ := rfl

@[simp, grind =]
theorem sESAV1TruncU_apply (L ε κ τ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (uExact : ℝ → ℝ × ℝ → ℝ) (n : ℕ) (p : ZMod M × ZMod M) :
    sESAV1TruncU L ε κ τ M F f uExact n p =
      firstOrderStepTruncU L ε κ M F f uExact ((n : ℝ) * τ) τ p := rfl

/-- Auxiliary-variable truncation residual $R_{1s}^n$ of `sESAV1` over $[n \tau, (n + 1)\tau]$. -/
@[expose]
noncomputable def sESAV1TruncS (L τ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (uExact : ℝ → ℝ × ℝ → ℝ) (n : ℕ) : ℝ :=
  firstOrderStepTruncS L M F f uExact ((n : ℝ) * τ) τ

/-- Definitional unfolding of `sESAV1TruncS`. -/
theorem sESAV1TruncS_def (L τ : ℝ) (M : ℕ) [NeZero M] (F f : ℝ → ℝ)
    (uExact : ℝ → ℝ × ℝ → ℝ) (n : ℕ) :
    sESAV1TruncS L τ M F f uExact n =
      firstOrderStepTruncS L M F f uExact ((n : ℝ) * τ) τ := rfl

private lemma abs_add4_le (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  linarith [abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]

private lemma abs_add5_sub_le (a b c d e : ℝ) :
    |a - b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| := by
  linarith [abs_add_le (a - b + c + d) e, abs_add_le (a - b + c) d, abs_add_le (a - b) c,
    abs_sub a b]

private lemma abs_sub_le_of_hasDerivAt_Icc {g g' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hd : ∀ r ∈ Set.Icc a b, HasDerivAt g (g' r) r) (hC : ∀ r ∈ Set.Icc a b, |g' r| ≤ C) :
    |g b - g a| ≤ C * (b - a) := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr ↦ (hd r hr).hasDerivWithinAt)
    (fun r hr ↦ by simpa only [Real.norm_eq_abs] using hC r hr)
    (convex_Icc a b) (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using h

private lemma abs_forward_taylor_Icc {g g₁ g₂ : ℝ → ℝ} {t0 δ B : ℝ} (hδ : 0 < δ)
    (h1 : ∀ r ∈ Set.Icc t0 (t0 + δ), HasDerivAt g (g₁ r) r)
    (h2 : ∀ r ∈ Set.Icc t0 (t0 + δ), HasDerivAt g₁ (g₂ r) r)
    (hB : ∀ r ∈ Set.Icc t0 (t0 + δ), |g₂ r| ≤ B) :
    |(g (t0 + δ) - g t0) / δ - g₁ t0| ≤ B * δ / 2 := by
  let G : ℝ → ℝ := fun r ↦ g (t0 + r) - g t0 - r * g₁ t0
  have hdG : ∀ r ∈ Set.Icc 0 δ, HasDerivAt G (g₁ (t0 + r) - g₁ t0) r := fun r hr ↦ by
    have hcomp : HasDerivAt (fun t ↦ g (t0 + t)) (g₁ (t0 + r)) r :=
      ((h1 (t0 + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩).comp r
        ((hasDerivAt_id r).const_add t0)).congr_deriv (mul_one _)
    exact (hcomp.sub_const (g t0)).sub (((hasDerivAt_id r).mul_const (g₁ t0)).congr_deriv
      (one_mul _))
  have hbdG' : ∀ r ∈ Set.Icc 0 δ, |g₁ (t0 + r) - g₁ t0| ≤ B * r := fun r hr ↦ by
    simpa only [add_sub_cancel_left] using
      abs_sub_le_of_hasDerivAt_Icc (by linarith [hr.1] : t0 ≤ t0 + r)
        (fun s hs ↦ h2 s ⟨hs.1, hs.2.trans (by linarith [hr.2])⟩)
        (fun s hs ↦ hB s ⟨hs.1, hs.2.trans (by linarith [hr.2])⟩)
  have hGδ := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := G) (f' := fun r ↦ g₁ (t0 + r) - g₁ t0)
    (B := fun y : ℝ ↦ B / 2 * y ^ 2) (B' := fun y : ℝ ↦ B * y) (a := 0) (b := δ)
    (fun x hx ↦ (hdG x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hdG x (Set.Ico_subset_Icc_self hx)).hasDerivWithinAt)
    (by simp [G]) (fun x ↦ ((hasDerivAt_pow 2 x).const_mul (B / 2)).congr_deriv (by ring))
    (fun x hx ↦ by simpa only [Real.norm_eq_abs] using hbdG' x (Set.Ico_subset_Icc_self hx))
    ⟨hδ.le, le_rfl⟩
  rw [Real.norm_eq_abs] at hGδ
  rw [show (g (t0 + δ) - g t0) / δ - g₁ t0 = G δ / δ by simp only [G]; field_simp [hδ.ne'],
    abs_div, abs_of_pos hδ]
  exact (div_le_div_of_nonneg_right hGδ hδ.le).trans_eq (by field_simp [hδ.ne'])

private lemma abs_backward_taylor_Icc {g g₁ g₂ : ℝ → ℝ} {t0 δ B : ℝ} (hδ : 0 < δ)
    (h1 : ∀ r ∈ Set.Icc t0 (t0 + δ), HasDerivAt g (g₁ r) r)
    (h2 : ∀ r ∈ Set.Icc t0 (t0 + δ), HasDerivAt g₁ (g₂ r) r)
    (hB : ∀ r ∈ Set.Icc t0 (t0 + δ), |g₂ r| ≤ B) :
    |(g (t0 + δ) - g t0) / δ - g₁ (t0 + δ)| ≤ (3 / 2) * B * δ := by
  have hf := abs_forward_taylor_Icc hδ h1 h2 hB
  have hd := abs_sub_le_of_hasDerivAt_Icc (by linarith : t0 ≤ t0 + δ) h2 hB
  rw [add_sub_cancel_left] at hd
  calc |(g (t0 + δ) - g t0) / δ - g₁ (t0 + δ)|
      = |((g (t0 + δ) - g t0) / δ - g₁ t0) - (g₁ (t0 + δ) - g₁ t0)| := by ring_nf
    _ ≤ |(g (t0 + δ) - g t0) / δ - g₁ t0| + |g₁ (t0 + δ) - g₁ t0| := abs_sub _ _
    _ ≤ B * δ / 2 + B * δ := add_le_add hf hd
    _ = (3 / 2) * B * δ := by ring

private noncomputable def stDirDeriv (v : ℝ × (ℝ × ℝ)) (ψ : ℝ × (ℝ × ℝ) → ℝ)
    (q : ℝ × (ℝ × ℝ)) : ℝ :=
  fderiv ℝ ψ q v

private def IsSmoothPeriodicST (L T : ℝ) (k : ℕ) (ψ : ℝ × (ℝ × ℝ) → ℝ) : Prop :=
  ContDiff ℝ (k : ℕ) ψ ∧ ∀ t ∈ Set.Icc 0 T, IsPeriodic2D L (fun p ↦ ψ (t, p))

private lemma hasDerivAt_st_time {k : ℕ} {ψ : ℝ × (ℝ × ℝ) → ℝ}
    (hψ : ContDiff ℝ (k + 1 : ℕ) ψ) (t : ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun τ ↦ ψ (τ, p)) (stDirDeriv (1, (0, 0)) ψ (t, p)) t :=
  (((hψ.of_le (by norm_cast; omega : (1 : WithTop ℕ∞) ≤ (k + 1 : ℕ))).differentiable
    (by simp) (t, p)).hasFDerivAt).comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t p))

private lemma hasDerivAt_st_fst {k : ℕ} {ψ : ℝ × (ℝ × ℝ) → ℝ}
    (hψ : ContDiff ℝ (k + 1 : ℕ) ψ) (t x y : ℝ) :
    HasDerivAt (fun r ↦ ψ (t, (r, y))) (stDirDeriv (0, (1, 0)) ψ (t, (x, y))) x :=
  (((hψ.of_le (by norm_cast; omega : (1 : WithTop ℕ∞) ≤ (k + 1 : ℕ))).differentiable
    (by simp) (t, (x, y))).hasFDerivAt).comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk ((hasDerivAt_id x).prodMk (hasDerivAt_const x y)))

private lemma hasDerivAt_st_snd {k : ℕ} {ψ : ℝ × (ℝ × ℝ) → ℝ}
    (hψ : ContDiff ℝ (k + 1 : ℕ) ψ) (t x y : ℝ) :
    HasDerivAt (fun r ↦ ψ (t, (x, r))) (stDirDeriv (0, (0, 1)) ψ (t, (x, y))) y :=
  (((hψ.of_le (by norm_cast; omega : (1 : WithTop ℕ∞) ≤ (k + 1 : ℕ))).differentiable
    (by simp) (t, (x, y))).hasFDerivAt).comp_hasDerivAt y
    ((hasDerivAt_const y t).prodMk ((hasDerivAt_const y x).prodMk (hasDerivAt_id y)))

private lemma isSmoothPeriodicST_space {L T : ℝ} {k : ℕ} {ψ : ℝ × (ℝ × ℝ) → ℝ}
    (h : IsSmoothPeriodicST L T (k + 1) ψ) (v : ℝ × ℝ) :
    IsSmoothPeriodicST L T k (stDirDeriv (0, v) ψ) := by
  refine ⟨?_, fun t ht x y ↦ ?_⟩
  · change ContDiff ℝ (k : ℕ) (fun q ↦ (ContinuousLinearMap.apply ℝ ℝ (0, v)) (fderiv ℝ ψ q))
    exact (ContinuousLinearMap.apply ℝ ℝ (0, v)).contDiff.comp (h.1.fderiv_right (m := (k : ℕ))
      le_rfl)
  let ψt : ℝ × ℝ → ℝ := fun p ↦ ψ (t, p)
  have hval : ∀ p : ℝ × ℝ, fderiv ℝ ψt p v = stDirDeriv (0, v) ψ (t, p) := fun p ↦ by
    have hf : HasFDerivAt ψt
        ((fderiv ℝ ψ (t, p)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) p :=
      ((h.1.of_le (by norm_cast; omega : (1 : WithTop ℕ∞) ≤ (k + 1 : ℕ))).differentiable
        (by simp) (t, p)).hasFDerivAt.comp p ((hasFDerivAt_const t p).prodMk (hasFDerivAt_id p))
    rw [hf.fderiv]; rfl
  have h1 : (fun z : ℝ × ℝ ↦ ψt (z + (L, 0))) = ψt := by
    ext ⟨a, b⟩; simpa only [ψt, Prod.mk_add_mk, add_zero] using (h.2 t ht a b).1
  have h2 : (fun z : ℝ × ℝ ↦ ψt (z + (0, L))) = ψt := by
    ext ⟨a, b⟩; simpa only [ψt, Prod.mk_add_mk, add_zero] using (h.2 t ht a b).2
  have hf1 : fderiv ℝ ψt ((x, y) + (L, 0)) = fderiv ℝ ψt (x, y) := by
    rw [← fderiv_comp_add_right (f := ψt) (x := (x, y)) (L, 0), h1]
  have hf2 : fderiv ℝ ψt ((x, y) + (0, L)) = fderiv ℝ ψt (x, y) := by
    rw [← fderiv_comp_add_right (f := ψt) (x := (x, y)) (0, L), h2]
  exact ⟨by dsimp only; rw [← hval (x + L, y), ← hval (x, y)]
            simpa only [Prod.mk_add_mk, add_zero] using congrArg (· v) hf1,
    by dsimp only; rw [← hval (x, y + L), ← hval (x, y)]
       simpa only [Prod.mk_add_mk, add_zero] using congrArg (· v) hf2⟩

private lemma isSmoothPeriodicST_time {L T : ℝ} {k : ℕ} {ψ : ℝ × (ℝ × ℝ) → ℝ}
    (hT : 0 < T) (h : IsSmoothPeriodicST L T (k + 1) ψ) :
    IsSmoothPeriodicST L T k (stDirDeriv (1, (0, 0)) ψ) := by
  refine ⟨?_, fun t ht x y ↦ ?_⟩
  · change ContDiff ℝ (k : ℕ)
      (fun q ↦ (ContinuousLinearMap.apply ℝ ℝ (1, (0, 0))) (fderiv ℝ ψ q))
    exact (ContinuousLinearMap.apply ℝ ℝ (1, (0, 0))).contDiff.comp
      (h.1.fderiv_right (m := (k : ℕ)) le_rfl)
  have huniq : UniqueDiffWithinAt ℝ (Set.Icc 0 T) t := uniqueDiffOn_Icc hT t ht
  have hd_xy := (hasDerivAt_st_time h.1 t (x, y)).hasDerivWithinAt (s := Set.Icc 0 T)
  have hd_xL := (hasDerivAt_st_time h.1 t (x + L, y)).hasDerivWithinAt (s := Set.Icc 0 T)
  have hd_yL := (hasDerivAt_st_time h.1 t (x, y + L)).hasDerivWithinAt (s := Set.Icc 0 T)
  exact ⟨by dsimp only; rw [← hd_xL.derivWithin huniq, ← hd_xy.derivWithin huniq]
            exact derivWithin_congr (fun τ hτ ↦ (h.2 τ hτ x y).1) (h.2 t ht x y).1,
    by dsimp only; rw [← hd_yL.derivWithin huniq, ← hd_xy.derivWithin huniq]
       exact derivWithin_congr (fun τ hτ ↦ (h.2 τ hτ x y).2) (h.2 t ht x y).2⟩

private lemma exists_st_bound {L T : ℝ} {k : ℕ} {ψ : ℝ × (ℝ × ℝ) → ℝ}
    (hL : 0 < L) (hT : 0 ≤ T) (h : IsSmoothPeriodicST L T k ψ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Icc 0 T, ∀ p : ℝ × ℝ, |ψ (t, p)| ≤ B := by
  let K : Set (ℝ × (ℝ × ℝ)) := Set.Icc 0 T ×ˢ (Set.Icc 0 L ×ˢ Set.Icc 0 L)
  obtain ⟨q₀, _, hq₀⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_isMaxOn
    ⟨(0, (0, 0)), ⟨le_rfl, hT⟩, ⟨le_rfl, hL.le⟩, ⟨le_rfl, hL.le⟩⟩ h.1.continuous.abs.continuousOn
  refine ⟨|ψ q₀|, abs_nonneg _, fun t ht p ↦ ?_⟩
  obtain ⟨p', hp', heq⟩ := (h.2 t ht).exists_mem_Icc hL p
  exact heq ▸ hq₀ ⟨ht, hp'⟩

private lemma abs_exp_sub_one_le {R z : ℝ} (hz : |z| ≤ R) :
    Real.exp z ≤ Real.exp R ∧ |Real.exp z - 1| ≤ Real.exp R * |z| := by
  have hR0 : 0 ≤ R := (abs_nonneg z).trans hz
  refine ⟨Real.exp_le_exp.mpr ((le_abs_self z).trans hz), ?_⟩
  have hmvt := (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.exp) (f' := Real.exp)
    (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt)
    (fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]
      exact Real.exp_le_exp.mpr hx.2)
    ⟨by linarith, hR0⟩ (abs_le.mp hz)
  simpa only [Real.exp_zero, sub_zero, Real.norm_eq_abs] using hmvt

private lemma second_deriv_comp_mul_1D {U : Set ℝ} {g g₁ g₂ u u₁ u₂ v v₁ v₂ : ℝ → ℝ}
    {M0 M1 M2 Bu1 Bu2 Bv0 Bv1 Bv2 : ℝ}
    (hg1 : ∀ ξ ∈ U, HasDerivAt g (g₁ ξ) ξ) (hg2 : ∀ ξ ∈ U, HasDerivAt g₁ (g₂ ξ) ξ)
    (hu_mem : ∀ r, u r ∈ U)
    (hu1 : ∀ r, HasDerivAt u (u₁ r) r) (hu2 : ∀ r, HasDerivAt u₁ (u₂ r) r)
    (hv1 : ∀ r, HasDerivAt v (v₁ r) r) (hv2 : ∀ r, HasDerivAt v₁ (v₂ r) r)
    (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (_hBv0 : 0 ≤ Bv0) (hBu1 : 0 ≤ Bu1)
    (hb_g0 : ∀ r, |g (u r)| ≤ M0) (hb_g1 : ∀ r, |g₁ (u r)| ≤ M1) (hb_g2 : ∀ r, |g₂ (u r)| ≤ M2)
    (hb_u1 : ∀ r, |u₁ r| ≤ Bu1) (hb_u2 : ∀ r, |u₂ r| ≤ Bu2)
    (hb_v0 : ∀ r, |v r| ≤ Bv0) (hb_v1 : ∀ r, |v₁ r| ≤ Bv1) (hb_v2 : ∀ r, |v₂ r| ≤ Bv2) :
    let d1 := fun r ↦ g₁ (u r) * u₁ r * v r + g (u r) * v₁ r
    let d2 := fun r ↦ (g₂ (u r) * (u₁ r) ^ 2 + g₁ (u r) * u₂ r) * v r +
      2 * g₁ (u r) * u₁ r * v₁ r + g (u r) * v₂ r
    (∀ r, HasDerivAt (fun s ↦ g (u s) * v s) (d1 r) r) ∧
      (∀ r, HasDerivAt d1 (d2 r) r) ∧
      (∀ r, |d2 r| ≤ (M2 * Bu1 ^ 2 + M1 * Bu2) * Bv0 + 2 * M1 * Bu1 * Bv1 + M0 * Bv2) := by
  dsimp only
  refine ⟨fun r ↦ (((hg1 _ (hu_mem r)).comp r (hu1 r)).mul (hv1 r)).congr_deriv
    (by simp only [Function.comp_apply]), fun r ↦ ?_, fun r ↦ ?_⟩
  · have hgu := (hg1 _ (hu_mem r)).comp r (hu1 r)
    have hg'u := (hg2 _ (hu_mem r)).comp r (hu1 r)
    exact (((hg'u.mul (hu2 r)).mul (hv1 r)).add (hgu.mul (hv2 r))).congr_deriv
      (by simp only [Function.comp_apply, Pi.mul_apply]; ring)
  · have ht1 : |(g₂ (u r) * u₁ r ^ 2 + g₁ (u r) * u₂ r) * v r| ≤
        (M2 * Bu1 ^ 2 + M1 * Bu2) * Bv0 := by
      rw [abs_mul]
      refine mul_le_mul ?_ (hb_v0 r) (abs_nonneg _)
        (add_nonneg (mul_nonneg hM2 (sq_nonneg _))
          (mul_nonneg hM1 ((abs_nonneg _).trans (hb_u2 r))))
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul, abs_pow]
      exact add_le_add
        (mul_le_mul (hb_g2 r) (pow_le_pow_left₀ (abs_nonneg _) (hb_u1 r) 2) (sq_nonneg _) hM2)
        (mul_le_mul (hb_g1 r) (hb_u2 r) (abs_nonneg _) hM1)
    have ht2 : |2 * g₁ (u r) * u₁ r * v₁ r| ≤ 2 * M1 * Bu1 * Bv1 := by
      simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left (hb_g1 r) (by norm_num)) (hb_u1 r)
          (abs_nonneg _) (by positivity))
        (hb_v1 r) (abs_nonneg _) (by positivity)
    have ht3 : |g (u r) * v₂ r| ≤ M0 * Bv2 := by
      rw [abs_mul]; exact mul_le_mul (hb_g0 r) (hb_v2 r) (abs_nonneg _) hM0
    linarith [abs_add_le
        ((g₂ (u r) * u₁ r ^ 2 + g₁ (u r) * u₂ r) * v r + 2 * g₁ (u r) * u₁ r * v₁ r)
        (g (u r) * v₂ r),
      abs_add_le ((g₂ (u r) * u₁ r ^ 2 + g₁ (u r) * u₂ r) * v r)
        (2 * g₁ (u r) * u₁ r * v₁ r)]

private lemma quadrature_st_comp_mul_le {L T : ℝ} {M : ℕ} [NeZero M] {U : Set ℝ} {ku kv : ℕ}
    {g g₁ g₂ : ℝ → ℝ} {ψu ψv : ℝ × (ℝ × ℝ) → ℝ}
    {M0 M1 M2 Bu1 Bu2 Bv0 Bv1 Bv2 t0 : ℝ}
    (hL : 0 < L) (ht0 : t0 ∈ Set.Icc 0 T) (hg_cont : ContinuousOn g U)
    (hg1 : ∀ ξ ∈ U, HasDerivAt g (g₁ ξ) ξ) (hg2 : ∀ ξ ∈ U, HasDerivAt g₁ (g₂ ξ) ξ)
    (hu : IsSmoothPeriodicST L T (ku + 2) ψu) (hv : IsSmoothPeriodicST L T (kv + 2) ψv)
    (hu_mem : ∀ p, ψu (t0, p) ∈ U)
    (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hBv0 : 0 ≤ Bv0) (hBu1 : 0 ≤ Bu1)
    (hb_g0 : ∀ p, |g (ψu (t0, p))| ≤ M0) (hb_g1 : ∀ p, |g₁ (ψu (t0, p))| ≤ M1)
    (hb_g2 : ∀ p, |g₂ (ψu (t0, p))| ≤ M2)
    (hb_ux1 : ∀ p, |stDirDeriv (0, (1, 0)) ψu (t0, p)| ≤ Bu1)
    (hb_uy1 : ∀ p, |stDirDeriv (0, (0, 1)) ψu (t0, p)| ≤ Bu1)
    (hb_ux2 : ∀ p, |stDirDeriv (0, (1, 0)) (stDirDeriv (0, (1, 0)) ψu) (t0, p)| ≤ Bu2)
    (hb_uy2 : ∀ p, |stDirDeriv (0, (0, 1)) (stDirDeriv (0, (0, 1)) ψu) (t0, p)| ≤ Bu2)
    (hb_v0 : ∀ p, |ψv (t0, p)| ≤ Bv0)
    (hb_vx1 : ∀ p, |stDirDeriv (0, (1, 0)) ψv (t0, p)| ≤ Bv1)
    (hb_vy1 : ∀ p, |stDirDeriv (0, (0, 1)) ψv (t0, p)| ≤ Bv1)
    (hb_vx2 : ∀ p, |stDirDeriv (0, (1, 0)) (stDirDeriv (0, (1, 0)) ψv) (t0, p)| ≤ Bv2)
    (hb_vy2 : ∀ p, |stDirDeriv (0, (0, 1)) (stDirDeriv (0, (0, 1)) ψv) (t0, p)| ≤ Bv2) :
    |discreteInner L M (gridRestrict L M (fun p ↦ g (ψu (t0, p)) * ψv (t0, p))) (fun _ ↦ 1) -
        boxIntegral L (fun p ↦ g (ψu (t0, p)) * ψv (t0, p))| ≤
      ((M2 * Bu1 ^ 2 + M1 * Bu2) * Bv0 + 2 * M1 * Bu1 * Bv1 + M0 * Bv2) *
        L ^ 2 * (meshStep L M) ^ 2 / 6 := by
  have hux := isSmoothPeriodicST_space (k := ku + 1) hu (1, 0)
  have huy := isSmoothPeriodicST_space (k := ku + 1) hu (0, 1)
  have hvx := isSmoothPeriodicST_space (k := kv + 1) hv (1, 0)
  have hvy := isSmoothPeriodicST_space (k := kv + 1) hv (0, 1)
  have hx := fun y ↦ second_deriv_comp_mul_1D hg1 hg2 (fun r ↦ hu_mem (r, y))
    (fun r ↦ hasDerivAt_st_fst (k := ku + 1) hu.1 t0 r y)
    (fun r ↦ hasDerivAt_st_fst (k := ku) hux.1 t0 r y)
    (fun r ↦ hasDerivAt_st_fst (k := kv + 1) hv.1 t0 r y)
    (fun r ↦ hasDerivAt_st_fst (k := kv) hvx.1 t0 r y)
    hM0 hM1 hM2 hBv0 hBu1
    (fun r ↦ hb_g0 (r, y)) (fun r ↦ hb_g1 (r, y)) (fun r ↦ hb_g2 (r, y))
    (fun r ↦ hb_ux1 (r, y)) (fun r ↦ hb_ux2 (r, y))
    (fun r ↦ hb_v0 (r, y)) (fun r ↦ hb_vx1 (r, y)) (fun r ↦ hb_vx2 (r, y))
  have hy := fun x ↦ second_deriv_comp_mul_1D hg1 hg2 (fun r ↦ hu_mem (x, r))
    (fun r ↦ hasDerivAt_st_snd (k := ku + 1) hu.1 t0 x r)
    (fun r ↦ hasDerivAt_st_snd (k := ku) huy.1 t0 x r)
    (fun r ↦ hasDerivAt_st_snd (k := kv + 1) hv.1 t0 x r)
    (fun r ↦ hasDerivAt_st_snd (k := kv) hvy.1 t0 x r)
    hM0 hM1 hM2 hBv0 hBu1
    (fun r ↦ hb_g0 (x, r)) (fun r ↦ hb_g1 (x, r)) (fun r ↦ hb_g2 (x, r))
    (fun r ↦ hb_uy1 (x, r)) (fun r ↦ hb_uy2 (x, r))
    (fun r ↦ hb_v0 (x, r)) (fun r ↦ hb_vy1 (x, r)) (fun r ↦ hb_vy2 (x, r))
  rw [boxIntegral_def]
  exact abs_discreteInner_gridRestrict_one_sub_integral_le
    (φ := fun p ↦ g (ψu (t0, p)) * ψv (t0, p))
    (φx := fun p ↦ g₁ (ψu (t0, p)) * stDirDeriv (0, (1, 0)) ψu (t0, p) * ψv (t0, p) +
      g (ψu (t0, p)) * stDirDeriv (0, (1, 0)) ψv (t0, p))
    (φxx := fun p ↦ (g₂ (ψu (t0, p)) * (stDirDeriv (0, (1, 0)) ψu (t0, p)) ^ 2 +
      g₁ (ψu (t0, p)) * stDirDeriv (0, (1, 0)) (stDirDeriv (0, (1, 0)) ψu) (t0, p)) * ψv (t0, p) +
      2 * g₁ (ψu (t0, p)) * stDirDeriv (0, (1, 0)) ψu (t0, p) *
        stDirDeriv (0, (1, 0)) ψv (t0, p) +
      g (ψu (t0, p)) * stDirDeriv (0, (1, 0)) (stDirDeriv (0, (1, 0)) ψv) (t0, p))
    (φy := fun p ↦ g₁ (ψu (t0, p)) * stDirDeriv (0, (0, 1)) ψu (t0, p) * ψv (t0, p) +
      g (ψu (t0, p)) * stDirDeriv (0, (0, 1)) ψv (t0, p))
    (φyy := fun p ↦ (g₂ (ψu (t0, p)) * (stDirDeriv (0, (0, 1)) ψu (t0, p)) ^ 2 +
      g₁ (ψu (t0, p)) * stDirDeriv (0, (0, 1)) (stDirDeriv (0, (0, 1)) ψu) (t0, p)) * ψv (t0, p) +
      2 * g₁ (ψu (t0, p)) * stDirDeriv (0, (0, 1)) ψu (t0, p) *
        stDirDeriv (0, (0, 1)) ψv (t0, p) +
      g (ψu (t0, p)) * stDirDeriv (0, (0, 1)) (stDirDeriv (0, (0, 1)) ψv) (t0, p))
    hL (fun x y ↦ (((hu.2 t0 ht0).comp g).mul (hv.2 t0 ht0)) x y)
    ((hg_cont.comp_continuous (hu.1.continuous.comp (continuous_const.prodMk continuous_id))
      hu_mem).mul (hv.1.continuous.comp (continuous_const.prodMk continuous_id)))
    (fun x y ↦ (hx y).1 x) (fun x y ↦ (hx y).2.1 x)
    (fun x y ↦ (hy x).1 y) (fun x y ↦ (hy x).2.1 y)
    (fun x y ↦ (hx y).2.2 x) (fun x y ↦ (hy x).2.2 y)

/-- **Uniform step-level truncation error bound (open-domain version)**: if $0 < L$, $0 < T$,
$U \subseteq \mathbb{R}$ is open, $f \in C^2(U)$, $F' = -f$ on $U$, and $u_e$ is a $C^4$ classical
$L$-periodic Allen–Cahn solution taking values in $U$ on $[0, T]$, then there exists $C_e > 0$
independent of $M$, $t_0$, and $\delta$ such that for all $M \neq 0$, $t_0 \ge 0$, and $\delta > 0$
with $t_0 + \delta \le T$,
$$\|R_{1u}(t_0, \delta)\| \le C_e (\delta + h^2), \qquad
  |R_{1s}(t_0, \delta)| \le C_e (\delta + h^2).$$ -/
theorem exists_firstOrderStep_truncation_bound_on_open
    {L T ε κ : ℝ} {U : Set ℝ} {F f : ℝ → ℝ} {uInit : ℝ × ℝ → ℝ}
    {uExact : ℝ → ℝ × ℝ → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hU_open : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (hFf : ∀ x ∈ U, HasDerivAt F (-f x) x)
    (hsol : IsClassicalAllenCahnSolution L T ε f uInit uExact)
    (hu_reg : ContDiff ℝ 4 (Function.uncurry uExact))
    (hu_mem : ∀ t ∈ Set.Icc 0 T, ∀ p : ℝ × ℝ, uExact t p ∈ U) :
    ∃ Ce > 0, ∀ (M : ℕ) [NeZero M], ∀ t0 δ : ℝ,
      0 ≤ t0 → 0 < δ → t0 + δ ≤ T →
        discreteL2Norm L M (firstOrderStepTruncU L ε κ M F f uExact t0 δ) ≤
          Ce * (δ + (meshStep L M) ^ 2) ∧
        |firstOrderStepTruncS L M F f uExact t0 δ| ≤
          Ce * (δ + (meshStep L M) ^ 2) := by
  let Ufn : ℝ × (ℝ × ℝ) → ℝ := Function.uncurry uExact
  have hs_u : IsSmoothPeriodicST L T 4 Ufn := ⟨hu_reg, hsol.periodic⟩
  have hs_ut := isSmoothPeriodicST_time hT (k := 3) hs_u
  have hs_utt := isSmoothPeriodicST_time hT (k := 2) hs_ut
  have hs_ux := isSmoothPeriodicST_space (k := 3) hs_u (1, 0)
  have hs_uxx := isSmoothPeriodicST_space (k := 2) hs_ux (1, 0)
  have hs_uxxx := isSmoothPeriodicST_space (k := 1) hs_uxx (1, 0)
  have hs_ux4 := isSmoothPeriodicST_space (k := 0) hs_uxxx (1, 0)
  have hs_uy := isSmoothPeriodicST_space (k := 3) hs_u (0, 1)
  have hs_uyy := isSmoothPeriodicST_space (k := 2) hs_uy (0, 1)
  have hs_uyyy := isSmoothPeriodicST_space (k := 1) hs_uyy (0, 1)
  have hs_uy4 := isSmoothPeriodicST_space (k := 0) hs_uyyy (0, 1)
  have hs_utx := isSmoothPeriodicST_space (k := 2) hs_ut (1, 0)
  have hs_utxx := isSmoothPeriodicST_space (k := 1) hs_utx (1, 0)
  have hs_uty := isSmoothPeriodicST_space (k := 2) hs_ut (0, 1)
  have hs_utyy := isSmoothPeriodicST_space (k := 1) hs_uty (0, 1)
  obtain ⟨B_ut, hB_ut0, hB_ut⟩ := exists_st_bound hL hT.le hs_ut
  obtain ⟨B_utt, hB_utt0, hB_utt⟩ := exists_st_bound hL hT.le hs_utt
  obtain ⟨B_ux, hB_ux0, hB_ux⟩ := exists_st_bound hL hT.le hs_ux
  obtain ⟨B_uy, _, hB_uy⟩ := exists_st_bound hL hT.le hs_uy
  obtain ⟨B_uxx, hB_uxx0, hB_uxx⟩ := exists_st_bound hL hT.le hs_uxx
  obtain ⟨B_uyy, _, hB_uyy⟩ := exists_st_bound hL hT.le hs_uyy
  obtain ⟨B_ux4, hB_ux40, hB_ux4⟩ := exists_st_bound hL hT.le hs_ux4
  obtain ⟨B_uy4, _, hB_uy4⟩ := exists_st_bound hL hT.le hs_uy4
  obtain ⟨B_utx, hB_utx0, hB_utx⟩ := exists_st_bound hL hT.le hs_utx
  obtain ⟨B_uty, _, hB_uty⟩ := exists_st_bound hL hT.le hs_uty
  obtain ⟨B_utxx, hB_utxx0, hB_utxx⟩ := exists_st_bound hL hT.le hs_utxx
  obtain ⟨B_utyy, _, hB_utyy⟩ := exists_st_bound hL hT.le hs_utyy
  let B_u1 : ℝ := max B_ux B_uy
  let B_u2 : ℝ := max B_uxx B_uyy
  let B_u4 : ℝ := max B_ux4 B_uy4
  let B_ut1 : ℝ := max B_utx B_uty
  let B_ut2 : ℝ := max B_utxx B_utyy
  have hB_u10 : 0 ≤ B_u1 := le_max_of_le_left hB_ux0
  have hB_u20 : 0 ≤ B_u2 := le_max_of_le_left hB_uxx0
  have hB_u40 : 0 ≤ B_u4 := le_max_of_le_left hB_ux40
  have hB_ut10 : 0 ≤ B_ut1 := le_max_of_le_left hB_utx0
  have hB_ut20 : 0 ≤ B_ut2 := le_max_of_le_left hB_utxx0
  let S : Set ℝ := Ufn '' (Set.Icc 0 T ×ˢ (Set.Icc 0 L ×ˢ Set.Icc 0 L))
  have hS_comp : IsCompact S :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image hu_reg.continuous
  have hS_sub : S ⊆ U := by rintro _ ⟨⟨t, p⟩, ⟨ht, _⟩, rfl⟩; exact hu_mem t ht p
  have hu_in_S : ∀ t ∈ Set.Icc 0 T, ∀ p : ℝ × ℝ, uExact t p ∈ S := fun t ht p ↦ by
    obtain ⟨p', hp', heq⟩ := (hsol.periodic t ht).exists_mem_Icc hL p
    exact heq ▸ ⟨(t, p'), ⟨ht, hp'⟩, rfl⟩
  have hf' : ContDiffOn ℝ 1 (deriv f) U := hf.deriv_of_isOpen hU_open (by norm_num)
  have hF_cont : ContinuousOn F U := fun ξ hξ ↦ (hFf ξ hξ).continuousAt.continuousWithinAt
  obtain ⟨M_F0, hM_F0⟩ := hS_comp.exists_bound_of_continuousOn (hF_cont.mono hS_sub)
  obtain ⟨M_f0, hM_f0⟩ := hS_comp.exists_bound_of_continuousOn (hf.continuousOn.mono hS_sub)
  obtain ⟨M_f10, hM_f10⟩ := hS_comp.exists_bound_of_continuousOn (hf'.continuousOn.mono hS_sub)
  obtain ⟨M_f20, hM_f20⟩ := hS_comp.exists_bound_of_continuousOn
    ((hf'.continuousOn_deriv_of_isOpen hU_open le_rfl).mono hS_sub)
  let M_F : ℝ := max 0 M_F0
  let M_f : ℝ := max 0 M_f0
  let M_f1 : ℝ := max 0 M_f10
  let M_f2 : ℝ := max 0 M_f20
  have hM_F_nn : 0 ≤ M_F := le_max_left 0 M_F0
  have hM_f_nn : 0 ≤ M_f := le_max_left 0 M_f0
  have hM_f1_nn : 0 ≤ M_f1 := le_max_left 0 M_f10
  have hM_f2_nn : 0 ≤ M_f2 := le_max_left 0 M_f20
  have habs_F : ∀ t ∈ Set.Icc 0 T, ∀ p : ℝ × ℝ, |F (uExact t p)| ≤ M_F := fun t ht p ↦
    (Real.norm_eq_abs _ ▸ hM_F0 _ (hu_in_S t ht p)).trans (le_max_right 0 M_F0)
  have habs_f : ∀ t ∈ Set.Icc 0 T, ∀ p : ℝ × ℝ, |f (uExact t p)| ≤ M_f := fun t ht p ↦
    (Real.norm_eq_abs _ ▸ hM_f0 _ (hu_in_S t ht p)).trans (le_max_right 0 M_f0)
  have habs_f1 : ∀ t ∈ Set.Icc 0 T, ∀ p : ℝ × ℝ, |deriv f (uExact t p)| ≤ M_f1 := fun t ht p ↦
    (Real.norm_eq_abs _ ▸ hM_f10 _ (hu_in_S t ht p)).trans (le_max_right 0 M_f10)
  have habs_f2 : ∀ t ∈ Set.Icc 0 T, ∀ p : ℝ × ℝ,
      |deriv (deriv f) (uExact t p)| ≤ M_f2 := fun t ht p ↦
    (Real.norm_eq_abs _ ▸ hM_f20 _ (hu_in_S t ht p)).trans (le_max_right 0 M_f20)
  have hdf_at : ∀ ξ ∈ U, HasDerivAt f (deriv f ξ) ξ := fun ξ hξ ↦
    ((hf.contDiffAt (hU_open.mem_nhds hξ)).differentiableAt (by simp)).hasDerivAt
  have hdf'_at : ∀ ξ ∈ U, HasDerivAt (deriv f) (deriv (deriv f) ξ) ξ := fun ξ hξ ↦
    ((hf'.contDiffAt (hU_open.mem_nhds hξ)).differentiableAt (by simp)).hasDerivAt
  let B_F2 : ℝ := M_f1 * B_u1 ^ 2 + M_f * B_u2
  let C_F : ℝ := B_F2 * L ^ 2 / 6
  let G_e : ℝ := Real.exp (C_F * L ^ 2)
  let C_ge : ℝ := G_e * C_F
  let C_u_δ : ℝ := L * ((3 / 2) * B_utt + M_f1 * B_ut + |κ| * G_e * B_ut)
  let C_u_h : ℝ := L * (ε ^ 2 * (B_u4 / 6) + M_f * C_ge)
  let B_γ2 : ℝ := M_f1 * B_ut ^ 2 + M_f * B_utt
  let B_ψ2 : ℝ := (M_f2 * B_u1 ^ 2 + M_f1 * B_u2) * B_ut + 2 * M_f1 * B_u1 * B_ut1 +
    M_f * B_ut2
  let C_s_δ : ℝ := L ^ 2 * (B_γ2 / 2) + G_e * L ^ 2 * M_f * (B_utt / 2)
  let C_s_h : ℝ := B_ψ2 * L ^ 2 / 6 + C_ge * L ^ 2 * M_f * B_ut
  let Ce : ℝ := max (max C_u_δ C_u_h) (max C_s_δ C_s_h) + 1
  have hCe_pos : 0 < Ce := by
    have h0 : 0 ≤ C_u_δ := by positivity
    positivity
  refine ⟨Ce, hCe_pos, fun M _ t0 δ ht0 hδ ht1_le ↦ ?_⟩
  let t1 : ℝ := t0 + δ
  have ht0_mem : t0 ∈ Set.Icc 0 T := ⟨ht0, by linarith⟩
  have ht1_mem : t1 ∈ Set.Icc 0 T := ⟨by linarith, ht1_le⟩
  have ht1_ioc : t1 ∈ Set.Ioc 0 T := ⟨by linarith, ht1_le⟩
  let h : ℝ := meshStep L M
  have hh_pos : 0 < h := meshStep_pos hL
  have hh_le_L : h ≤ L := by
    rw [show h = L / (M : ℝ) from meshStep_def L M]
    exact div_le_self hL.le (by exact_mod_cast NeZero.one_le)
  let ut := stDirDeriv (1, (0, 0)) Ufn
  let utt := stDirDeriv (1, (0, 0)) ut
  let ux := stDirDeriv (0, (1, 0)) Ufn
  let uxx := stDirDeriv (0, (1, 0)) ux
  let uy := stDirDeriv (0, (0, 1)) Ufn
  let uyy := stDirDeriv (0, (0, 1)) uy
  let ge : ℝ := savWeight L M F (gridRestrict L M (uExact t0))
    (allenCahnPotentialEnergy L F (uExact t0))
  have hge_bounds : ge ≤ G_e ∧ |ge - 1| ≤ C_ge * h ^ 2 := by
    have hs_one : IsSmoothPeriodicST L T 2 (fun _ ↦ (1 : ℝ)) :=
      ⟨contDiff_const, fun _ _ ↦ IsPeriodic2D.const L 1⟩
    have hconst_zero : ∀ v : ℝ × (ℝ × ℝ), stDirDeriv v (fun _ ↦ (1 : ℝ)) = fun _ ↦ 0 :=
      fun v ↦ funext fun q ↦ by simp [stDirDeriv]
    have hquad := quadrature_st_comp_mul_le (L := L) (T := T) (M := M) (U := U) (ku := 2) (kv := 0)
      (g := F) (g₁ := fun ξ ↦ -f ξ) (g₂ := fun ξ ↦ -deriv f ξ)
      (ψu := Ufn) (ψv := fun _ ↦ 1)
      (M0 := M_F) (M1 := M_f) (M2 := M_f1) (Bu1 := B_u1) (Bu2 := B_u2)
      (Bv0 := 1) (Bv1 := 0) (Bv2 := 0)
      hL ht0_mem hF_cont hFf (fun ξ hξ ↦ (hdf_at ξ hξ).neg) hs_u hs_one (hu_mem t0 ht0_mem)
      hM_F_nn hM_f_nn hM_f1_nn zero_le_one hB_u10
      (habs_F t0 ht0_mem)
      (fun p ↦ by rw [abs_neg]; exact habs_f t0 ht0_mem p)
      (fun p ↦ by rw [abs_neg]; exact habs_f1 t0 ht0_mem p)
      (fun p ↦ (hB_ux t0 ht0_mem p).trans (le_max_left _ _))
      (fun p ↦ (hB_uy t0 ht0_mem p).trans (le_max_right _ _))
      (fun p ↦ (hB_uxx t0 ht0_mem p).trans (le_max_left _ _))
      (fun p ↦ (hB_uyy t0 ht0_mem p).trans (le_max_right _ _))
      (fun _ ↦ by norm_num)
      (fun p ↦ by simp [hconst_zero]) (fun p ↦ by simp [hconst_zero])
      (fun p ↦ by simp [hconst_zero, stDirDeriv]) (fun p ↦ by simp [hconst_zero, stDirDeriv])
    have hΔE_eq : allenCahnPotentialEnergy L F (uExact t0) -
          discretePotentialEnergy L M F (gridRestrict L M (uExact t0)) =
        -(discreteInner L M (gridRestrict L M (fun p ↦ F (Ufn (t0, p)) * 1)) (fun _ ↦ 1) -
          boxIntegral L (fun p ↦ F (Ufn (t0, p)) * 1)) := by
      simp only [Ufn, Function.uncurry_apply_pair, mul_one, allenCahnPotentialEnergy_def,
        discretePotentialEnergy_def, gridRestrict_comp L M F (uExact t0)]; ring
    have hΔE_h : |allenCahnPotentialEnergy L F (uExact t0) -
        discretePotentialEnergy L M F (gridRestrict L M (uExact t0))| ≤ C_F * h ^ 2 := by
      rw [hΔE_eq, abs_neg]; exact hquad.trans_eq (by dsimp only [C_F, B_F2, h]; ring)
    have hΔE_R : |allenCahnPotentialEnergy L F (uExact t0) -
        discretePotentialEnergy L M F (gridRestrict L M (uExact t0))| ≤ C_F * L ^ 2 :=
      hΔE_h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh_pos.le hh_le_L 2) (by positivity))
    obtain ⟨hexp_le, hexp_sub⟩ := abs_exp_sub_one_le hΔE_R
    rw [show ge = Real.exp (allenCahnPotentialEnergy L F (uExact t0) -
      discretePotentialEnergy L M F (gridRestrict L M (uExact t0))) from
      savWeight_eq_exp_sub L M F _ _]
    exact ⟨hexp_le, (hexp_sub.trans (mul_le_mul_of_nonneg_left hΔE_h (Real.exp_pos _).le)).trans_eq
      (by dsimp only [C_ge]; ring)⟩
  have hge_pos : 0 < ge := savWeight_pos L M F _ _
  have htruncU : discreteL2Norm L M (firstOrderStepTruncU L ε κ M F f uExact t0 δ) ≤
      Ce * (δ + h ^ 2) := by
    have hlap_eq : ∀ p : ℝ × ℝ, continuousLaplacian (uExact t1) p =
        uxx (t1, p) + uyy (t1, p) := fun p ↦ by
      have hpx : ∀ q : ℝ × ℝ, partialX (uExact t1) q = ux (t1, q) := fun q ↦
        (partialX_def _ q).trans (hasDerivAt_st_fst (k := 3) hu_reg t1 q.1 q.2).deriv
      have hpy : ∀ q : ℝ × ℝ, partialY (uExact t1) q = uy (t1, q) := fun q ↦
        (partialY_def _ q).trans (hasDerivAt_st_snd (k := 3) hu_reg t1 q.1 q.2).deriv
      rw [continuousLaplacian_def, partialXX_def, partialYY_def,
        show (fun x ↦ partialX (uExact t1) (x, p.2)) = fun x ↦ ux (t1, (x, p.2)) from
          funext fun x ↦ hpx (x, p.2),
        show (fun y ↦ partialY (uExact t1) (p.1, y)) = fun y ↦ uy (t1, (p.1, y)) from
          funext fun y ↦ hpy (p.1, y),
        (hasDerivAt_st_fst (k := 2) hs_ux.1 t1 p.1 p.2).deriv,
        (hasDerivAt_st_snd (k := 2) hs_uy.1 t1 p.1 p.2).deriv]
    have hlap_err := norm_discreteLaplacian_gridRestrict_sub_le (L := L) (M := M) (B := B_u4)
      (φ := uExact t1) (φx := fun p ↦ ux (t1, p)) (φxx := fun p ↦ uxx (t1, p))
      (φxxx := fun p ↦ stDirDeriv (0, (1, 0)) uxx (t1, p))
      (φxxxx := fun p ↦ stDirDeriv (0, (1, 0)) (stDirDeriv (0, (1, 0)) uxx) (t1, p))
      (φy := fun p ↦ uy (t1, p)) (φyy := fun p ↦ uyy (t1, p))
      (φyyy := fun p ↦ stDirDeriv (0, (0, 1)) uyy (t1, p))
      (φyyyy := fun p ↦ stDirDeriv (0, (0, 1)) (stDirDeriv (0, (0, 1)) uyy) (t1, p))
      hL (fun x y ↦ hsol.periodic t1 ht1_mem x y)
      (fun x y ↦ hasDerivAt_st_fst (k := 3) hu_reg t1 x y)
      (fun x y ↦ hasDerivAt_st_fst (k := 2) hs_ux.1 t1 x y)
      (fun x y ↦ hasDerivAt_st_fst (k := 1) hs_uxx.1 t1 x y)
      (fun x y ↦ hasDerivAt_st_fst (k := 0) hs_uxxx.1 t1 x y)
      (fun x y ↦ hasDerivAt_st_snd (k := 3) hu_reg t1 x y)
      (fun x y ↦ hasDerivAt_st_snd (k := 2) hs_uy.1 t1 x y)
      (fun x y ↦ hasDerivAt_st_snd (k := 1) hs_uyy.1 t1 x y)
      (fun x y ↦ hasDerivAt_st_snd (k := 0) hs_uyyy.1 t1 x y)
      (fun x y ↦ (hB_ux4 t1 ht1_mem (x, y)).trans (le_max_left _ _))
      (fun x y ↦ (hB_uy4 t1 ht1_mem (x, y)).trans (le_max_right _ _))
    have hsup : ‖firstOrderStepTruncU L ε κ M F f uExact t0 δ‖ ≤
        ((3 / 2) * B_utt + M_f1 * B_ut + |κ| * G_e * B_ut) * δ +
          (ε ^ 2 * (B_u4 / 6) + M_f * C_ge) * h ^ 2 := by
      refine norm_grid_le_iff.mpr fun p ↦ ?_
      let xp := gridPoint L M p
      have hpde := hsol.pde t1 ht1_ioc xp
      have hut_t1 : deriv (fun s ↦ uExact s xp) t1 = ut (t1, xp) :=
        (hasDerivAt_st_time (k := 3) hu_reg t1 xp).deriv
      rw [hut_t1, hlap_eq xp] at hpde
      have hT1 : |(uExact t1 xp - uExact t0 xp) / δ - ut (t1, xp)| ≤ (3 / 2) * B_utt * δ :=
        abs_backward_taylor_Icc hδ
          (fun r _ ↦ hasDerivAt_st_time (k := 3) hu_reg r xp)
          (fun r _ ↦ hasDerivAt_st_time (k := 2) hs_ut.1 r xp)
          (fun r hr ↦ hB_utt r ⟨ht0.trans hr.1, hr.2.trans ht1_le⟩ xp)
      have hT2 : |ε ^ 2 * (discreteLaplacian L M (gridRestrict L M (uExact t1)) p -
          (uxx (t1, xp) + uyy (t1, xp)))| ≤ ε ^ 2 * (B_u4 / 6) * h ^ 2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
        have hpt : |discreteLaplacian L M (gridRestrict L M (uExact t1)) p -
            (uxx (t1, xp) + uyy (t1, xp))| ≤ B_u4 * h ^ 2 / 6 := by
          simpa only [Pi.sub_apply, gridRestrict_apply, xp, h] using
            (abs_apply_le_norm _ p).trans hlap_err
        exact (mul_le_mul_of_nonneg_left hpt (sq_nonneg ε)).trans_eq (by ring)
      have hdiff_u : |uExact t1 xp - uExact t0 xp| ≤ B_ut * δ := by
        have h := abs_sub_le_of_hasDerivAt_Icc (by linarith : t0 ≤ t0 + δ)
          (fun r _ ↦ hasDerivAt_st_time (k := 3) hu_reg r xp)
          (fun r hr ↦ hB_ut r ⟨ht0.trans hr.1, hr.2.trans ht1_le⟩ xp)
        simpa only [Ufn, Function.uncurry_apply_pair, t1, add_sub_cancel_left] using h
      have hT3 : |f (uExact t1 xp) - f (uExact t0 xp)| ≤ (M_f1 * B_ut) * δ := by
        have h := abs_sub_le_of_hasDerivAt_Icc (by linarith : t0 ≤ t0 + δ)
          (fun r hr ↦ (hdf_at _ (hu_mem r ⟨ht0.trans hr.1, hr.2.trans ht1_le⟩ xp)).comp r
            (hasDerivAt_st_time (k := 3) hu_reg r xp))
          (fun r hr ↦ by
            have hr_mem : r ∈ Set.Icc 0 T := ⟨ht0.trans hr.1, hr.2.trans ht1_le⟩
            rw [abs_mul]
            exact mul_le_mul (habs_f1 r hr_mem xp) (hB_ut r hr_mem xp) (abs_nonneg _) hM_f1_nn)
        simpa only [Function.comp_apply, Ufn, Function.uncurry_apply_pair, t1,
          add_sub_cancel_left] using h
      have hT4 : |(1 - ge) * f (uExact t0 xp)| ≤ M_f * C_ge * h ^ 2 := by
        rw [abs_mul, abs_sub_comm]
        exact (mul_le_mul hge_bounds.2 (habs_f t0 ht0_mem xp) (abs_nonneg _)
          (by positivity)).trans_eq (by ring)
      have hT5 : |κ * ge * (uExact t1 xp - uExact t0 xp)| ≤ |κ| * G_e * B_ut * δ := by
        rw [abs_mul, abs_mul, abs_of_pos hge_pos]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hge_bounds.1 (abs_nonneg κ)) hdiff_u
          (abs_nonneg _) (mul_nonneg (abs_nonneg κ) (Real.exp_pos _).le)).trans_eq (by ring)
      have hdecomp : firstOrderStepTruncU L ε κ M F f uExact t0 δ p =
          ((uExact t1 xp - uExact t0 xp) / δ - ut (t1, xp)) -
            ε ^ 2 * (discreteLaplacian L M (gridRestrict L M (uExact t1)) p -
              (uxx (t1, xp) + uyy (t1, xp))) +
            (f (uExact t1 xp) - f (uExact t0 xp)) +
            (1 - ge) * f (uExact t0 xp) +
            κ * ge * (uExact t1 xp - uExact t0 xp) := by
        rw [firstOrderStepTruncU_apply]; dsimp only [t1, xp, ge] at hpde ⊢; linarith
      rw [hdecomp]
      linarith [abs_add5_sub_le ((uExact t1 xp - uExact t0 xp) / δ - ut (t1, xp))
        (ε ^ 2 * (discreteLaplacian L M (gridRestrict L M (uExact t1)) p -
          (uxx (t1, xp) + uyy (t1, xp))))
        (f (uExact t1 xp) - f (uExact t0 xp))
        ((1 - ge) * f (uExact t0 xp))
        (κ * ge * (uExact t1 xp - uExact t0 xp))]
    have hl2 := (discreteL2Norm_le_mul_norm hL.le _).trans (mul_le_mul_of_nonneg_left hsup hL.le)
    have hCe_u1 : C_u_δ ≤ Ce :=
      ((le_max_left C_u_δ C_u_h).trans (le_max_left _ _)).trans (by dsimp only [Ce]; linarith)
    have hCe_u2 : C_u_h ≤ Ce :=
      ((le_max_right C_u_δ C_u_h).trans (le_max_left _ _)).trans (by dsimp only [Ce]; linarith)
    calc discreteL2Norm L M (firstOrderStepTruncU L ε κ M F f uExact t0 δ)
        ≤ C_u_δ * δ + C_u_h * h ^ 2 := hl2.trans_eq (by dsimp only [C_u_δ, C_u_h]; ring)
      _ ≤ Ce * δ + Ce * h ^ 2 := add_le_add (mul_le_mul_of_nonneg_right hCe_u1 hδ.le)
          (mul_le_mul_of_nonneg_right hCe_u2 (sq_nonneg h))
      _ = Ce * (δ + h ^ 2) := by ring
  have htruncS : |firstOrderStepTruncS L M F f uExact t0 δ| ≤ Ce * (δ + h ^ 2) := by
    let ψ : ℝ × ℝ → ℝ := fun p ↦ f (uExact t0 p) * ut (t0, p)
    have hψ_cont : Continuous ψ :=
      ((hf.continuousOn.comp_continuous
        (hu_reg.continuous.comp (continuous_const.prodMk continuous_id)) (hu_mem t0 ht0_mem)).mul
        (hs_ut.1.continuous.comp (continuous_const.prodMk continuous_id)))
    have hS1 : |(allenCahnPotentialEnergy L F (uExact t1) -
        allenCahnPotentialEnergy L F (uExact t0)) / δ + boxIntegral L ψ| ≤
        L ^ 2 * (B_γ2 / 2) * δ := by
      let rem : ℝ × ℝ → ℝ := fun p ↦ (F (uExact t1 p) - F (uExact t0 p)) / δ + ψ p
      have hF_t1_cont : Continuous (fun p ↦ F (uExact t1 p)) :=
        hF_cont.comp_continuous (hu_reg.continuous.comp (continuous_const.prodMk continuous_id))
          (hu_mem t1 ht1_mem)
      have hF_t0_cont : Continuous (fun p ↦ F (uExact t0 p)) :=
        hF_cont.comp_continuous (hu_reg.continuous.comp (continuous_const.prodMk continuous_id))
          (hu_mem t0 ht0_mem)
      have hrem_cont : Continuous rem :=
        ((hF_t1_cont.sub hF_t0_cont).mul continuous_const).add hψ_cont
      have hint_eq : (allenCahnPotentialEnergy L F (uExact t1) -
          allenCahnPotentialEnergy L F (uExact t0)) / δ + boxIntegral L ψ =
          boxIntegral L rem := by
        rw [allenCahnPotentialEnergy_def, allenCahnPotentialEnergy_def]
        have hadd := boxIntegral_add L hF_t1_cont hF_t0_cont.neg
        rw [boxIntegral_neg] at hadd
        have hsub : boxIntegral L (fun p ↦ F (uExact t1 p)) -
            boxIntegral L (fun p ↦ F (uExact t0 p)) =
            boxIntegral L (fun p ↦ F (uExact t1 p) - F (uExact t0 p)) := by
          simpa only [Pi.neg_apply, sub_eq_add_neg] using hadd.symm
        have hscale := (boxIntegral_const_mul L δ⁻¹
          (fun p ↦ F (uExact t1 p) - F (uExact t0 p))).symm
        have hadd2 := (boxIntegral_add L (φ := fun p ↦ δ⁻¹ * (F (uExact t1 p) - F (uExact t0 p)))
          (ψ := ψ) (continuous_const.mul (hF_t1_cont.sub hF_t0_cont)) hψ_cont).symm
        rw [hsub, div_eq_inv_mul, hscale]
        exact hadd2.trans (by congr 1; ext p; dsimp only [rem]; ring)
      have hrem_pt : ∀ p : ℝ × ℝ, |rem p| ≤ B_γ2 * δ / 2 := fun p ↦ by
        have h := abs_forward_taylor_Icc (g := fun r ↦ F (uExact r p))
          (g₁ := fun r ↦ -f (uExact r p) * ut (r, p))
          (g₂ := fun r ↦ -deriv f (uExact r p) * ut (r, p) ^ 2 - f (uExact r p) * utt (r, p))
          hδ
          (fun r hr ↦ (hFf _ (hu_mem r ⟨ht0.trans hr.1, hr.2.trans ht1_le⟩ p)).comp r
            (hasDerivAt_st_time (k := 3) hu_reg r p))
          (fun r hr ↦ by
            have hr_mem : r ∈ Set.Icc 0 T := ⟨ht0.trans hr.1, hr.2.trans ht1_le⟩
            have h1 := ((hdf_at _ (hu_mem r hr_mem p)).comp r
              (hasDerivAt_st_time (k := 3) hu_reg r p)).neg
            exact (h1.mul (hasDerivAt_st_time (k := 2) hs_ut.1 r p)).congr_deriv
              (by simp only [Function.comp_apply, Pi.neg_apply, Ufn,
                Function.uncurry_apply_pair, ut]; ring))
          (fun r hr ↦ by
            have hr_mem : r ∈ Set.Icc 0 T := ⟨ht0.trans hr.1, hr.2.trans ht1_le⟩
            have hsub_abs := abs_sub (-deriv f (uExact r p) * ut (r, p) ^ 2)
              (f (uExact r p) * utt (r, p))
            simp only [abs_mul, abs_neg, abs_pow] at hsub_abs
            exact hsub_abs.trans (add_le_add
              (mul_le_mul (habs_f1 r hr_mem p)
                (pow_le_pow_left₀ (abs_nonneg _) (hB_ut r hr_mem p) 2) (sq_nonneg _) hM_f1_nn)
              (mul_le_mul (habs_f r hr_mem p) (hB_utt r hr_mem p) (abs_nonneg _) hM_f_nn)))
        simpa only [rem, ψ, t1, neg_mul, sub_neg_eq_add] using h
      rw [hint_eq]
      have hup := boxIntegral_mono hL.le hrem_cont continuous_const
        fun p _ ↦ (le_abs_self _).trans (hrem_pt p)
      have hlo := boxIntegral_mono hL.le (continuous_const : Continuous fun _ ↦ -(B_γ2 * δ / 2))
        hrem_cont fun p _ ↦ neg_le_of_abs_le (hrem_pt p)
      rw [boxIntegral_const] at hup hlo
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    let Q := discreteInner L M (fun p ↦ f (uExact t0 (gridPoint L M p)))
      (gridRestrict L M (fun p ↦ ut (t0, p)))
    have hQ_eq : Q = discreteInner L M (gridRestrict L M ψ) (fun _ ↦ 1) := by
      simp only [Q, discreteInner_def, gridRestrict_apply, ψ, mul_one]
    have hS2 : |Q - boxIntegral L ψ| ≤ B_ψ2 * L ^ 2 * h ^ 2 / 6 := by
      rw [hQ_eq]
      exact quadrature_st_comp_mul_le (L := L) (T := T) (M := M) (U := U) (ku := 2) (kv := 1)
        (g := f) (g₁ := deriv f) (g₂ := deriv (deriv f)) (ψu := Ufn) (ψv := ut)
        (M0 := M_f) (M1 := M_f1) (M2 := M_f2) (Bu1 := B_u1) (Bu2 := B_u2)
        (Bv0 := B_ut) (Bv1 := B_ut1) (Bv2 := B_ut2)
        hL ht0_mem hf.continuousOn hdf_at hdf'_at hs_u hs_ut (hu_mem t0 ht0_mem)
        hM_f_nn hM_f1_nn hM_f2_nn hB_ut0 hB_u10
        (habs_f t0 ht0_mem) (habs_f1 t0 ht0_mem) (habs_f2 t0 ht0_mem)
        (fun p ↦ (hB_ux t0 ht0_mem p).trans (le_max_left _ _))
        (fun p ↦ (hB_uy t0 ht0_mem p).trans (le_max_right _ _))
        (fun p ↦ (hB_uxx t0 ht0_mem p).trans (le_max_left _ _))
        (fun p ↦ (hB_uyy t0 ht0_mem p).trans (le_max_right _ _))
        (hB_ut t0 ht0_mem)
        (fun p ↦ (hB_utx t0 ht0_mem p).trans (le_max_left _ _))
        (fun p ↦ (hB_uty t0 ht0_mem p).trans (le_max_right _ _))
        (fun p ↦ (hB_utxx t0 ht0_mem p).trans (le_max_left _ _))
        (fun p ↦ (hB_utyy t0 ht0_mem p).trans (le_max_right _ _))
    have hf_l2 : discreteL2Norm L M (fun p ↦ f (uExact t0 (gridPoint L M p))) ≤ L * M_f :=
      (discreteL2Norm_le_mul_norm hL.le _).trans (mul_le_mul_of_nonneg_left
        (norm_grid_le_iff.mpr fun p ↦ habs_f t0 ht0_mem (gridPoint L M p)) hL.le)
    have hut_l2 : discreteL2Norm L M (gridRestrict L M (fun p ↦ ut (t0, p))) ≤ L * B_ut :=
      (discreteL2Norm_le_mul_norm hL.le _).trans (mul_le_mul_of_nonneg_left
        (norm_gridRestrict_le fun p ↦ hB_ut t0 ht0_mem (gridPoint L M p)) hL.le)
    have hQ_abs : |Q| ≤ L ^ 2 * M_f * B_ut :=
      ((abs_discreteInner_le L M _ _).trans (mul_le_mul hf_l2 hut_l2
        (discreteL2Norm_nonneg L M _) (by positivity))).trans_eq (by ring)
    have hS3 : |(ge - 1) * Q| ≤ C_ge * L ^ 2 * M_f * B_ut * h ^ 2 := by
      rw [abs_mul]
      exact (mul_le_mul hge_bounds.2 hQ_abs (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hdt_err : discreteL2Norm L M
        (discreteTimeDiff δ (gridRestrict L M (uExact t1)) (gridRestrict L M (uExact t0)) -
          gridRestrict L M (fun p ↦ ut (t0, p))) ≤ L * (B_utt * δ / 2) := by
      refine (discreteL2Norm_le_mul_norm hL.le _).trans (mul_le_mul_of_nonneg_left ?_ hL.le)
      refine norm_grid_le_iff.mpr fun p ↦ ?_
      rw [Pi.sub_apply, discreteTimeDiff_apply, gridRestrict_apply, gridRestrict_apply,
        gridRestrict_apply]
      exact abs_forward_taylor_Icc hδ
        (fun r _ ↦ hasDerivAt_st_time (k := 3) hu_reg r (gridPoint L M p))
        (fun r _ ↦ hasDerivAt_st_time (k := 2) hs_ut.1 r (gridPoint L M p))
        (fun r hr ↦ hB_utt r ⟨ht0.trans hr.1, hr.2.trans ht1_le⟩ (gridPoint L M p))
    have hS4 : |ge * discreteInner L M (fun p ↦ f (uExact t0 (gridPoint L M p)))
        (discreteTimeDiff δ (gridRestrict L M (uExact t1)) (gridRestrict L M (uExact t0)) -
          gridRestrict L M (fun p ↦ ut (t0, p)))| ≤
        G_e * L ^ 2 * M_f * (B_utt / 2) * δ := by
      rw [abs_mul, abs_of_pos hge_pos]
      have hcs := (abs_discreteInner_le L M _ _).trans
        (mul_le_mul hf_l2 hdt_err (discreteL2Norm_nonneg L M _) (by positivity))
      exact (mul_le_mul hge_bounds.1 hcs (abs_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)
    have hS_decomp : firstOrderStepTruncS L M F f uExact t0 δ =
        ((allenCahnPotentialEnergy L F (uExact t1) -
            allenCahnPotentialEnergy L F (uExact t0)) / δ + boxIntegral L ψ) +
          (Q - boxIntegral L ψ) + (ge - 1) * Q +
          ge * discreteInner L M (fun p ↦ f (uExact t0 (gridPoint L M p)))
            (discreteTimeDiff δ (gridRestrict L M (uExact t1)) (gridRestrict L M (uExact t0)) -
              gridRestrict L M (fun p ↦ ut (t0, p))) := by
      rw [firstOrderStepTruncS_def, discreteInner_sub_right]; dsimp only [t1, ge, Q]; ring
    rw [hS_decomp]
    have htot : |((allenCahnPotentialEnergy L F (uExact t1) -
            allenCahnPotentialEnergy L F (uExact t0)) / δ + boxIntegral L ψ) +
          (Q - boxIntegral L ψ) + (ge - 1) * Q +
          ge * discreteInner L M (fun p ↦ f (uExact t0 (gridPoint L M p)))
            (discreteTimeDiff δ (gridRestrict L M (uExact t1)) (gridRestrict L M (uExact t0)) -
              gridRestrict L M (fun p ↦ ut (t0, p)))| ≤
        C_s_δ * δ + C_s_h * h ^ 2 := by
      dsimp only [C_s_δ, C_s_h]
      linarith [abs_add4_le
        ((allenCahnPotentialEnergy L F (uExact t1) -
          allenCahnPotentialEnergy L F (uExact t0)) / δ + boxIntegral L ψ)
        (Q - boxIntegral L ψ) ((ge - 1) * Q)
        (ge * discreteInner L M (fun p ↦ f (uExact t0 (gridPoint L M p)))
          (discreteTimeDiff δ (gridRestrict L M (uExact t1)) (gridRestrict L M (uExact t0)) -
            gridRestrict L M (fun p ↦ ut (t0, p)))), hS1, hS2, hS3, hS4]
    have hCe_s1 : C_s_δ ≤ Ce :=
      ((le_max_left C_s_δ C_s_h).trans (le_max_right _ _)).trans (by dsimp only [Ce]; linarith)
    have hCe_s2 : C_s_h ≤ Ce :=
      ((le_max_right C_s_δ C_s_h).trans (le_max_right _ _)).trans (by dsimp only [Ce]; linarith)
    calc |((allenCahnPotentialEnergy L F (uExact t1) -
              allenCahnPotentialEnergy L F (uExact t0)) / δ + boxIntegral L ψ) +
            (Q - boxIntegral L ψ) + (ge - 1) * Q +
            ge * discreteInner L M (fun p ↦ f (uExact t0 (gridPoint L M p)))
              (discreteTimeDiff δ (gridRestrict L M (uExact t1)) (gridRestrict L M (uExact t0)) -
                gridRestrict L M (fun p ↦ ut (t0, p)))|
        ≤ C_s_δ * δ + C_s_h * h ^ 2 := htot
      _ ≤ Ce * δ + Ce * h ^ 2 := add_le_add (mul_le_mul_of_nonneg_right hCe_s1 hδ.le)
          (mul_le_mul_of_nonneg_right hCe_s2 (sq_nonneg h))
      _ = Ce * (δ + h ^ 2) := by ring
  exact ⟨htruncU, htruncS⟩

/-- **Uniform step-level truncation error bound** for globally $C^2$ reactions $f$ with
$F' = -f$ on $\mathbb{R}$. -/
theorem exists_firstOrderStep_truncation_bound
    {L T ε κ : ℝ} {F f : ℝ → ℝ} {uInit : ℝ × ℝ → ℝ} {uExact : ℝ → ℝ × ℝ → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hf : ContDiff ℝ 2 f) (hFf : ∀ x : ℝ, HasDerivAt F (-f x) x)
    (hsol : IsClassicalAllenCahnSolution L T ε f uInit uExact)
    (hu_reg : ContDiff ℝ 4 (Function.uncurry uExact)) :
    ∃ Ce > 0, ∀ (M : ℕ) [NeZero M], ∀ t0 δ : ℝ,
      0 ≤ t0 → 0 < δ → t0 + δ ≤ T →
        discreteL2Norm L M (firstOrderStepTruncU L ε κ M F f uExact t0 δ) ≤
          Ce * (δ + (meshStep L M) ^ 2) ∧
        |firstOrderStepTruncS L M F f uExact t0 δ| ≤
          Ce * (δ + (meshStep L M) ^ 2) :=
  exists_firstOrderStep_truncation_bound_on_open hL hT isOpen_univ hf.contDiffOn
    (fun x _ ↦ hFf x) hsol hu_reg (fun _ _ _ ↦ trivial)

/-- **Rollout-level truncation error bound for `sESAV1` (open-domain version)**: for all
$M \neq 0$, $\tau > 0$, and $n \in \mathbb{N}$ with $(n + 1)\tau \le T$,
$\|R_{1u}^n\| \le C_e (\tau + h^2)$ and $|R_{1s}^n| \le C_e (\tau + h^2)$. -/
theorem exists_sESAV1_truncation_bound_on_open
    {L T ε κ : ℝ} {U : Set ℝ} {F f : ℝ → ℝ} {uInit : ℝ × ℝ → ℝ}
    {uExact : ℝ → ℝ × ℝ → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hU_open : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (hFf : ∀ x ∈ U, HasDerivAt F (-f x) x)
    (hsol : IsClassicalAllenCahnSolution L T ε f uInit uExact)
    (hu_reg : ContDiff ℝ 4 (Function.uncurry uExact))
    (hu_mem : ∀ t ∈ Set.Icc 0 T, ∀ p : ℝ × ℝ, uExact t p ∈ U) :
    ∃ Ce > 0, ∀ (M : ℕ) [NeZero M], ∀ τ : ℝ, 0 < τ → ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * τ ≤ T →
      discreteL2Norm L M (sESAV1TruncU L ε κ τ M F f uExact n) ≤
        Ce * (τ + (meshStep L M) ^ 2) ∧
      |sESAV1TruncS L τ M F f uExact n| ≤ Ce * (τ + (meshStep L M) ^ 2) := by
  obtain ⟨Ce, hCe, hstep⟩ :=
    exists_firstOrderStep_truncation_bound_on_open (κ := κ) hL hT hU_open hf hFf hsol hu_reg hu_mem
  refine ⟨Ce, hCe, fun M _ τ hτ n hn ↦ ?_⟩
  rw [sESAV1TruncU_def, sESAV1TruncS_def]
  exact hstep M ((n : ℝ) * τ) τ (by positivity) hτ (by push_cast at hn; linarith)

/-- **Rollout-level truncation error bound for `sESAV1`** for globally $C^2$ reactions $f$. -/
theorem exists_sESAV1_truncation_bound
    {L T ε κ : ℝ} {F f : ℝ → ℝ} {uInit : ℝ × ℝ → ℝ} {uExact : ℝ → ℝ × ℝ → ℝ}
    (hL : 0 < L) (hT : 0 < T) (hf : ContDiff ℝ 2 f) (hFf : ∀ x : ℝ, HasDerivAt F (-f x) x)
    (hsol : IsClassicalAllenCahnSolution L T ε f uInit uExact)
    (hu_reg : ContDiff ℝ 4 (Function.uncurry uExact)) :
    ∃ Ce > 0, ∀ (M : ℕ) [NeZero M], ∀ τ : ℝ, 0 < τ → ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * τ ≤ T →
      discreteL2Norm L M (sESAV1TruncU L ε κ τ M F f uExact n) ≤
        Ce * (τ + (meshStep L M) ^ 2) ∧
      |sESAV1TruncS L τ M F f uExact n| ≤ Ce * (τ + (meshStep L M) ^ 2) :=
  exists_sESAV1_truncation_bound_on_open hL hT isOpen_univ hf.contDiffOn
    (fun x _ ↦ hFf x) hsol hu_reg (fun _ _ _ ↦ trivial)

end FirstOrderTruncation

/-! ### 2. Nonlinear Weight and Reaction Lipschitz Bounds -/

section NonlinearLipschitz

/-- Explicit positive Lipschitz constant $C_g > 0$ controlling both the exponential-SAV weight
difference $|g(v, s) - g(w, s_{\mathrm{ref}})|$ and the weighted reaction difference
$\|g(v, s) f(v) - g(w, s_{\mathrm{ref}}) f(w)\|$ in terms of $\|v - w\| + |s - s_{\mathrm{ref}}|$.
-/
@[expose]
noncomputable def savNonlinearLipschitzConst (L β : ℝ) (F f : ℝ → ℝ)
    (eBound gBound : ℝ) : ℝ :=
  let gEff := max gBound (Real.exp (eBound + potentialLowerBound L β F))
  let c1 := gEff * max 1 (|L| * supNormIcc β f)
  max c1 (gEff * derivSupNorm β f + |L| * supNormIcc β f * c1) + 1

/-- Definitional unfolding of `savNonlinearLipschitzConst`. -/
theorem savNonlinearLipschitzConst_def (L β : ℝ) (F f : ℝ → ℝ) (eBound gBound : ℝ) :
    savNonlinearLipschitzConst L β F f eBound gBound =
      let gEff := max gBound (Real.exp (eBound + potentialLowerBound L β F))
      let c1 := gEff * max 1 (|L| * supNormIcc β f)
      max c1 (gEff * derivSupNorm β f + |L| * supNormIcc β f * c1) + 1 := rfl

/-- Strict positivity $0 < \mathrm{savNonlinearLipschitzConst}$. -/
theorem savNonlinearLipschitzConst_pos (L β : ℝ) (F f : ℝ → ℝ) (eBound gBound : ℝ) :
    0 < savNonlinearLipschitzConst L β F f eBound gBound := by
  rw [savNonlinearLipschitzConst_def]
  have hgEff : 0 < max gBound (Real.exp (eBound + potentialLowerBound L β F)) :=
    lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  have hc1 : 0 ≤ max gBound (Real.exp (eBound + potentialLowerBound L β F)) *
      max 1 (|L| * supNormIcc β f) := mul_nonneg hgEff.le (le_trans zero_le_one (le_max_left _ _))
  exact add_pos_of_nonneg_of_pos (le_trans hc1 (le_max_left _ _)) zero_lt_one

private lemma discreteL2Norm_comp_lipschitz {L K : ℝ} {M : ℕ} [NeZero M] {g : ℝ → ℝ}
    {v w : ZMod M × ZMod M → ℝ} (hK : 0 ≤ K)
    (hpt : ∀ p : ZMod M × ZMod M, |g (v p) - g (w p)| ≤ K * |v p - w p|) :
    discreteL2Norm L M (fun p ↦ g (v p) - g (w p)) ≤ K * discreteL2Norm L M (v - w) := by
  rw [← Real.sqrt_sq (mul_nonneg hK (discreteL2Norm_nonneg L M (v - w))), discreteL2Norm_def]
  apply Real.sqrt_le_sqrt
  have hsum : ∑ p : ZMod M × ZMod M, (g (v p) - g (w p)) * (g (v p) - g (w p)) ≤
      ∑ p : ZMod M × ZMod M, K ^ 2 * ((v p - w p) * (v p - w p)) :=
    Finset.sum_le_sum fun p _ ↦ by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (hpt p) 2
      calc (g (v p) - g (w p)) * (g (v p) - g (w p)) = |g (v p) - g (w p)| ^ 2 := by
            rw [sq_abs]; ring
        _ ≤ (K * |v p - w p|) ^ 2 := hsq
        _ = K ^ 2 * ((v p - w p) * (v p - w p)) := by rw [mul_pow, sq_abs]; ring
  calc discreteInner L M (fun p ↦ g (v p) - g (w p)) (fun p ↦ g (v p) - g (w p))
      ≤ (meshStep L M) ^ 2 * ∑ p : ZMod M × ZMod M, K ^ 2 * ((v p - w p) * (v p - w p)) :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = K ^ 2 * discreteInner L M (v - w) (v - w) := by
        simp only [discreteInner_def, Pi.sub_apply, ← Finset.mul_sum]; ring
    _ = (K * discreteL2Norm L M (v - w)) ^ 2 := by rw [discreteInner_self_eq_sq, mul_pow]

private lemma abs_exp_sub_exp_le_of_le {a b B : ℝ} (ha : a ≤ B) (hb : b ≤ B) :
    |Real.exp a - Real.exp b| ≤ Real.exp B * |a - b| := by
  rcases le_total a b with hab | hba
  · have hmvt := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Real.exp) (f' := Real.exp)
      (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt)
      (fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]
        exact Real.exp_le_exp.mpr (hx.2.trans hb))
      ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm (Real.exp b), abs_sub_comm b] at hmvt
    exact hmvt
  · have hmvt := (convex_Icc b a).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Real.exp) (f' := Real.exp)
      (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt)
      (fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]
        exact Real.exp_le_exp.mpr (hx.2.trans ha))
      ⟨le_rfl, hba⟩ ⟨hba, le_rfl⟩
    simpa only [Real.norm_eq_abs] using hmvt

/-- **Grid-state Lipschitz bound for `savWeight` and the weighted reaction**: for any two grid
states $v, w$ bounded by $\beta$ in $\ell^\infty$ and scalars $s_{\mathrm{val}}, s_{\mathrm{ref}}
\le E_{\mathrm{bound}}$ with $g(v, s_{\mathrm{val}}) \le G_{\mathrm{bound}}$, both
$|g(v, s_{\mathrm{val}}) - g(w, s_{\mathrm{ref}})|$ and
$\|g(v, s_{\mathrm{val}}) f(v) - g(w, s_{\mathrm{ref}}) f(w)\|$ are bounded by
$C_g (\|v - w\| + |s_{\mathrm{val}} - s_{\mathrm{ref}}|)$. -/
theorem savWeight_and_reaction_lipschitz_grid
    {L β eBound gBound : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {v w : ZMod M × ZMod M → ℝ} {sVal sRef : ℝ}
    (hL : 0 < L) (hF_cont : ContinuousOn F (Set.Icc (-β) β))
    (hFf : ∀ x ∈ Set.Icc (-β) β, HasDerivAt F (-f x) x)
    (hf_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f x)
    (hv : ‖v‖ ≤ β) (hw : ‖w‖ ≤ β)
    (hsVal : sVal ≤ eBound) (hsRef : sRef ≤ eBound)
    (_hg : savWeight L M F v sVal ≤ gBound) :
    |savWeight L M F v sVal - savWeight L M F w sRef| ≤
        savNonlinearLipschitzConst L β F f eBound gBound *
          (discreteL2Norm L M (v - w) + |sVal - sRef|) ∧
      discreteL2Norm L M
          (savWeight L M F v sVal • (fun p ↦ f (v p)) -
            savWeight L M F w sRef • (fun p ↦ f (w p))) ≤
        savNonlinearLipschitzConst L β F f eBound gBound *
          (discreteL2Norm L M (v - w) + |sVal - sRef|) := by
  have hf_cont : ContinuousOn f (Set.Icc (-β) β) :=
    fun x hx ↦ (hf_reg x hx).continuousAt.continuousWithinAt
  let gEff := max gBound (Real.exp (eBound + potentialLowerBound L β F))
  let c1 := gEff * max 1 (|L| * supNormIcc β f)
  let Cg := savNonlinearLipschitzConst L β F f eBound gBound
  have hexp_le_gEff : Real.exp (eBound + potentialLowerBound L β F) ≤ gEff := le_max_right _ _
  have hgEff_pos : 0 < gEff := lt_of_lt_of_le (Real.exp_pos _) hexp_le_gEff
  have hEv_ge : -potentialLowerBound L β F ≤ discretePotentialEnergy L M F v := by
    rw [potentialLowerBound_def]; exact discretePotentialEnergy_ge_neg hF_cont hv
  have hEw_ge : -potentialLowerBound L β F ≤ discretePotentialEnergy L M F w := by
    rw [potentialLowerBound_def]; exact discretePotentialEnergy_ge_neg hF_cont hw
  have hg_s : |savWeight L M F v sVal - savWeight L M F v sRef| ≤ gEff * |sVal - sRef| := by
    rw [savWeight_eq_exp_sub, savWeight_eq_exp_sub]
    have h := abs_exp_sub_exp_le_of_le
      (a := sVal - discretePotentialEnergy L M F v)
      (b := sRef - discretePotentialEnergy L M F v)
      (B := eBound + potentialLowerBound L β F) (by linarith) (by linarith)
    rw [show sVal - discretePotentialEnergy L M F v - (sRef - discretePotentialEnergy L M F v) =
      sVal - sRef by ring] at h
    exact h.trans (mul_le_mul_of_nonneg_right hexp_le_gEff (abs_nonneg _))
  have hF_lip : ∀ x ∈ Set.Icc (-β) β, ∀ y ∈ Set.Icc (-β) β,
      |F x - F y| ≤ supNormIcc β f * |x - y| := fun x hx y hy ↦ by
    simpa only [Real.norm_eq_abs] using
      (convex_Icc (-β) β).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun z hz ↦ (hFf z hz).hasDerivWithinAt)
        (fun z hz ↦ by rw [Real.norm_eq_abs, abs_neg]; exact abs_le_supNormIcc hf_cont hz) hy hx
  have hE1_diff : |discretePotentialEnergy L M F v - discretePotentialEnergy L M F w| ≤
      L * supNormIcc β f * discreteL2Norm L M (v - w) := by
    rw [discretePotentialEnergy_def, discretePotentialEnergy_def, ← discreteInner_sub_left]
    have hcs := abs_discreteInner_le L M (fun p ↦ F (v p) - F (w p)) (fun _ ↦ 1)
    rw [discreteL2Norm_const hL.le 1, abs_one, mul_one] at hcs
    have hFl2 := discreteL2Norm_comp_lipschitz (L := L) (M := M) (supNormIcc_nonneg β f)
      fun p ↦ hF_lip (v p) (abs_le.mp ((abs_apply_le_norm v p).trans hv))
        (w p) (abs_le.mp ((abs_apply_le_norm w p).trans hw))
    exact (hcs.trans (mul_le_mul_of_nonneg_right hFl2 hL.le)).trans_eq (by ring)
  have hg_u : |savWeight L M F v sRef - savWeight L M F w sRef| ≤
      gEff * (L * supNormIcc β f) * discreteL2Norm L M (v - w) := by
    rw [savWeight_eq_exp_sub, savWeight_eq_exp_sub]
    have h := abs_exp_sub_exp_le_of_le
      (a := sRef - discretePotentialEnergy L M F v)
      (b := sRef - discretePotentialEnergy L M F w)
      (B := eBound + potentialLowerBound L β F) (by linarith) (by linarith)
    rw [show sRef - discretePotentialEnergy L M F v - (sRef - discretePotentialEnergy L M F w) =
      -(discretePotentialEnergy L M F v - discretePotentialEnergy L M F w) by ring, abs_neg] at h
    exact (h.trans (mul_le_mul hexp_le_gEff hE1_diff (abs_nonneg _) hgEff_pos.le)).trans_eq
      (by ring)
  have hg_c1 : |savWeight L M F v sVal - savWeight L M F w sRef| ≤
      c1 * (discreteL2Norm L M (v - w) + |sVal - sRef|) := by
    have htri : |savWeight L M F v sVal - savWeight L M F w sRef| ≤
        |savWeight L M F v sVal - savWeight L M F v sRef| +
          |savWeight L M F v sRef - savWeight L M F w sRef| := by
      simpa only [sub_add_sub_cancel] using
        abs_add_le (savWeight L M F v sVal - savWeight L M F v sRef)
          (savWeight L M F v sRef - savWeight L M F w sRef)
    have h1_le : gEff ≤ c1 := le_mul_of_one_le_right hgEff_pos.le (le_max_left 1 _)
    have hL_le : gEff * (L * supNormIcc β f) ≤ c1 := by
      dsimp only [c1]; rw [abs_of_pos hL]
      exact mul_le_mul_of_nonneg_left (le_max_right 1 _) hgEff_pos.le
    calc |savWeight L M F v sVal - savWeight L M F w sRef|
        ≤ gEff * |sVal - sRef| + gEff * (L * supNormIcc β f) * discreteL2Norm L M (v - w) :=
          htri.trans (add_le_add hg_s hg_u)
      _ ≤ c1 * |sVal - sRef| + c1 * discreteL2Norm L M (v - w) :=
          add_le_add (mul_le_mul_of_nonneg_right h1_le (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hL_le (discreteL2Norm_nonneg L M _))
      _ = c1 * (discreteL2Norm L M (v - w) + |sVal - sRef|) := by ring
  have hc1_le_Cg : c1 ≤ Cg := by
    rw [show Cg = savNonlinearLipschitzConst L β F f eBound gBound from rfl,
      savNonlinearLipschitzConst_def]
    exact (le_max_left _ _).trans (by linarith)
  have herr_nn : 0 ≤ discreteL2Norm L M (v - w) + |sVal - sRef| :=
    add_nonneg (discreteL2Norm_nonneg L M _) (abs_nonneg _)
  refine ⟨hg_c1.trans (mul_le_mul_of_nonneg_right hc1_le_Cg herr_nn), ?_⟩
  have hg_val_le : savWeight L M F v sVal ≤ gEff := by
    rw [savWeight_eq_exp_sub]
    exact (Real.exp_le_exp.mpr (by linarith)).trans hexp_le_gEff
  have hsplit : savWeight L M F v sVal • (fun p ↦ f (v p)) -
        savWeight L M F w sRef • (fun p ↦ f (w p)) =
      savWeight L M F v sVal • (fun p ↦ f (v p) - f (w p)) +
        (savWeight L M F v sVal - savWeight L M F w sRef) • (fun p ↦ f (w p)) := by
    ext p; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hsplit]
  have hf_lip_l2 : discreteL2Norm L M (fun p ↦ f (v p) - f (w p)) ≤
      derivSupNorm β f * discreteL2Norm L M (v - w) :=
    discreteL2Norm_comp_lipschitz (derivSupNorm_nonneg β f) fun p ↦
      abs_sub_le_derivSupNorm_mul hf_reg
        (abs_le.mp ((abs_apply_le_norm v p).trans hv))
        (abs_le.mp ((abs_apply_le_norm w p).trans hw))
  have hpart1 : discreteL2Norm L M (savWeight L M F v sVal • (fun p ↦ f (v p) - f (w p))) ≤
      gEff * derivSupNorm β f * discreteL2Norm L M (v - w) := by
    rw [discreteL2Norm_smul, abs_of_pos (savWeight_pos L M F v sVal)]
    exact (mul_le_mul hg_val_le hf_lip_l2 (discreteL2Norm_nonneg L M _) hgEff_pos.le).trans_eq
      (by ring)
  have hfw_l2 : discreteL2Norm L M (fun p ↦ f (w p)) ≤ L * supNormIcc β f :=
    (discreteL2Norm_le_mul_norm hL.le _).trans (mul_le_mul_of_nonneg_left
      (norm_grid_le_iff.mpr fun p ↦ abs_le_supNormIcc hf_cont
        (abs_le.mp ((abs_apply_le_norm w p).trans hw))) hL.le)
  have hpart2 : discreteL2Norm L M
        ((savWeight L M F v sVal - savWeight L M F w sRef) • (fun p ↦ f (w p))) ≤
      (|L| * supNormIcc β f * c1) * (discreteL2Norm L M (v - w) + |sVal - sRef|) := by
    rw [discreteL2Norm_smul, abs_of_pos hL]
    exact (mul_le_mul hg_c1 hfw_l2 (discreteL2Norm_nonneg L M _)
      (mul_nonneg (by dsimp only [c1]; positivity) herr_nn)).trans_eq (by ring)
  have hc2_le_Cg : gEff * derivSupNorm β f + |L| * supNormIcc β f * c1 ≤ Cg := by
    rw [show Cg = savNonlinearLipschitzConst L β F f eBound gBound from rfl,
      savNonlinearLipschitzConst_def]
    exact (le_max_right _ _).trans (by linarith)
  calc discreteL2Norm L M
          (savWeight L M F v sVal • (fun p ↦ f (v p) - f (w p)) +
            (savWeight L M F v sVal - savWeight L M F w sRef) • (fun p ↦ f (w p)))
      ≤ gEff * derivSupNorm β f * discreteL2Norm L M (v - w) +
          (|L| * supNormIcc β f * c1) * (discreteL2Norm L M (v - w) + |sVal - sRef|) :=
        (discreteL2Norm_add_le L M _ _).trans (add_le_add hpart1 hpart2)
    _ ≤ (gEff * derivSupNorm β f + |L| * supNormIcc β f * c1) *
          (discreteL2Norm L M (v - w) + |sVal - sRef|) := by
        linarith [mul_nonneg (mul_nonneg hgEff_pos.le (derivSupNorm_nonneg β f))
          (abs_nonneg (sVal - sRef))]
    _ ≤ Cg * (discreteL2Norm L M (v - w) + |sVal - sRef|) :=
        mul_le_mul_of_nonneg_right hc2_le_Cg herr_nn

/-- **Reusable state-level Lipschitz bound against a continuous reference profile $\varphi_e$**:
if $\|v\|_\infty \le \beta$, $|\varphi_e| \le \beta$, $s_{\mathrm{val}} \le E_{\mathrm{bound}}$,
$s_e \le E_{\mathrm{bound}}$, and $g(v, s_{\mathrm{val}}) \le G_{\mathrm{bound}}$, then
$|g(v, s_{\mathrm{val}}) - g(I_h \varphi_e, s_e)|$ and
$\|g(v, s_{\mathrm{val}}) f(v) - g(I_h \varphi_e, s_e) f(I_h \varphi_e)\|$ are both bounded by
$C_g (\|v - I_h \varphi_e\| + |s_{\mathrm{val}} - s_e|)$. -/
theorem savWeight_and_reaction_lipschitz_of_bounds
    {L β eBound gBound : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {v : ZMod M × ZMod M → ℝ} {φ_e : ℝ × ℝ → ℝ} {sVal s_e : ℝ}
    (hL : 0 < L) (hF_cont : ContinuousOn F (Set.Icc (-β) β))
    (hFf : ∀ x ∈ Set.Icc (-β) β, HasDerivAt F (-f x) x)
    (hf_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f x)
    (hv : ‖v‖ ≤ β) (hφ : ∀ p : ℝ × ℝ, |φ_e p| ≤ β)
    (hsVal : sVal ≤ eBound) (hs_e : s_e ≤ eBound)
    (hg : savWeight L M F v sVal ≤ gBound) :
    |savWeight L M F v sVal - savWeight L M F (gridRestrict L M φ_e) s_e| ≤
        savNonlinearLipschitzConst L β F f eBound gBound *
          (discreteL2Norm L M (v - gridRestrict L M φ_e) + |sVal - s_e|) ∧
      discreteL2Norm L M
          (savWeight L M F v sVal • (fun p ↦ f (v p)) -
            savWeight L M F (gridRestrict L M φ_e) s_e •
              (fun p ↦ f (φ_e (gridPoint L M p)))) ≤
        savNonlinearLipschitzConst L β F f eBound gBound *
          (discreteL2Norm L M (v - gridRestrict L M φ_e) + |sVal - s_e|) :=
  savWeight_and_reaction_lipschitz_grid hL hF_cont hFf hf_reg hv
    (norm_gridRestrict_le fun p ↦ hφ (gridPoint L M p)) hsVal hs_e hg

/-- Pointwise $C^2$ regularity of $F$ on open $U$ when $f \in C^1(U)$ and $F' = -f$ on $U$. -/
theorem contDiffAt_two_F_of_contDiffOn_one_f {U : Set ℝ} {F f : ℝ → ℝ}
    (hU_open : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hFf : ∀ x ∈ U, HasDerivAt F (-f x) x) :
    ∀ x ∈ U, ContDiffAt ℝ 2 F x := by
  have hF_c2 : ContDiffOn ℝ 2 F U :=
    (contDiffOn_succ_iff_deriv_of_isOpen (n := (1 : ℕ)) hU_open).mpr
      ⟨fun x hx ↦ (hFf x hx).differentiableAt.differentiableWithinAt, by simp,
        hf.neg.congr fun x hx ↦ (hFf x hx).deriv⟩
  exact fun x hx ↦ hF_c2.contDiffAt (hU_open.mem_nhds hx)

/-- **Nonlinear Lipschitz estimate along an `sESAV1` rollout (convex open-domain version)**:
when $\mathrm{meshStep}(L, M) \le \mathrm{initMeshThreshold}(L, \varepsilon, F, u_{\mathrm{init}})$
and $\|u^n\|_\infty \le \beta$ at $t_n = n \tau \le T$, both
$|g(u^n, s^n) - g(I_h u_e(t_n), s_e(t_n))|$ and
$\|g(u^n, s^n) f(u^n) - g(I_h u_e(t_n), s_e(t_n)) f(I_h u_e(t_n))\|$ are bounded by
$C_g (\|e_u^n\| + |e_s^n|)$. -/
theorem sESAV1_nonlinear_lipschitz_on_open
    {L T ε β κ τ : ℝ} {M : ℕ} [NeZero M] {U : Set ℝ} {F f : ℝ → ℝ}
    {uInit : ℝ × ℝ → ℝ} {uExact : ℝ → ℝ × ℝ → ℝ}
    {u : ℕ → ZMod M × ZMod M → ℝ} {s : ℕ → ℝ}
    (hL : 0 < L) (hκ0 : 0 ≤ κ) (hτ : 0 < τ)
    (hU_conv : Convex ℝ U) (hU_open : IsOpen U) (hU_sub : Set.Icc (-β) β ⊆ U)
    (hf : ContDiffOn ℝ 1 f U) (hFf : ∀ x ∈ U, HasDerivAt F (-f x) x)
    (hmbp : SatisfiesMBPCondition β f)
    (huInit_c4 : ContDiff ℝ 4 uInit) (hInit_bound : ∀ p : ℝ × ℝ, |uInit p| ≤ β)
    (hsol : IsClassicalAllenCahnSolution L T ε f uInit uExact)
    (hu_mem : ∀ t ∈ Set.Icc 0 T, ∀ p : ℝ × ℝ, uExact t p ∈ U)
    (hM : meshStep L M ≤ initMeshThreshold L ε F uInit)
    (hroll : IsSESAV1Rollout L ε κ τ M F f (gridRestrict L M uInit) u s)
    {n : ℕ} (hnτ : (n : ℝ) * τ ≤ T) (hu_n : ‖u n‖ ≤ β) :
    let tn := (n : ℝ) * τ
    let se := allenCahnPotentialEnergy L F (uExact tn)
    let Cg := savNonlinearLipschitzConst L β F f
      (allenCahnEnergy L ε F uInit + 1) (savWeightUpperBound L ε β F uInit)
    |savWeight L M F (u n) (s n) - savWeight L M F (gridRestrict L M (uExact tn)) se| ≤
        Cg * (discreteL2Norm L M (u n - gridRestrict L M (uExact tn)) + |s n - se|) ∧
      discreteL2Norm L M
          (savWeight L M F (u n) (s n) • (fun p ↦ f (u n p)) -
            savWeight L M F (gridRestrict L M (uExact tn)) se •
              (fun p ↦ f (uExact tn (gridPoint L M p)))) ≤
        Cg * (discreteL2Norm L M (u n - gridRestrict L M (uExact tn)) + |s n - se|) := by
  dsimp only
  let tn := (n : ℝ) * τ
  have htn_mem : tn ∈ Set.Icc 0 T := ⟨by positivity, hnτ⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, htn_mem.1.trans htn_mem.2⟩
  have hper_init : IsPeriodic2D L uInit := by
    simpa only [funext hsol.init] using hsol.periodic 0 h0_mem
  have hF_c2_U := contDiffAt_two_F_of_contDiffOn_one_f hU_open hf hFf
  have hF_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 2 F x := fun x hx ↦ hF_c2_U x (hU_sub hx)
  have hF_cont : ContinuousOn F (Set.Icc (-β) β) :=
    fun x hx ↦ (hF_reg x hx).continuousAt.continuousWithinAt
  have hf_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f x :=
    fun x hx ↦ hf.contDiffAt (hU_open.mem_nhds (hU_sub hx))
  have happrox := (satisfiesInitMeshApprox_of_meshStep_le hL huInit_c4 hper_init
    (contDiff_comp_of_contDiffAt_Icc (huInit_c4.of_le (by norm_cast)) hInit_bound hF_reg) hM).1
  have hs_n : s n ≤ allenCahnEnergy L ε F uInit + 1 :=
    (s_le_discreteAllenCahnEnergy_of_isSESAV1Rollout hκ0 hτ hroll n).trans happrox
  have hg_n : savWeight L M F (u n) (s n) ≤ savWeightUpperBound L ε β F uInit := by
    have hpot_ge : -potentialLowerBound L β F ≤ discretePotentialEnergy L M F (u n) := by
      rw [potentialLowerBound_def]; exact discretePotentialEnergy_ge_neg hF_cont hu_n
    rw [savWeight_eq_exp_sub, savWeightUpperBound_def]
    exact Real.exp_le_exp.mpr (by linarith)
  have hu_e_mbp : ∀ p : ℝ × ℝ, |uExact tn p| ≤ β :=
    continuous_allenCahn_mbp_on_interval hL hU_conv hU_open hU_sub hf hmbp hsol hu_mem hInit_bound
      tn htn_mem
  have hF_c1_on : ContDiffOn ℝ 1 F U :=
    (contDiffOn_succ_iff_deriv_of_isOpen (n := (0 : ℕ)) hU_open).mpr
      ⟨fun x hx ↦ (hFf x hx).differentiableAt.differentiableWithinAt, by simp,
        (hf.of_le (by norm_num)).neg.congr fun x hx ↦ (hFf x hx).deriv⟩
  have henergy_anti : allenCahnEnergy L ε F (uExact tn) ≤ allenCahnEnergy L ε F uInit := by
    simpa only [funext hsol.init] using
      allenCahnEnergy_antitone_on_open hL.le hU_open hF_c1_on hFf hsol hu_mem h0_mem htn_mem
        htn_mem.1
  have hse_le : allenCahnPotentialEnergy L F (uExact tn) ≤ allenCahnEnergy L ε F uInit + 1 := by
    have hu_tn_c1 : ContDiff ℝ 1 (uExact tn) :=
      (hsol.contDiff.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_cast)
    have hdir_nn : 0 ≤ boxIntegral L
        (fun p ↦ (partialX (uExact tn) p) ^ 2 + (partialY (uExact tn) p) ^ 2) := by
      have hmono := boxIntegral_mono hL.le (continuous_const : Continuous fun _ ↦ (0 : ℝ))
        (((Continuous.partialX_of_contDiff hu_tn_c1).pow 2).add
          ((Continuous.partialY_of_contDiff hu_tn_c1).pow 2))
        (fun p _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
      rwa [boxIntegral_const, mul_zero] at hmono
    rw [allenCahnEnergy_def] at henergy_anti
    linarith [mul_nonneg (div_nonneg (sq_nonneg ε) (by norm_num : (0 : ℝ) ≤ 2)) hdir_nn]
  exact savWeight_and_reaction_lipschitz_of_bounds hL hF_cont (fun x hx ↦ hFf x (hU_sub hx))
    hf_reg hu_n hu_e_mbp hs_n hse_le hg_n

/-- **Nonlinear Lipschitz estimate along an `sESAV1` rollout** for globally $C^1$ reactions $f$. -/
theorem sESAV1_nonlinear_lipschitz
    {L T ε β κ τ : ℝ} {M : ℕ} [NeZero M] {F f : ℝ → ℝ}
    {uInit : ℝ × ℝ → ℝ} {uExact : ℝ → ℝ × ℝ → ℝ}
    {u : ℕ → ZMod M × ZMod M → ℝ} {s : ℕ → ℝ}
    (hL : 0 < L) (hκ0 : 0 ≤ κ) (hτ : 0 < τ)
    (hf : ContDiff ℝ 1 f) (hFf : ∀ x : ℝ, HasDerivAt F (-f x) x)
    (hmbp : SatisfiesMBPCondition β f)
    (huInit_c4 : ContDiff ℝ 4 uInit) (hInit_bound : ∀ p : ℝ × ℝ, |uInit p| ≤ β)
    (hsol : IsClassicalAllenCahnSolution L T ε f uInit uExact)
    (hM : meshStep L M ≤ initMeshThreshold L ε F uInit)
    (hroll : IsSESAV1Rollout L ε κ τ M F f (gridRestrict L M uInit) u s)
    {n : ℕ} (hnτ : (n : ℝ) * τ ≤ T) (hu_n : ‖u n‖ ≤ β) :
    let tn := (n : ℝ) * τ
    let se := allenCahnPotentialEnergy L F (uExact tn)
    let Cg := savNonlinearLipschitzConst L β F f
      (allenCahnEnergy L ε F uInit + 1) (savWeightUpperBound L ε β F uInit)
    |savWeight L M F (u n) (s n) - savWeight L M F (gridRestrict L M (uExact tn)) se| ≤
        Cg * (discreteL2Norm L M (u n - gridRestrict L M (uExact tn)) + |s n - se|) ∧
      discreteL2Norm L M
          (savWeight L M F (u n) (s n) • (fun p ↦ f (u n p)) -
            savWeight L M F (gridRestrict L M (uExact tn)) se •
              (fun p ↦ f (uExact tn (gridPoint L M p)))) ≤
        Cg * (discreteL2Norm L M (u n - gridRestrict L M (uExact tn)) + |s n - se|) :=
  sESAV1_nonlinear_lipschitz_on_open hL hκ0 hτ convex_univ isOpen_univ (Set.subset_univ _)
    hf.contDiffOn (fun x _ ↦ hFf x) hmbp huInit_c4 hInit_bound hsol (fun _ _ _ ↦ trivial)
    hM hroll hnτ hu_n

end NonlinearLipschitz

/-- **Non-degenerate double-well joint witness for nonlinear Lipschitz and rollout stability**:
on the cubic double-well Allen–Cahn equation ($F(u) = \frac{1}{4}(u^2 - 1)^2$, $f(u) = u - u^3$,
$\beta = 1$, $\kappa = 2 = \|f'\|_{C[-1, 1]}$) with spatially non-constant periodic initial datum
`uInit = decayingMode2D 1 1 0` and non-degenerate mesh `M ≥ 4`, the `sESAV1` rollout simultaneously
satisfies the discrete MBP and the nonlinear Lipschitz bounds
(`savWeight_and_reaction_lipschitz_of_bounds`). -/
theorem exists_doubleWell_sESAV1_lipschitz_witness :
    let F : ℝ → ℝ := fun u ↦ (1 / 4) * (u ^ 2 - 1) ^ 2
    let f : ℝ → ℝ := fun u ↦ u - u ^ 3
    let uInit : ℝ × ℝ → ℝ := decayingMode2D 1 1 0
    ∃ (M : ℕ) (_ : NeZero M), 4 ≤ M ∧ meshStep 1 M ≤ initMeshThreshold 1 1 F uInit ∧
      (∃ p q : ZMod M × ZMod M, gridRestrict 1 M uInit p ≠ gridRestrict 1 M uInit q) ∧
      let u : ℕ → ZMod M × ZMod M → ℝ :=
        fun n ↦ (sESAV1Seq 1 1 2 (1 / 10) M F f (gridRestrict 1 M uInit) n).1
      let s : ℕ → ℝ := fun n ↦ (sESAV1Seq 1 1 2 (1 / 10) M F f (gridRestrict 1 M uInit) n).2
      let Cg := savNonlinearLipschitzConst 1 1 F f
        (allenCahnEnergy 1 1 F uInit + 1) (savWeightUpperBound 1 1 1 F uInit)
      IsSESAV1Rollout 1 1 2 (1 / 10) M F f (gridRestrict 1 M uInit) u s ∧
      (∀ n : ℕ, ‖u n‖ ≤ 1) ∧
      ∀ n : ℕ, ∀ φ : ℝ × ℝ → ℝ, (∀ p : ℝ × ℝ, |φ p| ≤ 1) →
        allenCahnPotentialEnergy 1 F φ ≤ allenCahnEnergy 1 1 F uInit + 1 →
        |savWeight 1 M F (u n) (s n) -
            savWeight 1 M F (gridRestrict 1 M φ) (allenCahnPotentialEnergy 1 F φ)| ≤
          Cg * (discreteL2Norm 1 M (u n - gridRestrict 1 M φ) +
            |s n - allenCahnPotentialEnergy 1 F φ|) := by
  dsimp only
  let F : ℝ → ℝ := fun u ↦ (1 / 4) * (u ^ 2 - 1) ^ 2
  let f : ℝ → ℝ := fun u ↦ u - u ^ 3
  let uInit : ℝ × ℝ → ℝ := decayingMode2D 1 1 0
  have hL : (0 : ℝ) < 1 := zero_lt_one
  have hτ : (0 : ℝ) < 1 / 10 := by norm_num
  have huInit_c4 : ContDiff ℝ 4 uInit := by
    have heq : uInit = fun p : ℝ × ℝ ↦
        (1 / 2) * Real.cos (2 * Real.pi * p.1) * Real.cos (2 * Real.pi * p.2) := by
      ext p; simp [uInit, decayingMode2D_def]
    rw [heq]; fun_prop
  have hper : IsPeriodic2D 1 uInit :=
    (isClassicalAllenCahnSolution_decayingMode2D hL 1 1).periodic 0 ⟨le_rfl, zero_le_one⟩
  have hInit_bound : ∀ p : ℝ × ℝ, |uInit p| ≤ 1 :=
    (decayingMode2D_energy_and_mbp hL zero_le_one).2.2 0 ⟨le_rfl, zero_le_one⟩
  have hFf : ∀ x : ℝ, HasDerivAt F (-f x) x := fun x ↦ by
    dsimp only [F, f]
    exact ((((hasDerivAt_pow 2 x).sub_const 1).pow 2).const_mul (1 / 4)).congr_deriv
      (by dsimp; ring)
  have hF_reg : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ContDiffAt ℝ 2 F x := fun _ _ ↦ by
    dsimp only [F]; fun_prop
  have hf_reg : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ContDiffAt ℝ 1 f x := fun _ _ ↦ by
    dsimp only [f]; fun_prop
  have hmbp : SatisfiesMBPCondition 1 f := by
    rw [satisfiesMBPCondition_def]; dsimp only [f]; norm_num
  have hκ : derivSupNorm 1 f ≤ 2 := derivSupNorm_doubleWell_one.le
  obtain ⟨M, instM, hM4, hM_step, hnonconst, hroll, _, hmbp_u, _, _⟩ :=
    exists_doubleWell_sESAV1_joint_witness
  refine ⟨M, instM, hM4, hM_step, hnonconst, hroll, hmbp_u, fun n φ hφ hφ_e ↦ ?_⟩
  let u : ℕ → ZMod M × ZMod M → ℝ :=
    fun k ↦ (sESAV1Seq 1 1 2 (1 / 10) M F f (gridRestrict 1 M uInit) k).1
  let s : ℕ → ℝ :=
    fun k ↦ (sESAV1Seq 1 1 2 (1 / 10) M F f (gridRestrict 1 M uInit) k).2
  have happrox := (satisfiesInitMeshApprox_of_meshStep_le hL huInit_c4 hper
    (contDiff_comp_of_contDiffAt_Icc (huInit_c4.of_le (by norm_cast)) hInit_bound hF_reg) hM_step).1
  have hs_n : s n ≤ allenCahnEnergy 1 1 F uInit + 1 :=
    (s_le_discreteAllenCahnEnergy_of_isSESAV1Rollout (by norm_num) hτ hroll n).trans happrox
  have hg_n : savWeight 1 M F (u n) (s n) ≤ savWeightUpperBound 1 1 1 F uInit :=
    (savWeight_le_savWeightUpperBound hL hτ huInit_c4 hper hF_reg hmbp hf_reg hκ
      hInit_bound hM_step hroll n).2
  exact (savWeight_and_reaction_lipschitz_of_bounds hL
    (fun x hx ↦ (hF_reg x hx).continuousAt.continuousWithinAt)
    (fun x _ ↦ hFf x) hf_reg (hmbp_u n) hφ hs_n hφ_e hg_n).1

end Papers.arxiv_2203_06829
