module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felisia Angela Chiarello, Andrea Tosin,
   "Macroscopic limits of non-local kinetic descriptions of vehicular traffic", arXiv:2206.00914
   (v1), https://arxiv.org/abs/2206.00914, DOI: https://doi.org/10.3934/krm.2022038. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_00914.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Generalised Follow-the-Leader Cutoff Operator and Small-Sensitivity Limit

This module formalizes Section 4.1 (`sect:gen_FTL`) of Chiarello and Tosin through the
small-sensitivity limit `λ → 0⁺`:
1. Non-negativity regime `0 < λ ≤ 1 / C` guaranteeing `0 ≤ s'` for `s, s_* ≥ 0`.
2. Strong (`eq:Q.cutoff`) and weak (`eq:Q.cutoff-weak`) cutoff collisional operators and their
   change-of-variables equivalence via Rolle's theorem and 1D Jacobian change of variables under
   `s' = s + Ψ_λ(s_*) - Ψ_λ(s)` (`eq:int.sFTL`).
3. Splitting `𝒬 + ℛ` (`sect:gen_FTL`), quantitative bound on `|ℛ|`, exact vanishing `ℛ = 0` for
   `0 < λ ≤ 1 / C`, and `lim_{λ → 0⁺} ℛ = 0`.
4. Second-order Lagrange Taylor expansion of `φ(s') - φ(s)` and dominated convergence limit
   `λ → 0⁺` to `\tilde{Q}(f, f)[φ](x)`.

## Main declarations

- `genFTLDirectHeadway_nonneg`: Non-negativity of `s'` for `0 < λ ≤ 1 / C`.
- `genFTLCutoffOperator`, `genFTLCutoffWeakOperator`, `integral_mul_genFTLCutoffOperator_eq_weak`:
  Strong (`eq:Q.cutoff`) and weak (`eq:Q.cutoff-weak`) cutoff operators and equivalence.
- `genFTLMainWeak`, `genFTLCutoffRemainder`, `genFTLCutoffWeakOperator_eq_main_add_remainder`:
  Decomposition `𝒬 + ℛ`.
- `genFTLCutoffRemainder_abs_le`, `genFTLCutoffRemainder_eq_zero_of_le`,
  `genFTLCutoffRemainder_tendsto_zero`: Quantitative bound, vanishing on `(0, 1/C]`, and limit.
- `phi_diff_div_lam_eq_taylor`, `genFTLLimitWeakOperator`,
  `genFTLCutoffWeakOperator_tendsto_limit`: Taylor identity, limit operator `\tilde{Q}`, and
  `λ → 0⁺` convergence via dominated convergence.

## Source correspondence

- `CfTa-kinetic_nonlocal.tex` (`arXiv:2206.00914v1`), Section 4.1:
  `eq:sFTL_particle.1`, `eq:sFTL_particle.2`, `ass:Psi`, `eq:Theta.3`, `eq:Q.cutoff`,
  `eq:int.sFTL`, `eq:Q.cutoff-weak`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2206_00914

open MeasureTheory Set Filter
open scoped Topology

/-! ### Non-Negativity Regime & Strong-to-Weak Cutoff Operator (`eq:Q.cutoff`–`eq:Q.cutoff-weak`) -/

private lemma genFTLDirectHeadway_ge_sub {Ψ ψ : ℝ → ℝ → ℝ} {C lam s sStar : ℝ}
    (hdef : ∀ l r : ℝ, 0 < l → 0 ≤ r → Ψ l r = l * r * ψ l r)
    (hbnd : ∀ l r : ℝ, 0 < l → 0 ≤ r → 0 ≤ ψ l r ∧ ψ l r ≤ C)
    (hlam0 : 0 < lam) (hs : 0 ≤ s) (hsStar : 0 ≤ sStar) :
    (1 - lam * C) * s ≤ genFTLDirectHeadway (Ψ lam) s sStar := by
  have h1 : 0 ≤ Ψ lam sStar := by
    rw [hdef lam sStar hlam0 hsStar]
    exact mul_nonneg (mul_nonneg hlam0.le hsStar) (hbnd lam sStar hlam0 hsStar).1
  have h2 : Ψ lam s ≤ lam * C * s := by
    rw [hdef lam s hlam0 hs]
    have hmul := mul_le_mul_of_nonneg_left (hbnd lam s hlam0 hs).2 (mul_nonneg hlam0.le hs)
    linarith
  simp only [genFTLDirectHeadway_apply]
  linarith

/-- Under Standing Assumption 4.1 (`ass:Psi`) with uniform bound `0 ≤ ψ_λ(s) ≤ C`, if
`0 < λ ≤ 1/C` and `s, s_* ≥ 0`, then `s' = s + Ψ_λ(s_*) - Ψ_λ(s) ≥ (1 - λ C) s ≥ 0`
(`sect:gen_FTL`). -/
theorem genFTLDirectHeadway_nonneg {Ψ ψ : ℝ → ℝ → ℝ} {C lam s sStar : ℝ}
    (hdef : ∀ l r : ℝ, 0 < l → 0 ≤ r → Ψ l r = l * r * ψ l r)
    (hbnd : ∀ l r : ℝ, 0 < l → 0 ≤ r → 0 ≤ ψ l r ∧ ψ l r ≤ C)
    (hlam0 : 0 < lam) (hlamC : lam * C ≤ 1) (hs : 0 ≤ s) (hsStar : 0 ≤ sStar) :
    (1 - lam * C) * s ≤ genFTLDirectHeadway (Ψ lam) s sStar ∧
      0 ≤ genFTLDirectHeadway (Ψ lam) s sStar := by
  have hlo := genFTLDirectHeadway_ge_sub hdef hbnd hlam0 hs hsStar
  exact ⟨hlo, (mul_nonneg (sub_nonneg.mpr hlamC) hs).trans hlo⟩

/-- Strong cutoff collisional operator `Q(f, f)(x, s)` (`eq:Q.cutoff`), parameterized by the
inverse interaction map `invS : ℝ → ℝ → ℝ` and Jacobian modulus `jac : ℝ → ℝ`. -/
noncomputable def genFTLCutoffOperator (B psi : ℝ → ℝ) (invS : ℝ → ℝ → ℝ) (jac : ℝ → ℝ)
    (lam : ℝ) (f : ℝ → ℝ → ℝ) (x s : ℝ) : ℝ :=
  (1 / (2 * lam)) * ∫ xStar : ℝ, ∫ sStar in Ioi (0 : ℝ),
    B (xStar - x) *
      ((if 0 ≤ s then 1 else 0) * (1 / jac (invS s sStar)) *
          (Ioi (0 : ℝ)).indicator (f x) (invS s sStar) * f xStar sStar -
        (if 0 ≤ genFTLDirectHeadway psi s sStar then 1 else 0) * f x s * f xStar sStar)

lemma genFTLCutoffOperator_def (B psi : ℝ → ℝ) (invS : ℝ → ℝ → ℝ) (jac : ℝ → ℝ)
    (lam : ℝ) (f : ℝ → ℝ → ℝ) (x s : ℝ) :
    genFTLCutoffOperator B psi invS jac lam f x s =
      (1 / (2 * lam)) * ∫ xStar : ℝ, ∫ sStar in Ioi (0 : ℝ),
        B (xStar - x) *
          ((if 0 ≤ s then 1 else 0) * (1 / jac (invS s sStar)) *
              (Ioi (0 : ℝ)).indicator (f x) (invS s sStar) * f xStar sStar -
            (if 0 ≤ genFTLDirectHeadway psi s sStar then 1 else 0) * f x s * f xStar sStar) := by
  unfold genFTLCutoffOperator; rfl

/-- Weak form of the generalised FTL cutoff collisional operator (`eq:Q.cutoff-weak`):
`(1 / (2λ)) ∫_ℝ ∫_{ℝ₊} ∫_{ℝ₊} B(x_* - x) χ(s' ≥ 0) (φ(s') - φ(s)) f(x, s) f(x_*, s_*)`. -/
noncomputable def genFTLCutoffWeakOperator (B psi : ℝ → ℝ) (lam : ℝ)
    (f : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / (2 * lam)) * ∫ xStar : ℝ, ∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
    B (xStar - x) * (if 0 ≤ genFTLDirectHeadway psi s sStar then 1 else 0) *
      (φ (genFTLDirectHeadway psi s sStar) - φ s) * f x s * f xStar sStar

lemma genFTLCutoffWeakOperator_def (B psi : ℝ → ℝ) (lam : ℝ)
    (f : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    genFTLCutoffWeakOperator B psi lam f φ x =
      (1 / (2 * lam)) * ∫ xStar : ℝ, ∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
        B (xStar - x) * (if 0 ≤ genFTLDirectHeadway psi s sStar then 1 else 0) *
          (φ (genFTLDirectHeadway psi s sStar) - φ s) * f x s * f xStar sStar := by
  unfold genFTLCutoffWeakOperator; rfl

private lemma genFTL_gainIntegral_change_of_vars {psi psi' : ℝ → ℝ}
    {invS : ℝ → ℝ → ℝ} {jac : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {x sStar : ℝ}
    (hderiv : ∀ w ∈ Ioi (0 : ℝ), HasDerivWithinAt psi (psi' w) (Ioi (0 : ℝ)) w)
    (hjac_eq : ∀ w ∈ Ioi (0 : ℝ), jac w = |1 - psi' w|)
    (hjac_ne : ∀ w ∈ Ioi (0 : ℝ), 1 - psi' w ≠ 0)
    (hinv_left : ∀ w ∈ Ioi (0 : ℝ), invS (genFTLDirectHeadway psi w sStar) sStar = w)
    (hinv_right : ∀ s ∈ Ioi (0 : ℝ),
      invS s sStar ∈ Ioi (0 : ℝ) → genFTLDirectHeadway psi (invS s sStar) sStar = s) :
    (∫ s in Ioi (0 : ℝ),
      φ s * ((if 0 ≤ s then 1 else 0) * (1 / jac (invS s sStar)) *
        (Ioi (0 : ℝ)).indicator (f x) (invS s sStar))) =
    ∫ w in Ioi (0 : ℝ),
      (if 0 ≤ genFTLDirectHeadway psi w sStar then 1 else 0) *
        φ (genFTLDirectHeadway psi w sStar) * f x w := by
  let T : ℝ → ℝ := fun w ↦ genFTLDirectHeadway psi w sStar
  have hT_deriv : ∀ w ∈ Ioi (0 : ℝ), HasDerivAt T (1 - psi' w) w := fun w hw ↦ by
    have hpsi : HasDerivAt psi (psi' w) w := (hderiv w hw).hasDerivAt (isOpen_Ioi.mem_nhds hw)
    have hsum : HasDerivAt (fun y : ℝ ↦ y + psi sStar) 1 w :=
      (hasDerivAt_id w).add_const (psi sStar)
    simpa [T, genFTLDirectHeadway_apply, Pi.sub_def] using hsum.sub hpsi
  have hT_cont : ContinuousOn T (Ioi (0 : ℝ)) :=
    fun w hw ↦ (hT_deriv w hw).continuousAt.continuousWithinAt
  have hT_inj : InjOn T (Ioi (0 : ℝ)) := by
    intro w₁ hw₁ w₂ hw₂ hTeq
    rcases lt_trichotomy w₁ w₂ with hlt | rfl | hgt
    · have hsub : Icc w₁ w₂ ⊆ Ioi (0 : ℝ) := fun z hz ↦ lt_of_lt_of_le hw₁ hz.1
      obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero hlt (hT_cont.mono hsub) hTeq
        fun z hz ↦ hT_deriv z (hsub (Ioo_subset_Icc_self hz))
      exact absurd hc0 (hjac_ne c (hsub (Ioo_subset_Icc_self hc)))
    · rfl
    · have hsub : Icc w₂ w₁ ⊆ Ioi (0 : ℝ) := fun z hz ↦ lt_of_lt_of_le hw₂ hz.1
      obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero hgt (hT_cont.mono hsub) hTeq.symm
        fun z hz ↦ hT_deriv z (hsub (Ioo_subset_Icc_self hz))
      exact absurd hc0 (hjac_ne c (hsub (Ioo_subset_Icc_self hc)))
  let U : Set ℝ := {w ∈ Ioi (0 : ℝ) | 0 < T w}
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro w hw
    exact Filter.inter_mem (isOpen_Ioi.mem_nhds hw.1)
      ((hT_deriv w hw.1).continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hw.2))
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  have hTU_eq : T '' U = Ioi (0 : ℝ) ∩ T '' Ioi (0 : ℝ) := by
    ext s
    constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨hw.2, w, hw.1, rfl⟩
    · rintro ⟨hs, w, hw, rfl⟩; exact ⟨w, ⟨hw, hs⟩, rfl⟩
  have hIoi_union : Ioi (0 : ℝ) = ⋃ n : ℕ, Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) := by
    ext w
    simp only [mem_Ioi, mem_iUnion, mem_Icc]
    constructor
    · intro hw
      obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt hw
      obtain ⟨n₂, hn₂⟩ := exists_nat_ge w
      refine ⟨max n₁ n₂, ?_, ?_⟩
      · have h1 : (n₁ : ℝ) + 1 ≤ ((max n₁ n₂ : ℕ) : ℝ) + 1 := by
          exact_mod_cast Nat.succ_le_succ (le_max_left n₁ n₂)
        exact le_trans (one_div_le_one_div_of_le (by positivity) h1) hn₁.le
      · have h2 : (n₂ : ℝ) ≤ ((max n₁ n₂ : ℕ) : ℝ) := by exact_mod_cast le_max_right n₁ n₂
        linarith
    · rintro ⟨n, h1, _⟩
      exact lt_of_lt_of_le (by positivity) h1
  have hT_Ioi_meas : MeasurableSet (T '' Ioi (0 : ℝ)) := by
    rw [hIoi_union, image_iUnion]
    refine MeasurableSet.iUnion fun n ↦ ?_
    have hsub : Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) ⊆ Ioi (0 : ℝ) :=
      fun w hw ↦ lt_of_lt_of_le (by positivity) hw.1
    exact isClosed_Icc.measurableSet_image_of_continuousOn_injOn
      (hT_cont.mono hsub) (hT_inj.mono hsub)
  have hTU_meas : MeasurableSet (T '' U) := by
    rw [hTU_eq]
    exact measurableSet_Ioi.inter hT_Ioi_meas
  let lhsFn : ℝ → ℝ := fun s ↦
    φ s * ((if 0 ≤ s then 1 else 0) * (1 / jac (invS s sStar)) *
      (Ioi (0 : ℝ)).indicator (f x) (invS s sStar))
  have hlhs_eq : (∫ s in Ioi (0 : ℝ), lhsFn s) = ∫ s in T '' U, lhsFn s := by
    have hcongr :
        (∫ s in Ioi (0 : ℝ), lhsFn s) = ∫ s in Ioi (0 : ℝ), (T '' U).indicator lhsFn s := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      by_cases hsTU : s ∈ T '' U
      · rw [Set.indicator_of_mem hsTU]
      · rw [Set.indicator_of_notMem hsTU]
        have hs_not_img : s ∉ T '' Ioi (0 : ℝ) := fun himg ↦ by
          rw [hTU_eq] at hsTU
          exact hsTU ⟨hs, himg⟩
        have hinv_not : invS s sStar ∉ Ioi (0 : ℝ) := fun hmem ↦
          hs_not_img ⟨invS s sStar, hmem, hinv_right s hs hmem⟩
        simp [lhsFn, Set.indicator_of_notMem hinv_not]
    have hsub : Ioi (0 : ℝ) ∩ (T '' U) = T '' U :=
      inter_eq_right.mpr (by rw [hTU_eq]; exact inter_subset_left)
    rw [hcongr, setIntegral_indicator hTU_meas, hsub]
  have hjac_cov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul hU_meas
    (fun w hw ↦ (hT_deriv w hw.1).hasDerivWithinAt) (hT_inj.mono (fun _ hw ↦ hw.1)) lhsFn
  let rhsFn : ℝ → ℝ := fun w ↦ (if 0 ≤ T w then 1 else 0) * φ (T w) * f x w
  have hU_simp : (∫ w in U, |1 - psi' w| • lhsFn (T w)) = ∫ w in U, rhsFn w := by
    refine setIntegral_congr_fun hU_meas fun w hw ↦ ?_
    have hinv_w : invS (T w) sStar = w := hinv_left w hw.1
    have hj_ne : |1 - psi' w| ≠ 0 := abs_ne_zero.mpr (hjac_ne w hw.1)
    simp only [lhsFn, rhsFn, smul_eq_mul, hinv_w, hjac_eq w hw.1,
      Set.indicator_of_mem hw.1, hw.2.le, ↓reduceIte, one_mul]
    field_simp [hj_ne]
  have hU_ext : (∫ w in U, rhsFn w) = ∫ w in Ioi (0 : ℝ), rhsFn w := by
    have hsub : Ioi (0 : ℝ) ∩ U = U := inter_eq_right.mpr (fun _ hw ↦ hw.1)
    rw [← hsub, ← setIntegral_indicator hU_meas]
    refine integral_congr_ae ?_
    let Z : Set ℝ := {w ∈ Ioi (0 : ℝ) | T w = 0}
    have hZ_sub : Z.Subsingleton := fun w₁ hw₁ w₂ hw₂ ↦ hT_inj hw₁.1 hw₂.1 (hw₁.2.trans hw₂.2.symm)
    have hZ_vol : volume Z = 0 := by
      rcases hZ_sub.eq_empty_or_singleton with hZ | ⟨w₀, hZ⟩ <;> simp [hZ]
    have hZ_ae : ∀ᵐ w ∂(volume.restrict (Ioi (0 : ℝ))), w ∉ Z :=
      compl_mem_ae_iff.mpr
        (le_antisymm ((Measure.restrict_apply_le _ _).trans hZ_vol.le) bot_le)
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hZ_ae] with w hw hwZ
    by_cases hwT : 0 < T w
    · exact Set.indicator_of_mem (show w ∈ U from ⟨hw, hwT⟩) rhsFn
    · have hwU : w ∉ U := fun h ↦ hwT h.2
      have hne0 : T w ≠ 0 := fun h0 ↦ hwZ (show w ∈ Z from ⟨hw, h0⟩)
      have hnle : ¬ (0 ≤ T w) := fun hle ↦ hwT (lt_of_le_of_ne hle hne0.symm)
      rw [Set.indicator_of_notMem hwU]
      simp [rhsFn, hnle]
  exact hlhs_eq.trans (hjac_cov.trans (hU_simp.trans hU_ext))

/-- Change-of-variables equivalence between strong (`eq:Q.cutoff`) and weak (`eq:Q.cutoff-weak`)
generalised FTL cutoff collisional operators for any direct map `w ↦ w + Ψ_λ(s_*) - Ψ_λ(w)`
whose derivative on `(0, ∞)` satisfies `1 - Ψ_λ'(w) ≠ 0`, with inverse `invS` and Jacobian
`jac w = |1 - Ψ_λ'(w)|`. -/
theorem integral_mul_genFTLCutoffOperator_eq_weak {B psi psi' : ℝ → ℝ} {invS : ℝ → ℝ → ℝ}
    {jac : ℝ → ℝ} {lam : ℝ} {f : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {x : ℝ}
    (hderiv : ∀ w ∈ Ioi (0 : ℝ), HasDerivWithinAt psi (psi' w) (Ioi (0 : ℝ)) w)
    (hjac_eq : ∀ w ∈ Ioi (0 : ℝ), jac w = |1 - psi' w|)
    (hjac_ne : ∀ w ∈ Ioi (0 : ℝ), 1 - psi' w ≠ 0)
    (hinv_left : ∀ sStar ∈ Ioi (0 : ℝ), ∀ w ∈ Ioi (0 : ℝ),
      invS (genFTLDirectHeadway psi w sStar) sStar = w)
    (hinv_right : ∀ sStar ∈ Ioi (0 : ℝ), ∀ s ∈ Ioi (0 : ℝ),
      invS s sStar ∈ Ioi (0 : ℝ) → genFTLDirectHeadway psi (invS s sStar) sStar = s)
    (hgain : ∀ sStar ∈ Ioi (0 : ℝ), IntegrableOn
      (fun s ↦ φ s * ((if 0 ≤ s then 1 else 0) * (1 / jac (invS s sStar)) *
        (Ioi (0 : ℝ)).indicator (f x) (invS s sStar)))
      (Ioi (0 : ℝ)) volume)
    (hloss : ∀ sStar ∈ Ioi (0 : ℝ), IntegrableOn
      (fun s ↦ φ s * ((if 0 ≤ genFTLDirectHeadway psi s sStar then 1 else 0) * f x s))
      (Ioi (0 : ℝ)) volume)
    (hpost : ∀ sStar ∈ Ioi (0 : ℝ), IntegrableOn
      (fun s ↦ (if 0 ≤ genFTLDirectHeadway psi s sStar then 1 else 0) *
        φ (genFTLDirectHeadway psi s sStar) * f x s)
      (Ioi (0 : ℝ)) volume)
    (hswap1 : Integrable
      (Function.uncurry fun s xStar : ℝ ↦
        φ s * ∫ sStar in Ioi (0 : ℝ),
          B (xStar - x) *
            ((if 0 ≤ s then 1 else 0) * (1 / jac (invS s sStar)) *
                (Ioi (0 : ℝ)).indicator (f x) (invS s sStar) * f xStar sStar -
              (if 0 ≤ genFTLDirectHeadway psi s sStar then 1 else 0) * f x s * f xStar sStar))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume))
    (hswap2 : ∀ xStar : ℝ, Integrable
      (fun p : ℝ × ℝ ↦
        φ p.1 * (B (xStar - x) *
          ((if 0 ≤ p.1 then 1 else 0) * (1 / jac (invS p.1 p.2)) *
              (Ioi (0 : ℝ)).indicator (f x) (invS p.1 p.2) * f xStar p.2 -
            (if 0 ≤ genFTLDirectHeadway psi p.1 p.2 then 1 else 0) * f x p.1 * f xStar p.2)))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))))) :
    (∫ s in Ioi (0 : ℝ), φ s * genFTLCutoffOperator B psi invS jac lam f x s) =
      genFTLCutoffWeakOperator B psi lam f φ x := by
  let K : ℝ → ℝ → ℝ → ℝ := fun xStar sStar s ↦
    B (xStar - x) * ((if 0 ≤ s then 1 else 0) * (1 / jac (invS s sStar)) *
      (Ioi (0 : ℝ)).indicator (f x) (invS s sStar) * f xStar sStar -
      (if 0 ≤ genFTLDirectHeadway psi s sStar then 1 else 0) * f x s * f xStar sStar)
  have hrew_lhs :
      (∫ s in Ioi (0 : ℝ), φ s * genFTLCutoffOperator B psi invS jac lam f x s) =
      (1 / (2 * lam)) * ∫ s in Ioi (0 : ℝ), ∫ xStar : ℝ,
        φ s * ∫ sStar in Ioi (0 : ℝ), K xStar sStar s := by
    simp only [genFTLCutoffOperator_def]
    have hpull :
        (fun s ↦ φ s * ((1 / (2 * lam)) * ∫ xStar : ℝ, ∫ sStar in Ioi (0 : ℝ), K xStar sStar s)) =
        (fun s ↦ (1 / (2 * lam)) * ∫ xStar : ℝ, φ s * ∫ sStar in Ioi (0 : ℝ), K xStar sStar s) := by
      ext s
      rw [← mul_assoc, mul_comm (φ s) (1 / (2 * lam)), mul_assoc, ← integral_const_mul]
    rw [hpull, integral_const_mul]
  rw [hrew_lhs, genFTLCutoffWeakOperator_def]
  congr 1
  rw [integral_integral_swap hswap1]
  refine integral_congr_ae (ae_of_all _ fun xStar ↦ ?_)
  dsimp only
  have hpush :
      (∫ s in Ioi (0 : ℝ), φ s * ∫ sStar in Ioi (0 : ℝ), K xStar sStar s) =
      ∫ s in Ioi (0 : ℝ), ∫ sStar in Ioi (0 : ℝ), φ s * K xStar sStar s := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [← integral_const_mul]
  rw [hpush, integral_integral_swap (hswap2 xStar)]
  refine setIntegral_congr_fun measurableSet_Ioi fun sStar hsStar ↦ ?_
  have hsplit :
      (∫ s in Ioi (0 : ℝ), φ s * K xStar sStar s) =
      B (xStar - x) * f xStar sStar *
        ((∫ s in Ioi (0 : ℝ),
            φ s * ((if 0 ≤ s then 1 else 0) * (1 / jac (invS s sStar)) *
              (Ioi (0 : ℝ)).indicator (f x) (invS s sStar))) -
         (∫ s in Ioi (0 : ℝ),
            φ s * ((if 0 ≤ genFTLDirectHeadway psi s sStar then 1 else 0) * f x s))) := by
    have hfact :
        (fun s ↦ φ s * K xStar sStar s) =
        (fun s ↦ (B (xStar - x) * f xStar sStar) *
          (φ s * ((if 0 ≤ s then 1 else 0) * (1 / jac (invS s sStar)) *
              (Ioi (0 : ℝ)).indicator (f x) (invS s sStar)) -
           φ s * ((if 0 ≤ genFTLDirectHeadway psi s sStar then 1 else 0) * f x s))) := by
      ext s; simp only [K]; ring
    rw [hfact, integral_const_mul, integral_sub (hgain sStar hsStar) (hloss sStar hsStar)]
  have hrhs :
      (∫ s in Ioi (0 : ℝ),
        B (xStar - x) * (if 0 ≤ genFTLDirectHeadway psi s sStar then 1 else 0) *
          (φ (genFTLDirectHeadway psi s sStar) - φ s) * f x s * f xStar sStar) =
      B (xStar - x) * f xStar sStar *
        ((∫ s in Ioi (0 : ℝ),
            (if 0 ≤ genFTLDirectHeadway psi s sStar then 1 else 0) *
              φ (genFTLDirectHeadway psi s sStar) * f x s) -
         (∫ s in Ioi (0 : ℝ),
            φ s * ((if 0 ≤ genFTLDirectHeadway psi s sStar then 1 else 0) * f x s))) := by
    have hfact :
        (fun s ↦ B (xStar - x) * (if 0 ≤ genFTLDirectHeadway psi s sStar then 1 else 0) *
          (φ (genFTLDirectHeadway psi s sStar) - φ s) * f x s * f xStar sStar) =
        (fun s ↦ (B (xStar - x) * f xStar sStar) *
          ((if 0 ≤ genFTLDirectHeadway psi s sStar then 1 else 0) *
              φ (genFTLDirectHeadway psi s sStar) * f x s -
            φ s * ((if 0 ≤ genFTLDirectHeadway psi s sStar then 1 else 0) * f x s))) := by
      ext s; ring
    rw [hfact, integral_const_mul, integral_sub (hpost sStar hsStar) (hloss sStar hsStar)]
  have hcov := genFTL_gainIntegral_change_of_vars (f := f) (φ := φ) (x := x)
    hderiv hjac_eq hjac_ne (hinv_left sStar hsStar) (hinv_right sStar hsStar)
  rw [hsplit, hrhs, hcov]

/-! ### Decomposition `𝒬 + ℛ` and Vanishing of the Cutoff Remainder (`sect:gen_FTL`) -/

/-- Un-cutoff weak generalised FTL integral `𝒬(f, f)[φ](x)` (`sect:gen_FTL`). -/
noncomputable def genFTLMainWeak (B psi : ℝ → ℝ) (lam : ℝ)
    (f : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / (2 * lam)) * ∫ xStar : ℝ, ∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
    B (xStar - x) * (φ (genFTLDirectHeadway psi s sStar) - φ s) * f x s * f xStar sStar

lemma genFTLMainWeak_def (B psi : ℝ → ℝ) (lam : ℝ)
    (f : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    genFTLMainWeak B psi lam f φ x =
      (1 / (2 * lam)) * ∫ xStar : ℝ, ∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
        B (xStar - x) * (φ (genFTLDirectHeadway psi s sStar) - φ s) * f x s * f xStar sStar := by
  unfold genFTLMainWeak; rfl

/-- Cutoff remainder `ℛ(f, f)[φ](x)` capturing discarded transitions `s' < 0` (`sect:gen_FTL`). -/
noncomputable def genFTLCutoffRemainder (B psi : ℝ → ℝ) (lam : ℝ)
    (f : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(1 / (2 * lam)) * ∫ xStar : ℝ, ∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
    B (xStar - x) * (if genFTLDirectHeadway psi s sStar < 0 then 1 else 0) *
      (φ (genFTLDirectHeadway psi s sStar) - φ s) * f x s * f xStar sStar

lemma genFTLCutoffRemainder_def (B psi : ℝ → ℝ) (lam : ℝ)
    (f : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    genFTLCutoffRemainder B psi lam f φ x =
      -(1 / (2 * lam)) * ∫ xStar : ℝ, ∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
        B (xStar - x) * (if genFTLDirectHeadway psi s sStar < 0 then 1 else 0) *
          (φ (genFTLDirectHeadway psi s sStar) - φ s) * f x s * f xStar sStar := by
  unfold genFTLCutoffRemainder; rfl

/-- Decomposition `∫_{ℝ₊} φ(s) Q(f, f) ds = 𝒬(f, f)[φ] + ℛ(f, f)[φ]` using
`χ(s' ≥ 0) = 1 - χ(s' < 0)`. -/
theorem genFTLCutoffWeakOperator_eq_main_add_remainder {B psi : ℝ → ℝ} {lam : ℝ}
    {f : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {x : ℝ}
    (hInt1_s : ∀ xStar sStar : ℝ, IntegrableOn
      (fun s ↦ B (xStar - x) * (φ (genFTLDirectHeadway psi s sStar) - φ s) *
        f x s * f xStar sStar)
      (Ioi (0 : ℝ)) volume)
    (hInt2_s : ∀ xStar sStar : ℝ, IntegrableOn
      (fun s ↦ B (xStar - x) * (if genFTLDirectHeadway psi s sStar < 0 then 1 else 0) *
        (φ (genFTLDirectHeadway psi s sStar) - φ s) * f x s * f xStar sStar)
      (Ioi (0 : ℝ)) volume)
    (hInt1_sStar : ∀ xStar : ℝ, IntegrableOn
      (fun sStar ↦ ∫ s in Ioi (0 : ℝ),
        B (xStar - x) * (φ (genFTLDirectHeadway psi s sStar) - φ s) * f x s * f xStar sStar)
      (Ioi (0 : ℝ)) volume)
    (hInt2_sStar : ∀ xStar : ℝ, IntegrableOn
      (fun sStar ↦ ∫ s in Ioi (0 : ℝ),
        B (xStar - x) * (if genFTLDirectHeadway psi s sStar < 0 then 1 else 0) *
          (φ (genFTLDirectHeadway psi s sStar) - φ s) * f x s * f xStar sStar)
      (Ioi (0 : ℝ)) volume)
    (hInt1_x : Integrable
      (fun xStar ↦ ∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
        B (xStar - x) * (φ (genFTLDirectHeadway psi s sStar) - φ s) * f x s * f xStar sStar)
      volume)
    (hInt2_x : Integrable
      (fun xStar ↦ ∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
        B (xStar - x) * (if genFTLDirectHeadway psi s sStar < 0 then 1 else 0) *
          (φ (genFTLDirectHeadway psi s sStar) - φ s) * f x s * f xStar sStar)
      volume) :
    genFTLCutoffWeakOperator B psi lam f φ x =
      genFTLMainWeak B psi lam f φ x + genFTLCutoffRemainder B psi lam f φ x := by
  rw [genFTLCutoffWeakOperator_def, genFTLMainWeak_def, genFTLCutoffRemainder_def]
  let A : ℝ → ℝ → ℝ → ℝ := fun xStar sStar s ↦
    B (xStar - x) * (φ (genFTLDirectHeadway psi s sStar) - φ s) * f x s * f xStar sStar
  let R : ℝ → ℝ → ℝ → ℝ := fun xStar sStar s ↦
    B (xStar - x) * (if genFTLDirectHeadway psi s sStar < 0 then 1 else 0) *
      (φ (genFTLDirectHeadway psi s sStar) - φ s) * f x s * f xStar sStar
  have hpoint : ∀ xStar : ℝ,
      (∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
        B (xStar - x) * (if 0 ≤ genFTLDirectHeadway psi s sStar then 1 else 0) *
          (φ (genFTLDirectHeadway psi s sStar) - φ s) * f x s * f xStar sStar) =
      (∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), A xStar sStar s) -
      (∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), R xStar sStar s) := by
    intro xStar
    rw [← integral_sub (hInt1_sStar xStar) (hInt2_sStar xStar)]
    refine integral_congr_ae (ae_of_all _ fun sStar ↦ ?_)
    dsimp only
    rw [← integral_sub (hInt1_s xStar sStar) (hInt2_s xStar sStar)]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    dsimp only [A, R]
    split_ifs with h1 h2 h2
    · exact absurd h2 (not_lt.mpr h1)
    · ring
    · ring
    · exact absurd (le_of_not_gt h2) h1
  have hfull :
      (∫ xStar : ℝ, ∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
        B (xStar - x) * (if 0 ≤ genFTLDirectHeadway psi s sStar then 1 else 0) *
          (φ (genFTLDirectHeadway psi s sStar) - φ s) * f x s * f xStar sStar) =
      (∫ xStar : ℝ, ∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), A xStar sStar s) -
      (∫ xStar : ℝ, ∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), R xStar sStar s) := by
    rw [← integral_sub hInt1_x hInt2_x]
    exact integral_congr_ae (ae_of_all _ hpoint)
  rw [hfull]
  ring

/-- Upper bound on the cutoff remainder `|ℛ(f, f)[φ](x)|` replacing `χ(s' < 0)` by the threshold
indicator `χ((1 - λ C) s < 0)` (`sect:gen_FTL`). -/
theorem genFTLCutoffRemainder_abs_le {B : ℝ → ℝ} {η M_B : ℝ} {Ψ ψ : ℝ → ℝ → ℝ} {C lam : ℝ}
    {f : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {x : ℝ}
    (hB : IsForwardLookingKernel B η M_B)
    (hdef : ∀ l r : ℝ, 0 < l → 0 ≤ r → Ψ l r = l * r * ψ l r)
    (hbnd : ∀ l r : ℝ, 0 < l → 0 ≤ r → 0 ≤ ψ l r ∧ ψ l r ≤ C)
    (hlam0 : 0 < lam)
    (hf_nn : ∀ y s : ℝ, 0 < s → 0 ≤ f y s)
    (hBound_s : ∀ xStar sStar : ℝ, 0 < sStar → IntegrableOn
      (fun s ↦ B (xStar - x) * (if (1 - lam * C) * s < 0 then 1 else 0) *
        |φ (genFTLDirectHeadway (Ψ lam) s sStar) - φ s| * f x s * f xStar sStar)
      (Ioi (0 : ℝ)) volume)
    (hBound_sStar : ∀ xStar : ℝ, IntegrableOn
      (fun sStar ↦ ∫ s in Ioi (0 : ℝ),
        B (xStar - x) * (if (1 - lam * C) * s < 0 then 1 else 0) *
          |φ (genFTLDirectHeadway (Ψ lam) s sStar) - φ s| * f x s * f xStar sStar)
      (Ioi (0 : ℝ)) volume)
    (hBound_x : Integrable
      (fun xStar ↦ ∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
        B (xStar - x) * (if (1 - lam * C) * s < 0 then 1 else 0) *
          |φ (genFTLDirectHeadway (Ψ lam) s sStar) - φ s| * f x s * f xStar sStar)
      volume) :
    |genFTLCutoffRemainder B (Ψ lam) lam f φ x| ≤
      (1 / (2 * lam)) * ∫ xStar : ℝ, ∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
        B (xStar - x) * (if (1 - lam * C) * s < 0 then 1 else 0) *
          |φ (genFTLDirectHeadway (Ψ lam) s sStar) - φ s| * f x s * f xStar sStar := by
  rw [genFTLCutoffRemainder_def, abs_mul, abs_neg,
    abs_of_pos (div_pos one_pos (mul_pos two_pos hlam0))]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one (mul_nonneg two_pos.le hlam0.le))
  let G : ℝ → ℝ → ℝ → ℝ := fun xStar sStar s ↦
    B (xStar - x) * (if genFTLDirectHeadway (Ψ lam) s sStar < 0 then 1 else 0) *
      (φ (genFTLDirectHeadway (Ψ lam) s sStar) - φ s) * f x s * f xStar sStar
  have hnorm_x : |∫ xStar : ℝ, ∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), G xStar sStar s| ≤
      ∫ xStar : ℝ, ‖∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), G xStar sStar s‖ := by
    have hn : ‖∫ xStar : ℝ, ∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), G xStar sStar s‖ ≤
        ∫ xStar : ℝ, ‖∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), G xStar sStar s‖ :=
      norm_integral_le_integral_norm _
    simpa [Real.norm_eq_abs] using hn
  refine hnorm_x.trans (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hBound_x ?_)
  refine ae_of_all _ fun xStar ↦ ?_
  have hnorm_sStar : ‖∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), G xStar sStar s‖ ≤
      ∫ sStar in Ioi (0 : ℝ), ‖∫ s in Ioi (0 : ℝ), G xStar sStar s‖ :=
    norm_integral_le_integral_norm _
  refine hnorm_sStar.trans (setIntegral_mono_of_nonneg (fun _ _ ↦ norm_nonneg _) ?_
    (hBound_sStar xStar))
  intro sStar hsStar
  have hnorm_s : ‖∫ s in Ioi (0 : ℝ), G xStar sStar s‖ ≤
      ∫ s in Ioi (0 : ℝ), ‖G xStar sStar s‖ :=
    norm_integral_le_integral_norm _
  refine hnorm_s.trans (setIntegral_mono_of_nonneg (fun _ _ ↦ norm_nonneg _) ?_
    (hBound_s xStar sStar hsStar))
  intro s hs
  have hlo := genFTLDirectHeadway_ge_sub hdef hbnd hlam0 hs.le hsStar.le
  have hchi : (if genFTLDirectHeadway (Ψ lam) s sStar < 0 then (1 : ℝ) else 0) ≤
      if (1 - lam * C) * s < 0 then 1 else 0 := by
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (lt_of_le_of_lt hlo h1) h2
    · exact zero_le_one
    · exact le_rfl
  have hite_nn : 0 ≤ if genFTLDirectHeadway (Ψ lam) s sStar < 0 then (1 : ℝ) else 0 := by
    split_ifs <;> norm_num
  simp only [G, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hB.2.2.2.1 (xStar - x)),
    abs_of_nonneg hite_nn, abs_of_nonneg (hf_nn x s hs),
    abs_of_nonneg (hf_nn xStar sStar hsStar)]
  gcongr
  · exact hf_nn xStar sStar hsStar
  · exact hf_nn x s hs
  · exact hB.2.2.2.1 (xStar - x)

/-- Exact vanishing of the cutoff remainder `ℛ(f, f)[φ](x) = 0` whenever `0 < λ ≤ 1 / C`
(`sect:gen_FTL`). -/
theorem genFTLCutoffRemainder_eq_zero_of_le {B : ℝ → ℝ} {Ψ ψ : ℝ → ℝ → ℝ} {C lam : ℝ}
    (f : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (x : ℝ)
    (hdef : ∀ l r : ℝ, 0 < l → 0 ≤ r → Ψ l r = l * r * ψ l r)
    (hbnd : ∀ l r : ℝ, 0 < l → 0 ≤ r → 0 ≤ ψ l r ∧ ψ l r ≤ C)
    (hlam0 : 0 < lam) (hlamC : lam * C ≤ 1) :
    genFTLCutoffRemainder B (Ψ lam) lam f φ x = 0 := by
  rw [genFTLCutoffRemainder_def]
  have hinner : ∀ xStar sStar : ℝ, 0 < sStar →
      (∫ s in Ioi (0 : ℝ),
        B (xStar - x) * (if genFTLDirectHeadway (Ψ lam) s sStar < 0 then 1 else 0) *
          (φ (genFTLDirectHeadway (Ψ lam) s sStar) - φ s) * f x s * f xStar sStar) = 0 := by
    intro xStar sStar hsStar
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
    have hnn := (genFTLDirectHeadway_nonneg hdef hbnd hlam0 hlamC hs.le hsStar.le).2
    rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hnn)]
    ring
  have hmid : ∀ xStar : ℝ,
      (∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
        B (xStar - x) * (if genFTLDirectHeadway (Ψ lam) s sStar < 0 then 1 else 0) *
          (φ (genFTLDirectHeadway (Ψ lam) s sStar) - φ s) * f x s * f xStar sStar) = 0 :=
    fun xStar ↦ setIntegral_eq_zero_of_forall_eq_zero fun sStar hsStar ↦ hinner xStar sStar hsStar
  simp_rw [hmid]
  simp

/-- Limit of the cutoff remainder as `λ → 0⁺`: `lim_{λ → 0⁺} ℛ(f, f)[φ](x) = 0` (`sect:gen_FTL`). -/
theorem genFTLCutoffRemainder_tendsto_zero {B : ℝ → ℝ} {Ψ ψ : ℝ → ℝ → ℝ} {C : ℝ}
    (f : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (x : ℝ) (hC : 0 < C)
    (hdef : ∀ l r : ℝ, 0 < l → 0 ≤ r → Ψ l r = l * r * ψ l r)
    (hbnd : ∀ l r : ℝ, 0 < l → 0 ≤ r → 0 ≤ ψ l r ∧ ψ l r ≤ C) :
    Tendsto (fun lam ↦ genFTLCutoffRemainder B (Ψ lam) lam f φ x)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hC)] with lam hlam
  have hlamC : lam * C ≤ 1 := by
    calc
      lam * C ≤ C⁻¹ * C := mul_le_mul_of_nonneg_right hlam.2.le hC.le
      _ = 1 := inv_mul_cancel₀ hC.ne'
  exact (genFTLCutoffRemainder_eq_zero_of_le f φ x hdef hbnd hlam.1 hlamC).symm

/-! ### Taylor Expansion & Small-Sensitivity Limit `λ → 0⁺` (`sect:gen_FTL`) -/

/-- Exact first-order/second-order Taylor identity with Lagrange remainder (`sect:gen_FTL`): for
`φ ∈ C²(ℝ)`, writing `s' = s + λ Δ_λ(s, s_*)`, there exists `barS` between `s` and `s'` such that
`(φ(s') - φ(s)) / λ = φ'(s) Δ_λ(s, s_*) + (λ / 2) φ''(barS) Δ_λ(s, s_*)²`. -/
lemma phi_diff_div_lam_eq_taylor {φ : ℝ → ℝ} {lam s sStar : ℝ} {Ψ ψ : ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ)
    (hdef : ∀ l r : ℝ, 0 < l → 0 ≤ r → Ψ l r = l * r * ψ l r)
    (hlam : 0 < lam) (hs : 0 ≤ s) (hsStar : 0 ≤ sStar) :
    ∃ barS ∈ uIcc s (genFTLDirectHeadway (Ψ lam) s sStar),
      (φ (genFTLDirectHeadway (Ψ lam) s sStar) - φ s) / lam =
        deriv φ s * (sStar * ψ lam sStar - s * ψ lam s) +
          (lam / 2) * iteratedDeriv 2 φ barS * (sStar * ψ lam sStar - s * ψ lam s) ^ 2 := by
  set s' := genFTLDirectHeadway (Ψ lam) s sStar
  set Δ := sStar * ψ lam sStar - s * ψ lam s
  have hs'_eq : s' = s + lam * Δ := by
    simp only [s', Δ, genFTLDirectHeadway_apply]
    rw [hdef lam sStar hlam hsStar, hdef lam s hlam hs]
    ring
  by_cases hsame : s = s'
  · refine ⟨s, left_mem_uIcc, ?_⟩
    have hΔ0 : Δ = 0 := (mul_eq_zero.mp (by linarith [hs'_eq, hsame])).resolve_left hlam.ne'
    simp [← hsame, hΔ0]
  · obtain ⟨barS, hbarS_mem, hrem⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv hsame (n := 1) hφ.contDiffOn
    have huniq : UniqueDiffOn ℝ (uIcc s s') := uniqueDiffOn_Icc (min_lt_max.mpr hsame)
    have htay : taylorWithinEval φ 1 (uIcc s s') s s' = φ s + deriv φ s * (s' - s) := by
      rw [taylorWithinEval_succ, taylor_within_zero_eval]
      have hd : DifferentiableAt ℝ φ s := (hφ.differentiable (by norm_num)).differentiableAt
      rw [iteratedDerivWithin_one, hd.derivWithin (huniq s left_mem_uIcc)]
      simp [mul_comm]
    rw [htay] at hrem
    have hφ_eq : φ s' - φ s = deriv φ s * (s' - s) +
        iteratedDeriv 2 φ barS * (s' - s) ^ 2 / 2 := by
      have hfac2 : ((Nat.factorial (1 + 1) : ℕ) : ℝ) = 2 := by norm_num
      have h2 : (1 + 1 : ℕ) = 2 := rfl
      rw [h2, hfac2] at hrem
      linarith [hrem]
    have hdiff : s' - s = lam * Δ := by linarith [hs'_eq]
    rw [hdiff] at hφ_eq
    refine ⟨barS, ⟨(Ioo_subset_Icc_self hbarS_mem).1, (Ioo_subset_Icc_self hbarS_mem).2⟩, ?_⟩
    rw [hφ_eq]
    field_simp [hlam.ne']

/-- Small-sensitivity limit operator `\tilde{Q}(f, f)[φ](x)` (`sect:gen_FTL`):
`(1 / 2) ∫_ℝ ∫_{ℝ₊} ∫_{ℝ₊} B(x_* - x) φ'(s) (s_* - s) f(x, s) f(x_*, s_*) ds ds_* dx_*`. -/
noncomputable def genFTLLimitWeakOperator (B : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ xStar : ℝ, ∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
    B (xStar - x) * deriv φ s * (sStar - s) * f x s * f xStar sStar

lemma genFTLLimitWeakOperator_def (B : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    genFTLLimitWeakOperator B f φ x =
      (1 / 2 : ℝ) * ∫ xStar : ℝ, ∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
        B (xStar - x) * deriv φ s * (sStar - s) * f x s * f xStar sStar := by
  unfold genFTLLimitWeakOperator; rfl

private lemma genFTL_psi_diff_abs_le {ψ : ℝ → ℝ → ℝ} {C lam s₁ s₂ : ℝ}
    (hbnd : ∀ l r : ℝ, 0 < l → 0 ≤ r → 0 ≤ ψ l r ∧ ψ l r ≤ C)
    (hlam : 0 < lam) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    |s₁ * ψ lam s₁ - s₂ * ψ lam s₂| ≤ C * (s₁ + s₂) := by
  have hb1 := hbnd lam s₁ hlam hs₁
  have hb2 := hbnd lam s₂ hlam hs₂
  calc
    |s₁ * ψ lam s₁ - s₂ * ψ lam s₂|
      ≤ |s₁ * ψ lam s₁| + |s₂ * ψ lam s₂| := abs_sub _ _
    _ = s₁ * ψ lam s₁ + s₂ * ψ lam s₂ := by
        rw [abs_of_nonneg (mul_nonneg hs₁ hb1.1), abs_of_nonneg (mul_nonneg hs₂ hb2.1)]
    _ ≤ s₁ * C + s₂ * C :=
        add_le_add (mul_le_mul_of_nonneg_left hb1.2 hs₁) (mul_le_mul_of_nonneg_left hb2.2 hs₂)
    _ = C * (s₁ + s₂) := by ring

private lemma genFTL_quot_abs_le {Ψ ψ : ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    {C M_φ1 M_φ2 lam sStar s : ℝ}
    (hdef : ∀ l r : ℝ, 0 < l → 0 ≤ r → Ψ l r = l * r * ψ l r)
    (hbnd : ∀ l r : ℝ, 0 < l → 0 ≤ r → 0 ≤ ψ l r ∧ ψ l r ≤ C)
    (hφ : ContDiff ℝ 2 φ) (hφ1 : ∀ y : ℝ, |deriv φ y| ≤ M_φ1)
    (hφ2 : ∀ y : ℝ, |iteratedDeriv 2 φ y| ≤ M_φ2)
    (hlam : lam ∈ Ioo (0 : ℝ) 1) (hsStar : 0 < sStar) (hs : 0 < s) :
    |(φ (genFTLDirectHeadway (Ψ lam) s sStar) - φ s) / lam| ≤
      M_φ1 * C * (sStar + s) + (1 / 2 : ℝ) * M_φ2 * C ^ 2 * (sStar + s) ^ 2 := by
  obtain ⟨barS, _, hrem⟩ := phi_diff_div_lam_eq_taylor hφ hdef hlam.1 hs.le hsStar.le
  have hΔ := genFTL_psi_diff_abs_le hbnd hlam.1 hsStar.le hs.le
  have h1 := mul_le_mul (hφ1 s) hΔ (abs_nonneg _) (le_trans (abs_nonneg _) (hφ1 s))
  have hΔsq := sq_le_sq' (by linarith [abs_nonneg (sStar * ψ lam sStar - s * ψ lam s)]) hΔ
  have hM2_nn : 0 ≤ M_φ2 := le_trans (abs_nonneg _) (hφ2 barS)
  have hlam_half : lam / 2 ≤ 1 / 2 := by linarith [hlam.2]
  have h2 : (lam / 2) * |iteratedDeriv 2 φ barS| * |sStar * ψ lam sStar - s * ψ lam s| ^ 2 ≤
      (1 / 2 : ℝ) * M_φ2 * (C * (sStar + s)) ^ 2 :=
    mul_le_mul (mul_le_mul hlam_half (hφ2 barS) (abs_nonneg _) (by positivity))
      hΔsq (sq_nonneg _) (by positivity)
  rw [hrem]
  calc
    |deriv φ s * (sStar * ψ lam sStar - s * ψ lam s) +
        (lam / 2) * iteratedDeriv 2 φ barS * (sStar * ψ lam sStar - s * ψ lam s) ^ 2|
      ≤ |deriv φ s| * |sStar * ψ lam sStar - s * ψ lam s| +
          (lam / 2) * |iteratedDeriv 2 φ barS| * |sStar * ψ lam sStar - s * ψ lam s| ^ 2 := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (div_pos hlam.1 two_pos), abs_pow]
    _ ≤ M_φ1 * (C * (sStar + s)) + (1 / 2 : ℝ) * M_φ2 * (C * (sStar + s)) ^ 2 :=
        add_le_add h1 h2
    _ = M_φ1 * C * (sStar + s) + (1 / 2 : ℝ) * M_φ2 * C ^ 2 * (sStar + s) ^ 2 := by ring

private lemma genFTL_quot_tendsto {Ψ ψ : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {C M_φ2 sStar s : ℝ}
    (hdef : ∀ l r : ℝ, 0 < l → 0 ≤ r → Ψ l r = l * r * ψ l r)
    (hbnd : ∀ l r : ℝ, 0 < l → 0 ≤ r → 0 ≤ ψ l r ∧ ψ l r ≤ C)
    (hlim : ∀ r : ℝ, 0 ≤ r → Tendsto (fun l ↦ ψ l r) (nhdsWithin 0 (Ioi 0)) (nhds 1))
    (hφ : ContDiff ℝ 2 φ) (hφ2 : ∀ y : ℝ, |iteratedDeriv 2 φ y| ≤ M_φ2)
    (hsStar : 0 < sStar) (hs : 0 < s) :
    Tendsto (fun lam ↦ (φ (genFTLDirectHeadway (Ψ lam) s sStar) - φ s) / lam)
      (nhdsWithin 0 (Ioi 0)) (nhds (deriv φ s * (sStar - s))) := by
  have hΔ_tendsto :
      Tendsto (fun lam ↦ sStar * ψ lam sStar - s * ψ lam s)
        (nhdsWithin 0 (Ioi 0)) (nhds (sStar - s)) := by
    simpa using (tendsto_const_nhds.mul (hlim sStar hsStar.le)).sub
      (tendsto_const_nhds.mul (hlim s hs.le))
  have hstep1 := (tendsto_const_nhds (x := deriv φ s)).mul hΔ_tendsto
  have hrem_zero :
      Tendsto (fun lam ↦
        (φ (genFTLDirectHeadway (Ψ lam) s sStar) - φ s) / lam -
          deriv φ s * (sStar * ψ lam sStar - s * ψ lam s))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun lam ↦ (lam / 2) * M_φ2 * (C * (sStar + s)) ^ 2)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with lam hlam
      have hlam0 : 0 < lam := hlam
      obtain ⟨barS, _, hrem⟩ := phi_diff_div_lam_eq_taylor hφ hdef hlam0 hs.le hsStar.le
      have hdiff :
          (φ (genFTLDirectHeadway (Ψ lam) s sStar) - φ s) / lam -
            deriv φ s * (sStar * ψ lam sStar - s * ψ lam s) =
          (lam / 2) * iteratedDeriv 2 φ barS * (sStar * ψ lam sStar - s * ψ lam s) ^ 2 := by
        linarith [hrem]
      rw [Real.norm_eq_abs, hdiff, abs_mul, abs_mul, abs_pow, abs_of_pos (div_pos hlam0 two_pos)]
      have hΔ := genFTL_psi_diff_abs_le hbnd hlam0 hsStar.le hs.le
      have hΔsq := sq_le_sq' (by linarith [abs_nonneg (sStar * ψ lam sStar - s * ψ lam s)]) hΔ
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hφ2 barS) (div_pos hlam0 two_pos).le)
        hΔsq (sq_nonneg _) (mul_nonneg (mul_nonneg hlam0.le (inv_nonneg.mpr two_pos.le))
          (le_trans (abs_nonneg _) (hφ2 barS)))
    · have hconst : Tendsto (fun lam ↦ (lam / 2) * M_φ2 * (C * (sStar + s)) ^ 2)
          (nhdsWithin 0 (Ioi 0)) (nhds ((0 / 2) * M_φ2 * (C * (sStar + s)) ^ 2)) :=
        ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).div_const 2).mul_const _ |>.mul_const _
      simpa using hconst
  simpa [sub_add_cancel] using hrem_zero.add hstep1

/-- Small-sensitivity limit `λ → 0⁺` via Taylor expansion and dominated convergence
(`sect:gen_FTL`): under `ass:B`, `ass:Psi`, bounded derivatives `|φ'| ≤ M_φ₁, |φ''| ≤ M_φ₂`, and
integrable dominating bound
`M_B M_φ₁ C (s_* + s) f(x, s) f(x_*, s_*) + (1/2) M_B M_φ₂ C² (s_* + s)² f(x, s) f(x_*, s_*)`,
`lim_{λ → 0⁺} ∫_{ℝ₊} φ(s) Q(f, f)(x, s) ds = \tilde{Q}(f, f)[φ](x)`. -/
theorem genFTLCutoffWeakOperator_tendsto_limit {B : ℝ → ℝ} {η M_B : ℝ}
    {Ψ ψ : ℝ → ℝ → ℝ} {C : ℝ} {f : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {x M_φ1 M_φ2 : ℝ}
    (hB : IsForwardLookingKernel B η M_B) (hC : 0 < C)
    (hdef : ∀ l r : ℝ, 0 < l → 0 ≤ r → Ψ l r = l * r * ψ l r)
    (hbnd : ∀ l r : ℝ, 0 < l → 0 ≤ r → 0 ≤ ψ l r ∧ ψ l r ≤ C)
    (hlim : ∀ r : ℝ, 0 ≤ r → Tendsto (fun l ↦ ψ l r) (nhdsWithin 0 (Ioi 0)) (nhds 1))
    (hφ : ContDiff ℝ 2 φ)
    (hφ1 : ∀ y : ℝ, |deriv φ y| ≤ M_φ1)
    (hφ2 : ∀ y : ℝ, |iteratedDeriv 2 φ y| ≤ M_φ2)
    (hf_nn : ∀ y s : ℝ, 0 < s → 0 ≤ f y s)
    (hInt_dom : Integrable
      (fun p : ℝ × ℝ × ℝ ↦
        M_B * M_φ1 * C * (p.2.1 + p.2.2) * f x p.2.2 * f p.1 p.2.1 +
          (1 / 2 : ℝ) * M_B * M_φ2 * C ^ 2 * (p.2.1 + p.2.2) ^ 2 * f x p.2.2 * f p.1 p.2.1)
      (volume.prod ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))))))
    (hF_meas : ∀ lam : ℝ, 0 < lam →
      AEStronglyMeasurable
        (fun p : ℝ × ℝ × ℝ ↦
          B (p.1 - x) * ((φ (genFTLDirectHeadway (Ψ lam) p.2.2 p.2.1) - φ p.2.2) / lam) *
            f x p.2.2 * f p.1 p.2.1)
        (volume.prod ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))))) :
    Tendsto (fun lam ↦ genFTLCutoffWeakOperator B (Ψ lam) lam f φ x)
      (nhdsWithin 0 (Ioi 0)) (nhds (genFTLLimitWeakOperator B f φ x)) := by
  let ν : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))
  let μ : Measure (ℝ × ℝ × ℝ) := volume.prod ν
  let F : ℝ → ℝ × ℝ × ℝ → ℝ := fun lam p ↦
    B (p.1 - x) * ((φ (genFTLDirectHeadway (Ψ lam) p.2.2 p.2.1) - φ p.2.2) / lam) *
      f x p.2.2 * f p.1 p.2.1
  let G : ℝ × ℝ × ℝ → ℝ := fun p ↦
    B (p.1 - x) * deriv φ p.2.2 * (p.2.1 - p.2.2) * f x p.2.2 * f p.1 p.2.1
  let bound : ℝ × ℝ × ℝ → ℝ := fun p ↦
    M_B * M_φ1 * C * (p.2.1 + p.2.2) * f x p.2.2 * f p.1 p.2.1 +
      (1 / 2 : ℝ) * M_B * M_φ2 * C ^ 2 * (p.2.1 + p.2.2) ^ 2 * f x p.2.2 * f p.1 p.2.1
  have hae_pos : ∀ᵐ p : ℝ × ℝ × ℝ ∂μ, 0 < p.2.1 ∧ 0 < p.2.2 :=
    Measure.quasiMeasurePreserving_snd.ae
      ((Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)).and
        (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)))
  have hF_bound_pt : ∀ lam ∈ Ioo (0 : ℝ) 1, ∀ p : ℝ × ℝ × ℝ,
      0 < p.2.1 → 0 < p.2.2 → ‖F lam p‖ ≤ bound p := by
    intro lam hlam p hsStar0 hs0
    have hquot := genFTL_quot_abs_le hdef hbnd hφ hφ1 hφ2 hlam hsStar0 hs0
    rw [Real.norm_eq_abs]
    change |B (p.1 - x) * ((φ (genFTLDirectHeadway (Ψ lam) p.2.2 p.2.1) - φ p.2.2) / lam) *
        f x p.2.2 * f p.1 p.2.1| ≤
      M_B * M_φ1 * C * (p.2.1 + p.2.2) * f x p.2.2 * f p.1 p.2.1 +
        (1 / 2 : ℝ) * M_B * M_φ2 * C ^ 2 * (p.2.1 + p.2.2) ^ 2 * f x p.2.2 * f p.1 p.2.1
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hB.2.2.2.1 (p.1 - x)),
      abs_of_nonneg (hf_nn x p.2.2 hs0), abs_of_nonneg (hf_nn p.1 p.2.1 hsStar0)]
    have hB_q := mul_le_mul (hB.2.2.2.2.2 (p.1 - x)) hquot (abs_nonneg _) hB.2.1
    have hfull_le := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB_q (hf_nn x p.2.2 hs0)) (hf_nn p.1 p.2.1 hsStar0)
    linarith
  have hF_tendsto_pt : ∀ p : ℝ × ℝ × ℝ, 0 < p.2.1 → 0 < p.2.2 →
      Tendsto (fun lam ↦ F lam p) (nhdsWithin 0 (Ioi 0)) (𝓝 (G p)) := by
    intro p hsStar0 hs0
    have hm := ((tendsto_const_nhds (x := B (p.1 - x))).mul
      (genFTL_quot_tendsto hdef hbnd hlim hφ hφ2 hsStar0 hs0)).mul_const (f x p.2.2)
      |>.mul_const (f p.1 p.2.1)
    simpa [F, G, mul_assoc] using hm
  have hMain_tendsto : Tendsto (fun lam ↦ (1 / 2 : ℝ) * ∫ p : ℝ × ℝ × ℝ, F lam p ∂μ)
      (nhdsWithin 0 (Ioi 0)) (nhds ((1 / 2 : ℝ) * ∫ p : ℝ × ℝ × ℝ, G p ∂μ)) := by
    refine Tendsto.const_mul (1 / 2 : ℝ) ?_
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hInt_dom ?_
    · filter_upwards [self_mem_nhdsWithin] with lam hlam
      exact hF_meas lam hlam
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with lam hlam
      filter_upwards [hae_pos] with p hp
      exact hF_bound_pt lam hlam p hp.1 hp.2
    · filter_upwards [hae_pos] with p hp
      exact hF_tendsto_pt p hp.1 hp.2
  have hG_meas : AEStronglyMeasurable G μ := by
    refine aestronglyMeasurable_of_tendsto_ae (nhdsWithin 0 (Ioi 0))
      (f := fun l p ↦ if 0 < l then F l p else 0) ?_ ?_
    · intro l
      by_cases hl : 0 < l
      · have hF_eq : (fun p ↦ if 0 < l then F l p else 0) = F l := by ext p; simp [hl]
        rw [hF_eq]; exact hF_meas l hl
      · have h0_eq : (fun p : ℝ × ℝ × ℝ ↦ if 0 < l then F l p else 0) = fun _ ↦ 0 := by
          ext p; simp [hl]
        rw [h0_eq]; exact aestronglyMeasurable_const
    · filter_upwards [hae_pos] with p hp
      refine (hF_tendsto_pt p hp.1 hp.2).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with l hl
      simp [show 0 < l from hl]
  have hG_int : Integrable G μ := by
    refine hInt_dom.mono' hG_meas ?_
    filter_upwards [hae_pos] with p hp
    refine le_of_tendsto (hF_tendsto_pt p hp.1 hp.2).norm ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with lam hlam
    exact hF_bound_pt lam hlam p hp.1 hp.2
  have hLim_eq : genFTLLimitWeakOperator B f φ x = (1 / 2 : ℝ) * ∫ p : ℝ × ℝ × ℝ, G p ∂μ := by
    rw [genFTLLimitWeakOperator_def]
    congr 1
    rw [MeasureTheory.integral_prod G hG_int]
    refine integral_congr_ae ?_
    filter_upwards [hG_int.prod_right_ae] with xStar hxStar
    exact (MeasureTheory.integral_prod (fun q : ℝ × ℝ ↦ G (xStar, q)) hxStar).symm
  rw [hLim_eq]
  refine hMain_tendsto.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one (inv_pos.mpr hC))] with lam hlam
  have hlam0 : 0 < lam := hlam.1
  have hlamC : lam * C ≤ 1 := by
    calc
      lam * C ≤ C⁻¹ * C := mul_le_mul_of_nonneg_right (le_trans hlam.2.le (min_le_right _ _)) hC.le
      _ = 1 := inv_mul_cancel₀ hC.ne'
  have hF_int : Integrable (F lam) μ := by
    refine hInt_dom.mono' (hF_meas lam hlam0) ?_
    filter_upwards [hae_pos] with p hp
    exact hF_bound_pt lam ⟨hlam0, lt_of_lt_of_le hlam.2 (min_le_left _ _)⟩ p hp.1 hp.2
  have hMain_eq :
      genFTLMainWeak B (Ψ lam) lam f φ x = (1 / 2 : ℝ) * ∫ p : ℝ × ℝ × ℝ, F lam p ∂μ := by
    rw [genFTLMainWeak_def, MeasureTheory.integral_prod (F lam) hF_int]
    have hprod : (∫ xStar : ℝ, ∫ q : ℝ × ℝ, F lam (xStar, q) ∂ν) =
        ∫ xStar : ℝ, ∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), F lam (xStar, sStar, s) := by
      refine integral_congr_ae ?_
      filter_upwards [hF_int.prod_right_ae] with xStar hxStar
      exact MeasureTheory.integral_prod (fun q : ℝ × ℝ ↦ F lam (xStar, q)) hxStar
    rw [hprod]
    have hpull :
        (∫ xStar : ℝ, ∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
          B (xStar - x) * (φ (genFTLDirectHeadway (Ψ lam) s sStar) - φ s) *
            f x s * f xStar sStar) =
        lam * ∫ xStar : ℝ, ∫ sStar in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), F lam (xStar, sStar, s) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun xStar ↦ ?_)
      dsimp only
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun sStar _ ↦ ?_
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      simp only [F]; field_simp [hlam0.ne']
    rw [hpull]; field_simp [hlam0.ne']
  have hCutoff_eq :
      genFTLCutoffWeakOperator B (Ψ lam) lam f φ x = genFTLMainWeak B (Ψ lam) lam f φ x := by
    rw [genFTLCutoffWeakOperator_def, genFTLMainWeak_def]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun xStar ↦ ?_)
    refine setIntegral_congr_fun measurableSet_Ioi fun sStar hsStar ↦ ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hnn := (genFTLDirectHeadway_nonneg hdef hbnd hlam0 hlamC hs.le hsStar.le).2
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hnn h)]; ring
  exact (hCutoff_eq.trans hMain_eq).symm

end Papers.arxiv_2206_00914
