module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Kopteva, Martin Stynes, "A
   Posteriori Error Analysis for Variable-Coefficient Multiterm Time-Fractional Subdiffusion
   Equations", arXiv:2202.13357, https://arxiv.org/abs/2202.13357, DOI:
   https://doi.org/10.1007/s10915-022-01936-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.LinearPMap
public import Papers.arxiv_2202_13357.ConstantCoeffIVP
public import Papers.arxiv_2202_13357.L1Scheme
public import Papers.arxiv_2202_13357.SpecialAlphaOneIVP
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Section 3: $L_2(\Omega)$ A Posteriori Error Estimates (Core Bounds, $\mathcal{R}_0$, and $D^{-1}$)

Formalizes the core $L_2(\Omega)$ a posteriori analysis of Section 3 (`\label{sec:L2apost}`) of
Kopteva and Stynes (`arXiv:2202.13357`, DOI `10.1007/s10915-022-01936-2`):

1. **Multiterm Cauchy–Schwarz fractional differential inequality** (`\ref{lem_aux}`):
   $\langle D_t^{\bar\alpha} r(t), r(t) \rangle \ge (D_t^{\bar\alpha} \|r(t)\|)\,\|r(t)\|$ for
   any `TimeBoundedLipOn` Hilbert-space path $r$ (generalizing the paper statement by not requiring
   $r(0) = 0$).
2. **Error differential inequality and barrier theorem** (`\eqref{e_eq}`, `\ref{the_L2}`, and
   weakened initial-limit barrier `the_L2_of_timeLimZeroLipOn` per L437), together with a joint
   non-vacuity witness on the 1D Dirichlet Laplacian `negLaplacian1D` on $(0, \pi)$.
3. **First barrier estimator $\mathcal{R}_0$** (`\ref{cor:L2boundEE0}`, `\eqref{R0bound}`):
   proved both in `ENNReal` (`⨆`, safely handling $\mathcal{R}_0(s) = 0$ and $\kappa = \infty$) and
   in `ℝ` (`sSup`, under strict positivity and boundedness).
4. **Conditional inverse-operator error bound** (`\ref{cor1_L2}`, `\eqref{L2_error}`), plus
   unconditional specializations for constant coefficients (`constCoeffZeroInitSoln`) and for
   $\alpha_1 = 1, q_1 > 0$ (`lem_special`).

## Main declarations

- `Papers.«arxiv-2202.13357».lem_aux`
- `Papers.«arxiv-2202.13357».norm_error_deriv_add_le_residual`
- `Papers.«arxiv-2202.13357».the_L2_of_timeLimZeroLipOn`, `Papers.«arxiv-2202.13357».the_L2`,
  `Papers.«arxiv-2202.13357».the_L2_exa4_joint_witness`
- `Papers.«arxiv-2202.13357».R0`, `Papers.«arxiv-2202.13357».EE0`,
  `Papers.«arxiv-2202.13357».cor_L2boundEE0_ennreal`,
  `Papers.«arxiv-2202.13357».cor_L2boundEE0`
- `Papers.«arxiv-2202.13357».cor1_L2`, `Papers.«arxiv-2202.13357».cor1_L2_constCoeff`,
  `Papers.«arxiv-2202.13357».cor1_L2_of_alpha_one`

## Source correspondence

* `MultitermL1_apostR3.tex` (`arXiv:2202.13357v2`, `L411–475`, `561–573`):
  Lemma 3.1 (`lem_aux`), Eq. (3.2) (`norm_error_deriv_add_le_residual`), Theorem 3.2
  and `L454` (`the_L2`, `the_L2_of_timeLimZeroLipOn`), Corollary 3.3 (`R0`, `EE0`,
  `cor_L2boundEE0_ennreal`, `cor_L2boundEE0`), and Corollary 3.5 (`cor1_L2`).
-/

public section

namespace Papers.arxiv_2202_13357

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

section HilbertCauchySchwarz

private lemma hasDerivWithinAt_norm_Iic {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {r : ℝ → H} {d : H} {t : ℝ}
    (h : HasDerivWithinAt r d (Iic t) t) :
    ∃ dNorm : ℝ, HasDerivWithinAt (fun s ↦ ‖r s‖) dNorm (Iic t) t ∧
      (r t ≠ 0 → dNorm = ⟪d, r t⟫_ℝ / ‖r t‖) ∧ (r t = 0 → dNorm = -‖d‖) := by
  by_cases hrt : r t = 0
  · refine ⟨-‖d‖, ?_, fun hne ↦ absurd hrt hne, fun _ ↦ rfl⟩
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hlim : Tendsto (fun s ↦ -‖slope r t s‖) (𝓝[Iic t \ {t}] t) (𝓝 (-‖d‖)) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp h).norm.neg
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hst : s < t := lt_of_le_of_ne hs.1 hs.2
    rw [slope_def_field, slope_def_module, hrt, norm_zero, sub_zero, sub_zero, norm_smul,
      Real.norm_eq_abs, abs_inv, abs_of_neg (sub_neg.mpr hst), inv_neg]
    ring
  · refine ⟨⟪d, r t⟫_ℝ / ‖r t‖, ?_, fun _ ↦ rfl, fun h0 ↦ absurd h0 hrt⟩
    have hsq : HasDerivWithinAt (fun s ↦ ‖r s‖ ^ 2) (2 * ⟪d, r t⟫_ℝ) (Iic t) t := by
      have h1 : HasDerivWithinAt (fun s ↦ ⟪r s, r s⟫_ℝ) (⟪r t, d⟫_ℝ + ⟪d, r t⟫_ℝ) (Iic t) t :=
        HasDerivWithinAt.inner ℝ h h
      simp_rw [real_inner_self_eq_norm_sq] at h1
      exact h1.congr_deriv (by rw [real_inner_comm (r t) d, two_mul])
    have hnorm_pos : 0 < ‖r t‖ := norm_pos_iff.mpr hrt
    have hrt_sq_pos : 0 < ‖r t‖ ^ 2 := pow_pos hnorm_pos 2
    have hcomp := ((Real.hasDerivAt_sqrt hrt_sq_pos.ne').hasDerivWithinAt.comp t hsq
      (mapsTo_univ _ _)).congr (fun s _ ↦ (Real.sqrt_sq (norm_nonneg (r s))).symm)
      (Real.sqrt_sq hnorm_pos.le).symm
    refine hcomp.congr_deriv ?_
    rw [Real.sqrt_sq hnorm_pos.le]
    field_simp [hnorm_pos.ne']

/-- **Hilbert-space Cauchy–Schwarz inequality for `multitermCaputoDeriv`** (`\ref{lem_aux}`):
for $0 < \alpha_\ell < \dots < \alpha_1 \le 1$, $q_i \ge 0$ on $(0, T]$, and any
`TimeBoundedLipOn T (α 0) r` path into a real Hilbert space $H$,
$$\left\langle D_t^{\bar\alpha} r(t), r(t) \right\rangle \ge
\left(D_t^{\bar\alpha} \|r\|(t)\right) \|r(t)\| \quad \text{for } t \in (0, T].$$ -/
theorem lem_aux {n : ℕ} {T : ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1)
    {q : Fin (n + 1) → ℝ → ℝ} (hq_nn : ∀ i, ∀ t ∈ Ioc 0 T, 0 ≤ q i t)
    {r : ℝ → H} (hr : TimeBoundedLipOn T (α 0) r) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    multitermCaputoDeriv α q (fun s ↦ ‖r s‖) t * ‖r t‖ ≤
      ⟪multitermCaputoDeriv α q r t, r t⟫_ℝ := by
  rw [multitermCaputoDeriv_apply, multitermCaputoDeriv_apply, Finset.sum_mul, sum_inner]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [smul_eq_mul, real_inner_smul_left, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hq_nn i t ht)
  by_cases h1 : α i = 1
  · rw [h1, timeFracDeriv_one, timeFracDeriv_one]
    have hα0 : α 0 = 1 := le_antisymm hα_le (h1 ▸ hα_anti.antitone (Fin.zero_le i))
    obtain ⟨r', _, hd⟩ := (hα0 ▸ hr : TimeBoundedLipOn T 1 r).exists_hasDerivWithinAt_Iic
    obtain ⟨dNorm, hdn, hne, _⟩ := hasDerivWithinAt_norm_Iic (hd t ht).1
    rw [(hd t ht).2, hdn.derivWithin (uniqueDiffWithinAt_Iic t)]
    by_cases hrt : r t = 0
    · simp [hrt]
    · rw [hne hrt, div_mul_cancel₀ _ (norm_pos_iff.mpr hrt).ne']
  · have hlt : α i < 1 := lt_of_le_of_ne ((hα_anti.antitone (Fin.zero_le i)).trans hα_le) h1
    rw [timeFracDeriv_of_ne_one h1, timeFracDeriv_of_ne_one h1]
    exact marchaudCaputoZeroDeriv_norm_mul_norm_le_inner (hα_pos i) hlt ht.1
      (hr.marchaudCaputoZeroIntegrable (hα_pos i) hlt ht)

end HilbertCauchySchwarz

section L2CoreAndBarrier

private lemma norm_error_differentiableWithinAt_and_marchaud {n : ℕ} {T : ℝ}
    {α : Fin (n + 1) → ℝ} (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {e : ℝ → H} (he : TimeBoundedLipOn T (α 0) e) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    (∀ i, α i = 1 → DifferentiableWithinAt ℝ (fun s ↦ ‖e s‖) (Iic t) t) ∧
      (∀ i, α i ≠ 1 → MarchaudCaputoZeroIntegrable (α i) (fun s ↦ ‖e s‖) t) := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ (he.marchaudCaputoZeroIntegrable (hα_pos i)
    (lt_of_le_of_ne ((hα_anti.antitone (Fin.zero_le i)).trans hα_le) hi) ht).norm⟩
  have hα0 : α 0 = 1 := le_antisymm hα_le (hi ▸ hα_anti.antitone (Fin.zero_le i))
  obtain ⟨e', _, hd⟩ := (hα0 ▸ he : TimeBoundedLipOn T 1 e).exists_hasDerivWithinAt_Iic
  exact (hasDerivWithinAt_norm_Iic (hd t ht).1).choose_spec.1.differentiableWithinAt

private lemma timeFracDeriv_norm_nonpos_of_eq_zero {n : ℕ} {T : ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {α : Fin (n + 1) → ℝ} (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1)
    {e : ℝ → H} (he : TimeBoundedLipOn T (α 0) e) {t : ℝ} (ht : t ∈ Ioc 0 T)
    (het0 : e t = 0) (i : Fin (n + 1)) :
    timeFracDeriv (α i) (fun s ↦ ‖e s‖) t ≤ 0 := by
  by_cases h1 : α i = 1
  · rw [h1, timeFracDeriv_one]
    have hα0 : α 0 = 1 := le_antisymm hα_le (h1 ▸ hα_anti.antitone (Fin.zero_le i))
    obtain ⟨e', _, hd⟩ := (hα0 ▸ he : TimeBoundedLipOn T 1 e).exists_hasDerivWithinAt_Iic
    obtain ⟨dNorm, hdn, _, h0⟩ := hasDerivWithinAt_norm_Iic (hd t ht).1
    rw [hdn.derivWithin (uniqueDiffWithinAt_Iic t), h0 het0]
    exact neg_nonpos.mpr (norm_nonneg _)
  · have hlt : α i < 1 := lt_of_le_of_ne ((hα_anti.antitone (Fin.zero_le i)).trans hα_le) h1
    rw [timeFracDeriv_of_ne_one h1, marchaudCaputoZeroDeriv_def, smul_eq_mul]
    have hG : 0 < Real.Gamma (1 - α i) := Real.Gamma_pos_of_pos (sub_pos.mpr hlt)
    refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hG.le) (add_nonpos ?_ ?_)
    · rw [het0, norm_zero, zero_sub, smul_eq_mul, mul_neg]
      exact neg_nonpos.mpr (mul_nonneg (Real.rpow_nonneg ht.1.le _) (norm_nonneg _))
    · refine setIntegral_nonpos measurableSet_Ioo fun s hs ↦ ?_
      rw [het0, norm_zero, zero_sub, smul_eq_mul, mul_neg]
      exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (hα_pos i).le
        (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)) (norm_nonneg _))

/-- **A posteriori error differential inequality** (`\eqref{e_eq}`): under coercivity
$\langle \mathcal{L} r, r \rangle \ge \lambda \|r\|_{L_2}^2$ on $D(\mathcal{L}) \subseteq
W_0^{1,2}(\Omega)$, the error $e = u_h - u$ satisfies
$$(D_t^{\bar\alpha} + \lambda)\|e(\cdot, t)\|_{L_2(\Omega)} \le \|R_h(\cdot, t)\|_{L_2(\Omega)}$$
for all $t \in (0, T]$. -/
theorem norm_error_deriv_add_le_residual {n d : ℕ} {T : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1)
    {q : Fin (n + 1) → ℝ → ℝ} (hq_nn : ∀ i, ∀ t ∈ Ioc 0 T, 0 ≤ q i t)
    (L : TauCeti.W1p0 volume Ω 2 →ₗ.[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {lam : ℝ} (hL_coercive : ∀ r : L.domain,
      lam * ‖TauCeti.W1p0.valueL r.1‖ ^ 2 ≤ ⟪L r, TauCeti.W1p0.valueL r.1⟫_ℝ)
    {u uh f : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hu : TimeContLipOn T (α 0) u) (huh : TimeContLipOn T (α 0) uh)
    (uDom uhDom : ∀ t ∈ Ioc 0 T, L.domain)
    (hu_eq : ∀ (t : ℝ) (ht : t ∈ Ioc 0 T), TauCeti.W1p0.valueL (uDom t ht).1 = u t)
    (huh_eq : ∀ (t : ℝ) (ht : t ∈ Ioc 0 T), TauCeti.W1p0.valueL (uhDom t ht).1 = uh t)
    (hpde : ∀ (t : ℝ) (ht : t ∈ Ioc 0 T), multitermCaputoDeriv α q u t + L (uDom t ht) = f t)
    {t : ℝ} (ht : t ∈ Ioc 0 T) :
    multitermCaputoDeriv α q (fun s ↦ ‖(uh - u) s‖) t + lam * ‖(uh - u) t‖ ≤
      ‖pdeResidual α q uh (fun s ↦ if hs : s ∈ Ioc 0 T then L (uhDom s hs) else 0) f t‖ := by
  have hT : 0 < T := ht.1.trans_le ht.2
  have he_lip : TimeContLipOn T (α 0) (uh - u) := huh.sub hu
  have he_bdd : TimeBoundedLipOn T (α 0) (uh - u) := he_lip.toTimeBoundedLipOn hT
  by_cases het0 : (uh - u) t = 0
  · rw [het0, norm_zero, mul_zero, add_zero]
    refine (Finset.sum_nonpos fun i _ ↦ ?_).trans (norm_nonneg _)
    simp only [smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (hq_nn i t ht)
      (timeFracDeriv_norm_nonpos_of_eq_zero hα_anti hα_pos hα_le he_bdd ht het0 i)
  · have hnorm_pos : 0 < ‖(uh - u) t‖ := norm_pos_iff.mpr het0
    have hR : multitermCaputoDeriv α q (uh - u) t + L (uhDom t ht - uDom t ht) =
        pdeResidual α q uh (fun s ↦ if hs : s ∈ Ioc 0 T then L (uhDom s hs) else 0) f t := by
      have hm := (huh.toTimeBoundedLipOn hT).multitermCaputoDeriv_sub hα_anti hα_pos hα_le q
        (hu.toTimeBoundedLipOn hT) ht
      have hLsub : L (uhDom t ht - uDom t ht) = L (uhDom t ht) - L (uDom t ht) := L.map_sub _ _
      have hif : (if hs : t ∈ Ioc 0 T then L (uhDom t hs) else 0) = L (uhDom t ht) :=
        dite_eq_left_of_eq_true (eq_true ht)
      have h1 : multitermCaputoDeriv α q (uh - u) t + L (uhDom t ht - uDom t ht) =
          (multitermCaputoDeriv α q uh t - multitermCaputoDeriv α q u t) +
            (L (uhDom t ht) - L (uDom t ht)) :=
        congrArg₂ (· + ·) hm hLsub
      have h2 : (multitermCaputoDeriv α q uh t - multitermCaputoDeriv α q u t) +
            (L (uhDom t ht) - L (uDom t ht)) =
          multitermCaputoDeriv α q uh t + L (uhDom t ht) -
            (multitermCaputoDeriv α q u t + L (uDom t ht)) := by abel
      have h3 := congrArg (multitermCaputoDeriv α q uh t + L (uhDom t ht) - ·) (hpde t ht)
      have h4 := (pdeResidual_apply α q uh
          (fun s ↦ if hs : s ∈ Ioc 0 T then L (uhDom s hs) else 0) f t).trans
        (congrArg (fun x ↦ multitermCaputoDeriv α q uh t + x - f t) hif)
      exact (h1.trans (h2.trans h3)).trans h4.symm
    have heDom_val : TauCeti.W1p0.valueL (uhDom t ht - uDom t ht).1 = (uh - u) t :=
      (congrArg TauCeti.W1p0.valueL
          (Submodule.coe_sub L.domain (uhDom t ht) (uDom t ht))).trans <|
        (TauCeti.W1p0.valueL.map_sub (uhDom t ht).1 (uDom t ht).1).trans <|
          (congrArg₂ (· - ·) (huh_eq t ht) (hu_eq t ht)).trans (Pi.sub_apply uh u t).symm
    have hcs := lem_aux hα_anti hα_pos hα_le hq_nn he_bdd ht
    have hcoer0 := hL_coercive (uhDom t ht - uDom t ht)
    have hcoer : lam * (‖(uh - u) t‖ * ‖(uh - u) t‖) ≤
        ⟪L (uhDom t ht - uDom t ht), (uh - u) t⟫_ℝ := by
      have hn : ‖TauCeti.W1p0.valueL (uhDom t ht - uDom t ht).1‖ = ‖(uh - u) t‖ :=
        congrArg norm heDom_val
      have hl : lam * ‖TauCeti.W1p0.valueL (uhDom t ht - uDom t ht).1‖ ^ 2 =
          lam * (‖(uh - u) t‖ * ‖(uh - u) t‖) :=
        congrArg (fun z : ℝ ↦ lam * z) ((congrArg (· ^ 2) hn).trans (sq ‖(uh - u) t‖))
      have hr : ⟪L (uhDom t ht - uDom t ht), TauCeti.W1p0.valueL (uhDom t ht - uDom t ht).1⟫_ℝ =
          ⟪L (uhDom t ht - uDom t ht), (uh - u) t⟫_ℝ :=
        congrArg (⟪L (uhDom t ht - uDom t ht), ·⟫_ℝ) heDom_val
      exact (congrArg₂ (· ≤ ·) hl hr).mp hcoer0
    have hinner : ⟪multitermCaputoDeriv α q (uh - u) t, (uh - u) t⟫_ℝ +
        ⟪L (uhDom t ht - uDom t ht), (uh - u) t⟫_ℝ ≤
        ‖pdeResidual α q uh (fun s ↦ if hs : s ∈ Ioc 0 T then L (uhDom s hs) else 0) f t‖ *
          ‖(uh - u) t‖ := by
      have hi1 : ⟪multitermCaputoDeriv α q (uh - u) t, (uh - u) t⟫_ℝ +
          ⟪L (uhDom t ht - uDom t ht), (uh - u) t⟫_ℝ =
          ⟪multitermCaputoDeriv α q (uh - u) t + L (uhDom t ht - uDom t ht), (uh - u) t⟫_ℝ :=
        (inner_add_left _ _ _).symm
      have hi2 : ⟪multitermCaputoDeriv α q (uh - u) t + L (uhDom t ht - uDom t ht),
          (uh - u) t⟫_ℝ =
          ⟪pdeResidual α q uh (fun s ↦ if hs : s ∈ Ioc 0 T then L (uhDom s hs) else 0) f t,
            (uh - u) t⟫_ℝ :=
        congrArg (⟪·, (uh - u) t⟫_ℝ) hR
      exact (hi1.trans hi2).le.trans (real_inner_le_norm _ _)
    have hmul : (multitermCaputoDeriv α q (fun s ↦ ‖(uh - u) s‖) t + lam * ‖(uh - u) t‖) *
        ‖(uh - u) t‖ ≤
        ‖pdeResidual α q uh (fun s ↦ if hs : s ∈ Ioc 0 T then L (uhDom s hs) else 0) f t‖ *
          ‖(uh - u) t‖ := by
      nlinarith
    exact le_of_mul_le_mul_right hmul hnorm_pos

/-- **$L_2(\Omega)$ a posteriori error theorem with discontinuous-at-$0$ barrier** (Remark L437
and `\ref{the_L2}`): replacing $\mathcal{E} \in C[0, T]$ by `TimeLimZeroLipOn T (α 0) EE` with
$\lim_{t \to 0^+} \mathcal{E}(t) \ge 0$ and $\mathcal{E}(0) \ge 0$ still yields
$\|(u_h - u)(\cdot, t)\|_{L_2(\Omega)} \le \mathcal{E}(t)$ for all $t \in [0, T]$. -/
theorem the_L2_of_timeLimZeroLipOn {n d : ℕ} {T : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1)
    {q : Fin (n + 1) → ℝ → ℝ} (hq_nn : ∀ i, ∀ t ∈ Ioc 0 T, 0 ≤ q i t)
    (hq_sum : ∀ t ∈ Ioc 0 T, 0 < ∑ i, q i t)
    (L : TauCeti.W1p0 volume Ω 2 →ₗ.[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {lam : ℝ} (hlam : 0 ≤ lam) (hL_coercive : ∀ r : L.domain,
      lam * ‖TauCeti.W1p0.valueL r.1‖ ^ 2 ≤ ⟪L r, TauCeti.W1p0.valueL r.1⟫_ℝ)
    {u uh f : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hu : TimeContLipOn T (α 0) u) (huh : TimeContLipOn T (α 0) uh) (hinit : uh 0 = u 0)
    (uDom uhDom : ∀ t ∈ Ioc 0 T, L.domain)
    (hu_eq : ∀ (t : ℝ) (ht : t ∈ Ioc 0 T), TauCeti.W1p0.valueL (uDom t ht).1 = u t)
    (huh_eq : ∀ (t : ℝ) (ht : t ∈ Ioc 0 T), TauCeti.W1p0.valueL (uhDom t ht).1 = uh t)
    (hpde : ∀ (t : ℝ) (ht : t ∈ Ioc 0 T), multitermCaputoDeriv α q u t + L (uDom t ht) = f t)
    {EE : ℝ → ℝ} (hEE : TimeLimZeroLipOn T (α 0) EE) (hEE0 : 0 ≤ EE 0)
    (hEE_lim : ∃ L_EE ≥ 0, Tendsto EE (𝓝[>] 0) (𝓝 L_EE))
    (hres : ∀ t ∈ Ioc 0 T,
      ‖pdeResidual α q uh (fun s ↦ if hs : s ∈ Ioc 0 T then L (uhDom s hs) else 0) f t‖ ≤
        multitermCaputoDeriv α q EE t + lam * EE t) :
    ∀ t ∈ Icc 0 T, ‖(uh - u) t‖ ≤ EE t := fun t ht ↦ by
  rcases ht.1.eq_or_lt with rfl | ht0
  · simp [hinit, hEE0]
  · have hT : 0 < T := ht0.trans_le ht.2
    have he_reg : TimeContLipOn T (α 0) (uh - u) := huh.sub hu
    have he_bdd : TimeBoundedLipOn T (α 0) (uh - u) := he_reg.toTimeBoundedLipOn hT
    have he0 : ‖(uh - u) 0‖ = 0 := by simp [hinit]
    have he_cont0 : Tendsto (fun s ↦ ‖(uh - u) s‖) (𝓝[>] 0) (𝓝 0) := by
      have hc0 := (timeContLipOn_iff.mp he_reg).1.norm 0 ⟨le_rfl, hT.le⟩
      rw [ContinuousWithinAt, he0] at hc0
      exact hc0.mono_left (nhdsWithin_le_iff.mpr
        (mem_of_superset (Ioc_mem_nhdsGT hT) Ioc_subset_Icc_self))
    obtain ⟨L_EE, hL_EE_nn, hL_EE⟩ := hEE_lim
    let w : ℝ → ℝ := fun s ↦ EE s - ‖(uh - u) s‖
    have hw_lip : ∀ ε r, 0 < ε → ε < r → r ≤ T →
        ∃ K : ℝ≥0, LipschitzOnWith K w (Icc ε r) := fun ε r hε hεr hrT ↦ by
      obtain ⟨K₁, hK₁⟩ := (timeLimZeroLipOn_iff.mp hEE).2.1 ε r hε hεr hrT
      obtain ⟨K₂, hK₂⟩ := (timeContLipOn_iff.mp he_reg).2.1 ε r hε hεr hrT
      have hK₂_norm : LipschitzOnWith K₂ (fun s ↦ ‖(uh - u) s‖) (Icc ε r) := fun x hx y hy ↦ by
        rw [edist_dist, Real.dist_eq, ← Real.norm_eq_abs]
        calc ENNReal.ofReal ‖‖(uh - u) x‖ - ‖(uh - u) y‖‖
            ≤ ENNReal.ofReal ‖(uh - u) x - (uh - u) y‖ :=
              ENNReal.ofReal_le_ofReal (abs_norm_sub_norm_le _ _)
          _ = edist ((uh - u) x) ((uh - u) y) := by rw [edist_dist, dist_eq_norm]
          _ ≤ (K₂ : ℝ≥0∞) * edist x y := hK₂ hx hy
      exact ⟨K₁ + K₂, hK₁.add hK₂_norm.neg⟩
    have hw_diff : ∀ s ∈ Ioc 0 T, α 0 = 1 → w s < 0 →
        ∃ d₀, HasDerivWithinAt w d₀ (Iic s) s := fun s hs hα1 _ ↦ by
      obtain ⟨EE', hEE'⟩ := (timeLimZeroLipOn_iff.mp hEE).2.2 hα1
      obtain ⟨hd_EE, _⟩ := hasDerivWithinAt_Iic_of_hasLeftContWeakDerivOn
        (timeLimZeroLipOn_iff.mp hEE).2.1 hEE' hs
      obtain ⟨e', _, hd_e⟩ :=
        (hα1 ▸ he_bdd : TimeBoundedLipOn T 1 (uh - u)).exists_hasDerivWithinAt_Iic
      obtain ⟨dN, hd_N, _⟩ := hasDerivWithinAt_norm_Iic (hd_e s hs).1
      exact ⟨EE' s - dN, hd_EE.sub hd_N⟩
    have hw_ineq : ∀ s ∈ Ioc 0 T, 0 ≤ multitermCaputoDeriv α q w s + lam * w s := fun s hs ↦ by
      have hdm_EE : (∀ i, α i = 1 → DifferentiableWithinAt ℝ EE (Iic s) s) ∧
          (∀ i, α i ≠ 1 → MarchaudCaputoZeroIntegrable (α i) EE s) := by
        refine ⟨fun i hi ↦ ?_, fun i hi ↦ hEE.marchaudCaputoZeroIntegrable hT (hα_pos i)
          (lt_of_le_of_ne ((hα_anti.antitone (Fin.zero_le i)).trans hα_le) hi) hs⟩
        have hα0 : α 0 = 1 := le_antisymm hα_le (hi ▸ hα_anti.antitone (Fin.zero_le i))
        obtain ⟨EE', hEE'⟩ := (timeLimZeroLipOn_iff.mp hEE).2.2 hα0
        exact (hasDerivWithinAt_Iic_of_hasLeftContWeakDerivOn
          (timeLimZeroLipOn_iff.mp hEE).2.1 hEE' hs).1.differentiableWithinAt
      have hdm_e := norm_error_differentiableWithinAt_and_marchaud hα_anti hα_pos hα_le he_bdd hs
      have hsub := multitermCaputoDeriv_sub q hdm_EE.1 hdm_e.1 hdm_EE.2 hdm_e.2
      have hnorm_le := norm_error_deriv_add_le_residual hα_anti hα_pos hα_le hq_nn L hL_coercive
        hu huh uDom uhDom hu_eq huh_eq hpde hs
      have hres_s := hres s hs
      rw [show w = EE - fun r ↦ ‖(uh - u) r‖ from rfl, hsub, Pi.sub_apply]
      linarith
    have hw_nn := comparison_of_tilted_min hα_anti hα_pos hα_le hq_nn hq_sum hlam
      (by dsimp only [w]; linarith [he0, hEE0])
      ⟨L_EE, hL_EE_nn, by simpa [w] using hL_EE.sub he_cont0⟩
      hw_lip hw_diff hw_ineq t ⟨ht0, ht.2⟩
    dsimp only [w] at hw_nn
    linarith

/-- **$L_2(\Omega)$ a posteriori error theorem** (`\ref{the_L2}`): if $\langle \mathcal{L} r, r
\rangle \ge \lambda \|r\|_{L_2}^2$ on $D(\mathcal{L}) \subseteq W_0^{1,2}(\Omega)$ and a
nonnegative barrier $\mathcal{E} \in C[0, T] \cap W^{1, \infty}(\varepsilon, t)$ satisfies
$\|R_h(\cdot, t)\|_{L_2} \le (D_t^{\bar\alpha} + \lambda)\mathcal{E}(t)$ on $(0, T]$, then
$\|(u_h - u)(\cdot, t)\|_{L_2} \le \mathcal{E}(t)$ for all $t \in [0, T]$. -/
theorem the_L2 {n d : ℕ} {T : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1)
    {q : Fin (n + 1) → ℝ → ℝ} (hq_nn : ∀ i, ∀ t ∈ Ioc 0 T, 0 ≤ q i t)
    (hq_sum : ∀ t ∈ Ioc 0 T, 0 < ∑ i, q i t)
    (L : TauCeti.W1p0 volume Ω 2 →ₗ.[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {lam : ℝ} (hlam : 0 ≤ lam) (hL_coercive : ∀ r : L.domain,
      lam * ‖TauCeti.W1p0.valueL r.1‖ ^ 2 ≤ ⟪L r, TauCeti.W1p0.valueL r.1⟫_ℝ)
    {u uh f : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hu : TimeContLipOn T (α 0) u) (huh : TimeContLipOn T (α 0) uh) (hinit : uh 0 = u 0)
    (uDom uhDom : ∀ t ∈ Ioc 0 T, L.domain)
    (hu_eq : ∀ (t : ℝ) (ht : t ∈ Ioc 0 T), TauCeti.W1p0.valueL (uDom t ht).1 = u t)
    (huh_eq : ∀ (t : ℝ) (ht : t ∈ Ioc 0 T), TauCeti.W1p0.valueL (uhDom t ht).1 = uh t)
    (hpde : ∀ (t : ℝ) (ht : t ∈ Ioc 0 T), multitermCaputoDeriv α q u t + L (uDom t ht) = f t)
    {EE : ℝ → ℝ} (hEE : TimeContLipOn T (α 0) EE) (hEE_nn : ∀ t ∈ Icc 0 T, 0 ≤ EE t)
    (hres : ∀ t ∈ Ioc 0 T,
      ‖pdeResidual α q uh (fun s ↦ if hs : s ∈ Ioc 0 T then L (uhDom s hs) else 0) f t‖ ≤
        multitermCaputoDeriv α q EE t + lam * EE t) :
    ∀ t ∈ Icc 0 T, ‖(uh - u) t‖ ≤ EE t := fun t ht ↦ by
  rcases ht.1.eq_or_lt with rfl | ht0
  · simp [hinit, hEE_nn 0 ht]
  · have hT : 0 < T := ht0.trans_le ht.2
    have hc := (timeContLipOn_iff.mp hEE).1 0 ⟨le_rfl, hT.le⟩
    exact the_L2_of_timeLimZeroLipOn hα_anti hα_pos hα_le hq_nn hq_sum L hlam hL_coercive
      hu huh hinit uDom uhDom hu_eq huh_eq hpde (hEE.toTimeLimZeroLipOn hT)
      (hEE_nn 0 ⟨le_rfl, hT.le⟩) ⟨EE 0, hEE_nn 0 ⟨le_rfl, hT.le⟩, hc.mono_left
        (nhdsWithin_le_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT hT) Ioc_subset_Icc_self))⟩
      hres t ht

private lemma timeFracDeriv_fun_smul_const {α t : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → ℝ} (v : E)
    (hf_diff : α = 1 → DifferentiableWithinAt ℝ f (Iic t) t)
    (hf_int : α ≠ 1 → MarchaudCaputoZeroIntegrable α f t) :
    timeFracDeriv α (fun s ↦ f s • v) t = timeFracDeriv α f t • v := by
  by_cases h1 : α = 1
  · subst h1
    rw [timeFracDeriv_one, timeFracDeriv_one,
      ((hf_diff rfl).hasDerivWithinAt.smul_const v).derivWithin (uniqueDiffWithinAt_Iic t)]
  · rw [timeFracDeriv_of_ne_one h1, timeFracDeriv_of_ne_one h1,
      marchaudCaputoZeroDeriv_def, marchaudCaputoZeroDeriv_def]
    have hL : (∫ s in Ioo 0 t, (α * (t - s) ^ (-α - 1)) • (f t • v - f s • v)) =
        (∫ s in Ioo 0 t, (α * (t - s) ^ (-α - 1)) * (f t - f s)) • v := by
      simp_rw [← sub_smul, smul_smul]
      exact integral_smul_const _ v
    rw [hL, ← sub_smul, smul_smul, ← add_smul, smul_smul]
    simp only [smul_eq_mul]

/-- **Joint non-vacuity witness for `the_L2` on `negLaplacian1D`**: with $\Omega = (0, \pi)$,
$\mathcal{L} = -\frac{d^2}{dx^2}$, $\lambda = 1/\pi^2$, $\alpha = (1, 1/2)$, $q = (1, 1)$,
$u \equiv 0$, $u_h(t) = t v$ for a nonzero $v \in D(\mathcal{L})$, and a linear barrier
$\mathcal{E}(t) = C t$, all hypotheses of `the_L2` hold jointly with $u_h(1) - u(1) \ne 0$. -/
theorem the_L2_exa4_joint_witness :
    let α : Fin 2 → ℝ := ![1, 1 / 2]
    let q : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, fun _ ↦ 1]
    let lam : ℝ := 1 / Real.pi ^ 2
    ∃ (u uh f : ℝ → Lp ℝ 2 (volume.restrict (exa4Domain : Set (EuclideanSpace ℝ (Fin 1)))))
      (uDom uhDom : ∀ t ∈ Ioc (0 : ℝ) 1, negLaplacian1D.domain) (EE : ℝ → ℝ),
      StrictAnti α ∧ (∀ i, 0 < α i) ∧ α 0 ≤ 1 ∧ (∀ i, ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ q i t) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, 0 < ∑ i, q i t) ∧ 0 ≤ lam ∧
      (∀ r : negLaplacian1D.domain,
        lam * ‖TauCeti.W1p0.valueL r.1‖ ^ 2 ≤ ⟪negLaplacian1D r, TauCeti.W1p0.valueL r.1⟫_ℝ) ∧
      TimeContLipOn 1 (α 0) u ∧ TimeContLipOn 1 (α 0) uh ∧ uh 0 = u 0 ∧
      (∀ (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1), TauCeti.W1p0.valueL (uDom t ht).1 = u t) ∧
      (∀ (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1), TauCeti.W1p0.valueL (uhDom t ht).1 = uh t) ∧
      (∀ (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1),
        multitermCaputoDeriv α q u t + negLaplacian1D (uDom t ht) = f t) ∧
      TimeContLipOn 1 (α 0) EE ∧ (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ EE t) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1,
        ‖pdeResidual α q uh (fun s ↦ if hs : s ∈ Ioc (0 : ℝ) 1 then negLaplacian1D (uhDom s hs)
          else 0) f t‖ ≤ multitermCaputoDeriv α q EE t + lam * EE t) ∧
      uh 1 - u 1 ≠ 0 := by
  intro α q lam
  let r₀ := negLaplacian1D_domain_nontrivial.choose
  have hr₀_ne : TauCeti.W1p0.valueL r₀.1 ≠ 0 := negLaplacian1D_domain_nontrivial.choose_spec
  let v := TauCeti.W1p0.valueL r₀.1
  let uh : ℝ → Lp ℝ 2 (volume.restrict (exa4Domain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    fun t ↦ t • v
  let uhDom : ∀ t ∈ Ioc (0 : ℝ) 1, negLaplacian1D.domain := fun t _ ↦ t • r₀
  let C : ℝ := ‖v‖ + Real.Gamma 2 / Real.Gamma (3 / 2) * ‖v‖ + ‖negLaplacian1D r₀‖ + 1
  let EE : ℝ → ℝ := fun t ↦ C * t
  have hα_anti : StrictAnti α := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [α]
  have hα_pos : ∀ i, 0 < α i := fun i ↦ by fin_cases i <;> norm_num [α]
  have hq_nn : ∀ i, ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ q i t := fun i _ _ ↦ by
    fin_cases i <;> norm_num [q]
  have hq_sum : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < ∑ i, q i t := fun _ _ ↦ by
    simp [Fin.sum_univ_two, q]
  have hid_reg : TimeContLipOn 1 (α 0) id := by
    refine timeContLipOn_of_continuousOn_of_contDiffOn continuousOn_id
      (contDiff_id.contDiffOn (s := Ioc 0 1))
  have huh_reg : TimeContLipOn 1 (α 0) uh := by
    refine timeContLipOn_of_continuousOn_of_contDiffOn
      (continuousOn_id.smul continuousOn_const)
      ((contDiff_id.smul contDiff_const).contDiffOn (s := Ioc 0 1))
  have hEE_reg : TimeContLipOn 1 (α 0) EE := by
    refine timeContLipOn_of_continuousOn_of_contDiffOn
      (continuousOn_const.mul continuousOn_id)
      ((contDiff_const.mul contDiff_id).contDiffOn (s := Ioc 0 1))
  have hid_half : ∀ t ∈ Ioc (0 : ℝ) 1,
      timeFracDeriv (1 / 2) (id : ℝ → ℝ) t =
        Real.Gamma 2 / Real.Gamma (3 / 2) * t ^ (1 / 2 : ℝ) := fun t ht ↦ by
    have hc : timeFracDeriv (1 / 2) (id : ℝ → ℝ) t =
        timeFracDeriv (1 / 2) (fun s : ℝ ↦ (max s 0) ^ (1 : ℝ)) t :=
      timeFracDeriv_congr ht.1 (by simp) (by simp [ht.1.le]) fun s hs ↦ by simp [hs.1.le]
    rw [hc, timeFracDeriv_max_rpow (by norm_num) (by norm_num) (by norm_num) ht.1]
    norm_num
  have hid_one : ∀ t ∈ Ioc (0 : ℝ) 1, timeFracDeriv 1 (id : ℝ → ℝ) t = 1 := fun t _ ↦ by
    rw [timeFracDeriv_one,
      (hasDerivAt_id t).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic t)]
  refine ⟨0, uh, 0, fun _ _ ↦ 0, uhDom, EE, hα_anti, hα_pos, by norm_num [α], hq_nn, hq_sum,
    by positivity, negLaplacian1D_coercive, timeContLipOn_const 1 (α 0) 0, huh_reg,
    zero_smul ℝ v,
    fun _ _ ↦ (congrArg TauCeti.W1p0.valueL Submodule.coe_zero).trans TauCeti.W1p0.valueL.map_zero,
    fun t _ ↦ (congrArg TauCeti.W1p0.valueL
      (Submodule.coe_smul t r₀)).trans (TauCeti.W1p0.valueL.map_smul t r₀.1),
    fun t _ ↦ (congrArg₂ (· + ·) (multitermCaputoDeriv_zero α q t)
      negLaplacian1D.map_zero).trans (zero_add 0),
    hEE_reg, fun t ht ↦ mul_nonneg (by positivity) ht.1, fun t ht ↦ ?_,
    fun h ↦ hr₀_ne (((congrArg (· - 0) (one_smul ℝ v)).trans (sub_zero v)).symm.trans h)⟩
  have huh_deriv : multitermCaputoDeriv α q uh t =
      v + (Real.Gamma 2 / Real.Gamma (3 / 2) * t ^ (1 / 2 : ℝ)) • v := by
    rw [multitermCaputoDeriv_apply, Fin.sum_univ_two]
    simp only [α, q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_smul]
    have h1 := timeFracDeriv_fun_smul_const (α := 1) (f := id) (t := t) v
      (fun _ ↦ (differentiableAt_id).differentiableWithinAt) (fun h ↦ absurd rfl h)
    have h2 := timeFracDeriv_fun_smul_const (α := 1 / 2) (f := id) (t := t) v
      (fun h ↦ by norm_num at h)
      (fun _ ↦ hid_reg.marchaudCaputoZeroIntegrable one_pos (by norm_num) (by norm_num) ht)
    change timeFracDeriv 1 (fun s ↦ id s • v) t + timeFracDeriv (1 / 2) (fun s ↦ id s • v) t = _
    exact (congrArg₂ (· + ·) h1 h2).trans
      (congrArg₂ (· + ·) ((congrArg (· • v) (hid_one t ht)).trans (one_smul ℝ v))
        (congrArg (· • v) (hid_half t ht)))
  have hLu : negLaplacian1D (uhDom t ht) = t • negLaplacian1D r₀ :=
    negLaplacian1D.map_smul t r₀
  have hpde_eq : pdeResidual α q uh (fun s ↦ if hs : s ∈ Ioc (0 : ℝ) 1 then
      negLaplacian1D (uhDom s hs) else 0) 0 t =
      v + (Real.Gamma 2 / Real.Gamma (3 / 2) * t ^ (1 / 2 : ℝ)) • v +
        t • negLaplacian1D r₀ :=
    (pdeResidual_apply _ _ _ _ _ t).trans <|
      (congrArg (fun x ↦ multitermCaputoDeriv α q uh t + x - (0 : ℝ → _) t)
        (dite_eq_left_of_eq_true (eq_true ht))).trans <|
        (sub_zero _).trans (congrArg₂ (· + ·) huh_deriv hLu)
  have hres_le : ‖pdeResidual α q uh (fun s ↦ if hs : s ∈ Ioc (0 : ℝ) 1 then
      negLaplacian1D (uhDom s hs) else 0) 0 t‖ ≤ C := by
    have hG32 : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    have ht_sqrt : t ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one ht.1.le ht.2 (by norm_num)
    have h2 : ‖(Real.Gamma 2 / Real.Gamma (3 / 2) * t ^ (1 / 2 : ℝ)) • v‖ ≤
        Real.Gamma 2 / Real.Gamma (3 / 2) * ‖v‖ := by
      refine (norm_smul _ v).le.trans ?_
      rw [Real.norm_of_nonneg (mul_nonneg
        (div_nonneg (Real.Gamma_pos_of_pos zero_lt_two).le hG32.le)
        (Real.rpow_nonneg ht.1.le _))]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (div_nonneg (Real.Gamma_pos_of_pos zero_lt_two).le hG32.le)
          ht_sqrt) (norm_nonneg _)
    have h3 : ‖t • negLaplacian1D r₀‖ ≤ ‖negLaplacian1D r₀‖ := by
      refine (norm_smul t (negLaplacian1D r₀)).le.trans ?_
      rw [Real.norm_of_nonneg ht.1.le]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    calc ‖pdeResidual α q uh (fun s ↦ if hs : s ∈ Ioc (0 : ℝ) 1 then
          negLaplacian1D (uhDom s hs) else 0) 0 t‖
        = ‖v + (Real.Gamma 2 / Real.Gamma (3 / 2) * t ^ (1 / 2 : ℝ)) • v +
            t • negLaplacian1D r₀‖ := congrArg norm hpde_eq
      _ ≤ ‖v + (Real.Gamma 2 / Real.Gamma (3 / 2) * t ^ (1 / 2 : ℝ)) • v‖ +
            ‖t • negLaplacian1D r₀‖ := norm_add_le _ _
      _ ≤ ‖v‖ + ‖(Real.Gamma 2 / Real.Gamma (3 / 2) * t ^ (1 / 2 : ℝ)) • v‖ +
            ‖t • negLaplacian1D r₀‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ C := by dsimp only [C]; linarith
  have hEE_ge : C ≤ multitermCaputoDeriv α q EE t + lam * EE t := by
    have hEE_eq : EE = C • (id : ℝ → ℝ) := by ext s; simp [EE]
    rw [multitermCaputoDeriv_apply, Fin.sum_univ_two]
    simp only [α, q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul, one_mul, hEE_eq, timeFracDeriv_smul, hid_one t ht, hid_half t ht]
    have hG32 : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    have ht1 : 0 ≤ C * (Real.Gamma 2 / Real.Gamma (3 / 2) * t ^ (1 / 2 : ℝ)) :=
      mul_nonneg (by positivity) (mul_nonneg (div_nonneg (Real.Gamma_pos_of_pos zero_lt_two).le
        hG32.le) (Real.rpow_nonneg ht.1.le _))
    have ht2 : 0 ≤ lam * (C * t) := mul_nonneg (by positivity) (mul_nonneg (by positivity) ht.1.le)
    simp only [Pi.smul_apply, smul_eq_mul, id_eq] at ht2 ⊢
    linarith
  exact hres_le.trans hEE_ge

end L2CoreAndBarrier

section R0AndCor1

/-- First a posteriori estimator weight function `\eqref{R0bound}`:
$\mathcal{R}_0(t) := \lambda + \sum_{i : \alpha_i < 1} q_i(t)\, t^{-\alpha_i} /
\Gamma(1 - \alpha_i)$. -/
noncomputable def R0 {m : ℕ} (α : Fin m → ℝ) (q : Fin m → ℝ → ℝ) (lam t : ℝ) : ℝ :=
  lam + ∑ i : Fin m, if α i = 1 then 0 else q i t * t ^ (-α i) / Real.Gamma (1 - α i)

lemma R0_def {m : ℕ} (α : Fin m → ℝ) (q : Fin m → ℝ → ℝ) (lam : ℝ) :
    R0 α q lam = fun t ↦
      lam + ∑ i : Fin m, if α i = 1 then 0 else q i t * t ^ (-α i) / Real.Gamma (1 - α i) := by
  unfold R0; rfl

@[simp, grind =] theorem R0_apply {m : ℕ} (α : Fin m → ℝ) (q : Fin m → ℝ → ℝ) (lam t : ℝ) :
    R0 α q lam t =
      lam + ∑ i : Fin m, if α i = 1 then 0 else q i t * t ^ (-α i) / Real.Gamma (1 - α i) := by
  unfold R0; rfl

/-- When $\alpha_1 < 1$, `R0` sums over all $i \in \{1, \dots, \ell\}$. -/
theorem R0_of_lt_one {n : ℕ} {α : Fin (n + 1) → ℝ} (hα_anti : StrictAnti α) (hα0 : α 0 < 1)
    (q : Fin (n + 1) → ℝ → ℝ) (lam t : ℝ) :
    R0 α q lam t = lam + ∑ i : Fin (n + 1), q i t * t ^ (-α i) / Real.Gamma (1 - α i) := by
  rw [R0_apply]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h ((hα_anti.antitone (Fin.zero_le i)).trans_lt hα0).ne]

/-- When $\alpha_1 = 1$, `R0` skips $i = 1$ and sums over $i = 2, \dots, \ell$. -/
theorem R0_of_eq_one {n : ℕ} {α : Fin (n + 1) → ℝ} (hα_anti : StrictAnti α) (hα0 : α 0 = 1)
    (q : Fin (n + 1) → ℝ → ℝ) (lam t : ℝ) :
    R0 α q lam t =
      lam + ∑ i : Fin n, q i.succ t * t ^ (-α i.succ) / Real.Gamma (1 - α i.succ) := by
  rw [R0_apply, Fin.sum_univ_succ]
  simp only [hα0, ↓reduceIte, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hα0 ▸ hα_anti (Fin.succ_pos i)).ne]

/-- Pointwise nonnegativity of `R0` on $(0, T]$ when $\lambda \ge 0$, $q_i \ge 0$, and
$\alpha_i \le 1$. -/
theorem R0_nonneg {m : ℕ} {T : ℝ} {α : Fin m → ℝ} (hα_le : ∀ i, α i ≤ 1)
    {q : Fin m → ℝ → ℝ} (hq_nn : ∀ i, ∀ t ∈ Ioc 0 T, 0 ≤ q i t) {lam : ℝ} (hlam : 0 ≤ lam)
    {t : ℝ} (ht : t ∈ Ioc 0 T) : 0 ≤ R0 α q lam t := by
  rw [R0_apply]; refine add_nonneg hlam (Finset.sum_nonneg fun i _ ↦ ?_)
  split_ifs with h1
  · exact le_rfl
  · exact div_nonneg (mul_nonneg (hq_nn i t ht) (Real.rpow_nonneg ht.1.le _))
      (Real.Gamma_pos_of_pos (sub_pos.mpr (lt_of_le_of_ne (hα_le i) h1))).le

/-- Indicator barrier function $\mathcal{E}_0(t) := \mathbf{1}_{(0, \infty)}(t)$ used in
Corollary 3.3 (`\ref{cor:L2boundEE0}`). -/
@[expose] noncomputable def EE0 : ℝ → ℝ := Set.indicator (Set.Ioi 0) (fun _ ↦ (1 : ℝ))

lemma EE0_def : EE0 = Set.indicator (Set.Ioi 0) (fun _ ↦ (1 : ℝ)) := rfl

@[simp, grind =] theorem EE0_apply (t : ℝ) : EE0 t = if 0 < t then 1 else 0 := by
  simp [EE0, Set.indicator_apply]

@[grind =] theorem EE0_zero : EE0 0 = 0 := by simp

theorem EE0_timeLimZeroLipOn (T α₁ : ℝ) : TimeLimZeroLipOn T α₁ EE0 := by
  rw [timeLimZeroLipOn_iff]
  refine ⟨⟨1, tendsto_const_nhds.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun s hs ↦
      by simp [mem_Ioi.mp hs])⟩,
    fun ε t hε _ _ ↦ ⟨0, fun x hx y hy ↦ by
      simp [EE0_apply, (hε.trans_le hx.1), (hε.trans_le hy.1)]⟩,
    fun _ ↦ ⟨0, hasLeftContWeakDerivOn_iff.mpr ⟨fun ε t hε _ _ ↦ ?_,
      fun _ _ ↦ continuousWithinAt_const⟩⟩⟩
  exact (TauCeti.hasWeakLineDerivOn_const (1 : ℝ)).congr_ae
    ((ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun s hs ↦ by
      simp [EE0_apply, hε.trans hs.1]))

theorem multitermCaputoDeriv_EE0 {n : ℕ} {α : Fin (n + 1) → ℝ} (hα_le : α 0 ≤ 1)
    (hα_anti : StrictAnti α) (q : Fin (n + 1) → ℝ → ℝ) (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    multitermCaputoDeriv α q EE0 t + lam * EE0 t = R0 α q lam t := by
  rw [multitermCaputoDeriv_apply, EE0_apply]
  simp only [ht, ↓reduceIte, mul_one, R0_apply, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi_le : α i ≤ 1 := (hα_anti.antitone (Fin.zero_le i)).trans hα_le
  rw [EE0_def, timeFracDeriv_indicator_Ioi_const hi_le ht (1 : ℝ)]
  split_ifs with h1 <;> simp [smul_eq_mul, mul_div_assoc]

/-- **`ENNReal` form of Corollary 3.3** (`\ref{cor:L2boundEE0}`, `\eqref{R0bound}`):
for every $t \in (0, T]$,
$$\|(u_h - u)(\cdot, t)\|_{L_2(\Omega)} \le \sup_{0 < s \le t}
\frac{\|R_h(\cdot, s)\|_{L_2(\Omega)}}{\mathcal{R}_0(s)}$$
in $[0, \infty]$, safely handling $\mathcal{R}_0(s) = 0$ and $\kappa = \infty$. -/
theorem cor_L2boundEE0_ennreal {n d : ℕ} {T : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1)
    {q : Fin (n + 1) → ℝ → ℝ} (hq_nn : ∀ i, ∀ t ∈ Ioc 0 T, 0 ≤ q i t)
    (hq_sum : ∀ t ∈ Ioc 0 T, 0 < ∑ i, q i t)
    (L : TauCeti.W1p0 volume Ω 2 →ₗ.[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {lam : ℝ} (hlam : 0 ≤ lam) (hL_coercive : ∀ r : L.domain,
      lam * ‖TauCeti.W1p0.valueL r.1‖ ^ 2 ≤ ⟪L r, TauCeti.W1p0.valueL r.1⟫_ℝ)
    {u uh f : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hu : TimeContLipOn T (α 0) u) (huh : TimeContLipOn T (α 0) uh) (hinit : uh 0 = u 0)
    (uDom uhDom : ∀ t ∈ Ioc 0 T, L.domain)
    (hu_eq : ∀ (t : ℝ) (ht : t ∈ Ioc 0 T), TauCeti.W1p0.valueL (uDom t ht).1 = u t)
    (huh_eq : ∀ (t : ℝ) (ht : t ∈ Ioc 0 T), TauCeti.W1p0.valueL (uhDom t ht).1 = uh t)
    (hpde : ∀ (t : ℝ) (ht : t ∈ Ioc 0 T), multitermCaputoDeriv α q u t + L (uDom t ht) = f t)
    {t : ℝ} (ht : t ∈ Ioc 0 T) :
    ENNReal.ofReal ‖(uh - u) t‖ ≤ ⨆ s ∈ Ioc 0 t,
      ENNReal.ofReal ‖pdeResidual α q uh
        (fun r ↦ if hr : r ∈ Ioc 0 T then L (uhDom r hr) else 0) f s‖ /
        ENNReal.ofReal (R0 α q lam s) := by
  let κ : ℝ≥0∞ := ⨆ s ∈ Ioc 0 t, ENNReal.ofReal ‖pdeResidual α q uh
    (fun r ↦ if hr : r ∈ Ioc 0 T then L (uhDom r hr) else 0) f s‖ / ENNReal.ofReal (R0 α q lam s)
  by_cases hκ_top : κ = ⊤
  · change ENNReal.ofReal ‖(uh - u) t‖ ≤ κ; rw [hκ_top]; exact le_top
  · let κℝ : ℝ := κ.toReal
    let EE : ℝ → ℝ := fun s ↦ κℝ * EE0 s
    have hEE_lim : Tendsto EE (𝓝[>] 0) (𝓝 κℝ) :=
      (tendsto_const_nhds (x := κℝ)).congr' (eventuallyEq_of_mem (Ioc_mem_nhdsGT ht.1)
        fun s hs ↦ by simp [EE, EE0_apply, hs.1])
    have hEE_reg : TimeLimZeroLipOn t (α 0) EE := by
      have h1 := timeLimZeroLipOn_iff.mp (EE0_timeLimZeroLipOn t (α 0))
      rw [timeLimZeroLipOn_iff]
      refine ⟨⟨κℝ, hEE_lim⟩,
        fun ε r hε hεr hr ↦ let ⟨K, hK⟩ := h1.2.1 ε r hε hεr hr; ⟨‖κℝ‖₊ * K, fun x hx y hy ↦ by
          dsimp only [EE]
          calc edist (κℝ * EE0 x) (κℝ * EE0 y)
              = (‖κℝ‖₊ : ℝ≥0∞) * edist (EE0 x) (EE0 y) := by
                simpa only [smul_eq_mul, ENNReal.smul_def] using edist_smul₀ κℝ (EE0 x) (EE0 y)
            _ ≤ (‖κℝ‖₊ : ℝ≥0∞) * (↑K * edist x y) :=
                mul_le_mul_of_nonneg_left (hK hx hy) bot_le
            _ = ↑(‖κℝ‖₊ * K) * edist x y := by rw [ENNReal.coe_mul, mul_assoc]⟩,
        fun hα1 ↦ let ⟨y', hy'⟩ := h1.2.2 hα1; ⟨κℝ • y', by
          rw [hasLeftContWeakDerivOn_iff] at hy' ⊢
          exact ⟨fun ε r hε hεr hr ↦ (hy'.1 ε r hε hεr hr).const_smul κℝ,
            fun r hr ↦ (hy'.2 r hr).const_smul κℝ⟩⟩⟩
    have hEE_res : ∀ s ∈ Ioc 0 t, ‖pdeResidual α q uh
        (fun r ↦ if hr : r ∈ Ioc 0 t then L (uhDom r ⟨hr.1, hr.2.trans ht.2⟩) else 0) f s‖ ≤
        multitermCaputoDeriv α q EE s + lam * EE s := fun s hs ↦ by
      have hsT : s ∈ Ioc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have hif : (if hr : s ∈ Ioc 0 t then L (uhDom s ⟨hr.1, hr.2.trans ht.2⟩) else 0) =
          if hr : s ∈ Ioc 0 T then L (uhDom s hr) else 0 := by
        rw [dite_eq_left_of_eq_true (eq_true hs), dite_eq_left_of_eq_true (eq_true hsT)]
      have hcongr : pdeResidual α q uh
          (fun r ↦ if hr : r ∈ Ioc 0 t then L (uhDom r ⟨hr.1, hr.2.trans ht.2⟩) else 0) f s =
          pdeResidual α q uh (fun r ↦ if hr : r ∈ Ioc 0 T then L (uhDom r hr) else 0) f s := by
        rw [pdeResidual_apply, pdeResidual_apply, hif]
      rw [hcongr]
      have hle_κ : ENNReal.ofReal ‖pdeResidual α q uh
          (fun r ↦ if hr : r ∈ Ioc 0 T then L (uhDom r hr) else 0) f s‖ /
          ENNReal.ofReal (R0 α q lam s) ≤ κ :=
        le_iSup₂ (f := fun s _ ↦ ENNReal.ofReal ‖pdeResidual α q uh
          (fun r ↦ if hr : r ∈ Ioc 0 T then L (uhDom r hr) else 0) f s‖ /
          ENNReal.ofReal (R0 α q lam s)) s hs
      have hmul_enn : ENNReal.ofReal ‖pdeResidual α q uh
          (fun r ↦ if hr : r ∈ Ioc 0 T then L (uhDom r hr) else 0) f s‖ ≤
          κ * ENNReal.ofReal (R0 α q lam s) :=
        (ENNReal.div_le_iff_le_mul (Or.inr hκ_top) (Or.inl ENNReal.ofReal_ne_top)).mp hle_κ
      have hR0_nn : 0 ≤ R0 α q lam s :=
        R0_nonneg (fun i ↦ (hα_anti.antitone (Fin.zero_le i)).trans hα_le) hq_nn hlam hsT
      have hmul_real : ‖pdeResidual α q uh
          (fun r ↦ if hr : r ∈ Ioc 0 T then L (uhDom r hr) else 0) f s‖ ≤
          κℝ * R0 α q lam s := by
        have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top hκ_top ENNReal.ofReal_ne_top) hmul_enn
        rwa [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul,
          ENNReal.toReal_ofReal hR0_nn] at h1
      have hEE_op : multitermCaputoDeriv α q EE s + lam * EE s = κℝ * R0 α q lam s := by
        have hm : EE = κℝ • EE0 := by ext r; simp [EE]
        rw [hm, multitermCaputoDeriv_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          mul_left_comm lam κℝ, ← mul_add, multitermCaputoDeriv_EE0 hα_le hα_anti q lam hs.1]
      exact hEE_op ▸ hmul_real
    have hbound := the_L2_of_timeLimZeroLipOn (T := t) hα_anti hα_pos hα_le
      (fun i s hs ↦ hq_nn i s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s hs ↦ hq_sum s ⟨hs.1, hs.2.trans ht.2⟩) L hlam hL_coercive
      (hu.mono ht.2) (huh.mono ht.2) hinit (fun s hs ↦ uDom s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s hs ↦ uhDom s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s hs ↦ hu_eq s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s hs ↦ huh_eq s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s hs ↦ hpde s ⟨hs.1, hs.2.trans ht.2⟩) hEE_reg (by simp [EE])
      ⟨κℝ, ENNReal.toReal_nonneg, hEE_lim⟩ hEE_res t ⟨ht.1.le, le_rfl⟩
    have hbound' : ‖(uh - u) t‖ ≤ κℝ := by
      simpa [EE, EE0_apply, ht.1] using hbound
    exact (ENNReal.ofReal_le_ofReal hbound').trans (le_of_eq (ENNReal.ofReal_toReal hκ_top))

/-- **Real `sSup` form of Corollary 3.3** (`\ref{cor:L2boundEE0}`, `\eqref{R0bound}`): when
$\mathcal{R}_0(s) > 0$ on $(0, t]$ and the ratio $\|R_h(\cdot, s)\|_{L_2} / \mathcal{R}_0(s)$ is
bounded above on $(0, t]$,
$$\|(u_h - u)(\cdot, t)\|_{L_2(\Omega)} \le \sup_{s \in (0, t]}
\frac{\|R_h(\cdot, s)\|_{L_2(\Omega)}}{\mathcal{R}_0(s)}.$$ -/
theorem cor_L2boundEE0 {n d : ℕ} {T : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1)
    {q : Fin (n + 1) → ℝ → ℝ} (hq_nn : ∀ i, ∀ t ∈ Ioc 0 T, 0 ≤ q i t)
    (hq_sum : ∀ t ∈ Ioc 0 T, 0 < ∑ i, q i t)
    (L : TauCeti.W1p0 volume Ω 2 →ₗ.[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {lam : ℝ} (hlam : 0 ≤ lam) (hL_coercive : ∀ r : L.domain,
      lam * ‖TauCeti.W1p0.valueL r.1‖ ^ 2 ≤ ⟪L r, TauCeti.W1p0.valueL r.1⟫_ℝ)
    {u uh f : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hu : TimeContLipOn T (α 0) u) (huh : TimeContLipOn T (α 0) uh) (hinit : uh 0 = u 0)
    (uDom uhDom : ∀ t ∈ Ioc 0 T, L.domain)
    (hu_eq : ∀ (t : ℝ) (ht : t ∈ Ioc 0 T), TauCeti.W1p0.valueL (uDom t ht).1 = u t)
    (huh_eq : ∀ (t : ℝ) (ht : t ∈ Ioc 0 T), TauCeti.W1p0.valueL (uhDom t ht).1 = uh t)
    (hpde : ∀ (t : ℝ) (ht : t ∈ Ioc 0 T), multitermCaputoDeriv α q u t + L (uDom t ht) = f t)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (hR0_pos : ∀ s ∈ Ioc 0 t, 0 < R0 α q lam s)
    (hbdd : BddAbove ((fun s ↦ ‖pdeResidual α q uh
      (fun r ↦ if hr : r ∈ Ioc 0 T then L (uhDom r hr) else 0) f s‖ /
      R0 α q lam s) '' Ioc 0 t)) :
    ‖(uh - u) t‖ ≤ sSup ((fun s ↦ ‖pdeResidual α q uh
      (fun r ↦ if hr : r ∈ Ioc 0 T then L (uhDom r hr) else 0) f s‖ /
      R0 α q lam s) '' Ioc 0 t) := by
  let M : ℝ := sSup ((fun s ↦ ‖pdeResidual α q uh
    (fun r ↦ if hr : r ∈ Ioc 0 T then L (uhDom r hr) else 0) f s‖ / R0 α q lam s) '' Ioc 0 t)
  have hM_nn : 0 ≤ M :=
    (div_nonneg (norm_nonneg _) (hR0_pos t ⟨ht.1, le_rfl⟩).le).trans
      (le_csSup hbdd ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩)
  have henn := cor_L2boundEE0_ennreal hα_anti hα_pos hα_le hq_nn hq_sum L hlam hL_coercive
    hu huh hinit uDom uhDom hu_eq huh_eq hpde ht
  have hsup_le : (⨆ s ∈ Ioc 0 t, ENNReal.ofReal ‖pdeResidual α q uh
      (fun r ↦ if hr : r ∈ Ioc 0 T then L (uhDom r hr) else 0) f s‖ /
      ENNReal.ofReal (R0 α q lam s)) ≤ ENNReal.ofReal M := by
    refine iSup₂_le fun s hs ↦ ?_
    rw [← ENNReal.ofReal_div_of_pos (hR0_pos s hs)]
    exact ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨s, hs, rfl⟩)
  exact (ENNReal.ofReal_le_ofReal_iff hM_nn).mp (henn.trans hsup_le)

/-- **Conditional inverse-operator $L_2(\Omega)$ error bound** (`\ref{cor1_L2}`,
`\eqref{L2_error}`): if $\mathcal{E} = (D_t^{\bar\alpha} + \lambda)^{-1}\|R_h(\cdot, t)\|_{L_2}$
exists (i.e., `EE` satisfies `TimeContLipOn T (α 0) EE`, `EE 0 = 0`, and
$(D_t^{\bar\alpha} + \lambda)\mathcal{E} = \|R_h\|$ on $(0, T]$), then
$\|(u_h - u)(\cdot, t)\|_{L_2} \le \mathcal{E}(t)$ for all $t \in [0, T]$. -/
theorem cor1_L2 {n d : ℕ} {T : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1)
    {q : Fin (n + 1) → ℝ → ℝ} (hq_nn : ∀ i, ∀ t ∈ Ioc 0 T, 0 ≤ q i t)
    (hq_sum : ∀ t ∈ Ioc 0 T, 0 < ∑ i, q i t)
    (L : TauCeti.W1p0 volume Ω 2 →ₗ.[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {lam : ℝ} (hlam : 0 ≤ lam) (hL_coercive : ∀ r : L.domain,
      lam * ‖TauCeti.W1p0.valueL r.1‖ ^ 2 ≤ ⟪L r, TauCeti.W1p0.valueL r.1⟫_ℝ)
    {u uh f : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hu : TimeContLipOn T (α 0) u) (huh : TimeContLipOn T (α 0) uh) (hinit : uh 0 = u 0)
    (uDom uhDom : ∀ t ∈ Ioc 0 T, L.domain)
    (hu_eq : ∀ (t : ℝ) (ht : t ∈ Ioc 0 T), TauCeti.W1p0.valueL (uDom t ht).1 = u t)
    (huh_eq : ∀ (t : ℝ) (ht : t ∈ Ioc 0 T), TauCeti.W1p0.valueL (uhDom t ht).1 = uh t)
    (hpde : ∀ (t : ℝ) (ht : t ∈ Ioc 0 T), multitermCaputoDeriv α q u t + L (uDom t ht) = f t)
    {EE : ℝ → ℝ} (hEE : TimeContLipOn T (α 0) EE) (hEE0 : EE 0 = 0)
    (hEE_ivp : ∀ t ∈ Ioc 0 T, multitermCaputoDeriv α q EE t + lam * EE t =
      ‖pdeResidual α q uh (fun s ↦ if hs : s ∈ Ioc 0 T then L (uhDom s hs) else 0) f t‖) :
    ∀ t ∈ Icc 0 T, ‖(uh - u) t‖ ≤ EE t :=
  the_L2 hα_anti hα_pos hα_le hq_nn hq_sum L hlam hL_coercive hu huh hinit uDom uhDom
    hu_eq huh_eq hpde hEE
    (lem_v0w0 hα_anti hα_pos hα_le hq_nn hq_sum hlam le_rfl hEE hEE0
      (fun _ _ ↦ norm_nonneg _) hEE_ivp)
    fun t ht ↦ (hEE_ivp t ht).symm.le

/-- Unconditional constant-coefficient specialization of `cor1_L2`: when $q$ is constant with
$q_1 = 1$ and $t \mapsto \|R_h(\cdot, t)\|_{L_2}$ belongs to $C^1[0, T]$, the bound holds with the
explicit kernel solution `constCoeffZeroInitSoln`. -/
theorem cor1_L2_constCoeff {n d : ℕ} {T : ℝ} (hT : 0 < T)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {α q : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1)
    (hq0 : q 0 = 1) (hq_nn : ∀ i, 0 ≤ q i)
    (L : TauCeti.W1p0 volume Ω 2 →ₗ.[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {lam : ℝ} (hlam : 0 ≤ lam) (hL_coercive : ∀ r : L.domain,
      lam * ‖TauCeti.W1p0.valueL r.1‖ ^ 2 ≤ ⟪L r, TauCeti.W1p0.valueL r.1⟫_ℝ)
    {u uh f : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hu : TimeContLipOn T (α 0) u) (huh : TimeContLipOn T (α 0) uh) (hinit : uh 0 = u 0)
    (uDom uhDom : ∀ t ∈ Ioc 0 T, L.domain)
    (hu_eq : ∀ (t : ℝ) (ht : t ∈ Ioc 0 T), TauCeti.W1p0.valueL (uDom t ht).1 = u t)
    (huh_eq : ∀ (t : ℝ) (ht : t ∈ Ioc 0 T), TauCeti.W1p0.valueL (uhDom t ht).1 = uh t)
    (hpde : ∀ (t : ℝ) (ht : t ∈ Ioc 0 T),
      multitermCaputoDeriv α (fun i _ ↦ q i) u t + L (uDom t ht) = f t)
    (hR_cd : ContDiffOn ℝ 1 (fun s ↦ ‖pdeResidual α (fun i _ ↦ q i) uh
      (fun r ↦ if hr : r ∈ Ioc 0 T then L (uhDom r hr) else 0) f s‖) (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, ‖(uh - u) t‖ ≤ constCoeffZeroInitSoln α q lam (fun s ↦ ‖pdeResidual α
      (fun i _ ↦ q i) uh (fun r ↦ if hr : r ∈ Ioc 0 T then L (uhDom r hr) else 0) f s‖) t := by
  obtain ⟨hreg, h0, hivp⟩ := constCoeffIVPSoln_contDiff hT hα_anti hα_pos hα_le hq0 lam 0 hR_cd
  have hsol_eq : constCoeffIVPSoln α q lam 0 (fun s ↦ ‖pdeResidual α (fun i _ ↦ q i) uh
      (fun r ↦ if hr : r ∈ Ioc 0 T then L (uhDom r hr) else 0) f s‖) =
      constCoeffZeroInitSoln α q lam (fun s ↦ ‖pdeResidual α (fun i _ ↦ q i) uh
        (fun r ↦ if hr : r ∈ Ioc 0 T then L (uhDom r hr) else 0) f s‖) := by
    ext s; simp [constCoeffIVPSoln_apply]
  rw [hsol_eq] at hreg h0 hivp
  exact cor1_L2 hα_anti hα_pos hα_le (fun i _ _ ↦ hq_nn i) (fun _ _ ↦ by
    rw [Fin.sum_univ_succ, hq0]
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ ↦ hq_nn i.succ))
    L hlam hL_coercive hu huh hinit uDom uhDom hu_eq huh_eq hpde hreg h0 hivp

/-- Unconditional $\alpha_1 = 1, q_1(t) > 0$ specialization of `cor1_L2` via `lem_special`: when
$q_i$ and $t \mapsto \|R_h(\cdot, t)\|_{L_2}$ are continuous on $[0, T]$, a $C^1[0, T]$ barrier
$\mathcal{E} = (D_t^{\bar\alpha} + \lambda)^{-1}\|R_h\|$ exists and bounds $\|(u_h - u)(t)\|$. -/
theorem cor1_L2_of_alpha_one {n d : ℕ} {T : ℝ} (hT : 0 < T)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα0 : α 0 = 1)
    {q : Fin (n + 1) → ℝ → ℝ} (hq_cont : ∀ i, ContinuousOn (q i) (Icc 0 T))
    (hq_nn : ∀ i, ∀ t ∈ Icc 0 T, 0 ≤ q i t) (hq0_pos : ∀ t ∈ Icc 0 T, 0 < q 0 t)
    (L : TauCeti.W1p0 volume Ω 2 →ₗ.[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {lam : ℝ} (hlam : 0 ≤ lam) (hL_coercive : ∀ r : L.domain,
      lam * ‖TauCeti.W1p0.valueL r.1‖ ^ 2 ≤ ⟪L r, TauCeti.W1p0.valueL r.1⟫_ℝ)
    {u uh f : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hu : TimeContLipOn T (α 0) u) (huh : TimeContLipOn T (α 0) uh) (hinit : uh 0 = u 0)
    (uDom uhDom : ∀ t ∈ Ioc 0 T, L.domain)
    (hu_eq : ∀ (t : ℝ) (ht : t ∈ Ioc 0 T), TauCeti.W1p0.valueL (uDom t ht).1 = u t)
    (huh_eq : ∀ (t : ℝ) (ht : t ∈ Ioc 0 T), TauCeti.W1p0.valueL (uhDom t ht).1 = uh t)
    (hpde : ∀ (t : ℝ) (ht : t ∈ Ioc 0 T), multitermCaputoDeriv α q u t + L (uDom t ht) = f t)
    (hR_cont : ContinuousOn (fun s ↦ ‖pdeResidual α q uh
      (fun r ↦ if hr : r ∈ Ioc 0 T then L (uhDom r hr) else 0) f s‖) (Icc 0 T)) :
    ∃ EE : ℝ → ℝ, ContDiffOn ℝ 1 EE (Icc 0 T) ∧ EE 0 = 0 ∧
      (∀ t ∈ Ioc 0 T, multitermCaputoDeriv α q EE t + lam * EE t =
        ‖pdeResidual α q uh (fun s ↦ if hs : s ∈ Ioc 0 T then L (uhDom s hs) else 0) f t‖) ∧
      ∀ t ∈ Icc 0 T, ‖(uh - u) t‖ ≤ EE t := by
  obtain ⟨EE, hEE_cd, hEE0, hEE_ivp, _⟩ :=
    lem_special hT hα_anti hα_pos hα0 hq_cont hq0_pos hR_cont lam 0
  have hEE_reg : TimeContLipOn T (α 0) EE :=
    timeContLipOn_of_continuousOn_of_contDiffOn hEE_cd.continuousOn
      (hEE_cd.mono Ioc_subset_Icc_self)
  have hq_sum : ∀ t ∈ Ioc 0 T, 0 < ∑ i, q i t := fun t ht ↦ by
    rw [Fin.sum_univ_succ]
    exact add_pos_of_pos_of_nonneg (hq0_pos t (Ioc_subset_Icc_self ht))
      (Finset.sum_nonneg fun i _ ↦ hq_nn i.succ t (Ioc_subset_Icc_self ht))
  exact ⟨EE, hEE_cd, hEE0, hEE_ivp, cor1_L2 hα_anti hα_pos hα0.le
    (fun i t ht ↦ hq_nn i t (Ioc_subset_Icc_self ht)) hq_sum L hlam hL_coercive
    hu huh hinit uDom uhDom hu_eq huh_eq hpde hEE_reg hEE0 hEE_ivp⟩

end R0AndCor1

end Papers.arxiv_2202_13357
