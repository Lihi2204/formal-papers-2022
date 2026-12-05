module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Nayak, Bishal Chhetri, D. K. K.
   Vamsi, Swapna Muthusamy, Vijay M. Bhagat, "A Comprehensive and Detailed Within-Host Modeling
   Study involving crucial Bio markers and Optimal Drug regimen for Lepra Type-I Reaction : A
   Deterministic Approach", arXiv:2208.01980, https://arxiv.org/abs/2208.01980. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01980.WellPosedness
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Analysis.ODE.RouthHurwitz
public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Analysis.ODE.LyapunovComparison
public import PaperLib.Analysis.ODE.Chetaev

import PaperLib.Analysis.ODE.PlanarStability
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Local and Global Stability Analysis of $E_0$ and $E^*$ (`Sec 3.4–3.5`)

Complete formalization of Sections 3.4 and 3.5 (`main.tex` L310–405) of Dinesh Nayak, Bishal
Chhetri, D. K. K. Vamsi, Swapna Muthusamy, and Vijay M. Bhagat, *A Comprehensive and Detailed
Within-Host Modeling Study involving crucial Bio markers and Optimal Drug regimen for Lepra Type-I
Reaction : A Deterministic Approach* (`arXiv:2208.01980v1`) under standard Lean axioms:

1. **Local stability and instability of $E_0$ (`main.tex` L310–367)**:
   - Exact Jacobian match `lepraJacobian_diseaseFreeEquilibrium` and
     `hasFDerivAt_lepraField_diseaseFreeEquilibrium`.
   - Exact factored characteristic polynomial `dfeJacobian_charpoly` and Hurwitz criterion
     `dfeJacobian_isHurwitzStable_iff`.
   - Local asymptotic stability `dfe_locallyAsymptoticallyStable` for $\mathcal{R}_0 < 1$.
   - Instability `dfe_not_isLyapunovStableIn_nonnegOrthant` and `dfe_not_isLyapunovStable`
     for $\mathcal{R}_0 > 1$ via Chetaev's theorem (`ODE.not_isLyapunovStableIn_of_chetaev`).
   - Errata witnesses for `main.tex` L330/L336 (printed $\gamma + \mu_1$ instead of
     $\delta + \mu_1$) and L353 (dropped minus sign in $\lambda_{2,3}$).
2. **Global asymptotic stability of $E_0$ (`main.tex` L368–377)**:
   - Exact Korobeinikov Lyapunov derivative `hasDerivAt_dfeLyapunov`, nonpositivity, and L374
     strict-inequality erratum witness `dfeLyapunov_deriv_eq_zero_at_S0_B0`.
   - Global asymptotic stability `dfe_globallyAsymptoticallyStableIn` on
     `ODE.nonnegOrthant (Fin 3)` (and `dfe_tendsto_of_mem_positiveOrthant` on `positiveOrthant`)
     for $\mathcal{R}_0 < 1$ via LaSalle's invariance principle
     (`ODE.tendsto_of_lasalle_of_isBounded`).
3. **Local and global stability of $E^*$ (`main.tex` L380–405)**:
   - Exact Jacobian match `lepraJacobian_endemicEquilibrium`,
     `hasFDerivAt_lepraField_endemicEquilibrium`, and exact characteristic polynomial
     `endemicJacobian_charpoly`.
   - Routh–Hurwitz stability `endemicJacobian_isHurwitzStable_of_reproduction_gt_one` and
     `endemic_locallyAsymptoticallyStable` for $\mathcal{R}_0 > 1$.
   - Errata witnesses for `main.tex` L394–398 (printed $p = q = (\gamma + \mu_1)(y + \mu_2)$ and
     insufficiency of Descartes' rule alone for cubic Hurwitz stability).
   - Exact Korobeinikov Lyapunov derivative `hasDerivAt_endemicLyapunov` and global asymptotic
     stability `endemic_globallyAsymptoticallyStableIn` on `positiveOrthant` for
     $\mathcal{R}_0 > 1$.

## Source correspondence

- Section 3.4 Local Stability (`main.tex` L310–367): `lepraJacobian_diseaseFreeEquilibrium`,
  `hasFDerivAt_lepraField_diseaseFreeEquilibrium`, `dfeJacobian_charpoly`,
  `dfeJacobian_isHurwitzStable_iff`, `dfe_locallyAsymptoticallyStable`,
  `dfe_not_isLyapunovStableIn_nonnegOrthant`, `dfe_not_isLyapunovStable`.
- Section 3.4 Global Stability (`main.tex` L368–377): `hasDerivAt_dfeLyapunov`,
  `dfe_globallyAsymptoticallyStableIn`, `dfe_tendsto_of_mem_positiveOrthant`.
- Section 3.5 Local Stability (`main.tex` L380–399): `lepraJacobian_endemicEquilibrium`,
  `hasFDerivAt_lepraField_endemicEquilibrium`, `endemicJacobian_charpoly`,
  `endemicJacobian_isHurwitzStable_of_reproduction_gt_one`, `endemic_locallyAsymptoticallyStable`.
- Section 3.5 Global Stability (`main.tex` L400–404): `hasDerivAt_endemicLyapunov`,
  `endemic_globallyAsymptoticallyStableIn`.
-/

public section

namespace Papers.arxiv_2208_01980

open Filter Metric Polynomial Set Topology

/-! ### Private Hurwitz-to-stability and Volterra-regularization bridges -/

private theorem lt_barrier_Icc_of_hasDerivWithinAt_nonpos {V V' : ℝ → ℝ} {T B : ℝ}
    (hV : ContinuousOn V (Icc 0 T))
    (hVd : ∀ s ∈ Ico 0 T, HasDerivWithinAt V (V' s) (Ici s) s)
    (hV0 : V 0 < B) (hdec : ∀ s ∈ Ico 0 T, V s ≤ B → V' s ≤ 0) :
    ∀ t ∈ Icc 0 T, V t < B := fun t ht ↦ by
  by_contra hnot; push Not at hnot
  let S : Set ℝ := {s ∈ Icc 0 t | B ≤ V s}
  have hV_sub : ContinuousOn V (Icc 0 t) := hV.mono (Icc_subset_Icc_right ht.2)
  have hmem : sInf S ∈ S :=
    (hV_sub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
      ⟨t, ⟨ht.1, le_rfl⟩, hnot⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
    (hV_sub.mono (Icc_subset_Icc_right hmem.1.2))
    (fun s hs ↦ hVd s ⟨hs.1, hs.2.trans_le (hmem.1.2.trans ht.2)⟩)
    (fun s hs ↦ by
      have hlt : V s < B := by
        by_contra hge; push Not at hge
        exact not_le_of_gt hs.2
          (csInf_le ⟨0, fun _ hr ↦ hr.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, hge⟩)
      simpa using hdec s ⟨hs.1, hs.2.trans_le (hmem.1.2.trans ht.2)⟩ hlt.le)
    ⟨hmem.1.1, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hle; linarith [hmem.2]

private theorem isHurwitzStable_toEuclideanLin_of_matrix {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M.IsHurwitzStable) :
    (Matrix.toEuclideanLin M).toContinuousLinearMap.IsHurwitzStable := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
  have hconj : (Matrix.toEuclideanLin M).toContinuousLinearMap =
      (e : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
        (M.mulVecLin.toContinuousLinearMap.comp
          (e.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℝ))) := by
    ext v i; rfl
  rw [hconj, ContinuousLinearMap.isHurwitzStable_conj_iff]
  exact (Matrix.isHurwitzStable_toContinuousLinearMap_mulVecLin_iff M).mpr hM

private theorem isLyapunovStable_of_hasFDerivAt_isHurwitzStable
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x₀ : EuclideanSpace ℝ (Fin 3)}
    {B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hf0 : f x₀ = 0) (hfderiv : HasFDerivAt f B x₀) (hB : B.IsHurwitzStable) :
    ODE.IsLyapunovStable f x₀ := by
  let c₁ : ℝ := 1 / (2 * (‖B‖ + 1))
  have hc₁ : 0 < c₁ := by positivity
  have hlow : ∀ u, c₁ * ‖u‖ ^ 2 ≤ B.lyapunovQuadratic u := hB.le_lyapunovQuadratic
  obtain ⟨c₂, hc₂, hub⟩ := hB.exists_abs_lyapunovBilinForm_le
  have hup : ∀ u, B.lyapunovQuadratic u ≤ c₂ * ‖u‖ ^ 2 := fun u ↦ by
    calc B.lyapunovQuadratic u ≤ |B.lyapunovBilinForm u u| := le_abs_self _
      _ ≤ c₂ * ‖u‖ * ‖u‖ := hub u u
      _ = c₂ * ‖u‖ ^ 2 := by ring
  obtain ⟨ρ₁, hρ₁, hrem⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hfderiv.isLittleO (by positivity : (0 : ℝ) < 1 / (4 * c₂)))
  refine ⟨hf0, fun ε hε ↦ ?_⟩
  let ρ : ℝ := min ε ρ₁; have hρ : 0 < ρ := lt_min hε hρ₁
  let Bbar : ℝ := c₁ * (ρ / 2) ^ 2; have hBbar : 0 < Bbar := by positivity
  let δ : ℝ := Real.sqrt (Bbar / c₂)
  refine ⟨δ, Real.sqrt_pos.mpr (div_pos hBbar hc₂), fun T _ x hx hx0 t ht ↦ ?_⟩
  let V : ℝ → ℝ := fun s ↦ B.lyapunovQuadratic (x s - x₀)
  let V' : ℝ → ℝ := fun s ↦ 2 * B.lyapunovBilinForm (x s - x₀) (f (x s))
  have hV_cont : ContinuousOn V (Icc 0 T) :=
    hB.continuous_lyapunovQuadratic.comp_continuousOn (hx.continuousOn.sub continuousOn_const)
  have hV_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦
    hB.hasDerivWithinAt_lyapunovQuadratic_comp ((hx.hasDerivWithinAt_Ici hs).sub_const x₀)
  have hV0_lt : V 0 < Bbar := by
    have hsq : ‖x 0 - x₀‖ ^ 2 < Bbar / c₂ := by
      have h1 := pow_lt_pow_left₀ hx0 (norm_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (div_pos hBbar hc₂).le] at h1
    calc V 0 ≤ c₂ * ‖x 0 - x₀‖ ^ 2 := hup _
      _ < c₂ * (Bbar / c₂) := mul_lt_mul_of_pos_left hsq hc₂
      _ = Bbar := mul_div_cancel₀ Bbar hc₂.ne'
  have hbelow : ∀ u, B.lyapunovQuadratic u ≤ Bbar → ‖u‖ ≤ ρ / 2 := fun u hu ↦
    le_of_sq_le_sq (le_of_mul_le_mul_left ((hlow u).trans hu) hc₁) (by positivity)
  have hV_dec : ∀ s ∈ Ico 0 T, V s ≤ Bbar → V' s ≤ 0 := fun s _ hVs ↦ by
    set u := x s - x₀
    have hu_lt : dist (x s) x₀ < ρ₁ := by
      rw [dist_eq_norm]
      exact (hbelow u hVs).trans_lt ((half_lt_self hρ).trans_le (min_le_right ε ρ₁))
    have hrem_s : ‖f (x s) - B u‖ ≤ (1 / (4 * c₂)) * ‖u‖ := by
      simpa only [hf0, sub_zero, u] using hrem hu_lt
    set w := f (x s) - B u
    have hV's : V' s = -(‖u‖ ^ 2) + 2 * B.lyapunovBilinForm u w := by
      dsimp only [V']
      rw [show f (x s) = B u + w by simp [w], hB.lyapunovBilinForm_add_right, mul_add,
        hB.two_mul_lyapunovBilinForm_apply]
    have hpert : 2 * B.lyapunovBilinForm u w ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
      have h1 : B.lyapunovBilinForm u w ≤ c₂ * ‖u‖ * ‖w‖ := (le_abs_self _).trans (hub u w)
      have h2 : c₂ * ‖u‖ * ‖w‖ ≤ c₂ * ‖u‖ * ((1 / (4 * c₂)) * ‖u‖) :=
        mul_le_mul_of_nonneg_left hrem_s (by positivity)
      have h3 : c₂ * ‖u‖ * ((1 / (4 * c₂)) * ‖u‖) = (1 / 4 : ℝ) * ‖u‖ ^ 2 := by
        field_simp [hc₂.ne']
      linarith
    nlinarith [sq_nonneg ‖u‖]
  have hVt : V t < Bbar :=
    lt_barrier_Icc_of_hasDerivWithinAt_nonpos hV_cont hV_deriv hV0_lt hV_dec t ht
  exact (hbelow (x t - x₀) hVt.le).trans_lt ((half_lt_self hρ).trans_le (min_le_left ε ρ₁))

private theorem isLocallyAsymptoticallyStable_of_hasFDerivAt_matrix_isHurwitzStable
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hf0 : f x₀ = 0)
    (hfderiv : HasFDerivAt f (Matrix.toEuclideanLin M).toContinuousLinearMap x₀)
    (hM : M.IsHurwitzStable) :
    ODE.IsLocallyAsymptoticallyStable f x₀ := by
  have hB := isHurwitzStable_toEuclideanLin_of_matrix hM
  refine ⟨isLyapunovStable_of_hasFDerivAt_isHurwitzStable hf0 hfderiv hB, ?_⟩
  obtain ⟨δ, hδ, K, _, α, hα, hdecay⟩ :=
    ODE.exists_localExpDecay_of_hasFDerivAt_isHurwitzStable hf0 hfderiv hB
  refine ⟨δ, hδ, fun x hx hx0 ↦ ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun t : ℝ ↦ K * Real.exp (-α * t) * ‖x 0 - x₀‖)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hdecay x hx.continuousOn (fun s hs ↦ hx.hasDerivWithinAt hs) hx0 t ht
  · have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
    simpa [mul_zero, zero_mul] using (hexp.const_mul K).mul_const ‖x 0 - x₀‖

private theorem coord_hasDerivAt {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    {v : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hx : HasDerivAt x v t) (i : Fin 3) :
    HasDerivAt (fun s ↦ x s i) (v i) t := by
  change HasDerivAt (EuclideanSpace.proj i ∘ x) (EuclideanSpace.proj i v) t
  exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t hx

private theorem coord_hasDerivWithinAt_Ici {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    {v : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hx : HasDerivWithinAt x v (Ici t) t) (i : Fin 3) :
    HasDerivWithinAt (fun s ↦ x s i) (v i) (Ici t) t := by
  change HasDerivWithinAt (EuclideanSpace.proj i ∘ x) (EuclideanSpace.proj i v) (Ici t) t
  exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivWithinAt t hx

private theorem log_le_sub_one_pos {u : ℝ} (hu : 0 < u) : Real.log u ≤ u - 1 := by
  have h := Real.add_one_le_exp (Real.log u)
  rw [Real.exp_log hu] at h; linarith

private theorem volterra_term_ge_one {u : ℝ} (hu : 0 < u) : 1 ≤ u - Real.log u := by
  linarith [log_le_sub_one_pos hu]

private theorem two_sub_add_inv_nonpos {u : ℝ} (hu : 0 < u) : 2 - u - u⁻¹ ≤ 0 := by
  have h : 2 - u - u⁻¹ = -((u - 1) ^ 2 / u) := by field_simp [hu.ne']; ring
  rw [h]; exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) hu.le)

private theorem add_inv_sub_two_eq_zero_iff {u : ℝ} (hu : 0 < u) :
    u + u⁻¹ - 2 = 0 ↔ u = 1 := by
  have h : u + u⁻¹ - 2 = (u - 1) ^ 2 / u := by field_simp [hu.ne']; ring
  rw [h, div_eq_zero_iff]
  constructor
  · intro h0; rcases h0 with hsq | hu0
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · exact absurd hu0 hu.ne'
  · rintro rfl; left; norm_num

private theorem three_sub_sum_nonpos_of_mul_eq_one {u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hmul : u * v * w = 1) :
    3 - u - v - w ≤ 0 := by
  have hlog : Real.log u + Real.log v + Real.log w = 0 := by
    rw [← Real.log_mul hu.ne' hv.ne', ← Real.log_mul (mul_pos hu hv).ne' hw.ne', hmul,
      Real.log_one]
  linarith [log_le_sub_one_pos hu, log_le_sub_one_pos hv, log_le_sub_one_pos hw]

private noncomputable def regVolterra (e m u : ℝ) : ℝ :=
  e * (max u m / e - Real.log (max u m / e)) + max (m - u) 0

private theorem continuous_regVolterra {e m : ℝ} (he : 0 < e) (hm : 0 < m) :
    Continuous (regVolterra e m) := by
  unfold regVolterra
  have hmax : Continuous fun u : ℝ ↦ max u m / e :=
    (continuous_id.max continuous_const).div_const e
  have hne : ∀ u : ℝ, max u m / e ≠ 0 := fun u ↦
    (div_pos (lt_of_lt_of_le hm (le_max_right u m)) he).ne'
  exact (continuous_const.mul (hmax.sub (hmax.log hne))).add
    ((continuous_const.sub continuous_id).max continuous_const)

private theorem regVolterra_eq_of_ge {e m u : ℝ} (h : m ≤ u) :
    regVolterra e m u = e * (u / e - Real.log (u / e)) := by
  unfold regVolterra
  rw [max_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]

private theorem regVolterra_ge {e m u : ℝ} (he : 0 < e) (hm : 0 < m) :
    e ≤ regVolterra e m u := by
  unfold regVolterra
  have hpos : 0 < max u m / e := div_pos (lt_of_lt_of_le hm (le_max_right u m)) he
  have h1 : e ≤ e * (max u m / e - Real.log (max u m / e)) := by
    nlinarith [volterra_term_ge_one hpos]
  linarith [le_max_right (m - u) 0]

private theorem abs_le_of_regVolterra_le {e m C u : ℝ} (he : 0 < e) (hm : 0 < m)
    (h : regVolterra e m u ≤ C) :
    |u| ≤ max (C - e + m) (2 * (C + e * Real.log 2)) := by
  have hpos : 0 < max u m / e := div_pos (lt_of_lt_of_le hm (le_max_right u m)) he
  have hge1 : e ≤ e * (max u m / e - Real.log (max u m / e)) := by
    nlinarith [volterra_term_ge_one hpos]
  have hlow : m - u ≤ C - e := by
    have : e + max (m - u) 0 ≤ C := by unfold regVolterra at h; linarith
    linarith [le_max_left (m - u) 0]
  have hlog2 : Real.log (max u m / e) ≤ max u m / (2 * e) - 1 + Real.log 2 := by
    have hhalf : 0 < max u m / (2 * e) :=
      div_pos (lt_of_lt_of_le hm (le_max_right u m)) (by positivity)
    have hsplit : max u m / e = (max u m / (2 * e)) * 2 := by field_simp [he.ne']
    rw [hsplit, Real.log_mul hhalf.ne' two_ne_zero]
    linarith [log_le_sub_one_pos hhalf]
  have hup : max u m ≤ 2 * (C + e * Real.log 2) := by
    have hmain : e * (max u m / e - Real.log (max u m / e)) ≤ C := by
      unfold regVolterra at h; linarith [le_max_right (m - u) 0]
    have hmul : e * (max u m / e - (max u m / (2 * e) - 1 + Real.log 2)) ≤ C := by
      nlinarith
    have hsimp : e * (max u m / e - (max u m / (2 * e) - 1 + Real.log 2)) =
        max u m / 2 + e - e * Real.log 2 := by field_simp [he.ne']; ring
    linarith
  rw [abs_le]
  exact ⟨by linarith [le_max_left (C - e + m) (2 * (C + e * Real.log 2))],
    (le_max_left u m).trans (hup.trans (le_max_right _ _))⟩

private theorem isBounded_of_coord_abs_le {S : Set (EuclideanSpace ℝ (Fin 3))} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ y ∈ S, |y 0| ≤ M ∧ |y 1| ≤ M ∧ |y 2| ≤ M) :
    Bornology.IsBounded S := by
  refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt 3 * M, fun y hy ↦ ?_⟩
  obtain ⟨h0, h1, h2⟩ := h y hy
  rw [← sq_le_sq₀ (norm_nonneg y) (mul_nonneg (Real.sqrt_nonneg _) hM),
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, mul_pow, Real.sq_sqrt (by norm_num)]
  have sq_le (a : ℝ) (ha : |a| ≤ M) : a ^ 2 ≤ M ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg a) ha 2
  linarith [sq_le (y 0) h0, sq_le (y 1) h1, sq_le (y 2) h2]

/-! ### Section 3.4: Local Stability and Instability of $E_0$ (`main.tex` L310–367) -/

/-- Exact match between `lepraJacobian` evaluated at $E_0$ and `dfeJacobian` (`main.tex` L320). -/
theorem lepraJacobian_diseaseFreeEquilibrium (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) :
    lepraJacobian β γ μ₁ δ α μ₂ d (diseaseFreeEquilibrium ω γ μ₁) =
      dfeJacobian ω β γ μ₁ δ α μ₂ d := by
  rw [lepraJacobian_def, dfeJacobian_def]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [diseaseFreeEquilibrium_apply_zero, diseaseFreeEquilibrium_apply_two] <;> ring

/-- Fréchet derivative of `lepraField` at $E_0$ is the linear map of `dfeJacobian`. -/
theorem hasFDerivAt_lepraField_diseaseFreeEquilibrium (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) :
    HasFDerivAt (lepraField ω β γ μ₁ δ α μ₂ d)
      (Matrix.toEuclideanLin (dfeJacobian ω β γ μ₁ δ α μ₂ d)).toContinuousLinearMap
      (diseaseFreeEquilibrium ω γ μ₁) := by
  rw [← lepraJacobian_diseaseFreeEquilibrium ω β γ μ₁ δ α μ₂ d]
  exact hasFDerivAt_lepraField ω β γ μ₁ δ α μ₂ d (diseaseFreeEquilibrium ω γ μ₁)

/-- Exact factored characteristic polynomial of `dfeJacobian` (`main.tex` L330/L336 corrected). -/
theorem dfeJacobian_charpoly {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hγμ₁ : γ + μ₁ ≠ 0) (hδμ₁ : δ + μ₁ ≠ 0) (hyμ₂ : cytokineRemovalSum d + μ₂ ≠ 0) :
    (dfeJacobian ω β γ μ₁ δ α μ₂ d).charpoly =
      (X + C (γ + μ₁)) *
        (X ^ 2 + C ((δ + μ₁) + (cytokineRemovalSum d + μ₂)) * X +
          C ((δ + μ₁) * (cytokineRemovalSum d + μ₂) *
            (1 - basicReproductionNumber ω β γ μ₁ δ α μ₂ d))) := by
  rw [Matrix.charpoly_fin_three_eq, Matrix.trace_fin_three, Matrix.det_fin_three, dfeJacobian_def]
  simp only [Matrix.of_apply, Matrix.cons_val]
  have hR : (δ + μ₁) * (cytokineRemovalSum d + μ₂) *
      (1 - basicReproductionNumber ω β γ μ₁ δ α μ₂ d) =
      (δ + μ₁) * (cytokineRemovalSum d + μ₂) - α * (β * ω / (γ + μ₁)) := by
    rw [basicReproductionNumber_def]; field_simp [hγμ₁, hδμ₁, hyμ₂]
  rw [hR]
  have hsub1 : (X + C (γ + μ₁)) *
      (X ^ 2 + C ((δ + μ₁) + (cytokineRemovalSum d + μ₂)) * X +
        C ((δ + μ₁) * (cytokineRemovalSum d + μ₂) - α * (β * ω / (γ + μ₁)))) =
      X ^ 3 + C ((γ + μ₁) + (δ + μ₁) + (cytokineRemovalSum d + μ₂)) * X ^ 2 +
        C ((γ + μ₁) * ((δ + μ₁) + (cytokineRemovalSum d + μ₂)) +
          ((δ + μ₁) * (cytokineRemovalSum d + μ₂) - α * (β * ω / (γ + μ₁)))) * X +
        C ((γ + μ₁) * ((δ + μ₁) * (cytokineRemovalSum d + μ₂) - α * (β * ω / (γ + μ₁)))) := by
    simp only [map_add, map_mul, map_sub]; ring
  rw [hsub1]
  simp only [map_add, map_mul, map_sub, map_neg, map_zero]
  ring

/-- Hurwitz characterization of `dfeJacobian`: $J_{E_0}$ is Hurwitz-stable iff
$\mathcal{R}_0 < 1$. -/
theorem dfeJacobian_isHurwitzStable_iff {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hγμ₁ : 0 < γ + μ₁) (hδμ₁ : 0 < δ + μ₁) (hyμ₂ : 0 < cytokineRemovalSum d + μ₂) :
    (dfeJacobian ω β γ μ₁ δ α μ₂ d).IsHurwitzStable ↔
      basicReproductionNumber ω β γ μ₁ δ α μ₂ d < 1 := by
  set a := γ + μ₁
  set p := (δ + μ₁) + (cytokineRemovalSum d + μ₂)
  set q := (δ + μ₁) * (cytokineRemovalSum d + μ₂) *
    (1 - basicReproductionNumber ω β γ μ₁ δ α μ₂ d)
  have hchar : (dfeJacobian ω β γ μ₁ δ α μ₂ d).charpoly =
      X ^ 3 + C (a + p) * X ^ 2 + C (a * p + q) * X + C (a * q) := by
    rw [dfeJacobian_charpoly hγμ₁.ne' hδμ₁.ne' hyμ₂.ne']
    change (X + C a) * (X ^ 2 + C p * X + C q) = _
    simp only [map_add, map_mul]; ring
  rw [Matrix.isHurwitzStable_fin_three_iff_of_charpoly hchar]
  have hp : 0 < p := add_pos hδμ₁ hyμ₂
  have hq_iff : 0 < q ↔ basicReproductionNumber ω β γ μ₁ δ α μ₂ d < 1 := by
    dsimp only [q]
    rw [mul_pos_iff_of_pos_left (mul_pos hδμ₁ hyμ₂), sub_pos]
  constructor
  · intro ⟨_, _, haq, _⟩
    exact hq_iff.mp ((mul_pos_iff_of_pos_left hγμ₁).mp haq)
  · intro hR
    have hq : 0 < q := hq_iff.mpr hR
    refine ⟨add_pos hγμ₁ hp, by positivity, mul_pos hγμ₁ hq, ?_⟩
    nlinarith [mul_pos hγμ₁ hp, mul_pos hp hq]

/-- **Section 3.4 Local Stability (`main.tex` L361)**: the disease-free equilibrium $E_0$ is locally
asymptotically stable whenever $\mathcal{R}_0 < 1$. -/
theorem dfe_locallyAsymptoticallyStable {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hγμ₁ : 0 < γ + μ₁) (hδμ₁ : 0 < δ + μ₁) (hyμ₂ : 0 < cytokineRemovalSum d + μ₂)
    (hR : basicReproductionNumber ω β γ μ₁ δ α μ₂ d < 1) :
    ODE.IsLocallyAsymptoticallyStable (lepraField ω β γ μ₁ δ α μ₂ d)
      (diseaseFreeEquilibrium ω γ μ₁) :=
  isLocallyAsymptoticallyStable_of_hasFDerivAt_matrix_isHurwitzStable
    (lepraField_diseaseFreeEquilibrium_eq_zero hγμ₁.ne')
    (hasFDerivAt_lepraField_diseaseFreeEquilibrium ω β γ μ₁ δ α μ₂ d)
    ((dfeJacobian_isHurwitzStable_iff hγμ₁ hδμ₁ hyμ₂).mpr hR)

/-- **Section 3.4 Instability in $\mathbb{R}_{\ge 0}^3$ (`main.tex` L364–366)**: when
$\mathcal{R}_0 > 1$, the disease-free equilibrium $E_0$ is Lyapunov unstable with respect to
perturbations inside `ODE.nonnegOrthant (Fin 3)` (constructed from positive-orthant states). -/
theorem dfe_not_isLyapunovStableIn_nonnegOrthant {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hω : 0 < ω) (hβ : 0 < β) (hα : 0 < α)
    (hγμ₁ : 0 < γ + μ₁) (hδμ₁ : 0 < δ + μ₁) (hyμ₂ : 0 < cytokineRemovalSum d + μ₂)
    (hR : 1 < basicReproductionNumber ω β γ μ₁ δ α μ₂ d) :
    ¬ ODE.IsLyapunovStableIn (lepraField ω β γ μ₁ δ α μ₂ d) (ODE.nonnegOrthant (Fin 3))
      (diseaseFreeEquilibrium ω γ μ₁) := by
  set a := δ + μ₁
  set b := cytokineRemovalSum d + μ₂
  set c := γ + μ₁
  set s₀ := ω / c
  set R := basicReproductionNumber ω β γ μ₁ δ α μ₂ d
  have hs₀ : 0 < s₀ := div_pos hω hγμ₁
  have hR1 : 0 < R - 1 := sub_pos.mpr hR
  have hαβs₀ : α * β * s₀ = a * b * R := by
    have hc : γ + μ₁ ≠ 0 := hγμ₁.ne'
    have ha : δ + μ₁ ≠ 0 := hδμ₁.ne'
    have hb : cytokineRemovalSum d + μ₂ ≠ 0 := hyμ₂.ne'
    dsimp only [R, s₀, a, b, c]; rw [basicReproductionNumber_def]
    field_simp [hc, ha, hb]
  set Δ := (a + b) ^ 2 + 4 * a * b * (R - 1)
  have hΔ_gt : (a + b) ^ 2 < Δ := lt_add_of_pos_right _ (by positivity)
  have hΔ_pos : 0 < Δ := lt_trans (sq_pos_of_pos (add_pos hδμ₁ hyμ₂)) hΔ_gt
  set sd := Real.sqrt Δ
  have hsd_pos : 0 < sd := Real.sqrt_pos.mpr hΔ_pos
  have hsd_sq : sd ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
  have hsd_gt : a + b < sd := by
    rw [← Real.sqrt_sq (add_pos hδμ₁ hyμ₂).le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hΔ_gt
  set lam₃ := (-(a + b) + sd) / 2
  set lam₂ := (-(a + b) - sd) / 2
  have hlam₃_pos : 0 < lam₃ := by dsimp only [lam₃]; linarith
  have hlam₂_neg : lam₂ < 0 := by dsimp only [lam₂]; linarith
  have hlam_diff : lam₃ - lam₂ = sd := by dsimp only [lam₃, lam₂]; ring
  have hquad₃ : lam₃ ^ 2 + (a + b) * lam₃ = a * b * (R - 1) := by
    calc lam₃ ^ 2 + (a + b) * lam₃ = (sd ^ 2 - (a + b) ^ 2) / 4 := by dsimp only [lam₃]; ring
      _ = a * b * (R - 1) := by rw [hsd_sq]; dsimp only [Δ]; ring
  have hquad₂ : lam₂ ^ 2 + (a + b) * lam₂ = a * b * (R - 1) := by
    calc lam₂ ^ 2 + (a + b) * lam₂ = (sd ^ 2 - (a + b) ^ 2) / 4 := by dsimp only [lam₂]; ring
      _ = a * b * (R - 1) := by rw [hsd_sq]; dsimp only [Δ]; ring
  have hq₂_neg : a + lam₂ < 0 := by
    have hRpos : 0 < R := by linarith
    have hdiff : Δ - (a - b) ^ 2 = 4 * a * b * R := by dsimp only [Δ]; ring
    have hΔ_sub : (a - b) ^ 2 < Δ := by linarith [show 0 < 4 * a * b * R by positivity]
    have hab : |a - b| < sd := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hΔ_sub
    have := (abs_lt.mp hab).2
    dsimp only [lam₂]; linarith
  set ε₁ : ℝ := min 1 (lam₃ * c * Δ / (4 * β ^ 2 * s₀ ^ 2))
  have hε₁_pos : 0 < ε₁ := lt_min one_pos (by positivity)
  have hε₁_le : ε₁ ≤ lam₃ * c * Δ / (4 * β ^ 2 * s₀ ^ 2) := min_le_right _ _
  set r₀ : ℝ := min 1 (lam₃ / (4 * (4 * α * β / sd + β)))
  have hr₀_pos : 0 < r₀ := lt_min one_pos (by positivity)
  have hr₀_le : r₀ ≤ lam₃ / (4 * (4 * α * β / sd + β)) := min_le_right _ _
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 2
  let L₃ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := α • p1 + (a + lam₃) • p2
  let L₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := α • p1 + (a + lam₂) • p2
  let V : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦
    (1 / 2 : ℝ) * (L₃ y ^ 2 - L₂ y ^ 2 - ε₁ * (y 0 - s₀) ^ 2)
  let V' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun y ↦
    (L₃ y) • L₃ - (L₂ y) • L₂ - (ε₁ * (y 0 - s₀)) • p0
  have hV_cont : ContinuousOn V (closedBall (diseaseFreeEquilibrium ω γ μ₁) r₀) :=
    (continuous_const.mul (((L₃.continuous.pow 2).sub (L₂.continuous.pow 2)).sub
      (continuous_const.mul ((p0.continuous.sub continuous_const).pow 2)))).continuousOn
  have hV'_cont : ContinuousOn V' (closedBall (diseaseFreeEquilibrium ω γ μ₁) r₀) :=
    (((L₃.continuous.smul continuous_const).sub (L₂.continuous.smul continuous_const)).sub
      ((continuous_const.mul (p0.continuous.sub continuous_const)).smul
        continuous_const)).continuousOn
  have hV_deriv : ∀ y, HasFDerivAt V (V' y) y := fun y ↦ by
    have h1 : HasFDerivAt (fun z ↦ L₃ z ^ 2) ((2 * L₃ y) • L₃) y := by
      simpa [smul_smul, mul_comm] using L₃.hasFDerivAt.pow 2
    have h2 : HasFDerivAt (fun z ↦ L₂ z ^ 2) ((2 * L₂ y) • L₂) y := by
      simpa [smul_smul, mul_comm] using L₂.hasFDerivAt.pow 2
    have h3 : HasFDerivAt (fun z ↦ ε₁ * (z 0 - s₀) ^ 2) ((2 * (ε₁ * (y 0 - s₀))) • p0) y := by
      have hp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0 - s₀) p0 y :=
        p0.hasFDerivAt.sub_const s₀
      simpa [smul_smul, mul_assoc, mul_left_comm, mul_comm] using (hp.pow 2).const_mul ε₁
    refine (((h1.sub h2).sub h3).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v; simp [V', smul_sub, smul_smul]
  refine ODE.not_isLyapunovStableIn_of_chetaev isOpen_univ hr₀_pos (subset_univ _)
    (locallyLipschitzOn_lepraField ω β γ μ₁ δ α μ₂ d) hV_cont hV'_cont ?_ ?_
  · intro y hy hVy
    refine ⟨hV_deriv y, ?_⟩
    set u := y 0 - s₀
    set I := y 1
    set B := y 2
    have hL₃_val : L₃ y = α * I + (a + lam₃) * B := by simp [L₃, p1, p2, I, B]
    have hL₂_val : L₂ y = α * I + (a + lam₂) * B := by simp [L₂, p1, p2, I, B]
    have hL_pos : L₂ y ^ 2 + ε₁ * u ^ 2 < L₃ y ^ 2 := by
      dsimp only [V] at hVy; linarith
    have hL₃_sq_pos : 0 < L₃ y ^ 2 :=
      lt_of_le_of_lt (add_nonneg (sq_nonneg (L₂ y)) (mul_nonneg hε₁_pos.le (sq_nonneg u))) hL_pos
    have hdiff_B : L₃ y - L₂ y = sd * B := by
      rw [hL₃_val, hL₂_val]; linear_combination B * hlam_diff
    have hB_sq : B ^ 2 ≤ 4 * L₃ y ^ 2 / Δ := by
      have h1 : (sd * B) ^ 2 ≤ 4 * L₃ y ^ 2 := by
        rw [← hdiff_B]
        have hL2_le : L₂ y ^ 2 ≤ L₃ y ^ 2 :=
          le_trans (le_add_of_nonneg_right (mul_nonneg hε₁_pos.le (sq_nonneg u))) hL_pos.le
        have hid : (L₃ y - L₂ y) ^ 2 = 2 * L₃ y ^ 2 + 2 * L₂ y ^ 2 - (L₃ y + L₂ y) ^ 2 := by ring
        linarith [sq_nonneg (L₃ y + L₂ y)]
      rw [mul_pow, hsd_sq] at h1
      exact (le_div_iff₀ hΔ_pos).mpr (by linarith)
    have hnorm_le : ‖y - diseaseFreeEquilibrium ω γ μ₁‖ ≤ r₀ := by
      simpa [mem_closedBall, dist_eq_norm] using hy
    have hu_abs : |u| ≤ r₀ := by
      have h0 := PiLp.norm_apply_le (y - diseaseFreeEquilibrium ω γ μ₁) 0
      simpa [u, s₀, c] using h0.trans hnorm_le
    have hB_abs : |B| ≤ r₀ := by
      have h2 := PiLp.norm_apply_le (y - diseaseFreeEquilibrium ω γ μ₁) 2
      simpa [B] using h2.trans hnorm_le
    have hf0 : lepraField ω β γ μ₁ δ α μ₂ d y 0 = -c * u - β * s₀ * B - β * u * B := by
      rw [lepraField_apply_zero]
      have hcω : c * s₀ = ω := mul_div_cancel₀ ω hγμ₁.ne'
      dsimp only [u, B, c] at hcω ⊢; linarith
    have hf1 : lepraField ω β γ μ₁ δ α μ₂ d y 1 = (-a * I + β * s₀ * B) + β * u * B := by
      rw [lepraField_apply_one]; dsimp only [u, I, B, a]; ring
    have hf2 : lepraField ω β γ μ₁ δ α μ₂ d y 2 = α * I - b * B := by
      rw [lepraField_apply_two]; dsimp only [I, B, b]; ring
    have hL₃_f : L₃ (lepraField ω β γ μ₁ δ α μ₂ d y) = lam₃ * L₃ y + α * β * u * B := by
      change α * lepraField ω β γ μ₁ δ α μ₂ d y 1 +
          (a + lam₃) * lepraField ω β γ μ₁ δ α μ₂ d y 2 = lam₃ * L₃ y + α * β * u * B
      rw [hf1, hf2, hL₃_val]
      linear_combination B * (hαβs₀ - hquad₃)
    have hL₂_f : L₂ (lepraField ω β γ μ₁ δ α μ₂ d y) = lam₂ * L₂ y + α * β * u * B := by
      change α * lepraField ω β γ μ₁ δ α μ₂ d y 1 +
          (a + lam₂) * lepraField ω β γ μ₁ δ α μ₂ d y 2 = lam₂ * L₂ y + α * β * u * B
      rw [hf1, hf2, hL₂_val]
      linear_combination B * (hαβs₀ - hquad₂)
    have hVf : V' y (lepraField ω β γ μ₁ δ α μ₂ d y) =
        lam₃ * L₃ y ^ 2 + (-lam₂) * L₂ y ^ 2 + ε₁ * c * u ^ 2 +
          ε₁ * β * s₀ * u * B + α * β * sd * u * B ^ 2 + ε₁ * β * u ^ 2 * B := by
      change L₃ y * L₃ (lepraField ω β γ μ₁ δ α μ₂ d y) -
          L₂ y * L₂ (lepraField ω β γ μ₁ δ α μ₂ d y) -
          ε₁ * u * lepraField ω β γ μ₁ δ α μ₂ d y 0 = _
      rw [hL₃_f, hL₂_f, hf0]
      linear_combination (α * β * u * B) * hdiff_B
    have hcross : -(ε₁ * β ^ 2 * s₀ ^ 2 / (4 * c)) * B ^ 2 ≤
        ε₁ * c * u ^ 2 + ε₁ * β * s₀ * u * B := by
      have hsq : 0 ≤ ε₁ * (c * u + β * s₀ * B / 2) ^ 2 / c := by positivity
      have hexp : ε₁ * (c * u + β * s₀ * B / 2) ^ 2 / c =
          ε₁ * c * u ^ 2 + ε₁ * β * s₀ * u * B + ε₁ * β ^ 2 * s₀ ^ 2 / (4 * c) * B ^ 2 := by
        field_simp [hγμ₁.ne']; ring
      linarith
    have hcross2 : -(lam₃ / 4) * L₃ y ^ 2 ≤ -(ε₁ * β ^ 2 * s₀ ^ 2 / (4 * c)) * B ^ 2 := by
      have h1 : ε₁ * β ^ 2 * s₀ ^ 2 / (4 * c) * B ^ 2 ≤
          (ε₁ * β ^ 2 * s₀ ^ 2 / (4 * c)) * (4 * L₃ y ^ 2 / Δ) :=
        mul_le_mul_of_nonneg_left hB_sq (by positivity)
      have h2 : ε₁ * β ^ 2 * s₀ ^ 2 / (4 * c) * (4 * L₃ y ^ 2 / Δ) =
          (ε₁ * β ^ 2 * s₀ ^ 2 / (c * Δ)) * L₃ y ^ 2 := by
        field_simp [hγμ₁.ne', hΔ_pos.ne']
      have h3 : ε₁ * β ^ 2 * s₀ ^ 2 / (c * Δ) ≤ lam₃ / 4 := by
        rw [div_le_iff₀ (mul_pos hγμ₁ hΔ_pos)]
        have hε_mul := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * β ^ 2 * s₀ ^ 2)).mp hε₁_le
        linarith
      have hmul : (ε₁ * β ^ 2 * s₀ ^ 2 / (c * Δ)) * L₃ y ^ 2 ≤ (lam₃ / 4) * L₃ y ^ 2 :=
        mul_le_mul_of_nonneg_right h3 hL₃_sq_pos.le
      linarith [h1, h2, hmul]
    have hnonlin1 : -(4 * α * β / sd * r₀) * L₃ y ^ 2 ≤ α * β * sd * u * B ^ 2 := by
      have h1 : -r₀ ≤ u := (abs_le.mp hu_abs).1
      have h2 : -(α * β * sd * r₀ * B ^ 2) ≤ α * β * sd * u * B ^ 2 := by
        calc -(α * β * sd * r₀ * B ^ 2) = (α * β * sd * B ^ 2) * (-r₀) := by ring
          _ ≤ (α * β * sd * B ^ 2) * u := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = α * β * sd * u * B ^ 2 := by ring
      have h3 : α * β * sd * r₀ * B ^ 2 ≤ α * β * sd * r₀ * (4 * L₃ y ^ 2 / Δ) :=
        mul_le_mul_of_nonneg_left hB_sq (by positivity)
      have h4 : α * β * sd * r₀ * (4 * L₃ y ^ 2 / Δ) = (4 * α * β / sd * r₀) * L₃ y ^ 2 := by
        rw [← hsd_sq]; field_simp [hsd_pos.ne']
      linarith
    have hnonlin2 : -(β * r₀) * L₃ y ^ 2 ≤ ε₁ * β * u ^ 2 * B := by
      have h1 : -r₀ ≤ B := (abs_le.mp hB_abs).1
      have h2 : -(β * (ε₁ * u ^ 2) * r₀) ≤ ε₁ * β * u ^ 2 * B := by
        calc -(β * (ε₁ * u ^ 2) * r₀) = (β * ε₁ * u ^ 2) * (-r₀) := by ring
          _ ≤ (β * ε₁ * u ^ 2) * B := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = ε₁ * β * u ^ 2 * B := by ring
      have hεu : ε₁ * u ^ 2 ≤ L₃ y ^ 2 :=
        le_trans (le_add_of_nonneg_left (sq_nonneg _)) hL_pos.le
      have h3 : β * (ε₁ * u ^ 2) * r₀ ≤ β * L₃ y ^ 2 * r₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεu hβ.le) hr₀_pos.le
      linarith
    have hrad : (4 * α * β / sd + β) * r₀ ≤ lam₃ / 4 := by
      have hpos : 0 < 4 * (4 * α * β / sd + β) := by positivity
      have := (le_div_iff₀ hpos).mp hr₀_le
      linarith
    have hrad_sq : (4 * α * β / sd + β) * r₀ * L₃ y ^ 2 ≤ (lam₃ / 4) * L₃ y ^ 2 :=
      mul_le_mul_of_nonneg_right hrad hL₃_sq_pos.le
    have hquad2_nn : 0 ≤ (-lam₂) * L₂ y ^ 2 :=
      mul_nonneg (neg_nonneg.mpr hlam₂_neg.le) (sq_nonneg _)
    have hpos_lead : 0 < (lam₃ / 2) * L₃ y ^ 2 := mul_pos (half_pos hlam₃_pos) hL₃_sq_pos
    rw [hVf]; linarith
  · intro δ hδ
    let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, -(a + lam₂), α]
    let t : ℝ := δ / (2 * (‖v‖ + 1))
    have ht : 0 < t := div_pos hδ (by positivity)
    let y₀ : EuclideanSpace ℝ (Fin 3) := diseaseFreeEquilibrium ω γ μ₁ + t • v
    have hy₀_pos : y₀ ∈ positiveOrthant := by
      rw [mem_positiveOrthant_iff_coords]
      refine ⟨?_, ?_, ?_⟩
      · change 0 < (diseaseFreeEquilibrium ω γ μ₁ + t • v) 0
        rw [PiLp.add_apply, diseaseFreeEquilibrium_apply_zero, PiLp.smul_apply, smul_eq_mul,
          show v 0 = 0 from rfl, mul_zero, add_zero]
        exact hs₀
      · change 0 < (diseaseFreeEquilibrium ω γ μ₁ + t • v) 1
        rw [PiLp.add_apply, diseaseFreeEquilibrium_apply_one, PiLp.smul_apply, smul_eq_mul,
          zero_add, show v 1 = -(a + lam₂) from rfl]
        exact mul_pos ht (by linarith [hq₂_neg])
      · change 0 < (diseaseFreeEquilibrium ω γ μ₁ + t • v) 2
        rw [PiLp.add_apply, diseaseFreeEquilibrium_apply_two, PiLp.smul_apply, smul_eq_mul,
          zero_add, show v 2 = α from rfl]
        exact mul_pos ht hα
    refine ⟨y₀, ⟨?_, positiveOrthant_subset_nonnegOrthant hy₀_pos⟩, ?_⟩
    · rw [mem_ball, dist_eq_norm, show y₀ - diseaseFreeEquilibrium ω γ μ₁ = t • v by simp [y₀],
        norm_smul, Real.norm_of_nonneg ht.le]
      have hden : 0 < 2 * (‖v‖ + 1) := by positivity
      calc t * ‖v‖ = δ * (‖v‖ / (2 * (‖v‖ + 1))) := by dsimp only [t]; ring
        _ < δ * 1 := mul_lt_mul_of_pos_left ((div_lt_one hden).mpr (by linarith [norm_nonneg v])) hδ
        _ = δ := mul_one δ
    · have hy0 : y₀ 0 - s₀ = 0 := by
        change (diseaseFreeEquilibrium ω γ μ₁ + t • v) 0 - s₀ = 0; simp [v, s₀, c]
      have hL₂_y0 : L₂ y₀ = 0 := by simp [L₂, p1, p2, y₀, v]; ring
      have hL₃_y0 : L₃ y₀ = t * α * sd := by
        simp [L₃, p1, p2, y₀, v]; linear_combination t * α * hlam_diff
      dsimp only [V]
      rw [hy0, hL₂_y0, hL₃_y0, show (1 / 2 : ℝ) * ((t * α * sd) ^ 2 - 0 ^ 2 - ε₁ * 0 ^ 2) =
          (1 / 2 : ℝ) * (t * α * sd) ^ 2 by ring]
      positivity

/-- **Section 3.4 Instability (`main.tex` L364–366)**: when $\mathcal{R}_0 > 1$, $E_0$ is not
Lyapunov stable in $\mathbb{R}^3$. -/
theorem dfe_not_isLyapunovStable {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hω : 0 < ω) (hβ : 0 < β) (hα : 0 < α)
    (hγμ₁ : 0 < γ + μ₁) (hδμ₁ : 0 < δ + μ₁) (hyμ₂ : 0 < cytokineRemovalSum d + μ₂)
    (hR : 1 < basicReproductionNumber ω β γ μ₁ δ α μ₂ d) :
    ¬ ODE.IsLyapunovStable (lepraField ω β γ μ₁ δ α μ₂ d) (diseaseFreeEquilibrium ω γ μ₁) :=
  ODE.not_isLyapunovStable_of_not_isLyapunovStableIn
    (diseaseFreeEquilibrium_mem_nonnegOrthant hω.le hγμ₁.le)
    (dfe_not_isLyapunovStableIn_nonnegOrthant hω hβ hα hγμ₁ hδμ₁ hyμ₂ hR)

/-- Erratum witness (`main.tex` L330/L336): the printed characteristic polynomial replacing
$\delta + \mu_1$ by $\gamma + \mu_1$ differs from `(dfeJacobian ...).charpoly` whenever
$\delta \neq \gamma$. -/
theorem dfeJacobian_charpoly_ne_printed {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hγμ₁ : γ + μ₁ ≠ 0) (hδμ₁ : δ + μ₁ ≠ 0) (hyμ₂ : cytokineRemovalSum d + μ₂ ≠ 0)
    (hδγ : δ ≠ γ) :
    (dfeJacobian ω β γ μ₁ δ α μ₂ d).charpoly ≠
      (X + C (γ + μ₁)) *
        (X ^ 2 + C ((γ + μ₁) + (cytokineRemovalSum d + μ₂)) * X +
          C ((γ + μ₁) * (cytokineRemovalSum d + μ₂) *
            (1 - basicReproductionNumber ω β γ μ₁ δ α μ₂ d))) := by
  rw [dfeJacobian_charpoly hγμ₁ hδμ₁ hyμ₂]
  intro heq
  have hfac : X ^ 2 + C ((δ + μ₁) + (cytokineRemovalSum d + μ₂)) * X +
      C ((δ + μ₁) * (cytokineRemovalSum d + μ₂) *
        (1 - basicReproductionNumber ω β γ μ₁ δ α μ₂ d)) =
      X ^ 2 + C ((γ + μ₁) + (cytokineRemovalSum d + μ₂)) * X +
        C ((γ + μ₁) * (cytokineRemovalSum d + μ₂) *
          (1 - basicReproductionNumber ω β γ μ₁ δ α μ₂ d)) :=
    mul_left_cancel₀ (by
      intro h0
      have h1 := congrArg (fun p : ℝ[X] ↦ p.coeff 1) h0
      simp at h1) heq
  have hc1 := congrArg (fun p : ℝ[X] ↦ p.coeff 1) hfac
  simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at hc1
  norm_num at hc1
  exact hδγ (by linarith)

/-- Concrete Table 2 witness (`main.tex` L556) for the L330/L336 characteristic-polynomial
mismatch with $\mathcal{R}_0 < 1$. -/
theorem table2_dfe_charpoly_ne_printed :
    let d : Fin 7 → ℝ := fun _ ↦ 0.0003 / 7
    0 < basicReproductionNumber 1.090 0.44 0.01795 0.0018 0.2681 0.0063 0.57 d ∧
      basicReproductionNumber 1.090 0.44 0.01795 0.0018 0.2681 0.0063 0.57 d < 1 ∧
      (dfeJacobian 1.090 0.44 0.01795 0.0018 0.2681 0.0063 0.57 d).charpoly ≠
        (X + C (0.01795 + 0.0018)) *
          (X ^ 2 + C ((0.01795 + 0.0018) + (cytokineRemovalSum d + 0.57)) * X +
            C ((0.01795 + 0.0018) * (cytokineRemovalSum d + 0.57) *
              (1 - basicReproductionNumber 1.090 0.44 0.01795 0.0018 0.2681 0.0063 0.57 d))) := by
  intro d
  have hy : cytokineRemovalSum d = 0.0003 := by
    rw [cytokineRemovalSum_def]; simp [d]; norm_num
  refine ⟨?_, ?_, dfeJacobian_charpoly_ne_printed (by norm_num) (by norm_num) (by rw [hy]; norm_num)
    (by norm_num)⟩
  · rw [basicReproductionNumber_def, hy]; norm_num
  · rw [basicReproductionNumber_def, hy]; norm_num

/-- Erratum witness (`main.tex` L353): for $A > 0$, $D > 0$, $\mathcal{R}_0 < 1$ with positive
discriminant, BOTH printed Sub-case (a) roots $A \pm \sqrt{A^2 + 4(\mathcal{R}_0 - 1)D}$ are
strictly positive (contradicting the printed claim "which are less than zero"). -/
theorem printed_subcase_a_roots_pos {A D R₀ : ℝ}
    (hA : 0 < A) (hD : 0 < D) (hR : R₀ < 1) (hdisc : 0 < A ^ 2 + 4 * (R₀ - 1) * D) :
    0 < A + Real.sqrt (A ^ 2 + 4 * (R₀ - 1) * D) ∧
      0 < A - Real.sqrt (A ^ 2 + 4 * (R₀ - 1) * D) := by
  have hsq : Real.sqrt (A ^ 2 + 4 * (R₀ - 1) * D) < A := by
    calc Real.sqrt (A ^ 2 + 4 * (R₀ - 1) * D)
        < Real.sqrt (A ^ 2) := Real.sqrt_lt_sqrt hdisc.le (by nlinarith)
      _ = A := Real.sqrt_sq hA.le
  exact ⟨by linarith [Real.sqrt_nonneg (A ^ 2 + 4 * (R₀ - 1) * D)], by linarith⟩

/-- Concrete Table 2 witness (`main.tex` L353, L556) showing that both printed Sub-case (a)
expressions $A \pm \sqrt{A^2 + 4(\mathcal{R}_0 - 1)D}$ are strictly positive while
$\mathcal{R}_0 < 1$. -/
theorem table2_printed_subcase_a_roots_pos :
    let d : Fin 7 → ℝ := fun _ ↦ 0.0003 / 7
    let R₀ := basicReproductionNumber 1.090 0.44 0.01795 0.0018 0.2681 0.0063 0.57 d
    let A := (0.2681 + 0.0018) + (cytokineRemovalSum d + 0.57)
    let D := (0.2681 + 0.0018) * (cytokineRemovalSum d + 0.57)
    R₀ < 1 ∧ 0 < A ^ 2 + 4 * (R₀ - 1) * D ∧
      0 < A + Real.sqrt (A ^ 2 + 4 * (R₀ - 1) * D) ∧
      0 < A - Real.sqrt (A ^ 2 + 4 * (R₀ - 1) * D) := by
  intro d R₀ A D
  have hy : cytokineRemovalSum d = 0.0003 := by
    rw [cytokineRemovalSum_def]; simp [d]; norm_num
  have hR : R₀ < 1 := by dsimp only [R₀]; rw [basicReproductionNumber_def, hy]; norm_num
  have hA : 0 < A := by dsimp only [A]; rw [hy]; norm_num
  have hD : 0 < D := by dsimp only [D]; rw [hy]; norm_num
  have hdisc : 0 < A ^ 2 + 4 * (R₀ - 1) * D := by
    dsimp only [A, D, R₀]; rw [basicReproductionNumber_def, hy]; norm_num
  obtain ⟨hp, hm⟩ := printed_subcase_a_roots_pos hA hD hR hdisc
  exact ⟨hR, hdisc, hp, hm⟩

/-! ### Section 3.4: Global Asymptotic Stability of $E_0$ (`main.tex` L368–377) -/

/-- Exact time derivative of the Korobeinikov Lyapunov function `dfeLyapunov` along any solution
of `lepraField` with $S(t) > 0$ (`main.tex` L373). -/
theorem hasDerivAt_dfeLyapunov {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hω : 0 < ω) (hγμ₁ : 0 < γ + μ₁) (hδμ₁ : 0 < δ + μ₁)
    (hα : 0 < α) (hyμ₂ : 0 < cytokineRemovalSum d + μ₂)
    (hx : HasDerivAt x (lepraField ω β γ μ₁ δ α μ₂ d (x t)) t)
    (hS : 0 < x t 0) :
    HasDerivAt (fun s ↦ dfeLyapunov ω γ μ₁ δ α (x s))
      (ω * (2 - x t 0 / (ω / (γ + μ₁)) - (ω / (γ + μ₁)) / x t 0) +
        ((δ + μ₁) * (cytokineRemovalSum d + μ₂) / α) *
          (basicReproductionNumber ω β γ μ₁ δ α μ₂ d - 1) * x t 2) t := by
  set s₀ := ω / (γ + μ₁)
  have hs₀ : 0 < s₀ := div_pos hω hγμ₁
  have h0 := coord_hasDerivAt hx 0
  have h1 := coord_hasDerivAt hx 1
  have h2 := coord_hasDerivAt hx 2
  have hdiv : HasDerivAt (fun s ↦ x s 0 / s₀) (lepraField ω β γ μ₁ δ α μ₂ d (x t) 0 / s₀) t :=
    h0.div_const s₀
  have hlog : HasDerivAt (fun s ↦ Real.log (x s 0 / s₀))
      ((lepraField ω β γ μ₁ δ α μ₂ d (x t) 0 / s₀) / (x t 0 / s₀)) t :=
    hdiv.log (div_pos hS hs₀).ne'
  have hU : HasDerivAt (fun s ↦ s₀ * (x s 0 / s₀ - Real.log (x s 0 / s₀)) +
      x s 1 + ((δ + μ₁) / α) * x s 2)
      (s₀ * (lepraField ω β γ μ₁ δ α μ₂ d (x t) 0 / s₀ -
          (lepraField ω β γ μ₁ δ α μ₂ d (x t) 0 / s₀) / (x t 0 / s₀)) +
        lepraField ω β γ μ₁ δ α μ₂ d (x t) 1 +
        ((δ + μ₁) / α) * lepraField ω β γ μ₁ δ α μ₂ d (x t) 2) t :=
    (((hdiv.sub hlog).const_mul s₀).add h1).add (h2.const_mul ((δ + μ₁) / α))
  have heq : (fun s ↦ dfeLyapunov ω γ μ₁ δ α (x s)) =
      fun s ↦ s₀ * (x s 0 / s₀ - Real.log (x s 0 / s₀)) + x s 1 + ((δ + μ₁) / α) * x s 2 :=
    funext fun s ↦ dfeLyapunov_def ω γ μ₁ δ α (x s)
  rw [heq]
  refine hU.congr_deriv ?_
  simp only [lepraField_apply_zero, lepraField_apply_one, lepraField_apply_two,
    basicReproductionNumber_def, s₀]
  field_simp [hω.ne', hγμ₁.ne', hδμ₁.ne', hα.ne', hyμ₂.ne', hS.ne']
  ring

/-- Erratum witness (`main.tex` L374): at $(S_0, I, 0)$ (even with $I > 0$ and $\mathcal{R}_0 < 1$),
both terms of $dU/dt$ vanish, falsifying the literal strict inequalities
$2 - S/S_0 - S_0/S < 0$ and $dU/dt < 0$ printed in `main.tex` L374. -/
theorem dfeLyapunov_deriv_eq_zero_at_S0_B0 {ω β γ μ₁ δ α μ₂ I : ℝ} {d : Fin 7 → ℝ}
    (hω : ω ≠ 0) (hγμ₁ : γ + μ₁ ≠ 0) :
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![ω / (γ + μ₁), I, 0]
    let s₀ := ω / (γ + μ₁)
    2 - x 0 / s₀ - s₀ / x 0 = 0 ∧
      ω * (2 - x 0 / s₀ - s₀ / x 0) +
        ((δ + μ₁) * (cytokineRemovalSum d + μ₂) / α) *
          (basicReproductionNumber ω β γ μ₁ δ α μ₂ d - 1) * x 2 = 0 := by
  intro x s₀
  have hs₀ : s₀ ≠ 0 := div_ne_zero hω hγμ₁
  have hx0 : x 0 = s₀ := rfl
  have hx2 : x 2 = 0 := rfl
  rw [hx0, hx2, div_self hs₀]
  exact ⟨by ring, by ring⟩

/-- **Section 3.4 Global Asymptotic Stability (`main.tex` L377)**: when $\mathcal{R}_0 < 1$, the
disease-free equilibrium $E_0$ is globally asymptotically stable in `ODE.nonnegOrthant (Fin 3)`. -/
theorem dfe_globallyAsymptoticallyStableIn {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hω : 0 < ω) (hβ : 0 < β) (hα : 0 < α)
    (hγμ₁ : 0 < γ + μ₁) (hδμ₁ : 0 < δ + μ₁) (hyμ₂ : 0 < cytokineRemovalSum d + μ₂)
    (hR : basicReproductionNumber ω β γ μ₁ δ α μ₂ d < 1) :
    ODE.IsGloballyAsymptoticallyStableIn (lepraField ω β γ μ₁ δ α μ₂ d)
      (ODE.nonnegOrthant (Fin 3)) (diseaseFreeEquilibrium ω γ μ₁) := by
  refine ⟨diseaseFreeEquilibrium_mem_nonnegOrthant hω.le hγμ₁.le,
    (dfe_locallyAsymptoticallyStable hγμ₁ hδμ₁ hyμ₂ hR).isLyapunovStable, fun x hx hx₀ ↦ ?_⟩
  set f := lepraField ω β γ μ₁ δ α μ₂ d
  set s₀ := ω / (γ + μ₁)
  have hs₀ : 0 < s₀ := div_pos hω hγμ₁
  have hbox : ∀ t ∈ Ici (0 : ℝ), x t ∈ invariantCompactBox ω γ μ₁ δ α μ₂ d (x 0) :=
    boundedness_global hω.le hβ.le hα.le hγμ₁ hδμ₁ hyμ₂ hx₀ hx
  let k : ℝ := min (γ + μ₁) (δ + μ₁)
  let M_SI : ℝ := max (x 0 0 + x 0 1) (ω / k)
  let M_B : ℝ := max (x 0 2) (α * M_SI / (cytokineRemovalSum d + μ₂))
  have hM_B_nn : 0 ≤ M_B := (hx₀ 2).trans (le_max_left _ _)
  let q : ℝ := β * M_B + (γ + μ₁)
  have hq : 0 < q := by positivity
  have hS_lower : ∀ t ≥ (0 : ℝ),
      x 0 0 * Real.exp (-q * t) + (ω / q) * (1 - Real.exp (-q * t)) ≤ x t 0 := fun t ht ↦ by
    have hV_cont : ContinuousOn (fun s ↦ -x s 0) (Ici 0) :=
      ((EuclideanSpace.proj 0).continuous.comp_continuousOn hx.continuousOn).neg
    have hV_deriv : ∀ s ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun r ↦ -x r 0) (-f (x s) 0) (Ici s) s := fun s hs ↦
      (coord_hasDerivWithinAt_Ici (hx.hasDerivWithinAt_Ici hs) 0).neg
    have hle : ∀ s ∈ Ici (0 : ℝ), -f (x s) 0 ≤ -q * (-x s 0) + (-ω) := fun s hs ↦ by
      have hsbox := (mem_invariantCompactBox_iff).mp (hbox s hs)
      simp only [f, lepraField_apply_zero, q]
      nlinarith [mul_nonneg hβ.le hsbox.1.1, hsbox.2.2.2]
    have hbound := ODE.le_affine_exp_of_hasDerivWithinAt_le hq hV_cont hV_deriv hle ht
    rw [sub_zero, neg_div] at hbound; linarith
  let m : ℝ := (ω / q) * (1 - Real.exp (-q))
  have hm_pos : 0 < m :=
    mul_pos (div_pos hω hq) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hq)))
  let m₀ : ℝ := min (m / 2) (s₀ / 2)
  have hm₀_pos : 0 < m₀ := lt_min (half_pos hm_pos) (half_pos hs₀)
  have hm₀_lt_s₀ : m₀ < s₀ := (min_le_right _ _).trans_lt (half_lt_self hs₀)
  let xs : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ x (t + 1)
  have hxs_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt xs (f (xs t)) t := fun t ht ↦ by
    have h1 := (hx.hasDerivAt (by linarith)).scomp t ((hasDerivAt_id' t).add_const 1)
    rw [one_smul] at h1; exact h1
  have hxs_S : ∀ t ≥ (0 : ℝ), m ≤ xs t 0 := fun t ht ↦ by
    have ht1 : 0 ≤ t + 1 := by linarith
    have hexp_le : Real.exp (-q * (t + 1)) ≤ Real.exp (-q) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h1 := hS_lower (t + 1) ht1
    nlinarith [mul_nonneg (hx₀ 0) (Real.exp_pos (-q * (t + 1))).le, div_pos hω hq]
  have hxs_nn : ∀ t ≥ (0 : ℝ), 0 ≤ xs t 1 ∧ 0 ≤ xs t 2 := fun t ht ↦ by
    have hb := (mem_invariantCompactBox_iff).mp (hbox (t + 1) (mem_Ici.mpr (by linarith)))
    exact ⟨hb.2.1.1, hb.2.2.1⟩
  let V : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦
    regVolterra s₀ m₀ (y 0) + |y 1| + ((δ + μ₁) / α) * |y 2|
  let W : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦
    ω * (max (y 0) m₀ / s₀ + s₀ / max (y 0) m₀ - 2) +
      ((δ + μ₁) * (cytokineRemovalSum d + μ₂) / α) *
        (1 - basicReproductionNumber ω β γ μ₁ δ α μ₂ d) * |y 2|
  let vd : ℝ → ℝ := fun t ↦
    ω * (2 - xs t 0 / s₀ - s₀ / xs t 0) +
      ((δ + μ₁) * (cytokineRemovalSum d + μ₂) / α) *
        (basicReproductionNumber ω β γ μ₁ δ α μ₂ d - 1) * xs t 2
  have hV_cont : Continuous V :=
    ((continuous_regVolterra hs₀ hm₀_pos).comp (EuclideanSpace.proj 0).continuous).add
      ((EuclideanSpace.proj 1).continuous.abs) |>.add
      (continuous_const.mul (EuclideanSpace.proj 2).continuous.abs)
  have hW_cont : Continuous W := by
    have hmax : Continuous fun y : EuclideanSpace ℝ (Fin 3) ↦ max (y 0) m₀ :=
      (EuclideanSpace.proj 0).continuous.max continuous_const
    have hne : ∀ y : EuclideanSpace ℝ (Fin 3), max (y 0) m₀ ≠ 0 :=
      fun y ↦ (lt_of_lt_of_le hm₀_pos (le_max_right (y 0) m₀)).ne'
    exact (continuous_const.mul (((hmax.div_const s₀).add (continuous_const.div hmax hne)).sub
      continuous_const)).add (continuous_const.mul (EuclideanSpace.proj 2).continuous.abs)
  have hW_nonneg : ∀ y, 0 ≤ W y := fun y ↦ by
    have hu : 0 < max (y 0) m₀ / s₀ :=
      div_pos (lt_of_lt_of_le hm₀_pos (le_max_right (y 0) m₀)) hs₀
    have ht1 : 0 ≤ max (y 0) m₀ / s₀ + s₀ / max (y 0) m₀ - 2 := by
      have hinv : s₀ / max (y 0) m₀ = (max (y 0) m₀ / s₀)⁻¹ := by rw [inv_div]
      rw [hinv]; linarith [two_sub_add_inv_nonpos hu]
    have ht2 : 0 ≤ ((δ + μ₁) * (cytokineRemovalSum d + μ₂) / α) *
        (1 - basicReproductionNumber ω β γ μ₁ δ α μ₂ d) * |y 2| := by
      have : 0 < 1 - basicReproductionNumber ω β γ μ₁ δ α μ₂ d := sub_pos.mpr hR
      positivity
    dsimp only [W]; linarith [mul_nonneg hω.le ht1]
  have hbdd : Bornology.IsBounded {y : EuclideanSpace ℝ (Fin 3) | V y ≤ V (xs 0)} := by
    set C := V (xs 0)
    have hC_nn : 0 ≤ C := by
      dsimp only [C, V]
      linarith [regVolterra_ge hs₀ hm₀_pos (u := xs 0 0), abs_nonneg (xs 0 1),
        mul_nonneg (div_pos hδμ₁ hα).le (abs_nonneg (xs 0 2))]
    let M0 : ℝ := max (C - s₀ + m₀) (2 * (C + s₀ * Real.log 2))
    let M : ℝ := max (max M0 C) (α / (δ + μ₁) * C)
    have hM_nn : 0 ≤ M := le_trans (le_trans hC_nn (le_max_right M0 C)) (le_max_left _ _)
    refine isBounded_of_coord_abs_le hM_nn fun y hy ↦ ?_
    rw [mem_ofPred_eq] at hy
    have hge0 := regVolterra_ge hs₀ hm₀_pos (u := y 0)
    have hr0 : regVolterra s₀ m₀ (y 0) ≤ C := by
      dsimp only [V] at hy
      linarith [abs_nonneg (y 1), mul_nonneg (div_pos hδμ₁ hα).le (abs_nonneg (y 2))]
    have hy0 : |y 0| ≤ M :=
      (abs_le_of_regVolterra_le hs₀ hm₀_pos hr0).trans
        ((le_max_left M0 C).trans (le_max_left _ _))
    have hy1 : |y 1| ≤ M := by
      have : |y 1| ≤ C := by
        dsimp only [V] at hy
        linarith [hge0, mul_nonneg (div_pos hδμ₁ hα).le (abs_nonneg (y 2))]
      exact this.trans ((le_max_right M0 C).trans (le_max_left _ _))
    have hy2 : |y 2| ≤ M := by
      have h2 : ((δ + μ₁) / α) * |y 2| ≤ C := by
        dsimp only [V] at hy; linarith [hge0, abs_nonneg (y 1)]
      have h3 : |y 2| ≤ α / (δ + μ₁) * C := by
        have := mul_le_mul_of_nonneg_left h2 (div_pos hα hδμ₁).le
        field_simp [hδμ₁.ne', hα.ne'] at this ⊢; linarith
      exact h3.trans (le_max_right _ _)
    exact ⟨hy0, hy1, hy2⟩
  have hV_eq (u : ℝ) (hu : 0 ≤ u) : V (xs u) = dfeLyapunov ω γ μ₁ δ α (xs u) := by
    have hge : m₀ ≤ xs u 0 :=
      ((min_le_left _ _).trans (half_le_self hm_pos.le)).trans (hxs_S u hu)
    dsimp only [V]
    rw [regVolterra_eq_of_ge hge, abs_of_nonneg (hxs_nn u hu).1,
      abs_of_nonneg (hxs_nn u hu).2, dfeLyapunov_def]
  have hVd : ∀ t ≥ (0 : ℝ), HasDerivWithinAt (V ∘ xs) (vd t) (Ici t) t := fun t ht ↦ by
    have hS_pos : 0 < xs t 0 := lt_of_lt_of_le hm_pos (hxs_S t ht)
    have hU := (hasDerivAt_dfeLyapunov hω hγμ₁ hδμ₁ hα hyμ₂
      (hxs_deriv t ht) hS_pos).hasDerivWithinAt (s := Ici t)
    exact hU.congr (fun s hs ↦ hV_eq s (ht.trans hs)) (hV_eq t ht)
  have hVd_le : ∀ t ≥ (0 : ℝ), vd t ≤ -W (xs t) := fun t ht ↦ by
    have hge : m₀ ≤ xs t 0 := ((min_le_left _ _).trans (half_le_self hm_pos.le)).trans (hxs_S t ht)
    dsimp only [vd, W]
    rw [max_eq_left hge, abs_of_nonneg (hxs_nn t ht).2]
    linarith
  have hinv : ∀ z : ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ t ≥ (0 : ℝ), HasDerivAt z (f (z t)) t) →
      (∀ t ≥ (0 : ℝ), z t ∈ {y | V y ≤ V (xs 0) ∧ W y = 0}) →
      ∀ t ≥ (0 : ℝ), z t = diseaseFreeEquilibrium ω γ μ₁ := fun z hz_deriv hz_in ↦ by
    have hz_S_B : ∀ t ≥ (0 : ℝ), z t 0 = s₀ ∧ z t 2 = 0 := fun t ht ↦ by
      have hWz : W (z t) = 0 := (hz_in t ht).2
      have hu : 0 < max (z t 0) m₀ / s₀ :=
        div_pos (lt_of_lt_of_le hm₀_pos (le_max_right _ _)) hs₀
      have ht1 : 0 ≤ max (z t 0) m₀ / s₀ + s₀ / max (z t 0) m₀ - 2 := by
        have hinv : s₀ / max (z t 0) m₀ = (max (z t 0) m₀ / s₀)⁻¹ := by rw [inv_div]
        rw [hinv]; linarith [two_sub_add_inv_nonpos hu]
      have hc2 : 0 < ((δ + μ₁) * (cytokineRemovalSum d + μ₂) / α) *
          (1 - basicReproductionNumber ω β γ μ₁ δ α μ₂ d) :=
        mul_pos (by positivity) (sub_pos.mpr hR)
      have ht1_zero : max (z t 0) m₀ / s₀ + s₀ / max (z t 0) m₀ - 2 = 0 := by
        dsimp only [W] at hWz
        nlinarith [mul_nonneg hc2.le (abs_nonneg (z t 2))]
      have ht2_zero : |z t 2| = 0 := by
        dsimp only [W] at hWz
        nlinarith [mul_nonneg hω.le ht1]
      have hratio : max (z t 0) m₀ / s₀ = 1 := by
        rw [← add_inv_sub_two_eq_zero_iff hu, inv_div]; exact ht1_zero
      have hmax_eq : max (z t 0) m₀ = s₀ := (div_eq_one_iff_eq hs₀.ne').mp hratio
      have hz0 : z t 0 = s₀ := by
        rcases max_choice (z t 0) m₀ with h | h <;> linarith [hm₀_lt_s₀]
      exact ⟨hz0, abs_eq_zero.mp ht2_zero⟩
    intro t ht
    have hconst : HasDerivWithinAt (fun s ↦ z s 2) 0 (Ici t) t :=
      (hasDerivWithinAt_const t (Ici t) (0 : ℝ)).congr
        (fun s hs ↦ (hz_S_B s (ht.trans hs)).2) (hz_S_B t ht).2
    have hode : HasDerivWithinAt (fun s ↦ z s 2) (f (z t) 2) (Ici t) t :=
      (coord_hasDerivAt (hz_deriv t ht) 2).hasDerivWithinAt
    have hf2 : f (z t) 2 = 0 := (uniqueDiffWithinAt_Ici t).eq_deriv _ hode hconst
    simp only [f, lepraField_apply_two, (hz_S_B t ht).2, mul_zero, sub_zero] at hf2
    have hz1 : z t 1 = 0 := (mul_eq_zero.mp hf2).resolve_left hα.ne'
    ext i; fin_cases i <;>
      simp [(hz_S_B t ht).1, hz1, (hz_S_B t ht).2, s₀]
  have hlim_xs : Tendsto xs atTop (𝓝 (diseaseFreeEquilibrium ω γ μ₁)) :=
    ODE.tendsto_of_lasalle_of_isBounded ((contDiff_lepraField ω β γ μ₁ δ α μ₂ d).continuous)
      hxs_deriv hV_cont hbdd hW_cont hW_nonneg hVd hVd_le hinv
  have hshift : Tendsto (fun t : ℝ ↦ xs (t - 1)) atTop (𝓝 (diseaseFreeEquilibrium ω γ μ₁)) :=
    hlim_xs.comp (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
  exact hshift.congr fun t ↦ by simp [xs]

/-- Corollary of `dfe_globallyAsymptoticallyStableIn`: every global forward solution starting in
`positiveOrthant` converges to $E_0$ as $t \to +\infty$ whenever $\mathcal{R}_0 < 1$. -/
theorem dfe_tendsto_of_mem_positiveOrthant {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hω : 0 < ω) (hβ : 0 < β) (hα : 0 < α)
    (hγμ₁ : 0 < γ + μ₁) (hδμ₁ : 0 < δ + μ₁) (hyμ₂ : 0 < cytokineRemovalSum d + μ₂)
    (hR : basicReproductionNumber ω β γ μ₁ δ α μ₂ d < 1)
    (hx : ODE.IsGlobalForwardODESol (lepraField ω β γ μ₁ δ α μ₂ d) Set.univ (x 0) x)
    (hx₀ : x 0 ∈ positiveOrthant) :
    Tendsto x atTop (𝓝 (diseaseFreeEquilibrium ω γ μ₁)) :=
  (dfe_globallyAsymptoticallyStableIn hω hβ hα hγμ₁ hδμ₁ hyμ₂ hR).2.2 x hx
    (positiveOrthant_subset_nonnegOrthant hx₀)

/-! ### Section 3.5: Local Stability of $E^*$ (`main.tex` L380–399) -/

/-- Exact match between `lepraJacobian` evaluated at $E^*$ and `endemicJacobian`
(`main.tex` L386–391). -/
theorem lepraJacobian_endemicEquilibrium {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hβ : β ≠ 0) (hγμ₁ : γ + μ₁ ≠ 0) (hδμ₁ : δ + μ₁ ≠ 0)
    (hyμ₂ : cytokineRemovalSum d + μ₂ ≠ 0) :
    lepraJacobian β γ μ₁ δ α μ₂ d (endemicEquilibrium ω β γ μ₁ δ α μ₂ d) =
      endemicJacobian ω β γ μ₁ δ α μ₂ d := by
  have he2 := endemicEquilibrium_two_eq_reproduction hβ hγμ₁ hδμ₁ hyμ₂ (ω := ω) (α := α)
  rw [lepraJacobian_def, endemicJacobian_def]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val,
      Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      endemicEquilibrium_apply_zero, he2]
  · field_simp [hβ]; ring
  · by_cases hα : α = 0 <;> [simp [hα]; field_simp [hβ, hα]]
  · field_simp [hβ]
  · by_cases hα : α = 0 <;> [simp [hα]; field_simp [hβ, hα]]

/-- Fréchet derivative of `lepraField` at $E^*$ is the linear map of `endemicJacobian`. -/
theorem hasFDerivAt_lepraField_endemicEquilibrium {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hβ : β ≠ 0) (hγμ₁ : γ + μ₁ ≠ 0) (hδμ₁ : δ + μ₁ ≠ 0)
    (hyμ₂ : cytokineRemovalSum d + μ₂ ≠ 0) :
    HasFDerivAt (lepraField ω β γ μ₁ δ α μ₂ d)
      (Matrix.toEuclideanLin (endemicJacobian ω β γ μ₁ δ α μ₂ d)).toContinuousLinearMap
      (endemicEquilibrium ω β γ μ₁ δ α μ₂ d) := by
  rw [← lepraJacobian_endemicEquilibrium hβ hγμ₁ hδμ₁ hyμ₂]
  exact hasFDerivAt_lepraField ω β γ μ₁ δ α μ₂ d (endemicEquilibrium ω β γ μ₁ δ α μ₂ d)

/-- Exact cubic characteristic polynomial of `endemicJacobian` (`main.tex` L394 corrected). -/
theorem endemicJacobian_charpoly {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ} (hα : α ≠ 0) :
    (endemicJacobian ω β γ μ₁ δ α μ₂ d).charpoly =
      X ^ 3 +
        C ((γ + μ₁) * basicReproductionNumber ω β γ μ₁ δ α μ₂ d +
          (δ + μ₁) + (cytokineRemovalSum d + μ₂)) * X ^ 2 +
        C ((γ + μ₁) * basicReproductionNumber ω β γ μ₁ δ α μ₂ d *
          ((δ + μ₁) + (cytokineRemovalSum d + μ₂))) * X +
        C ((δ + μ₁) * (γ + μ₁) * (cytokineRemovalSum d + μ₂) *
          (basicReproductionNumber ω β γ μ₁ δ α μ₂ d - 1)) := by
  rw [Matrix.charpoly_fin_three_eq, Matrix.trace_fin_three, Matrix.det_fin_three,
    endemicJacobian_def]
  simp only [Matrix.of_apply, Matrix.cons_val]
  rw [sub_eq_add_neg (X ^ 3), ← neg_mul, ← map_neg, sub_eq_add_neg _ (C _), ← map_neg]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_) ?_
  · refine congrArg (· * X ^ 2) (congrArg C ?_); ring
  · refine congrArg (· * X) (congrArg C ?_); field_simp [hα]; ring
  · refine congrArg C ?_; field_simp [hα]; ring

/-- Routh–Hurwitz stability of `endemicJacobian` whenever $\mathcal{R}_0 > 1$. -/
theorem endemicJacobian_isHurwitzStable_of_reproduction_gt_one {ω β γ μ₁ δ α μ₂ : ℝ}
    {d : Fin 7 → ℝ} (hγμ₁ : 0 < γ + μ₁) (hδμ₁ : 0 < δ + μ₁)
    (hα : α ≠ 0) (hyμ₂ : 0 < cytokineRemovalSum d + μ₂)
    (hR : 1 < basicReproductionNumber ω β γ μ₁ δ α μ₂ d) :
    (endemicJacobian ω β γ μ₁ δ α μ₂ d).IsHurwitzStable := by
  set c := γ + μ₁
  set a := δ + μ₁
  set b := cytokineRemovalSum d + μ₂
  set R := basicReproductionNumber ω β γ μ₁ δ α μ₂ d
  have hR_pos : 0 < R := by linarith
  have ha₁ : 0 < c * R + a + b := by positivity
  have ha₂ : 0 < c * R * (a + b) := by positivity
  have ha₃ : 0 < a * c * b * (R - 1) := by
    have : 0 < R - 1 := sub_pos.mpr hR; positivity
  have hprod : a * c * b * (R - 1) < (c * R + a + b) * (c * R * (a + b)) := by
    have hdiff : (c * R + a + b) * (c * R * (a + b)) - a * c * b * (R - 1) =
        c ^ 2 * R ^ 2 * (a + b) + c * R * (a ^ 2 + a * b + b ^ 2) + a * b * c := by ring
    have hpos : 0 < c ^ 2 * R ^ 2 * (a + b) + c * R * (a ^ 2 + a * b + b ^ 2) + a * b * c := by
      positivity
    linarith
  exact Matrix.isHurwitzStable_fin_three_of_routhHurwitz (endemicJacobian_charpoly hα)
    ha₁ ha₂ ha₃ hprod

/-- **Section 3.5 Local Stability (`main.tex` L398)**: the endemic equilibrium $E^*$ is locally
asymptotically stable whenever $\mathcal{R}_0 > 1$. -/
theorem endemic_locallyAsymptoticallyStable {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hβ : 0 < β) (hα : 0 < α)
    (hγμ₁ : 0 < γ + μ₁) (hδμ₁ : 0 < δ + μ₁) (hyμ₂ : 0 < cytokineRemovalSum d + μ₂)
    (hR : 1 < basicReproductionNumber ω β γ μ₁ δ α μ₂ d) :
    ODE.IsLocallyAsymptoticallyStable (lepraField ω β γ μ₁ δ α μ₂ d)
      (endemicEquilibrium ω β γ μ₁ δ α μ₂ d) :=
  isLocallyAsymptoticallyStable_of_hasFDerivAt_matrix_isHurwitzStable
    (lepraField_endemicEquilibrium_eq_zero hβ.ne' hδμ₁.ne' hα.ne' hyμ₂.ne')
    (hasFDerivAt_lepraField_endemicEquilibrium hβ.ne' hγμ₁.ne' hδμ₁.ne' hyμ₂.ne')
    (endemicJacobian_isHurwitzStable_of_reproduction_gt_one hγμ₁ hδμ₁ hα.ne' hyμ₂ hR)

/-- Erratum witness (`main.tex` L394–395): with the printed $p = q = (\gamma + \mu_1)(y + \mu_2)$,
the printed characteristic polynomial differs from `(endemicJacobian ...).charpoly` whenever
$(\gamma + \mu_1)(y + \mu_2) \neq (\delta + \mu_1) + (y + \mu_2)$. -/
theorem endemicJacobian_charpoly_ne_printed {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hα : α ≠ 0)
    (hne : (γ + μ₁) * (cytokineRemovalSum d + μ₂) ≠ (δ + μ₁) + (cytokineRemovalSum d + μ₂)) :
    let p := (γ + μ₁) * (cytokineRemovalSum d + μ₂)
    let R := basicReproductionNumber ω β γ μ₁ δ α μ₂ d
    (endemicJacobian ω β γ μ₁ δ α μ₂ d).charpoly ≠
      X ^ 3 + C (p + (γ + μ₁) * R) * X ^ 2 + C (p * ((γ + μ₁) * R)) * X +
        C (p * (γ + μ₁) * (R - 1)) := by
  intro p R heq
  rw [endemicJacobian_charpoly hα] at heq
  have hc2 := congrArg (fun f : ℝ[X] ↦ f.coeff 2) heq
  simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at hc2
  norm_num at hc2
  exact hne (by dsimp only [p, R] at hc2; linarith)

/-- Concrete Table 3 witness (`main.tex` L394–395, L596) showing $\mathcal{R}_0 > 1$ and that the
printed L394–395 characteristic polynomial differs from `(endemicJacobian ...).charpoly`. -/
theorem table3_endemic_charpoly_ne_printed :
    let d : Fin 7 → ℝ := fun _ ↦ 0.3 / 7
    let p := (0.01795 + 0.00018) * (cytokineRemovalSum d + 0.57)
    let R := basicReproductionNumber 20.90 0.030 0.01795 0.00018 0.2681 0.2 0.57 d
    1 < R ∧
      (endemicJacobian 20.90 0.030 0.01795 0.00018 0.2681 0.2 0.57 d).charpoly ≠
        X ^ 3 + C (p + (0.01795 + 0.00018) * R) * X ^ 2 +
          C (p * ((0.01795 + 0.00018) * R)) * X +
          C (p * (0.01795 + 0.00018) * (R - 1)) := by
  intro d p R
  have hy : cytokineRemovalSum d = 0.3 := by
    rw [cytokineRemovalSum_def]; simp [d]; norm_num
  refine ⟨?_, endemicJacobian_charpoly_ne_printed (by norm_num) (by rw [hy]; norm_num)⟩
  dsimp only [R]; rw [basicReproductionNumber_def, hy]; norm_num

/-- Erratum witness (`main.tex` L398): positive cubic coefficients $a_1, a_2, a_3 > 0$ (Descartes'
rule of signs alone) do not imply that all complex roots have negative real part when
$a_1 a_2 \le a_3$; for example $\lambda^3 + \lambda^2 + \lambda + 1 = (\lambda + 1)(\lambda^2 + 1)$
has strictly positive coefficients yet has purely imaginary root $i$. -/
theorem descartes_cubic_positive_coeffs_not_hurwitz :
    let a₁ : ℝ := 1
    let a₂ : ℝ := 1
    let a₃ : ℝ := 1
    0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧
      ∃ z : ℂ, 0 ≤ z.re ∧ z ^ 3 + (a₁ : ℂ) * z ^ 2 + (a₂ : ℂ) * z + (a₃ : ℂ) = 0 := by
  refine ⟨one_pos, one_pos, one_pos, Complex.I, by simp, ?_⟩
  simp [pow_succ, Complex.I_mul_I]

/-! ### Section 3.5: Global Asymptotic Stability of $E^*$ (`main.tex` L400–404) -/

private lemma endemicLyapunov_deriv_alg
    {ω β γ μ₁ δ α y μ₂ S I B S0 I0 B0 : ℝ}
    (hα : α ≠ 0) (hS : S ≠ 0) (hI : I ≠ 0) (hB : B ≠ 0)
    (hS0 : S0 ≠ 0) (hI0 : I0 ≠ 0) (hB0 : B0 ≠ 0)
    (he0 : ω = β * S0 * B0 + (γ + μ₁) * S0)
    (he1 : β * S0 * B0 = (δ + μ₁) * I0)
    (he2 : α * I0 = (y + μ₂) * B0) :
    (1 - S0 / S) * (ω - β * S * B - γ * S - μ₁ * S) +
      (1 - I0 / I) * (β * S * B - δ * I - μ₁ * I) +
      ((δ + μ₁) / α) * ((1 - B0 / B) * (α * I - y * B - μ₂ * B)) =
    (γ + μ₁) * S0 * (2 - S / S0 - S0 / S) +
      β * S0 * B0 *
        (3 - S0 / S - (S * B * I0) / (S0 * B0 * I) - (I * B0) / (I0 * B)) := by
  have hyμ₂ : y + μ₂ = α * I0 / B0 := by rw [eq_div_iff hB0]; linarith
  have hδμ₁ : δ + μ₁ = β * S0 * B0 / I0 := by rw [eq_div_iff hI0]; linarith
  have hterm3 : ((δ + μ₁) / α) * ((1 - B0 / B) * (α * I - y * B - μ₂ * B)) =
      (δ + μ₁) * I * (1 - B0 / B) - β * S0 * (B - B0) := by
    have hsplit : α * I - y * B - μ₂ * B = α * I - (y + μ₂) * B := by ring
    rw [hsplit, hyμ₂, hδμ₁]
    field_simp [hα, hB, hB0, hI0]
  have hmid : β * S * B - δ * I - μ₁ * I = β * S * B - (δ + μ₁) * I := by ring
  rw [he0, hterm3, hmid, hδμ₁]
  field_simp [hS, hI, hB, hS0, hI0, hB0]
  ring

/-- Exact time derivative of the Korobeinikov Lyapunov function `endemicLyapunov` along any
solution of `lepraField` in `positiveOrthant` when $\mathcal{R}_0 > 1$ (`main.tex` L403). -/
theorem hasDerivAt_endemicLyapunov {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hω : 0 < ω) (hβ : 0 < β) (hα : 0 < α)
    (hγμ₁ : 0 < γ + μ₁) (hδμ₁ : 0 < δ + μ₁) (hyμ₂ : 0 < cytokineRemovalSum d + μ₂)
    (hR : 1 < basicReproductionNumber ω β γ μ₁ δ α μ₂ d)
    (hx : HasDerivAt x (lepraField ω β γ μ₁ δ α μ₂ d (x t)) t)
    (hx_pos : x t ∈ positiveOrthant) :
    let e := endemicEquilibrium ω β γ μ₁ δ α μ₂ d
    HasDerivAt (fun s ↦ endemicLyapunov ω β γ μ₁ δ α μ₂ d (x s))
      ((γ + μ₁) * e 0 * (2 - x t 0 / e 0 - e 0 / x t 0) +
        β * e 0 * e 2 *
          (3 - e 0 / x t 0 - (x t 0 * x t 2 * e 1) / (e 0 * e 2 * x t 1) -
            (x t 1 * e 2) / (e 1 * x t 2))) t := by
  intro e
  have he_pos : 0 < e 0 ∧ 0 < e 1 ∧ 0 < e 2 :=
    (mem_positiveOrthant_iff_coords).mp
      ((endemicEquilibrium_mem_positiveOrthant_iff hω hβ hα hγμ₁ hδμ₁ hyμ₂).mpr hR)
  have hx_c := (mem_positiveOrthant_iff_coords).mp hx_pos
  have he_eq := lepraField_endemicEquilibrium_eq_zero hβ.ne' hδμ₁.ne' hα.ne' hyμ₂.ne'
    (ω := ω) (γ := γ) (μ₁ := μ₁) (d := d)
  have he0 : ω = β * e 0 * e 2 + (γ + μ₁) * e 0 := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) he_eq
    simp only [lepraField_apply_zero, PiLp.zero_apply] at h; linarith
  have he1 : β * e 0 * e 2 = (δ + μ₁) * e 1 := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) he_eq
    simp only [lepraField_apply_one, PiLp.zero_apply] at h; linarith
  have he2 : α * e 1 = (cytokineRemovalSum d + μ₂) * e 2 := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) he_eq
    simp only [lepraField_apply_two, PiLp.zero_apply] at h; linarith
  have hcomp (i : Fin 3) (hxi : 0 < x t i) (hei : 0 < e i) :
      HasDerivAt (fun s ↦ e i * (x s i / e i - Real.log (x s i / e i)))
        ((1 - e i / x t i) * lepraField ω β γ μ₁ δ α μ₂ d (x t) i) t := by
    have hi := coord_hasDerivAt hx i
    have hdiv : HasDerivAt (fun s ↦ x s i / e i)
        (lepraField ω β γ μ₁ δ α μ₂ d (x t) i / e i) t := hi.div_const (e i)
    have hlog := hdiv.log (div_pos hxi hei).ne'
    refine ((hdiv.sub hlog).const_mul (e i)).congr_deriv ?_
    field_simp [hxi.ne', hei.ne']
  have h0 := hcomp 0 hx_c.1 he_pos.1
  have h1 := hcomp 1 hx_c.2.1 he_pos.2.1
  have h2 := (hcomp 2 hx_c.2.2 he_pos.2.2).const_mul ((δ + μ₁) / α)
  have hsum : HasDerivAt (fun s ↦ endemicLyapunov ω β γ μ₁ δ α μ₂ d (x s))
      ((1 - e 0 / x t 0) * lepraField ω β γ μ₁ δ α μ₂ d (x t) 0 +
        (1 - e 1 / x t 1) * lepraField ω β γ μ₁ δ α μ₂ d (x t) 1 +
        ((δ + μ₁) / α) * ((1 - e 2 / x t 2) * lepraField ω β γ μ₁ δ α μ₂ d (x t) 2)) t := by
    have heq : (fun s ↦ endemicLyapunov ω β γ μ₁ δ α μ₂ d (x s)) = fun s ↦
        e 0 * (x s 0 / e 0 - Real.log (x s 0 / e 0)) +
          e 1 * (x s 1 / e 1 - Real.log (x s 1 / e 1)) +
          ((δ + μ₁) / α) * (e 2 * (x s 2 / e 2 - Real.log (x s 2 / e 2))) :=
      funext fun s ↦ by rw [endemicLyapunov_def]; ring
    rw [heq]; exact (h0.add h1).add h2
  refine hsum.congr_deriv ?_
  simp only [lepraField_apply_zero, lepraField_apply_one, lepraField_apply_two]
  exact endemicLyapunov_deriv_alg hα.ne' hx_c.1.ne' hx_c.2.1.ne' hx_c.2.2.ne'
    he_pos.1.ne' he_pos.2.1.ne' he_pos.2.2.ne' he0 he1 he2

private lemma volterra_coord_lower_bound {C₀ c ei u : ℝ}
    (hc : 0 < c) (hei : 0 < ei) (hu : 0 < u)
    (hle : c * (u / ei - Real.log (u / ei)) ≤ C₀) :
    (ei / 2) * Real.exp (-(C₀ / c)) ≤ u := by
  have hlog : -(C₀ / c) ≤ Real.log (u / ei) := by
    have h1 : u / ei - Real.log (u / ei) ≤ C₀ / c := (le_div_iff₀ hc).mpr (by linarith)
    linarith [div_pos hu hei]
  have hexp : Real.exp (-(C₀ / c)) ≤ u / ei := by
    simpa [Real.exp_log (div_pos hu hei)] using Real.exp_le_exp.mpr hlog
  have hmul : ei * Real.exp (-(C₀ / c)) ≤ u := by
    calc ei * Real.exp (-(C₀ / c)) ≤ ei * (u / ei) := mul_le_mul_of_nonneg_left hexp hei.le
      _ = u := mul_div_cancel₀ u hei.ne'
  linarith [mul_pos hei (Real.exp_pos (-(C₀ / c)))]

private noncomputable def endemicLaSalleW (β γ μ₁ e0 e1 e2 m₀ m₁ m₂ : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let Sc := max (y 0) m₀
  let Ic := max (y 1) m₁
  let Bc := max (y 2) m₂
  (γ + μ₁) * e0 * (Sc / e0 + e0 / Sc - 2) +
    β * e0 * e2 * (e0 / Sc + (Sc * Bc * e1) / (e0 * e2 * Ic) +
      (Ic * e2) / (e1 * Bc) - 3)

private lemma endemic_lasalle_inv {ω β γ μ₁ δ α μ₂ m₀ m₁ m₂ : ℝ} {d : Fin 7 → ℝ}
    (hβ : 0 < β) (hα : 0 < α) (hγμ₁ : 0 < γ + μ₁)
    (hm₀_pos : 0 < m₀) (hm₁_pos : 0 < m₁) (hm₂_pos : 0 < m₂)
    {e : EuclideanSpace ℝ (Fin 3)} (he_c : 0 < e 0 ∧ 0 < e 1 ∧ 0 < e 2) (hm₀_lt : m₀ < e 0)
    (he0 : ω = β * e 0 * e 2 + (γ + μ₁) * e 0)
    (he2 : α * e 1 = (cytokineRemovalSum d + μ₂) * e 2)
    {V : EuclideanSpace ℝ (Fin 3) → ℝ} {C₀ : ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hz_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt z (lepraField ω β γ μ₁ δ α μ₂ d (z t)) t)
    (hz_in : ∀ t ≥ (0 : ℝ),
      z t ∈ {y | V y ≤ C₀ ∧ endemicLaSalleW β γ μ₁ (e 0) (e 1) (e 2) m₀ m₁ m₂ y = 0}) :
    ∀ t ≥ (0 : ℝ), z t = e := by
  have hz0 : ∀ t ≥ (0 : ℝ), z t 0 = e 0 := fun t ht ↦ by
    have hWz : endemicLaSalleW β γ μ₁ (e 0) (e 1) (e 2) m₀ m₁ m₂ (z t) = 0 :=
      (hz_in t ht).2
    have hSc : 0 < max (z t 0) m₀ := lt_of_lt_of_le hm₀_pos (le_max_right _ _)
    have hIc : 0 < max (z t 1) m₁ := lt_of_lt_of_le hm₁_pos (le_max_right _ _)
    have hBc : 0 < max (z t 2) m₂ := lt_of_lt_of_le hm₂_pos (le_max_right _ _)
    have h1 : 0 ≤ max (z t 0) m₀ / e 0 + e 0 / max (z t 0) m₀ - 2 := by
      have hinv : e 0 / max (z t 0) m₀ = (max (z t 0) m₀ / e 0)⁻¹ := by rw [inv_div]
      rw [hinv]; linarith [two_sub_add_inv_nonpos (div_pos hSc he_c.1)]
    have h2 : 0 ≤ e 0 / max (z t 0) m₀ +
        (max (z t 0) m₀ * max (z t 2) m₂ * e 1) / (e 0 * e 2 * max (z t 1) m₁) +
        (max (z t 1) m₁ * e 2) / (e 1 * max (z t 2) m₂) - 3 := by
      have hle := three_sub_sum_nonpos_of_mul_eq_one (div_pos he_c.1 hSc)
        (div_pos (mul_pos (mul_pos hSc hBc) he_c.2.1) (mul_pos (mul_pos he_c.1 he_c.2.2) hIc))
        (div_pos (mul_pos hIc he_c.2.2) (mul_pos he_c.2.1 hBc))
        (by field_simp [hSc.ne', hIc.ne', hBc.ne', he_c.1.ne', he_c.2.1.ne', he_c.2.2.ne'])
      linarith
    have hW1_nn :
        0 ≤ (γ + μ₁) * e 0 * (max (z t 0) m₀ / e 0 + e 0 / max (z t 0) m₀ - 2) :=
      mul_nonneg (mul_pos hγμ₁ he_c.1).le h1
    have hW2_nn : 0 ≤ β * e 0 * e 2 * (e 0 / max (z t 0) m₀ +
        (max (z t 0) m₀ * max (z t 2) m₂ * e 1) / (e 0 * e 2 * max (z t 1) m₁) +
        (max (z t 1) m₁ * e 2) / (e 1 * max (z t 2) m₂) - 3) :=
      mul_nonneg (mul_pos (mul_pos hβ he_c.1) he_c.2.2).le h2
    have hprod0 : (γ + μ₁) * e 0 * (max (z t 0) m₀ / e 0 + e 0 / max (z t 0) m₀ - 2) = 0 := by
      dsimp only [endemicLaSalleW] at hWz; linarith
    have ht1_zero : max (z t 0) m₀ / e 0 + e 0 / max (z t 0) m₀ - 2 = 0 :=
      (mul_eq_zero.mp hprod0).resolve_left (mul_pos hγμ₁ he_c.1).ne'
    have hratio : max (z t 0) m₀ / e 0 = 1 := by
      rw [← add_inv_sub_two_eq_zero_iff (div_pos hSc he_c.1), inv_div]; exact ht1_zero
    have hmax_eq : max (z t 0) m₀ = e 0 := (div_eq_one_iff_eq he_c.1.ne').mp hratio
    rcases max_choice (z t 0) m₀ with h | h <;> linarith [hm₀_lt]
  have hz2 : ∀ t ≥ (0 : ℝ), z t 2 = e 2 := fun t ht ↦ by
    have hconst : HasDerivWithinAt (fun s ↦ z s 0) 0 (Ici t) t :=
      (hasDerivWithinAt_const t (Ici t) (e 0)).congr
        (fun s hs ↦ hz0 s (ht.trans hs)) (hz0 t ht)
    have hode : HasDerivWithinAt (fun s ↦ z s 0)
        (lepraField ω β γ μ₁ δ α μ₂ d (z t) 0) (Ici t) t :=
      (coord_hasDerivAt (hz_deriv t ht) 0).hasDerivWithinAt
    have hf0 : lepraField ω β γ μ₁ δ α μ₂ d (z t) 0 = 0 :=
      (uniqueDiffWithinAt_Ici t).eq_deriv _ hode hconst
    simp only [lepraField_apply_zero, hz0 t ht] at hf0
    have hmul : β * e 0 * (e 2 - z t 2) = 0 := by linarith
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_pos hβ he_c.1).ne')).symm
  have hz1 : ∀ t ≥ (0 : ℝ), z t 1 = e 1 := fun t ht ↦ by
    have hconst : HasDerivWithinAt (fun s ↦ z s 2) 0 (Ici t) t :=
      (hasDerivWithinAt_const t (Ici t) (e 2)).congr
        (fun s hs ↦ hz2 s (ht.trans hs)) (hz2 t ht)
    have hode : HasDerivWithinAt (fun s ↦ z s 2)
        (lepraField ω β γ μ₁ δ α μ₂ d (z t) 2) (Ici t) t :=
      (coord_hasDerivAt (hz_deriv t ht) 2).hasDerivWithinAt
    have hf2 : lepraField ω β γ μ₁ δ α μ₂ d (z t) 2 = 0 :=
      (uniqueDiffWithinAt_Ici t).eq_deriv _ hode hconst
    simp only [lepraField_apply_two, hz2 t ht] at hf2
    have hmul : α * (z t 1 - e 1) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hα.ne')
  intro t ht
  ext i; fin_cases i <;> [exact hz0 t ht; exact hz1 t ht; exact hz2 t ht]

/-- **Section 3.5 Global Asymptotic Stability (`main.tex` L400–404)**: when $\mathcal{R}_0 > 1$,
the endemic equilibrium $E^*$ is globally asymptotically stable in `positiveOrthant`. -/
theorem endemic_globallyAsymptoticallyStableIn {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    (hω : 0 < ω) (hβ : 0 < β) (hα : 0 < α)
    (hγμ₁ : 0 < γ + μ₁) (hδμ₁ : 0 < δ + μ₁) (hyμ₂ : 0 < cytokineRemovalSum d + μ₂)
    (hR : 1 < basicReproductionNumber ω β γ μ₁ δ α μ₂ d) :
    ODE.IsGloballyAsymptoticallyStableIn (lepraField ω β γ μ₁ δ α μ₂ d)
      positiveOrthant (endemicEquilibrium ω β γ μ₁ δ α μ₂ d) := by
  set f := lepraField ω β γ μ₁ δ α μ₂ d
  set e := endemicEquilibrium ω β γ μ₁ δ α μ₂ d
  have he_mem : e ∈ positiveOrthant :=
    (endemicEquilibrium_mem_positiveOrthant_iff hω hβ hα hγμ₁ hδμ₁ hyμ₂).mpr hR
  have he_c : 0 < e 0 ∧ 0 < e 1 ∧ 0 < e 2 := (mem_positiveOrthant_iff_coords).mp he_mem
  have he_eq := lepraField_endemicEquilibrium_eq_zero hβ.ne' hδμ₁.ne' hα.ne' hyμ₂.ne'
    (ω := ω) (γ := γ) (μ₁ := μ₁) (d := d)
  have he0 : ω = β * e 0 * e 2 + (γ + μ₁) * e 0 := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) he_eq
    simp only [lepraField_apply_zero, PiLp.zero_apply] at h; linarith
  have he2 : α * e 1 = (cytokineRemovalSum d + μ₂) * e 2 := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) he_eq
    simp only [lepraField_apply_two, PiLp.zero_apply] at h; linarith
  refine ⟨he_mem, (endemic_locallyAsymptoticallyStable hβ hα hγμ₁ hδμ₁ hyμ₂ hR).isLyapunovStable,
    fun x hx hx₀ ↦ ?_⟩
  let xs : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ x (t + 1)
  have hxs_pos : ∀ t ≥ (0 : ℝ), xs t ∈ positiveOrthant := fun t ht ↦
    positivity_on_Icc hω.le hβ.le hα.le hx₀ (hx.restrict_Icc (by linarith : (0 : ℝ) ≤ t + 1))
      (t + 1) ⟨by linarith, le_rfl⟩
  have hxs_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt xs (f (xs t)) t := fun t ht ↦ by
    have h1 := (hx.hasDerivAt (by linarith)).scomp t ((hasDerivAt_id' t).add_const 1)
    rw [one_smul] at h1; exact h1
  let vd : ℝ → ℝ := fun t ↦
    (γ + μ₁) * e 0 * (2 - xs t 0 / e 0 - e 0 / xs t 0) +
      β * e 0 * e 2 *
        (3 - e 0 / xs t 0 - (xs t 0 * xs t 2 * e 1) / (e 0 * e 2 * xs t 1) -
          (xs t 1 * e 2) / (e 1 * xs t 2))
  have hU_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt (fun s ↦ endemicLyapunov ω β γ μ₁ δ α μ₂ d (xs s)) (vd t) t :=
    fun t ht ↦ hasDerivAt_endemicLyapunov hω hβ hα hγμ₁ hδμ₁ hyμ₂ hR (hxs_deriv t ht)
      (hxs_pos t ht)
  have hvd_nonpos : ∀ t ≥ (0 : ℝ), vd t ≤ 0 := fun t ht ↦ by
    have hxc := (mem_positiveOrthant_iff_coords).mp (hxs_pos t ht)
    have h1 : 2 - xs t 0 / e 0 - e 0 / xs t 0 ≤ 0 := by
      have hinv : e 0 / xs t 0 = (xs t 0 / e 0)⁻¹ := by rw [inv_div]
      rw [hinv]; exact two_sub_add_inv_nonpos (div_pos hxc.1 he_c.1)
    have h2 : 3 - e 0 / xs t 0 - (xs t 0 * xs t 2 * e 1) / (e 0 * e 2 * xs t 1) -
        (xs t 1 * e 2) / (e 1 * xs t 2) ≤ 0 :=
      three_sub_sum_nonpos_of_mul_eq_one (div_pos he_c.1 hxc.1)
        (div_pos (mul_pos (mul_pos hxc.1 hxc.2.2) he_c.2.1)
          (mul_pos (mul_pos he_c.1 he_c.2.2) hxc.2.1))
        (div_pos (mul_pos hxc.2.1 he_c.2.2) (mul_pos he_c.2.1 hxc.2.2))
        (by field_simp [hxc.1.ne', hxc.2.1.ne', hxc.2.2.ne',
              he_c.1.ne', he_c.2.1.ne', he_c.2.2.ne'])
    dsimp only [vd]
    exact add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (mul_pos hγμ₁ he_c.1).le h1)
      (mul_nonpos_of_nonneg_of_nonpos (mul_pos (mul_pos hβ he_c.1) he_c.2.2).le h2)
  set C₀ := endemicLyapunov ω β γ μ₁ δ α μ₂ d (xs 0)
  have hU_le : ∀ t ≥ (0 : ℝ), endemicLyapunov ω β γ μ₁ δ α μ₂ d (xs t) ≤ C₀ := fun t ht ↦ by
    have hcont : ContinuousOn (fun s ↦ endemicLyapunov ω β γ μ₁ δ α μ₂ d (xs s)) (Ici 0) :=
      fun s hs ↦ (hU_deriv s hs).continuousAt.continuousWithinAt
    have hbound := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0) hcont
      (fun s hs ↦ (hU_deriv s hs).hasDerivWithinAt)
      (fun s hs ↦ by simpa using hvd_nonpos s hs) ht
    simpa [C₀] using hbound
  have hC₀_pos : 0 < C₀ := by
    have h0c := (mem_positiveOrthant_iff_coords).mp (hxs_pos 0 le_rfl)
    have hvt (u ei : ℝ) (hu : 0 < u) (hei : 0 < ei) :
        ei ≤ ei * (u / ei - Real.log (u / ei)) := by
      simpa using mul_le_mul_of_nonneg_left (volterra_term_ge_one (div_pos hu hei)) hei.le
    have h2 : ((δ + μ₁) / α) * e 2 ≤
        ((δ + μ₁) / α) * e 2 * (xs 0 2 / e 2 - Real.log (xs 0 2 / e 2)) := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left
        (hvt (xs 0 2) (e 2) h0c.2.2 he_c.2.2) (div_pos hδμ₁ hα).le
    dsimp only [C₀]; rw [endemicLyapunov_def]
    linarith [hvt (xs 0 0) (e 0) h0c.1 he_c.1, hvt (xs 0 1) (e 1) h0c.2.1 he_c.2.1, h2,
      he_c.1, he_c.2.1, mul_pos (div_pos hδμ₁ hα) he_c.2.2]
  let m₀ : ℝ := (e 0 / 2) * Real.exp (-(C₀ / e 0))
  let m₁ : ℝ := (e 1 / 2) * Real.exp (-(C₀ / e 1))
  let c₂ : ℝ := ((δ + μ₁) / α) * e 2
  have hc₂ : 0 < c₂ := mul_pos (div_pos hδμ₁ hα) he_c.2.2
  let m₂ : ℝ := (e 2 / 2) * Real.exp (-(C₀ / c₂))
  have hm₀_pos : 0 < m₀ := mul_pos (half_pos he_c.1) (Real.exp_pos _)
  have hm₁_pos : 0 < m₁ := mul_pos (half_pos he_c.2.1) (Real.exp_pos _)
  have hm₂_pos : 0 < m₂ := mul_pos (half_pos he_c.2.2) (Real.exp_pos _)
  have hm₀_lt : m₀ < e 0 := by
    have hexp : Real.exp (-(C₀ / e 0)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [div_pos hC₀_pos he_c.1])
    have hmul : (e 0 / 2) * Real.exp (-(C₀ / e 0)) ≤ e 0 / 2 := by
      simpa using mul_le_mul_of_nonneg_left hexp (half_pos he_c.1).le
    dsimp only [m₀]; linarith [he_c.1]
  have hxs_lower : ∀ t ≥ (0 : ℝ), m₀ ≤ xs t 0 ∧ m₁ ≤ xs t 1 ∧ m₂ ≤ xs t 2 := fun t ht ↦ by
    have hxc := (mem_positiveOrthant_iff_coords).mp (hxs_pos t ht)
    have hnn (u ei k : ℝ) (hu : 0 < u) (hei : 0 < ei) (hk : 0 ≤ k) :
        0 ≤ k * (u / ei - Real.log (u / ei)) :=
      mul_nonneg hk (by linarith [volterra_term_ge_one (div_pos hu hei)])
    have ht0 := hnn (xs t 0) (e 0) (e 0) hxc.1 he_c.1 he_c.1.le
    have ht1 := hnn (xs t 1) (e 1) (e 1) hxc.2.1 he_c.2.1 he_c.2.1.le
    have ht2 := hnn (xs t 2) (e 2) c₂ hxc.2.2 he_c.2.2 hc₂.le
    have hUt := hU_le t ht; rw [endemicLyapunov_def] at hUt
    exact ⟨volterra_coord_lower_bound he_c.1 he_c.1 hxc.1 (by linarith),
      volterra_coord_lower_bound he_c.2.1 he_c.2.1 hxc.2.1 (by linarith),
      volterra_coord_lower_bound hc₂ he_c.2.2 hxc.2.2 (by linarith)⟩
  let V : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦
    regVolterra (e 0) m₀ (y 0) + regVolterra (e 1) m₁ (y 1) +
      ((δ + μ₁) / α) * regVolterra (e 2) m₂ (y 2)
  let W : EuclideanSpace ℝ (Fin 3) → ℝ :=
    endemicLaSalleW β γ μ₁ (e 0) (e 1) (e 2) m₀ m₁ m₂
  have hV_cont : Continuous V :=
    (((continuous_regVolterra he_c.1 hm₀_pos).comp (EuclideanSpace.proj 0).continuous).add
      ((continuous_regVolterra he_c.2.1 hm₁_pos).comp (EuclideanSpace.proj 1).continuous)).add
      (continuous_const.mul ((continuous_regVolterra he_c.2.2 hm₂_pos).comp
        (EuclideanSpace.proj 2).continuous))
  have hW_cont : Continuous W := by
    have hSc : Continuous fun y : EuclideanSpace ℝ (Fin 3) ↦ max (y 0) m₀ :=
      (EuclideanSpace.proj 0).continuous.max continuous_const
    have hIc : Continuous fun y : EuclideanSpace ℝ (Fin 3) ↦ max (y 1) m₁ :=
      (EuclideanSpace.proj 1).continuous.max continuous_const
    have hBc : Continuous fun y : EuclideanSpace ℝ (Fin 3) ↦ max (y 2) m₂ :=
      (EuclideanSpace.proj 2).continuous.max continuous_const
    have hne (m u : ℝ) (hm : 0 < m) : max u m ≠ 0 := (lt_of_lt_of_le hm (le_max_right _ _)).ne'
    have hSc_ne : ∀ y : EuclideanSpace ℝ (Fin 3), max (y 0) m₀ ≠ 0 := fun y ↦ hne _ _ hm₀_pos
    have hden1 : ∀ y : EuclideanSpace ℝ (Fin 3), e 0 * e 2 * max (y 1) m₁ ≠ 0 :=
      fun y ↦ mul_ne_zero (mul_ne_zero he_c.1.ne' he_c.2.2.ne') (hne _ _ hm₁_pos)
    have hden2 : ∀ y : EuclideanSpace ℝ (Fin 3), e 1 * max (y 2) m₂ ≠ 0 :=
      fun y ↦ mul_ne_zero he_c.2.1.ne' (hne _ _ hm₂_pos)
    dsimp only [W, endemicLaSalleW]
    exact (continuous_const.mul (((hSc.div_const _).add (continuous_const.div hSc hSc_ne)).sub
      continuous_const)).add (continuous_const.mul ((((continuous_const.div hSc hSc_ne).add
        (((hSc.mul hBc).mul continuous_const).div (continuous_const.mul hIc) hden1)).add
        ((hIc.mul continuous_const).div (continuous_const.mul hBc) hden2)).sub continuous_const))
  have hW_nonneg : ∀ y, 0 ≤ W y := fun y ↦ by
    have hSc : 0 < max (y 0) m₀ := lt_of_lt_of_le hm₀_pos (le_max_right _ _)
    have hIc : 0 < max (y 1) m₁ := lt_of_lt_of_le hm₁_pos (le_max_right _ _)
    have hBc : 0 < max (y 2) m₂ := lt_of_lt_of_le hm₂_pos (le_max_right _ _)
    have h1 : 0 ≤ max (y 0) m₀ / e 0 + e 0 / max (y 0) m₀ - 2 := by
      have hinv : e 0 / max (y 0) m₀ = (max (y 0) m₀ / e 0)⁻¹ := by rw [inv_div]
      rw [hinv]; linarith [two_sub_add_inv_nonpos (div_pos hSc he_c.1)]
    have h2 : 0 ≤ e 0 / max (y 0) m₀ +
        (max (y 0) m₀ * max (y 2) m₂ * e 1) / (e 0 * e 2 * max (y 1) m₁) +
        (max (y 1) m₁ * e 2) / (e 1 * max (y 2) m₂) - 3 := by
      have hle := three_sub_sum_nonpos_of_mul_eq_one (div_pos he_c.1 hSc)
        (div_pos (mul_pos (mul_pos hSc hBc) he_c.2.1) (mul_pos (mul_pos he_c.1 he_c.2.2) hIc))
        (div_pos (mul_pos hIc he_c.2.2) (mul_pos he_c.2.1 hBc))
        (by field_simp [hSc.ne', hIc.ne', hBc.ne', he_c.1.ne', he_c.2.1.ne', he_c.2.2.ne'])
      linarith
    dsimp only [W, endemicLaSalleW]
    exact add_nonneg (mul_nonneg (mul_pos hγμ₁ he_c.1).le h1)
      (mul_nonneg (mul_pos (mul_pos hβ he_c.1) he_c.2.2).le h2)
  have hbdd : Bornology.IsBounded {y : EuclideanSpace ℝ (Fin 3) | V y ≤ V (xs 0)} := by
    set C := V (xs 0)
    let M0 : ℝ := max (C - e 0 + m₀) (2 * (C + e 0 * Real.log 2))
    let M1 : ℝ := max (C - e 1 + m₁) (2 * (C + e 1 * Real.log 2))
    let C2 : ℝ := α / (δ + μ₁) * C
    let M2 : ℝ := max (C2 - e 2 + m₂) (2 * (C2 + e 2 * Real.log 2))
    refine isBounded_of_coord_abs_le (le_max_right (max (max M0 M1) M2) 0) fun y hy ↦ ?_
    rw [mem_ofPred_eq] at hy
    dsimp only [V] at hy
    have hg0 : 0 ≤ regVolterra (e 0) m₀ (y 0) :=
      he_c.1.le.trans (regVolterra_ge he_c.1 hm₀_pos)
    have hg1 : 0 ≤ regVolterra (e 1) m₁ (y 1) :=
      he_c.2.1.le.trans (regVolterra_ge he_c.2.1 hm₁_pos)
    have hg2 : 0 ≤ regVolterra (e 2) m₂ (y 2) :=
      he_c.2.2.le.trans (regVolterra_ge he_c.2.2 hm₂_pos)
    have hr0 : regVolterra (e 0) m₀ (y 0) ≤ C := by
      linarith [mul_nonneg (div_pos hδμ₁ hα).le hg2]
    have hr1 : regVolterra (e 1) m₁ (y 1) ≤ C := by
      linarith [mul_nonneg (div_pos hδμ₁ hα).le hg2]
    have hr2 : regVolterra (e 2) m₂ (y 2) ≤ C2 := by
      have h2 : ((δ + μ₁) / α) * regVolterra (e 2) m₂ (y 2) ≤ C := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (div_pos hα hδμ₁).le
      dsimp only [C2]; field_simp [hδμ₁.ne', hα.ne'] at h3 ⊢; linarith
    exact ⟨(abs_le_of_regVolterra_le he_c.1 hm₀_pos hr0).trans
        (((le_max_left M0 M1).trans (le_max_left _ M2)).trans (le_max_left _ 0)),
      (abs_le_of_regVolterra_le he_c.2.1 hm₁_pos hr1).trans
        (((le_max_right M0 M1).trans (le_max_left _ M2)).trans (le_max_left _ 0)),
      (abs_le_of_regVolterra_le he_c.2.2 hm₂_pos hr2).trans
        ((le_max_right _ M2).trans (le_max_left _ 0))⟩
  have hV_eq (u : ℝ) (hu : 0 ≤ u) :
      V (xs u) = endemicLyapunov ω β γ μ₁ δ α μ₂ d (xs u) := by
    have hl := hxs_lower u hu
    dsimp only [V]
    rw [regVolterra_eq_of_ge hl.1, regVolterra_eq_of_ge hl.2.1, regVolterra_eq_of_ge hl.2.2,
      endemicLyapunov_def]; ring
  have hVd : ∀ t ≥ (0 : ℝ), HasDerivWithinAt (V ∘ xs) (vd t) (Ici t) t := fun t ht ↦
    (hU_deriv t ht).hasDerivWithinAt.congr
      (fun s hs ↦ hV_eq s (ht.trans hs)) (hV_eq t ht)
  have hVd_le : ∀ t ≥ (0 : ℝ), vd t ≤ -W (xs t) := fun t ht ↦ by
    have hl := hxs_lower t ht
    dsimp only [vd, W, endemicLaSalleW]
    rw [max_eq_left hl.1, max_eq_left hl.2.1, max_eq_left hl.2.2]
    linarith
  have hinv : ∀ z : ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ t ≥ (0 : ℝ), HasDerivAt z (f (z t)) t) →
      (∀ t ≥ (0 : ℝ), z t ∈ {y | V y ≤ V (xs 0) ∧ W y = 0}) →
      ∀ t ≥ (0 : ℝ), z t = e :=
    fun z hz_deriv hz_in ↦ endemic_lasalle_inv hβ hα hγμ₁ hm₀_pos hm₁_pos hm₂_pos he_c hm₀_lt
      he0 he2 hz_deriv hz_in
  have hlim_xs : Tendsto xs atTop (𝓝 e) :=
    ODE.tendsto_of_lasalle_of_isBounded ((contDiff_lepraField ω β γ μ₁ δ α μ₂ d).continuous)
      hxs_deriv hV_cont hbdd hW_cont hW_nonneg hVd hVd_le hinv
  have hshift : Tendsto (fun t : ℝ ↦ xs (t - 1)) atTop (𝓝 e) :=
    hlim_xs.comp (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
  exact hshift.congr fun t ↦ by simp [xs]

end Papers.arxiv_2208_01980
