module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rim Adenane, Eric Avila-Vales, Florin
   Avram, Andrei Halanay, Angel G. C. Pérez, "On a three-dimensional and two four-dimensional
   oncolytic viro-therapy models", arXiv:2210.00401, https://arxiv.org/abs/2210.00401, DOI:
   https://doi.org/10.1007/s40590-023-00534-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2210_00401.Defs
public import Papers.arxiv_2210_00401.FourDimEpsOne

import PaperLib.Analysis.ODE.QuarticRouthHurwitz
import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Analysis.ODE.SpectralInstability

/-!
# Stability, Instability, and Multiplicity Witnesses for `eps = 1` (`arxiv:2210.00401`)

Formalization of the benchmark bifurcation and stability/instability witnesses for `viroField ... 1`
(`inter.tex:429-497`), plus discriminant `discr = 0` (`2` equilibria) and `discr > 0` (`1`
equilibrium) witnesses, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Benchmark `eps = 1` witnesses (`inter.tex:436-497`): `eps1_witness_b27`, `eps1_witness_b29_5`,
  `eps1_witness_b42`, `eps1_witness_b50`.
- Rational multiplicity witnesses: `eps1_witness_discr_zero_two_eq`,
  `eps1_witness_discr_pos_one_eq`.
-/

public section

open Filter Matrix Metric Polynomial Set Topology

namespace Papers.arxiv_2210_00401

/-! ### 6. Stability, Instability, and Multiplicity Witnesses -/

private lemma eps1_asymp_stable_of_isHurwitzStable
    {lam K beta rho betaY gamma b delta betaV c : ℝ} {u : Fin 4 → ℝ} (hu : u ∈ posOrthant4)
    (hfield : viroField lam K beta rho betaY gamma b delta betaV c 1 u = 0)
    (hJ : (viroJacobian lam K beta rho betaY gamma b delta betaV c 1 u).IsHurwitzStable) :
    ODE.IsLocallyAsymptoticallyStable (viroField lam K beta rho betaY gamma b delta betaV c 1) u ∧
      ODE.IsLocalAsympStableOn (viroField lam K beta rho betaY gamma b delta betaV c 1)
        posOrthant4 u :=
  have hlas := isLocallyAsymptoticallyStable_of_hasFDerivAt_matrix_isHurwitzStable hfield
    (hasFDerivAt_viroField lam K beta rho betaY gamma b delta betaV c 1 u) hJ
  ⟨hlas, (ODE.isLocalAsympStableOn_iff_isLocallyAsymptoticallyStable_of_isOpen isOpen_posOrthant4
    hu).mpr hlas⟩

private lemma eps1_unstable_of_exists_charpoly_re_pos
    {lam K beta rho betaY gamma b delta betaV c : ℝ} {u : Fin 4 → ℝ} (hu : u ∈ posOrthant4)
    (hfield : viroField lam K beta rho betaY gamma b delta betaV c 1 u = 0)
    (heig : ∃ μ : ℂ, aeval μ
      (viroJacobian lam K beta rho betaY gamma b delta betaV c 1 u).charpoly = 0 ∧ 0 < μ.re) :
    ODE.IsLocalUnstableOn (viroField lam K beta rho betaY gamma b delta betaV c 1)
      posOrthant4 u ∧
      ¬ ODE.IsLyapunovStable (viroField lam K beta rho betaY gamma b delta betaV c 1) u := by
  let f := viroField lam K beta rho betaY gamma b delta betaV c 1
  have hf_c1 := contDiff_one_viroField lam K beta rho betaY gamma b delta betaV c 1
  have hf' := hasFDerivAt_viroField lam K beta rho betaY gamma b delta betaV c 1 u
  have hnot := ODE.not_isLyapunovStable_of_contDiffAt_matrix_exists_charpoly_re_pos hfield
    hf_c1.contDiffAt hf' heig
  have hlip : ∃ U ∈ 𝓝 u, ∃ K_lip : NNReal, LipschitzOnWith K_lip f U :=
    let ⟨K_lip, U, hU, hK⟩ := (hf_c1.contDiffAt (x := u)).exists_lipschitzOnWith; ⟨U, hU, K_lip, hK⟩
  have heig' : ∃ μ : ℂ, aeval μ ((LinearMap.toContinuousLinearMap
      (viroJacobian lam K beta rho betaY gamma b delta betaV c 1 u).mulVecLin :
        (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)).charpoly = 0 ∧
      0 < μ.re := by simpa [Matrix.charpoly_toContinuousLinearMap_mulVecLin] using heig
  obtain ⟨ε, hε, hexit⟩ :=
    ODE.exists_exit_ball_of_hasFDerivAt_exists_charpoly_re_pos hfield hlip hf' heig'
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_posOrthant4 u hu
  let ε' : ℝ := min ε (r / 2); have hε' : 0 < ε' := lt_min hε (half_pos hr)
  refine ⟨⟨hu, hfield, ε', hε', fun δ hδ ↦ ?_⟩, hnot⟩
  obtain ⟨T, hT, x, hx, hx0, hxT⟩ := hexit (min δ ε') (lt_min hδ hε')
  let E : Set ℝ := {t ∈ Icc 0 T | ε' ≤ ‖x t - u‖}; let τ : ℝ := sInf E
  have hE_cl : IsClosed E := (hx.continuousOn.sub
    continuousOn_const).norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hτ_mem : τ ∈ E := hE_cl.csInf_mem ⟨T, ⟨hT.le, le_rfl⟩, (min_le_left _ _).trans hxT⟩
    ⟨0, fun _ h ↦ h.1.1⟩
  have hτ_pos : 0 < τ := lt_of_le_of_ne hτ_mem.1.1 fun h0 ↦ by
    linarith [hx0.trans_le (min_le_right _ _), h0 ▸ hτ_mem.2]
  have hlt : ∀ s ∈ Ico 0 τ, ‖x s - u‖ < ε' := fun s hs ↦ by
    by_contra hge; push Not at hge
    exact absurd (csInf_le ⟨0, fun _ (h : _ ∈ E) ↦ h.1.1⟩
      ⟨⟨hs.1, hs.2.le.trans hτ_mem.1.2⟩, hge⟩) (not_le_of_gt hs.2)
  have hτ_dom : ∀ t ∈ Icc 0 τ, x t ∈ posOrthant4 := fun t ht ↦ hball <| by
    rw [Metric.mem_ball, dist_eq_norm]
    have hlt_eps : ‖x t - u‖ ≤ ε' := by
      rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
      · have : (𝓝[Ioo 0 τ] τ).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsLT hτ_pos]; infer_instance
        exact le_of_tendsto (((hx.continuousOn τ hτ_mem.1).sub continuousWithinAt_const).norm.mono
          fun s (hs : s ∈ Ioo 0 τ) ↦ ⟨hs.1.le, hs.2.le.trans hτ_mem.1.2⟩)
          (eventually_nhdsWithin_of_forall fun s hs ↦ (hlt s ⟨hs.1.le, hs.2⟩).le)
      · exact (hlt t ⟨ht.1, ht_lt⟩).le
    exact hlt_eps.trans_lt ((min_le_right ε (r / 2)).trans_lt (half_lt_self hr))
  exact ⟨τ, hτ_pos.le, x, ⟨hτ_pos.le, rfl, hτ_dom, fun s hs ↦
    (hx.hasDerivWithinAt ⟨hs.1, hs.2.trans hτ_mem.1.2⟩).mono (Icc_subset_Icc_right hτ_mem.1.2)⟩,
    hx0.trans_le (min_le_left _ _), hτ_mem.2⟩

private lemma exists_pos_eigenvalue_of_quartic_det_neg {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hdet : M.det < 0) : ∃ μ : ℂ, aeval μ M.charpoly = 0 ∧ 0 < μ.re := by
  have hev := Matrix.eval_charpoly_fin_four M
  have h0 : M.charpoly.eval 0 < 0 := by rw [hev]; simpa
  set t := M.trace; set m2 := M.principalMinorSum 2
  set m3 := M.principalMinorSum 3; set d := M.det; set R : ℝ := 1 + |t| + |m2| + |m3| + |d|
  have hR_ge : 1 ≤ R := by linarith [abs_nonneg t, abs_nonneg m2, abs_nonneg m3, abs_nonneg d]
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge
  have hR_eval : 0 < M.charpoly.eval R := by
    rw [hev]
    have hb1 : -|t| * R ^ 3 ≤ -t * R ^ 3 :=
      mul_le_mul_of_nonneg_right (neg_le_neg (le_abs_self t)) (by positivity)
    have hb2 : -|m2| * R ^ 3 ≤ m2 * R ^ 2 := (mul_le_mul_of_nonpos_left
      (pow_le_pow_right₀ hR_ge (by decide)) (neg_nonpos.mpr (abs_nonneg m2))).trans
      (mul_le_mul_of_nonneg_right (neg_abs_le m2) (by positivity))
    have hb3 : -|m3| * R ^ 3 ≤ -m3 * R := (mul_le_mul_of_nonpos_left
      (le_self_pow₀ hR_ge (by decide)) (neg_nonpos.mpr (abs_nonneg m3))).trans
      (mul_le_mul_of_nonneg_right (neg_le_neg (le_abs_self m3)) hR_pos.le)
    have hb4 : -|d| * R ^ 3 ≤ d := (mul_le_mul_of_nonpos_left (one_le_pow₀ hR_ge)
      (neg_nonpos.mpr (abs_nonneg d))).trans (by rw [mul_one]; exact neg_abs_le d)
    have hpos : 0 < R ^ 4 - (|t| + |m2| + |m3| + |d|) * R ^ 3 := by
      rw [show R ^ 4 - (|t| + |m2| + |m3| + |d|) * R ^ 3 = R ^ 3 * 1 by dsimp [R]; ring]; positivity
    linarith [hb1, hb2, hb3, hb4, hpos]
  obtain ⟨r, hr_Icc, hr_root⟩ :=
    intermediate_value_Icc hR_pos.le M.charpoly.continuous.continuousOn ⟨h0.le, hR_eval.le⟩
  have hr_pos : 0 < r := lt_of_le_of_ne hr_Icc.1 (fun h ↦ by subst h; dsimp at hr_root; linarith)
  refine ⟨(r : ℂ), ?_, by simpa using hr_pos⟩
  change aeval (algebraMap ℝ ℂ r) M.charpoly = 0
  rw [aeval_algebraMap_apply_eq_algebraMap_eval, show M.charpoly.eval r = 0 from hr_root, map_zero]

private lemma nonneg_of_forall_re_nonpos_quadratic {p q : ℝ}
    (h : ∀ μ : ℂ, μ ^ 2 + (p : ℂ) * μ + (q : ℂ) = 0 → μ.re ≤ 0) : 0 ≤ p ∧ 0 ≤ q := by
  have hq : 0 ≤ q := by
    by_contra hq_neg; push Not at hq_neg
    let R : ℝ := 1 + |p| + |q|; have hR : 1 ≤ R := by linarith [abs_nonneg p, abs_nonneg q]
    have hR_pos : 0 < R ^ 2 + p * R + q := by have := neg_abs_le p; have := neg_abs_le q; nlinarith
    obtain ⟨r, hr_Icc, hr⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ R)
      (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2 + p * x + q).continuousOn ⟨by linarith, hR_pos.le⟩
    dsimp only at hr
    have hr_pos : 0 < r := lt_of_le_of_ne hr_Icc.1 (fun h0' ↦ by subst h0'; linarith)
    have := h (r : ℂ) (by exact_mod_cast hr); simp only [Complex.ofReal_re] at this; linarith
  refine ⟨?_, hq⟩; by_contra hp_neg; push Not at hp_neg
  rcases le_or_gt 0 (p ^ 2 - 4 * q) with hdisc | hdisc
  · let r : ℝ := (-p + Real.sqrt (p ^ 2 - 4 * q)) / 2
    have hr : r ^ 2 + p * r + q = 0 := by dsimp [r]; linear_combination (Real.sq_sqrt hdisc) / 4
    have := h (r : ℂ) (by exact_mod_cast hr); simp only [Complex.ofReal_re] at this
    dsimp [r] at this; linarith [Real.sqrt_nonneg (p ^ 2 - 4 * q)]
  · let μ : ℂ := ⟨-p / 2, Real.sqrt (4 * q - p ^ 2) / 2⟩
    have hμ : μ ^ 2 + (p : ℂ) * μ + (q : ℂ) = 0 := by
      rw [sq μ]; apply Complex.ext
      · simp only [μ, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.zero_re]; linear_combination -(Real.sq_sqrt (by linarith : 0 ≤ 4 * q - p ^ 2)) / 4
      · simp only [μ, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.zero_im]; ring
    have := h μ hμ; dsimp [μ] at this; linarith

private lemma exists_charpoly_re_pos_of_quartic_m2_neg {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hm2 : M.principalMinorSum 2 < 0) : ∃ μ : ℂ, aeval μ M.charpoly = 0 ∧ 0 < μ.re := by
  by_contra hno; push Not at hno
  obtain ⟨p1, q1, p2, q2, hfac⟩ := Polynomial.exists_quartic_eq_mul_monic_quadratics
    (-M.trace) (M.principalMinorSum 2) (-M.principalMinorSum 3) M.det
  have hchar : M.charpoly = (X ^ 2 + C p1 * X + C q1) * (X ^ 2 + C p2 * X + C q2) := by
    rw [Matrix.charpoly_fin_four, ← hfac]; simp only [map_neg]; ring
  obtain ⟨_, hm2_eq, _, _, _, _⟩ := Polynomial.routhHurwitz_quartic_factor_id hfac.symm
  obtain ⟨hp1, hq1⟩ := nonneg_of_forall_re_nonpos_quadratic fun μ hμ ↦ hno μ
    (by rw [hchar, map_mul, show aeval μ (X ^ 2 + C p1 * X + C q1) = 0 by simpa using hμ, zero_mul])
  obtain ⟨hp2, hq2⟩ := nonneg_of_forall_re_nonpos_quadratic fun μ hμ ↦ hno μ
    (by rw [hchar, map_mul, show aeval μ (X ^ 2 + C p2 * X + C q2) = 0 by simpa using hμ, mul_zero])
  linarith [add_nonneg (add_nonneg hq1 hq2) (mul_nonneg hp1 hp2)]

private noncomputable def benchQ (b y : ℝ) : ℝ :=
  eps1Q 1 1 (87 / 2) 1 1 (1 / 128) b (1 / 2) 1 1 y
private noncomputable def benchF (b : ℝ) : (Fin 4 → ℝ) → Fin 4 → ℝ :=
  viroField 1 1 (87 / 2) 1 1 (1 / 128) b (1 / 2) 1 1 1
private noncomputable def benchU (b y : ℝ) : Fin 4 → ℝ :=
  eps1EquilibriumOfY (87 / 2) 1 1 (1 / 128) b (1 / 2) 1 1 y
private noncomputable def benchJ (b : ℝ) (u : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  viroJacobian 1 1 (87 / 2) 1 1 (1 / 128) b (1 / 2) 1 1 1 u
private noncomputable def benchC3 (x y : ℝ) : ℝ := 89 / 2 * x + 3 * y + 65 / 128
private noncomputable def benchC2P (x y : ℝ) : ℝ :=
  87 / 2 * x ^ 2 + 90 * x * y + 217 / 256 * x + 4 * y ^ 2 + 65 / 64 * y + 1 / 256
private noncomputable def benchC2N (b x v : ℝ) : ℝ := 87 / 256 * b * x + 7395 / 4 * x * v
private noncomputable def benchC1P (b x y v : ℝ) : ℝ :=
  87 * x ^ 2 * y + 87 / 256 * x ^ 2 + 7569 / 512 * b * x * v + 3567 / 512 * x * v +
    91 * x * y ^ 2 + 347 / 256 * x * y + 1 / 256 * x + 2 * y ^ 3 + 129 / 128 * y ^ 2 + 1 / 256 * y
private noncomputable def benchC1N (b x y v : ℝ) : ℝ :=
  87 / 256 * b * x ^ 2 + 87 / 256 * b * x * y + 3654 * x * v * y
private noncomputable def benchC0P (b x y v : ℝ) : ℝ :=
  87 / 2 * x ^ 2 * v * y + 87 * x ^ 2 * y ^ 2 + 87 / 256 * x ^ 2 * y +
    7569 / 512 * b * x * v * y + 3567 / 512 * x * v * y + 2 * x * y ^ 3 +
    129 / 128 * x * y ^ 2 + 1 / 256 * x * y
private noncomputable def benchC0N (b x y v : ℝ) : ℝ :=
  87 / 256 * b * x ^ 2 * y + 7569 / 4 * x * v ^ 2 * y + 3741 * x * v * y ^ 2

private lemma benchQ_eval (b y : ℝ) : benchQ b y =
    (128⁻¹ * (b - 1) - y) * (y + 2⁻¹) * (1 - y) - (y + 128⁻¹) * (y + 2⁻¹) ^ 2 / (87 / 2) -
      87 / 2 * y * (128⁻¹ * (b - 1) - y) ^ 2 := by
  rw [benchQ, eps1Q_apply, eps1F_apply, eps1G_apply, eps1H_apply]; ring

private lemma benchJ_charpoly_coeffs {b y : ℝ} (hb : 1 < b)
    (hy_mem : y ∈ Ioo (0 : ℝ) (eps1YBound 1 1 (1 / 128) b 1)) (hQ : benchQ b y = 0) :
    let u := benchU b y; let J := benchJ b u
    (-J.trace) = benchC3 (u 0) y ∧
      J.principalMinorSum 2 = benchC2P (u 0) y - benchC2N b (u 0) (u 2) ∧
      (-J.principalMinorSum 3) = benchC1P b (u 0) y (u 2) - benchC1N b (u 0) y (u 2) ∧
      J.det = benchC0P b (u 0) y (u 2) - benchC0N b (u 0) y (u 2) := by
  intro u J
  obtain ⟨hu_pos, hfield⟩ := (eps1_interior_equilibrium_iff one_pos one_pos
    (by norm_num : (0 : ℝ) < 87 / 2) one_pos one_pos (by norm_num : (0 : ℝ) < 1 / 128)
    (by norm_num : (0 : ℝ) < 1 / 2) zero_le_one one_pos u).mpr
    ⟨hb, by simpa [u, benchU] using hy_mem, by simpa [u, benchU, benchQ] using hQ,
      by simp [u, benchU]⟩
  rw [mem_posOrthant4_iff] at hu_pos
  have h0 := congrFun hfield 0; simp only [viroField_apply_zero, Pi.zero_apply] at h0
  have h0_div := mul_left_cancel₀ (hu_pos 0).ne' (by linear_combination h0 :
    u 0 * (1 - (u 0 + u 1) - (87 / 2 : ℝ) * u 2) = u 0 * 0)
  have hj00 : J 0 0 = -u 0 := by dsimp [J, benchJ]; rw [viroJacobian_0_0]; linear_combination h0_div
  have hu1 : u 1 = y := eps1EquilibriumOfY_apply_one ..
  have hu3 : u 3 = y := by dsimp [u, benchU]; rw [eps1EquilibriumOfY_apply_three]; ring
  obtain ⟨h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33⟩ :
      J 0 1 = -u 0 ∧ J 0 2 = -(87 / 2) * u 0 ∧ J 0 3 = 0 ∧ J 1 0 = (87 / 2) * u 2 ∧
      J 1 1 = -(1 / 128) - y ∧ J 1 2 = (87 / 2) * u 0 ∧ J 1 3 = -y ∧
      J 2 0 = -(87 / 2) * u 2 ∧ J 2 1 = b * (1 / 128) ∧
      J 2 2 = -(87 / 2) * u 0 - (1 / 2) - y ∧ J 2 3 = -u 2 ∧ J 3 0 = 0 ∧
      J 3 1 = y ∧ J 3 2 = 0 ∧ J 3 3 = -y := by simp [J, benchJ, hu1, hu3]; ring
  refine ⟨by rw [Matrix.trace_fin_four, hj00, h11, h22, h33]; dsimp [benchC3]; ring,
    by rw [Matrix.principalMinorSum_two_fin_four, hj00, h01, h02, h03, h10, h11, h12, h13,
      h20, h21, h22, h23, h30, h31, h32, h33]; dsimp [benchC2P, benchC2N]; ring,
    by rw [Matrix.principalMinorSum_three_fin_four, hj00, h01, h02, h03, h10, h11, h12, h13,
      h20, h21, h22, h23, h30, h31, h32, h33]; dsimp [benchC1P, benchC1N]; ring,
    by rw [Matrix.det_fin_four_quartic_routh_hurwitz, hj00, h01, h02, h03, h10, h11, h12, h13,
      h20, h21, h22, h23, h30, h31, h32, h33]; dsimp [benchC0P, benchC0N]; ring⟩

private def benchBoundsOk (b xlo xhi ylo yhi vlo vhi : ℝ) : Prop :=
  1 < b ∧ 0 ≤ xlo ∧ 0 < ylo ∧ ylo ≤ yhi ∧ yhi < (b - 1) / 128 ∧ 0 ≤ vlo ∧
    xlo ≤ (ylo + 1 / 128) * (ylo + 1 / 2) / ((87 / 2) * ((b - 1) / 128 - ylo)) ∧
    (yhi + 1 / 128) * (yhi + 1 / 2) / ((87 / 2) * ((b - 1) / 128 - yhi)) ≤ xhi ∧
    vlo ≤ ylo * ((b - 1) / 128 - yhi) / (yhi + 1 / 2) ∧
    yhi * ((b - 1) / 128 - ylo) / (ylo + 1 / 2) ≤ vhi

private lemma bench_eq_in_interval {b xlo xhi ylo yhi vlo vhi : ℝ}
    (hbds : benchBoundsOk b xlo xhi ylo yhi vlo vhi)
    (hchg : (0 < benchQ b ylo ∧ benchQ b yhi < 0) ∨ (benchQ b ylo < 0 ∧ 0 < benchQ b yhi)) :
    ∃ y ∈ Ioo ylo yhi, let u := benchU b y; let J := benchJ b u
      u ∈ posOrthant4 ∧ benchF b u = 0 ∧ u 0 ∈ Icc xlo xhi ∧ u 2 ∈ Icc vlo vhi ∧
      (-J.trace) = benchC3 (u 0) y ∧
      J.principalMinorSum 2 = benchC2P (u 0) y - benchC2N b (u 0) (u 2) ∧
      (-J.principalMinorSum 3) = benchC1P b (u 0) y (u 2) - benchC1N b (u 0) y (u 2) ∧
      J.det = benchC0P b (u 0) y (u 2) - benchC0N b (u 0) y (u 2) := by
  rcases hbds with ⟨hb, _, hlo, hlohi, hhi, _, hx1, hx2, hv1, hv2⟩
  have hyb_eq : eps1YBound 1 1 (1 / 128) b 1 = (b - 1) / 128 := by rw [eps1YBound_def]; ring
  have hcont : ContinuousOn (benchQ b) (Icc ylo yhi) :=
    (continuous_eps1Q one_pos.ne' (by norm_num) one_pos.ne').continuousOn
  obtain ⟨y, hy_Icc, hy_root⟩ : ∃ y ∈ Icc ylo yhi, benchQ b y = 0 := hchg.elim
    (fun h ↦ intermediate_value_Icc' hlohi hcont ⟨h.2.le, h.1.le⟩)
    (fun h ↦ intermediate_value_Icc hlohi hcont ⟨h.1.le, h.2.le⟩)
  have hy_Ioo : y ∈ Ioo ylo yhi := by
    rcases hchg with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨lt_of_le_of_ne hy_Icc.1
      (fun h ↦ by subst h; linarith), lt_of_le_of_ne hy_Icc.2 (fun h ↦ by subst h; linarith)⟩
  have hy0 : 0 < y := hlo.trans hy_Ioo.1; have hyhi0 : 0 < yhi := hlo.trans_le hlohi
  have hy_b : 0 < (b - 1) / 128 - y := sub_pos.mpr (hy_Ioo.2.trans hhi)
  have hylo_b : 0 < (b - 1) / 128 - ylo := sub_pos.mpr (hlohi.trans_lt hhi)
  have hyhi_b : 0 < (b - 1) / 128 - yhi := sub_pos.mpr hhi
  have hy_yb : y ∈ Ioo 0 (eps1YBound 1 1 (1 / 128) b 1) :=
    ⟨hy0, hy_Ioo.2.trans (by rw [hyb_eq]; exact hhi)⟩
  obtain ⟨hu_pos, hu_field⟩ := (eps1_interior_equilibrium_iff one_pos one_pos
    (by norm_num : (0 : ℝ) < 87 / 2) one_pos one_pos (by norm_num : (0 : ℝ) < 1 / 128)
    (by norm_num : (0 : ℝ) < 1 / 2) zero_le_one one_pos (benchU b y)).mpr
    ⟨hb, by simpa [benchU] using hy_yb, by simpa [benchU, benchQ] using hy_root,
      by simp [benchU]⟩
  have hXeq : ∀ z : ℝ, benchU b z 0 =
      (z + 1 / 128) * (z + 1 / 2) / ((87 / 2) * ((b - 1) / 128 - z)) := fun z ↦ by
    rw [benchU, eps1EquilibriumOfY_apply_zero, eps1F_apply, eps1G_apply, eps1H_apply]; ring
  have hVeq : ∀ z : ℝ, benchU b z 2 = z * ((b - 1) / 128 - z) / (z + 1 / 2) := fun z ↦ by
    rw [benchU, eps1EquilibriumOfY_apply_two, eps1F_apply, eps1G_apply]; ring
  obtain ⟨hc3, hc2, hc1, hc0⟩ := benchJ_charpoly_coeffs hb hy_yb hy_root
  have hx_lo : xlo ≤ benchU b y 0 :=
    hx1.trans (by rw [hXeq]; gcongr <;> linarith only [hy_Ioo.1])
  have hx_hi : benchU b y 0 ≤ xhi :=
    le_trans (by rw [hXeq]; gcongr <;> linarith only [hy_Ioo.2]) hx2
  have hv_lo : vlo ≤ benchU b y 2 :=
    hv1.trans (by rw [hVeq]; gcongr <;> linarith only [hy_Ioo.1, hy_Ioo.2])
  have hv_hi : benchU b y 2 ≤ vhi :=
    le_trans (by rw [hVeq]; gcongr <;> linarith only [hy_Ioo.1, hy_Ioo.2]) hv2
  exact ⟨y, hy_Ioo, hu_pos, hu_field, ⟨hx_lo, hx_hi⟩, ⟨hv_lo, hv_hi⟩, hc3, hc2, hc1, hc0⟩

private lemma bench_stable_witness {b xlo xhi ylo yhi vlo vhi : ℝ}
    (hbds : benchBoundsOk b xlo xhi ylo yhi vlo vhi)
    (hQ1 : 0 < benchQ b ylo) (hQ2 : benchQ b yhi < 0)
    (hH : 0 < benchC3 xlo ylo ∧ 0 < benchC2P xlo ylo - benchC2N b xhi vhi ∧
      0 < benchC1P b xlo ylo vlo - benchC1N b xhi yhi vhi ∧
      0 < benchC0P b xlo ylo vlo - benchC0N b xhi yhi vhi ∧
      0 < benchC3 xlo ylo * (benchC2P xlo ylo - benchC2N b xhi vhi) *
          (benchC1P b xlo ylo vlo - benchC1N b xhi yhi vhi) -
          (benchC1P b xhi yhi vhi - benchC1N b xlo ylo vlo) ^ 2 -
          benchC3 xhi yhi ^ 2 * (benchC0P b xhi yhi vhi - benchC0N b xlo ylo vlo)) :
    ∃ u ∈ posOrthant4, benchF b u = 0 ∧ u 1 ∈ Ioo ylo yhi ∧ (benchJ b u).IsHurwitzStable ∧
      ODE.IsLocallyAsymptoticallyStable (benchF b) u ∧
      ODE.IsLocalAsympStableOn (benchF b) posOrthant4 u := by
  have ⟨hb, hx0, hlo, _, _, hv0, _⟩ := hbds; rcases hH with ⟨hc3, hc2, hc1, hc0, hH3⟩
  obtain ⟨y, hy_Ioo, hu_pos, hu_f, hX, hV, hc3_eq, hc2_eq, hc1_eq, hc0_eq⟩ :=
    bench_eq_in_interval hbds (Or.inl ⟨hQ1, hQ2⟩)
  set u := benchU b y; set J := benchJ b u
  have hb0 : 0 ≤ b := (zero_lt_one.trans hb).le; have hy0 : 0 ≤ y := (hlo.trans hy_Ioo.1).le
  have hu0 : 0 ≤ u 0 := hx0.trans hX.1; have hu2 : 0 ≤ u 2 := hv0.trans hV.1
  have hxhi : 0 ≤ xhi := hu0.trans hX.2; have hyhi : 0 ≤ yhi := hy0.trans hy_Ioo.2.le
  have hvhi : 0 ≤ vhi := hu2.trans hV.2
  obtain ⟨hc3_lo, hc3_hi, hc2_lo, hc1_lo, hc1_hi, hc0_lo, hc0_hi⟩ :
      benchC3 xlo ylo ≤ -J.trace ∧ -J.trace ≤ benchC3 xhi yhi ∧
      benchC2P xlo ylo - benchC2N b xhi vhi ≤ J.principalMinorSum 2 ∧
      benchC1P b xlo ylo vlo - benchC1N b xhi yhi vhi ≤ -J.principalMinorSum 3 ∧
      -J.principalMinorSum 3 ≤ benchC1P b xhi yhi vhi - benchC1N b xlo ylo vlo ∧
      benchC0P b xlo ylo vlo - benchC0N b xhi yhi vhi ≤ J.det ∧
      J.det ≤ benchC0P b xhi yhi vhi - benchC0N b xlo ylo vlo := by
    rw [hc3_eq, hc2_eq, hc1_eq, hc0_eq]
    dsimp [benchC3, benchC2P, benchC2N, benchC1P, benchC1N, benchC0P, benchC0N]
    refine ⟨by linarith [hX.1, hy_Ioo.1], by linarith [hX.2, hy_Ioo.2], ?_, ?_, ?_, ?_, ?_⟩ <;>
      gcongr <;> linarith only [hX.1, hX.2, hy_Ioo.1, hy_Ioo.2, hV.1, hV.2]
  have h1 := hc3.trans_le hc3_lo; have h2 := hc2.trans_le hc2_lo
  have h3 := hc1.trans_le hc1_lo; have h4 := hc0.trans_le hc0_lo
  have hHp : benchC3 xlo ylo * (benchC2P xlo ylo - benchC2N b xhi vhi) *
      (benchC1P b xlo ylo vlo - benchC1N b xhi yhi vhi) ≤
      (-J.trace) * J.principalMinorSum 2 * (-J.principalMinorSum 3) := by gcongr
  have hHs1 : (-J.principalMinorSum 3) ^ 2 ≤
      (benchC1P b xhi yhi vhi - benchC1N b xlo ylo vlo) ^ 2 := by gcongr
  have hHs2 : (-J.trace) ^ 2 * J.det ≤
      benchC3 xhi yhi ^ 2 * (benchC0P b xhi yhi vhi - benchC0N b xlo ylo vlo) := by gcongr
  have hJ : J.IsHurwitzStable := (Matrix.isHurwitzStable_fin_four_iff_minimal J).mpr
    ⟨by linarith, by linarith, h4, by linarith⟩
  obtain ⟨hlas, hloc⟩ := eps1_asymp_stable_of_isHurwitzStable hu_pos hu_f hJ
  exact ⟨u, hu_pos, hu_f, by simpa [u, benchU] using hy_Ioo, hJ, hlas, hloc⟩

private lemma bench_unstable_witness {b xlo xhi ylo yhi vlo vhi : ℝ}
    (hbds : benchBoundsOk b xlo xhi ylo yhi vlo vhi)
    (hchg : (0 < benchQ b ylo ∧ benchQ b yhi < 0) ∨ (benchQ b ylo < 0 ∧ 0 < benchQ b yhi))
    (hbad : benchC2P xhi yhi - benchC2N b xlo vlo < 0 ∨
      benchC0P b xhi yhi vhi - benchC0N b xlo ylo vlo < 0) :
    ∃ u ∈ posOrthant4, benchF b u = 0 ∧ u 1 ∈ Ioo ylo yhi ∧
      ODE.IsLocalUnstableOn (benchF b) posOrthant4 u ∧ ¬ ODE.IsLyapunovStable (benchF b) u := by
  have ⟨hb, hx0, hlo, _, _, hv0, _⟩ := hbds
  obtain ⟨y, hy_Ioo, hu_pos, hu_f, hX, hV, _, hc2_eq, _, hc0_eq⟩ := bench_eq_in_interval hbds hchg
  set u := benchU b y; set J := benchJ b u
  have hb0 : 0 ≤ b := (zero_lt_one.trans hb).le; have hy0 : 0 ≤ y := (hlo.trans hy_Ioo.1).le
  have hu0 : 0 ≤ u 0 := hx0.trans hX.1; have hu2 : 0 ≤ u 2 := hv0.trans hV.1
  have hxhi : 0 ≤ xhi := hu0.trans hX.2; have hyhi : 0 ≤ yhi := hy0.trans hy_Ioo.2.le
  have hvhi : 0 ≤ vhi := hu2.trans hV.2
  have heig : ∃ μ : ℂ, aeval μ J.charpoly = 0 ∧ 0 < μ.re := by
    rcases hbad with hm2 | hdet
    · refine exists_charpoly_re_pos_of_quartic_m2_neg (lt_of_le_of_lt ?_ hm2)
      rw [hc2_eq]; dsimp [benchC2P, benchC2N]; gcongr <;> linarith only [hX.1, hX.2, hy_Ioo.2, hV.1]
    · refine exists_pos_eigenvalue_of_quartic_det_neg (lt_of_le_of_lt ?_ hdet)
      rw [hc0_eq]; dsimp [benchC0P, benchC0N]
      gcongr <;> linarith only [hX.1, hX.2, hy_Ioo.1, hy_Ioo.2, hV.1, hV.2]
  obtain ⟨hunst, hnot⟩ := eps1_unstable_of_exists_charpoly_re_pos hu_pos hu_f heig
  exact ⟨u, hu_pos, hu_f, by simpa [u, benchU] using hy_Ioo, hunst, hnot⟩

private lemma bench_three_witness {b ylo₁ yhi₁ ylo₂ yhi₂ ylo₃ yhi₃ : ℝ}
    (hgap1 : yhi₁ ≤ ylo₂) (hgap2 : yhi₂ ≤ ylo₃)
    (hu₁ : ∃ u₁ ∈ posOrthant4, benchF b u₁ = 0 ∧ u₁ 1 ∈ Ioo ylo₁ yhi₁ ∧
      ODE.IsLocalUnstableOn (benchF b) posOrthant4 u₁ ∧ ¬ ODE.IsLyapunovStable (benchF b) u₁)
    (hu₂ : ∃ u₂ ∈ posOrthant4, benchF b u₂ = 0 ∧ u₂ 1 ∈ Ioo ylo₂ yhi₂ ∧
      ODE.IsLocalUnstableOn (benchF b) posOrthant4 u₂ ∧ ¬ ODE.IsLyapunovStable (benchF b) u₂)
    (hu₃ : ∃ u₃ ∈ posOrthant4, benchF b u₃ = 0 ∧ u₃ 1 ∈ Ioo ylo₃ yhi₃ ∧
      (benchJ b u₃).IsHurwitzStable ∧ ODE.IsLocallyAsymptoticallyStable (benchF b) u₃ ∧
      ODE.IsLocalAsympStableOn (benchF b) posOrthant4 u₃) :
    let S : Set (Fin 4 → ℝ) := {u ∈ posOrthant4 | benchF b u = 0}
    ∃ u₁ u₂ u₃ : Fin 4 → ℝ, u₁ 1 < u₂ 1 ∧ u₂ 1 < u₃ 1 ∧ S = {u₁, u₂, u₃} ∧ S.ncard = 3 ∧
      (u₁ 1 ∈ Ioo ylo₁ yhi₁ ∧ ODE.IsLocalUnstableOn (benchF b) posOrthant4 u₁ ∧
        ¬ ODE.IsLyapunovStable (benchF b) u₁) ∧
      (u₂ 1 ∈ Ioo ylo₂ yhi₂ ∧ ODE.IsLocalUnstableOn (benchF b) posOrthant4 u₂ ∧
        ¬ ODE.IsLyapunovStable (benchF b) u₂) ∧
      (u₃ 1 ∈ Ioo ylo₃ yhi₃ ∧ (benchJ b u₃).IsHurwitzStable ∧
        ODE.IsLocallyAsymptoticallyStable (benchF b) u₃ ∧
        ODE.IsLocalAsympStableOn (benchF b) posOrthant4 u₃) := by
  intro S; rcases hu₁ with ⟨u₁, hp1, hf1, hy1, hu1, hn1⟩
  rcases hu₂ with ⟨u₂, hp2, hf2, hy2, hu2, hn2⟩; rcases hu₃ with ⟨u₃, hp3, hf3, hy3, hj3, hl3, ho3⟩
  have h12 : u₁ 1 < u₂ 1 := hy1.2.trans_le (hgap1.trans hy2.1.le)
  have h23 : u₂ 1 < u₃ 1 := hy2.2.trans_le (hgap2.trans hy3.1.le)
  obtain ⟨hS_fin, hS_le, _⟩ := eps1_at_most_three_interior_equilibria one_pos one_pos (by norm_num)
    one_pos one_pos (by norm_num) (by norm_num) zero_le_one one_pos (lam := 1) (K := 1)
    (beta := 87 / 2) (rho := 1) (betaY := 1) (gamma := 1 / 128) (b := b) (delta := 1 / 2)
    (betaV := 1) (c := 1)
  have hn12 : u₁ ≠ u₂ := fun h ↦ h12.ne (congrFun h 1)
  have hn13 : u₁ ≠ u₃ := fun h ↦ (h12.trans h23).ne (congrFun h 1)
  have hn23 : u₂ ≠ u₃ := fun h ↦ h23.ne (congrFun h 1)
  let F : Finset (Fin 4 → ℝ) := {u₁, u₂, u₃}
  have hF_sub : F ⊆ hS_fin.toFinset := fun u hu ↦ by
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hu
    rw [Set.Finite.mem_toFinset]; rcases hu with rfl | rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
  have hF_card : F.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hn12, hn13]), Finset.card_pair hn23]
  have hS_le' : hS_fin.toFinset.card ≤ 3 := by
    rwa [← hS_fin.coe_toFinset, Set.ncard_coe_finset] at hS_le
  have hS_eq : S = (F : Set (Fin 4 → ℝ)) := by
    dsimp only [S, benchF]
    rw [← hS_fin.coe_toFinset, ← Finset.eq_of_subset_of_card_le hF_sub (by omega)]
  exact ⟨u₁, u₂, u₃, h12, h23, by simpa [F] using hS_eq,
    by rw [hS_eq, Set.ncard_coe_finset, hF_card], ⟨hy1, hu1, hn1⟩, ⟨hy2, hu2, hn2⟩,
    ⟨hy3, hj3, hl3, ho3⟩⟩

private lemma bench_unique_of_discr_neg {b : ℝ}
    (hR0 : 1 < basicReprNumber 1 (87 / 2) b (1 / 2))
    (ha3 : eps1A3 1 1 (87 / 2) 1 1 1 1 < 0)
    (hD : eps1Discr (eps1A3 1 1 (87 / 2) 1 1 1 1)
      (eps1A2 1 1 (87 / 2) 1 1 (1 / 128) b (1 / 2) 1 1)
      (eps1A1 1 1 (87 / 2) 1 1 (1 / 128) b (1 / 2) 1 1)
      (eps1A0 1 1 (87 / 2) (1 / 128) b (1 / 2) 1) < 0) :
    let S : Set (Fin 4 → ℝ) := {u ∈ posOrthant4 | benchF b u = 0}
    S.ncard = 1 ∧ ∃! u, u ∈ S :=
  (eps1_a3_neg_discriminant_cases one_pos one_pos (by norm_num) one_pos one_pos (by norm_num)
    (by norm_num) zero_le_one one_pos hR0 ha3).1 hD



private lemma bench_params_discr_lt {b : ℝ}
    (hR0 : 1 < basicReprNumber 1 (87 / 2) b (1 / 2))
    (hD : eps1Discr (eps1A3 1 1 (87 / 2) 1 1 1 1)
      (eps1A2 1 1 (87 / 2) 1 1 (1 / 128) b (1 / 2) 1 1)
      (eps1A1 1 1 (87 / 2) 1 1 (1 / 128) b (1 / 2) 1 1)
      (eps1A0 1 1 (87 / 2) (1 / 128) b (1 / 2) 1) < 0) :
    let S : Set (Fin 4 → ℝ) := {u ∈ posOrthant4 | benchF b u = 0}
    1 < basicReprNumber 1 (87 / 2) b (1 / 2) ∧ eps1A3 1 1 (87 / 2) 1 1 1 1 < 0 ∧
      eps1Discr (eps1A3 1 1 (87 / 2) 1 1 1 1)
        (eps1A2 1 1 (87 / 2) 1 1 (1 / 128) b (1 / 2) 1 1)
        (eps1A1 1 1 (87 / 2) 1 1 (1 / 128) b (1 / 2) 1 1)
        (eps1A0 1 1 (87 / 2) (1 / 128) b (1 / 2) 1) < 0 ∧
      S.ncard = 1 ∧ (∃! u, u ∈ S) := by
  have ha3 : eps1A3 1 1 (87 / 2) 1 1 1 1 < 0 := by norm_num [eps1A3_def]
  obtain ⟨hcard, huniq⟩ := bench_unique_of_discr_neg hR0 ha3 hD
  exact ⟨hR0, ha3, hD, hcard, huniq⟩

private lemma bench_three_witness_pack {b ylo₁ yhi₁ ylo₂ yhi₂ ylo₃ yhi₃ : ℝ}
    (hR0 : 1 < basicReprNumber 1 (87 / 2) b (1 / 2))
    (hD : 0 < eps1Discr (eps1A3 1 1 (87 / 2) 1 1 1 1)
      (eps1A2 1 1 (87 / 2) 1 1 (1 / 128) b (1 / 2) 1 1)
      (eps1A1 1 1 (87 / 2) 1 1 (1 / 128) b (1 / 2) 1 1)
      (eps1A0 1 1 (87 / 2) (1 / 128) b (1 / 2) 1))
    (hgap1 : yhi₁ ≤ ylo₂) (hgap2 : yhi₂ ≤ ylo₃)
    (hu₁ : ∃ u₁ ∈ posOrthant4, benchF b u₁ = 0 ∧ u₁ 1 ∈ Ioo ylo₁ yhi₁ ∧
      ODE.IsLocalUnstableOn (benchF b) posOrthant4 u₁ ∧ ¬ ODE.IsLyapunovStable (benchF b) u₁)
    (hu₂ : ∃ u₂ ∈ posOrthant4, benchF b u₂ = 0 ∧ u₂ 1 ∈ Ioo ylo₂ yhi₂ ∧
      ODE.IsLocalUnstableOn (benchF b) posOrthant4 u₂ ∧ ¬ ODE.IsLyapunovStable (benchF b) u₂)
    (hu₃ : ∃ u₃ ∈ posOrthant4, benchF b u₃ = 0 ∧ u₃ 1 ∈ Ioo ylo₃ yhi₃ ∧
      (benchJ b u₃).IsHurwitzStable ∧ ODE.IsLocallyAsymptoticallyStable (benchF b) u₃ ∧
      ODE.IsLocalAsympStableOn (benchF b) posOrthant4 u₃) :
    let S : Set (Fin 4 → ℝ) := {u ∈ posOrthant4 | benchF b u = 0}
    1 < basicReprNumber 1 (87 / 2) b (1 / 2) ∧ eps1A3 1 1 (87 / 2) 1 1 1 1 < 0 ∧
      0 < eps1Discr (eps1A3 1 1 (87 / 2) 1 1 1 1)
        (eps1A2 1 1 (87 / 2) 1 1 (1 / 128) b (1 / 2) 1 1)
        (eps1A1 1 1 (87 / 2) 1 1 (1 / 128) b (1 / 2) 1 1)
        (eps1A0 1 1 (87 / 2) (1 / 128) b (1 / 2) 1) ∧
      ∃ u₁ u₂ u₃ : Fin 4 → ℝ, u₁ 1 < u₂ 1 ∧ u₂ 1 < u₃ 1 ∧ S = {u₁, u₂, u₃} ∧ S.ncard = 3 ∧
        (u₁ 1 ∈ Ioo ylo₁ yhi₁ ∧ ODE.IsLocalUnstableOn (benchF b) posOrthant4 u₁ ∧
          ¬ ODE.IsLyapunovStable (benchF b) u₁) ∧
        (u₂ 1 ∈ Ioo ylo₂ yhi₂ ∧ ODE.IsLocalUnstableOn (benchF b) posOrthant4 u₂ ∧
          ¬ ODE.IsLyapunovStable (benchF b) u₂) ∧
        (u₃ 1 ∈ Ioo ylo₃ yhi₃ ∧ (benchJ b u₃).IsHurwitzStable ∧
          ODE.IsLocallyAsymptoticallyStable (benchF b) u₃ ∧
          ODE.IsLocalAsympStableOn (benchF b) posOrthant4 u₃) :=
  ⟨hR0, by norm_num [eps1A3_def], hD, bench_three_witness hgap1 hgap2 hu₁ hu₂ hu₃⟩

/-- **Benchmark witness `b = 27`**: `a_3 < 0`, `discr < 0`, unique interior equilibrium `E_+`,
which is Hurwitz stable and locally asymptotically stable on `posOrthant4`. -/
theorem eps1_witness_b27 :
    let lam : ℝ := 1; let K : ℝ := 1; let beta : ℝ := 87 / 2
    let rho : ℝ := 1; let betaY : ℝ := 1; let gamma : ℝ := 1 / 128
    let b : ℝ := 27; let delta : ℝ := 1 / 2; let betaV : ℝ := 1; let c : ℝ := 1
    let f := viroField lam K beta rho betaY gamma b delta betaV c 1
    let S : Set (Fin 4 → ℝ) := {u ∈ posOrthant4 | f u = 0}
    1 < basicReprNumber K beta b delta ∧ eps1A3 lam K beta rho betaY betaV c < 0 ∧
      eps1Discr (eps1A3 lam K beta rho betaY betaV c)
        (eps1A2 lam K beta rho betaY gamma b delta betaV c)
        (eps1A1 lam K beta rho betaY gamma b delta betaV c)
        (eps1A0 lam K beta gamma b delta c) < 0 ∧
      S.ncard = 1 ∧ (∃! u, u ∈ S) ∧
      ∃ u ∈ S, u 1 ∈ Ioo (1986 / 10000 : ℝ) (1987 / 10000) ∧
        (viroJacobian lam K beta rho betaY gamma b delta betaV c 1 u).IsHurwitzStable ∧
        ODE.IsLocallyAsymptoticallyStable f u ∧ ODE.IsLocalAsympStableOn f posOrthant4 u := by
  obtain ⟨hR0, ha3, hD, hcard, huniq⟩ := bench_params_discr_lt (b := 27)
    (by norm_num [basicReprNumber_def])
    (by norm_num [eps1Discr_def, eps1A3_def, eps1A2_def, eps1A1_def, eps1A0_def])
  obtain ⟨u, hu_pos, hu_f, hy, hJ, hlas, hloc⟩ := bench_stable_witness (b := 27)
    (xlo := 73 / 100) (xhi := 75 / 100) (ylo := 1986 / 10000) (yhi := 1987 / 10000)
    (vlo := 12 / 10000) (vhi := 13 / 10000) (by norm_num [benchBoundsOk])
    (by norm_num [benchQ_eval]) (by norm_num [benchQ_eval])
    (by norm_num [benchC3, benchC2P, benchC2N, benchC1P, benchC1N, benchC0P, benchC0N])
  exact ⟨hR0, ha3, hD, hcard, huniq, u, ⟨hu_pos, hu_f⟩, hy, hJ, hlas, hloc⟩

/-- **Benchmark witness `b = 59/2` (`29.5`)**: `a_3 < 0`, `discr > 0`, `3` interior equilibria
`E_- < E_im < E_+` with `E_-, E_im` unstable and `E_+` Hurwitz stable. -/
theorem eps1_witness_b29_5 :
    let lam : ℝ := 1; let K : ℝ := 1; let beta : ℝ := 87 / 2
    let rho : ℝ := 1; let betaY : ℝ := 1; let gamma : ℝ := 1 / 128
    let b : ℝ := 59 / 2; let delta : ℝ := 1 / 2; let betaV : ℝ := 1; let c : ℝ := 1
    let f := viroField lam K beta rho betaY gamma b delta betaV c 1
    let S : Set (Fin 4 → ℝ) := {u ∈ posOrthant4 | f u = 0}
    1 < basicReprNumber K beta b delta ∧ eps1A3 lam K beta rho betaY betaV c < 0 ∧
      0 < eps1Discr (eps1A3 lam K beta rho betaY betaV c)
        (eps1A2 lam K beta rho betaY gamma b delta betaV c)
        (eps1A1 lam K beta rho betaY gamma b delta betaV c)
        (eps1A0 lam K beta gamma b delta c) ∧
      ∃ u₁ u₂ u₃ : Fin 4 → ℝ, u₁ 1 < u₂ 1 ∧ u₂ 1 < u₃ 1 ∧
        S = {u₁, u₂, u₃} ∧ S.ncard = 3 ∧
        (u₁ 1 ∈ Ioo (98 / 1000 : ℝ) (100 / 1000) ∧
          ODE.IsLocalUnstableOn f posOrthant4 u₁ ∧ ¬ ODE.IsLyapunovStable f u₁) ∧
        (u₂ 1 ∈ Ioo (121 / 1000 : ℝ) (122 / 1000) ∧
          ODE.IsLocalUnstableOn f posOrthant4 u₂ ∧ ¬ ODE.IsLyapunovStable f u₂) ∧
        (u₃ 1 ∈ Ioo (2174 / 10000 : ℝ) (2175 / 10000) ∧
          (viroJacobian lam K beta rho betaY gamma b delta betaV c 1 u₃).IsHurwitzStable ∧
          ODE.IsLocallyAsymptoticallyStable f u₃ ∧ ODE.IsLocalAsympStableOn f posOrthant4 u₃) :=
  bench_three_witness_pack (b := 59 / 2)
    (by norm_num [basicReprNumber_def])
    (by norm_num [eps1Discr_def, eps1A3_def, eps1A2_def, eps1A1_def, eps1A0_def])
    (by norm_num) (by norm_num)
    (bench_unstable_witness (xlo := 11 / 1000) (xhi := 13 / 1000) (ylo := 98 / 1000)
      (yhi := 100 / 1000) (vlo := 19 / 1000) (vhi := 22 / 1000) (by norm_num [benchBoundsOk])
      (Or.inl ⟨by norm_num [benchQ_eval], by norm_num [benchQ_eval]⟩)
      (Or.inl (by norm_num [benchC2P, benchC2N])))
    (bench_unstable_witness (xlo := 17 / 1000) (xhi := 19 / 1000) (ylo := 121 / 1000)
      (yhi := 122 / 1000) (vlo := 19 / 1000) (vhi := 21 / 1000) (by norm_num [benchBoundsOk])
      (Or.inr ⟨by norm_num [benchQ_eval], by norm_num [benchQ_eval]⟩)
      (Or.inl (by norm_num [benchC2P, benchC2N])))
    (bench_stable_witness (xlo := 70 / 100) (xhi := 73 / 100) (ylo := 2174 / 10000)
      (yhi := 2175 / 10000) (vlo := 15 / 10000) (vhi := 16 / 10000) (by norm_num [benchBoundsOk])
      (by norm_num [benchQ_eval]) (by norm_num [benchQ_eval])
      (by norm_num [benchC3, benchC2P, benchC2N, benchC1P, benchC1N, benchC0P, benchC0N]))

/-- **Benchmark witness `b = 42`**: `a_3 < 0`, `discr > 0`, `3` interior equilibria
`E_- < E_im < E_+` with `E_-` (`c_2 < 0`) and `E_im` (`det < 0`) unstable and `E_+` Hurwitz
stable. -/
theorem eps1_witness_b42 :
    let lam : ℝ := 1; let K : ℝ := 1; let beta : ℝ := 87 / 2
    let rho : ℝ := 1; let betaY : ℝ := 1; let gamma : ℝ := 1 / 128
    let b : ℝ := 42; let delta : ℝ := 1 / 2; let betaV : ℝ := 1; let c : ℝ := 1
    let f := viroField lam K beta rho betaY gamma b delta betaV c 1
    let S : Set (Fin 4 → ℝ) := {u ∈ posOrthant4 | f u = 0}
    1 < basicReprNumber K beta b delta ∧ eps1A3 lam K beta rho betaY betaV c < 0 ∧
      0 < eps1Discr (eps1A3 lam K beta rho betaY betaV c)
        (eps1A2 lam K beta rho betaY gamma b delta betaV c)
        (eps1A1 lam K beta rho betaY gamma b delta betaV c)
        (eps1A0 lam K beta gamma b delta c) ∧
      ∃ u₁ u₂ u₃ : Fin 4 → ℝ, u₁ 1 < u₂ 1 ∧ u₂ 1 < u₃ 1 ∧
        S = {u₁, u₂, u₃} ∧ S.ncard = 3 ∧
        (u₁ 1 ∈ Ioo (42 / 1000 : ℝ) (44 / 1000) ∧
          ODE.IsLocalUnstableOn f posOrthant4 u₁ ∧ ¬ ODE.IsLyapunovStable f u₁) ∧
        (u₂ 1 ∈ Ioo (284 / 1000 : ℝ) (285 / 1000) ∧
          ODE.IsLocalUnstableOn f posOrthant4 u₂ ∧ ¬ ODE.IsLyapunovStable f u₂) ∧
        (u₃ 1 ∈ Ioo (308 / 1000 : ℝ) (309 / 1000) ∧
          (viroJacobian lam K beta rho betaY gamma b delta betaV c 1 u₃).IsHurwitzStable ∧
          ODE.IsLocallyAsymptoticallyStable f u₃ ∧ ODE.IsLocalAsympStableOn f posOrthant4 u₃) :=
  bench_three_witness_pack (b := 42)
    (by norm_num [basicReprNumber_def])
    (by norm_num [eps1Discr_def, eps1A3_def, eps1A2_def, eps1A1_def, eps1A0_def])
    (by norm_num) (by norm_num)
    (bench_unstable_witness (xlo := 2 / 1000) (xhi := 3 / 1000) (ylo := 42 / 1000)
      (yhi := 44 / 1000) (vlo := 21 / 1000) (vhi := 23 / 1000) (by norm_num [benchBoundsOk])
      (Or.inl ⟨by norm_num [benchQ_eval], by norm_num [benchQ_eval]⟩)
      (Or.inl (by norm_num [benchC2P, benchC2N])))
    (bench_unstable_witness (xlo := 144 / 1000) (xhi := 150 / 1000) (ylo := 284 / 1000)
      (yhi := 285 / 1000) (vlo := 127 / 10000) (vhi := 133 / 10000) (by norm_num [benchBoundsOk])
      (Or.inr ⟨by norm_num [benchQ_eval], by norm_num [benchQ_eval]⟩)
      (Or.inr (by norm_num [benchC0P, benchC0N])))
    (bench_stable_witness (xlo := 476 / 1000) (xhi := 521 / 1000) (ylo := 308 / 1000)
      (yhi := 309 / 1000) (vlo := 43 / 10000) (vhi := 48 / 10000) (by norm_num [benchBoundsOk])
      (by norm_num [benchQ_eval]) (by norm_num [benchQ_eval])
      (by norm_num [benchC3, benchC2P, benchC2N, benchC1P, benchC1N, benchC0P, benchC0N]))

/-- **Benchmark witness `b = 50`**: `a_3 < 0`, `discr < 0`, unique interior equilibrium `E_-`,
which is unstable (`c_2 < 0`). -/
theorem eps1_witness_b50 :
    let lam : ℝ := 1; let K : ℝ := 1; let beta : ℝ := 87 / 2
    let rho : ℝ := 1; let betaY : ℝ := 1; let gamma : ℝ := 1 / 128
    let b : ℝ := 50; let delta : ℝ := 1 / 2; let betaV : ℝ := 1; let c : ℝ := 1
    let f := viroField lam K beta rho betaY gamma b delta betaV c 1
    let S : Set (Fin 4 → ℝ) := {u ∈ posOrthant4 | f u = 0}
    1 < basicReprNumber K beta b delta ∧ eps1A3 lam K beta rho betaY betaV c < 0 ∧
      eps1Discr (eps1A3 lam K beta rho betaY betaV c)
        (eps1A2 lam K beta rho betaY gamma b delta betaV c)
        (eps1A1 lam K beta rho betaY gamma b delta betaV c)
        (eps1A0 lam K beta gamma b delta c) < 0 ∧
      S.ncard = 1 ∧ (∃! u, u ∈ S) ∧
      ∃ u ∈ S, u 1 ∈ Ioo (33 / 1000 : ℝ) (35 / 1000) ∧
        ODE.IsLocalUnstableOn f posOrthant4 u ∧ ¬ ODE.IsLyapunovStable f u := by
  obtain ⟨hR0, ha3, hD, hcard, huniq⟩ := bench_params_discr_lt (b := 50)
    (by norm_num [basicReprNumber_def])
    (by norm_num [eps1Discr_def, eps1A3_def, eps1A2_def, eps1A1_def, eps1A0_def])
  obtain ⟨u, hu_pos, hu_f, hy, hunst, hnot⟩ := bench_unstable_witness (b := 50)
    (xlo := 1 / 1000) (xhi := 2 / 1000) (ylo := 33 / 1000) (yhi := 35 / 1000)
    (vlo := 21 / 1000) (vhi := 23 / 1000) (by norm_num [benchBoundsOk])
    (Or.inl ⟨by norm_num [benchQ_eval], by norm_num [benchQ_eval]⟩)
    (Or.inl (by norm_num [benchC2P, benchC2N]))
  exact ⟨hR0, ha3, hD, hcard, huniq, u, ⟨hu_pos, hu_f⟩, hy, hunst, hnot⟩

/-- **Rational witness realizing `discr = 0` with `2` distinct interior equilibria**:
`Q(y) = (-4725/256) * (y - 1/3)^2 * (y - 13/35)` has double root `1/3` and simple root `13/35`
in `(0, 1/2)`. -/
theorem eps1_witness_discr_zero_two_eq :
    let lam : ℝ := 25 / 4; let K : ℝ := 1; let beta : ℝ := 20
    let rho : ℝ := 1; let betaY : ℝ := 1; let gamma : ℝ := 1
    let b : ℝ := 3 / 2; let delta : ℝ := 1 / 4; let betaV : ℝ := 1 / 4; let c : ℝ := 1
    let f := viroField lam K beta rho betaY gamma b delta betaV c 1
    let S : Set (Fin 4 → ℝ) := {u ∈ posOrthant4 | f u = 0}
    let u₁ := eps1EquilibriumOfY beta rho betaY gamma b delta betaV c (1 / 3)
    let u₂ := eps1EquilibriumOfY beta rho betaY gamma b delta betaV c (13 / 35)
    1 < basicReprNumber K beta b delta ∧ eps1A3 lam K beta rho betaY betaV c < 0 ∧
      eps1Discr (eps1A3 lam K beta rho betaY betaV c)
        (eps1A2 lam K beta rho betaY gamma b delta betaV c)
        (eps1A1 lam K beta rho betaY gamma b delta betaV c)
        (eps1A0 lam K beta gamma b delta c) = 0 ∧
      S = {u₁, u₂} ∧ u₁ ≠ u₂ ∧ S.ncard = 2 := by
  intro lam K beta rho betaY gamma b delta betaV c f S u₁ u₂
  have hQfac : ∀ y : ℝ, eps1Q lam K beta rho betaY gamma b delta betaV c y =
      (-4725 / 256) * (y - 1 / 3) ^ 2 * (y - 13 / 35) := fun y ↦ by
    rw [eps1Q_eq_cubic (by norm_num) (by norm_num) (by norm_num), eps1A3_def, eps1A2_def,
      eps1A1_def, eps1A0_def]; dsimp [lam, K, beta, rho, betaY, gamma, b, delta, betaV, c]; ring
  have hyb : eps1YBound rho betaY gamma b c = 1 / 2 := by
    rw [eps1YBound_def]; dsimp [rho, betaY, gamma, b, c]; norm_num
  have h12_ne : u₁ ≠ u₂ := fun h ↦ by
    have := congrFun h 1; dsimp [u₁, u₂] at this; norm_num at this
  have hmem : ∀ r ∈ ({1 / 3, 13 / 35} : Set ℝ),
      eps1EquilibriumOfY beta rho betaY gamma b delta betaV c r ∈ S := fun r hr ↦
    (eps1_interior_equilibrium_iff (by norm_num) one_pos (by norm_num) one_pos one_pos one_pos
      (by norm_num) (by norm_num) one_pos _).mpr ⟨by norm_num,
        by rw [eps1EquilibriumOfY_apply_one, hyb]; rcases hr with rfl | rfl <;> norm_num,
        by rw [eps1EquilibriumOfY_apply_one, hQfac]; rcases hr with rfl | rfl <;> norm_num,
        by rw [eps1EquilibriumOfY_apply_one]⟩
  have hS_eq : S = {u₁, u₂} := by
    ext u; rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hu ↦ ?_, fun h ↦ h.elim (· ▸ hmem _ (Or.inl rfl)) (· ▸ hmem _ (Or.inr rfl))⟩
    obtain ⟨_, _, hQ, hu_eq⟩ := (eps1_interior_equilibrium_iff (by norm_num) one_pos (by norm_num)
      one_pos one_pos one_pos (by norm_num) (by norm_num) one_pos u).mp hu
    rw [hQfac] at hQ; rcases mul_eq_zero.mp hQ with h1 | h2
    · exact Or.inl (by rw [hu_eq, show u 1 = 1 / 3 by
        linarith [eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h1).resolve_left (by norm_num))]])
    · exact Or.inr (by rw [hu_eq, show u 1 = 13 / 35 by linarith])
  exact ⟨by norm_num [basicReprNumber_def], by norm_num [eps1A3_def],
    by norm_num [eps1Discr_def, eps1A3_def, eps1A2_def, eps1A1_def, eps1A0_def],
    hS_eq, h12_ne, by rw [hS_eq, Set.ncard_pair h12_ne]⟩

/-- **Rational witness realizing `discr > 0` with `1` interior equilibrium**: `Q(y)` is
strictly decreasing on `[0, ∞)` with `a_3 < 0` and `discr > 0`. -/
theorem eps1_witness_discr_pos_one_eq :
    1 < basicReprNumber 1 2 2 (1 / 2) ∧ eps1A3 1 1 2 1 1 4 1 < 0 ∧
      0 < eps1Discr (eps1A3 1 1 2 1 1 4 1)
        (eps1A2 1 1 2 1 1 1 2 (1 / 2) 4 1)
        (eps1A1 1 1 2 1 1 1 2 (1 / 2) 4 1)
        (eps1A0 1 1 2 1 2 (1 / 2) 1) ∧
      StrictAntiOn (eps1Q 1 1 2 1 1 1 2 (1 / 2) 4 1) (Ici 0) ∧
      ({u ∈ posOrthant4 |
        viroField 1 1 2 1 1 1 2 (1 / 2) 4 1 1 u = 0} : Set (Fin 4 → ℝ)).ncard = 1 ∧
      ∃! u : Fin 4 → ℝ, u ∈ posOrthant4 ∧ viroField 1 1 2 1 1 1 2 (1 / 2) 4 1 1 u = 0 := by
  let S : Set (Fin 4 → ℝ) := {u ∈ posOrthant4 | viroField 1 1 2 1 1 1 2 (1 / 2) 4 1 1 u = 0}
  have hR0 : 1 < basicReprNumber 1 2 2 (1 / 2) := by norm_num [basicReprNumber_def]
  have hQ_exp : ∀ y : ℝ, eps1Q 1 1 2 1 1 1 2 (1 / 2) 4 1 y =
      -6 * y ^ 3 - (27 / 2) * y ^ 2 - (9 / 8) * y + 3 / 8 := fun y ↦ by
    rw [eps1Q_eq_cubic one_pos.ne' (by norm_num) one_pos.ne', eps1A3_def, eps1A2_def, eps1A1_def,
      eps1A0_def]; ring
  have hanti : StrictAntiOn (eps1Q 1 1 2 1 1 1 2 (1 / 2) 4 1) (Ici 0) := by
    intro y₁ hy₁ y₂ hy₂ hlt; rw [hQ_exp, hQ_exp]
    have hy₁0 : 0 ≤ y₁ := hy₁; have hy₂0 : 0 ≤ y₂ := hy₂
    have hpos : 0 < (y₂ - y₁) * (6 * (y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2) + 27 / 2 * (y₁ + y₂) + 9 / 8) :=
      mul_pos (sub_pos.mpr hlt) (by nlinarith [sq_nonneg y₁, sq_nonneg y₂, mul_nonneg hy₁0 hy₂0])
    linarith [show (-6 * y₁ ^ 3 - 27 / 2 * y₁ ^ 2 - 9 / 8 * y₁ + 3 / 8) -
        (-6 * y₂ ^ 3 - 27 / 2 * y₂ ^ 2 - 9 / 8 * y₂ + 3 / 8) =
        (y₂ - y₁) * (6 * (y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2) + 27 / 2 * (y₁ + y₂) + 9 / 8) by ring]
  obtain ⟨u₀, hu₀_pos, hu₀_f⟩ := eps1_exists_interior_equilibrium_of_one_lt_R0 (betaV := 4)
    one_pos one_pos (by norm_num) one_pos one_pos one_pos (by norm_num) (by norm_num) one_pos hR0
  have huniq : ∀ u ∈ S, u = u₀ := fun u hu ↦ by
    obtain ⟨_, hy1, hQ1, hueq1⟩ := (eps1_interior_equilibrium_iff one_pos one_pos (by norm_num)
      one_pos one_pos one_pos (by norm_num) (by norm_num) one_pos u).mp hu
    obtain ⟨_, hy0, hQ0, hueq0⟩ := (eps1_interior_equilibrium_iff one_pos one_pos (by norm_num)
      one_pos one_pos one_pos (by norm_num) (by norm_num) one_pos u₀).mp ⟨hu₀_pos, hu₀_f⟩
    rw [hueq1, hueq0, hanti.injOn hy1.1.le hy0.1.le (by rw [hQ1, hQ0])]
  have hS_eq : S = {u₀} := by ext u; exact ⟨huniq u, fun h ↦ h ▸ ⟨hu₀_pos, hu₀_f⟩⟩
  exact ⟨hR0, by norm_num [eps1A3_def],
    by norm_num [eps1Discr_def, eps1A3_def, eps1A2_def, eps1A1_def, eps1A0_def],
    hanti, by change S.ncard = 1; rw [hS_eq, Set.ncard_singleton], u₀, ⟨hu₀_pos, hu₀_f⟩, huniq⟩

/-- **Sign note (`inter.tex:283`)**: the parenthetical remark `(large β)` attached to
`a_3 > 0` conflicts with `eps1_large_beta_limits`, since `a_3 → -∞` and hence `a_3 < 0`
eventually as `β → +∞`. -/
theorem eps1_a3_neg_eventually_large_beta {lam K rho betaY betaV c : ℝ}
    (hK : 0 < K) (hrho : 0 < rho) (hbetaY : 0 < betaY) (hc : 0 < c) :
    ∀ᶠ beta : ℝ in atTop, eps1A3 lam K beta rho betaY betaV c < 0 :=
  (eps1_large_beta_limits (lam := lam) (gamma := 1) (b := 2) (delta := 1) (betaV := betaV)
    hK hrho hbetaY one_pos hc one_lt_two).2.2.eventually (eventually_lt_atBot 0)

/-- **Parameterization note (`inter.tex:402`)**: for Figure `EriB` parameters `β = 87/2`,
`δ = 1/2`, and `K = 1`, the threshold is `b_0 = 88/87 < 1.02`, whereas `b_0 = 89/87 ≈ 1.02299`
comes from the `K = 1/2` parameterization. -/
theorem eriB_bCrit_discrepancy :
    bCrit 1 (87 / 2) (1 / 2) = 88 / 87 ∧ bCrit 1 (87 / 2) (1 / 2) < 102 / 100 ∧
      bCrit (1 / 2) (87 / 2) (1 / 2) = 89 / 87 ∧
      102298 / 100000 < bCrit (1 / 2) (87 / 2) (1 / 2) ∧
      bCrit (1 / 2) (87 / 2) (1 / 2) < 102299 / 100000 := by
  norm_num [bCrit_def]

/-- **Jacobian entry comparison (`inter.tex:319` vs. `bd.tex:44`)**: entry `(2, 3)` of the
Jacobian matrix is `-β_v * u 2` (`-β_v v`, as in `bd.tex:44` and `hasFDerivAt_viroField`), whereas
`inter.tex:319` writes `-β_v y`; these differ whenever `β_v ≠ 0` and `u 1 ≠ u 2`. -/
theorem viroJacobian_eps1_2_3_discrepancy :
    (∀ (lam K beta rho betaY gamma b delta betaV c : ℝ) (u : Fin 4 → ℝ),
      viroJacobian lam K beta rho betaY gamma b delta betaV c 1 u 2 3 = -betaV * u 2) ∧
    (∀ (lam K beta rho betaY gamma b delta betaV c : ℝ) (u : Fin 4 → ℝ),
      betaV ≠ 0 → u 1 ≠ u 2 →
      -betaV * u 1 ≠ viroJacobian lam K beta rho betaY gamma b delta betaV c 1 u 2 3) := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ ↦ viroJacobian_2_3 ..,
    fun _ _ _ _ _ _ _ _ betaV _ u hbV hne h ↦ ?_⟩
  rw [viroJacobian_2_3] at h
  exact hne (mul_left_cancel₀ (neg_ne_zero.mpr hbV) (by linear_combination h))

end Papers.arxiv_2210_00401
