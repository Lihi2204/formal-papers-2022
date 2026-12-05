module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard V Craster, Bryn Davies, "Asymptotic
   characterisation of localised defect modes: Su-Schrieffer-Heeger and related models",
   arXiv:2202.07324v2, https://arxiv.org/abs/2202.07324. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07324.BoundedDefect
public import Papers.arxiv_2202_07324.DistributionalODE

/-!
# High-Frequency Homogenisation Exponential Envelope for Symmetric Bounded Defects

Formalization of Section 2.4 and Theorem 2 of
Richard V. Craster and Bryn Davies, *Asymptotic characterisation of localised defect modes:
Su-Schrieffer-Heeger and related models* (`arXiv:2202.07324v2`), under standard Lean axioms:

1. Exact defect-symmetry cancellation `P₀^R = P₀^L` and `v₀` cancellation in the two-point-source
   representation `\eqref{f_gen_solution}` (`symmetricDefect_leading_order_coeff_cancel`).
2. Exact modal amplitude and anti-periodic secular identities for localized eigenmodes
   `IsHelmholtzLocalizedSol` of symmetric `IsBoundedDefectMedium` media (`S D^R S = D^L` forces
   `α ∈ {1, -1}` and `‖u(x_n)‖ = ‖u(x₀)‖ |λ₁|^{m(n)}` across all `n ∈ ℤ`;
   `symmetricBoundedDefect_modal_identities`).
3. Uniform `O(ε)` high-frequency homogenisation exponential-envelope estimate near any
   non-degenerate anti-periodic band edge `(T₀)_{1,1} = -1` (`thm_HFH_envelope`), together with
   the signed `(-1)^n` standing-wave approximation (`\eqref{hfh_ansatz1}`).

## Main declarations

* `Papers.arxiv_2202_07324.symmetricDefect_leading_order_coeff_cancel`
* `Papers.arxiv_2202_07324.symmetricBoundedDefect_modal_identities`
* `Papers.arxiv_2202_07324.thm_HFH_envelope`

## Source correspondence

Formalizes `SSH_HFH-arXiv.tex` (`arXiv:2202.07324v2`), Section 2.4,
equations `\eqref{hfh_ansatz1}`–`\eqref{f_gen_solution}` and Theorem 2
(, lines 286–355).

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2202_07324

section Theorem2

/-- For a symmetric defect (`S D₀^R S = D₀^L`), the perturbation matrices `P₀^L = ε⁻¹ (D₀^L - T₀)`
and `P₀^R = ε⁻¹ (S D₀^R S - T₀)` coincide (`P₀^R = P₀^L`), and the `v₀` terms in the
two-point-source representation `\eqref{f_gen_solution}` cancel identically at equal endpoints. -/
theorem symmetricDefect_leading_order_coeff_cancel
    {T₀ D₀L D₀R : Matrix (Fin 2) (Fin 2) ℝ} {ε τ f_mid v_mid : ℝ}
    (hτ : τ ≠ 0) (hsymm : helmholtzSymmetryMat * D₀R * helmholtzSymmetryMat = D₀L) :
    let P₀L := (1 / ε) • (D₀L - T₀)
    let P₀R := (1 / ε) • (helmholtzSymmetryMat * D₀R * helmholtzSymmetryMat - T₀)
    P₀R = P₀L ∧
      (P₀L 0 0 * f_mid + P₀L 0 1 * v_mid) / (2 * τ) +
        (P₀R 0 0 * f_mid - P₀R 0 1 * v_mid) / (2 * τ) =
      (P₀L 0 0 * f_mid) / τ := by
  intro P₀L P₀R
  have hP : P₀R = P₀L := by simp [P₀R, P₀L, hsymm]
  refine ⟨hP, ?_⟩
  rw [hP]
  field_simp [hτ]
  ring

private lemma zpow_neg_one_eq_pow_natAbs_bd (n : ℤ) : (-1 : ℂ) ^ n = (-1 : ℂ) ^ n.natAbs := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · simp
  · simp only [zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast]
    exact inv_eq_of_mul_eq_one_right (by rw [← mul_pow]; norm_num)

private lemma same_sign_ratio_bounds {x y x₀ M₁ ε : ℝ} (hx₀ : x₀ ≠ 0)
    (hx : |x - x₀| ≤ M₁ * ε) (hy : |y - x₀| ≤ M₁ * ε) (hsmall : 8 * M₁ * ε ≤ |x₀|) :
    y ≠ 0 ∧ 0 < y / x ∧ 0 < x / y ∧ x / y ≤ 3 / 2 ∧ |x / y - 1| ≤ (4 * M₁ / |x₀|) * ε := by
  have ha₀ : 0 < |x₀| := abs_pos.mpr hx₀
  have hy_lb : |x₀| / 2 ≤ |y| := by
    have htri := abs_sub_abs_le_abs_sub x₀ y
    rw [abs_sub_comm] at htri; linarith
  have hx_lb : |x₀| / 2 ≤ |x| := by
    have htri := abs_sub_abs_le_abs_sub x₀ x
    rw [abs_sub_comm] at htri; linarith
  have hy_ne : y ≠ 0 := abs_pos.mp (by linarith)
  have hx_ne : x ≠ 0 := abs_pos.mp (by linarith)
  have hsame : 0 < x * y := by
    rcases lt_or_gt_of_ne hx₀ with hneg | hpos
    · rw [abs_of_neg hneg] at hsmall
      exact mul_pos_of_neg_of_neg (by linarith [(abs_le.mp hx).2]) (by linarith [(abs_le.mp hy).2])
    · rw [abs_of_pos hpos] at hsmall
      exact mul_pos (by linarith [(abs_le.mp hx).1]) (by linarith [(abs_le.mp hy).1])
  have hyx_pos : 0 < y / x := by
    rw [show y / x = (x * y) / x ^ 2 by field_simp [hx_ne]]; positivity
  have hxy_pos : 0 < x / y := by
    rw [show x / y = (x * y) / y ^ 2 by field_simp [hy_ne]]; positivity
  have hsub : |x - y| ≤ 2 * M₁ * ε := by
    calc |x - y| = |(x - x₀) - (y - x₀)| := by ring_nf
      _ ≤ |x - x₀| + |y - x₀| := abs_sub _ _
      _ ≤ 2 * M₁ * ε := by linarith
  have hdiff : |x / y - 1| ≤ (4 * M₁ / |x₀|) * ε := by
    rw [div_sub_one hy_ne, abs_div]
    calc |x - y| / |y| ≤ (2 * M₁ * ε) / (|x₀| / 2) :=
          div_le_div₀ (by linarith [abs_nonneg (x - y)]) hsub (by positivity) hy_lb
      _ = (4 * M₁ / |x₀|) * ε := by field_simp [ha₀.ne']; ring
  have hrat_ub : x / y ≤ 3 / 2 := by
    have hhalf : (4 * M₁ / |x₀|) * ε ≤ 1 / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ ha₀]; linarith
    linarith [(abs_le.mp hdiff).2]
  exact ⟨hy_ne, hyx_pos, hxy_pos, hrat_ub, hdiff⟩

private lemma finTwo_ext_bd {α : Type*} {x y : Fin 2 → α} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by
  ext i; fin_cases i <;> assumption

/-- Exact modal and secular identities for a localized eigenmode `(u, v)` of a bounded-defect
medium with a symmetric defect (`c(x₀ + t)⁻² = c(x₁ - t)⁻²` a.e. on `(0, x₁ - x₀)`):
`S D^R S = D^L` forces the defect parity scalar `α ∈ {1, -1}`, giving
`‖u(x_n)‖ = ‖u(x₀)‖ |λ₁|^{m(n)}` across all `n ∈ ℤ` together with the exact anti-periodic band-gap
secular relations. -/
theorem symmetricBoundedDefect_modal_identities {c c₀ : ℝ → ℝ} {x₀ x₁ h : ℝ}
    (hmed : IsBoundedDefectMedium c c₀ x₀ x₁ h)
    (hsymm : ∀ᵐ t ∂volume.restrict (Ioo 0 (x₁ - x₀)),
      (c (x₀ + t))⁻¹ ^ 2 = (c (x₁ - t))⁻¹ ^ 2)
    {ω : ℂ} {u v : ℝ → ℂ} (hloc : IsHelmholtzLocalizedSol c ω u v) :
    let T := helmholtzTransferMatrix c₀ ω.re 0 h
    let DL := leftDefectMatrix c ω.re x₀ x₁
    let d := T 0 0
    let μ_T := Real.sqrt (d ^ 2 - 1)
    let lam := if 0 < d then d - μ_T else d + μ_T
    ω.im = 0 ∧ 1 < |d| ∧ 0 < μ_T ∧
      |lam| = |d| - μ_T ∧ 0 < |lam| ∧ |lam| < 1 ∧ u x₀ ≠ 0 ∧
      (∃ α : ℝ, (α = 1 ∨ α = -1) ∧
        (∀ n : ℤ, u (boundedDefectMesh x₀ x₁ h n) = u x₀ *
          (if 1 ≤ n then (α : ℂ) * ((lam ^ (n.natAbs - 1) : ℝ) : ℂ)
           else ((lam ^ n.natAbs : ℝ) : ℂ))) ∧
        (d < 0 → T 0 1 * (DL 0 0 - α) = DL 0 1 * μ_T ∧
          T 1 0 * (DL 0 0 + α) = DL 1 0 * μ_T)) ∧
      (∀ n : ℤ, ‖u (boundedDefectMesh x₀ x₁ h n)‖ =
        ‖u x₀‖ * |lam| ^ (if 1 ≤ n then n.natAbs - 1 else n.natAbs)) ∧
      IsGreatest (range fun n : ℤ ↦ ‖u (boundedDefectMesh x₀ x₁ h n)‖) ‖u x₀‖ := by
  dsimp only
  set T := helmholtzTransferMatrix c₀ ω.re 0 h
  set DL := leftDefectMatrix c ω.re x₀ x₁
  set d := T 0 0
  set μ_T := Real.sqrt (d ^ 2 - 1)
  set lam := if 0 < d then d - μ_T else d + μ_T
  obtain ⟨hω_im, hnot_mem, hnec⟩ := thm_localised_necessity hmed hloc
  obtain ⟨htr, hTd, _, _, lam1, lam2, v1, v2, h1, h2, hprod, hsum, _, _, _,
    hv1, hv2, hbasis, hv10_ne, _, _⟩ :=
    exists_hyperbolic_eigenpairs_of_not_mem_blochSpectrum hmed.1 hnot_mem
  change 2 < |T.trace| at htr
  change d = T 1 1 at hTd
  change lam1 + lam2 = T.trace at hsum
  change T *ᵥ v1 = lam1 • v1 at hv1
  have htr_eq : T.trace = 2 * d := by rw [Matrix.trace_fin_two, ← hTd]; ring
  have hd_gt : 1 < |d| := by
    rw [htr_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htr; linarith
  have hd_sq : 1 < d ^ 2 := by nlinarith [sq_abs d, abs_nonneg d]
  have hμ_pos : 0 < μ_T := Real.sqrt_pos.2 (by linarith)
  obtain ⟨hlam_eq, hlam_abs⟩ := unique_decaying_root_of_vieta hd_gt h1 hprod (htr_eq ▸ hsum)
  change lam1 = lam at hlam_eq
  obtain ⟨hpos_eq, hnonpos_eq, _⟩ :=
    cor_eigenval_decay hmed hloc lam1 lam2 v1 v2 h1 h2 hprod hv1 hv2 hbasis
  obtain ⟨hinit_rel, _, hdisp_r⟩ := hnec lam1 lam2 v1 v2 h1 h2 hprod hv1 hv2 hbasis
  change (-v1 1) * (DL 0 0 * v1 0 + DL 0 1 * (-v1 1)) +
    v1 0 * (DL 1 0 * v1 0 + DL 1 1 * (-v1 1)) = 0 at hdisp_r
  rw [hlam_eq] at hlam_abs h1 hv1 hpos_eq hnonpos_eq
  obtain ⟨hlam_pos, _, _, _, _, _⟩ := abs_sub_neg_log_hyperbolic_le hd_gt
  rw [sq_abs] at hlam_pos; rw [← hlam_abs] at hlam_pos
  have hu0_ne : u x₀ ≠ 0 := by
    intro hu0
    have hv0 : v x₀ = 0 := by
      rw [hu0, mul_zero] at hinit_rel
      exact (mul_eq_zero.mp hinit_rel.symm).resolve_left
        (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hv10_ne))
    have hω_eq : (ω.re : ℂ) = ω := Complex.ext rfl hω_im.symm
    have hzero_sol : IsHelmholtzSol c (ω.re : ℂ) (fun _ ↦ 0) (fun _ ↦ 0) :=
      fun _ _ _ ↦ ⟨continuousOn_const, continuousOn_const, fun _ _ ↦ ⟨by simp, by simp⟩⟩
    obtain ⟨x, hx⟩ := hloc.2.1
    have hz := eq_of_isHelmholtzSol_eq_at hmed.2.2.1 (hω_eq ▸ hloc.1) hzero_sol hu0 hv0
    rcases hx with hu | hv
    · exact hu (congrFun hz.1 x)
    · exact hv (congrFun hz.2 x)
  obtain ⟨_, hDL_diag⟩ :=
    helmholtzSymmetryMat_mul_rightDefectMatrix_mul_helmholtzSymmetryMat
      hmed.2.2.1 ω.re hmed.2.1.le hsymm
  change DL 0 0 = DL 1 1 at hDL_diag
  set α : ℝ := (DL 0 0 * v1 0 + DL 0 1 * (-v1 1)) / v1 0
  have hDL_w : DL *ᵥ (fun i : Fin 2 ↦ if i = 0 then v1 0 else -v1 1) = α • v1 := by
    apply finTwo_ext_bd
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ↓reduceIte, Fin.reduceEq,
        Pi.smul_apply, smul_eq_mul, α]
      field_simp [hv10_ne]
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ↓reduceIte, Fin.reduceEq,
        Pi.smul_apply, smul_eq_mul, α]
      field_simp [hv10_ne]; linear_combination hdisp_r
  have hDL_Sv1 : DL *ᵥ (helmholtzSymmetryMat *ᵥ v1) = α • v1 := by
    rwa [helmholtzSymmetryMat_mulVec]
  have hDL_inv_rel : DL * (helmholtzSymmetryMat * DL * helmholtzSymmetryMat) = 1 := by
    simpa only [DL, leftDefectMatrix_def, Matrix.mul_assoc] using
      (helmholtzTransferMatrix_symm_rel hmed.2.2.1 ω.re hmed.2.1.le hsymm).2.1
  have hv1_sq : v1 = (α ^ 2) • v1 := by
    calc v1 = (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v1 := (Matrix.one_mulVec v1).symm
      _ = (DL * (helmholtzSymmetryMat * DL * helmholtzSymmetryMat)) *ᵥ v1 := by rw [hDL_inv_rel]
      _ = DL *ᵥ (helmholtzSymmetryMat *ᵥ (DL *ᵥ (helmholtzSymmetryMat *ᵥ v1))) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (α ^ 2) • v1 := by
          rw [hDL_Sv1, Matrix.mulVec_smul, Matrix.mulVec_smul, hDL_Sv1, smul_smul, sq]
  have hα_cases : α = 1 ∨ α = -1 := sq_eq_one_iff.mp <| mul_right_cancel₀ hv10_ne <| by
    have h0 := congrFun hv1_sq 0
    simp only [Pi.smul_apply, smul_eq_mul] at h0; linarith
  have hv10C : (v1 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv10_ne
  have hu_all : ∀ n : ℤ, u (boundedDefectMesh x₀ x₁ h n) = u x₀ *
      (if 1 ≤ n then (α : ℂ) * ((lam ^ (n.natAbs - 1) : ℝ) : ℂ)
       else ((lam ^ n.natAbs : ℝ) : ℂ)) := fun n ↦ by
    by_cases hn : 1 ≤ n
    · obtain ⟨hu_n, _⟩ := hpos_eq n hn
      have hnat : (n - 1).natAbs = n.natAbs - 1 := by omega
      simp only [hn, ↓reduceIte]
      rw [hu_n, hnat, Complex.ofReal_pow]; field_simp [hv10C]
    · obtain ⟨hu_n, _⟩ := hnonpos_eq n (by omega)
      simp only [hn, ↓reduceIte]
      rw [hu_n, Complex.ofReal_pow]; field_simp [hv10C]
  have hsec : d < 0 → T 0 1 * (DL 0 0 - α) = DL 0 1 * μ_T ∧
      T 1 0 * (DL 0 0 + α) = DL 1 0 * μ_T := fun hd_neg ↦ by
    have hlam_sub : lam - d = μ_T := by
      have hn0 : ¬ 0 < d := not_lt.mpr hd_neg.le
      simp only [lam, hn0, ↓reduceIte]; ring
    have hT0 : T 0 1 * v1 1 = μ_T * v1 0 := by
      have hr := congrFun hv1 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at hr
      change d * v1 0 + T 0 1 * v1 1 = lam * v1 0 at hr
      linear_combination hr + v1 0 * hlam_sub
    have hT1 : T 1 0 * v1 0 = μ_T * v1 1 := by
      have hr := congrFun hv1 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, ← hTd]
        at hr
      change T 1 0 * v1 0 + d * v1 1 = lam * v1 1 at hr
      linear_combination hr + v1 1 * hlam_sub
    have hDL0 : (DL 0 0 - α) * v1 0 = DL 0 1 * v1 1 := by
      have hr := congrFun hDL_w 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ↓reduceIte, Fin.reduceEq,
        Pi.smul_apply, smul_eq_mul] at hr; linarith
    have hDL1 : DL 1 0 * v1 0 = (DL 0 0 + α) * v1 1 := by
      have hr := congrFun hDL_w 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ↓reduceIte, Fin.reduceEq,
        Pi.smul_apply, smul_eq_mul, ← hDL_diag] at hr; linarith
    refine ⟨mul_right_cancel₀ hv10_ne (by linear_combination T 0 1 * hDL0 + DL 0 1 * hT0),
      mul_right_cancel₀ hv10_ne (by linear_combination (DL 0 0 + α) * hT1 - μ_T * hDL1)⟩
  have hnorm_α : ‖(α : ℂ)‖ = 1 := by rcases hα_cases with hα | hα <;> simp [hα]
  have hnorm_all : ∀ n : ℤ, ‖u (boundedDefectMesh x₀ x₁ h n)‖ =
      ‖u x₀‖ * |lam| ^ (if 1 ≤ n then n.natAbs - 1 else n.natAbs) := fun n ↦ by
    rw [hu_all n, norm_mul]
    by_cases hn : 1 ≤ n
    · simp only [hn, ↓reduceIte, norm_mul, hnorm_α, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_pow]
    · simp only [hn, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, abs_pow]
  have hgreat : IsGreatest (range fun n : ℤ ↦ ‖u (boundedDefectMesh x₀ x₁ h n)‖) ‖u x₀‖ := by
    refine ⟨⟨0, by simp⟩, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [hnorm_all n]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hlam_pos.le h1.le)
  exact ⟨hω_im, hd_gt, hμ_pos, hlam_abs, hlam_pos, h1, hu0_ne, ⟨α, hα_cases, hu_all, hsec⟩,
    hnorm_all, hgreat⟩

private lemma secular_ratio_of_antiperiodic_edge
    {T₀ T DL : Matrix (Fin 2) (Fin 2) ℝ} {α μ_T M₁ ε a₀ : ℝ}
    (hT₀_edge : T₀ 0 1 ≠ 0 ∨ T₀ 1 0 ≠ 0)
    (ha₀_def : a₀ = if T₀ 0 1 ≠ 0 then |T₀ 0 1| else |T₀ 1 0|)
    (h8M₁ : 8 * M₁ * ε ≤ a₀)
    (hT_bound : ∀ i j, |T i j - T₀ i j| ≤ M₁ * ε)
    (hDL_bound : ∀ i j, |DL i j - T₀ i j| ≤ M₁ * ε)
    (hDL00_lt1 : DL 0 0 < 1) (hμ_pos : 0 < μ_T)
    (hα_cases : α = 1 ∨ α = -1)
    (hsec0 : T 0 1 * (DL 0 0 - α) = DL 0 1 * μ_T)
    (hsec1 : T 1 0 * (DL 0 0 + α) = DL 1 0 * μ_T) :
    ∃ ρ : ℝ, (T₀ 0 1 ≠ 0 → α = -1) ∧
      0 < DL 0 0 + 1 ∧ μ_T = ρ * (DL 0 0 + 1) ∧ 0 < ρ ∧ ρ ≤ 3 / 2 ∧
      |ρ - 1| ≤ (4 * M₁ / a₀) * ε := by
  by_cases h01 : T₀ 0 1 ≠ 0
  · have ha₀_eq : a₀ = |T₀ 0 1| := by simp [ha₀_def, h01]
    obtain ⟨hDL01_ne, hd_pos, hr_pos, hr_ub, hr_diff⟩ :=
      same_sign_ratio_bounds h01 (hT_bound 0 1) (hDL_bound 0 1) (ha₀_eq ▸ h8M₁)
    have hT01_ne : T 0 1 ≠ 0 := fun h0 ↦ by simp [h0] at hd_pos
    have hsub_pos : 0 < DL 0 0 - α := by
      have h := congrArg (· / T 0 1) hsec0
      rw [mul_div_cancel_left₀ _ hT01_ne, mul_div_right_comm] at h
      rw [h]; exact mul_pos hd_pos hμ_pos
    have hα_neg1 : α = -1 := hα_cases.resolve_left fun h1 ↦ by rw [h1] at hsub_pos; linarith
    rw [hα_neg1, sub_neg_eq_add] at hsec0 hsub_pos
    refine ⟨T 0 1 / DL 0 1, fun _ ↦ hα_neg1, hsub_pos, ?_, hr_pos, hr_ub, ha₀_eq ▸ hr_diff⟩
    rw [div_mul_eq_mul_div, eq_div_iff hDL01_ne]; linear_combination -hsec0
  · push Not at h01
    have h10 : T₀ 1 0 ≠ 0 := hT₀_edge.resolve_left (not_not.mpr h01)
    have ha₀_eq : a₀ = |T₀ 1 0| := by simp [ha₀_def, h01]
    obtain ⟨hDL10_ne, hd_pos, hr_pos, hr_ub, hr_diff⟩ :=
      same_sign_ratio_bounds h10 (hT_bound 1 0) (hDL_bound 1 0) (ha₀_eq ▸ h8M₁)
    have hT10_ne : T 1 0 ≠ 0 := fun h0 ↦ by simp [h0] at hd_pos
    have hadd_pos : 0 < DL 0 0 + α := by
      have h := congrArg (· / T 1 0) hsec1
      rw [mul_div_cancel_left₀ _ hT10_ne, mul_div_right_comm] at h
      rw [h]; exact mul_pos hd_pos hμ_pos
    have hα_pos1 : α = 1 := hα_cases.resolve_right fun h1 ↦ by rw [h1] at hadd_pos; linarith
    rw [hα_pos1] at hsec1 hadd_pos
    refine ⟨T 1 0 / DL 1 0, fun hc ↦ absurd h01 hc, hadd_pos, ?_, hr_pos, hr_ub, ha₀_eq ▸ hr_diff⟩
    rw [div_mul_eq_mul_div, eq_div_iff hDL10_ne]; linear_combination -hsec1

private lemma rate_error_of_secular_ratio
    {d dl00 pl00 p0l00 ρ r₀ τ_min τ_max M M₁ a₀ K₂ ε : ℝ}
    (hε : 0 < ε) (hτ_min : 0 < τ_min) (h9τ : 9 * τ_max * ε ≤ 4) (h2K₂ : 2 * K₂ * ε ≤ τ_min)
    (hd_lt : d < -1) (hdl_sub : dl00 - d = ε * pl00)
    (hr₀_eq : r₀ = ε * p0l00) (hτ_lb : τ_min ≤ p0l00)
    (hpl_lip : |pl00 - p0l00| ≤ M * ε) (hMM₁ : M ≤ M₁)
    (hdl_pos : 0 < dl00 + 1) (hdl_ub : dl00 + 1 < (3 / 2) * τ_max * ε)
    (hρ_ub : ρ ≤ 3 / 2) (hρ_diff : |ρ - 1| ≤ (4 * M₁ / a₀) * ε)
    (hK₂_def : K₂ = 6 * M₁ * τ_max / a₀ + 3 * τ_max ^ 2 + M₁) :
    let μ_T := Real.sqrt (d ^ 2 - 1)
    μ_T = ρ * (dl00 + 1) →
      μ_T ≤ (9 / 4) * τ_max * ε ∧ μ_T ≤ 1 ∧
      |μ_T - r₀| ≤ K₂ * ε ^ 2 ∧ (τ_min / 2) * ε ≤ min μ_T r₀ := by
  intro μ_T hμ_rho
  have hμ_pos : 0 < μ_T := Real.sqrt_pos.2 (by nlinarith)
  have hμ_ub : μ_T ≤ (9 / 4) * τ_max * ε := by
    rw [hμ_rho]
    calc ρ * (dl00 + 1) ≤ (3 / 2) * ((3 / 2) * τ_max * ε) :=
          mul_le_mul hρ_ub hdl_ub.le hdl_pos.le (by norm_num)
      _ = (9 / 4) * τ_max * ε := by ring
  have hμ_le1 : μ_T ≤ 1 := by linarith
  have hT00_err : |d + 1| ≤ 3 * τ_max ^ 2 * ε ^ 2 := by
    have hμ_sq : μ_T ^ 2 = (-d - 1) * (-d + 1) := by
      dsimp only [μ_T]; rw [Real.sq_sqrt (by nlinarith)]; ring
    have habs : |d + 1| = -d - 1 := by rw [abs_of_neg (by linarith)]; ring
    have hle : -d - 1 ≤ μ_T ^ 2 / 2 := by nlinarith
    have hsq_ub : μ_T ^ 2 ≤ ((9 / 4) * τ_max * ε) ^ 2 := sq_le_sq' (by linarith) hμ_ub
    rw [habs]; nlinarith
  have hDL_r₀ : |(dl00 + 1) - r₀| ≤ (3 * τ_max ^ 2 + M₁) * ε ^ 2 := by
    have hid : (dl00 + 1) - r₀ = (d + 1) + ε * (pl00 - p0l00) := by linarith
    have hPL_err : |ε * (pl00 - p0l00)| ≤ M₁ * ε ^ 2 := by
      rw [abs_mul, abs_of_pos hε]
      calc ε * |pl00 - p0l00| ≤ ε * (M * ε) := mul_le_mul_of_nonneg_left hpl_lip hε.le
        _ ≤ M₁ * ε ^ 2 := by nlinarith
    rw [hid]
    exact (abs_add_le _ _).trans ((add_le_add hT00_err hPL_err).trans_eq (by ring))
  have hμ_r₀ : |μ_T - r₀| ≤ K₂ * ε ^ 2 := by
    have hid : μ_T - r₀ = (ρ - 1) * (dl00 + 1) + ((dl00 + 1) - r₀) := by rw [hμ_rho]; ring
    have hterm1 : |(ρ - 1) * (dl00 + 1)| ≤ (6 * M₁ * τ_max / a₀) * ε ^ 2 := by
      rw [abs_mul, abs_of_pos hdl_pos]
      calc |ρ - 1| * (dl00 + 1)
          ≤ ((4 * M₁ / a₀) * ε) * ((3 / 2) * τ_max * ε) :=
            mul_le_mul hρ_diff hdl_ub.le hdl_pos.le
              (le_trans (abs_nonneg _) hρ_diff)
        _ = (6 * M₁ * τ_max / a₀) * ε ^ 2 := by ring
    rw [hid]
    exact (abs_add_le _ _).trans ((add_le_add hterm1 hDL_r₀).trans_eq (by rw [hK₂_def]; ring))
  have hr₀_lb : τ_min * ε ≤ r₀ := by rw [hr₀_eq]; nlinarith
  have hmin_lb : (τ_min / 2) * ε ≤ min μ_T r₀ := by
    have hK₂_half : K₂ * ε ^ 2 ≤ (τ_min / 2) * ε := by nlinarith
    have hpos_prod : 0 < τ_min * ε := mul_pos hτ_min hε
    exact le_min (by linarith [(abs_le.mp hμ_r₀).1]) (by linarith)
  exact ⟨hμ_ub, hμ_le1, hμ_r₀, hmin_lb⟩

/-- **Theorem 2.**
For a periodic symmetric background medium `(c₀, h)` near a non-degenerate anti-periodic band edge
`ω₀` (`(T₀)_{1,1} = -1`, `(T₀)_{1,2} ≠ 0 ∨ (T₀)_{2,1} ≠ 0`), there exist `ε₀ > 0` and `C > 0`
such that for every `0 < ε ≤ ε₀` and every localized eigenmode `(u, v)`
(`IsHelmholtzLocalizedSol c ω u v`, normalized by `max_n |u(x_n)| = 1`) of a symmetric bounded
defect medium `IsBoundedDefectMedium c c₀ x₀ x₁ h` (`c(x₀ + t)⁻² = c(x₁ - t)⁻²` a.e.) in the
high-frequency homogenisation regime `T(ω) = T₀ + O(ε)`, `P^L(ω) = P₀^L + O(ε)` with
`(P₀^L)_{1,1} ∈ [τ_min, τ_max]` (`0 < τ_min`), we have `P^R = P^L`, the uniform `O(ε)` envelope
bound `||u(x_n)| - exp(-((D₀^L)_{1,1} - (T₀)_{1,1}) |n - 1/2|)| ≤ C ε` for all `n ∈ ℤ`, and at the
`u`-standing-wave edge `(T₀)_{1,2} ≠ 0` the signed anti-periodic (`(-1)^n`, `\eqref{hfh_ansatz1}`)
standing-wave bound. -/
theorem thm_HFH_envelope {c₀ : ℝ → ℝ} {h ω₀ τ_min τ_max M : ℝ}
    (hT₀_diag : (helmholtzTransferMatrix c₀ ω₀ 0 h) 0 0 = -1)
    (hT₀_edge : (helmholtzTransferMatrix c₀ ω₀ 0 h) 0 1 ≠ 0 ∨
      (helmholtzTransferMatrix c₀ ω₀ 0 h) 1 0 ≠ 0)
    (hτ_min : 0 < τ_min) (hτ_le : τ_min ≤ τ_max) (hM : 0 ≤ M) :
    ∃ ε₀ > 0, ∃ C > 0,
      ∀ {c : ℝ → ℝ} {x₀ x₁ ε : ℝ} {ω : ℂ} {u v : ℝ → ℂ}
        {P₀L PL PR : Matrix (Fin 2) (Fin 2) ℝ},
        0 < ε → ε ≤ ε₀ →
        IsBoundedDefectMedium c c₀ x₀ x₁ h →
        (∀ᵐ t ∂volume.restrict (Ioo 0 (x₁ - x₀)),
          (c (x₀ + t))⁻¹ ^ 2 = (c (x₁ - t))⁻¹ ^ 2) →
        IsHelmholtzLocalizedSol c ω u v →
        IsGreatest (range fun n : ℤ ↦ ‖u (boundedDefectMesh x₀ x₁ h n)‖) 1 →
        ε • P₀L = leftDefectMatrix c ω₀ x₀ x₁ - helmholtzTransferMatrix c₀ ω₀ 0 h →
        τ_min ≤ P₀L 0 0 → P₀L 0 0 ≤ τ_max →
        (∀ i j, |P₀L i j| ≤ M) →
        ε • PL = leftDefectMatrix c ω.re x₀ x₁ - helmholtzTransferMatrix c₀ ω.re 0 h →
        ε • PR = helmholtzSymmetryMat * rightDefectMatrix c ω.re x₀ x₁ *
          helmholtzSymmetryMat - helmholtzTransferMatrix c₀ ω.re 0 h →
        (∀ i j, |(helmholtzTransferMatrix c₀ ω.re 0 h) i j -
          (helmholtzTransferMatrix c₀ ω₀ 0 h) i j| ≤ M * ε) →
        (∀ i j, |PL i j - P₀L i j| ≤ M * ε) →
        PR = PL ∧
          (∀ n : ℤ,
            |‖u (boundedDefectMesh x₀ x₁ h n)‖ -
              Real.exp (-((leftDefectMatrix c ω₀ x₀ x₁) 0 0 -
                (helmholtzTransferMatrix c₀ ω₀ 0 h) 0 0) *
                |(n : ℝ) - 1 / 2|)| ≤ C * ε) ∧
          ((helmholtzTransferMatrix c₀ ω₀ 0 h) 0 1 ≠ 0 → ∀ n : ℤ,
            ‖u (boundedDefectMesh x₀ x₁ h n) -
              u x₀ * ((-1 : ℂ) ^ n) *
                ((Real.exp (-((leftDefectMatrix c ω₀ x₀ x₁) 0 0 -
                  (helmholtzTransferMatrix c₀ ω₀ 0 h) 0 0) *
                  |(n : ℝ) - 1 / 2|) : ℝ) : ℂ)‖ ≤ C * ε) := by
  set T₀ := helmholtzTransferMatrix c₀ ω₀ 0 h
  have hτ_max : 0 < τ_max := hτ_min.trans_le hτ_le
  set a₀ : ℝ := if T₀ 0 1 ≠ 0 then |T₀ 0 1| else |T₀ 1 0|
  have ha₀_pos : 0 < a₀ := by
    by_cases h01 : T₀ 0 1 ≠ 0
    · simp [a₀, h01, abs_pos.mpr h01]
    · push Not at h01
      have h10 := hT₀_edge.resolve_left (not_not.mpr h01)
      simp [a₀, h01, abs_pos.mpr h10]
  set M₁ : ℝ := 3 * (M + 1)
  have hM₁_pos : 0 < M₁ := by positivity
  set K₂ : ℝ := 6 * M₁ * τ_max / a₀ + 3 * τ_max ^ 2 + M₁
  have hK₂_pos : 0 < K₂ := by positivity
  set ε₀ : ℝ := min (min (min 1 (1 / (2 * M₁))) (a₀ / (8 * M₁)))
    (min (min (τ_min / (2 * M₁)) (4 / (9 * τ_max))) (τ_min / (2 * K₂)))
  set C : ℝ := (15 / 8) * τ_max + 2 * K₂ / τ_min
  refine ⟨ε₀, by positivity, C, by positivity, ?_⟩
  intro c x₀ x₁ ε ω u v P₀L PL PR hε hε_le hmed hsymm hloc hnorm
    hP₀L hτ_lb hτ_ub hP₀_bd hPL hPR hT_lip hPL_lip
  have hε1 : ε ≤ 1 :=
    hε_le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hhalfM₁ : M₁ * ε ≤ 1 / 2 := by
    have h2M₁_le1 : 2 * (M₁ * ε) ≤ 1 :=
      (le_div_iff₀ (by positivity)).mp
        (hε_le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
        |>.trans_eq' (by ring)
    linarith
  have h8M₁ : 8 * M₁ * ε ≤ a₀ :=
    (le_div_iff₀ (by positivity)).mp
      (hε_le.trans ((min_le_left _ _).trans (min_le_right _ _))) |>.trans_eq' (by ring)
  have h2M₁ : 2 * M₁ * ε ≤ τ_min :=
    (le_div_iff₀ (by positivity)).mp
      (hε_le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
      |>.trans_eq' (by ring)
  have h9τ : 9 * τ_max * ε ≤ 4 :=
    (le_div_iff₀ (by positivity)).mp
      (hε_le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
      |>.trans_eq' (by ring)
  have h2K₂ : 2 * K₂ * ε ≤ τ_min :=
    (le_div_iff₀ (by positivity)).mp
      (hε_le.trans ((min_le_right _ _).trans (min_le_right _ _))) |>.trans_eq' (by ring)
  obtain ⟨hSDRS, _⟩ := helmholtzSymmetryMat_mul_rightDefectMatrix_mul_helmholtzSymmetryMat
    hmed.2.2.1 ω.re hmed.2.1.le hsymm
  have hPR_eq_PL : PR = PL := smul_right_injective _ hε.ne' (by dsimp only; rw [hPR, hPL, hSDRS])
  obtain ⟨_, hd_gt, hμ_pos, hlam_abs, _, _, _, ⟨α, hα_cases, hu_all, hsec⟩, hnorm_all, hgreat⟩ :=
    symmetricBoundedDefect_modal_identities hmed hsymm hloc
  have hu0_norm : ‖u x₀‖ = 1 := hgreat.unique hnorm
  set T := helmholtzTransferMatrix c₀ ω.re 0 h
  set DL := leftDefectMatrix c ω.re x₀ x₁
  set D₀L := leftDefectMatrix c ω₀ x₀ x₁
  set μ_T := Real.sqrt (T 0 0 ^ 2 - 1)
  have hMM₁ : M ≤ M₁ := by dsimp only [M₁]; linarith
  have hT_neg : T 0 0 < 0 := by
    have hbd := (abs_le.mp ((hT_lip 0 0).trans
      (mul_le_mul_of_nonneg_right hMM₁ hε.le))).2
    linarith [hT₀_diag]
  have hT_lt_neg1 : T 0 0 < -1 := by rw [abs_of_neg hT_neg] at hd_gt; linarith
  have hT_bound : ∀ i j, |T i j - T₀ i j| ≤ M₁ * ε := fun i j ↦
    (hT_lip i j).trans (mul_le_mul_of_nonneg_right hMM₁ hε.le)
  have hDL_bound : ∀ i j, |DL i j - T₀ i j| ≤ M₁ * ε := fun i j ↦ by
    have hDL_ij : DL i j - T i j = ε * PL i j := by
      simpa [DL, T] using (congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X i j) hPL).symm
    have hsplit : DL i j - T₀ i j =
        (T i j - T₀ i j) + ε * P₀L i j + ε * (PL i j - P₀L i j) := by linarith
    have hε2 : ε * (M * ε) ≤ M * ε := by
      rw [← mul_assoc, mul_comm ε M]
      exact mul_le_of_le_one_right (mul_nonneg hM hε.le) hε1
    rw [hsplit]
    calc |(T i j - T₀ i j) + ε * P₀L i j + ε * (PL i j - P₀L i j)|
        ≤ |T i j - T₀ i j| + |ε * P₀L i j| + |ε * (PL i j - P₀L i j)| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ M * ε + ε * M + ε * (M * ε) := by
          rw [abs_mul, abs_mul, abs_of_pos hε]
          exact add_le_add (add_le_add (hT_lip i j) (mul_le_mul_of_nonneg_left (hP₀_bd i j) hε.le))
            (mul_le_mul_of_nonneg_left (hPL_lip i j) hε.le)
      _ ≤ M₁ * ε := by dsimp only [M₁]; linarith
  have hDL00_sub : DL 0 0 - T 0 0 = ε * PL 0 0 := by
    simpa [DL, T] using (congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 0 0) hPL).symm
  have hPL00_ub : PL 0 0 ≤ (3 / 2) * τ_max := by
    have h1 := (abs_le.mp (hPL_lip 0 0)).2
    have h2 : P₀L 0 0 ≤ τ_max := hτ_ub
    have h3 : M * ε ≤ M₁ * ε := mul_le_mul_of_nonneg_right hMM₁ hε.le
    linarith
  have hDL00_add_ub : DL 0 0 + 1 < (3 / 2) * τ_max * ε := by
    have hmul : ε * PL 0 0 ≤ (3 / 2) * τ_max * ε := by
      calc ε * PL 0 0 ≤ ε * ((3 / 2) * τ_max) := mul_le_mul_of_nonneg_left hPL00_ub hε.le
        _ = (3 / 2) * τ_max * ε := by ring
    linarith
  have hDL00_lt1 : DL 0 0 < 1 := by linarith
  obtain ⟨hsec0, hsec1⟩ := hsec hT_neg
  obtain ⟨ρ, hα_of_01, hDL00_pos, hμ_rho, _, hρ_ub, hρ_diff⟩ :=
    secular_ratio_of_antiperiodic_edge hT₀_edge rfl h8M₁ hT_bound hDL_bound hDL00_lt1 hμ_pos
      hα_cases hsec0 hsec1
  set r₀ := D₀L 0 0 - T₀ 0 0
  have hr₀_eq : r₀ = ε * P₀L 0 0 := by
    simpa [r₀, D₀L, T₀] using (congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 0 0) hP₀L).symm
  have hr₀_pos : 0 < r₀ := by rw [hr₀_eq]; exact mul_pos hε (hτ_min.trans_le hτ_lb)
  obtain ⟨hμ_ub, hμ_le1, hμ_r₀, hmin_lb⟩ :=
    rate_error_of_secular_ratio hε hτ_min h9τ h2K₂ hT_lt_neg1 hDL00_sub hr₀_eq hτ_lb
      (hPL_lip 0 0) hMM₁ hDL00_pos hDL00_add_ub hρ_ub hρ_diff rfl hμ_rho
  set t := -T 0 0
  have ht_gt1 : 1 < t := by dsimp only [t]; linarith
  have hμ_t : Real.sqrt (t ^ 2 - 1) = μ_T := by dsimp only [t, μ_T]; rw [neg_sq]
  have hcore_bd : ∀ n : ℤ,
      |(t - μ_T) ^ (if 1 ≤ n then n.natAbs - 1 else n.natAbs) -
        Real.exp (-r₀ * |(n : ℝ) - 1 / 2|)| ≤ C * ε := fun n ↦ by
    set m : ℕ := if 1 ≤ n then n.natAbs - 1 else n.natAbs
    have h1 := abs_halfShift_pow_sub_exp_hyperbolic_le_of_one_lt ht_gt1 n
    dsimp only at h1; rw [hμ_t] at h1
    have h1' : |(t - μ_T) ^ m - Real.exp (-μ_T * |(n : ℝ) - 1 / 2|)| ≤
        (15 / 8) * τ_max * ε := by
      have hsq : μ_T ^ 2 ≤ μ_T := by nlinarith [hμ_pos, hμ_le1]
      linarith
    have h2 := abs_exp_neg_mul_sub_exp_neg_mul_le hμ_pos hr₀_pos (abs_nonneg ((n : ℝ) - 1 / 2))
    have hmin_pos : 0 < min μ_T r₀ := lt_min hμ_pos hr₀_pos
    have h2' : |Real.exp (-μ_T * |(n : ℝ) - 1 / 2|) - Real.exp (-r₀ * |(n : ℝ) - 1 / 2|)| ≤
        (2 * K₂ / τ_min) * ε := by
      calc |Real.exp (-μ_T * |(n : ℝ) - 1 / 2|) - Real.exp (-r₀ * |(n : ℝ) - 1 / 2|)|
          ≤ |μ_T - r₀| / (Real.exp 1 * min μ_T r₀) := h2
        _ ≤ |μ_T - r₀| / min μ_T r₀ :=
            div_le_div_of_nonneg_left (abs_nonneg _) hmin_pos
              (le_mul_of_one_le_left hmin_pos.le (Real.one_le_exp zero_le_one))
        _ ≤ (K₂ * ε ^ 2) / ((τ_min / 2) * ε) :=
            div_le_div₀ (by positivity) hμ_r₀ (by positivity) hmin_lb
        _ = (2 * K₂ / τ_min) * ε := by field_simp [hε.ne', hτ_min.ne']
    exact (abs_sub_le _ _ _).trans ((add_le_add h1' h2').trans_eq (by dsimp only [C]; ring))
  refine ⟨hPR_eq_PL, fun n ↦ ?_, fun h01 n ↦ ?_⟩
  · rw [hnorm_all n, hu0_norm, one_mul, hlam_abs, abs_of_neg hT_neg]
    exact hcore_bd n
  · have hα_eq : α = -1 := hα_of_01 h01
    set lam := if 0 < T 0 0 then T 0 0 - μ_T else T 0 0 + μ_T
    have hlam_neg : lam = -(t - μ_T) := by
      simp only [lam, not_lt.mpr hT_neg.le, ↓reduceIte, t]; ring
    set m : ℕ := if 1 ≤ n then n.natAbs - 1 else n.natAbs
    have hsign : (if 1 ≤ n then (α : ℂ) * ((lam ^ (n.natAbs - 1) : ℝ) : ℂ)
        else ((lam ^ n.natAbs : ℝ) : ℂ)) =
        ((-1 : ℂ) ^ n) * (((t - μ_T) ^ m : ℝ) : ℂ) := by
      rw [zpow_neg_one_eq_pow_natAbs_bd, hα_eq, hlam_neg]
      by_cases hn : 1 ≤ n
      · have hm : m = n.natAbs - 1 := by simp [m, hn]
        have hneg_pow : (-1 : ℂ) ^ n.natAbs = -((-1 : ℂ) ^ (n.natAbs - 1)) := by
          have hnat : n.natAbs = (n.natAbs - 1) + 1 := by omega
          conv_lhs => rw [hnat]
          rw [pow_succ]; ring
        rw [hm, hneg_pow]
        simp only [hn, ↓reduceIte,
          show -(t - μ_T) = (-1) * (t - μ_T) by ring, mul_pow,
          Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
        ring
      · have hm : m = n.natAbs := by simp [m, hn]
        simp only [hn, ↓reduceIte, hm,
          show -(t - μ_T) = (-1) * (t - μ_T) by ring, mul_pow,
          Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
    rw [hu_all n, hsign,
      show u x₀ * (((-1 : ℂ) ^ n) * (((t - μ_T) ^ m : ℝ) : ℂ)) -
          u x₀ * ((-1 : ℂ) ^ n) * ((Real.exp (-r₀ * |(n : ℝ) - 1 / 2|) : ℝ) : ℂ) =
        u x₀ * ((-1 : ℂ) ^ n) *
          ((((t - μ_T) ^ m - Real.exp (-r₀ * |(n : ℝ) - 1 / 2|) : ℝ)) : ℂ) by push_cast; ring,
      norm_mul, norm_mul, hu0_norm, one_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    exact hcore_bd n

end Theorem2

end Papers.arxiv_2202_07324
