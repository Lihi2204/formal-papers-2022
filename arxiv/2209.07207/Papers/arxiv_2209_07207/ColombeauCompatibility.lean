module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Dugandžija, A. Michelangeli, I.
   Vojnović, "Generalised solutions to linear and non-linear Schrödinger-type equations with
   point defect: Colombeau and non-Colombeau regimes", arXiv:2209.07207v2,
   https://arxiv.org/abs/2209.07207, DOI: https://doi.org/10.1016/j.exmath.2023.125533. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_07207.ColombeauAlgebra
public import Papers.arxiv_2209_07207.MainConvergence

import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.ODE.Gronwall

/-!
# Generalised Colombeau Solutions, Energy-Gronwall Uniqueness, Compatibility, and Theorem 2.4

Formalization of Theorem 2.4, Remark 2.5, Section 4
(`main.tex`, lines 995–1072), and Appendix A solution/compatibility theory (`\label{app:Colombeau}`,
`main.tex`, lines 1232–1328) for `arXiv:2209.07207v2` under standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2209_07207

open Filter MeasureTheory Metric Set Topology
open scoped BesselPotentialSpace ComplexConjugate Distributions ENNReal
  InnerProductSpace LinearPMap NNReal Real SchwartzMap

/-! ### Direct Colombeau Existence and Energy-Gronwall Uniqueness (Eq. `(A.9)`–`(A.11)`) -/

/-- Negligible spacetime `L²`-defect net `M_ε ∈ C([0, T), L²(ℝ³))` with
`‖M_ε‖_{L^∞([0, T), L²)} = O(ε^M)` for all `M ∈ ℕ` (`main.tex`, line 1246). -/
@[expose] def IsNegligibleL2DefectNet (T : ℝ) (M_net : Set.Ioc (0 : ℝ) 1 → ℝ → L2R3) : Prop :=
  (∀ ε, ContinuousOn (M_net ε) (Set.Ico 0 T) ∧
    BddAbove ((fun t ↦ ‖M_net ε t‖) '' Set.Ico 0 T)) ∧
  ∀ M : ℕ, ∃ C : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ hε : ε ∈ Set.Ioc 0 1,
    sSup ((fun t ↦ ‖M_net ⟨ε, hε⟩ t‖) '' Set.Ico 0 T) ≤ C * ε ^ M

/-- Scaled Schwartz mollifier `c φ_ε` belongs to `L^∞(ℝ³, ℝ)` for `ε > 0`. -/
theorem memLp_top_scaled_mollifier (φ : 𝓢(R3, ℝ)) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    MemLp (fun x : R3 ↦ c * mollifierNet φ ε x) ∞ MeasureTheory.volume := by
  have hm := (memLp_comp_smul_r3 (φ.memLp ∞) (inv_ne_zero hε.ne')).const_mul (c * (ε ^ 3)⁻¹)
  exact hm.ae_eq (ae_of_all _ fun x ↦ by simp [mollifierNet_apply φ ε, mul_assoc])

private theorem eLpNorm_top_scaled_mollifier_le (φ : 𝓢(R3, ℝ)) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (eLpNorm (fun x : R3 ↦ c * mollifierNet φ ε x) ∞ MeasureTheory.volume).toReal ≤
      (|c| * (SchwartzMap.seminorm ℝ 0 0) φ) * ε ^ (-3 : ℤ) := by
  set B : ℝ := (|c| * (SchwartzMap.seminorm ℝ 0 0) φ) * ε ^ (-3 : ℤ)
  have hB_nn : 0 ≤ B := by
    dsimp only [B]; exact mul_nonneg (mul_nonneg (abs_nonneg c) (apply_nonneg _ φ))
      (zpow_nonneg hε.le _)
  have hle : eLpNorm (fun x : R3 ↦ c * mollifierNet φ ε x) ∞ MeasureTheory.volume ≤
      ENNReal.ofReal B := by
    rw [eLpNorm_exponent_top (memLp_top_scaled_mollifier φ c hε).aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun x ↦ ?_)
    rw [mollifierNet_apply φ ε, ← mul_assoc, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (inv_pos.mpr (pow_pos hε 3))]
    have hφ_bd : |φ (ε⁻¹ • x)| ≤ (SchwartzMap.seminorm ℝ 0 0) φ := by
      simpa [Real.norm_eq_abs] using SchwartzMap.norm_le_seminorm ℝ φ (ε⁻¹ • x)
    have hz : (ε ^ 3)⁻¹ = ε ^ (-3 : ℤ) := by rw [zpow_neg, zpow_ofNat]
    dsimp only [B]; rw [← hz]
    exact (mul_le_mul_of_nonneg_left hφ_bd (by positivity)).trans_eq (by ring)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hB_nn)

/-- **Generalised Colombeau Solution (`\eqref{linear_eq}`, Eq. `(A.9)`, `main.tex`, lines 1249–1254,
`\eqref{eq:Hartreeversion}`)** to `i ∂_t u = -\Delta u + c δ u + (w * |u|²) u`, `u(0) = a`:
`U ∈ \mathcal{G}_{C^1, H^2}([0, T) × ℝ³)` admits a representative `(u_ε)` solving Eq. `(A.9)` with
initial perturbation `n_ε ∈ \mathcal{N}_{H^2}(ℝ³)` and PDE defect `M_ε` satisfying
`‖M_ε‖_{L^∞([0, T), L²)} = O(ε^M)` for all `M ∈ ℕ`. -/
def IsColombeauHartreeDeltaSolution {T : ℝ} (hT : 0 < T) (ρ φ : 𝓢(R3, ℝ)) (c : ℝ) (w : R3 → ℝ)
    (a : L2R3) (U : ColombeauSpacetimeSpace T hT) : Prop :=
  ∃ (u_rep : moderateSpacetimeSubmodule T hT) (n_net : negligibleH2Submodule)
    (M_net : Set.Ioc (0 : ℝ) 1 → ℝ → L2R3),
    Submodule.Quotient.mk u_rep = U ∧
    IsNegligibleL2DefectNet T M_net ∧
    ∀ ε : Set.Ioc (0 : ℝ) 1,
      (u_rep.1 ε).val 0 = mollifyInitH2 ρ a ε.1 + n_net.1 ε ∧
      ∀ t ∈ Set.Ico 0 T,
        Complex.I • (u_rep.1 ε).dt t -
          (freeNegLaplacian (h2EquivDomain ((u_rep.1 ε).val t)) +
            mulBoundedRealCLM (fun x ↦ c * mollifierNet φ ε.1 x)
              (memLp_top_scaled_mollifier φ c ε.2.1) (h2ToL2 ((u_rep.1 ε).val t)) +
            hartreeNonlinearity w (h2ToL2 ((u_rep.1 ε).val t))) = M_net ε t

/-- **Representative Independence (`main.tex`, line 1259)**: if `U` is a generalised Colombeau
solution, then *every* representative `v_rep` of `U` in `\mathcal{E}_{C^1, H^2}` satisfies
Eq. `(A.9)` (`main.tex`, lines 1249–1254) for suitable negligible `(n'_ε)` and `(M'_ε)`. -/
theorem IsColombeauHartreeDeltaSolution.forall_rep {T : ℝ} {hT : 0 < T} {ρ φ : 𝓢(R3, ℝ)}
    {c : ℝ} {w : R3 → ℝ} (hw : MemLp w ∞ MeasureTheory.volume) {a : L2R3}
    {U : ColombeauSpacetimeSpace T hT}
    (hsol : IsColombeauHartreeDeltaSolution hT ρ φ c w a U)
    (v_rep : moderateSpacetimeSubmodule T hT) (hv : Submodule.Quotient.mk v_rep = U) :
    ∃ (n_net : negligibleH2Submodule) (M_net : Set.Ioc (0 : ℝ) 1 → ℝ → L2R3),
      IsNegligibleL2DefectNet T M_net ∧
      ∀ ε : Set.Ioc (0 : ℝ) 1,
        (v_rep.1 ε).val 0 = mollifyInitH2 ρ a ε.1 + n_net.1 ε ∧
        ∀ t ∈ Set.Ico 0 T,
          Complex.I • (v_rep.1 ε).dt t -
            (freeNegLaplacian (h2EquivDomain ((v_rep.1 ε).val t)) +
              mulBoundedRealCLM (fun x ↦ c * mollifierNet φ ε.1 x)
                (memLp_top_scaled_mollifier φ c ε.2.1) (h2ToL2 ((v_rep.1 ε).val t)) +
              hartreeNonlinearity w (h2ToL2 ((v_rep.1 ε).val t))) = M_net ε t := by
  obtain ⟨u_rep, n_u, M_u, hu_mk, hM_u, h_eq⟩ := hsol
  have hneg_diff : v_rep.1 - u_rep.1 ∈ negligibleSpacetimeSubmodule T hT := by
    have h0 : Submodule.Quotient.mk (v_rep - u_rep) = (0 : ColombeauSpacetimeSpace T hT) := by
      rw [Submodule.Quotient.mk_sub, hv, hu_mk, sub_self]
    rwa [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h0
  let n_diff : H2Net := fun ε ↦ (v_rep.1 ε).val 0 - (u_rep.1 ε).val 0
  have hn_diff_mem : n_diff ∈ negligibleH2Submodule := fun M ↦ by
    obtain ⟨C, hC⟩ := hneg_diff M
    refine ⟨C, ?_⟩
    filter_upwards [hC] with ε hε_bd hε
    have hle : ‖n_diff ⟨ε, hε⟩‖ ≤ spacetimeSeminorm T ((v_rep.1 - u_rep.1) ⟨ε, hε⟩) :=
      (le_csSup ((v_rep.1 - u_rep.1) ⟨ε, hε⟩).bddAbove_val ⟨0, Set.left_mem_Ico.mpr hT, rfl⟩).trans
        (le_max_left _ _)
    exact hle.trans (hε_bd hε)
  let n' : negligibleH2Submodule := n_u + ⟨n_diff, hn_diff_mem⟩
  let M' (ε : Set.Ioc (0 : ℝ) 1) (t : ℝ) : L2R3 :=
    Complex.I • (v_rep.1 ε).dt t -
      (freeNegLaplacian (h2EquivDomain ((v_rep.1 ε).val t)) +
        mulBoundedRealCLM (fun x ↦ c * mollifierNet φ ε.1 x)
          (memLp_top_scaled_mollifier φ c ε.2.1) (h2ToL2 ((v_rep.1 ε).val t)) +
        hartreeNonlinearity w (h2ToL2 ((v_rep.1 ε).val t)))
  have hLap_bdd : ∀ f : H2R3, ‖freeNegLaplacian (h2EquivDomain f)‖ ≤
      (‖(freeShiftedLaplacianCLE 1 one_pos : H2R3 →L[ℂ] L2R3)‖ + ‖h2ToL2‖) * ‖f‖ := fun f ↦ by
    have hid : freeNegLaplacian (h2EquivDomain f) =
        freeShiftedLaplacianCLE 1 one_pos f - h2ToL2 f := by
      rw [freeShiftedLaplacianCLE_apply one_pos, Complex.ofReal_one, one_smul, add_sub_cancel_right]
    rw [hid]
    exact (_root_.norm_sub_le _ _).trans
      ((add_le_add ((freeShiftedLaplacianCLE 1 one_pos : H2R3 →L[ℂ] L2R3).le_opNorm f)
        (h2ToL2.le_opNorm f)).trans_eq (by ring))
  refine ⟨n', M', ⟨fun ε ↦ ?_, fun M ↦ ?_⟩, fun ε ↦ ⟨?_, fun _ _ ↦ rfl⟩⟩
  · have hc_lap : Continuous (fun f : H2R3 ↦ freeNegLaplacian (h2EquivDomain f)) := by
      have hid : (fun f : H2R3 ↦ freeNegLaplacian (h2EquivDomain f)) =
          fun f : H2R3 ↦ freeShiftedLaplacianCLE 1 one_pos f - h2ToL2 f := by
        ext f; rw [freeShiftedLaplacianCLE_apply one_pos, Complex.ofReal_one, one_smul,
          add_sub_cancel_right]
      rw [hid]; exact (freeShiftedLaplacianCLE 1 one_pos).continuous.sub h2ToL2.continuous
    refine ⟨((continuous_const_smul Complex.I).comp_continuousOn (v_rep.1 ε).continuousOn_dt).sub
      (((hc_lap.comp_continuousOn (v_rep.1 ε).continuousOn_val).add
        (((mulBoundedRealCLM _ (memLp_top_scaled_mollifier φ c ε.2.1)).continuous.comp
          h2ToL2.continuous).comp_continuousOn (v_rep.1 ε).continuousOn_val)).add
        (((continuous_hartreeNonlinearity w).comp h2ToL2.continuous).comp_continuousOn
          (v_rep.1 ε).continuousOn_val)), ?_⟩
    obtain ⟨B_v, hB_v⟩ := (v_rep.1 ε).bddAbove_val
    obtain ⟨B_d, hB_d⟩ := (v_rep.1 ε).bddAbove_dt
    set C_l := ‖(freeShiftedLaplacianCLE 1 one_pos : H2R3 →L[ℂ] L2R3)‖ + ‖h2ToL2‖
    set C_m := ‖mulBoundedRealCLM (fun x ↦ c * mollifierNet φ ε.1 x)
      (memLp_top_scaled_mollifier φ c ε.2.1)‖
    set Winf := (eLpNorm w ∞ MeasureTheory.volume).toReal
    refine ⟨max B_d 0 + C_l * max B_v 0 + C_m * (‖h2ToL2‖ * max B_v 0) +
      Winf * (‖h2ToL2‖ * max B_v 0) ^ 3, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hvt : ‖(v_rep.1 ε).val t‖ ≤ max B_v 0 :=
      (hB_v ⟨t, ht, rfl⟩).trans (le_max_left _ _)
    have hdt : ‖(v_rep.1 ε).dt t‖ ≤ max B_d 0 :=
      (hB_d ⟨t, ht, rfl⟩).trans (le_max_left _ _)
    have hl2_vt : ‖h2ToL2 ((v_rep.1 ε).val t)‖ ≤ ‖h2ToL2‖ * max B_v 0 :=
      (h2ToL2.le_opNorm _).trans (mul_le_mul_of_nonneg_left hvt (norm_nonneg h2ToL2))
    dsimp only [M']
    have h1 : ‖Complex.I • (v_rep.1 ε).dt t‖ ≤ max B_d 0 := by
      rw [norm_smul, Complex.norm_I, one_mul]; exact hdt
    have h2 : ‖freeNegLaplacian (h2EquivDomain ((v_rep.1 ε).val t))‖ ≤ C_l * max B_v 0 :=
      (hLap_bdd _).trans (mul_le_mul_of_nonneg_left hvt (by dsimp [C_l]; positivity))
    have h3 : ‖mulBoundedRealCLM (fun x ↦ c * mollifierNet φ ε.1 x)
        (memLp_top_scaled_mollifier φ c ε.2.1) (h2ToL2 ((v_rep.1 ε).val t))‖ ≤
        C_m * (‖h2ToL2‖ * max B_v 0) :=
      ((mulBoundedRealCLM _ _).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hl2_vt (norm_nonneg _))
    have h4 : ‖hartreeNonlinearity w (h2ToL2 ((v_rep.1 ε).val t))‖ ≤
        Winf * (‖h2ToL2‖ * max B_v 0) ^ 3 :=
      (norm_hartreeNonlinearity_le hw _).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hl2_vt 3)
          ENNReal.toReal_nonneg)
    linarith [_root_.norm_sub_le (Complex.I • (v_rep.1 ε).dt t)
        (freeNegLaplacian (h2EquivDomain ((v_rep.1 ε).val t)) +
          mulBoundedRealCLM (fun x ↦ c * mollifierNet φ ε.1 x)
            (memLp_top_scaled_mollifier φ c ε.2.1) (h2ToL2 ((v_rep.1 ε).val t)) +
          hartreeNonlinearity w (h2ToL2 ((v_rep.1 ε).val t))),
      norm_add_le
        (freeNegLaplacian (h2EquivDomain ((v_rep.1 ε).val t)) +
          mulBoundedRealCLM (fun x ↦ c * mollifierNet φ ε.1 x)
            (memLp_top_scaled_mollifier φ c ε.2.1) (h2ToL2 ((v_rep.1 ε).val t)))
        (hartreeNonlinearity w (h2ToL2 ((v_rep.1 ε).val t))),
      norm_add_le
        (freeNegLaplacian (h2EquivDomain ((v_rep.1 ε).val t)))
        (mulBoundedRealCLM (fun x ↦ c * mollifierNet φ ε.1 x)
          (memLp_top_scaled_mollifier φ c ε.2.1) (h2ToL2 ((v_rep.1 ε).val t)))]
  · obtain ⟨N_u, C_u, hu_mod⟩ := u_rep.2
    obtain ⟨N_v, C_v, hv_mod⟩ := v_rep.2
    set N_max : ℕ := max N_u N_v
    obtain ⟨C_Mu, hC_Mu⟩ := hM_u.2 M
    obtain ⟨C_d, hC_d⟩ := hneg_diff (M + max 3 (2 * N_max))
    set C_l := ‖(freeShiftedLaplacianCLE 1 one_pos : H2R3 →L[ℂ] L2R3)‖ + ‖h2ToL2‖
    set C_φ := |c| * (SchwartzMap.seminorm ℝ 0 0) φ
    set Winf := (eLpNorm w ∞ MeasureTheory.volume).toReal
    set R_uv := ‖h2ToL2‖ * max (max C_u 0) (max C_v 0)
    refine ⟨max C_Mu 0 + (1 + C_l + C_φ * ‖h2ToL2‖ + 3 * Winf * R_uv ^ 2 * ‖h2ToL2‖) *
      max C_d 0, ?_⟩
    filter_upwards [hu_mod, hv_mod, hC_Mu, hC_d] with ε huε hvε hMuε hdε hε
    have hne : (Set.Ico 0 T).Nonempty := Set.nonempty_Ico.mpr hT
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨t, ht, rfl⟩; dsimp only
    have hMu_eq := (h_eq ⟨ε, hε⟩).2 t ht
    have hM_diff : M' ⟨ε, hε⟩ t = M_u ⟨ε, hε⟩ t +
        (Complex.I • ((v_rep.1 ⟨ε, hε⟩).dt t - (u_rep.1 ⟨ε, hε⟩).dt t) -
          freeNegLaplacian (h2EquivDomain ((v_rep.1 ⟨ε, hε⟩).val t - (u_rep.1 ⟨ε, hε⟩).val t)) -
          mulBoundedRealCLM (fun x ↦ c * mollifierNet φ ε x)
            (memLp_top_scaled_mollifier φ c hε.1)
            (h2ToL2 ((v_rep.1 ⟨ε, hε⟩).val t - (u_rep.1 ⟨ε, hε⟩).val t)) -
          (hartreeNonlinearity w (h2ToL2 ((v_rep.1 ⟨ε, hε⟩).val t)) -
            hartreeNonlinearity w (h2ToL2 ((u_rep.1 ⟨ε, hε⟩).val t)))) := by
      dsimp only [M']; rw [← hMu_eq]
      rw [smul_sub, map_sub h2EquivDomain, LinearPMap.map_sub, map_sub h2ToL2,
        map_sub (mulBoundedRealCLM _ _)]; abel
    rw [hM_diff]
    set S_diff := spacetimeSeminorm T ((v_rep.1 - u_rep.1) ⟨ε, hε⟩)
    have hval_diff : ‖(v_rep.1 ⟨ε, hε⟩).val t - (u_rep.1 ⟨ε, hε⟩).val t‖ ≤ S_diff :=
      (le_csSup ((v_rep.1 - u_rep.1) ⟨ε, hε⟩).bddAbove_val ⟨t, ht, rfl⟩).trans (le_max_left _ _)
    have hdt_diff : ‖(v_rep.1 ⟨ε, hε⟩).dt t - (u_rep.1 ⟨ε, hε⟩).dt t‖ ≤ S_diff :=
      (le_csSup ((v_rep.1 - u_rep.1) ⟨ε, hε⟩).bddAbove_dt ⟨t, ht, rfl⟩).trans (le_max_right _ _)
    have hu_t : ‖h2ToL2 ((u_rep.1 ⟨ε, hε⟩).val t)‖ ≤ R_uv * ε ^ (-(N_max : ℤ)) := by
      have h1 : ‖(u_rep.1 ⟨ε, hε⟩).val t‖ ≤ max C_u 0 * ε ^ (-(N_max : ℤ)) :=
        ((le_csSup (u_rep.1 ⟨ε, hε⟩).bddAbove_val ⟨t, ht, rfl⟩).trans (le_max_left _ _)).trans <|
          (huε hε).trans <| (mul_le_mul_of_nonneg_right (le_max_left C_u 0)
            (zpow_nonneg hε.1.le _)).trans
            (mul_le_mul_of_nonneg_left (zpow_neg_nat_mono hε.1 hε.2 (le_max_left N_u N_v))
              (le_max_right C_u 0))
      calc ‖h2ToL2 ((u_rep.1 ⟨ε, hε⟩).val t)‖ ≤ ‖h2ToL2‖ * ‖(u_rep.1 ⟨ε, hε⟩).val t‖ :=
            h2ToL2.le_opNorm _
        _ ≤ ‖h2ToL2‖ * (max (max C_u 0) (max C_v 0) * ε ^ (-(N_max : ℤ))) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
              (zpow_nonneg hε.1.le _))) (norm_nonneg h2ToL2)
        _ = R_uv * ε ^ (-(N_max : ℤ)) := by dsimp [R_uv]; ring
    have hv_t : ‖h2ToL2 ((v_rep.1 ⟨ε, hε⟩).val t)‖ ≤ R_uv * ε ^ (-(N_max : ℤ)) := by
      have h1 : ‖(v_rep.1 ⟨ε, hε⟩).val t‖ ≤ max C_v 0 * ε ^ (-(N_max : ℤ)) :=
        ((le_csSup (v_rep.1 ⟨ε, hε⟩).bddAbove_val ⟨t, ht, rfl⟩).trans (le_max_left _ _)).trans <|
          (hvε hε).trans <| (mul_le_mul_of_nonneg_right (le_max_left C_v 0)
            (zpow_nonneg hε.1.le _)).trans
            (mul_le_mul_of_nonneg_left (zpow_neg_nat_mono hε.1 hε.2 (le_max_right N_u N_v))
              (le_max_right C_v 0))
      calc ‖h2ToL2 ((v_rep.1 ⟨ε, hε⟩).val t)‖ ≤ ‖h2ToL2‖ * ‖(v_rep.1 ⟨ε, hε⟩).val t‖ :=
            h2ToL2.le_opNorm _
        _ ≤ ‖h2ToL2‖ * (max (max C_u 0) (max C_v 0) * ε ^ (-(N_max : ℤ))) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
              (zpow_nonneg hε.1.le _))) (norm_nonneg h2ToL2)
        _ = R_uv * ε ^ (-(N_max : ℤ)) := by dsimp [R_uv]; ring
    have hS_bd : S_diff ≤ max C_d 0 * ε ^ (M + max 3 (2 * N_max)) :=
      (hdε hε).trans (mul_le_mul_of_nonneg_right (le_max_left C_d 0) (pow_nonneg hε.1.le _))
    have hpow_1 : ε ^ (M + max 3 (2 * N_max)) ≤ ε ^ M :=
      pow_le_pow_of_le_one hε.1.le hε.2 (Nat.le_add_right _ _)
    have hpow_3 : ε ^ (-3 : ℤ) * ε ^ (M + max 3 (2 * N_max)) ≤ ε ^ M := by
      have hge : 3 ≤ max 3 (2 * N_max) := le_max_left _ _
      rw [← zpow_natCast ε (M + _), ← zpow_add₀ hε.1.ne', ← zpow_natCast ε M]
      exact zpow_le_zpow_right_of_le_one₀ hε.1 hε.2 (by omega)
    have hpow_2N : (ε ^ (-(N_max : ℤ))) ^ 2 * ε ^ (M + max 3 (2 * N_max)) ≤ ε ^ M := by
      have hge : 2 * N_max ≤ max 3 (2 * N_max) := le_max_right _ _
      rw [← zpow_natCast (ε ^ (-(N_max : ℤ))) 2, ← zpow_mul, ← zpow_natCast ε (M + _),
        ← zpow_add₀ hε.1.ne', ← zpow_natCast ε M]
      exact zpow_le_zpow_right_of_le_one₀ hε.1 hε.2 (by omega)
    have hb_Mu : ‖M_u ⟨ε, hε⟩ t‖ ≤ max C_Mu 0 * ε ^ M :=
      ((le_csSup (hM_u.1 ⟨ε, hε⟩).2 ⟨t, ht, rfl⟩).trans (hMuε hε)).trans
        (mul_le_mul_of_nonneg_right (le_max_left C_Mu 0) (pow_nonneg hε.1.le M))
    have hb_dt : ‖Complex.I • ((v_rep.1 ⟨ε, hε⟩).dt t - (u_rep.1 ⟨ε, hε⟩).dt t)‖ ≤
        max C_d 0 * ε ^ M := by
      rw [norm_smul, Complex.norm_I, one_mul]
      exact hdt_diff.trans (hS_bd.trans (mul_le_mul_of_nonneg_left hpow_1 (le_max_right C_d 0)))
    have hb_lap : ‖freeNegLaplacian
        (h2EquivDomain ((v_rep.1 ⟨ε, hε⟩).val t - (u_rep.1 ⟨ε, hε⟩).val t))‖ ≤
        C_l * max C_d 0 * ε ^ M := by
      calc _ ≤ C_l * S_diff :=
            (hLap_bdd _).trans (mul_le_mul_of_nonneg_left hval_diff (by dsimp [C_l]; positivity))
        _ ≤ C_l * (max C_d 0 * ε ^ M) :=
            mul_le_mul_of_nonneg_left
              (hS_bd.trans (mul_le_mul_of_nonneg_left hpow_1 (le_max_right C_d 0)))
              (by dsimp [C_l]; positivity)
        _ = _ := by ring
    have hb_pot : ‖mulBoundedRealCLM (fun x ↦ c * mollifierNet φ ε x)
        (memLp_top_scaled_mollifier φ c hε.1)
        (h2ToL2 ((v_rep.1 ⟨ε, hε⟩).val t - (u_rep.1 ⟨ε, hε⟩).val t))‖ ≤
        (C_φ * ‖h2ToL2‖ * max C_d 0) * ε ^ M := by
      calc _ ≤ (C_φ * ε ^ (-3 : ℤ)) * (‖h2ToL2‖ * S_diff) :=
            ((mulBoundedRealCLM _ _).le_opNorm _).trans (mul_le_mul
              ((norm_mulBoundedRealCLM_le _).trans (eLpNorm_top_scaled_mollifier_le φ c hε.1))
              ((h2ToL2.le_opNorm _).trans
                (mul_le_mul_of_nonneg_left hval_diff (norm_nonneg h2ToL2)))
              (norm_nonneg _)
              (mul_nonneg (mul_nonneg (abs_nonneg c) (apply_nonneg _ φ)) (zpow_nonneg hε.1.le _)))
        _ ≤ (C_φ * ‖h2ToL2‖) * (ε ^ (-3 : ℤ) * (max C_d 0 * ε ^ (M + max 3 (2 * N_max)))) := by
            have hnn : 0 ≤ C_φ * ‖h2ToL2‖ * ε ^ (-3 : ℤ) :=
              mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg c) (apply_nonneg _ φ))
                (norm_nonneg h2ToL2)) (zpow_nonneg hε.1.le _)
            nlinarith [mul_le_mul_of_nonneg_left hS_bd hnn]
        _ ≤ (C_φ * ‖h2ToL2‖ * max C_d 0) * ε ^ M := by
            have hnn : 0 ≤ C_φ * ‖h2ToL2‖ * max C_d 0 :=
              mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg c) (apply_nonneg _ φ))
                (norm_nonneg h2ToL2)) (le_max_right C_d 0)
            nlinarith [mul_le_mul_of_nonneg_left hpow_3 hnn]
    have hb_nl : ‖hartreeNonlinearity w (h2ToL2 ((v_rep.1 ⟨ε, hε⟩).val t)) -
        hartreeNonlinearity w (h2ToL2 ((u_rep.1 ⟨ε, hε⟩).val t))‖ ≤
        (3 * Winf * R_uv ^ 2 * ‖h2ToL2‖ * max C_d 0) * ε ^ M := by
      have hmax_le : max ‖h2ToL2 ((v_rep.1 ⟨ε, hε⟩).val t)‖
          ‖h2ToL2 ((u_rep.1 ⟨ε, hε⟩).val t)‖ ≤ R_uv * ε ^ (-(N_max : ℤ)) := max_le hv_t hu_t
      have hl2_d : ‖h2ToL2 ((v_rep.1 ⟨ε, hε⟩).val t) - h2ToL2 ((u_rep.1 ⟨ε, hε⟩).val t)‖ ≤
          ‖h2ToL2‖ * S_diff := by
        rw [← map_sub h2ToL2]
        exact (h2ToL2.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hval_diff (norm_nonneg h2ToL2))
      calc _ ≤ 3 * Winf * (R_uv * ε ^ (-(N_max : ℤ))) ^ 2 * (‖h2ToL2‖ * S_diff) :=
            (norm_hartreeNonlinearity_sub_le hw _ _).trans (mul_le_mul
              (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) hmax_le 2)
                (mul_nonneg (by norm_num) ENNReal.toReal_nonneg))
              hl2_d (norm_nonneg _)
              (mul_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg) (sq_nonneg _)))
        _ ≤ (3 * Winf * R_uv ^ 2 * ‖h2ToL2‖) *
              ((ε ^ (-(N_max : ℤ))) ^ 2 * (max C_d 0 * ε ^ (M + max 3 (2 * N_max)))) := by
            have hnn : 0 ≤ 3 * Winf * R_uv ^ 2 * ‖h2ToL2‖ * (ε ^ (-(N_max : ℤ))) ^ 2 := by
              dsimp [Winf, R_uv]; positivity
            nlinarith [mul_le_mul_of_nonneg_left hS_bd hnn]
        _ ≤ (3 * Winf * R_uv ^ 2 * ‖h2ToL2‖ * max C_d 0) * ε ^ M := by
            have hnn : 0 ≤ 3 * Winf * R_uv ^ 2 * ‖h2ToL2‖ * max C_d 0 := by
              dsimp [Winf, R_uv]; positivity
            nlinarith [mul_le_mul_of_nonneg_left hpow_2N hnn]
    set A1 := Complex.I • ((v_rep.1 ⟨ε, hε⟩).dt t - (u_rep.1 ⟨ε, hε⟩).dt t)
    set A2 := freeNegLaplacian (h2EquivDomain ((v_rep.1 ⟨ε, hε⟩).val t - (u_rep.1 ⟨ε, hε⟩).val t))
    set A3 := mulBoundedRealCLM (fun x ↦ c * mollifierNet φ ε x)
      (memLp_top_scaled_mollifier φ c hε.1)
      (h2ToL2 ((v_rep.1 ⟨ε, hε⟩).val t - (u_rep.1 ⟨ε, hε⟩).val t))
    set A4 := hartreeNonlinearity w (h2ToL2 ((v_rep.1 ⟨ε, hε⟩).val t)) -
      hartreeNonlinearity w (h2ToL2 ((u_rep.1 ⟨ε, hε⟩).val t))
    have ht1 := norm_add_le (M_u ⟨ε, hε⟩ t) (A1 - A2 - A3 - A4)
    have ht2 := _root_.norm_sub_le (A1 - A2 - A3) A4
    have ht3 := _root_.norm_sub_le (A1 - A2) A3
    have ht4 := _root_.norm_sub_le A1 A2
    linarith
  · change (v_rep.1 ε).val 0 =
        mollifyInitH2 ρ a ε.1 + (n_u.1 ε + ((v_rep.1 ε).val 0 - (u_rep.1 ε).val 0))
    rw [(h_eq ε).1]; abel

private abbrev regOp (φ : 𝓢(R3, ℝ)) (c : ℝ) (ε : Set.Ioc (0 : ℝ) 1) : L2R3 →ₗ.[ℂ] L2R3 :=
  schrodingerFormOp (fun x ↦ c * mollifierNet φ ε.1 x)
    (memRollnikPlusLInfty_of_memLp_top (memLp_top_scaled_mollifier φ c ε.2.1))

private abbrev regL2 (ρ φ : 𝓢(R3, ℝ)) (c : ℝ) {w : R3 → ℝ}
    (hw : MemLp w ∞ MeasureTheory.volume) (a : L2R3) (ε : Set.Ioc (0 : ℝ) 1) : ℝ → L2R3 :=
  mildHartreeSolution (regOp φ c ε)
    (isSelfAdjoint_schrodingerFormOp
      (memRollnikPlusLInfty_of_memLp_top (memLp_top_scaled_mollifier φ c ε.2.1)))
    w hw (h2ToL2 (mollifyInitH2 ρ a ε.1))

private theorem regInit_mem_domain (ρ φ : 𝓢(R3, ℝ)) (c : ℝ) (a : L2R3)
    (ε : Set.Ioc (0 : ℝ) 1) : h2ToL2 (mollifyInitH2 ρ a ε.1) ∈ (regOp φ c ε).domain := by
  rw [schrodingerFormOp_domain_eq_of_memLp_top (memLp_top_scaled_mollifier φ c ε.2.1)]
  exact h2ToL2_mem_freeNegLaplacian_domain _

private theorem regL2_mem_domain (ρ φ : 𝓢(R3, ℝ)) (c : ℝ) {w : R3 → ℝ}
    (hw : MemLp w ∞ MeasureTheory.volume) (a : L2R3) (ε : Set.Ioc (0 : ℝ) 1) (t : ℝ) :
    regL2 ρ φ c hw a ε t ∈ (regOp φ c ε).domain :=
  ((isMildHartreeSolution_mildHartreeSolution (regOp φ c ε)
    (isSelfAdjoint_schrodingerFormOp _) hw
    (h2ToL2 (mollifyInitH2 ρ a ε.1))).domain_persistence hw
    (regInit_mem_domain ρ φ c a ε)).choose t

private def regVal (ρ φ : 𝓢(R3, ℝ)) (c : ℝ) {w : R3 → ℝ}
    (hw : MemLp w ∞ MeasureTheory.volume) (a : L2R3) (ε : Set.Ioc (0 : ℝ) 1) (t : ℝ) : H2R3 :=
  freeResolventH2CLM 1 one_pos
    (regOp φ c ε ⟨regL2 ρ φ c hw a ε t, regL2_mem_domain ρ φ c hw a ε t⟩ -
      mulBoundedRealCLM (fun x ↦ c * mollifierNet φ ε.1 x)
        (memLp_top_scaled_mollifier φ c ε.2.1) (regL2 ρ φ c hw a ε t) +
      regL2 ρ φ c hw a ε t)

private def regDt (ρ φ : 𝓢(R3, ℝ)) (c : ℝ) {w : R3 → ℝ}
    (hw : MemLp w ∞ MeasureTheory.volume) (a : L2R3) (ε : Set.Ioc (0 : ℝ) 1) (t : ℝ) : L2R3 :=
  -Complex.I • (regOp φ c ε ⟨regL2 ρ φ c hw a ε t, regL2_mem_domain ρ φ c hw a ε t⟩ +
    hartreeNonlinearity w (regL2 ρ φ c hw a ε t))

private theorem h2ToL2_regVal (ρ φ : 𝓢(R3, ℝ)) (c : ℝ) {w : R3 → ℝ}
    (hw : MemLp w ∞ MeasureTheory.volume) (a : L2R3) (ε : Set.Ioc (0 : ℝ) 1) (t : ℝ) :
    h2ToL2 (regVal ρ φ c hw a ε t) = regL2 ρ φ c hw a ε t := by
  have hW_top := memLp_top_scaled_mollifier φ c ε.2.1
  have hW_rp := memRollnikPlusLInfty_of_memLp_top hW_top
  have hdom_free : regL2 ρ φ c hw a ε t ∈ freeNegLaplacian.domain :=
    (schrodingerFormOp_domain_eq_of_memLp_top hW_top hW_rp) ▸ regL2_mem_domain ρ φ c hw a ε t
  set g_t : H2R3 := h2EquivDomain.symm ⟨regL2 ρ φ c hw a ε t, hdom_free⟩
  have hg_l2 : h2ToL2 g_t = regL2 ρ φ c hw a ε t := by
    rw [← coe_h2EquivDomain, h2EquivDomain.apply_symm_apply]
  have hH_app := schrodingerFormOp_apply_of_memLp_top hW_top hW_rp g_t
  have hg_dom : h2ToL2 g_t ∈ (regOp φ c ε).domain :=
    hg_l2.symm ▸ regL2_mem_domain ρ φ c hw a ε t
  have hsub_eq : (⟨h2ToL2 g_t, hg_dom⟩ : (regOp φ c ε).domain) =
      ⟨regL2 ρ φ c hw a ε t, regL2_mem_domain ρ φ c hw a ε t⟩ := Subtype.ext hg_l2
  rw [hsub_eq, hg_l2] at hH_app
  have harg : regOp φ c ε ⟨regL2 ρ φ c hw a ε t, regL2_mem_domain ρ φ c hw a ε t⟩ -
      mulBoundedRealCLM (fun x ↦ c * mollifierNet φ ε.1 x) hW_top (regL2 ρ φ c hw a ε t) +
      regL2 ρ φ c hw a ε t = freeShiftedLaplacianCLE 1 one_pos g_t := by
    rw [hH_app, add_sub_cancel_right, freeShiftedLaplacianCLE_apply one_pos,
      Complex.ofReal_one, one_smul, hg_l2]
  rw [regVal, harg, ← freeShiftedLaplacianCLE_symm_apply one_pos,
    (freeShiftedLaplacianCLE 1 one_pos).symm_apply_apply, hg_l2]

private theorem continuous_regVal_and_regDt (ρ φ : 𝓢(R3, ℝ)) (c : ℝ) {w : R3 → ℝ}
    (hw : MemLp w ∞ MeasureTheory.volume) (a : L2R3) (ε : Set.Ioc (0 : ℝ) 1) :
    Continuous (regVal ρ φ c hw a ε) ∧ Continuous (regDt ρ φ c hw a ε) ∧
      ∀ t : ℝ, HasDerivAt (regL2 ρ φ c hw a ε) (regDt ρ φ c hw a ε t) t := by
  have hu_mild := isMildHartreeSolution_mildHartreeSolution (regOp φ c ε)
    (isSelfAdjoint_schrodingerFormOp _) hw (h2ToL2 (mollifyInitH2 ρ a ε.1))
  obtain ⟨hdom, hH_cont, hderiv, _⟩ :=
    hu_mild.domain_persistence hw (regInit_mem_domain ρ φ c a ε)
  have hdom_eq (t : ℝ) : (⟨regL2 ρ φ c hw a ε t, regL2_mem_domain ρ φ c hw a ε t⟩ :
      (regOp φ c ε).domain) = ⟨regL2 ρ φ c hw a ε t, hdom t⟩ := rfl
  have hH_c : Continuous
      (fun t ↦ regOp φ c ε ⟨regL2 ρ φ c hw a ε t, regL2_mem_domain ρ φ c hw a ε t⟩) := by
    simpa only [hdom_eq] using hH_cont
  refine ⟨(freeResolventH2CLM 1 one_pos).continuous.comp
    ((hH_c.sub ((mulBoundedRealCLM _ (memLp_top_scaled_mollifier φ c ε.2.1)).continuous.comp
      hu_mild.1)).add hu_mild.1),
    (hH_c.add ((continuous_hartreeNonlinearity w).comp hu_mild.1)).const_smul (-Complex.I),
    fun t ↦ by simpa only [regDt, hdom_eq] using hderiv t⟩

/-- Canonical regularized `C¹, H²` trajectory `u_ε` solving `\eqref{eq:epsCol}` (`n_ε = 0`,
`M_ε = 0`) for `ε ∈ (0, 1]`. -/
def regularizedHartreeDeltaTrajectory (T : ℝ) (ρ φ : 𝓢(R3, ℝ)) (c : ℝ)
    {w : R3 → ℝ} (hw : MemLp w ∞ MeasureTheory.volume) (a : L2R3)
    (ε : Set.Ioc (0 : ℝ) 1) : SpacetimeC1H2 T where
  val := regVal ρ φ c hw a ε
  dt := regDt ρ φ c hw a ε
  continuousOn_val := (continuous_regVal_and_regDt ρ φ c hw a ε).1.continuousOn
  continuousOn_dt := (continuous_regVal_and_regDt ρ φ c hw a ε).2.1.continuousOn
  hasDerivWithinAt_Ico t _ := by
    have hl2 : (fun s ↦ h2ToL2 (regVal ρ φ c hw a ε s)) = regL2 ρ φ c hw a ε :=
      funext (h2ToL2_regVal ρ φ c hw a ε)
    exact hl2.symm ▸ ((continuous_regVal_and_regDt ρ φ c hw a ε).2.2 t).hasDerivWithinAt
  bddAbove_val :=
    (isCompact_Icc.image ((continuous_regVal_and_regDt ρ φ c hw a ε).1.norm)).bddAbove.mono
      (Set.image_mono Set.Ico_subset_Icc_self)
  bddAbove_dt :=
    (isCompact_Icc.image ((continuous_regVal_and_regDt ρ φ c hw a ε).2.1.norm)).bddAbove.mono
      (Set.image_mono Set.Ico_subset_Icc_self)

private theorem regularizedHartreeDeltaTrajectory_val_eq (T : ℝ) (ρ φ : 𝓢(R3, ℝ)) (c : ℝ)
    {w : R3 → ℝ} (hw : MemLp w ∞ MeasureTheory.volume) (a : L2R3)
    (ε : Set.Ioc (0 : ℝ) 1) (t : ℝ) :
    (regularizedHartreeDeltaTrajectory T ρ φ c hw a ε).val t = regVal ρ φ c hw a ε t := rfl

private theorem regularizedHartreeDeltaTrajectory_dt_eq (T : ℝ) (ρ φ : 𝓢(R3, ℝ)) (c : ℝ)
    {w : R3 → ℝ} (hw : MemLp w ∞ MeasureTheory.volume) (a : L2R3)
    (ε : Set.Ioc (0 : ℝ) 1) (t : ℝ) :
    (regularizedHartreeDeltaTrajectory T ρ φ c hw a ε).dt t = regDt ρ φ c hw a ε t := rfl

private theorem regularizedHartreeDeltaTrajectory_mem_moderate {T : ℝ} (hT : 0 < T)
    (ρ φ : 𝓢(R3, ℝ)) (c : ℝ) {w : R3 → ℝ} (hw : MemLp w ∞ MeasureTheory.volume) (a : L2R3) :
    regularizedHartreeDeltaTrajectory T ρ φ c hw a ∈ moderateSpacetimeSubmodule T hT := by
  let st_net : SpacetimeNet T := regularizedHartreeDeltaTrajectory T ρ φ c hw a
  set C_ρ : ℝ := ∫ y : R3, ‖ρ y‖
  set R_a : ℝ := C_ρ * ‖a‖
  set C_init : ℝ := ‖freeResolventH2CLM 1 one_pos‖ *
    ((∫ z : R3, ‖negLapSchwartzReal ρ z‖) + C_ρ) * ‖a‖
  set C_l : ℝ := ‖(freeShiftedLaplacianCLE 1 one_pos : H2R3 →L[ℂ] L2R3)‖ + ‖h2ToL2‖
  set C_φ : ℝ := |c| * (SchwartzMap.seminorm ℝ 0 0) φ
  set Winf : ℝ := (eLpNorm w ∞ MeasureTheory.volume).toReal
  set B₀ : ℝ := C_l * C_init + C_φ * R_a + Winf * R_a ^ 3
  set B_dt : ℝ := B₀ * Real.exp (3 * Winf * R_a ^ 2 * T)
  set B_val : ℝ := ‖freeResolventH2CLM 1 one_pos‖ * (B_dt + Winf * R_a ^ 3 + C_φ * R_a + R_a)
  refine ⟨3, max B_val B_dt, Eventually.of_forall fun ε hε ↦ ?_⟩
  let εs : Set.Ioc (0 : ℝ) 1 := ⟨ε, hε⟩
  let W_ε := fun x : R3 ↦ c * mollifierNet φ ε x
  have hW_top := memLp_top_scaled_mollifier φ c hε.1
  have hW_rp := memRollnikPlusLInfty_of_memLp_top hW_top
  let H_ε := regOp φ c εs
  let a_H2 := mollifyInitH2 ρ a ε
  have ha_dom : h2ToL2 a_H2 ∈ H_ε.domain := regInit_mem_domain ρ φ c a εs
  let u_L2 := regL2 ρ φ c hw a εs
  have hu_mild := isMildHartreeSolution_mildHartreeSolution H_ε
    (isSelfAdjoint_schrodingerFormOp hW_rp) hw (h2ToL2 a_H2)
  obtain ⟨hdom, _, _, hbd_pers⟩ := hu_mild.domain_persistence hw ha_dom
  have hdom_eq (t : ℝ) :
      (⟨u_L2 t, regL2_mem_domain ρ φ c hw a εs t⟩ : H_ε.domain) = ⟨u_L2 t, hdom t⟩ := rfl
  have ha_l2_le : ‖h2ToL2 a_H2‖ ≤ R_a := by
    rw [h2ToL2_mollifyInitH2 ρ a hε.1]
    exact ((mollifyL2 ρ ε).le_opNorm a).trans
      (mul_le_mul_of_nonneg_right (norm_mollifyL2_le ρ hε.1) (norm_nonneg a))
  have ha_h2_le : ‖a_H2‖ ≤ C_init * ε ^ (-2 : ℤ) := norm_mollifyInitH2_le ρ a hε.1 hε.2
  have hW_le : ‖mulBoundedRealCLM W_ε hW_top‖ ≤ C_φ * ε ^ (-3 : ℤ) :=
    (norm_mulBoundedRealCLM_le hW_top).trans (eLpNorm_top_scaled_mollifier_le φ c hε.1)
  have hz_13 : (1 : ℝ) ≤ ε ^ (-3 : ℤ) := by
    simpa using zpow_neg_nat_mono hε.1 hε.2 (by omega : 0 ≤ 3)
  have hz_23 : ε ^ (-2 : ℤ) ≤ ε ^ (-3 : ℤ) :=
    zpow_neg_nat_mono hε.1 hε.2 (by omega : 2 ≤ 3)
  have hH0_le : ‖H_ε ⟨h2ToL2 a_H2, ha_dom⟩ + hartreeNonlinearity w (h2ToL2 a_H2)‖ ≤
      B₀ * ε ^ (-3 : ℤ) := by
    have happ : H_ε ⟨h2ToL2 a_H2, ha_dom⟩ =
        freeNegLaplacian (h2EquivDomain a_H2) + mulBoundedRealCLM W_ε hW_top (h2ToL2 a_H2) :=
      schrodingerFormOp_apply_of_memLp_top hW_top hW_rp a_H2
    rw [happ]
    have hlap_a : ‖freeNegLaplacian (h2EquivDomain a_H2)‖ ≤ C_l * C_init * ε ^ (-3 : ℤ) := by
      have hid : freeNegLaplacian (h2EquivDomain a_H2) =
          freeShiftedLaplacianCLE 1 one_pos a_H2 - h2ToL2 a_H2 := by
        rw [freeShiftedLaplacianCLE_apply one_pos, Complex.ofReal_one, one_smul,
          add_sub_cancel_right]
      rw [hid]
      calc _ ≤ C_l * ‖a_H2‖ := (_root_.norm_sub_le _ _).trans
            ((add_le_add ((freeShiftedLaplacianCLE 1 one_pos : H2R3 →L[ℂ] L2R3).le_opNorm a_H2)
              (h2ToL2.le_opNorm a_H2)).trans_eq (by dsimp [C_l]; ring))
        _ ≤ C_l * (C_init * ε ^ (-3 : ℤ)) :=
            mul_le_mul_of_nonneg_left
              (ha_h2_le.trans (mul_le_mul_of_nonneg_left hz_23
                (by dsimp [C_init, C_ρ]; positivity)))
              (by dsimp [C_l]; positivity)
        _ = _ := by ring
    have hpot_a : ‖mulBoundedRealCLM W_ε hW_top (h2ToL2 a_H2)‖ ≤ C_φ * R_a * ε ^ (-3 : ℤ) := by
      calc _ ≤ (C_φ * ε ^ (-3 : ℤ)) * R_a :=
            ((mulBoundedRealCLM W_ε hW_top).le_opNorm _).trans
              (mul_le_mul hW_le ha_l2_le (norm_nonneg _)
                (mul_nonneg (by dsimp [C_φ]; positivity) (zpow_nonneg hε.1.le _)))
        _ = _ := by ring
    have hnl_a : ‖hartreeNonlinearity w (h2ToL2 a_H2)‖ ≤ Winf * R_a ^ 3 * ε ^ (-3 : ℤ) := by
      calc _ ≤ Winf * R_a ^ 3 :=
            (norm_hartreeNonlinearity_le hw _).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ha_l2_le 3)
                ENNReal.toReal_nonneg)
        _ ≤ Winf * R_a ^ 3 * ε ^ (-3 : ℤ) :=
            le_mul_of_one_le_right
              (by dsimp only [Winf, R_a, C_ρ]
                  exact mul_nonneg ENNReal.toReal_nonneg
                    (pow_nonneg (mul_nonneg (integral_nonneg fun z ↦ norm_nonneg (ρ z))
                      (norm_nonneg a)) 3))
              hz_13
    have ht1 := norm_add_le
      (freeNegLaplacian (h2EquivDomain a_H2) + mulBoundedRealCLM W_ε hW_top (h2ToL2 a_H2))
      (hartreeNonlinearity w (h2ToL2 a_H2))
    have ht2 := norm_add_le (freeNegLaplacian (h2EquivDomain a_H2))
      (mulBoundedRealCLM W_ε hW_top (h2ToL2 a_H2))
    dsimp only [B₀]; linarith
  have hdt_pt (t : ℝ) (ht : t ∈ Set.Ico 0 T) :
      ‖(st_net εs).dt t‖ ≤ B_dt * ε ^ (-3 : ℤ) := by
    dsimp only [st_net]
    rw [regularizedHartreeDeltaTrajectory_dt_eq, regDt, hdom_eq t, norm_smul, norm_neg,
      Complex.norm_I, one_mul]
    have hexp_le : Real.exp (3 * Winf * ‖h2ToL2 a_H2‖ ^ 2 * |t|) ≤
        Real.exp (3 * Winf * R_a ^ 2 * T) := by
      rw [abs_of_nonneg ht.1]
      exact Real.exp_le_exp.mpr (mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ha_l2_le 2)
          (mul_nonneg (by norm_num) ENNReal.toReal_nonneg))
        ht.2.le ht.1
        (mul_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg) (sq_nonneg R_a)))
    calc ‖H_ε ⟨u_L2 t, hdom t⟩ + hartreeNonlinearity w (u_L2 t)‖
        ≤ ‖H_ε ⟨h2ToL2 a_H2, ha_dom⟩ + hartreeNonlinearity w (h2ToL2 a_H2)‖ *
          Real.exp (3 * Winf * ‖h2ToL2 a_H2‖ ^ 2 * |t|) := hbd_pers t
      _ ≤ (B₀ * ε ^ (-3 : ℤ)) * Real.exp (3 * Winf * R_a ^ 2 * T) :=
          mul_le_mul hH0_le hexp_le (Real.exp_pos _).le
            (mul_nonneg (by
              have hCρ : 0 ≤ C_ρ := integral_nonneg fun _ ↦ norm_nonneg _
              have hRa : 0 ≤ R_a := mul_nonneg hCρ (norm_nonneg a)
              have hCi : 0 ≤ C_init := mul_nonneg (mul_nonneg (norm_nonneg _)
                (add_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) hCρ)) (norm_nonneg a)
              dsimp [B₀, C_l, C_φ, Winf]; positivity)
              (zpow_nonneg hε.1.le _))
      _ = B_dt * ε ^ (-3 : ℤ) := by dsimp [B_dt]; ring
  have hval_pt (t : ℝ) (ht : t ∈ Set.Ico 0 T) :
      ‖(st_net εs).val t‖ ≤ B_val * ε ^ (-3 : ℤ) := by
    dsimp only [st_net]
    rw [regularizedHartreeDeltaTrajectory_val_eq, regVal, hdom_eq t]
    have hu_t_le : ‖u_L2 t‖ ≤ R_a := by
      dsimp only [u_L2, regL2]; rw [hu_mild.norm_eq t]; exact ha_l2_le
    have hCρ_nn : 0 ≤ C_ρ := integral_nonneg fun _ ↦ norm_nonneg _
    have hRa_nn : 0 ≤ R_a := mul_nonneg hCρ_nn (norm_nonneg a)
    have hH_ut : ‖H_ε ⟨u_L2 t, hdom t⟩‖ ≤ (B_dt + Winf * R_a ^ 3) * ε ^ (-3 : ℤ) := by
      have h1 : ‖H_ε ⟨u_L2 t, hdom t⟩ + hartreeNonlinearity w (u_L2 t)‖ ≤
          B_dt * ε ^ (-3 : ℤ) := by
        have hd := hdt_pt t ht
        dsimp only [st_net] at hd
        rwa [regularizedHartreeDeltaTrajectory_dt_eq, regDt, hdom_eq t, norm_smul, norm_neg,
          Complex.norm_I, one_mul] at hd
      have h2 : ‖hartreeNonlinearity w (u_L2 t)‖ ≤ Winf * R_a ^ 3 * ε ^ (-3 : ℤ) :=
        ((norm_hartreeNonlinearity_le hw _).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu_t_le 3)
            ENNReal.toReal_nonneg)).trans
          (le_mul_of_one_le_right (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hRa_nn 3)) hz_13)
      have hsub : H_ε ⟨u_L2 t, hdom t⟩ =
          (H_ε ⟨u_L2 t, hdom t⟩ + hartreeNonlinearity w (u_L2 t)) -
            hartreeNonlinearity w (u_L2 t) := (add_sub_cancel_right _ _).symm
      rw [hsub]
      linarith [_root_.norm_sub_le (H_ε ⟨u_L2 t, hdom t⟩ + hartreeNonlinearity w (u_L2 t))
        (hartreeNonlinearity w (u_L2 t))]
    have hpot_ut : ‖mulBoundedRealCLM W_ε hW_top (u_L2 t)‖ ≤ C_φ * R_a * ε ^ (-3 : ℤ) :=
      (((mulBoundedRealCLM W_ε hW_top).le_opNorm _).trans
        (mul_le_mul hW_le hu_t_le (norm_nonneg _)
          (mul_nonneg (by dsimp [C_φ]; positivity) (zpow_nonneg hε.1.le _)))).trans_eq (by ring)
    have hul2_z : ‖u_L2 t‖ ≤ R_a * ε ^ (-3 : ℤ) :=
      hu_t_le.trans (le_mul_of_one_le_right hRa_nn hz_13)
    calc ‖freeResolventH2CLM 1 one_pos
          (H_ε ⟨u_L2 t, hdom t⟩ - mulBoundedRealCLM W_ε hW_top (u_L2 t) + u_L2 t)‖
        ≤ ‖freeResolventH2CLM 1 one_pos‖ *
          ‖H_ε ⟨u_L2 t, hdom t⟩ - mulBoundedRealCLM W_ε hW_top (u_L2 t) + u_L2 t‖ :=
          (freeResolventH2CLM 1 one_pos).le_opNorm _
      _ ≤ ‖freeResolventH2CLM 1 one_pos‖ *
            ((B_dt + Winf * R_a ^ 3 + C_φ * R_a + R_a) * ε ^ (-3 : ℤ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          linarith [norm_add_le
              (H_ε ⟨u_L2 t, hdom t⟩ - mulBoundedRealCLM W_ε hW_top (u_L2 t)) (u_L2 t),
            _root_.norm_sub_le (H_ε ⟨u_L2 t, hdom t⟩) (mulBoundedRealCLM W_ε hW_top (u_L2 t))]
      _ = B_val * ε ^ (-3 : ℤ) := by dsimp [B_val]; ring
  have hne : (Set.Ico 0 T).Nonempty := Set.nonempty_Ico.mpr hT
  refine max_le (csSup_le (hne.image _) ?_) (csSup_le (hne.image _) ?_)
  · rintro _ ⟨t, ht, rfl⟩
    exact (hval_pt t ht).trans
      (mul_le_mul_of_nonneg_right (le_max_left B_val B_dt) (zpow_nonneg hε.1.le _))
  · rintro _ ⟨t, ht, rfl⟩
    exact (hdt_pt t ht).trans
      (mul_le_mul_of_nonneg_right (le_max_right B_val B_dt) (zpow_nonneg hε.1.le _))

/-- **Direct Existence of Generalised Colombeau Solutions (`\eqref{eq:Hartreeversion}`,
`\eqref{eq:epsCol}`)**: for any `T > 0`, `ρ, φ ∈ 𝓢(ℝ³, ℝ)`, `c ∈ ℝ`, `w ∈ L^∞(ℝ³, ℝ)`, and
`a ∈ L²(ℝ³)`, the regularized trajectory net `regularizedHartreeDeltaTrajectory` is moderate with
growth order `O(ε⁻³)` in `\mathcal{E}_{C^1, H^2}([0, T) × ℝ³)` and defines a generalised Colombeau
solution `U_Col ∈ \mathcal{G}_{C^1, H^2}([0, T) × ℝ³)` with `n_ε = 0`, `M_ε = 0`, and
`h2ToL2 ((u_ε).val t) = mildHartreeSolution (-\Delta + c φ_ε) ... (mollifyL2 ρ ε a) t`. -/
theorem exists_colombeauHartreeDeltaSolution {T : ℝ} (hT : 0 < T) (ρ φ : 𝓢(R3, ℝ)) (c : ℝ)
    {w : R3 → ℝ} (hw : MemLp w ∞ MeasureTheory.volume) (a : L2R3) :
    ∃ (u_rep : moderateSpacetimeSubmodule T hT),
      IsColombeauHartreeDeltaSolution hT ρ φ c w a (Submodule.Quotient.mk u_rep) ∧
      ∀ (ε : Set.Ioc (0 : ℝ) 1) (t : ℝ),
        h2ToL2 ((u_rep.1 ε).val t) =
          mildHartreeSolution
            (schrodingerFormOp (fun x ↦ c * mollifierNet φ ε.1 x)
              (memRollnikPlusLInfty_of_memLp_top (memLp_top_scaled_mollifier φ c ε.2.1)))
            (isSelfAdjoint_schrodingerFormOp
              (memRollnikPlusLInfty_of_memLp_top (memLp_top_scaled_mollifier φ c ε.2.1)))
            w hw (mollifyL2 ρ ε.1 a) t := by
  let u_rep : moderateSpacetimeSubmodule T hT :=
    ⟨regularizedHartreeDeltaTrajectory T ρ φ c hw a,
      regularizedHartreeDeltaTrajectory_mem_moderate hT ρ φ c hw a⟩
  have hl2_eq : ∀ (ε : Set.Ioc (0 : ℝ) 1) (t : ℝ),
      h2ToL2 ((u_rep.1 ε).val t) =
        mildHartreeSolution
          (schrodingerFormOp (fun x ↦ c * mollifierNet φ ε.1 x)
            (memRollnikPlusLInfty_of_memLp_top (memLp_top_scaled_mollifier φ c ε.2.1)))
          (isSelfAdjoint_schrodingerFormOp
            (memRollnikPlusLInfty_of_memLp_top (memLp_top_scaled_mollifier φ c ε.2.1)))
          w hw (mollifyL2 ρ ε.1 a) t := fun ε t ↦ by
    dsimp only [u_rep]
    rw [regularizedHartreeDeltaTrajectory_val_eq, h2ToL2_regVal]
    dsimp only [regL2, regOp]
    rw [h2ToL2_mollifyInitH2 ρ a ε.2.1]
  refine ⟨u_rep, ⟨u_rep, 0, fun _ _ ↦ 0, rfl, ?_, fun ε ↦ ⟨?_, fun t _ ↦ ?_⟩⟩, hl2_eq⟩
  · refine ⟨fun _ ↦ ⟨continuousOn_const, ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩⟩,
      fun _ ↦ ⟨0, Eventually.of_forall fun _ _ ↦ ?_⟩⟩
    have hne : (Set.Ico 0 T).Nonempty := Set.nonempty_Ico.mpr hT
    refine csSup_le (hne.image _) ?_; rintro _ ⟨_, _, rfl⟩; simp
  · apply h2ToL2_injective
    rw [Submodule.coe_zero, Pi.zero_apply, add_zero, hl2_eq ε 0,
      (isMildHartreeSolution_mildHartreeSolution _ _ hw _).apply_zero,
      h2ToL2_mollifyInitH2 ρ a ε.2.1]
  · have hW_top := memLp_top_scaled_mollifier φ c ε.2.1
    have hW_rp := memRollnikPlusLInfty_of_memLp_top hW_top
    have hl2_t : h2ToL2 ((u_rep.1 ε).val t) = regL2 ρ φ c hw a ε t := by
      dsimp only [u_rep]
      exact h2ToL2_regVal ρ φ c hw a ε t
    have hH_app := schrodingerFormOp_apply_of_memLp_top hW_top hW_rp ((u_rep.1 ε).val t)
    have hu_dom : h2ToL2 ((u_rep.1 ε).val t) ∈ (regOp φ c ε).domain :=
      hl2_t.symm ▸ regL2_mem_domain ρ φ c hw a ε t
    have hsub_eq : (⟨h2ToL2 ((u_rep.1 ε).val t), hu_dom⟩ : (regOp φ c ε).domain) =
        ⟨regL2 ρ φ c hw a ε t, regL2_mem_domain ρ φ c hw a ε t⟩ :=
      Subtype.ext hl2_t
    rw [hsub_eq] at hH_app
    dsimp only [u_rep]
    rw [regularizedHartreeDeltaTrajectory_dt_eq, regDt, smul_smul, mul_neg, Complex.I_mul_I,
      neg_neg, one_smul]
    change regOp φ c ε ⟨regL2 ρ φ c hw a ε t, regL2_mem_domain ρ φ c hw a ε t⟩ +
      hartreeNonlinearity w (regL2 ρ φ c hw a ε t) -
      (freeNegLaplacian (h2EquivDomain ((u_rep.1 ε).val t)) +
        mulBoundedRealCLM (fun x ↦ c * mollifierNet φ ε.1 x) hW_top
          (h2ToL2 ((u_rep.1 ε).val t)) +
        hartreeNonlinearity w (h2ToL2 ((u_rep.1 ε).val t))) = 0
    rw [hH_app, hl2_t, sub_self]

private theorem hasDerivWithinAt_norm_sq_l2 {g g' : ℝ → L2R3} {s : Set ℝ} {t : ℝ}
    (hg : HasDerivWithinAt g (g' t) s t) :
    HasDerivWithinAt (fun r ↦ ‖g r‖ ^ 2) (2 * (⟪g t, g' t⟫_ℂ).re) s t := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hg ⊢
  let F (r : ℝ) : ℝ := 2 * (⟪g t, slope g t r⟫_ℂ).re + (r - t) * ‖slope g t r‖ ^ 2
  have hcont_re : Continuous (fun y : L2R3 ↦ 2 * (⟪g t, y⟫_ℂ).re) :=
    continuous_const.mul (Complex.continuous_re.comp (innerSL ℂ (g t)).continuous)
  have h1 : Tendsto (fun r : ℝ ↦ 2 * (⟪g t, slope g t r⟫_ℂ).re) (𝓝[s \ {t}] t)
      (𝓝 (2 * (⟪g t, g' t⟫_ℂ).re)) := (hcont_re.tendsto (g' t)).comp hg
  have hsub0 : Tendsto (fun r : ℝ ↦ r - t) (𝓝[s \ {t}] t) (𝓝 0) := by
    have h : Tendsto (fun r : ℝ ↦ r - t) (𝓝 t) (𝓝 (t - t)) :=
      (continuous_id.sub (continuous_const (y := t))).tendsto t
    rw [sub_self] at h; exact h.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun r : ℝ ↦ (r - t) * ‖slope g t r‖ ^ 2) (𝓝[s \ {t}] t) (𝓝 0) := by
    simpa using hsub0.mul (hg.norm.pow 2)
  refine (by simpa using h1.add h2 : Tendsto F _ _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hne : r - t ≠ 0 := sub_ne_zero.mpr hr.2
  dsimp only [F]; rw [slope_def_field, slope_def_module]
  have hnsq : ‖g r‖ ^ 2 - ‖g t‖ ^ 2 = 2 * (⟪g t, g r - g t⟫_ℂ).re + ‖g r - g t‖ ^ 2 := by
    have hadd := norm_add_sq (𝕜 := ℂ) (g t) (g r - g t)
    rw [add_sub_cancel, RCLike.re_to_complex] at hadd; linarith
  have hsm_re : (⟪g t, (r - t)⁻¹ • (g r - g t)⟫_ℂ).re = (r - t)⁻¹ * (⟪g t, g r - g t⟫_ℂ).re := by
    have hr_sm : (r - t)⁻¹ • (g r - g t) = (((r - t)⁻¹ : ℝ) : ℂ) • (g r - g t) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_smul (r - t)⁻¹ (g r - g t),
        Lp.coeFn_smul (((r - t)⁻¹ : ℝ) : ℂ) (g r - g t)] with x h1 h2
      rw [h1, h2, Pi.smul_apply, Pi.smul_apply, Algebra.smul_def, smul_eq_mul]; rfl
    rw [hr_sm, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  rw [hnsq, hsm_re, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [hne]

private theorem norm_sq_le_of_deriv_le_on_Ico {T : ℝ} {g g' : ℝ → L2R3}
    (hg_cont : ContinuousOn g (Set.Ico 0 T))
    (hg_deriv : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt g (g' t) (Set.Ico 0 T) t)
    {K B : ℝ} (hK : 1 ≤ K) (hB : 0 ≤ B)
    (h_ineq : ∀ t ∈ Set.Ico 0 T, 2 * (⟪g t, g' t⟫_ℂ).re ≤ K * ‖g t‖ ^ 2 + B) :
    ∀ t ∈ Set.Ico 0 T, ‖g t‖ ^ 2 ≤ (‖g 0‖ ^ 2 + B) * Real.exp (K * T) := by
  intro t₁ ht₁
  have hT : 0 < T := ht₁.1.trans_lt ht₁.2
  have hK_pos : 0 < K := by linarith
  rcases ht₁.1.eq_or_lt with rfl | ht₁_pos
  · calc ‖g 0‖ ^ 2 ≤ ‖g 0‖ ^ 2 + B := by linarith
      _ ≤ (‖g 0‖ ^ 2 + B) * Real.exp (K * T) :=
          le_mul_of_one_le_right (add_nonneg (sq_nonneg _) hB)
            (Real.one_le_exp (by positivity))
  · have hsub_Ico : Set.Icc 0 t₁ ⊆ Set.Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht₁.2⟩
    have hf_cont : ContinuousOn (fun s ↦ ‖g s‖ ^ 2) (Set.Icc 0 t₁) :=
      ((hg_cont.mono hsub_Ico).norm).pow 2
    have hliminf : ∀ s ∈ Set.Ico 0 t₁, ∀ r : ℝ, 2 * (⟪g s, g' s⟫_ℂ).re < r →
        ∃ᶠ z in 𝓝[>] s, (z - s)⁻¹ * (‖g z‖ ^ 2 - ‖g s‖ ^ 2) < r := by
      intro s hs r hr
      have hs_T : s ∈ Set.Ico 0 T := ⟨hs.1, hs.2.trans ht₁.2⟩
      have hsub_ioo : Set.Ioo s T ⊆ Set.Ico 0 T := fun z hz ↦ ⟨hs.1.trans hz.1.le, hz.2⟩
      have hd_ioi : HasDerivWithinAt (fun z ↦ ‖g z‖ ^ 2) (2 * (⟪g s, g' s⟫_ℂ).re)
          (Set.Ioi s) s :=
        ((hasDerivWithinAt_norm_sq_l2 (hg_deriv s hs_T)).mono hsub_ioo).mono_of_mem_nhdsWithin
          (Ioo_mem_nhdsGT hs_T.2)
      have hdiff : Set.Ioi s \ {s} = Set.Ioi s := Set.ext fun z ↦ by
        simp only [Set.mem_sdiff, mem_Ioi, mem_singleton_iff, and_iff_left_iff_imp]
        exact fun hz ↦ hz.ne'
      have htend0 : Tendsto (slope (fun z ↦ ‖g z‖ ^ 2) s) (𝓝[>] s)
          (𝓝 (2 * (⟪g s, g' s⟫_ℂ).re)) := by
        have h := hasDerivWithinAt_iff_tendsto_slope.mp hd_ioi
        rwa [hdiff] at h
      have htend : Tendsto (fun z ↦ (z - s)⁻¹ * (‖g z‖ ^ 2 - ‖g s‖ ^ 2)) (𝓝[>] s)
          (𝓝 (2 * (⟪g s, g' s⟫_ℂ).re)) :=
        htend0.congr fun z ↦ by rw [slope_def_field]; ring
      exact (htend.eventually (gt_mem_nhds hr)).frequently
    have hgr := le_gronwallBound_of_liminf_deriv_right_le hf_cont hliminf le_rfl
      (fun s hs ↦ h_ineq s ⟨hs.1, hs.2.trans ht₁.2⟩) t₁ ⟨ht₁_pos.le, le_rfl⟩
    rw [sub_zero, gronwallBound_of_K_ne_0 hK_pos.ne'] at hgr
    dsimp only at hgr
    have hBK_nn : 0 ≤ B / K := div_nonneg hB hK_pos.le
    have hdiv_le : B / K ≤ B := div_le_self hB hK
    have hexp_le : Real.exp (K * t₁) ≤ Real.exp (K * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht₁.2.le hK_pos.le)
    calc ‖g t₁‖ ^ 2 ≤ ‖g 0‖ ^ 2 * Real.exp (K * t₁) + B / K * (Real.exp (K * t₁) - 1) := hgr
      _ ≤ ‖g 0‖ ^ 2 * Real.exp (K * t₁) + B / K * Real.exp (K * t₁) := by linarith
      _ ≤ (‖g 0‖ ^ 2 + B) * Real.exp (K * t₁) := by
          nlinarith [Real.exp_pos (K * t₁)]
      _ ≤ (‖g 0‖ ^ 2 + B) * Real.exp (K * T) :=
          mul_le_mul_of_nonneg_left hexp_le (add_nonneg (sq_nonneg _) hB)

private theorem im_inner_freeNegLaplacian_self (f : H2R3) :
    (⟪h2ToL2 f, freeNegLaplacian (h2EquivDomain f)⟫_ℂ).im = 0 := by
  have hfa : freeNegLaplacian.IsFormalAdjoint freeNegLaplacian := by
    have h := LinearPMap.adjoint_isFormalAdjoint isSelfAdjoint_freeNegLaplacian.dense_domain
    rwa [LinearPMap.isSelfAdjoint_def.mp isSelfAdjoint_freeNegLaplacian] at h
  have hsym := hfa (h2EquivDomain f) (h2EquivDomain f)
  rw [coe_h2EquivDomain] at hsym
  have hconj : conj ⟪h2ToL2 f, freeNegLaplacian (h2EquivDomain f)⟫_ℂ =
      ⟪h2ToL2 f, freeNegLaplacian (h2EquivDomain f)⟫_ℂ := by
    rw [inner_conj_symm, hsym]
  have him := congrArg Complex.im hconj
  rw [Complex.conj_im] at him; linarith

private theorem pde_dt_eq_neg_I_smul {T : ℝ} {φ : 𝓢(R3, ℝ)} {c : ℝ} {w : R3 → ℝ}
    {u_r : SpacetimeC1H2 T} {M_r : ℝ → L2R3} (ε : Set.Ioc (0 : ℝ) 1) {t : ℝ}
    (hid : Complex.I • u_r.dt t -
      (freeNegLaplacian (h2EquivDomain (u_r.val t)) +
        mulBoundedRealCLM (fun x ↦ c * mollifierNet φ ε.1 x)
          (memLp_top_scaled_mollifier φ c ε.2.1) (h2ToL2 (u_r.val t)) +
        hartreeNonlinearity w (h2ToL2 (u_r.val t))) = M_r t) :
    u_r.dt t = -Complex.I •
      (freeNegLaplacian (h2EquivDomain (u_r.val t)) +
        mulBoundedRealCLM (fun x ↦ c * mollifierNet φ ε.1 x)
          (memLp_top_scaled_mollifier φ c ε.2.1) (h2ToL2 (u_r.val t)) +
        hartreeNonlinearity w (h2ToL2 (u_r.val t)) + M_r t) := by
  have h1 : Complex.I • u_r.dt t =
      freeNegLaplacian (h2EquivDomain (u_r.val t)) +
        mulBoundedRealCLM (fun x ↦ c * mollifierNet φ ε.1 x)
          (memLp_top_scaled_mollifier φ c ε.2.1) (h2ToL2 (u_r.val t)) +
        hartreeNonlinearity w (h2ToL2 (u_r.val t)) + M_r t := sub_eq_iff_eq_add'.mp hid
  have h2 := congrArg (-Complex.I • ·) h1
  simpa only [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] using h2

private theorem re_inner_neg_I_smul (x y : L2R3) : (⟪x, -Complex.I • y⟫_ℂ).re = (⟪x, y⟫_ℂ).im := by
  rw [inner_smul_right]; simp [Complex.mul_re]

private theorem colombeau_rep_energy_bound {T : ℝ} {hT : 0 < T} {ρ φ : 𝓢(R3, ℝ)} {c : ℝ}
    {w : R3 → ℝ} {a : L2R3} (u_r : moderateSpacetimeSubmodule T hT) (n_r : negligibleH2Submodule)
    (M_r : Set.Ioc (0 : ℝ) 1 → ℝ → L2R3) (hM_r : IsNegligibleL2DefectNet T M_r)
    (heq_r : ∀ ε : Set.Ioc (0 : ℝ) 1, (u_r.1 ε).val 0 = mollifyInitH2 ρ a ε.1 + n_r.1 ε ∧
      ∀ t ∈ Set.Ico 0 T, Complex.I • (u_r.1 ε).dt t -
        (freeNegLaplacian (h2EquivDomain ((u_r.1 ε).val t)) +
          mulBoundedRealCLM (fun x ↦ c * mollifierNet φ ε.1 x)
            (memLp_top_scaled_mollifier φ c ε.2.1) (h2ToL2 ((u_r.1 ε).val t)) +
          hartreeNonlinearity w (h2ToL2 ((u_r.1 ε).val t))) = M_r ε t) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ hε : ε ∈ Set.Ioc 0 1,
      ∀ t ∈ Set.Ico 0 T, ‖h2ToL2 ((u_r.1 ⟨ε, hε⟩).val t)‖ ≤ R := by
  obtain ⟨C_n, hCn⟩ := n_r.2 0
  obtain ⟨C_M, hCM⟩ := hM_r.2 0
  set R₀ : ℝ := (∫ y : R3, ‖ρ y‖) * ‖a‖ + ‖h2ToL2‖ * max C_n 0
  set B₀ : ℝ := max C_M 0 ^ 2
  set R : ℝ := Real.sqrt ((R₀ ^ 2 + B₀) * Real.exp (1 * T))
  refine ⟨R, Real.sqrt_nonneg _, ?_⟩
  filter_upwards [hCn, hCM] with ε hnε hMε hε t ht
  have hg_sq := norm_sq_le_of_deriv_le_on_Ico (g := fun s ↦ h2ToL2 ((u_r.1 ⟨ε, hε⟩).val s))
    (h2ToL2.continuous.comp_continuousOn (u_r.1 ⟨ε, hε⟩).continuousOn_val)
    (u_r.1 ⟨ε, hε⟩).hasDerivWithinAt_Ico le_rfl (sq_nonneg (max C_M 0))
    (fun s hs ↦ by
      rw [pde_dt_eq_neg_I_smul ⟨ε, hε⟩ ((heq_r ⟨ε, hε⟩).2 s hs), re_inner_neg_I_smul]
      simp only [inner_add_right, Complex.add_im, im_inner_freeNegLaplacian_self,
        im_inner_mulBoundedRealCLM_self, im_inner_hartreeNonlinearity_eq_zero, zero_add]
      have hM_s : ‖M_r ⟨ε, hε⟩ s‖ ≤ max C_M 0 := by
        have h1 := (le_csSup (hM_r.1 ⟨ε, hε⟩).2 ⟨s, hs, rfl⟩).trans (hMε hε)
        rw [pow_zero, mul_one] at h1
        exact h1.trans (le_max_left C_M 0)
      have hcs : (⟪h2ToL2 ((u_r.1 ⟨ε, hε⟩).val s), M_r ⟨ε, hε⟩ s⟫_ℂ).im ≤
          ‖h2ToL2 ((u_r.1 ⟨ε, hε⟩).val s)‖ * max C_M 0 :=
        ((Complex.im_le_norm _).trans (norm_inner_le_norm _ _)).trans
          (mul_le_mul_of_nonneg_left hM_s (norm_nonneg _))
      nlinarith [sq_nonneg (‖h2ToL2 ((u_r.1 ⟨ε, hε⟩).val s)‖ - max C_M 0)])
    t ht
  have hg0 : ‖h2ToL2 ((u_r.1 ⟨ε, hε⟩).val 0)‖ ≤ R₀ := by
    rw [(heq_r ⟨ε, hε⟩).1, map_add, h2ToL2_mollifyInitH2 ρ a hε.1]
    have ha_le : ‖mollifyL2 ρ ε a‖ ≤ (∫ y : R3, ‖ρ y‖) * ‖a‖ :=
      ((mollifyL2 ρ ε).le_opNorm a).trans
        (mul_le_mul_of_nonneg_right (norm_mollifyL2_le ρ hε.1) (norm_nonneg a))
    have hn_le : ‖h2ToL2 (n_r.1 ⟨ε, hε⟩)‖ ≤ ‖h2ToL2‖ * max C_n 0 := by
      have h0 := hnε hε
      rw [pow_zero, mul_one] at h0
      have h1 : ‖n_r.1 ⟨ε, hε⟩‖ ≤ max C_n 0 := h0.trans (le_max_left C_n 0)
      exact (h2ToL2.le_opNorm _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg h2ToL2))
    exact (norm_add_le _ _).trans (add_le_add ha_le hn_le)
  have hsq_R : ‖h2ToL2 ((u_r.1 ⟨ε, hε⟩).val t)‖ ^ 2 ≤ R ^ 2 := by
    rw [Real.sq_sqrt (mul_nonneg (add_nonneg (sq_nonneg R₀) (sq_nonneg _)) (Real.exp_pos _).le)]
    exact hg_sq.trans (mul_le_mul_of_nonneg_right
      (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hg0 2) le_rfl) (Real.exp_pos _).le)
  exact (abs_le_of_sq_le_sq' hsq_R (Real.sqrt_nonneg _)).2

/-- **Direct Colombeau Uniqueness (Eq. `(A.11)`, `main.tex`, lines 1277–1279)**: for any two
generalised Colombeau solutions
`U₁, U₂ ∈ \mathcal{G}_{C^1, H^2}([0, T) × ℝ³)` to `\eqref{linear_eq}` with `w ∈ L^∞(ℝ³, ℝ)` and
any representatives `u₁, u₂` of `U₁, U₂`, one has
`\sup_{t ∈ [0, T)} ‖u_{1,ε}(t) - u_{2,ε}(t)‖_{L²} = O(ε^M)` for every `M ∈ ℕ`. -/
theorem colombeauHartreeDeltaSolution_unique {T : ℝ} (hT : 0 < T) {ρ φ : 𝓢(R3, ℝ)}
    {c : ℝ} {w : R3 → ℝ} (hw : MemLp w ∞ MeasureTheory.volume)
    {a : L2R3} {U₁ U₂ : ColombeauSpacetimeSpace T hT}
    (hsol₁ : IsColombeauHartreeDeltaSolution hT ρ φ c w a U₁)
    (hsol₂ : IsColombeauHartreeDeltaSolution hT ρ φ c w a U₂)
    (u₁ u₂ : moderateSpacetimeSubmodule T hT)
    (hu₁ : Submodule.Quotient.mk u₁ = U₁) (hu₂ : Submodule.Quotient.mk u₂ = U₂) (M : ℕ) :
    ∃ C : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ hε : ε ∈ Set.Ioc 0 1,
      sSup ((fun t : ℝ ↦ ‖h2ToL2 ((u₁.1 ⟨ε, hε⟩).val t) - h2ToL2 ((u₂.1 ⟨ε, hε⟩).val t)‖) ''
        Set.Ico 0 T) ≤ C * ε ^ M := by
  obtain ⟨n₁, M₁, hM₁, heq₁⟩ := hsol₁.forall_rep hw u₁ hu₁
  obtain ⟨n₂, M₂, hM₂, heq₂⟩ := hsol₂.forall_rep hw u₂ hu₂
  obtain ⟨R₁, hR₁_nn, hR₁_ev⟩ := colombeau_rep_energy_bound u₁ n₁ M₁ hM₁ heq₁
  obtain ⟨R₂, _, hR₂_ev⟩ := colombeau_rep_energy_bound u₂ n₂ M₂ hM₂ heq₂
  set R : ℝ := max R₁ R₂
  set Winf : ℝ := (eLpNorm w ∞ MeasureTheory.volume).toReal
  set K : ℝ := 6 * Winf * R ^ 2 + 1
  have hK1 : 1 ≤ K := le_add_of_nonneg_left (by dsimp [Winf]; positivity)
  obtain ⟨C_n1, hCn1⟩ := n₁.2 M
  obtain ⟨C_n2, hCn2⟩ := n₂.2 M
  obtain ⟨C_M1, hCM1⟩ := hM₁.2 M
  obtain ⟨C_M2, hCM2⟩ := hM₂.2 M
  set C_init : ℝ := ‖h2ToL2‖ * (max C_n1 0 + max C_n2 0)
  set C_def : ℝ := max C_M1 0 + max C_M2 0
  refine ⟨Real.sqrt ((C_init ^ 2 + C_def ^ 2) * Real.exp (K * T)), ?_⟩
  filter_upwards [hR₁_ev, hR₂_ev, hCn1, hCn2, hCM1, hCM2] with ε hR1 hR2 hn1 hn2 hM1ε hM2ε hε
  have hne : (Set.Ico 0 T).Nonempty := Set.nonempty_Ico.mpr hT
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  let δ_h2 (s : ℝ) : H2R3 := (u₁.1 ⟨ε, hε⟩).val s - (u₂.1 ⟨ε, hε⟩).val s
  let δ_l2 (s : ℝ) : L2R3 := h2ToL2 (δ_h2 s)
  let δ_dt (s : ℝ) : L2R3 := (u₁.1 ⟨ε, hε⟩).dt s - (u₂.1 ⟨ε, hε⟩).dt s
  have hδ_cont : ContinuousOn δ_l2 (Set.Ico 0 T) :=
    h2ToL2.continuous.comp_continuousOn
      ((u₁.1 ⟨ε, hε⟩).continuousOn_val.sub (u₂.1 ⟨ε, hε⟩).continuousOn_val)
  have hδ_deriv : ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt δ_l2 (δ_dt s) (Set.Ico 0 T) s :=
    fun s hs ↦ (u₁.1 ⟨ε, hε⟩ - u₂.1 ⟨ε, hε⟩).hasDerivWithinAt_Ico s hs
  have hδ_sq := norm_sq_le_of_deriv_le_on_Ico hδ_cont hδ_deriv hK1
    (sq_nonneg (C_def * ε ^ M))
    (fun s hs ↦ by
      have hd1 := pde_dt_eq_neg_I_smul ⟨ε, hε⟩ ((heq₁ ⟨ε, hε⟩).2 s hs)
      have hd2 := pde_dt_eq_neg_I_smul ⟨ε, hε⟩ ((heq₂ ⟨ε, hε⟩).2 s hs)
      have hdt_eq : δ_dt s = -Complex.I •
          (freeNegLaplacian (h2EquivDomain (δ_h2 s)) +
            mulBoundedRealCLM (fun x ↦ c * mollifierNet φ ε x)
              (memLp_top_scaled_mollifier φ c hε.1) (δ_l2 s) +
            (hartreeNonlinearity w (h2ToL2 ((u₁.1 ⟨ε, hε⟩).val s)) -
              hartreeNonlinearity w (h2ToL2 ((u₂.1 ⟨ε, hε⟩).val s))) +
            (M₁ ⟨ε, hε⟩ s - M₂ ⟨ε, hε⟩ s)) := by
        dsimp only [δ_dt, δ_h2, δ_l2]; rw [hd1, hd2, ← smul_sub]
        congr 1
        rw [map_sub h2EquivDomain, LinearPMap.map_sub, map_sub h2ToL2,
          map_sub (mulBoundedRealCLM _ _)]; abel
      rw [hdt_eq, re_inner_neg_I_smul]
      simp only [inner_add_right, Complex.add_im,
        show δ_l2 s = h2ToL2 (δ_h2 s) from rfl,
        im_inner_freeNegLaplacian_self, im_inner_mulBoundedRealCLM_self, zero_add]
      have hmax_R : max ‖h2ToL2 ((u₁.1 ⟨ε, hε⟩).val s)‖ ‖h2ToL2 ((u₂.1 ⟨ε, hε⟩).val s)‖ ≤ R :=
        max_le ((hR1 hε s hs).trans (le_max_left R₁ R₂))
          ((hR2 hε s hs).trans (le_max_right R₁ R₂))
      have hnl_s : ‖hartreeNonlinearity w (h2ToL2 ((u₁.1 ⟨ε, hε⟩).val s)) -
          hartreeNonlinearity w (h2ToL2 ((u₂.1 ⟨ε, hε⟩).val s))‖ ≤
          3 * Winf * R ^ 2 * ‖δ_l2 s‖ := by
        have hsub_l2 : h2ToL2 ((u₁.1 ⟨ε, hε⟩).val s) - h2ToL2 ((u₂.1 ⟨ε, hε⟩).val s) = δ_l2 s :=
          (map_sub h2ToL2 _ _).symm
        refine (norm_hartreeNonlinearity_sub_le hw _ _).trans ?_
        rw [hsub_l2]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) hmax_R 2)
            (mul_nonneg (by norm_num) ENNReal.toReal_nonneg))
          (norm_nonneg _)
      have him_nl : 2 * (⟪δ_l2 s, hartreeNonlinearity w (h2ToL2 ((u₁.1 ⟨ε, hε⟩).val s)) -
          hartreeNonlinearity w (h2ToL2 ((u₂.1 ⟨ε, hε⟩).val s))⟫_ℂ).im ≤
          6 * Winf * R ^ 2 * ‖δ_l2 s‖ ^ 2 := by
        have h1 := ((Complex.im_le_norm _).trans (norm_inner_le_norm _ _)).trans
          (mul_le_mul_of_nonneg_left hnl_s (norm_nonneg (δ_l2 s)))
        nlinarith
      have hM_diff_s : ‖M₁ ⟨ε, hε⟩ s - M₂ ⟨ε, hε⟩ s‖ ≤ C_def * ε ^ M := by
        have hm1 : ‖M₁ ⟨ε, hε⟩ s‖ ≤ max C_M1 0 * ε ^ M :=
          ((le_csSup (hM₁.1 ⟨ε, hε⟩).2 ⟨s, hs, rfl⟩).trans (hM1ε hε)).trans
            (mul_le_mul_of_nonneg_right (le_max_left C_M1 0) (pow_nonneg hε.1.le M))
        have hm2 : ‖M₂ ⟨ε, hε⟩ s‖ ≤ max C_M2 0 * ε ^ M :=
          ((le_csSup (hM₂.1 ⟨ε, hε⟩).2 ⟨s, hs, rfl⟩).trans (hM2ε hε)).trans
            (mul_le_mul_of_nonneg_right (le_max_left C_M2 0) (pow_nonneg hε.1.le M))
        exact (_root_.norm_sub_le _ _).trans
          ((add_le_add hm1 hm2).trans_eq (by dsimp [C_def]; ring))
      have him_M : 2 * (⟪δ_l2 s, M₁ ⟨ε, hε⟩ s - M₂ ⟨ε, hε⟩ s⟫_ℂ).im ≤
          ‖δ_l2 s‖ ^ 2 + (C_def * ε ^ M) ^ 2 := by
        have h1 := ((Complex.im_le_norm _).trans (norm_inner_le_norm _ _)).trans
          (mul_le_mul_of_nonneg_left hM_diff_s (norm_nonneg (δ_l2 s)))
        nlinarith [sq_nonneg (‖δ_l2 s‖ - C_def * ε ^ M)]
      dsimp only [K]; linarith)
    t ht
  have hδ0 : ‖δ_l2 0‖ ≤ C_init * ε ^ M := by
    dsimp only [δ_l2, δ_h2]
    rw [(heq₁ ⟨ε, hε⟩).1, (heq₂ ⟨ε, hε⟩).1, add_sub_add_left_eq_sub]
    have hn1_le : ‖n₁.1 ⟨ε, hε⟩‖ ≤ max C_n1 0 * ε ^ M :=
      (hn1 hε).trans (mul_le_mul_of_nonneg_right (le_max_left C_n1 0) (pow_nonneg hε.1.le M))
    have hn2_le : ‖n₂.1 ⟨ε, hε⟩‖ ≤ max C_n2 0 * ε ^ M :=
      (hn2 hε).trans (mul_le_mul_of_nonneg_right (le_max_left C_n2 0) (pow_nonneg hε.1.le M))
    calc ‖h2ToL2 (n₁.1 ⟨ε, hε⟩ - n₂.1 ⟨ε, hε⟩)‖
        ≤ ‖h2ToL2‖ * (‖n₁.1 ⟨ε, hε⟩‖ + ‖n₂.1 ⟨ε, hε⟩‖) :=
          (h2ToL2.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (_root_.norm_sub_le _ _) (norm_nonneg h2ToL2))
      _ ≤ ‖h2ToL2‖ * (max C_n1 0 * ε ^ M + max C_n2 0 * ε ^ M) :=
          mul_le_mul_of_nonneg_left (add_le_add hn1_le hn2_le) (norm_nonneg h2ToL2)
      _ = C_init * ε ^ M := by dsimp [C_init]; ring
  have hsq_tot : ‖h2ToL2 ((u₁.1 ⟨ε, hε⟩).val t) - h2ToL2 ((u₂.1 ⟨ε, hε⟩).val t)‖ ^ 2 ≤
      (Real.sqrt ((C_init ^ 2 + C_def ^ 2) * Real.exp (K * T)) * ε ^ M) ^ 2 := by
    rw [← map_sub h2ToL2, mul_pow,
      Real.sq_sqrt (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Real.exp_pos _).le)]
    calc ‖δ_l2 t‖ ^ 2
        ≤ ((C_init * ε ^ M) ^ 2 + (C_def * ε ^ M) ^ 2) * Real.exp (K * T) :=
          hδ_sq.trans (mul_le_mul_of_nonneg_right
            (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hδ0 2) le_rfl) (Real.exp_pos _).le)
      _ = (C_init ^ 2 + C_def ^ 2) * Real.exp (K * T) * (ε ^ M) ^ 2 := by ring
  exact (abs_le_of_sq_le_sq' hsq_tot
    (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hε.1.le M))).2

/-! ### Classical `H²` Solutions, Association, Compatibility, Theorem 2.4 & Remark 2.5 -/

/-- **Classical `H²(ℝ³)` Global Well-Posedness (`\eqref{eq:HartreeversionCL}`, `main.tex`,
lines 1298–1304)**: for every `a₀ ∈ H²(ℝ³)` and `w ∈ L^∞(ℝ³, ℝ)`, there exists a unique continuous
curve `u_cl : ℝ → H²(ℝ³)` whose `L²`-projection solves the free Hartree equation, and it satisfies
`u_cl(0) = a₀` and the strong PDE `i ∂_t u_cl = -\Delta u_cl + (w * |u_cl|²) u_cl` on `ℝ`. -/
theorem existsUnique_classicalH2FreeHartree {w : R3 → ℝ} (hw : MemLp w ∞ MeasureTheory.volume)
    (a₀ : H2R3) :
    ∃! u_cl : ℝ → H2R3,
      Continuous u_cl ∧
      IsMildHartreeSolution freeNegLaplacian isSelfAdjoint_freeNegLaplacian w (h2ToL2 a₀)
        (fun t ↦ h2ToL2 (u_cl t)) ∧
      u_cl 0 = a₀ ∧
      ∀ t : ℝ, HasDerivAt (fun s ↦ h2ToL2 (u_cl s))
        (-Complex.I • (freeNegLaplacian (h2EquivDomain (u_cl t)) +
          hartreeNonlinearity w (h2ToL2 (u_cl t)))) t := by
  obtain ⟨u, hu, huniq⟩ := existsUnique_mildHartreeSolution freeNegLaplacian
    isSelfAdjoint_freeNegLaplacian hw (h2ToL2 a₀)
  obtain ⟨hdom, hH_cont, hderiv, _⟩ := hu.domain_persistence hw
    (h2ToL2_mem_freeNegLaplacian_domain a₀)
  let u_cl (t : ℝ) : H2R3 := freeResolventH2CLM 1 one_pos (freeNegLaplacian ⟨u t, hdom t⟩ + u t)
  have hu_cl_l2 (t : ℝ) : h2ToL2 (u_cl t) = u t := by
    set g_t := h2EquivDomain.symm ⟨u t, hdom t⟩
    have hg_l2 : h2ToL2 g_t = u t := by rw [← coe_h2EquivDomain, h2EquivDomain.apply_symm_apply]
    have hsub : h2EquivDomain g_t = ⟨u t, hdom t⟩ := h2EquivDomain.apply_symm_apply _
    have harg : freeNegLaplacian ⟨u t, hdom t⟩ + u t = freeShiftedLaplacianCLE 1 one_pos g_t := by
      rw [freeShiftedLaplacianCLE_apply one_pos, hsub, Complex.ofReal_one, one_smul, hg_l2]
    dsimp only [u_cl]
    rw [harg, ← freeShiftedLaplacianCLE_symm_apply one_pos,
      (freeShiftedLaplacianCLE 1 one_pos).symm_apply_apply, hg_l2]
  have hu_cl_eq_equiv (t : ℝ) : h2EquivDomain (u_cl t) = ⟨u t, hdom t⟩ :=
    Subtype.ext ((coe_h2EquivDomain (u_cl t)).trans (hu_cl_l2 t))
  have hu_cl_fn : (fun t ↦ h2ToL2 (u_cl t)) = u := funext hu_cl_l2
  refine ⟨u_cl, ⟨(freeResolventH2CLM 1 one_pos).continuous.comp (hH_cont.add hu.1),
    hu_cl_fn.symm ▸ hu,
    h2ToL2_injective ((hu_cl_l2 0).trans hu.apply_zero),
    fun t ↦ by
      have hd := hderiv t
      rw [← hu_cl_eq_equiv t, ← hu_cl_l2 t] at hd
      exact hu_cl_fn.symm ▸ hd⟩, ?_⟩
  intro v_cl hv_cl
  refine funext fun t ↦ h2ToL2_injective ?_
  rw [hu_cl_l2 t]
  exact congrFun (huniq (fun s ↦ h2ToL2 (v_cl s)) hv_cl.2.1) t

/-- **Colombeau Association (`u ≈ v`, `main.tex`, line 1311)**: `U ∈ \mathcal{G}_{C^1, H^2}` is
associated with `v : ℝ → L²(ℝ³)` in `\mathcal{D}'(ℝ³)` if there is a representative `(u_ε)` of `U`
such that `∫ u_ε(t, x) ψ(x) dx → ∫ v(t, x) ψ(x) dx` as `ε ↓ 0` for all `t ∈ [0, T)` and
`ψ ∈ \mathcal{D}(ℝ³)`. -/
def IsColombeauAssociated {T : ℝ} (hT : 0 < T) (U : ColombeauSpacetimeSpace T hT)
    (v : ℝ → L2R3) : Prop :=
  ∃ u_rep : moderateSpacetimeSubmodule T hT,
    Submodule.Quotient.mk u_rep = U ∧
    ∀ t ∈ Set.Ico 0 T, ∀ ψ : 𝓓((⊤ : TopologicalSpace.Opens R3), ℂ),
      Tendsto (fun ε : Set.Ioc (0 : ℝ) 1 ↦ ∫ x : R3, h2ToL2 ((u_rep.1 ε).val t) x * ψ x)
        (Filter.comap Subtype.val (𝓝[>] 0))
        (𝓝 (∫ x : R3, (v t : R3 → ℂ) x * ψ x))

/-- **Colombeau Compatibility (`\eqref{eq:compatibility}`, `main.tex`, line 1323)**:
`‖u_{cl} - u_ε‖_{L^∞([0, T), L²(ℝ³))} < ∞` for all `ε ∈ (0, 1]` and
`\lim_{ε ↓ 0} \sup_{t ∈ [0, T)} ‖u_{cl}(t) - u_ε(t)‖_{L²(ℝ³)} = 0`. -/
def IsColombeauCompatible {T : ℝ} (hT : 0 < T) (U : ColombeauSpacetimeSpace T hT)
    (u_cl : ℝ → L2R3) : Prop :=
  ∃ u_rep : moderateSpacetimeSubmodule T hT,
    Submodule.Quotient.mk u_rep = U ∧
    (∀ ε : Set.Ioc (0 : ℝ) 1,
      BddAbove ((fun t : ℝ ↦ ‖u_cl t - h2ToL2 ((u_rep.1 ε).val t)‖) '' Set.Ico 0 T)) ∧
    Tendsto (fun ε : Set.Ioc (0 : ℝ) 1 ↦
      sSup ((fun t : ℝ ↦ ‖u_cl t - h2ToL2 ((u_rep.1 ε).val t)‖) '' Set.Ico 0 T))
      (Filter.comap Subtype.val (𝓝[>] 0)) (𝓝 0)

/-- Any curve `u_cl` compatible with a Colombeau spacetime element `U` is uniformly bounded in
`L²(ℝ³)` on `[0, T)`. -/
theorem IsColombeauCompatible.bddAbove_norm {T : ℝ} {hT : 0 < T}
    {U : ColombeauSpacetimeSpace T hT} {u_cl : ℝ → L2R3}
    (hcomp : IsColombeauCompatible hT U u_cl) :
    BddAbove ((fun t : ℝ ↦ ‖u_cl t‖) '' Set.Ico 0 T) := by
  obtain ⟨u_rep, _, hbdd, _⟩ := hcomp
  let ε₁ : Set.Ioc (0 : ℝ) 1 := ⟨1, zero_lt_one, le_rfl⟩
  obtain ⟨M_d, hMd⟩ := hbdd ε₁
  obtain ⟨M_u, hMu⟩ := (u_rep.1 ε₁).bddAbove_val
  refine ⟨M_d + ‖h2ToL2‖ * max M_u 0, ?_⟩
  rintro _ ⟨t, ht, rfl⟩; dsimp only
  have hsplit : u_cl t = (u_cl t - h2ToL2 ((u_rep.1 ε₁).val t)) + h2ToL2 ((u_rep.1 ε₁).val t) := by
    abel
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add (hMd ⟨t, ht, rfl⟩)
    ((h2ToL2.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((hMu ⟨t, ht, rfl⟩).trans (le_max_left M_u 0)) (norm_nonneg h2ToL2))))

/-- No Colombeau spacetime element is compatible with a curve `u_cl` whose `L²`-norm is unbounded
on `[0, T)`. -/
theorem not_isColombeauCompatible_of_not_bddAbove {T : ℝ} {hT : 0 < T}
    (U : ColombeauSpacetimeSpace T hT) {u_cl : ℝ → L2R3}
    (hunb : ¬ BddAbove ((fun t : ℝ ↦ ‖u_cl t‖) '' Set.Ico 0 T)) :
    ¬ IsColombeauCompatible hT U u_cl :=
  fun hcomp ↦ hunb hcomp.bddAbove_norm

/-- **Representative Independence of Compatibility (`main.tex`, line 1326)**: if `U` is compatible
with `u_cl`, then *every* representative `v_rep` of `U` in `\mathcal{E}_{C^1, H^2}` satisfies
`‖u_{cl} - v_ε‖_{L^∞([0, T), L²)} < ∞` for all `ε ∈ (0, 1]` and
`\lim_{ε ↓ 0} \sup_{t ∈ [0, T)} ‖u_{cl}(t) - v_ε(t)‖_{L²} = 0`. -/
theorem IsColombeauCompatible.forall_rep {T : ℝ} {hT : 0 < T}
    {U : ColombeauSpacetimeSpace T hT} {u_cl : ℝ → L2R3}
    (hcomp : IsColombeauCompatible hT U u_cl)
    (v_rep : moderateSpacetimeSubmodule T hT) (hv : Submodule.Quotient.mk v_rep = U) :
    (∀ ε : Set.Ioc (0 : ℝ) 1,
      BddAbove ((fun t : ℝ ↦ ‖u_cl t - h2ToL2 ((v_rep.1 ε).val t)‖) '' Set.Ico 0 T)) ∧
    Tendsto (fun ε : Set.Ioc (0 : ℝ) 1 ↦
      sSup ((fun t : ℝ ↦ ‖u_cl t - h2ToL2 ((v_rep.1 ε).val t)‖) '' Set.Ico 0 T))
      (Filter.comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
  have hbdd_cl := hcomp.bddAbove_norm
  obtain ⟨u_rep, hu, hbu_all, hlim_u⟩ := hcomp
  have hbv_all (ε : Set.Ioc (0 : ℝ) 1) :
      BddAbove ((fun t : ℝ ↦ ‖u_cl t - h2ToL2 ((v_rep.1 ε).val t)‖) '' Set.Ico 0 T) := by
    obtain ⟨M_c, hMc⟩ := hbdd_cl
    obtain ⟨M_v, hMv⟩ := (v_rep.1 ε).bddAbove_val
    refine ⟨M_c + ‖h2ToL2‖ * max M_v 0, ?_⟩; rintro _ ⟨t, ht, rfl⟩
    exact (_root_.norm_sub_le _ _).trans (add_le_add (hMc ⟨t, ht, rfl⟩)
      ((h2ToL2.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((hMv ⟨t, ht, rfl⟩).trans (le_max_left M_v 0)) (norm_nonneg h2ToL2))))
  refine ⟨hbv_all, ?_⟩
  have hneg : v_rep.1 - u_rep.1 ∈ negligibleSpacetimeSubmodule T hT := by
    have h0 : Submodule.Quotient.mk (v_rep - u_rep) = (0 : ColombeauSpacetimeSpace T hT) := by
      rw [Submodule.Quotient.mk_sub, hv, hu, sub_self]
    rwa [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h0
  obtain ⟨C, hC⟩ := hneg 1
  have hlim_d : Tendsto (fun ε : Set.Ioc (0 : ℝ) 1 ↦ ‖h2ToL2‖ * max C 0 * ε.1)
      (Filter.comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ ‖h2ToL2‖ * max C 0 * x) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_id.tendsto (0 : ℝ)).const_mul (‖h2ToL2‖ * max C 0)).mono_left
        nhdsWithin_le_nhds
    exact h0.comp tendsto_comap
  have hlim_sum : Tendsto (fun ε : Set.Ioc (0 : ℝ) 1 ↦
      sSup ((fun t : ℝ ↦ ‖u_cl t - h2ToL2 ((u_rep.1 ε).val t)‖) '' Set.Ico 0 T) +
        ‖h2ToL2‖ * max C 0 * ε.1)
      (Filter.comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
    have h := hlim_u.add hlim_d
    rwa [add_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun ε ↦ ?_) ?_ hlim_sum
  · exact (norm_nonneg _).trans (le_csSup (hbv_all ε) ⟨0, Set.left_mem_Ico.mpr hT, rfl⟩)
  · refine Filter.Eventually.mono (Filter.preimage_mem_comap hC) fun ε hε_bd ↦ ?_
    have hne : (Set.Ico 0 T).Nonempty := Set.nonempty_Ico.mpr hT
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨t, ht, rfl⟩; dsimp only
    have hdiff : u_cl t - h2ToL2 ((v_rep.1 ε).val t) =
        (u_cl t - h2ToL2 ((u_rep.1 ε).val t)) -
          h2ToL2 ((v_rep.1 ε).val t - (u_rep.1 ε).val t) := by
      rw [map_sub h2ToL2]; abel
    rw [hdiff]
    have hd_t : ‖h2ToL2 ((v_rep.1 ε).val t - (u_rep.1 ε).val t)‖ ≤
        ‖h2ToL2‖ * max C 0 * ε.1 := by
      have h1 : ‖(v_rep.1 ε).val t - (u_rep.1 ε).val t‖ ≤ max C 0 * ε.1 := by
        have hle := ((le_csSup ((v_rep.1 - u_rep.1) ε).bddAbove_val ⟨t, ht, rfl⟩).trans
          (le_max_left _ _)).trans (hε_bd ε.2)
        rw [pow_one] at hle
        exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) ε.2.1.le)
      exact ((h2ToL2.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left h1 (norm_nonneg h2ToL2))).trans_eq (by ring)
    exact (_root_.norm_sub_le _ _).trans (add_le_add (le_csSup (hbu_all ε) ⟨t, ht, rfl⟩) hd_t)

/-- **Compatibility Implies Association (`main.tex`, line 1327)**: `\eqref{eq:compatibility}`
implies `U ≈ u_cl` in `\mathcal{D}'(ℝ³)`. -/
theorem IsColombeauCompatible.isColombeauAssociated {T : ℝ} {hT : 0 < T}
    {U : ColombeauSpacetimeSpace T hT} {u_cl : ℝ → L2R3}
    (hcomp : IsColombeauCompatible hT U u_cl) :
    IsColombeauAssociated hT U u_cl := by
  obtain ⟨u_rep, hu, hbu_all, hlim⟩ := hcomp
  refine ⟨u_rep, hu, fun t ht ψ ↦ ?_⟩
  let ψ_conj : R3 → ℂ := fun x ↦ conj (ψ x)
  have hψ_mem : MemLp ψ_conj 2 MeasureTheory.volume :=
    (Complex.conjCLE.continuous.comp ψ.continuous).memLp_of_hasCompactSupport
      (μ := MeasureTheory.volume) (ψ.hasCompactSupport.comp_left (map_zero Complex.conjCLE))
  let ψ_L2 : L2R3 := hψ_mem.toLp ψ_conj
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim_ψ : Tendsto (fun ε : Set.Ioc (0 : ℝ) 1 ↦
      sSup ((fun s : ℝ ↦ ‖u_cl s - h2ToL2 ((u_rep.1 ε).val s)‖) '' Set.Ico 0 T) * ‖ψ_L2‖)
      (Filter.comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
    have h := hlim.mul_const ‖ψ_L2‖
    rwa [zero_mul] at h
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun ε ↦ ?_) hlim_ψ
  have hint_eq (f : L2R3) : (∫ x : R3, (f : R3 → ℂ) x * ψ x) = ⟪ψ_L2, f⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hψ_mem.coeFn_toLp] with x hx
    change (f : R3 → ℂ) x * ψ x = ⟪(ψ_L2 : R3 → ℂ) x, (f : R3 → ℂ) x⟫_ℂ
    rw [hx, RCLike.inner_apply]; dsimp only [ψ_conj]; rw [RCLike.conj_conj, mul_comm]
  rw [hint_eq, hint_eq, ← inner_sub_right]
  calc ‖⟪ψ_L2, h2ToL2 ((u_rep.1 ε).val t) - u_cl t⟫_ℂ‖
      ≤ ‖ψ_L2‖ * ‖h2ToL2 ((u_rep.1 ε).val t) - u_cl t‖ := norm_inner_le_norm _ _
    _ = ‖u_cl t - h2ToL2 ((u_rep.1 ε).val t)‖ * ‖ψ_L2‖ := by rw [norm_sub_rev, mul_comm]
    _ ≤ sSup ((fun s : ℝ ↦ ‖u_cl s - h2ToL2 ((u_rep.1 ε).val s)‖) '' Set.Ico 0 T) * ‖ψ_L2‖ :=
        mul_le_mul_of_nonneg_right (le_csSup (hbu_all ε) ⟨t, ht, rfl⟩) (norm_nonneg ψ_L2)

/-- **Remark 2.5 (`main.tex`, lines 388–403) & Section 4 Compatibility Engine**: for any `T > 0`,
`w` satisfying `\eqref{eq:conditions-w}`, `a ∈ L²(ℝ³)`, `ρ ∈ 𝓢(ℝ³, ℝ)` with `∫ ρ = 1`, and any
**non-negative** `φ ∈ 𝓢(ℝ³, ℝ)` (`0 ≤ᵐ φ`, including strictly positive Schwartz mollifiers,
`∫ φ = 1`, or compactly supported `C_c^∞(ℝ³)` mollifiers), the singular Hartree–`δ` problem
`i ∂_t u = -\Delta u + \delta u + (w * |u|²) u`, `u(0) = a` admits a unique (up to Eq. `(A.11)`,
`main.tex`, lines 1277–1279) Colombeau solution `U_Col ∈ \mathcal{G}_{C^1, H^2}([0, T) × ℝ³)`, and
**every** Colombeau solution to `\eqref{eq:deltaeq}` is compatible (`\eqref{eq:compatibility}`) with
the unique free Hartree solution `u ∈ C(ℝ, L²(ℝ³))`. -/
theorem rem_Colombeau_nonneg_mollifier {T : ℝ} (hT : 0 < T) {w : R3 → ℝ}
    (hw : IsAdmissibleHartreePotential w) {ρ φ : 𝓢(R3, ℝ)} (hρ : IsSchwartzMollifier ρ)
    (hφ_nn : 0 ≤ᵐ[MeasureTheory.volume] (φ : R3 → ℝ)) (a : L2R3) :
    ∃ (U_Col : ColombeauSpacetimeSpace T hT) (u : ℝ → L2R3),
      IsColombeauHartreeDeltaSolution hT ρ φ 1 w a U_Col ∧
      IsMildHartreeSolution freeNegLaplacian isSelfAdjoint_freeNegLaplacian w a u ∧
      IsColombeauCompatible hT U_Col u ∧
      (∀ (U' : ColombeauSpacetimeSpace T hT),
        IsColombeauHartreeDeltaSolution hT ρ φ 1 w a U' →
        IsColombeauCompatible hT U' u) := by
  have hw_inf := ((isAdmissibleHartreePotential_iff w).mp hw).1
  obtain ⟨u_rep, hsol, hl2_eq⟩ := exists_colombeauHartreeDeltaSolution hT ρ φ 1 hw_inf a
  obtain ⟨u, hu, _⟩ := existsUnique_mildHartreeSolution freeNegLaplacian
    isSelfAdjoint_freeNegLaplacian hw_inf a
  have hφ_roll : MemRealRollnik φ := memRealRollnik_schwartz φ
  have hres_I : ∀ x : L2R3, Tendsto (fun ε : ℝ ↦
      (scaledSchrodingerOpTotal (fun _ ↦ 1) 3 φ hφ_roll.memRollnikPlusLInfty ε).resolvent
        (-Complex.I) x) (𝓝[>] 0) (𝓝 (freeNegLaplacian.resolvent (-Complex.I) x)) :=
    (tendsto_resolvent_scaledSchrodingerOp_of_le_three_nonneg hφ_roll
      (φ.integrable (μ := MeasureTheory.volume)) hφ_nn
      isScalingDistortion_const_one le_rfl).2 (by simp : (-Complex.I).im ≠ 0)
  let u_tot (ε : ℝ) : ℝ → L2R3 :=
    mildHartreeSolution (scaledSchrodingerOpTotal (fun _ ↦ 1) 3 φ hφ_roll.memRollnikPlusLInfty ε)
      (isSelfAdjoint_scaledSchrodingerOpTotal (fun _ ↦ 1) 3 hφ_roll.memRollnikPlusLInfty ε)
      w hw_inf (mollifyL2 ρ ε a)
  have hconv_Icc : Tendsto (fun ε : ℝ ↦ sSup ((fun t : ℝ ↦ ‖u_tot ε t - u t‖) '' Set.Icc 0 T))
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_sSup_mildHartreeSolution_of_tendsto_resolvent
      (isSelfAdjoint_scaledSchrodingerOpTotal (fun _ ↦ 1) 3 hφ_roll.memRollnikPlusLInfty)
      isSelfAdjoint_freeNegLaplacian hres_I hw_inf (tendsto_mollifyL2 hρ a)
      (Eventually.of_forall fun ε ↦ isMildHartreeSolution_mildHartreeSolution _ _ hw_inf _)
      hu hT.le
  have hform_eq (ε : Set.Ioc (0 : ℝ) 1) :
      schrodingerFormOp (fun x ↦ 1 * mollifierNet φ ε.1 x)
        (memRollnikPlusLInfty_of_memLp_top (memLp_top_scaled_mollifier φ 1 ε.2.1)) =
      scaledSchrodingerOpTotal (fun _ ↦ 1) 3 φ hφ_roll.memRollnikPlusLInfty ε.1 := by
    rw [scaledSchrodingerOpTotal_of_pos _ _ _ _ ε.2.1, scaledSchrodingerOp_def]
    have hp : (fun x : R3 ↦ 1 * mollifierNet φ ε.1 x) = scaledPotential (fun _ ↦ 1) 3 φ ε.1 := by
      ext x; simp [mollifierNet_def]
    have hsf : schrodingerForm (fun x ↦ 1 * mollifierNet φ ε.1 x)
        (memRollnikPlusLInfty_of_memLp_top (memLp_top_scaled_mollifier φ 1 ε.2.1)) =
        schrodingerForm (scaledPotential (fun _ ↦ 1) 3 φ ε.1)
          (memRollnikPlusLInfty_scaledPotential hφ_roll.memRollnikPlusLInfty
            (fun _ ↦ 1) 3 ε.2.1) := by
      ext v₁ v₂
      simp only [schrodingerForm_apply, potentialForm_eq_integral, hp]
    rw [schrodingerFormOp_def, schrodingerFormOp_def, hsf]
  have hu_rep_eq_tot (ε : Set.Ioc (0 : ℝ) 1) (t : ℝ) :
      h2ToL2 ((u_rep.1 ε).val t) = u_tot ε.1 t := by
    rw [hl2_eq ε t]
    have hcongr_mild {A B : L2R3 →ₗ.[ℂ] L2R3} (heq : A = B) {hA : IsSelfAdjoint A}
        {hB : IsSelfAdjoint B} :
        mildHartreeSolution A hA w hw_inf (mollifyL2 ρ ε.1 a) t =
          mildHartreeSolution B hB w hw_inf (mollifyL2 ρ ε.1 a) t := by
      subst heq; rfl
    exact hcongr_mild (hform_eq ε)
  have hbdd_diff (w_rep : moderateSpacetimeSubmodule T hT) (ε : Set.Ioc (0 : ℝ) 1) :
      BddAbove ((fun t : ℝ ↦ ‖u t - h2ToL2 ((w_rep.1 ε).val t)‖) '' Set.Ico 0 T) := by
    obtain ⟨M_w, hMw⟩ := (w_rep.1 ε).bddAbove_val
    refine ⟨‖a‖ + ‖h2ToL2‖ * max M_w 0, ?_⟩; rintro _ ⟨t, ht, rfl⟩; dsimp only
    exact (_root_.norm_sub_le _ _).trans (add_le_add (by rw [hu.norm_eq t])
      ((h2ToL2.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((hMw ⟨t, ht, rfl⟩).trans (le_max_left M_w 0)) (norm_nonneg h2ToL2))))
  have hcomp_U : IsColombeauCompatible hT (Submodule.Quotient.mk u_rep) u := by
    refine ⟨u_rep, rfl, hbdd_diff u_rep, ?_⟩
    have hcom := hconv_Icc.comp (tendsto_comap (f := (Subtype.val : Set.Ioc (0 : ℝ) 1 → ℝ)))
    refine hcom.congr fun ε ↦ ?_
    dsimp only [Function.comp_apply]
    have hfun : (fun t : ℝ ↦ ‖u_tot ε.1 t - u t‖) =
        fun t : ℝ ↦ ‖u t - h2ToL2 ((u_rep.1 ε).val t)‖ := by
      ext t; rw [hu_rep_eq_tot ε t, norm_sub_rev]
    rw [hfun]
    exact (sSup_image_Ico_eq_sSup_image_Icc hT
      (((hu.1.sub ((isMildHartreeSolution_mildHartreeSolution _ _ hw_inf _).1.congr
        fun t ↦ (hu_rep_eq_tot ε t).symm)).norm).continuousOn)).symm
  refine ⟨Submodule.Quotient.mk u_rep, u, hsol, hu, hcomp_U, fun U' hsol' ↦ ?_⟩
  obtain ⟨v_rep, hv_mk⟩ := Submodule.Quotient.mk_surjective _ U'
  refine ⟨v_rep, hv_mk, hbdd_diff v_rep, ?_⟩
  obtain ⟨C_u, hCu⟩ := colombeauHartreeDeltaSolution_unique hT hw_inf hsol hsol' u_rep v_rep
    rfl hv_mk 1
  have hcomp_v : Tendsto (fun ε : Set.Ioc (0 : ℝ) 1 ↦
      sSup ((fun t : ℝ ↦ ‖u t - h2ToL2 ((u_rep.1 ε).val t)‖) '' Set.Ico 0 T) +
        max C_u 0 * ε.1) (Filter.comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
    have hd : Tendsto (fun ε : Set.Ioc (0 : ℝ) 1 ↦ max C_u 0 * ε.1)
        (Filter.comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ ↦ max C_u 0 * x) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((continuous_id.tendsto (0 : ℝ)).const_mul (max C_u 0)).mono_left
          nhdsWithin_le_nhds
      exact h0.comp tendsto_comap
    have h1 := (IsColombeauCompatible.forall_rep hcomp_U u_rep rfl).2.add hd
    simpa using h1
  refine squeeze_zero' (Eventually.of_forall fun ε ↦ ?_) ?_ hcomp_v
  · exact (norm_nonneg _).trans (le_csSup (hbdd_diff v_rep ε) ⟨0, Set.left_mem_Ico.mpr hT, rfl⟩)
  · refine Filter.Eventually.mono (Filter.preimage_mem_comap hCu) fun ε hCuε ↦ ?_
    have hne : (Set.Ico 0 T).Nonempty := Set.nonempty_Ico.mpr hT
    obtain ⟨M_u, hMu⟩ := (u_rep.1 ε).bddAbove_val
    obtain ⟨M_v, hMv⟩ := (v_rep.1 ε).bddAbove_val
    have hbuv : BddAbove ((fun t : ℝ ↦
        ‖h2ToL2 ((u_rep.1 ε).val t) - h2ToL2 ((v_rep.1 ε).val t)‖) '' Set.Ico 0 T) := by
      refine ⟨‖h2ToL2‖ * max M_u 0 + ‖h2ToL2‖ * max M_v 0, ?_⟩; rintro _ ⟨t, ht, rfl⟩; dsimp only
      exact (_root_.norm_sub_le _ _).trans (add_le_add
        ((h2ToL2.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          ((hMu ⟨t, ht, rfl⟩).trans (le_max_left M_u 0)) (norm_nonneg h2ToL2)))
        ((h2ToL2.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          ((hMv ⟨t, ht, rfl⟩).trans (le_max_left M_v 0)) (norm_nonneg h2ToL2))))
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨t, ht, rfl⟩; dsimp only
    have hsp : u t - h2ToL2 ((v_rep.1 ε).val t) =
        (u t - h2ToL2 ((u_rep.1 ε).val t)) +
          (h2ToL2 ((u_rep.1 ε).val t) - h2ToL2 ((v_rep.1 ε).val t)) := by abel
    rw [hsp]
    have h1 := le_csSup (hbdd_diff u_rep ε) ⟨t, ht, rfl⟩
    have h2 : ‖h2ToL2 ((u_rep.1 ε).val t) - h2ToL2 ((v_rep.1 ε).val t)‖ ≤ max C_u 0 * ε.1 := by
      have hs := (le_csSup hbuv ⟨t, ht, rfl⟩).trans (hCuε ε.2)
      rw [pow_one] at hs
      exact hs.trans (mul_le_mul_of_nonneg_right (le_max_left C_u 0) ε.2.1.le)
    exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- **Theorem 2.4 (`\label{thm:Colombeau-case}`, `main.tex`, lines 360–381 & 995–1072)** for
general `L²(ℝ³)` initial data `a`: given `w` satisfying `\eqref{eq:conditions-w}`, `ρ ∈ 𝓢(ℝ³, ℝ)`
with `∫ ρ = 1`, and `φ ∈ 𝓢(ℝ³, ℝ)` with `0 <ᵐ φ` and `∫ φ = 1`, the Colombeau generalised solution
to `i ∂_t u = -\Delta u + \delta u + (w * |u|²) u` with initial datum `a` exists, is unique in the
Colombeau sense (Eq. `(A.11)`, `main.tex`, lines 1277–1279), and is compatible
(`\eqref{eq:compatibility}`) with the solution to the classical free Hartree equation
`i ∂_t u = -\Delta u + (w * |u|²) u`. -/
theorem thm_Colombeau_case {T : ℝ} (hT : 0 < T) {w : R3 → ℝ}
    (hw : IsAdmissibleHartreePotential w) {ρ φ : 𝓢(R3, ℝ)} (hρ : IsSchwartzMollifier ρ)
    (hφ : IsSchwartzMollifier φ) (hφ_pos : ∀ᵐ x : R3 ∂MeasureTheory.volume, 0 < φ x)
    (a : L2R3) :
    (∀ ψ : 𝓓((⊤ : TopologicalSpace.Opens R3), ℂ),
      Tendsto (fun ε : ℝ ↦ ∫ x : R3, (mollifierNet φ ε x : ℂ) * ψ x) (𝓝[>] 0) (𝓝 (ψ 0))) ∧
    ∃ (U_Col : ColombeauSpacetimeSpace T hT) (u : ℝ → L2R3),
      IsColombeauHartreeDeltaSolution hT ρ φ 1 w a U_Col ∧
      IsMildHartreeSolution freeNegLaplacian isSelfAdjoint_freeNegLaplacian w a u ∧
      IsColombeauCompatible hT U_Col u ∧
      IsColombeauAssociated hT U_Col u ∧
      (∀ (U' : ColombeauSpacetimeSpace T hT),
        IsColombeauHartreeDeltaSolution hT ρ φ 1 w a U' →
        IsColombeauCompatible hT U' u) := by
  have hδ : ∀ ψ : 𝓓((⊤ : TopologicalSpace.Opens R3), ℂ),
      Tendsto (fun ε : ℝ ↦ ∫ x : R3, (mollifierNet φ ε x : ℂ) * ψ x) (𝓝[>] 0) (𝓝 (ψ 0)) := by
    intro ψ
    obtain ⟨M, hM⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
    exact tendsto_integral_mollifierNet_mul hφ ψ.continuous hM
  obtain ⟨U_Col, u, hsol, hu, hcomp, hall⟩ :=
    rem_Colombeau_nonneg_mollifier hT hw hρ (hφ_pos.mono fun _ hx ↦ hx.le) a
  exact ⟨hδ, U_Col, u, hsol, hu, hcomp, hcomp.isColombeauAssociated, hall⟩

/-- **Theorem 2.4 — Classical `H²(ℝ³)` Formulation
(`\eqref{eq:Hartreeversion}`–`\eqref{eq:compatibility}`)**: when `a₀ ∈ H²(ℝ³)`, the Colombeau
generalised solution `U_Col` to `i ∂_t u = -\Delta u + \delta u + (w * |u|²) u` with initial datum
`a₀` is compatible with the unique global classical `H²(ℝ³)`-solution `u_cl ∈ C(ℝ, H²(ℝ³))` to
`i ∂_t u = -\Delta u + (w * |u|²) u`. -/
theorem thm_Colombeau_case_H2 {T : ℝ} (hT : 0 < T) {w : R3 → ℝ}
    (hw : IsAdmissibleHartreePotential w) {ρ φ : 𝓢(R3, ℝ)} (hρ : IsSchwartzMollifier ρ)
    (hφ : IsSchwartzMollifier φ) (hφ_pos : ∀ᵐ x : R3 ∂MeasureTheory.volume, 0 < φ x)
    (a₀ : H2R3) :
    ∃ (U_Col : ColombeauSpacetimeSpace T hT) (u_cl : ℝ → H2R3),
      Continuous u_cl ∧
      u_cl 0 = a₀ ∧
      (∀ t : ℝ, HasDerivAt (fun s ↦ h2ToL2 (u_cl s))
        (-Complex.I • (freeNegLaplacian (h2EquivDomain (u_cl t)) +
          hartreeNonlinearity w (h2ToL2 (u_cl t)))) t) ∧
      IsColombeauHartreeDeltaSolution hT ρ φ 1 w (h2ToL2 a₀) U_Col ∧
      IsColombeauCompatible hT U_Col (fun t ↦ h2ToL2 (u_cl t)) ∧
      IsColombeauAssociated hT U_Col (fun t ↦ h2ToL2 (u_cl t)) ∧
      (∀ (U' : ColombeauSpacetimeSpace T hT),
        IsColombeauHartreeDeltaSolution hT ρ φ 1 w (h2ToL2 a₀) U' →
        IsColombeauCompatible hT U' (fun t ↦ h2ToL2 (u_cl t))) := by
  have hw_inf := ((isAdmissibleHartreePotential_iff w).mp hw).1
  obtain ⟨u_cl, ⟨hcl_cont, hcl_mild, hcl_0, hcl_deriv⟩, _⟩ :=
    existsUnique_classicalH2FreeHartree hw_inf a₀
  obtain ⟨_, U_Col, u, hsol, hu, hcomp, hassoc, hall⟩ :=
    thm_Colombeau_case hT hw hρ hφ hφ_pos (h2ToL2 a₀)
  obtain ⟨_, _, huniq_mild⟩ := existsUnique_mildHartreeSolution freeNegLaplacian
    isSelfAdjoint_freeNegLaplacian hw_inf (h2ToL2 a₀)
  have hu_eq : (fun t ↦ h2ToL2 (u_cl t)) = u :=
    (huniq_mild _ hcl_mild).trans (huniq_mild _ hu).symm
  rw [← hu_eq] at hcomp hassoc hall
  exact ⟨U_Col, u_cl, hcl_cont, hcl_0, hcl_deriv, hsol, hcomp, hassoc, hall⟩

end Papers.arxiv_2209_07207
