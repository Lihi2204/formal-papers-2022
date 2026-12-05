module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachna Aggarwal, Krishnendu Gongopadhyay,
   Mukund Madhav Mishra, "Fixed points and normal automorphisms of the unit ball of bounded
   operators on $\mathbb{C}^n$", arXiv:2210.16759 (v1), https://arxiv.org/abs/2210.16759, DOI:
   https://doi.org/10.1007/s43037-023-00255-4. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.Biholomorphism
import PaperLib.Analysis.SeveralComplexVariables.CartanRigidity
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Banach Unit-Ball Cartan Uniqueness and Origin-Fixing Automorphism Rigidity

Establishes Cartan's uniqueness theorem (`cartan_uniqueness_unitBall`) and linear-isometry
rigidity for origin-fixing biholomorphic automorphisms
(`exists_linearIsometryEquiv_of_isBiholomorphicOn_unitBall_zero`) on the open unit ball of an
arbitrary complex Banach space from `DifferentiableOn ℂ`, without finite-dimensionality
assumptions (`arXiv:2210.16759v1`).

## Main declarations
* `Papers.arxiv_2210_16759.cartan_uniqueness_unitBall`
* `Papers.arxiv_2210_16759.exists_linearIsometryEquiv_of_isBiholomorphicOn_unitBall_zero`

## Source correspondence
* `\label{t1}` (origin-fixing step, `main.tex` lines 184–188):
  `cartan_uniqueness_unitBall`, `exists_linearIsometryEquiv_of_isBiholomorphicOn_unitBall_zero`.
-/

public section

open Asymptotics Filter Function Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2210_16759

/-! ### Banach-space Cartan uniqueness and origin-fixing unit-ball rigidity -/

section BanachBallHelpers

private lemma isLittleO_norm_pow_succ_zero {X : Type*} [NormedAddCommGroup X] (k : ℕ) :
    (fun w : X ↦ ‖w‖ ^ (k + 1)) =o[𝓝 (0 : X)] (fun w : X ↦ ‖w‖ ^ k) := by
  rw [isLittleO_iff]; intro ε hε
  filter_upwards [ball_mem_nhds (0 : X) hε] with w hw
  rw [mem_ball_zero_iff] at hw
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg w) _),
    Real.norm_of_nonneg (pow_nonneg (norm_nonneg w) _), pow_succ, mul_comm (‖w‖ ^ k) ‖w‖]
  exact mul_le_mul_of_nonneg_right hw.le (pow_nonneg (norm_nonneg w) k)

private lemma smul_pow_eq_zero_of_isLittleO_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {d : E} {j : ℕ}
    (h : (fun ζ : ℂ ↦ (ζ ^ j) • d) =o[𝓝 0] (fun ζ : ℂ ↦ ‖ζ‖ ^ j)) : d = 0 := by
  by_contra hne
  have hd : 0 < ‖d‖ := norm_pos_iff.mpr hne
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (h.def (half_pos hd))
  let ζ : ℂ := ((r / 2 : ℝ) : ℂ)
  have hζ_pos : 0 < ‖ζ‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr_pos)]; exact half_pos hr_pos
  have hineq := hr (by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr_pos)]
    exact half_lt_self hr_pos)
  rw [norm_smul, norm_pow, Real.norm_eq_abs, abs_pow, abs_norm, mul_comm (‖ζ‖ ^ j) ‖d‖] at hineq
  nlinarith [mul_lt_mul_of_pos_right (half_lt_self hd) (pow_pos hζ_pos j)]

private lemma slice_differentiableOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E → E} (hF_diff : DifferentiableOn ℂ F (ball 0 1)) {x : E} (hx : x ∈ ball (0 : E) 1) :
    DifferentiableOn ℂ (fun ξ : ℂ ↦ F (ξ • x)) (closedBall 0 1) := fun ξ hξ ↦ by
  have hmem : ξ • x ∈ ball (0 : E) 1 := by
    rw [mem_closedBall_zero_iff] at hξ; rw [mem_ball_zero_iff] at hx ⊢; rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right hξ (norm_nonneg x)).trans_lt (by simpa using hx)
  exact ((hF_diff.differentiableAt (isOpen_ball.mem_nhds hmem)).comp ξ
    (differentiableAt_id.smul_const x)).differentiableWithinAt

private lemma norm_cauchyPowerSeries_unit_le_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {g : ℂ → E} (hg_diff : DifferentiableOn ℂ g (closedBall 0 1))
    (hg_bound : ∀ θ : ℝ, ‖g (circleMap 0 1 θ)‖ ≤ 1) (n : ℕ) :
    ‖cauchyPowerSeries g 0 1 n (fun _ ↦ 1)‖ ≤ 1 := by
  have hQ : ‖cauchyPowerSeries g 0 1 n‖ ≤ 1 := by
    refine (norm_cauchyPowerSeries_le g 0 1 n).trans ?_
    rw [abs_of_nonneg zero_le_one, inv_one, one_pow, mul_one]
    have hint : ∫ θ : ℝ in 0..2 * Real.pi, ‖g (circleMap 0 1 θ)‖ ≤
        ∫ _ : ℝ in 0..2 * Real.pi, (1 : ℝ) :=
      intervalIntegral.integral_mono_on Real.two_pi_pos.le
        ((hg_diff.continuousOn.comp_continuous (continuous_circleMap 0 1) fun θ ↦
          sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one θ)).norm.intervalIntegrable
          _ _) intervalIntegrable_const fun θ _ ↦ hg_bound θ
    calc (2 * Real.pi)⁻¹ * ∫ θ : ℝ in 0..2 * Real.pi, ‖g (circleMap 0 1 θ)‖
      _ ≤ (2 * Real.pi)⁻¹ * ∫ _ : ℝ in 0..2 * Real.pi, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left hint (inv_nonneg.2 Real.two_pi_pos.le)
      _ = 1 := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
            inv_mul_cancel_left₀ Real.two_pi_pos.ne']
  exact ((cauchyPowerSeries g 0 1 n).unit_le_opNorm
    (pi_norm_const_le (1 : ℂ) |>.trans (by simp))).trans hQ

end BanachBallHelpers

section BanachBallRigidity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private noncomputable def sliceCoeff (F : E → E) (n : ℕ) (x : E) : E :=
  cauchyPowerSeries (fun ξ : ℂ ↦ F (ξ • x)) 0 1 n (fun _ ↦ 1)

private lemma slice_hasFPowerSeriesOnBall {F : E → E}
    (hF_diff : DifferentiableOn ℂ F (ball 0 1)) {x : E} (hx : x ∈ ball (0 : E) 1) :
    HasFPowerSeriesOnBall (fun ξ : ℂ ↦ F (ξ • x))
      (cauchyPowerSeries (fun ξ : ℂ ↦ F (ξ • x)) 0 1) 0 1 := by
  simpa using (slice_differentiableOn hF_diff hx).hasFPowerSeriesOnBall (R := 1) zero_lt_one

private lemma cauchy_coeff_norm_le_of_isLittleO
    {h : ℂ → E} {v u : E} {k : ℕ} (hk : 2 ≤ k)
    (hh_diff : DifferentiableOn ℂ h (closedBall 0 1))
    (hh_bound : ∀ ζ ∈ closedBall (0 : ℂ) 1, ‖h ζ‖ ≤ 1)
    (hh_asymp : (fun ζ : ℂ ↦ h ζ - (ζ • v + (ζ ^ k) • u)) =o[𝓝 0] (fun ζ : ℂ ↦ ‖ζ‖ ^ k)) :
    ‖u‖ ≤ 1 := by
  have hp : HasFPowerSeriesOnBall h (cauchyPowerSeries h 0 1) 0 1 := by
    simpa using hh_diff.hasFPowerSeriesOnBall (R := 1) zero_lt_one
  let d : ℕ → E := fun j ↦ cauchyPowerSeries h 0 1 j (fun _ ↦ 1)
  have hP_apply : ∀ (j : ℕ) (ζ : ℂ), cauchyPowerSeries h 0 1 j (fun _ ↦ ζ) = (ζ ^ j) • d j :=
    fun j ζ ↦ by
      rw [(show (fun _ : Fin j ↦ ζ) = fun _ : Fin j ↦ ζ • (1 : ℂ) by funext _; simp),
        (cauchyPowerSeries h 0 1 j).map_smul_univ]; simp [d]
  have hpow_le : ∀ {a b : ℕ}, a ≤ b →
      (fun ζ : ℂ ↦ ‖ζ‖ ^ b) =O[𝓝 0] (fun ζ : ℂ ↦ ‖ζ‖ ^ a) := fun hab ↦ by
    refine isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [ball_mem_nhds (0 : ℂ) zero_lt_one] with ζ hζ
    rw [mem_ball_zero_iff] at hζ; simp only [Real.norm_eq_abs, abs_pow, abs_norm, one_mul]
    exact pow_le_pow_of_le_one (norm_nonneg ζ) hζ.le hab
  have htail : ∀ j : ℕ, (fun ζ : ℂ ↦ h ζ - ∑ m ∈ Finset.range (j + 1), (ζ ^ m) • d m)
      =o[𝓝 0] (fun ζ : ℂ ↦ ‖ζ‖ ^ j) := fun j ↦ by
    have ht : (fun ζ : ℂ ↦ h ζ - (cauchyPowerSeries h 0 1).partialSum (j + 1) ζ)
        =o[𝓝 0] (fun ζ : ℂ ↦ ‖ζ‖ ^ j) := by
      simpa only [zero_add] using
        (hp.hasFPowerSeriesAt.isBigO_sub_partialSum_pow (j + 1)).trans_isLittleO
          (isLittleO_norm_pow_succ_zero j)
    refine ht.congr' (Eventually.of_forall fun ζ ↦ ?_) EventuallyEq.rfl
    simp [FormalMultilinearSeries.partialSum, hP_apply]
  let c : ℕ → E := fun j ↦ if j = 1 then v else if j = k then u else 0
  have hpoly : ∀ ζ : ℂ, ∑ m ∈ Finset.range (k + 1), (ζ ^ m) • c m = ζ • v + (ζ ^ k) • u :=
    fun ζ ↦ by
      have h1_mem : 1 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
      have h1_ne_k : 1 ≠ k := by omega
      have hk_mem : k ∈ (Finset.range (k + 1)).erase 1 :=
        Finset.mem_erase.mpr ⟨h1_ne_k.symm, Finset.mem_range.mpr (by omega)⟩
      have hz : ∑ m ∈ ((Finset.range (k + 1)).erase 1).erase k, (ζ ^ m) • c m = 0 :=
        Finset.sum_eq_zero fun m hm ↦ by
          have hm2 := Finset.mem_erase.mp (Finset.mem_erase.mp hm).2
          simp [c, hm2.1, (Finset.mem_erase.mp hm).1]
      rw [← Finset.add_sum_erase _ _ h1_mem, ← Finset.add_sum_erase _ _ hk_mem, hz, add_zero]
      simp [c, h1_ne_k.symm]
  have hc_eq : ∀ j ≤ k, c j = d j := by
    intro j; induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      have hkj : (fun ζ : ℂ ↦ ∑ m ∈ Finset.range (k + 1), (ζ ^ m) • (c m - d m))
          =o[𝓝 0] (fun ζ : ℂ ↦ ‖ζ‖ ^ j) := by
        have hs : (fun ζ : ℂ ↦
            (h ζ - ∑ m ∈ Finset.range (k + 1), (ζ ^ m) • d m) -
              (h ζ - (ζ • v + (ζ ^ k) • u))) =o[𝓝 0] (fun ζ : ℂ ↦ ‖ζ‖ ^ j) :=
          ((htail k).sub hh_asymp).trans_isBigO (hpow_le hj)
        refine hs.congr' (Eventually.of_forall fun ζ ↦ ?_) EventuallyEq.rfl
        dsimp only; rw [← hpoly ζ]; simp_rw [smul_sub, Finset.sum_sub_distrib]; abel
      have hsplit : ∀ ζ : ℂ,
          ∑ m ∈ Finset.range (k + 1), (ζ ^ m) • (c m - d m) =
            (ζ ^ j) • (c j - d j) +
              ∑ m ∈ Finset.Ico (j + 1) (k + 1), (ζ ^ m) • (c m - d m) := fun ζ ↦ by
        have hsp : Finset.range (k + 1) = Finset.range j ∪ ({j} ∪ Finset.Ico (j + 1) (k + 1)) := by
          ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton,
            Finset.mem_Ico]; omega
        rw [hsp, Finset.sum_union, Finset.sum_union, Finset.sum_singleton]
        · have hz : ∑ m ∈ Finset.range j, (ζ ^ m) • (c m - d m) = 0 :=
            Finset.sum_eq_zero fun m hm ↦ by
              have hmlt := Finset.mem_range.mp hm
              rw [ih m hmlt (hmlt.le.trans hj), sub_self, smul_zero]
          rw [hz, zero_add]
        · simp
        · rw [Finset.disjoint_left]; intro m hm1 hm2
          simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
            at hm1 hm2; omega
      have hIco_sum : (fun ζ : ℂ ↦ ∑ m ∈ Finset.Ico (j + 1) (k + 1), (ζ ^ m) • (c m - d m))
          =o[𝓝 0] (fun ζ : ℂ ↦ ‖ζ‖ ^ j) := by
        classical
        have : ∀ s : Finset ℕ, (∀ m ∈ s, (fun ζ : ℂ ↦ (ζ ^ m) • (c m - d m))
            =o[𝓝 0] (fun ζ : ℂ ↦ ‖ζ‖ ^ j)) →
            (fun ζ : ℂ ↦ ∑ m ∈ s, (ζ ^ m) • (c m - d m)) =o[𝓝 0] (fun ζ : ℂ ↦ ‖ζ‖ ^ j) := by
          intro s hs; induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ihs =>
            simpa only [Finset.sum_insert ha] using (hs a (Finset.mem_insert_self a s)).add
              (ihs fun m hm ↦ hs m (Finset.mem_insert_of_mem hm))
        refine this _ fun m hm ↦ ?_
        have hb : (fun ζ : ℂ ↦ (ζ ^ m) • (c m - d m)) =O[𝓝 0] (fun ζ : ℂ ↦ ‖ζ‖ ^ m) :=
          isBigO_iff.mpr ⟨‖c m - d m‖, Eventually.of_forall fun ζ ↦ by
            rw [norm_smul, norm_pow, Real.norm_of_nonneg (pow_nonneg (norm_nonneg ζ) m), mul_comm]⟩
        exact (hb.trans (hpow_le (Finset.mem_Ico.mp hm).1)).trans_isLittleO
          (isLittleO_norm_pow_succ_zero j)
      have hdj : (fun ζ : ℂ ↦ (ζ ^ j) • (c j - d j)) =o[𝓝 0] (fun ζ : ℂ ↦ ‖ζ‖ ^ j) :=
        (hkj.sub hIco_sum).congr' (Eventually.of_forall fun ζ ↦ by
          dsimp only; rw [hsplit ζ, add_sub_cancel_right]) EventuallyEq.rfl
      exact sub_eq_zero.mp (smul_pow_eq_zero_of_isLittleO_zero hdj)
  have hu_eq : u = d k := by
    have hk1 : k ≠ 1 := by omega
    simpa only [c, hk1, ↓reduceIte] using hc_eq k le_rfl
  rw [hu_eq]
  exact norm_cauchyPowerSeries_unit_le_one hh_diff
    (fun θ ↦ hh_bound _ (sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one θ))) k

private lemma sliceCoeff_hasSum {F : E → E}
    (hF_diff : DifferentiableOn ℂ F (ball 0 1)) {x : E} (hx : x ∈ ball (0 : E) 1)
    {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    HasSum (fun n ↦ (ζ ^ n) • sliceCoeff F n x) (F (ζ • x)) := by
  have hp := slice_hasFPowerSeriesOnBall hF_diff hx
  have hζ_mem : ζ ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right]
    exact (eNorm_lt_coe (x := ζ) (r := (1 : ℝ≥0))).mpr (by exact_mod_cast hζ)
  have hs := hp.hasSum hζ_mem
  rw [zero_add] at hs
  refine hs.congr_fun fun n ↦ ?_
  dsimp only [sliceCoeff]
  rw [(show (fun _ : Fin n ↦ ζ) = fun _ : Fin n ↦ ζ • (1 : ℂ) by funext _; simp),
    (cauchyPowerSeries (fun ξ : ℂ ↦ F (ξ • x)) 0 1 n).map_smul_univ]; simp

private lemma sliceCoeff_zero {F : E → E}
    (hF_diff : DifferentiableOn ℂ F (ball 0 1)) (hF0 : F 0 = 0)
    {x : E} (hx : x ∈ ball (0 : E) 1) : sliceCoeff F 0 x = 0 := by
  have hp := slice_hasFPowerSeriesOnBall hF_diff hx
  simpa [sliceCoeff, hF0] using hp.coeff_zero (fun _ ↦ (1 : ℂ))

private lemma sliceCoeff_one {F : E → E}
    (hF_diff : DifferentiableOn ℂ F (ball 0 1))
    (hF_fderiv : fderiv ℂ F 0 = ContinuousLinearMap.id ℂ E)
    {x : E} (hx : x ∈ ball (0 : E) 1) : sliceCoeff F 1 x = x := by
  have hp := slice_hasFPowerSeriesOnBall hF_diff hx
  have hf0 : HasFDerivAt F (fderiv ℂ F 0) ((0 : ℂ) • x) := by
    rw [zero_smul]; exact (hF_diff.differentiableAt (ball_mem_nhds 0 zero_lt_one)).hasFDerivAt
  have hg_deriv : HasDerivAt (fun ξ : ℂ ↦ F (ξ • x)) (fderiv ℂ F 0 x) 0 :=
    hf0.comp_hasDerivAt 0 (by simpa using (hasDerivAt_id (0 : ℂ)).smul_const x)
  rw [hF_fderiv, ContinuousLinearMap.id_apply] at hg_deriv
  have happ := DFunLike.congr_fun hp.hasFPowerSeriesAt.fderiv_eq (1 : ℂ)
  rw [hg_deriv.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul,
    continuousMultilinearCurryFin1_apply] at happ
  have hsnoc : Fin.snoc (0 : Fin 0 → ℂ) (1 : ℂ) = fun _ : Fin 1 ↦ (1 : ℂ) :=
    funext fun i ↦ by rw [Fin.eq_zero i]; rfl
  rw [hsnoc] at happ; exact happ.symm

omit [CompleteSpace E] in
private lemma sliceCoeff_norm_le_one {F : E → E}
    (hF_diff : DifferentiableOn ℂ F (ball 0 1))
    (hF_maps : MapsTo F (ball 0 1) (ball 0 1))
    {x : E} (hx : x ∈ ball (0 : E) 1) (n : ℕ) : ‖sliceCoeff F n x‖ ≤ 1 :=
  norm_cauchyPowerSeries_unit_le_one (slice_differentiableOn hF_diff hx) (fun θ ↦ by
    have hmem : circleMap 0 1 θ • x ∈ ball (0 : E) 1 := by
      rw [mem_ball_zero_iff] at hx ⊢
      rw [norm_smul, norm_circleMap_zero, abs_one, one_mul]; exact hx
    exact (mem_ball_zero_iff.mp (hF_maps hmem)).le) n

private lemma sliceCoeff_smul {F : E → E}
    (hF_diff : DifferentiableOn ℂ F (ball 0 1))
    {x : E} (hx : x ∈ ball (0 : E) 1) {c : ℂ} (hcx : c • x ∈ ball (0 : E) 1) (n : ℕ) :
    sliceCoeff F n (c • x) = (c ^ n) • sliceCoeff F n x := by
  have hp₁ := slice_hasFPowerSeriesOnBall hF_diff hcx
  have hp₂ := slice_hasFPowerSeriesOnBall hF_diff hx
  rcases eq_or_ne c 0 with rfl | hc
  · cases n with
    | zero =>
      simp only [pow_zero, one_smul]
      have h01 := hp₁.coeff_zero (fun _ ↦ (1 : ℂ))
      have h02 := hp₂.coeff_zero (fun _ ↦ (1 : ℂ))
      dsimp only [sliceCoeff]; rw [h01, h02, zero_smul, zero_smul]
    | succ m =>
      rw [zero_pow (Nat.succ_ne_zero m), zero_smul]
      have hf1 := hp₁.factorial_smul (1 : ℂ) (m + 1)
      have hconst : (fun ξ : ℂ ↦ F (ξ • (0 : ℂ) • x)) = fun _ ↦ F 0 := by funext ξ; simp
      rw [hconst, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m) (F 0),
        ← Nat.cast_smul_eq_nsmul ℂ] at hf1
      have hzero : ((m + 1).factorial : ℂ) • sliceCoeff F (m + 1) ((0 : ℂ) • x) = 0 := by
        simpa [sliceCoeff] using hf1
      rw [zero_smul] at hzero
      rw [(smul_eq_zero.mp hzero).resolve_left
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))), zero_smul]
  · let Lc : ℂ →L[ℂ] ℂ := c • ContinuousLinearMap.id ℂ ℂ
    have hp₂' := (by simpa only [map_zero] using hp₂ : HasFPowerSeriesOnBall
      (fun ξ : ℂ ↦ F (ξ • x))
        (cauchyPowerSeries (fun ξ : ℂ ↦ F (ξ • x)) 0 1) (Lc 0) 1).compContinuousLinearMap
    have hfun_eq : ((fun ξ : ℂ ↦ F (ξ • x)) ∘ Lc) = fun ξ : ℂ ↦ F (ξ • (c • x)) := by
      funext ξ; simp only [Function.comp_apply, Lc, smul_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul, ← mul_smul, mul_comm c ξ]
    rw [hfun_eq] at hp₂'
    have hp₂_ball : HasFPowerSeriesOnBall (fun ξ : ℂ ↦ F (ξ • (c • x)))
        ((cauchyPowerSeries (fun ξ : ℂ ↦ F (ξ • x)) 0 1).compContinuousLinearMap Lc)
        0 ((1 : ℝ≥0∞) / ‖Lc‖ₑ) :=
      { r_le := hp₂'.r_le
        r_pos := ENNReal.div_pos one_ne_zero eNorm_ne_top
        hasSum := hp₂'.hasSum }
    have hnsmul := (hp₁.factorial_smul (1 : ℂ) n).trans (hp₂_ball.factorial_smul (1 : ℂ) n).symm
    rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ] at hnsmul
    have hinj := smul_right_injective E
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) : (n.factorial : ℂ) ≠ 0) hnsmul
    dsimp only [sliceCoeff]; rw [hinj]
    change cauchyPowerSeries (fun ξ : ℂ ↦ F (ξ • x)) 0 1 n (fun _ ↦ Lc 1) = _
    have hconst : (fun _ : Fin n ↦ Lc 1) = fun _ : Fin n ↦ c • (1 : ℂ) := by
      funext _; simp [Lc]
    rw [hconst, (cauchyPowerSeries (fun ξ : ℂ ↦ F (ξ • x)) 0 1 n).map_smul_univ]; simp

omit [CompleteSpace E] in
private lemma continuousAt_sliceCoeff {F : E → E}
    (hF_diff : DifferentiableOn ℂ F (ball 0 1))
    (hF_maps : MapsTo F (ball 0 1) (ball 0 1))
    (n : ℕ) {x₀ : E} (hx₀ : x₀ ∈ ball (0 : E) 1) : ContinuousAt (sliceCoeff F n) x₀ := by
  let Φ : E → ℝ → E := fun x θ ↦
    deriv (circleMap 0 1) θ • (circleMap 0 1 θ)⁻¹ ^ n • (circleMap 0 1 θ)⁻¹ •
      F (circleMap 0 1 θ • x)
  have h_eq : sliceCoeff F n =
      fun x ↦ (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∫ θ in (0 : ℝ)..2 * Real.pi, Φ x θ := by
    funext x; dsimp only [sliceCoeff]; rw [cauchyPowerSeries_apply]
    simp [circleIntegral, Φ, div_eq_mul_inv]
  rw [h_eq]
  refine ContinuousAt.const_smul ?_ ((2 * Real.pi * Complex.I : ℂ)⁻¹)
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ (1 : ℝ)) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [isOpen_ball.mem_nhds hx₀] with x hx
    have hd : deriv (circleMap 0 1) = fun θ : ℝ ↦ circleMap 0 1 θ * Complex.I :=
      funext (deriv_circleMap 0 1)
    have hcont : Continuous (Φ x) := by
      refine Continuous.smul ?_ (Continuous.smul ?_ (Continuous.smul ?_ ?_))
      · rw [hd]; exact (continuous_circleMap 0 1).mul continuous_const
      · exact ((continuous_circleMap 0 1).inv₀ fun _ ↦ circleMap_ne_center one_ne_zero).pow n
      · exact (continuous_circleMap 0 1).inv₀ fun _ ↦ circleMap_ne_center one_ne_zero
      · refine hF_diff.continuousOn.comp_continuous
          ((continuous_circleMap 0 1).smul continuous_const) fun θ ↦ ?_
        rw [mem_ball_zero_iff] at hx ⊢
        rw [norm_smul, norm_circleMap_zero, abs_one, one_mul]; exact hx
    exact hcont.aestronglyMeasurable
  · filter_upwards [isOpen_ball.mem_nhds hx₀] with x hx
    refine Eventually.of_forall fun θ _ ↦ ?_
    have hmem : circleMap 0 1 θ • x ∈ ball (0 : E) 1 := by
      rw [mem_ball_zero_iff] at hx ⊢
      rw [norm_smul, norm_circleMap_zero, abs_one, one_mul]; exact hx
    dsimp only [Φ]
    rw [deriv_circleMap, norm_smul, norm_smul, norm_smul, norm_mul, Complex.norm_I, mul_one,
      norm_pow, norm_inv, norm_circleMap_zero, abs_one, inv_one, one_pow, one_mul, one_mul,
      one_mul]
    exact (mem_ball_zero_iff.mp (hF_maps hmem)).le
  · refine Eventually.of_forall fun θ _ ↦ ?_
    have hmem₀ : circleMap 0 1 θ • x₀ ∈ ball (0 : E) 1 := by
      rw [mem_ball_zero_iff] at hx₀ ⊢
      rw [norm_smul, norm_circleMap_zero, abs_one, one_mul]; exact hx₀
    have hcomp : ContinuousAt (fun x : E ↦ F (circleMap 0 1 θ • x)) x₀ :=
      (hF_diff.differentiableAt (isOpen_ball.mem_nhds hmem₀)).continuousAt.comp
        (continuous_const.smul continuous_id).continuousAt
    exact ((hcomp.const_smul _).const_smul _).const_smul _

private lemma sliceCoeff_norm_le_two_mul_pow {F : E → E}
    (hF_diff : DifferentiableOn ℂ F (ball 0 1))
    (hF_maps : MapsTo F (ball 0 1) (ball 0 1))
    {w : E} (hw : w ∈ ball (0 : E) (1 / 2)) (n : ℕ) (hn : 1 ≤ n) :
    ‖sliceCoeff F n w‖ ≤ (2 * ‖w‖) ^ n := by
  rcases eq_or_ne w 0 with rfl | hw0
  · have hzero : sliceCoeff F n 0 = 0 := by
      have hsm := sliceCoeff_smul hF_diff (mem_ball_self zero_lt_one)
        (c := 0) (by simp [zero_lt_one]) n
      rw [zero_smul, zero_pow (by omega : n ≠ 0), zero_smul] at hsm; exact hsm
    simp [hzero]
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let r : ℝ := 2 * ‖w‖
    have hr_pos : 0 < r := by positivity
    let ζ : ℂ := (r : ℂ)
    let y : E := ζ⁻¹ • w
    have hy_mem : y ∈ ball (0 : E) 1 := by
      rw [mem_ball_zero_iff, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr_pos]
      dsimp only [r]; calc (2 * ‖w‖)⁻¹ * ‖w‖ = 1 / 2 := by field_simp
        _ < 1 := by norm_num
    have hw_eq : ζ • y = w := smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne') w
    have hw_mem1 : w ∈ ball (0 : E) 1 := ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1) hw
    have hsmul := sliceCoeff_smul hF_diff hy_mem (hw_eq.symm ▸ hw_mem1) n
    rw [hw_eq] at hsmul
    rw [hsmul, norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
    exact mul_le_of_le_one_right (pow_nonneg hr_pos.le n)
      (sliceCoeff_norm_le_one hF_diff hF_maps hy_mem n)

private lemma sliceCoeff_rem_isLittleO {F : E → E} {k : ℕ} (hk_ge : 2 ≤ k)
    (hF_diff : DifferentiableOn ℂ F (ball 0 1))
    (hF_maps : MapsTo F (ball 0 1) (ball 0 1))
    (hF0 : F 0 = 0)
    (hF_fderiv : fderiv ℂ F 0 = ContinuousLinearMap.id ℂ E)
    (hk_min : ∀ j, 2 ≤ j → j < k → ∀ w ∈ ball (0 : E) (1 / 4), sliceCoeff F j w = 0) :
    (fun w : E ↦ F w - (w + sliceCoeff F k w)) =o[𝓝 0] (fun w : E ↦ ‖w‖ ^ k) := by
  have hF_rem_bound : ∀ w ∈ ball (0 : E) (1 / 4),
      ‖F w - (w + sliceCoeff F k w)‖ ≤ 2 * (2 * ‖w‖) ^ (k + 1) := by
    intro w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · have hk0 : sliceCoeff F k 0 = 0 := by
        have hsm := sliceCoeff_smul hF_diff (mem_ball_self zero_lt_one)
          (c := 0) (by simp [zero_lt_one]) k
        rw [zero_smul, zero_pow (by omega : k ≠ 0), zero_smul] at hsm; exact hsm
      simp [hF0, hk0, zero_pow (by omega : k + 1 ≠ 0)]
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hw_lt : ‖w‖ < 1 / 4 := mem_ball_zero_iff.mp hw
      let r : ℝ := 2 * ‖w‖
      have hr_pos : 0 < r := by positivity
      have hr_le : r ≤ 1 / 2 := by dsimp only [r]; linarith
      let ζ : ℂ := (r : ℂ)
      have hζ_lt : ‖ζ‖ < 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]; linarith
      let y : E := ζ⁻¹ • w
      have hy_mem : y ∈ ball (0 : E) 1 := by
        rw [mem_ball_zero_iff, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hr_pos]
        dsimp only [r]; calc (2 * ‖w‖)⁻¹ * ‖w‖ = 1 / 2 := by field_simp
          _ < 1 := by norm_num
      have hw_eq : ζ • y = w := smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne') w
      have hw_mem1 : w ∈ ball (0 : E) 1 := ball_subset_ball (by norm_num : (1 / 4 : ℝ) ≤ 1) hw
      have hw_mem2 : w ∈ ball (0 : E) (1 / 2) :=
        ball_subset_ball (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) hw
      have hsum_y := sliceCoeff_hasSum hF_diff hy_mem hζ_lt
      rw [hw_eq] at hsum_y
      have hsum_w : HasSum (fun n ↦ sliceCoeff F n w) (F w) :=
        hsum_y.congr_fun fun n ↦ by
          have hs := sliceCoeff_smul hF_diff hy_mem (hw_eq.symm ▸ hw_mem1) n; rwa [hw_eq] at hs
      have hpart : ∑ n ∈ Finset.range (k + 1), sliceCoeff F n w = w + sliceCoeff F k w := by
        rw [Finset.sum_range_succ]; congr 1
        have hsplit : Finset.range k = insert 0 (insert 1 (Finset.Ico 2 k)) := by
          ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hsplit, Finset.sum_insert, Finset.sum_insert]
        · have hIco : ∑ j ∈ Finset.Ico 2 k, sliceCoeff F j w = 0 :=
            Finset.sum_eq_zero fun j hj ↦
              hk_min j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2 w hw
          rw [sliceCoeff_zero hF_diff hF0 hw_mem1, zero_add,
            sliceCoeff_one hF_diff hF_fderiv hw_mem1, hIco, add_zero]
        · simp
        · simp
      have htail : HasSum (fun m ↦ sliceCoeff F (m + (k + 1)) w)
          (F w - (w + sliceCoeff F k w)) := by
        rw [← hpart]; exact (hasSum_nat_add_iff' (k + 1)).mpr hsum_w
      let maj : ℕ → ℝ := fun m ↦ r ^ (k + 1) * (1 / 2 : ℝ) ^ m
      have hmaj_sum : HasSum maj (2 * r ^ (k + 1)) := by
        simpa [maj, mul_comm] using hasSum_geometric_two.mul_left (r ^ (k + 1))
      have hterm_le : ∀ m : ℕ, ‖sliceCoeff F (m + (k + 1)) w‖ ≤ maj m := fun m ↦ by
        calc ‖sliceCoeff F (m + (k + 1)) w‖
          _ ≤ r ^ (m + (k + 1)) :=
              sliceCoeff_norm_le_two_mul_pow hF_diff hF_maps hw_mem2 (m + (k + 1)) (by omega)
          _ = r ^ (k + 1) * r ^ m := by rw [add_comm, pow_add]
          _ ≤ r ^ (k + 1) * (1 / 2 : ℝ) ^ m :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_pos.le hr_le m)
                (pow_nonneg hr_pos.le _)
      rw [← htail.tsum_eq]
      exact (norm_tsum_le_tsum_norm (hmaj_sum.summable.of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) hterm_le)).trans
        ((Summable.tsum_le_tsum hterm_le
          (hmaj_sum.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le)
          hmaj_sum.summable).trans hmaj_sum.tsum_eq.le)
  have hbig : (fun w : E ↦ F w - (w + sliceCoeff F k w)) =O[𝓝 0]
      (fun w : E ↦ ‖w‖ ^ (k + 1)) := by
    rw [isBigO_iff]; refine ⟨2 ^ (k + 2), ?_⟩
    filter_upwards [ball_mem_nhds (0 : E) (by norm_num : (0 : ℝ) < 1 / 4)] with w hw
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg w) _)]
    calc ‖F w - (w + sliceCoeff F k w)‖ ≤ 2 * (2 * ‖w‖) ^ (k + 1) := hF_rem_bound w hw
      _ = 2 ^ (k + 2) * ‖w‖ ^ (k + 1) := by rw [mul_pow]; ring
  exact hbig.trans_isLittleO (isLittleO_norm_pow_succ_zero k)

private lemma iterate_slice_isLittleO {F : E → E} {k : ℕ} {v : E} (hk_ge : 2 ≤ k)
    (hF_diff : DifferentiableOn ℂ F (ball 0 1)) (hF_maps : MapsTo F (ball 0 1) (ball 0 1))
    (hF0 : F 0 = 0) (hv_ball1 : v ∈ ball (0 : E) 1)
    (hF_little : (fun w : E ↦ F w - (w + sliceCoeff F k w)) =o[𝓝 0] (fun w : E ↦ ‖w‖ ^ k))
    (m : ℕ) :
    (fun ζ : ℂ ↦ F^[m] (ζ • v) - (ζ • v + (m : ℂ) • (ζ ^ k) • sliceCoeff F k v))
      =o[𝓝 0] (fun ζ : ℂ ↦ ‖ζ‖ ^ k) := by
  let wm : ℕ → ℂ → E := fun j ζ ↦ F^[j] (ζ • v)
  have hwm_zero : ∀ j : ℕ, wm j 0 = 0 := fun j ↦ by
    dsimp only [wm]; rw [zero_smul]
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih, hF0]
  induction m with
  | zero =>
    simp only [Function.iterate_zero_apply, Nat.cast_zero, zero_smul, add_zero, sub_self]
    exact isLittleO_zero _ _
  | succ m ih =>
    have hterm_bigO : (fun ζ : ℂ ↦ (m : ℂ) • (ζ ^ k) • sliceCoeff F k v)
        =O[𝓝 0] (fun ζ : ℂ ↦ ‖ζ‖ ^ k) :=
      isBigO_iff.mpr ⟨‖(m : ℂ) • sliceCoeff F k v‖, Eventually.of_forall fun ζ ↦ by
        rw [smul_comm, norm_smul, norm_pow, Real.norm_eq_abs, abs_pow, abs_norm, mul_comm]⟩
    have hdiff_bigO : (fun ζ : ℂ ↦ wm m ζ - ζ • v) =O[𝓝 0] (fun ζ : ℂ ↦ ‖ζ‖ ^ k) :=
      (ih.isBigO.add hterm_bigO).congr'
        (Eventually.of_forall fun _ ↦ by dsimp only [wm]; abel) EventuallyEq.rfl
    have hdiff_little1 : (fun ζ : ℂ ↦ wm m ζ - ζ • v) =o[𝓝 0] (fun ζ : ℂ ↦ ‖ζ‖) := by
      refine hdiff_bigO.trans_isLittleO (isLittleO_iff.mpr fun ε hε ↦ ?_)
      filter_upwards [ball_mem_nhds (0 : ℂ) (lt_min zero_lt_one hε)] with ζ hζ
      rw [mem_ball_zero_iff] at hζ
      have h1 : ‖ζ‖ ≤ 1 := (hζ.trans_le (min_le_left _ _)).le
      have h2 : ‖ζ‖ ≤ ε := (hζ.trans_le (min_le_right _ _)).le
      simp only [Real.norm_eq_abs, abs_pow, abs_norm]
      calc ‖ζ‖ ^ k ≤ ‖ζ‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg ζ) h1 hk_ge
        _ = ‖ζ‖ * ‖ζ‖ := sq ‖ζ‖
        _ ≤ ε * ‖ζ‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg ζ)
    have hwm_bigO : (fun ζ : ℂ ↦ wm m ζ) =O[𝓝 0] (fun ζ : ℂ ↦ ‖ζ‖) := by
      have hv_bigO : (fun ζ : ℂ ↦ ζ • v) =O[𝓝 0] (fun ζ : ℂ ↦ ‖ζ‖) :=
        isBigO_iff.mpr ⟨‖v‖, Eventually.of_forall fun ζ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (norm_nonneg ζ), mul_comm]⟩
      exact (hdiff_little1.isBigO.add hv_bigO).congr'
        (Eventually.of_forall fun _ ↦ by dsimp only; abel) EventuallyEq.rfl
    have hwm_tendsto : Tendsto (wm m) (𝓝 0) (𝓝 0) :=
      hwm_bigO.trans_tendsto (continuous_norm.tendsto' 0 0 norm_zero)
    have hstep1 :
        (fun ζ : ℂ ↦ F (wm m ζ) - (wm m ζ + sliceCoeff F k (wm m ζ)))
          =o[𝓝 0] (fun ζ : ℂ ↦ ‖ζ‖ ^ k) :=
      (hF_little.comp_tendsto hwm_tendsto).trans_isBigO (hwm_bigO.norm_left.pow k)
    let u : ℂ → E := fun ζ ↦ if ζ = 0 then v else ζ⁻¹ • wm m ζ
    have hu_smul : ∀ ζ : ℂ, ζ • u ζ = wm m ζ := fun ζ ↦ by
      dsimp only [u]; split_ifs with hζ
      · rw [hζ, zero_smul, hwm_zero m]
      · exact smul_inv_smul₀ hζ (wm m ζ)
    have hu_tendsto : Tendsto u (𝓝 0) (𝓝 v) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [hdiff_little1.def (half_pos hε)] with ζ hζ
      rw [dist_eq_norm]; dsimp only [u]; split_ifs with hζ0
      · simp [hε]
      · have hζ_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
        have hrew : ζ⁻¹ • wm m ζ - v = ζ⁻¹ • (wm m ζ - ζ • v) := by
          rw [smul_sub, inv_smul_smul₀ hζ0]
        rw [hrew, norm_smul, norm_inv]
        rw [Real.norm_of_nonneg (norm_nonneg ζ)] at hζ
        have hle : ‖ζ‖⁻¹ * ‖wm m ζ - ζ • v‖ ≤ ε / 2 := (inv_mul_le_iff₀ hζ_pos).mpr (by linarith)
        linarith
    have hak_tendsto : Tendsto (fun ζ : ℂ ↦ sliceCoeff F k (u ζ) - sliceCoeff F k v)
        (𝓝 0) (𝓝 0) := by
      simpa using ((continuousAt_sliceCoeff hF_diff hF_maps k hv_ball1).tendsto.comp
        hu_tendsto).sub_const (sliceCoeff F k v)
    have hstep2 :
        (fun ζ : ℂ ↦ sliceCoeff F k (wm m ζ) - (ζ ^ k) • sliceCoeff F k v)
          =o[𝓝 0] (fun ζ : ℂ ↦ ‖ζ‖ ^ k) := by
      rw [isLittleO_iff]; intro ε hε
      filter_upwards [hu_tendsto.eventually (isOpen_ball.mem_nhds hv_ball1),
        hwm_tendsto.eventually (ball_mem_nhds (0 : E) zero_lt_one),
        Metric.tendsto_nhds.mp hak_tendsto ε hε] with ζ hu_mem hwm_mem hak_lt
      rw [dist_zero_right] at hak_lt
      have hsmul_eq : sliceCoeff F k (wm m ζ) = (ζ ^ k) • sliceCoeff F k (u ζ) := by
        conv_lhs => rw [← hu_smul ζ]
        exact sliceCoeff_smul hF_diff hu_mem (by rwa [hu_smul ζ]) k
      rw [hsmul_eq, ← smul_sub, norm_smul, norm_pow,
        Real.norm_of_nonneg (pow_nonneg (norm_nonneg ζ) k), mul_comm]
      exact mul_le_mul_of_nonneg_right hak_lt.le (pow_nonneg (norm_nonneg ζ) k)
    refine ((hstep1.add hstep2).add ih).congr' (Eventually.of_forall fun ζ ↦ ?_)
      EventuallyEq.rfl
    dsimp only [wm]; rw [Function.iterate_succ_apply', Nat.cast_succ, add_smul, one_smul]; abel

/-- **Cartan's Uniqueness Theorem on the Open Unit Ball** of an arbitrary complex Banach space:
if `F : E → E` is complex differentiable on `Metric.ball (0 : E) 1`, maps `Metric.ball 0 1` into
itself, fixes `0`, and satisfies `fderiv ℂ F 0 = ContinuousLinearMap.id ℂ E`, then `F x = x` for
every `x ∈ Metric.ball (0 : E) 1`. -/
theorem cartan_uniqueness_unitBall
    {F : E → E}
    (hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1))
    (hF_maps : Set.MapsTo F (Metric.ball 0 1) (Metric.ball 0 1))
    (hF0 : F 0 = 0)
    (hF_fderiv : fderiv ℂ F 0 = ContinuousLinearMap.id ℂ E) :
    Set.EqOn F id (Metric.ball 0 1) := by
  have ha_zero : ∀ n ≥ 2, ∀ v ∈ ball (0 : E) (1 / 4), sliceCoeff F n v = 0 := by
    by_contra hnot; push Not at hnot; classical
    let k : ℕ := Nat.find hnot
    have hk_spec : 2 ≤ k ∧ ∃ v ∈ ball (0 : E) (1 / 4), sliceCoeff F k v ≠ 0 := Nat.find_spec hnot
    have hk_min : ∀ j, 2 ≤ j → j < k → ∀ w ∈ ball (0 : E) (1 / 4), sliceCoeff F j w = 0 :=
      fun j hj2 hjk w hw ↦ by by_contra hjw; exact Nat.find_min hnot hjk ⟨hj2, w, hw, hjw⟩
    obtain ⟨v, hv_mem, hv_ne⟩ := hk_spec.2
    have hF_little := sliceCoeff_rem_isLittleO hk_spec.1 hF_diff hF_maps hF0 hF_fderiv hk_min
    have hv_ball1 : v ∈ ball (0 : E) 1 := ball_subset_ball (by norm_num : (1 / 4 : ℝ) ≤ 1) hv_mem
    have hiter_diff : ∀ m : ℕ, DifferentiableOn ℂ (F^[m]) (ball 0 1) := fun m ↦ by
      induction m with
      | zero => exact differentiableOn_id
      | succ m ihm => rw [Function.iterate_succ']; exact hF_diff.comp ihm (hF_maps.iterate m)
    have hcauchy_m : ∀ m : ℕ, (m : ℝ) * ‖sliceCoeff F k v‖ ≤ 1 := fun m ↦ by
      have hasymp : (fun ζ : ℂ ↦ F^[m] (ζ • v) -
            (ζ • v + (ζ ^ k) • ((m : ℂ) • sliceCoeff F k v))) =o[𝓝 0]
          (fun ζ : ℂ ↦ ‖ζ‖ ^ k) :=
        (iterate_slice_isLittleO hk_spec.1 hF_diff hF_maps hF0 hv_ball1 hF_little m).congr'
          (Eventually.of_forall fun ζ ↦ by dsimp only; rw [smul_comm (m : ℂ) (ζ ^ k)])
          EventuallyEq.rfl
      have hbound : ∀ ζ ∈ closedBall (0 : ℂ) 1, ‖F^[m] (ζ • v)‖ ≤ 1 := fun ζ hζ ↦ by
        have hζv : ζ • v ∈ ball (0 : E) 1 := by
          rw [mem_closedBall_zero_iff] at hζ; rw [mem_ball_zero_iff] at hv_ball1 ⊢; rw [norm_smul]
          exact (mul_le_mul_of_nonneg_right hζ (norm_nonneg v)).trans_lt (by simpa using hv_ball1)
        exact (mem_ball_zero_iff.mp ((hF_maps.iterate m) hζv)).le
      simpa [norm_smul, Complex.norm_natCast] using cauchy_coeff_norm_le_of_isLittleO hk_spec.1
        (slice_differentiableOn (hiter_diff m) hv_ball1) hbound hasymp
    have hpos : 0 < ‖sliceCoeff F k v‖ := norm_pos_iff.mpr hv_ne
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ‖sliceCoeff F k v‖)
    linarith [(div_lt_iff₀ hpos).mp hm, hcauchy_m m]
  have hF_small : ∀ x ∈ ball (0 : E) (1 / 8), F x = x := fun x hx ↦ by
    let y : E := (2 : ℂ) • x
    have hy4 : y ∈ ball (0 : E) (1 / 4) := by
      rw [mem_ball_zero_iff] at hx ⊢; rw [norm_smul, Complex.norm_ofNat]; linarith
    have hy1 : y ∈ ball (0 : E) 1 := ball_subset_ball (by norm_num) hy4
    have hsum := sliceCoeff_hasSum hF_diff hy1 (ζ := (1 / 2 : ℂ)) (by norm_num)
    rw [show (1 / 2 : ℂ) • y = x by simp [y, smul_smul]] at hsum
    have hsingle : HasSum (fun n : ℕ ↦ ((1 / 2 : ℂ) ^ n) • sliceCoeff F n y) x := by
      have hs := hasSum_single (f := fun n : ℕ ↦ ((1 / 2 : ℂ) ^ n) • sliceCoeff F n y) 1
        fun n hn ↦ by
          rcases eq_or_ne n 0 with rfl | hn0
          · simp [sliceCoeff_zero hF_diff hF0 hy1]
          · simp [ha_zero n (by omega) y hy4]
      simpa [y, sliceCoeff_one hF_diff hF_fderiv hy1, smul_smul] using hs
    exact hsum.unique hsingle
  intro z hz
  rcases eq_or_ne z 0 with rfl | hz0
  · exact hF0
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    let R : ℝ := 1 / ‖z‖
    have hR_gt_one : 1 < R := (one_lt_div hz_pos).mpr (mem_ball_zero_iff.mp hz)
    let φ : ℂ → E := fun ζ ↦ F (ζ • z) - ζ • z
    have hφ_diff : DifferentiableOn ℂ φ (ball 0 R) := fun ζ hζ ↦ by
      have hmem : ζ • z ∈ ball (0 : E) 1 := by
        rw [mem_ball_zero_iff] at hζ ⊢; rw [norm_smul]; exact (lt_div_iff₀ hz_pos).mp hζ
      exact (((hF_diff.differentiableAt (isOpen_ball.mem_nhds hmem)).comp ζ
        (differentiableAt_id.smul_const z)).sub
        (differentiableAt_id.smul_const z)).differentiableWithinAt
    have hφ_ev : φ =ᶠ[𝓝 (0 : ℂ)] 0 := by
      filter_upwards [ball_mem_nhds (0 : ℂ) (div_pos (by norm_num : (0 : ℝ) < 1 / 8) hz_pos)]
        with ζ hζ
      rw [mem_ball_zero_iff] at hζ
      have hmem8 : ζ • z ∈ ball (0 : E) (1 / 8) := by
        rw [mem_ball_zero_iff, norm_smul]; exact (lt_div_iff₀ hz_pos).mp hζ
      dsimp only [φ, Pi.zero_apply]; rw [hF_small (ζ • z) hmem8, sub_self]
    have h1_mem : (1 : ℂ) ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, norm_one]; exact hR_gt_one
    have hφ1 := (hφ_diff.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) R).isPreconnected (mem_ball_self (zero_lt_one.trans hR_gt_one))
      hφ_ev h1_mem
    dsimp only [φ, Pi.zero_apply] at hφ1; rw [one_smul] at hφ1; exact sub_eq_zero.mp hφ1

private lemma eq_fderiv_zero_on_unitBall_of_circle_homog
    {f : E → E} (hf_diff : DifferentiableOn ℂ f (ball 0 1))
    (hcirc_eq : ∀ w ∈ ball (0 : E) 1, ∀ c : ℂ, ‖c‖ = 1 → f (c • w) = c • f w) :
    ∀ z ∈ ball (0 : E) 1, f z = fderiv ℂ f 0 z := fun z hz ↦ by
  let h : ℂ → E := fun ζ ↦ f (ζ • z)
  have hh_deriv : HasDerivAt h (fderiv ℂ f 0 z) 0 := by
    have hf0 : HasFDerivAt f (fderiv ℂ f 0) ((0 : ℂ) • z) := by
      rw [zero_smul]; exact (hf_diff.differentiableAt (ball_mem_nhds 0 zero_lt_one)).hasFDerivAt
    exact hf0.comp_hasDerivAt 0 (by simpa using (hasDerivAt_id (0 : ℂ)).smul_const z)
  let k : ℂ → E := fun ζ ↦ h ζ - ζ • f z
  have hk_diff : DifferentiableOn ℂ k (closedBall 0 1) :=
    (slice_differentiableOn hf_diff hz).sub (differentiable_id.smul_const (f z)).differentiableOn
  have hk_ball : ∀ w ∈ ball (0 : ℂ) 1, k w = 0 := fun w hw ↦ by
    have hcauchy := hk_diff.circleIntegral_sub_inv_smul hw
    have hcongr : EqOn (fun ζ : ℂ ↦ (ζ - w)⁻¹ • k ζ) (fun _ ↦ 0) (sphere (0 : ℂ) 1) :=
      fun ζ hζ ↦ by
        dsimp only [k, h]; rw [hcirc_eq z hz ζ (by simpa using hζ), sub_self, smul_zero]
    rw [circleIntegral.integral_congr zero_le_one hcongr] at hcauchy
    simp only [circleIntegral, smul_zero, intervalIntegral.integral_zero] at hcauchy
    exact (smul_eq_zero.mp hcauchy.symm).resolve_left Complex.two_pi_I_ne_zero
  have hk_deriv0 : HasDerivAt k (fderiv ℂ f 0 z - f z) 0 :=
    hh_deriv.sub (by simpa using (hasDerivAt_id (0 : ℂ)).smul_const (f z))
  have hk_deriv_zero : HasDerivAt k 0 0 := (hasDerivAt_const (0 : ℂ) (0 : E)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (ball_mem_nhds 0 zero_lt_one) hk_ball)
  exact (sub_eq_zero.mp (hk_deriv0.unique hk_deriv_zero)).symm

/-- Every origin-fixing biholomorphic automorphism `h` of the open unit ball `Metric.ball (0 : E) 1`
in a complex Banach space `E` agrees on `Metric.ball (0 : E) 1` with a surjective `ℂ`-linear
isometry `L : E ≃ₗᵢ[ℂ] E`. -/
theorem exists_linearIsometryEquiv_of_isBiholomorphicOn_unitBall_zero
    {h : E → E}
    (hh : Complex.IsBiholomorphicOn h (Metric.ball 0 1) (Metric.ball 0 1))
    (hh0 : h 0 = 0) :
    ∃ L : E ≃ₗᵢ[ℂ] E, ∀ x ∈ Metric.ball (0 : E) 1, h x = L x := by
  obtain ⟨hh_diff, hbij, g, hg_diff, hleft, hright⟩ := Complex.isBiholomorphicOn_iff.mp hh
  have hg_maps : MapsTo g (ball 0 1) (ball 0 1) := fun w hw ↦ by
    obtain ⟨z, hz, rfl⟩ := hbij.surjOn hw; simpa only [hleft hz] using hz
  have h0_mem : (0 : E) ∈ ball (0 : E) 1 := mem_ball_self zero_lt_one
  have hg0 : g 0 = 0 := by simpa only [hh0] using hleft h0_mem
  let L₀ : E ≃L[ℂ] E := Complex.fderivEquivOfOpen isOpen_ball isOpen_ball hbij.mapsTo hg_maps
    hleft hright hh_diff hg_diff h0_mem
  have hL₀_apply : ∀ v : E, L₀ v = fderiv ℂ h 0 v := fun v ↦
    Complex.fderivEquivOfOpen_apply isOpen_ball isOpen_ball hbij.mapsTo hg_maps hleft hright
      hh_diff hg_diff h0_mem v
  have hL₀_symm_apply : ∀ w : E, L₀.symm w = fderiv ℂ g 0 w := fun w ↦ by
    simpa only [hh0] using Complex.fderivEquivOfOpen_symm_apply isOpen_ball isOpen_ball
      hbij.mapsTo hg_maps hleft hright hh_diff hg_diff h0_mem w
  have hcirc : ∀ z ∈ ball (0 : E) 1, ∀ c : ℂ, ‖c‖ = 1 → h (c • z) = c • h z := by
    intro z hz c hc
    have hc_ne : c ≠ 0 := fun h0 ↦ by simp [h0] at hc
    have hcinv_norm : ‖c⁻¹‖ = 1 := by rw [norm_inv, hc, inv_one]
    have hsmul_ball : ∀ {s : ℂ}, ‖s‖ = 1 → MapsTo (fun y : E ↦ s • y) (ball 0 1) (ball 0 1) :=
      fun hs y hy ↦ by rw [mem_ball_zero_iff] at hy ⊢; rw [norm_smul, hs, one_mul]; exact hy
    let Lc : E →L[ℂ] E := c • ContinuousLinearMap.id ℂ E
    let Lcinv : E →L[ℂ] E := c⁻¹ • ContinuousLinearMap.id ℂ E
    let F : E → E := fun x ↦ g (c⁻¹ • h (c • x))
    have hF_diff : DifferentiableOn ℂ F (ball 0 1) := by
      have hd1 : DifferentiableOn ℂ (fun x : E ↦ h (c • x)) (ball 0 1) :=
        hh_diff.comp Lc.differentiable.differentiableOn (hsmul_ball hc)
      have hd2 : DifferentiableOn ℂ (fun x : E ↦ c⁻¹ • h (c • x)) (ball 0 1) :=
        Lcinv.differentiable.differentiableOn.comp hd1 fun x hx ↦ hbij.mapsTo (hsmul_ball hc hx)
      exact hg_diff.comp hd2 fun x hx ↦ hsmul_ball hcinv_norm (hbij.mapsTo (hsmul_ball hc hx))
    have hF_fderiv : fderiv ℂ F 0 = ContinuousLinearMap.id ℂ E := by
      have hd2 : HasFDerivAt h (fderiv ℂ h 0) (c • (0 : E)) := by
        rw [smul_zero]; exact (hh_diff.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasFDerivAt
      have hd4 : HasFDerivAt g (fderiv ℂ g 0) (c⁻¹ • h (c • (0 : E))) := by
        rw [smul_zero, hh0, smul_zero]
        exact (hg_diff.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasFDerivAt
      have hfd := (hd4.comp 0 (Lcinv.hasFDerivAt.comp 0 (hd2.comp 0 Lc.hasFDerivAt))).fderiv
      change fderiv ℂ F 0 = _ at hfd; rw [hfd]
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, Lc, Lcinv,
        FunLike.coe_smul, Pi.smul_apply, map_smul, smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
      rw [← hL₀_apply v, ← hL₀_symm_apply (L₀ v), L₀.symm_apply_apply]
    have hFz := cartan_uniqueness_unitBall hF_diff
      (fun x hx ↦ hg_maps (hsmul_ball hcinv_norm (hbij.mapsTo (hsmul_ball hc hx))))
      (by simp [F, hh0, hg0]) hF_fderiv hz
    have hFz' : g (c⁻¹ • h (c • z)) = z := hFz
    have happ : h (g (c⁻¹ • h (c • z))) = h z := congrArg h hFz'
    rw [hright (hsmul_ball hcinv_norm (hbij.mapsTo (hsmul_ball hc hz)))] at happ
    have happ' : c⁻¹ • h (c • z) = h z := happ
    calc h (c • z) = c • (c⁻¹ • h (c • z)) := by rw [smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
      _ = c • h z := by rw [happ']
  have hh_lin := eq_fderiv_zero_on_unitBall_of_circle_homog hh_diff hcirc
  have hnorm_L₀ := Complex.norm_eq_of_bijOn_ball L₀
    (hbij.congr fun z hz ↦ (hh_lin z hz).trans (hL₀_apply z).symm)
  refine ⟨{ L₀.toLinearEquiv with norm_map' := hnorm_L₀ }, fun x hx ↦ ?_⟩
  change h x = L₀ x; rw [hL₀_apply, hh_lin x hx]

end BanachBallRigidity


end Papers.arxiv_2210_16759
