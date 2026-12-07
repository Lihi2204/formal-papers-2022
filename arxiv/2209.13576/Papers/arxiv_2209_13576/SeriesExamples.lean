module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Chaouchi, M. Kostić, D. Velinov,
   "Metrical almost periodicity: Levitan and Bebutov concepts", arXiv:2209.13576,
   https://arxiv.org/abs/2209.13576. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2209_13576.Defs

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Series, `c₀`, and Evolution-Kernel Examples (Examples 2.3, 2.7, and 2.8)

Formalization of the Haraux–Souplet function and weighted semi-periodic series
(`Example 2.3`), the bounded uniformly continuous `c₀`-valued function
failing uniform Poisson stability (`Example 2.7`), and the evolution-family
kernel Levitan normality theorem via Banach–Steinhaus (`Example 2.8`) from
Section 2 of B. Chaouchi, M. Kostić, and D. Velinov (`arXiv:2209.13576v1`).

## Main declarations

- `harauxSoupletFun`, `harauxSoupletFun_levitanSemiPeriodic`,
  `continuous_isLevitanSemiPeriodic_weighted`, `tsum_trigPoly_isLevitanSemiPeriodic_weighted`:
  Haraux–Souplet function and weighted semi-periodicity (`Example 2.3`).
- `kuchiFun`, `not_tendsto_kuchiFun_zero`, `not_isUniformlyPoissonStable_kuchiFun`: bounded
  uniformly continuous `c₀`-valued function failing uniform Poisson stability (`Example 2.7`).
- `evoKernelFun`, `evoKernelFun_isLevitanNormal`: evolution-family kernel normality via
  Banach–Steinhaus (`Example 2.8`).

## Source correspondence

- `main.tex` lines 274–286 and 346–375.
-/

public section

namespace Papers.arxiv_2209_13576

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

section Helpers

private def euclidOne (s : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ s
private lemma euclidOne_apply (s : ℝ) (j : Fin 1) : euclidOne s j = s := rfl
private lemma euclidOne_zero_eq (x : EuclideanSpace ℝ (Fin 1)) : euclidOne (x 0) = x := by
  ext j; rw [Subsingleton.elim j 0]; rfl
private lemma euclidOne_sub (a b : ℝ) : euclidOne (a - b) = euclidOne a - euclidOne b := by
  ext j; rfl
private lemma norm_euclidOne (s : ℝ) : ‖euclidOne s‖ = |s| := by
  rw [EuclideanSpace.norm_eq]; simp [euclidOne, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
private lemma continuous_euclidOne : Continuous euclidOne := by
  rw [continuous_iff_continuousAt]; intro s; rw [Metric.continuousAt_iff]; intro ε hε
  exact ⟨ε, hε, fun {t} ht ↦ by
    simpa [dist_eq_norm, ← euclidOne_sub, norm_euclidOne, Real.dist_eq] using ht⟩

private noncomputable def euclidOneEquiv : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun t := t 0
  invFun s := euclidOne s
  left_inv t := euclidOne_zero_eq t
  right_inv _ := rfl
  map_add' _ _ := by simp only [PiLp.add_apply]
  map_smul' _ _ := by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
  norm_map' t := by
    change ‖t 0‖ = ‖t‖
    rw [Real.norm_eq_abs, EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private lemma euclidOneEquiv_apply (t : EuclideanSpace ℝ (Fin 1)) : euclidOneEquiv t = t 0 := rfl

private lemma compact_proj_coord_le {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) : ∃ R : ℝ, 0 < R ∧ ∀ t ∈ K, ∀ j, |t j| ≤ R := by
  rcases hK.isBounded.subset_closedBall 0 with ⟨R₀, hR₀⟩
  refine ⟨max R₀ 1, by positivity, fun t ht j ↦ ?_⟩
  have hnorm : ‖t‖ ≤ max R₀ 1 := (mem_closedBall_zero_iff.mp (hR₀ ht)).trans (le_max_left _ _)
  simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le t j).trans hnorm

private lemma pseudonorm_congr {α : Type*} (P : NonnegPseudometricSpace α) {g₁ g₂ : α → ℝ≥0}
    (h : g₁ = g₂) (hg₁ : g₁ ∈ P.carrier) (hg₂ : g₂ ∈ P.carrier) :
    pseudonorm P g₁ hg₁ = pseudonorm P g₂ hg₂ := by subst h; rfl

end Helpers

/-! ### 1. Example 2.3: Haraux–Souplet and Weighted Semi-Periodic Functions (`main.tex:274–286`)
-/

section HarauxSoupletAndWeighted
variable {n : ℕ}

/-- Haraux–Souplet series `f(t) = ∑_{m=1}^∞ (1/m) sin²(t / 2^m)` (`Example 2.3`). -/
noncomputable def harauxSoupletFun (t : ℝ) : ℝ :=
  ∑' m : ℕ, (1 / ((m : ℝ) + 1)) * (Real.sin (t / 2 ^ (m + 1))) ^ 2

theorem harauxSoupletFun_def : harauxSoupletFun = fun t : ℝ ↦
    ∑' m : ℕ, (1 / ((m : ℝ) + 1)) * (Real.sin (t / 2 ^ (m + 1))) ^ 2 := by rfl

@[simp] theorem harauxSoupletFun_apply (t : ℝ) :
    harauxSoupletFun t = ∑' m : ℕ, (1 / ((m : ℝ) + 1)) * (Real.sin (t / 2 ^ (m + 1))) ^ 2 := by
  rfl

private lemma harauxSouplet_term_le {R t : ℝ} (hR : |t| ≤ R) (m : ℕ) :
    (1 / ((m : ℝ) + 1)) * (Real.sin (t / 2 ^ (m + 1))) ^ 2 ≤ (R ^ 2 / 4) * (1 / 4 : ℝ) ^ m := by
  have hc : (1 / ((m : ℝ) + 1)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hs : (Real.sin (t / 2 ^ (m + 1))) ^ 2 ≤ (t / 2 ^ (m + 1)) ^ 2 := by
    simpa [sq_abs] using sq_le_sq.mpr (Real.abs_sin_le_abs (x := t / 2 ^ (m + 1)))
  have hsq : t ^ 2 ≤ R ^ 2 := by nlinarith [abs_le.mp hR]
  have hpow : (R / 2 ^ (m + 1)) ^ 2 = (R ^ 2 / 4) * (1 / 4 : ℝ) ^ m := by
    rw [div_pow, pow_succ _ m, mul_pow, ← pow_mul, mul_comm m 2, pow_mul, one_div, inv_pow]
    norm_num; ring
  calc (1 / ((m : ℝ) + 1)) * (Real.sin (t / 2 ^ (m + 1))) ^ 2 ≤ (t / 2 ^ (m + 1)) ^ 2 :=
        (mul_le_mul hc hs (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = t ^ 2 / (2 ^ (m + 1)) ^ 2 := div_pow _ _ _
    _ ≤ R ^ 2 / (2 ^ (m + 1)) ^ 2 := div_le_div_of_nonneg_right hsq (by positivity)
    _ = (R ^ 2 / 4) * (1 / 4 : ℝ) ^ m := by rw [← div_pow, hpow]

private lemma summable_harauxSoupletFun (t : ℝ) :
    Summable (fun m : ℕ ↦ (1 / ((m : ℝ) + 1)) * (Real.sin (t / 2 ^ (m + 1))) ^ 2) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ harauxSouplet_term_le le_rfl m)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)

theorem harauxSoupletFun_nonneg (t : ℝ) : 0 ≤ harauxSoupletFun t :=
  tsum_nonneg fun _ ↦ by positivity

theorem continuous_harauxSoupletFun : Continuous harauxSoupletFun := by
  rw [continuous_iff_continuousAt]; intro t₀
  let R : ℝ := |t₀| + 1
  have hcont_ball : ContinuousOn harauxSoupletFun (ball t₀ 1) := by
    rw [harauxSoupletFun_def, continuousOn_iff_continuous_domRestrict]
    refine continuous_tsum (u := fun m : ℕ ↦ (R ^ 2 / 4) * (1 / 4 : ℝ) ^ m)
      (fun m ↦ by fun_prop)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
      fun m ⟨t, ht⟩ ↦ ?_
    have htR : |t| ≤ R := by
      have : |t - t₀| < 1 := by simpa [Real.dist_eq] using mem_ball.mp ht
      linarith [abs_sub_abs_le_abs_sub t t₀]
    rw [Real.norm_of_nonneg (by positivity)]; exact harauxSouplet_term_le htR m
  exact hcont_ball.continuousAt (Metric.ball_mem_nhds t₀ zero_lt_one)

/-- Weighted Levitan semi-periodicity of `harauxSoupletFun` for every `ε₀ : ℝ` (`Example 2.3`,
`main.tex:275–281`). -/
theorem harauxSoupletFun_levitanSemiPeriodic {ε₀ : ℝ} :
    IsLevitanSemiRhoPeriodic (univ : Set (EuclideanSpace ℝ (Fin 1))) id (idRel ℝ)
      (fun K _ _ ↦ Real.toNNReal ((sSup ((‖·‖) '' K) + 1) ^ (-2 - ε₀)))
      ({univ} : Set (Set PUnit)) (fun K _ ↦ supContinuousPseudometric univ K)
      (fun (t : EuclideanSpace ℝ (Fin 1)) (_ : PUnit) ↦ harauxSoupletFun (t 0)) := by
  refine isLevitanSemiRhoPeriodic_iff.mpr fun B hB K hK ↦ ?_; subst hB
  set R : ℝ := sSup ((‖·‖) '' K) + 1
  have hR_pos : 0 < R := by
    have : 0 ≤ sSup ((‖·‖) '' K) := Real.sSup_nonneg fun _ ⟨t, _, ht⟩ ↦ ht ▸ norm_nonneg t
    linarith
  have ht_le_R : ∀ t ∈ K, |t 0| ≤ R := fun t ht ↦ by
    have hle : ‖t‖ ≤ sSup ((‖·‖) '' K) :=
      le_csSup (hK.isCompact.image continuous_norm).bddAbove ⟨t, ht, rfl⟩
    have h0 : |t 0| ≤ ‖t‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le t 0
    linarith
  let P : ℕ → EuclideanSpace ℝ (Fin 1) → PUnit → ℝ := fun k t _ ↦
    ∑ m ∈ Finset.range k, (1 / ((m : ℝ) + 1)) * (Real.sin (t 0 / 2 ^ (m + 1))) ^ 2
  have hper : ∀ k, IsRhoPeriodic (univ : Set (EuclideanSpace ℝ (Fin 1))) (idRel ℝ) (P k) :=
    fun k ↦ isRhoPeriodic_iff.mpr ⟨euclidOne (2 ^ k * Real.pi),
      isOmegaRhoPeriodic_iff.mpr ⟨fun h ↦ by
        have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h
        simp only [euclidOne_apply, PiLp.zero_apply] at h0
        exact absurd h0 (mul_pos (by positivity) Real.pi_pos).ne', by simp,
      (by fun_prop :
        Continuous fun x : EuclideanSpace ℝ (Fin 1) × PUnit ↦ P k x.1 x.2).continuousOn,
      fun t _ _ ↦ by
        rw [mem_relImage_iff, mem_idRel_iff]
        dsimp only [P]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hdiv : (t + euclidOne (2 ^ k * Real.pi)) 0 / 2 ^ (m + 1) =
            t 0 / 2 ^ (m + 1) + ((2 ^ (k - (m + 1)) : ℕ) : ℝ) * Real.pi := by
          simp only [PiLp.add_apply, euclidOne_apply, add_div, Nat.cast_pow, Nat.cast_ofNat]
          have hm_le : m + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hm)
          have hpow_eq : (2 : ℝ) ^ k / (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (k - (m + 1)) := by
            rw [div_eq_iff (by positivity : (2 : ℝ) ^ (m + 1) ≠ 0), ← pow_add,
              Nat.sub_add_cancel hm_le]
          rw [mul_div_right_comm, hpow_eq]
        rw [hdiv, Real.sin_add_nat_mul_pi, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq,
          one_pow, one_mul]⟩⟩
  have _ : CompactSpace ↥(K ∩ univ) :=
    isCompact_iff_compactSpace.mp (hK.isCompact.inter_right isClosed_univ)
  have hmem : ∀ k x, weightedPhiDiff id (fun _ : ↥(K ∩ univ) ↦ Real.toNNReal (R ^ (-2 - ε₀)))
      (P k · x) (fun s ↦ harauxSoupletFun (s 0)) ∈ (supContinuousPseudometric univ K).carrier :=
    fun k _ ↦ mem_supContinuousPseudometric_of_compact.mpr (by
      have heq : weightedPhiDiff id (fun _ : ↥(K ∩ univ) ↦ Real.toNNReal (R ^ (-2 - ε₀)))
          (P k · PUnit.unit) (fun s ↦ harauxSoupletFun (s 0)) = fun t ↦
          Real.toNNReal (R ^ (-2 - ε₀)) * ‖P k t.1 PUnit.unit - harauxSoupletFun (t.1 0)‖₊ := by
        ext; simp
      rw [heq]
      have hPcont : Continuous (fun s : EuclideanSpace ℝ (Fin 1) ↦ P k s PUnit.unit) := by
        fun_prop
      exact continuous_const.mul (continuous_nnNorm.comp ((hPcont.comp continuous_subtype_val).sub
        (continuous_harauxSoupletFun.comp ((PiLp.continuous_apply 2 _ 0).comp
          continuous_subtype_val)))))
  refine ⟨P, hper, approximatesOnCompact_iff.mpr
    ⟨hmem, tendsto_supPseudonormOn_zero_iff.mpr fun ε hε ↦ ?_⟩⟩
  have hlim :
      Tendsto (fun k : ℕ ↦ R ^ (-2 - ε₀) * (R ^ 2 / 3) * (1 / 4 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)).const_mul (R ^ (-2 - ε₀) * (R ^ 2 / 3))
  rcases eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε)) with ⟨k₀, hk₀⟩
  refine ⟨k₀, fun k hk x _ ↦ ?_⟩
  have hbound : ∀ t : ↥(K ∩ univ), (weightedPhiDiff id (fun _ : ↥(K ∩ univ) ↦
      Real.toNNReal (R ^ (-2 - ε₀))) (P k · x) (fun s ↦ harauxSoupletFun (s 0)) t : ℝ) ≤
      R ^ (-2 - ε₀) * (R ^ 2 / 3) * (1 / 4 : ℝ) ^ k := fun t ↦ by
    rw [weightedPhiDiff_apply, id_eq, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity),
      coe_nnNorm, Real.norm_eq_abs]
    have hsplit := (summable_harauxSoupletFun (t.1 0)).sum_add_tsum_nat_add k
    rw [← harauxSoupletFun_apply] at hsplit
    have htail : harauxSoupletFun (t.1 0) - P k t.1 PUnit.unit =
        ∑' m : ℕ, (1 / ((↑(m + k) : ℝ) + 1)) * (Real.sin (t.1 0 / 2 ^ (m + k + 1))) ^ 2 := by
      have : ∑ i ∈ Finset.range k,
          (1 / ((i : ℝ) + 1)) * (Real.sin (t.1 0 / 2 ^ (i + 1))) ^ 2 = P k t.1 PUnit.unit := rfl
      linarith
    have htsum_le := ((summable_harauxSoupletFun (t.1 0)).comp_injective
      (add_left_injective k)).tsum_le_tsum
      (fun m ↦ (harauxSouplet_term_le (ht_le_R t.1 t.2.1) (m + k)).trans_eq
        (by rw [pow_add]; ring))
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left
        ((R ^ 2 / 4) * (1 / 4 : ℝ) ^ k))
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)]
      at htsum_le
    have htsum_le' :
        ∑' m : ℕ, (1 / ((↑(m + k) : ℝ) + 1)) * (Real.sin (t.1 0 / 2 ^ (m + k + 1))) ^ 2 ≤
          (R ^ 2 / 3) * (1 / 4 : ℝ) ^ k :=
      htsum_le.trans_eq (by norm_num; ring)
    rw [abs_sub_comm, abs_of_nonneg (htail ▸ tsum_nonneg fun _ ↦ by positivity), htail]
    exact (mul_le_mul_of_nonneg_left htsum_le' (by positivity)).trans_eq (by ring)
  exact ((pseudonorm_supBoundedPseudometric_le_iff (hmem k x) (by positivity)).mpr
    hbound).trans_lt (hk₀ k hk)

/-- Any continuous function `F : ℝ^n → ℂ` (`n ≥ 1`) is Levitan semi-`I`-periodic for every weight
family `𝔽` and `supContinuousPseudometric` (`Example 2.3`, `main.tex:282–285`). -/
theorem continuous_isLevitanSemiPeriodic_weighted [NeZero n]
    (𝔽 : CompactWeightFamily (univ : Set (EuclideanSpace ℝ (Fin n))))
    {F : EuclideanSpace ℝ (Fin n) → ℂ} (hF : Continuous F) :
    IsLevitanSemiRhoPeriodic (univ : Set (EuclideanSpace ℝ (Fin n))) id (idRel ℂ) 𝔽
      ({univ} : Set (Set PUnit)) (fun K _ ↦ supContinuousPseudometric univ K)
      (fun t _ ↦ F t) := by
  refine isLevitanSemiRhoPeriodic_iff.mpr fun B hB K hK ↦ ?_; subst hB
  rcases compact_proj_coord_le hK.isCompact with ⟨R, hR, hKR⟩
  let i₀ : Fin n := ⟨0, NeZero.pos n⟩
  let ψ : ℝ → ℝ := fun u ↦ (2 * R / Real.pi) * Real.arcsin (Real.sin (Real.pi * u / (2 * R)))
  have hψ_per : ∀ u : ℝ, ψ (u + 4 * R) = ψ u := fun u ↦ by
    have harg : Real.pi * (u + 4 * R) / (2 * R) = Real.pi * u / (2 * R) + 2 * Real.pi := by
      field_simp [hR.ne']; ring
    simp only [ψ, harg, Real.sin_add_two_pi]
  have hψ_id : ∀ u : ℝ, |u| ≤ R → ψ u = u := fun u hu ↦ by
    have h1 : -(Real.pi / 2) ≤ Real.pi * u / (2 * R) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [Real.pi_pos, (abs_le.mp hu).1]
    have h2 : Real.pi * u / (2 * R) ≤ Real.pi / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos, (abs_le.mp hu).2]
    dsimp [ψ]; rw [Real.arcsin_sin h1 h2]; field_simp [hR.ne', Real.pi_ne_zero]
  let ω : EuclideanSpace ℝ (Fin n) := (4 * R) • EuclideanSpace.single i₀ (1 : ℝ)
  let P : EuclideanSpace ℝ (Fin n) → PUnit → ℂ := fun t _ ↦
    F (t + (ψ (t i₀) - t i₀) • EuclideanSpace.single i₀ (1 : ℝ))
  have hP_cont : Continuous (fun t ↦ P t PUnit.unit) :=
    hF.comp (continuous_id.add ((((by fun_prop : Continuous ψ).comp
      (PiLp.continuous_apply 2 _ i₀)).sub (PiLp.continuous_apply 2 _ i₀)).smul continuous_const))
  have hω_ne : ω ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i₀) h
    simp only [ω, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, EuclideanSpace.single,
      PiLp.single_apply, ite_true, mul_one] at h0
    linarith
  have hP_per : IsRhoPeriodic (univ : Set (EuclideanSpace ℝ (Fin n))) (idRel ℂ) P :=
    isRhoPeriodic_iff.mpr ⟨ω, isOmegaRhoPeriodic_iff.mpr ⟨hω_ne, by simp,
      (hP_cont.comp continuous_fst).continuousOn, fun t _ _ ↦ by
        rw [mem_relImage_iff, mem_idRel_iff]; refine congrArg F ?_
        have harg : (t + ω) i₀ = t i₀ + 4 * R := by
          simp [ω, EuclideanSpace.single, PiLp.add_apply]
        rw [harg, hψ_per (t i₀)]
        ext j; by_cases hj : j = i₀
        · subst hj; simp [ω, EuclideanSpace.single]
        · simp [ω, EuclideanSpace.single, hj]⟩⟩
  have hzero_diff : ∀ x, weightedPhiDiff id (𝔽 K hK) (P · x) (fun t ↦ F t) = 0 := fun x ↦ by
    ext t; simp [P, hψ_id (t.1 i₀) (hKR t.1 t.2.1 i₀)]
  have hmem : ∀ (k : ℕ) x, weightedPhiDiff id (𝔽 K hK) (P · x) (fun t ↦ F t) ∈
      (supContinuousPseudometric univ K).carrier := fun _ x ↦ by
    rw [hzero_diff x]; exact (supContinuousPseudometric univ K).zero_mem
  refine ⟨fun _ ↦ P, fun _ ↦ hP_per, approximatesOnCompact_iff.mpr
    ⟨hmem, tendsto_supPseudonormOn_zero_iff.mpr fun ε hε ↦ ⟨0, fun k _ x _ ↦ ?_⟩⟩⟩
  rw [pseudonorm_congr (supContinuousPseudometric univ K) (hzero_diff x) (hmem k x)
    (supContinuousPseudometric univ K).zero_mem, pseudonorm_zero]
  exact hε

/-- Weighted infinite series `t ↦ ∑' m, P_term m t` of trigonometric polynomials with continuous
pointwise-summable sum is Levitan semi-`I`-periodic for every positive compact weight family `c`
(`Example 2.3`, `main.tex:282–285`). -/
theorem tsum_trigPoly_isLevitanSemiPeriodic_weighted [NeZero n]
    {P_term : ℕ → EuclideanSpace ℝ (Fin n) → ℂ}
    (_hP : ∀ m, IsTrigPoly univ (fun t (_ : PUnit) ↦ P_term m t))
    (_hsum : ∀ t, Summable (fun m ↦ P_term m t))
    (hF : Continuous (fun t ↦ ∑' m, P_term m t))
    (c : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompactInter univ K → ℝ≥0)
    (_hc : ∀ K (hK : IsCompactInter univ K), 0 < c K hK) :
    IsLevitanSemiRhoPeriodic (univ : Set (EuclideanSpace ℝ (Fin n))) id (idRel ℂ)
      (fun K hK _ ↦ c K hK) ({univ} : Set (Set PUnit))
      (fun K _ ↦ supContinuousPseudometric univ K) (fun t _ ↦ ∑' m, P_term m t) :=
  continuous_isLevitanSemiPeriodic_weighted _ hF

end HarauxSoupletAndWeighted

/-! ### 2. Example 2.7: Bounded `c₀`-Valued Function Failing Uniform Poisson Stability
(`main.tex:346–365`) -/

section KuchiExample

private lemma kuchi_aux_bound (u v : ℝ) :
    |4 * u ^ 2 / (u ^ 2 + 1) ^ 2 - 4 * v ^ 2 / (v ^ 2 + 1) ^ 2| ≤ 4 * |u - v| := by
  have hu1 : 0 < u ^ 2 + 1 := by positivity
  have hv1 : 0 < v ^ 2 + 1 := by positivity
  have hid : 4 * u ^ 2 / (u ^ 2 + 1) ^ 2 - 4 * v ^ 2 / (v ^ 2 + 1) ^ 2 =
      4 * (u - v) * (u + v) * (1 - u ^ 2 * v ^ 2) / ((u ^ 2 + 1) ^ 2 * (v ^ 2 + 1) ^ 2) := by
    field_simp [hu1.ne', hv1.ne']; ring
  rw [hid, abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4),
    abs_of_pos (by positivity : 0 < (u ^ 2 + 1) ^ 2 * (v ^ 2 + 1) ^ 2)]
  have h1 : |1 - u ^ 2 * v ^ 2| ≤ (u ^ 2 + 1) * (v ^ 2 + 1) := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg u, sq_nonneg v]
  have h2 : |u + v| ≤ (u ^ 2 + 1) * (v ^ 2 + 1) := by
    have hu : |u| ≤ (u ^ 2 + 1) / 2 := by nlinarith [sq_nonneg (|u| - 1), sq_abs u]
    have hv : |v| ≤ (v ^ 2 + 1) / 2 := by nlinarith [sq_nonneg (|v| - 1), sq_abs v]
    exact (abs_add_le u v).trans (by nlinarith [sq_nonneg u, sq_nonneg v])
  have hprod : |u + v| * |1 - u ^ 2 * v ^ 2| ≤ (u ^ 2 + 1) ^ 2 * (v ^ 2 + 1) ^ 2 := by
    nlinarith [mul_le_mul h2 h1 (abs_nonneg _) (by positivity)]
  have hnum : 4 * |u - v| * |u + v| * |1 - u ^ 2 * v ^ 2| ≤
      4 * |u - v| * ((u ^ 2 + 1) ^ 2 * (v ^ 2 + 1) ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 4 * |u - v|)]
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq
    (mul_div_cancel_right₀ _ (by positivity))

/-- `c₀`-valued function `f(t) = (4 n² t² / (t² + n²)²)_{n ≥ 1}` (`Example 2.7`,
`main.tex:347–350`). -/
noncomputable def kuchiFun (t : ℝ) : ZeroAtInftyContinuousMap ℕ ℂ where
  toFun n := ((4 * ((n : ℝ) + 1) ^ 2 * t ^ 2 / (t ^ 2 + ((n : ℝ) + 1) ^ 2) ^ 2 : ℝ) : ℂ)
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun n : ℕ ↦ 4 * t ^ 2 / ((n : ℝ) + 1) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hden : ((n : ℝ) + 1) ^ 4 ≤ (t ^ 2 + ((n : ℝ) + 1) ^ 2) ^ 2 := by
      have : ((n : ℝ) + 1) ^ 2 ≤ t ^ 2 + ((n : ℝ) + 1) ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
      simpa [← pow_mul] using pow_le_pow_left₀ (by positivity) this 2
    calc 4 * ((n : ℝ) + 1) ^ 2 * t ^ 2 / (t ^ 2 + ((n : ℝ) + 1) ^ 2) ^ 2 ≤
          4 * ((n : ℝ) + 1) ^ 2 * t ^ 2 / ((n : ℝ) + 1) ^ 4 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = 4 * t ^ 2 / ((n : ℝ) + 1) ^ 2 := by
        field_simp [(by positivity : (0 : ℝ) < (n : ℝ) + 1)]

@[simp] theorem kuchiFun_apply (t : ℝ) (n : ℕ) :
    kuchiFun t n = ((4 * ((n : ℝ) + 1) ^ 2 * t ^ 2 / (t ^ 2 + ((n : ℝ) + 1) ^ 2) ^ 2 : ℝ) : ℂ) :=
  by rfl

@[simp] theorem kuchiFun_zero : kuchiFun 0 = 0 := by ext n; simp

theorem norm_kuchiFun_le_one (t : ℝ) : ‖kuchiFun t‖ ≤ 1 := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
    BoundedContinuousFunction.norm_le zero_le_one]
  intro n; change ‖kuchiFun t n‖ ≤ 1
  rw [kuchiFun_apply, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    div_le_one (by positivity)]
  nlinarith [sq_nonneg (t ^ 2 - ((n : ℝ) + 1) ^ 2)]

theorem lipschitzWith_kuchiFun : LipschitzWith 4 kuchiFun := by
  rw [lipschitzWith_iff_dist_le_mul]; intro s t
  rw [dist_eq_norm, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
    BoundedContinuousFunction.norm_le (by positivity)]
  intro n; change ‖kuchiFun s n - kuchiFun t n‖ ≤ (4 : ℝ) * dist s t
  rw [kuchiFun_apply, kuchiFun_apply, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    Real.dist_eq]
  have hrw : ∀ x : ℝ, 4 * ((n : ℝ) + 1) ^ 2 * x ^ 2 / (x ^ 2 + ((n : ℝ) + 1) ^ 2) ^ 2 =
      4 * (x / ((n : ℝ) + 1)) ^ 2 / ((x / ((n : ℝ) + 1)) ^ 2 + 1) ^ 2 := fun x ↦ by
    field_simp [(by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  rw [hrw s, hrw t]
  refine (kuchi_aux_bound _ _).trans ?_
  rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  exact mul_le_mul_of_nonneg_left (div_le_self (abs_nonneg _) (by linarith)) (by norm_num)

theorem continuous_kuchiFun : Continuous kuchiFun := lipschitzWith_kuchiFun.continuous

theorem four_div_twentyFive_le_kuchi (n : ℕ) :
    (4 : ℝ) / 25 ≤
      4 * ((n : ℝ) + 1) ^ 4 / (2 * ((n : ℝ) + 1) ^ 2 + 2 * ((n : ℝ) + 1) + 1) ^ 2 := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (by linarith : 0 ≤ 3 * ((n : ℝ) + 1) + 1) (by linarith : 0 ≤ (n : ℝ)),
    sq_nonneg ((n : ℝ) + 1), sq_nonneg (2 * ((n : ℝ) + 1) ^ 2 + 2 * ((n : ℝ) + 1) + 1)]

/-- `kuchiFun` does not return within `ε < 4 / 25` of `kuchiFun 0` along any `τ_k → +∞`
(`main.tex:351–365`). -/
theorem not_tendsto_kuchiFun_zero {ε : ℝ} (hε : ε < 4 / 25)
    {τ : ℕ → ℝ} (hτ : Tendsto τ atTop atTop) :
    ¬ ∃ k₀ : ℕ, ∀ k ≥ k₀, ‖kuchiFun (τ k) - kuchiFun 0‖ ≤ ε := by
  rintro ⟨k₀, hk₀⟩
  rcases eventually_atTop.mp (hτ.eventually_ge_atTop (1 : ℝ)) with ⟨k₁, hk₁⟩
  let k := max k₀ k₁
  have hk_ge1 : 1 ≤ τ k := hk₁ k (le_max_right _ _)
  let q : ℕ := ⌊τ k⌋₊
  have hq_pos : 1 ≤ q := Nat.le_floor (by norm_num; exact hk_ge1)
  let m : ℕ := q - 1
  have hm_succ : m + 1 = q := Nat.sub_add_cancel hq_pos
  have hlo : (m : ℝ) + 1 ≤ τ k := by
    have : (q : ℝ) ≤ τ k := Nat.floor_le (by linarith)
    rwa [← hm_succ, Nat.cast_add, Nat.cast_one] at this
  have hhi : τ k < (m : ℝ) + 2 := by
    have : τ k < (q : ℝ) + 1 := Nat.lt_floor_add_one (τ k)
    have : (q : ℝ) = (m : ℝ) + 1 := by exact_mod_cast hm_succ.symm
    linarith
  have hnorm_ge : ‖kuchiFun (τ k) m‖ ≤ ‖kuchiFun (τ k) - kuchiFun 0‖ := by
    rw [kuchiFun_zero, sub_zero, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    exact BoundedContinuousFunction.norm_coe_le_norm (kuchiFun (τ k)).toBCF m
  have hval : ‖kuchiFun (τ k) m‖ =
      4 * ((m : ℝ) + 1) ^ 2 * (τ k) ^ 2 / ((τ k) ^ 2 + ((m : ℝ) + 1) ^ 2) ^ 2 := by
    rw [kuchiFun_apply, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hnum : 4 * ((m : ℝ) + 1) ^ 4 ≤ 4 * ((m : ℝ) + 1) ^ 2 * (τ k) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hlo 2; nlinarith [sq_nonneg ((m : ℝ) + 1)]
  have hden : ((τ k) ^ 2 + ((m : ℝ) + 1) ^ 2) ^ 2 ≤
      (2 * ((m : ℝ) + 1) ^ 2 + 2 * ((m : ℝ) + 1) + 1) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by linarith) hhi.le 2
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  have hlow : 4 * ((m : ℝ) + 1) ^ 4 / (2 * ((m : ℝ) + 1) ^ 2 + 2 * ((m : ℝ) + 1) + 1) ^ 2 ≤
      ‖kuchiFun (τ k) m‖ := by
    rw [hval]; exact div_le_div₀ (by positivity) hnum (by positivity) hden
  linarith [four_div_twentyFive_le_kuchi m, hnorm_ge, hk₀ k (le_max_left _ _)]

/-- `t ↦ kuchiFun (t 0)` is not uniformly Poisson stable (`Example 2.7`). -/
theorem not_isUniformlyPoissonStable_kuchiFun :
    ¬ IsUniformlyPoissonStable (fun t : EuclideanSpace ℝ (Fin 1) ↦ kuchiFun (t 0)) := by
  intro hPS
  rcases isUniformlyPoissonStable_iff.mp hPS with ⟨_, τ, hnorm, hconv⟩
  rcases hconv {0} isCompact_singleton (1 / 10) (by norm_num) with ⟨k₀, hk₀⟩
  have heven : ∀ s : ℝ, kuchiFun (-s) = kuchiFun s := fun s ↦ by ext n; simp
  have hτ_abs : Tendsto (fun k ↦ |τ k 0|) atTop atTop := by
    refine hnorm.congr fun k ↦ ?_
    simp [EuclideanSpace.norm_eq, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  refine not_tendsto_kuchiFun_zero (ε := 1 / 10) (by norm_num) hτ_abs
    ⟨k₀, fun k hk ↦ ?_⟩
  have h0 := hk₀ k hk 0 (mem_singleton 0)
  simp only [PiLp.zero_apply, zero_add] at h0
  rcases abs_choice (τ k 0) with hpos | hneg
  · simpa [hpos] using h0
  · simpa [hneg, heven] using h0

end KuchiExample

/-! ### 3. Example 2.8: Evolution Kernel Levitan Normality (`main.tex:369–375`) -/

section EvolutionKernelExample

private lemma norm_cexp_sub_cexp_le {B : ℝ} {z w : ℂ} (hz : ‖z‖ ≤ B) (hw : ‖w‖ ≤ B) :
    ‖Complex.exp z - Complex.exp w‖ ≤ Real.exp B * ‖z - w‖ := by
  refine (convex_closedBall (0 : ℂ) B).norm_image_sub_le_of_norm_deriv_le
    (fun u _ ↦ Complex.differentiable_exp u) (fun u hu ↦ ?_)
    (mem_closedBall_zero_iff.mpr hw) (mem_closedBall_zero_iff.mpr hz)
  rw [Complex.deriv_exp, Complex.norm_exp]
  exact Real.exp_le_exp.mpr ((Complex.re_le_norm u).trans (mem_closedBall_zero_iff.mp hu))

/-- Evolution kernel `F(t, s; x) = exp(∫_s^t φ(τ) dτ) T(t - s) x` (`Example 2.8`,
`main.tex:370–375`). -/
noncomputable def evoKernelFun {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (T : ℝ → (X →L[ℂ] Y)) (φ : ℝ → ℂ)
    (p : EuclideanSpace ℝ (Fin 2)) (x : X) : Y :=
  Complex.exp (∫ τ in (p 1)..(p 0), φ τ) • T (p 0 - p 1) x

theorem evoKernelFun_def {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (T : ℝ → (X →L[ℂ] Y)) (φ : ℝ → ℂ) :
    evoKernelFun T φ = fun p x ↦ Complex.exp (∫ τ in (p 1)..(p 0), φ τ) • T (p 0 - p 1) x := by
  rfl

@[simp] theorem evoKernelFun_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (T : ℝ → (X →L[ℂ] Y)) (φ : ℝ → ℂ)
    (p : EuclideanSpace ℝ (Fin 2)) (x : X) :
    evoKernelFun T φ p x = Complex.exp (∫ τ in (p 1)..(p 0), φ τ) • T (p 0 - p 1) x := by rfl

private lemma intervalIntegrable_of_aestronglyMeasurable_bdd {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : AEStronglyMeasurable f volume) {M : ℝ} (hM : ∀ t, ‖f t‖ ≤ M) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  refine ⟨?_, ?_⟩
  · exact (MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := M)).mono'
      hf.restrict (Filter.Eventually.of_forall fun t ↦ hM t)
  · exact (MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := M)).mono'
      hf.restrict (Filter.Eventually.of_forall fun t ↦ hM t)

private lemma continuous_evoKernelFun {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {T : ℝ → (X →L[ℂ] Y)}
    (hT : ∀ x, Continuous (fun t ↦ T t x)) {φ : ℝ → ℂ} (hφ_meas : AEStronglyMeasurable φ volume)
    (hφ_bdd : ∃ M : ℝ, ∀ t, ‖φ t‖ ≤ M) (x : X) : Continuous (fun p ↦ evoKernelFun T φ p x) := by
  rcases hφ_bdd with ⟨M, hM⟩
  have hM' : ∀ t, ‖φ t‖ ≤ max M 0 := fun t ↦ (hM t).trans (le_max_left _ _)
  have hφ_int : ∀ a b, IntervalIntegrable φ volume a b :=
    intervalIntegrable_of_aestronglyMeasurable_bdd hφ_meas hM'
  have hprim_lip :
      LipschitzWith (Real.toNNReal (max M 0)) (fun u : ℝ ↦ ∫ τ in 0..u, φ τ) := by
    rw [lipschitzWith_iff_norm_sub_le]; intro u v
    have hsub : (∫ τ in 0..u, φ τ) - (∫ τ in 0..v, φ τ) = ∫ τ in v..u, φ τ :=
      sub_eq_iff_eq_add'.mpr
        (intervalIntegral.integral_add_adjacent_intervals (hφ_int 0 v) (hφ_int v u)).symm
    rw [hsub, Real.coe_toNNReal _ (le_max_right _ _)]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ ↦ hM' τ).trans
      (by simp [Real.norm_eq_abs])
  have hint_cont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ ∫ τ in (p 1)..(p 0), φ τ) := by
    have heq : (fun p : EuclideanSpace ℝ (Fin 2) ↦ ∫ τ in (p 1)..(p 0), φ τ) =
        fun p ↦ (∫ τ in 0..(p 0), φ τ) - (∫ τ in 0..(p 1), φ τ) := by
      ext p; rw [eq_comm, sub_eq_iff_eq_add, add_comm]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hφ_int 0 (p 1)) (hφ_int (p 1) (p 0))).symm
    rw [heq]
    exact (hprim_lip.continuous.comp (PiLp.continuous_apply 2 _ 0)).sub
      (hprim_lip.continuous.comp (PiLp.continuous_apply 2 _ 1))
  exact (Complex.continuous_exp.comp hint_cont).smul
    ((hT x).comp ((PiLp.continuous_apply 2 _ 0).sub (PiLp.continuous_apply 2 _ 1)))

/-- If `φ` is measurable, bounded, and Levitan `(x, R, 1, L¹(K))`-normal for `R = univ`, then
`evoKernelFun T φ` is Levitan `(x, R₁, ℬ, 1, C(K))`-normal (`Example 2.8`, `main.tex:370–375`). -/
theorem evoKernelFun_isLevitanNormal {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℂ Y] {T : ℝ → (X →L[ℂ] Y)}
    (hT : ∀ x, Continuous (fun t ↦ T t x)) {φ : ℝ → ℂ} (hφ_meas : AEStronglyMeasurable φ volume)
    (hφ_bdd : ∃ M : ℝ, ∀ t, ‖φ t‖ ≤ M)
    (hφ_norm : IsLevitanNormal (univ : Set (EuclideanSpace ℝ (Fin 1))) id
      (univ : Set (ℕ → EuclideanSpace ℝ (Fin 1))) ({univ} : Set (Set PUnit)) (fun _ _ _ ↦ 1)
      (fun K _ ↦ l1CompactPseudometric (K ∩ univ))
      (fun (t : EuclideanSpace ℝ (Fin 1)) (_ : PUnit) ↦ φ (t 0))) :
    IsLevitanNormal (univ : Set (EuclideanSpace ℝ (Fin 2))) id
      {b : ℕ → EuclideanSpace ℝ (Fin 2) | ∀ k, b k 0 = b k 1}
      {B : Set X | Bornology.IsBounded B} (fun _ _ _ ↦ 1)
      (fun K _ ↦ supContinuousPseudometric univ K) (evoKernelFun T φ) := by
  refine isLevitanNormal_iff.mpr fun B hB K hK b hb ↦ ?_
  have ⟨M₀, hM₀⟩ := hφ_bdd
  let M : ℝ := max M₀ 0
  have hM : ∀ t, ‖φ t‖ ≤ M := fun t ↦ (hM₀ t).trans (le_max_left _ _)
  rcases compact_proj_coord_le hK.isCompact with ⟨R, hR_pos, hKR⟩
  rcases hB.subset_closedBall 0 with ⟨R₀, hRB⟩
  let R_B : ℝ := max R₀ 0
  have hRB' : ∀ x ∈ B, ‖x‖ ≤ R_B := fun x hx ↦
    (mem_closedBall_zero_iff.mp (hRB hx)).trans (le_max_left _ _)
  let I₂ : Set ℝ := Set.Icc (-2 * R) (2 * R)
  have hT_bdd : ∃ C_T : ℝ, ∀ t : ↥I₂, ‖T t.1‖ ≤ C_T := banach_steinhaus fun x ↦ by
    rcases (isCompact_Icc.image (hT x).norm).bddAbove with ⟨C, hC⟩
    exact ⟨C, fun t ↦ hC ⟨t.1, t.2, rfl⟩⟩
  rcases hT_bdd with ⟨C_T₀, hC_T₀⟩
  let C_T : ℝ := max C_T₀ 0
  have hC_T : ∀ t ∈ I₂, ‖T t‖ ≤ C_T := fun t ht ↦ (hC_T₀ ⟨t, ht⟩).trans (le_max_left _ _)
  let K₁ : Set (EuclideanSpace ℝ (Fin 1)) := euclidOneEquiv ⁻¹' Set.Icc (-R) R
  have hK₁_eq : K₁ = euclidOne '' Set.Icc (-R) R := by
    ext v; refine ⟨fun hv ↦ ⟨v 0, hv, euclidOne_zero_eq v⟩, ?_⟩; rintro ⟨s, hs, rfl⟩; exact hs
  have hK₁_compact : IsCompact K₁ := hK₁_eq ▸ isCompact_Icc.image continuous_euclidOne
  have hK₁_inter : IsCompactInter univ K₁ :=
    isCompactInter_univ_iff.mpr ⟨hK₁_compact, ⟨euclidOne 0, by
      have h0 : euclidOneEquiv (euclidOne 0) = 0 := rfl
      change euclidOneEquiv (euclidOne 0) ∈ Set.Icc (-R) R
      rw [h0]; exact ⟨by linarith, hR_pos.le⟩⟩⟩
  let b₁ : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ euclidOne (b k 0)
  rcases isLevitanNormal_iff.mp hφ_norm univ rfl K₁ hK₁_inter b₁ trivial with ⟨sub, hsub, hconv⟩
  refine ⟨sub, hsub, fun ε hε ↦ ?_⟩
  let E_K : ℝ := Real.exp (M * (2 * R)); let C_tot : ℝ := E_K * C_T * R_B + 1
  have hC_tot_pos : 0 < C_tot := by positivity
  rcases hconv (ε / (2 * C_tot)) (div_pos hε (by positivity)) with ⟨m₀, hm₀⟩
  refine ⟨m₀, fun m hm m' hm' ↦ ?_⟩
  rcases hm₀ m hm m' hm' with ⟨hmem₁, hlt₁⟩
  have _ : CompactSpace ↥(K ∩ univ) :=
    isCompact_iff_compactSpace.mp (hK.isCompact.inter_right isClosed_univ)
  have hmemK : ∀ x, weightedPhiDiff id (fun _ : ↥(K ∩ univ) ↦ (1 : ℝ≥0))
      (fun p ↦ evoKernelFun T φ (p + b (sub m)) x)
      (fun p ↦ evoKernelFun T φ (p + b (sub m')) x) ∈
      (supContinuousPseudometric univ K).carrier :=
    fun x ↦ mem_supContinuousPseudometric_of_compact.mpr (by
      have heq : weightedPhiDiff id (fun _ : ↥(K ∩ univ) ↦ (1 : ℝ≥0))
          (fun p ↦ evoKernelFun T φ (p + b (sub m)) x)
          (fun p ↦ evoKernelFun T φ (p + b (sub m')) x) = fun p ↦
          ‖evoKernelFun T φ (p.1 + b (sub m)) x - evoKernelFun T φ (p.1 + b (sub m')) x‖₊ := by
        ext; simp
      rw [heq]
      have hcF := continuous_evoKernelFun hT hφ_meas hφ_bdd x
      exact continuous_nnNorm.comp ((hcF.comp (continuous_subtype_val.add continuous_const)).sub
        (hcF.comp (continuous_subtype_val.add continuous_const))))
  have hL1_lt :
      ∫ u in (-R)..R, ‖φ (u + b (sub m) 0) - φ (u + b (sub m') 0)‖ < ε / (2 * C_tot) := by
    have hp := le_of_supPseudonormOn_lt_ofReal hlt₁ (mem_univ PUnit.unit)
    rw [pseudonorm_l1Pseudometric_eq_integral (hmem₁ PUnit.unit)] at hp
    have hcomap := MeasureTheory.integral_subtype_comap
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin 1))))
      (hK₁_compact.inter_right isClosed_univ).measurableSet
      (fun t : EuclideanSpace ℝ (Fin 1) ↦
        ‖φ (euclidOneEquiv t + b (sub m) 0) - φ (euclidOneEquiv t + b (sub m') 0)‖)
    conv_rhs at hcomap => rw [Set.inter_univ K₁]
    have hmp := (euclidOneEquiv.measurePreserving).setIntegral_preimage_emb
      euclidOneEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun u : ℝ ↦ ‖φ (u + b (sub m) 0) - φ (u + b (sub m') 0)‖) (Set.Icc (-R) R)
    have hint_eq : (∫ t : ↥(K₁ ∩ univ), ((weightedPhiDiff id (fun _ : ↥(K₁ ∩ univ) ↦ (1 : ℝ≥0))
          (fun t ↦ φ (t 0 + b₁ (sub m) 0)) (fun t ↦ φ (t 0 + b₁ (sub m') 0))
          t : ℝ≥0) : ℝ) ∂(Measure.comap Subtype.val volume)) =
        ∫ u in (-R)..R, ‖φ (u + b (sub m) 0) - φ (u + b (sub m') 0)‖ := by
      have hK₁_sub : (euclidOneEquiv ⁻¹' Set.Icc (-R) R) = K₁ := rfl
      rw [hK₁_sub] at hmp
      have hint_rhs : (∫ u in (-R)..R, ‖φ (u + b (sub m) 0) - φ (u + b (sub m') 0)‖) =
          ∫ u in Set.Icc (-R) R, ‖φ (u + b (sub m) 0) - φ (u + b (sub m') 0)‖ := by
        rw [intervalIntegral.integral_of_le (by linarith),
          ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      rw [hint_rhs, ← hmp, ← hcomap]
      exact MeasureTheory.integral_congr_ae
        (Filter.Eventually.of_forall fun t ↦ by simp [b₁, euclidOne_apply, euclidOneEquiv_apply])
    rwa [← hint_eq]
  refine ⟨hmemK, supPseudonormOn_lt_ofReal_of_le (half_pos hε).le (half_lt_self hε) fun x hx ↦ ?_⟩
  refine (pseudonorm_supBoundedPseudometric_le_iff (hmemK x) (half_pos hε).le).mpr fun p ↦ ?_
  rw [weightedPhiDiff_apply, id_eq, one_mul, coe_nnNorm]
  have hp0 := abs_le.mp (hKR p.1 p.2.1 0); have hp1 := abs_le.mp (hKR p.1 p.2.1 1)
  have hshift_eq : ∀ k, (p.1 + b k) 0 - (p.1 + b k) 1 = p.1 0 - p.1 1 := fun k ↦ by
    simp only [PiLp.add_apply]; rw [hb k]; ring
  have hT_le : ‖T (p.1 0 - p.1 1) x‖ ≤ C_T * R_B := (ContinuousLinearMap.le_opNorm _ x).trans
    (mul_le_mul (hC_T _ ⟨by linarith, by linarith⟩) (hRB' x hx) (norm_nonneg _) (by positivity))
  have hint_sub : ∀ k, (∫ τ in ((p.1 + b k) 1)..((p.1 + b k) 0), φ τ) =
      ∫ u in (p.1 1)..(p.1 0), φ (u + b k 0) := fun k ↦ by
    have h1 : (p.1 + b k) 1 = p.1 1 + b k 0 := by simp [PiLp.add_apply, hb k]
    have h0 : (p.1 + b k) 0 = p.1 0 + b k 0 := by simp [PiLp.add_apply]
    rw [h1, h0, intervalIntegral.integral_comp_add_right]
  have hint_bdd : ∀ k, ‖∫ u in (p.1 1)..(p.1 0), φ (u + b k 0)‖ ≤ M * (2 * R) := fun k ↦
    (intervalIntegral.norm_integral_le_of_norm_le_const fun _ _ ↦ hM _).trans
      (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (by positivity))
  have hint_diff : ‖(∫ u in (p.1 1)..(p.1 0), φ (u + b (sub m) 0)) -
      (∫ u in (p.1 1)..(p.1 0), φ (u + b (sub m') 0))‖ ≤
      ∫ u in (-R)..R, ‖φ (u + b (sub m) 0) - φ (u + b (sub m') 0)‖ := by
    have hm1 : AEStronglyMeasurable (fun u ↦ φ (u + b (sub m) 0)) volume :=
      hφ_meas.comp_quasiMeasurePreserving
        (MeasureTheory.measurePreserving_add_right volume (b (sub m) 0)).quasiMeasurePreserving
    have hm2 : AEStronglyMeasurable (fun u ↦ φ (u + b (sub m') 0)) volume :=
      hφ_meas.comp_quasiMeasurePreserving
        (MeasureTheory.measurePreserving_add_right volume (b (sub m') 0)).quasiMeasurePreserving
    have hi1 : IntervalIntegrable (fun u ↦ φ (u + b (sub m) 0)) volume (p.1 1) (p.1 0) :=
      intervalIntegrable_of_aestronglyMeasurable_bdd hm1 (fun _ ↦ hM _) _ _
    have hi2 : IntervalIntegrable (fun u ↦ φ (u + b (sub m') 0)) volume (p.1 1) (p.1 0) :=
      intervalIntegrable_of_aestronglyMeasurable_bdd hm2 (fun _ ↦ hM _) _ _
    rw [← intervalIntegral.integral_sub hi1 hi2]
    let g : ℝ → ℝ := fun u ↦ ‖φ (u + b (sub m) 0) - φ (u + b (sub m') 0)‖
    have hg_int : IntervalIntegrable g volume (-R) R :=
      intervalIntegrable_of_aestronglyMeasurable_bdd (M := 2 * M) (hm1.sub hm2).norm (fun u ↦ by
        simp only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact (norm_sub_le _ _).trans (by linarith [hM (u + b (sub m) 0), hM (u + b (sub m') 0)]))
        (-R) R
    have hsub_int : |∫ u in (p.1 1)..(p.1 0), g u| =
        ∫ u in min (p.1 1) (p.1 0)..max (p.1 1) (p.1 0), g u := by
      rcases le_total (p.1 1) (p.1 0) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle,
          abs_of_nonneg (intervalIntegral.integral_nonneg hle fun _ _ ↦ norm_nonneg _)]
      · rw [min_eq_right hle, max_eq_left hle, intervalIntegral.integral_symm (p.1 0) (p.1 1),
          abs_neg, abs_of_nonneg (intervalIntegral.integral_nonneg hle fun _ _ ↦ norm_nonneg _)]
    exact (intervalIntegral.norm_integral_le_abs_integral_norm).trans (hsub_int ▸
      intervalIntegral.integral_mono_interval (le_min hp1.1 hp0.1) min_le_max
        (max_le hp1.2 hp0.2) (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hg_int)
  have hexp_diff : ‖Complex.exp (∫ u in (p.1 1)..(p.1 0), φ (u + b (sub m) 0)) -
      Complex.exp (∫ u in (p.1 1)..(p.1 0), φ (u + b (sub m') 0))‖ ≤
      E_K * ∫ u in (-R)..R, ‖φ (u + b (sub m) 0) - φ (u + b (sub m') 0)‖ :=
    (norm_cexp_sub_cexp_le (hint_bdd _) (hint_bdd _)).trans
      (mul_le_mul_of_nonneg_left hint_diff (by positivity))
  have hnn : 0 ≤ ∫ u in (-R)..R, ‖φ (u + b (sub m) 0) - φ (u + b (sub m') 0)‖ :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ norm_nonneg _
  calc
    ‖evoKernelFun T φ (p.1 + b (sub m)) x - evoKernelFun T φ (p.1 + b (sub m')) x‖ =
        ‖(Complex.exp (∫ u in (p.1 1)..(p.1 0), φ (u + b (sub m) 0)) -
          Complex.exp (∫ u in (p.1 1)..(p.1 0), φ (u + b (sub m') 0))) •
            T (p.1 0 - p.1 1) x‖ := by
      simp only [evoKernelFun_apply, hshift_eq, hint_sub, sub_smul]
    _ = ‖Complex.exp (∫ u in (p.1 1)..(p.1 0), φ (u + b (sub m) 0)) -
          Complex.exp (∫ u in (p.1 1)..(p.1 0), φ (u + b (sub m') 0))‖ * ‖T (p.1 0 - p.1 1) x‖ :=
      norm_smul _ _
    _ ≤ (E_K * ∫ u in (-R)..R, ‖φ (u + b (sub m) 0) - φ (u + b (sub m') 0)‖) * (C_T * R_B) :=
      mul_le_mul hexp_diff hT_le (norm_nonneg _) (by positivity)
    _ ≤ C_tot * ∫ u in (-R)..R, ‖φ (u + b (sub m) 0) - φ (u + b (sub m') 0)‖ := by
      nlinarith [show E_K * C_T * R_B ≤ C_tot by linarith]
    _ ≤ C_tot * (ε / (2 * C_tot)) := mul_le_mul_of_nonneg_left hL1_lt.le hC_tot_pos.le
    _ = ε / 2 := by field_simp [hC_tot_pos.ne']

end EvolutionKernelExample
end Papers.arxiv_2209_13576
