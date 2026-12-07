module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryotaro Mitsuboshi, Kohei Hatano, Eiji
   Takimoto, "Boosting as Frank-Wolfe", arXiv:2209.10831 (v2), https://arxiv.org/abs/2209.10831.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10831.FrankWolfeUnification
public import Papers.arxiv_2209_10831.GenericBoostingScheme
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.Compact

/-!
# Pairwise Frank-Wolfe Boosting, Convergence Rate, and Non-Vacuity Witnesses

This module formalizes Section 4.3 (`contribution.tex:471-551`) of Mitsuboshi, Hatano, and
Takimoto, *Boosting as Frank-Wolfe* (`arXiv:2209.10831v2`), together with unconditional
non-degenerate joint-hypothesis witnesses for the main results across the package.

## Main declarations

- `IsPairwiseFWUpdate`, `isPairwiseFWUpdate_def`, and `IsPairwiseFWUpdate.mem_probSimplex`:
  formal specification of Algorithm 4 (`alg:pairwise_rule`, `contribution.tex:471-525`) with
  positive-coefficient active-support representation `E_t ⊆ J_t`, away atom selection, exact
  line search on `[0, λ_{t, max}]`, and simplex preservation.
- `goodStepCount` and `goodStepCount_def`: count `k(t) = |{τ ∈ [1, t) | λ_τ < λ_{τ, max}}|` of
  non-drop (good) pairwise steps up to iteration `t`.
- `pairwise_fw_convergence_rate` and `pairwise_fw_softMargin_guarantee`: **Corollary 1**
  (`contribution.tex:539-548`), establishing monotone decrease of the optimality gap, the
  `8 η / (k(t) + 2)` convergence rate for all `η > 0`, and the soft-margin guarantee
  `-f⋆(-A w_T) ≥ g - ε` once `(32 / ε^2) ln(m / ν) - 2 ≤ k(T)`.
- `nonvacuity_duality`, `nonvacuity_frank_wolfe_unification`, `nonvacuity_boosting_traces`,
  `nonvacuity_lineSearch_boosting_trace`, `nonvacuity_secondary_rule_instantiations`,
  `nonvacuity_pairwise_boosting`, and `nonvacuity_pairwise_softMargin`: unconditional
  non-degenerate joint-hypothesis witnesses for Theorem 1, Lemma 4, Corollary 2, Theorem 2,
  Lemma 2, Theorem 3 (classic, short-step, exact line search, C-ERLPBoost, ERLPBoost, pure
  ERLPBoost, and LPBoost-accelerated MLPBoost), and Corollary 1 on a concrete nonzero
  bounded-entry matrix including the small-regularization regime `η < 3 / 4`.
-/

namespace Papers.arxiv_2209_10831

open scoped Matrix Pointwise

public section

/-! ### Algorithm 4 (`alg:pairwise_rule`, `contribution.tex:471-525`) -/

/-- Pairwise Frank-Wolfe update rule from Algorithm 4 (`alg:pairwise_rule`,
`contribution.tex:471-525`): `w_t` has a positive-coefficient convex representation over an active
subset `E_t ⊆ J_t`, `j_away ∈ E_t` minimizes `d_tᵀ A e_r` over `r ∈ E_t`, `lam_max = α j_away`,
`lam_t ∈ [0, lam_max]` minimizes `λ ↦ f̃⋆(-A (w_t + λ (e_next - e_{j_away})))`, and
`w_fw = w_t + lam_t • (e_next - e_{j_away})`. -/
@[expose] def IsPairwiseFWUpdate {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ν η : ℝ)
    (w_t e_next : Fin n → ℝ) (J_t : Finset (Fin n)) (d_t : Fin m → ℝ)
    (lam_t lam_max : ℝ) (w_fw : Fin n → ℝ) : Prop :=
  ∃ (E_t : Finset (Fin n)) (j_away : Fin n) (α : Fin n → ℝ),
    E_t ⊆ J_t ∧
    j_away ∈ E_t ∧
    (∀ r ∈ E_t, 0 < α r) ∧
    ∑ r ∈ E_t, α r = 1 ∧
    w_t = ∑ r ∈ E_t, α r • stdBasis n r ∧
    (∀ r ∈ E_t, d_t ⬝ᵥ A.mulVec (stdBasis n j_away) ≤ d_t ⬝ᵥ A.mulVec (stdBasis n r)) ∧
    lam_max = α j_away ∧
    lam_t ∈ Set.Icc (0 : ℝ) lam_max ∧
    (∀ lam' ∈ Set.Icc (0 : ℝ) lam_max,
      smoothedConjReal ν η (-(A.mulVec (w_t + lam_t • (e_next - stdBasis n j_away)))) ≤
        smoothedConjReal ν η (-(A.mulVec (w_t + lam' • (e_next - stdBasis n j_away))))) ∧
    w_fw = w_t + lam_t • (e_next - stdBasis n j_away)

theorem isPairwiseFWUpdate_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ν η : ℝ)
    (w_t e_next : Fin n → ℝ) (J_t : Finset (Fin n)) (d_t : Fin m → ℝ)
    (lam_t lam_max : ℝ) (w_fw : Fin n → ℝ) :
    IsPairwiseFWUpdate A ν η w_t e_next J_t d_t lam_t lam_max w_fw =
      (∃ (E_t : Finset (Fin n)) (j_away : Fin n) (α : Fin n → ℝ),
        E_t ⊆ J_t ∧
        j_away ∈ E_t ∧
        (∀ r ∈ E_t, 0 < α r) ∧
        ∑ r ∈ E_t, α r = 1 ∧
        w_t = ∑ r ∈ E_t, α r • stdBasis n r ∧
        (∀ r ∈ E_t, d_t ⬝ᵥ A.mulVec (stdBasis n j_away) ≤ d_t ⬝ᵥ A.mulVec (stdBasis n r)) ∧
        lam_max = α j_away ∧
        lam_t ∈ Set.Icc (0 : ℝ) lam_max ∧
        (∀ lam' ∈ Set.Icc (0 : ℝ) lam_max,
          smoothedConjReal ν η (-(A.mulVec (w_t + lam_t • (e_next - stdBasis n j_away)))) ≤
            smoothedConjReal ν η (-(A.mulVec (w_t + lam' • (e_next - stdBasis n j_away))))) ∧
        w_fw = w_t + lam_t • (e_next - stdBasis n j_away)) :=
  rfl

/-- Every Pairwise Frank-Wolfe update towards a standard basis vector preserves membership in
`probSimplex n`. -/
theorem IsPairwiseFWUpdate.mem_probSimplex {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {ν η : ℝ}
    {w_t : Fin n → ℝ} {j_next : Fin n} {J_t : Finset (Fin n)} {d_t : Fin m → ℝ}
    {lam_t lam_max : ℝ} {w_fw : Fin n → ℝ}
    (hpfw : IsPairwiseFWUpdate A ν η w_t (stdBasis n j_next) J_t d_t lam_t lam_max w_fw) :
    w_fw ∈ probSimplex n := by
  obtain ⟨E_t, j_away, α, _, hj_away, hα_pos, hα_sum, hw_t, _, hlam_max, hlam_mem, _, hw_fw⟩ :=
    hpfw
  have hwt_apply : ∀ k : Fin n, w_t k = if k ∈ E_t then α k else 0 := by
    intro k
    rw [hw_t, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, stdBasis_def, Pi.single_apply]
    classical
    by_cases hk : k ∈ E_t
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hk).elim, Finset.sum_eq_single k]
      · simp
      · intro r _ hr; simp [Ne.symm hr]
      · intro hk'; exact (hk' hk).elim
    · rw [ite_eq_right_iff.mpr fun h ↦ (hk h).elim]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hne : k ≠ r := fun h ↦ hk (h ▸ hr)
      simp [hne]
  refine ⟨fun k ↦ ?_, ?_⟩
  · rw [hw_fw]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have hnext_nonneg : 0 ≤ stdBasis n j_next k := (stdBasis_mem_probSimplex n j_next).1 k
    by_cases hk : k = j_away
    · rw [hk] at hnext_nonneg ⊢
      rw [hwt_apply j_away, ite_eq_left_iff.mpr fun h ↦ (h hj_away).elim, stdBasis_apply_self]
      have hle : lam_t ≤ α j_away := hlam_max ▸ hlam_mem.2
      nlinarith [hlam_mem.1]
    · rw [stdBasis_apply_of_ne n hk, sub_zero, hwt_apply k]
      have hwt_nonneg : 0 ≤ if k ∈ E_t then α k else 0 := by
        split_ifs with hmem
        · exact (hα_pos k hmem).le
        · exact le_rfl
      nlinarith [hlam_mem.1]
  · rw [hw_fw]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_sub_distrib, (stdBasis_mem_probSimplex n j_next).2,
      (stdBasis_mem_probSimplex n j_away).2, sub_self, mul_zero, add_zero]
    rw [hw_t]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    calc ∑ r ∈ E_t, ∑ k : Fin n, α r * stdBasis n r k
        = ∑ r ∈ E_t, α r * ∑ k : Fin n, stdBasis n r k := by
          refine Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum ..).symm
      _ = ∑ r ∈ E_t, α r * 1 := by
          refine Finset.sum_congr rfl fun r _ ↦ by rw [(stdBasis_mem_probSimplex n r).2]
      _ = 1 := by simp [hα_sum]

/-- Number `k(t) = |{τ ∈ [1, t) | λ_τ < λ_{τ, max}}|` of good (non-drop) pairwise steps
completed before iteration `t` (`contribution.tex:540-545`). -/
@[expose] noncomputable def goodStepCount (lam lam_max : ℕ → ℝ) (t : ℕ) : ℕ :=
  by classical exact ((Finset.Ico 1 t).filter (fun τ ↦ lam τ < lam_max τ)).card

theorem goodStepCount_def (lam lam_max : ℕ → ℝ) (t : ℕ) :
    goodStepCount lam lam_max t =
      by classical exact ((Finset.Ico 1 t).filter (fun τ ↦ lam τ < lam_max τ)).card :=
  rfl

private lemma goodStepCount_one (lam lam_max : ℕ → ℝ) :
    goodStepCount lam lam_max 1 = 0 := by
  classical
  simp [goodStepCount]

private lemma goodStepCount_succ {lam lam_max : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s) :
    goodStepCount lam lam_max (s + 1) =
      if lam s < lam_max s then goodStepCount lam lam_max s + 1
      else goodStepCount lam lam_max s := by
  classical
  simp only [goodStepCount]
  have hIco : Finset.Ico 1 (s + 1) = insert s (Finset.Ico 1 s) := by
    ext τ
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hs_not : s ∉ Finset.Ico 1 s := by simp
  rw [hIco, Finset.filter_insert]
  split_ifs with hlt
  · rw [Finset.card_insert_of_notMem]
    exact fun h ↦ hs_not (Finset.mem_filter.mp h).1
  · rfl

/-! ### Corollary 1: Convergence Rate for Pairwise Frank-Wolfe (`contribution.tex:539-548`) -/

private lemma smoothedConjReal_convex_comb_le {m : ℕ} {ν η : ℝ}
    (hν_pos : 0 < ν) (hν_le : ν ≤ m) (hη : 0 < η)
    (θ₁ θ₂ : Fin m → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    smoothedConjReal ν η (a • θ₁ + b • θ₂) ≤
      a * smoothedConjReal ν η θ₁ + b * smoothedConjReal ν η θ₂ := by
  let θ := a • θ₁ + b • θ₂
  let dStar := smoothedConjGrad ν η θ
  have hdStar : dStar ∈ cappedSimplex m ν := smoothedConjGrad_mem_cappedSimplex hν_pos hν_le hη θ
  have h1 := smoothedConjGrad_isMaxOn hν_pos hν_le hη θ₁ hdStar
  have h2 := smoothedConjGrad_isMaxOn hν_pos hν_le hη θ₂ hdStar
  have hdot : dStar ⬝ᵥ θ = a * (dStar ⬝ᵥ θ₁) + b * (dStar ⬝ᵥ θ₂) := by
    simp only [θ, dotProduct_add, dotProduct_smul, smul_eq_mul]
  change dStar ⬝ᵥ θ - (1 / η) * uniformRelEntropy dStar ≤ _
  change dStar ⬝ᵥ θ₁ - (1 / η) * uniformRelEntropy dStar ≤ _ at h1
  change dStar ⬝ᵥ θ₂ - (1 / η) * uniformRelEntropy dStar ≤ _ at h2
  have hent : (1 / η) * uniformRelEntropy dStar =
      a * ((1 / η) * uniformRelEntropy dStar) + b * ((1 / η) * uniformRelEntropy dStar) := by
    rw [← add_mul, hab, one_mul]
  have ha1 := mul_le_mul_of_nonneg_left h1 ha
  have hb2 := mul_le_mul_of_nonneg_left h2 hb
  linarith

private lemma lineSearch_le_of_lt_max {m n : ℕ} {ν η : ℝ}
    (hν_pos : 0 < ν) (hν_le : ν ≤ m) (hη : 0 < η)
    (A : Matrix (Fin m) (Fin n) ℝ) (w_t v : Fin n → ℝ)
    {lam_t lam_max : ℝ} (hlam_mem : lam_t ∈ Set.Icc (0 : ℝ) lam_max) (hlt : lam_t < lam_max)
    (hmin : ∀ lam' ∈ Set.Icc (0 : ℝ) lam_max,
      smoothedConjReal ν η (-(A.mulVec (w_t + lam_t • v))) ≤
        smoothedConjReal ν η (-(A.mulVec (w_t + lam' • v))))
    {lam' : ℝ} (hlam'0 : 0 ≤ lam') :
    smoothedConjReal ν η (-(A.mulVec (w_t + lam_t • v))) ≤
      smoothedConjReal ν η (-(A.mulVec (w_t + lam' • v))) := by
  by_cases hle : lam' ≤ lam_max
  · exact hmin lam' ⟨hlam'0, hle⟩
  · push Not at hle
    have hdenom_pos : 0 < lam' - lam_t := by linarith
    let t : ℝ := (lam_max - lam_t) / (lam' - lam_t)
    have ht_pos : 0 < t := div_pos (by linarith) hdenom_pos
    have ht_lt_one : t < 1 := (div_lt_one hdenom_pos).mpr (by linarith)
    have hcomb_lam : (1 - t) * lam_t + t * lam' = lam_max := by
      dsimp [t]
      field_simp [hdenom_pos.ne']
      ring
    have hcomb_θ :
        -(A.mulVec (w_t + lam_max • v)) =
          (1 - t) • (-(A.mulVec (w_t + lam_t • v))) +
            t • (-(A.mulVec (w_t + lam' • v))) := by
      ext i
      simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, Matrix.mulVec_add,
        Matrix.mulVec_smul, smul_eq_mul]
      linear_combination (A.mulVec v i) * hcomb_lam
    have hconv := smoothedConjReal_convex_comb_le hν_pos hν_le hη
      (-(A.mulVec (w_t + lam_t • v))) (-(A.mulVec (w_t + lam' • v)))
      (sub_nonneg.mpr ht_lt_one.le) ht_pos.le (sub_add_cancel 1 t)
    rw [← hcomb_θ] at hconv
    have hmax_ge : smoothedConjReal ν η (-(A.mulVec (w_t + lam_t • v))) ≤
        smoothedConjReal ν η (-(A.mulVec (w_t + lam_max • v))) :=
      hmin lam_max ⟨hlam_mem.1.trans hlt.le, le_rfl⟩
    have hmul_le : t * smoothedConjReal ν η (-(A.mulVec (w_t + lam_t • v))) ≤
        t * smoothedConjReal ν η (-(A.mulVec (w_t + lam' • v))) := by linarith
    exact (mul_le_mul_iff_of_pos_left ht_pos).mp hmul_le

private lemma optimalityGap_min'_anti {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d : ℕ → Fin m → ℝ) (j : ℕ → Fin n) (s : ℕ) :
    ((Finset.Iic (s + 1)).image (fun τ ↦ (A.transpose.mulVec (d τ)) (j τ))).min'
        (Finset.image_nonempty.mpr ⟨0, Finset.mem_Iic.mpr (Nat.zero_le (s + 1))⟩) ≤
      ((Finset.Iic s).image (fun τ ↦ (A.transpose.mulVec (d τ)) (j τ))).min'
        (Finset.image_nonempty.mpr ⟨0, Finset.mem_Iic.mpr (Nat.zero_le s)⟩) := by
  rw [Finset.le_min'_iff]
  intro y hy
  obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hy
  exact Finset.min'_le _ _
    (Finset.mem_image_of_mem _ (Finset.Iic_subset_Iic.mpr (Nat.le_succ s) hτ))

private lemma pairwise_fw_gap_mono {m n : ℕ} {ν η : ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (w : ℕ → Fin n → ℝ) (d : ℕ → Fin m → ℝ) (j : ℕ → Fin n)
    (w_fw : ℕ → Fin n → ℝ) (lam lam_max : ℕ → ℝ) (s : ℕ)
    (hpfw : IsPairwiseFWUpdate A ν η (w s) (stdBasis n (j s)) (activeIndices j s) (d s)
      (lam s) (lam_max s) (w_fw s))
    (hw_succ : smoothedConjReal ν η (-(A.mulVec (w (s + 1)))) ≤
      smoothedConjReal ν η (-(A.mulVec (w_fw s)))) :
    optimalityGap A ν η w d j (s + 1) ≤ optimalityGap A ν η w d j s := by
  obtain ⟨E_s, j_away, α, _, hj_away, hα_pos, _, _, _, hlam_max, _, hmin, hw_fw⟩ := hpfw
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (lam_max s) :=
    ⟨le_rfl, hlam_max ▸ (hα_pos j_away hj_away).le⟩
  have hfw_le : smoothedConjReal ν η (-(A.mulVec (w_fw s))) ≤
      smoothedConjReal ν η (-(A.mulVec (w s))) := by
    rw [hw_fw]
    simpa only [zero_smul, add_zero] using hmin 0 h0_mem
  have hmin_anti := optimalityGap_min'_anti A d j s
  rw [optimalityGap_def, optimalityGap_def]
  linarith

private lemma pairwise_fw_one_step {m n : ℕ} {ν η : ℝ}
    (hν_pos : 0 < ν) (hν_le : ν ≤ m) (hη : 0 < η)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : HasBoundedEntries A)
    (w : ℕ → Fin n → ℝ) (d : ℕ → Fin m → ℝ) (j : ℕ → Fin n)
    (w_fw : ℕ → Fin n → ℝ) (lam lam_max : ℕ → ℝ) (s : ℕ)
    (hd_s : d s = smoothedConjGrad ν η (-(A.mulVec (w s))))
    (hpfw : IsPairwiseFWUpdate A ν η (w s) (stdBasis n (j s)) (activeIndices j s) (d s)
      (lam s) (lam_max s) (w_fw s))
    (hw_succ : smoothedConjReal ν η (-(A.mulVec (w (s + 1)))) ≤
      smoothedConjReal ν η (-(A.mulVec (w_fw s))))
    (hgood : lam s < lam_max s)
    (heps_pos : 0 < optimalityGap A ν η w d j s)
    (heps_le_4η : optimalityGap A ν η w d j s ≤ 4 * η) :
    optimalityGap A ν η w d j s - optimalityGap A ν η w d j (s + 1) ≥
      optimalityGap A ν η w d j s ^ 2 / (8 * η) := by
  obtain ⟨E_s, j_away, α, _, hj_away, hα_pos, hα_sum, hw_s, haway_min, _, hlam_mem, hmin, hw_fw⟩ :=
    hpfw
  let e_next := stdBasis n (j s)
  let e_away := stdBasis n j_away
  let v := e_next - e_away
  let Δ : ℝ := d s ⬝ᵥ A.mulVec v
  let D : ℝ := linfNorm (A.mulVec v)
  have haway_le_ws : d s ⬝ᵥ A.mulVec e_away ≤ d s ⬝ᵥ A.mulVec (w s) := by
    rw [hw_s, Matrix.mulVec_sum, dotProduct_sum]
    calc d s ⬝ᵥ A.mulVec e_away
        = (∑ r ∈ E_s, α r) * (d s ⬝ᵥ A.mulVec e_away) := by rw [hα_sum, one_mul]
      _ = ∑ r ∈ E_s, α r * (d s ⬝ᵥ A.mulVec e_away) := Finset.sum_mul ..
      _ ≤ ∑ r ∈ E_s, α r * (d s ⬝ᵥ A.mulVec (stdBasis n r)) :=
          Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left (haway_min r hr) (hα_pos r hr).le
      _ = ∑ r ∈ E_s, d s ⬝ᵥ A.mulVec (α r • stdBasis n r) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  have hdir : optimalityGap A ν η w d j s ≤ Δ := by
    have h1 := optimalityGap_le_dotProduct_basis_sub hν_pos hν_le hη A w d j s hd_s
    have hsub1 : d s ⬝ᵥ A.mulVec (e_next - w s) =
        d s ⬝ᵥ A.mulVec e_next - d s ⬝ᵥ A.mulVec (w s) := by
      rw [Matrix.mulVec_sub, dotProduct_sub]
    have hsub2 : Δ = d s ⬝ᵥ A.mulVec e_next - d s ⬝ᵥ A.mulVec e_away := by
      dsimp [Δ, v]; rw [Matrix.mulVec_sub, dotProduct_sub]
    linarith
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le heps_pos hdir
  have hD_nonneg : 0 ≤ D := linfNorm_nonneg _
  have hD_le_two : D ≤ 2 :=
    linfNorm_mulVec_sub_le_two (fun i r ↦ abs_le.mp (hA i r))
      (stdBasis_mem_probSimplex n (j s)) (stdBasis_mem_probSimplex n j_away)
  have hD_pos : 0 < D := by
    refine lt_of_le_of_ne hD_nonneg fun h0 ↦ ?_
    have hvec0 : A.mulVec v = 0 := by
      ext i
      have hi : |A.mulVec v i| ≤ 0 := by
        rw [h0]; exact abs_apply_le_linfNorm _ i
      exact abs_eq_zero.mp (le_antisymm hi (abs_nonneg _))
    have hΔ0 : Δ = 0 := by dsimp [Δ]; rw [hvec0, dotProduct_zero]
    linarith
  let r : ℝ := Δ / (η * D ^ 2)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  let lam' : ℝ := min 1 r
  have hlam'_nonneg : 0 ≤ lam' := le_min zero_le_one hr_pos.le
  have hfw_le_lam' : smoothedConjReal ν η (-(A.mulVec (w_fw s))) ≤
      smoothedConjReal ν η (-(A.mulVec (w s + lam' • v))) := by
    rw [hw_fw]
    exact lineSearch_le_of_lt_max hν_pos hν_le hη A (w s) v hlam_mem hgood hmin hlam'_nonneg
  let θ_s := -(A.mulVec (w s))
  let θ' := -(A.mulVec (w s + lam' • v))
  have h_smooth := (smoothedConjReal_isSmoothWithGradOn_linf m hν_pos hν_le hη).2.2
    θ_s (Set.mem_univ θ_s) θ' (Set.mem_univ θ')
  have h_theta_diff : θ' - θ_s = -(lam' • A.mulVec v) := by
    dsimp [θ', θ_s]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    ext i
    simp [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  have h_dot_eq : (θ' - θ_s) ⬝ᵥ smoothedConjGrad ν η θ_s = -(lam' * Δ) := by
    rw [h_theta_diff, ← hd_s, neg_dotProduct, smul_dotProduct, dotProduct_comm, smul_eq_mul]
  have h_linf_eq : linfNorm (θ' - θ_s) = lam' * D := by
    rw [h_theta_diff, linfNorm_def, norm_neg, norm_smul, Real.norm_of_nonneg hlam'_nonneg]
  have hmin_anti := optimalityGap_min'_anti A d j s
  have hprogress : optimalityGap A ν η w d j s - optimalityGap A ν η w d j (s + 1) ≥
      lam' * Δ - (η / 2) * lam' ^ 2 * D ^ 2 := by
    rw [h_dot_eq, h_linf_eq] at h_smooth
    have h_sq : (η / 2) * (lam' * D) ^ 2 = (η / 2) * lam' ^ 2 * D ^ 2 := by ring
    rw [optimalityGap_def, optimalityGap_def]
    dsimp only [θ', θ_s] at h_smooth
    linarith
  by_cases hr_le_one : r ≤ 1
  · have hlam'_eq : lam' = r := min_eq_right hr_le_one
    have h_exact : lam' * Δ - (η / 2) * lam' ^ 2 * D ^ 2 = Δ ^ 2 / (2 * η * D ^ 2) := by
      rw [hlam'_eq]; dsimp [r]
      field_simp [hη.ne', hD_pos.ne']
      ring
    have h_denom : 2 * η * D ^ 2 ≤ 8 * η := by
      have : D ^ 2 ≤ 4 := by nlinarith
      nlinarith
    have h_num : optimalityGap A ν η w d j s ^ 2 ≤ Δ ^ 2 := by nlinarith
    have h_quot : optimalityGap A ν η w d j s ^ 2 / (8 * η) ≤ Δ ^ 2 / (2 * η * D ^ 2) :=
      div_le_div₀ (sq_nonneg _) h_num (by positivity) h_denom
    linarith
  · push Not at hr_le_one
    have hlam'_one : lam' = 1 := min_eq_left hr_le_one.le
    have h_lt_Δ : η * D ^ 2 < Δ := (one_lt_div (by positivity)).mp hr_le_one
    have h_half : optimalityGap A ν η w d j s / 2 ≤ lam' * Δ - (η / 2) * lam' ^ 2 * D ^ 2 := by
      rw [hlam'_one]; linarith
    have h_sq_le :
        optimalityGap A ν η w d j s ^ 2 / (8 * η) ≤ optimalityGap A ν η w d j s / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- **Corollary 1 (Convergence rate, `contribution.tex:539-548`)**:
For any `0 < ν ≤ m`, `0 < η`, bounded-entry matrix `A ∈ [-1, 1]^{m × n}`, and any trace of
Algorithm 1 using the Pairwise Frank-Wolfe primary rule (Algorithm 4), the optimality gap is
monotonically non-increasing and satisfies `ε_t ≤ 8 η / (k(t) + 2)` for all `t ≥ 1`, where
`k(t) = goodStepCount lam lam_max t` is the number of good (non-drop) steps before iteration `t`. -/
theorem pairwise_fw_convergence_rate {m n : ℕ} {ν η : ℝ}
    (hν_pos : 0 < ν) (hν_le : ν ≤ m) (hη : 0 < η)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : HasBoundedEntries A)
    (w_fw : ℕ → Fin n → ℝ) (secRule : SecondaryRule m n)
    (w : ℕ → Fin n → ℝ) (d : ℕ → Fin m → ℝ) (j : ℕ → Fin n)
    (lam lam_max : ℕ → ℝ)
    (hpfw : ∀ t ≥ 1,
      IsPairwiseFWUpdate A ν η (w t) (stdBasis n (j t)) (activeIndices j t) (d t)
        (lam t) (lam_max t) (w_fw t))
    (htrace : IsBoostingTrace A ν η w_fw secRule w d j) :
    (∀ t ≥ 1, optimalityGap A ν η w d j (t + 1) ≤ optimalityGap A ν η w d j t) ∧
      ∀ t ≥ 1, optimalityGap A ν η w d j t ≤ 8 * η / ((goodStepCount lam lam_max t : ℝ) + 2) := by
  have hw_succ : ∀ s ≥ 1,
      smoothedConjReal ν η (-(A.mulVec (w (s + 1)))) ≤
        smoothedConjReal ν η (-(A.mulVec (w_fw s))) := by
    intro s hs
    have hstep := htrace.2.2.2.2 s hs
    dsimp only at hstep
    rw [hstep]
    split_ifs with hcmp
    · exact le_rfl
    · exact (not_le.mp hcmp).le
  have hmono : ∀ t ≥ 1, optimalityGap A ν η w d j (t + 1) ≤ optimalityGap A ν η w d j t :=
    fun t ht ↦ pairwise_fw_gap_mono A w d j w_fw lam lam_max t (hpfw t ht) (hw_succ t ht)
  refine ⟨hmono, fun t ht ↦ ?_⟩
  induction t, ht using Nat.le_induction with
  | base =>
    rw [goodStepCount_one]
    have h1 := optimalityGap_one_le_half_eta hν_pos hν_le hη hA w d j htrace.1 htrace.2.1
    norm_num
    linarith
  | succ s hs ih =>
    rw [goodStepCount_succ hs]
    split_ifs with hgood
    · let k : ℕ := goodStepCount lam lam_max s
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      let B : ℝ := 8 * η / ((k : ℝ) + 2)
      have hB_le_4η : B ≤ 4 * η := by
        dsimp [B]; rw [div_le_iff₀ (by positivity)]; nlinarith
      have h_eps_le_4η : optimalityGap A ν η w d j s ≤ 4 * η := ih.trans hB_le_4η
      by_cases h_nonpos : optimalityGap A ν η w d j s ≤ 0
      · have h_rhs_nonneg : 0 ≤ 8 * η / (((k + 1 : ℕ) : ℝ) + 2) := by positivity
        linarith [hmono s hs]
      · push Not at h_nonpos
        have hstep := pairwise_fw_one_step hν_pos hν_le hη hA w d j w_fw lam lam_max s
          (htrace.2.2.1 s hs) (hpfw s hs) (hw_succ s hs) hgood h_nonpos h_eps_le_4η
        have h_mono_quad : optimalityGap A ν η w d j s -
            optimalityGap A ν η w d j s ^ 2 / (8 * η) ≤ B - B ^ 2 / (8 * η) := by
          have h_diff : (B - B ^ 2 / (8 * η)) -
              (optimalityGap A ν η w d j s - optimalityGap A ν η w d j s ^ 2 / (8 * η)) =
              (B - optimalityGap A ν η w d j s) *
                (8 * η - (B + optimalityGap A ν η w d j s)) / (8 * η) := by
            field_simp [hη.ne']
            ring
          have h_num_nonneg : 0 ≤ (B - optimalityGap A ν η w d j s) *
              (8 * η - (B + optimalityGap A ν η w d j s)) :=
            mul_nonneg (by linarith) (by linarith)
          have h_quot_nonneg : 0 ≤ (B - optimalityGap A ν η w d j s) *
              (8 * η - (B + optimalityGap A ν η w d j s)) / (8 * η) :=
            div_nonneg h_num_nonneg (by positivity)
          linarith
        have h_alg : B - B ^ 2 / (8 * η) ≤ 8 * η / (((k + 1 : ℕ) : ℝ) + 2) := by
          dsimp [B]; push_cast; rw [le_div_iff₀ (by positivity)]
          have h_id : (8 * η / ((k : ℝ) + 2) - (8 * η / ((k : ℝ) + 2)) ^ 2 / (8 * η)) *
              ((k : ℝ) + 1 + 2) =
              8 * η * (((k : ℝ) + 2) ^ 2 - 1) / ((k : ℝ) + 2) ^ 2 := by
            field_simp [hη.ne', (show (k : ℝ) + 2 ≠ 0 by positivity)]
            ring
          rw [h_id, div_le_iff₀ (by positivity)]
          nlinarith
        linarith
    · exact (hmono s hs).trans ih

/-- **Corollary 1 (Soft-margin guarantee, `contribution.tex:539-548`)**:
With `η = 2 ln(m / ν) / ε` (`0 < ν < m`, `0 < ε`), weak-learner edge guarantee `g`, and
Pairwise Frank-Wolfe primary updates (Algorithm 4), once the number of good steps satisfies
`(32 / ε^2) ln(m / ν) - 2 ≤ k(T)` (`T ≥ 1`), the output achieves soft margin
`-f⋆(-A w_T) ≥ g - ε`. -/
theorem pairwise_fw_softMargin_guarantee {m n : ℕ} {ν ε g : ℝ}
    (hν_pos : 0 < ν) (hν_lt : ν < m) (hε : 0 < ε)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : HasBoundedEntries A)
    (w_fw : ℕ → Fin n → ℝ) (secRule : SecondaryRule m n)
    (w : ℕ → Fin n → ℝ) (d : ℕ → Fin m → ℝ) (j : ℕ → Fin n)
    (lam lam_max : ℕ → ℝ)
    (hpfw : ∀ t ≥ 1,
      IsPairwiseFWUpdate A ν ((2 * Real.log ((m : ℝ) / ν)) / ε)
        (w t) (stdBasis n (j t)) (activeIndices j t) (d t) (lam t) (lam_max t) (w_fw t))
    (htrace : IsBoostingTrace A ν ((2 * Real.log ((m : ℝ) / ν)) / ε) w_fw secRule w d j)
    (hwl : ∀ t : ℕ, g ≤ (A.transpose.mulVec (d t)) (j t))
    {T : ℕ} (hT1 : 1 ≤ T)
    (hT_bound : (32 / ε ^ 2) * Real.log ((m : ℝ) / ν) - 2 ≤
      (goodStepCount lam lam_max T : ℝ)) :
    ((g - ε : ℝ) : EReal) ≤
      -fenchelConj (indicatorCappedSimplex m ν) (-(A.mulVec (w T))) := by
  have hlog_pos : 0 < Real.log ((m : ℝ) / ν) := Real.log_pos ((one_lt_div hν_pos).mpr hν_lt)
  have hη_pos : 0 < (2 * Real.log ((m : ℝ) / ν)) / ε := by positivity
  have hrate := (pairwise_fw_convergence_rate hν_pos hν_lt.le hη_pos A hA w_fw secRule
    w d j lam lam_max hpfw htrace).2 T hT1
  refine stopping_criterion_softMargin hν_pos hν_lt.le hε A w d j T (fun τ _ ↦ hwl τ) ?_
  have hk_pos : (0 : ℝ) < (goodStepCount lam lam_max T : ℝ) + 2 := by positivity
  have hle : 8 * ((2 * Real.log ((m : ℝ) / ν)) / ε) /
      ((goodStepCount lam lam_max T : ℝ) + 2) ≤ ε / 2 := by
    rw [div_le_iff₀ hk_pos]
    have hmul : (32 / ε ^ 2) * Real.log ((m : ℝ) / ν) ≤
        (goodStepCount lam lam_max T : ℝ) + 2 := by linarith
    have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ ε / 2)
    have heq : (ε / 2) * ((32 / ε ^ 2) * Real.log ((m : ℝ) / ν)) =
        8 * ((2 * Real.log ((m : ℝ) / ν)) / ε) := by
      field_simp [hε.ne']
      ring
    linarith
  exact hrate.trans hle

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

private def witnessMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 : ℝ), -1; -1, 1]

private lemma witnessMatrix_hasBoundedEntries : HasBoundedEntries witnessMatrix := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [witnessMatrix]

private lemma witnessMatrix_ne_zero : witnessMatrix ≠ 0 := by
  intro h
  have h00 : witnessMatrix 0 0 = (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := congrFun (congrFun h 0) 0
  simp [witnessMatrix] at h00

private lemma witnessMatrix_mulVec_half :
    witnessMatrix.mulVec ![(1 / 2 : ℝ), 1 / 2] = 0 := by
  ext i
  fin_cases i <;> simp [witnessMatrix, Matrix.mulVec, dotProduct]

private lemma witnessMatrix_transpose_mulVec_uniform :
    witnessMatrix.transpose.mulVec (uniformDist 2) = 0 := by
  ext j
  fin_cases j <;> simp [witnessMatrix, Matrix.mulVec, dotProduct, uniformDist_apply]

/-- Unconditional non-degenerate joint-hypothesis witness for **Theorem 1**
(`fenchel_strong_duality_of_zero_mem_algebraicCore`), **Lemma 4**
(`edge_minimization_strong_duality`), and **Corollary 2**
(`regularized_edge_minimization_strong_duality`) with `η = 1 / 2 < 3 / 4`. -/
theorem nonvacuity_duality :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (ν η : ℝ),
      HasBoundedEntries A ∧ A ≠ 0 ∧ 0 < ν ∧ ν < (2 : ℕ) ∧ 0 < η ∧ η < 3 / 4 ∧
      ((0 : Fin 2 → ℝ) ∈ Set.algebraicCore
        (effDom (maxCoordEReal (by decide : 1 ≤ 2)) -
          A.transpose.mulVec '' effDom (indicatorCappedSimplex 2 ν))) ∧
      ((⨅ d : Fin 2 → ℝ,
          (indicatorCappedSimplex 2 ν d +
            maxCoordEReal (by decide : 1 ≤ 2) (A.transpose.mulVec d))) =
        ⨆ w : Fin 2 → ℝ,
          -(fenchelConj (indicatorCappedSimplex 2 ν) (-(A.mulVec w)) +
            fenchelConj (maxCoordEReal (by decide : 1 ≤ 2)) w)) ∧
      ((⨅ d : Fin 2 → ℝ,
          (indicatorCappedSimplex 2 ν d +
            maxCoordEReal (by decide : 1 ≤ 2) (A.transpose.mulVec d))) =
        ⨆ w ∈ probSimplex 2,
          -fenchelConj (indicatorCappedSimplex 2 ν) (-(A.mulVec w))) ∧
      ((⨅ d : Fin 2 → ℝ,
          (regularizedSimplexObj 2 ν η d +
            maxCoordEReal (by decide : 1 ≤ 2) (A.transpose.mulVec d))) =
        ⨆ w ∈ probSimplex 2,
          -fenchelConj (regularizedSimplexObj 2 ν η) (-(A.mulVec w))) := by
  have hq : (0 : Fin 2 → ℝ) ∈ Set.algebraicCore
      (effDom (maxCoordEReal (by decide : 1 ≤ 2)) -
        witnessMatrix.transpose.mulVec '' effDom (indicatorCappedSimplex 2 1)) := by
    intro v
    refine ⟨1, zero_lt_one, fun t _ _ ↦ ?_⟩
    have hd₀ : indicatorCappedSimplex 2 1 (uniformDist 2) ≠ ⊤ := by
      classical
      have hmem : uniformDist 2 ∈ cappedSimplex 2 1 :=
        uniformDist_mem_cappedSimplex (by norm_num) (by norm_num)
      simp [indicatorCappedSimplex_def, hmem]
    refine ⟨t • v + witnessMatrix.transpose.mulVec (uniformDist 2),
      EReal.coe_ne_top _, witnessMatrix.transpose.mulVec (uniformDist 2),
      ⟨uniformDist 2, hd₀, rfl⟩, by simp⟩
  refine ⟨witnessMatrix, 1, 1 / 2, witnessMatrix_hasBoundedEntries, witnessMatrix_ne_zero,
    by norm_num, by norm_num, by norm_num, by norm_num, hq, ?_, ?_, ?_⟩
  · have hf_bot : ∀ d, indicatorCappedSimplex 2 1 d ≠ ⊥ := fun d ↦ by
      classical simp only [indicatorCappedSimplex_def]; split_ifs <;> simp
    have hg_bot : ∀ θ, maxCoordEReal (by decide : 1 ≤ 2) θ ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
    have hf_conv : Convex ℝ {p : (Fin 2 → ℝ) × ℝ |
        indicatorCappedSimplex 2 1 p.1 ≤ (p.2 : EReal)} := by
      classical
      intro p₁ hp₁ p₂ hp₂ a b ha hb hab
      simp only [Set.mem_ofPred_eq, indicatorCappedSimplex_def] at hp₁ hp₂ ⊢
      split_ifs at hp₁ hp₂ with hd₁ hd₂
      · split_ifs with hd₁₂
        · rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
          dsimp [Prod.smul_snd, Prod.fst_add, Prod.snd_add]; nlinarith
        · exact absurd (convex_cappedSimplex 2 1 hd₁ hd₂ ha hb hab) hd₁₂
      · exact absurd hp₂ (not_le_of_gt (EReal.coe_lt_top _))
      · exact absurd hp₁ (not_le_of_gt (EReal.coe_lt_top _))
      · exact absurd hp₁ (not_le_of_gt (EReal.coe_lt_top _))
    have hg_conv : Convex ℝ {p : (Fin 2 → ℝ) × ℝ |
        maxCoordEReal (by decide : 1 ≤ 2) p.1 ≤ (p.2 : EReal)} := by
      intro p₁ hp₁ p₂ hp₂ a b ha hb hab
      change ((Finset.univ.sup' _ p₁.1 : ℝ) : EReal) ≤ (p₁.2 : EReal) at hp₁
      change ((Finset.univ.sup' _ p₂.1 : ℝ) : EReal) ≤ (p₂.2 : EReal) at hp₂
      change ((Finset.univ.sup' _ (a • p₁ + b • p₂).1 : ℝ) : EReal) ≤
        ((a • p₁ + b • p₂).2 : EReal)
      rw [EReal.coe_le_coe_iff, Finset.sup'_le_iff] at hp₁ hp₂ ⊢
      intro j hj
      dsimp [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add]
      nlinarith [hp₁ j hj, hp₂ j hj]
    exact fenchel_strong_duality_of_zero_mem_algebraicCore witnessMatrix hf_bot hg_bot
      hf_conv hg_conv hq
  · exact edge_minimization_strong_duality (by decide) (by norm_num) (by norm_num) witnessMatrix
  · exact regularized_edge_minimization_strong_duality (by decide)
      (by norm_num) (by norm_num) (by norm_num) witnessMatrix

/-- Unconditional non-degenerate joint-hypothesis witness for **Theorem 2**
(`boosting_algorithms_are_frank_wolfe`), simultaneously inhabiting `IsCERLPBoostStep`,
`IsERLPBoostStep`, and `IsLPBoostStep` on `A = !![1, -1; -1, 1]` with `ν = 1` and
`η = 1 / 2 < 3 / 4`. -/
theorem nonvacuity_frank_wolfe_unification :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (ν η : ℝ)
      (w_t : Fin 2 → ℝ) (d_t : Fin 2 → ℝ) (j_next : Fin 2) (w_next : Fin 2 → ℝ)
      (J_t : Finset (Fin 2)),
      HasBoundedEntries A ∧ A ≠ 0 ∧ 0 < ν ∧ ν ≤ (2 : ℕ) ∧ 0 < η ∧ η < 3 / 4 ∧
      IsCERLPBoostStep A ν η w_t d_t j_next w_next ∧
      IsERLPBoostStep A ν η J_t w_t d_t ∧
      IsLPBoostStep A ν J_t w_t d_t := by
  let w0 : Fin 2 → ℝ := ![(1 / 2 : ℝ), 1 / 2]
  let d0 : Fin 2 → ℝ := uniformDist 2
  have hν_pos : (0 : ℝ) < 1 := by norm_num
  have hν_le : (1 : ℝ) ≤ (2 : ℕ) := by norm_num
  have hη_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hw0_prob : w0 ∈ probSimplex 2 := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [w0]
    · simp [w0, Fin.sum_univ_two]; norm_num
  have hd0_cap : d0 ∈ cappedSimplex 2 1 := uniformDist_mem_cappedSimplex hν_pos hν_le
  have hAw0 : witnessMatrix.mulVec w0 = 0 := witnessMatrix_mulVec_half
  have hATd0 : witnessMatrix.transpose.mulVec d0 = 0 := witnessMatrix_transpose_mulVec_uniform
  have hd0_grad : d0 = smoothedConjGrad 1 (1 / 2) (-(witnessMatrix.mulVec w0)) := by
    rw [hAw0, neg_zero, smoothedConjGrad_zero hν_pos hν_le hη_pos]
  have hw0_hull : w0 ∈ convexHull ℝ (activeBasisSet (Finset.univ : Finset (Fin 2))) :=
    (mem_convexHull_activeBasisSet_iff Finset.univ w0).mpr ⟨hw0_prob,
      fun j hj ↦ (hj (Finset.mem_univ j)).elim⟩
  refine ⟨witnessMatrix, 1, 1 / 2, w0, d0, 0, w0, Finset.univ,
    witnessMatrix_hasBoundedEntries, witnessMatrix_ne_zero, hν_pos, hν_le, hη_pos, by norm_num,
    ?_, ?_, ?_⟩
  · refine ⟨⟨hν_pos, hν_le, hη_pos⟩, hw0_prob, hd0_cap, ?_, ?_, ?_⟩
    · intro d hd
      have h0 : uniformRelEntropy d0 = 0 := uniformRelEntropy_uniformDist (by decide)
      simp only [hAw0, dotProduct_zero, zero_add, h0, mul_zero]
      exact mul_nonneg (one_div_nonneg.mpr hη_pos.le)
        (uniformRelEntropy_nonneg (cappedSimplex_subset_probSimplex 2 1 hd))
    · intro j; rw [hATd0]; simp
    · dsimp only
      have hdot0 : d0 ⬝ᵥ witnessMatrix.mulVec (stdBasis 2 0 - w0) = 0 := by
        rw [← transpose_mulVec_dotProduct_eq, hATd0, zero_dotProduct]
      rw [hdot0, zero_div, clipUnit_def]
      norm_num
  · refine ⟨hw0_hull, fun w _ ↦ ?_, hd0_grad⟩
    rw [hAw0, neg_zero, smoothedConjReal_zero hν_pos hν_le hη_pos]
    have hmax := smoothedConjGrad_isMaxOn hν_pos hν_le hη_pos (-(witnessMatrix.mulVec w)) hd0_cap
    have hterm0 : smoothedConjPrimalTerm (1 / 2) (-(witnessMatrix.mulVec w)) d0 = 0 := by
      change d0 ⬝ᵥ -(witnessMatrix.mulVec w) - (1 / (1 / 2)) * uniformRelEntropy d0 = 0
      rw [dotProduct_neg, ← transpose_mulVec_dotProduct_eq, hATd0, zero_dotProduct,
        uniformRelEntropy_uniformDist (by decide)]
      ring
    linarith
  · have hJne : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ 0⟩
    have hmax0 : maxSubsetCoord Finset.univ hJne (witnessMatrix.transpose.mulVec d0) = 0 := by
      rw [hATd0]
      exact le_antisymm (Finset.sup'_le hJne _ fun _ _ ↦ le_rfl)
        (Finset.le_sup'_of_le _ (Finset.mem_univ 0) le_rfl)
    have hconj0 : -fenchelConj (indicatorCappedSimplex 2 1) (-(witnessMatrix.mulVec w0)) =
        ((0 : ℝ) : EReal) := by
      rw [neg_fenchelConj_indicatorCappedSimplex, hAw0]
      refine le_antisymm ?_ (le_iInf fun d ↦ le_iInf fun _ ↦ by simp)
      exact (iInf₂_le d0 hd0_cap).trans (by simp)
    have hgap :
        ((maxSubsetCoord Finset.univ hJne (witnessMatrix.transpose.mulVec d0) : ℝ) : EReal) =
        -fenchelConj (indicatorCappedSimplex 2 1) (-(witnessMatrix.mulVec w0)) := by
      rw [hmax0, hconj0]
    exact (lpboost_primal_dual_of_zero_gap witnessMatrix Finset.univ hJne
      hd0_cap hw0_hull hgap).2.1

private noncomputable def bestWitnessHyp (d : Fin 2 → ℝ) : Fin 2 :=
  if (witnessMatrix.transpose.mulVec d) 1 ≤ (witnessMatrix.transpose.mulVec d) 0 then 0 else 1

private lemma bestWitnessHyp_edge_nonneg (d : Fin 2 → ℝ) :
    0 ≤ (witnessMatrix.transpose.mulVec d) (bestWitnessHyp d) := by
  have hsum : (witnessMatrix.transpose.mulVec d) 0 + (witnessMatrix.transpose.mulVec d) 1 = 0 := by
    simp [witnessMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  dsimp [bestWitnessHyp]
  split_ifs with hcmp <;> linarith

private noncomputable def recBoostingW (ν η : ℝ)
    (fwStep : ℕ → (Fin 2 → ℝ) → Fin 2 → (Fin 2 → ℝ) → Fin 2 → ℝ) : ℕ → Fin 2 → ℝ
  | 0 => uniformDist 2
  | 1 => stdBasis 2 (bestWitnessHyp (uniformDist 2))
  | k + 2 =>
    let wt := recBoostingW ν η fwStep (k + 1)
    let dt := smoothedConjGrad ν η (-(witnessMatrix.mulVec wt))
    let jt := bestWitnessHyp dt
    let w1 := fwStep (k + 1) wt jt dt
    let w2 := uniformDist 2
    if smoothedConjReal ν η (-(witnessMatrix.mulVec w1)) ≤
        smoothedConjReal ν η (-(witnessMatrix.mulVec w2))
    then w1 else w2

private lemma recBoostingTrace_valid (ν η : ℝ)
    (fwStep : ℕ → (Fin 2 → ℝ) → Fin 2 → (Fin 2 → ℝ) → Fin 2 → ℝ) :
    let w := recBoostingW ν η fwStep
    let d : ℕ → Fin 2 → ℝ := fun t ↦
      if t = 0 then uniformDist 2 else smoothedConjGrad ν η (-(witnessMatrix.mulVec (w t)))
    let j : ℕ → Fin 2 := fun t ↦ bestWitnessHyp (d t)
    let secRule : SecondaryRule 2 2 := fun _ _ ↦ uniformDist 2
    IsBoostingTrace witnessMatrix ν η (fun t ↦ fwStep t (w t) (j t) (d t)) secRule w d j ∧
      ∀ t : ℕ, 0 ≤ (witnessMatrix.transpose.mulVec (d t)) (j t) := by
  intro w d j secRule
  refine ⟨⟨rfl, rfl, fun t ht ↦ ?_, fun _ _ ↦ uniformDist_mem_probSimplex (by decide),
    fun t ht ↦ ?_⟩, fun t ↦ bestWitnessHyp_edge_nonneg (d t)⟩
  · have ht0 : t ≠ 0 := by omega
    simp [d, ht0]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    have hd_eq : d (k + 1) = smoothedConjGrad ν η (-(witnessMatrix.mulVec (w (k + 1)))) := by
      simp [d]
    have hj_eq : j (k + 1) =
      bestWitnessHyp (smoothedConjGrad ν η (-(witnessMatrix.mulVec (w (k + 1))))) := by
      simp [j, hd_eq]
    change recBoostingW ν η fwStep (k + 2) = _
    simp only [recBoostingW, secRule, hd_eq, hj_eq, w]

private lemma witnessEta_bounds :
    0 < (2 * Real.log ((2 : ℝ) / 1)) / 4 ∧
      (2 * Real.log ((2 : ℝ) / 1)) / 4 < 3 / 4 ∧
      (32 / (4 : ℝ) ^ 2) * Real.log ((2 : ℝ) / 1) - 2 ≤ 0 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  rw [div_one]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Unconditional non-degenerate joint-hypothesis witness for **Theorem 3**
(`mlpboost_convergence_classic` and `mlpboost_convergence_shortStep`) and **Lemma 2**
(`stopping_criterion_softMargin`) on `A = !![1, -1; -1, 1]`, `ν = 1`, `ε = 4`, `g = 0` with
`η = (2 * log (2 / 1)) / 4 < 3 / 4`. -/
theorem nonvacuity_boosting_traces :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (ν ε g : ℝ) (secRule : SecondaryRule 2 2)
      (w_cl : ℕ → Fin 2 → ℝ) (d_cl : ℕ → Fin 2 → ℝ) (j_cl : ℕ → Fin 2)
      (w_ss : ℕ → Fin 2 → ℝ) (d_ss : ℕ → Fin 2 → ℝ) (j_ss : ℕ → Fin 2),
      let η := (2 * Real.log ((2 : ℝ) / ν)) / ε
      HasBoundedEntries A ∧ A ≠ 0 ∧ 0 < ν ∧ ν < (2 : ℕ) ∧ 0 < ε ∧ 0 < η ∧ η < 3 / 4 ∧
      IsBoostingTrace A ν η
        (fun t ↦ w_cl t + classicStepSize t • (stdBasis 2 (j_cl t) - w_cl t))
        secRule w_cl d_cl j_cl ∧
      (∀ t : ℕ, g ≤ (A.transpose.mulVec (d_cl t)) (j_cl t)) ∧
      optimalityGap A ν η w_cl d_cl j_cl 1 ≤ ε / 2 ∧
      IsBoostingTrace A ν η
        (fun t ↦ shortStepFWRule η A (w_ss t) (stdBasis 2 (j_ss t)) (activeIndices j_ss t) (d_ss t))
        secRule w_ss d_ss j_ss ∧
      (∀ t : ℕ, g ≤ (A.transpose.mulVec (d_ss t)) (j_ss t)) ∧
      optimalityGap A ν η w_ss d_ss j_ss 1 ≤ ε / 2 := by
  let ν : ℝ := 1
  let ε : ℝ := 4
  let η : ℝ := (2 * Real.log ((2 : ℝ) / ν)) / ε
  obtain ⟨hη_pos, hη_lt, _⟩ := witnessEta_bounds
  let clStep : ℕ → (Fin 2 → ℝ) → Fin 2 → (Fin 2 → ℝ) → Fin 2 → ℝ :=
    fun t wt jt _ ↦ wt + classicStepSize t • (stdBasis 2 jt - wt)
  let ssStep : ℕ → (Fin 2 → ℝ) → Fin 2 → (Fin 2 → ℝ) → Fin 2 → ℝ :=
    fun _ wt jt dt ↦ shortStepFWRule η witnessMatrix wt (stdBasis 2 jt) ∅ dt
  let w_cl := recBoostingW ν η clStep
  let d_cl : ℕ → Fin 2 → ℝ := fun t ↦
    if t = 0 then uniformDist 2 else smoothedConjGrad ν η (-(witnessMatrix.mulVec (w_cl t)))
  let j_cl : ℕ → Fin 2 := fun t ↦ bestWitnessHyp (d_cl t)
  let w_ss := recBoostingW ν η ssStep
  let d_ss : ℕ → Fin 2 → ℝ := fun t ↦
    if t = 0 then uniformDist 2 else smoothedConjGrad ν η (-(witnessMatrix.mulVec (w_ss t)))
  let j_ss : ℕ → Fin 2 := fun t ↦ bestWitnessHyp (d_ss t)
  let secRule : SecondaryRule 2 2 := fun _ _ ↦ uniformDist 2
  obtain ⟨htrace_cl, hwl_cl⟩ := recBoostingTrace_valid ν η clStep
  obtain ⟨htrace_ss, hwl_ss⟩ := recBoostingTrace_valid ν η ssStep
  have hgap_cl : optimalityGap witnessMatrix ν η w_cl d_cl j_cl 1 ≤ ε / 2 := by
    have h1 := optimalityGap_one_le_half_eta (by norm_num : (0 : ℝ) < ν) (by norm_num : ν ≤ (2 : ℕ))
      hη_pos witnessMatrix_hasBoundedEntries w_cl d_cl j_cl htrace_cl.1 htrace_cl.2.1
    dsimp [η, ν, ε]
    linarith
  have hgap_ss : optimalityGap witnessMatrix ν η w_ss d_ss j_ss 1 ≤ ε / 2 := by
    have h1 := optimalityGap_one_le_half_eta (by norm_num : (0 : ℝ) < ν) (by norm_num : ν ≤ (2 : ℕ))
      hη_pos witnessMatrix_hasBoundedEntries w_ss d_ss j_ss htrace_ss.1 htrace_ss.2.1
    dsimp [η, ν, ε]
    linarith
  refine ⟨witnessMatrix, ν, ε, 0, secRule, w_cl, d_cl, j_cl, w_ss, d_ss, j_ss,
    witnessMatrix_hasBoundedEntries, witnessMatrix_ne_zero, by norm_num, by norm_num, by norm_num,
    hη_pos, hη_lt, htrace_cl, hwl_cl, hgap_cl, htrace_ss, hwl_ss, hgap_ss⟩

private lemma IsPairwiseFWUpdate.mono_active {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {ν η : ℝ}
    {w_t e_next : Fin n → ℝ} {J₁ J₂ : Finset (Fin n)} {d_t : Fin m → ℝ}
    {lam_t lam_max : ℝ} {w_fw : Fin n → ℝ}
    (hpfw : IsPairwiseFWUpdate A ν η w_t e_next J₁ d_t lam_t lam_max w_fw)
    (hsub : J₁ ⊆ J₂) :
    IsPairwiseFWUpdate A ν η w_t e_next J₂ d_t lam_t lam_max w_fw := by
  obtain ⟨E_t, j_away, α, hE, hrest⟩ := hpfw
  exact ⟨E_t, j_away, α, hE.trans hsub, hrest⟩

private lemma exists_pairwiseFWUpdate_self {m n : ℕ} {ν η : ℝ}
    (hν_pos : 0 < ν) (hν_le : ν ≤ m) (hη : 0 < η)
    (A : Matrix (Fin m) (Fin n) ℝ) (w_t : Fin n → ℝ) (j_next : Fin n) (d_t : Fin m → ℝ)
    (hw_t : w_t ∈ probSimplex n) :
    ∃ p : ℝ × ℝ × (Fin n → ℝ),
      IsPairwiseFWUpdate A ν η w_t (stdBasis n j_next)
        (Finset.univ.filter (fun r ↦ 0 < w_t r)) d_t p.1 p.2.1 p.2.2 := by
  classical
  let E_t : Finset (Fin n) := Finset.univ.filter (fun r ↦ 0 < w_t r)
  have hE_ne : E_t.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hzero : ∀ r : Fin n, w_t r = 0 := fun r ↦ by
      have hnot : ¬ (0 < w_t r) := fun hpos ↦ by
        have hmem : r ∈ E_t := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hpos⟩
        rw [hne] at hmem
        exact Finset.notMem_empty r hmem
      exact le_antisymm (not_lt.mp hnot) (hw_t.1 r)
    have hsum := hw_t.2
    simp [hzero] at hsum
  obtain ⟨j_away, hj_away, haway_min⟩ :=
    Finset.exists_min_image E_t (fun r ↦ d_t ⬝ᵥ A.mulVec (stdBasis n r)) hE_ne
  let lam_max : ℝ := w_t j_away
  have hlam_max_pos : 0 < lam_max := (Finset.mem_filter.mp hj_away).2
  let v := stdBasis n j_next - stdBasis n j_away
  let φ : ℝ → ℝ := fun lam' ↦ smoothedConjReal ν η (-(A.mulVec (w_t + lam' • v)))
  have hφ_cont : Continuous φ := by
    have hsc_cont : Continuous (smoothedConjReal ν η) :=
      continuous_iff_continuousAt.mpr fun θ ↦
        (hasFDerivAt_smoothedConjReal hν_pos hν_le hη θ).continuousAt
    have hlin_cont : Continuous (fun lam' : ℝ ↦ -(A.mulVec (w_t + lam' • v))) := by
      have heq : (fun lam' : ℝ ↦ -(A.mulVec (w_t + lam' • v))) =
          fun lam' i ↦ -(∑ r, A i r * (w_t r + lam' * v r)) := by
        ext lam' i; simp [Matrix.mulVec, dotProduct]
      rw [heq]
      fun_prop
    exact hsc_cont.comp hlin_cont
  obtain ⟨lam_t, hlam_mem, hlam_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hlam_max_pos.le⟩ hφ_cont.continuousOn
  have hsum_E : ∑ r ∈ E_t, w_t r = 1 := by
    rw [← hw_t.2]
    refine Finset.sum_subset (Finset.subset_univ E_t) fun r _ hr ↦ ?_
    have hnot : ¬ (0 < w_t r) := fun hpos ↦ hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hpos⟩)
    exact le_antisymm (not_lt.mp hnot) (hw_t.1 r)
  have hwt_eq : w_t = ∑ r ∈ E_t, w_t r • stdBasis n r := by
    conv_lhs => rw [← sum_smul_stdBasis_eq w_t]
    symm
    refine Finset.sum_subset (f := fun r ↦ w_t r • stdBasis n r)
      (Finset.subset_univ E_t) fun r _ hr ↦ ?_
    have hnot : ¬ (0 < w_t r) := fun hpos ↦ hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hpos⟩)
    have h0 : w_t r = 0 := le_antisymm (not_lt.mp hnot) (hw_t.1 r)
    rw [h0, zero_smul]
  refine ⟨(lam_t, lam_max, w_t + lam_t • v), E_t, j_away, w_t, Finset.Subset.rfl, hj_away,
    fun r hr ↦ (Finset.mem_filter.mp hr).2, hsum_E, hwt_eq, haway_min, rfl, hlam_mem,
    fun lam' hlam' ↦ hlam_min hlam', rfl⟩

private noncomputable def pairwiseWitnessStep (w_t : Fin 2 → ℝ) (j_next : Fin 2)
    (d_t : Fin 2 → ℝ) : ℝ × ℝ × (Fin 2 → ℝ) :=
  by classical exact
    if hw : w_t ∈ probSimplex 2 then
      Classical.choose (exists_pairwiseFWUpdate_self
        (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ (2 : ℕ))
        (by norm_num : (0 : ℝ) < 1 / 2) witnessMatrix w_t j_next d_t hw)
    else (0, 0, w_t)

private lemma pairwiseWitnessStep_spec {w_t : Fin 2 → ℝ} (j_next : Fin 2) (d_t : Fin 2 → ℝ)
    (hw : w_t ∈ probSimplex 2) :
    let p := pairwiseWitnessStep w_t j_next d_t
    IsPairwiseFWUpdate witnessMatrix 1 (1 / 2) w_t (stdBasis 2 j_next)
      (Finset.univ.filter (fun r ↦ 0 < w_t r)) d_t p.1 p.2.1 p.2.2 := by
  classical
  dsimp only [pairwiseWitnessStep]
  simp only [hw, ↓reduceDIte]
  exact Classical.choose_spec (exists_pairwiseFWUpdate_self
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ (2 : ℕ))
    (by norm_num : (0 : ℝ) < 1 / 2) witnessMatrix w_t j_next d_t hw)

private def pairwiseWitnessJ (t : ℕ) : Fin 2 :=
  if t = 0 then 0 else 1

private noncomputable def pairwiseWitnessW : ℕ → Fin 2 → ℝ
  | 0 => stdBasis 2 0
  | 1 => stdBasis 2 0
  | k + 2 =>
    let wt := pairwiseWitnessW (k + 1)
    let dt := smoothedConjGrad 1 (1 / 2) (-(witnessMatrix.mulVec wt))
    let w1 := (pairwiseWitnessStep wt (pairwiseWitnessJ (k + 1)) dt).2.2
    let w2 := stdBasis 2 0
    if smoothedConjReal 1 (1 / 2) (-(witnessMatrix.mulVec w1)) ≤
        smoothedConjReal 1 (1 / 2) (-(witnessMatrix.mulVec w2))
    then w1 else w2

/-- Unconditional non-degenerate joint-hypothesis witness for **Corollary 1**
(`pairwise_fw_convergence_rate`), constructing an actual recursive trace satisfying Algorithm 1
and Algorithm 4 on `A = !![1, -1; -1, 1]`, `ν = 1`, and `η = 1 / 2 < 3 / 4`. -/
theorem nonvacuity_pairwise_boosting :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (ν η : ℝ)
      (w_fw : ℕ → Fin 2 → ℝ) (secRule : SecondaryRule 2 2)
      (w : ℕ → Fin 2 → ℝ) (d : ℕ → Fin 2 → ℝ) (j : ℕ → Fin 2)
      (lam lam_max : ℕ → ℝ),
      HasBoundedEntries A ∧ A ≠ 0 ∧ 0 < ν ∧ ν ≤ (2 : ℕ) ∧ 0 < η ∧ η < 3 / 4 ∧
      (∀ t ≥ 1,
        IsPairwiseFWUpdate A ν η (w t) (stdBasis 2 (j t)) (activeIndices j t) (d t)
          (lam t) (lam_max t) (w_fw t)) ∧
      IsBoostingTrace A ν η w_fw secRule w d j := by
  let w := pairwiseWitnessW
  let d : ℕ → Fin 2 → ℝ := fun t ↦
    if t = 0 then uniformDist 2 else smoothedConjGrad 1 (1 / 2) (-(witnessMatrix.mulVec (w t)))
  let j := pairwiseWitnessJ
  let secRule : SecondaryRule 2 2 := fun _ _ ↦ stdBasis 2 0
  let step : ℕ → ℝ × ℝ × (Fin 2 → ℝ) := fun t ↦ pairwiseWitnessStep (w t) (j t) (d t)
  let lam : ℕ → ℝ := fun t ↦ (step t).1
  let lam_max : ℕ → ℝ := fun t ↦ (step t).2.1
  let w_fw : ℕ → Fin 2 → ℝ := fun t ↦ (step t).2.2
  have htrace : IsBoostingTrace witnessMatrix 1 (1 / 2) w_fw secRule w d j := by
    refine ⟨rfl, rfl, fun t ht ↦ ?_, fun _ _ ↦ stdBasis_mem_probSimplex 2 0, fun t ht ↦ ?_⟩
    · have ht0 : t ≠ 0 := by omega
      simp [d, ht0]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
      have hd_eq : d (k + 1) =
        smoothedConjGrad 1 (1 / 2) (-(witnessMatrix.mulVec (w (k + 1)))) := by
        simp [d]
      change pairwiseWitnessW (k + 2) = _
      simp only [pairwiseWitnessW, w_fw, step, secRule, hd_eq, j, w]
  have hw_mem : ∀ t ≥ 1, w t ∈ probSimplex 2 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact stdBasis_mem_probSimplex 2 0
    | succ s hs ih =>
      have hstep := htrace.2.2.2.2 s hs
      dsimp only at hstep
      rw [hstep]
      split_ifs
      · exact (pairwiseWitnessStep_spec (j s) (d s) ih).mem_probSimplex
      · exact stdBasis_mem_probSimplex 2 0
  have hsupp : ∀ t ≥ 1, Finset.univ.filter (fun r ↦ 0 < w t r) ⊆ activeIndices j t := by
    intro t ht r hr
    rcases eq_or_lt_of_le ht with rfl | ht2
    · have hr_pos : 0 < stdBasis 2 0 r := (Finset.mem_filter.mp hr).2
      have hr0 : r = 0 := by
        fin_cases r
        · rfl
        · rw [stdBasis_apply_of_ne 2 (by decide)] at hr_pos
          exact (lt_irrefl (0 : ℝ) hr_pos).elim
      subst hr0
      exact Finset.mem_image.mpr ⟨0, Finset.mem_Iio.mpr (by omega), rfl⟩
    · fin_cases r
      · exact Finset.mem_image.mpr ⟨0, Finset.mem_Iio.mpr (by omega), rfl⟩
      · exact Finset.mem_image.mpr ⟨1, Finset.mem_Iio.mpr (by omega), rfl⟩
  have hpfw : ∀ t ≥ 1,
      IsPairwiseFWUpdate witnessMatrix 1 (1 / 2) (w t) (stdBasis 2 (j t)) (activeIndices j t)
        (d t) (lam t) (lam_max t) (w_fw t) :=
    fun t ht ↦ (pairwiseWitnessStep_spec (j t) (d t) (hw_mem t ht)).mono_active (hsupp t ht)
  exact ⟨witnessMatrix, 1, 1 / 2, w_fw, secRule, w, d, j, lam, lam_max,
    witnessMatrix_hasBoundedEntries, witnessMatrix_ne_zero, by norm_num, by norm_num,
    by norm_num, by norm_num, hpfw, htrace⟩

private lemma exists_lineSearchFWUpdate {m n : ℕ} {ν η : ℝ}
    (hν_pos : 0 < ν) (hν_le : ν ≤ m) (hη : 0 < η)
    (A : Matrix (Fin m) (Fin n) ℝ) (w_t e_next : Fin n → ℝ) :
    ∃ w_fw : Fin n → ℝ, IsLineSearchFWUpdate A ν η w_t e_next w_fw := by
  let v := e_next - w_t
  let φ : ℝ → ℝ := fun lam' ↦ smoothedConjReal ν η (-(A.mulVec (w_t + lam' • v)))
  have hφ_cont : Continuous φ := by
    have hsc_cont : Continuous (smoothedConjReal ν η) :=
      continuous_iff_continuousAt.mpr fun θ ↦
        (hasFDerivAt_smoothedConjReal hν_pos hν_le hη θ).continuousAt
    have hlin_cont : Continuous (fun lam' : ℝ ↦ -(A.mulVec (w_t + lam' • v))) := by
      have heq : (fun lam' : ℝ ↦ -(A.mulVec (w_t + lam' • v))) =
          fun lam' i ↦ -(∑ r, A i r * (w_t r + lam' * v r)) := by
        ext lam' i; simp [Matrix.mulVec, dotProduct]
      rw [heq]
      fun_prop
    exact hsc_cont.comp hlin_cont
  obtain ⟨lam, hlam_mem, hlam_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, le_rfl, zero_le_one⟩ hφ_cont.continuousOn
  exact ⟨w_t + lam • v, lam, hlam_mem, rfl, fun lam' hlam' ↦ hlam_min hlam'⟩

private noncomputable def lineSearchWitnessStep (ν η : ℝ) (w_t : Fin 2 → ℝ)
    (j_next : Fin 2) : Fin 2 → ℝ :=
  by classical exact
    if h : 0 < ν ∧ ν ≤ (2 : ℕ) ∧ 0 < η then
      Classical.choose (exists_lineSearchFWUpdate h.1 h.2.1 h.2.2 witnessMatrix w_t
        (stdBasis 2 j_next))
    else w_t

private lemma lineSearchWitnessStep_spec {ν η : ℝ}
    (hν_pos : 0 < ν) (hν_le : ν ≤ (2 : ℕ)) (hη : 0 < η)
    (w_t : Fin 2 → ℝ) (j_next : Fin 2) :
    IsLineSearchFWUpdate witnessMatrix ν η w_t (stdBasis 2 j_next)
      (lineSearchWitnessStep ν η w_t j_next) := by
  classical
  have hcond : 0 < ν ∧ ν ≤ (2 : ℕ) ∧ 0 < η := ⟨hν_pos, hν_le, hη⟩
  dsimp only [lineSearchWitnessStep]
  simp only [hcond]
  exact Classical.choose_spec
    (exists_lineSearchFWUpdate hν_pos hν_le hη witnessMatrix w_t (stdBasis 2 j_next))

/-- Unconditional non-degenerate joint-hypothesis witness for **Theorem 3 (exact line search)**
(`mlpboost_convergence_lineSearch`), producing a recursive trace satisfying `IsLineSearchFWUpdate`,
`IsBoostingTrace`, and the weak-learner edge condition on `A = !![1, -1; -1, 1]`, `ν = 1`,
`ε = 4`, `g = 0` with `η = (2 * log (2 / 1)) / 4 < 3 / 4`. -/
theorem nonvacuity_lineSearch_boosting_trace :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (ν ε g : ℝ)
      (w_fw : ℕ → Fin 2 → ℝ) (secRule : SecondaryRule 2 2)
      (w : ℕ → Fin 2 → ℝ) (d : ℕ → Fin 2 → ℝ) (j : ℕ → Fin 2),
      let η := (2 * Real.log ((2 : ℝ) / ν)) / ε
      HasBoundedEntries A ∧ A ≠ 0 ∧ 0 < ν ∧ ν < (2 : ℕ) ∧ 0 < ε ∧ 0 < η ∧ η < 3 / 4 ∧
      (∀ t ≥ 1, IsLineSearchFWUpdate A ν η (w t) (stdBasis 2 (j t)) (w_fw t)) ∧
      IsBoostingTrace A ν η w_fw secRule w d j ∧
      (∀ t : ℕ, g ≤ (A.transpose.mulVec (d t)) (j t)) := by
  let ν : ℝ := 1
  let ε : ℝ := 4
  let η : ℝ := (2 * Real.log ((2 : ℝ) / ν)) / ε
  obtain ⟨hη_pos, hη_lt, _⟩ := witnessEta_bounds
  let lsStep : ℕ → (Fin 2 → ℝ) → Fin 2 → (Fin 2 → ℝ) → Fin 2 → ℝ :=
    fun _ wt jt _ ↦ lineSearchWitnessStep ν η wt jt
  let w := recBoostingW ν η lsStep
  let d : ℕ → Fin 2 → ℝ := fun t ↦
    if t = 0 then uniformDist 2 else smoothedConjGrad ν η (-(witnessMatrix.mulVec (w t)))
  let j : ℕ → Fin 2 := fun t ↦ bestWitnessHyp (d t)
  let secRule : SecondaryRule 2 2 := fun _ _ ↦ uniformDist 2
  let w_fw : ℕ → Fin 2 → ℝ := fun t ↦ lsStep t (w t) (j t) (d t)
  obtain ⟨htrace, hwl⟩ := recBoostingTrace_valid ν η lsStep
  refine ⟨witnessMatrix, ν, ε, 0, w_fw, secRule, w, d, j,
    witnessMatrix_hasBoundedEntries, witnessMatrix_ne_zero, by norm_num, by norm_num, by norm_num,
    hη_pos, hη_lt, fun t _ ↦ ?_, htrace, hwl⟩
  exact lineSearchWitnessStep_spec (by norm_num) (by norm_num) hη_pos (w t) (j t)

private noncomputable def witnessOptimalSecRule : SecondaryRule 2 2 :=
  fun _ J ↦
    if (0 : Fin 2) ∈ J ∧ (1 : Fin 2) ∈ J then uniformDist 2
    else if (0 : Fin 2) ∈ J then stdBasis 2 0
    else stdBasis 2 1

private lemma witnessMatrix_mulVec_uniformDist :
    witnessMatrix.mulVec (uniformDist 2) = 0 := by
  have heq : uniformDist 2 = ![(1 / 2 : ℝ), 1 / 2] := by
    ext i; fin_cases i <;> simp [uniformDist_apply]
  rw [heq]
  exact witnessMatrix_mulVec_half

private lemma eq_stdBasis_of_mem_convexHull_singleton {J : Finset (Fin 2)} {i₀ : Fin 2}
    (honly : ∀ r : Fin 2, r ≠ i₀ → r ∉ J) {w : Fin 2 → ℝ}
    (hw : w ∈ convexHull ℝ (activeBasisSet J)) : w = stdBasis 2 i₀ := by
  obtain ⟨hw_prob, hw_zero⟩ := (mem_convexHull_activeBasisSet_iff J w).mp hw
  have hsum : w 0 + w 1 = 1 := by simpa [Fin.sum_univ_two] using hw_prob.2
  ext r
  fin_cases i₀ <;> fin_cases r
  · have h1 : w 1 = 0 := hw_zero 1 (honly 1 (by decide))
    rw [stdBasis_apply_self]; change w 0 = 1; linarith
  · rw [stdBasis_apply_of_ne 2 (by decide)]
    exact hw_zero 1 (honly 1 (by decide))
  · rw [stdBasis_apply_of_ne 2 (by decide)]
    exact hw_zero 0 (honly 0 (by decide))
  · have h0 : w 0 = 0 := hw_zero 0 (honly 0 (by decide))
    rw [stdBasis_apply_self]; change w 1 = 1; linarith

private lemma witnessOptimalSecRule_isERLPBoost_and_isLPBoost {η : ℝ} (hη : 0 < η)
    {J : Finset (Fin 2)} (hJ : J.Nonempty) :
    IsERLPBoostSecondaryOutput witnessMatrix 1 η J (witnessOptimalSecRule witnessMatrix J) ∧
      IsLPBoostSecondaryOutput witnessMatrix 1 J (witnessOptimalSecRule witnessMatrix J) := by
  have hν_pos : (0 : ℝ) < 1 := by norm_num
  have hν_le : (1 : ℝ) ≤ (2 : ℕ) := by norm_num
  have hd0_cap : uniformDist 2 ∈ cappedSimplex 2 1 := uniformDist_mem_cappedSimplex hν_pos hν_le
  have hAw0 : witnessMatrix.mulVec (uniformDist 2) = 0 := witnessMatrix_mulVec_uniformDist
  have hATd0 : witnessMatrix.transpose.mulVec (uniformDist 2) = 0 :=
    witnessMatrix_transpose_mulVec_uniform
  dsimp only [witnessOptimalSecRule]
  by_cases h01 : (0 : Fin 2) ∈ J ∧ (1 : Fin 2) ∈ J
  · simp only [h01, and_self, ↓reduceIte]
    have hmem : uniformDist 2 ∈ convexHull ℝ (activeBasisSet J) := by
      refine (mem_convexHull_activeBasisSet_iff J (uniformDist 2)).mpr
        ⟨uniformDist_mem_probSimplex (by decide), fun r hr ↦ ?_⟩
      fin_cases r
      · exact (hr h01.1).elim
      · exact (hr h01.2).elim
    refine ⟨⟨hmem, fun w _ ↦ ?_⟩, ⟨hmem, fun w _ ↦ ?_⟩⟩
    · rw [hAw0, neg_zero, smoothedConjReal_zero hν_pos hν_le hη]
      have hmax := smoothedConjGrad_isMaxOn hν_pos hν_le hη (-(witnessMatrix.mulVec w)) hd0_cap
      have hterm0 : smoothedConjPrimalTerm η (-(witnessMatrix.mulVec w)) (uniformDist 2) = 0 := by
        change uniformDist 2 ⬝ᵥ -(witnessMatrix.mulVec w) -
          (1 / η) * uniformRelEntropy (uniformDist 2) = 0
        rw [dotProduct_neg, ← transpose_mulVec_dotProduct_eq, hATd0, zero_dotProduct,
          uniformRelEntropy_uniformDist (by decide)]
        ring
      linarith
    · rw [neg_fenchelConj_indicatorCappedSimplex, neg_fenchelConj_indicatorCappedSimplex, hAw0]
      have h0_eq : (⨅ d ∈ cappedSimplex 2 1, ((d ⬝ᵥ (0 : Fin 2 → ℝ) : ℝ) : EReal)) =
          ((0 : ℝ) : EReal) :=
        le_antisymm ((iInf₂_le (uniformDist 2) hd0_cap).trans (by simp))
          (le_iInf fun _ ↦ le_iInf fun _ ↦ by simp)
      rw [h0_eq]
      refine (iInf₂_le (uniformDist 2) hd0_cap).trans ?_
      rw [← transpose_mulVec_dotProduct_eq, hATd0, zero_dotProduct]
  · simp only [h01, ↓reduceIte]
    by_cases h0 : (0 : Fin 2) ∈ J
    · simp only [h0, ↓reduceIte]
      have h1_not : (1 : Fin 2) ∉ J := fun h1 ↦ h01 ⟨h0, h1⟩
      have hmem : stdBasis 2 0 ∈ convexHull ℝ (activeBasisSet J) :=
        subset_convexHull ℝ _ ⟨0, h0, rfl⟩
      have honly : ∀ r : Fin 2, r ≠ 0 → r ∉ J := fun r hr ↦ by
        fin_cases r
        · exact (hr rfl).elim
        · exact h1_not
      refine ⟨⟨hmem, fun w hw ↦ ?_⟩, ⟨hmem, fun w hw ↦ ?_⟩⟩
      · rw [eq_stdBasis_of_mem_convexHull_singleton honly hw]
      · rw [eq_stdBasis_of_mem_convexHull_singleton honly hw]
    · simp only [h0, ↓reduceIte]
      have h1 : (1 : Fin 2) ∈ J := by
        obtain ⟨r, hr⟩ := hJ
        fin_cases r
        · exact (h0 hr).elim
        · exact hr
      have hmem : stdBasis 2 1 ∈ convexHull ℝ (activeBasisSet J) :=
        subset_convexHull ℝ _ ⟨1, h1, rfl⟩
      have honly : ∀ r : Fin 2, r ≠ 1 → r ∉ J := fun r hr ↦ by
        fin_cases r
        · exact h0
        · exact (hr rfl).elim
      refine ⟨⟨hmem, fun w hw ↦ ?_⟩, ⟨hmem, fun w hw ↦ ?_⟩⟩
      · rw [eq_stdBasis_of_mem_convexHull_singleton honly hw]
      · rw [eq_stdBasis_of_mem_convexHull_singleton honly hw]

private noncomputable def recInstantiationTrace (ν η : ℝ) (mode : Fin 3) :
    ℕ → (Fin 2 → ℝ) × (Fin 2 → ℝ) × Fin 2 × Finset (Fin 2)
  | 0 =>
    let d0 := uniformDist 2
    (uniformDist 2, d0, bestWitnessHyp d0, ∅)
  | k + 1 =>
    let prev := recInstantiationTrace ν η mode k
    let w_prev := prev.1
    let d_prev := prev.2.1
    let j_prev := prev.2.2.1
    let J_next := insert j_prev prev.2.2.2
    let w_next :=
      if k = 0 then stdBasis 2 j_prev
      else
        let w1 := shortStepFWRule η witnessMatrix w_prev (stdBasis 2 j_prev) prev.2.2.2 d_prev
        let w2 := witnessOptimalSecRule witnessMatrix J_next
        if mode = 0 then w1
        else if mode = 1 then
          if smoothedConjReal ν η (-(witnessMatrix.mulVec w1)) ≤
              smoothedConjReal ν η (-(witnessMatrix.mulVec w2))
          then w1 else w2
        else w2
    let d_next := smoothedConjGrad ν η (-(witnessMatrix.mulVec w_next))
    (w_next, d_next, bestWitnessHyp d_next, J_next)

private lemma recInstantiationTrace_J_eq (ν η : ℝ) (mode : Fin 3) (t : ℕ) :
    (recInstantiationTrace ν η mode t).2.2.2 =
      activeIndices (fun τ ↦ (recInstantiationTrace ν η mode τ).2.2.1) t := by
  induction t with
  | zero =>
    rw [activeIndices_def]
    simp [recInstantiationTrace]
  | succ k ih =>
    rw [activeIndices_def] at ih ⊢
    change insert (recInstantiationTrace ν η mode k).2.2.1
      (recInstantiationTrace ν η mode k).2.2.2 = _
    rw [ih]
    ext r
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Iio]
    constructor
    · rintro (rfl | ⟨τ, hτ, rfl⟩)
      · exact ⟨k, Nat.lt_succ_self k, rfl⟩
      · exact ⟨τ, Nat.lt_succ_of_lt hτ, rfl⟩
    · rintro ⟨τ, hτ, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hτ with hlt | rfl
      · exact Or.inr ⟨τ, hlt, rfl⟩
      · exact Or.inl rfl

/-- Unconditional non-degenerate joint-hypothesis witness for the four full-trace instantiations
of **Theorem 3** (`cerlpb_convergence_guarantee`, `erlpb_convergence_guarantee`,
`erlpb_pure_convergence_guarantee`, and `mlpboost_lpboost_convergence_guarantee`) on
`A = !![1, -1; -1, 1]`, `ν = 1`, `ε = 4`, `g = 0` with `η = (2 * log (2 / 1)) / 4 < 3 / 4`. -/
theorem nonvacuity_secondary_rule_instantiations :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (ν ε g : ℝ) (secRule : SecondaryRule 2 2)
      (w_c : ℕ → Fin 2 → ℝ) (d_c : ℕ → Fin 2 → ℝ) (j_c : ℕ → Fin 2)
      (w_m : ℕ → Fin 2 → ℝ) (d_m : ℕ → Fin 2 → ℝ) (j_m : ℕ → Fin 2)
      (w_p : ℕ → Fin 2 → ℝ) (d_p : ℕ → Fin 2 → ℝ) (j_p : ℕ → Fin 2),
      let η := (2 * Real.log ((2 : ℝ) / ν)) / ε
      HasBoundedEntries A ∧ A ≠ 0 ∧ 0 < ν ∧ ν < (2 : ℕ) ∧ 0 < ε ∧ 0 < η ∧ η < 3 / 4 ∧
      (d_c 0 = uniformDist 2 ∧ w_c 1 = stdBasis 2 (j_c 0) ∧
        (∀ t ≥ 1, d_c t = smoothedConjGrad ν η (-(A.mulVec (w_c t)))) ∧
        (∀ t ≥ 1, w_c (t + 1) =
          shortStepFWRule η A (w_c t) (stdBasis 2 (j_c t)) (activeIndices j_c t) (d_c t)) ∧
        (∀ t : ℕ, g ≤ (A.transpose.mulVec (d_c t)) (j_c t))) ∧
      (d_m 0 = uniformDist 2 ∧ w_m 1 = stdBasis 2 (j_m 0) ∧
        (∀ t ≥ 1, d_m t = smoothedConjGrad ν η (-(A.mulVec (w_m t)))) ∧
        (∀ t ≥ 1, IsERLPBoostSecondaryOutput A ν η (activeIndices j_m (t + 1))
          (secRule A (activeIndices j_m (t + 1)))) ∧
        (∀ t ≥ 1, IsLPBoostSecondaryOutput A ν (activeIndices j_m (t + 1))
          (secRule A (activeIndices j_m (t + 1)))) ∧
        (∀ t ≥ 1,
          let w1 := shortStepFWRule η A (w_m t) (stdBasis 2 (j_m t)) (activeIndices j_m t) (d_m t)
          let w2 := secRule A (activeIndices j_m (t + 1))
          w_m (t + 1) =
            if smoothedConjReal ν η (-(A.mulVec w1)) ≤ smoothedConjReal ν η (-(A.mulVec w2))
            then w1 else w2) ∧
        (∀ t : ℕ, g ≤ (A.transpose.mulVec (d_m t)) (j_m t))) ∧
      (d_p 0 = uniformDist 2 ∧ w_p 1 = stdBasis 2 (j_p 0) ∧
        (∀ t ≥ 1, d_p t = smoothedConjGrad ν η (-(A.mulVec (w_p t)))) ∧
        (∀ t ≥ 1, IsERLPBoostSecondaryOutput A ν η (activeIndices j_p (t + 1))
          (secRule A (activeIndices j_p (t + 1)))) ∧
        (∀ t ≥ 1, w_p (t + 1) = secRule A (activeIndices j_p (t + 1))) ∧
        (∀ t : ℕ, g ≤ (A.transpose.mulVec (d_p t)) (j_p t))) := by
  let ν : ℝ := 1
  let ε : ℝ := 4
  let η : ℝ := (2 * Real.log ((2 : ℝ) / ν)) / ε
  obtain ⟨hη_pos, hη_lt, _⟩ := witnessEta_bounds
  let tc := recInstantiationTrace ν η 0
  let tm := recInstantiationTrace ν η 1
  let tp := recInstantiationTrace ν η 2
  let w_c := fun t ↦ (tc t).1
  let d_c := fun t ↦ (tc t).2.1
  let j_c := fun t ↦ (tc t).2.2.1
  let w_m := fun t ↦ (tm t).1
  let d_m := fun t ↦ (tm t).2.1
  let j_m := fun t ↦ (tm t).2.2.1
  let w_p := fun t ↦ (tp t).1
  let d_p := fun t ↦ (tp t).2.1
  let j_p := fun t ↦ (tp t).2.2.1
  have hJ_ne : ∀ (j : ℕ → Fin 2) (t : ℕ), (activeIndices j (t + 1)).Nonempty :=
    fun j t ↦ ⟨j 0, Finset.mem_image.mpr ⟨0, Finset.mem_Iio.mpr (Nat.succ_pos t), rfl⟩⟩
  have hd_step_gen : ∀ (mode : Fin 3) (t : ℕ), t ≥ 1 →
      (recInstantiationTrace ν η mode t).2.1 =
        smoothedConjGrad ν η (-(witnessMatrix.mulVec (recInstantiationTrace ν η mode t).1)) := by
    intro mode t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    rfl
  have hwl_gen : ∀ (mode : Fin 3) (t : ℕ),
      0 ≤ (witnessMatrix.transpose.mulVec (recInstantiationTrace ν η mode t).2.1)
        (recInstantiationTrace ν η mode t).2.2.1 := by
    intro mode t
    cases t with
    | zero => exact bestWitnessHyp_edge_nonneg _
    | succ k => exact bestWitnessHyp_edge_nonneg _
  refine ⟨witnessMatrix, ν, ε, 0, witnessOptimalSecRule,
    w_c, d_c, j_c, w_m, d_m, j_m, w_p, d_p, j_p,
    witnessMatrix_hasBoundedEntries, witnessMatrix_ne_zero, by norm_num, by norm_num, by norm_num,
    hη_pos, hη_lt,
    ⟨rfl, rfl, hd_step_gen 0, fun t ht ↦ ?_, hwl_gen 0⟩,
    ⟨rfl, rfl, hd_step_gen 1,
      fun t _ ↦ (witnessOptimalSecRule_isERLPBoost_and_isLPBoost hη_pos (hJ_ne j_m t)).1,
      fun t _ ↦ (witnessOptimalSecRule_isERLPBoost_and_isLPBoost hη_pos (hJ_ne j_m t)).2,
      fun t ht ↦ ?_, hwl_gen 1⟩,
    ⟨rfl, rfl, hd_step_gen 2,
      fun t _ ↦ (witnessOptimalSecRule_isERLPBoost_and_isLPBoost hη_pos (hJ_ne j_p t)).1,
      fun t ht ↦ ?_, hwl_gen 2⟩⟩
  · have ht0 : t ≠ 0 := by omega
    change (recInstantiationTrace ν η 0 (t + 1)).1 = _
    simp only [recInstantiationTrace, ht0, ↓reduceIte, shortStepFWRule_apply]
    rfl
  · have ht0 : t ≠ 0 := by omega
    have hJeq := recInstantiationTrace_J_eq ν η 1 (t + 1)
    change (recInstantiationTrace ν η 1 (t + 1)).1 = _
    simp only [recInstantiationTrace, ht0, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide]
    have hJ_step : insert (tm t).2.2.1 (tm t).2.2.2 = activeIndices j_m (t + 1) := hJeq
    rw [hJ_step]
    simp only [shortStepFWRule_apply]
    rfl
  · have ht0 : t ≠ 0 := by omega
    have hJeq := recInstantiationTrace_J_eq ν η 2 (t + 1)
    change (recInstantiationTrace ν η 2 (t + 1)).1 = _
    simp only [recInstantiationTrace, ht0, ↓reduceIte, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide]
    exact congrArg (witnessOptimalSecRule witnessMatrix) hJeq

private lemma IsPairwiseFWUpdate.support_subset {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {ν η : ℝ}
    {w_t : Fin n → ℝ} {j_next : Fin n} {J_t : Finset (Fin n)} {d_t : Fin m → ℝ}
    {lam_t lam_max : ℝ} {w_fw : Fin n → ℝ}
    (hpfw : IsPairwiseFWUpdate A ν η w_t (stdBasis n j_next) J_t d_t lam_t lam_max w_fw) :
    Finset.univ.filter (fun r ↦ 0 < w_fw r) ⊆ insert j_next J_t := by
  classical
  obtain ⟨E_t, j_away, α, hE_sub, _, _, _, hw_t, _, _, hlam_mem, _, hw_fw⟩ := hpfw
  intro r hr
  have hr_pos : 0 < w_fw r := (Finset.mem_filter.mp hr).2
  by_cases hreq : r = j_next
  · exact Finset.mem_insert.mpr (Or.inl hreq)
  · refine Finset.mem_insert.mpr (Or.inr (hE_sub ?_))
    rw [hw_fw] at hr_pos
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      stdBasis_apply_of_ne n hreq, zero_sub, mul_neg] at hr_pos
    have haway_nonneg : 0 ≤ lam_t * stdBasis n j_away r :=
      mul_nonneg hlam_mem.1 ((stdBasis_mem_probSimplex n j_away).1 r)
    have hwt_pos : 0 < w_t r := by linarith
    by_contra hr_not
    have hwt0 : w_t r = 0 := by
      rw [hw_t, Finset.sum_apply]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne : r ≠ k := fun h ↦ hr_not (h ▸ hk)
      simp only [Pi.smul_apply, smul_eq_mul, stdBasis_apply_of_ne n hne, mul_zero]
    linarith

private noncomputable def pairwiseStepGeneral (ν η : ℝ) (w_t : Fin 2 → ℝ) (j_next : Fin 2)
    (d_t : Fin 2 → ℝ) : ℝ × ℝ × (Fin 2 → ℝ) :=
  by classical exact
    if h : 0 < ν ∧ ν ≤ (2 : ℕ) ∧ 0 < η ∧ w_t ∈ probSimplex 2 then
      Classical.choose (exists_pairwiseFWUpdate_self h.1 h.2.1 h.2.2.1 witnessMatrix w_t j_next
        d_t h.2.2.2)
    else (0, 0, w_t)

private lemma pairwiseStepGeneral_spec {ν η : ℝ} {w_t : Fin 2 → ℝ}
    (hν_pos : 0 < ν) (hν_le : ν ≤ (2 : ℕ)) (hη : 0 < η) (hw : w_t ∈ probSimplex 2)
    (j_next : Fin 2) (d_t : Fin 2 → ℝ) :
    let p := pairwiseStepGeneral ν η w_t j_next d_t
    IsPairwiseFWUpdate witnessMatrix ν η w_t (stdBasis 2 j_next)
      (Finset.univ.filter (fun r ↦ 0 < w_t r)) d_t p.1 p.2.1 p.2.2 := by
  classical
  have hcond : 0 < ν ∧ ν ≤ (2 : ℕ) ∧ 0 < η ∧ w_t ∈ probSimplex 2 := ⟨hν_pos, hν_le, hη, hw⟩
  dsimp only [pairwiseStepGeneral]
  simp only [hcond]
  exact Classical.choose_spec
    (exists_pairwiseFWUpdate_self hν_pos hν_le hη witnessMatrix w_t j_next d_t hw)

private noncomputable def pairwiseSoftMarginW (ν η : ℝ) : ℕ → Fin 2 → ℝ
  | 0 => stdBasis 2 0
  | 1 => stdBasis 2 (bestWitnessHyp (uniformDist 2))
  | k + 2 =>
    let wt := pairwiseSoftMarginW ν η (k + 1)
    let dt := smoothedConjGrad ν η (-(witnessMatrix.mulVec wt))
    let jt := bestWitnessHyp dt
    let w1 := (pairwiseStepGeneral ν η wt jt dt).2.2
    let w2 := stdBasis 2 0
    if smoothedConjReal ν η (-(witnessMatrix.mulVec w1)) ≤
        smoothedConjReal ν η (-(witnessMatrix.mulVec w2))
    then w1 else w2

/-- Unconditional non-degenerate joint-hypothesis witness for **Corollary 1 (soft-margin
guarantee)** (`pairwise_fw_softMargin_guarantee`), constructing a recursive trace satisfying
Algorithm 1, Algorithm 4, the weak-learner edge condition `g = 0`, and the good-step threshold at
`T = 1` on `A = !![1, -1; -1, 1]`, `ν = 1`, `ε = 4`, with `η = (2 * log (2 / 1)) / 4 < 3 / 4`. -/
theorem nonvacuity_pairwise_softMargin :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (ν ε g : ℝ)
      (w_fw : ℕ → Fin 2 → ℝ) (secRule : SecondaryRule 2 2)
      (w : ℕ → Fin 2 → ℝ) (d : ℕ → Fin 2 → ℝ) (j : ℕ → Fin 2)
      (lam lam_max : ℕ → ℝ) (T : ℕ),
      let η := (2 * Real.log ((2 : ℝ) / ν)) / ε
      HasBoundedEntries A ∧ A ≠ 0 ∧ 0 < ν ∧ ν < (2 : ℕ) ∧ 0 < ε ∧ 0 < η ∧ η < 3 / 4 ∧
      (∀ t ≥ 1,
        IsPairwiseFWUpdate A ν η (w t) (stdBasis 2 (j t)) (activeIndices j t) (d t)
          (lam t) (lam_max t) (w_fw t)) ∧
      IsBoostingTrace A ν η w_fw secRule w d j ∧
      (∀ t : ℕ, g ≤ (A.transpose.mulVec (d t)) (j t)) ∧
      1 ≤ T ∧
      (32 / ε ^ 2) * Real.log ((2 : ℝ) / ν) - 2 ≤ (goodStepCount lam lam_max T : ℝ) := by
  let ν : ℝ := 1
  let ε : ℝ := 4
  let η : ℝ := (2 * Real.log ((2 : ℝ) / ν)) / ε
  obtain ⟨hη_pos, hη_lt, hT_zero⟩ := witnessEta_bounds
  let w := pairwiseSoftMarginW ν η
  let d : ℕ → Fin 2 → ℝ := fun t ↦
    if t = 0 then uniformDist 2 else smoothedConjGrad ν η (-(witnessMatrix.mulVec (w t)))
  let j : ℕ → Fin 2 := fun t ↦ bestWitnessHyp (d t)
  let secRule : SecondaryRule 2 2 := fun _ _ ↦ stdBasis 2 0
  let step : ℕ → ℝ × ℝ × (Fin 2 → ℝ) := fun t ↦ pairwiseStepGeneral ν η (w t) (j t) (d t)
  let lam : ℕ → ℝ := fun t ↦ (step t).1
  let lam_max : ℕ → ℝ := fun t ↦ (step t).2.1
  let w_fw : ℕ → Fin 2 → ℝ := fun t ↦ (step t).2.2
  have hj0 : j 0 = 0 := by
    change bestWitnessHyp (uniformDist 2) = 0
    simp [bestWitnessHyp, witnessMatrix_transpose_mulVec_uniform]
  have htrace : IsBoostingTrace witnessMatrix ν η w_fw secRule w d j := by
    refine ⟨rfl, rfl, fun t ht ↦ ?_, fun _ _ ↦ stdBasis_mem_probSimplex 2 0, fun t ht ↦ ?_⟩
    · have ht0 : t ≠ 0 := by omega
      simp [d, ht0]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
      have hd_eq : d (k + 1) = smoothedConjGrad ν η (-(witnessMatrix.mulVec (w (k + 1)))) := by
        simp [d]
      have hj_eq : j (k + 1) =
          bestWitnessHyp (smoothedConjGrad ν η (-(witnessMatrix.mulVec (w (k + 1))))) := by
        simp [j, hd_eq]
      change pairwiseSoftMarginW ν η (k + 2) = _
      simp only [pairwiseSoftMarginW, w_fw, step, secRule, hd_eq, hj_eq, w]
  have hw_inv : ∀ t ≥ 1,
      w t ∈ probSimplex 2 ∧ Finset.univ.filter (fun r ↦ 0 < w t r) ⊆ activeIndices j t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      refine ⟨by rw [htrace.2.1]; exact stdBasis_mem_probSimplex 2 (j 0), fun r hr ↦ ?_⟩
      have hr_pos : 0 < stdBasis 2 (j 0) r := by
        rw [← htrace.2.1]; exact (Finset.mem_filter.mp hr).2
      have hreq : r = j 0 := by
        by_contra hne
        rw [stdBasis_apply_of_ne 2 hne] at hr_pos
        exact lt_irrefl 0 hr_pos
      subst hreq
      exact Finset.mem_image.mpr ⟨0, Finset.mem_Iio.mpr zero_lt_one, rfl⟩
    | succ s hs ih =>
      have hstep := htrace.2.2.2.2 s hs
      dsimp only at hstep
      have hpfw_s := (pairwiseStepGeneral_spec (by norm_num : (0 : ℝ) < ν)
        (by norm_num : ν ≤ (2 : ℕ)) hη_pos ih.1 (j s) (d s)).mono_active ih.2
      have hact_succ : insert (j s) (activeIndices j s) = activeIndices j (s + 1) := by
        ext r
        simp only [Finset.mem_insert, activeIndices_def, Finset.mem_image, Finset.mem_Iio]
        constructor
        · rintro (rfl | ⟨τ, hτ, rfl⟩)
          · exact ⟨s, Nat.lt_succ_self s, rfl⟩
          · exact ⟨τ, Nat.lt_succ_of_lt hτ, rfl⟩
        · rintro ⟨τ, hτ, rfl⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hτ with hlt | rfl
          · exact Or.inr ⟨τ, hlt, rfl⟩
          · exact Or.inl rfl
      rw [hstep]
      split_ifs
      · refine ⟨hpfw_s.mem_probSimplex, ?_⟩
        rw [← hact_succ]
        exact hpfw_s.support_subset
      · refine ⟨stdBasis_mem_probSimplex 2 0, fun r hr ↦ ?_⟩
        have hr_pos : 0 < stdBasis 2 0 r := (Finset.mem_filter.mp hr).2
        have hr0 : r = 0 := by
          by_contra hne
          rw [stdBasis_apply_of_ne 2 hne] at hr_pos
          exact lt_irrefl 0 hr_pos
        subst hr0
        exact Finset.mem_image.mpr ⟨0, Finset.mem_Iio.mpr (Nat.succ_pos s), hj0⟩
  have hpfw : ∀ t ≥ 1,
      IsPairwiseFWUpdate witnessMatrix ν η (w t) (stdBasis 2 (j t)) (activeIndices j t)
        (d t) (lam t) (lam_max t) (w_fw t) :=
    fun t ht ↦ (pairwiseStepGeneral_spec (by norm_num : (0 : ℝ) < ν)
      (by norm_num : ν ≤ (2 : ℕ)) hη_pos (hw_inv t ht).1 (j t) (d t)).mono_active (hw_inv t ht).2
  have hT_bound : (32 / ε ^ 2) * Real.log ((2 : ℝ) / ν) - 2 ≤
      (goodStepCount lam lam_max 1 : ℝ) := by
    rw [goodStepCount_one, Nat.cast_zero]
    exact hT_zero
  exact ⟨witnessMatrix, ν, ε, 0, w_fw, secRule, w, d, j, lam, lam_max, 1,
    witnessMatrix_hasBoundedEntries, witnessMatrix_ne_zero, by norm_num, by norm_num, by norm_num,
    hη_pos, hη_lt, hpfw, htrace, fun t ↦ bestWitnessHyp_edge_nonneg (d t), le_rfl, hT_bound⟩

end

end Papers.arxiv_2209_10831
