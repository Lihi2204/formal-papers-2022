module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "Computing the theta
   function", arXiv:2208.05405, https://arxiv.org/abs/2208.05405. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_05405.DiscreteGaussianSlices
public import Papers.arxiv_2208_05405.DiscreteGaussianStepZero
public import Papers.arxiv_2208_05405.MainAlgorithm

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Constructive Discrete Gaussian Sampling Algorithm (Section 2.4 and Theorem 7.4)

This module formalizes the constructive sequential coordinate-slicing algorithm of Section 7.3,
the black-box shifted-theta oracle reduction of Section 2.4 (`blackBoxGaussianSamplerWithCost`,
`discrete_gaussian_sampling_of_theta_oracle`), and the repaired polynomial-time discrete Gaussian
sampling theorem (`discreteGaussianSamplerWithCost`, `theorem_7_4`) from Alexander Barvinok,
*Computing the theta function* (`arXiv:2208.05405`).

All results in this module—both the black-box reduction
`discrete_gaussian_sampling_of_theta_oracle` and `theorem_7_4` (which instantiates the oracle via
`reciprocal_theta_fpras_amplified` and `MeasureTheory.exists_amplified_logConcave_integration`,
derived from `MeasureTheory.lovasz_vempala_logConcave_integration`)—are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.
-/

namespace Papers.arxiv_2208_05405

open Filter Matrix MeasureTheory
open scoped ENNReal NNReal Real InnerProductSpace Matrix.Norms.L2Operator Topology

public section

/-- Constructive coordinate-slicing sampler with explicit accumulated query-cost counter,
parameterized by a black-box shifted-theta oracle family (`Section 2.4` / `Section 7.3`). -/
@[nolint defsWithUnderscore]
noncomputable def blackBoxCoordSamplerWithCost (l : ℕ)
    (thetaOracle : ∀ k : ℕ, Matrix (Fin k) (Fin k) ℝ → EuclideanSpace ℝ (Fin k) → PMF (ℝ × ℕ)) :
    ∀ {m : ℕ}, Matrix (Fin m) (Fin m) ℝ → EuclideanSpace ℝ (Fin m) → PMF ((Fin m → ℤ) × ℕ)
  | 0, _, _ => PMF.pure (0, 0)
  | m + 1, B, η =>
    let B' := B.submatrix Fin.castSucc Fin.castSucc
    let α_fn : Fin (2 * l + 3) → ℤ := windowInt (η (Fin.last m)) l
    let η'_fn : Fin (2 * l + 3) → EuclideanSpace ℝ (Fin m) := fun j ↦ schurShift B η (α_fn j)
    (pmfPiFin fun j : Fin (2 * l + 3) ↦ thetaOracle m B' (η'_fn j)).bind fun res ↦
      let stepCost : ℕ := ∑ j : Fin (2 * l + 3), (res j).2
      let w_hat : Fin (2 * l + 3) → ℝ := fun j ↦
        Real.exp (-schurDistSq B η (α_fn j)) * (res j).1
      (finiteNormalizedPMF w_hat ⟨l + 1, by omega⟩).bind fun j ↦
        (blackBoxCoordSamplerWithCost l thetaOracle B' (η'_fn j)).bind fun p ↦
          PMF.pure (Fin.snoc p.1 (α_fn j), stepCost + p.2)

/-- Constructive lattice discrete Gaussian sampler parameterized by a shifted-theta oracle family
(`Section 2.4`, `main.tex:159-165`), returning `(sampled_point, total_oracle_queries)`. -/
@[nolint defsWithUnderscore]
noncomputable def blackBoxGaussianSamplerWithCost {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Λ : Submodule ℤ E} [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {n : ℕ} (u : Module.Basis (Fin n) ℤ Λ) (l : ℕ)
    (thetaOracle : ∀ k : ℕ, Matrix (Fin k) (Fin k) ℝ → EuclideanSpace ℝ (Fin k) → PMF (ℝ × ℕ))
    (v : E) : PMF (Λ × ℕ) :=
  let B := Matrix.gram ℝ fun i : Fin n ↦ (u i : E)
  let η : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (⇑((u.ofZLatticeBasis ℝ Λ).repr v))
  (blackBoxCoordSamplerWithCost l thetaOracle B η).map fun p ↦ (basisVecMap u p.1, p.2)

theorem blackBoxGaussianSamplerWithCost_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Λ : Submodule ℤ E} [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {n : ℕ} (u : Module.Basis (Fin n) ℤ Λ) (l : ℕ)
    (thetaOracle : ∀ k : ℕ, Matrix (Fin k) (Fin k) ℝ → EuclideanSpace ℝ (Fin k) → PMF (ℝ × ℕ))
    (v : E) :
    blackBoxGaussianSamplerWithCost u l thetaOracle v =
      (blackBoxCoordSamplerWithCost l thetaOracle
        (Matrix.gram ℝ fun i : Fin n ↦ (u i : E))
        (WithLp.toLp 2 (⇑((u.ofZLatticeBasis ℝ Λ).repr v)))).map
        fun p ↦ (basisVecMap u p.1, p.2) := by
  rfl

private lemma tsum_subtype_le_of_subset {p : ℤ → ℝ} (hp_nn : ∀ x, 0 ≤ p x)
    (hp_sum : Summable p) {s t : Set ℤ} (hst : s ⊆ t) :
    (∑' x : s, p x.1) ≤ ∑' x : t, p x.1 := by
  let incl : s → t := fun x ↦ ⟨x.1, hst x.2⟩
  have hincl : Function.Injective incl := fun x₁ x₂ h ↦
    Subtype.ext (congrArg (Subtype.val : t → ℤ) h)
  exact (hp_sum.comp_injective Subtype.val_injective).tsum_le_tsum_of_inj incl hincl
    (fun _ _ ↦ hp_nn _) (fun _ ↦ le_rfl) (hp_sum.comp_injective Subtype.val_injective)

-- Single-step marginal TV distance bound when all `2 * l + 3` oracle calls succeed
private lemma pmfTVDist_step_marginal_le {m : ℕ} {B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hB : B.PosDef) (η : EuclideanSpace ℝ (Fin (m + 1))) {l : ℕ} {τ ρ : ℝ}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1 / 2)
    (htail : (∑' α : {α : ℤ // (l : ℝ) < |(α : ℝ) - η (Fin.last m)|},
        (coordMarginalPMF B η α.1).toReal) ≤ τ)
    {est : Fin (2 * l + 3) → ℝ}
    (hest : ∀ j : Fin (2 * l + 3),
      |est j - (B.submatrix Fin.castSucc Fin.castSucc).posDefThetaShift
          (schurShift B η (windowInt (η (Fin.last m)) l j))| ≤
        ρ * (B.submatrix Fin.castSucc Fin.castSucc).posDefThetaShift
          (schurShift B η (windowInt (η (Fin.last m)) l j))) :
    let α_fn := windowInt (η (Fin.last m)) l
    let w_hat : Fin (2 * l + 3) → ℝ := fun j ↦ Real.exp (-schurDistSq B η (α_fn j)) * est j
    pmfTVDist ((finiteNormalizedPMF w_hat ⟨l + 1, by omega⟩).map α_fn)
      (coordMarginalPMF B η) ≤ τ + 2 * ρ := by
  intro α_fn w_hat
  let B' := B.submatrix Fin.castSucc Fin.castSucc
  have hB' : B'.PosDef := hB.submatrix (Fin.castSucc_injective m)
  have hθ_pos := hB.posDefThetaShift_pos η
  have hmarg := (coordDiscreteGaussianPMF_succ_eq_bind hB η).1
  let w_true : ℤ → ℝ := fun α ↦
    Real.exp (-schurDistSq B η α) * B'.posDefThetaShift (schurShift B η α)
  have hw_true_pos : ∀ α : ℤ, 0 < w_true α := fun α ↦
    mul_pos (Real.exp_pos _) (hB'.posDefThetaShift_pos _)
  have hw_hat_pos : ∀ j : Fin (2 * l + 3), 0 < w_hat j := fun j ↦ by
    have hj := (abs_le.mp (hest j)).1
    have hθj := hB'.posDefThetaShift_pos (schurShift B η (α_fn j))
    have hest_pos : 0 < est j := by nlinarith
    exact mul_pos (Real.exp_pos _) hest_pos
  have hw_hat_err : ∀ j : Fin (2 * l + 3),
      |w_hat j - w_true (α_fn j)| ≤ ρ * w_true (α_fn j) := fun j ↦ by
    dsimp [w_hat, w_true]
    rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hest j) (Real.exp_pos _).le
  let Z_I : ℝ := ∑ j : Fin (2 * l + 3), w_true (α_fn j)
  let Z_hat : ℝ := ∑ j : Fin (2 * l + 3), w_hat j
  have hZ_I_pos : 0 < Z_I :=
    Finset.sum_pos (fun j _ ↦ hw_true_pos (α_fn j)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hZ_hat_pos : 0 < Z_hat :=
    Finset.sum_pos (fun j _ ↦ hw_hat_pos j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hZ_err : |Z_hat - Z_I| ≤ ρ * Z_I := by
    dsimp [Z_hat, Z_I]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hw_hat_err j)
  have hZ_hat_ge : (1 - ρ) * Z_I ≤ Z_hat := by linarith [(abs_le.mp hZ_err).1]
  -- Conditional true PMF on the window
  let p_cond_fin : PMF (Fin (2 * l + 3)) :=
    finiteNormalizedPMF (fun j ↦ w_true (α_fn j)) ⟨l + 1, by omega⟩
  let p_hat_fin : PMF (Fin (2 * l + 3)) :=
    finiteNormalizedPMF w_hat ⟨l + 1, by omega⟩
  -- Step A: `TV(p_hat_fin.map α_fn, p_cond_fin.map α_fn) ≤ 2 * ρ`
  have htv_hat_cond : pmfTVDist (p_hat_fin.map α_fn) (p_cond_fin.map α_fn) ≤ 2 * ρ := by
    have hinj := windowInt_injective (η (Fin.last m)) l
    let im : Finset ℤ := Finset.univ.image α_fn
    have hmap_val : ∀ (q : PMF (Fin (2 * l + 3))) (j : Fin (2 * l + 3)),
        (q.map α_fn (α_fn j)).toReal = (q j).toReal := fun q j ↦ by
      classical
      rw [PMF.map_apply, tsum_eq_single j]
      · simp
      · intro j' hj'
        have hne : α_fn j ≠ α_fn j' := fun h ↦ hj' (hinj h.symm)
        simp [hne]
    have hmap_out : ∀ (q : PMF (Fin (2 * l + 3))) (α : ℤ), α ∉ im → (q.map α_fn α).toReal = 0 :=
      fun q α hα ↦ by
        classical
        have hzero : q.map α_fn α = 0 := by
          rw [PMF.map_apply]
          refine (tsum_congr fun j ↦ ?_).trans tsum_zero
          have hne : α ≠ α_fn j := fun heq ↦
            hα (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq.symm⟩)
          simp [hne]
        rw [hzero, ENNReal.toReal_zero]
    rw [pmfTVDist_def, tsum_eq_sum (s := im) fun α hα ↦ by
      rw [hmap_out _ α hα, hmap_out _ α hα, sub_self, abs_zero]]
    rw [Finset.sum_image fun j₁ _ j₂ _ h ↦ hinj h]
    have hterm : ∀ j : Fin (2 * l + 3),
        |(p_hat_fin.map α_fn (α_fn j)).toReal - (p_cond_fin.map α_fn (α_fn j)).toReal| ≤
          4 * ρ * (w_true (α_fn j) / Z_I) := fun j ↦ by
      rw [hmap_val, hmap_val,
        toReal_finiteNormalizedPMF_of_pos _ (fun i ↦ (hw_hat_pos i).le) hZ_hat_pos j,
        toReal_finiteNormalizedPMF_of_pos _ (fun i ↦ (hw_true_pos _).le) hZ_I_pos j]
      have hsplit : w_hat j / Z_hat - w_true (α_fn j) / Z_I =
          (w_hat j - w_true (α_fn j)) / Z_hat +
            w_true (α_fn j) * (Z_I - Z_hat) / (Z_hat * Z_I) := by
        field_simp [hZ_hat_pos.ne', hZ_I_pos.ne']; ring
      rw [hsplit]
      have h1mr_pos : 0 < 1 - ρ := by linarith only [hρ₁]
      have h1 : |(w_hat j - w_true (α_fn j)) / Z_hat| ≤
          ρ * w_true (α_fn j) / ((1 - ρ) * Z_I) := by
        rw [abs_div, abs_of_pos hZ_hat_pos]
        exact div_le_div₀ (mul_nonneg hρ₀.le (hw_true_pos _).le) (hw_hat_err j)
          (mul_pos h1mr_pos hZ_I_pos) hZ_hat_ge
      have h2 : |w_true (α_fn j) * (Z_I - Z_hat) / (Z_hat * Z_I)| ≤
          ρ * w_true (α_fn j) / ((1 - ρ) * Z_I) := by
        rw [abs_div, abs_mul, abs_of_pos (hw_true_pos _), abs_of_pos (mul_pos hZ_hat_pos hZ_I_pos),
          abs_sub_comm]
        calc w_true (α_fn j) * |Z_hat - Z_I| / (Z_hat * Z_I)
            ≤ w_true (α_fn j) * (ρ * Z_I) / (((1 - ρ) * Z_I) * Z_I) := by
              refine div_le_div₀
                (mul_nonneg (hw_true_pos _).le (mul_nonneg hρ₀.le hZ_I_pos.le))
                (mul_le_mul_of_nonneg_left hZ_err (hw_true_pos _).le)
                (mul_pos (mul_pos h1mr_pos hZ_I_pos) hZ_I_pos)
                (mul_le_mul_of_nonneg_right hZ_hat_ge hZ_I_pos.le)
          _ = ρ * w_true (α_fn j) / ((1 - ρ) * Z_I) := by
              field_simp [hZ_I_pos.ne', h1mr_pos.ne']
      have htri := abs_add_le ((w_hat j - w_true (α_fn j)) / Z_hat)
        (w_true (α_fn j) * (Z_I - Z_hat) / (Z_hat * Z_I))
      have h4 : 2 * (ρ * w_true (α_fn j) / ((1 - ρ) * Z_I)) ≤
          4 * ρ * (w_true (α_fn j) / Z_I) := by
        have hden : (1 / 2 : ℝ) ≤ 1 - ρ := by linarith only [hρ₁]
        calc 2 * (ρ * w_true (α_fn j) / ((1 - ρ) * Z_I))
            = (2 * ρ * (w_true (α_fn j) / Z_I)) / (1 - ρ) := by
              field_simp [hZ_I_pos.ne', h1mr_pos.ne']
          _ ≤ (2 * ρ * (w_true (α_fn j) / Z_I)) / (1 / 2) :=
              div_le_div_of_nonneg_left
                (mul_nonneg (by linarith only [hρ₀])
                  (div_nonneg (hw_true_pos _).le hZ_I_pos.le))
                (by norm_num) hden
          _ = 4 * ρ * (w_true (α_fn j) / Z_I) := by ring
      linarith only [htri, h1, h2, h4]
    calc (1 / 2 : ℝ) * ∑ j : Fin (2 * l + 3),
            |(p_hat_fin.map α_fn (α_fn j)).toReal - (p_cond_fin.map α_fn (α_fn j)).toReal|
        ≤ (1 / 2 : ℝ) * ∑ j : Fin (2 * l + 3), (4 * ρ * (w_true (α_fn j) / Z_I)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm j) (by norm_num)
      _ = 2 * ρ := by
          rw [← Finset.mul_sum, ← Finset.sum_div, show ∑ j, w_true (α_fn j) = Z_I from rfl,
            div_self hZ_I_pos.ne']
          ring
  -- Step B: `TV(p_cond_fin.map α_fn, coordMarginalPMF B η) ≤ τ`
  have htv_cond_true : pmfTVDist (p_cond_fin.map α_fn) (coordMarginalPMF B η) ≤ τ := by
    have hinj := windowInt_injective (η (Fin.last m)) l
    let im : Finset ℤ := Finset.univ.image α_fn
    let p_true := coordMarginalPMF B η
    have hZ_I_div : ∑ j : Fin (2 * l + 3), (p_true (α_fn j)).toReal =
        Z_I / B.posDefThetaShift η := by
      dsimp [p_true, Z_I, w_true, B']
      simp_rw [hmarg]
      rw [← Finset.sum_div]
    have hZ_I_le_θ : Z_I ≤ B.posDefThetaShift η := by
      have hle1 : ∑ α ∈ im, (p_true α).toReal ≤ 1 := by
        rw [← tsum_pmf_toReal p_true]
        exact (summable_pmf_toReal p_true).sum_le_tsum im fun _ _ ↦ ENNReal.toReal_nonneg
      rw [Finset.sum_image fun j₁ _ j₂ _ h ↦ hinj h, hZ_I_div, div_le_one hθ_pos] at hle1
      exact hle1
    have hsplit_tv :=
      (summable_abs_sub_pmf_toReal (p_cond_fin.map α_fn) p_true).tsum_subtype_add_tsum_subtype_compl
        (im : Set ℤ)
    have hon : (∑' α : (im : Set ℤ), |((p_cond_fin.map α_fn) α.1).toReal - (p_true α.1).toReal|) =
        1 - Z_I / B.posDefThetaShift η := by
      rw [Finset.tsum_subtype' im fun α ↦ |((p_cond_fin.map α_fn) α).toReal - (p_true α).toReal|,
        Finset.sum_image fun j₁ _ j₂ _ h ↦ hinj h]
      have hj_eq : ∀ j : Fin (2 * l + 3),
          |((p_cond_fin.map α_fn) (α_fn j)).toReal - (p_true (α_fn j)).toReal| =
            w_true (α_fn j) / Z_I - w_true (α_fn j) / B.posDefThetaShift η := fun j ↦ by
        have hmap_j : ((p_cond_fin.map α_fn) (α_fn j)).toReal = w_true (α_fn j) / Z_I := by
          classical
          rw [PMF.map_apply, tsum_eq_single j]
          · simp only [↓reduceIte]
            dsimp [p_cond_fin]
            rw [toReal_finiteNormalizedPMF_of_pos _ (fun i ↦ (hw_true_pos _).le) hZ_I_pos]
          · intro j' hj'
            have hne : α_fn j ≠ α_fn j' := fun h ↦ hj' (hinj h.symm)
            simp [hne]
        rw [hmap_j, show (p_true (α_fn j)).toReal = w_true (α_fn j) / B.posDefThetaShift η from
          hmarg (α_fn j), abs_of_nonneg]
        exact sub_nonneg.mpr (div_le_div_of_nonneg_left (hw_true_pos _).le hZ_I_pos hZ_I_le_θ)
      rw [Finset.sum_congr rfl fun j _ ↦ hj_eq j, Finset.sum_sub_distrib, ← Finset.sum_div,
        ← Finset.sum_div]
      change Z_I / Z_I - Z_I / B.posDefThetaShift η = _
      rw [div_self hZ_I_pos.ne']
    have hoff_p : (∑' α : ((im : Set ℤ)ᶜ : Set ℤ), (p_true α.1).toReal) =
        1 - Z_I / B.posDefThetaShift η := by
      have hp_split := (summable_pmf_toReal p_true).tsum_subtype_add_tsum_subtype_compl (im : Set ℤ)
      rw [tsum_pmf_toReal p_true] at hp_split
      have hp_on : (∑' α : (im : Set ℤ), (p_true α.1).toReal) = Z_I / B.posDefThetaShift η := by
        rw [Finset.tsum_subtype' im fun α ↦ (p_true α).toReal,
          Finset.sum_image fun j₁ _ j₂ _ h ↦ hinj h, hZ_I_div]
      rw [hp_on] at hp_split
      linarith only [hp_split]
    have hoff : (∑' α : ((im : Set ℤ)ᶜ : Set ℤ),
          |((p_cond_fin.map α_fn) α.1).toReal - (p_true α.1).toReal|) =
        1 - Z_I / B.posDefThetaShift η := by
      have h0 : ∀ α : ((im : Set ℤ)ᶜ : Set ℤ),
          |((p_cond_fin.map α_fn) α.1).toReal - (p_true α.1).toReal| = (p_true α.1).toReal :=
        fun α ↦ by
          have hout : ((p_cond_fin.map α_fn) α.1).toReal = 0 := by
            classical
            have hzero : (p_cond_fin.map α_fn) α.1 = 0 := by
              rw [PMF.map_apply]
              refine (tsum_congr fun j ↦ ?_).trans tsum_zero
              have hne : α.1 ≠ α_fn j := fun heq ↦
                α.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq.symm⟩))
              simp [hne]
            rw [hzero, ENNReal.toReal_zero]
          rw [hout, zero_sub, abs_neg, abs_of_nonneg ENNReal.toReal_nonneg]
      simp_rw [h0]
      exact hoff_p
    have hcompl_le_tail : 1 - Z_I / B.posDefThetaShift η ≤ τ := by
      rw [← hoff_p]
      let T_tail : Set ℤ := {α : ℤ | (l : ℝ) < |(α : ℝ) - η (Fin.last m)|}
      have hsub_tail : ((im : Set ℤ)ᶜ : Set ℤ) ⊆ T_tail := by
        intro α hα
        simp only [T_tail, Set.mem_ofPred_eq]
        by_contra hle
        push Not at hle
        obtain ⟨j, rfl⟩ := exists_windowInt_of_abs_sub_le (η (Fin.last m)) l hle
        exact hα (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
      exact (tsum_subtype_le_of_subset (fun _ ↦ ENNReal.toReal_nonneg)
        (summable_pmf_toReal p_true) hsub_tail).trans htail
    rw [pmfTVDist_def, ← hsplit_tv, hon, hoff]
    linarith only [hcompl_le_tail]
  have htri := pmfTVDist_triangle (p_hat_fin.map α_fn) (p_cond_fin.map α_fn) (coordMarginalPMF B η)
  linarith only [htri, htv_hat_cond, htv_cond_true]


-- Inductive accuracy and cost lemma for `blackBoxCoordSamplerWithCost`
private lemma blackBoxCoordSamplerWithCost_spec :
    ∀ {m : ℕ} (l : ℕ) (_ : 1 ≤ l)
      (thetaOracle : ∀ k : ℕ, Matrix (Fin k) (Fin k) ℝ → EuclideanSpace ℝ (Fin k) → PMF (ℝ × ℕ))
      {B : Matrix (Fin m) (Fin m) ℝ} {lamMin lamMax ρ δ Q : ℝ}
      (_ : 0 < lamMin) (_ : lamMin ≤ lamMax) (_ : 1 ≤ lamMin * (l : ℝ))
      (_ : loewnerLE (lamMin • 1) B) (_ : loewnerLE B (lamMax • 1))
      (_ : 0 < ρ) (_ : ρ ≤ 1 / 2) (_ : 0 ≤ δ) (_ : 0 ≤ Q)
      (_ : ∀ (k : ℕ) (_ : k < m) (Bk : Matrix (Fin k) (Fin k) ℝ)
        (yk : EuclideanSpace ℝ (Fin k)),
        loewnerLE (lamMin • 1) Bk → loewnerLE Bk (lamMax • 1) →
        ∀ p ∈ (thetaOracle k Bk yk).support, (p.2 : ℝ) ≤ Q)
      (_ : ∀ (k : ℕ) (_ : k < m) (Bk : Matrix (Fin k) (Fin k) ℝ)
        (yk : EuclideanSpace ℝ (Fin k)),
        loewnerLE (lamMin • 1) Bk → loewnerLE Bk (lamMax • 1) →
        (thetaOracle k Bk yk).toOuterMeasure
          {p | ρ * Bk.posDefThetaShift yk < |p.1 - Bk.posDefThetaShift yk|} ≤
          ENNReal.ofReal δ)
      (η : EuclideanSpace ℝ (Fin m)),
      let τ := 4 * Real.exp ((m : ℝ) * lamMax / 4 - lamMin * (l : ℝ))
      (∀ p ∈ (blackBoxCoordSamplerWithCost l thetaOracle B η).support,
        (p.2 : ℝ) ≤ (m : ℝ) * ((2 * l + 3 : ℕ) : ℝ) * Q) ∧
      pmfTVDist ((blackBoxCoordSamplerWithCost l thetaOracle B η).map Prod.fst)
        (coordDiscreteGaussianPMF B η) ≤
        (m : ℝ) * (τ + 2 * ρ + ((2 * l + 3 : ℕ) : ℝ) * δ)
  | 0, l, _, thetaOracle, B, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, η => by
    refine ⟨?_, ?_⟩
    · intro p hp
      rw [blackBoxCoordSamplerWithCost, PMF.mem_support_pure_iff] at hp
      subst hp; simp
    · simp only [Nat.cast_zero, zero_mul]
      have huniq : ((blackBoxCoordSamplerWithCost l thetaOracle B η).map Prod.fst) =
          coordDiscreteGaussianPMF B η := by
        ext x
        have h1 := (PMF.map Prod.fst (blackBoxCoordSamplerWithCost l thetaOracle B η)).tsum_coe
        have h2 := (coordDiscreteGaussianPMF B η).tsum_coe
        have huniv : (Finset.univ : Finset (Fin 0 → ℤ)) = {0} := by
          ext y
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact Subsingleton.elim y 0
        rw [tsum_fintype, huniv, Finset.sum_singleton] at h1 h2
        rw [Subsingleton.elim x 0, h1, h2]
      rw [huniq, pmfTVDist_self]
  | m + 1, l, hl, thetaOracle, B, lamMin, lamMax, ρ, δ, Q, hlam0, hlam, hlaml, hlo, hhi,
      hρ₀, hρ₁, hδ₀, hQ, hcost, hacc, η => by
    have hH : B.IsHermitian := by
      have h1 : (B - lamMin • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)).IsHermitian :=
        (loewnerLE_iff.mp hlo).isHermitian
      have h2 : (lamMin • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)).IsHermitian := by
        simp [IsHermitian]
      simpa using h1.add h2
    have hB : B.PosDef := by
      rw [posDef_iff_dotProduct_mulVec]
      refine ⟨hH, fun x hx ↦ ?_⟩
      let v : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 x
      have hv : v ≠ 0 := fun h0 ↦ hx (congrArg WithLp.ofLp h0)
      have hq := quadForm_le_of_loewnerLE hlo v
      rw [quadForm_smul, quadForm_one, quadForm_eq_dotProduct] at hq
      have hpos : 0 < lamMin * ‖v‖ ^ 2 := mul_pos hlam0 (sq_pos_of_pos (norm_pos_iff.mpr hv))
      simpa using lt_of_lt_of_le hpos hq
    let B' := B.submatrix Fin.castSucc Fin.castSucc
    obtain ⟨hlo', hhi'⟩ := loewnerLE_submatrix_castSucc hH hlo hhi
    let α_fn : Fin (2 * l + 3) → ℤ := windowInt (η (Fin.last m)) l
    let η'_fn : Fin (2 * l + 3) → EuclideanSpace ℝ (Fin m) := fun j ↦ schurShift B η (α_fn j)
    let F_step : Fin (2 * l + 3) → PMF (ℝ × ℕ) := fun j ↦ thetaOracle m B' (η'_fn j)
    have hcost' : ∀ (k : ℕ) (hk : k < m) (Bk : Matrix (Fin k) (Fin k) ℝ)
        (yk : EuclideanSpace ℝ (Fin k)),
        loewnerLE (lamMin • 1) Bk → loewnerLE Bk (lamMax • 1) →
        ∀ p ∈ (thetaOracle k Bk yk).support, (p.2 : ℝ) ≤ Q :=
      fun k hk Bk yk h1 h2 ↦ hcost k (Nat.lt_succ_of_lt hk) Bk yk h1 h2
    have hacc' : ∀ (k : ℕ) (hk : k < m) (Bk : Matrix (Fin k) (Fin k) ℝ)
        (yk : EuclideanSpace ℝ (Fin k)),
        loewnerLE (lamMin • 1) Bk → loewnerLE Bk (lamMax • 1) →
        (thetaOracle k Bk yk).toOuterMeasure
          {p | ρ * Bk.posDefThetaShift yk < |p.1 - Bk.posDefThetaShift yk|} ≤
          ENNReal.ofReal δ :=
      fun k hk Bk yk h1 h2 ↦ hacc k (Nat.lt_succ_of_lt hk) Bk yk h1 h2
    -- Part 1: Worst-case query cost bound
    have hcost_succ : ∀ p ∈ (blackBoxCoordSamplerWithCost l thetaOracle B η).support,
        (p.2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * ((2 * l + 3 : ℕ) : ℝ) * Q := by
      intro p hp
      rw [blackBoxCoordSamplerWithCost, PMF.mem_support_bind_iff] at hp
      rcases hp with ⟨res, hres, hp1⟩
      rw [PMF.mem_support_bind_iff] at hp1
      rcases hp1 with ⟨j, _hj, hp2⟩
      rw [PMF.mem_support_bind_iff] at hp2
      rcases hp2 with ⟨p_rec, hp_rec, hp3⟩
      rw [PMF.mem_support_pure_iff] at hp3
      subst hp3
      have hres_supp := mem_support_pmfPiFin hres
      have hstep_le : ((∑ i : Fin (2 * l + 3), (res i).2 : ℕ) : ℝ) ≤
          ((2 * l + 3 : ℕ) : ℝ) * Q := by
        rw [Nat.cast_sum]
        calc (∑ i : Fin (2 * l + 3), ((res i).2 : ℝ))
            ≤ ∑ _i : Fin (2 * l + 3), Q := Finset.sum_le_sum fun i _ ↦
              hcost m (Nat.lt_succ_self m) B' (η'_fn i) hlo' hhi' (res i) (hres_supp i)
          _ = ((2 * l + 3 : ℕ) : ℝ) * Q := by simp
      have hrec_le := (blackBoxCoordSamplerWithCost_spec l hl thetaOracle hlam0 hlam hlaml hlo' hhi'
        hρ₀ hρ₁ hδ₀ hQ hcost' hacc' (η'_fn j)).1 p_rec hp_rec
      rw [Nat.cast_add]
      calc ((∑ i : Fin (2 * l + 3), (res i).2 : ℕ) : ℝ) + (p_rec.2 : ℝ)
          ≤ ((2 * l + 3 : ℕ) : ℝ) * Q + (m : ℝ) * ((2 * l + 3 : ℕ) : ℝ) * Q :=
            add_le_add hstep_le hrec_le
        _ = ((m + 1 : ℕ) : ℝ) * ((2 * l + 3 : ℕ) : ℝ) * Q := by
            rw [Nat.cast_add m 1, Nat.cast_one]; ring
    refine ⟨hcost_succ, ?_⟩
    -- Part 2: Total variation distance bound
    let τ := 4 * Real.exp (((m + 1 : ℕ) : ℝ) * lamMax / 4 - lamMin * (l : ℝ))
    let τ' := 4 * Real.exp ((m : ℝ) * lamMax / 4 - lamMin * (l : ℝ))
    have hτ'_le : τ' ≤ τ := by
      dsimp [τ', τ]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have hlamMax_pos : 0 < lamMax := lt_of_lt_of_le hlam0 hlam
      have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      nlinarith
    let G_alg : ℤ → PMF (Fin (m + 1) → ℤ) := fun α ↦
      ((blackBoxCoordSamplerWithCost l thetaOracle B' (schurShift B η α)).map Prod.fst).map
        fun ξ' ↦ Fin.snoc ξ' α
    let G_true : ℤ → PMF (Fin (m + 1) → ℤ) := fun α ↦
      (coordDiscreteGaussianPMF B' (schurShift B η α)).map fun ξ' ↦ Fin.snoc ξ' α
    have hG_tv : ∀ α : ℤ,
        pmfTVDist (G_alg α) (G_true α) ≤
          (m : ℝ) * (τ + 2 * ρ + ((2 * l + 3 : ℕ) : ℝ) * δ) := fun α ↦ by
      have ih_tv := (blackBoxCoordSamplerWithCost_spec l hl thetaOracle hlam0 hlam hlaml hlo' hhi'
        hρ₀ hρ₁ hδ₀ hQ hcost' hacc' (schurShift B η α)).2
      -- Pushforward along injective `ξ' ↦ Fin.snoc ξ' α` preserves `pmfTVDist`
      let snocα : (Fin m → ℤ) → (Fin (m + 1) → ℤ) := fun ξ' ↦ Fin.snoc ξ' α
      have hsnoc_tv : ∀ (μ₁ μ₂ : PMF (Fin m → ℤ)),
          pmfTVDist (μ₁.map snocα) (μ₂.map snocα) = pmfTVDist μ₁ μ₂ := fun μ₁ μ₂ ↦ by
        classical
        let Sα : Set (Fin (m + 1) → ℤ) := {ξ | ξ (Fin.last m) = α}
        have hsplit := (summable_abs_sub_pmf_toReal
          (μ₁.map snocα) (μ₂.map snocα)).tsum_subtype_add_tsum_subtype_compl Sα
        have hoff : (∑' ξ : (Sαᶜ : Set (Fin (m + 1) → ℤ)),
            |((μ₁.map snocα) ξ.1).toReal - ((μ₂.map snocα) ξ.1).toReal|) = 0 := by
          have h0 : ∀ (μ : PMF (Fin m → ℤ)) (ξ : (Sαᶜ : Set (Fin (m + 1) → ℤ))),
              (μ.map snocα ξ.1).toReal = 0 := fun μ ξ ↦ by
            have hzero : μ.map snocα ξ.1 = 0 := by
              rw [PMF.map_apply]
              refine (tsum_congr fun ξ' ↦ ?_).trans tsum_zero
              have hne : ξ.1 ≠ snocα ξ' := fun heq ↦
                ξ.2 (by simp [Sα, snocα, heq])
              simp [hne]
            rw [hzero, ENNReal.toReal_zero]
          simp_rw [h0, sub_self, abs_zero]
          exact tsum_zero
        let eα : (Fin m → ℤ) ≃ Sα :=
          { toFun := fun ξ' ↦ ⟨snocα ξ', by simp [Sα, snocα]⟩
            invFun := fun ξ ↦ ξ.1 ∘ Fin.castSucc
            left_inv := fun ξ' ↦ by ext i; simp [snocα]
            right_inv := fun ⟨ξ, hξ⟩ ↦ Subtype.ext (by
              ext i
              refine Fin.lastCases (by simpa [Sα, snocα] using hξ.symm) (fun j ↦ by simp [snocα])
                i) }
        have hon : (∑' ξ : Sα,
            |((μ₁.map snocα) ξ.1).toReal - ((μ₂.map snocα) ξ.1).toReal|) =
            ∑' ξ' : Fin m → ℤ, |(μ₁ ξ').toReal - (μ₂ ξ').toReal| := by
          rw [← eα.tsum_eq]
          refine tsum_congr fun ξ' ↦ ?_
          have hm_app : ∀ μ : PMF (Fin m → ℤ),
              μ.map snocα (eα ξ').1 = μ ξ' := fun μ ↦ by
            rw [PMF.map_apply, tsum_eq_single ξ']
            · simp [eα]
            · intro ζ hζ
              have hne : (eα ξ').1 ≠ snocα ζ := fun heq ↦ hζ (funext fun i ↦ by
                have hi := congr_fun heq (Fin.castSucc i); simpa [eα, snocα] using hi.symm)
              simp [hne]
          rw [hm_app μ₁, hm_app μ₂]
        calc pmfTVDist (μ₁.map snocα) (μ₂.map snocα)
            = (1 / 2 : ℝ) * ∑' x : Fin (m + 1) → ℤ,
                |((μ₁.map snocα) x).toReal - ((μ₂.map snocα) x).toReal| :=
              pmfTVDist_def _ _
          _ = (1 / 2 : ℝ) * ∑' ξ' : Fin m → ℤ, |(μ₁ ξ').toReal - (μ₂ ξ').toReal| := by
              rw [← hsplit, hoff, add_zero, hon]
          _ = pmfTVDist μ₁ μ₂ := (pmfTVDist_def μ₁ μ₂).symm
      change pmfTVDist
          (((blackBoxCoordSamplerWithCost l thetaOracle B' (schurShift B η α)).map Prod.fst).map
            snocα)
          ((coordDiscreteGaussianPMF B' (schurShift B η α)).map snocα) ≤ _
      rw [hsnoc_tv]
      exact ih_tv.trans (mul_le_mul_of_nonneg_left (by linarith only [hτ'_le]) (Nat.cast_nonneg m))
    -- Rewrite the algorithm's coordinate marginal as `(pmfPiFin F_step).bind M_res`
    let M_res : (Fin (2 * l + 3) → ℝ × ℕ) → PMF (Fin (m + 1) → ℤ) := fun res ↦
      let w_hat : Fin (2 * l + 3) → ℝ := fun j ↦
        Real.exp (-schurDistSq B η (α_fn j)) * (res j).1
      ((finiteNormalizedPMF w_hat ⟨l + 1, by omega⟩).map α_fn).bind G_alg
    have halg_eq : (blackBoxCoordSamplerWithCost l thetaOracle B η).map Prod.fst =
        (pmfPiFin F_step).bind M_res := by
      rw [blackBoxCoordSamplerWithCost, PMF.map_bind]
      congr 1; funext res
      rw [PMF.map_bind]
      dsimp [M_res]
      rw [PMF.bind_map]
      congr 1; funext j
      rw [PMF.map_bind]
      simp only [G_alg, PMF.map_comp, PMF.pure_map, Function.comp_def, α_fn, B']
      rfl
    have htrue_eq := (coordDiscreteGaussianPMF_succ_eq_bind hB η).2
    -- Tail bound on `coordMarginalPMF B η`
    have htail_marg : (∑' α : {α : ℤ // (l : ℝ) < |(α : ℝ) - η (Fin.last m)|},
        (coordMarginalPMF B η α.1).toReal) ≤ τ :=
      tsum_tail_exp_quad_le (fun _ ↦ ENNReal.toReal_nonneg)
        (summable_pmf_toReal (coordMarginalPMF B η)) hl hlam0 hlaml
        (coordMarginalPMF_le_exp hB hlam0 hlam hlo hhi η)
    -- Bound TV for good vs bad draws `res` from `pmfPiFin F_step`
    let Bad_j : Fin (2 * l + 3) → Set (ℝ × ℕ) := fun j ↦
      {p | ρ * B'.posDefThetaShift (η'_fn j) < |p.1 - B'.posDefThetaShift (η'_fn j)|}
    let Bad_all : Set (Fin (2 * l + 3) → ℝ × ℕ) := {res | ∃ j, res j ∈ Bad_j j}
    have hBad_prob : (pmfPiFin F_step).toOuterMeasure Bad_all ≤
        ENNReal.ofReal (((2 * l + 3 : ℕ) : ℝ) * δ) :=
      toOuterMeasure_pmfPiFin_bad_le F_step Bad_j hδ₀ fun j ↦
        hacc m (Nat.lt_succ_self m) B' (η'_fn j) hlo' hhi'
    have hgood_tv : ∀ res, res ∉ Bad_all →
        pmfTVDist (M_res res) (coordDiscreteGaussianPMF B η) ≤
          (τ + 2 * ρ) + (m : ℝ) * (τ + 2 * ρ + ((2 * l + 3 : ℕ) : ℝ) * δ) := by
      intro res hgood
      have hest : ∀ j : Fin (2 * l + 3),
          |(res j).1 - B'.posDefThetaShift (η'_fn j)| ≤ ρ * B'.posDefThetaShift (η'_fn j) := by
        intro j
        by_contra hgt; push Not at hgt
        exact hgood ⟨j, hgt⟩
      have hstep_tv := pmfTVDist_step_marginal_le hB η hρ₀ hρ₁ htail_marg hest
      rw [htrue_eq]
      have hbind := pmfTVDist_bind_le
        ((finiteNormalizedPMF (fun j ↦ Real.exp (-schurDistSq B η (α_fn j)) * (res j).1)
          ⟨l + 1, by omega⟩).map α_fn)
        (coordMarginalPMF B η) G_alg G_true
      let K_rec : ℝ := (m : ℝ) * (τ + 2 * ρ + ((2 * l + 3 : ℕ) : ℝ) * δ)
      have hsum_rec : (∑' α : ℤ, (coordMarginalPMF B η α).toReal *
          pmfTVDist (G_alg α) (G_true α)) ≤ K_rec := by
        have hdom : Summable fun α : ℤ ↦ (coordMarginalPMF B η α).toReal * K_rec :=
          (summable_pmf_toReal _).mul_right K_rec
        have hsub : Summable fun α : ℤ ↦
            (coordMarginalPMF B η α).toReal * pmfTVDist (G_alg α) (G_true α) :=
          Summable.of_nonneg_of_le
            (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (pmfTVDist_nonneg _ _))
            (fun α ↦ mul_le_mul_of_nonneg_left (hG_tv α) ENNReal.toReal_nonneg) hdom
        calc (∑' α : ℤ, (coordMarginalPMF B η α).toReal * pmfTVDist (G_alg α) (G_true α))
            ≤ ∑' α : ℤ, (coordMarginalPMF B η α).toReal * K_rec :=
              hsub.tsum_le_tsum
                (fun α ↦ mul_le_mul_of_nonneg_left (hG_tv α) ENNReal.toReal_nonneg) hdom
          _ = K_rec := by rw [tsum_mul_right, tsum_pmf_toReal, one_mul]
      exact hbind.trans (add_le_add hstep_tv hsum_rec)
    -- Take expectation over `res ~ pmfPiFin F_step`
    rw [halg_eq]
    have hexp_tv := pmfTVDist_bind_const_right_le (pmfPiFin F_step) M_res
      (coordDiscreteGaussianPMF B η)
    let C_good : ℝ := (τ + 2 * ρ) + (m : ℝ) * (τ + 2 * ρ + ((2 * l + 3 : ℕ) : ℝ) * δ)
    have hC_good_nn : 0 ≤ C_good := by dsimp [C_good, τ]; positivity
    have hpt_bound : ∀ res,
        ((pmfPiFin F_step) res).toReal * pmfTVDist (M_res res) (coordDiscreteGaussianPMF B η) ≤
          ((pmfPiFin F_step) res).toReal * C_good +
            (Bad_all.indicator (pmfPiFin F_step) res).toReal := fun res ↦ by
      classical
      by_cases hbad : res ∈ Bad_all
      · rw [Set.indicator_of_mem hbad]
        have h1 : pmfTVDist (M_res res) (coordDiscreteGaussianPMF B η) ≤ 1 :=
          pmfTVDist_le_one _ _
        nlinarith [ENNReal.toReal_nonneg (a := (pmfPiFin F_step) res)]
      · rw [Set.indicator_of_notMem hbad, ENNReal.toReal_zero, add_zero]
        exact mul_le_mul_of_nonneg_left (hgood_tv res hbad) ENNReal.toReal_nonneg
    have hsum_lhs : Summable fun res ↦
        ((pmfPiFin F_step) res).toReal * pmfTVDist (M_res res) (coordDiscreteGaussianPMF B η) :=
      Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (pmfTVDist_nonneg _ _))
        (fun _ ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (pmfTVDist_le_one _ _))
        (summable_pmf_toReal _)
    have hsum_ind : Summable fun res ↦ (Bad_all.indicator (pmfPiFin F_step) res).toReal := by
      refine Summable.of_nonneg_of_le (fun _ ↦ ENNReal.toReal_nonneg) ?_
        (summable_pmf_toReal (pmfPiFin F_step))
      intro res
      by_cases h : res ∈ Bad_all <;> simp [h]
    have htsum_ind : (∑' res, (Bad_all.indicator (pmfPiFin F_step) res).toReal) ≤
        ((2 * l + 3 : ℕ) : ℝ) * δ := by
      have heq : (∑' res, (Bad_all.indicator (pmfPiFin F_step) res).toReal) =
          ((pmfPiFin F_step).toOuterMeasure Bad_all).toReal := by
        rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq fun res ↦ by
          by_cases h : res ∈ Bad_all
          · rw [Set.indicator_of_mem h]; exact (pmfPiFin F_step).apply_ne_top res
          · rw [Set.indicator_of_notMem h]; simp]
      rw [heq]
      have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBad_prob
      rwa [ENNReal.toReal_ofReal (by positivity)] at hreal
    have htot := hexp_tv.trans (hsum_lhs.tsum_le_tsum hpt_bound
      (((summable_pmf_toReal _).mul_right C_good).add hsum_ind))
    rw [((summable_pmf_toReal _).mul_right C_good).tsum_add hsum_ind,
      tsum_mul_right, tsum_pmf_toReal, one_mul] at htot
    calc pmfTVDist ((pmfPiFin F_step).bind M_res) (coordDiscreteGaussianPMF B η)
        ≤ C_good + ((2 * l + 3 : ℕ) : ℝ) * δ := htot.trans (add_le_add le_rfl htsum_ind)
      _ = ((m + 1 : ℕ) : ℝ) * (τ + 2 * ρ + ((2 * l + 3 : ℕ) : ℝ) * δ) := by
          dsimp [C_good]; push_cast; ring

/-- **Section 2.4 Black-Box Reduction (`main.tex:159-165`)** under standard Lean axioms (`0` custom
axioms): given a lattice `Λ` with basis `u` whose Gram matrix satisfies `lamMin I ≼ B ≼ lamMax I`
(`0 < lamMin ≤ lamMax`) and any shifted-theta oracle family achieving relative error
`ε / (8(n + 1))` with failure probability at most `ε / (4(n + 1)(2l + 3))` in `≤ Q` queries,
`blackBoxGaussianSamplerWithCost u l thetaOracle v` samples within total variation distance `ε` of
`latticeDiscreteGaussianPMF Λ v` using at most `n (2l + 3) Q` total oracle queries. -/
theorem discrete_gaussian_sampling_of_theta_oracle {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {n : ℕ} (u : Module.Basis (Fin n) ℤ Λ) {lamMin lamMax ε Q : ℝ}
    (hlam0 : 0 < lamMin) (hlam : lamMin ≤ lamMax)
    (hlo : loewnerLE (lamMin • 1) (Matrix.gram ℝ fun i : Fin n ↦ (u i : E)))
    (hhi : loewnerLE (Matrix.gram ℝ fun i : Fin n ↦ (u i : E)) (lamMax • 1))
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hQ : 0 ≤ Q)
    (thetaOracle : ∀ k : ℕ, Matrix (Fin k) (Fin k) ℝ → EuclideanSpace ℝ (Fin k) → PMF (ℝ × ℕ))
    (hcost : ∀ (k : ℕ) (_hk : k < n) (Bk : Matrix (Fin k) (Fin k) ℝ)
      (yk : EuclideanSpace ℝ (Fin k)),
      loewnerLE (lamMin • 1) Bk → loewnerLE Bk (lamMax • 1) →
      ∀ p ∈ (thetaOracle k Bk yk).support, (p.2 : ℝ) ≤ Q)
    (hacc : ∀ (k : ℕ) (_hk : k < n) (Bk : Matrix (Fin k) (Fin k) ℝ)
      (yk : EuclideanSpace ℝ (Fin k)),
      loewnerLE (lamMin • 1) Bk → loewnerLE Bk (lamMax • 1) →
      (thetaOracle k Bk yk).toOuterMeasure
        {p | (ε / (8 * ((n : ℝ) + 1))) * Bk.posDefThetaShift yk <
          |p.1 - Bk.posDefThetaShift yk|} ≤
        ENNReal.ofReal
          (ε / (4 * ((n : ℝ) + 1) * ((2 * samplerCutoff n lamMin lamMax ε + 3 : ℕ) : ℝ))))
    (v : E) :
    let l := samplerCutoff n lamMin lamMax ε
    let M := blackBoxGaussianSamplerWithCost u l thetaOracle v
    (∀ p ∈ M.support, (p.2 : ℝ) ≤ (n : ℝ) * ((2 * l + 3 : ℕ) : ℝ) * Q) ∧
      pmfTVDist (M.map Prod.fst) (latticeDiscreteGaussianPMF Λ v) ≤ ε := by
  intro l M
  let ρ : ℝ := ε / (8 * ((n : ℝ) + 1))
  let δ : ℝ := ε / (4 * ((n : ℝ) + 1) * ((2 * l + 3 : ℕ) : ℝ))
  have hl1 : 1 ≤ l := le_trans (by norm_num) (two_le_samplerCutoff n lamMin lamMax ε)
  have hlaml_ge : (n : ℝ) * lamMax / 4 + Real.log (40 * ((n : ℝ) + 1) ^ 2 / ε) + 2 ≤
      lamMin * (l : ℝ) := by
    have hceil : ((n : ℝ) * lamMax / 4 + Real.log (40 * ((n : ℝ) + 1) ^ 2 / ε) + 2) / lamMin ≤
        (l : ℝ) := by
      rw [show l = _ from samplerCutoff_def n lamMin lamMax ε]
      calc _ ≤ (Nat.ceil _ : ℝ) := Nat.le_ceil _
        _ ≤ (Nat.ceil _ : ℝ) + 2 := le_add_of_nonneg_right (by norm_num)
        _ = _ := by push_cast; ring
    have hmul := (div_le_iff₀ hlam0).mp hceil
    linarith only [hmul]
  have hlaml_one : 1 ≤ lamMin * (l : ℝ) := by
    have hlog_nn : 0 ≤ Real.log (40 * ((n : ℝ) + 1) ^ 2 / ε) := by
      refine Real.log_nonneg ?_
      rw [one_le_div hε₀]
      have hsq1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      linarith only [hε₁, hsq1]
    have hterm_nn : 0 ≤ (n : ℝ) * lamMax / 4 := by
      have : 0 < lamMax := lt_of_lt_of_le hlam0 hlam
      positivity
    linarith only [hlaml_ge, hlog_nn, hterm_nn]
  have hρ₀ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ₁ : ρ ≤ 1 / 2 := by
    dsimp [ρ]
    rw [div_le_iff₀ (by positivity)]
    linarith only [hε₁, Nat.cast_nonneg (α := ℝ) n]
  have hδ₀ : 0 ≤ δ := by dsimp [δ]; positivity
  let B := Matrix.gram ℝ fun i : Fin n ↦ (u i : E)
  let η : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (⇑((u.ofZLatticeBasis ℝ Λ).repr v))
  obtain ⟨hcost_c, htv_c⟩ :=
    blackBoxCoordSamplerWithCost_spec l hl1 thetaOracle hlam0 hlam hlaml_one
      hlo hhi hρ₀ hρ₁ hδ₀ hQ hcost hacc η
  refine ⟨?_, ?_⟩
  · intro p hp
    rw [show M = _ from blackBoxGaussianSamplerWithCost_def u l thetaOracle v,
      PMF.mem_support_map_iff] at hp
    rcases hp with ⟨q, hq, rfl⟩
    exact hcost_c q hq
  · have hmap_eq : M.map Prod.fst =
        ((blackBoxCoordSamplerWithCost l thetaOracle B η).map Prod.fst).map
          (basisVecEquiv u) := by
      rw [show M = _ from blackBoxGaussianSamplerWithCost_def u l thetaOracle v,
        PMF.map_comp, PMF.map_comp, coe_basisVecEquiv]
      congr 1
    have hlat_eq : latticeDiscreteGaussianPMF Λ v =
        (coordDiscreteGaussianPMF B η).map (basisVecEquiv u) := by
      rw [coe_basisVecEquiv]
      exact (map_basisVecMap_coordDiscreteGaussianPMF Λ u v).symm
    rw [hmap_eq, hlat_eq, pmfTVDist_map_equiv]
    let τ := 4 * Real.exp ((n : ℝ) * lamMax / 4 - lamMin * (l : ℝ))
    have hτ_le : τ ≤ ε / (10 * ((n : ℝ) + 1)) := by
      dsimp [τ]
      have hexp_le : (n : ℝ) * lamMax / 4 - lamMin * (l : ℝ) ≤
          -Real.log (40 * ((n : ℝ) + 1) ^ 2 / ε) - 2 := by linarith only [hlaml_ge]
      have hexp2 : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      calc 4 * Real.exp ((n : ℝ) * lamMax / 4 - lamMin * (l : ℝ))
          ≤ 4 * Real.exp (-Real.log (40 * ((n : ℝ) + 1) ^ 2 / ε) - 2) := by gcongr
        _ = 4 * (ε / (40 * ((n : ℝ) + 1) ^ 2)) * Real.exp (-2) := by
            rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log (by positivity), inv_div]
            ring
        _ ≤ 4 * (ε / (40 * ((n : ℝ) + 1) ^ 2)) * 1 :=
            mul_le_mul_of_nonneg_left hexp2 (by positivity)
        _ = ε / (10 * ((n : ℝ) + 1) ^ 2) := by field_simp; ring
        _ ≤ ε / (10 * ((n : ℝ) + 1)) := by
            refine div_le_div_of_nonneg_left hε₀.le (by positivity) ?_
            nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hsum_step : τ + 2 * ρ + ((2 * l + 3 : ℕ) : ℝ) * δ ≤ ε / ((n : ℝ) + 1) := by
      have h2ρ : 2 * ρ = ε / (4 * ((n : ℝ) + 1)) := by dsimp [ρ]; field_simp; ring
      have hδ_mul : ((2 * l + 3 : ℕ) : ℝ) * δ = ε / (4 * ((n : ℝ) + 1)) := by
        dsimp [δ]
        have hne : ((2 * l + 3 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hne]
      rw [h2ρ, hδ_mul]
      have h10 : ε / (10 * ((n : ℝ) + 1)) + ε / (4 * ((n : ℝ) + 1)) +
          ε / (4 * ((n : ℝ) + 1)) ≤ ε / ((n : ℝ) + 1) := by
        have hn1_pos : 0 < (n : ℝ) + 1 := by positivity
        simp only [div_eq_mul_inv]
        have hinv : (10 * ((n : ℝ) + 1))⁻¹ = (1 / 10 : ℝ) * ((n : ℝ) + 1)⁻¹ := by field_simp
        have hinv4 : (4 * ((n : ℝ) + 1))⁻¹ = (1 / 4 : ℝ) * ((n : ℝ) + 1)⁻¹ := by field_simp
        rw [hinv, hinv4]
        have hpos_inv : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr hn1_pos
        nlinarith only [hpos_inv, hε₀]
      linarith only [hτ_le, h10]
    calc pmfTVDist ((blackBoxCoordSamplerWithCost l thetaOracle B η).map Prod.fst)
            (coordDiscreteGaussianPMF B η)
        ≤ (n : ℝ) * (τ + 2 * ρ + ((2 * l + 3 : ℕ) : ℝ) * δ) := htv_c
      _ ≤ ((n : ℝ) + 1) * (ε / ((n : ℝ) + 1)) := by
          have hn_le : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith only []
          exact mul_le_mul hn_le hsum_step (by dsimp [τ]; positivity) (by positivity)
      _ = ε := by
          have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hn1_ne]

/-- Constructive Algorithm 7.3 discrete Gaussian sampler (`main.tex:649-683`) instantiated with
`evalReciprocalThetaTree` and decision-tree distributions `oracleTrees`. -/
@[nolint defsWithUnderscore]
noncomputable def discreteGaussianSamplerWithCost {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Λ : Submodule ℤ E} [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {n : ℕ} (u : Module.Basis (Fin n) ℤ Λ) (s lamMin ε : ℝ)
    (oracleTrees : ∀ k : ℕ, PMF (QueryComplexity.DTree (EuclideanSpace ℝ (Fin k)) ℝ ℝ))
    (v : E) : PMF (Λ × ℕ) :=
  let l := samplerCutoff n lamMin 10 ε
  let ρ := ε / (8 * ((n : ℝ) + 1))
  let thetaOracle : ∀ k : ℕ, Matrix (Fin k) (Fin k) ℝ → EuclideanSpace ℝ (Fin k) → PMF (ℝ × ℕ) :=
    fun k Bk yk ↦
      (oracleTrees k).map fun T ↦
        (evalReciprocalThetaTree s ρ Bk yk T,
          T.cost (truncLogConcaveIntegrand
            (thetaFactorMatrix s (Real.pi ^ 2 • Bk⁻¹)) ((2 * Real.pi) • yk) s
            (thetaTruncCutoff k ρ)))
  blackBoxGaussianSamplerWithCost u l thetaOracle v

theorem discreteGaussianSamplerWithCost_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Λ : Submodule ℤ E} [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {n : ℕ} (u : Module.Basis (Fin n) ℤ Λ) (s lamMin ε : ℝ)
    (oracleTrees : ∀ k : ℕ, PMF (QueryComplexity.DTree (EuclideanSpace ℝ (Fin k)) ℝ ℝ))
    (v : E) :
    discreteGaussianSamplerWithCost u s lamMin ε oracleTrees v =
      blackBoxGaussianSamplerWithCost u (samplerCutoff n lamMin 10 ε)
        (fun k Bk yk ↦
          (oracleTrees k).map fun T ↦
            (evalReciprocalThetaTree s (ε / (8 * ((n : ℝ) + 1))) Bk yk T,
              T.cost (truncLogConcaveIntegrand
                (thetaFactorMatrix s (Real.pi ^ 2 • Bk⁻¹)) ((2 * Real.pi) • yk) s
                (thetaTruncCutoff k (ε / (8 * ((n : ℝ) + 1)))))))
        v := by
  rfl

private lemma sampler_total_queries_poly_bound {C₀ : ℝ} (hC₀ : 0 < C₀) (d₀ n : ℕ)
    {lamMin ε : ℝ} (hlam0 : 0 < lamMin) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    {l : ℕ} (hl : l = samplerCutoff n lamMin 10 ε)
    {ρ : ℝ} (hρ : ρ = ε / (8 * ((n : ℝ) + 1)))
    {δ : ℝ} (hδ : δ = ε / (4 * ((n : ℝ) + 1) * ((2 * l + 3 : ℕ) : ℝ)))
    {Q : ℝ} (hQ : Q = C₀ * ((n : ℝ) + ρ⁻¹ + 1) ^ d₀ * (Real.log δ⁻¹ + 1)) :
    (n : ℝ) * ((2 * l + 3 : ℕ) : ℝ) * Q ≤
      (C₀ * (10 : ℝ) ^ d₀ * 250000) * ((n : ℝ) + ε⁻¹ + lamMin⁻¹ + 1) ^ (2 * d₀ + 12) := by
  generalize hX_def : (n : ℝ) + ε⁻¹ + lamMin⁻¹ + 1 = X
  have hρ₀ : 0 < ρ := by rw [hρ]; positivity
  have hδ₀ : 0 < δ := by rw [hδ]; positivity
  have hδ₁ : δ ≤ 1 := by
    rw [hδ, div_le_iff₀ (by positivity)]
    have h1 : (1 : ℝ) ≤ 4 * ((n : ℝ) + 1) := by linarith only [Nat.cast_nonneg (α := ℝ) n]
    have h2 : (1 : ℝ) ≤ ((2 * l + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * l + 3)
    nlinarith only [hε₁, h1, h2]
  have hQ_nn : 0 ≤ Q := by
    rw [hQ]
    have h1 : 0 ≤ Real.log δ⁻¹ + 1 := by
      have hinv1 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ₀).mpr hδ₁
      linarith only [Real.log_nonneg hinv1]
    have := inv_pos.mpr hρ₀
    positivity
  have hε_inv_ge1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε₀).mpr hε₁
  have hlam_inv_nn : 0 ≤ lamMin⁻¹ := (inv_pos.mpr hlam0).le
  have hn_nn : 0 ≤ (n : ℝ) := Nat.cast_nonneg (α := ℝ) n
  have hX_ge2 : 2 ≤ X := by linarith only [hX_def, hε_inv_ge1, hlam_inv_nn, hn_nn]
  have hX_ge1 : 1 ≤ X := by linarith only [hX_ge2]
  have hX_pos : 0 < X := by linarith only [hX_ge2]
  have hn1_le : (n : ℝ) + 1 ≤ X := by linarith only [hX_def, hε_inv_ge1, hlam_inv_nn]
  have hn_le : (n : ℝ) ≤ X := by linarith only [hn1_le]
  have heps_le : ε⁻¹ ≤ X := by linarith only [hX_def, hn_nn, hlam_inv_nn]
  have hlam_inv_le : lamMin⁻¹ ≤ X := by linarith only [hX_def, hn_nn, hε_inv_ge1]
  have hl_poly : ((2 * l + 3 : ℕ) : ℝ) ≤ 250 * X ^ 4 := by
    have hcut : (l : ℝ) ≤
        ((n : ℝ) * 10 / 4 + 2 * Real.log (((n : ℝ) + 1) / ε) + 6) / lamMin + 3 := by
      rw [hl]
      exact samplerCutoff_le n hlam0 (by norm_num : (0 : ℝ) ≤ 10) hε₀ hε₁
    have hlog_x : Real.log (((n : ℝ) + 1) / ε) ≤ X ^ 2 := by
      have hle1 : Real.log (((n : ℝ) + 1) / ε) ≤ ((n : ℝ) + 1) * ε⁻¹ := by
        have hsub := Real.log_le_sub_one_of_pos (show 0 < ((n : ℝ) + 1) / ε by positivity)
        rw [div_eq_mul_inv] at hsub ⊢
        linarith only [hsub]
      have hprod_x : ((n : ℝ) + 1) * ε⁻¹ ≤ X * X :=
        mul_le_mul hn1_le heps_le (inv_pos.mpr hε₀).le hX_pos.le
      calc Real.log (((n : ℝ) + 1) / ε)
          ≤ ((n : ℝ) + 1) * ε⁻¹ := hle1
        _ ≤ X * X := hprod_x
        _ = X ^ 2 := (sq X).symm
    have hX1_sq : X ≤ X ^ 2 := by
      simpa only [pow_one] using pow_le_pow_right₀ hX_ge1 (by omega : 1 ≤ 2)
    have h1_X2 : (1 : ℝ) ≤ X ^ 2 := one_le_pow₀ hX_ge1
    have hnum : (n : ℝ) * 10 / 4 + 2 * Real.log (((n : ℝ) + 1) / ε) + 6 ≤ 11 * X ^ 2 := by
      linarith only [hn_le, hX1_sq, hlog_x, h1_X2]
    have hdiv_le : ((n : ℝ) * 10 / 4 + 2 * Real.log (((n : ℝ) + 1) / ε) + 6) / lamMin ≤
        11 * X ^ 3 := by
      rw [div_eq_mul_inv]
      calc ((n : ℝ) * 10 / 4 + 2 * Real.log (((n : ℝ) + 1) / ε) + 6) * lamMin⁻¹
          ≤ (11 * X ^ 2) * X := mul_le_mul hnum hlam_inv_le hlam_inv_nn (by positivity)
        _ = 11 * X ^ 3 := by ring
    have hl_r : (l : ℝ) ≤ 11 * X ^ 3 + 3 := by linarith only [hcut, hdiv_le]
    push_cast
    have hX3 : X ^ 3 ≤ X ^ 4 := pow_le_pow_right₀ hX_ge1 (by omega : 3 ≤ 4)
    have h1_le_X4 : (1 : ℝ) ≤ X ^ 4 := one_le_pow₀ hX_ge1
    linarith only [hl_r, hX3, h1_le_X4]
  have hρ_base : (n : ℝ) + ρ⁻¹ + 1 ≤ 10 * X ^ 2 := by
    have hρ_inv : ρ⁻¹ = 8 * ((n : ℝ) + 1) * ε⁻¹ := by rw [hρ]; field_simp
    rw [hρ_inv]
    have hprod_x : ((n : ℝ) + 1) * ε⁻¹ ≤ X ^ 2 := by
      calc ((n : ℝ) + 1) * ε⁻¹ ≤ X * X :=
            mul_le_mul hn1_le heps_le (inv_pos.mpr hε₀).le hX_pos.le
        _ = X ^ 2 := (sq X).symm
    have hX1_sq : X ≤ X ^ 2 := by
      simpa only [pow_one] using pow_le_pow_right₀ hX_ge1 (by omega : 1 ≤ 2)
    linarith only [hn1_le, hX1_sq, hprod_x]
  have hpow_d : ((n : ℝ) + ρ⁻¹ + 1) ^ d₀ ≤ (10 : ℝ) ^ d₀ * X ^ (2 * d₀) := by
    calc ((n : ℝ) + ρ⁻¹ + 1) ^ d₀
        ≤ (10 * X ^ 2) ^ d₀ :=
          pow_le_pow_left₀ (by have := inv_pos.mpr hρ₀; positivity) hρ_base d₀
      _ = (10 : ℝ) ^ d₀ * X ^ (2 * d₀) := by rw [mul_pow, ← pow_mul]
  have hlog_δ : Real.log δ⁻¹ + 1 ≤ 1000 * X ^ 6 := by
    have hδ_inv : δ⁻¹ = 4 * ((n : ℝ) + 1) * ((2 * l + 3 : ℕ) : ℝ) * ε⁻¹ := by
      rw [hδ]; field_simp
    have hprod1 : ((n : ℝ) + 1) * ((2 * l + 3 : ℕ) : ℝ) ≤ 250 * X ^ 5 := by
      calc ((n : ℝ) + 1) * ((2 * l + 3 : ℕ) : ℝ)
          ≤ X * (250 * X ^ 4) := mul_le_mul hn1_le hl_poly (Nat.cast_nonneg _) hX_pos.le
        _ = 250 * X ^ 5 := by ring
    have hprod2 : 4 * ((n : ℝ) + 1) * ((2 * l + 3 : ℕ) : ℝ) * ε⁻¹ ≤ 1000 * X ^ 6 := by
      calc 4 * ((n : ℝ) + 1) * ((2 * l + 3 : ℕ) : ℝ) * ε⁻¹
          = 4 * (((n : ℝ) + 1) * ((2 * l + 3 : ℕ) : ℝ)) * ε⁻¹ := by ring
        _ ≤ 4 * (250 * X ^ 5) * X :=
            mul_le_mul (mul_le_mul_of_nonneg_left hprod1 (by norm_num)) heps_le
              (inv_pos.mpr hε₀).le (by positivity)
        _ = 1000 * X ^ 6 := by ring
    calc Real.log δ⁻¹ + 1
        ≤ δ⁻¹ := by
          have hsub := Real.log_le_sub_one_of_pos (inv_pos.mpr hδ₀)
          linarith only [hsub]
      _ = 4 * ((n : ℝ) + 1) * ((2 * l + 3 : ℕ) : ℝ) * ε⁻¹ := hδ_inv
      _ ≤ 1000 * X ^ 6 := hprod2
  have hQ_le : Q ≤ C₀ * (10 : ℝ) ^ d₀ * 1000 * X ^ (2 * d₀ + 6) := by
    rw [hQ]
    have hlog_nn : 0 ≤ Real.log δ⁻¹ + 1 := by
      have hinv1 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ₀).mpr hδ₁
      linarith only [Real.log_nonneg hinv1]
    calc C₀ * ((n : ℝ) + ρ⁻¹ + 1) ^ d₀ * (Real.log δ⁻¹ + 1)
        ≤ (C₀ * ((10 : ℝ) ^ d₀ * X ^ (2 * d₀))) * (1000 * X ^ 6) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow_d hC₀.le) hlog_δ hlog_nn (by positivity)
      _ = C₀ * (10 : ℝ) ^ d₀ * 1000 * X ^ (2 * d₀ + 6) := by rw [pow_add]; ring
  have hn_mul_l : (n : ℝ) * ((2 * l + 3 : ℕ) : ℝ) ≤ 250 * X ^ 6 := by
    have hX5 : X ^ 5 ≤ X ^ 6 := pow_le_pow_right₀ hX_ge1 (by omega : 5 ≤ 6)
    calc (n : ℝ) * ((2 * l + 3 : ℕ) : ℝ)
        ≤ X * (250 * X ^ 4) := mul_le_mul hn_le hl_poly (Nat.cast_nonneg _) hX_pos.le
      _ = 250 * X ^ 5 := by ring
      _ ≤ 250 * X ^ 6 := by linarith only [hX5]
  calc (n : ℝ) * ((2 * l + 3 : ℕ) : ℝ) * Q
      ≤ (250 * X ^ 6) * (C₀ * (10 : ℝ) ^ d₀ * 1000 * X ^ (2 * d₀ + 6)) :=
        mul_le_mul hn_mul_l hQ_le hQ_nn (by positivity)
    _ = (C₀ * (10 : ℝ) ^ d₀ * 250000) * X ^ (2 * d₀ + 12) := by
        rw [show 2 * d₀ + 12 = 6 + (2 * d₀ + 6) by omega, pow_add]; ring

/-- **Theorem 7.4 (`arXiv:2208.05405`, with the Section 7.3 Input typo `(1 - e^{-s})^2`
repaired)**: There exist universal constants `C > 0` and `d : ℕ` such that for every dimension `n`,
`0 < lamMin`, and `0 < ε ≤ 1`, there exists an explicit family of oracle decision-tree distributions
`oracleTrees` for which, whenever `u` is a `ℤ`-basis of `Λ ⊂ E` whose Gram matrix `B` satisfies the
repaired Section 7.3 spectral range (`1 ≤ s`, `π² (directThetaUpper s)⁻¹ ≤ lamMin ≤ lamMax`,
`lamMax ≤ π² s⁻¹`, `lamMin I ≼ B ≼ lamMax I`),
`discreteGaussianSamplerWithCost u s lamMin ε oracleTrees v` samples a lattice point within total
variation distance `ε` of `latticeDiscreteGaussianPMF Λ v` while making at most
`C (n + ε⁻¹ + lamMin⁻¹ + 1)^d` integrand oracle queries on every execution path. -/
theorem theorem_7_4 :
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧
      ∀ (n : ℕ) (lamMin ε : ℝ), 0 < lamMin → 0 < ε → ε ≤ 1 →
        ∃ oracleTrees : ∀ k : ℕ, PMF (QueryComplexity.DTree (EuclideanSpace ℝ (Fin k)) ℝ ℝ),
          ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
            (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
            (u : Module.Basis (Fin n) ℤ Λ) {s lamMax : ℝ},
            1 ≤ s → lamMin ≤ lamMax →
            Real.pi ^ 2 * (directThetaUpper s)⁻¹ ≤ lamMin →
            lamMax ≤ Real.pi ^ 2 * s⁻¹ →
            loewnerLE (lamMin • 1) (Matrix.gram ℝ fun i : Fin n ↦ (u i : E)) →
            loewnerLE (Matrix.gram ℝ fun i : Fin n ↦ (u i : E)) (lamMax • 1) →
            ∀ v : E,
              let M := discreteGaussianSamplerWithCost u s lamMin ε oracleTrees v
              (∀ p ∈ M.support,
                (p.2 : ℝ) ≤ C * ((n : ℝ) + ε⁻¹ + lamMin⁻¹ + 1) ^ d) ∧
              pmfTVDist (M.map Prod.fst) (latticeDiscreteGaussianPMF Λ v) ≤ ε := by
  obtain ⟨C₀, d₀, hC₀, hAmp⟩ := reciprocal_theta_fpras_amplified
  let C : ℝ := C₀ * (10 : ℝ) ^ d₀ * 250000
  refine ⟨C, 2 * d₀ + 12, by positivity, ?_⟩
  intro n lamMin ε hlam0 hε₀ hε₁
  let l := samplerCutoff n lamMin 10 ε
  let ρ := ε / (8 * ((n : ℝ) + 1))
  let δ := ε / (4 * ((n : ℝ) + 1) * ((2 * l + 3 : ℕ) : ℝ))
  have hρ₀ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ₁ : ρ ≤ 1 := by
    dsimp [ρ]; rw [div_le_iff₀ (by positivity)]
    linarith only [hε₁, Nat.cast_nonneg (α := ℝ) n]
  have hδ₀ : 0 < δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1 := by
    dsimp [δ]; rw [div_le_iff₀ (by positivity)]
    have h1 : (1 : ℝ) ≤ 4 * ((n : ℝ) + 1) := by linarith only [Nat.cast_nonneg (α := ℝ) n]
    have h2 : (1 : ℝ) ≤ ((2 * l + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * l + 3)
    nlinarith only [hε₁, h1, h2]
  -- Choose amplified reciprocal theta tree distributions for each dimension `k : ℕ`
  let hexists : ∀ k : ℕ, ∃ Mk : PMF (QueryComplexity.DTree (EuclideanSpace ℝ (Fin k)) ℝ ℝ),
      (∀ T ∈ Mk.support, ∀ h : EuclideanSpace ℝ (Fin k) → ℝ,
        (T.cost h : ℝ) ≤ C₀ * ((k : ℝ) + ρ⁻¹ + 1) ^ d₀ * (Real.log δ⁻¹ + 1)) ∧
      ∀ (s : ℝ) (Bk : Matrix (Fin k) (Fin k) ℝ) (yk : EuclideanSpace ℝ (Fin k)),
        InReciprocalThetaRange s Bk →
        ENNReal.ofReal (1 - δ) ≤
          Mk.toOuterMeasure
            {T | |evalReciprocalThetaTree s ρ Bk yk T - Bk.posDefThetaShift yk| ≤
              ρ * Bk.posDefThetaShift yk} ∧
        Mk.toOuterMeasure
            {T | ρ * Bk.posDefThetaShift yk <
              |evalReciprocalThetaTree s ρ Bk yk T - Bk.posDefThetaShift yk|} ≤
          ENNReal.ofReal δ := fun k ↦ hAmp k ρ δ hρ₀ hρ₁ hδ₀ hδ₁
  choose oracleTrees hspec using hexists
  refine ⟨oracleTrees, ?_⟩
  intro E _ _ _ Λ _ _ u s lamMax hs1 hlam hlam_lo hlam_hi hlo hhi v
  have hpi2_le_10 : Real.pi ^ 2 ≤ 10 := by
    have hpi : Real.pi < 315 / 100 := lt_trans Real.pi_lt_d4 (by norm_num)
    nlinarith only [hpi, Real.pi_pos]
  have hlamMax_le_10 : lamMax ≤ 10 := by
    have hs_inv : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
    calc lamMax ≤ Real.pi ^ 2 * s⁻¹ := hlam_hi
      _ ≤ Real.pi ^ 2 * 1 := mul_le_mul_of_nonneg_left hs_inv (sq_nonneg _)
      _ ≤ 10 := by linarith only [hpi2_le_10]
  let Q : ℝ := C₀ * ((n : ℝ) + ρ⁻¹ + 1) ^ d₀ * (Real.log δ⁻¹ + 1)
  have hQ_nn : 0 ≤ Q := by
    dsimp [Q]
    have h1 : 0 ≤ Real.log δ⁻¹ + 1 := by
      have hinv1 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ₀).mpr hδ₁
      linarith only [Real.log_nonneg hinv1]
    have := inv_pos.mpr hρ₀
    positivity
  let thetaOracle : ∀ k : ℕ, Matrix (Fin k) (Fin k) ℝ → EuclideanSpace ℝ (Fin k) → PMF (ℝ × ℕ) :=
    fun k Bk yk ↦
      (oracleTrees k).map fun T ↦
        (evalReciprocalThetaTree s ρ Bk yk T,
          T.cost (truncLogConcaveIntegrand
            (thetaFactorMatrix s (Real.pi ^ 2 • Bk⁻¹)) ((2 * Real.pi) • yk) s
            (thetaTruncCutoff k ρ)))
  have horacle_cost : ∀ (k : ℕ) (_hk : k < n) (Bk : Matrix (Fin k) (Fin k) ℝ)
      (yk : EuclideanSpace ℝ (Fin k)),
      loewnerLE (lamMin • 1) Bk → loewnerLE Bk ((10 : ℝ) • 1) →
      ∀ p ∈ (thetaOracle k Bk yk).support, (p.2 : ℝ) ≤ Q := by
    intro k hk Bk yk _ _ p hp
    rw [PMF.mem_support_map_iff] at hp
    rcases hp with ⟨T, hT, rfl⟩
    have hc := (hspec k).1 T hT
      (truncLogConcaveIntegrand
        (thetaFactorMatrix s (Real.pi ^ 2 • Bk⁻¹)) ((2 * Real.pi) • yk) s
        (thetaTruncCutoff k ρ))
    have hk_le : (k : ℝ) + ρ⁻¹ + 1 ≤ (n : ℝ) + ρ⁻¹ + 1 := by
      have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk.le
      linarith only [hkn]
    have hpow : ((k : ℝ) + ρ⁻¹ + 1) ^ d₀ ≤ ((n : ℝ) + ρ⁻¹ + 1) ^ d₀ :=
      pow_le_pow_left₀ (by have := inv_pos.mpr hρ₀; positivity) hk_le d₀
    have hlog_nn : 0 ≤ Real.log δ⁻¹ + 1 := by
      have hinv1 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ₀).mpr hδ₁
      linarith only [Real.log_nonneg hinv1]
    exact hc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC₀.le) hlog_nn)
  let B := Matrix.gram ℝ fun i : Fin n ↦ (u i : E)
  let η : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (⇑((u.ofZLatticeBasis ℝ Λ).repr v))
  have hl1 : 1 ≤ l := le_trans (by norm_num) (two_le_samplerCutoff n lamMin 10 ε)
  have hlaml_ge10 : (n : ℝ) * 10 / 4 + Real.log (40 * ((n : ℝ) + 1) ^ 2 / ε) + 2 ≤
      lamMin * (l : ℝ) := by
    have hceil : ((n : ℝ) * 10 / 4 + Real.log (40 * ((n : ℝ) + 1) ^ 2 / ε) + 2) / lamMin ≤
        (l : ℝ) := by
      rw [show l = _ from samplerCutoff_def n lamMin 10 ε]
      calc _ ≤ (Nat.ceil _ : ℝ) := Nat.le_ceil _
        _ ≤ (Nat.ceil _ : ℝ) + 2 := le_add_of_nonneg_right (by norm_num)
        _ = _ := by push_cast; ring
    have hmul := (div_le_iff₀ hlam0).mp hceil
    linarith only [hmul]
  have hlaml_one : 1 ≤ lamMin * (l : ℝ) := by
    have hlog_nn : 0 ≤ Real.log (40 * ((n : ℝ) + 1) ^ 2 / ε) := by
      refine Real.log_nonneg ?_
      rw [one_le_div hε₀]
      have hsq1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      linarith only [hε₁, hsq1]
    have hterm_nn : 0 ≤ (n : ℝ) * 10 / 4 := by positivity
    linarith only [hlaml_ge10, hlog_nn, hterm_nn]
  have horacle_cost' : ∀ (k : ℕ) (_hk : k < n) (Bk : Matrix (Fin k) (Fin k) ℝ)
      (yk : EuclideanSpace ℝ (Fin k)),
      loewnerLE (lamMin • 1) Bk → loewnerLE Bk (lamMax • 1) →
      ∀ p ∈ (thetaOracle k Bk yk).support, (p.2 : ℝ) ≤ Q :=
    fun k hk Bk yk h1 h2 ↦ horacle_cost k hk Bk yk h1
      (loewnerLE_trans h2 (loewnerLE_smul_one hlamMax_le_10))
  have horacle_acc : ∀ (k : ℕ) (_hk : k < n) (Bk : Matrix (Fin k) (Fin k) ℝ)
      (yk : EuclideanSpace ℝ (Fin k)),
      loewnerLE (lamMin • 1) Bk → loewnerLE Bk (lamMax • 1) →
      (thetaOracle k Bk yk).toOuterMeasure
        {p | ρ * Bk.posDefThetaShift yk < |p.1 - Bk.posDefThetaShift yk|} ≤
        ENNReal.ofReal δ := by
    intro k _hk Bk yk h1 h2
    have hHk : Bk.IsHermitian := by
      have ha : (Bk - lamMin • (1 : Matrix (Fin k) (Fin k) ℝ)).IsHermitian :=
        (loewnerLE_iff.mp h1).isHermitian
      have hb : (lamMin • (1 : Matrix (Fin k) (Fin k) ℝ)).IsHermitian := by simp [IsHermitian]
      simpa using ha.add hb
    have hBk_pd : Bk.PosDef := by
      rw [posDef_iff_dotProduct_mulVec]
      refine ⟨hHk, fun x hx ↦ ?_⟩
      let vx : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 x
      have hvx : vx ≠ 0 := fun h0 ↦ hx (congrArg WithLp.ofLp h0)
      have hq := quadForm_le_of_loewnerLE h1 vx
      rw [quadForm_smul, quadForm_one, quadForm_eq_dotProduct] at hq
      have hpos : 0 < lamMin * ‖vx‖ ^ 2 := mul_pos hlam0 (sq_pos_of_pos (norm_pos_iff.mpr hvx))
      simpa using lt_of_lt_of_le hpos hq
    have hrec_k : InReciprocalThetaRange s Bk :=
      inReciprocalThetaRange_iff.mpr ⟨hs1, hBk_pd,
        loewnerLE_trans (loewnerLE_smul_one hlam_lo) h1,
        loewnerLE_trans h2 (loewnerLE_smul_one hlam_hi)⟩
    rw [PMF.toOuterMeasure_map_apply]
    exact ((hspec k).2 s Bk yk hrec_k).2
  have hρ_half : ρ ≤ 1 / 2 := by
    dsimp [ρ]; rw [div_le_iff₀ (by positivity)]
    linarith only [hε₁, Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨hcost_c, htv_c⟩ :=
    blackBoxCoordSamplerWithCost_spec l hl1 thetaOracle hlam0 hlam hlaml_one
      hlo hhi hρ₀ hρ_half hδ₀.le hQ_nn horacle_cost' horacle_acc η
  refine ⟨?_, ?_⟩
  · intro p hp
    rw [discreteGaussianSamplerWithCost_def, blackBoxGaussianSamplerWithCost_def,
      PMF.mem_support_map_iff] at hp
    rcases hp with ⟨q, hq, rfl⟩
    exact (hcost_c q hq).trans
      (sampler_total_queries_poly_bound hC₀ d₀ n hlam0 hε₀ hε₁ rfl rfl rfl rfl)
  · -- TV distance `≤ ε`
    have hmap_eq : (discreteGaussianSamplerWithCost u s lamMin ε oracleTrees v).map Prod.fst =
        ((blackBoxCoordSamplerWithCost l thetaOracle B η).map Prod.fst).map (basisVecEquiv u) := by
      rw [discreteGaussianSamplerWithCost_def, blackBoxGaussianSamplerWithCost_def,
        PMF.map_comp, PMF.map_comp, coe_basisVecEquiv]
      congr 1
    have hlat_eq : latticeDiscreteGaussianPMF Λ v =
        (coordDiscreteGaussianPMF B η).map (basisVecEquiv u) := by
      rw [coe_basisVecEquiv]
      exact (map_basisVecMap_coordDiscreteGaussianPMF Λ u v).symm
    rw [hmap_eq, hlat_eq, pmfTVDist_map_equiv]
    let τ := 4 * Real.exp ((n : ℝ) * lamMax / 4 - lamMin * (l : ℝ))
    have hτ_le : τ ≤ ε / (10 * ((n : ℝ) + 1)) := by
      dsimp [τ]
      have h1 : (n : ℝ) * lamMax / 4 ≤ (n : ℝ) * 10 / 4 := by
        have hn_nn := Nat.cast_nonneg (α := ℝ) n
        nlinarith only [hn_nn, hlamMax_le_10]
      have hexp_le : (n : ℝ) * lamMax / 4 - lamMin * (l : ℝ) ≤
          -Real.log (40 * ((n : ℝ) + 1) ^ 2 / ε) - 2 := by linarith only [h1, hlaml_ge10]
      have hexp2 : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      calc 4 * Real.exp ((n : ℝ) * lamMax / 4 - lamMin * (l : ℝ))
          ≤ 4 * Real.exp (-Real.log (40 * ((n : ℝ) + 1) ^ 2 / ε) - 2) := by gcongr
        _ = 4 * (ε / (40 * ((n : ℝ) + 1) ^ 2)) * Real.exp (-2) := by
            rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log (by positivity), inv_div]
            ring
        _ ≤ 4 * (ε / (40 * ((n : ℝ) + 1) ^ 2)) * 1 :=
            mul_le_mul_of_nonneg_left hexp2 (by positivity)
        _ = ε / (10 * ((n : ℝ) + 1) ^ 2) := by field_simp; ring
        _ ≤ ε / (10 * ((n : ℝ) + 1)) := by
            refine div_le_div_of_nonneg_left hε₀.le (by positivity) ?_
            nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hsum_step : τ + 2 * ρ + ((2 * l + 3 : ℕ) : ℝ) * δ ≤ ε / ((n : ℝ) + 1) := by
      have h2ρ : 2 * ρ = ε / (4 * ((n : ℝ) + 1)) := by dsimp [ρ]; field_simp; ring
      have hδ_mul : ((2 * l + 3 : ℕ) : ℝ) * δ = ε / (4 * ((n : ℝ) + 1)) := by
        dsimp [δ]
        have hne : ((2 * l + 3 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hne]
      rw [h2ρ, hδ_mul]
      have h10 : ε / (10 * ((n : ℝ) + 1)) + ε / (4 * ((n : ℝ) + 1)) +
          ε / (4 * ((n : ℝ) + 1)) ≤ ε / ((n : ℝ) + 1) := by
        have hn1_pos : 0 < (n : ℝ) + 1 := by positivity
        simp only [div_eq_mul_inv]
        have hinv : (10 * ((n : ℝ) + 1))⁻¹ = (1 / 10 : ℝ) * ((n : ℝ) + 1)⁻¹ := by field_simp
        have hinv4 : (4 * ((n : ℝ) + 1))⁻¹ = (1 / 4 : ℝ) * ((n : ℝ) + 1)⁻¹ := by field_simp
        rw [hinv, hinv4]
        have hpos_inv : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr hn1_pos
        nlinarith only [hpos_inv, hε₀]
      linarith only [hτ_le, h10]
    calc pmfTVDist ((blackBoxCoordSamplerWithCost l thetaOracle B η).map Prod.fst)
            (coordDiscreteGaussianPMF B η)
        ≤ (n : ℝ) * (τ + 2 * ρ + ((2 * l + 3 : ℕ) : ℝ) * δ) := htv_c
      _ ≤ ((n : ℝ) + 1) * (ε / ((n : ℝ) + 1)) := by
          have hn_le : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith only []
          exact mul_le_mul hn_le hsum_step (by dsimp [τ]; positivity) (by positivity)
      _ = ε := by
          have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hn1_ne]

end

end Papers.arxiv_2208_05405
