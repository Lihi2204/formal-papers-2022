module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes O. Royset, "On Robustness in
   Nonconvex Optimization with Application to Defense Planning", arXiv:2208.09725,
   https://arxiv.org/abs/2208.09725. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09725.SubgradientCalculus

/-!
# Sensitivity Theorem and Radius Sensitivity Corollary

Main sensitivity theorem (Theorem 2.1, ), sensitivity corollary for radius-only
perturbations (Corollary 2.2, ), and the coercive level-boundedness extension
(Section 2) for `arXiv:2208.09725`.

## Main declarations

- `Papers.arxiv_2208_09725.localLipschitzModulus_minValueFun_le`:
  local Lipschitz modulus bound $\mathrm{lip} p(\bar u, 0) \le \text{sensitivityRadiusBound}$
  in Theorem 2.1.
- `Papers.arxiv_2208_09725.sensitivity_theorem`:
  Theorem 2.1 establishing local Lipschitz continuity of $p$ at $(\bar u, 0)$,
  the local Lipschitz modulus bound, its $\sqrt{2}$ Euclidean simplification, and the exact
  active-index multiplier representation for all $(g, \gamma) \in \partial p(\bar u, 0)$.
- `Papers.arxiv_2208_09725.radius_sensitivity_corollary`:
  Corollary 2.2 establishing local Lipschitz continuity of $q(\delta) =
  p(\bar u, \delta)$ at $0$, the local Lipschitz modulus bound, and its Euclidean simplification.
- `Papers.arxiv_2208_09725.sensitivity_theorem_of_coercive`:
  Section 2 extension replacing compactness of $X$ with closedness of $X$, lower boundedness of
  $f_{ik}$, and coercivity $f_0(x) \to \infty$ as $\|x\| \to \infty$.

## Source correspondence

Anchored to `Royset_elastic_rev_arxiv.tex` (`arXiv:2208.09725`,
Section 2):

- Theorem 2.1: `localLipschitzModulus_minValueFun_le` and
  `sensitivity_theorem`.
- Coercive / locally uniform level-boundedness extension (Section 2, p. 4):
  `sensitivity_theorem_of_coercive`.
- Corollary 2.2: `radius_sensitivity_corollary`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal BigOperators InnerProductSpace

namespace Papers.arxiv_2208_09725

private lemma withLp_prod_norm_sq'' {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] (q : WithLp 2 (A × B)) :
    ‖q‖ ^ 2 = ‖q.ofLp.1‖ ^ 2 + ‖q.ofLp.2‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    WithLp.prod_inner_apply]

private lemma norm_withLp_pair_eq_sqrt {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] (a : A) (b : B) :
    ‖WithLp.toLp 2 (a, b)‖ = Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have hsq := withLp_prod_norm_sq'' (WithLp.toLp 2 (a, b))
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private lemma norm_pert_single_eq_sqrt {s : ℕ} {m : Fin s → ℕ} (k : Fin s)
    (a : BlockSpace m k) (b : ℝ) :
    ‖(WithLp.toLp 2 (WithLp.toLp 2 (Pi.single k a), b) : PerturbSpace m)‖ =
      Real.sqrt (‖a‖ ^ 2 + b ^ 2) := by
  rw [norm_withLp_pair_eq_sqrt, Real.norm_eq_abs, sq_abs]
  congr 1
  congr 1
  rw [PiLp.norm_sq_eq_of_L2]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    simp [hjk]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

private lemma continuous_partialGrad1_snd {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    {f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ}
    (hf_c1 : ∀ k : Fin s, ∀ i : Fin (r k), ContDiff ℝ 1 (Function.uncurry (f k i)))
    (k : Fin s) (i : Fin (r k)) (uk : BlockSpace m k) :
    Continuous (fun x : DecisionSpace n ↦ partialGrad1 f k i uk x) := by
  have hfderiv_cont : Continuous (fderiv ℝ (Function.uncurry (f k i))) :=
    (hf_c1 k i).continuous_fderiv one_ne_zero
  let L0 : BlockSpace m k →L[ℝ] BlockSpace m k × DecisionSpace n :=
    (ContinuousLinearMap.id ℝ (BlockSpace m k)).prod 0
  let adj1 : (BlockSpace m k × DecisionSpace n →L[ℝ] ℝ) → BlockSpace m k := fun D ↦
    (InnerProductSpace.toDual ℝ (BlockSpace m k)).symm (D.comp L0)
  have hadj_cont : Continuous (fun x : DecisionSpace n ↦
      adj1 (fderiv ℝ (Function.uncurry (f k i)) (uk, x))) :=
    (InnerProductSpace.toDual ℝ (BlockSpace m k)).symm.continuous.comp
      (((ContinuousLinearMap.compL ℝ (BlockSpace m k)
        (BlockSpace m k × DecisionSpace n) ℝ).flip L0).continuous.comp
        (hfderiv_cont.comp (continuous_const.prodMk continuous_id)))
  refine hadj_cont.congr fun x ↦ ?_
  let emb0 : BlockSpace m k → BlockSpace m k × DecisionSpace n := fun z ↦ (z, x)
  have hemb0 : HasFDerivAt emb0 L0 uk :=
    (hasFDerivAt_id uk).prodMk (hasFDerivAt_const x uk)
  have hd : HasFDerivAt (fun z : BlockSpace m k ↦ f k i z x)
      ((fderiv ℝ (Function.uncurry (f k i)) (uk, x)).comp L0) uk := by
    change HasFDerivAt (Function.uncurry (f k i) ∘ emb0)
      ((fderiv ℝ (Function.uncurry (f k i)) (uk, x)).comp L0) uk
    exact (((hf_c1 k i).differentiable one_ne_zero (uk, x)).hasFDerivAt).comp uk hemb0
  have hd_adj : HasFDerivAt (fun z : BlockSpace m k ↦ f k i z x)
      (innerSL ℝ (adj1 (fderiv ℝ (Function.uncurry (f k i)) (uk, x)))) uk := by
    refine hd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [adj1, innerSL_apply_apply, InnerProductSpace.toDual_symm_apply]
  exact ((hasGradientAt_iff_hasFDerivAt.2 hd_adj).gradient).symm

private lemma bddAbove_sensitivityRadiusBound_image {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    {f₀ : DecisionSpace n → ℝ}
    {f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ}
    {normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k)}
    (hnormK : ∀ k : Fin s, IsNormOn (normK k))
    (hf_c1 : ∀ k : Fin s, ∀ i : Fin (r k), ContDiff ℝ 1 (Function.uncurry (f k i)))
    {X : Set (DecisionSpace n)} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (uBar : ParamSpace m) :
    BddAbove ((fun xBar : DecisionSpace n ↦ ∑ k : Fin s, ∑ i ∈ activeIndices f uBar xBar k,
      sSup ((fun w ↦ Real.sqrt (‖partialGrad1 f k i (uBar k) xBar‖ ^ 2 +
        (⟪partialGrad1 f k i (uBar k) xBar, w⟫_ℝ) ^ 2)) '' blockUnitBall normK k)) ''
      minimizerSet hr f₀ f X uBar) := by
  have hC_ex : ∀ k : Fin s, ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ blockUnitBall normK k, ‖w‖ ≤ C := by
    intro k
    obtain ⟨C, hC⟩ := (IsNormOn.isCompact_blockUnitBall hnormK k).isBounded.subset_closedBall 0
    refine ⟨max C 0, le_max_right _ _, fun w hw ↦ ?_⟩
    have h1 : ‖w‖ ≤ C := by simpa [Metric.mem_closedBall, dist_zero_right] using hC hw
    exact h1.trans (le_max_left _ _)
  choose C hC_nn hC_le using hC_ex
  have hG_ex : ∀ (k : Fin s) (i : Fin (r k)), ∃ G : ℝ, 0 ≤ G ∧
      ∀ x ∈ X, ‖partialGrad1 f k i (uBar k) x‖ ≤ G := by
    intro k i
    have hcont : ContinuousOn (fun x : DecisionSpace n ↦ ‖partialGrad1 f k i (uBar k) x‖) X :=
      (continuous_norm.comp (continuous_partialGrad1_snd hf_c1 k i (uBar k))).continuousOn
    obtain ⟨x₀, _, hx₀⟩ := hX_comp.exists_isMaxOn hX_ne hcont
    exact ⟨‖partialGrad1 f k i (uBar k) x₀‖, norm_nonneg _, fun x hx ↦ hx₀ hx⟩
  choose G hG_nn hG_le using hG_ex
  refine ⟨∑ k : Fin s, ∑ i : Fin (r k),
    Real.sqrt ((G k i) ^ 2 + (G k i * C k) ^ 2), ?_⟩
  rintro _ ⟨xBar, hxBar, rfl⟩
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hterm : ∀ i ∈ activeIndices f uBar xBar k,
      sSup ((fun w ↦ Real.sqrt (‖partialGrad1 f k i (uBar k) xBar‖ ^ 2 +
        (⟪partialGrad1 f k i (uBar k) xBar, w⟫_ℝ) ^ 2)) '' blockUnitBall normK k) ≤
      Real.sqrt ((G k i) ^ 2 + (G k i * C k) ^ 2) := by
    intro i _
    refine csSup_le ((nonempty_blockUnitBall normK k).image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    apply Real.sqrt_le_sqrt
    have hg : ‖partialGrad1 f k i (uBar k) xBar‖ ≤ G k i := hG_le k i xBar hxBar.1
    have hw' : ‖w‖ ≤ C k := hC_le k w hw
    have hin : |⟪partialGrad1 f k i (uBar k) xBar, w⟫_ℝ| ≤ G k i * C k :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul hg hw' (norm_nonneg _) (hG_nn k i))
    have hin_sq : (⟪partialGrad1 f k i (uBar k) xBar, w⟫_ℝ) ^ 2 ≤ (G k i * C k) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hin 2
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hg 2) hin_sq
  exact (Finset.sum_le_sum hterm).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ ↦ Real.sqrt_nonneg _)

private lemma bddAbove_radiusSensitivityBound_image {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    {f₀ : DecisionSpace n → ℝ}
    {f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ}
    {normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k)}
    (hnormK : ∀ k : Fin s, IsNormOn (normK k))
    (hf_c1 : ∀ k : Fin s, ∀ i : Fin (r k), ContDiff ℝ 1 (Function.uncurry (f k i)))
    {X : Set (DecisionSpace n)} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (uBar : ParamSpace m) :
    BddAbove ((fun xBar : DecisionSpace n ↦ ∑ k : Fin s, ∑ i ∈ activeIndices f uBar xBar k,
      sSup ((fun w ↦ |⟪partialGrad1 f k i (uBar k) xBar, w⟫_ℝ|) '' blockUnitBall normK k)) ''
      minimizerSet hr f₀ f X uBar) := by
  have hC_ex : ∀ k : Fin s, ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ blockUnitBall normK k, ‖w‖ ≤ C := by
    intro k
    obtain ⟨C, hC⟩ := (IsNormOn.isCompact_blockUnitBall hnormK k).isBounded.subset_closedBall 0
    refine ⟨max C 0, le_max_right _ _, fun w hw ↦ ?_⟩
    have h1 : ‖w‖ ≤ C := by simpa [Metric.mem_closedBall, dist_zero_right] using hC hw
    exact h1.trans (le_max_left _ _)
  choose C hC_nn hC_le using hC_ex
  have hG_ex : ∀ (k : Fin s) (i : Fin (r k)), ∃ G : ℝ, 0 ≤ G ∧
      ∀ x ∈ X, ‖partialGrad1 f k i (uBar k) x‖ ≤ G := by
    intro k i
    have hcont : ContinuousOn (fun x : DecisionSpace n ↦ ‖partialGrad1 f k i (uBar k) x‖) X :=
      (continuous_norm.comp (continuous_partialGrad1_snd hf_c1 k i (uBar k))).continuousOn
    obtain ⟨x₀, _, hx₀⟩ := hX_comp.exists_isMaxOn hX_ne hcont
    exact ⟨‖partialGrad1 f k i (uBar k) x₀‖, norm_nonneg _, fun x hx ↦ hx₀ hx⟩
  choose G hG_nn hG_le using hG_ex
  refine ⟨∑ k : Fin s, ∑ i : Fin (r k), G k i * C k, ?_⟩
  rintro _ ⟨xBar, hxBar, rfl⟩
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hterm : ∀ i ∈ activeIndices f uBar xBar k,
      sSup ((fun w ↦ |⟪partialGrad1 f k i (uBar k) xBar, w⟫_ℝ|) '' blockUnitBall normK k) ≤
      G k i * C k := by
    intro i _
    refine csSup_le ((nonempty_blockUnitBall normK k).image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hG_le k i xBar hxBar.1) (hC_le k w hw) (norm_nonneg _) (hG_nn k i))
  exact (Finset.sum_le_sum hterm).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ ↦ mul_nonneg (hG_nn k i) (hC_nn k))

/-- Local Lipschitz modulus bound in Theorem 2.1:
`localLipschitzModulus (minValueFun hr f₀ f X normK) (WithLp.toLp 2 (uBar, 0)) ≤
sensitivityRadiusBound hr f₀ f X normK uBar`. -/
theorem localLipschitzModulus_minValueFun_le {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    {f₀ : DecisionSpace n → ℝ}
    (hf₀ : LocallyLipschitz f₀)
    {f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ}
    {normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k)}
    (hnormK : ∀ k : Fin s, IsNormOn (normK k))
    (hf_c1 : ∀ k : Fin s, ∀ i : Fin (r k), ContDiff ℝ 1 (Function.uncurry (f k i)))
    {X : Set (DecisionSpace n)} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (uBar : ParamSpace m) :
    localLipschitzModulus (minValueFun hr f₀ f X normK) (WithLp.toLp 2 (uBar, (0 : ℝ))) ≤
      sensitivityRadiusBound hr f₀ f X normK uBar := by
  let zBar : PerturbSpace m := WithLp.toLp 2 (uBar, (0 : ℝ))
  have hlip := isLocallyLipschitzAt_minValueFun hr hf₀ hnormK hf_c1 hX_ne hX_comp zBar
  refine (localLipschitzModulus_le_sSup_innerLimitingSubdiff hlip).trans ?_
  have hne := (nonempty_innerLimitingSubdiff_of_isLocallyLipschitzAt hlip).image
    (fun v : PerturbSpace m ↦ ‖v‖)
  refine csSup_le hne ?_
  rintro _ ⟨v, hv, rfl⟩
  have hv_pair : WithLp.toLp 2 (v.ofLp.1, v.ofLp.2) ∈ VariationalAnalysis.innerLimitingSubdiff
      (fun z : PerturbSpace m ↦ (minValueFun hr f₀ f X normK z : EReal))
      (WithLp.toLp 2 (uBar, (0 : ℝ))) := hv
  obtain ⟨xBar, w, y, hxBar_M, hy_nn, _, hy_sum, hw_B, hg_eq, hγ_eq⟩ :=
    exists_multipliers_of_mem_innerLimitingSubdiff_minValueFun
      hr hf₀ hnormK hf_c1 hX_ne hX_comp uBar hv_pair
  let A : ∀ k : Fin s, BlockSpace m k := fun k ↦
    ∑ i ∈ activeIndices f uBar xBar k, y k i • partialGrad1 f k i (uBar k) xBar
  let B : Fin s → ℝ := fun k ↦
    ∑ i ∈ activeIndices f uBar xBar k,
      y k i * ⟪partialGrad1 f k i (uBar k) xBar, w k i⟫_ℝ
  let V : Fin s → PerturbSpace m := fun k ↦
    WithLp.toLp 2 (WithLp.toLp 2 (Pi.single k (A k)), B k)
  have hv_decomp : v = ∑ k : Fin s, V k := by
    refine (WithLp.equiv 2 (ParamSpace m × ℝ)).injective (Prod.ext ?_ ?_)
    · refine (WithLp.equiv 2 (∀ k : Fin s, BlockSpace m k)).injective ?_
      ext j : 1
      change v.ofLp.1 j = (∑ k : Fin s, V k).ofLp.1 j
      rw [hg_eq]
      simp only [WithLp.ofLp_sum, Prod.fst_sum, Finset.sum_apply, V, A]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp [hkj]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    · change v.ofLp.2 = (∑ k : Fin s, V k).ofLp.2
      rw [hγ_eq]
      simp [V, WithLp.ofLp_sum, Prod.snd_sum, B]
  have hblock_bound : ∀ k : Fin s,
      ‖V k‖ ≤ ∑ i ∈ activeIndices f uBar xBar k,
        sSup ((fun u ↦ Real.sqrt (‖partialGrad1 f k i (uBar k) xBar‖ ^ 2 +
          (⟪partialGrad1 f k i (uBar k) xBar, u⟫_ℝ) ^ 2)) '' blockUnitBall normK k) := by
    intro k
    change ‖(WithLp.toLp 2 (WithLp.toLp 2 (Pi.single k (A k)), B k) : PerturbSpace m)‖ ≤ _
    rw [norm_pert_single_eq_sqrt, ← sq_abs (B k), ← Real.norm_eq_abs (B k),
      ← norm_withLp_pair_eq_sqrt]
    let Z : Fin (r k) → WithLp 2 (BlockSpace m k × ℝ) := fun i ↦
      WithLp.toLp 2 (partialGrad1 f k i (uBar k) xBar,
        ⟪partialGrad1 f k i (uBar k) xBar, w k i⟫_ℝ)
    have hpair_eq : (WithLp.toLp 2 (A k, B k) : WithLp 2 (BlockSpace m k × ℝ)) =
        ∑ i ∈ activeIndices f uBar xBar k, y k i • Z i := by
      refine (WithLp.equiv 2 (BlockSpace m k × ℝ)).injective (Prod.ext ?_ ?_)
      · simp [A, Z, WithLp.ofLp_sum, Prod.fst_sum]
      · simp [B, Z, WithLp.ofLp_sum, Prod.snd_sum, smul_eq_mul]
    rw [hpair_eq]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (hy_nn k i)]
    have hy_le_one : y k i ≤ 1 := by
      rw [← hy_sum k]
      exact Finset.single_le_sum (fun j _ ↦ hy_nn k j) hi
    have hZ_le : ‖Z i‖ ≤
        sSup ((fun u ↦ Real.sqrt (‖partialGrad1 f k i (uBar k) xBar‖ ^ 2 +
          (⟪partialGrad1 f k i (uBar k) xBar, u⟫_ℝ) ^ 2)) '' blockUnitBall normK k) := by
      have hbdd : BddAbove ((fun u ↦ Real.sqrt (‖partialGrad1 f k i (uBar k) xBar‖ ^ 2 +
          (⟪partialGrad1 f k i (uBar k) xBar, u⟫_ℝ) ^ 2)) '' blockUnitBall normK k) := by
        obtain ⟨C, hC⟩ := (IsNormOn.isCompact_blockUnitBall hnormK k).isBounded.subset_closedBall 0
        let g₁ := partialGrad1 f k i (uBar k) xBar
        refine ⟨Real.sqrt (‖g₁‖ ^ 2 + (‖g₁‖ * max C 0) ^ 2), ?_⟩
        rintro _ ⟨u, hu, rfl⟩
        apply Real.sqrt_le_sqrt
        have hu' : ‖u‖ ≤ max C 0 :=
          (by simpa [Metric.mem_closedBall, dist_zero_right] using hC hu : ‖u‖ ≤ C).trans
            (le_max_left _ _)
        have hin : |⟪g₁, u⟫_ℝ| ≤ ‖g₁‖ * max C 0 :=
          (abs_real_inner_le_norm g₁ u).trans
            (mul_le_mul_of_nonneg_left hu' (norm_nonneg g₁))
        have hin_sq : (⟪g₁, u⟫_ℝ) ^ 2 ≤ (‖g₁‖ * max C 0) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hin 2
        exact add_le_add le_rfl hin_sq
      have hZ_norm : ‖Z i‖ = Real.sqrt (‖partialGrad1 f k i (uBar k) xBar‖ ^ 2 +
          (⟪partialGrad1 f k i (uBar k) xBar, w k i⟫_ℝ) ^ 2) := by
        dsimp [Z]
        rw [norm_withLp_pair_eq_sqrt, Real.norm_eq_abs, sq_abs]
      rw [hZ_norm]
      exact le_csSup hbdd ⟨w k i, hw_B k i, rfl⟩
    calc y k i * ‖Z i‖ ≤ 1 * ‖Z i‖ := mul_le_mul_of_nonneg_right hy_le_one (norm_nonneg _)
      _ = ‖Z i‖ := one_mul _
      _ ≤ _ := hZ_le
  calc ‖v‖ = ‖∑ k : Fin s, V k‖ := by rw [hv_decomp]
    _ ≤ ∑ k : Fin s, ‖V k‖ := norm_sum_le _ _
    _ ≤ ∑ k : Fin s, ∑ i ∈ activeIndices f uBar xBar k,
          sSup ((fun u ↦ Real.sqrt (‖partialGrad1 f k i (uBar k) xBar‖ ^ 2 +
            (⟪partialGrad1 f k i (uBar k) xBar, u⟫_ℝ) ^ 2)) '' blockUnitBall normK k) :=
        Finset.sum_le_sum fun k _ ↦ hblock_bound k
    _ ≤ sensitivityRadiusBound hr f₀ f X normK uBar :=
        le_csSup (bddAbove_sensitivityRadiusBound_image hr hnormK hf_c1 hX_ne hX_comp uBar)
          ⟨xBar, hxBar_M, rfl⟩

/-- Theorem 2.1 (, sensitivity): under local Lipschitz continuity of $f_0$,
nonemptiness and compactness of $X$, and continuous differentiability of each $f_{ik}$,
1. the min-value function $p$ is locally Lipschitz continuous at $(\bar u, 0)$;
2. $\mathrm{lip} p(\bar u, 0) \le \text{sensitivityRadiusBound}(\bar u)$, which simplifies to
   $\sqrt{2} \max_{\bar x \in M} \sum_{k=1}^s \sum_{i \in I_k(\bar x)}
   \|\nabla_1 f_{ik}(\bar u^k, \bar x)\|_2$ when each $\|\cdot\|_{(k)} = \|\cdot\|_2$;
3. every subgradient $(g, \gamma) \in \partial p(\bar u, 0)$ admits a minimizer $\bar x \in M$
   and multipliers $y_i^k \ge 0$, $w_i^k$ with $\|w_i^k\|_{(k)} \le 1$ supported on $I_k(\bar x)$
   such that $\sum_{i \in I_k(\bar x)} y_i^k = 1$,
   $g^k = \sum_{i \in I_k(\bar x)} y_i^k \nabla_1 f_{ik}(\bar u^k, \bar x)$, and
   $\gamma = \sum_{k=1}^s \sum_{i \in I_k(\bar x)} y_i^k
   \langle \nabla_1 f_{ik}(\bar u^k, \bar x), w_i^k \rangle$. -/
theorem sensitivity_theorem {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    {f₀ : DecisionSpace n → ℝ}
    (hf₀ : LocallyLipschitz f₀)
    {f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ}
    {normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k)}
    (hnormK : ∀ k : Fin s, IsNormOn (normK k))
    (hf_c1 : ∀ k : Fin s, ∀ i : Fin (r k), ContDiff ℝ 1 (Function.uncurry (f k i)))
    {X : Set (DecisionSpace n)} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (uBar : ParamSpace m) :
    VariationalAnalysis.IsLocallyLipschitzAt (minValueFun hr f₀ f X normK)
        (WithLp.toLp 2 (uBar, (0 : ℝ))) ∧
      localLipschitzModulus (minValueFun hr f₀ f X normK)
          (WithLp.toLp 2 (uBar, (0 : ℝ))) ≤
        sensitivityRadiusBound hr f₀ f X normK uBar ∧
      sensitivityRadiusBound hr f₀ f X (fun _ ↦ normSeminorm ℝ _) uBar =
        Real.sqrt 2 * sSup ((fun xBar : DecisionSpace n ↦
          ∑ k : Fin s, ∑ i ∈ activeIndices f uBar xBar k,
            ‖partialGrad1 f k i (uBar k) xBar‖) '' minimizerSet hr f₀ f X uBar) ∧
      ∀ {g : ParamSpace m} {γ : ℝ},
        WithLp.toLp 2 (g, γ) ∈ VariationalAnalysis.innerLimitingSubdiff
          (fun z : PerturbSpace m ↦ (minValueFun hr f₀ f X normK z : EReal))
          (WithLp.toLp 2 (uBar, (0 : ℝ))) →
        ∃ (xBar : DecisionSpace n)
          (w : ∀ k : Fin s, Fin (r k) → BlockSpace m k)
          (y : ∀ k : Fin s, Fin (r k) → ℝ),
          xBar ∈ minimizerSet hr f₀ f X uBar ∧
          (∀ k : Fin s, ∀ i : Fin (r k), 0 ≤ y k i) ∧
          (∀ k : Fin s, ∀ i : Fin (r k), i ∉ activeIndices f uBar xBar k → y k i = 0) ∧
          (∀ k : Fin s, ∑ i ∈ activeIndices f uBar xBar k, y k i = 1) ∧
          (∀ k : Fin s, ∀ i : Fin (r k), w k i ∈ blockUnitBall normK k) ∧
          g = WithLp.toLp 2 (fun k : Fin s ↦
            ∑ i ∈ activeIndices f uBar xBar k, y k i • partialGrad1 f k i (uBar k) xBar) ∧
          γ = ∑ k : Fin s, ∑ i ∈ activeIndices f uBar xBar k,
            y k i * ⟪partialGrad1 f k i (uBar k) xBar, w k i⟫_ℝ :=
  ⟨isLocallyLipschitzAt_minValueFun hr hf₀ hnormK hf_c1 hX_ne hX_comp
      (WithLp.toLp 2 (uBar, (0 : ℝ))),
    localLipschitzModulus_minValueFun_le hr hf₀ hnormK hf_c1 hX_ne hX_comp uBar,
    sensitivityRadiusBound_euclidean hr f₀ f X uBar,
    fun hsub ↦ exists_multipliers_of_mem_innerLimitingSubdiff_minValueFun
      hr hf₀ hnormK hf_c1 hX_ne hX_comp uBar hsub⟩

/-- Corollary 2.2 (, sensitivity to change in radius): under the assumptions of
Theorem 2.1, $q(\delta) = p(\bar u, \delta)$ is locally Lipschitz continuous at $0$ with
$\mathrm{lip} q(0) \le \text{radiusSensitivityBound}(\bar u)$, simplifying to
$\max_{\bar x \in M} \sum_{k=1}^s \sum_{i \in I_k(\bar x)} \|\nabla_1 f_{ik}(\bar u^k, \bar x)\|_2$
when each $\|\cdot\|_{(k)} = \|\cdot\|_2$. -/
theorem radius_sensitivity_corollary {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    {f₀ : DecisionSpace n → ℝ}
    (hf₀ : LocallyLipschitz f₀)
    {f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ}
    {normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k)}
    (hnormK : ∀ k : Fin s, IsNormOn (normK k))
    (hf_c1 : ∀ k : Fin s, ∀ i : Fin (r k), ContDiff ℝ 1 (Function.uncurry (f k i)))
    {X : Set (DecisionSpace n)} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (uBar : ParamSpace m) :
    VariationalAnalysis.IsLocallyLipschitzAt (radiusMinValueFun hr f₀ f X normK uBar) 0 ∧
      localLipschitzModulus (radiusMinValueFun hr f₀ f X normK uBar) 0 ≤
        radiusSensitivityBound hr f₀ f X normK uBar ∧
      radiusSensitivityBound hr f₀ f X (fun _ ↦ normSeminorm ℝ _) uBar =
        sSup ((fun xBar : DecisionSpace n ↦
          ∑ k : Fin s, ∑ i ∈ activeIndices f uBar xBar k,
            ‖partialGrad1 f k i (uBar k) xBar‖) '' minimizerSet hr f₀ f X uBar) := by
  have hlip := isLocallyLipschitzAt_radiusMinValueFun hr hf₀ hnormK hf_c1 hX_ne hX_comp uBar 0
  refine ⟨hlip, ?_, radiusSensitivityBound_euclidean hr f₀ f X uBar⟩
  refine (localLipschitzModulus_le_sSup_innerLimitingSubdiff hlip).trans ?_
  have hne := (nonempty_innerLimitingSubdiff_of_isLocallyLipschitzAt hlip).image
    (fun γ : ℝ ↦ ‖γ‖)
  refine csSup_le hne ?_
  rintro _ ⟨γ, hγ, rfl⟩
  obtain ⟨v, hv_mem, hv_snd⟩ :=
    mem_innerLimitingSubdiff_radiusMinValueFun_zero hr hf₀ hnormK hf_c1 hX_ne hX_comp uBar hγ
  have hv_pair : WithLp.toLp 2 (v.ofLp.1, γ) ∈ VariationalAnalysis.innerLimitingSubdiff
      (fun z : PerturbSpace m ↦ (minValueFun hr f₀ f X normK z : EReal))
      (WithLp.toLp 2 (uBar, (0 : ℝ))) := by
    have heq : WithLp.toLp 2 (v.ofLp.1, γ) = v := by
      rw [← hv_snd]
    rwa [heq]
  obtain ⟨xBar, w, y, hxBar_M, hy_nn, _, hy_sum, hw_B, _, hγ_eq⟩ :=
    exists_multipliers_of_mem_innerLimitingSubdiff_minValueFun
      hr hf₀ hnormK hf_c1 hX_ne hX_comp uBar hv_pair
  dsimp only
  rw [Real.norm_eq_abs, hγ_eq]
  have hbdd_inner : ∀ (k : Fin s) (i : Fin (r k)),
      BddAbove ((fun u ↦ |⟪partialGrad1 f k i (uBar k) xBar, u⟫_ℝ|) '' blockUnitBall normK k) := by
    intro k i
    obtain ⟨C, hC⟩ := (IsNormOn.isCompact_blockUnitBall hnormK k).isBounded.subset_closedBall 0
    let g₁ := partialGrad1 f k i (uBar k) xBar
    refine ⟨‖g₁‖ * max C 0, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have hu' : ‖u‖ ≤ max C 0 :=
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hC hu : ‖u‖ ≤ C).trans
        (le_max_left _ _)
    exact (abs_real_inner_le_norm g₁ u).trans (mul_le_mul_of_nonneg_left hu' (norm_nonneg g₁))
  calc |∑ k : Fin s, ∑ i ∈ activeIndices f uBar xBar k,
          y k i * ⟪partialGrad1 f k i (uBar k) xBar, w k i⟫_ℝ|
      ≤ ∑ k : Fin s, |∑ i ∈ activeIndices f uBar xBar k,
          y k i * ⟪partialGrad1 f k i (uBar k) xBar, w k i⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin s, ∑ i ∈ activeIndices f uBar xBar k,
          |y k i * ⟪partialGrad1 f k i (uBar k) xBar, w k i⟫_ℝ| :=
        Finset.sum_le_sum fun k _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin s, ∑ i ∈ activeIndices f uBar xBar k,
          sSup ((fun u ↦ |⟪partialGrad1 f k i (uBar k) xBar, u⟫_ℝ|) '' blockUnitBall normK k) := by
        refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i hi ↦ ?_
        rw [abs_mul, abs_of_nonneg (hy_nn k i)]
        have hy_le_one : y k i ≤ 1 := by
          rw [← hy_sum k]
          exact Finset.single_le_sum (fun j _ ↦ hy_nn k j) hi
        have hle : |⟪partialGrad1 f k i (uBar k) xBar, w k i⟫_ℝ| ≤
            sSup ((fun u ↦ |⟪partialGrad1 f k i (uBar k) xBar, u⟫_ℝ|) '' blockUnitBall normK k) :=
          le_csSup (hbdd_inner k i) ⟨w k i, hw_B k i, rfl⟩
        calc y k i * |⟪partialGrad1 f k i (uBar k) xBar, w k i⟫_ℝ|
            ≤ 1 * |⟪partialGrad1 f k i (uBar k) xBar, w k i⟫_ℝ| :=
              mul_le_mul_of_nonneg_right hy_le_one (abs_nonneg _)
          _ = |⟪partialGrad1 f k i (uBar k) xBar, w k i⟫_ℝ| := one_mul _
          _ ≤ _ := hle
    _ ≤ radiusSensitivityBound hr f₀ f X normK uBar :=
        le_csSup (bddAbove_radiusSensitivityBound_image hr hnormK hf_c1 hX_ne hX_comp uBar)
          ⟨xBar, hxBar_M, rfl⟩

/-- Section 2 coercive extension of Theorem 2.1: when $X \subset \mathbb{R}^n$
is nonempty and closed (not necessarily bounded), each $f_{ik}$ is bounded from below by $c$, and
$f_0(x) \to \infty$ as $x$ escapes to the horizon (`cocompact`), there exists $R > 0$ such that
truncating $X$ to the compact set $X' = X \cap \overline{B}(0, R)$ preserves the min-value function
on a neighborhood of $(\bar u, 0)$ and preserves the minimizer set $M$, so the conclusions of
Theorem 2.1 hold on $X$. -/
theorem sensitivity_theorem_of_coercive {s n : ℕ} {m : Fin s → ℕ} {r : Fin s → ℕ}
    (hr : ∀ k : Fin s, 0 < r k)
    {f₀ : DecisionSpace n → ℝ}
    (hf₀ : LocallyLipschitz f₀)
    (hf₀_coercive : Tendsto f₀ (cocompact (DecisionSpace n)) atTop)
    {f : ∀ k : Fin s, Fin (r k) → BlockSpace m k → DecisionSpace n → ℝ}
    {c : ℝ} (hf_bdd : ∀ k : Fin s, ∀ i : Fin (r k), ∀ uk : BlockSpace m k, ∀ x : DecisionSpace n,
      c ≤ f k i uk x)
    {normK : ∀ k : Fin s, Seminorm ℝ (BlockSpace m k)}
    (hnormK : ∀ k : Fin s, IsNormOn (normK k))
    (hf_c1 : ∀ k : Fin s, ∀ i : Fin (r k), ContDiff ℝ 1 (Function.uncurry (f k i)))
    {X : Set (DecisionSpace n)} (hX_ne : X.Nonempty) (hX_closed : IsClosed X)
    (uBar : ParamSpace m) :
    ∃ R : ℝ, 0 < R ∧
      let X' : Set (DecisionSpace n) := X ∩ Metric.closedBall 0 R
      X'.Nonempty ∧ IsCompact X' ∧
      minimizerSet hr f₀ f X uBar = minimizerSet hr f₀ f X' uBar ∧
      EqOn (minValueFun hr f₀ f X normK) (minValueFun hr f₀ f X' normK)
        (Metric.ball (WithLp.toLp 2 (uBar, (0 : ℝ))) 1) ∧
      VariationalAnalysis.IsLocallyLipschitzAt (minValueFun hr f₀ f X normK)
        (WithLp.toLp 2 (uBar, (0 : ℝ))) ∧
      localLipschitzModulus (minValueFun hr f₀ f X normK)
          (WithLp.toLp 2 (uBar, (0 : ℝ))) ≤
        sensitivityRadiusBound hr f₀ f X normK uBar := by
  obtain ⟨x₀, hx₀X⟩ := hX_ne
  have hf_cont_1 : ∀ k i x, Continuous (fun uk : BlockSpace m k ↦ f k i uk x) := fun k i x ↦
    (hf_c1 k i).continuous.comp (continuous_id.prodMk continuous_const)
  have hcont_rob : Continuous (fun z : PerturbSpace m ↦
      robustInnerObj hr f₀ f normK z.ofLp.1 z.ofLp.2 x₀) := by
    have heq : (fun z : PerturbSpace m ↦ robustInnerObj hr f₀ f normK z.ofLp.1 z.ofLp.2 x₀) =
        fun z : PerturbSpace m ↦ psi hr f₀ f normK z.ofLp.1 z.ofLp.2 x₀ :=
      funext fun z ↦ robustInnerObj_eq_psi hr f₀ f hnormK hf_cont_1 z.ofLp.1 z.ofLp.2 x₀
    rw [heq]
    have hpsi_cont : Continuous (fun q : PerturbSpace m × DecisionSpace n ↦
        psi hr f₀ f normK q.1.ofLp.1 q.1.ofLp.2 q.2) :=
      continuous_iff_continuousAt.2 fun q ↦
        (isLocallyLipschitzAt_psi hr hf₀ hnormK hf_c1 q).continuousAt
    exact hpsi_cont.comp (continuous_id.prodMk continuous_const)
  let zBar : PerturbSpace m := WithLp.toLp 2 (uBar, (0 : ℝ))
  obtain ⟨M₀, _, hM₀⟩ := (isCompact_closedBall zBar 1).exists_isMaxOn
    (Metric.nonempty_closedBall.2 zero_le_one) hcont_rob.continuousOn
  let B : ℝ := max (robustInnerObj hr f₀ f normK M₀.ofLp.1 M₀.ofLp.2 x₀)
    (robustInnerObj hr f₀ f normK zBar.ofLp.1 zBar.ofLp.2 x₀ + 1)
  have hB_gt : ∀ z ∈ Metric.ball zBar 1,
      robustInnerObj hr f₀ f normK z.ofLp.1 z.ofLp.2 x₀ ≤ B := by
    intro z hz
    have h1 := hM₀ (Metric.ball_subset_closedBall hz)
    exact h1.trans (le_max_left _ _)
  let thresh : ℝ := B - (s : ℝ) * c + 1
  obtain ⟨K₀, hK₀_comp, hK₀_sub⟩ :=
    Filter.hasBasis_cocompact.eventually_iff.1
      (hf₀_coercive.eventually (eventually_gt_atTop thresh))
  obtain ⟨R₀, hR₀⟩ := hK₀_comp.isBounded.subset_closedBall 0
  let R : ℝ := max (max R₀ ‖x₀‖) 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let X' : Set (DecisionSpace n) := X ∩ Metric.closedBall 0 R
  have hx₀X' : x₀ ∈ X' := by
    refine ⟨hx₀X, Metric.mem_closedBall.2 ?_⟩
    rw [dist_zero_right]
    exact (le_max_right R₀ ‖x₀‖).trans (le_max_left _ _)
  have hX'_ne : X'.Nonempty := ⟨x₀, hx₀X'⟩
  have hX'_comp : IsCompact X' :=
    (isCompact_closedBall (0 : DecisionSpace n) R).of_isClosed_subset
      (hX_closed.inter (isCompact_closedBall (0 : DecisionSpace n) R).isClosed) inter_subset_right
  have hout_gt : ∀ x : DecisionSpace n, x ∉ Metric.closedBall 0 R → thresh < f₀ x := by
    intro x hx
    have hxK : x ∉ K₀ := fun h ↦ hx (Metric.closedBall_subset_closedBall
      ((le_max_left R₀ ‖x₀‖).trans (le_max_left _ _)) (hR₀ h))
    exact hK₀_sub hxK
  have hrob_lb : ∀ (u : ParamSpace m) (δ : ℝ) (x : DecisionSpace n),
      f₀ x + (s : ℝ) * c ≤ robustInnerObj hr f₀ f normK u δ x := by
    intro u δ x
    have hmem : u ∈ uncertaintySet normK u δ := self_mem_uncertaintySet normK u δ
    have hbdd : BddAbove ((fun v ↦ nominalObj hr f₀ f v x) '' uncertaintySet normK u δ) := by
      obtain ⟨M₁, hM₁⟩ := ((isCompact_pi_infinite fun k ↦
        IsNormOn.isCompact_blockUnitBall hnormK k).image
        (by
          have hc : Continuous (fun w : ∀ k : Fin s, BlockSpace m k ↦
              nominalObj hr f₀ f (WithLp.toLp 2 (fun k ↦ u k + |δ| • w k)) x) := by
            have hemb : Continuous (fun w : ∀ k : Fin s, BlockSpace m k ↦
                WithLp.toLp 2 (fun k ↦ u k + |δ| • w k)) :=
              ((PiLp.continuousLinearEquiv 2 ℝ
                (fun k : Fin s ↦ BlockSpace m k)).symm.continuous).comp
                (continuous_pi fun k ↦ (continuous_const (y := u k)).add
                  ((continuous_const (y := |δ|)).smul (continuous_apply k)))
            have hemb' : Continuous (fun w : ∀ k : Fin s, BlockSpace m k ↦
                (WithLp.toLp 2 (WithLp.toLp 2 (fun k ↦ u k + |δ| • w k),
                  (0 : ℝ)) : PerturbSpace m)) :=
              (((WithLp.linearEquiv 2 ℝ
                (ParamSpace m × ℝ)).symm.toContinuousLinearEquiv).continuous).comp
                (hemb.prodMk (continuous_const (y := (0 : ℝ))))
            have heq_psi : (fun w : ∀ k : Fin s, BlockSpace m k ↦
                nominalObj hr f₀ f (WithLp.toLp 2 (fun k ↦ u k + |δ| • w k)) x) =
                fun w : ∀ k : Fin s, BlockSpace m k ↦
                  psi hr f₀ f normK (WithLp.toLp 2 (fun k ↦ u k + |δ| • w k)) 0 x :=
              funext fun w ↦ (psi_zero hr f₀ f normK _ x).symm
            rw [heq_psi]
            exact (continuous_psi hr hf₀ hnormK hf_c1).comp
              (hemb'.prodMk (continuous_const (y := x)))
          exact hc)).bddAbove
      refine ⟨M₁, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      have hv_iff := mem_uncertaintySet_iff.1 hv
      let w : ∀ k : Fin s, BlockSpace m k := fun k ↦
        if hδ0 : δ = 0 then 0 else |δ|⁻¹ • (v k - u k)
      have hw_mem : w ∈ {w' : ∀ k : Fin s, BlockSpace m k |
          ∀ k : Fin s, w' k ∈ blockUnitBall normK k} := by
        intro k
        dsimp [w]
        split_ifs with hδ0
        · exact zero_mem_blockUnitBall normK k
        · rw [mem_blockUnitBall_iff, map_smul_eq_mul, Real.norm_of_nonneg
            (inv_nonneg.2 (abs_nonneg δ)), inv_mul_le_iff₀ (abs_pos.2 hδ0), mul_one]
          exact hv_iff k
      have hv_eq : WithLp.toLp 2 (fun k ↦ u k + |δ| • w k) = v := by
        refine (WithLp.equiv 2 (∀ k : Fin s, BlockSpace m k)).injective ?_
        ext k : 1
        change u k + |δ| • w k = v k
        dsimp [w]
        split_ifs with hδ0
        · have hk0 : normK k (v k - u k) = 0 :=
            le_antisymm (by simpa [hδ0] using hv_iff k) (apply_nonneg _ _)
          have hvu : v k = u k := sub_eq_zero.1 (hnormK k (v k - u k) hk0)
          simp [hδ0, hvu]
        · rw [smul_smul, mul_inv_cancel₀ (abs_ne_zero.2 hδ0), one_smul, add_sub_cancel]
      exact hv_eq ▸ hM₁ ⟨w, hw_mem, rfl⟩
    have hnom_ge : f₀ x + (s : ℝ) * c ≤ nominalObj hr f₀ f u x := by
      simp only [nominalObj_def, add_le_add_iff_left]
      have hterm : ∀ k : Fin s, c ≤ blockMaxObj hr f k (u k) x := by
        intro k
        obtain ⟨i₀⟩ := Fin.pos_iff_nonempty.1 (hr k)
        exact (hf_bdd k i₀ (u k) x).trans (le_blockMaxObj hr f k i₀ (u k) x)
      have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
      simpa using hsum
    exact hnom_ge.trans (le_csSup hbdd ⟨u, hmem, rfl⟩)
  have hmin_eq : minimizerSet hr f₀ f X uBar = minimizerSet hr f₀ f X' uBar := by
    ext x
    simp only [mem_minimizerSet_iff, X', mem_inter_iff]
    constructor
    · rintro ⟨hxX, hx_min⟩
      have hx_ball : x ∈ Metric.closedBall 0 R := by
        by_contra hnot
        have h1 := hout_gt x hnot
        have h2 := hrob_lb uBar 0 x
        have hx₀_le : nominalObj hr f₀ f uBar x ≤ nominalObj hr f₀ f uBar x₀ := hx_min hx₀X
        have hB0 : robustInnerObj hr f₀ f normK uBar 0 x₀ ≤ B :=
          hB_gt zBar (Metric.mem_ball_self zero_lt_one)
        have heq_x : robustInnerObj hr f₀ f normK uBar 0 x = nominalObj hr f₀ f uBar x := by
          rw [robustInnerObj_eq_psi hr f₀ f hnormK hf_cont_1, psi_zero]
        have heq_x₀ : robustInnerObj hr f₀ f normK uBar 0 x₀ = nominalObj hr f₀ f uBar x₀ := by
          rw [robustInnerObj_eq_psi hr f₀ f hnormK hf_cont_1, psi_zero]
        dsimp [thresh] at h1
        rw [heq_x] at h2
        rw [heq_x₀] at hB0
        linarith
      exact ⟨⟨hxX, hx_ball⟩, fun y hy ↦ hx_min hy.1⟩
    · rintro ⟨⟨hxX, _⟩, hx_min⟩
      refine ⟨hxX, fun y hyX ↦ ?_⟩
      by_cases hy_ball : y ∈ Metric.closedBall 0 R
      · exact hx_min ⟨hyX, hy_ball⟩
      · have h1 := hout_gt y hy_ball
        have h2 := hrob_lb uBar 0 y
        have hx_le : nominalObj hr f₀ f uBar x ≤ nominalObj hr f₀ f uBar x₀ := hx_min hx₀X'
        have hB0 : robustInnerObj hr f₀ f normK uBar 0 x₀ ≤ B :=
          hB_gt zBar (Metric.mem_ball_self zero_lt_one)
        have heq_y : robustInnerObj hr f₀ f normK uBar 0 y = nominalObj hr f₀ f uBar y := by
          rw [robustInnerObj_eq_psi hr f₀ f hnormK hf_cont_1, psi_zero]
        have heq_x₀ : robustInnerObj hr f₀ f normK uBar 0 x₀ = nominalObj hr f₀ f uBar x₀ := by
          rw [robustInnerObj_eq_psi hr f₀ f hnormK hf_cont_1, psi_zero]
        dsimp [thresh] at h1
        rw [heq_y] at h2
        rw [heq_x₀] at hB0
        have hlt : nominalObj hr f₀ f uBar x < nominalObj hr f₀ f uBar y :=
          calc nominalObj hr f₀ f uBar x ≤ nominalObj hr f₀ f uBar x₀ := hx_le
            _ ≤ B := hB0
            _ < (B - (s : ℝ) * c + 1) + (s : ℝ) * c := by linarith
            _ < f₀ y + (s : ℝ) * c := add_lt_add_left h1 ((s : ℝ) * c)
            _ ≤ nominalObj hr f₀ f uBar y := h2
        exact hlt.le
  obtain ⟨xmin, _, hxmin⟩ := (isCompact_closedBall (0 : DecisionSpace n) R).exists_isMinOn
    (Metric.nonempty_closedBall.2 hR_pos.le) hf₀.continuous.continuousOn
  have hf₀_lb : ∀ x : DecisionSpace n, min (f₀ xmin) thresh ≤ f₀ x := by
    intro x
    by_cases hx : x ∈ Metric.closedBall 0 R
    · exact (min_le_left _ _).trans (hxmin hx)
    · exact (min_le_right _ _).trans (hout_gt x hx).le
  have heqOn : EqOn (minValueFun hr f₀ f X normK) (minValueFun hr f₀ f X' normK)
      (Metric.ball zBar 1) := by
    intro z hz
    simp only [minValueFun_def]
    have hbdd_X : BddBelow ((robustInnerObj hr f₀ f normK z.ofLp.1 z.ofLp.2) '' X) := by
      refine ⟨min (f₀ xmin) thresh + (s : ℝ) * c, ?_⟩
      rintro _ ⟨x, _, rfl⟩
      exact (add_le_add_left (hf₀_lb x) ((s : ℝ) * c)).trans (hrob_lb z.ofLp.1 z.ofLp.2 x)
    refine le_antisymm ?_ ?_
    · refine le_csInf (hX'_ne.image _) ?_
      rintro _ ⟨x, hxX', rfl⟩
      exact csInf_le hbdd_X ⟨x, hxX'.1, rfl⟩
    · refine le_csInf (Set.Nonempty.image _ ⟨x₀, hx₀X⟩) ?_
      rintro _ ⟨x, hxX, rfl⟩
      by_cases hx_ball : x ∈ Metric.closedBall 0 R
      · exact csInf_le (hbdd_X.mono (image_mono inter_subset_left)) ⟨x, ⟨hxX, hx_ball⟩, rfl⟩
      · have h1 := hout_gt x hx_ball
        have h2 := hrob_lb z.ofLp.1 z.ofLp.2 x
        have h3 := hB_gt z hz
        have h4 : sInf ((robustInnerObj hr f₀ f normK z.ofLp.1 z.ofLp.2) '' X') ≤
            robustInnerObj hr f₀ f normK z.ofLp.1 z.ofLp.2 x₀ :=
          csInf_le (hbdd_X.mono (image_mono inter_subset_left)) ⟨x₀, hx₀X', rfl⟩
        dsimp [thresh] at h1
        linarith
  have hlip_X' := isLocallyLipschitzAt_minValueFun hr hf₀ hnormK hf_c1 hX'_ne hX'_comp zBar
  have hlip_X : VariationalAnalysis.IsLocallyLipschitzAt (minValueFun hr f₀ f X normK) zBar := by
    obtain ⟨K, hK, U, hU, hLip⟩ := hlip_X'
    refine ⟨K, hK, U ∩ Metric.ball zBar 1,
      Filter.inter_mem hU (Metric.ball_mem_nhds zBar zero_lt_one), fun a ha b hb ↦ ?_⟩
    rw [heqOn ha.2, heqOn hb.2]
    exact hLip a ha.1 b hb.1
  have hmod_eq : localLipschitzModulus (minValueFun hr f₀ f X normK) zBar =
      localLipschitzModulus (minValueFun hr f₀ f X' normK) zBar := by
    simp only [localLipschitzModulus_def]
    refine Filter.limsup_congr ?_
    have hnhds : Metric.ball zBar 1 ×ˢ Metric.ball zBar 1 ∈ 𝓝 (zBar, zBar) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod (Metric.ball_mem_nhds zBar zero_lt_one)
        (Metric.ball_mem_nhds zBar zero_lt_one)
    filter_upwards [Filter.mem_inf_of_left hnhds] with p hp
    rw [heqOn hp.1, heqOn hp.2]
  have hbound_eq : sensitivityRadiusBound hr f₀ f X normK uBar =
      sensitivityRadiusBound hr f₀ f X' normK uBar := by
    simp only [sensitivityRadiusBound_def, hmin_eq]
  refine ⟨R, hR_pos, hX'_ne, hX'_comp, hmin_eq, heqOn, hlip_X, ?_⟩
  rw [hmod_eq, hbound_eq]
  exact localLipschitzModulus_minValueFun_le hr hf₀ hnormK hf_c1 hX'_ne hX'_comp uBar

end Papers.arxiv_2208_09725
