module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karsten Kruse, Christian Seifert, "A note
   on the Lumer--Phillips theorem for bi-continuous semigroups", arXiv:2206.00887,
   https://arxiv.org/abs/2206.00887, DOI: https://doi.org/10.4171/ZAA/1709. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.BoundedContinuousSaks
public import PaperLib.Analysis.LocallyConvex.DualSaks
public import PaperLib.Analysis.LocallyConvex.OperatorMeasureSaks
public import Papers.arxiv_2206_00887.BiAdmissibleSaks

/-!
# Section 3 (Examples of Saks Spaces): Remarks 3.13, 3.19, and 3.24 + Erratum 3

This module formalizes the six canonical families of Saks spaces in Remarks 3.13, 3.19, and 3.24
of Karsten Kruse and Christian Seifert, *A note on the Lumer--Phillips theorem for bi-continuous
semigroups* (`arXiv:2206.00887v1`, `lumer_phillips-rev01.tex`, lines
680–772, 915–945, 1050–1072), using only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source correspondence (`arXiv:2206.00887v1`)

* Remark 3.13 (`rem:complete_saks`), parts (a)–(e) and sharp compact-metric repair of (f):
  `remark3_13_a_complete_saks`, `remark3_13_a_locallyCompact_c0`, `remark3_13_a_nat_mackey`,
  `remark3_13_b_weakStar`, `remark3_13_c_dualMackey`, `remark3_13_c_schur`,
  `remark3_13_d_sot`, `remark3_13_e_sotStar`, `remark3_13_f_compactMetric_repair`
* **Erratum 3** (`rem:complete_saks` (f), `rem:semi_reflexive_saks` (f), `rem:C_sequential_Saks`
  (f)): `ellOneWeakSaks`, `erratum3_radonMeasure_nat_counterexample` — on the non-compact Polish
  space `Ω = ℕ`, `(M_t(ℕ), ‖·‖_TV, σ(M_t(ℕ), C_b(ℕ))) = (ℓ¹, ‖·‖₁, σ(ℓ¹, ℓ^∞))` does NOT have a
  weakly compact closed unit ball, is NOT complete as a Saks space, and is NOT semi-reflexive.
  The sharp repair for compact metric `K` is `radonMeasureSaks K`.
* Remark 3.19 (`rem:semi_reflexive_saks`), parts (a)–(e) and sharp compact-metric repair of (f):
  `remark3_19_a_discrete`, `remark3_19_b_weakStar`, `remark3_19_c_dualMackey`,
  `remark3_19_d_sot`, `remark3_19_e_sotStar`, `remark3_19_f_compactMetric_repair`
* Remark 3.24 (`rem:C_sequential_Saks`), parts (a)–(e) and sharp compact-metric repair of (f):
  `remark3_24_a_hemicompact`, `remark3_24_a_polish`, `remark3_24_b_weakStar`,
  `remark3_24_c_dualMackey`, `remark3_24_d_sot`, `remark3_24_e_sotStar`,
  `remark3_24_f_compactMetric_repair`
-/

public section

namespace Papers.arxiv_2206_00887

open Filter Topology Set LocallyConvex
open scoped BoundedContinuousFunction ENNReal NNReal Pointwise Uniformity ZeroAtInfty

universe u v w

/-! ### 1. Canonical Identification `C_b(ℕ) ≃ₗᵢ (ℓ¹)'` and Mackey Topology `β₀ = μ(ℓ^∞, ℓ¹)` -/

section NatMackey

variable (𝕜 : Type u) [RCLike 𝕜]

private noncomputable def lpOneSingle (n : ℕ) : lp (fun _ : ℕ ↦ 𝕜) 1 :=
  lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n (1 : 𝕜)

private lemma lpOneSingle_apply (n k : ℕ) :
    lpOneSingle 𝕜 n k = if k = n then 1 else 0 := by
  change (lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n (1 : 𝕜)) k = _
  rw [lp.coeFn_single]
  by_cases hkn : k = n
  · subst hkn; simp [Pi.single_eq_same]
  · simp [hkn]

private lemma lpOneSingle_norm (n : ℕ) : ‖lpOneSingle 𝕜 n‖ = 1 := by
  change ‖lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n (1 : 𝕜)‖ = 1
  rw [lp.norm_single (by norm_num), norm_one]

private lemma lpOne_norm_eq_tsum (a : lp (fun _ : ℕ ↦ 𝕜) 1) :
    ‖a‖ = ∑' n : ℕ, ‖a n‖ := by
  have h := lp.norm_eq_tsum_rpow (p := (1 : ℝ≥0∞)) (by norm_num) a
  simpa using h

private lemma lpOne_summable_norm (a : lp (fun _ : ℕ ↦ 𝕜) 1) :
    Summable (fun n : ℕ ↦ ‖a n‖) := by
  have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).mp (lp.memℓp a)
  simpa using h

private lemma lpOne_summable_mul (f : ℕ →ᵇ 𝕜) (a : lp (fun _ : ℕ ↦ 𝕜) 1) :
    Summable (fun n : ℕ ↦ a n * f n) := by
  refine Summable.of_norm ?_
  have hdom : Summable (fun n : ℕ ↦ ‖a n‖ * ‖f‖) :=
    (lpOne_summable_norm 𝕜 a).mul_right ‖f‖
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdom
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm n) (norm_nonneg _)

private lemma lpOne_partialSum_apply (a : lp (fun _ : ℕ ↦ 𝕜) 1) (N k : ℕ) :
    (∑ n ∈ Finset.range N, a n • lpOneSingle 𝕜 n) k =
      if k < N then a k else 0 := by
  have hsum (m : ℕ) :
      (∑ n ∈ Finset.range m, a n • lpOneSingle 𝕜 n) k =
        ∑ n ∈ Finset.range m, (a n • lpOneSingle 𝕜 n) k := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, lp.coeFn_add, Pi.add_apply, ih]
  rw [hsum N]
  have hterm (n : ℕ) :
      (a n • lpOneSingle 𝕜 n) k = if n = k then a k else 0 := by
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lpOneSingle_apply]
    by_cases hnk : n = k
    · subst hnk; simp
    · simp [Ne.symm hnk, hnk]
  simp_rw [hterm]
  simp [Finset.mem_range]

private lemma lpOne_tendsto_partialSum (a : lp (fun _ : ℕ ↦ 𝕜) 1) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, a n • lpOneSingle 𝕜 n)
      atTop (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsumm := lpOne_summable_norm 𝕜 a
  have htail : Tendsto (fun N : ℕ ↦ (∑' n : ℕ, ‖a n‖) - ∑ n ∈ Finset.range N, ‖a n‖)
      atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := ∑' n : ℕ, ‖a n‖)).sub hsumm.hasSum.tendsto_sum_nat
    rwa [sub_self] at h
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htail ε hε
  refine eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩
  rw [dist_eq_norm, lpOne_norm_eq_tsum]
  have hcoord (k : ℕ) :
      ‖((∑ n ∈ Finset.range N, a n • lpOneSingle 𝕜 n) - a) k‖ =
        if k < N then 0 else ‖a k‖ := by
    rw [lp.coeFn_sub, Pi.sub_apply, lpOne_partialSum_apply]
    split_ifs <;> simp
  simp_rw [hcoord]
  have htsum_eq : (∑' k : ℕ, if k < N then (0 : ℝ) else ‖a k‖) =
      (∑' k : ℕ, ‖a k‖) - ∑ k ∈ Finset.range N, ‖a k‖ := by
    have hsplit := hsumm.sum_add_tsum_nat_add N
    have hshift : (∑' k : ℕ, if k < N then (0 : ℝ) else ‖a k‖) =
        ∑' k : ℕ, ‖a (k + N)‖ := by
      rw [← (hsumm.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
        (fun k ↦ by split_ifs <;> simp [norm_nonneg])).sum_add_tsum_nat_add N]
      have hfin : ∑ k ∈ Finset.range N, (if k < N then (0 : ℝ) else ‖a k‖) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by simp [Finset.mem_range.mp hk]
      rw [hfin, zero_add]
      exact tsum_congr fun k ↦ by simp [show ¬(k + N < N) by omega]
    rw [hshift]
    linarith
  rw [htsum_eq]
  have hlt := hN₀ N hN
  rw [Real.dist_eq, sub_zero] at hlt
  exact (le_abs_self _).trans_lt hlt

/-- The canonical linear isometry equivalence `C_b(ℕ, 𝕜) ≃ₗᵢ[𝕜] (ℓ¹(ℕ, 𝕜))'` sending `f` to
`a ↦ ∑' n, a n * f n`. -/
noncomputable def boundedContinuousNatEquivDualLpOne :
    (ℕ →ᵇ 𝕜) ≃ₗᵢ[𝕜] StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) := by
  have hΦ_bound (f : ℕ →ᵇ 𝕜) (a : lp (fun _ : ℕ ↦ 𝕜) 1) :
      ‖∑' n : ℕ, a n * f n‖ ≤ ‖f‖ * ‖a‖ := by
    calc ‖∑' n : ℕ, a n * f n‖
        ≤ ∑' n : ℕ, ‖a n * f n‖ := norm_tsum_le_tsum_norm (lpOne_summable_mul 𝕜 f a).norm
      _ ≤ ∑' n : ℕ, ‖f‖ * ‖a n‖ := by
          refine Summable.tsum_le_tsum (fun n ↦ ?_) (lpOne_summable_mul 𝕜 f a).norm
            ((lpOne_summable_norm 𝕜 a).mul_left ‖f‖)
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm n) (norm_nonneg _)
      _ = ‖f‖ * ∑' n : ℕ, ‖a n‖ := tsum_mul_left
      _ = ‖f‖ * ‖a‖ := by rw [lpOne_norm_eq_tsum]
  let Φ (f : ℕ →ᵇ 𝕜) : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) :=
    LinearMap.mkContinuous
      { toFun := fun a ↦ ∑' n : ℕ, a n * f n
        map_add' := fun a b ↦ by
          have h1 := lpOne_summable_mul 𝕜 f a
          have h2 := lpOne_summable_mul 𝕜 f b
          simpa [lp.coeFn_add, Pi.add_apply, add_mul] using h1.tsum_add h2
        map_smul' := fun c a ↦ by
          change ∑' n : ℕ, (c * a n) * f n = c * ∑' n : ℕ, a n * f n
          simp_rw [mul_assoc]
          exact tsum_mul_left }
      ‖f‖ (hΦ_bound f)
  let Φ_lin : (ℕ →ᵇ 𝕜) →ₗ[𝕜] StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) :=
    { toFun := Φ
      map_add' := fun f g ↦ by
        ext a
        change (∑' n, a n * (f n + g n)) = (∑' n, a n * f n) + ∑' n, a n * g n
        simpa [mul_add] using (lpOne_summable_mul 𝕜 f a).tsum_add (lpOne_summable_mul 𝕜 g a)
      map_smul' := fun c f ↦ by
        ext a
        change (∑' n, a n * (c * f n)) = c * ∑' n, a n * f n
        have h : (fun n : ℕ ↦ a n * (c * f n)) = fun n ↦ c * (a n * f n) :=
          funext fun n ↦ by ring
        rw [h, tsum_mul_left] }
  have heval (f : ℕ →ᵇ 𝕜) (n : ℕ) :
      Φ_lin f (lpOneSingle 𝕜 n) = f n := by
    change ∑' k : ℕ, lpOneSingle 𝕜 n k * f k = f n
    have hterm : (fun k : ℕ ↦ lpOneSingle 𝕜 n k * f k) =
        fun k ↦ if k = n then f n else 0 := by
      ext k
      rw [lpOneSingle_apply]
      by_cases hkn : k = n <;> simp [hkn]
    rw [hterm, tsum_ite_eq]
  have hnorm_eq (f : ℕ →ᵇ 𝕜) : ‖Φ_lin f‖ = ‖f‖ := by
    refine le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg f) (hΦ_bound f)) ?_
    refine (BoundedContinuousFunction.norm_le (norm_nonneg (Φ_lin f))).mpr fun n ↦ ?_
    have hbd := (Φ_lin f).le_opNorm (lpOneSingle 𝕜 n)
    rw [heval f n, lpOneSingle_norm, mul_one] at hbd
    exact hbd
  have hsurj : Function.Surjective Φ_lin := fun φ ↦ by
    let f : ℕ →ᵇ 𝕜 := BoundedContinuousFunction.mkOfBound
      ⟨fun n ↦ φ (lpOneSingle 𝕜 n), continuous_of_discreteTopology⟩ (2 * ‖φ‖)
      fun n m ↦ by
        change dist (φ (lpOneSingle 𝕜 n)) (φ (lpOneSingle 𝕜 m)) ≤ 2 * ‖φ‖
        rw [dist_eq_norm, ← map_sub]
        calc ‖φ (lpOneSingle 𝕜 n - lpOneSingle 𝕜 m)‖
            ≤ ‖φ‖ * ‖lpOneSingle 𝕜 n - lpOneSingle 𝕜 m‖ := φ.le_opNorm _
          _ ≤ ‖φ‖ * (‖lpOneSingle 𝕜 n‖ + ‖lpOneSingle 𝕜 m‖) :=
              mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg φ)
          _ = 2 * ‖φ‖ := by rw [lpOneSingle_norm, lpOneSingle_norm]; ring
    refine ⟨f, ?_⟩
    ext a
    have h1 := ((Φ_lin f).continuous.tendsto a).comp (lpOne_tendsto_partialSum 𝕜 a)
    have h2 := (φ.continuous.tendsto a).comp (lpOne_tendsto_partialSum 𝕜 a)
    have hcongr (N : ℕ) :
        Φ_lin f (∑ n ∈ Finset.range N, a n • lpOneSingle 𝕜 n) =
          φ (∑ n ∈ Finset.range N, a n • lpOneSingle 𝕜 n) := by
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl fun n _ ↦ congrArg (a n • ·) ?_
      rw [heval f n]
      rfl
    exact tendsto_nhds_unique h1 (h2.congr fun N ↦ (hcongr N).symm)
  exact LinearIsometryEquiv.ofSurjective { Φ_lin with norm_map' := hnorm_eq } hsurj

@[simp]
theorem boundedContinuousNatEquivDualLpOne_apply (f : ℕ →ᵇ 𝕜) (a : lp (fun _ : ℕ ↦ 𝕜) 1) :
    boundedContinuousNatEquivDualLpOne 𝕜 f a = ∑' n : ℕ, a n * f n := by
  rfl

/-- On `ℕ` (discrete, Polish, hemicompact), the strict/mixed topology `β₀ = γ(‖·‖_∞, τ_co)` on
`C_b(ℕ) = ℓ^∞` coincides with the dual Mackey topology `μ(ℓ^∞, ℓ¹)` pulled back along
`boundedContinuousNatEquivDualLpOne`. -/
theorem boundedContinuousSaks_nat_mixedTopology_eq_mackey :
    (boundedContinuousSaks 𝕜 ℕ).mixedTopology =
      TopologicalSpace.induced (boundedContinuousNatEquivDualLpOne 𝕜)
        (topDualPairing 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)).mackeyTopology := by
  let e := boundedContinuousNatEquivDualLpOne 𝕜
  let X₁ := lp (fun _ : ℕ ↦ 𝕜) 1
  have hle_coarse :
      TopologicalSpace.induced e (dualMackeySaks 𝕜 X₁).coarseTopology ≤
        (boundedContinuousSaks 𝕜 ℕ).coarseTopology := by
    rw [dualMackeySaks_coarseTopology]
    have hweak_le : (topDualPairing 𝕜 X₁).mackeyTopology ≤ (weakStarSaks 𝕜 X₁).coarseTopology := by
      rw [weakStarSaks_coarseTopology]
      have hind_eq : TopologicalSpace.induced
          (StrongDual.toWeakDual : StrongDual 𝕜 X₁ → WeakDual 𝕜 X₁) inferInstance =
          WeakBilin.instTopologicalSpace (topDualPairing 𝕜 X₁) :=
        (show TopologicalSpace.induced (StrongDual.toWeakDual : StrongDual 𝕜 X₁ → WeakDual 𝕜 X₁)
            inferInstance =
          TopologicalSpace.induced id (WeakBilin.instTopologicalSpace (topDualPairing 𝕜 X₁)) from
            rfl).trans induced_id
      rw [hind_eq]
      exact (topDualPairing 𝕜 X₁).mackeyTopology_le_weakBilin
    refine (induced_mono hweak_le).trans ?_
    rw [boundedContinuousSaks_coarseTopology, compactOpenTopology_eq_induced_compactOpen]
    refine (@continuous_id_iff_le (ℕ →ᵇ 𝕜)
      (TopologicalSpace.induced e (weakStarSaks 𝕜 X₁).coarseTopology) _).mp ?_
    rw [continuous_induced_rng]
    let t_w : TopologicalSpace (ℕ →ᵇ 𝕜) :=
      TopologicalSpace.induced e (weakStarSaks 𝕜 X₁).coarseTopology
    let _ : TopologicalSpace (ℕ →ᵇ 𝕜) := t_w
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    rw [continuous_iff_continuousAt]
    rintro ⟨f, n⟩
    have hpt : @Continuous (ℕ →ᵇ 𝕜) 𝕜 t_w _ (fun g : ℕ →ᵇ 𝕜 ↦ g n) := by
      have h1 : @Continuous (StrongDual 𝕜 X₁) 𝕜 (weakStarSaks 𝕜 X₁).coarseTopology _
          (fun φ : StrongDual 𝕜 X₁ ↦ φ (lpOneSingle 𝕜 n)) := by
        rw [weakStarSaks_coarseTopology]
        exact @Continuous.comp (StrongDual 𝕜 X₁) (WeakDual 𝕜 X₁) 𝕜
          (TopologicalSpace.induced StrongDual.toWeakDual inferInstance) _ _ _ _
          (WeakDual.eval_continuous (lpOneSingle 𝕜 n))
          (@continuous_induced_dom _ _ StrongDual.toWeakDual _)
      have h2 : @Continuous (ℕ →ᵇ 𝕜) 𝕜 t_w _ (fun g : ℕ →ᵇ 𝕜 ↦ e g (lpOneSingle 𝕜 n)) :=
        @Continuous.comp (ℕ →ᵇ 𝕜) (StrongDual 𝕜 X₁) 𝕜 t_w
          (weakStarSaks 𝕜 X₁).coarseTopology _ _ _ h1
          (@continuous_induced_dom _ _ e (weakStarSaks 𝕜 X₁).coarseTopology)
      refine h2.congr fun g ↦ ?_
      change ∑' k : ℕ, lpOneSingle 𝕜 n k * g k = g n
      have hterm : (fun k : ℕ ↦ lpOneSingle 𝕜 n k * g k) =
          fun k ↦ if k = n then g n else 0 := by
        ext k
        rw [lpOneSingle_apply]
        by_cases hkn : k = n <;> simp [hkn]
      rw [hterm, tsum_ite_eq]
    have hopen : {p : (ℕ →ᵇ 𝕜) × ℕ | p.2 = n} ∈ 𝓝 (f, n) := by
      have : {p : (ℕ →ᵇ 𝕜) × ℕ | p.2 = n} = Set.univ ×ˢ {n} := by ext ⟨g, m⟩; simp
      rw [this, nhds_prod_eq]
      exact Filter.prod_mem_prod Filter.univ_mem ((isOpen_discrete _).mem_nhds rfl)
    refine ContinuousAt.congr (f := fun p : (ℕ →ᵇ 𝕜) × ℕ ↦ p.1 n)
      (hpt.continuousAt.comp continuous_fst.continuousAt) ?_
    filter_upwards [hopen] with ⟨g, m⟩ hm
    exact congrArg g hm.symm
  have hball_eq (r : ℝ) :
      TopologicalSpace.induced (Subtype.val : Metric.closedBall (0 : ℕ →ᵇ 𝕜) r → (ℕ →ᵇ 𝕜))
        (TopologicalSpace.induced e (dualMackeySaks 𝕜 X₁).coarseTopology) =
      TopologicalSpace.induced (Subtype.val : Metric.closedBall (0 : ℕ →ᵇ 𝕜) r → (ℕ →ᵇ 𝕜))
        (boundedContinuousSaks 𝕜 ℕ).coarseTopology := by
    by_cases hr : r ≤ 0
    · by_cases hr0 : r < 0
      · have hemp : IsEmpty (Metric.closedBall (0 : ℕ →ᵇ 𝕜) r) := by
          refine ⟨fun ⟨x, hx⟩ ↦ ?_⟩
          rw [Metric.mem_closedBall, dist_zero_right] at hx
          linarith [norm_nonneg x]
        exact Subsingleton.elim _ _
      · have hr_eq : r = 0 := le_antisymm hr (not_lt.mp hr0)
        have hsub : Subsingleton (Metric.closedBall (0 : ℕ →ᵇ 𝕜) r) := by
          refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext ?_⟩
          dsimp only
          rw [hr_eq, Metric.mem_closedBall, dist_zero_right] at hx hy
          rw [norm_eq_zero.mp (le_antisymm hx (norm_nonneg x)),
            norm_eq_zero.mp (le_antisymm hy (norm_nonneg y))]
        exact Subsingleton.elim _ _
    · push Not at hr
      let t₁ : TopologicalSpace (Metric.closedBall (0 : ℕ →ᵇ 𝕜) r) :=
        TopologicalSpace.induced Subtype.val
          (TopologicalSpace.induced e (dualMackeySaks 𝕜 X₁).coarseTopology)
      let t₂ : TopologicalSpace (Metric.closedBall (0 : ℕ →ᵇ 𝕜) r) :=
        TopologicalSpace.induced Subtype.val (boundedContinuousSaks 𝕜 ℕ).coarseTopology
      have hcont : @Continuous (Metric.closedBall (0 : ℕ →ᵇ 𝕜) r)
          (Metric.closedBall (0 : ℕ →ᵇ 𝕜) r) t₁ t₂ id :=
        (@continuous_id_iff_le _ t₁ t₂).mpr (induced_mono hle_coarse)
      have hcpt : @CompactSpace (Metric.closedBall (0 : ℕ →ᵇ 𝕜) r) t₁ := by
        let _ : TopologicalSpace (Metric.closedBall (0 : ℕ →ᵇ 𝕜) r) := t₁
        rw [← isCompact_univ_iff]
        have hB_im : e '' Metric.closedBall (0 : ℕ →ᵇ 𝕜) r =
            (r : ℝ) • Metric.closedBall (0 : StrongDual 𝕜 X₁) 1 := by
          ext φ
          constructor
          · rintro ⟨f, hf, rfl⟩
            refine ⟨r⁻¹ • e f, ?_, by dsimp only; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]⟩
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hr), e.norm_map]
            rw [Metric.mem_closedBall, dist_zero_right] at hf
            exact (inv_mul_le_iff₀ hr).mpr (by simpa [mul_one] using hf)
          · rintro ⟨ψ, hψ, rfl⟩
            refine ⟨e.symm (r • ψ), ?_, by simp⟩
            rw [Metric.mem_closedBall, dist_zero_right, e.symm.norm_map, norm_smul,
              Real.norm_eq_abs, abs_of_pos hr]
            rw [Metric.mem_closedBall, dist_zero_right] at hψ
            simpa using mul_le_mul_of_nonneg_left hψ hr.le
        have hcpt_mackey : @IsCompact (StrongDual 𝕜 X₁) (dualMackeySaks 𝕜 X₁).coarseTopology
            (e '' Metric.closedBall (0 : ℕ →ᵇ 𝕜) r) := by
          rw [hB_im]
          let _ : TopologicalSpace (StrongDual 𝕜 X₁) := (dualMackeySaks 𝕜 X₁).coarseTopology
          let _ : ContinuousSMul ℝ (StrongDual 𝕜 X₁) :=
            (dualMackeySaks 𝕜 X₁).isHausdorffLCS_coarse.toReal.toContinuousSMul
          exact (isCompact_closedBall_dualMackeySaks_lp_one 𝕜).smul r
        have hind : @IsInducing _ _ t₁ (dualMackeySaks 𝕜 X₁).coarseTopology
            (fun x : Metric.closedBall (0 : ℕ →ᵇ 𝕜) r ↦ e x.1) := by
          refine @IsInducing.mk _ _ t₁ (dualMackeySaks 𝕜 X₁).coarseTopology _ ?_
          change TopologicalSpace.induced Subtype.val
            (TopologicalSpace.induced e (dualMackeySaks 𝕜 X₁).coarseTopology) = _
          rw [induced_compose]
          rfl
        let _ : TopologicalSpace (StrongDual 𝕜 X₁) := (dualMackeySaks 𝕜 X₁).coarseTopology
        rw [hind.isCompact_iff]
        have hrange : (fun x : Metric.closedBall (0 : ℕ →ᵇ 𝕜) r ↦ e x.1) '' Set.univ =
            e '' Metric.closedBall (0 : ℕ →ᵇ 𝕜) r := by
          ext φ
          simp only [Set.mem_image, Set.mem_univ, true_and, Subtype.exists, exists_prop]
        rw [hrange]
        exact hcpt_mackey
      have ht2 : @T2Space (Metric.closedBall (0 : ℕ →ᵇ 𝕜) r) t₂ := by
        let _ : TopologicalSpace (ℕ →ᵇ 𝕜) := (boundedContinuousSaks 𝕜 ℕ).coarseTopology
        let _ : T2Space (ℕ →ᵇ 𝕜) := (boundedContinuousSaks 𝕜 ℕ).isHausdorffLCS_coarse.toT2Space
        exact inferInstance
      refine le_antisymm (induced_mono hle_coarse) fun U hU ↦ ?_
      have hU' : @IsClosed _ t₁ Uᶜ := (@isClosed_compl_iff _ t₁ U).mpr hU
      have hc : @IsCompact _ t₁ Uᶜ := @IsClosed.isCompact _ t₁ Uᶜ hcpt hU'
      have hc2 : @IsCompact _ t₂ Uᶜ := by
        simpa [Set.image_id] using @IsCompact.image _ _ t₁ t₂ _ id hc hcont
      exact (@isClosed_compl_iff _ t₂ U).mp (@IsCompact.isClosed _ t₂ ht2 _ hc2)
  rw [← dualMackeySaks_coarseTopology 𝕜 X₁]
  refine le_antisymm ?_ ?_
  · refine (boundedContinuousSaks 𝕜 ℕ).mixedTopology_le_of_eq_on_bounded
      (by
        let _ : TopologicalSpace (ℕ →ᵇ 𝕜) :=
          TopologicalSpace.induced e (dualMackeySaks 𝕜 X₁).coarseTopology
        let _ : TopologicalSpace (StrongDual 𝕜 X₁) := (dualMackeySaks 𝕜 X₁).coarseTopology
        let _ : IsTopologicalAddGroup (StrongDual 𝕜 X₁) :=
          (dualMackeySaks 𝕜 X₁).isHausdorffLCS_coarse.toIsTopologicalAddGroup
        exact IsInducing.isTopologicalAddGroup (f := e.toAddMonoidHom) ⟨rfl⟩)
      fun B hB ↦ ?_
    obtain ⟨r, hr⟩ := hB.subset_closedBall (0 : ℕ →ᵇ 𝕜)
    have hinj : (Subtype.val : B → (ℕ →ᵇ 𝕜)) =
        (Subtype.val : Metric.closedBall (0 : ℕ →ᵇ 𝕜) r → (ℕ →ᵇ 𝕜)) ∘
          (fun x : B ↦ ⟨x.1, hr x.2⟩) := rfl
    rw [hinj, ← induced_compose, ← induced_compose, hball_eq r]
  · have hdm := mixedTopology_dualMackeySaks_eq_coarse 𝕜 X₁
    have hle_symm : (dualMackeySaks 𝕜 X₁).mixedTopology ≤
        TopologicalSpace.induced e.symm (boundedContinuousSaks 𝕜 ℕ).mixedTopology := by
      refine (dualMackeySaks 𝕜 X₁).mixedTopology_le_of_eq_on_bounded
        (by
          let _ : TopologicalSpace (StrongDual 𝕜 X₁) :=
            TopologicalSpace.induced e.symm (boundedContinuousSaks 𝕜 ℕ).mixedTopology
          let _ : TopologicalSpace (ℕ →ᵇ 𝕜) := (boundedContinuousSaks 𝕜 ℕ).mixedTopology
          let _ : IsTopologicalAddGroup (ℕ →ᵇ 𝕜) :=
            (boundedContinuousSaks 𝕜 ℕ).isHausdorffLCS_mixed.toIsTopologicalAddGroup
          exact IsInducing.isTopologicalAddGroup (f := e.symm.toAddMonoidHom) ⟨rfl⟩)
        fun B hB ↦ ?_
      obtain ⟨r, hr⟩ := hB.subset_closedBall (0 : StrongDual 𝕜 X₁)
      have hB_im : Bornology.IsBounded (e.symm '' B) := by
        refine Bornology.IsBounded.subset (Metric.isBounded_closedBall (x := (0 : ℕ →ᵇ 𝕜)) (r := r))
          ?_
        rintro _ ⟨φ, hφ, rfl⟩
        have hφr := hr hφ
        rw [Metric.mem_closedBall, dist_zero_right] at hφr ⊢
        simpa [e.symm.norm_map] using hφr
      have h1 := (boundedContinuousSaks 𝕜 ℕ).induced_mixedTopology_eq_coarse_of_isBounded hB_im
      have hcomp : (e.symm ∘ Subtype.val : B → (ℕ →ᵇ 𝕜)) =
          (Subtype.val : (e.symm '' B) → (ℕ →ᵇ 𝕜)) ∘
            (fun x : B ↦ ⟨e.symm x.1, mem_image_of_mem _ x.2⟩) := rfl
      rw [induced_compose, hcomp, ← induced_compose, h1]
      have hinj_im : (Subtype.val : (e.symm '' B) → (ℕ →ᵇ 𝕜)) =
          (Subtype.val : Metric.closedBall (0 : ℕ →ᵇ 𝕜) r → (ℕ →ᵇ 𝕜)) ∘
            (fun x : e.symm '' B ↦ ⟨x.1, by
              rcases x.2 with ⟨φ, hφ, hx⟩
              rw [← hx, Metric.mem_closedBall, dist_zero_right, e.symm.norm_map]
              simpa [Metric.mem_closedBall, dist_zero_right] using hr hφ⟩) := rfl
      rw [hinj_im, ← induced_compose, ← hball_eq r, induced_compose, induced_compose,
        induced_compose]
      have hid : (fun x : B ↦ e (e.symm x.1)) = Subtype.val :=
        funext fun x ↦ e.apply_symm_apply x.1
      exact congrArg (fun f ↦ TopologicalSpace.induced f (dualMackeySaks 𝕜 X₁).coarseTopology) hid
    rw [hdm] at hle_symm
    have hpull := induced_mono (g := (e : (ℕ →ᵇ 𝕜) → StrongDual 𝕜 X₁)) hle_symm
    rw [induced_compose] at hpull
    have hid : (e.symm ∘ e : (ℕ →ᵇ 𝕜) → (ℕ →ᵇ 𝕜)) = id := funext fun x ↦ e.symm_apply_apply x
    rw [hid, @induced_id _ (boundedContinuousSaks 𝕜 ℕ).mixedTopology] at hpull
    exact hpull

/-- The dual space `(C_b(ℕ), β₀)'` is canonically linearly isomorphic to `ℓ¹(ℕ, 𝕜)`, via
`a ↦ (f ↦ ∑' n, a n * f n)` (Remark 3.13(a) & Example 3.16). -/
noncomputable def boundedContinuousSaksNatMixedDualEquiv :
    lp (fun _ : ℕ ↦ 𝕜) 1 ≃ₗ[𝕜] StrongDual 𝕜 (boundedContinuousSaks 𝕜 ℕ).Mixed := by
  let e := boundedContinuousNatEquivDualLpOne 𝕜
  let X₁ := lp (fun _ : ℕ ↦ 𝕜) 1
  have hsep : ∀ a : X₁, (∀ φ : StrongDual 𝕜 X₁, topDualPairing 𝕜 X₁ φ a = 0) → a = 0 := by
    intro a ha
    refine lp.ext (funext fun n ↦ ?_)
    let fn : ℕ →ᵇ 𝕜 := BoundedContinuousFunction.mkOfBound
      ⟨fun k ↦ if k = n then (1 : 𝕜) else 0, continuous_of_discreteTopology⟩ 1
      fun k m ↦ by
        change dist (if k = n then (1 : 𝕜) else 0) (if m = n then (1 : 𝕜) else 0) ≤ 1
        rw [dist_eq_norm]
        by_cases hk : k = n <;> by_cases hm : m = n <;> simp [hk, hm]
    have h0 := ha (e fn)
    change ∑' k : ℕ, a k * (if k = n then (1 : 𝕜) else 0) = 0 at h0
    have hterm : (fun k : ℕ ↦ a k * (if k = n then (1 : 𝕜) else 0)) =
        fun k ↦ if k = n then a n else 0 := by
      ext k; by_cases hkn : k = n <;> simp [hkn]
    rw [hterm, tsum_ite_eq] at h0
    exact h0
  let mEquiv := (topDualPairing 𝕜 X₁).mackeyDualEquiv hsep
  let homeo : (boundedContinuousSaks 𝕜 ℕ).Mixed ≃L[𝕜] MackeySpace (topDualPairing 𝕜 X₁) :=
    { toLinearEquiv :=
        (toWithLinTop 𝕜 (boundedContinuousSaks 𝕜 ℕ).mixedTopology).symm.trans e.toLinearEquiv
      continuous_toFun := by
        change @Continuous (ℕ →ᵇ 𝕜) (StrongDual 𝕜 X₁) (boundedContinuousSaks 𝕜 ℕ).mixedTopology
          (topDualPairing 𝕜 X₁).mackeyTopology e
        rw [boundedContinuousSaks_nat_mixedTopology_eq_mackey 𝕜]
        exact @continuous_induced_dom _ _ e (topDualPairing 𝕜 X₁).mackeyTopology
      continuous_invFun := by
        change @Continuous (StrongDual 𝕜 X₁) (ℕ →ᵇ 𝕜) (topDualPairing 𝕜 X₁).mackeyTopology
          (boundedContinuousSaks 𝕜 ℕ).mixedTopology e.symm
        rw [boundedContinuousSaks_nat_mixedTopology_eq_mackey 𝕜, continuous_induced_rng]
        have heq : (e ∘ e.symm : StrongDual 𝕜 X₁ → StrongDual 𝕜 X₁) = id :=
          funext fun φ ↦ e.apply_symm_apply φ
        rw [heq]
        exact @continuous_id _ (topDualPairing 𝕜 X₁).mackeyTopology }
  exact mEquiv.trans
    { toFun := fun ψ ↦ ψ.comp homeo.toContinuousLinearMap
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl
      invFun := fun ψ ↦ ψ.comp homeo.symm.toContinuousLinearMap
      left_inv := fun ψ ↦ by ext x; simp
      right_inv := fun ψ ↦ by ext x; simp }

@[simp]
theorem boundedContinuousSaksNatMixedDualEquiv_apply (a : lp (fun _ : ℕ ↦ 𝕜) 1)
    (f : (boundedContinuousSaks 𝕜 ℕ).Mixed) :
    boundedContinuousSaksNatMixedDualEquiv 𝕜 a f =
      ∑' n : ℕ, a n * ((toWithLinTop 𝕜 (boundedContinuousSaks 𝕜 ℕ).mixedTopology).symm f) n := by
  dsimp [boundedContinuousSaksNatMixedDualEquiv]
  rfl

end NatMackey

/-! ### 2. Remark 3.13 (`rem:complete_saks`): Complete Saks Spaces -/

section Remark3_13

/-- **Remark 3.13 (a)** (`rem:complete_saks`): for a Hausdorff `k_ℝ`-space `Ω`,
`(C_b(Ω), ‖·‖_∞, τ_co)` is a complete Saks space with `γ = γ_s = β₀`. -/
theorem remark3_13_a_complete_saks (𝕜 : Type u) [RCLike 𝕜] (Ω : Type v) [TopologicalSpace Ω]
    [IsKRSpace Ω] :
    IsCompleteSaks (boundedContinuousSaks 𝕜 Ω) ∧
      (boundedContinuousSaks 𝕜 Ω).submixedTopology = (boundedContinuousSaks 𝕜 Ω).mixedTopology ∧
      strictTopology 𝕜 Ω = (boundedContinuousSaks 𝕜 Ω).mixedTopology :=
  ⟨(isCompleteSaks_iff _).mpr (completeSpace_boundedContinuousSaks_mixed 𝕜 Ω),
    submixedTopology_eq_mixedTopology_boundedContinuousSaks 𝕜 Ω,
    strictTopology_eq_mixedTopology_boundedContinuousSaks 𝕜 Ω⟩

/-- **Remark 3.13 (a)** (`rem:complete_saks`, locally compact case): when `Ω` is locally compact
Hausdorff, `β₀` is generated by the seminorms `|·|_ν` with `ν ∈ C₀(Ω, ℝ)` non-negative. -/
theorem remark3_13_a_locallyCompact_c0 (𝕜 : Type u) [RCLike 𝕜] (Ω : Type v) [TopologicalSpace Ω]
    [LocallyCompactSpace Ω] [T2Space Ω] :
    IsSeminormSystem 𝕜 (strictTopology 𝕜 Ω)
      {q : Seminorm 𝕜 (Ω →ᵇ 𝕜) |
        ∃ ν : C₀(Ω, ℝ), ∃ hν : ∀ x : Ω, 0 ≤ ν x,
          strictSeminorm 𝕜 (isVanishingWeight_of_zeroAtInfty hν) = q} :=
  isSeminormSystem_c0_strictTopology 𝕜 Ω

/-- **Remark 3.13 (a)** (`rem:complete_saks`, `Ω = ℕ` Mackey identification): on the Polish,
hemicompact discrete space `ℕ`, `γ(‖·‖_∞, τ_co) = β₀ = μ(ℓ^∞, ℓ¹)`. -/
theorem remark3_13_a_nat_mackey (𝕜 : Type u) [RCLike 𝕜] :
    strictTopology 𝕜 ℕ = (boundedContinuousSaks 𝕜 ℕ).mixedTopology ∧
      (boundedContinuousSaks 𝕜 ℕ).mixedTopology =
        TopologicalSpace.induced (boundedContinuousNatEquivDualLpOne 𝕜)
          (topDualPairing 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)).mackeyTopology :=
  ⟨strictTopology_eq_mixedTopology_boundedContinuousSaks 𝕜 ℕ,
    boundedContinuousSaks_nat_mixedTopology_eq_mackey 𝕜⟩

/-- **Remark 3.13 (b)** (`rem:complete_saks`): for any Banach space `X`, `(X', ‖·‖, σ*)` has
`σ*`-compact closed unit ball, is a complete Saks space, and satisfies
`γ(‖·‖, σ*) = γ_s(‖·‖, σ*) = τ_c(X', X)`. -/
theorem remark3_13_b_weakStar (𝕜 : Type u) [RCLike 𝕜] (X : Type v) [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] :
    @IsCompact (StrongDual 𝕜 X) (weakStarSaks 𝕜 X).coarseTopology (Metric.closedBall 0 1) ∧
      IsCompleteSaks (weakStarSaks 𝕜 X) ∧
      (weakStarSaks 𝕜 X).submixedTopology = (weakStarSaks 𝕜 X).mixedTopology ∧
      (weakStarSaks 𝕜 X).mixedTopology = compactConvergenceTopology 𝕜 X :=
  ⟨isCompact_closedBall_weakStarSaks 𝕜 X,
    (isCompleteSaks_iff _).mpr (completeSpace_weakStarSaks_mixed 𝕜 X),
    submixedTopology_eq_mixedTopology_weakStarSaks 𝕜 X,
    mixedTopology_weakStarSaks_eq_compactConvergence 𝕜 X⟩

/-- **Remark 3.13 (c)** (`rem:complete_saks`): for any Banach space `X`, `(X', ‖·‖, μ*)` is a
complete Saks space with `γ(‖·‖, μ*) = μ*`. -/
theorem remark3_13_c_dualMackey (𝕜 : Type u) [RCLike 𝕜] (X : Type v) [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] :
    IsCompleteSaks (dualMackeySaks 𝕜 X) ∧
      (dualMackeySaks 𝕜 X).mixedTopology = (dualMackeySaks 𝕜 X).coarseTopology :=
  ⟨(isCompleteSaks_iff _).mpr (completeSpace_dualMackeySaks_mixed 𝕜 X),
    mixedTopology_dualMackeySaks_eq_coarse 𝕜 X⟩

/-- **Remark 3.13 (c)** (`rem:complete_saks`, Schur case): if `X` is a Schur space (e.g. `ℓ¹`),
then `B_{X'}` is `μ*`-compact and `γ(‖·‖, μ*) = γ_s(‖·‖, μ*)`. -/
theorem remark3_13_c_schur (𝕜 : Type u) [RCLike 𝕜] (X : Type v) [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    [IsSchurSpace 𝕜 X] :
    @IsCompact (StrongDual 𝕜 X) (dualMackeySaks 𝕜 X).coarseTopology (Metric.closedBall 0 1) ∧
      (dualMackeySaks 𝕜 X).submixedTopology = (dualMackeySaks 𝕜 X).mixedTopology :=
  ⟨isCompact_closedBall_dualMackeySaks_of_isSchurSpace 𝕜 X,
    (dualMackeySaks 𝕜 X).submixedTopology_eq_mixedTopology_of_isCompact_closedBall
      (isCompact_closedBall_dualMackeySaks_of_isSchurSpace 𝕜 X)⟩

/-- **Remark 3.13 (d)** (`rem:complete_saks`): for Banach spaces `X, Y`, `(ℒ(X; Y), ‖·‖, τ_sot)` is
a complete Saks space; if `Y` is finite-dimensional, `B_{ℒ(X; Y)}` is `τ_sot`-compact and
`γ = γ_s`. -/
theorem remark3_13_d_sot (𝕜 : Type u) [RCLike 𝕜] (X : Type v) (Y : Type w) [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] :
    IsCompleteSaks (sotSaks 𝕜 X Y) :=
  (isCompleteSaks_iff _).mpr (completeSpace_sotSaks_mixed 𝕜 X Y)

theorem remark3_13_d_sot_finiteDimensional (𝕜 : Type u) [RCLike 𝕜] (X : Type v) (Y : Type w)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [CompleteSpace Y] [FiniteDimensional 𝕜 Y] :
    @IsCompact (X →L[𝕜] Y) (sotSaks 𝕜 X Y).coarseTopology (Metric.closedBall 0 1) ∧
      (sotSaks 𝕜 X Y).submixedTopology = (sotSaks 𝕜 X Y).mixedTopology :=
  ⟨isCompact_closedBall_sotSaks 𝕜 X Y, submixedTopology_eq_mixedTopology_sotSaks 𝕜 X Y⟩

/-- **Remark 3.13 (e)** (`rem:complete_saks`): for a Hilbert space `H`, `(ℒ(H), ‖·‖, τ_{sot*})` is
a complete Saks space and `ℒ(H) ≃ₗᵢ 𝒩(H)'` via `traceClassDualEquiv`. -/
theorem remark3_13_e_sotStar (𝕜 : Type u) [RCLike 𝕜] (H : Type v) [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] :
    IsCompleteSaks (sotStarSaks 𝕜 H) ∧
      Nonempty ((H →L[𝕜] H) ≃ₗᵢ[𝕜]
        StrongDual 𝕜
          ((TauCeti.OperatorIdealFamily.traceClass.{u, v, v} 𝕜).operatorGauge H H).Carrier) :=
  ⟨(isCompleteSaks_iff _).mpr (completeSpace_sotStarSaks_mixed 𝕜 H), ⟨traceClassDualEquiv 𝕜 H⟩⟩

/-- **Remark 3.13 (f), sharp compact-metric repair** (`rem:complete_saks`): for a compact metric
space `K`, `(M_t(K), ‖·‖_TV, σ(M_t(K), C(K)))` has compact unit ball, is a complete Saks space,
and satisfies `β₀' = γ_s = τ_c(M_t(K), C(K))`. (See Erratum 3 below for failure at `Ω = ℕ`.) -/
theorem remark3_13_f_compactMetric_repair (K : Type v) [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] :
    @IsCompact (MeasureTheory.RadonSignedMeasure K) (radonMeasureSaks K).coarseTopology
        (Metric.closedBall 0 1) ∧
      IsCompleteSaks (radonMeasureSaks K) ∧
      (radonMeasureSaks K).submixedTopology = (radonMeasureSaks K).mixedTopology ∧
      (radonMeasureSaks K).mixedTopology =
        TopologicalSpace.induced (MeasureTheory.signedRieszMarkovEquiv (K := K)).symm
          (compactConvergenceTopology ℝ C(K, ℝ)) :=
  ⟨isCompact_closedBall_radonMeasureSaks K,
    (isCompleteSaks_iff _).mpr (completeSpace_radonMeasureSaks_mixed K),
    submixedTopology_eq_mixedTopology_radonMeasureSaks K,
    mixedTopology_radonMeasureSaks_eq_compactConvergence K⟩

end Remark3_13

/-! ### 3. Erratum 3: Counterexample to Remarks 3.13(f), 3.19(f), and 3.24(f) at `Ω = ℕ` -/

section Erratum3

private abbrev EllOne := lp (fun _ : ℕ ↦ ℝ) 1

private noncomputable def ellOneWeakSeminorm (s : Finset (StrongDual ℝ EllOne)) :
    Seminorm ℝ EllOne :=
  s.sup fun φ ↦ (normSeminorm ℝ ℝ).comp φ.toLinearMap

private def ellOneWeakSeminorms : Set (Seminorm ℝ EllOne) :=
  {p | ∃ s : Finset (StrongDual ℝ EllOne), (∀ φ ∈ s, ‖φ‖ ≤ 1) ∧ p = ellOneWeakSeminorm s}

@[instance_reducible]
private noncomputable def ellOneWeakTop : TopologicalSpace EllOne :=
  TopologicalSpace.induced (fun x : EllOne ↦ fun φ : StrongDual ℝ EllOne ↦ φ x) inferInstance

private lemma isNormingSeminormSystem_ellOneWeak :
    IsNormingSeminormSystem ℝ ellOneWeakTop ellOneWeakSeminorms := by
  classical
  have hne : ellOneWeakSeminorms.Nonempty := ⟨ellOneWeakSeminorm ∅, ∅, by simp, rfl⟩
  have hdir : DirectedOn (· ≤ ·) ellOneWeakSeminorms := by
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
    refine ⟨ellOneWeakSeminorm (s₁ ∪ s₂), ⟨s₁ ∪ s₂, fun φ hφ ↦ ?_, rfl⟩,
      Finset.sup_mono Finset.subset_union_left, Finset.sup_mono Finset.subset_union_right⟩
    rcases Finset.mem_union.mp hφ with h | h
    · exact hs₁ φ h
    · exact hs₂ φ h
  have hws_weak : WithSeminorms (fun φ : StrongDual ℝ EllOne ↦
      ((normSeminorm ℝ ℝ).comp φ.toLinearMap).comp
        (toWithLinTop ℝ ellOneWeakTop).symm.toLinearMap) := by
    let pPi : SeminormFamily ℝ (StrongDual ℝ EllOne → ℝ) (Σ _ : StrongDual ℝ EllOne, Unit) :=
      fun ⟨φ, _⟩ ↦ (normSeminorm ℝ ℝ).comp (LinearMap.proj φ)
    have hws_pi : WithSeminorms pPi :=
      withSeminorms_pi (p := fun _ : StrongDual ℝ EllOne ↦ fun _ : Unit ↦ normSeminorm ℝ ℝ)
        (fun _ ↦ norm_withSeminorms ℝ ℝ)
    let coeLin : WithLinTop ellOneWeakTop →ₗ[ℝ] (StrongDual ℝ EllOne → ℝ) :=
      { toFun := fun x φ ↦ φ ((toWithLinTop ℝ ellOneWeakTop).symm x)
        map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
        map_smul' := fun r x ↦ funext fun φ ↦ by simp [map_smul] }
    have h1 := LinearMap.withSeminorms_induced hws_pi coeLin
    have h2 : WithSeminorms (fun p : (Σ _ : StrongDual ℝ EllOne, Unit) ↦
        (pPi p).comp coeLin) :=
      WithSeminorms.mk (by
        have htop : (inferInstance : TopologicalSpace (WithLinTop ellOneWeakTop)) =
            TopologicalSpace.induced coeLin inferInstance := rfl
        exact htop.trans (h1.topology_eq_withSeminorms (topology := _)))
    exact h2.congr
      (fun φ ↦ ⟨{⟨φ, ()⟩}, 1, fun _ ↦ by simp only [Finset.sup_singleton, one_smul]; exact le_rfl⟩)
      (fun ⟨φ, _⟩ ↦ ⟨{φ}, 1, fun _ ↦ by simp only [Finset.sup_singleton, one_smul]; exact le_rfl⟩)
  have hws : WithSeminorms (fun p : ellOneWeakSeminorms ↦
      p.1.comp (toWithLinTop ℝ ellOneWeakTop).symm.toLinearMap) := by
    refine hws_weak.congr ?_ ?_
    · rintro ⟨_, ⟨s, _, rfl⟩⟩
      refine ⟨s, 1, fun x ↦ ?_⟩
      rw [one_smul]
      exact Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun φ hφ ↦
        Seminorm.le_finset_sup_apply (p := fun φ : StrongDual ℝ EllOne ↦
          ((normSeminorm ℝ ℝ).comp φ.toLinearMap).comp
            (toWithLinTop ℝ ellOneWeakTop).symm.toLinearMap) hφ
    · intro φ
      by_cases hφ0 : φ = 0
      · refine ⟨{⟨ellOneWeakSeminorm ∅, ∅, by simp, rfl⟩}, 1, fun x ↦ ?_⟩
        simp [hφ0]
      · have hpos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ0
        let ψ : StrongDual ℝ EllOne := ‖φ‖⁻¹ • φ
        have hψ : ‖ψ‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
            inv_mul_cancel₀ hpos.ne']
        refine ⟨{⟨ellOneWeakSeminorm {ψ}, {ψ}, by simpa using hψ, rfl⟩}, ⟨‖φ‖, hpos.le⟩, fun x ↦ ?_⟩
        simp only [Finset.sup_singleton, ellOneWeakSeminorm]
        change |φ ((toWithLinTop ℝ ellOneWeakTop).symm x)| ≤
          ‖φ‖ * |ψ ((toWithLinTop ℝ ellOneWeakTop).symm x)|
        have hψx : ψ ((toWithLinTop ℝ ellOneWeakTop).symm x) =
            ‖φ‖⁻¹ * φ ((toWithLinTop ℝ ellOneWeakTop).symm x) := rfl
        rw [hψx, abs_mul, abs_of_pos (inv_pos.mpr hpos), ← mul_assoc,
          mul_inv_cancel₀ hpos.ne', one_mul]
  have hle : ∀ p ∈ ellOneWeakSeminorms, ∀ x : EllOne, p x ≤ ‖x‖ := by
    rintro _ ⟨s, hs, rfl⟩ x
    exact Seminorm.finset_sup_apply_le (norm_nonneg x) fun φ hφ ↦
      (φ.le_opNorm x).trans ((mul_le_mul_of_nonneg_right (hs φ hφ) (norm_nonneg x)).trans_eq
        (one_mul _))
  refine isNormingSeminormSystem_iff.mpr ⟨isSeminormSystem_iff.mpr ⟨hne, hdir, hws⟩, hle,
    fun x ↦ le_antisymm
      (csSup_le (hne.image _) <| by rintro _ ⟨p, hp, rfl⟩; exact hle p hp x) ?_⟩
  obtain ⟨φ, hφ_norm, hφ_val⟩ := exists_dual_vector'' ℝ x
  have hbd : BddAbove ((fun p : Seminorm ℝ EllOne ↦ p x) '' ellOneWeakSeminorms) :=
    ⟨‖x‖, by rintro _ ⟨p, hp, rfl⟩; exact hle p hp x⟩
  have hmem : ellOneWeakSeminorm {φ} ∈ ellOneWeakSeminorms :=
    ⟨{φ}, by simpa using hφ_norm, rfl⟩
  calc ‖x‖ = |φ x| := by rw [hφ_val]; exact (abs_of_nonneg (norm_nonneg x)).symm
    _ = ellOneWeakSeminorm {φ} x := by simp [ellOneWeakSeminorm]
    _ ≤ sSup ((fun p : Seminorm ℝ EllOne ↦ p x) '' ellOneWeakSeminorms) :=
        le_csSup hbd ⟨ellOneWeakSeminorm {φ}, hmem, rfl⟩

/-- The Saks space `(ℓ¹, ‖·‖₁, σ(ℓ¹, ℓ^∞))`, which is canonically identified with
`(M_t(ℕ), ‖·‖_TV, σ(M_t(ℕ), C_b(ℕ)))` on the Polish discrete space `Ω = ℕ`. -/
noncomputable def ellOneWeakSaks : SaksSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
  ⟨ellOneWeakTop, isNormingSeminormSystem_ellOneWeak.isHausdorffLCS,
    isNormingSeminormSystem_ellOneWeak.norm_le,
    ⟨ellOneWeakSeminorms, isNormingSeminormSystem_ellOneWeak⟩⟩

private noncomputable def ellOneSumFunctional : StrongDual ℝ EllOne :=
  (boundedContinuousNatEquivDualLpOne ℝ) (BoundedContinuousFunction.const ℕ (1 : ℝ))

private noncomputable def ellOneCoordFunctional (k : ℕ) : StrongDual ℝ EllOne :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ a k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun a ↦ by
      change |a k| ≤ 1 * ‖a‖
      rw [one_mul]
      exact lp.norm_apply_le_norm (by norm_num) a k)

private lemma continuous_eval_ellOneWeak (φ : StrongDual ℝ EllOne) :
    @Continuous EllOne ℝ ellOneWeakSaks.coarseTopology _ (fun x ↦ φ x) :=
  @Continuous.comp EllOne (StrongDual ℝ EllOne → ℝ) ℝ ellOneWeakTop Pi.topologicalSpace _ _ _
    (continuous_apply φ)
    (@continuous_induced_dom EllOne (StrongDual ℝ EllOne → ℝ) (fun x ψ ↦ ψ x) Pi.topologicalSpace)

private lemma ellOne_basis_no_weak_clusterPt :
    ∀ x : EllOne,
      ¬ @MapClusterPt EllOne ellOneWeakSaks.coarseTopology ℕ x atTop (lpOneSingle ℝ) := by
  intro x hcl
  let _ : TopologicalSpace EllOne := ellOneWeakSaks.coarseTopology
  have hx_zero (k : ℕ) : x k = 0 := by
    have hcl_k : MapClusterPt (x k) atTop (fun n : ℕ ↦ lpOneSingle ℝ n k) :=
      hcl.map (continuous_eval_ellOneWeak (ellOneCoordFunctional k)).continuousAt tendsto_map
    have htend : Tendsto (fun n : ℕ ↦ lpOneSingle ℝ n k) atTop (𝓝 (0 : ℝ)) := by
      refine tendsto_atTop_of_eventually_const (i₀ := k + 1) fun n hn ↦ ?_
      rw [lpOneSingle_apply]
      simp [show k ≠ n by omega]
    have hne : (𝓝 (x k) ⊓ 𝓝 (0 : ℝ)).NeBot := ClusterPt.mono hcl_k htend
    exact eq_of_nhds_neBot hne
  have hx0 : x = 0 := lp.ext (funext hx_zero)
  have hcl_sum : MapClusterPt (ellOneSumFunctional x) atTop
      (fun n : ℕ ↦ ellOneSumFunctional (lpOneSingle ℝ n)) :=
    hcl.map (continuous_eval_ellOneWeak ellOneSumFunctional).continuousAt tendsto_map
  have hval_n (n : ℕ) : ellOneSumFunctional (lpOneSingle ℝ n) = 1 := by
    change ∑' k : ℕ, lpOneSingle ℝ n k * 1 = 1
    have hterm : (fun k : ℕ ↦ lpOneSingle ℝ n k * (1 : ℝ)) =
        fun k ↦ if k = n then 1 else 0 := by
      ext k
      rw [lpOneSingle_apply]
      by_cases hkn : k = n <;> simp [hkn]
    rw [hterm, tsum_ite_eq]
  have htend_one : Tendsto (fun n : ℕ ↦ ellOneSumFunctional (lpOneSingle ℝ n))
      atTop (𝓝 (1 : ℝ)) := by
    simp_rw [hval_n]; exact tendsto_const_nhds
  have h01 : ellOneSumFunctional x = 1 :=
    eq_of_nhds_neBot (ClusterPt.mono hcl_sum htend_one)
  rw [hx0, map_zero] at h01
  norm_num at h01

/-- **Erratum 3 counterexample** (refuting Remarks 3.13(f), 3.19(f), and 3.24(f) for non-compact
completely regular / Polish spaces): on the Polish discrete space `Ω = ℕ`, where
`M_t(ℕ) = ℓ¹(ℕ, ℝ)` and `C_b(ℕ) = ℓ^∞(ℕ, ℝ)`, the Saks space
`ellOneWeakSaks = (ℓ¹, ‖·‖₁, σ(ℓ¹, ℓ^∞))` fails all three claimed properties:
1. Its closed unit ball is NOT `σ(ℓ¹, ℓ^∞)`-compact;
2. `(ℓ¹, ‖·‖₁, σ(ℓ¹, ℓ^∞))` is NOT a complete Saks space;
3. `(ℓ¹, ‖·‖₁, σ(ℓ¹, ℓ^∞))` is NOT a semi-reflexive Saks space. -/
theorem erratum3_radonMeasure_nat_counterexample :
    ¬ @IsCompact (lp (fun _ : ℕ ↦ ℝ) 1) ellOneWeakSaks.coarseTopology (Metric.closedBall 0 1) ∧
      ¬ IsCompleteSaks ellOneWeakSaks ∧
      ¬ IsSemiReflexiveSaks ellOneWeakSaks := by
  classical
  let u : ℕ → EllOne := lpOneSingle ℝ
  have hu_ball (n : ℕ) : u n ∈ Metric.closedBall (0 : EllOne) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, lpOneSingle_norm]
  have hnot_cpt : ¬ @IsCompact EllOne ellOneWeakSaks.coarseTopology (Metric.closedBall 0 1) := by
    intro hcpt
    let _ : TopologicalSpace EllOne := ellOneWeakSaks.coarseTopology
    obtain ⟨x, _, hcl⟩ := hcpt (f := Filter.map u atTop)
      (Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.univ_mem' hu_ball)))
    exact ellOne_basis_no_weak_clusterPt x hcl
  have hnot_comp : ¬ IsCompleteSaks ellOneWeakSaks := by
    intro hcomp
    have hball_comp : IsComplete (toWithLinTop ℝ ellOneWeakSaks.coarseTopology ''
        Metric.closedBall (0 : EllOne) 1) :=
      (ellOneWeakSaks.completeSpace_mixed_iff_isComplete_closedBall).mp
        ((isCompleteSaks_iff _).mp hcomp)
    let U : Ultrafilter ℕ := Ultrafilter.of atTop
    have hU_le : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
    let F : Filter ellOneWeakSaks.Coarse :=
      Filter.map (fun n ↦ toWithLinTop ℝ ellOneWeakSaks.coarseTopology (u n)) (U : Filter ℕ)
    have hF_cauchy : Cauchy F := by
      have hU_cauchy_coord (φ : StrongDual ℝ EllOne) :
          Cauchy (Filter.map (fun n ↦ φ (u n)) (U : Filter ℕ)) := by
        have hmem : ∀ n : ℕ, φ (u n) ∈ Set.Icc (-‖φ‖) ‖φ‖ := fun n ↦ by
          have hbd : |φ (u n)| ≤ ‖φ‖ := by
            have := φ.le_opNorm (u n)
            simpa [u, lpOneSingle_norm] using this
          exact abs_le.mp hbd
        obtain ⟨c, _, hc⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map fun n ↦ φ (u n))
          (Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.univ_mem' hmem)))
        refine Metric.cauchy_iff.mpr ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
        refine ⟨Metric.ball c (ε / 2), hc (Metric.ball_mem_nhds c (half_pos hε)),
          fun a ha b hb ↦ ?_⟩
        calc dist a b ≤ dist a c + dist b c := dist_triangle_right a b c
          _ < ε / 2 + ε / 2 := add_lt_add (Metric.mem_ball.mp ha) (Metric.mem_ball.mp hb)
          _ = ε := add_halves ε
      rw [cauchy_iff]
      refine ⟨Filter.map_neBot, fun s hs ↦ ?_⟩
      rw [uniformity_eq_comap_neg_add_nhds_zero] at hs
      rcases hs with ⟨V, hV, hVs⟩
      have hws := isNormingSeminormSystem_ellOneWeak.isSeminormSystem.withSeminorms
      obtain ⟨t, ε, hε, htV⟩ := (hws.mem_nhds_iff 0 V).mp hV
      have hfin : ∀ p : ellOneWeakSeminorms, ∃ sf : Finset (StrongDual ℝ EllOne),
          p.1 = ellOneWeakSeminorm sf := fun p ↦ by
        rcases p.2 with ⟨sf, _, hsf⟩; exact ⟨sf, hsf⟩
      choose sf hsf using hfin
      let S : Finset (StrongDual ℝ EllOne) := t.biUnion sf
      have hball_S : ∀ φ ∈ S, ∃ A ∈ (U : Filter ℕ), ∀ m ∈ A, ∀ n ∈ A,
          |φ (u m) - φ (u n)| < ε := by
        intro φ _
        have hcs := (cauchy_iff.mp (hU_cauchy_coord φ)).2 _ (Metric.dist_mem_uniformity hε)
        rcases hcs with ⟨B, hB, hB_ent⟩
        refine ⟨(fun n ↦ φ (u n)) ⁻¹' B, hB, fun m hm n hn ↦ ?_⟩
        have hmem_prod : (φ (u m), φ (u n)) ∈ B ×ˢ B := Set.mk_mem_prod hm hn
        simpa [Real.dist_eq] using hB_ent hmem_prod
      choose A hA_mem hA_bd using hball_S
      let A_all : Set ℕ := ⋂ φ : S, A φ.1 φ.2
      have hA_all_mem : A_all ∈ (U : Filter ℕ) :=
        Filter.iInter_mem.mpr fun φ ↦ hA_mem φ.1 φ.2
      refine ⟨(fun n ↦ toWithLinTop ℝ ellOneWeakSaks.coarseTopology (u n)) '' A_all,
        Filter.image_mem_map hA_all_mem, ?_⟩
      rintro ⟨_, _⟩ ⟨⟨m, hm, rfl⟩, ⟨n, hn, rfl⟩⟩
      refine hVs (htV ?_)
      change (toWithLinTop ℝ ellOneWeakTop (-u m + u n)) ∈
        (t.sup fun p : ellOneWeakSeminorms ↦
          p.1.comp (toWithLinTop ℝ ellOneWeakTop).symm.toLinearMap).ball 0 ε
      rw [Seminorm.mem_ball_zero]
      refine Seminorm.finset_sup_apply_lt hε fun p hp ↦ ?_
      change p.1 (-u m + u n) < ε
      rw [neg_add_eq_sub, hsf p]
      refine Seminorm.finset_sup_apply_lt hε fun φ hφ ↦ ?_
      have hφS : φ ∈ S := Finset.mem_biUnion.mpr ⟨p, hp, hφ⟩
      have hmφ : m ∈ A φ hφS := Set.mem_iInter.mp hm ⟨φ, hφS⟩
      have hnφ : n ∈ A φ hφS := Set.mem_iInter.mp hn ⟨φ, hφS⟩
      change |φ (u n - u m)| < ε
      rw [map_sub, abs_sub_comm]
      exact hA_bd φ hφS m hmφ n hnφ
    have hF_le : F ≤ 𝓟 (toWithLinTop ℝ ellOneWeakSaks.coarseTopology ''
        Metric.closedBall (0 : EllOne) 1) := by
      rw [Filter.le_principal_iff]
      exact Filter.mem_map.mpr (Filter.univ_mem' fun n ↦ ⟨u n, hu_ball n, rfl⟩)
    obtain ⟨y, _, hFy⟩ := hball_comp F hF_cauchy hF_le
    let x : EllOne := (toWithLinTop ℝ ellOneWeakSaks.coarseTopology).symm y
    have hcl : @MapClusterPt EllOne ellOneWeakSaks.coarseTopology ℕ x atTop u := by
      let _ : TopologicalSpace EllOne := ellOneWeakSaks.coarseTopology
      have hle : Filter.map u (U : Filter ℕ) ≤ 𝓝 x := hFy
      have hne : (Filter.map u (U : Filter ℕ)).NeBot := Filter.map_neBot
      exact (ClusterPt.of_le_nhds' hle hne).mono (Filter.map_mono hU_le)
    exact ellOne_basis_no_weak_clusterPt x hcl
  have hnot_sr : ¬ IsSemiReflexiveSaks ellOneWeakSaks := by
    intro hsr
    have hwc := (ellOneWeakSaks.isSemiReflexive_mixed_iff_weakCoarse_compact_closedBall).mp
      ((isSemiReflexiveSaks_iff _).mp hsr)
    let f : WeakSpace ℝ ellOneWeakSaks.Coarse → EllOne :=
      fun w ↦ (toWithLinTop ℝ ellOneWeakSaks.coarseTopology).symm
        ((toWeakSpace ℝ ellOneWeakSaks.Coarse).symm w)
    have hf_cont : @Continuous (WeakSpace ℝ ellOneWeakSaks.Coarse) EllOne _
        ellOneWeakSaks.coarseTopology f := by
      change @Continuous _ EllOne _ ellOneWeakTop f
      rw [continuous_induced_rng]
      refine continuous_pi fun φ ↦ ?_
      let φ_c : StrongDual ℝ ellOneWeakSaks.Coarse :=
        { toLinearMap := φ.toLinearMap.comp
            (toWithLinTop ℝ ellOneWeakSaks.coarseTopology).symm.toLinearMap
          cont := continuous_eval_ellOneWeak φ }
      exact WeakBilin.eval_continuous (topDualPairing ℝ ellOneWeakSaks.Coarse).flip φ_c
    have him : f '' (toWeakSpace ℝ ellOneWeakSaks.Coarse ''
        (toWithLinTop ℝ ellOneWeakSaks.coarseTopology '' Metric.closedBall (0 : EllOne) 1)) =
        Metric.closedBall (0 : EllOne) 1 := by
      ext x
      simp only [Set.mem_image, f]
      constructor
      · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
        simpa using hy
      · intro hx
        exact ⟨toWeakSpace ℝ ellOneWeakSaks.Coarse
            (toWithLinTop ℝ ellOneWeakSaks.coarseTopology x),
          ⟨toWithLinTop ℝ ellOneWeakSaks.coarseTopology x, ⟨x, hx, rfl⟩, rfl⟩, by simp⟩
    have hcpt : @IsCompact EllOne ellOneWeakSaks.coarseTopology (Metric.closedBall 0 1) := by
      rw [← him]
      exact @IsCompact.image _ _ _ ellOneWeakSaks.coarseTopology _ _ hwc hf_cont
    exact hnot_cpt hcpt
  exact ⟨hnot_cpt, hnot_comp, hnot_sr⟩

end Erratum3

/-! ### 4. Remark 3.19 (`rem:semi_reflexive_saks`): Complete, Semi-Reflexive Saks Spaces -/

section Remark3_19

/-- **Remark 3.19 (a)** (`rem:semi_reflexive_saks`): for discrete `Ω`, `(C_b(Ω), ‖·‖_∞, τ_co)`
is a complete, semi-reflexive Saks space. -/
theorem remark3_19_a_discrete (𝕜 : Type u) [RCLike 𝕜] (Ω : Type v) [TopologicalSpace Ω]
    [DiscreteTopology Ω] :
    IsCompleteSaks (boundedContinuousSaks 𝕜 Ω) ∧ IsSemiReflexiveSaks (boundedContinuousSaks 𝕜 Ω) :=
  ⟨(isCompleteSaks_iff _).mpr (completeSpace_boundedContinuousSaks_mixed 𝕜 Ω),
    (isSemiReflexiveSaks_iff _).mpr (isSemiReflexive_boundedContinuousSaks_mixed 𝕜 Ω)⟩

/-- **Remark 3.19 (b)** (`rem:semi_reflexive_saks`): for any Banach space `X`, `(X', ‖·‖, σ*)`
is a complete, semi-reflexive Saks space. -/
theorem remark3_19_b_weakStar (𝕜 : Type u) [RCLike 𝕜] (X : Type v) [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] :
    IsCompleteSaks (weakStarSaks 𝕜 X) ∧ IsSemiReflexiveSaks (weakStarSaks 𝕜 X) :=
  ⟨(isCompleteSaks_iff _).mpr (completeSpace_weakStarSaks_mixed 𝕜 X),
    (isSemiReflexiveSaks_iff _).mpr (isSemiReflexive_weakStarSaks_mixed 𝕜 X)⟩

/-- **Remark 3.19 (c)** (`rem:semi_reflexive_saks`): for any Banach space `X`, `(X', ‖·‖, μ*)`
is a complete, semi-reflexive Saks space. -/
theorem remark3_19_c_dualMackey (𝕜 : Type u) [RCLike 𝕜] (X : Type v) [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] :
    IsCompleteSaks (dualMackeySaks 𝕜 X) ∧ IsSemiReflexiveSaks (dualMackeySaks 𝕜 X) :=
  ⟨(isCompleteSaks_iff _).mpr (completeSpace_dualMackeySaks_mixed 𝕜 X),
    (isSemiReflexiveSaks_iff _).mpr (isSemiReflexive_dualMackeySaks_mixed 𝕜 X)⟩

/-- **Remark 3.19 (d)** (`rem:semi_reflexive_saks`): for Banach spaces `X, Y` with `Y`
finite-dimensional, `(ℒ(X; Y), ‖·‖, τ_sot)` is a complete, semi-reflexive Saks space. -/
theorem remark3_19_d_sot (𝕜 : Type u) [RCLike 𝕜] (X : Type v) (Y : Type w) [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    [FiniteDimensional 𝕜 Y] :
    IsCompleteSaks (sotSaks 𝕜 X Y) ∧ IsSemiReflexiveSaks (sotSaks 𝕜 X Y) :=
  ⟨(isCompleteSaks_iff _).mpr (completeSpace_sotSaks_mixed 𝕜 X Y),
    (isSemiReflexiveSaks_iff _).mpr (isSemiReflexive_sotSaks_mixed 𝕜 X Y)⟩

/-- **Remark 3.19 (e)** (`rem:semi_reflexive_saks`): for a Hilbert space `H`,
`(ℒ(H), ‖·‖, τ_{sot*})` is a complete, semi-reflexive Saks space. -/
theorem remark3_19_e_sotStar (𝕜 : Type u) [RCLike 𝕜] (H : Type v) [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] :
    IsCompleteSaks (sotStarSaks 𝕜 H) ∧ IsSemiReflexiveSaks (sotStarSaks 𝕜 H) :=
  ⟨(isCompleteSaks_iff _).mpr (completeSpace_sotStarSaks_mixed 𝕜 H),
    (isSemiReflexiveSaks_iff _).mpr (isSemiReflexive_sotStarSaks_mixed 𝕜 H)⟩

/-- **Remark 3.19 (f), sharp compact-metric repair** (`rem:semi_reflexive_saks`): for a compact
metric space `K`, `(M_t(K), ‖·‖_TV, σ(M_t(K), C(K)))` is a complete, semi-reflexive Saks space.
(See `erratum3_radonMeasure_nat_counterexample` for failure at `Ω = ℕ`.) -/
theorem remark3_19_f_compactMetric_repair (K : Type v) [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] :
    IsCompleteSaks (radonMeasureSaks K) ∧ IsSemiReflexiveSaks (radonMeasureSaks K) :=
  ⟨(isCompleteSaks_iff _).mpr (completeSpace_radonMeasureSaks_mixed K),
    (isSemiReflexiveSaks_iff _).mpr (isSemiReflexive_radonMeasureSaks_mixed K)⟩

end Remark3_19

/-! ### 5. Remark 3.24 (`rem:C_sequential_Saks`): Complete, C-Sequential Saks Spaces -/

section Remark3_24

/-- **Remark 3.24 (a), hemicompact case** (`rem:C_sequential_Saks`): for a hemicompact Hausdorff
`k_ℝ`-space `Ω`, `(C_b(Ω), ‖·‖_∞, τ_co)` is a complete, C-sequential Saks space. -/
theorem remark3_24_a_hemicompact (𝕜 : Type u) [RCLike 𝕜] (Ω : Type v) [TopologicalSpace Ω]
    [HemicompactSpace Ω] [IsKRSpace Ω] :
    IsCompleteSaks (boundedContinuousSaks 𝕜 Ω) ∧ IsCSequentialSaks (boundedContinuousSaks 𝕜 Ω) :=
  ⟨(isCompleteSaks_iff _).mpr (completeSpace_boundedContinuousSaks_mixed 𝕜 Ω),
    (isCSequentialSaks_iff _).mpr
      (isCSequential_boundedContinuousSaks_mixed_of_hemicompact 𝕜 Ω)⟩

/-- **Remark 3.24 (a), Polish case** (`rem:C_sequential_Saks`): for a Polish space `Ω`,
`(C_b(Ω), ‖·‖_∞, τ_co)` is a complete, C-sequential Saks space. -/
theorem remark3_24_a_polish (𝕜 : Type u) [RCLike 𝕜] (Ω : Type v) [TopologicalSpace Ω]
    [PolishSpace Ω] :
    IsCompleteSaks (boundedContinuousSaks 𝕜 Ω) ∧ IsCSequentialSaks (boundedContinuousSaks 𝕜 Ω) :=
  ⟨(isCompleteSaks_iff _).mpr (completeSpace_boundedContinuousSaks_mixed 𝕜 Ω),
    (isCSequentialSaks_iff _).mpr (isCSequential_boundedContinuousSaks_mixed_of_polish 𝕜 Ω)⟩

/-- **Remark 3.24 (b)** (`rem:C_sequential_Saks`): for a separable Banach space `X`,
`(X', ‖·‖, σ*)` is a complete, C-sequential Saks space. -/
theorem remark3_24_b_weakStar (𝕜 : Type u) [RCLike 𝕜] (X : Type v) [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [TopologicalSpace.SeparableSpace X] :
    IsCompleteSaks (weakStarSaks 𝕜 X) ∧ IsCSequentialSaks (weakStarSaks 𝕜 X) :=
  ⟨(isCompleteSaks_iff _).mpr (completeSpace_weakStarSaks_mixed 𝕜 X),
    (isCSequentialSaks_iff _).mpr (isCSequential_weakStarSaks_mixed 𝕜 X)⟩

/-- **Remark 3.24 (c)** (`rem:C_sequential_Saks`): for an SWCG Banach space `X`, `(X', ‖·‖, μ*)`
is a complete, C-sequential Saks space. -/
theorem remark3_24_c_dualMackey (𝕜 : Type u) [RCLike 𝕜] (X : Type v) [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [CompleteSpace X]
    [IsSWCGSpace 𝕜 X] :
    IsCompleteSaks (dualMackeySaks 𝕜 X) ∧ IsCSequentialSaks (dualMackeySaks 𝕜 X) :=
  ⟨(isCompleteSaks_iff _).mpr (completeSpace_dualMackeySaks_mixed 𝕜 X),
    (isCSequentialSaks_iff _).mpr (isCSequential_dualMackeySaks_mixed_of_isSWCGSpace 𝕜 X)⟩

/-- **Remark 3.24 (d)** (`rem:C_sequential_Saks`): for a separable Banach space `X` and a Banach
space `Y`, `(ℒ(X; Y), ‖·‖, τ_sot)` is a complete, C-sequential Saks space. -/
theorem remark3_24_d_sot (𝕜 : Type u) [RCLike 𝕜] (X : Type v) (Y : Type w) [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedSpace ℝ Y]
    [IsScalarTower ℝ 𝕜 Y] [CompleteSpace Y] [TopologicalSpace.SeparableSpace X] :
    IsCompleteSaks (sotSaks 𝕜 X Y) ∧ IsCSequentialSaks (sotSaks 𝕜 X Y) :=
  ⟨(isCompleteSaks_iff _).mpr (completeSpace_sotSaks_mixed 𝕜 X Y),
    (isCSequentialSaks_iff _).mpr (isCSequential_sotSaks_mixed 𝕜 X Y)⟩

/-- **Remark 3.24 (e)** (`rem:C_sequential_Saks`): for a separable Hilbert space `H`,
`(ℒ(H), ‖·‖, τ_{sot*})` is a complete, C-sequential Saks space. -/
theorem remark3_24_e_sotStar (𝕜 : Type u) [RCLike 𝕜] (H : Type v) [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] :
    IsCompleteSaks (sotStarSaks 𝕜 H) ∧ IsCSequentialSaks (sotStarSaks 𝕜 H) :=
  ⟨(isCompleteSaks_iff _).mpr (completeSpace_sotStarSaks_mixed 𝕜 H),
    (isCSequentialSaks_iff _).mpr (isCSequential_sotStarSaks_mixed 𝕜 H)⟩

/-- **Remark 3.24 (f), sharp compact-metric repair** (`rem:C_sequential_Saks`): for a compact
metric space `K`, `(M_t(K), ‖·‖_TV, σ(M_t(K), C(K)))` is a complete, C-sequential Saks space.
(See `erratum3_radonMeasure_nat_counterexample` for failure at `Ω = ℕ`.) -/
theorem remark3_24_f_compactMetric_repair (K : Type v) [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] :
    IsCompleteSaks (radonMeasureSaks K) ∧ IsCSequentialSaks (radonMeasureSaks K) :=
  ⟨(isCompleteSaks_iff _).mpr (completeSpace_radonMeasureSaks_mixed K),
    (isCSequentialSaks_iff _).mpr (isCSequential_radonMeasureSaks_mixed K)⟩

end Remark3_24

end Papers.arxiv_2206_00887
