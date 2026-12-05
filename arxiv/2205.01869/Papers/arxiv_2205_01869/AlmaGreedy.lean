module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Kapur, Sung-Pil Hong, "The College
   Application Problem", arXiv:2205.01869, https://arxiv.org/abs/2205.01869. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01869.HomogeneousCosts

import Mathlib.Probability.Independence.Integration

/-!
# Nestedness, Algorithm 1, Discrete Concavity, and Benchmark (Sections 3.2–3.5, Appendix A.1)

Formalizes Sections 3.2–3.5 and Appendix A.1 of Max Kapur and Sung-Pil Hong, *The College
Application Problem* (`arXiv:2205.01869`, 2022-05-03, English branch): nestedness of optimal
portfolios, the `O(hm)` exact variable-elimination greedy algorithm
(Algorithm 1 , Validity ), discrete
concavity in `h` (, via both submodularity and Appendix A.1's elementary
proof ), and the 8-school benchmark
(, Table ). All declarations live in
`namespace Papers.arxiv_2205_01869`.

## Main declarations

* `almaGreedyList`, `almaGreedyVals`, `almaGreedyPortfolio`, `almaGreedyVals_eq`,
  `almaGreedyPortfolio_isCardOptimal`, `almaGreedyPortfolio_isCardOptimalRV`,
  `exists_nested_optimal_card_portfolios`, `almaGreedyOps`, `almaGreedyOps_bound`: Algorithm 1,
  nestedness, optimality, and `O(hm)` operation bound.
* `almaOptimalVal`, `almaOptimalVal_concave`, `almaOptimalVal_concave_elementary`: discrete
  concavity in `h`.
* `planetsT`, `planetsF`, `planets_almaGreedyList`, `planets_almaGreedyVals`: 8-school numerical
  benchmark.

## Source correspondence

* Section 3.2–3.3 (, Algorithm 1 ,
  ): `exists_nested_optimal_card_portfolios`, `almaGreedyList`,
  `almaGreedyVals`, `almaGreedyPortfolio`, `almaGreedyVals_eq`,
  `almaGreedyPortfolio_isCardOptimal`, `almaGreedyPortfolio_isCardOptimalRV`, `almaGreedyOps_bound`.
* Section 3.4 & Appendix A.1:
  `almaOptimalVal`, `almaOptimalVal_concave`, `almaOptimalVal_concave_elementary`.
* Section 3.5 (, Table ): `planetsT`,
  `planetsF`, `planets_almaGreedyList`, `planets_almaGreedyVals`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_01869

open MeasureTheory ProbabilityTheory
open scoped unitInterval

/-! ### 5. Exchange Lemma, Algorithm 1, and Nestedness (Sections 3.2–3.3) -/

section GreedyAlgorithm
variable {m : ℕ}

private lemma measurable_finset_fold_max {α : Type*} (t : α → ℝ) (S : Finset α) :
    Measurable (fun v : α → ℝ ↦ S.fold max (0 : ℝ) (fun j ↦ t j * v j)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.fold_empty]; exact measurable_const
  | @insert a s _ ih =>
    simp_rw [Finset.fold_insert_idem]
    exact (measurable_const.mul (measurable_pi_apply a)).max ih

private lemma portfolioVal_insert_marginal {t f : Fin m → ℝ}
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (ht : ∀ j, 0 ≤ t j) {x : Fin m} {B : Finset (Fin m)}
    (hx : x ∉ B) :
    let fI : Fin m → I := fun j ↦ ⟨f j, hf j⟩
    portfolioVal 0 t f (insert x B) - portfolioVal 0 t f B =
      f x * ∫ ω, max 0 (t x - portfolioUtilityRV 0 t (fun j ω ↦ ω j) B ω)
        ∂(canonicalMarketMeasure fI) := by
  intro fI
  let μ := canonicalMarketMeasure fI
  let Z : Fin m → (Fin m → ℝ) → ℝ := fun j ω ↦ ω j; let U := portfolioUtilityRV 0 t Z B
  have hind := iIndepFun_eval_canonicalMarketMeasure fI
  have hlaw := hasLaw_eval_canonicalMarketMeasure fI
  have hZ_meas : ∀ j, Measurable (Z j) := measurable_pi_apply
  have hU_meas : Measurable U := measurable_portfolioUtilityRV 0 t hZ_meas B
  have hB_map : B.attach.map (Function.Embedding.subtype (· ∈ B)) = B := by ext j; simp
  have hU_eq : ∀ ω : Fin m → ℝ, U ω =
      B.attach.fold max (0 : ℝ) (fun j : B ↦ t j.1 * Z j.1 ω) := fun ω ↦ by
    dsimp only [U]; rw [portfolioUtilityRV_def]; nth_rw 1 [← hB_map]; rw [Finset.fold_map]; rfl
  have hφ₂_meas : Measurable (fun v : B → ℝ ↦
      max 0 (t x - B.attach.fold max (0 : ℝ) (fun j : B ↦ t j.1 * v j))) :=
    measurable_const.max (measurable_const.sub (measurable_finset_fold_max (fun j : B ↦ t j.1) _))
  have hIndep : IndepFun (Z x) (fun ω ↦ max 0 (t x - U ω)) μ := by
    have hcomp := (hind.indepFun_finset {x} B (Finset.disjoint_singleton_left.mpr hx) hZ_meas).comp
      (measurable_pi_apply ⟨x, Finset.mem_singleton_self x⟩) hφ₂_meas
    refine hcomp.congr (ae_of_all μ fun _ ↦ rfl) (ae_of_all μ fun ω ↦ ?_)
    dsimp only [Function.comp_apply, Z]; rw [hU_eq ω]
  have hZx_ae := ae_zero_or_one_coord fI x
  have hdiff_ae : (fun ω ↦ portfolioUtilityRV 0 t Z (insert x B) ω - U ω) =ᵐ[μ]
      (fun ω ↦ Z x ω * max 0 (t x - U ω)) := by
    filter_upwards [hZx_ae] with ω hω
    have hU0 : 0 ≤ U ω := le_portfolioUtilityRV_base 0 t Z B ω
    rw [portfolioUtilityRV_insert]; change max (t x * ω x) (U ω) - U ω = ω x * max 0 (t x - U ω)
    rcases hω with hx1 | hx0
    · rw [hx1, mul_one, one_mul]; rcases le_total (t x) (U ω) with hle | hle
      · rw [max_eq_right hle, sub_self, max_eq_left (sub_nonpos.mpr hle)]
      · rw [max_eq_left hle, max_eq_right (sub_nonneg.mpr hle)]
    · rw [hx0, mul_zero, zero_mul, max_eq_right hU0, sub_self]
  have hZx_int : ∫ ω, Z x ω ∂μ = f x := by
    have h1_ae : (fun ω ↦ portfolioUtilityRV 0 (fun _ ↦ (1 : ℝ)) Z {x} ω) =ᵐ[μ] Z x := by
      filter_upwards [hZx_ae] with ω hω
      rw [portfolioUtilityRV_singleton]; change max (1 * ω x) 0 = ω x
      rcases hω with h | h <;> simp [h]
    have hbridge := portfolioValRV_eq_portfolioVal hind hlaw le_rfl (fun _ ↦ zero_le_one) {x}
    rw [portfolioValRV_def, integral_congr_ae h1_ae, portfolioVal_singleton] at hbridge
    simpa [fI] using hbridge
  rw [show f = (fun j ↦ (fI j : ℝ)) from rfl,
    ← portfolioValRV_eq_portfolioVal hind hlaw le_rfl ht (insert x B),
    ← portfolioValRV_eq_portfolioVal hind hlaw le_rfl ht B, portfolioValRV_def, portfolioValRV_def,
    ← integral_sub (integrable_portfolioUtilityRV 0 t hlaw (insert x B))
      (integrable_portfolioUtilityRV 0 t hlaw B), integral_congr_ae hdiff_ae,
    hIndep.integral_fun_mul_eq_mul_integral (hZ_meas x).aestronglyMeasurable
      (measurable_const.max (measurable_const.sub hU_meas)).aestronglyMeasurable, hZx_int]

private lemma mul_max_sub_le {fa fk ta tk y : ℝ}
    (hfk : 0 ≤ fk) (hy : 0 ≤ y) (hta : 0 ≤ ta) (ht : ta ≤ tk) (hft : fa * ta ≤ fk * tk) :
    fa * max 0 (ta - y) ≤ fk * max 0 (tk - y) := by
  by_cases hya : y ≤ ta
  · rw [max_eq_right (sub_nonneg.mpr hya), max_eq_right (sub_nonneg.mpr (hya.trans ht))]
    rcases hta.eq_or_lt with rfl | hta_pos
    · obtain rfl : y = 0 := le_antisymm hya hy; simpa using hft
    · have hpoly : 0 ≤ (ta - y) * (fk * tk - fa * ta) + fk * y * (tk - ta) :=
        add_nonneg (mul_nonneg (sub_nonneg.mpr hya) (sub_nonneg.mpr hft))
          (mul_nonneg (mul_nonneg hfk hy) (sub_nonneg.mpr ht))
      nlinarith
  · rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge hya)), mul_zero]
    exact mul_nonneg hfk (le_max_left 0 _)

/-- **Exchange lemma on a candidate subset `C`**: if `kStar ∈ C` maximizes `f j * t j` over `C`
and `1 ≤ h`, any `S ⊆ C` with `S.card ≤ h` can be replaced by `S' ⊆ C` with `S'.card ≤ h`,
`kStar ∈ S'`, and `portfolioVal 0 t f S ≤ portfolioVal 0 t f S'`. -/
theorem exists_mem_card_le_val_ge_on {t f : Fin m → ℝ}
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (ht : ∀ j, 0 ≤ t j)
    {C : Finset (Fin m)} {kStar : Fin m} (hkC : kStar ∈ C)
    (hkmax : ∀ j ∈ C, f j * t j ≤ f kStar * t kStar)
    {h : ℕ} (hh : 1 ≤ h) {S : Finset (Fin m)} (hSC : S ⊆ C) (hS : S.card ≤ h) :
    ∃ S' ⊆ C, S'.card ≤ h ∧ kStar ∈ S' ∧ portfolioVal 0 t f S ≤ portfolioVal 0 t f S' := by
  by_cases hkS : kStar ∈ S
  · exact ⟨S, hSC, hS, hkS, le_rfl⟩
  by_cases hSne : S.Nonempty
  · let S_le := S.filter (fun j ↦ t j ≤ t kStar)
    have hswap : ∀ {a : Fin m}, a ∈ S →
        portfolioVal 0 t f (insert a (S.erase a)) ≤
          portfolioVal 0 t f (insert kStar (S.erase a)) →
        ∃ S' ⊆ C, S'.card ≤ h ∧ kStar ∈ S' ∧ portfolioVal 0 t f S ≤ portfolioVal 0 t f S' := by
      intro a haS hle; let B := S.erase a
      have hkB : kStar ∉ B := fun hm ↦ hkS (Finset.erase_subset a S hm)
      have hcard : (insert kStar B).card ≤ h := by
        rw [Finset.card_insert_of_notMem hkB, Finset.card_erase_of_mem haS]
        have := Finset.card_pos.mpr ⟨a, haS⟩; omega
      exact ⟨insert kStar B,
        Finset.insert_subset_iff.mpr ⟨hkC, (Finset.erase_subset a S).trans hSC⟩,
        hcard, Finset.mem_insert_self _ _, by rwa [Finset.insert_erase haS] at hle⟩
    by_cases hle_ne : S_le.Nonempty
    · obtain ⟨a, ha_le⟩ := hle_ne
      have haS := (Finset.mem_filter.mp ha_le).1; have hta := (Finset.mem_filter.mp ha_le).2
      let B := S.erase a
      refine hswap haS ?_
      have hma := portfolioVal_insert_marginal hf ht (Finset.notMem_erase a S)
      have hmk := portfolioVal_insert_marginal hf ht (fun hm ↦ hkS (Finset.erase_subset a S hm))
      let fI : Fin m → I := fun j ↦ ⟨f j, hf j⟩; let μ := canonicalMarketMeasure fI
      let U := portfolioUtilityRV 0 t (fun j (ω : Fin m → ℝ) ↦ ω j) B
      have hInt : ∀ x, Integrable (fun ω ↦ f x * max 0 (t x - U ω)) μ := fun x ↦ by
        refine Integrable.const_mul (Integrable.mono' (integrable_const (t x))
          (measurable_const.max (measurable_const.sub
            (measurable_portfolioUtilityRV 0 t measurable_pi_apply B))).aestronglyMeasurable
          (ae_of_all μ fun ω ↦ ?_)) (f x)
        rw [Real.norm_of_nonneg (le_max_left 0 _)]
        exact max_le (ht x) (sub_le_self (t x)
          (le_portfolioUtilityRV_base 0 t (fun j (ω : Fin m → ℝ) ↦ ω j) B ω))
      have hint_le : ∫ ω, f a * max 0 (t a - U ω) ∂μ ≤
          ∫ ω, f kStar * max 0 (t kStar - U ω) ∂μ :=
        integral_mono (hInt a) (hInt kStar) fun ω ↦ mul_max_sub_le (hf kStar).1
          (le_portfolioUtilityRV_base 0 t (fun j ω ↦ ω j) B ω) (ht a) hta (hkmax a (hSC haS))
      simp_rw [integral_const_mul] at hint_le; linarith [hma, hmk, hint_le]
    · obtain ⟨a, haS, hamin⟩ := Finset.exists_min_image S t hSne
      let B := S.erase a; refine hswap haS ?_
      have hk_le_B : ∀ j ∈ B, t kStar ≤ t j := fun j hj ↦ by
        by_contra hlt; exact hle_ne ⟨j, Finset.mem_filter.mpr
          ⟨Finset.erase_subset a S hj, (lt_of_not_ge hlt).le⟩⟩
      rw [portfolioVal_insert_of_le_all t f (Finset.notMem_erase a S) (hf a).2
          (fun j hj ↦ hamin j (Finset.erase_subset a S hj)),
        portfolioVal_insert_of_le_all t f (fun hm ↦ hkS (Finset.erase_subset a S hm))
          (hf kStar).2 hk_le_B]
      have hprod_nn : 0 ≤ ∏ j ∈ B, (1 - f j) :=
        Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hf j).2
      nlinarith [hkmax a (hSC haS)]
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne; subst hSne
    refine ⟨{kStar}, Finset.singleton_subset_iff.mpr hkC, by simpa using hh,
      Finset.mem_singleton_self _, ?_⟩
    rw [portfolioVal_empty, portfolioVal_singleton]; nlinarith [(hf kStar).1, ht kStar]

/-- **Exchange lemma on `Fin m`**: if `kStar` maximizes `f j * t j` over `Fin m` and `1 ≤ h`,
any `S` with `S.card ≤ h` can be replaced by `S'` with `S'.card ≤ h`, `kStar ∈ S'`, and
`portfolioVal 0 t f S ≤ portfolioVal 0 t f S'`. -/
theorem exists_mem_card_le_val_ge {t f : Fin m → ℝ}
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (ht : ∀ j, 0 ≤ t j)
    {kStar : Fin m} (hkmax : ∀ j, f j * t j ≤ f kStar * t kStar)
    {h : ℕ} (hh : 1 ≤ h) {S : Finset (Fin m)} (hS : S.card ≤ h) :
    ∃ S' : Finset (Fin m), S'.card ≤ h ∧ kStar ∈ S' ∧
      portfolioVal 0 t f S ≤ portfolioVal 0 t f S' := by
  obtain ⟨S', _, hcard, hmem, hval⟩ :=
    exists_mem_card_le_val_ge_on hf ht (Finset.mem_univ kStar) (fun j _ ↦ hkmax j) hh
      (Finset.subset_univ S) hS
  exact ⟨S', hcard, hmem, hval⟩

lemma almaGreedyArgmax_nonempty (C : Finset (Fin m)) (t f : Fin m → ℝ)
    (hC : C.Nonempty) :
    (C.filter (fun j ↦
      f j * t j = (C.image (fun i ↦ f i * t i)).max' (hC.image _))).Nonempty := by
  obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp
    (Finset.max'_mem (C.image (fun i ↦ f i * t i)) (hC.image _))
  exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjeq⟩⟩

/-- Deterministic choice of `argmax_{j \in C} (f j * t j)` breaking ties by smallest index. -/
noncomputable def almaGreedyArgmax (C : Finset (Fin m)) (t f : Fin m → ℝ) (hC : C.Nonempty) :
    Fin m :=
  (C.filter (fun j ↦
    f j * t j = (C.image (fun i ↦ f i * t i)).max' (hC.image _))).min'
    (almaGreedyArgmax_nonempty C t f hC)
theorem almaGreedyArgmax_def (C : Finset (Fin m)) (t f : Fin m → ℝ) (hC : C.Nonempty) :
    almaGreedyArgmax C t f hC =
      (C.filter (fun j ↦
        f j * t j = (C.image (fun i ↦ f i * t i)).max' (hC.image _))).min'
        (almaGreedyArgmax_nonempty C t f hC) := rfl
lemma almaGreedyArgmax_mem (C : Finset (Fin m)) (t f : Fin m → ℝ) (hC : C.Nonempty) :
    almaGreedyArgmax C t f hC ∈ C :=
  (Finset.mem_filter.mp (Finset.min'_mem _ _)).1
lemma almaGreedyArgmax_le (C : Finset (Fin m)) (t f : Fin m → ℝ) (hC : C.Nonempty)
    {j : Fin m} (hj : j ∈ C) :
    f j * t j ≤ f (almaGreedyArgmax C t f hC) * t (almaGreedyArgmax C t f hC) := by
  have heq := (Finset.mem_filter.mp (Finset.min'_mem _ (almaGreedyArgmax_nonempty C t f hC))).2
  change f j * t j ≤ f (almaGreedyArgmax C t f hC) * t (almaGreedyArgmax C t f hC)
  rw [almaGreedyArgmax_def]; rw [heq]
  exact Finset.le_max' (C.image (fun i ↦ f i * t i)) (f j * t j) (Finset.mem_image_of_mem _ hj)
lemma almaGreedyArgmax_eq_of_lt {C : Finset (Fin m)} {t f : Fin m → ℝ} (hC : C.Nonempty)
    {k : Fin m} (hk : k ∈ C) (hstrict : ∀ j ∈ C, j ≠ k → f j * t j < f k * t k) :
    almaGreedyArgmax C t f hC = k := by
  have hk_max : (C.image (fun j ↦ f j * t j)).max' (hC.image _) = f k * t k := by
    refine le_antisymm (Finset.max'_le _ _ _ fun v hv ↦ ?_)
      (Finset.le_max' (C.image (fun j ↦ f j * t j)) (f k * t k) (Finset.mem_image_of_mem _ hk))
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    exact (eq_or_ne j k).elim (fun h ↦ h ▸ le_rfl) fun hne ↦ (hstrict j hj hne).le
  have hfilt : C.filter (fun j ↦
      f j * t j = (C.image (fun i ↦ f i * t i)).max' (hC.image _)) = {k} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_singleton, hk_max]
    exact ⟨fun ⟨hj, heq⟩ ↦ by_contra fun hne ↦ (hstrict j hj hne).ne heq,
      fun h ↦ by subst h; exact ⟨hk, rfl⟩⟩
  rw [almaGreedyArgmax_def]; simp_rw [hfilt]; rfl

/-- Single iteration of Algorithm 1 on state `(C, t, X, V)`. -/
noncomputable def almaGreedyStep (f : Fin m → ℝ)
    (st : Finset (Fin m) × (Fin m → ℝ) × List (Fin m) × List ℝ) :
    Finset (Fin m) × (Fin m → ℝ) × List (Fin m) × List ℝ :=
  if hC : st.1.Nonempty then
    let k := almaGreedyArgmax st.1 st.2.1 f hC
    (st.1.erase k, fun j ↦ elimUtility (st.2.1 k) (f k) (st.2.1 j),
      st.2.2.1 ++ [k], st.2.2.2 ++ [st.2.2.2.getLastD 0 + f k * st.2.1 k])
  else st
theorem almaGreedyStep_def (f : Fin m → ℝ)
    (st : Finset (Fin m) × (Fin m → ℝ) × List (Fin m) × List ℝ) :
    almaGreedyStep f st = if hC : st.1.Nonempty then
      let k := almaGreedyArgmax st.1 st.2.1 f hC
      (st.1.erase k, fun j ↦ elimUtility (st.2.1 k) (f k) (st.2.1 j),
        st.2.2.1 ++ [k], st.2.2.2 ++ [st.2.2.2.getLastD 0 + f k * st.2.1 k])
    else st := rfl
lemma almaGreedyStep_eq_of_lt {f : Fin m → ℝ} {C : Finset (Fin m)} {t : Fin m → ℝ}
    {X : List (Fin m)} {V : List ℝ} {k : Fin m} (hk : k ∈ C)
    (hstrict : ∀ j ∈ C, j ≠ k → f j * t j < f k * t k) :
    almaGreedyStep f (C, t, X, V) = (C.erase k, fun j ↦ elimUtility (t k) (f k) (t j),
      X ++ [k], V ++ [V.getLastD 0 + f k * t k]) := by
  have hC : C.Nonempty := ⟨k, hk⟩
  simp [almaGreedyStep_def, hC, almaGreedyArgmax_eq_of_lt hC hk hstrict]

/-- State `(C, t, X, V)` after `h` iterations of Algorithm 1 starting from `(Finset.univ, t, [],
[])`. -/
noncomputable def almaGreedyState (t f : Fin m → ℝ) (h : ℕ) :
    Finset (Fin m) × (Fin m → ℝ) × List (Fin m) × List ℝ :=
  (almaGreedyStep f)^[h] (Finset.univ, t, [], [])
theorem almaGreedyState_def (t f : Fin m → ℝ) (h : ℕ) :
    almaGreedyState t f h = (almaGreedyStep f)^[h] (Finset.univ, t, [], []) := rfl
@[simp, grind =] theorem almaGreedyState_zero (t f : Fin m → ℝ) :
    almaGreedyState t f 0 = (Finset.univ, t, [], []) := rfl
theorem almaGreedyState_succ (t f : Fin m → ℝ) (h : ℕ) :
    almaGreedyState t f (h + 1) = almaGreedyStep f (almaGreedyState t f h) :=
  Function.iterate_succ_apply' (almaGreedyStep f) h _

/-- Ordered list `X` of schools selected by `h` iterations of Algorithm 1. -/
noncomputable def almaGreedyList (t f : Fin m → ℝ) (h : ℕ) : List (Fin m) :=
  (almaGreedyState t f h).2.2.1
theorem almaGreedyList_def (t f : Fin m → ℝ) (h : ℕ) :
    almaGreedyList t f h = (almaGreedyState t f h).2.2.1 := rfl
@[simp, grind =] theorem almaGreedyList_zero (t f : Fin m → ℝ) :
    almaGreedyList t f 0 = [] := rfl
/-- List `V` of cumulative portfolio valuations maintained by `h` iterations of Algorithm 1. -/
noncomputable def almaGreedyVals (t f : Fin m → ℝ) (h : ℕ) : List ℝ :=
  (almaGreedyState t f h).2.2.2
theorem almaGreedyVals_def (t f : Fin m → ℝ) (h : ℕ) :
    almaGreedyVals t f h = (almaGreedyState t f h).2.2.2 := rfl
@[simp, grind =] theorem almaGreedyVals_zero (t f : Fin m → ℝ) :
    almaGreedyVals t f 0 = [] := rfl
/-- Portfolio finset produced by `h` iterations of Algorithm 1. -/
noncomputable def almaGreedyPortfolio (t f : Fin m → ℝ) (h : ℕ) : Finset (Fin m) :=
  (almaGreedyList t f h).toFinset
theorem almaGreedyPortfolio_def (t f : Fin m → ℝ) (h : ℕ) :
    almaGreedyPortfolio t f h = (almaGreedyList t f h).toFinset := rfl
@[simp, grind =] theorem almaGreedyPortfolio_zero (t f : Fin m → ℝ) :
    almaGreedyPortfolio t f 0 = ∅ := rfl

private lemma almaGreedyState_inv (t f : Fin m → ℝ) (h : ℕ) :
    let st := almaGreedyState t f h
    st.2.2.1.Nodup ∧ (∀ x ∈ st.2.2.1, x ∉ st.1) ∧ (st.2.2.1.toFinset ∪ st.1 = Finset.univ) ∧
      st.2.2.1.length = min h m ∧ st.2.2.2.length = min h m ∧ st.1.card = m - h := by
  induction h with
  | zero => simp [almaGreedyState_zero]
  | succ h ih =>
    rcases ih with ⟨hnodup, hdisj, hunion, hlenX, hlenV, hcard⟩
    rw [almaGreedyState_succ, almaGreedyStep_def]; dsimp only
    split_ifs with hC
    · let k := almaGreedyArgmax (almaGreedyState t f h).1 (almaGreedyState t f h).2.1 f hC
      have hkC := almaGreedyArgmax_mem (almaGreedyState t f h).1 (almaGreedyState t f h).2.1 f hC
      have hkX : k ∉ (almaGreedyState t f h).2.2.1 := fun hm ↦ hdisj k hm hkC
      have hh_lt : h < m := by have := Finset.card_pos.mpr hC; omega
      refine ⟨List.nodup_append.mpr ⟨hnodup, List.nodup_singleton k, fun x hx y hy hxy ↦ by
        simp only [List.mem_singleton] at hy; rw [hy] at hxy; rw [hxy] at hx; exact hkX hx⟩,
        fun x hx ↦ (List.mem_append.mp hx).elim
          (fun hx' hm ↦ hdisj x hx' (Finset.erase_subset _ _ hm))
          (fun r ↦ by simp only [List.mem_singleton] at r; subst r; exact Finset.notMem_erase _ _),
        ?_, ?_, ?_, ?_⟩
      · ext x; simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
          insert_empty_eq, Finset.mem_union, Finset.mem_singleton, Finset.mem_erase,
          Finset.mem_univ, iff_true]
        by_cases hxk : x = k
        · subst hxk; exact Or.inl (Or.inr rfl)
        · have hmem := Finset.ext_iff.mp hunion x
          simp only [Finset.mem_union, Finset.mem_univ, iff_true] at hmem
          exact hmem.elim (fun hx1 ↦ Or.inl (Or.inl hx1)) (fun hx2 ↦ Or.inr ⟨hxk, hx2⟩)
      · simp only [List.length_append, List.length_singleton, hlenX, Nat.min_def]
        split_ifs <;> omega
      · simp only [List.length_append, List.length_singleton, hlenV, Nat.min_def]
        split_ifs <;> omega
      · rw [Finset.card_erase_of_mem hkC, hcard]; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hC
      have hm_le : m ≤ h := by rw [hC, Finset.card_empty] at hcard; omega
      refine ⟨hnodup, hdisj, hunion, ?_, ?_, ?_⟩
      · rw [hlenX]; simp [Nat.min_def]; split_ifs <;> omega
      · rw [hlenV]; simp [Nat.min_def]; split_ifs <;> omega
      · rw [hcard]; omega
/-- `almaGreedyList t f h` has no duplicate schools. -/
theorem almaGreedyList_nodup (t f : Fin m → ℝ) (h : ℕ) : (almaGreedyList t f h).Nodup :=
  (almaGreedyState_inv t f h).1
/-- `almaGreedyList t f h` has length `min h m`. -/
theorem almaGreedyList_length (t f : Fin m → ℝ) (h : ℕ) :
    (almaGreedyList t f h).length = min h m := (almaGreedyState_inv t f h).2.2.2.1
/-- `almaGreedyVals t f h` has length `min h m`. -/
theorem almaGreedyVals_length (t f : Fin m → ℝ) (h : ℕ) :
    (almaGreedyVals t f h).length = min h m := (almaGreedyState_inv t f h).2.2.2.2.1
/-- `almaGreedyPortfolio t f h` has cardinality `min h m`. -/
theorem almaGreedyPortfolio_card (t f : Fin m → ℝ) (h : ℕ) :
    (almaGreedyPortfolio t f h).card = min h m := by
  rw [almaGreedyPortfolio_def, List.toFinset_card_of_nodup (almaGreedyList_nodup t f h),
    almaGreedyList_length]
/-- `almaGreedyPortfolio t f h` is cardinality-feasible for `h`. -/
theorem almaGreedyPortfolio_isCardFeasible (t f : Fin m → ℝ) (h : ℕ) :
    IsCardFeasible h (almaGreedyPortfolio t f h) := by
  rw [isCardFeasible_iff, almaGreedyPortfolio_card]; exact min_le_left h m

private lemma almaGreedyState_isPrefix (t f : Fin m → ℝ) {h₁ h₂ : ℕ} (hh : h₁ ≤ h₂) :
    almaGreedyList t f h₁ <+: almaGreedyList t f h₂ ∧
      almaGreedyVals t f h₁ <+: almaGreedyVals t f h₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hh; clear hh
  induction d with
  | zero => simp
  | succ d ih =>
    refine ⟨ih.1.trans ?_, ih.2.trans ?_⟩
    · rw [← add_assoc, almaGreedyList_def, almaGreedyList_def, almaGreedyState_succ,
        almaGreedyStep_def]; dsimp only; split_ifs; exacts [List.prefix_append _ _, List.prefix_rfl]
    · rw [← add_assoc, almaGreedyVals_def, almaGreedyVals_def, almaGreedyState_succ,
        almaGreedyStep_def]; dsimp only; split_ifs; exacts [List.prefix_append _ _, List.prefix_rfl]

/-- Prefix property: for `h₁ ≤ h₂`, `almaGreedyList t f h₁` is a prefix of
`almaGreedyList t f h₂`. -/
theorem almaGreedyList_isPrefix (t f : Fin m → ℝ) {h₁ h₂ : ℕ} (hh : h₁ ≤ h₂) :
    almaGreedyList t f h₁ <+: almaGreedyList t f h₂ := (almaGreedyState_isPrefix t f hh).1
/-- Prefix property for valuations `almaGreedyVals`. -/
theorem almaGreedyVals_isPrefix (t f : Fin m → ℝ) {h₁ h₂ : ℕ} (hh : h₁ ≤ h₂) :
    almaGreedyVals t f h₁ <+: almaGreedyVals t f h₂ := (almaGreedyState_isPrefix t f hh).2

/-- **Nestedness of Algorithm 1 portfolios**: `h₁ ≤ h₂ → X_{h₁} ⊆ X_{h₂}`. -/
theorem almaGreedyPortfolio_mono (t f : Fin m → ℝ) {h₁ h₂ : ℕ} (hh : h₁ ≤ h₂) :
    almaGreedyPortfolio t f h₁ ⊆ almaGreedyPortfolio t f h₂ := fun x hx ↦ by
  rw [almaGreedyPortfolio_def, List.mem_toFinset] at hx ⊢
  exact (almaGreedyList_isPrefix t f hh).subset hx

/-- **Strict nestedness of Algorithm 1 portfolios**: `h₁ < h₂ ≤ m → X_{h₁} ⊂ X_{h₂}`. -/
theorem almaGreedyPortfolio_ssubset (t f : Fin m → ℝ) {h₁ h₂ : ℕ} (hh : h₁ < h₂) (hm : h₂ ≤ m) :
    almaGreedyPortfolio t f h₁ ⊂ almaGreedyPortfolio t f h₂ :=
  Finset.ssubset_iff_subset_ne.mpr ⟨almaGreedyPortfolio_mono t f hh.le, fun heq ↦ by
    have hc := congrArg Finset.card heq
    rw [almaGreedyPortfolio_card, almaGreedyPortfolio_card] at hc; omega⟩

private lemma list_getLastD_concat (V : List ℝ) (v d : ℝ) : (V ++ [v]).getLastD d = v := by
  induction V generalizing d <;> simp [List.getLastD, *]

private lemma almaGreedyVals_invariant (t : Fin m → ℝ) {f : Fin m → ℝ} (hf : ∀ j, f j ≤ 1)
    (k : ℕ) : let st := almaGreedyState t f k
    ∀ Y : Finset (Fin m), Y ⊆ st.1 →
      portfolioVal 0 t f (st.2.2.1.toFinset ∪ Y) =
        portfolioVal 0 st.2.1 f Y + st.2.2.2.getLastD 0 := by
  induction k with
  | zero => intro st Y _; simp [st]
  | succ k ih =>
    rw [almaGreedyState_succ, almaGreedyStep_def]; dsimp only; split_ifs with hC
    · intro Y hY; let st := almaGreedyState t f k
      let kStar := almaGreedyArgmax st.1 st.2.1 f hC
      have hY_sub : insert kStar Y ⊆ st.1 := Finset.insert_subset_iff.mpr
        ⟨almaGreedyArgmax_mem _ _ _ hC, fun y hy ↦ Finset.erase_subset _ _ (hY hy)⟩
      have hunion : (st.2.2.1 ++ [kStar]).toFinset ∪ Y = st.2.2.1.toFinset ∪ insert kStar Y := by
        ext x; simp [Finset.mem_union, Finset.mem_insert, or_comm]
      rw [hunion, ih (insert kStar Y) hY_sub,
        portfolioVal_insert_elim st.2.1 f (fun hm ↦ Finset.notMem_erase kStar st.1 (hY hm))
          (hf kStar), list_getLastD_concat]; ring
    · exact ih

private lemma list_getLastD_eq_getElem {L : List ℝ} {i : ℕ} (h : L.length = i + 1) :
    L.getLastD 0 = L[i]'(by omega) := by
  induction L using List.reverseRecOn with
  | nil => simp at h
  | append_singleton V v _ =>
    rw [list_getLastD_concat]; simp only [List.length_append, List.length_singleton] at h
    have hi : V.length = i := by omega
    simp [hi]

/-- For every `i < (almaGreedyVals t f h).length`, the `i`-th entry of `almaGreedyVals t f h`
equals `portfolioVal 0 t f (almaGreedyPortfolio t f (i + 1))`. -/
theorem almaGreedyVals_eq (t : Fin m → ℝ) {f : Fin m → ℝ} (hf : ∀ j, f j ≤ 1) (h i : ℕ)
    (hi : i < (almaGreedyVals t f h).length) :
    (almaGreedyVals t f h)[i] = portfolioVal 0 t f (almaGreedyPortfolio t f (i + 1)) := by
  have hi_le : i + 1 ≤ h := by rw [almaGreedyVals_length] at hi; omega
  have hi_len1 : i < (almaGreedyVals t f (i + 1)).length := by
    rw [almaGreedyVals_length]; rw [almaGreedyVals_length] at hi; omega
  rw [← (almaGreedyVals_isPrefix t f hi_le).getElem hi_len1]
  have hinv := almaGreedyVals_invariant t hf (i + 1) ∅ (Finset.empty_subset _)
  rw [Finset.union_empty, portfolioVal_empty, zero_add] at hinv
  have hlast := list_getLastD_eq_getElem (i := i) (L := almaGreedyVals t f (i + 1))
    (by rw [almaGreedyVals_length]; rw [almaGreedyVals_length] at hi; omega)
  rw [almaGreedyPortfolio_def, almaGreedyList_def, hinv, ← hlast, almaGreedyVals_def]

private lemma almaGreedyStep_iterate_shift (f : Fin m → ℝ) (h : ℕ) (C : Finset (Fin m))
    (t : Fin m → ℝ) (X : List (Fin m)) (V : List ℝ) :
    let base := (almaGreedyStep f)^[h] (C, t, [], [])
    let shift := (almaGreedyStep f)^[h] (C, t, X, V)
    shift.1 = base.1 ∧ shift.2.1 = base.2.1 ∧ shift.2.2.1 = X ++ base.2.2.1 := by
  induction h with
  | zero => simp
  | succ h ih =>
    rcases ih with ⟨h1, h2, h3⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', almaGreedyStep_def,
      almaGreedyStep_def]; dsimp only; rw [h1, h2]
    split_ifs
    · exact ⟨rfl, rfl, by rw [h3, List.append_assoc]⟩
    · exact ⟨h1, h2, h3⟩

private lemma almaGreedyStep_empty_iter (f : Fin m → ℝ) (t : Fin m → ℝ) (h : ℕ) :
    (almaGreedyStep f)^[h] (∅, t, [], []) = (∅, t, [], []) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [Function.iterate_succ_apply', ih, almaGreedyStep_def]; simp

private lemma almaGreedy_optimal_aux {f : Fin m → ℝ} (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) :
    ∀ (h : ℕ) (C : Finset (Fin m)) (t : Fin m → ℝ), (∀ j, 0 ≤ t j) →
      let X := ((almaGreedyStep f)^[h] (C, t, [], [])).2.2.1.toFinset
      X ⊆ C ∧ ∀ S ⊆ C, S.card ≤ h → portfolioVal 0 t f S ≤ portfolioVal 0 t f X := by
  intro h; induction h with
  | zero =>
    intro C t _; refine ⟨by simp, fun S _ hS ↦ ?_⟩
    obtain rfl : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS); simp
  | succ h ih =>
    intro C t ht; rw [Function.iterate_succ_apply, almaGreedyStep_def]; dsimp only
    split_ifs with hC
    · let k := almaGreedyArgmax C t f hC; let C' := C.erase k
      let t' := fun j ↦ elimUtility (t k) (f k) (t j)
      have ht' : ∀ j, 0 ≤ t' j := fun j ↦ elimUtility_nonneg (ht j) (ht k) (hf k).2
      have hshift := almaGreedyStep_iterate_shift f h C' t' [k] [([].getLastD 0 : ℝ) + f k * t k]
      obtain ⟨hX'_sub, hX'_opt⟩ := ih C' t' ht'
      let X' := ((almaGreedyStep f)^[h] (C', t', [], [])).2.2.1.toFinset
      have hX_eq : ((almaGreedyStep f)^[h]
          (C', t', [] ++ [k], ([] ++ [([] : List ℝ).getLastD 0 + f k * t k]))).2.2.1.toFinset =
          insert k X' := by
        have h221 := hshift.2.2; simp only [List.nil_append] at h221 ⊢; rw [h221]; ext x; simp [X']
      rw [hX_eq]; have hkC := almaGreedyArgmax_mem C t f hC
      have hk_not_X' : k ∉ X' := fun hm ↦ Finset.notMem_erase k C (hX'_sub hm)
      refine ⟨Finset.insert_subset_iff.mpr ⟨hkC, hX'_sub.trans (Finset.erase_subset k C)⟩,
        fun S hSC hS ↦ ?_⟩
      obtain ⟨S', hS'C, hS'card, hkS', hval⟩ := exists_mem_card_le_val_ge_on hf ht hkC
        (fun j hj ↦ almaGreedyArgmax_le C t f hC hj) (Nat.succ_pos h) hSC hS
      let Y := S'.erase k
      have hS'_val : portfolioVal 0 t f S' = portfolioVal 0 t' f Y + f k * t k := by
        rw [← Finset.insert_erase hkS', portfolioVal_insert_elim t f (Finset.notMem_erase k S')
          (hf k).2]
      have hX_val : portfolioVal 0 t f (insert k X') = portfolioVal 0 t' f X' + f k * t k :=
        portfolioVal_insert_elim t f hk_not_X' (hf k).2
      have hY_card : Y.card ≤ h := by rw [Finset.card_erase_of_mem hkS']; omega
      linarith [hX'_opt Y (Finset.erase_subset_erase k hS'C) hY_card]
    · rw [Finset.not_nonempty_iff_eq_empty] at hC; subst hC; rw [almaGreedyStep_empty_iter]
      refine ⟨by simp, fun S hS _ ↦ by rw [Finset.subset_empty.mp hS]; simp⟩

/-- **Theorem (Validity of Algorithm 1, zero baseline)**: when `0 ≤ f j ≤ 1` and `0 ≤ t j`,
`almaGreedyPortfolio t f h` is optimal for `(0, t, f, h)` for every `h : ℕ`. -/
theorem almaGreedyPortfolio_isCardOptimal_zero {t f : Fin m → ℝ}
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (ht : ∀ j, 0 ≤ t j) (h : ℕ) :
    IsCardOptimal 0 t f h (almaGreedyPortfolio t f h) := by
  refine ⟨almaGreedyPortfolio_isCardFeasible t f h, fun Y hY ↦ ?_⟩
  rw [almaGreedyPortfolio_def, almaGreedyList_def, almaGreedyState_def]
  exact (almaGreedy_optimal_aux hf h Finset.univ t ht).2 Y (Finset.subset_univ Y) hY

/-- **Theorem (Validity of Algorithm 1, general baseline)**: when `0 ≤ f j ≤ 1` and
`t₀ ≤ t j`, running Algorithm 1 on `t j - t₀` produces an optimal portfolio for `(t₀, t, f, h)`. -/
theorem almaGreedyPortfolio_isCardOptimal (t₀ : ℝ) {t f : Fin m → ℝ}
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (ht : ∀ j, t₀ ≤ t j) (h : ℕ) :
    IsCardOptimal t₀ t f h (almaGreedyPortfolio (fun j ↦ t j - t₀) f h) := by
  rw [isCardOptimal_iff_zero_base]
  exact almaGreedyPortfolio_isCardOptimal_zero hf (fun j ↦ sub_nonneg.mpr (ht j)) h

/-- **Theorem (Validity of Algorithm 1, `portfolioValRV` form)**. -/
theorem almaGreedyPortfolio_isCardOptimalRV {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {t₀ : ℝ} {t : Fin m → ℝ} {f : Fin m → I} {Z : Fin m → Ω → ℝ}
    (hind : iIndepFun Z P) (hlaw : ∀ j, HasLaw (Z j) Ber((1 : ℝ), 0, f j) P)
    (ht₀ : 0 ≤ t₀) (ht : ∀ j, t₀ ≤ t j) (h : ℕ) :
    let X := almaGreedyPortfolio (fun j ↦ t j - t₀) (fun j ↦ (f j : ℝ)) h
    IsCardFeasible h X ∧ ∀ Y : Finset (Fin m), IsCardFeasible h Y →
      portfolioValRV P t₀ t Z Y ≤ portfolioValRV P t₀ t Z X := by
  have hopt := almaGreedyPortfolio_isCardOptimal t₀
    (fun j ↦ ⟨unitInterval.nonneg (f j), unitInterval.le_one (f j)⟩) ht h
  refine ⟨hopt.1, fun Y hY ↦ ?_⟩
  rw [portfolioValRV_eq_portfolioVal hind hlaw ht₀ ht Y,
    portfolioValRV_eq_portfolioVal hind hlaw ht₀ ht]
  exact hopt.2 Y hY

/-- **Theorem (Nestedness of optimal application portfolios)**: for `0 ≤ f j ≤ 1` and
`t₀ ≤ t j`, there exists a sequence of portfolios `X : ℕ → Finset (Fin m)` satisfying
`X h₁ ⊂ X h₂` for all `h₁ < h₂ ≤ m` such that each `X h` is `IsCardOptimal t₀ t f h`. -/
theorem exists_nested_optimal_card_portfolios (t₀ : ℝ) {t f : Fin m → ℝ}
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (ht : ∀ j, t₀ ≤ t j) :
    ∃ X : ℕ → Finset (Fin m),
      (∀ h₁ h₂, h₁ < h₂ → h₂ ≤ m → X h₁ ⊂ X h₂) ∧ (∀ h, IsCardOptimal t₀ t f h (X h)) :=
  ⟨fun h ↦ almaGreedyPortfolio (fun j ↦ t j - t₀) f h,
    fun _ _ h₁₂ hm ↦ almaGreedyPortfolio_ssubset _ f h₁₂ hm,
    fun h ↦ almaGreedyPortfolio_isCardOptimal t₀ hf ht h⟩

/-- Explicit operation count for `h` iterations of Algorithm 1 on `m` schools. -/
def almaGreedyOps (m h : ℕ) : ℕ := ∑ i ∈ Finset.range (min h m), (2 * (m - i) + 1)
theorem almaGreedyOps_def (m h : ℕ) :
    almaGreedyOps m h = ∑ i ∈ Finset.range (min h m), (2 * (m - i) + 1) := rfl
/-- **`O(hm)` operation-count complexity bound** for Algorithm 1. -/
theorem almaGreedyOps_bound (m h : ℕ) : almaGreedyOps m h ≤ 3 * h * m := by
  rw [almaGreedyOps_def]; by_cases hm : m = 0
  · subst hm; simp
  · calc ∑ i ∈ Finset.range (min h m), (2 * (m - i) + 1)
        ≤ ∑ _i ∈ Finset.range (min h m), (3 * m) := Finset.sum_le_sum fun i _ ↦ by omega
      _ = (min h m) * (3 * m) := by simp
      _ ≤ h * (3 * m) := Nat.mul_le_mul_right _ (min_le_left h m)
      _ = 3 * h * m := by ring

end GreedyAlgorithm

/-! ### 6. Diminishing Returns / Discrete Concavity in `h` (Section 3.4 & Appendix A.1) -/

section Concavity
variable {m : ℕ}

lemma feasibleCardPortfolios_nonempty (t₀ : ℝ) (t f : Fin m → ℝ) (h : ℕ) :
    ((Finset.univ.filter (fun X : Finset (Fin m) ↦ X.card ≤ h)).image
      (portfolioVal t₀ t f)).Nonempty :=
  ⟨t₀, Finset.mem_image.mpr ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le h⟩,
    portfolioVal_empty t₀ t f⟩⟩

/-- Optimal cardinality-constrained portfolio valuation `v(\mathcal{X}_h)` as a function of `h`. -/
noncomputable def almaOptimalVal (t₀ : ℝ) (t f : Fin m → ℝ) (h : ℕ) : ℝ :=
  ((Finset.univ.filter (fun X : Finset (Fin m) ↦ X.card ≤ h)).image (portfolioVal t₀ t f)).max'
    (feasibleCardPortfolios_nonempty t₀ t f h)
theorem almaOptimalVal_def (t₀ : ℝ) (t f : Fin m → ℝ) (h : ℕ) :
    almaOptimalVal t₀ t f h = ((Finset.univ.filter
      (fun X : Finset (Fin m) ↦ X.card ≤ h)).image (portfolioVal t₀ t f)).max'
      (feasibleCardPortfolios_nonempty t₀ t f h) := rfl

/-- Any optimal portfolio `X` for `(t₀, t, f, h)` attains `almaOptimalVal t₀ t f h`. -/
theorem almaOptimalVal_eq_of_isCardOptimal {t₀ : ℝ} {t f : Fin m → ℝ} {h : ℕ}
    {X : Finset (Fin m)} (hX : IsCardOptimal t₀ t f h X) :
    almaOptimalVal t₀ t f h = portfolioVal t₀ t f X := by
  rw [almaOptimalVal_def, Finset.max'_eq_iff]
  refine ⟨Finset.mem_image.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX.1⟩, rfl⟩,
    fun v hv ↦ ?_⟩
  obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hv; exact hX.2 Y (Finset.mem_filter.mp hY).2

/-- `almaOptimalVal t₀ t f h` equals the valuation of Algorithm 1's portfolio. -/
theorem almaOptimalVal_eq_almaGreedy (t₀ : ℝ) {t f : Fin m → ℝ}
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (ht : ∀ j, t₀ ≤ t j) (h : ℕ) :
    almaOptimalVal t₀ t f h =
      portfolioVal t₀ t f (almaGreedyPortfolio (fun j ↦ t j - t₀) f h) :=
  almaOptimalVal_eq_of_isCardOptimal (almaGreedyPortfolio_isCardOptimal t₀ hf ht h)

private lemma exists_insert_succ_of_nested_lt {t' f : Fin m → ℝ} {h : ℕ} (hhm : h + 1 ≤ m) :
    ∃ k : Fin m, k ∉ almaGreedyPortfolio t' f h ∧
      almaGreedyPortfolio t' f (h + 1) = insert k (almaGreedyPortfolio t' f h) := by
  let Xh := almaGreedyPortfolio t' f h; let Xhp := almaGreedyPortfolio t' f (h + 1)
  have hsub : Xh ⊆ Xhp := almaGreedyPortfolio_mono t' f (Nat.le_succ h)
  have hcard : (Xhp \ Xh).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, almaGreedyPortfolio_card, almaGreedyPortfolio_card]; omega
  obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp hcard
  have hk_mem : k ∈ Xhp \ Xh := hk_eq ▸ Finset.mem_singleton_self k
  refine ⟨k, (Finset.mem_sdiff.mp hk_mem).2, ?_⟩
  ext x; simp only [Finset.mem_insert]
  exact ⟨fun hx ↦ (em (x ∈ Xh)).elim Or.inr fun hxh ↦
      Or.inl (by have hxs : x ∈ Xhp \ Xh := Finset.mem_sdiff.mpr ⟨hx, hxh⟩
                 rw [hk_eq, Finset.mem_singleton] at hxs; exact hxs),
    fun h ↦ h.elim (fun r ↦ r ▸ (Finset.mem_sdiff.mp hk_mem).1) (fun hx ↦ hsub hx)⟩

private lemma almaGreedyPortfolio_eq_succ_of_le {t' f : Fin m → ℝ} {h : ℕ} (hm : m ≤ h) :
    almaGreedyPortfolio t' f (h + 1) = almaGreedyPortfolio t' f h := by
  symm; refine Finset.eq_of_subset_of_card_le (almaGreedyPortfolio_mono t' f (Nat.le_succ h)) ?_
  rw [almaGreedyPortfolio_card, almaGreedyPortfolio_card]; omega

private lemma almaGreedy_insert_card_le {t' f : Fin m → ℝ} {h : ℕ} (hh : 1 ≤ h) (k : Fin m) :
    IsCardFeasible h (insert k (almaGreedyPortfolio t' f (h - 1))) := by
  rw [isCardFeasible_iff]
  calc (insert k (almaGreedyPortfolio t' f (h - 1))).card
      ≤ (almaGreedyPortfolio t' f (h - 1)).card + 1 := Finset.card_insert_le _ _
    _ ≤ (h - 1) + 1 := Nat.add_le_add_right (almaGreedyPortfolio_isCardFeasible t' f (h - 1)) 1
    _ = h := Nat.sub_add_cancel hh

/-- **Theorem (Optimal portfolio valuation concave in `h`, Section 3.4)**:
`v(\mathcal{X}_{h+1}) - v(\mathcal{X}_h) \le v(\mathcal{X}_h) - v(\mathcal{X}_{h-1})`
for all `1 ≤ h` (including `h = 2, ..., m - 1`). -/
theorem almaOptimalVal_concave {t₀ : ℝ} {t f : Fin m → ℝ}
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (ht : ∀ j, t₀ ≤ t j) {h : ℕ} (hh : 1 ≤ h) :
    almaOptimalVal t₀ t f (h + 1) - almaOptimalVal t₀ t f h ≤
      almaOptimalVal t₀ t f h - almaOptimalVal t₀ t f (h - 1) := by
  let t' : Fin m → ℝ := fun j ↦ t j - t₀
  let X : ℕ → Finset (Fin m) := fun n ↦ almaGreedyPortfolio t' f n
  rw [almaOptimalVal_eq_almaGreedy t₀ hf ht (h + 1), almaOptimalVal_eq_almaGreedy t₀ hf ht h,
    almaOptimalVal_eq_almaGreedy t₀ hf ht (h - 1)]
  by_cases hhm : h + 1 ≤ m
  · obtain ⟨k, hk_not, hk_ins⟩ := exists_insert_succ_of_nested_lt (t' := t') (f := f) hhm
    have hsubmod := (portfolioVal_isSubmodular hf ht).marginalReturn_le_of_subset
      (almaGreedyPortfolio_mono t' f (Nat.sub_le h 1)) hk_not
    rw [marginalReturn_def, marginalReturn_def, ← hk_ins] at hsubmod
    linarith [(almaGreedyPortfolio_isCardOptimal t₀ hf ht h).2 _
      (almaGreedy_insert_card_le (t' := t') (f := f) hh k)]
  · rw [show almaGreedyPortfolio t' f (h + 1) = X h from
        almaGreedyPortfolio_eq_succ_of_le (by omega), sub_self]
    exact sub_nonneg.mpr (portfolioVal_monotone hf ht
      (almaGreedyPortfolio_mono t' f (Nat.sub_le h 1)))

/-- Equivalent midpoint concavity form
`v(\mathcal{X}_{h+1}) + v(\mathcal{X}_{h-1}) \le 2 v(\mathcal{X}_h)`. -/
theorem two_mul_almaOptimalVal_ge {t₀ : ℝ} {t f : Fin m → ℝ}
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (ht : ∀ j, t₀ ≤ t j) {h : ℕ} (hh : 1 ≤ h) :
    almaOptimalVal t₀ t f (h + 1) + almaOptimalVal t₀ t f (h - 1) ≤
      2 * almaOptimalVal t₀ t f h := by linarith [almaOptimalVal_concave hf ht hh]

private lemma portfolioVal_insert_cond {t f : Fin m → ℝ}
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (ht : ∀ j, 0 ≤ t j) {x : Fin m} {B : Finset (Fin m)}
    (hx : x ∉ B) :
    portfolioVal 0 t f (insert x B) = (1 - f x) * portfolioVal 0 t f B +
      f x * ∫ ω, max (t x) (portfolioUtilityRV 0 t (fun j ω ↦ ω j) B ω)
        ∂(canonicalMarketMeasure (fun j ↦ ⟨f j, hf j⟩)) := by
  let fI : Fin m → I := fun j ↦ ⟨f j, hf j⟩; let μ := canonicalMarketMeasure fI
  let U := portfolioUtilityRV 0 t (fun j (ω : Fin m → ℝ) ↦ ω j) B
  have hind := iIndepFun_eval_canonicalMarketMeasure fI
  have hlaw := hasLaw_eval_canonicalMarketMeasure fI
  have hIntMax : Integrable (fun ω ↦ max 0 (t x - U ω)) μ := by
    refine Integrable.mono' (integrable_const (t x))
      (measurable_const.max (measurable_const.sub
        (measurable_portfolioUtilityRV 0 t measurable_pi_apply B))).aestronglyMeasurable
      (ae_of_all μ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (le_max_left 0 _)]
    exact max_le (ht x) (sub_le_self (t x) (le_portfolioUtilityRV_base 0 t (fun j ω ↦ ω j) B ω))
  have hadd : (fun ω ↦ U ω + max 0 (t x - U ω)) = (fun ω ↦ max (t x) (U ω)) := by
    ext ω; rcases le_total (t x) (U ω) with h | h
    · rw [max_eq_left (sub_nonpos.mpr h), add_zero, max_eq_right h]
    · rw [max_eq_right (sub_nonneg.mpr h), add_sub_cancel, max_eq_left h]
  have hmarg := portfolioVal_insert_marginal hf ht hx
  have hval_B : ∫ ω, U ω ∂μ = portfolioVal 0 t f B := by
    simpa [portfolioValRV_def] using portfolioValRV_eq_portfolioVal hind hlaw le_rfl ht B
  rw [← hadd, integral_add (integrable_portfolioUtilityRV 0 t hlaw B) hIntMax, hval_B]; linarith

private lemma portfolioVal_insert_insert_add_le_elementary {t f : Fin m → ℝ}
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (ht : ∀ j, 0 ≤ t j)
    {x y : Fin m} {S : Finset (Fin m)} (hx : x ∉ S) (_hy : y ∉ S) (hxy : x ≠ y)
    (hyx : t y ≤ t x) :
    portfolioVal 0 t f (insert x (insert y S)) + portfolioVal 0 t f S ≤
      portfolioVal 0 t f (insert x S) + portfolioVal 0 t f (insert y S) := by
  let fI : Fin m → I := fun j ↦ ⟨f j, hf j⟩; let μ := canonicalMarketMeasure fI
  have h1 := portfolioVal_insert_cond hf ht (show x ∉ insert y S by simp [hx, hxy])
  have h2 := portfolioVal_insert_cond hf ht hx
  have hmax_ae :
      (fun ω ↦ max (t x) (portfolioUtilityRV 0 t (fun j ω ↦ ω j) (insert y S) ω)) =ᵐ[μ]
      (fun ω ↦ max (t x) (portfolioUtilityRV 0 t (fun j ω ↦ ω j) S ω)) := by
    filter_upwards [ae_zero_or_one_coord fI y] with ω hω
    rw [portfolioUtilityRV_insert]
    have htyZ : t y * ω y ≤ t x := by rcases hω with h | h <;> simp [h, hyx, ht x]
    rw [← max_assoc, max_eq_left htyZ]
  rw [integral_congr_ae hmax_ae] at h1
  have hmono_y := portfolioVal_monotone hf ht (Finset.subset_insert y S)
  nlinarith [(hf x).1]

/-- **Appendix A.1 elementary proof of discrete concavity**: proves
`2 * almaOptimalVal t₀ t f h ≥ almaOptimalVal t₀ t f (h + 1) + almaOptimalVal t₀ t f (h - 1)`
directly via conditional utility expansion without invoking `portfolioVal_isSubmodular`. -/
theorem almaOptimalVal_concave_elementary {t₀ : ℝ} {t f : Fin m → ℝ}
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (ht : ∀ j, t₀ ≤ t j) {h : ℕ} (hh : 1 ≤ h) :
    almaOptimalVal t₀ t f (h + 1) + almaOptimalVal t₀ t f (h - 1) ≤
      2 * almaOptimalVal t₀ t f h := by
  let t' : Fin m → ℝ := fun j ↦ t j - t₀
  have ht' : ∀ j, 0 ≤ t' j := fun j ↦ sub_nonneg.mpr (ht j)
  let X : ℕ → Finset (Fin m) := fun n ↦ almaGreedyPortfolio t' f n
  rw [almaOptimalVal_eq_almaGreedy t₀ hf ht (h + 1), almaOptimalVal_eq_almaGreedy t₀ hf ht h,
    almaOptimalVal_eq_almaGreedy t₀ hf ht (h - 1)]
  have hshift : ∀ n, portfolioVal t₀ t f (almaGreedyPortfolio t' f n) =
      portfolioVal 0 t' f (X n) + t₀ := fun n ↦ by
    have hsub := portfolioVal_sub_const t₀ t f t₀ (X n); rw [sub_self] at hsub; linarith
  rw [hshift (h + 1), hshift h, hshift (h - 1)]
  by_cases hhm : h + 1 ≤ m
  · obtain ⟨j, hj_not, hj_ins⟩ :=
      exists_insert_succ_of_nested_lt (t' := t') (f := f) (h := h - 1) (by omega)
    rw [Nat.sub_add_cancel hh] at hj_ins
    obtain ⟨k, hk_not, hk_ins⟩ := exists_insert_succ_of_nested_lt (t' := t') (f := f) (h := h) hhm
    rw [hj_ins] at hk_ins hk_not
    have hjk : j ≠ k := fun h ↦ hk_not (h ▸ Finset.mem_insert_self _ _)
    have hk_not_S : k ∉ X (h - 1) := fun hm ↦ hk_not (Finset.mem_insert_of_mem hm)
    have hopt_j : portfolioVal 0 t' f (insert k (X (h - 1))) ≤
        portfolioVal 0 t' f (insert j (X (h - 1))) := by
      rw [← hj_ins]
      exact (almaGreedyPortfolio_isCardOptimal_zero hf ht' h).2 _ (almaGreedy_insert_card_le hh k)
    have hadd_le : portfolioVal 0 t' f (insert k (insert j (X (h - 1)))) +
        portfolioVal 0 t' f (X (h - 1)) ≤ portfolioVal 0 t' f (insert j (X (h - 1))) +
          portfolioVal 0 t' f (insert k (X (h - 1))) := by
      rcases le_total (t' k) (t' j) with hkj | hjk_le
      · rw [Finset.insert_comm k j (X (h - 1))]
        exact portfolioVal_insert_insert_add_le_elementary hf ht' hj_not hk_not_S hjk hkj
      · rw [add_comm (portfolioVal 0 t' f (insert j _))]
        exact portfolioVal_insert_insert_add_le_elementary hf ht' hk_not_S hj_not hjk.symm hjk_le
    dsimp only [X]; rw [hk_ins, hj_ins]; linarith
  · have hmono : portfolioVal 0 t' f (X (h - 1)) ≤ portfolioVal 0 t' f (X h) :=
      portfolioVal_monotone hf ht' (almaGreedyPortfolio_mono t' f (Nat.sub_le h 1))
    dsimp only [X]; rw [almaGreedyPortfolio_eq_succ_of_le (by omega)]; linarith

end Concavity

/-! ### 7. Eight-School Numerical Benchmark (Section 3.5, Table 1) -/

section PlanetsBenchmark

/-- Utilities `t` for the 8-school benchmark of Section 3.5. -/
def planetsT : Fin 8 → ℝ := ![200, 250, 300, 350, 400, 450, 500, 550]
theorem planetsT_def : planetsT = ![200, 250, 300, 350, 400, 450, 500, 550] := rfl

/-- Admission probabilities `f` for the 8-school benchmark of Section 3.5. -/
noncomputable def planetsF : Fin 8 → ℝ :=
  ![39 / 100, 33 / 100, 24 / 100, 24 / 100, 5 / 100, 3 / 100, 10 / 100, 12 / 100]
theorem planetsF_def : planetsF =
    ![39 / 100, 33 / 100, 24 / 100, 24 / 100, 5 / 100, 3 / 100, 10 / 100, 12 / 100] := rfl

private lemma planets_step_aux (k : Fin 8) {C C' : Finset (Fin 8)} {t tNext : Fin 8 → ℝ}
    {X : List (Fin 8)} {V : List ℝ} {vNext : ℝ}
    (hk : k ∈ C) (hstrict : ∀ j ∈ C, j ≠ k → planetsF j * t j < planetsF k * t k)
    (hC' : C.erase k = C') (htNext : ∀ j, elimUtility (t k) (planetsF k) (t j) = tNext j)
    (hv : V.getLastD 0 + planetsF k * t k = vNext) :
    almaGreedyStep planetsF (C, t, X, V) = (C', tNext, X ++ [k], V ++ [vNext]) := by
  rw [almaGreedyStep_eq_of_lt hk hstrict, hC', hv]; congr 2; ext j; exact htNext j

private lemma planets_almaGreedyState_eight :
    (almaGreedyState planetsT planetsF 8).2.2.1 = [3, 1, 7, 0, 6, 2, 4, 5] ∧
      (almaGreedyState planetsT planetsF 8).2.2.2 =
        [84, 1467 / 10, 24387 / 125, 3594492 / 15625, 20128339 / 78125,
          549830941 / 1953125, 11280381629 / 39062500, 1148853268013 / 3906250000] := by
  let t₁ : Fin 8 → ℝ := ![152, 190, 228, 266, 316, 366, 416, 466]
  let t₂ : Fin 8 → ℝ :=
    ![2546 / 25, 1273 / 10, 1653 / 10, 2033 / 10, 2533 / 10, 3033 / 10, 3533 / 10, 4033 / 10]
  let t₃ : Fin 8 → ℝ := ![56012 / 625, 14003 / 125, 18183 / 125, 22363 / 125,
    27863 / 125, 33363 / 125, 38863 / 125, 44363 / 125]
  let t₄ : Fin 8 → ℝ := ![854183 / 15625, 1204258 / 15625, 1726758 / 15625, 2249258 / 15625,
    2936758 / 15625, 3624258 / 15625, 4311758 / 15625, 4999258 / 15625]
  let t₅ : Fin 8 → ℝ := ![7687647 / 156250, 5419161 / 78125, 7770411 / 78125, 10121661 / 78125,
    13215411 / 78125, 16309161 / 78125, 19402911 / 78125, 22840411 / 78125]
  let t₆ : Fin 8 → ℝ := ![146065293 / 3906250, 102964059 / 1953125, 147637809 / 1953125,
    206419059 / 1953125, 283762809 / 1953125, 361106559 / 1953125,
    438450309 / 1953125, 524387809 / 1953125]
  let t₇ : Fin 8 → ℝ := ![2775240567 / 78125000, 1956317121 / 39062500, 2805118371 / 39062500,
    3921962121 / 39062500, 5391493371 / 39062500, 6938368371 / 39062500,
    8485243371 / 39062500, 10203993371 / 39062500]
  have hs1 : almaGreedyState planetsT planetsF 1 =
      (({0, 1, 2, 4, 5, 6, 7} : Finset (Fin 8)), t₁, [3], [84]) := by
    rw [almaGreedyState_succ, almaGreedyState_zero]; exact planets_step_aux 3 (by decide)
      (fun j _ h ↦ by fin_cases j <;> simp_all <;> norm_num [planetsF, planetsT]) (by decide)
      (fun j ↦ by fin_cases j <;> norm_num [planetsF, planetsT, t₁])
      (by norm_num [planetsF, planetsT])
  have hs2 : almaGreedyState planetsT planetsF 2 =
      (({0, 2, 4, 5, 6, 7} : Finset (Fin 8)), t₂, [3, 1], [84, 1467 / 10]) := by
    rw [almaGreedyState_succ, hs1]; exact planets_step_aux 1 (by decide)
      (fun j _ h ↦ by fin_cases j <;> simp_all <;> norm_num [planetsF, t₁]) (by decide)
      (fun j ↦ by fin_cases j <;> norm_num [planetsF, t₁, t₂])
      (by norm_num [planetsF, t₁, List.getLastD])
  have hs3 : almaGreedyState planetsT planetsF 3 =
      (({0, 2, 4, 5, 6} : Finset (Fin 8)), t₃, [3, 1, 7], [84, 1467 / 10, 24387 / 125]) := by
    rw [almaGreedyState_succ, hs2]; exact planets_step_aux 7 (by decide)
      (fun j _ h ↦ by fin_cases j <;> simp_all <;> norm_num [planetsF, t₂]) (by decide)
      (fun j ↦ by fin_cases j <;> norm_num [planetsF, t₂, t₃])
      (by norm_num [planetsF, t₂, List.getLastD])
  have hs4 : almaGreedyState planetsT planetsF 4 = (({2, 4, 5, 6} : Finset (Fin 8)), t₄,
      [3, 1, 7, 0], [84, 1467 / 10, 24387 / 125, 3594492 / 15625]) := by
    rw [almaGreedyState_succ, hs3]; exact planets_step_aux 0 (by decide)
      (fun j _ h ↦ by fin_cases j <;> simp_all <;> norm_num [planetsF, t₃]) (by decide)
      (fun j ↦ by fin_cases j <;> norm_num [planetsF, t₃, t₄])
      (by norm_num [planetsF, t₃, List.getLastD])
  have hs5 : almaGreedyState planetsT planetsF 5 = (({2, 4, 5} : Finset (Fin 8)), t₅,
      [3, 1, 7, 0, 6], [84, 1467 / 10, 24387 / 125, 3594492 / 15625, 20128339 / 78125]) := by
    rw [almaGreedyState_succ, hs4]; exact planets_step_aux 6 (by decide)
      (fun j _ h ↦ by fin_cases j <;> simp_all <;> norm_num [planetsF, t₄]) (by decide)
      (fun j ↦ by fin_cases j <;> norm_num [planetsF, t₄, t₅])
      (by norm_num [planetsF, t₄, List.getLastD])
  have hs6 : almaGreedyState planetsT planetsF 6 = (({4, 5} : Finset (Fin 8)), t₆,
      [3, 1, 7, 0, 6, 2], [84, 1467 / 10, 24387 / 125, 3594492 / 15625,
        20128339 / 78125, 549830941 / 1953125]) := by
    rw [almaGreedyState_succ, hs5]; exact planets_step_aux 2 (by decide)
      (fun j _ h ↦ by fin_cases j <;> simp_all <;> norm_num [planetsF, t₅]) (by decide)
      (fun j ↦ by fin_cases j <;> norm_num [planetsF, t₅, t₆])
      (by norm_num [planetsF, t₅, List.getLastD])
  have hs7 : almaGreedyState planetsT planetsF 7 = (({5} : Finset (Fin 8)), t₇,
      [3, 1, 7, 0, 6, 2, 4], [84, 1467 / 10, 24387 / 125, 3594492 / 15625,
        20128339 / 78125, 549830941 / 1953125, 11280381629 / 39062500]) := by
    rw [almaGreedyState_succ, hs6]; exact planets_step_aux 4 (by decide)
      (fun j _ h ↦ by fin_cases j <;> simp_all; norm_num [planetsF, t₆]) (by decide)
      (fun j ↦ by fin_cases j <;> norm_num [planetsF, t₆, t₇])
      (by norm_num [planetsF, t₆, List.getLastD])
  have hs8 : almaGreedyState planetsT planetsF 8 =
      (∅, fun j ↦ elimUtility (t₇ 5) (planetsF 5) (t₇ j), [3, 1, 7, 0, 6, 2, 4, 5],
        [84, 1467 / 10, 24387 / 125, 3594492 / 15625, 20128339 / 78125,
          549830941 / 1953125, 11280381629 / 39062500, 1148853268013 / 3906250000]) := by
    rw [almaGreedyState_succ, hs7]; exact planets_step_aux 5 (by decide)
      (fun j hj h ↦ absurd (Finset.mem_singleton.mp hj) h) (by decide) (fun _ ↦ rfl)
      (by norm_num [planetsF, t₇, List.getLastD])
  exact ⟨by rw [hs8], by rw [hs8]⟩
/-- Section 3.5 benchmark: Algorithm 1 selects `[3, 1, 7, 0, 6, 2, 4, 5]` (1-indexed
`[4, 2, 8, 1, 7, 3, 5, 6]`). -/
theorem planets_almaGreedyList : almaGreedyList planetsT planetsF 8 = [3, 1, 7, 0, 6, 2, 4, 5] :=
  planets_almaGreedyState_eight.1
/-- Section 3.5 benchmark: exact cumulative valuations of Algorithm 1 across `h = 1, ..., 8`,
together with optimality across all limits `h`. -/
theorem planets_almaGreedyVals :
    almaGreedyVals planetsT planetsF 8 =
      [84, 1467 / 10, 24387 / 125, 3594492 / 15625, 20128339 / 78125,
        549830941 / 1953125, 11280381629 / 39062500, 1148853268013 / 3906250000] ∧
    (∀ h, IsCardOptimal 0 planetsT planetsF h (almaGreedyPortfolio planetsT planetsF h)) := by
  refine ⟨planets_almaGreedyState_eight.2, fun h ↦ almaGreedyPortfolio_isCardOptimal_zero ?_ ?_ h⟩
  · intro j; fin_cases j <;> norm_num [planetsF]
  · intro j; fin_cases j <;> norm_num [planetsT]
end PlanetsBenchmark

end Papers.arxiv_2205_01869
