module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Shattuck and Carl Wagner,
   "A Further Look at the Bayes Blind Spot", arXiv:2206.02068 (v1),
   https://arxiv.org/abs/2206.02068. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02068.Measure

/-!
# Terminated Stick-Breaking Measure on Finite State Spaces (`arXiv:2206.02068v1`, Section 5)

This module formalizes the finite-state remark in Section 5 Discussion of Mark Shattuck and
Carl Wagner, *A Further Look at the Bayes Blind Spot* (`arXiv:2206.02068v1`, lines 191–192):
terminating the recursive uniform stick-breaking procedure at step $n = |X|$ by setting
$X_{n-1} = 1 - \sum_{k=0}^{n-2} X_k = R_{n-1}$ yields a Borel probability measure
`finStickBreakingMeasure` on `l1ProbSimplex X` under which both `simplexBlindSpot p` and
`simplexBlindSpotFamily P` have probability `1`.

## Main declarations

- `finStickWeight`, `finStickBreakingFun`, `finStickBreakingMeasure`,
  `instIsProbabilityMeasureFinStickBreakingMeasure`,
  `finStickBreakingMeasure_simplexBlindSpot_eq_one`,
  `finStickBreakingMeasure_simplexBlindSpotFamily_eq_one`.

## Source correspondence

- **Terminated stick-breaking on finite $X$** (`main.tex`, lines 191–192):
  `finStickWeight`, `finStickBreakingFun`, `finStickBreakingMeasure`,
  `finStickBreakingMeasure_simplexBlindSpot_eq_one`,
  `finStickBreakingMeasure_simplexBlindSpotFamily_eq_one`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2206_02068

open ProbabilityTheory

/-- Extend a finite vector `u : Fin (m + 1) → I` by `0` to `ℕ → I`. -/
def liftFinToNat {m : ℕ} (u : Fin (m + 1) → I) (k : ℕ) : I :=
  if hk : k < m + 1 then u ⟨k, hk⟩ else 0

private lemma liftFinToNat_of_lt {m : ℕ} (u : Fin (m + 1) → I) {k : ℕ} (hk : k < m + 1) :
    liftFinToNat u k = u ⟨k, hk⟩ := by
  simp [liftFinToNat, hk]

/-- Terminated stick-breaking weights on `Fin (m + 2)` from `m + 1` uniform draws
`u : Fin (m + 1) → I`: $X_k = R_k u_k$ for $k < m + 1$ and $X_{m+1} = R_{m+1}$. -/
def finStickWeight (m : ℕ) (u : Fin (m + 1) → I) (j : Fin (m + 2)) : ℝ :=
  if j.1 < m + 1 then
    stickWeight (liftFinToNat u) j.1
  else
    stickRemainder (liftFinToNat u) (m + 1)

/-- Every terminated stick-breaking weight is nonnegative. -/
theorem finStickWeight_nonneg {m : ℕ} (u : Fin (m + 1) → I) (j : Fin (m + 2)) :
    0 ≤ finStickWeight m u j := by
  unfold finStickWeight
  split_ifs
  · exact stickWeight_nonneg _ _
  · exact stickRemainder_nonneg _ _

/-- The terminated stick-breaking weights on `Fin (m + 2)` sum to `1`. -/
theorem finStickWeight_hasSum {m : ℕ} (u : Fin (m + 1) → I) :
    HasSum (finStickWeight m u) 1 := by
  have hsum : ∑ j : Fin (m + 2), finStickWeight m u j = 1 := by
    simp_rw [finStickWeight]
    rw [Fin.sum_univ_castSucc]
    have hpref : (∑ i : Fin (m + 1),
        if (i.castSucc : Fin (m + 2)).1 < m + 1 then stickWeight (liftFinToNat u) i.1
        else stickRemainder (liftFinToNat u) (m + 1)) =
        ∑ k ∈ Finset.range (m + 1), stickWeight (liftFinToNat u) k := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [i.2]
    simp only [Fin.val_castSucc, Fin.val_last] at hpref ⊢
    rw [hpref]
    simp only [lt_irrefl (m + 1), ↓reduceIte]
    exact sum_stickWeight_add_stickRemainder (liftFinToNat u) (m + 1)
  simpa [hsum] using hasSum_fintype (finStickWeight m u)

/-- Continuous realization map `(Fin (m + 1) → I) → l1ProbSimplex (Fin (m + 2))` for the
terminated stick-breaking construction. -/
def finStickBreakingFun (m : ℕ) (u : Fin (m + 1) → I) : l1ProbSimplex (Fin (m + 2)) :=
  l1ProbSimplex.mkOfHasSum (finStickWeight m u) (finStickWeight_nonneg u) (finStickWeight_hasSum u)

private lemma continuous_liftFinToNat (m : ℕ) :
    Continuous (liftFinToNat (m := m)) := by
  rw [continuous_pi_iff]
  intro k
  by_cases hk : k < m + 1
  · have heq : (fun u : Fin (m + 1) → I ↦ liftFinToNat u k) = fun u ↦ u ⟨k, hk⟩ := by
      ext u : 1; exact liftFinToNat_of_lt u hk
    rw [heq]
    exact continuous_apply (⟨k, hk⟩ : Fin (m + 1))
  · have heq : (fun u : Fin (m + 1) → I ↦ liftFinToNat u k) = fun _ ↦ 0 := by
      ext u : 1; simp [liftFinToNat, hk]
    rw [heq]
    exact continuous_const

private lemma continuous_finStickWeight (m : ℕ) (j : Fin (m + 2)) :
    Continuous (fun u : Fin (m + 1) → I ↦ finStickWeight m u j) := by
  have hlift := continuous_liftFinToNat m
  have hrem (k : ℕ) : Continuous (fun u : Fin (m + 1) → I ↦ stickRemainder (liftFinToNat u) k) := by
    simp_rw [stickRemainder_def]
    fun_prop
  have hwt (k : ℕ) : Continuous (fun u : Fin (m + 1) → I ↦ stickWeight (liftFinToNat u) k) :=
    (hrem k).mul (continuous_subtype_val.comp ((continuous_apply k).comp hlift))
  unfold finStickWeight
  by_cases hj : j.1 < m + 1
  · simp only [hj, ↓reduceIte]; exact hwt j.1
  · simp only [hj, ↓reduceIte]; exact hrem (m + 1)

private lemma continuous_finStickBreakingFun (m : ℕ) : Continuous (finStickBreakingFun m) := by
  rw [continuous_induced_rng]
  have hsum_lp :
      ((↑) : l1ProbSimplex (Fin (m + 2)) → lp (fun _ : Fin (m + 2) ↦ ℝ) 1) ∘
        finStickBreakingFun m =
        fun u : Fin (m + 1) → I ↦
          ∑ j : Fin (m + 2),
            (finStickWeight m u j) •
              ((l1ProbSimplex.dirac j : l1ProbSimplex (Fin (m + 2))) :
                lp (fun _ : Fin (m + 2) ↦ ℝ) 1) := by
    ext u i
    simp only [Function.comp_apply, finStickBreakingFun, l1ProbSimplex.mkOfHasSum_apply,
      lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      l1ProbSimplex.dirac_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hsum_lp]
  have hwt := continuous_finStickWeight m
  fun_prop

/-- Terminated stick-breaking Borel probability measure on `l1ProbSimplex X` for any finite state
space `X` with `2 ≤ Fintype.card X` (`main.tex`, lines 191–192). -/
def finStickBreakingMeasure {X : Type*} [Fintype X] (hcard : 2 ≤ Fintype.card X) :
    Measure (l1ProbSimplex X) :=
  let m : ℕ := Fintype.card X - 2
  have hm : Fintype.card X = m + 2 := by omega
  let e : Fin (m + 2) ≃ X := (Fintype.equivFinOfCardEq hm).symm
  ((Measure.pi fun _ : Fin (m + 1) ↦ (volume : Measure I)).map (finStickBreakingFun m)).map
    (l1ProbSimplexCongr e)

/-- `finStickBreakingMeasure` is a probability measure on `l1ProbSimplex X`. -/
instance instIsProbabilityMeasureFinStickBreakingMeasure {X : Type*} [Fintype X]
    (hcard : 2 ≤ Fintype.card X) : IsProbabilityMeasure (finStickBreakingMeasure hcard) where
  measure_univ := by
    unfold finStickBreakingMeasure
    set m : ℕ := Fintype.card X - 2
    have hm : Fintype.card X = m + 2 := by omega
    set e : Fin (m + 2) ≃ X := (Fintype.equivFinOfCardEq hm).symm
    rw [Measure.map_apply (Homeomorph.measurable _) .univ, Set.preimage_univ,
      Measure.map_apply (continuous_finStickBreakingFun m).measurable .univ,
      Set.preimage_univ, measure_univ]

private lemma measurableSet_finSimplexBlindSpot {X : Type*} [Finite X]
    {p : l1ProbSimplex X} (hp : ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    MeasurableSet (simplexBlindSpot p) := by
  have hcompl : (simplexBlindSpot p)ᶜ =
      ⋃ x : X, ⋃ y : {y : X // x ≠ y},
        {q : l1ProbSimplex X |
          (q : lp (fun _ : X ↦ ℝ) 1) x / (p : lp (fun _ : X ↦ ℝ) 1) x =
          (q : lp (fun _ : X ↦ ℝ) 1) y.1 / (p : lp (fun _ : X ↦ ℝ) 1) y.1} := by
    ext q
    rw [Set.mem_compl_iff, mem_simplexBlindSpot_iff_injective hp, Function.Injective]
    push Not
    simp only [Set.mem_iUnion, Subtype.exists, Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun ⟨x, y, heq, hne⟩ ↦ ⟨x, y, hne, heq⟩, fun ⟨x, y, hne, heq⟩ ↦ ⟨x, y, heq, hne⟩⟩
  rw [← MeasurableSet.compl_iff, hcompl]
  exact MeasurableSet.iUnion fun x ↦ MeasurableSet.iUnion fun y ↦
    measurableSet_eq_fun ((l1ProbSimplex.measurable_apply x).div_const _)
      ((l1ProbSimplex.measurable_apply y.1).div_const _)

private lemma finStickBreakingMeasure_coll_null {m₀ : ℕ} {i j : Fin (m₀ + 2)} (hij : i < j)
    {c : ℝ} (hc : 0 < c) :
    (Measure.pi fun _ : Fin (m₀ + 1) ↦ (volume : Measure I))
      {u : Fin (m₀ + 1) → I | finStickWeight m₀ u i = c * finStickWeight m₀ u j} = 0 := by
  let π : Measure (Fin (m₀ + 1) → I) := Measure.pi fun _ : Fin (m₀ + 1) ↦ (volume : Measure I)
  let k₀ : Fin (m₀ + 1) := ⟨i.1, by omega⟩
  let E₀ : Set (Fin (m₀ + 1) → I) := {u | ∃ r : Fin i.1, (u ⟨r.1, by omega⟩ : ℝ) = 1}
  let E₁ : Set (Fin (m₀ + 1) → I) :=
    {u | (∀ r : Fin i.1, (u ⟨r.1, by omega⟩ : ℝ) ≠ 1) ∧
      finStickWeight m₀ u i = c * finStickWeight m₀ u j}
  have hsub : {u : Fin (m₀ + 1) → I | finStickWeight m₀ u i = c * finStickWeight m₀ u j} ⊆
      E₀ ∪ E₁ := by
    intro u hu
    by_cases h0 : ∃ r : Fin i.1, (u ⟨r.1, by omega⟩ : ℝ) = 1
    · exact Or.inl h0
    · push Not at h0
      exact Or.inr ⟨h0, hu⟩
  have hE₀ : π E₀ = 0 := by
    have heq : E₀ = ⋃ r : Fin i.1, {u : Fin (m₀ + 1) → I | u ⟨r.1, by omega⟩ = 1} := by
      ext u
      simp only [E₀, Set.mem_ofPred_eq, Set.mem_iUnion]
      exact exists_congr fun r ↦ ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    rw [heq, measure_iUnion_null fun r ↦ Measure.pi_hyperplane _ _ 1]
  have hE₁_meas : MeasurableSet E₁ := by
    have h0_meas : MeasurableSet {u : Fin (m₀ + 1) → I |
        ∀ r : Fin i.1, (u ⟨r.1, by omega⟩ : ℝ) ≠ 1} := by
      have heq : {u : Fin (m₀ + 1) → I | ∀ r : Fin i.1, (u ⟨r.1, by omega⟩ : ℝ) ≠ 1} =
          ⋂ r : Fin i.1, {u : Fin (m₀ + 1) → I | (u ⟨r.1, by omega⟩ : ℝ) ≠ 1} := by
        ext u; simp
      rw [heq]
      exact MeasurableSet.iInter fun r ↦
        (isClosed_singleton.preimage
          (continuous_subtype_val.comp (continuous_apply _))).measurableSet.compl
    exact h0_meas.inter (measurableSet_eq_fun (continuous_finStickWeight m₀ i).measurable
      (measurable_const.mul (continuous_finStickWeight m₀ j).measurable))
  have hE₁ : π E₁ = 0 := by
    let f : (Fin (m₀ + 1) → I) → ℝ≥0∞ := E₁.indicator (fun _ ↦ 1)
    have hf : Measurable f := measurable_const.indicator hE₁_meas
    let u₀ : Fin (m₀ + 1) → I := fun _ ↦ 0
    have hslice : ∀ u : Fin (m₀ + 1) → I, ∫⁻ t : I, f (Function.update u k₀ t) ∂volume = 0 := by
      intro u
      by_cases h0 : ∃ r : Fin i.1, (u ⟨r.1, by omega⟩ : ℝ) = 1
      · have hzero : ∀ t : I, f (Function.update u k₀ t) = 0 := by
          intro t
          apply Set.indicator_of_notMem
          simp only [E₁, Set.mem_ofPred_eq, not_and]
          intro hall
          obtain ⟨r, hr⟩ := h0
          have hne_k : (⟨r.1, by omega⟩ : Fin (m₀ + 1)) ≠ k₀ := by
            intro heq; have := congrArg Fin.val heq; dsimp [k₀] at this; omega
          exact absurd (by simpa [Function.update_of_ne hne_k] using hr) (hall r)
        simp [hzero]
      · push Not at h0
        have hrem_pos : 0 < stickRemainder (liftFinToNat u) i.1 := by
          rw [stickRemainder_def]
          refine Finset.prod_pos fun k hk ↦ ?_
          have hk_lt : k < i.1 := Finset.mem_range.mp hk
          rw [liftFinToNat_of_lt u (by omega)]
          have hne := h0 ⟨k, hk_lt⟩
          have hle := (u ⟨k, by omega⟩).2.2
          linarith [lt_of_le_of_ne hle hne]
        let w : ℝ :=
          if j.1 < m₀ + 1 then
            (∏ k ∈ Finset.Ioo i.1 j.1, (1 - (liftFinToNat u k : ℝ))) * (liftFinToNat u j.1 : ℝ)
          else
            ∏ k ∈ Finset.Ioo i.1 (m₀ + 1), (1 - (liftFinToNat u k : ℝ))
        have hw : 0 ≤ w := by
          dsimp [w]
          split_ifs
          · refine mul_nonneg (Finset.prod_nonneg fun k _ ↦ ?_) (liftFinToNat u j.1).2.1
            linarith [(liftFinToNat u k).2.2]
          · refine Finset.prod_nonneg fun k _ ↦ ?_
            linarith [(liftFinToNat u k).2.2]
        have hden : 0 < 1 + c * w := by positivity
        let r₀ : ℝ := c * w / (1 + c * w)
        have hr₀_mem : r₀ ∈ Set.Icc (0 : ℝ) 1 := by
          refine ⟨div_nonneg (mul_nonneg hc.le hw) hden.le, ?_⟩
          rw [div_le_one hden]; linarith
        let t₀ : I := ⟨r₀, hr₀_mem⟩
        have hsub_t : {t : I | Function.update u k₀ t ∈ E₁} ⊆ {t₀} := by
          intro t ht
          have heq := ht.2
          have hlift_upd : liftFinToNat (Function.update u k₀ t) =
              Function.update (liftFinToNat u) i.1 t := by
            ext k
            by_cases hki : k = i.1
            · subst hki
              rw [liftFinToNat_of_lt _ (by omega), Function.update_self, Function.update_self]
            · rw [Function.update_of_ne hki]
              by_cases hk : k < m₀ + 1
              · rw [liftFinToNat_of_lt _ hk, liftFinToNat_of_lt _ hk]
                have hne_k : (⟨k, hk⟩ : Fin (m₀ + 1)) ≠ k₀ := by
                  intro heq'; exact hki (congrArg Fin.val heq')
                rw [Function.update_of_ne hne_k]
              · simp [liftFinToNat, hk]
          unfold finStickWeight at heq
          rw [ite_eq_left (show i.1 < m₀ + 1 by omega), hlift_upd, stickWeight_def,
            Function.update_self] at heq
          have hrem_i : stickRemainder (Function.update (liftFinToNat u) i.1 t) i.1 =
              stickRemainder (liftFinToNat u) i.1 := by
            refine Finset.prod_congr rfl fun k hk ↦ ?_
            simp [Function.update_of_ne (ne_of_lt (Finset.mem_range.mp hk))]
          rw [hrem_i] at heq
          have hrhs :
              (if j.1 < m₀ + 1 then stickWeight (Function.update (liftFinToNat u) i.1 t) j.1
              else stickRemainder (Function.update (liftFinToNat u) i.1 t) (m₀ + 1)) =
              stickRemainder (liftFinToNat u) i.1 * (1 - (t : ℝ)) * w := by
            dsimp [w]
            split_ifs with hj
            · have hsplit : Finset.range j.1 =
                  insert i.1 (Finset.range i.1 ∪ Finset.Ioo i.1 j.1) := by
                ext k
                simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Ioo]
                omega
              have hnotmem : i.1 ∉ Finset.range i.1 ∪ Finset.Ioo i.1 j.1 := by simp
              have hdisj : Disjoint (Finset.range i.1) (Finset.Ioo i.1 j.1) := by
                rw [Finset.disjoint_left]; intro k hk1 hk2
                simp only [Finset.mem_range] at hk1; simp only [Finset.mem_Ioo] at hk2; omega
              rw [stickWeight_def, stickRemainder_def, stickRemainder_def]
              rw [hsplit, Finset.prod_insert hnotmem, Finset.prod_union hdisj,
                Function.update_self, Function.update_of_ne (Fin.val_ne_of_ne hij.ne')]
              have h1 :
                  (∏ k ∈ Finset.range i.1,
                    (1 - (Function.update (liftFinToNat u) i.1 t k : ℝ))) =
                    ∏ k ∈ Finset.range i.1, (1 - (liftFinToNat u k : ℝ)) :=
                Finset.prod_congr rfl fun k hk ↦ by
                  simp [Function.update_of_ne (ne_of_lt (Finset.mem_range.mp hk))]
              have h2 :
                  (∏ k ∈ Finset.Ioo i.1 j.1,
                    (1 - (Function.update (liftFinToNat u) i.1 t k : ℝ))) =
                    ∏ k ∈ Finset.Ioo i.1 j.1, (1 - (liftFinToNat u k : ℝ)) :=
                Finset.prod_congr rfl fun k hk ↦ by
                  simp [Function.update_of_ne (ne_of_gt (Finset.mem_Ioo.mp hk).1)]
              rw [h1, h2]; ring
            · have hsplit : Finset.range (m₀ + 1) =
                  insert i.1 (Finset.range i.1 ∪ Finset.Ioo i.1 (m₀ + 1)) := by
                ext k
                simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Ioo]
                omega
              have hnotmem : i.1 ∉ Finset.range i.1 ∪ Finset.Ioo i.1 (m₀ + 1) := by simp
              have hdisj : Disjoint (Finset.range i.1) (Finset.Ioo i.1 (m₀ + 1)) := by
                rw [Finset.disjoint_left]; intro k hk1 hk2
                simp only [Finset.mem_range] at hk1; simp only [Finset.mem_Ioo] at hk2; omega
              rw [stickRemainder_def, stickRemainder_def]
              rw [hsplit, Finset.prod_insert hnotmem, Finset.prod_union hdisj, Function.update_self]
              have h1 :
                  (∏ k ∈ Finset.range i.1,
                    (1 - (Function.update (liftFinToNat u) i.1 t k : ℝ))) =
                    ∏ k ∈ Finset.range i.1, (1 - (liftFinToNat u k : ℝ)) :=
                Finset.prod_congr rfl fun k hk ↦ by
                  simp [Function.update_of_ne (ne_of_lt (Finset.mem_range.mp hk))]
              have h2 :
                  (∏ k ∈ Finset.Ioo i.1 (m₀ + 1),
                    (1 - (Function.update (liftFinToNat u) i.1 t k : ℝ))) =
                    ∏ k ∈ Finset.Ioo i.1 (m₀ + 1), (1 - (liftFinToNat u k : ℝ)) :=
                Finset.prod_congr rfl fun k hk ↦ by
                  simp [Function.update_of_ne (ne_of_gt (Finset.mem_Ioo.mp hk).1)]
              rw [h1, h2]; ring
          rw [hrhs] at heq
          have hlin : (t : ℝ) = c * ((1 - (t : ℝ)) * w) :=
            mul_left_cancel₀ hrem_pos.ne' (by linarith)
          have htr : (t : ℝ) = r₀ := by
            rw [eq_div_iff hden.ne']; linarith
          exact Set.mem_singleton_iff.mpr (Subtype.ext htr)
        have hnull : volume {t : I | Function.update u k₀ t ∈ E₁} = 0 :=
          measure_mono_null hsub_t (measure_singleton t₀)
        have hpre : (fun t : I ↦ f (Function.update u k₀ t)) =
            {t : I | Function.update u k₀ t ∈ E₁}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
          ext t; simp [f, Set.indicator]
        have hupd_meas : Measurable (Function.update u k₀) := by
          rw [measurable_pi_iff]
          intro k
          by_cases hkk : k = k₀
          · subst hkk; simp only [Function.update_self]; exact measurable_id
          · simp [Function.update_of_ne hkk, measurable_const]
        have hm_t : MeasurableSet {t : I | Function.update u k₀ t ∈ E₁} :=
          hE₁_meas.preimage hupd_meas
        rw [hpre, lintegral_indicator_const hm_t 1, one_mul, hnull]
    calc
      π E₁ = ∫⁻ u, f u ∂π := by
          rw [show f = E₁.indicator (fun _ ↦ (1 : ℝ≥0∞)) from rfl,
            lintegral_indicator_const hE₁_meas 1, one_mul]
      _ = (∫⋯∫⁻_Finset.univ, f ∂fun _ : Fin (m₀ + 1) ↦ (volume : Measure I)) u₀ :=
          lintegral_eq_lmarginal_univ u₀
      _ = (∫⋯∫⁻_(Finset.univ.erase k₀),
            (fun u ↦ ∫⁻ t : I, f (Function.update u k₀ t) ∂volume)
            ∂fun _ : Fin (m₀ + 1) ↦ (volume : Measure I)) u₀ := by
          rw [lmarginal_erase' _ hf (Finset.mem_univ k₀)]
      _ = 0 := by simp [hslice, lmarginal]
  exact measure_mono_null hsub (measure_union_null hE₀ hE₁)

/-- For any finite state space `X` with `2 ≤ Fintype.card X`, the Bayes blind spot
`simplexBlindSpot p` of any strictly positive prior `p` has probability `1` under
`finStickBreakingMeasure hcard`. -/
theorem finStickBreakingMeasure_simplexBlindSpot_eq_one {X : Type*} [Fintype X]
    (hcard : 2 ≤ Fintype.card X) {p : l1ProbSimplex X}
    (hp : ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    finStickBreakingMeasure hcard (simplexBlindSpot p) = 1 := by
  have hmeas_bs : MeasurableSet (simplexBlindSpot p) := measurableSet_finSimplexBlindSpot hp
  rw [← prob_compl_eq_zero_iff hmeas_bs]
  have hae_meas : ∀ᵐ q ∂finStickBreakingMeasure hcard, q ∈ simplexBlindSpot p := by
    unfold finStickBreakingMeasure
    let m₀ : ℕ := Fintype.card X - 2
    have hm₀ : Fintype.card X = m₀ + 2 := by omega
    let e₀ : Fin (m₀ + 2) ≃ X := (Fintype.equivFinOfCardEq hm₀).symm
    have hcomp_meas : Measurable ((l1ProbSimplexCongr e₀) ∘ (finStickBreakingFun m₀)) :=
      (Homeomorph.measurable _).comp (continuous_finStickBreakingFun m₀).measurable
    rw [Measure.map_map (Homeomorph.measurable _) (continuous_finStickBreakingFun m₀).measurable]
    change ∀ᵐ q ∂((Measure.pi fun _ : Fin (m₀ + 1) ↦ (volume : Measure I)).map
      ((l1ProbSimplexCongr e₀) ∘ (finStickBreakingFun m₀))), q ∈ simplexBlindSpot p
    rw [ae_map_iff (p := fun q ↦ q ∈ simplexBlindSpot p) hcomp_meas.aemeasurable hmeas_bs]
    have hcoll : ∀ i j : Fin (m₀ + 2), i < j →
        ∀ᵐ u ∂(Measure.pi fun _ : Fin (m₀ + 1) ↦ (volume : Measure I)),
          finStickWeight m₀ u i ≠
            ((p : lp (fun _ : X ↦ ℝ) 1) (e₀ i) / (p : lp (fun _ : X ↦ ℝ) 1) (e₀ j)) *
              finStickWeight m₀ u j := by
      intro i j hij
      rw [ae_iff]; push Not
      exact finStickBreakingMeasure_coll_null hij (div_pos (hp (e₀ i)) (hp (e₀ j)))
    have hall : ∀ᵐ u ∂(Measure.pi fun _ : Fin (m₀ + 1) ↦ (volume : Measure I)),
        ∀ i j : Fin (m₀ + 2), i < j →
          finStickWeight m₀ u i ≠
            ((p : lp (fun _ : X ↦ ℝ) 1) (e₀ i) / (p : lp (fun _ : X ↦ ℝ) 1) (e₀ j)) *
              finStickWeight m₀ u j := by
      refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
      by_cases hij : i < j
      · exact (hcoll i j hij).mono fun u hu _ ↦ hu
      · exact Filter.Eventually.of_forall fun _ hlt ↦ absurd hlt hij
    filter_upwards [hall] with u hneq
    rw [mem_simplexBlindSpot_iff_injective hp]
    intro x y hxy
    dsimp only [Function.comp_apply] at hxy
    apply e₀.symm.injective
    by_contra hne
    have hval (z : X) :
        ((l1ProbSimplexCongr e₀ (finStickBreakingFun m₀ u) : l1ProbSimplex X) :
          lp (fun _ : X ↦ ℝ) 1) z = finStickWeight m₀ u (e₀.symm z) := by
      rw [l1ProbSimplexCongr_apply]; rfl
    rw [hval x, hval y] at hxy
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmul : finStickWeight m₀ u (e₀.symm x) =
          ((p : lp (fun _ : X ↦ ℝ) 1) (e₀ (e₀.symm x)) /
            (p : lp (fun _ : X ↦ ℝ) 1) (e₀ (e₀.symm y))) * finStickWeight m₀ u (e₀.symm y) := by
        rw [e₀.apply_symm_apply, e₀.apply_symm_apply]
        rw [div_eq_div_iff (hp x).ne' (hp y).ne'] at hxy
        rw [div_mul_eq_mul_div, eq_div_iff (hp y).ne']
        linarith
      exact hneq (e₀.symm x) (e₀.symm y) hlt hmul
    · have hmul : finStickWeight m₀ u (e₀.symm y) =
          ((p : lp (fun _ : X ↦ ℝ) 1) (e₀ (e₀.symm y)) /
            (p : lp (fun _ : X ↦ ℝ) 1) (e₀ (e₀.symm x))) * finStickWeight m₀ u (e₀.symm x) := by
        rw [e₀.apply_symm_apply, e₀.apply_symm_apply]
        rw [div_eq_div_iff (hp x).ne' (hp y).ne'] at hxy
        rw [div_mul_eq_mul_div, eq_div_iff (hp x).ne']
        linarith
      exact hneq (e₀.symm y) (e₀.symm x) hgt hmul
  rwa [ae_iff] at hae_meas

/-- For any finite state space `X` with `2 ≤ Fintype.card X` and any countable family `P` of
strictly positive priors, `simplexBlindSpotFamily P` has probability `1` under
`finStickBreakingMeasure hcard`. -/
theorem finStickBreakingMeasure_simplexBlindSpotFamily_eq_one {X : Type*} [Fintype X]
    (hcard : 2 ≤ Fintype.card X) {P : Set (l1ProbSimplex X)} (hPct : P.Countable)
    (hpos : ∀ p ∈ P, ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    finStickBreakingMeasure hcard (simplexBlindSpotFamily P) = 1 := by
  have hmeas_fam : MeasurableSet (simplexBlindSpotFamily P) :=
    MeasurableSet.biInter hPct fun p hpP ↦ measurableSet_finSimplexBlindSpot (hpos p hpP)
  rw [← prob_compl_eq_zero_iff hmeas_fam]
  have heq : (simplexBlindSpotFamily P)ᶜ = ⋃ p ∈ P, (simplexBlindSpot p)ᶜ := by
    ext q
    simp only [Set.mem_compl_iff, mem_simplexBlindSpotFamily_iff, Set.mem_iUnion, exists_prop]
    push Not
    rfl
  rw [heq, measure_biUnion_null_iff hPct]
  intro p hpP
  rw [prob_compl_eq_zero_iff (measurableSet_finSimplexBlindSpot (hpos p hpP))]
  exact finStickBreakingMeasure_simplexBlindSpot_eq_one hcard (hpos p hpP)

end Papers.arxiv_2206_02068

end
