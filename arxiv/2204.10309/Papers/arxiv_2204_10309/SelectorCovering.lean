module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinyoung Park, Huy Tuan Pham, "On a
   conjecture of Talagrand on selector processes and a consequence on positive empirical
   processes", arXiv:2204.10309, https://arxiv.org/abs/2204.10309. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10309.SelectorFragments

/-!
# Master Selector Covering Bound and Uniform-Slice Expectation Lower Bounds

This module formalizes the selector cover construction, the master covering cost inequality over bad
uniform $w$-subsets, and the uniform-slice selector expectation lower bounds of Jinyoung Park and
Huy Tuan Pham, *On a conjecture of Talagrand on selector processes and a consequence on positive
empirical processes* (`main.tex`), inside
`namespace Papers.arxiv_2204_10309` without `[DecidableEq X]` assumptions in public signatures:

1. **Selector covers and bad uniform $w$-subsets**: the finite cover
   `selectorCover τ ℱ lam W = {T(S, W) | S ∈ ℱ}` built from minimum $(S, W)$-fragments, the bad
   $w$-subset family `badUniformSubsets ℱ lam w`, and the master covering cost inequality
   `sum_badUniformSubsets_selectorCover_pow_le` with explicit exponent $c = 1 / 10$ (together with
   its existential-constant form `exists_selector_covering_cost_bound`).
2. **Uniform-slice selector expectation lower bounds and `[Nontrivial]` witnesses**: the guarded
   uniform-slice theorem `selector_uniformSubset_expectation_ge` under
   $\lfloor K |X| p \rfloor_+ \le |X|$, the unconditional clamped-slice theorem
   `selector_clamped_uniformSubset_expectation_ge` at slice size
   $\min(|X|, \lfloor K |X| p \rfloor_+)$, their existential-constant forms
   `exists_selector_uniformSubset_expectation_ge` and
   `exists_selector_clamped_uniformSubset_expectation_ge` with exact lower bound $10^{-11}$, the
   singleton-family non-$p$-smallness criterion `not_isPSmall_range_singleton_of_one_half_lt`, and
   concrete `[Nontrivial]` witnesses verifying joint hypothesis satisfiability.

## Main definitions

- `Papers.arxiv_2204_10309.selectorCover`: finite cover $\{T(S, W) \mid S \in \mathcal{F}\}$
  of minimum $(S, W)$-fragments.
- `Papers.arxiv_2204_10309.badUniformSubsets`: finite family of $w$-element subsets
  $W \subseteq X$ with $\sum_{i \in S \cap W} \lambda^S(i) < 10^{-10}$ for all
  $S \in \mathcal{F}$.

## Main results

- `Papers.arxiv_2204_10309.mem_selectorCover_iff`,
  `Papers.arxiv_2204_10309.selectorCover_empty`, `Papers.arxiv_2204_10309.coe_selectorCover`,
  `Papers.arxiv_2204_10309.isSetCover_selectorCover`,
  `Papers.arxiv_2204_10309.isSetCover_selectorCover_self`.
- `Papers.arxiv_2204_10309.mem_badUniformSubsets_iff`,
  `Papers.arxiv_2204_10309.coe_badUniformSubsets`.
- `Papers.arxiv_2204_10309.sum_badUniformSubsets_selectorCover_pow_le`,
  `Papers.arxiv_2204_10309.exists_selector_covering_cost_bound`.
- `Papers.arxiv_2204_10309.selector_uniformSubset_expectation_ge`,
  `Papers.arxiv_2204_10309.selector_clamped_uniformSubset_expectation_ge`,
  `Papers.arxiv_2204_10309.exists_selector_uniformSubset_expectation_ge`,
  `Papers.arxiv_2204_10309.exists_selector_clamped_uniformSubset_expectation_ge`.
- `Papers.arxiv_2204_10309.not_isPSmall_range_singleton_of_one_half_lt`,
  `Papers.arxiv_2204_10309.mem_selectorCover_singleton_fin_two`,
  `Papers.arxiv_2204_10309.not_mem_selectorCover_empty_fin_two`,
  `Papers.arxiv_2204_10309.mem_badUniformSubsets_empty_fin_two`,
  `Papers.arxiv_2204_10309.not_mem_badUniformSubsets_singleton_fin_two`,
  `Papers.arxiv_2204_10309.selector_clamped_uniformSubset_expectation_ge_pair_singletons_fin_two`,
  `Papers.arxiv_2204_10309.selector_uniformSubset_expectation_ge_singletons_fin`.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (`lines 326–332`): `selector_uniformSubset_expectation_ge`,
  `selector_clamped_uniformSubset_expectation_ge`,
  `exists_selector_uniformSubset_expectation_ge`,
  `exists_selector_clamped_uniformSubset_expectation_ge`.
- Section 2.2 (`lines 396–402, 550–600`): `selectorCover`,
  `isSetCover_selectorCover`, `isSetCover_selectorCover_self`, `badUniformSubsets`,
  `sum_badUniformSubsets_selectorCover_pow_le`, `exists_selector_covering_cost_bound`.

## Formalization notes

- In Theorem 1.5 (`main.tex:326–332`), sampling $\mathbf{W}$ uniformly from
  $\binom{X}{\lfloor K |X| p \rfloor}$ across all $0 < p < 1$ requires
  $\lfloor K |X| p \rfloor \le |X|$ (refuted without this guard by
  `Papers.arxiv_2204_10309.not_exists_const_unguarded_selector_uniformSubset_lower_bound` in
  `Papers.arxiv_2204_10309.Counterexamples`);
  we formalize both the explicitly guarded slice theorem `selector_uniformSubset_expectation_ge` and
  the unconditional clamped-slice theorem `selector_clamped_uniformSubset_expectation_ge` at size
  $\min(|X|, \lfloor K |X| p \rfloor_+)$.
-/

public section
noncomputable section

namespace Papers.arxiv_2204_10309

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset NNReal

/-! ### 1. Selector Cover, Bad Uniform Subsets, and Master Covering Cost Bound -/

section MasterCoveringLemma

variable {X : Type*} [Fintype X]

/-- The finite selector cover $\mathcal{U}(W) = \{T(S, W) \mid S \in \mathcal{F}\}$ formed by the
minimum $(S, W)$-fragments of all $S \in \mathcal{F}$. -/
def selectorCover (τ : ℕ) (ℱ : Set (Set X)) (lam : Set X → X → ℝ) (W : Set X) : Finset (Set X) := by
  classical
  exact (Set.toFinite ℱ).toFinset.image fun S ↦ minSelectorFragment τ ℱ lam S W

@[simp, grind =]
theorem mem_selectorCover_iff {τ : ℕ} {ℱ : Set (Set X)} {lam : Set X → X → ℝ} {W U : Set X} :
    U ∈ selectorCover τ ℱ lam W ↔ ∃ S ∈ ℱ, minSelectorFragment τ ℱ lam S W = U := by
  classical simp [selectorCover]

@[simp, grind =]
theorem selectorCover_empty (τ : ℕ) (lam : Set X → X → ℝ) (W : Set X) :
    selectorCover τ (∅ : Set (Set X)) lam W = ∅ := by
  ext U; simp

@[simp]
theorem coe_selectorCover (τ : ℕ) (ℱ : Set (Set X)) (lam : Set X → X → ℝ) (W : Set X) :
    (selectorCover τ ℱ lam W : Set (Set X)) = (fun S ↦ minSelectorFragment τ ℱ lam S W) '' ℱ := by
  ext U; simp

/-- `selectorCover τ ℱ lam W` covers the residual family
$\{S \setminus W \mid S \in \mathcal{F}\}$. -/
theorem isSetCover_selectorCover (τ : ℕ) (ℱ : Set (Set X)) (lam : Set X → X → ℝ) (W : Set X) :
    IsSetCover (selectorCover τ ℱ lam W : Set (Set X)) ((fun S ↦ S \ W) '' ℱ) := by
  rw [isSetCover_def]
  rintro _ ⟨S, hS, rfl⟩
  exact ⟨minSelectorFragment τ ℱ lam S W, mem_selectorCover_iff.mpr ⟨S, hS, rfl⟩,
    minSelectorFragment_subset_sdiff τ ℱ lam S W⟩

/-- `selectorCover τ ℱ lam W` covers $\mathcal{F}$. -/
theorem isSetCover_selectorCover_self (τ : ℕ) (ℱ : Set (Set X)) (lam : Set X → X → ℝ)
    (W : Set X) : IsSetCover (selectorCover τ ℱ lam W : Set (Set X)) ℱ :=
  (isSetCover_selectorCover τ ℱ lam W).of_forall_exists_subset fun S hS ↦
    ⟨S \ W, ⟨S, hS, rfl⟩, Set.sdiff_subset⟩

/-- The finite set of $w$-element subsets $W \subseteq X$ such that
$\sum_{i \in S \cap W} \lambda^S(i) < 10^{-10}$ for every $S \in \mathcal{F}$. -/
def badUniformSubsets (ℱ : Set (Set X)) (lam : Set X → X → ℝ) (w : ℕ) : Finset (Set X) := by
  classical
  exact (Finset.univ : Finset (Set X)).filter fun W ↦
    W.ncard = w ∧ ∀ S ∈ ℱ, ∑ i : X, (S ∩ W).indicator (lam S) i < (10 : ℝ) ^ (-10 : ℤ)

@[simp, grind =]
theorem mem_badUniformSubsets_iff {ℱ : Set (Set X)} {lam : Set X → X → ℝ} {w : ℕ} {W : Set X} :
    W ∈ badUniformSubsets ℱ lam w ↔
      W.ncard = w ∧ ∀ S ∈ ℱ, ∑ i : X, (S ∩ W).indicator (lam S) i < (10 : ℝ) ^ (-10 : ℤ) := by
  classical simp [badUniformSubsets]

@[simp]
theorem coe_badUniformSubsets (ℱ : Set (Set X)) (lam : Set X → X → ℝ) (w : ℕ) :
    (badUniformSubsets ℱ lam w : Set (Set X)) =
      {W : Set X | W.ncard = w ∧
        ∀ S ∈ ℱ, ∑ i : X, (S ∩ W).indicator (lam S) i < (10 : ℝ) ^ (-10 : ℤ)} := by
  ext W; simp

private lemma isSelectorFeasible_congr_profile {τ b : ℕ} (hb : b ≤ τ) {ℱ : Set (Set X)}
    {lam : Set X → X → ℝ} {Z : Set X} {s₁ s₂ : ℕ → ℕ} {t : ℕ} {S' : Set X}
    (hs : ∀ j < b + 1, s₁ j = s₂ j) :
    IsSelectorFeasible τ ℱ lam Z (b : ℤ) s₁ t S' ↔
      IsSelectorFeasible τ ℱ lam Z (b : ℤ) s₂ t S' := by
  simp only [isSelectorFeasible_def, filter_range_le_nat hb]
  have hsum : ∑ j ∈ Finset.range (b + 1), (s₁ j : ℝ) = ∑ j ∈ Finset.range (b + 1), (s₂ j : ℝ) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hs j (Finset.mem_range.mp hj)]
  have hall : (∀ j : ℕ, (j : ℤ) ≤ (b : ℤ) → selectorScaleCard lam S' j = s₁ j) ↔
      (∀ j : ℕ, (j : ℤ) ≤ (b : ℤ) → selectorScaleCard lam S' j = s₂ j) :=
    forall_congr' fun j ↦ imp_congr_right fun hj ↦ by rw [hs j (by omega)]
  rw [hsum, hall]

private lemma choose_add_mul_pow_le {n w t : ℕ} {p J : ℝ} (hp : 0 ≤ p) (hJ : 0 < J)
    (hw : (w : ℝ) = J * (n : ℝ) * p) :
    (n.choose (w + t) : ℝ) * p ^ t ≤ (n.choose w : ℝ) * (J ^ t)⁻¹ := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases hw0 : w = 0
    · subst hw0; simp only [CharP.cast_eq_zero] at hw
      have hnp : n = 0 ∨ p = 0 := by
        rcases mul_eq_zero.mp hw.symm with hJn | hp0
        · exact Or.inl (by exact_mod_cast (mul_eq_zero.mp hJn).resolve_left hJ.ne')
        · exact Or.inr hp0
      have h0 : (n.choose (0 + (t + 1)) : ℝ) * p ^ (t + 1) = 0 := by
        rcases hnp with rfl | rfl <;> simp
      rw [h0]; positivity
    · have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hw0)
      have hch_real :
          (n.choose (w + t + 1) : ℝ) * (w : ℝ) ≤ (n.choose (w + t) : ℝ) * (n : ℝ) := by
        exact_mod_cast ((Nat.mul_le_mul_left _ (by omega : w ≤ w + t + 1)).trans
          ((Nat.choose_succ_right_eq n (w + t)).le.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))))
      have hnp_eq : (n : ℝ) * p = (w : ℝ) * J⁻¹ := by field_simp [hJ.ne']; linarith [hw]
      have hstep : (n.choose (w + (t + 1)) : ℝ) * p ^ (t + 1) * (w : ℝ) ≤
          (n.choose w : ℝ) * (J ^ (t + 1))⁻¹ * (w : ℝ) := by
        calc (n.choose (w + (t + 1)) : ℝ) * p ^ (t + 1) * (w : ℝ)
            = ((n.choose (w + t + 1) : ℝ) * (w : ℝ)) * (p ^ t * p) := by rw [← Nat.add_assoc]; ring
          _ ≤ ((n.choose (w + t) : ℝ) * p ^ t) * ((n : ℝ) * p) := by
              have := mul_le_mul_of_nonneg_right hch_real (show 0 ≤ p ^ t * p by positivity)
              linarith
          _ ≤ ((n.choose w : ℝ) * (J ^ t)⁻¹) * ((n : ℝ) * p) :=
              mul_le_mul_of_nonneg_right ih (by positivity)
          _ = (n.choose w : ℝ) * (J ^ (t + 1))⁻¹ * (w : ℝ) := by
              rw [hnp_eq, pow_succ, mul_inv]; ring
      exact le_of_mul_le_mul_right hstep hw_pos

private lemma inv_pow_mul_two_pow_le {J : ℝ} (hJ : (10 : ℝ) ^ 16 ≤ J) {S_b t : ℕ}
    (ht1 : 1 ≤ t) (ht9 : 9 * S_b ≤ 10 * t) :
    (J ^ t)⁻¹ * (2 : ℝ) ^ S_b ≤ J ^ (-(1 / 10 : ℝ)) * ((10 : ℝ) ^ (-11 : ℤ)) ^ S_b := by
  have hJ0 : 0 < J := lt_of_lt_of_le (by positivity) hJ
  have hroot : J ^ (1 / 10 : ℝ) * ((10 : ℝ) ^ 12) ^ S_b ≤ J ^ t := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 10 ≠ 0) (by positivity) ?_
    have hrpow10 : (J ^ (1 / 10 : ℝ)) ^ (10 : ℕ) = J := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0.le]; norm_num
    calc (J ^ (1 / 10 : ℝ) * ((10 : ℝ) ^ 12) ^ S_b) ^ 10
        = J * (10 : ℝ) ^ (120 * S_b) := by
          rw [mul_pow, hrpow10, ← pow_mul, ← pow_mul]; congr 1; ring_nf
      _ ≤ J * (10 : ℝ) ^ (16 * (10 * t - 1)) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hJ0.le
      _ = J * ((10 : ℝ) ^ 16) ^ (10 * t - 1) := by rw [← pow_mul]
      _ ≤ J * J ^ (10 * t - 1) := by gcongr
      _ = (J ^ t) ^ 10 := by rw [← pow_succ', ← pow_mul]; congr 1; omega
  have hinv : (J ^ t)⁻¹ ≤ J ^ (-(1 / 10 : ℝ)) * ((10 : ℝ) ^ (-12 : ℤ)) ^ S_b := by
    rw [Real.rpow_neg hJ0.le, show (10 : ℝ) ^ (-12 : ℤ) = ((10 : ℝ) ^ 12)⁻¹ by norm_num,
      inv_pow, ← mul_inv]
    exact inv_anti₀ (by positivity) hroot
  calc (J ^ t)⁻¹ * (2 : ℝ) ^ S_b
      ≤ (J ^ (-(1 / 10 : ℝ)) * ((10 : ℝ) ^ (-12 : ℤ)) ^ S_b) * (2 : ℝ) ^ S_b := by gcongr
    _ = J ^ (-(1 / 10 : ℝ)) * ((10 : ℝ) ^ (-12 : ℤ) * 2) ^ S_b := by rw [mul_assoc, ← mul_pow]
    _ ≤ J ^ (-(1 / 10 : ℝ)) * ((10 : ℝ) ^ (-11 : ℤ)) ^ S_b := by gcongr; norm_num

private noncomputable def selProfSet (b : ℕ) : Finset (Fin (b + 1) → ℕ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin (b + 1) ↦
    insert 0 ((Finset.range (b + 1)).image (100 ^ ·))).filter fun prof ↦
      0 < prof ⟨b, Nat.lt_succ_self b⟩ ∧ ∀ j : Fin (b + 1), IsLegalScaleCard j.1 (prof j)

private lemma card_selProfSet_le (b : ℕ) : (selProfSet b).card ≤ (b + 2) ^ (b + 1) := by
  classical
  let choices := insert (0 : ℕ) ((Finset.range (b + 1)).image (100 ^ ·))
  have hc : choices.card ≤ b + 2 := (Finset.card_insert_le _ _).trans (by
    have := Finset.card_image_le (f := (100 ^ ·)) (s := Finset.range (b + 1))
    rw [Finset.card_range] at this; omega)
  calc (selProfSet b).card
      ≤ ∏ _ : Fin (b + 1), choices.card :=
        (Finset.card_filter_le _ _).trans (Fintype.card_piFinset _).le
    _ = choices.card ^ (b + 1) := by simp
    _ ≤ (b + 2) ^ (b + 1) := Nat.pow_le_pow_left hc (b + 1)

private noncomputable def selASet (τ : ℕ) (ℱ : Set (Set X)) (lam : Set X → X → ℝ) (b : ℕ)
    (prof : Fin (b + 1) → ℕ) (t : ℕ) (Z : Set X) : Set X := by
  classical
  let extProf : ℕ → ℕ := fun j ↦ if hj : j < b + 1 then prof ⟨j, hj⟩ else 0
  exact if h : ∃ S' : Set X, IsSelectorFeasible τ ℱ lam Z (b : ℤ) extProf t S' then
    ⋃ j ∈ Finset.range (b + 1), selectorScaleSlice lam h.choose j
  else ∅

private lemma ncard_selASet_le (τ : ℕ) (ℱ : Set (Set X)) (lam : Set X → X → ℝ) (b : ℕ)
    (prof : Fin (b + 1) → ℕ) (t : ℕ) (Z : Set X) :
    (selASet τ ℱ lam b prof t Z).ncard ≤ ∑ j : Fin (b + 1), prof j := by
  classical
  dsimp [selASet]; split_ifs with h
  · rw [ncard_biUnion_selectorScaleSlice _ lam h.choose]
    have h1 : ∑ j : Fin (b + 1), prof j =
        ∑ j : Fin (b + 1), (if hj : j.1 < b + 1 then prof ⟨j.1, hj⟩ else 0) :=
      Finset.sum_congr rfl fun j _ ↦ by simp only [j.2, ↓reduceDIte]
    rw [h1, Fin.sum_univ_eq_sum_range (fun k ↦ if hk : k < b + 1 then prof ⟨k, hk⟩ else 0) (b + 1)]
    exact (Finset.sum_congr rfl fun j hj ↦ ((isSelectorFeasible_def _ _ _ _ _ _ _ _).mp
      h.choose_spec).2.1 j (by have := Finset.mem_range.mp hj; omega)).le
  · simp

private lemma selectorCover_pair_mem_target {τ w : ℕ} {ℱ : Set (Set X)} {lam : Set X → X → ℝ}
    (hsc : ∀ S ∈ ℱ, ∀ i ∈ S, ∃ j ≤ τ, lam S i = (100 : ℝ) ^ (-(j : ℤ)))
    (hlegal : ∀ S ∈ ℱ, ∀ j : ℕ, IsLegalScaleCard j (selectorScaleCard lam S j))
    (hlb : ∀ S ∈ ℱ, (100 : ℝ) ^ (-4 : ℤ) ≤ ∑ i : X, S.indicator (lam S) i)
    {W U : Set X} (hWbad : W ∈ badUniformSubsets ℱ lam w) (hUcov : U ∈ selectorCover τ ℱ lam W) :
    ∃ (b : ℕ) (prof : Fin (b + 1) → ℕ), b ≤ τ ∧ prof ∈ selProfSet b ∧
      1 ≤ U.ncard ∧ U.ncard ≤ ∑ j : Fin (b + 1), prof j ∧
      9 * (∑ j : Fin (b + 1), prof j) ≤ 10 * U.ncard ∧
      (W ∪ U).ncard = w + U.ncard ∧ U ⊆ selASet τ ℱ lam b prof U.ncard (W ∪ U) := by
  classical
  obtain ⟨hWcard, hWlt⟩ := mem_badUniformSubsets_iff.mp hWbad
  obtain ⟨S, hS, hTU⟩ := mem_selectorCover_iff.mp hUcov
  have hex_frag : ∃ b₀ U₀, IsSelectorFragment τ ℱ lam S W b₀ U₀ :=
    ⟨(τ : ℤ), S \ W, isSelectorFragment_sdiff hS (hsc S hS) W⟩
  have hfrag := (isSelectorFragment_def _ _ _ _ _ _ _).mp
    (isSelectorFragment_minSelectorFragment hex_frag)
  obtain ⟨b, hb_eq⟩ := Int.eq_ofNat_of_zero_le
    (minSelectorFragmentIndex_nonneg_of_bad hS hsc hlb hWlt)
  have hbτ : b ≤ τ := by have := hfrag.2.2.1; omega
  have hsb_pos := selectorScaleCard_pos_of_minSelectorFragmentIndex_eq hex_frag hb_eq
  let prof : Fin (b + 1) → ℕ := fun j ↦ selectorScaleCard lam S j.1
  have hprof_mem : prof ∈ selProfSet b := by
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ ?_, hsb_pos,
      fun j ↦ hlegal S hS j.1⟩
    by_cases h0 : selectorScaleCard lam S j.1 = 0
    · exact Finset.mem_insert.mpr (Or.inl h0)
    · obtain ⟨k, hkj, hkEq⟩ := (hlegal S hS j.1).exists_pow_le_of_pos (Nat.pos_of_ne_zero h0)
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr
        ⟨k, Finset.mem_range.mpr (by omega), hkEq.symm⟩))
  let extProf : ℕ → ℕ := fun j ↦ if hj : j < b + 1 then prof ⟨j, hj⟩ else 0
  have hcongr : ∀ Z' t' S', IsSelectorFeasible τ ℱ lam Z' (b : ℤ) extProf t' S' ↔
      IsSelectorFeasible τ ℱ lam Z' (b : ℤ) (selectorScaleCard lam S) t' S' :=
    fun _ _ _ ↦ isSelectorFeasible_congr_profile hbτ fun j hj ↦ by
      simp only [extProf, hj, ↓reduceDIte, prof]
  have hhas : ∃ S' : Set X, IsSelectorFeasible τ ℱ lam (W ∪ U) (b : ℤ) extProf U.ncard S' := by
    obtain ⟨S', hfeas⟩ := hfrag.2.2.2; rw [hb_eq, hTU] at hfeas
    exact ⟨S', (hcongr _ _ _).mpr hfeas⟩
  have hfeas_rep : IsSelectorFeasible τ ℱ lam (W ∪ minSelectorFragment τ ℱ lam S W)
      (minSelectorFragmentIndex τ ℱ lam S W) (selectorScaleCard lam S)
      (minSelectorFragment τ ℱ lam S W).ncard hhas.choose := by
    rw [hb_eq, hTU]; exact (hcongr _ _ _).mp hhas.choose_spec
  have hobsT := biUnion_selectorScaleSlice_sdiff_eq_minSelectorFragment hex_frag hfeas_rep
  rw [hb_eq, filter_range_le_nat hbτ, hTU] at hobsT
  have hU_subA : U ⊆ selASet τ ℱ lam b prof U.ncard (W ∪ U) := by
    simp only [selASet, extProf] at hhas ⊢
    rw [dite_eq_left hhas]; exact fun x hx ↦ (hobsT ▸ hx).1
  have hobsT' := nine_tenths_sum_le_ncard_minSelectorFragment hex_frag hfeas_rep
  rw [hb_eq, filter_range_le_nat hbτ, hTU] at hobsT'
  have hsum_prof : ∑ j : Fin (b + 1), prof j =
      ∑ j ∈ Finset.range (b + 1), selectorScaleCard lam S j :=
    Fin.sum_univ_eq_sum_range (selectorScaleCard lam S) (b + 1)
  have h9 : 9 * (∑ j, prof j) ≤ 10 * U.ncard := by
    have hreal : (9 : ℝ) * ((∑ j, prof j : ℕ) : ℝ) ≤ 10 * (U.ncard : ℝ) := by
      rw [hsum_prof, Nat.cast_sum]; linarith
    exact_mod_cast hreal
  have hprof_pos : 1 ≤ ∑ j, prof j := by
    have hle := Finset.single_le_sum (f := prof) (fun j _ ↦ Nat.zero_le (prof j))
      (Finset.mem_univ (⟨b, Nat.lt_succ_self b⟩ : Fin (b + 1)))
    have : 0 < prof ⟨b, Nat.lt_succ_self b⟩ := hsb_pos; omega
  have ht_le : U.ncard ≤ ∑ j, prof j :=
    (Set.ncard_le_ncard hU_subA (Set.toFinite _)).trans
      (ncard_selASet_le τ ℱ lam b prof U.ncard (W ∪ U))
  have hdisjWU : Disjoint W U := by
    rw [← hTU]; exact Set.disjoint_left.mpr fun x hxW hxT ↦ (hfrag.1 hxT).2 hxW
  have hZ_card : (W ∪ U).ncard = w + U.ncard := by
    rw [Set.ncard_union_eq hdisjWU (Set.toFinite _) (Set.toFinite _), hWcard]
  exact ⟨b, prof, hbτ, hprof_mem, by omega, ht_le, h9, hZ_card, hU_subA⟩

private noncomputable def selZRange (w t : ℕ) : Finset (Set X) := by
  classical exact Finset.univ.filter fun Z : Set X ↦ Z.ncard = w + t

private noncomputable def selURange (τ : ℕ) (ℱ : Set (Set X))
    (lam : Set X → X → ℝ) (b : ℕ) (prof : Fin (b + 1) → ℕ) (t : ℕ) (Z : Set X) :
    Finset (Set X) := by
  classical exact Finset.univ.filter fun U : Set X ↦ U ⊆ selASet τ ℱ lam b prof t Z

private lemma selector_target_sum_le {τ w : ℕ} {p J : ℝ} {ℱ : Set (Set X)} {lam : Set X → X → ℝ}
    (hp : 0 ≤ p) (hJ : (10 : ℝ) ^ 16 ≤ J) (hw : (w : ℝ) = J * (Fintype.card X : ℝ) * p) :
    let tRange : ∀ b : ℕ, (Fin (b + 1) → ℕ) → Finset ℕ := fun _ prof ↦
      (Finset.Icc 1 (∑ j, prof j)).filter fun t ↦ 9 * (∑ j, prof j) ≤ 10 * t
    ∑ b ∈ Finset.range (τ + 1), ∑ prof ∈ selProfSet b, ∑ t ∈ tRange b prof,
        ∑ Z ∈ selZRange w t, ∑ _U ∈ selURange τ ℱ lam b prof t Z, p ^ t ≤
      J ^ (-(1 / 10 : ℝ)) * ((Fintype.card X).choose w : ℝ) := by
  classical
  intro tRange
  set n := Fintype.card X
  have hJ0 : 0 < J := lt_of_lt_of_le (by positivity) hJ
  have hZ_card : ∀ t : ℕ, (selZRange w t : Finset (Set X)).card = n.choose (w + t) := fun t ↦ by
    have hEq :
        ((selZRange w t : Finset (Set X)) : Set (Set X)) = {Z : Set X | Z.ncard = w + t} := by
      ext Z; simp [selZRange]
    rw [← Set.ncard_coe_finset, hEq, ncard_setOf_ncard_eq]
  have hU_card : ∀ b (prof : Fin (b + 1) → ℕ) t Z,
      (selURange τ ℱ lam b prof t Z).card ≤ 2 ^ (∑ j : Fin (b + 1), prof j) := fun b prof t Z ↦ by
    let Afin : Finset X := (Set.toFinite (selASet τ ℱ lam b prof t Z)).toFinset
    have hinj : (selURange τ ℱ lam b prof t Z).card ≤ Afin.powerset.card :=
      Finset.card_le_card_of_injOn (fun U ↦ (Set.toFinite U).toFinset)
        (fun U hU ↦ by
          have hsub : U ⊆ selASet τ ℱ lam b prof t Z := by
            simpa [selURange] using Finset.mem_coe.mp hU
          exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr fun x hx ↦
            (Set.Finite.mem_toFinset _).mpr (hsub ((Set.Finite.mem_toFinset _).mp hx))))
        fun U₁ _ U₂ _ hEq ↦ by simpa using congrArg (fun F : Finset X ↦ (F : Set X)) hEq
    rw [Finset.card_powerset] at hinj
    have hcardA : Afin.card ≤ ∑ j, prof j := by
      rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      exact ncard_selASet_le τ ℱ lam b prof t Z
    exact hinj.trans (Nat.pow_le_pow_right (by norm_num) hcardA)
  have hinner : ∀ b ∈ Finset.range (τ + 1),
      ∑ prof ∈ selProfSet b, ∑ t ∈ tRange b prof,
          ∑ Z ∈ selZRange w t, ∑ _U ∈ selURange τ ℱ lam b prof t Z, p ^ t ≤
        (J ^ (-(1 / 10 : ℝ)) * (n.choose w : ℝ)) *
          (if b < 6 then ((b + 2 : ℝ) ^ (b + 1)) * (10 : ℝ) ^ (-10 : ℤ)
           else ((10 : ℝ) ^ (-9 : ℤ)) ^ (b + 1)) := by
    intro b _
    have hprof_step : ∀ prof ∈ selProfSet b,
        ∑ t ∈ tRange b prof,
            ∑ Z ∈ selZRange w t, ∑ _U ∈ selURange τ ℱ lam b prof t Z, p ^ t ≤
          (J ^ (-(1 / 10 : ℝ)) * (n.choose w : ℝ)) *
            ((10 : ℝ) ^ (-10 : ℤ)) ^ (∑ j : Fin (b + 1), prof j) := by
      intro prof _; set S_b := ∑ j : Fin (b + 1), prof j
      have ht_step : ∀ t ∈ tRange b prof,
          ∑ Z ∈ selZRange w t, ∑ _U ∈ selURange τ ℱ lam b prof t Z, p ^ t ≤
            (J ^ (-(1 / 10 : ℝ)) * (n.choose w : ℝ)) * ((10 : ℝ) ^ (-11 : ℤ)) ^ S_b := by
        intro t ht; obtain ⟨htIcc, ht9⟩ := Finset.mem_filter.mp ht
        have hZU_le : ∑ Z ∈ selZRange w t, ∑ _U ∈ selURange τ ℱ lam b prof t Z, p ^ t ≤
            (n.choose (w + t) : ℝ) * (2 : ℝ) ^ S_b * p ^ t := by
          calc ∑ Z ∈ selZRange w t, ∑ _U ∈ selURange τ ℱ lam b prof t Z, p ^ t
              ≤ ∑ _Z ∈ selZRange w t, ((2 : ℝ) ^ S_b * p ^ t) :=
                Finset.sum_le_sum fun Z _ ↦ by
                  rw [Finset.sum_const, nsmul_eq_mul]
                  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hU_card b prof t Z)
                    (pow_nonneg hp t)
            _ = (n.choose (w + t) : ℝ) * (2 : ℝ) ^ S_b * p ^ t := by
                rw [Finset.sum_const, hZ_card t, nsmul_eq_mul, mul_assoc]
        calc ∑ Z ∈ selZRange w t, ∑ _U ∈ selURange τ ℱ lam b prof t Z, p ^ t
            ≤ ((n.choose (w + t) : ℝ) * p ^ t) * (2 : ℝ) ^ S_b := by linarith
          _ ≤ ((n.choose w : ℝ) * (J ^ t)⁻¹) * (2 : ℝ) ^ S_b :=
              mul_le_mul_of_nonneg_right (choose_add_mul_pow_le hp hJ0 hw) (by positivity)
          _ = (n.choose w : ℝ) * ((J ^ t)⁻¹ * (2 : ℝ) ^ S_b) := mul_assoc _ _ _
          _ ≤ (n.choose w : ℝ) * (J ^ (-(1 / 10 : ℝ)) * ((10 : ℝ) ^ (-11 : ℤ)) ^ S_b) :=
              mul_le_mul_of_nonneg_left
                (inv_pow_mul_two_pow_le hJ (Finset.mem_Icc.mp htIcc).1 ht9) (by positivity)
          _ = (J ^ (-(1 / 10 : ℝ)) * (n.choose w : ℝ)) * ((10 : ℝ) ^ (-11 : ℤ)) ^ S_b := by ring
      have ht_card : ((tRange b prof).card : ℝ) ≤ (2 : ℝ) ^ S_b := by
        have h1 : (tRange b prof).card ≤ S_b :=
          (Finset.card_filter_le _ _).trans (by simp : (Finset.Icc 1 S_b).card ≤ S_b)
        exact_mod_cast h1.trans Nat.lt_two_pow_self.le
      calc ∑ t ∈ tRange b prof,
              ∑ Z ∈ selZRange w t, ∑ _U ∈ selURange τ ℱ lam b prof t Z, p ^ t
          ≤ ∑ _t ∈ tRange b prof, (J ^ (-(1 / 10 : ℝ)) * (n.choose w : ℝ)) *
              ((10 : ℝ) ^ (-11 : ℤ)) ^ S_b := Finset.sum_le_sum ht_step
        _ = (J ^ (-(1 / 10 : ℝ)) * (n.choose w : ℝ)) *
              (((tRange b prof).card : ℝ) * ((10 : ℝ) ^ (-11 : ℤ)) ^ S_b) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (J ^ (-(1 / 10 : ℝ)) * (n.choose w : ℝ)) *
              (2 * (10 : ℝ) ^ (-11 : ℤ)) ^ S_b := by rw [mul_pow]; gcongr
        _ ≤ (J ^ (-(1 / 10 : ℝ)) * (n.choose w : ℝ)) * ((10 : ℝ) ^ (-10 : ℤ)) ^ S_b := by
            gcongr; norm_num
    calc ∑ prof ∈ selProfSet b, ∑ t ∈ tRange b prof,
            ∑ Z ∈ selZRange w t, ∑ _U ∈ selURange τ ℱ lam b prof t Z, p ^ t
        ≤ (J ^ (-(1 / 10 : ℝ)) * (n.choose w : ℝ)) *
            ∑ prof ∈ selProfSet b, ((10 : ℝ) ^ (-10 : ℤ)) ^ (∑ j : Fin (b + 1), prof j) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hprof_step
      _ ≤ (J ^ (-(1 / 10 : ℝ)) * (n.choose w : ℝ)) *
            (if b < 6 then ((b + 2 : ℝ) ^ (b + 1)) * (10 : ℝ) ^ (-10 : ℤ)
             else ((10 : ℝ) ^ (-9 : ℤ)) ^ (b + 1)) :=
          mul_le_mul_of_nonneg_left (sum_prof_pow_le (selProfSet b) (card_selProfSet_le b)
            fun prof hp' ↦ (Finset.mem_filter.mp hp').2) (by positivity)
  calc ∑ b ∈ Finset.range (τ + 1), ∑ prof ∈ selProfSet b, ∑ t ∈ tRange b prof,
          ∑ Z ∈ selZRange w t, ∑ _U ∈ selURange τ ℱ lam b prof t Z, p ^ t
      ≤ (J ^ (-(1 / 10 : ℝ)) * (n.choose w : ℝ)) * ∑ b ∈ Finset.range (τ + 1),
          (if b < 6 then ((b + 2 : ℝ) ^ (b + 1)) * (10 : ℝ) ^ (-10 : ℤ)
           else ((10 : ℝ) ^ (-9 : ℤ)) ^ (b + 1)) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hinner
    _ ≤ J ^ (-(1 / 10 : ℝ)) * (n.choose w : ℝ) := by
        simpa using mul_le_mul_of_nonneg_left (sum_scale_cost_le_one τ)
          (show 0 ≤ J ^ (-(1 / 10 : ℝ)) * (n.choose w : ℝ) by positivity)

/-- Master covering cost bound over bad $w$-subsets: when $p \ge 0$, $J \ge 10^{16}$,
$w = J |X| p$, and every $S \in \mathcal{F}$ has dyadic-100 scales at most $\tau$, legal scale
cardinalities, and total weight at least $100^{-4}$, the total $p$-cost of `selectorCover` summed
over all $W \in \mathrm{badUniformSubsets}\;\mathcal{F}\;\mathrm{lam}\;w$ is at most
$J^{-1/10} \binom{|X|}{w}$. -/
theorem sum_badUniformSubsets_selectorCover_pow_le {τ w : ℕ} {p J : ℝ}
    {ℱ : Set (Set X)} {lam : Set X → X → ℝ}
    (hp : 0 ≤ p) (hJ : (10 : ℝ) ^ 16 ≤ J) (hw : (w : ℝ) = J * (Fintype.card X : ℝ) * p)
    (hsc : ∀ S ∈ ℱ, ∀ i ∈ S, ∃ j ≤ τ, lam S i = (100 : ℝ) ^ (-(j : ℤ)))
    (hlegal : ∀ S ∈ ℱ, ∀ j : ℕ, IsLegalScaleCard j (selectorScaleCard lam S j))
    (hlb : ∀ S ∈ ℱ, (100 : ℝ) ^ (-4 : ℤ) ≤ ∑ i : X, S.indicator (lam S) i) :
    ∑ W ∈ badUniformSubsets ℱ lam w, ∑ U ∈ selectorCover τ ℱ lam W, p ^ U.ncard ≤
      J ^ (-(1 / 10 : ℝ)) * ((Fintype.card X).choose w : ℝ) := by
  classical
  let tRange : ∀ b : ℕ, (Fin (b + 1) → ℕ) → Finset ℕ := fun _ prof ↦
    (Finset.Icc 1 (∑ j, prof j)).filter fun t ↦ 9 * (∑ j, prof j) ≤ 10 * t
  let Dom : Finset (Σ _ : Set X, Set X) :=
    (badUniformSubsets ℱ lam w).sigma fun W ↦ selectorCover τ ℱ lam W
  let Entry := Σ b : ℕ, Σ _ : Fin (b + 1) → ℕ, Σ _ : ℕ, Σ _ : Set X, Set X
  let Target : Finset Entry :=
    (Finset.range (τ + 1)).sigma fun b ↦ (selProfSet b).sigma fun prof ↦
      (tRange b prof).sigma fun t ↦ (selZRange w t).sigma fun Z ↦
        selURange τ ℱ lam b prof t Z
  have hex_map : ∀ q ∈ Dom, ∃ e ∈ Target, e.2.2.1 = q.2.ncard ∧ e.2.2.2 = ⟨q.1 ∪ q.2, q.2⟩ := by
    rintro ⟨W, U⟩ hq
    obtain ⟨hWbad, hUcov⟩ : W ∈ badUniformSubsets ℱ lam w ∧ U ∈ selectorCover τ ℱ lam W :=
      Finset.mem_sigma.mp hq
    obtain ⟨b, prof, hbτ, hprof_mem, ht1, ht_le, h9, hZ_card, hU_subA⟩ :=
      selectorCover_pair_mem_target hsc hlegal hlb hWbad hUcov
    refine ⟨⟨b, prof, U.ncard, W ∪ U, U⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le hbτ), Finset.mem_sigma.mpr ⟨hprof_mem, Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, ht_le⟩, h9⟩,
          Finset.mem_sigma.mpr ⟨by simpa [selZRange] using hZ_card,
            by simpa [selURange] using hU_subA⟩⟩⟩⟩, rfl, rfl⟩
  choose f hf_mem hf_t hf_ZU using fun q (hq : q ∈ Dom) ↦ hex_map q hq
  let fMap : (Σ _ : Set X, Set X) → Entry := fun q ↦
    if hq : q ∈ Dom then f q hq else ⟨0, fun _ ↦ 0, 0, ∅, ∅⟩
  have hf_inj : Set.InjOn fMap Dom := by
    rintro ⟨W₁, U₁⟩ hq₁ ⟨W₂, U₂⟩ hq₂ hEq
    have hEq' : f ⟨W₁, U₁⟩ (Finset.mem_coe.mp hq₁) = f ⟨W₂, U₂⟩ (Finset.mem_coe.mp hq₂) := by
      simpa only [fMap, Finset.mem_coe.mp hq₁, Finset.mem_coe.mp hq₂, ↓reduceDIte] using hEq
    have hZU := (hf_ZU _ (Finset.mem_coe.mp hq₁)).symm.trans
      ((congrArg (·.2.2.2) hEq').trans (hf_ZU _ (Finset.mem_coe.mp hq₂)))
    have hU : U₁ = U₂ := congrArg Sigma.snd hZU; subst hU
    have hZ : W₁ ∪ U₁ = W₂ ∪ U₁ := congrArg Sigma.fst hZU
    have hrec : ∀ {W : Set X}, (⟨W, U₁⟩ : Σ _ : Set X, Set X) ∈ Dom → (W ∪ U₁) \ U₁ = W := by
      intro W hmem
      obtain ⟨_, S, _, hTU⟩ := (Finset.mem_sigma.mp hmem).imp_right mem_selectorCover_iff.mp
      dsimp only at hTU
      have hd : Disjoint W U₁ := by
        rw [← hTU]; exact Set.disjoint_left.mpr fun x hxW hxT ↦
          (minSelectorFragment_subset_sdiff τ ℱ lam S W hxT).2 hxW
      ext x; simp only [Set.mem_sdiff, Set.mem_union]
      exact ⟨fun ⟨h, hnot⟩ ↦ h.resolve_right hnot, fun h ↦ ⟨Or.inl h, Set.disjoint_left.mp hd h⟩⟩
    congr 1; rw [← hrec (Finset.mem_coe.mp hq₁), hZ, hrec (Finset.mem_coe.mp hq₂)]
  have hdom_sum : ∑ W ∈ badUniformSubsets ℱ lam w, ∑ U ∈ selectorCover τ ℱ lam W,
      p ^ U.ncard = ∑ q ∈ Dom, p ^ q.2.ncard := by
    simp [Dom, Finset.sum_sigma']
  have hle_T : ∑ q ∈ Dom, p ^ q.2.ncard ≤ ∑ e ∈ Target, p ^ e.2.2.1 := by
    rw [show ∑ q ∈ Dom, p ^ q.2.ncard = ∑ q ∈ Dom, p ^ (fMap q).2.2.1 from
      Finset.sum_congr rfl fun q hq ↦ by dsimp only [fMap]; rw [dite_eq_left hq, hf_t q hq],
      ← Finset.sum_image (f := fun e : Entry ↦ p ^ e.2.2.1) hf_inj]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he ↦ ?_) (fun _ _ _ ↦ pow_nonneg hp _)
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he; simpa [fMap, hq] using hf_mem q hq
  refine (hdom_sum.le.trans hle_T).trans ?_
  have htarget_eq : ∑ e ∈ Target, p ^ e.2.2.1 =
      ∑ b ∈ Finset.range (τ + 1), ∑ prof ∈ selProfSet b, ∑ t ∈ tRange b prof,
        ∑ Z ∈ selZRange (X := X) w t, ∑ _U ∈ selURange τ ℱ lam b prof t Z, p ^ t := by
    dsimp only [Target]
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun prof _ ↦ ?_
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_sigma]
  rw [htarget_eq]
  exact selector_target_sum_le hp hJ hw

/-- Existential-constant form of the master covering cost bound over bad uniform $w$-subsets:
there exists a universal constant $c > 0$ such that the total $p$-cost of `selectorCover` over all
bad $w$-subsets is at most $J^{-c} \binom{|X|}{w}$ whenever $J \ge 10^{16}$ and $w = J |X| p$. -/
theorem exists_selector_covering_cost_bound :
    ∃ c > (0 : ℝ), ∀ (X : Type*) [Fintype X] (τ w : ℕ) (p J : ℝ)
      (ℱ : Set (Set X)) (lam : Set X → X → ℝ),
      0 ≤ p → (10 : ℝ) ^ 16 ≤ J → (w : ℝ) = J * (Fintype.card X : ℝ) * p →
      (∀ S ∈ ℱ, ∀ i ∈ S, ∃ j ≤ τ, lam S i = (100 : ℝ) ^ (-(j : ℤ))) →
      (∀ S ∈ ℱ, ∀ j : ℕ, IsLegalScaleCard j (selectorScaleCard lam S j)) →
      (∀ S ∈ ℱ, (100 : ℝ) ^ (-4 : ℤ) ≤ ∑ i : X, S.indicator (lam S) i) →
      ∑ W ∈ badUniformSubsets ℱ lam w, ∑ U ∈ selectorCover τ ℱ lam W, p ^ U.ncard ≤
        J ^ (-c) * ((Fintype.card X).choose w : ℝ) :=
  ⟨1 / 10, by norm_num, fun _ _ _ _ _ _ _ _ hp hJ hw hsc hleg hlb ↦
    sum_badUniformSubsets_selectorCover_pow_le hp hJ hw hsc hleg hlb⟩

end MasterCoveringLemma

/-! ### 2. Uniform-Slice Selector Expectation Lower Bounds -/

section SelectorUniformExpectation

/-- Uniform-slice selector expectation lower bound with explicit constants: if
$K \ge 2 \cdot 10^{16}$, $p > 0$, $\lfloor K |X| p \rfloor_+ \le |X|$,
$\mathcal{F} \subseteq \mathcal{P}(X)$ is not
$p$-small, and each $S \in \mathcal{F}$ carries nonnegative weights of sum at least $1$, then the
expected supremum of $\sum_{i \in S \cap W} \lambda^S(i)$ for $W$ drawn from
`uniformSubsetMeasure X ⌊K * |X| * p⌋₊` is at least $\frac{1}{2} \cdot 10^{-10}$. -/
theorem selector_uniformSubset_expectation_ge {X : Type*} [Fintype X] {p K : ℝ}
    {ℱ : Set (Set X)} {lam : Set X → X → ℝ}
    (hK : 2 * (10 : ℝ) ^ 16 ≤ K) (hp : 0 < p)
    (hw_le : ⌊K * (Fintype.card X : ℝ) * p⌋₊ ≤ Fintype.card X)
    (hnot_small : ¬ IsPSmall p ℱ)
    (hlam_nn : ∀ S ∈ ℱ, ∀ i ∈ S, 0 ≤ lam S i)
    (hlam_lb : ∀ S ∈ ℱ, 1 ≤ ∑ i : X, S.indicator (lam S) i) :
    (1 / 2 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤
      ∫ W, sSup ((fun S ↦ ∑ i : X, (S ∩ W).indicator (lam S) i) '' ℱ)
        ∂uniformSubsetMeasure X ⌊K * (Fintype.card X : ℝ) * p⌋₊ := by
  classical
  let n := Fintype.card X
  let w := ⌊K * (n : ℝ) * p⌋₊
  have hempty_not : ∅ ∉ ℱ := fun h0 ↦ by have h := hlam_lb ∅ h0; simp at h; linarith
  have hnp_gt : 1 / 2 < (n : ℝ) * p := one_half_lt_card_mul_of_not_isPSmall hempty_not hnot_small
  have hnp_pos : 0 < (n : ℝ) * p := by linarith
  have hw_gt : K * (n : ℝ) * p - 1 < (w : ℝ) := Nat.sub_one_lt_floor _
  let J : ℝ := (w : ℝ) / ((n : ℝ) * p)
  have hJ : (10 : ℝ) ^ 16 ≤ J := (le_div_iff₀ hnp_pos).mpr (by nlinarith)
  have hw_eq : (w : ℝ) = J * (n : ℝ) * p := by
    have hn0 : (n : ℝ) ≠ 0 := fun h ↦ by simp [h] at hnp_pos
    dsimp [J]; field_simp [hn0, hp.ne']
  let τ : ℕ := Nat.log 100 n + 2
  obtain ⟨ℱ₂, scale₂, lam₂, hsub₂, hsc₂, hleg₂, hlb₂, hsup₂⟩ :=
    exists_preprocessed_selector_family hlam_nn hlam_lb
  have hnot_small₂ : ¬ IsPSmall p ℱ₂ := fun hsm₂ ↦
    hnot_small (hsm₂.of_forall_exists_subset hsub₂)
  have hℱ₂_ne : ℱ₂.Nonempty := by
    by_contra hne; exact hnot_small₂ (Set.not_nonempty_iff_eq_empty.mp hne ▸ isPSmall_empty p)
  have hbad_lt : ((badUniformSubsets ℱ₂ lam₂ w).card : ℝ) < (1 / 2 : ℝ) * (n.choose w : ℝ) := by
    by_contra hbad_ge; push Not at hbad_ge
    have hch_pos : (0 : ℝ) < (n.choose w : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hw_le)
    have hbad_ne : (badUniformSubsets ℱ₂ lam₂ w).Nonempty := Finset.card_pos.mp
      (by exact_mod_cast (by linarith : (0 : ℝ) < ((badUniformSubsets ℱ₂ lam₂ w).card : ℝ)))
    have hML := sum_badUniformSubsets_selectorCover_pow_le hp.le hJ hw_eq
      (fun S₂ hS₂ i hi ↦ ⟨scale₂ S₂ i, (hsc₂ S₂ hS₂).1 i hi⟩) hleg₂ hlb₂
    have hJ_q : J ^ (-(1 / 10 : ℝ)) ≤ 1 / 4 := by
      have hJ0 : 0 < J := lt_of_lt_of_le (by positivity) hJ
      have h4 : (4 : ℝ) ≤ J ^ (1 / 10 : ℝ) :=
        le_of_pow_le_pow_left₀ (by norm_num : 10 ≠ 0) (by positivity) (by
          rw [← Real.rpow_natCast (J ^ (1 / 10 : ℝ)) 10, ← Real.rpow_mul hJ0.le]
          norm_num; linarith)
      rw [Real.rpow_neg hJ0.le, show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) h4
    have hsum_half : ∑ W ∈ badUniformSubsets ℱ₂ lam₂ w,
        ∑ U ∈ selectorCover τ ℱ₂ lam₂ W, p ^ U.ncard ≤
        (1 / 2 : ℝ) * ((badUniformSubsets ℱ₂ lam₂ w).card : ℝ) := by nlinarith
    have hex_good : ∃ W₀ ∈ badUniformSubsets ℱ₂ lam₂ w,
        ∑ U ∈ selectorCover τ ℱ₂ lam₂ W₀, p ^ U.ncard ≤ 1 / 2 := by
      by_contra hall_gt; push Not at hall_gt
      have hst := Finset.sum_lt_sum_of_nonempty hbad_ne hall_gt
      rw [Finset.sum_const, nsmul_eq_mul] at hst; linarith
    obtain ⟨W₀, -, hcost₀⟩ := hex_good
    exact hnot_small₂ ((isPSmall_def _ _).mpr ⟨selectorCover τ ℱ₂ lam₂ W₀,
      isSetCover_selectorCover_self τ ℱ₂ lam₂ W₀, hcost₀⟩)
  let Ωw : Finset (Set X) := {W : Set X | W.ncard = w}.toFinset
  let goodW : Finset (Set X) := Ωw \ badUniformSubsets ℱ₂ lam₂ w
  have hbad_sub : badUniformSubsets ℱ₂ lam₂ w ⊆ Ωw := fun W hW ↦ by
    simp [Ωw, (mem_badUniformSubsets_iff.mp hW).1]
  have hΩw_card : Ωw.card = n.choose w := by
    have hEq : (Ωw : Set (Set X)) = {W : Set X | W.ncard = w} := Set.coe_toFinset _
    rw [← Set.ncard_coe_finset, hEq, ncard_setOf_ncard_eq]
  have hgood_card : (1 / 2 : ℝ) * (n.choose w : ℝ) ≤ (goodW.card : ℝ) := by
    have hadd := (Finset.card_sdiff_add_card_eq_card hbad_sub).trans hΩw_card
    have hadd_r : (goodW.card : ℝ) + ((badUniformSubsets ℱ₂ lam₂ w).card : ℝ) = (n.choose w : ℝ) :=
      by exact_mod_cast hadd
    linarith
  let g : Set X → ℝ := fun W ↦ sSup ((fun S ↦ ∑ i : X, (S ∩ W).indicator (lam S) i) '' ℱ)
  have hg_nn : ∀ W, 0 ≤ g W := fun W ↦ by
    obtain ⟨S₂, hS₂⟩ := hℱ₂_ne
    have h0 : (0 : ℝ) ≤ ∑ i : X, (S₂ ∩ W).indicator (lam₂ S₂) i := Finset.sum_nonneg fun i _ ↦ by
      by_cases hi : i ∈ S₂ ∩ W
      · rw [Set.indicator_of_mem hi, ((hsc₂ S₂ hS₂).1 i hi.1).2]; positivity
      · simp [Set.indicator_of_notMem hi]
    have hm := Set.mem_image_of_mem (fun S₂ : Set X ↦ ∑ i : X, (S₂ ∩ W).indicator (lam₂ S₂) i) hS₂
    exact (h0.trans (le_csSup (Set.toFinite _).bddAbove hm)).trans (hsup₂ W)
  have hg_good : ∀ W ∈ goodW, (10 : ℝ) ^ (-10 : ℤ) ≤ g W := fun W hW ↦ by
    obtain ⟨hWΩ, hWnot⟩ := Finset.mem_sdiff.mp hW
    rw [mem_badUniformSubsets_iff, not_and_or] at hWnot
    rcases hWnot with hne_w | hnot_all
    · exact False.elim (hne_w (by simpa [Ωw] using hWΩ))
    · push Not at hnot_all; obtain ⟨S₂, hS₂, hge⟩ := hnot_all
      have hm := Set.mem_image_of_mem (fun S₂ : Set X ↦ ∑ i : X, (S₂ ∩ W).indicator (lam₂ S₂) i) hS₂
      exact (hge.trans (le_csSup (Set.toFinite _).bddAbove hm)).trans (hsup₂ W)
  rw [integral_uniformSubsetMeasure]
  have hsum_good : (goodW.card : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ ∑ W ∈ Ωw, g W := by
    calc (goodW.card : ℝ) * (10 : ℝ) ^ (-10 : ℤ)
        = ∑ _W ∈ goodW, (10 : ℝ) ^ (-10 : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ W ∈ goodW, g W := Finset.sum_le_sum hg_good
      _ ≤ ∑ W ∈ Ωw, g W := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          fun W _ _ ↦ hg_nn W
  have hch_pos : (0 : ℝ) < (n.choose w : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hw_le)
  calc (1 / 2 : ℝ) * (10 : ℝ) ^ (-10 : ℤ)
      = (n.choose w : ℝ)⁻¹ * (((1 / 2 : ℝ) * (n.choose w : ℝ)) * (10 : ℝ) ^ (-10 : ℤ)) := by
        field_simp [hch_pos.ne']
    _ ≤ (n.choose w : ℝ)⁻¹ * ((goodW.card : ℝ) * (10 : ℝ) ^ (-10 : ℤ)) := by gcongr
    _ ≤ (n.choose w : ℝ)⁻¹ * ∑ W ∈ Ωw, g W := by gcongr

/-- Clamped-slice uniform selector expectation lower bound: if $K \ge 2 \cdot 10^{16}$, $p > 0$,
$\mathcal{F} \subseteq \mathcal{P}(X)$ is not $p$-small, and each $S \in \mathcal{F}$ carries
nonnegative weights of sum at least $1$, then the expected supremum of
$\sum_{i \in S \cap W} \lambda^S(i)$ for $W$ drawn uniformly of size
$\min(|X|, \lfloor K |X| p \rfloor_+)$ is at least $\frac{1}{2} \cdot 10^{-10}$. -/
theorem selector_clamped_uniformSubset_expectation_ge {X : Type*} [Fintype X] {p K : ℝ}
    {ℱ : Set (Set X)} {lam : Set X → X → ℝ}
    (hK : 2 * (10 : ℝ) ^ 16 ≤ K) (hp : 0 < p) (hnot_small : ¬ IsPSmall p ℱ)
    (hlam_nn : ∀ S ∈ ℱ, ∀ i ∈ S, 0 ≤ lam S i)
    (hlam_lb : ∀ S ∈ ℱ, 1 ≤ ∑ i : X, S.indicator (lam S) i) :
    (1 / 2 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤
      ∫ W, sSup ((fun S ↦ ∑ i : X, (S ∩ W).indicator (lam S) i) '' ℱ)
        ∂uniformSubsetMeasure X (min (Fintype.card X) ⌊K * (Fintype.card X : ℝ) * p⌋₊) := by
  by_cases hw_le : ⌊K * (Fintype.card X : ℝ) * p⌋₊ ≤ Fintype.card X
  · rw [min_eq_right hw_le]
    exact selector_uniformSubset_expectation_ge hK hp hw_le hnot_small hlam_nn hlam_lb
  · rw [min_eq_left (le_of_not_ge hw_le), integral_uniformSubsetMeasure, Nat.choose_self,
      Nat.cast_one, inv_one, one_mul]
    have hℱ_ne : ℱ.Nonempty := by
      by_contra hne; exact hnot_small (Set.not_nonempty_iff_eq_empty.mp hne ▸ isPSmall_empty p)
    obtain ⟨S₀, hS₀⟩ := hℱ_ne
    have huniv : (Set.univ : Set X) ∈ {W : Set X | W.ncard = Fintype.card X}.toFinset := by
      simp [Set.ncard_univ, Nat.card_eq_fintype_card]
    have hmem₀ : ∀ W : Set X, (∑ i : X, (S₀ ∩ W).indicator (lam S₀) i) ∈
        (fun S : Set X ↦ ∑ i : X, (S ∩ W).indicator (lam S) i) '' ℱ :=
      fun W ↦ Set.mem_image_of_mem (fun S : Set X ↦ ∑ i : X, (S ∩ W).indicator (lam S) i) hS₀
    have hsingle := Finset.single_le_sum (fun W _ ↦ (Finset.sum_nonneg fun i _ ↦
      Set.indicator_nonneg (fun j (hj : j ∈ S₀ ∩ W) ↦ hlam_nn S₀ hS₀ j hj.1) i).trans
      (le_csSup (Set.toFinite _).bddAbove (hmem₀ W))) huniv
    have hle := le_csSup (Set.toFinite _).bddAbove (hmem₀ Set.univ)
    rw [Set.inter_univ] at hle
    exact ((by norm_num : (1 / 2 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤ 1).trans
      ((hlam_lb S₀ hS₀).trans hle)).trans hsingle

/-- Existential-constant uniform-slice selector expectation lower bound with constant $10^{-11}$
under the slice-size guard $\lfloor K |X| p \rfloor_+ \le |X|$. -/
theorem exists_selector_uniformSubset_expectation_ge :
    ∃ K₀ > (0 : ℝ),
      ∀ (X : Type*) [Fintype X] (p K : ℝ) (ℱ : Set (Set X)) (lam : Set X → X → ℝ),
        K₀ ≤ K → 0 < p → ⌊K * (Fintype.card X : ℝ) * p⌋₊ ≤ Fintype.card X →
        ¬ IsPSmall p ℱ → (∀ S ∈ ℱ, ∀ i ∈ S, 0 ≤ lam S i) →
        (∀ S ∈ ℱ, 1 ≤ ∑ i : X, S.indicator (lam S) i) →
        (1 / 10 ^ 11 : ℝ) ≤ ∫ W, sSup ((fun S ↦ ∑ i : X, (S ∩ W).indicator (lam S) i) '' ℱ)
          ∂uniformSubsetMeasure X ⌊K * (Fintype.card X : ℝ) * p⌋₊ :=
  ⟨2 * (10 : ℝ) ^ 16, by positivity, fun _ _ _ _ _ _ hK hp hw hns hnn hlb ↦
    (by norm_num : (1 / 10 ^ 11 : ℝ) ≤ (1 / 2 : ℝ) * (10 : ℝ) ^ (-10 : ℤ)).trans
      (selector_uniformSubset_expectation_ge hK hp hw hns hnn hlb)⟩

/-- Existential-constant clamped-slice uniform selector expectation lower bound with constant
$10^{-11}$ at slice size $\min(|X|, \lfloor K |X| p \rfloor_+)$. -/
theorem exists_selector_clamped_uniformSubset_expectation_ge :
    ∃ K₀ > (0 : ℝ),
      ∀ (X : Type*) [Fintype X] (p K : ℝ) (ℱ : Set (Set X)) (lam : Set X → X → ℝ),
        K₀ ≤ K → 0 < p → ¬ IsPSmall p ℱ →
        (∀ S ∈ ℱ, ∀ i ∈ S, 0 ≤ lam S i) →
        (∀ S ∈ ℱ, 1 ≤ ∑ i : X, S.indicator (lam S) i) →
        (1 / 10 ^ 11 : ℝ) ≤ ∫ W, sSup ((fun S ↦ ∑ i : X, (S ∩ W).indicator (lam S) i) '' ℱ)
          ∂uniformSubsetMeasure X (min (Fintype.card X) ⌊K * (Fintype.card X : ℝ) * p⌋₊) :=
  ⟨2 * (10 : ℝ) ^ 16, by positivity, fun _ _ _ _ _ _ hK hp hns hnn hlb ↦
    (by norm_num : (1 / 10 ^ 11 : ℝ) ≤ (1 / 2 : ℝ) * (10 : ℝ) ^ (-10 : ℤ)).trans
      (selector_clamped_uniformSubset_expectation_ge hK hp hns hnn hlb)⟩

end SelectorUniformExpectation

/-! ### 3. `[Nontrivial]` Witnesses and Hypothesis-Satisfiability Verification -/

section NontrivialWitnesses

/-- Concrete positive `[Nontrivial]` witness on `Fin 2` for `selectorCover`. -/
theorem mem_selectorCover_singleton_fin_two :
    ({(0 : Fin 2)} : Set (Fin 2)) ∈
      selectorCover 0 ({{(0 : Fin 2)}} : Set (Set (Fin 2))) (fun _ _ ↦ 1) ∅ := by
  rw [mem_selectorCover_iff]
  refine ⟨{(0 : Fin 2)}, Set.mem_singleton _, ?_⟩
  have hsub := minSelectorFragment_subset_sdiff 0
    ({{(0 : Fin 2)}} : Set (Set (Fin 2))) (fun _ _ ↦ 1) {(0 : Fin 2)} ∅
  rw [Set.sdiff_empty] at hsub
  rcases Set.subset_singleton_iff_eq.mp hsub with hEq | hEq
  · exfalso
    have hfrag := isSelectorFragment_minSelectorFragment
      ⟨0, {(0 : Fin 2)}, isSelectorFragment_singleton_fin_two⟩
    rw [hEq] at hfrag
    have hidx : minSelectorFragmentIndex 0
        ({{(0 : Fin 2)}} : Set (Set (Fin 2))) (fun _ _ ↦ 1) {(0 : Fin 2)} ∅ = 0 := by
      have hle := minSelectorFragmentIndex_le isSelectorFragment_singleton_fin_two
      have hnn := minSelectorFragmentIndex_nonneg_of_bad
        (lam := fun _ _ ↦ 1) (S := {(0 : Fin 2)}) (W := ∅)
        (Set.mem_singleton _)
        (fun _ _ _ _ ↦ ⟨0, le_rfl, by norm_num⟩)
        (fun S hS ↦ by
          rw [Set.mem_singleton_iff.mp hS]
          have h1 : (1 : ℝ) ≤ ∑ i : Fin 2,
              ({(0 : Fin 2)} : Set (Fin 2)).indicator (fun _ ↦ (1 : ℝ)) i := by
            rw [Fin.sum_univ_two]; norm_num
          exact (by norm_num : (100 : ℝ) ^ (-4 : ℤ) ≤ 1).trans h1)
        (fun _ _ ↦ by simp)
      omega
    rw [hidx] at hfrag
    exact not_isSelectorFragment_empty_fin_two hfrag
  · exact hEq

/-- Concrete negative `[Nontrivial]` witness on `Fin 2` for `selectorCover`. -/
theorem not_mem_selectorCover_empty_fin_two :
    (∅ : Set (Fin 2)) ∉
      selectorCover 0 ({{(0 : Fin 2)}} : Set (Set (Fin 2))) (fun _ _ ↦ 1) ∅ := by
  rw [mem_selectorCover_iff]
  rintro ⟨S, hS, hEq⟩
  rw [Set.mem_singleton_iff] at hS; subst hS
  obtain ⟨S', hS', hEq'⟩ := mem_selectorCover_iff.mp mem_selectorCover_singleton_fin_two
  rw [Set.mem_singleton_iff] at hS'; subst hS'
  have h0 : ({(0 : Fin 2)} : Set (Fin 2)) = ∅ := hEq'.symm.trans hEq
  exact Set.singleton_ne_empty (0 : Fin 2) h0

/-- Concrete positive `[Nontrivial]` witness on `Fin 2` for `badUniformSubsets`. -/
theorem mem_badUniformSubsets_empty_fin_two :
    (∅ : Set (Fin 2)) ∈
      badUniformSubsets ({{(0 : Fin 2)}} : Set (Set (Fin 2))) (fun _ _ ↦ 1) 0 := by
  rw [mem_badUniformSubsets_iff]
  exact ⟨Set.ncard_empty _, fun _ _ ↦ by simp⟩

/-- Concrete negative `[Nontrivial]` witness on `Fin 2` for `badUniformSubsets`. -/
theorem not_mem_badUniformSubsets_singleton_fin_two :
    ({(0 : Fin 2)} : Set (Fin 2)) ∉
      badUniformSubsets ({{(0 : Fin 2)}} : Set (Set (Fin 2))) (fun _ _ ↦ 1) 1 := by
  rw [mem_badUniformSubsets_iff]
  rintro ⟨-, hall⟩
  have hlt := hall {(0 : Fin 2)} (Set.mem_singleton _)
  rw [Set.inter_self, Fin.sum_univ_two] at hlt
  norm_num at hlt

/-- For any finite type $X$ and $p \ge 0$ with $1 / 2 < |X| p$, the family of all singleton subsets
$\{\{x\} \mid x \in X\}$ is not $p$-small. -/
theorem not_isPSmall_range_singleton_of_one_half_lt {X : Type*} [Fintype X] {p : ℝ}
    (hp : 0 ≤ p) (hgt : 1 / 2 < (Fintype.card X : ℝ) * p) :
    ¬ IsPSmall p (Set.range fun x : X ↦ ({x} : Set X)) := by
  classical
  rw [isPSmall_def]
  rintro ⟨𝒢, hcov, hcost⟩
  rw [isSetCover_def] at hcov
  have hnn : ∀ G ∈ 𝒢, 0 ≤ p ^ G.ncard := fun G _ ↦ pow_nonneg hp G.ncard
  by_cases hempty : (∅ : Set X) ∈ 𝒢
  · have h1 : (1 : ℝ) ≤ ∑ G ∈ 𝒢, p ^ G.ncard := by
      simpa using Finset.single_le_sum hnn hempty
    linarith
  · have hsub : (Finset.univ.image fun x : X ↦ ({x} : Set X)) ⊆ 𝒢 := by
      intro S hS
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hS
      obtain ⟨G, hG, hGx⟩ := hcov {x} ⟨x, rfl⟩
      rcases Set.subset_singleton_iff_eq.mp hGx with rfl | rfl
      · exact False.elim (hempty hG)
      · exact hG
    have hsum_img : ∑ G ∈ Finset.univ.image (fun x : X ↦ ({x} : Set X)), p ^ G.ncard =
        (Fintype.card X : ℝ) * p := by
      rw [Finset.sum_image fun x _ y _ hxy ↦ Set.singleton_injective hxy]
      simp [Set.ncard_singleton]
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun G _ _ ↦ pow_nonneg hp G.ncard
    linarith

/-- Concrete `[Nontrivial]` witness on `Fin 2` verifying joint satisfiability of all hypotheses of
`selector_clamped_uniformSubset_expectation_ge` for the singleton-pair family
$\{\{0\}, \{1\}\} \subseteq \mathcal{P}(\mathrm{Fin}\;2)$ at $p = 1 / 2$ and
$K = 2 \cdot 10^{16}$. -/
theorem selector_clamped_uniformSubset_expectation_ge_pair_singletons_fin_two :
    let K : ℝ := 2 * (10 : ℝ) ^ 16
    let p : ℝ := 1 / 2
    let ℱ : Set (Set (Fin 2)) := {{(0 : Fin 2)}, {(1 : Fin 2)}}
    let lam : Set (Fin 2) → Fin 2 → ℝ := fun _ _ ↦ 1
    (2 * (10 : ℝ) ^ 16 ≤ K ∧ 0 < p ∧ ¬ IsPSmall p ℱ ∧
      (∀ S ∈ ℱ, ∀ i ∈ S, 0 ≤ lam S i) ∧
      (∀ S ∈ ℱ, 1 ≤ ∑ i : Fin 2, S.indicator (lam S) i)) ∧
    (1 / 2 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤
      ∫ W, sSup ((fun S ↦ ∑ i : Fin 2, (S ∩ W).indicator (lam S) i) '' ℱ)
        ∂uniformSubsetMeasure (Fin 2) (min (Fintype.card (Fin 2))
          ⌊K * (Fintype.card (Fin 2) : ℝ) * p⌋₊) := by
  dsimp only
  have hK : 2 * (10 : ℝ) ^ 16 ≤ (2 * (10 : ℝ) ^ 16 : ℝ) := le_rfl
  have hp : (0 : ℝ) < 1 / 2 := by norm_num
  have hns : ¬ IsPSmall (1 / 2) ({{(0 : Fin 2)}, {(1 : Fin 2)}} : Set (Set (Fin 2))) :=
    not_isPSmall_pair_singletons_one_half
  have hnn : ∀ S ∈ ({{(0 : Fin 2)}, {(1 : Fin 2)}} : Set (Set (Fin 2))),
      ∀ i ∈ S, (0 : ℝ) ≤ 1 := fun _ _ _ _ ↦ zero_le_one
  have hlb : ∀ S ∈ ({{(0 : Fin 2)}, {(1 : Fin 2)}} : Set (Set (Fin 2))),
      (1 : ℝ) ≤ ∑ i : Fin 2, S.indicator (fun _ ↦ (1 : ℝ)) i := by
    rintro S (rfl | rfl) <;> rw [Fin.sum_univ_two] <;> norm_num
  exact ⟨⟨hK, hp, hns, hnn, hlb⟩,
    selector_clamped_uniformSubset_expectation_ge hK hp hns hnn hlb⟩

/-- Concrete `[Nontrivial]` witness on `Fin (3 * 10 ^ 16)` verifying joint satisfiability of all
hypotheses of `selector_uniformSubset_expectation_ge` (including the un-clamped slice-size guard
$\lfloor K |X| p \rfloor_+ \le |X|$) for the singleton family at $p = \frac{1}{2 \cdot 10^{16}}$
and $K = 2 \cdot 10^{16}$. -/
theorem selector_uniformSubset_expectation_ge_singletons_fin :
    let K : ℝ := 2 * (10 : ℝ) ^ 16
    let p : ℝ := 1 / (2 * (10 : ℝ) ^ 16)
    let ℱ : Set (Set (Fin (3 * 10 ^ 16))) := Set.range fun x ↦ ({x} : Set (Fin (3 * 10 ^ 16)))
    let lam : Set (Fin (3 * 10 ^ 16)) → Fin (3 * 10 ^ 16) → ℝ := fun _ _ ↦ 1
    (2 * (10 : ℝ) ^ 16 ≤ K ∧ 0 < p ∧
      ⌊K * (Fintype.card (Fin (3 * 10 ^ 16)) : ℝ) * p⌋₊ ≤ Fintype.card (Fin (3 * 10 ^ 16)) ∧
      ¬ IsPSmall p ℱ ∧
      (∀ S ∈ ℱ, ∀ i ∈ S, 0 ≤ lam S i) ∧
      (∀ S ∈ ℱ, 1 ≤ ∑ i : Fin (3 * 10 ^ 16), S.indicator (lam S) i)) ∧
    (1 / 2 : ℝ) * (10 : ℝ) ^ (-10 : ℤ) ≤
      ∫ W, sSup ((fun S ↦ ∑ i : Fin (3 * 10 ^ 16), (S ∩ W).indicator (lam S) i) '' ℱ)
        ∂uniformSubsetMeasure (Fin (3 * 10 ^ 16))
          ⌊K * (Fintype.card (Fin (3 * 10 ^ 16)) : ℝ) * p⌋₊ := by
  dsimp only
  have hK : 2 * (10 : ℝ) ^ 16 ≤ (2 * (10 : ℝ) ^ 16 : ℝ) := le_rfl
  have hp : (0 : ℝ) < 1 / (2 * (10 : ℝ) ^ 16) := by positivity
  have hw_le : ⌊(2 * (10 : ℝ) ^ 16) * (Fintype.card (Fin (3 * 10 ^ 16)) : ℝ) *
      (1 / (2 * (10 : ℝ) ^ 16))⌋₊ ≤ Fintype.card (Fin (3 * 10 ^ 16)) := by
    rw [Fintype.card_fin]
    have hprod : (2 * (10 : ℝ) ^ 16) * ((3 * 10 ^ 16 : ℕ) : ℝ) * (1 / (2 * (10 : ℝ) ^ 16)) =
        ((3 * 10 ^ 16 : ℕ) : ℝ) := by push_cast; ring
    rw [hprod, Nat.floor_natCast]
  have hns : ¬ IsPSmall (1 / (2 * (10 : ℝ) ^ 16))
      (Set.range fun x : Fin (3 * 10 ^ 16) ↦ ({x} : Set (Fin (3 * 10 ^ 16)))) :=
    not_isPSmall_range_singleton_of_one_half_lt hp.le (by rw [Fintype.card_fin]; norm_num)
  have hnn : ∀ S ∈ (Set.range fun x : Fin (3 * 10 ^ 16) ↦ ({x} : Set (Fin (3 * 10 ^ 16)))),
      ∀ i ∈ S, (0 : ℝ) ≤ 1 := fun _ _ _ _ ↦ zero_le_one
  have hlb : ∀ S ∈ (Set.range fun x : Fin (3 * 10 ^ 16) ↦ ({x} : Set (Fin (3 * 10 ^ 16)))),
      (1 : ℝ) ≤ ∑ i : Fin (3 * 10 ^ 16), S.indicator (fun _ ↦ (1 : ℝ)) i := by
    rintro S ⟨x, rfl⟩
    simp
  exact ⟨⟨hK, hp, hw_le, hns, hnn, hlb⟩,
    selector_uniformSubset_expectation_ge hK hp hw_le hns hnn hlb⟩

end NontrivialWitnesses

end Papers.arxiv_2204_10309
