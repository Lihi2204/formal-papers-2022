module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Wan, Xin Yao, Hua Sun, Mingyue Ji,
   Giuseppe Caire, "On the Information Theoretic Secure Aggregation With Uncoded Groupwise
   Keys", arXiv:2204.11364, https://arxiv.org/abs/2204.11364, DOI:
   https://doi.org/10.1109/tit.2024.3422087. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11364.Converse
public import Papers.arxiv_2204_11364.Example3
public import Papers.arxiv_2204_11364.Regime1Cyclic
public import Papers.arxiv_2204_11364.Regime3Alignment

/-!
# Main Theorems: Capacity Region, Needed-Key Bounds, and Strict Subregion Converse

Top-level theorems of `arXiv:2204.11364` combining the information-theoretic converse bounds
(`Converse.lean`), `S`-monotonicity (`MonotonicityAndRates.lean`), and the three-regime linear
coding / interference-alignment achievability constructions (`Regime1Cyclic.lean`,
`Regime2Pairwise.lean`, `Regime3Alignment.lean`), together with concrete non-vacuity checks over
`ZMod 2`. All proofs use standard Lean axioms.

## Main declarations

- Needed-key counts and `O(K^2)` bounds: `neededKeyCount_u_eq_one`, `neededKeyCount_regime1`,
  `card_cyclicActiveV_u_eq_one`, `neededKeyCount_le_half_sq`, `neededKeyCount_le_sq`,
  `neededKeyCount_le_choose`.
- Threshold scheme and capacity-region achievability: `exists_optimal_scheme_threshold`,
  `capacityRegion_superset_threshold`.
- Paper main results: `lemma1_converse` (Lemma 1), `theorem_main_result` (Theorem 1),
  `capacityRegion_eq_threshold`, `achievable_corner_point`, `theorem_subregion` (Theorem 2).
- Concrete `ZMod 2` non-vacuity checks: `capacityRegion_zmod2_5_3_4`, `achievable_zmod2_5_3_4`,
  `capacityRegion_zmod2_4_2_1`, `capacityRegion_zmod2_4_2_2_ssubset`.

## Source correspondence

- `secure_aggregation_with_groupwise_keys_v7.tex`:
  - Section II (`\label{lem:converse}`, `\eqref{eq:converse from litterature}`):
    `lemma1_converse`.
  - Section III (`\label{thm:main result}`, `\eqref{eq:main result thm}`, and needed-key
    analysis): `theorem_main_result`, `capacityRegion_eq_threshold`, `achievable_corner_point`,
    `exists_optimal_scheme_threshold`, `neededKeyCount_le_half_sq`, `neededKeyCount_le_sq`,
    `neededKeyCount_le_choose`.
  - Section III (`\label{thm:subregion}`, `\eqref{eq:converse of R1}`): `theorem_subregion`.
  - Section IV: `capacityRegion_superset_threshold`,
    `card_cyclicActiveV_u_eq_one`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2204_11364

universe u v w x y

/-! ### 1. Needed-key counts and quadratic upper bounds -/

section NeededKeyBounds

/-- For the boundary case `U = 1` (`S = K`), `neededKeyCount K 1 = 1`. -/
theorem neededKeyCount_u_eq_one (K : ℕ) : neededKeyCount K 1 = 1 := by
  rw [neededKeyCount_def]
  simp

/-- In Regime 1 with `2 ≤ U` and `U ≤ K - U + 1`, `neededKeyCount K U = K`. -/
theorem neededKeyCount_regime1 {K U : ℕ} (hU2 : 2 ≤ U) (hreg : U ≤ K - U + 1) :
    neededKeyCount K U = K := by
  rw [neededKeyCount_def]
  have hne1 : U ≠ 1 := by omega
  simp [hne1, hreg]

/-- When `U = 1` (`1 ≤ K - 1`), all `K` cyclic sets coincide with `Finset.univ`, so
`cyclicActiveV K 1 le_rfl hUK` has cardinality `1 = neededKeyCount K 1`. -/
theorem card_cyclicActiveV_u_eq_one {K : ℕ} (hUK : 1 ≤ K - 1) :
    (cyclicActiveV K 1 le_rfl hUK).card = 1 := by
  have hSK : K - 1 + 1 = K := by omega
  have hsub : ∀ V : GroupSubset K (K - 1 + 1),
      V = ⟨Finset.univ, by rw [Finset.card_univ, Fintype.card_fin, hSK]⟩ := fun V ↦
    Subtype.ext (Finset.eq_univ_of_card V.1 (by rw [V.2, hSK, Fintype.card_fin]))
  have himg : cyclicActiveV K 1 le_rfl hUK =
      {⟨Finset.univ, by rw [Finset.card_univ, Fintype.card_fin, hSK]⟩} := by
    ext V
    rw [cyclicActiveV_def, Finset.mem_image, Finset.mem_singleton]
    refine ⟨fun ⟨_, _, hi⟩ ↦ hi.symm.trans (hsub _), fun h ↦ ?_⟩
    exact ⟨⟨0, by omega⟩, Finset.mem_univ _, (hsub _).trans h.symm⟩
  rw [himg, Finset.card_singleton]

/-- Across all regimes `1 ≤ U ≤ K - 1`, `neededKeyCount K U ≤ K * (K - 1) / 2`. -/
theorem neededKeyCount_le_half_sq {K U : ℕ} (hU : 1 ≤ U) (hUK : U ≤ K - 1) :
    neededKeyCount K U ≤ K * (K - 1) / 2 := by
  rw [neededKeyCount_def]
  split_ifs with h1 h2 h3
  · have hK2 : 2 ≤ K := by omega
    exact (Nat.le_div_iff_mul_le (by decide)).mpr (by nlinarith)
  · have hK3 : 3 ≤ K := by omega
    exact (Nat.le_div_iff_mul_le (by decide)).mpr (Nat.mul_le_mul_left K (by omega))
  · exact le_rfl
  · obtain ⟨k', rfl⟩ : ∃ k', K = k' + 5 := ⟨K - 5, by omega⟩
    have hU_le : U ≤ k' + 3 := by omega
    have hsub : 2 * U - (k' + 5) + 1 ≤ k' + 2 := by omega
    have hmul : (U + (k' + 5) * (2 * U - (k' + 5) + 1) / 2) * 2 ≤ (k' + 5) * (k' + 4) := by
      have hdiv : (k' + 5) * (2 * U - (k' + 5) + 1) / 2 * 2 ≤ (k' + 5) * (2 * U - (k' + 5) + 1) :=
        Nat.div_mul_le_self _ 2
      have hk : (k' + 5) * (2 * U - (k' + 5) + 1) ≤ (k' + 5) * (k' + 2) :=
        Nat.mul_le_mul_left (k' + 5) hsub
      nlinarith
    exact (Nat.le_div_iff_mul_le (by decide)).mpr (by simpa using hmul)

/-- Across all regimes `1 ≤ U ≤ K - 1`, `neededKeyCount K U ≤ K * K` (`O(K^2)` key bound). -/
theorem neededKeyCount_le_sq {K U : ℕ} (hU : 1 ≤ U) (hUK : U ≤ K - 1) :
    neededKeyCount K U ≤ K * K :=
  (neededKeyCount_le_half_sq hU hUK).trans
    ((Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left K (Nat.sub_le K 1)))

/-- The proposed scheme's active key count never exceeds the full binomial key count
`Nat.choose K (K - U + 1)`. -/
theorem neededKeyCount_le_choose {K U : ℕ} (hU : 1 ≤ U) (hUK : U ≤ K - 1) :
    neededKeyCount K U ≤ Nat.choose K (K - U + 1) := by
  rw [← card_groupSubset K (K - U + 1)]
  rcases eq_or_lt_of_le hU with rfl | hU2
  · rw [neededKeyCount_u_eq_one]
    exact (card_cyclicActiveV_u_eq_one hUK).symm.trans_le (Finset.card_le_univ _)
  · by_cases hreg1 : U ≤ K - U + 1
    · rw [neededKeyCount_regime1 hU2 hreg1]
      exact (card_cyclicActiveV hU2 hUK).symm.trans_le (Finset.card_le_univ _)
    · have hU_gt : K - U + 1 < U := Nat.lt_of_not_le hreg1
      by_cases hreg2 : U = K - 1
      · exact (card_groupSubset_regime2 hU_gt hreg2).symm.trans_le (by rw [Finset.card_univ])
      · have hUK_lt : U < K - 1 := lt_of_le_of_ne hUK hreg2
        exact (card_regime3ActiveV hU_gt hUK_lt).symm.trans_le (Finset.card_le_univ _)

end NeededKeyBounds

/-! ### 2. Threshold linear coding scheme and capacity-region achievability -/

section ThresholdAchievability

private theorem optimal_scheme_threshold_of_coding
    (F : Type u) [Field F] [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {K U d : ℕ} (hU : 1 ≤ U) (hUK : U ≤ K - 1) (hd : 0 < d)
    {E : Type v} [Field E] [Algebra F E] (e : E ≃ₗ[F] (Fin d → F))
    (activeV : Finset (GroupSubset K (K - U + 1)))
    (a : GroupSubset K (K - U + 1) → Fin U → E) (s : Fin K → Fin U → E)
    (hcard : activeV.card = neededKeyCount K U)
    (hzero : ∀ V ∉ activeV, a V = 0)
    (hfull : ∀ k : Fin K,
      (Matrix.of fun (j : Fin U) (V : UserKeySubset K (K - U + 1) k) ↦ a V.1 j).rank = U)
    (hnull : ∀ (k : Fin K) (V : GroupSubset K (K - U + 1)), k ∉ V.1 → s k ⬝ᵥ a V = 0)
    (hdec : ∀ A : Finset (Fin K), A.card = U →
      (Matrix.of fun (k : ↥A) (j : Fin U) ↦ s k.1 j).rank = U) :
    ∃ (L : ℕ) (_ : 0 < L) (scheme : GroupSecAggScheme.{u, u, u, u} F K U (K - U + 1) L),
      IsFeasible scheme ∧
      round1Rate F scheme = 1 ∧
      round2Rate F scheme = 1 / (U : ℝ) ∧
      activeKeyCard scheme = neededKeyCount K U ∧
      ∀ V : GroupSubset K (K - U + 1),
        Fintype.card (scheme.keySpace V) = 1 ∨
          Real.log (Fintype.card (scheme.keySpace V)) / Real.log (Fintype.card F) =
            ((K - U + 1 : ℝ) * (L : ℝ)) / (U : ℝ) := by
  let scheme := linearSecAggScheme F 1 0 0 e activeV a s
  have hL : 0 < 1 * U * d := Nat.mul_pos (Nat.mul_pos Nat.one_pos hU) hd
  refine ⟨1 * U * d, hL, scheme,
    linearSecAggScheme_isFeasible F 1 0 0 e activeV a s hzero hfull hnull hdec,
    ?_, ?_, ?_, ?_⟩
  · simpa [scheme] using linearSecAggScheme_round1Rate F 1 0 0 e activeV a s hU hUK le_rfl hd
  · simpa [scheme] using linearSecAggScheme_round2Rate F 1 0 0 e activeV a s hU hUK le_rfl hd
  · rw [activeKeyCard_def]
    exact (linearSecAggScheme_activeKeyCard_eq F 1 0 0 e activeV a s le_rfl hd).trans hcard
  · intro V
    by_cases hV : V ∈ activeV
    · right
      change Real.log (@Fintype.card (scheme.keySpace V) (scheme.instFinKey V)) /
          Real.log (Fintype.card F) = _
      rw [linearSecAggScheme_card_keySpace_of_mem F 1 0 0 e activeV a s hV, Nat.cast_pow,
        Real.log_pow, mul_div_cancel_right₀ _ (log_card_field_ne_zero F)]
      have hU0 : (U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      rw [Nat.cast_sub (by omega)]
      field_simp
    · left
      exact linearSecAggScheme_card_keySpace_of_notMem F 1 0 0 e activeV a s hV

/-- At the threshold `S = K - U + 1`, for every finite field `F` and every `1 ≤ U ≤ K - 1`,
there exists a positive-blocklength feasible scheme achieving the exact corner point `(1, 1 / U)`
using `neededKeyCount K U` active keys, each of symbol length `(K - U + 1) * L / U`. -/
theorem exists_optimal_scheme_threshold
    (F : Type u) [Field F] [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {K U : ℕ} (hU : 1 ≤ U) (hUK : U ≤ K - 1) :
    ∃ (L : ℕ) (_ : 0 < L) (scheme : GroupSecAggScheme.{u, u, u, u} F K U (K - U + 1) L),
      IsFeasible scheme ∧
      round1Rate F scheme = 1 ∧
      round2Rate F scheme = 1 / (U : ℝ) ∧
      activeKeyCard scheme = neededKeyCount K U ∧
      ∀ V : GroupSubset K (K - U + 1),
        Fintype.card (scheme.keySpace V) = 1 ∨
          Real.log (Fintype.card (scheme.keySpace V)) / Real.log (Fintype.card F) =
            ((K - U + 1 : ℝ) * (L : ℝ)) / (U : ℝ) := by
  by_cases hreg1 : U ≤ K - U + 1
  · obtain ⟨d, hd, E, _, _, _, e, activeV, a, s, hcard, hzero, hfull, hnull, _, hdec⟩ :=
      exists_regime1_coding F hU hUK hreg1
    exact optimal_scheme_threshold_of_coding F hU hUK hd e activeV a s hcard hzero hfull hnull hdec
  · have hU_gt : K - U + 1 < U := Nat.lt_of_not_le hreg1
    by_cases hreg2 : U = K - 1
    · obtain ⟨activeV, a, s, hcard, hzero, hfull, hnull, _, hdec⟩ :=
        exists_regime2_coding F hU_gt hreg2
      exact optimal_scheme_threshold_of_coding F hU hUK one_pos (finOneLinearEquiv F)
        activeV a s hcard hzero hfull hnull hdec
    · have hUK_lt : U < K - 1 := lt_of_le_of_ne hUK hreg2
      obtain ⟨d, hd, E, _, _, _, e, activeV, a, s, hcard, hzero, hfull, hnull, _, hdec⟩ :=
        exists_regime3_coding F hU_gt hUK_lt
      exact optimal_scheme_threshold_of_coding F hU hUK hd e activeV a s hcard hzero hfull hnull
        hdec

/-- Achievability inclusion `{ R₁ ≥ 1, R₂ ≥ 1 / U } ⊆ CapacityRegion F K U (K - U + 1)` across
all three regimes for `1 ≤ U ≤ K - 1`. -/
theorem capacityRegion_superset_threshold
    (F : Type u) [Field F] [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {K U : ℕ} (hU : 1 ≤ U) (hUK : U ≤ K - 1) :
    { p : ℝ × ℝ | 1 ≤ p.1 ∧ 1 / (U : ℝ) ≤ p.2 } ⊆ CapacityRegion F K U (K - U + 1) := by
  by_cases hreg1 : U ≤ K - U + 1
  · obtain ⟨d, hd, E, _, _, _, e, activeV, a, s, _, hzero, hfull, hnull, _, hdec⟩ :=
      exists_regime1_coding F hU hUK hreg1
    exact capacityRegion_superset_of_linearCoding F hU hUK hd e activeV a s hzero hfull hnull hdec
  · have hU_gt : K - U + 1 < U := Nat.lt_of_not_le hreg1
    by_cases hreg2 : U = K - 1
    · obtain ⟨activeV, a, s, _, hzero, hfull, hnull, _, hdec⟩ :=
        exists_regime2_coding F hU_gt hreg2
      exact capacityRegion_superset_of_linearCoding F hU hUK one_pos (finOneLinearEquiv F)
        activeV a s hzero hfull hnull hdec
    · have hUK_lt : U < K - 1 := lt_of_le_of_ne hUK hreg2
      obtain ⟨d, hd, E, _, _, _, e, activeV, a, s, _, hzero, hfull, hnull, _, hdec⟩ :=
        exists_regime3_coding F hU_gt hUK_lt
      exact capacityRegion_superset_of_linearCoding F hU hUK hd e activeV a s hzero hfull hnull hdec

end ThresholdAchievability

/-! ### 3. Main paper theorems (Lemma 1, Theorem 1, Theorem 2) -/

section MainPaperResults

/-- **Lemma 1 (`lem:converse`, `\eqref{eq:converse from litterature}`).** For any `(K, U, S)`
information-theoretic secure aggregation problem with `1 ≤ U ≤ K - 1`, every achievable rate
tuple `(R₁, R₂)` satisfies `1 ≤ R₁` and `1 / U ≤ R₂`, and the capacity region is contained in
`{ (R₁, R₂) | 1 ≤ R₁ ∧ 1 / U ≤ R₂ }`. -/
theorem lemma1_converse (F : Type u) [Field F] [Fintype F] [MeasurableSpace F]
    {K U S : ℕ} (hU : 1 ≤ U) (hUK : U ≤ K - 1) :
    (∀ R₁ R₂ : ℝ, Achievable F K U S R₁ R₂ → 1 ≤ R₁ ∧ 1 / (U : ℝ) ≤ R₂) ∧
      CapacityRegion F K U S ⊆ { p : ℝ × ℝ | 1 ≤ p.1 ∧ 1 / (U : ℝ) ≤ p.2 } :=
  ⟨fun _ _ h ↦ achievable_converse hU hUK h, capacityRegion_subset_converse hU hUK⟩

/-- **Theorem 1 (`thm:main result`, `\eqref{eq:main result thm}`).** For the `(K, U, S)`
information-theoretic secure aggregation problem with uncoded groupwise keys over a finite
field `F`, whenever `1 ≤ U ≤ K - 1` and `K - U < S ≤ K`, the capacity region equals
`{ (R₁, R₂) | 1 ≤ R₁ ∧ 1 / U ≤ R₂ }`. -/
theorem theorem_main_result
    (F : Type u) [Field F] [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {K U S : ℕ} (hU : 1 ≤ U) (hUK : U ≤ K - 1) (hSKU : K - U < S) (hSK : S ≤ K) :
    CapacityRegion F K U S = { p : ℝ × ℝ | 1 ≤ p.1 ∧ 1 / (U : ℝ) ≤ p.2 } :=
  Set.Subset.antisymm (capacityRegion_subset_converse hU hUK)
    ((capacityRegion_superset_threshold F hU hUK).trans (capacityRegion_mono_S (by omega) hSK))

/-- Increasing the key-sharing group size `S` strictly above the threshold `K - U + 1` leaves
the capacity region unchanged (`CapacityRegion F K U S = CapacityRegion F K U (K - U + 1)`). -/
theorem capacityRegion_eq_threshold
    (F : Type u) [Field F] [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {K U S : ℕ} (hU : 1 ≤ U) (hUK : U ≤ K - 1) (hSKU : K - U < S) (hSK : S ≤ K) :
    CapacityRegion F K U S = CapacityRegion F K U (K - U + 1) := by
  rw [theorem_main_result F hU hUK hSKU hSK,
    theorem_main_result F hU hUK (by omega) (by omega)]

/-- The optimal corner rate pair `(1, 1 / U)` is directly achievable at a finite blocklength
for all `1 ≤ U ≤ K - 1` and `K - U < S ≤ K`. -/
theorem achievable_corner_point
    (F : Type u) [Field F] [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {K U S : ℕ} (hU : 1 ≤ U) (hUK : U ≤ K - 1) (hSKU : K - U < S) (hSK : S ≤ K) :
    Achievable F K U S 1 (1 / (U : ℝ)) := by
  obtain ⟨L, hL, scheme, hfeas, hR1, hR2, _, _⟩ := exists_optimal_scheme_threshold F hU hUK
  exact achievable_mono_S (by omega) hSK ⟨L, hL, scheme, hfeas, hR1, hR2⟩

/-- **Theorem 2 (`thm:subregion`, `\eqref{eq:converse of R1}`).** For `1 ≤ U` and
`1 ≤ S ≤ K - U`:
1. If `S = 1`, no positive-blocklength protocol is feasible and the capacity region is empty.
2. If `2 ≤ S ≤ K - U`, every feasible protocol satisfies
   `1 + 1 / (Nat.choose (K - 1) (S - 1) - 1) ≤ round1Rate F scheme`.
3. In all cases `1 ≤ S ≤ K - U`, `CapacityRegion F K U S` is a strict subset of the
   unconstrained optimal capacity region `{ (R₁, R₂) | 1 ≤ R₁ ∧ 1 / U ≤ R₂ }`. -/
theorem theorem_subregion (F : Type u) [Field F] [Fintype F] [MeasurableSpace F]
    {K U S : ℕ} (hU : 1 ≤ U) (hS1 : 1 ≤ S) (hSKU : S ≤ K - U) :
    (S = 1 → (∀ {L : ℕ} (_ : 0 < L) (scheme : GroupSecAggScheme.{u, w, x, y} F K U S L),
        ¬ IsFeasible scheme) ∧
      CapacityRegion F K U S = ∅) ∧
    (2 ≤ S → ∀ {L : ℕ} (_ : 0 < L) {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L},
        IsFeasible scheme →
        1 + 1 / ((Nat.choose (K - 1) (S - 1) : ℝ) - 1) ≤ round1Rate F scheme) ∧
    CapacityRegion F K U S ⊂ { p : ℝ × ℝ | 1 ≤ p.1 ∧ 1 / (U : ℝ) ≤ p.2 } := by
  have hUK : U ≤ K - 1 := by omega
  refine ⟨fun hS ↦ ⟨fun hL scheme ↦ not_isFeasible_of_s_eq_one hU hUK hS hL scheme,
      capacityRegion_eq_empty_of_s_eq_one hU hUK hS⟩,
    fun hS2 _ hL _ hfeas ↦ subregion_round1Rate_ge hU hS2 hSKU hL hfeas,
    capacityRegion_ssubset_of_le_sub hU hS1 hSKU⟩

end MainPaperResults

/-! ### 4. Concrete intended-domain non-vacuity checks -/

section NonVacuity

/-- Concrete Theorem 1 witness over `ZMod 2` in Regime 3 strictly above the threshold
(`(K, U, S) = (5, 3, 4)`, where `K - U + 1 = 3 < 4`). -/
theorem capacityRegion_zmod2_5_3_4 :
    CapacityRegion (ZMod 2) 5 3 4 = { p : ℝ × ℝ | 1 ≤ p.1 ∧ 1 / (3 : ℝ) ≤ p.2 } :=
  theorem_main_result (ZMod 2) (by decide) (by decide) (by decide) (by decide)

/-- Concrete corner-point achievability witness over `ZMod 2` for `(K, U, S) = (5, 3, 4)`. -/
theorem achievable_zmod2_5_3_4 : Achievable (ZMod 2) 5 3 4 1 (1 / 3) :=
  achievable_corner_point (ZMod 2) (by decide) (by decide) (by decide) (by decide)

/-- Concrete Theorem 2 impossibility witness over `ZMod 2` for `(K, U, S) = (4, 2, 1)`. -/
theorem capacityRegion_zmod2_4_2_1 : CapacityRegion (ZMod 2) 4 2 1 = ∅ :=
  (theorem_subregion.{0, 0, 0, 0} (ZMod 2) (by decide) (by decide) (by decide)).1 rfl |>.2

/-- Concrete Theorem 2 strict-subregion witness over `ZMod 2` for `(K, U, S) = (4, 2, 2)`. -/
theorem capacityRegion_zmod2_4_2_2_ssubset :
    CapacityRegion (ZMod 2) 4 2 2 ⊂ { p : ℝ × ℝ | 1 ≤ p.1 ∧ 1 / (2 : ℝ) ≤ p.2 } :=
  (theorem_subregion.{0, 0, 0, 0} (ZMod 2) (by decide) (by decide) (by decide)).2.2

end NonVacuity

end Papers.arxiv_2204_11364
